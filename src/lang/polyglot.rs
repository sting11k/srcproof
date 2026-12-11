use crate::types::{
    AdapterReport, CallEdge, DiscoveredFile, EntrypointMeta, ExecBoundaryFact, ImportEdge,
    LanguageId, MockEdge, ProjectGraph, SymbolNode, TestAssertionFact,
};
use rayon::prelude::*;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;
use tree_sitter::{Node, Parser};

fn ts_lang_for(lang: LanguageId) -> Option<tree_sitter::Language> {
    match lang {
        LanguageId::Python => Some(tree_sitter_python::LANGUAGE.into()),
        LanguageId::Go => Some(tree_sitter_go::LANGUAGE.into()),
        LanguageId::Rust => Some(tree_sitter_rust::LANGUAGE.into()),
        LanguageId::Csharp => Some(tree_sitter_c_sharp::LANGUAGE.into()),
        LanguageId::Kotlin => Some(tree_sitter_kotlin_ng::LANGUAGE.into()),
        LanguageId::Cpp => Some(tree_sitter_cpp::LANGUAGE.into()),
        LanguageId::C => Some(tree_sitter_c::LANGUAGE.into()),
        LanguageId::Php => Some(tree_sitter_php::LANGUAGE_PHP.into()),
        LanguageId::Ruby => Some(tree_sitter_ruby::LANGUAGE.into()),
        _ => None,
    }
}

fn node_text<'a>(n: Node<'_>, src: &'a [u8]) -> &'a str {
    n.utf8_text(src).unwrap_or("")
}

#[derive(Default)]
struct PolyExtract {
    rel_path: String,
    language: LanguageId,
    is_test: bool,
    symbols: Vec<SymbolNode>,
    raw_imports: Vec<(String, u32)>,
    raw_calls: Vec<(String, String, u32)>, // (from_id, callee_name, line)
    raw_mocks: Vec<(String, Option<String>, String, u32)>, // (target_name, test_id, mechanism, line)
    exec_boundaries: Vec<ExecBoundaryFact>,
    test_assertions: Vec<TestAssertionFact>,
    go_routes: Vec<(String, String, String)>, // (handler_name, method, route)
}

impl Default for LanguageId {
    fn default() -> Self {
        LanguageId::Python
    }
}

fn parse_poly_file(fi: &DiscoveredFile) -> PolyExtract {
    let mut ex = PolyExtract {
        rel_path: fi.rel_path.clone(),
        language: fi.language,
        is_test: fi.is_test,
        ..Default::default()
    };
    let Some(lang) = ts_lang_for(fi.language) else {
        return ex;
    };
    let Ok(bytes) = fs::read(&fi.abs_path) else {
        return ex;
    };
    let mut parser = Parser::new();
    if parser.set_language(&lang).is_err() {
        return ex;
    }
    let Some(tree) = parser.parse(&bytes, None) else {
        return ex;
    };

    // Walk AST extracting types, functions/methods/tests, imports, calls, and mocks natively!
    let mut stack: Vec<(Node<'_>, Option<String>, Option<String>)> = vec![(tree.root_node(), None, None)];
    while let Some((node, owner_type, owner_callable)) = stack.pop() {
        let kind = node.kind();
        let line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;

        let mut next_type = owner_type.clone();
        let mut next_callable = owner_callable.clone();

        // Imports
        if matches!(
            kind,
            "import_statement" | "import_from_statement" | "import_spec" | "use_declaration"
                | "using_directive" | "import_header" | "preproc_include" | "namespace_use_declaration"
        ) {
            let txt = node_text(node, &bytes).trim().to_string();
            ex.raw_imports.push((txt, line));
        }

        // Types / classes / structs / traits / impls
        if matches!(
            kind,
            "class_definition" | "class_declaration" | "interface_declaration" | "struct_item"
                | "trait_item" | "impl_item" | "type_spec" | "class" | "module" | "struct_specifier"
        ) {
            if let Some(nn) = node.child_by_field_name("name").or_else(|| node.child_by_field_name("type")) {
                let tname = node_text(nn, &bytes).trim().to_string();
                if !tname.is_empty() {
                    if kind != "impl_item" {
                        ex.symbols.push(SymbolNode {
                            id: format!("{}::{}@{}", ex.rel_path, tname, line),
                            name: tname.clone(),
                            qualified_name: tname.clone(),
                            kind: "type".to_string(),
                            language: fi.language,
                            file: ex.rel_path.clone(),
                            start_line: line,
                            end_line,
                            exported: true,
                            container: None,
                            signature: None,
                            annotations: Vec::new(),
                            guards: Vec::new(),
                            entrypoint: None,
                        });
                    }
                    next_type = Some(tname);
                }
            }
        }

        // Functions / methods / tests
        if matches!(
            kind,
            "function_definition" | "function_declaration" | "method_declaration" | "function_item"
                | "method_definition" | "method" | "function_declaration_statement"
        ) {
            let fname_opt = node
                .child_by_field_name("name")
                .or_else(|| node.child_by_field_name("declarator"))
                .map(|n| node_text(n, &bytes).split('(').next().unwrap_or("").trim().to_string());
            if let Some(fname) = fname_opt {
                if !fname.is_empty() {
                    let raw_hdr = node_text(node, &bytes);
                    // Include enclosing `decorated_definition` (Python) or sibling attributes (Rust/C#)
                    let parent_decor = node
                        .parent()
                        .filter(|p| p.kind() == "decorated_definition")
                        .map(|p| node_text(p, &bytes))
                        .unwrap_or("");
                    let prev_txt = node
                        .prev_sibling()
                        .map(|p| node_text(p, &bytes))
                        .unwrap_or("");
                    let is_test = (ex.is_test && (fname.starts_with("test_") || fname.starts_with("Test")))
                        || prev_txt.contains("#[test]")
                        || prev_txt.contains("#[tokio::test]")
                        || parent_decor.contains("@pytest.")
                        || raw_hdr.contains("[Fact]")
                        || raw_hdr.contains("[Test]")
                        || raw_hdr.contains("@Test");
                    let qname = match &owner_type {
                        Some(ot) => format!("{ot}.{fname}"),
                        None => fname.clone(),
                    };
                    let sid = if is_test {
                        format!("{}::test:{}@{}", ex.rel_path, qname, line)
                    } else {
                        format!("{}::{}@{}", ex.rel_path, qname, line)
                    };

                    // Detect HTTP entrypoints & guards from decorators/attributes/signatures
                    let mut entrypoint = None;
                    let mut guards = Vec::new();
                    let header_ctx = format!(
                        "{parent_decor}\n{prev_txt}\n{}",
                        raw_hdr.lines().take(4).collect::<Vec<_>>().join("\n")
                    );
                    static ROUTE_RE: OnceLock<Regex> = OnceLock::new();
                    let rre = ROUTE_RE.get_or_init(|| {
                        Regex::new(r#"(?i)(?:@app\.|@router\.|@bp\.|#\[|\[Http|@)(get|post|put|patch|delete|route)(?:Mapping)?\s*\(\s*["']([^"']+)["']"#).unwrap()
                    });
                    if let Some(cap) = rre.captures(&header_ctx) {
                        let m_raw = cap[1].to_ascii_uppercase();
                        entrypoint = Some(EntrypointMeta {
                            kind: "http".to_string(),
                            method: Some(if m_raw == "ROUTE" { "ANY".to_string() } else { m_raw }),
                            route: Some(cap[2].to_string()),
                        });
                    }
                    if header_ctx.contains("login_required")
                        || header_ctx.contains("requires_auth")
                        || header_ctx.contains("Authorize")
                        || header_ctx.contains("PreAuthorize")
                        || header_ctx.contains("PermissionRequired")
                        || (header_ctx.contains("Depends(")
                            && (header_ctx.to_ascii_lowercase().contains("auth")
                                || header_ctx.to_ascii_lowercase().contains("user")
                                || header_ctx.to_ascii_lowercase().contains("perm")
                                || header_ctx.to_ascii_lowercase().contains("role")))
                    {
                        guards.push("auth_guard".to_string());
                    }

                    // Polyglot Assertion Reality for Python/Go/Rust tests!
                    if is_test {
                        let body_s = raw_hdr;
                        let mut real_a = 0u32;
                        let mut mock_v = 0u32;
                        for bl in body_s.lines() {
                            let bt = bl.trim();
                            if bt.contains("assert_called")
                                || bt.contains("AssertCalled")
                                || bt.contains("AssertExpectations")
                                || bt.contains(".EXPECT()")
                            {
                                mock_v += 1;
                            } else if bt.starts_with("assert ")
                                || bt.contains("assert!")
                                || bt.contains("assert_eq!")
                                || bt.contains("assert_ne!")
                                || bt.contains("assertEqual")
                                || bt.contains("assertTrue")
                                || bt.contains("assertFalse")
                                || bt.contains("assert.Equal")
                                || bt.contains("require.Equal")
                                || bt.contains("t.Errorf")
                                || bt.contains("t.Fatalf")
                                || bt.contains("pytest.raises")
                            {
                                real_a += 1;
                            }
                        }
                        let cls = if real_a > 0 {
                            "real_value_assert"
                        } else if mock_v > 0 {
                            "mock_verify_only"
                        } else {
                            "no_assertion_found"
                        };
                        ex.test_assertions.push(TestAssertionFact {
                            test_id: sid.clone(),
                            test_name: qname.clone(),
                            file: ex.rel_path.clone(),
                            line,
                            real_assert_count: real_a,
                            mock_verify_count: mock_v,
                            classification: cls.to_string(),
                        });
                    } else {
                        // Polyglot Execution Boundaries:
                        // - Python bare `except:` / `except Exception:` without `raise` -> `unbounded_catch_swallow`
                        // - Go `go func(` inside production handler -> `async_boundary_capture`
                        if fi.language == LanguageId::Python
                            && (raw_hdr.contains("except:") || raw_hdr.contains("except Exception"))
                            && !raw_hdr.contains("raise")
                        {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "unbounded_catch_swallow".to_string(),
                                callable_id: sid.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line,
                                detail: "Python broad except clause without re-raise (errors silently swallowed)".to_string(),
                                confidence: "exact".to_string(),
                            });
                        }
                        if fi.language == LanguageId::Go && raw_hdr.contains("go func(") {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "async_boundary_capture".to_string(),
                                callable_id: sid.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line,
                                detail: "Spawns background goroutine (`go func`) capturing request/loop state (verify context cancellation & panic recovery)".to_string(),
                                confidence: "exact".to_string(),
                            });
                        }
                    }

                    ex.symbols.push(SymbolNode {
                        id: sid.clone(),
                        name: fname,
                        qualified_name: qname,
                        kind: if is_test { "test" } else { "callable" }.to_string(),
                        language: fi.language,
                        file: ex.rel_path.clone(),
                        start_line: line,
                        end_line,
                        exported: true,
                        container: owner_type.clone(),
                        signature: Some(raw_hdr.lines().next().unwrap_or("").trim().to_string()),
                        annotations: Vec::new(),
                        guards,
                        entrypoint,
                    });
                    next_callable = Some(sid);
                }
            }
        }

        // Go Gin/Echo/Fiber/net-http route registrations (`r.POST("/api/...", handler)`)
        if fi.language == LanguageId::Go && kind == "call_expression" {
            let txt = node_text(node, &bytes);
            static GO_ROUTE_RE: OnceLock<Regex> = OnceLock::new();
            let gre = GO_ROUTE_RE.get_or_init(|| {
                Regex::new(r#"\.(GET|POST|PUT|PATCH|DELETE|HandleFunc)\s*\(\s*"(/[^"]*)"\s*,\s*([A-Za-z0-9_.]+)"#).unwrap()
            });
            if let Some(cap) = gre.captures(txt) {
                let m = if &cap[1] == "HandleFunc" { "ANY" } else { &cap[1] };
                let handler = cap[3].rsplit('.').next().unwrap_or(&cap[3]).to_string();
                ex.go_routes.push((handler, m.to_string(), cap[2].to_string()));
            }
        }

        // Calls & mocks inside callables
        if matches!(
            kind,
            "call" | "call_expression" | "invocation_expression" | "function_call_expression" | "member_call_expression"
        ) {
            if let Some(ref cid) = owner_callable {
                let txt = node_text(node, &bytes);
                let head = txt.split('(').next().unwrap_or("").trim();
                let callee = head
                    .rsplit(|c| c == '.' || c == ':' || c == '>')
                    .next()
                    .unwrap_or(head)
                    .trim();
                if !callee.is_empty() {
                    ex.raw_calls.push((cid.clone(), callee.to_string(), line));
                }
                if ex.is_test
                    && (txt.contains("patch(")
                        || txt.contains("MagicMock")
                        || txt.contains("monkeypatch.setattr")
                        || txt.contains("Mock<")
                        || txt.contains("mockk<")
                        || txt.contains("createMock(")
                        || txt.contains("NewMock")
                        || txt.contains("instance_double("))
                {
                    // Extract quoted target from `patch("pkg.module.Target")` when present!
                    let target_name = if let Some(q1) = txt.find('"').or_else(|| txt.find('\'')) {
                        let qch = txt.as_bytes()[q1] as char;
                        let rest = &txt[q1 + 1..];
                        rest.find(qch)
                            .map(|q2| rest[..q2].rsplit('.').next().unwrap_or(&rest[..q2]).to_string())
                            .unwrap_or_else(|| head.to_string())
                    } else {
                        head.to_string()
                    };
                    ex.raw_mocks.push((
                        target_name,
                        Some(cid.clone()),
                        head.to_string(),
                        line,
                    ));
                }
            }
        }

        let mut c = node.walk();
        let children: Vec<Node<'_>> = node.named_children(&mut c).collect();
        for ch in children.into_iter().rev() {
            stack.push((ch, next_type.clone(), next_callable.clone()));
        }
    }
    ex
}

/// Parallel native Tree-sitter analyzer for Python, Go, Rust, C#, Kotlin, C++, C, PHP, Ruby (ZERO WASM!).
pub fn analyze_polyglot_files(_root: &Path, files: &[DiscoveredFile], graph: &mut ProjectGraph) {
    if files.is_empty() {
        return;
    }
    let extracts: Vec<PolyExtract> = files.par_iter().map(parse_poly_file).collect();

    let mut callables_by_lang_name: FxHashMap<(LanguageId, &str), Vec<&SymbolNode>> = FxHashMap::default();
    let mut file_by_stem: FxHashMap<(LanguageId, String), String> = FxHashMap::default();
    let mut langs_seen = FxHashSet::default();

    for ex in &extracts {
        langs_seen.insert(ex.language);
        let stem = Path::new(&ex.rel_path)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        file_by_stem.entry((ex.language, stem)).or_insert_with(|| ex.rel_path.clone());
        for s in &ex.symbols {
            if s.kind == "callable" {
                callables_by_lang_name
                    .entry((ex.language, s.name.as_str()))
                    .or_default()
                    .push(s);
            }
        }
    }

    let mut go_route_map: FxHashMap<String, (String, String)> = FxHashMap::default();
    for ex in &extracts {
        for (h, m, r) in &ex.go_routes {
            go_route_map.insert(h.clone(), (m.clone(), r.clone()));
        }
    }

    let mut emitted_calls: FxHashSet<(String, String, u32)> = FxHashSet::default();
    for ex in &extracts {
        for mut sym in ex.symbols.iter().cloned() {
            if sym.language == LanguageId::Go && sym.entrypoint.is_none() {
                if let Some((m, r)) = go_route_map.get(&sym.name) {
                    sym.entrypoint = Some(EntrypointMeta {
                        kind: "http".to_string(),
                        method: Some(m.clone()),
                        route: Some(r.clone()),
                    });
                }
            }
            graph.symbols.push(sym);
        }
        graph.exec_boundaries.extend(ex.exec_boundaries.iter().cloned());
        graph.test_assertions.extend(ex.test_assertions.iter().cloned());
        for (imp_raw, line) in &ex.raw_imports {
            // Link imports matching project file stems
            for tok in imp_raw.split(|c: char| !c.is_alphanumeric() && c != '_') {
                if tok.len() >= 3 {
                    if let Some(tf) = file_by_stem.get(&(ex.language, tok.to_string())) {
                        if tf != &ex.rel_path {
                            graph.imports.push(ImportEdge {
                                from_file: ex.rel_path.clone(),
                                to_file: tf.clone(),
                                specifier: tok.to_string(),
                                line: *line,
                                language: ex.language,
                            });
                            break;
                        }
                    }
                }
            }
        }
        for (from_id, callee, line) in &ex.raw_calls {
            if let Some(targets) = callables_by_lang_name.get(&(ex.language, callee.as_str())) {
                for t in targets.iter().take(3) {
                    if &t.id != from_id && emitted_calls.insert((from_id.clone(), t.id.clone(), *line)) {
                        graph.calls.push(CallEdge {
                            from_id: from_id.clone(),
                            to_id: t.id.clone(),
                            file: ex.rel_path.clone(),
                            line: *line,
                            confidence: if targets.len() == 1 { "exact" } else { "polymorphic" }.to_string(),
                            callee_text: callee.clone(),
                        });
                    }
                }
            }
        }
        for (target, tid, mech, line) in &ex.raw_mocks {
            graph.mocks.push(MockEdge {
                test_file: ex.rel_path.clone(),
                test_id: tid.clone(),
                target_file: None,
                target_symbol_id: None,
                target_name: target.clone(),
                mechanism: mech.clone(),
                line: *line,
                confidence: "exact".to_string(),
            });
        }
    }

    let mut lang_vec: Vec<LanguageId> = langs_seen.into_iter().collect();
    lang_vec.sort();
    graph.adapters.push(AdapterReport {
        adapter_id: "rust-native-treesitter".to_string(),
        languages: lang_vec,
        tier: "native-treesitter".to_string(),
        files_analyzed: files.len(),
        notes: vec![format!(
            "native C tree-sitter grammars + rayon ({} threads, zero-WASM)",
            rayon::current_num_threads()
        )],
    });
}
