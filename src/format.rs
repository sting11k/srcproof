use serde_json::Value;

fn fmt_snapshot(v: &Value) -> String {
    let Some(s) = v.get("snapshot") else {
        return String::new();
    };
    let head = s["head_sha"].as_str().map(|h| &h[..h.len().min(10)]).unwrap_or("non-git");
    let br = s["branch"].as_str().unwrap_or("-");
    let dc = s["dirty_count"].as_u64().unwrap_or(0);
    let dh = s["dirty_hash"].as_str().unwrap_or("clean");
    format!("# snapshot {head} ({br}, dirty={dc}:{dh})")
}

fn fmt_tokens(n: u64) -> String {
    if n >= 1000 {
        format!("~{:.1}k", n as f64 / 1000.0)
    } else {
        format!("~{n}")
    }
}

fn append_evidence_footer(lines: &mut Vec<String>, tool: &str, data: &Value) {
    let mut conf = data.get("confidence").and_then(|v| v.as_str()).map(|s| s.to_string());
    let mut caveat = data.get("caveat").and_then(|v| v.as_str()).map(|s| s.to_string());
    let mut nexts: Vec<String> = data
        .get("next_actions")
        .and_then(|v| v.as_array())
        .map(|a| a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect())
        .unwrap_or_default();

    match tool {
        "srcproof_review_pack" => {
            conf.get_or_insert_with(|| "read-only git diff + compiled Datalog + SQL/Oxc/bytecode static analysis".to_string());
            caveat.get_or_insert_with(|| "Static evidence only — inspect flagged source & blind_spots directly before signoff.".to_string());
            if nexts.is_empty() {
                if let Some(ranked) = data["risk_ranked_symbols"].as_array() {
                    let top: Vec<String> = ranked
                        .iter()
                        .take(3)
                        .filter_map(|r| Some(format!("{}:{}", r["file"].as_str()?, r["symbol"].as_str()?)))
                        .collect();
                    if !top.is_empty() {
                        let ref_arg = data["head_ref"]
                            .as_str()
                            .filter(|s| !s.is_empty())
                            .map(|r| format!(" git_ref=\"{r}\""))
                            .unwrap_or_default();
                        nexts.push(format!("srcproof_read targets={:?} flow_map=true{ref_arg}", top));
                    }
                }
                if let Some(tid) = data["evidence_token"]["token_id"].as_str() {
                    nexts.push(format!("srcproof_gate stage=\"review_signoff\" tokens=[\"{tid}\"]"));
                }
            }
        }
        "srcproof_preflight_pack" => {
            conf.get_or_insert_with(|| "indexed graph + compiled Datalog execution boundaries".to_string());
            caveat.get_or_insert_with(|| "Static preflight map; check unresolved_calls & dynamic dispatch in target files.".to_string());
        }
        "srcproof_evidence_pack" => {
            conf.get_or_insert_with(|| "static test reachability + mock/assertion reality + verify receipt".to_string());
            caveat.get_or_insert_with(|| "Static reachability does not guarantee assertion strength; confirm behavioral asserts.".to_string());
            if nexts.is_empty() {
                if let Some(tid) = data["evidence_token"]["token_id"].as_str() {
                    nexts.push(format!("srcproof_gate stage=\"pre_handback\" tokens=[\"{tid}\"]"));
                }
            }
        }
        "srcproof_taint" => {
            conf.get_or_insert_with(|| "compiled Datalog source->sanitizer->sink call/dataflow graph".to_string());
            caveat.get_or_insert_with(|| "Inter-procedural taint may miss custom sanitizers or reflective dispatch; read witness sinks.".to_string());
            if nexts.is_empty() {
                if let Some(first) = data["findings"].as_array().and_then(|a| a.first()) {
                    if let (Some(f), Some(ln)) = (first["sink_file"].as_str(), first["sink_line"].as_u64()) {
                        nexts.push(format!("srcproof_slice file=\"{f}\" line={ln} direction=\"backward\""));
                    }
                }
            }
        }
        "srcproof_slice" | "srcproof_chop" => {
            conf.get_or_insert_with(|| "HRB 2-pass PDG (CFG + Cooper-Harvey-Kennedy post-dominator CDG + field-sensitive def/use)".to_string());
            caveat.get_or_insert_with(|| "Static slice; verify aliasing, reflection, and framework callbacks manually.".to_string());
        }
        "srcproof_symbol_context" => {
            conf.get_or_insert_with(|| "O(log N) indexed call/state/mock/boundary graph".to_string());
            caveat.get_or_insert_with(|| "Dynamic dispatch & reflective calls may appear in unresolved_calls.".to_string());
            if nexts.is_empty() {
                if let Some(m) = data["matches"].as_array().and_then(|a| a.first()) {
                    if let (Some(f), Some(qn)) = (m["file"].as_str(), m["qualified_name"].as_str()) {
                        nexts.push(format!("srcproof_read targets=[\"{f}:{qn}\"] flow_map=true"));
                    }
                }
            }
        }
        "srcproof_test_proof" => {
            conf.get_or_insert_with(|| "static reachability + mock seam + assertion reality".to_string());
            caveat.get_or_insert_with(|| "Static proof cannot rule out hand-rolled inline fakes; verify assertion semantics.".to_string());
        }
        "srcproof_gate" => {
            conf.get_or_insert_with(|| "cryptographic BLAKE3 ledger verification against live repository snapshot".to_string());
        }
        _ => {}
    }

    if let Some(c) = conf {
        lines.push(format!("> Confidence: {c}"));
    }
    if let Some(cv) = caveat {
        lines.push(format!("> Caveat: {cv}"));
    }
    for nxt in nexts.iter().take(2) {
        lines.push(format!("> Next: {nxt}"));
    }
}

pub fn format_mcp_text(tool: &str, data: &Value) -> String {
    let mut lines: Vec<String> = Vec::new();
    let snap = fmt_snapshot(data);
    if !snap.is_empty() {
        lines.push(snap);
    }

    let rendered = match tool {
        "srcproof_read" => {
            if data["mode"].as_str() == Some("compare") {
                lines.push(format!(
                    "# compare {} <> {}",
                    data["left"]["label"].as_str().unwrap_or(""),
                    data["right"]["label"].as_str().unwrap_or(""),
                ));
                if let Some(alerts) = data["asymmetry_alerts"].as_array() {
                    if !alerts.is_empty() {
                        lines.push(format!("## ASYMMETRY_ALERTS ({})", alerts.len()));
                        for a in alerts {
                            lines.push(format!("- ! {}", a.as_str().unwrap_or("")));
                        }
                    }
                }
                for (label, key) in [
                    ("guards", "guards"),
                    ("annotations", "annotations"),
                    ("callees", "callees"),
                    ("state_accesses", "state_accesses"),
                ] {
                    let sec = &data["diff"][key];
                    let sh: Vec<&str> = sec["shared"].as_array().map(|a| a.iter().filter_map(|v| v.as_str()).collect()).unwrap_or_default();
                    let ol: Vec<&str> = sec["only_left"].as_array().map(|a| a.iter().filter_map(|v| v.as_str()).collect()).unwrap_or_default();
                    let or: Vec<&str> = sec["only_right"].as_array().map(|a| a.iter().filter_map(|v| v.as_str()).collect()).unwrap_or_default();
                    if !sh.is_empty() || !ol.is_empty() || !or.is_empty() {
                        lines.push(format!("## {label}"));
                        if !sh.is_empty() {
                            lines.push(format!("  shared ({}): {}", sh.len(), sh.iter().take(10).copied().collect::<Vec<_>>().join(", ")));
                        }
                        if !ol.is_empty() {
                            lines.push(format!("  only_left ({}): {}", ol.len(), ol.iter().take(12).copied().collect::<Vec<_>>().join(", ")));
                        }
                        if !or.is_empty() {
                            lines.push(format!("  only_right ({}): {}", or.len(), or.iter().take(12).copied().collect::<Vec<_>>().join(", ")));
                        }
                    }
                }
                if !data["left"]["cfg_shape"].is_null() || !data["right"]["cfg_shape"].is_null() {
                    lines.push(format!(
                        "## cfg_shape\n  left:  {}\n  right: {}",
                        data["left"]["cfg_shape"], data["right"]["cfg_shape"]
                    ));
                }
                if let (Some(lb), Some(rb)) = (
                    data["left"]["execution_boundaries"].as_array(),
                    data["right"]["execution_boundaries"].as_array(),
                ) {
                    if !lb.is_empty() || !rb.is_empty() {
                        lines.push("## execution_boundaries".to_string());
                        for b in lb {
                            lines.push(format!("  left  ! {}", b.as_str().unwrap_or("")));
                        }
                        for b in rb {
                            lines.push(format!("  right ! {}", b.as_str().unwrap_or("")));
                        }
                    }
                }
            } else {
                let sec_count = data["sections"].as_array().map(|a| a.len()).unwrap_or(0);
                let ref_tag = data["git_ref"]
                    .as_str()
                    .map(|r| format!(" ref={r}"))
                    .unwrap_or_default();
                lines.push(format!(
                    "# read sections={} tokens={}/{} compacted={}{}",
                    sec_count,
                    fmt_tokens(data["estimated_tokens"].as_u64().unwrap_or(0)),
                    data["budget_tokens"].as_u64().unwrap_or(1800),
                    data["compacted"].as_bool().unwrap_or(false),
                    ref_tag,
                ));
                if let Some(secs) = data["sections"].as_array() {
                    for sec in secs {
                        if let Some(err) = sec["error"].as_str() {
                            lines.push(format!("## {} [ERROR] {err}", sec["target"].as_str().unwrap_or("")));
                            continue;
                        }
                        let sk = sec["section_kind"].as_str().unwrap_or("code");
                        if sk == "outline" {
                            let ol = &sec["outline"];
                            lines.push(format!(
                                "## {} ({}L, {}t) [outline, imports={}]",
                                ol["file"].as_str().unwrap_or(""),
                                ol["total_lines"].as_u64().unwrap_or(0),
                                fmt_tokens(ol["estimated_tokens"].as_u64().unwrap_or(0)),
                                ol["imports_count"].as_u64().unwrap_or(0),
                            ));
                            if let Some(imps) = ol["imports_sample"].as_array() {
                                if !imps.is_empty() {
                                    // Shorten verbose package paths to leaf names so outline stays ultra-compact
                                    let s: Vec<&str> = imps
                                        .iter()
                                        .take(10)
                                        .filter_map(|v| v.as_str())
                                        .map(|raw| {
                                            if raw.contains('.') && !raw.starts_with('.') && !raw.contains('/') {
                                                raw.rsplit('.').next().unwrap_or(raw)
                                            } else {
                                                raw
                                            }
                                        })
                                        .collect();
                                    lines.push(format!("  imports: {}", s.join(", ")));
                                }
                            }
                            if let Some(syms) = ol["symbols"].as_array() {
                                // Compute common HTTP route prefix (>=2 segments) to avoid repeating long base paths
                                let routes: Vec<&str> = syms
                                    .iter()
                                    .filter_map(|s| s["entrypoint"].get("route").and_then(|v| v.as_str()))
                                    .collect();
                                let common_route_prefix = if routes.len() >= 3 {
                                    let first_segs: Vec<&str> = routes[0].split('/').filter(|x| !x.is_empty()).collect();
                                    let mut shared = first_segs.len();
                                    for r in &routes[1..] {
                                        let segs: Vec<&str> = r.split('/').filter(|x| !x.is_empty()).collect();
                                        let mut k = 0;
                                        while k < shared && k < segs.len() && first_segs[k] == segs[k] {
                                            k += 1;
                                        }
                                        shared = k;
                                    }
                                    if shared >= 2 {
                                        let pref = format!("/{}", first_segs[..shared].join("/"));
                                        lines.push(format!("  base_route: {pref}"));
                                        Some(pref)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };

                                // Group compact state fields on one line per container; indent callables under their type
                                let mut cur_type: Option<&str> = None;
                                let mut pending_fields: Vec<&str> = Vec::new();
                                let flush_fields = |fields: &mut Vec<&str>, out: &mut Vec<String>| {
                                    if !fields.is_empty() {
                                        let shown: Vec<&str> = fields.iter().take(8).copied().collect();
                                        let more = if fields.len() > 8 {
                                            format!(" (+{} more)", fields.len() - 8)
                                        } else {
                                            String::new()
                                        };
                                        out.push(format!("    fields({}): {}{}", fields.len(), shown.join(", "), more));
                                        fields.clear();
                                    }
                                };

                                for s in syms.iter().take(65) {
                                    let kind = s["kind"].as_str().unwrap_or("");
                                    let qn = s["qualified_name"].as_str().unwrap_or("");
                                    let short_name = s["name"].as_str().unwrap_or(qn);
                                    if kind == "state" {
                                        pending_fields.push(short_name);
                                        continue;
                                    }
                                    flush_fields(&mut pending_fields, &mut lines);
                                    if kind == "type" {
                                        cur_type = Some(short_name);
                                        lines.push(format!(
                                            "  [{}-{}] type {} ({}t)",
                                            s["lines"][0].as_u64().unwrap_or(0),
                                            s["lines"][1].as_u64().unwrap_or(0),
                                            short_name,
                                            fmt_tokens(s["estimated_tokens"].as_u64().unwrap_or(0)),
                                        ));
                                        continue;
                                    }
                                    let display_name = match cur_type {
                                        Some(ct) if qn.starts_with(&format!("{ct}.")) || qn.starts_with(&format!("{ct}::")) => short_name,
                                        _ => qn,
                                    };
                                    let indent = if display_name == short_name && cur_type.is_some() { "    " } else { "  " };
                                    let mut tags = Vec::new();
                                    if let Some(ep) = s["entrypoint"].as_object() {
                                        let m = ep.get("method").and_then(|v| v.as_str()).unwrap_or("EP");
                                        let raw_r = ep.get("route").and_then(|v| v.as_str()).unwrap_or("");
                                        let r = match common_route_prefix.as_deref() {
                                            Some(pref) => raw_r.strip_prefix(pref).filter(|x| !x.is_empty()).unwrap_or("/"),
                                            None => raw_r,
                                        };
                                        tags.push(format!("{m} {r}"));
                                    }
                                    if let Some(gs) = s["guards"].as_array() {
                                        if !gs.is_empty() {
                                            tags.push(format!("g={}", gs.len()));
                                        }
                                    }
                                    let tag_str = if tags.is_empty() {
                                        String::new()
                                    } else {
                                        format!(" [{}]", tags.join(" | "))
                                    };
                                    let kind_prefix = if kind == "callable" { "" } else { kind };
                                    let kp = if kind_prefix.is_empty() { String::new() } else { format!("{kind_prefix} ") };
                                    lines.push(format!(
                                        "{indent}[{}-{}] {kp}{} ({}t){}",
                                        s["lines"][0].as_u64().unwrap_or(0),
                                        s["lines"][1].as_u64().unwrap_or(0),
                                        display_name,
                                        fmt_tokens(s["estimated_tokens"].as_u64().unwrap_or(0)),
                                        tag_str,
                                    ));
                                }
                                flush_fields(&mut pending_fields, &mut lines);
                            }
                        } else {
                            let enc = sec["enclosing_symbol"]["qualified_name"].as_str().unwrap_or("");
                            lines.push(format!(
                                "## {} @ {}:L{}-{} ({}t{})",
                                if enc.is_empty() { sec["target"].as_str().unwrap_or("") } else { enc },
                                sec["file"].as_str().unwrap_or(""),
                                sec["lines"][0].as_u64().unwrap_or(0),
                                sec["lines"][1].as_u64().unwrap_or(0),
                                fmt_tokens(sec["estimated_tokens"].as_u64().unwrap_or(0)),
                                if sec["compacted"].as_bool().unwrap_or(false) { ", compacted" } else { "" },
                            ));
                            if let Some(fm) = sec.get("flow_map").filter(|v| !v.is_null()) {
                                let sh = &fm["shape"];
                                lines.push(format!(
                                    "### Flow Map ({} stmts, {} decisions, {} loops, {} returns, {} throws, {} cfg_edges)",
                                    sh["statements"].as_u64().unwrap_or(0),
                                    sh["decisions"].as_u64().unwrap_or(0),
                                    sh["loops"].as_u64().unwrap_or(0),
                                    sh["returns"].as_u64().unwrap_or(0),
                                    sh["throws"].as_u64().unwrap_or(0),
                                    sh["cfg_edges"].as_u64().unwrap_or(0),
                                ));
                                if let Some(nodes) = fm["nodes"].as_array() {
                                    for nd in nodes {
                                        let mut meta = Vec::new();
                                        if let Some(w) = nd["writes"].as_array().filter(|a| !a.is_empty()) {
                                            let s: Vec<&str> = w.iter().filter_map(|v| v.as_str()).collect();
                                            meta.push(format!("writes=[{}]", s.join(",")));
                                        }
                                        if let Some(r) = nd["reads"].as_array().filter(|a| !a.is_empty()) {
                                            let s: Vec<&str> = r.iter().take(5).filter_map(|v| v.as_str()).collect();
                                            meta.push(format!("reads=[{}]", s.join(",")));
                                        }
                                        if let Some(c) = nd["calls"].as_array().filter(|a| !a.is_empty()) {
                                            let s: Vec<&str> = c.iter().filter_map(|v| v.as_str()).collect();
                                            meta.push(format!("calls=[{}]", s.join("; ")));
                                        }
                                        if let Some(e) = nd["edges"].as_array().filter(|a| !a.is_empty()) {
                                            let s: Vec<&str> = e.iter().filter_map(|v| v.as_str()).collect();
                                            meta.push(format!("-> {}", s.join(", ")));
                                        }
                                        lines.push(format!(
                                            "  {} {:12} :L{} {} {}",
                                            nd["id"].as_str().unwrap_or(""),
                                            nd["kind"].as_str().unwrap_or(""),
                                            nd["line"].as_u64().unwrap_or(0),
                                            nd["summary"].as_str().unwrap_or(""),
                                            if meta.is_empty() { String::new() } else { format!("| {}", meta.join(" | ")) },
                                        ));
                                    }
                                }
                                let om = fm["omitted_nodes"].as_u64().unwrap_or(0);
                                if om > 0 {
                                    lines.push(format!("  ... {om} flow node(s) omitted to fit budget_tokens"));
                                }
                            }
                            if let Some(code) = sec["code"].as_str() {
                                lines.push(code.trim_end().to_string());
                            }
                        }
                    }
                }
            }
            append_evidence_footer(&mut lines, tool, data);
            lines.join("\n")
        }
        "srcproof_explore" => {
            let mode = data["mode"].as_str().unwrap_or("overview");
            if mode == "overview" {
                let sm = &data["summary"];
                lines.push(format!(
                    "# overview scope={} depth={} files={} tokens={} dirs={}",
                    data["scope"].as_str().unwrap_or("."),
                    data["depth"].as_u64().unwrap_or(2),
                    sm["files"].as_u64().unwrap_or(0),
                    fmt_tokens(sm["estimated_tokens"].as_u64().unwrap_or(0)),
                    sm["directories_total"].as_u64().unwrap_or(0),
                ));
                if let Some(dirs) = data["directories"].as_array() {
                    lines.push("## directories".to_string());
                    for d in dirs {
                        lines.push(format!(
                            "  {:40} {:>4}f  {:>7}t  callables={:<4} routes={:<3} fan_in={}",
                            d["dir"].as_str().unwrap_or(""),
                            d["files"].as_u64().unwrap_or(0),
                            fmt_tokens(d["estimated_tokens"].as_u64().unwrap_or(0)),
                            d["callables"].as_u64().unwrap_or(0),
                            d["entrypoints"].as_u64().unwrap_or(0),
                            d["prod_fan_in"].as_u64().unwrap_or(0),
                        ));
                    }
                }
                if let Some(hs) = data["hotspot_files"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## hotspot_files".to_string());
                    for h in hs.iter().take(8) {
                        lines.push(format!(
                            "  - {} (prod_fan_in={}, {}t)",
                            h["file"].as_str().unwrap_or(""),
                            h["prod_fan_in"].as_u64().unwrap_or(0),
                            fmt_tokens(h["estimated_tokens"].as_u64().unwrap_or(0)),
                        ));
                    }
                }
                if let Some(deps) = data["group_dependencies"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## group_dependencies".to_string());
                    for g in deps.iter().take(10) {
                        lines.push(format!(
                            "  - {} -> {} ({} imports)",
                            g["from"].as_str().unwrap_or(""),
                            g["to"].as_str().unwrap_or(""),
                            g["imports"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            } else if mode == "access" {
                lines.push(format!(
                    "# explore access \"{}\" scope={} state_graph={} member_scan={}",
                    data["query"].as_str().unwrap_or(""),
                    data["scope"].as_str().unwrap_or("."),
                    data["state_graph_hits_total"].as_u64().unwrap_or(0),
                    data["member_access_hits_total"].as_u64().unwrap_or(0),
                ));
                if let Some(sh) = data["state_graph_hits"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## state_graph_hits".to_string());
                    for h in sh.iter().take(15) {
                        lines.push(format!(
                            "  - [{}] {} in {} @ {}:{}",
                            h["access"].as_str().unwrap_or(""),
                            h["state"].as_str().unwrap_or(""),
                            h["owner"].as_str().unwrap_or(""),
                            h["file"].as_str().unwrap_or(""),
                            h["line"].as_u64().unwrap_or(0),
                        ));
                    }
                }
                if let Some(mh) = data["member_access_hits"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## member_access_hits".to_string());
                    for h in mh.iter().take(20) {
                        lines.push(format!(
                            "  - [{}] {} @ {}:{} | `{}`",
                            h["access"].as_str().unwrap_or(""),
                            h["owner"].as_str().unwrap_or(""),
                            h["file"].as_str().unwrap_or(""),
                            h["line"].as_u64().unwrap_or(0),
                            h["code"].as_str().unwrap_or(""),
                        ));
                    }
                }
            } else if mode == "semantic" || mode == "hybrid" {
                let backend = data["backend"].as_str().unwrap_or("semble");
                let sem_ms = data["semble_elapsed_ms"]
                    .as_u64()
                    .map(|ms| format!(" {ms}ms"))
                    .unwrap_or_default();
                let fusion_note = if mode == "hybrid" {
                    format!(
                        " both={} struct={} sem={}",
                        data["fusion"]["both"].as_u64().unwrap_or(0),
                        data["fusion"]["structural_only"].as_u64().unwrap_or(0),
                        data["fusion"]["semantic_only"].as_u64().unwrap_or(0),
                    )
                } else {
                    String::new()
                };
                lines.push(format!(
                    "# explore {mode} \"{}\" scope={} hits={} backend={backend}{sem_ms}{fusion_note}",
                    data["query"].as_str().unwrap_or(""),
                    data["scope"].as_str().unwrap_or("."),
                    data["grounded_hits_total"].as_u64().unwrap_or(0),
                ));
                if let Some(err) = data["error"].as_str() {
                    lines.push(format!("! {err}"));
                }
                if let Some(reason) = data["semble_fallback_reason"].as_str() {
                    lines.push(format!("! semble unavailable ({reason}); showing structural hits only"));
                }
                if let Some(alerts) = data["parity_alerts"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## parity_alerts".to_string());
                    for a in alerts {
                        if let Some(s) = a.as_str() {
                            lines.push(format!("  ! {s}"));
                        }
                    }
                }
                if let Some(hits) = data["grounded_hits"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## grounded_hits".to_string());
                    for (idx, h) in hits.iter().enumerate() {
                        let src = h["source"].as_str().unwrap_or("semantic");
                        let kind = h["kind"].as_str().unwrap_or("callable");
                        let qn = h["qualified_name"].as_str().unwrap_or("");
                        let file = h["file"].as_str().unwrap_or("");
                        let l0 = h["lines"][0].as_u64().unwrap_or(0);
                        let l1 = h["lines"][1].as_u64().unwrap_or(0);
                        let toks = fmt_tokens(h["estimated_tokens"].as_u64().unwrap_or(0));
                        let pc = h["prod_callers"].as_u64().unwrap_or(0);
                        let tc = h["test_callers"].as_u64().unwrap_or(0);
                        let cal = h["callees"].as_u64().unwrap_or(0);
                        let g = h["guard_count"].as_u64().unwrap_or(0);
                        let tx = h["has_tx"].as_bool().unwrap_or(false);
                        let is_test = h["is_test"].as_bool().unwrap_or(false);
                        let mut tags = Vec::new();
                        if let Some(ep) = h["entrypoint"].as_object() {
                            let m = ep.get("method").and_then(|v| v.as_str()).unwrap_or("EP");
                            let r = ep.get("route").and_then(|v| v.as_str()).unwrap_or("");
                            tags.push(format!("{m} {r}"));
                            if g > 0 {
                                tags.push(format!("g={g}"));
                            } else {
                                tags.push("UNGUARDED!".to_string());
                            }
                        } else if g > 0 {
                            tags.push(format!("g={g}"));
                        }
                        if tx {
                            tags.push("@Tx".to_string());
                        }
                        if is_test {
                            tags.push("test".to_string());
                        }
                        if let Some(bs) = h["boundaries"].as_array().filter(|a| !a.is_empty()) {
                            let b_list: Vec<&str> = bs.iter().filter_map(|v| v.as_str()).collect();
                            tags.push(format!("!{}", b_list.join(",")));
                        }
                        let tag_str = if tags.is_empty() {
                            String::new()
                        } else {
                            format!(" [{}]", tags.join(" | "))
                        };
                        let chunks = h["chunk_hits"].as_u64().unwrap_or(0);
                        let chunk_note = if chunks > 1 { format!(", {chunks} chunks") } else { String::new() };
                        let rt = h["read_target"].as_str().unwrap_or("");
                        lines.push(format!(
                            "  {}. [{src} | {kind}] {qn} @ {file}:L{l0}-{l1} ({toks}t, callers={pc}/{tc}, callees={cal}{chunk_note}){tag_str} -> {rt}",
                            idx + 1,
                        ));
                    }
                }
                if let Some(hint) = data["hint"].as_str() {
                    lines.push(format!("> {hint}"));
                }
            } else {
                lines.push(format!(
                    "# explore find \"{}\" scope={} symbols={} files={}",
                    data["query"].as_str().unwrap_or(""),
                    data["scope"].as_str().unwrap_or("."),
                    data["symbols_total"].as_u64().unwrap_or(0),
                    data["files_total"].as_u64().unwrap_or(0),
                ));
                if let Some(syms) = data["symbols"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## symbols".to_string());
                    for s in syms {
                        let ep = s["entrypoint"]
                            .as_object()
                            .map(|e| {
                                format!(
                                    " [{} {}]",
                                    e.get("method").and_then(|v| v.as_str()).unwrap_or(""),
                                    e.get("route").and_then(|v| v.as_str()).unwrap_or("")
                                )
                            })
                            .unwrap_or_default();
                        lines.push(format!(
                            "  - [{} / {}] {} @ {}:L{}-{} (callers={}){}",
                            s["match_tier"].as_str().unwrap_or(""),
                            s["kind"].as_str().unwrap_or(""),
                            s["qualified_name"].as_str().unwrap_or(""),
                            s["file"].as_str().unwrap_or(""),
                            s["lines"][0].as_u64().unwrap_or(0),
                            s["lines"][1].as_u64().unwrap_or(0),
                            s["callers"].as_u64().unwrap_or(0),
                            ep,
                        ));
                    }
                }
                if let Some(fs) = data["files"].as_array().filter(|a| !a.is_empty()) {
                    lines.push("## files".to_string());
                    for f in fs {
                        lines.push(format!("  - {}", f.as_str().unwrap_or("")));
                    }
                }
                if let Some(dym) = data["did_you_mean"].as_array().filter(|a| !a.is_empty()) {
                    let sugs: Vec<String> = dym
                        .iter()
                        .map(|d| {
                            format!(
                                "{} ({}:{} d={})",
                                d["qualified_name"].as_str().unwrap_or(""),
                                d["file"].as_str().unwrap_or(""),
                                d["line"].as_u64().unwrap_or(0),
                                d["edit_distance"].as_u64().unwrap_or(0),
                            )
                        })
                        .collect();
                    lines.push(format!("> Did you mean: {}", sugs.join(", ")));
                }
                if let Some(hint) = data["hint"].as_str() {
                    lines.push(format!("> {hint}"));
                }
            }
            append_evidence_footer(&mut lines, tool, data);
            lines.join("\n")
        }
        "srcproof_snapshot_status" => {
            lines.push(format!(
                "# srcproof status langs={} stats={}",
                data["languages"], data["stats"]
            ));
            if let Some(ad) = data["adapters"].as_array() {
                for a in ad {
                    lines.push(format!(
                        "- adapter={} tier={} files={} notes={}",
                        a["adapter_id"].as_str().unwrap_or(""),
                        a["tier"].as_str().unwrap_or(""),
                        a["files_analyzed"].as_u64().unwrap_or(0),
                        a["notes"]
                    ));
                }
            }
            lines.push(format!("# cache {}", data["cache"]));
            lines.join("\n")
        }
        "srcproof_slice" => {
            let a = &data["anchor"];
            lines.push(format!(
                "# slice {} depth={} anchor={}:{} ({}) vars={} pdg={}",
                data["direction"].as_str().unwrap_or("backward"),
                data["interprocedural_depth"].as_u64().unwrap_or(1),
                a["file"].as_str().unwrap_or(""),
                a["line"].as_u64().unwrap_or(1),
                a["symbol"].as_str().unwrap_or(""),
                data["tracked_vars"],
                data["pdg_stats"],
            ));
            let mut cur_hdr = String::new();
            if let Some(arr) = data["slice_lines"].as_array() {
                for e in arr {
                    let hdr = format!(
                        "## {} :: {} (hop {})",
                        e["file"].as_str().unwrap_or(""),
                        e["symbol"].as_str().unwrap_or(""),
                        e["hop"].as_u64().unwrap_or(0)
                    );
                    if hdr != cur_hdr {
                        lines.push(hdr.clone());
                        cur_hdr = hdr;
                    }
                    lines.push(format!(
                        "L{} [{}] {}",
                        e["line"].as_u64().unwrap_or(0),
                        e["reason"].as_str().unwrap_or(""),
                        e["text"].as_str().unwrap_or("")
                    ));
                }
            }
            lines.join("\n")
        }
        "srcproof_chop" => {
            let src = &data["source"];
            let sink = &data["sink"];
            lines.push(format!(
                "# chop connected={} source={}@{}:{} -> sink={}@{}:{}",
                data["connected"].as_bool().unwrap_or(false),
                src["symbol"].as_str().unwrap_or(""),
                src["file"].as_str().unwrap_or(""),
                src["line"].as_u64().unwrap_or(0),
                sink["symbol"].as_str().unwrap_or(""),
                sink["file"].as_str().unwrap_or(""),
                sink["line"].as_u64().unwrap_or(0),
            ));
            if let Some(chains) = data["call_chains"].as_array() {
                if !chains.is_empty() {
                    lines.push("## call_chains".to_string());
                    for c in chains {
                        if let Some(items) = c.as_array() {
                            let s: Vec<&str> = items.iter().filter_map(|v| v.as_str()).collect();
                            lines.push(format!("- {}", s.join(" -> ")));
                        }
                    }
                }
            }
            if let Some(ebs) = data["execution_boundaries_on_path"].as_array() {
                if !ebs.is_empty() {
                    lines.push("## execution_boundaries_on_path".to_string());
                    for eb in ebs {
                        lines.push(format!(
                            "- [{}] {} @ {}:{} — {}",
                            eb["kind"].as_str().unwrap_or(""),
                            eb["callable_name"].as_str().unwrap_or(""),
                            eb["file"].as_str().unwrap_or(""),
                            eb["line"].as_u64().unwrap_or(0),
                            eb["detail"].as_str().unwrap_or("")
                        ));
                    }
                }
            }
            let mut cur_hdr = String::new();
            if let Some(arr) = data["chop_lines"].as_array() {
                for e in arr {
                    let hdr = format!(
                        "## {} :: {} (hop {})",
                        e["file"].as_str().unwrap_or(""),
                        e["symbol"].as_str().unwrap_or(""),
                        e["hop"].as_u64().unwrap_or(0)
                    );
                    if hdr != cur_hdr {
                        lines.push(hdr.clone());
                        cur_hdr = hdr;
                    }
                    lines.push(format!(
                        "L{} [{}] {}",
                        e["line"].as_u64().unwrap_or(0),
                        e["reason"].as_str().unwrap_or(""),
                        e["text"].as_str().unwrap_or("")
                    ));
                }
            }
            lines.join("\n")
        }
        "srcproof_cross_repo" => {
            lines.push(format!(
                "# cross_repo client_calls={} server_endpoints={} linked={} breaking={}",
                data["client_http_calls_total"].as_u64().unwrap_or(0),
                data["server_http_endpoints_total"].as_u64().unwrap_or(0),
                data["linked_contracts_total"].as_u64().unwrap_or(0),
                data["breaking_impacts"].as_array().map(|a| a.len()).unwrap_or(0),
            ));
            if let Some(arr) = data["breaking_impacts"].as_array() {
                if !arr.is_empty() {
                    lines.push(format!("## BREAKING_CROSS_REPO_IMPACTS ({})", arr.len()));
                    for b in arr.iter().take(15) {
                        lines.push(format!(
                            "- [{} / {}] server {} ({}: {} -> {}) BREAKS client {}@{}:{} ({})",
                            b["severity"].as_str().unwrap_or(""),
                            b["server_change_kind"].as_str().unwrap_or(""),
                            b["server_symbol"].as_str().unwrap_or(""),
                            b["server_file"].as_str().unwrap_or(""),
                            b["before"].as_str().unwrap_or(""),
                            b["after"].as_str().unwrap_or(""),
                            b["affected_client_symbol"].as_str().unwrap_or(""),
                            b["affected_client_file"].as_str().unwrap_or(""),
                            b["affected_client_line"].as_u64().unwrap_or(0),
                            b["affected_client_route"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(arr) = data["linked_contracts"].as_array() {
                if !arr.is_empty() {
                    lines.push(format!("## linked_contracts ({})", arr.len()));
                    for c in arr.iter().take(25) {
                        lines.push(format!(
                            "- {} {} :: {}@{}:{} -> {}@{}:{} guards={}",
                            c["method"].as_str().unwrap_or(""),
                            c["normalized_route"].as_str().unwrap_or(""),
                            c["client_symbol"].as_str().unwrap_or(""),
                            c["client_file"].as_str().unwrap_or(""),
                            c["client_line"].as_u64().unwrap_or(0),
                            c["server_symbol"].as_str().unwrap_or(""),
                            c["server_file"].as_str().unwrap_or(""),
                            c["server_line"].as_u64().unwrap_or(0),
                            c["server_guards"],
                        ));
                    }
                }
            }
            if let Some(arr) = data["unmatched_client_calls"].as_array() {
                if !arr.is_empty() {
                    lines.push(format!("## unmatched_client_calls ({})", arr.len()));
                    for u in arr.iter().take(10) {
                        lines.push(format!(
                            "- {} {} @ {}:{}",
                            u["method"].as_str().unwrap_or(""),
                            u["route"].as_str().unwrap_or(""),
                            u["file"].as_str().unwrap_or(""),
                            u["line"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            }
            lines.join("\n")
        }
        "srcproof_review_pack" => {
            if let Some(note) = data["snapshot_note"].as_str() {
                lines.push(format!("# note: {note}"));
            }
            let mf = &data["review_manifest"];
            if let Some(tid) = data["evidence_token"]["token_id"].as_str() {
                lines.push(format!(
                    "# evidence_token={} critical={} warnings={}",
                    tid,
                    data["evidence_token"]["critical_count"].as_u64().unwrap_or(0),
                    data["evidence_token"]["warning_count"].as_u64().unwrap_or(0),
                ));
            }
            let prod_total = mf["production_files_count"].as_u64().unwrap_or(0);
            let prod_ex = mf["production_existing_files_count"].as_u64().unwrap_or(prod_total);
            let prod_del = mf["production_deleted_files_count"].as_u64().unwrap_or(0);
            let prod_str = if prod_del > 0 {
                format!("{prod_total} [{prod_ex} mod/add + {prod_del} del]")
            } else {
                format!("{prod_total}")
            };
            lines.push(format!(
                "# review_pack (read_only=true, rust-native) diff={} files={} (prod={}, test={}, other={}, deleted_code={}) prod_callables={} (checked_top={}) sec_filter_rules={}",
                data["diff_range"],
                mf["total_changed_files"].as_u64().unwrap_or(0),
                prod_str,
                mf["test_files_count"].as_u64().unwrap_or(0),
                mf["other_files_count"].as_u64().unwrap_or(0),
                mf["deleted_code_files_count"].as_u64().unwrap_or(0),
                mf["changed_prod_callables_total"].as_u64().unwrap_or(0),
                mf["candidates_checked_for_test_proof"].as_u64().unwrap_or(0),
                data["security_filter_rules_count"].as_u64().unwrap_or(0),
            ));
            if let Some(sfs) = data["semantic_diff"]["findings"].as_array() {
                if !sfs.is_empty() {
                    lines.push(format!(
                        "## semantic_diff_alerts ({} findings across {} compared files)",
                        sfs.len(),
                        data["semantic_diff"]["files_compared"].as_u64().unwrap_or(0),
                    ));
                    for f in sfs.iter().take(10) {
                        lines.push(format!(
                            "- [{} / {}] {} @ {}:{} ({} -> {})",
                            f["severity"].as_str().unwrap_or(""),
                            f["kind"].as_str().unwrap_or(""),
                            f["symbol"].as_str().unwrap_or(""),
                            f["file"].as_str().unwrap_or(""),
                            f["line"].as_u64().unwrap_or(0),
                            f["before"].as_str().unwrap_or(""),
                            f["after"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(tfs) = data["taint_analysis"]["findings"].as_array() {
                if !tfs.is_empty() {
                    lines.push(format!(
                        "## taint_flows ({} unsanitized source->sink flows; sources={} sinks={} sanitizers={})",
                        data["taint_analysis"]["findings_total"].as_u64().unwrap_or(tfs.len() as u64),
                        data["taint_analysis"]["sources_scanned"].as_u64().unwrap_or(0),
                        data["taint_analysis"]["sinks_scanned"].as_u64().unwrap_or(0),
                        data["taint_analysis"]["sanitizers_detected"].as_u64().unwrap_or(0),
                    ));
                    for tf in tfs.iter().take(6) {
                        lines.push(format!(
                            "- [{} / {}] {} -> {} @ {}:{} | `{}`",
                            tf["severity"].as_str().unwrap_or(""),
                            tf["sink_kind"].as_str().unwrap_or(""),
                            tf["source_symbol"].as_str().unwrap_or(""),
                            tf["sink_symbol"].as_str().unwrap_or(""),
                            tf["sink_file"].as_str().unwrap_or(""),
                            tf["sink_line"].as_u64().unwrap_or(0),
                            tf["sink_code"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(pvs) = data["policy"]["violations"].as_array() {
                if !pvs.is_empty() {
                    lines.push(format!(
                        "## policy_violations ({} errors, {} warnings across {} rules)",
                        data["policy"]["errors_count"].as_u64().unwrap_or(0),
                        data["policy"]["warnings_count"].as_u64().unwrap_or(0),
                        data["policy"]["rules_evaluated"].as_u64().unwrap_or(0),
                    ));
                    for pv in pvs.iter().take(6) {
                        lines.push(format!(
                            "- [{} / {}] {}:{} — {}",
                            pv["severity"].as_str().unwrap_or(""),
                            pv["rule_id"].as_str().unwrap_or(""),
                            pv["file"].as_str().unwrap_or(""),
                            pv["line"].as_u64().unwrap_or(0),
                            pv["detail"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(hr) = mf["high_risk_non_code_files"].as_array() {
                if !hr.is_empty() {
                    lines.push(format!("## high_risk_non_code_files ({})", hr.len()));
                    for item in hr.iter().take(6) {
                        lines.push(format!(
                            "- [{}] {}",
                            item["category"].as_str().unwrap_or(""),
                            item["file"].as_str().unwrap_or("")
                        ));
                    }
                }
            }
            if let Some(ung) = data["unguarded_http_endpoints"].as_array() {
                if !ung.is_empty() {
                    lines.push(format!("## unguarded_http_endpoints ({} NO_AUTH_FOUND across controller/filter/service)", ung.len()));
                    for ep in ung.iter().take(8) {
                        let rate = ep["module_guard_rate"]
                            .as_str()
                            .map(|r| format!(" [module_guarded={r}]"))
                            .unwrap_or_default();
                        lines.push(format!(
                            "- [NO_AUTH_FOUND] {} {} -> {} @ {}:{}{}",
                            ep["method"].as_str().unwrap_or(""),
                            ep["route"].as_str().unwrap_or(""),
                            ep["symbol"].as_str().unwrap_or(""),
                            ep["file"].as_str().unwrap_or(""),
                            ep["line"].as_u64().unwrap_or(0),
                            rate,
                        ));
                    }
                }
            }
            if let Some(sg) = data["service_guarded_http_endpoints"].as_array() {
                if !sg.is_empty() {
                    lines.push(format!("## service_guarded_http_endpoints ({} protected in service layer via Datalog)", sg.len()));
                    for ep in sg.iter().take(5) {
                        lines.push(format!(
                            "- [SERVICE_GUARDED: {} ({}h)] {} {} -> {} @ {}:{}",
                            ep["service_guard"].as_str().unwrap_or(""),
                            ep["hops"].as_u64().unwrap_or(1),
                            ep["method"].as_str().unwrap_or(""),
                            ep["route"].as_str().unwrap_or(""),
                            ep["symbol"].as_str().unwrap_or(""),
                            ep["file"].as_str().unwrap_or(""),
                            ep["line"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            }
            if let Some(ebs) = data["execution_boundaries"].as_array() {
                if !ebs.is_empty() {
                    lines.push(format!("## execution_boundaries ({})", ebs.len()));
                    for eb in ebs.iter().take(6) {
                        lines.push(format!(
                            "- [{}] {} @ {}:{} — {}",
                            eb["kind"].as_str().unwrap_or(""),
                            eb["callable_name"].as_str().unwrap_or(""),
                            eb["file"].as_str().unwrap_or(""),
                            eb["line"].as_u64().unwrap_or(0),
                            eb["detail"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(sqls) = data["sql_schema_and_permission_impact"].as_array() {
                let linked: Vec<&Value> = sqls
                    .iter()
                    .filter(|s| {
                        s["linked_entities"].as_array().map(|a| !a.is_empty()).unwrap_or(false)
                            || s["linked_guards_or_endpoints"].as_array().map(|a| !a.is_empty()).unwrap_or(false)
                            || s["categories"].as_array().map(|a| a.iter().any(|c| c.as_str() == Some("permission_or_route_revocation"))).unwrap_or(false)
                    })
                    .collect();
                if !linked.is_empty() {
                    lines.push(format!("## sql_schema_and_permission_impact ({} linked of {} sql files)", linked.len(), sqls.len()));
                    for s in linked.iter().take(6) {
                        let cats: Vec<&str> = s["categories"].as_array().map(|a| a.iter().filter_map(|v| v.as_str()).collect()).unwrap_or_default();
                        let ents: Vec<String> = s["linked_entities"]
                            .as_array()
                            .map(|a| a.iter().take(3).map(|e| format!("{}({})", e["entity"].as_str().unwrap_or(""), e["table"].as_str().unwrap_or(""))).collect())
                            .unwrap_or_default();
                        let gds: Vec<String> = s["linked_guards_or_endpoints"]
                            .as_array()
                            .map(|a| a.iter().take(4).map(|g| format!("{}[{}]", g["symbol"].as_str().unwrap_or(""), g["matched_token"].as_str().unwrap_or(""))).collect())
                            .unwrap_or_default();
                        let toks: Vec<&str> = s["permission_or_route_tokens"]
                            .as_array()
                            .map(|a| a.iter().take(4).filter_map(|v| v.as_str()).collect())
                            .unwrap_or_default();
                        let mut parts = Vec::new();
                        if !ents.is_empty() { parts.push(format!("entities=[{}]", ents.join(", "))); }
                        if !gds.is_empty() { parts.push(format!("guards/routes=[{}]", gds.join(", "))); }
                        else if !toks.is_empty() { parts.push(format!("tokens=[{}]", toks.join(", "))); }
                        lines.push(format!("- {} ({}) {}", s["sql_file"].as_str().unwrap_or(""), cats.join(","), parts.join(" ")));
                    }
                }
            }
            if let Some(ranked) = data["risk_ranked_symbols"].as_array() {
                if !ranked.is_empty() {
                    lines.push(format!("## risk_ranked_symbols (top {} of {})", ranked.len().min(10), ranked.len()));
                    for r in ranked.iter().take(10) {
                        let rs: Vec<&str> = r["risk_reasons"].as_array().map(|a| a.iter().filter_map(|v| v.as_str()).collect()).unwrap_or_default();
                        lines.push(format!(
                            "- {} @ {}:{} proof={} callers={} reasons=[{}]",
                            r["symbol"].as_str().unwrap_or(""),
                            r["file"].as_str().unwrap_or(""),
                            r["lines"][0].as_u64().unwrap_or(0),
                            r["proof_status"].as_str().unwrap_or(""),
                            r["prod_callers"].as_u64().unwrap_or(0),
                            rs.join(", "),
                        ));
                    }
                }
            }
            if let Some(seams) = data["test_seam_maps"].as_array() {
                if !seams.is_empty() {
                    lines.push(format!("## test_seam_maps ({})", seams.len()));
                    for sm in seams.iter().take(3) {
                        let tag = if sm["has_end_to_end_real_path"].as_bool().unwrap_or(false) { "[E2E_REAL]" } else { "[SEAM_GAP]" };
                        lines.push(format!("- {tag} {}", sm["rendered_chain"].as_str().unwrap_or("")));
                        if let Some(c) = sm["caution"].as_str() {
                            lines.push(format!("  ! {c}"));
                        }
                    }
                }
            }
            if let Some(aw) = data["assertion_warnings"].as_array() {
                if !aw.is_empty() {
                    lines.push(format!("## assertion_warnings ({})", aw.len()));
                    for a in aw.iter().take(6) {
                        lines.push(format!(
                            "- [{}] {} @ {}:{} (asserts={}, verify={})",
                            a["classification"].as_str().unwrap_or(""),
                            a["test_name"].as_str().unwrap_or(""),
                            a["file"].as_str().unwrap_or(""),
                            a["line"].as_u64().unwrap_or(0),
                            a["real_assert_count"].as_u64().unwrap_or(0),
                            a["mock_verify_count"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            }
            if data["runtime_coverage"]["available"].as_bool().unwrap_or(false) {
                let cov = &data["runtime_coverage"];
                lines.push(format!(
                    "## runtime_coverage ({}{}) changed_lines={}/{} ({}%)",
                    cov["source"].as_str().unwrap_or(""),
                    if cov["stale"].as_bool().unwrap_or(false) { " STALE" } else { "" },
                    cov["changed_lines_covered"].as_u64().unwrap_or(0),
                    cov["changed_lines_covered"].as_u64().unwrap_or(0) + cov["changed_lines_uncovered"].as_u64().unwrap_or(0),
                    cov["changed_lines_coverage_pct"],
                ));
            }
            if let Some(fl) = data["theater_flags"].as_array() {
                if !fl.is_empty() {
                    lines.push(format!("## theater_flags ({})", fl.len()));
                    for f in fl.iter().take(5) {
                        lines.push(format!(
                            "- [{}] {} @ {}",
                            f["proof_status"].as_str().unwrap_or(""),
                            f["symbol"].as_str().unwrap_or(""),
                            f["file"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            if let Some(unres) = data["blind_spots"]["unresolved_calls"].as_array() {
                lines.push(format!("## blind_spots unresolved={}", unres.len()));
                for u in unres.iter().take(5) {
                    lines.push(format!(
                        "- {}:{} {} ({})",
                        u["file"].as_str().unwrap_or(""),
                        u["line"].as_u64().unwrap_or(0),
                        u["callee_text"].as_str().unwrap_or(""),
                        u["reason"].as_str().unwrap_or(""),
                    ));
                }
            }
            if let Some(hunks) = data["hotspot_diff_hunks"].as_array() {
                if !hunks.is_empty() {
                    let cur_chars: usize = lines.iter().map(|s| s.len() + 1).sum();
                    if cur_chars < 17_000 {
                        let mut budget = 18_500usize.saturating_sub(cur_chars);
                        lines.push(format!("## hotspot_diff_hunks (top {})", hunks.len()));
                        for h in hunks {
                            let f = h["file"].as_str().unwrap_or("");
                            let d = h["diff"].as_str().unwrap_or("");
                            if d.is_empty() || budget < 200 {
                                break;
                            }
                            let clip = if d.len() > budget {
                                &d[..d.floor_char_boundary(budget)]
                            } else {
                                d
                            };
                            lines.push(format!("### {f}\n{clip}"));
                            budget = budget.saturating_sub(clip.len() + f.len() + 6);
                        }
                    }
                }
            }
            if let Some(slices) = data["key_slices"].as_array() {
                if !slices.is_empty() {
                    lines.push("## key_slices".to_string());
                    for sl in slices {
                        lines.push(format!(
                            "### {}::{} (anchor L{})",
                            sl["file"].as_str().unwrap_or(""),
                            sl["symbol"].as_str().unwrap_or(""),
                            sl["anchor_line"].as_u64().unwrap_or(0),
                        ));
                        if let Some(sl_lines) = sl["lines"].as_array() {
                            for l in sl_lines.iter().take(15) {
                                lines.push(format!(
                                    "  {}:L{} [{}] {}",
                                    l["file"].as_str().unwrap_or(""),
                                    l["line"].as_u64().unwrap_or(0),
                                    l["reason"].as_str().unwrap_or(""),
                                    l["text"].as_str().unwrap_or(""),
                                ));
                            }
                        }
                    }
                }
            }
            lines.join("\n")
        }
        "srcproof_evidence_pack" => {
            let ca = &data["change_accounting"];
            lines.push(format!(
                "# evidence diff={} changed_files={} (prod={}, test={}) prod_callables={}",
                data["diff_range"],
                ca["total_changed_files"].as_u64().unwrap_or(0),
                ca["production_files_count"].as_u64().unwrap_or(0),
                ca["test_files_count"].as_u64().unwrap_or(0),
                ca["changed_prod_callables"].as_u64().unwrap_or(0),
            ));
            lines.push(format!("## test_proof {}", data["test_proof_summary"]));
            if let Some(seams) = data["test_seam_maps"].as_array() {
                if !seams.is_empty() {
                    lines.push(format!("## test_seam_maps ({})", seams.len()));
                    for sm in seams.iter().take(5) {
                        let tag = if sm["has_end_to_end_real_path"].as_bool().unwrap_or(false) { "[E2E_REAL]" } else { "[SEAM_GAP]" };
                        lines.push(format!("- {tag} {}", sm["rendered_chain"].as_str().unwrap_or("")));
                    }
                }
            }
            if let Some(aw) = data["assertion_warnings"].as_array() {
                if !aw.is_empty() {
                    lines.push(format!("## assertion_warnings ({})", aw.len()));
                    for a in aw.iter().take(6) {
                        lines.push(format!(
                            "- [{}] {} @ {}:{} (asserts={}, verify={})",
                            a["classification"].as_str().unwrap_or(""),
                            a["test_name"].as_str().unwrap_or(""),
                            a["file"].as_str().unwrap_or(""),
                            a["line"].as_u64().unwrap_or(0),
                            a["real_assert_count"].as_u64().unwrap_or(0),
                            a["mock_verify_count"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            }
            if let Some(fl) = data["theater_flags"].as_array() {
                if !fl.is_empty() {
                    lines.push(format!("## theater_or_gap_flags ({})", fl.len()));
                    for f in fl.iter().take(10) {
                        lines.push(format!(
                            "- [{}] {} @ {}",
                            f["proof_status"].as_str().unwrap_or(""),
                            f["symbol"].as_str().unwrap_or(""),
                            f["file"].as_str().unwrap_or(""),
                        ));
                    }
                }
            }
            lines.join("\n")
        }
        "srcproof_symbol_context" => {
            lines.push(format!(
                "# symbol_context query={} matches={}",
                data["query"]["symbol"].as_str().unwrap_or(""),
                data["matches_total"].as_u64().unwrap_or(0),
            ));
            if let Some(ms) = data["matches"].as_array() {
                for m in ms {
                    lines.push(format!(
                        "## {} [{}/{}] @ {}:L{}-{}",
                        m["qualified_name"].as_str().unwrap_or(""),
                        m["kind"].as_str().unwrap_or(""),
                        m["language"].as_str().unwrap_or(""),
                        m["file"].as_str().unwrap_or(""),
                        m["lines"][0].as_u64().unwrap_or(0),
                        m["lines"][1].as_u64().unwrap_or(0),
                    ));
                    if let Some(sig) = m["signature"].as_str() {
                        lines.push(format!("  sig: {sig}"));
                    }
                    if let Some(cs) = m["direct_callers"].as_array() {
                        if !cs.is_empty() {
                            lines.push(format!("  callers ({}):", cs.len()));
                            // Print production callers individually; group verbose test callers by file/class!
                            let mut prod_shown = 0usize;
                            let mut test_groups: std::collections::BTreeMap<String, Vec<(&str, &str, u64)>> =
                                std::collections::BTreeMap::new();
                            for c in cs {
                                let kind = c["kind"].as_str().unwrap_or("");
                                let conf = c["confidence"].as_str().unwrap_or("");
                                let sym = c["symbol"].as_str().unwrap_or("");
                                let file = c["file"].as_str().unwrap_or("");
                                let ln = c["line"].as_u64().unwrap_or(0);
                                if kind == "test" {
                                    test_groups
                                        .entry(file.to_string())
                                        .or_default()
                                        .push((conf, sym, ln));
                                } else if prod_shown < 10 {
                                    lines.push(format!("    - [{conf}/{kind}] {sym} @ {file}:{ln}"));
                                    prod_shown += 1;
                                }
                            }
                            for (tfile, entries) in test_groups.iter().take(6) {
                                if entries.len() <= 2 {
                                    for (conf, sym, ln) in entries {
                                        lines.push(format!("    - [{conf}/test] {sym} @ {tfile}:{ln}"));
                                    }
                                } else {
                                    let cls = entries[0].1.split('.').next().unwrap_or(tfile);
                                    let sample: Vec<String> = entries
                                        .iter()
                                        .take(2)
                                        .map(|(_, s, ln)| {
                                            let short = s.rsplit('.').next().unwrap_or(s);
                                            let cut: String = short.chars().take(42).collect();
                                            format!("{cut}:{ln}")
                                        })
                                        .collect();
                                    lines.push(format!(
                                        "    - [{}/test] {} ({} tests: {}, +{} more) @ {}",
                                        entries[0].0,
                                        cls,
                                        entries.len(),
                                        sample.join(", "),
                                        entries.len() - 2,
                                        tfile,
                                    ));
                                }
                            }
                        }
                    }
                    if let Some(cs) = m["direct_callees"].as_array() {
                        if !cs.is_empty() {
                            lines.push(format!("  callees (ordered by line, {}):", cs.len()));
                            for c in cs.iter().take(15) {
                                let expr = c["call_expr"]
                                    .as_str()
                                    .map(|e| format!(" | `{e}`"))
                                    .unwrap_or_default();
                                lines.push(format!(
                                    "    - L{} [{}] {} @ {}{}",
                                    c["line"].as_u64().unwrap_or(0),
                                    c["confidence"].as_str().unwrap_or(""),
                                    c["symbol"].as_str().unwrap_or(""),
                                    c["file"].as_str().unwrap_or(""),
                                    expr,
                                ));
                            }
                        }
                    }
                    if let Some(ebs) = m["execution_boundaries"].as_array() {
                        for eb in ebs {
                            lines.push(format!(
                                "  ! [{}] L{}: {}",
                                eb["kind"].as_str().unwrap_or(""),
                                eb["line"].as_u64().unwrap_or(0),
                                eb["detail"].as_str().unwrap_or(""),
                            ));
                        }
                    }
                }
            }
            lines.join("\n")
        }
        "srcproof_test_proof" => {
            lines.push(format!(
                "# test_proof checked={} summary={}",
                data["targets_checked"].as_u64().unwrap_or(0),
                serde_json::to_string(&data["summary"]).unwrap_or_default(),
            ));
            if let Some(ps) = data["proofs"].as_array() {
                for p in ps {
                    lines.push(format!(
                        "## {} [{}] @ {}:L{}-{}",
                        p["symbol"].as_str().unwrap_or(""),
                        p["proof_status"].as_str().unwrap_or(""),
                        p["file"].as_str().unwrap_or(""),
                        p["lines"][0].as_u64().unwrap_or(0),
                        p["lines"][1].as_u64().unwrap_or(0),
                    ));
                    if let Some(dt) = p["direct_real_tests"].as_array() {
                        for t in dt.iter().take(6) {
                            lines.push(format!(
                                "  - direct [{} / {}] {} @ {}:{}",
                                t["confidence"].as_str().unwrap_or(""),
                                t["assertion_kind"].as_str().unwrap_or(""),
                                t["test"].as_str().unwrap_or(""),
                                t["file"].as_str().unwrap_or(""),
                                t["line"].as_u64().unwrap_or(0),
                            ));
                        }
                    }
                    if let Some(tt) = p["transitive_real_tests"].as_array() {
                        for t in tt.iter().take(5) {
                            lines.push(format!(
                                "  - transitive [hop={} / {}] {} @ {}:{}",
                                t["hops"].as_u64().unwrap_or(0),
                                t["assertion_kind"].as_str().unwrap_or(""),
                                t["test"].as_str().unwrap_or(""),
                                t["file"].as_str().unwrap_or(""),
                                t["line"].as_u64().unwrap_or(0),
                            ));
                        }
                    }
                    if let Some(mt) = p["mocked_out_in_tests"].as_array() {
                        for m in mt.iter().take(5) {
                            lines.push(format!(
                                "  - mocked_out [{}] {} @ {}:{}",
                                m["mechanism"].as_str().unwrap_or(""),
                                m["target_name"].as_str().unwrap_or(""),
                                m["test_file"].as_str().unwrap_or(""),
                                m["line"].as_u64().unwrap_or(0),
                            ));
                        }
                    }
                }
            }
            lines.join("\n")
        }
        "srcproof_taint" => {
            lines.push(format!(
                "# taint sources={} sinks={} sanitizers={} findings={}",
                data["sources_scanned"].as_u64().unwrap_or(0),
                data["sinks_scanned"].as_u64().unwrap_or(0),
                data["sanitizers_detected"].as_u64().unwrap_or(0),
                data["findings_total"].as_u64().unwrap_or(0),
            ));
            if let Some(tid) = data["evidence_token"]["token_id"].as_str() {
                lines.push(format!("# evidence_token={tid}"));
            }
            if let Some(fs) = data["findings"].as_array() {
                for f in fs.iter().take(20) {
                    let wp: Vec<&str> = f["witness_path"]
                        .as_array()
                        .map(|a| a.iter().filter_map(|v| v.as_str()).collect())
                        .unwrap_or_default();
                    lines.push(format!(
                        "- [{} / {}] ({}h) {} @ {}:{} | path: {} | code: `{}`",
                        f["severity"].as_str().unwrap_or(""),
                        f["sink_kind"].as_str().unwrap_or(""),
                        f["hops"].as_u64().unwrap_or(0),
                        f["sink_symbol"].as_str().unwrap_or(""),
                        f["sink_file"].as_str().unwrap_or(""),
                        f["sink_line"].as_u64().unwrap_or(0),
                        wp.join(" -> "),
                        f["sink_code"].as_str().unwrap_or(""),
                    ));
                }
            }
            lines.join("\n")
        }
        "srcproof_gate" => {
            lines.push(format!(
                "# sentinel_gate verdict={} stage={} strict={} mode={} gate_token={}",
                data["verdict"].as_str().unwrap_or(""),
                data["stage"].as_str().unwrap_or(""),
                data["strict"].as_bool().unwrap_or(false),
                data["token_mode"].as_str().unwrap_or(""),
                data["gate_token"].as_str().unwrap_or("<BLOCKED>"),
            ));
            if let Some(vts) = data["verified_tokens"].as_array() {
                if !vts.is_empty() {
                    lines.push(format!("## verified_tokens ({})", vts.len()));
                    for t in vts {
                        lines.push(format!(
                            "- [{}] {} ({}) crit={} warn={}",
                            t["status"].as_str().unwrap_or(""),
                            t["token_id"].as_str().unwrap_or(""),
                            t["tool"].as_str().unwrap_or(""),
                            t["critical_count"].as_u64().unwrap_or(0),
                            t["warning_count"].as_u64().unwrap_or(0),
                        ));
                    }
                }
            }
            if let Some(bs) = data["blockers"].as_array() {
                if !bs.is_empty() {
                    lines.push(format!("## blockers ({})", bs.len()));
                    for b in bs {
                        lines.push(format!("- BLOCK: {}", b.as_str().unwrap_or("")));
                    }
                }
            }
            if let Some(ws) = data["warnings"].as_array() {
                if !ws.is_empty() {
                    lines.push(format!("## warnings ({})", ws.len()));
                    for w in ws {
                        lines.push(format!("- WARN: {}", w.as_str().unwrap_or("")));
                    }
                }
            }
            lines.join("\n")
        }
        _ => serde_json::to_string_pretty(data).unwrap_or_else(|_| "{}".to_string()),
    };
    if matches!(
        tool,
        "srcproof_review_pack"
            | "srcproof_preflight_pack"
            | "srcproof_evidence_pack"
            | "srcproof_taint"
            | "srcproof_slice"
            | "srcproof_chop"
            | "srcproof_symbol_context"
            | "srcproof_test_proof"
            | "srcproof_gate"
    ) {
        let mut footer = Vec::new();
        append_evidence_footer(&mut footer, tool, data);
        if !footer.is_empty() {
            return format!("{rendered}\n{}", footer.join("\n"));
        }
    }
    rendered
}
