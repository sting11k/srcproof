use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::TempDir;

fn srcproof_bin() -> &'static str {
    env!("CARGO_BIN_EXE_srcproof")
}

fn run_srcproof_json(cache_dir: &Path, args: &[&str]) -> Value {
    let out = Command::new(srcproof_bin())
        .args(args)
        .env("SRCPROOF_CACHE_DIR", cache_dir)
        .output()
        .expect("failed to execute srcproof binary");
    assert!(
        out.status.success(),
        "srcproof {:?} failed (code {:?}):\nSTDOUT: {}\nSTDERR: {}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON from srcproof {:?}: {e}\nRAW:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout)
        )
    })
}

fn git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .current_dir(dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "srcproof-test")
        .env("GIT_AUTHOR_EMAIL", "srcproof@test.local")
        .env("GIT_COMMITTER_NAME", "srcproof-test")
        .env("GIT_COMMITTER_EMAIL", "srcproof@test.local")
        .output()
        .expect("git failed");
    assert!(
        st.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&st.stderr)
    );
}

fn write_rel(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

// =========================================================================
// 1. Java + ascent! Datalog + SecurityFilterChain + SQL AST + Test Seam Map
//    + Assertion Reality + JaCoCo Runtime Coverage + HRB Slicing & Chopping
// =========================================================================
#[test]
fn test_java_datalog_security_sql_seam_slice_chop_and_coverage() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let root = repo.path();

    git(root, &["init", "-b", "main"]);

    // Spring SecurityFilterChain config protecting `/api/v1/admin/**`
    write_rel(
        root,
        "src/main/java/com/acme/SecurityConfig.java",
        r#"
package com.acme;
import org.springframework.context.annotation.Bean;
import org.springframework.security.web.SecurityFilterChain;
import org.springframework.security.config.annotation.web.builders.HttpSecurity;

public class SecurityConfig {
    @Bean
    public SecurityFilterChain filterChain(HttpSecurity http) throws Exception {
        http.authorizeHttpRequests(auth -> auth
            .requestMatchers("/api/v1/public/**").permitAll()
            .requestMatchers("/api/v1/admin/**").hasRole("ADMIN")
            .anyRequest().authenticated()
        );
        return http.build();
    }
}
"#,
    );

    // JPA Entity linked to SQL migration table `org_permission`
    write_rel(
        root,
        "src/main/java/com/acme/OrgPermissionEntity.java",
        r#"
package com.acme;
import jakarta.persistence.Entity;
import jakarta.persistence.Table;

@Entity
@Table(name = "org_permission")
public class OrgPermissionEntity {
    public String code;
    public String scope;
}
"#,
    );

    // Controller with guarded, SecurityFilterChain-protected, and unguarded endpoints
    write_rel(
        root,
        "src/main/java/com/acme/OrderController.java",
        r#"
package com.acme;
import org.springframework.web.bind.annotation.*;
import org.springframework.security.access.prepost.PreAuthorize;

@RestController
@RequestMapping("/api/v1")
public class OrderController {
    private final OrderService orderService;
    public OrderController(OrderService orderService) { this.orderService = orderService; }

    @PreAuthorize("hasAuthority('ORDER_APPROVE')")
    @PostMapping("/orders/approve")
    public String approve(String id) {
        return orderService.approveOrder(id);
    }

    @GetMapping("/admin/audit")
    public String adminAudit() {
        return "ok";
    }

    @PostMapping("/orders/unguarded")
    public String unguarded(String id) {
        return orderService.approveOrder(id);
    }
}
"#,
    );

    // Multi-hop service:
    //  - `approveOrder` (@Transactional) -> `helperStep` -> `sinkSwallow` (catches Exception without rethrow!)
    //    MUST trigger transitive `tx_swallowed_exception` via ascent! Datalog (2-hop)!
    //  - `approveIsolated` (@Transactional) -> `isolatedRequiresNew` (@Transactional(REQUIRES_NEW)) -> `sinkSwallow`
    //    MUST NOT trigger `tx_swallowed_exception` on `approveIsolated` because REQUIRES_NEW isolates the TX!
    //  - `selfInvokeBug` (non-tx) -> `this.txSelfMethod()` (@Transactional) -> MUST trigger `tx_or_async_self_invocation`!
    //  - `notSelfInvokeBug` (@Transactional) -> `this.txSelfMethod()` -> MUST NOT trigger `tx_or_async_self_invocation`!
    write_rel(
        root,
        "src/main/java/com/acme/OrderService.java",
        r#"
package com.acme;
import org.springframework.transaction.annotation.Transactional;
import org.springframework.transaction.annotation.Propagation;

public class OrderService {
    private final AuditSink auditSink;
    public OrderService(AuditSink auditSink) { this.auditSink = auditSink; }

    @Transactional
    public String approveOrder(String orderId) {
        OrderCtx ctx = new OrderCtx();
        ctx.id = orderId;
        ctx.unrelated = "noise";
        String res = helperStep(ctx.id);
        return res;
    }

    public String helperStep(String id) {
        auditSink.recordAudit(id);
        return "APPROVED:" + id;
    }

    @Transactional
    public void approveIsolated(String id) {
        isolatedRequiresNew(id);
    }

    @Transactional(propagation = Propagation.REQUIRES_NEW)
    public void isolatedRequiresNew(String id) {
        auditSink.recordAudit(id);
    }

    public void selfInvokeBug(String id) {
        this.txSelfMethod(id);
    }

    @Transactional
    public void alreadyTxCaller(String id) {
        this.txSelfMethod(id);
    }

    @Transactional
    public void txSelfMethod(String id) {
        System.out.println(id);
    }
}
"#,
    );

    write_rel(
        root,
        "src/main/java/com/acme/AuditSink.java",
        r#"
package com.acme;
public class AuditSink {
    public void recordAudit(String id) {
        try {
            persist(id);
        } catch (Exception e) {
            System.err.println("swallowed: " + e.getMessage());
        }
    }
    private void persist(String id) {
        if (id == null) {
            throw new IllegalArgumentException("null id");
        }
        System.out.println("persisted " + id);
    }
}
"#,
    );

    // SQL Migration touching `org_permission` and `ORDER_APPROVE` via PostgreSQL DELETE ... USING
    write_rel(
        root,
        "src/main/resources/db/migration/V20261210__revoke_order_approve.sql",
        r#"
DELETE FROM org_permission p
USING role_permission rp
WHERE p.id = rp.permission_id
  AND p.code = 'ORDER_APPROVE';
"#,
    );

    // Unit test with Mockito mock cut on AuditSink AND mock_verify_only assertion warning!
    write_rel(
        root,
        "src/test/java/com/acme/OrderServiceTest.java",
        r#"
package com.acme;
import org.junit.jupiter.api.Test;
import org.mockito.Mockito;
import static org.mockito.Mockito.verify;

public class OrderServiceTest {
    @Test
    void approvesOrderWithMockedSink() {
        AuditSink sink = Mockito.mock(AuditSink.class);
        OrderService svc = new OrderService(sink);
        svc.approveOrder("ORD-1");
        verify(sink).recordAudit("ORD-1");
    }
}
"#,
    );

    // JaCoCo runtime coverage XML report (read-only artifact overlay)
    write_rel(
        root,
        "target/site/jacoco/jacoco.xml",
        r#"<?xml version="1.0" encoding="UTF-8"?>
<report name="acme">
  <package name="com/acme">
    <sourcefile name="OrderService.java">
      <line nr="11" mi="0" ci="3" mb="0" cb="0"/>
      <line nr="12" mi="0" ci="2" mb="0" cb="0"/>
      <line nr="15" mi="4" ci="0" mb="0" cb="0"/>
    </sourcefile>
  </package>
</report>
"#,
    );

    git(root, &["add", "."]);
    git(root, &["commit", "-m", "initial commit"]);

    // Make a second commit modifying OrderService + SQL migration so diff-based packs have real hunks
    let updated_svc = fs::read_to_string(root.join("src/main/java/com/acme/OrderService.java"))
        .unwrap()
        .replace("APPROVED:", "APPROVED_V2:");
    write_rel(root, "src/main/java/com/acme/OrderService.java", &updated_svc);
    git(root, &["add", "."]);
    git(root, &["commit", "-m", "v2 approve"]);

    let root_s = root.to_str().unwrap();

    // 1. Cold status + Warm Git Fast-Path check
    let st_cold = run_srcproof_json(cache.path(), &["status", "--root", root_s]);
    assert_eq!(st_cold["cache"]["snapshot_hit"], json!(false));
    assert!(st_cold["stats"]["security_rules"].as_u64().unwrap() >= 2, "SecurityFilterChain rules missing: {st_cold}");

    let st_warm = run_srcproof_json(cache.path(), &["status", "--root", root_s]);
    assert_eq!(st_warm["cache"]["snapshot_hit"], json!(true));
    assert_eq!(st_warm["cache"]["git_fast_path"], json!(true));

    // 2. Datalog exactness: multi-hop tx_swallowed_exception + REQUIRES_NEW isolation + true self-invocation
    let sym_approve = run_srcproof_json(
        cache.path(),
        &["symbol-context", "--root", root_s, "--symbol", "OrderService.approveOrder"],
    );
    let eb_approve = sym_approve["matches"][0]["execution_boundaries"].as_array().unwrap();
    assert!(
        eb_approve.iter().any(|b| b["kind"] == "tx_swallowed_exception"),
        "expected 2-hop transitive tx_swallowed_exception on OrderService.approveOrder: {eb_approve:?}"
    );

    let sym_iso = run_srcproof_json(
        cache.path(),
        &["symbol-context", "--root", root_s, "--symbol", "OrderService.approveIsolated"],
    );
    let eb_iso = sym_iso["matches"][0]["execution_boundaries"].as_array().unwrap();
    assert!(
        !eb_iso.iter().any(|b| b["kind"] == "tx_swallowed_exception"),
        "REQUIRES_NEW should isolate approveIsolated from downstream swallow: {eb_iso:?}"
    );

    let sym_self = run_srcproof_json(
        cache.path(),
        &["symbol-context", "--root", root_s, "--symbol", "OrderService.selfInvokeBug"],
    );
    assert!(
        sym_self["matches"][0]["execution_boundaries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["kind"] == "tx_or_async_self_invocation"),
        "non-tx calling @Transactional on this must flag tx_or_async_self_invocation"
    );

    let sym_already_tx = run_srcproof_json(
        cache.path(),
        &["symbol-context", "--root", root_s, "--symbol", "OrderService.alreadyTxCaller"],
    );
    assert!(
        !sym_already_tx["matches"][0]["execution_boundaries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["kind"] == "tx_or_async_self_invocation"),
        "@Transactional calling @Transactional on this is NOT a proxy self-invocation bug!"
    );

    // 3. Review Pack: Sound Test Seam Map + Assertion Reality + JaCoCo Coverage + SQL AST
    let rp = run_srcproof_json(
        cache.path(),
        &["review-pack", "--root", root_s, "--base", "HEAD~1", "--head", "HEAD"],
    );
    let seams = rp["test_seam_maps"].as_array().unwrap();
    assert!(
        seams.iter().any(|s| {
            let rc = s["rendered_chain"].as_str().unwrap_or("");
            rc.contains("MOCK CUT") && rc.contains("AuditSink") && rc.contains("[UNREACHED]")
        }),
        "expected sound MOCK CUT -> UNREACHED seam map: {seams:?}"
    );
    let warns = rp["assertion_warnings"].as_array().unwrap();
    assert!(
        warns.iter().any(|w| w["classification"] == "mock_verify_only" && w["test_name"].as_str().unwrap_or("").contains("approvesOrderWithMockedSink")),
        "expected mock_verify_only assertion warning: {warns:?}"
    );
    assert_eq!(
        rp["runtime_coverage"]["available"],
        json!(true),
        "JaCoCo runtime coverage should be detected"
    );

    // 4. SQL AST impact on initial commit
    let rp_init = run_srcproof_json(
        cache.path(),
        &["review-pack", "--root", root_s, "--base", "4b825dc642cb6eb9a060e54bf8d69288fbee4904", "--head", "HEAD"],
    );
    let sql_imp = rp_init["sql_schema_and_permission_impact"].as_array().unwrap();
    assert!(
        sql_imp.iter().any(|s| {
            s["parsed_with_ast"] == json!(true)
                && s["tables"].as_array().unwrap().iter().any(|t| t == "org_permission")
                && s["linked_entities"].as_array().unwrap().iter().any(|e| e["entity"] == "OrgPermissionEntity")
                && s["linked_guards_or_endpoints"].as_array().unwrap().iter().any(|g| g["matched_token"] == "ORDER_APPROVE")
        }),
        "expected real sqlparser AST linking org_permission + ORDER_APPROVE: {sql_imp:?}"
    );

    // SecurityFilterChain protects `/api/v1/admin/audit` so it must NOT appear as unguarded!
    let unguarded = rp_init["unguarded_http_endpoints"].as_array().unwrap();
    assert!(
        !unguarded.iter().any(|u| u["route"].as_str().unwrap_or("").contains("/admin/audit")),
        "SecurityFilterChain-protected /api/v1/admin/audit must NOT be flagged as unguarded: {unguarded:?}"
    );

    // 5. True CFG + Post-Dom CDG + Field-Sensitive HRB Slice (excludes unrelated `ctx.unrelated`)
    let sl = run_srcproof_json(
        cache.path(),
        &[
            "slice",
            "--root",
            root_s,
            "--file",
            "src/main/java/com/acme/OrderService.java",
            "--symbol",
            "OrderService.approveOrder",
            "--direction",
            "backward",
            "--depth",
            "1",
        ],
    );
    let sl_lines = sl["slice_lines"].as_array().expect("slice_lines array");
    assert!(
        sl["pdg_stats"]["algorithm"]
            .as_str()
            .unwrap_or("")
            .contains("HRB-2pass-CFG-PostDom"),
        "expected HRB-2pass-CFG-PostDom algorithm: {sl}"
    );
    assert!(
        !sl_lines.iter().any(|l| l["text"].as_str().unwrap_or("").contains("ctx.unrelated")),
        "field-sensitive slice must exclude unrelated sibling field ctx.unrelated: {sl_lines:?}"
    );

    // 6. Inter-Procedural Program Chop (`OrderController.approve` -> `AuditSink.persist`)
    let ch = run_srcproof_json(
        cache.path(),
        &[
            "chop",
            "--root",
            root_s,
            "--source-symbol",
            "OrderController.approve",
            "--sink-symbol",
            "AuditSink.persist",
            "--max-depth",
            "5",
        ],
    );
    assert_eq!(ch["connected"], json!(true), "chop must connect 4-hop chain: {ch}");
    let chains = ch["call_chains"].as_array().unwrap();
    assert!(!chains.is_empty());
    assert!(
        chains[0].as_array().unwrap().len() >= 4,
        "expected 4-hop call chain Controller -> approveOrder -> helperStep -> recordAudit -> persist: {chains:?}"
    );
}

// =========================================================================
// 5. Security Boundary: Symlink Escape Guard + Git Worktree Isolation + LCOV
// =========================================================================
#[test]
fn test_symlink_escape_guard_worktree_isolation_and_lcov() {
    let outside = TempDir::new().unwrap();
    write_rel(outside.path(), "secret.py", "def leaked_secret_fn():\n    return 42\n");

    let repo = TempDir::new().unwrap();
    let wt_parent = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let root = repo.path();

    git(root, &["init", "-b", "main"]);
    write_rel(root, "src/app.ts", "export function greet(x: string) {\n  return 'hi ' + x;\n}\n");
    write_rel(
        root,
        "coverage/lcov.info",
        "SF:src/app.ts\nDA:1,3\nDA:2,3\nDA:3,0\nend_of_record\n",
    );

    // Symlink pointing outside repo root MUST be skipped by file discovery!
    #[cfg(unix)]
    std::os::unix::fs::symlink(outside.path().join("secret.py"), root.join("src/escape.py")).unwrap();

    git(root, &["add", "src/app.ts", "coverage/lcov.info"]);
    git(root, &["commit", "-m", "main commit"]);

    let st_main = run_srcproof_json(cache.path(), &["status", "--root", root.to_str().unwrap()]);
    let sym_leak = run_srcproof_json(
        cache.path(),
        &["symbol-context", "--root", root.to_str().unwrap(), "--symbol", "leaked_secret_fn"],
    );
    assert_eq!(sym_leak["matches_total"], json!(0), "symlink escaping repo root MUST NEVER be indexed!");

    // Create isolated git worktree on a new branch with an extra function
    let wt_dir = wt_parent.path().join("wt-feature");
    git(root, &["worktree", "add", "-b", "feature/wt", wt_dir.to_str().unwrap()]);
    write_rel(&wt_dir, "src/app.ts", "export function greet(x: string) {\n  return 'hello ' + x;\n}\nexport function wtOnlyFn() { return 1; }\n");
    git(&wt_dir, &["add", "src/app.ts"]);
    git(&wt_dir, &["commit", "-m", "wt commit"]);

    let st_wt = run_srcproof_json(cache.path(), &["status", "--root", wt_dir.to_str().unwrap()]);
    assert_ne!(st_main["snapshot"]["head_sha"], st_wt["snapshot"]["head_sha"]);
    let sym_wt = run_srcproof_json(cache.path(), &["symbol-context", "--root", wt_dir.to_str().unwrap(), "--symbol", "wtOnlyFn"]);
    let sym_main = run_srcproof_json(cache.path(), &["symbol-context", "--root", root.to_str().unwrap(), "--symbol", "wtOnlyFn"]);
    assert_eq!(sym_wt["matches_total"], json!(1), "worktree must see its own symbol");
    assert_eq!(sym_main["matches_total"], json!(0), "main repo cache must remain isolated from worktree!");

    // LCOV runtime coverage overlay on worktree diff
    let rp_wt = run_srcproof_json(cache.path(), &["review-pack", "--root", wt_dir.to_str().unwrap(), "--base", "HEAD~1", "--head", "HEAD"]);
    assert_eq!(rp_wt["runtime_coverage"]["available"], json!(true), "LCOV coverage must be parsed");
}

// =========================================================================
// 6. v0.6 "WOW" Capabilities:
//    - Java IT MockMvc enum/helper/multipart route matching + [AUTH_403_TESTED]
//    - Datalog Service-Level Auth Guard Propagation (eliminates false unguarded alarms)
//    - Pure-Rust gix Semantic Diff (SECURITY_REGRESSION, TX_BOUNDARY_CHANGED, API_ROUTE_CHANGED)
//    - Breaking Cross-Repo Contract Impact (BE diff breaks FE service call!)
//    - Embedded hotspot_diff_hunks in review_pack + In-Memory MCP cache speed
// =========================================================================
#[test]
fn test_v06_wow_semantic_diff_service_guards_java_it_and_breaking_cross_repo() {
    let server = TempDir::new().unwrap();
    let client = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let sroot = server.path();

    git(sroot, &["init", "-b", "main"]);

    // Service-level auth guard service
    write_rel(
        sroot,
        "src/main/java/com/acme/OrderAccessResolver.java",
        r#"
package com.acme;
public class OrderAccessResolver {
    public void requireOrderAccess(Long id) {
        if (id == null) throw new SecurityException("denied");
    }
}
"#,
    );

    write_rel(
        sroot,
        "src/main/java/com/acme/BillingService.java",
        r#"
package com.acme;
import org.springframework.transaction.annotation.Transactional;

public class BillingService {
    private final OrderAccessResolver accessResolver;
    public BillingService(OrderAccessResolver accessResolver) { this.accessResolver = accessResolver; }

    @Transactional
    public String chargeOrder(Long id) {
        accessResolver.requireOrderAccess(id);
        return "CHARGED";
    }
}
"#,
    );

    // Controller at base commit:
    // - `deleteOrder` HAS `@PreAuthorize` (will be REMOVED in commit 2 -> SECURITY_REGRESSION!)
    // - `chargeOrder` has NO controller annotation, delegates to `BillingService.chargeOrder` -> `OrderAccessResolver.requireOrderAccess` (2 hops -> SERVICE_GUARDED!)
    // - `importCsv` tested by enum Target + multipart(target.path) in IT!
    // - `legacyStatus` will be REMOVED in commit 2 -> API_ENDPOINT_REMOVED -> BREAKS frontend!
    write_rel(
        sroot,
        "src/main/java/com/acme/BillingController.java",
        r#"
package com.acme;
import org.springframework.web.bind.annotation.*;
import org.springframework.security.access.prepost.PreAuthorize;

@RestController
@RequestMapping("/api/v1/billing")
public class BillingController {
    private final BillingService billingService;
    public BillingController(BillingService billingService) { this.billingService = billingService; }

    @PreAuthorize("hasAuthority('BILLING_DELETE')")
    @DeleteMapping("/{id}")
    public void deleteOrder(@PathVariable Long id) {}

    @PostMapping("/{id}/charge")
    public String chargeOrder(@PathVariable Long id) {
        return billingService.chargeOrder(id);
    }

    @PostMapping("/import")
    public String importCsv() { return "ok"; }

    @GetMapping("/{id}/legacy-status")
    public String legacyStatus(@PathVariable Long id) { return "OK"; }
}
"#,
    );

    // Java IT using enum Target + multipart(target.path) + helper method + 403 assertion!
    write_rel(
        sroot,
        "src/test/java/com/acme/BillingImportIT.java",
        r#"
package com.acme;
import org.junit.jupiter.api.Test;

public class BillingImportIT {
    private static final String BASE = "/api/v1/billing";
    private enum Target {
        IMPORT("/api/v1/billing/import");
        final String path;
        Target(String path) { this.path = path; }
    }
    private String billingPath(long id) { return BASE + "/" + id; }

    @Test
    void importAndChargeWithForbiddenCheck() {
        mvc.perform(multipart(Target.IMPORT.path));
        mvc.perform(post(billingPath(1L) + "/charge"));
        assertThat(status).isEqualTo(FORBIDDEN);
    }
}
"#,
    );

    git(sroot, &["add", "."]);
    git(sroot, &["commit", "-m", "base commit"]);

    // Commit 2: Introduce SECURITY_REGRESSION (remove @PreAuthorize), TX_BOUNDARY_CHANGED (remove @Transactional), and API_ENDPOINT_REMOVED (remove legacyStatus)!
    write_rel(
        sroot,
        "src/main/java/com/acme/BillingService.java",
        r#"
package com.acme;

public class BillingService {
    private final OrderAccessResolver accessResolver;
    public BillingService(OrderAccessResolver accessResolver) { this.accessResolver = accessResolver; }

    public String chargeOrder(Long id) {
        accessResolver.requireOrderAccess(id);
        return "CHARGED_V2";
    }
}
"#,
    );
    write_rel(
        sroot,
        "src/main/java/com/acme/BillingController.java",
        r#"
package com.acme;
import org.springframework.web.bind.annotation.*;

@RestController
@RequestMapping("/api/v1/billing")
public class BillingController {
    private final BillingService billingService;
    public BillingController(BillingService billingService) { this.billingService = billingService; }

    @DeleteMapping("/{id}")
    public void deleteOrder(@PathVariable Long id) {}

    @PostMapping("/{id}/charge")
    public String chargeOrder(@PathVariable Long id) {
        String out = billingService.chargeOrder(id);
        return out.trim();
    }

    @PostMapping("/import")
    public String importCsv() { return "ok_v2"; }
}
"#,
    );
    git(sroot, &["add", "."]);
    git(sroot, &["commit", "-m", "regression commit"]);

    // Frontend client calling the removed endpoint `/api/core/api/v1/billing/${id}/legacy-status`
    write_rel(
        client.path(),
        "app/services/billingService.ts",
        r#"
export const billingService = {
  async getLegacyStatus(id: number) {
    return await useTcFetch(`/api/core/api/v1/billing/${id}/legacy-status`, { method: "GET" });
  },
  async charge(id: number) {
    return await useTcFetch(`/api/core/api/v1/billing/${id}/charge`, { method: "POST" });
  },
};
"#,
    );

    let rp = run_srcproof_json(
        cache.path(),
        &["review-pack", "--root", sroot.to_str().unwrap(), "--base", "HEAD~1", "--head", "HEAD"],
    );

    // 1. Semantic Diff MUST scream SECURITY_REGRESSION, TX_BOUNDARY_CHANGED, and API_ENDPOINT_REMOVED!
    let findings = rp["semantic_diff"]["findings"].as_array().expect("semantic_diff.findings");
    assert!(
        findings.iter().any(|f| f["kind"] == "SECURITY_REGRESSION" && f["symbol"] == "BillingController.deleteOrder"),
        "expected SECURITY_REGRESSION on BillingController.deleteOrder: {findings:?}"
    );
    assert!(
        findings.iter().any(|f| f["kind"] == "TX_BOUNDARY_CHANGED" && f["symbol"] == "BillingService.chargeOrder"),
        "expected TX_BOUNDARY_CHANGED on BillingService.chargeOrder: {findings:?}"
    );
    assert!(
        findings.iter().any(|f| f["kind"] == "API_ENDPOINT_REMOVED" && f["symbol"] == "BillingController.legacyStatus"),
        "expected API_ENDPOINT_REMOVED on BillingController.legacyStatus: {findings:?}"
    );

    // 2. Service-level auth guard propagation: `BillingController.chargeOrder` -> `OrderAccessResolver.requireOrderAccess` (2 hops!)
    let svc_guarded = rp["service_guarded_http_endpoints"].as_array().expect("service_guarded_http_endpoints");
    assert!(
        svc_guarded.iter().any(|e| e["symbol"] == "BillingController.chargeOrder" && e["service_guard"] == "OrderAccessResolver.requireOrderAccess"),
        "expected BillingController.chargeOrder to be recognized as SERVICE_GUARDED via Datalog: {svc_guarded:?}"
    );
    let unguarded = rp["unguarded_http_endpoints"].as_array().unwrap();
    assert!(
        !unguarded.iter().any(|e| e["symbol"] == "BillingController.chargeOrder"),
        "service-guarded BillingController.chargeOrder must NOT be in NO_AUTH_FOUND: {unguarded:?}"
    );

    // 3. Java IT MockMvc enum/helper/multipart matching!
    let tp = run_srcproof_json(
        cache.path(),
        &["test-proof", "--root", sroot.to_str().unwrap(), "--symbol", "BillingController.importCsv,BillingController.chargeOrder"],
    );
    let proofs = tp["proofs"].as_array().unwrap();
    for p in proofs {
        assert_eq!(
            p["proof_status"],
            json!("http_route_test_match"),
            "Java IT enum+multipart & route-helper MUST match HTTP endpoints: {p}"
        );
    }

    // 4. Hotspot Diff Hunks embedded in review_pack!
    let hunks = rp["hotspot_diff_hunks"].as_array().expect("hotspot_diff_hunks");
    assert!(!hunks.is_empty(), "review_pack must embed compact hotspot_diff_hunks");

    // 5. Cross-Repo Breaking Impact: server removing `/api/v1/billing/{id}/legacy-status` MUST flag `billingService.getLegacyStatus`!
    let xr = run_srcproof_json(
        cache.path(),
        &[
            "cross-repo",
            "--client-root",
            client.path().to_str().unwrap(),
            "--server-root",
            sroot.to_str().unwrap(),
            "--server-base-ref",
            "HEAD~1",
            "--server-head-ref",
            "HEAD",
        ],
    );
    let breaks = xr["breaking_impacts"].as_array().expect("breaking_impacts");
    assert!(
        breaks.iter().any(|b| {
            b["server_change_kind"] == "API_ENDPOINT_REMOVED"
                && b["affected_client_symbol"] == "billingService.getLegacyStatus"
        }),
        "cross-repo MUST detect breaking frontend call when server deletes endpoint: {xr}"
    );
}

// =========================================================================
// 7. v1.0.0-peak Core Essence:
//    - Inter-procedural Datalog Taint (Source -> Sanitizer -> Sink)
//    - Declarative Architectural Policy-as-Code (.srcproof/invariants.json + transitive Datalog)
//    - Project Sentinel Token-Based Evidence Chain & Deterministic Gate (srcproof_gate)
//    - Deep Polyglot Parity (Python FastAPI + bare except + mock_verify_only, Go routes + goroutine)
// =========================================================================
#[test]
fn test_v10_peak_taint_policy_sentinel_gate_and_polyglot() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let root = repo.path();

    git(root, &["init", "-b", "main"]);

    // Declarative Architectural Policy-as-Code (`.srcproof/invariants.json`)
    write_rel(
        root,
        ".srcproof/invariants.json",
        r#"{
  "invariants": [
    {
      "id": "no-domain-to-web-transitive",
      "kind": "forbid_dependency",
      "severity": "error",
      "from": "**/domain/**",
      "to": "**/web/**",
      "transitive": true,
      "message": "Domain layer must never depend on web layer (even transitively)"
    },
    {
      "id": "admin-routes-require-guard",
      "kind": "require_guard",
      "severity": "error",
      "route_prefix": "/api/admin/",
      "guard_pattern": "PreAuthorize|PermissionRequired"
    }
  ]
}"#,
    );

    // Transitive forbidden dependency: domain -> bridge -> web!
    write_rel(
        root,
        "src/main/java/com/acme/web/SearchController.java",
        r#"
package com.acme.web;
import org.springframework.web.bind.annotation.*;
import com.acme.service.SearchService;

@RestController
@RequestMapping("/api/admin")
public class SearchController {
    private final SearchService searchService;
    public SearchController(SearchService searchService) { this.searchService = searchService; }

    @GetMapping("/search")
    public String search(@RequestParam String q) {
        return searchService.unsafeSearch(q);
    }

    @GetMapping("/safe-search")
    public String safeSearch(@RequestParam String q) {
        return searchService.sanitizeAndSearch(q);
    }
}
"#,
    );

    write_rel(
        root,
        "src/main/java/com/acme/service/SearchService.java",
        r#"
package com.acme.service;
import jakarta.persistence.EntityManager;

public class SearchService {
    private EntityManager em;

    public String unsafeSearch(String q) {
        return em.createNativeQuery("SELECT * FROM users WHERE name = '" + q + "'").toString();
    }

    public String sanitizeAndSearch(String q) {
        String clean = sanitizeInput(q);
        return runSafe(clean);
    }

    private String sanitizeInput(String raw) {
        return raw.replaceAll("[^a-zA-Z0-9]", "");
    }

    private String runSafe(String clean) {
        return em.createNativeQuery("SELECT * FROM users WHERE name = :n").toString();
    }
}
"#,
    );

    write_rel(
        root,
        "src/main/java/com/acme/bridge/WebBridge.java",
        r#"
package com.acme.bridge;
import com.acme.web.SearchController;
public class WebBridge {
    public SearchController ctrl;
}
"#,
    );

    write_rel(
        root,
        "src/main/java/com/acme/domain/DomainModel.java",
        r#"
package com.acme.domain;
import com.acme.bridge.WebBridge;
public class DomainModel {
    public WebBridge bridge;
}
"#,
    );

    // Deep Polyglot: Python FastAPI + bare except + pytest mock_verify_only + Go route + goroutine
    write_rel(
        root,
        "py/api.py",
        r#"
@router.post("/py/orders")
def create_order(user=Depends(get_current_user)):
    try:
        return save_order()
    except Exception:
        print("swallowed")
"#,
    );
    write_rel(
        root,
        "py/test_api.py",
        r#"
from unittest.mock import patch

def test_create_order_mock_only():
    with patch("py.api.save_order") as m:
        create_order()
        m.assert_called_once()
"#,
    );
    write_rel(
        root,
        "go/server.go",
        r#"
package server
func Register(r Router) {
    r.POST("/go/jobs", RunJob)
}
func RunJob() {
    go func() { doWork() }()
}
func doWork() {}
"#,
    );

    git(root, &["add", "."]);
    git(root, &["commit", "-m", "initial peak commit"]);

    let root_s = root.to_str().unwrap();

    // 1. Inter-Procedural Datalog Taint (`srcproof_taint`): MUST catch 1-hop SQL injection on unsafeSearch, NOT safeSearch!
    let taint = run_srcproof_json(cache.path(), &["taint", "--root", root_s]);
    let tfs = taint["findings"].as_array().expect("taint findings");
    assert!(
        tfs.iter().any(|f| {
            f["severity"] == "critical"
                && f["sink_kind"] == "sql_injection"
                && f["source_symbol"] == "SearchController.search"
                && f["sink_symbol"] == "SearchService.unsafeSearch"
        }),
        "expected critical inter-procedural SQL injection flow: {taint}"
    );
    assert!(
        !tfs.iter().any(|f| f["source_symbol"] == "SearchController.safeSearch"),
        "sanitized / parameterized safeSearch must NOT trigger taint finding: {tfs:?}"
    );

    // 2. Declarative Policy-as-Code (`srcproof_arch_facts`): MUST catch transitive 2-hop domain->web & unguarded /api/admin/!
    let arch = run_srcproof_json(cache.path(), &["arch-facts", "--root", root_s]);
    let pvs = arch["policy"]["violations"].as_array().expect("policy violations");
    assert!(
        pvs.iter().any(|v| v["rule_id"] == "no-domain-to-web-transitive" && v["detail"].as_str().unwrap_or("").contains("transitive")),
        "expected transitive Datalog forbid_dependency violation domain -> web: {pvs:?}"
    );
    assert!(
        pvs.iter().any(|v| v["rule_id"] == "admin-routes-require-guard"),
        "expected require_guard violation on /api/admin/search: {pvs:?}"
    );

    // 3. Deep Polyglot Parity: Python FastAPI entrypoint + guard + swallow + mock_verify_only, Go route + async goroutine!
    let py_ctx = run_srcproof_json(cache.path(), &["symbol-context", "--root", root_s, "--symbol", "create_order"]);
    assert_eq!(py_ctx["matches"][0]["entrypoint"]["route"], json!("/py/orders"));
    assert!(!py_ctx["matches"][0]["guards"].as_array().unwrap().is_empty());
    assert!(
        py_ctx["matches"][0]["execution_boundaries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["kind"] == "unbounded_catch_swallow"),
        "Python bare except swallow must be detected: {py_ctx}"
    );
    let go_ctx = run_srcproof_json(cache.path(), &["symbol-context", "--root", root_s, "--symbol", "RunJob"]);
    assert_eq!(go_ctx["matches"][0]["entrypoint"]["route"], json!("/go/jobs"));
    assert!(
        go_ctx["matches"][0]["execution_boundaries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["kind"] == "async_boundary_capture"),
        "Go `go func()` async boundary must be detected: {go_ctx}"
    );

    // 4. Project Sentinel Token-Based Gate (`srcproof_gate`):
    // 4a. Forged token MUST BLOCK!
    let g_forged = run_srcproof_json(
        cache.path(),
        &["gate", "--root", root_s, "--stage", "review_signoff", "--tokens", "spt_deadbeef00000000"],
    );
    assert_eq!(g_forged["verdict"], json!("BLOCK"));
    assert!(
        g_forged["blockers"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b.as_str().unwrap_or("").contains("FORGED_OR_UNKNOWN_TOKEN")),
        "forged token must be blocked: {g_forged}"
    );

    // 4b. Run review_pack -> gets real BLAKE3 token -> gate MUST BLOCK due to critical SQL injection + policy errors!
    let rp = run_srcproof_json(
        cache.path(),
        &["review-pack", "--root", root_s, "--base", "4b825dc642cb6eb9a060e54bf8d69288fbee4904", "--head", "HEAD"],
    );
    let tok = rp["evidence_token"]["token_id"].as_str().expect("review_pack must emit evidence_token");
    assert!(tok.starts_with("spt_"));
    let g_block = run_srcproof_json(
        cache.path(),
        &["gate", "--root", root_s, "--stage", "review_signoff", "--tokens", tok],
    );
    assert_eq!(g_block["verdict"], json!("BLOCK"), "critical taint + policy error must BLOCK gate: {g_block}");

    // 4c. Explicit waiver records WAIVED_PASS and issues signed `spg_...` gate_token!
    let g_waived = run_srcproof_json(
        cache.path(),
        &[
            "gate",
            "--root",
            root_s,
            "--stage",
            "review_signoff",
            "--tokens",
            tok,
            "--waiver-reason",
            "Ticket SEC-101 scheduled for remediation",
        ],
    );
    assert_eq!(g_waived["verdict"], json!("WAIVED_PASS"));
    assert!(g_waived["gate_token"].as_str().unwrap_or("").starts_with("spg_"));

    // 4d. Secretly mutate a file after token issuance -> MUST BLOCK with STALE_TOKEN_SNAPSHOT_DRIFT!
    write_rel(root, "py/extra.py", "def sneaky():\n    return 1\n");
    let g_stale = run_srcproof_json(
        cache.path(),
        &["gate", "--root", root_s, "--stage", "review_signoff", "--tokens", tok],
    );
    assert_eq!(g_stale["verdict"], json!("BLOCK"));
    assert!(
        g_stale["blockers"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b.as_str().unwrap_or("").contains("STALE_TOKEN_SNAPSHOT_DRIFT")),
        "editing a file after verification must invalidate token with STALE_TOKEN_SNAPSHOT_DRIFT: {g_stale}"
    );
}

// =========================================================================
// 2. VoidZero Oxc TS/Vue 3 + Nuxt Auto-Imports + Route-Map Constant Folding
//    + Cross-Repo Contract Graph (`client` ↔ `server`)
// =========================================================================
#[test]
fn test_oxc_vue_nuxt_and_cross_repo_contracts() {
    let client = TempDir::new().unwrap();
    let server = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();

    write_rel(
        client.path(),
        "app/services/order.routes.ts",
        r#"
const BASE = "/api/core/api/v1/orders";
export const ORDER_ROUTES = {
  LIST: BASE,
  DETAIL: (id: number) => `${BASE}/${id}`,
} as const;
"#,
    );

    write_rel(
        client.path(),
        "app/services/orderService.ts",
        r#"
import { ORDER_ROUTES } from "./order.routes";

const orderService = {
  async listOrders() {
    return await useTcFetch(ORDER_ROUTES.LIST, { method: "GET" });
  },
  async approveOrder(id: number) {
    return await useTcFetch(ORDER_ROUTES.DETAIL(id), { method: "POST" });
  },
};
export default orderService;
"#,
    );

    write_rel(
        client.path(),
        "app/pages/orders/[id].vue",
        r#"
<template><div>Order</div></template>
<script setup lang="ts">
definePageMeta({ middleware: ["auth-guard"] });
const { data } = await useFetch("/api/core/api/v1/orders/summary");
</script>
"#,
    );

    write_rel(
        server.path(),
        "src/main/java/com/acme/OrderApi.java",
        r#"
package com.acme;
import org.springframework.web.bind.annotation.*;
import org.springframework.security.access.prepost.PreAuthorize;

@RestController
@RequestMapping("/api/v1/orders")
public class OrderApi {
    @GetMapping("")
    public String list() { return "[]"; }

    @PreAuthorize("hasAuthority('ORDER_APPROVE')")
    @PostMapping("/{id}")
    public String approve(@PathVariable Long id) { return "ok"; }

    @GetMapping("/summary")
    public String summary() { return "{}"; }
}
"#,
    );

    let res = run_srcproof_json(
        cache.path(),
        &[
            "cross-repo",
            "--client-root",
            client.path().to_str().unwrap(),
            "--server-root",
            server.path().to_str().unwrap(),
        ],
    );
    assert_eq!(res["client_http_calls_total"], json!(3), "expected 3 client HTTP calls: {res}");
    assert_eq!(res["linked_contracts_total"], json!(3), "all 3 frontend calls must link to backend endpoints: {res}");
    let links = res["linked_contracts"].as_array().unwrap();
    assert!(
        links.iter().any(|l| {
            l["client_symbol"] == "orderService.approveOrder"
                && l["server_symbol"] == "OrderApi.approve"
                && !l["server_guards"].as_array().unwrap().is_empty()
        }),
        "expected cross-repo link with server @PreAuthorize guard: {links:?}"
    );
}

// =========================================================================
// 3. Polyglot Native C Tree-Sitter (Python, Go, Rust) + Safe srcproof_verify
// =========================================================================
#[test]
fn test_polyglot_languages_and_safe_verify() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();

    write_rel(
        repo.path(),
        "app/service.py",
        r#"
def helper(x):
    return x + 1

def handler(v):
    return helper(v)
"#,
    );
    write_rel(
        repo.path(),
        "pkg/worker.go",
        r#"
package pkg
func calc(x int) int { return x * 2 }
func Run(v int) int { return calc(v) }
"#,
    );
    write_rel(
        repo.path(),
        "lib/engine.rs",
        r#"
pub fn inner(x: i32) -> i32 { x + 1 }
pub fn outer(v: i32) -> i32 { inner(v) }
"#,
    );

    let st = run_srcproof_json(cache.path(), &["status", "--root", repo.path().to_str().unwrap()]);
    let langs: Vec<&str> = st["languages"].as_array().unwrap().iter().filter_map(|v| v.as_str()).collect();
    assert!(langs.contains(&"python") && langs.contains(&"go") && langs.contains(&"rust"), "langs={langs:?}");
    assert!(st["stats"]["call_edges"].as_u64().unwrap() >= 3, "expected call edges across py/go/rs: {st}");

    // Security: srcproof_verify MUST reject non-allowlisted commands like `sh` or `rm`!
    let bad = Command::new(srcproof_bin())
        .args(["verify", "--root", repo.path().to_str().unwrap(), "--", "sh", "-c", "echo pwned"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .output()
        .unwrap();
    assert!(!bad.status.success(), "srcproof_verify MUST reject shell binary `sh`!");
}

// =========================================================================
// 4. Live MCP Stdio JSON-RPC 2.0 Protocol Round-Trip (All 14 Tools!)
// =========================================================================
#[test]
fn test_mcp_stdio_roundtrip_all_14_tools() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    write_rel(repo.path(), "src/main.rs", "fn foo() { bar(); }\nfn bar() {}\n");

    let mut child = Command::new(srcproof_bin())
        .arg("mcp")
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn srcproof mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    let mut rpc = |req: Value| -> Value {
        let line = serde_json::to_string(&req).unwrap();
        writeln!(stdin, "{line}").unwrap();
        stdin.flush().unwrap();
        let mut resp = String::new();
        reader.read_line(&mut resp).unwrap();
        serde_json::from_str(&resp).expect("valid JSON-RPC response")
    };

    // 1. initialize
    let init = rpc(json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "protocolVersion": "2025-03-26", "capabilities": {}, "clientInfo": { "name": "test", "version": "1" } }
    }));
    assert_eq!(init["result"]["serverInfo"]["name"], json!("srcproof"));
    assert_eq!(init["result"]["serverInfo"]["version"], json!("0.1.0"));

    // 2. tools/list -> must expose all 18 tools with readOnlyHint
    let list = rpc(json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list" }));
    let tools = list["result"]["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 18, "expected 18 MCP tools, got {}", tools.len());
    assert!(tools.iter().any(|t| t["name"] == "srcproof_read" && t["annotations"]["readOnlyHint"] == json!(true)));
    assert!(tools.iter().any(|t| t["name"] == "srcproof_explore" && t["annotations"]["readOnlyHint"] == json!(true)));
    assert!(tools.iter().any(|t| t["name"] == "srcproof_cross_repo"));
    assert!(tools.iter().any(|t| t["name"] == "srcproof_taint"));
    assert!(tools.iter().any(|t| t["name"] == "srcproof_gate"));
    assert!(tools.iter().any(|t| t["name"] == "srcproof_review_pack" && t["annotations"]["readOnlyHint"] == json!(true)));

    // 3. tools/call srcproof_snapshot_status
    let call_st = rpc(json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": { "name": "srcproof_snapshot_status", "arguments": { "root": repo.path().to_str().unwrap() } }
    }));
    assert_eq!(call_st["result"]["isError"], Value::Null);
    let txt = call_st["result"]["content"][0]["text"].as_str().unwrap();
    assert!(txt.contains("srcproof status"), "unexpected MCP text: {txt}");

    // 4. tools/call srcproof_review_pack -> MUST NOT emit structuredContent (prevents Claude Code spill bloat!)
    let call_rp = rpc(json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "tools/call",
        "params": { "name": "srcproof_review_pack", "arguments": { "root": repo.path().to_str().unwrap() } }
    }));
    assert!(
        call_rp["result"].get("structuredContent").is_none(),
        "review_pack must omit structuredContent to avoid Claude Code disk spill!"
    );

    // 5. tools/call srcproof_read & srcproof_explore -> must succeed cleanly via MCP
    let call_rd = rpc(json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "tools/call",
        "params": { "name": "srcproof_read", "arguments": { "root": repo.path().to_str().unwrap(), "targets": ["src/main.rs:foo"], "flow_map": true } }
    }));
    assert_eq!(call_rd["result"]["isError"], Value::Null);
    assert!(call_rd["result"].get("structuredContent").is_none());
    let rd_txt = call_rd["result"]["content"][0]["text"].as_str().unwrap();
    assert!(rd_txt.contains("Flow Map") && rd_txt.contains("> Confidence:"), "unexpected srcproof_read MCP text: {rd_txt}");

    let call_ex = rpc(json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "tools/call",
        "params": { "name": "srcproof_explore", "arguments": { "root": repo.path().to_str().unwrap(), "mode": "overview" } }
    }));
    assert_eq!(call_ex["result"]["isError"], Value::Null);
    let ex_txt = call_ex["result"]["content"][0]["text"].as_str().unwrap();
    assert!(ex_txt.contains("# overview") && ex_txt.contains("> Confidence:"), "unexpected srcproof_explore MCP text: {ex_txt}");

    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success());
}

// =========================================================================
// TEST 8: v1.1 Smart Read (Outline, Batch Budget, CFG Flow Map, Compare),
//         Explore (Token Overview, Fuzzy Did-You-Mean, Member Access),
//         Ordered Callees & Path-Traversal Guard
// =========================================================================
#[test]
fn test_v11_read_flow_map_compare_explore_and_ordered_callees() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();

    write_rel(
        repo.path(),
        "src/main/java/demo/AuditService.java",
        r#"package demo;
public class AuditService {
    public void recordApproval(String policyId) {}
    public void notifyBroker(String policyId) {}
}
"#,
    );

    write_rel(
        repo.path(),
        "src/main/java/demo/PolicyRecord.java",
        r#"package demo;
public class PolicyRecord {
    public String approvalStatus;
    public String getApprovalStatus() { return this.approvalStatus; }
    public void setApprovalStatus(String s) { this.approvalStatus = s; }
}
"#,
    );

    // >45 lines so bare file read defaults to outline mode
    write_rel(
        repo.path(),
        "src/main/java/demo/PolicyController.java",
        r#"package demo;

import org.springframework.web.bind.annotation.*;
import org.springframework.transaction.annotation.Transactional;

@RestController
@RequestMapping("/api/ho/policies")
public class PolicyController {
    private final AuditService auditService;

    public PolicyController(AuditService auditService) {
        this.auditService = auditService;
    }

    @PostMapping("/{id}/approve")
    @PermissionRequired("POLICY_APPROVE")
    @Transactional
    public String approvePolicy(@PathVariable String id, PolicyRecord rec, int retries) {
        if (id == null || id.isEmpty()) {
            throw new IllegalArgumentException("missing id");
        }
        int attempt = 0;
        while (attempt < retries) {
            attempt = attempt + 1;
            if (attempt > 3) {
                break;
            }
        }
        rec.setApprovalStatus("APPROVED");
        rec.approvalStatus = "APPROVED";
        auditService.recordApproval(id);
        auditService.notifyBroker(id);
        return rec.getApprovalStatus();
    }

    @PostMapping("/{id}/reject")
    public String rejectPolicy(@PathVariable String id, PolicyRecord rec) {
        if (id == null) {
            return "ERR";
        }
        rec.setApprovalStatus("REJECTED");
        auditService.notifyBroker(id);
        return "REJECTED";
    }

    public String helperPaddingOne() {
        String a = "line1";
        String b = "line2";
        return a + b;
    }

    public String helperPaddingTwo() {
        String c = "line3";
        String d = "line4";
        return c + d;
    }
}
"#,
    );

    let r = repo.path().to_str().unwrap();

    // 1. Bare file >45 lines -> automatic outline mode with ~tokens, guards, entrypoints
    let ol = run_srcproof_json(
        cache.path(),
        &["read", "--root", r, "--targets", "src/main/java/demo/PolicyController.java"],
    );
    assert_eq!(ol["sections"][0]["section_kind"], json!("outline"));
    let ol_syms = ol["sections"][0]["outline"]["symbols"].as_array().unwrap();
    assert!(ol_syms.iter().any(|s| s["name"] == "approvePolicy" && s["guards"].as_array().unwrap().len() >= 1));

    // 2. Batch symbol read + CFG-backed Flow Map + strict budget compaction
    let rd = run_srcproof_json(
        cache.path(),
        &[
            "read",
            "--root",
            r,
            "--targets",
            "src/main/java/demo/PolicyController.java:approvePolicy,rejectPolicy",
            "--flow-map",
            "--budget-tokens",
            "180",
        ],
    );
    let secs = rd["sections"].as_array().unwrap();
    assert_eq!(secs.len(), 2, "expected 2 batch sections, got {secs:?}");
    let fm = &secs[0]["flow_map"];
    assert!(fm["shape"]["decisions"].as_u64().unwrap() >= 1, "expected decisions in CFG flow map: {fm}");
    assert!(fm["shape"]["loops"].as_u64().unwrap() >= 1, "expected loop in CFG flow map: {fm}");
    assert!(fm["shape"]["throws"].as_u64().unwrap() >= 1, "expected throw in CFG flow map: {fm}");
    assert!(fm["shape"]["returns"].as_u64().unwrap() >= 1, "expected return in CFG flow map: {fm}");

    // 3. Structural compare mode -> must catch GUARD_ASYMMETRY and TX_ASYMMETRY!
    let cmp = run_srcproof_json(
        cache.path(),
        &[
            "read",
            "--root",
            r,
            "--mode",
            "compare",
            "--targets",
            "src/main/java/demo/PolicyController.java:approvePolicy,rejectPolicy",
        ],
    );
    assert_eq!(cmp["mode"], json!("compare"));
    let alerts: Vec<&str> = cmp["asymmetry_alerts"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(alerts.iter().any(|a| a.contains("GUARD_ASYMMETRY")), "missing GUARD_ASYMMETRY: {alerts:?}");
    assert!(alerts.iter().any(|a| a.contains("TX_ASYMMETRY")), "missing TX_ASYMMETRY: {alerts:?}");
    let only_left_callees: Vec<&str> = cmp["diff"]["callees"]["only_left"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(only_left_callees.iter().any(|c| c.contains("recordApproval")), "expected recordApproval in only_left: {only_left_callees:?}");

    // 4. Path traversal guard on srcproof read (real outside-root path /etc/passwd MUST be rejected!)
    let bad = run_srcproof_json(cache.path(), &["read", "--root", r, "--targets", "/etc/passwd"]);
    let bad_err = bad["sections"][0]["error"].as_str().unwrap_or("");
    assert!(
        bad_err.to_ascii_lowercase().contains("escape") || bad_err.to_ascii_lowercase().contains("outside"),
        "outside-root path should be rejected with escape/outside error, got: {bad}"
    );
    assert!(bad["sections"][0].get("code").is_none());

    // 5. Explore overview -> token skeleton
    let ov = run_srcproof_json(cache.path(), &["explore", "--root", r, "--mode", "overview", "--depth", "3"]);
    assert_eq!(ov["mode"], json!("overview"));
    assert_eq!(ov["summary"]["files"], json!(3));
    assert!(ov["summary"]["estimated_tokens"].as_u64().unwrap() > 100);

    // 6. Explore find -> cross-convention match (approve_policy -> approvePolicy)
    let f1 = run_srcproof_json(cache.path(), &["explore", "--root", r, "--query", "approve_policy"]);
    let syms1 = f1["symbols"].as_array().unwrap();
    assert!(syms1.iter().any(|s| s["name"] == "approvePolicy" && s["match_tier"] == "cross_convention"), "expected cross_convention match: {syms1:?}");

    // 7. Explore find -> typo Did-you-mean (aprovePolcy -> approvePolicy)
    let f2 = run_srcproof_json(cache.path(), &["explore", "--root", r, "--query", "aprovePolcy"]);
    let dym = f2["did_you_mean"].as_array().unwrap();
    assert!(dym.iter().any(|d| d["qualified_name"].as_str().unwrap().contains("approvePolicy")), "expected Did-you-mean approvePolicy: {dym:?}");

    // 8. Explore access -> member/getter/setter hits with owner attribution
    let acc = run_srcproof_json(cache.path(), &["explore", "--root", r, "--mode", "access", "--query", "approvalStatus"]);
    let mhits = acc["member_access_hits"].as_array().unwrap();
    assert!(mhits.iter().any(|h| h["access"] == "write_setter" && h["owner"].as_str().unwrap().contains("approvePolicy")), "expected setter write hit: {mhits:?}");
    assert!(mhits.iter().any(|h| h["access"] == "write_field" && h["owner"].as_str().unwrap().contains("approvePolicy")), "expected field write hit: {mhits:?}");
    assert!(mhits.iter().any(|h| h["access"] == "read_getter" && h["owner"].as_str().unwrap().contains("approvePolicy")), "expected getter read hit: {mhits:?}");

    // 9. Ordered callees with call_expr in symbol-context (recordApproval line < notifyBroker line!)
    let sc = run_srcproof_json(cache.path(), &["symbol-context", "--root", r, "--symbol", "approvePolicy"]);
    let callees = sc["matches"][0]["direct_callees"].as_array().unwrap();
    let lines: Vec<u64> = callees.iter().filter_map(|c| c["line"].as_u64()).collect();
    assert!(lines.windows(2).all(|w| w[0] <= w[1]), "callees must be sorted by line asc: {callees:?}");
    assert!(callees.iter().any(|c| c["call_expr"].as_str().unwrap_or("").contains("recordApproval")), "expected call_expr snippet: {callees:?}");
}

// =========================================================================
// TEST 9: v1.2 Hard Flow-Map Budget, Historical `gix` `git_ref`,
//         WebMvcConfigurer Interceptors + Exclusions, Deleted Prod Accounting,
//         and Grouped Test Callers
// =========================================================================
#[test]
fn test_v12_hard_budget_git_ref_interceptors_and_compact_callers() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();

    git(repo.path(), &["init"]);
    git(repo.path(), &["config", "user.email", "test@srcproof.local"]);
    git(repo.path(), &["config", "user.name", "srcproof"]);

    // Commit 1: has legacyDeletedEndpoint + LegacyService.java
    write_rel(
        repo.path(),
        "src/main/java/demo/LegacyService.java",
        r#"package demo;
public class LegacyService {
    public String oldLogic(int x) {
        if (x > 10) {
            return "BIG";
        }
        return "SMALL";
    }
}
"#,
    );
    write_rel(
        repo.path(),
        "src/main/java/demo/ReportWebMvcConfig.java",
        r#"package demo;
import org.springframework.web.servlet.config.annotation.InterceptorRegistry;
import org.springframework.web.servlet.config.annotation.WebMvcConfigurer;
public class ReportWebMvcConfig implements WebMvcConfigurer {
    static final String REPORT_PATHS = "/api/bo/reports/**";
    static final String EXCLUDED_PATH = "/api/bo/reports/view-access";
    private final ReportViewAccessInterceptor reportViewAccessInterceptor;
    private final ApiKeyInterceptor apiKeyInterceptor;
    public void addInterceptors(InterceptorRegistry registry) {
        registry.addInterceptor(apiKeyInterceptor).order(1);
        registry.addInterceptor(reportViewAccessInterceptor)
            .addPathPatterns(REPORT_PATHS)
            .excludePathPatterns(EXCLUDED_PATH)
            .order(2);
    }
}
"#,
    );
    write_rel(
        repo.path(),
        "src/main/java/demo/ReportController.java",
        r#"package demo;
import org.springframework.web.bind.annotation.*;
@RestController
public class ReportController {
    @PostMapping("/api/bo/reports/summary")
    public String protectedByInterceptor(int n) {
        int acc = 0;
        int a1 = n + 1;
        int a2 = a1 + 2;
        int a3 = a2 + 3;
        int a4 = a3 + 4;
        if (a4 > 10) {
            for (int i = 0; i < n; i++) {
                acc = acc + i;
            }
            return "HI:" + acc;
        }
        return "LO:" + a4;
    }

    @PostMapping("/api/bo/reports/view-access")
    public String excludedFromInterceptor() {
        return "OPEN";
    }

    @PostMapping("/api/ho/unguarded")
    public String unguardedOutsideInterceptor() {
        return "UNSAFE";
    }

    @PostMapping("/api/ho/guarded1")
    @PermissionRequired("R1")
    public String g1() { return "1"; }

    @PostMapping("/api/ho/guarded2")
    @PermissionRequired("R2")
    public String g2() { return "2"; }

    @PostMapping("/api/ho/guarded3")
    @PermissionRequired("R3")
    public String g3() { return "3"; }
}
"#,
    );
    write_rel(
        repo.path(),
        "src/test/java/demo/ReportControllerBigIT.java",
        r#"package demo;
import org.junit.jupiter.api.Test;
import static org.junit.jupiter.api.Assertions.assertNotNull;
public class ReportControllerBigIT {
    ReportController ctrl = new ReportController();
    @Test void veryLongIntegrationTestMethodNumberOneForGroupingVerification() { assertNotNull(ctrl.protectedByInterceptor(5)); }
    @Test void veryLongIntegrationTestMethodNumberTwoForGroupingVerification() { assertNotNull(ctrl.protectedByInterceptor(6)); }
    @Test void veryLongIntegrationTestMethodNumberThreeForGroupingVerification() { assertNotNull(ctrl.protectedByInterceptor(7)); }
    @Test void veryLongIntegrationTestMethodNumberFourForGroupingVerification() { assertNotNull(ctrl.protectedByInterceptor(8)); }
}
"#,
    );
    git(repo.path(), &["add", "."]);
    git(repo.path(), &["commit", "-m", "v1"]);

    // Commit 2: delete LegacyService.java and modify ReportController.java
    fs::remove_file(repo.path().join("src/main/java/demo/LegacyService.java")).unwrap();
    write_rel(
        repo.path(),
        "src/main/java/demo/ReportController.java",
        &fs::read_to_string(repo.path().join("src/main/java/demo/ReportController.java"))
            .unwrap()
            .replace("return \"UNSAFE\";", "return \"STILL_UNSAFE\";"),
    );
    git(repo.path(), &["add", "-A"]);
    git(repo.path(), &["commit", "-m", "v2"]);

    let r = repo.path().to_str().unwrap();

    // 1. Historical `git_ref` read via pure-Rust `gix` on a DELETED file (`LegacyService.java` at HEAD~1)!
    let hist = run_srcproof_json(
        cache.path(),
        &[
            "read",
            "--root",
            r,
            "--targets",
            "src/main/java/demo/LegacyService.java:oldLogic",
            "--git-ref",
            "HEAD~1",
            "--flow-map",
        ],
    );
    assert_eq!(hist["git_ref"], json!("HEAD~1"));
    let hsec = &hist["sections"][0];
    assert!(
        hsec["code"].as_str().unwrap_or("").contains("return \"BIG\""),
        "expected historical code from HEAD~1 via gix: {hsec}"
    );
    assert!(
        hsec["flow_map"]["shape"]["decisions"].as_u64().unwrap_or(0) >= 1,
        "expected historical CFG Flow Map from HEAD~1: {hsec}"
    );

    // 2. Hard budget_tokens enforcement across BOTH Flow Map + code
    let tight = Command::new(srcproof_bin())
        .args([
            "read",
            "--root",
            r,
            "--targets",
            "src/main/java/demo/ReportController.java:protectedByInterceptor",
            "--flow-map",
            "--budget-tokens",
            "200",
            "--compact",
        ])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .output()
        .unwrap();
    assert!(tight.status.success());
    let tight_txt = String::from_utf8_lossy(&tight.stdout);
    let actual_toks = (tight_txt.len() + 3) / 4;
    assert!(
        actual_toks <= 360,
        "hard budget_tokens=200 should keep compact output tight (got ~{actual_toks} tokens):\n{tight_txt}"
    );

    // 3. WebMvcConfigurer interceptors + exclusions + deleted prod file accounting in review-pack!
    let rp = run_srcproof_json(
        cache.path(),
        &["review-pack", "--root", r, "--base", "HEAD~1", "--head", "HEAD"],
    );
    assert!(
        rp["security_filter_rules_count"].as_u64().unwrap_or(0) >= 3,
        "expected interceptor include + exclude + global rules: {rp}"
    );
    let unguarded: Vec<&str> = rp["unguarded_http_endpoints"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|e| e["symbol"].as_str())
        .collect();
    assert!(
        !unguarded.iter().any(|s| s.contains("protectedByInterceptor")),
        "ReportViewAccessInterceptor should guard /api/bo/reports/summary: {unguarded:?}"
    );
    assert!(
        unguarded.iter().any(|s| s.contains("unguardedOutsideInterceptor")),
        "global ApiKeyInterceptor MUST NOT silence unguarded /api/ho/unguarded: {unguarded:?}"
    );
    assert_eq!(rp["review_manifest"]["production_deleted_files_count"], json!(1));
    assert_eq!(rp["review_manifest"]["production_files_count"], json!(2));
    assert_eq!(rp["review_manifest"]["other_files_count"], json!(0));

    // 4. Compact test-caller grouping in symbol-context --compact
    let sc = Command::new(srcproof_bin())
        .args([
            "symbol-context",
            "--root",
            r,
            "--symbol",
            "protectedByInterceptor",
            "--compact",
        ])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .output()
        .unwrap();
    assert!(sc.status.success());
    let sc_txt = String::from_utf8_lossy(&sc.stdout);
    assert!(
        sc_txt.contains("(4 tests:") && sc_txt.contains("+2 more"),
        "expected grouped test callers in compact symbol-context:\n{sc_txt}"
    );
}

// =========================================================================
// TEST 10: Taint Precision (Map.of SQL, replaceAll allowlist, InputStream overload,
//          Real SSRF via URI.create), Rust CFG Flow Map, and CLI --version / positional args
// =========================================================================
#[test]
fn test_taint_precision_ssrf_rust_cfg_and_cli_ergonomics() {
    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();

    // 1. CLI --version & -V must exit 0 cleanly
    for flag in ["--version", "-V", "version"] {
        let ver = Command::new(srcproof_bin()).arg(flag).output().unwrap();
        assert!(ver.status.success(), "{flag} failed: {:?}", ver);
        assert!(
            String::from_utf8_lossy(&ver.stdout).contains("srcproof 0.1.0"),
            "unexpected version output for {flag}: {}",
            String::from_utf8_lossy(&ver.stdout)
        );
    }

    // 2. Rust CFG Flow Map with if_expression, match_expression, for_expression, return_expression
    write_rel(
        repo.path(),
        "src/lib.rs",
        r#"pub fn classify(items: &[i32], threshold: i32) -> &'static str {
    let mut total = 0;
    for &x in items {
        if x < 0 {
            return "neg";
        }
        total += x;
    }
    let label = match total {
        0 => "zero",
        n if n > threshold => "high",
        _ => "ok",
    };
    label
}
"#,
    );

    // 3. Java taint precision suite:
    //    - Safe Map.of catalog SQL lookup (MUST NOT flag SQLi)
    //    - Safe replaceAll allowlist path build (MUST NOT flag path_traversal)
    //    - Safe InputStream upload overload (MUST NOT flow into File overload)
    //    - Real dynamic URI.create(url.trim()) SSRF from KafkaListener (MUST flag ssrf_dynamic_url!)
    write_rel(
        repo.path(),
        "src/main/java/demo/SearchCatalog.java",
        r#"package demo;
import java.util.Map;
import org.springframework.web.bind.annotation.*;
@RestController
public class SearchCatalog {
    static final Map<String, CatalogDef> CATALOGS = Map.of("A", new CatalogDef("users", "name"));
    record CatalogDef(String table, String labelColumn) {}
    @GetMapping("/api/search")
    public Object options(@RequestParam String code) {
        CatalogDef catalog = CATALOGS.get(code);
        String where = "TRUE";
        return jdbc.query("SELECT id, " + catalog.labelColumn + " FROM " + catalog.table + " WHERE " + where);
    }
}
"#,
    );
    write_rel(
        repo.path(),
        "src/main/java/demo/DocRenderer.java",
        r#"package demo;
import java.io.*;
import org.springframework.web.bind.annotation.*;
@RestController
public class DocRenderer {
    @PostMapping("/api/render")
    public void render(MultipartFile file) throws Exception {
        InputStream in = file.getInputStream();
        compile(in);
    }
    public Object compile(InputStream in) { return in; }
    public Object compile(String absolutePath) {
        return new File(absolutePath);
    }
}
"#,
    );
    write_rel(
        repo.path(),
        "src/main/java/demo/WorkerListener.java",
        r#"package demo;
import java.net.URI;
import java.nio.file.Path;
public class WorkerListener {
    @KafkaListener(topics = "certs")
    public void consume(String traceId, String certUrl) {
        backupCertificate(traceId, certUrl);
    }
    private void backupCertificate(String traceId, String certUrl) {
        String safeTrace = traceId.replaceAll("[^a-zA-Z0-9_-]", "_");
        Path dir = Path.of("/tmp/backup").resolve(safeTrace);
        URI parsedOnly = URI.create(traceId);
        var req = java.net.http.HttpRequest.newBuilder(URI.create(certUrl.trim())).GET().build();
    }
}
"#,
    );

    let r = repo.path().to_str().unwrap();

    // Test positional CLI target + Rust CFG Flow Map accuracy
    let rd = run_srcproof_json(
        cache.path(),
        &["read", "src/lib.rs:classify", "--root", r, "--flow-map"],
    );
    let shape = &rd["sections"][0]["flow_map"]["shape"];
    assert!(
        shape["decisions"].as_u64().unwrap_or(0) >= 2,
        "Rust if + match must produce >=2 decisions in CFG Flow Map: {shape}"
    );
    assert!(
        shape["loops"].as_u64().unwrap_or(0) >= 1,
        "Rust for loop must produce >=1 loop in CFG Flow Map: {shape}"
    );
    assert!(
        shape["returns"].as_u64().unwrap_or(0) >= 1,
        "Rust return must produce >=1 return in CFG Flow Map: {shape}"
    );

    // Test Taint precision: 0 false positives (Map.of SQL, replaceAll path, InputStream overload) + 1 real SSRF!
    let taint = run_srcproof_json(cache.path(), &["taint", "--root", r]);
    let findings = taint["findings"].as_array().unwrap();
    assert!(
        !findings.iter().any(|f| f["sink_kind"] == "sql_injection"),
        "Map.of constant catalog SQL should NOT be flagged as SQLi: {findings:?}"
    );
    assert!(
        !findings.iter().any(|f| f["sink_kind"] == "path_traversal"),
        "replaceAll allowlist & InputStream overload should NOT be flagged as path_traversal: {findings:?}"
    );
    assert!(
        findings.iter().any(|f| f["sink_kind"] == "ssrf_dynamic_url" && f["sink_code"].as_str().unwrap_or("").contains("URI.create")),
        "Dynamic URI.create(certUrl.trim()) from @KafkaListener MUST be caught as ssrf_dynamic_url: {findings:?}"
    );
}

// =========================================================================
// 11. Semble + srcproof Grounded Semantic Search, find_related Parity Alerts,
//     Hybrid RRF Fusion, Graceful Fallback, and Persistent MCP Sidecar
// =========================================================================
#[cfg(unix)]
#[test]
fn test_semble_grounded_semantic_hybrid_parity_and_mcp_sidecar() {
    use std::os::unix::fs::PermissionsExt;

    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let bin_dir = TempDir::new().unwrap();
    let root = repo.path();

    write_rel(
        root,
        "src/main/java/demo/OrderController.java",
        r#"package demo;
import org.springframework.security.access.prepost.PreAuthorize;
import org.springframework.web.bind.annotation.*;

@RestController
@RequestMapping("/api/orders")
public class OrderController {
    private final OrderService svc;
    public OrderController(OrderService svc) { this.svc = svc; }

    @PostMapping("/approve")
    @PreAuthorize("hasAuthority('ORDER_APPROVE')")
    public String approveOrder(String id) {
        return svc.approve(id);
    }

    @PostMapping("/send-back")
    public String sendBackOrder(String id) {
        return svc.sendBack(id);
    }
}
"#,
    );

    write_rel(
        root,
        "src/main/java/demo/OrderService.java",
        r#"package demo;
import org.springframework.transaction.annotation.Transactional;

public class OrderService {
    @Transactional
    public String approve(String id) {
        return "approved:" + id;
    }

    public String sendBack(String id) {
        return "returned:" + id;
    }
}
"#,
    );

    write_rel(
        root,
        "src/test/java/demo/OrderControllerTest.java",
        r#"package demo;
public class OrderControllerTest {
    public void testSendBack() {
        new OrderController(new OrderService()).sendBackOrder("1");
    }
}
"#,
    );

    // Offline deterministic mock semble supporting BOTH CLI (`search`/`find-related`) AND MCP JSON-RPC stdio!
    let mock_semble = bin_dir.path().join("mock-semble.py");
    fs::write(
        &mock_semble,
        r#"#!/usr/bin/env python3
import sys, json

HITS = {
    "results": [
        {"file_path": "src/main/java/demo/OrderController.java", "start_line": 12, "end_line": 14, "score": 0.042},
        {"file_path": "src/main/java/demo/OrderController.java", "start_line": 13, "end_line": 15, "score": 0.031},
        {"file_path": "src/main/java/demo/OrderController.java", "start_line": 18, "end_line": 20, "score": 0.039},
        {"file_path": "src/test/java/demo/OrderControllerTest.java", "start_line": 3, "end_line": 5, "score": 0.040}
    ]
}

if len(sys.argv) > 1 and sys.argv[1] in ("search", "find-related"):
    print(json.dumps(HITS))
    sys.exit(0)

# MCP JSON-RPC stdio server mode
for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    req = json.loads(raw)
    m = req.get("method", "")
    if m == "notifications/initialized":
        continue
    rid = req.get("id")
    if m == "initialize":
        resp = {"jsonrpc": "2.0", "id": rid, "result": {"protocolVersion": "2024-11-05", "capabilities": {"tools": {}}, "serverInfo": {"name": "mock-semble", "version": "0.9.0"}}}
    elif m == "tools/call":
        resp = {"jsonrpc": "2.0", "id": rid, "result": {"content": [{"type": "text", "text": json.dumps(HITS)}]}}
    else:
        resp = {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": m}}
    print(json.dumps(resp), flush=True)
"#,
    )
    .unwrap();
    let mut perms = fs::metadata(&mock_semble).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&mock_semble, perms).unwrap();

    let r = root.to_str().unwrap();
    let mock_bin = mock_semble.to_str().unwrap();

    // 1. CLI mode='semantic' search: grounds chunks -> deduplicates 2 overlapping chunks in approveOrder -> catches GUARD_ASYMMETRY!
    let out = Command::new(srcproof_bin())
        .args(["explore", "order approval workflow", "--root", r, "--mode", "semantic"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .env("SRCPROOF_SEMBLE_BIN", mock_bin)
        .output()
        .unwrap();
    assert!(out.status.success(), "semantic CLI failed: {}", String::from_utf8_lossy(&out.stderr));
    let sem: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(sem["mode"], "semantic");
    assert_eq!(sem["backend"], "semble-cli");
    assert_eq!(sem["raw_hits_total"], 4);
    assert_eq!(sem["grounded_hits_total"], 3, "2 overlapping chunks in approveOrder must dedup to 1: {sem}");
    let hits = sem["grounded_hits"].as_array().unwrap();
    // Production endpoints must outrank test chunk despite raw score 0.040
    assert_eq!(hits[0]["qualified_name"], "OrderController.approveOrder");
    assert_eq!(hits[0]["chunk_hits"], 2);
    assert_eq!(hits[0]["guard_count"], 1);
    assert_eq!(hits[1]["qualified_name"], "OrderController.sendBackOrder");
    assert_eq!(hits[1]["guard_count"], 0);
    assert!(
        sem["parity_alerts"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a.as_str().unwrap_or("").contains("GUARD_ASYMMETRY") && a.as_str().unwrap_or("").contains("sendBackOrder")),
        "grounded semantic search MUST flag GUARD_ASYMMETRY on unguarded sibling endpoint: {sem}"
    );
    assert!(
        sem["next_actions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a.as_str().unwrap_or("").contains("mode=\"compare\"")),
        "GUARD_ASYMMETRY should recommend srcproof_read mode='compare': {sem}"
    );

    // 2. CLI mode='hybrid': RRF fusion combining structural find + semble semantic!
    let out_hyb = Command::new(srcproof_bin())
        .args(["explore", "approve", "--root", r, "--mode", "hybrid"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .env("SRCPROOF_SEMBLE_BIN", mock_bin)
        .output()
        .unwrap();
    assert!(out_hyb.status.success());
    let hyb: Value = serde_json::from_slice(&out_hyb.stdout).unwrap();
    assert_eq!(hyb["mode"], "hybrid");
    assert_eq!(hyb["fusion"]["method"], "rrf_k60");
    assert!(hyb["fusion"]["both"].as_u64().unwrap_or(0) >= 1, "approveOrder should appear in both structural & semantic: {hyb}");
    assert!(hyb["fusion"]["semantic_only"].as_u64().unwrap_or(0) >= 1, "sendBackOrder should surface as semantic_only: {hyb}");

    // 3. Graceful degradation when SRCPROOF_SEMBLE_BIN=none
    let out_none = Command::new(srcproof_bin())
        .args(["explore", "approve", "--root", r, "--mode", "hybrid"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .env("SRCPROOF_SEMBLE_BIN", "none")
        .output()
        .unwrap();
    assert!(out_none.status.success());
    let hyb_none: Value = serde_json::from_slice(&out_none.stdout).unwrap();
    assert_eq!(hyb_none["backend"], "structural-fallback");
    assert!(hyb_none["grounded_hits_total"].as_u64().unwrap_or(0) >= 1);

    // 4. Persistent MCP sidecar roundtrip (`srcproof mcp` -> `srcproof_explore mode=semantic` uses `backend=semble-mcp` and shuts down cleanly!)
    let mut child = Command::new(srcproof_bin())
        .arg("mcp")
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .env("SRCPROOF_SEMBLE_BIN", mock_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);

    let reqs = [
        json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"test","version":"1"}}}),
        json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
        json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"srcproof_explore","arguments":{"root":r,"mode":"semantic","file":"src/main/java/demo/OrderController.java","line":13}}}),
    ];
    for req in &reqs {
        writeln!(stdin, "{}", serde_json::to_string(req).unwrap()).unwrap();
    }
    stdin.flush().unwrap();
    drop(stdin); // Triggers clean EOF shutdown of BOTH srcproof and mock-semble sidecar!

    let mut line = String::new();
    let mut found_mcp_backend = false;
    while reader.read_line(&mut line).unwrap() > 0 {
        let v: Value = serde_json::from_str(line.trim()).unwrap();
        if v["id"] == 2 {
            let txt = v["result"]["content"][0]["text"].as_str().unwrap_or("");
            assert!(txt.contains("backend=semble-mcp"), "MCP server mode should use persistent semble-mcp sidecar: {txt}");
            assert!(txt.contains("GUARD_ASYMMETRY"), "Compact text should surface GUARD_ASYMMETRY: {txt}");
            assert!(txt.contains("UNGUARDED!"), "Compact text should flag UNGUARDED! endpoint: {txt}");
            found_mcp_backend = true;
        }
        line.clear();
    }
    assert!(found_mcp_backend, "expected MCP tools/call response id=2");
    let status = child.wait().unwrap();
    assert!(status.success(), "srcproof mcp + semble sidecar must exit cleanly on EOF");
}

// =========================================================================
// 12. Production Audit Hardening:
//     - ServiceException catch is NOT flagged as tx_swallowed_exception (broad Exception IS)
//     - Untracked new files appear in review-pack with diff snippets
//     - Compressed file_extract_cache + LRU snapshot eviction + cache-gc CLI
//     - Semble timeout guard prevents hanging MCP/CLI
// =========================================================================
#[cfg(unix)]
#[test]
fn test_audit_cache_compression_lru_untracked_snippet_swallow_precision_and_semble_timeout() {
    use std::os::unix::fs::PermissionsExt;
    use std::time::Instant;

    let repo = TempDir::new().unwrap();
    let cache = TempDir::new().unwrap();
    let bin_dir = TempDir::new().unwrap();
    let root = repo.path();

    git(root, &["init", "-b", "main"]);
    write_rel(
        root,
        "src/main/java/demo/GateService.java",
        r#"package demo;
import org.springframework.transaction.annotation.Transactional;

public class GateService {
    @Transactional
    public String safeBusinessGate() {
        try {
            return checkRule();
        } catch (ServiceException blocked) {
            return "blocked";
        }
    }

    @Transactional
    public String dangerousSwallow() {
        try {
            return checkRule();
        } catch (Exception e) {
            return "silently_ignored";
        }
    }

    private String checkRule() { return "ok"; }
}
"#,
    );
    git(root, &["add", "-A"]);
    git(root, &["commit", "-m", "init"]);

    // 1. Verify ServiceException is NOT flagged, while broad Exception IS flagged!
    let r = root.to_str().unwrap();
    let af = run_srcproof_json(cache.path(), &["preflight-pack", "--root", r]);
    let bounds = af["execution_boundaries"].as_array().unwrap();
    assert!(
        !bounds.iter().any(|b| b["kind"] == "tx_swallowed_exception" && b["callable_name"].as_str().unwrap_or("").contains("safeBusinessGate")),
        "Specific ServiceException catch must NOT be flagged as tx_swallowed_exception: {bounds:?}"
    );
    assert!(
        bounds.iter().any(|b| b["kind"] == "tx_swallowed_exception" && b["callable_name"].as_str().unwrap_or("").contains("dangerousSwallow")),
        "Broad catch(Exception) inside @Transactional MUST be flagged: {bounds:?}"
    );

    // 2. Untracked brand-new file appears in review-pack --base HEAD with snippet preview!
    write_rel(
        root,
        "src/main/java/demo/BrandNewService.java",
        r#"package demo;
public class BrandNewService {
    public String freshEndpointHelper() {
        return "brand-new";
    }
}
"#,
    );
    let rp = run_srcproof_json(cache.path(), &["review-pack", "--root", r, "--base", "HEAD"]);
    let snippets = rp["hotspot_diff_hunks"].as_array().unwrap();
    assert!(
        snippets.iter().any(|s| {
            s["file"].as_str().unwrap_or("").ends_with("BrandNewService.java")
                && s["diff"].as_str().unwrap_or("").contains("(untracked)")
        }),
        "review-pack --base HEAD must include snippet preview for untracked new hotspot files: {snippets:?}"
    );

    // 3. Create 2 more distinct snapshots with SRCPROOF_MAX_CACHE_SNAPSHOTS=2 and verify LRU eviction + cache-gc!
    for idx in 1..=2 {
        write_rel(
            root,
            &format!("src/main/java/demo/Snap{idx}.java"),
            &format!("package demo;\npublic class Snap{idx} {{ public int v() {{ return {idx}; }} }}\n"),
        );
        let out = Command::new(srcproof_bin())
            .args(["status", "--root", r])
            .env("SRCPROOF_CACHE_DIR", cache.path())
            .env("SRCPROOF_MAX_CACHE_SNAPSHOTS", "2")
            .output()
            .unwrap();
        assert!(out.status.success());
    }
    let gc_out = Command::new(srcproof_bin())
        .args(["cache-gc", "--keep-snapshots", "1"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .output()
        .unwrap();
    assert!(gc_out.status.success(), "cache-gc failed: {}", String::from_utf8_lossy(&gc_out.stderr));
    let gc: Value = serde_json::from_slice(&gc_out.stdout).unwrap();
    assert_eq!(gc["snapshots_kept"], 1, "cache-gc --keep-snapshots 1 must keep 1 snapshot: {gc}");
    assert!(gc["extracts_kept"].as_u64().unwrap_or(0) >= 1, "extracts should be cached (compressed): {gc}");

    // 4. Hung semble script under SRCPROOF_SEMBLE_TIMEOUT_MS=250 returns cleanly instead of wedging!
    let hung_semble = bin_dir.path().join("hung-semble.sh");
    fs::write(&hung_semble, "#!/bin/sh\nsleep 15\n").unwrap();
    let mut perms = fs::metadata(&hung_semble).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&hung_semble, perms).unwrap();

    let t0 = Instant::now();
    let out_to = Command::new(srcproof_bin())
        .args(["explore", "business gate", "--root", r, "--mode", "semantic"])
        .env("SRCPROOF_CACHE_DIR", cache.path())
        .env("SRCPROOF_SEMBLE_BIN", hung_semble.to_str().unwrap())
        .env("SRCPROOF_SEMBLE_TIMEOUT_MS", "250")
        .output()
        .unwrap();
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(out_to.status.success(), "timed-out semantic explore should return graceful JSON error");
    assert!(elapsed_ms < 4000, "hung semble must abort swiftly under 250ms timeout, took {elapsed_ms}ms");
    let sem_to: Value = serde_json::from_slice(&out_to.stdout).unwrap();
    assert!(
        sem_to["error"].as_str().unwrap_or("").contains("timed out"),
        "expected timeout error message in JSON: {sem_to}"
    );
}
