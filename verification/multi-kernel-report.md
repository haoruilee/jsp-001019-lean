# Independent 3-Kernel Verification Report — JSP-001019 (Exact Commit `1306a71a14db`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`1306a71a14db27aa093ea263edc3679d0635d68d`, identical tree to server-signed PR #1 merge `86b914360c7ad0b723fb8b568007955e4470b73d`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-001019` / Erdős Problem #1214 / Corrales-Rodrigáñez–Schoof support problem).

- **Proof Commit A**: `1306a71a14db27aa093ea263edc3679d0635d68d`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`Solution verification.SemanticBridge -- Erdos1214.erdos_1214 JSP001019Audit.fc_erdos_1214_bridge JSP001019.erdos_1214_proof`, **3/3** target and bridge declarations present)
- **Export artifact**: `644,182,492` bytes (`11,967,051` lines), deterministic SHA-256 `15a4f662bb9203501218059fc2e9a9df2d0e8a62e9f3520bed468901f500eb29` (verified identical across two exports: `18.12s` / `4,401,324 KB` RSS and `17.88s` / `4,402,268 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (resolved from `in` name records; exactly 3 axiom declarations)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **7/7** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **6/6** non-Challenge leaf modules:
  - `JSP001019.Zsigmondy`: `2.41s`, `3,267,276 KB` RSS
  - `JSP001019.ZetaCompare`: `2.25s`, `3,560,248 KB` RSS
  - `JSP001019.Kummer`: `2.40s`, `3,644,996 KB` RSS
  - `JSP001019.Main`: `2.15s`, `3,612,488 KB` RSS
  - `verification.SemanticBridge`: `2.05s`, `3,606,144 KB` RSS
  - `Solution`: `2.08s`, `3,605,948 KB` RSS
  *(Umbrella `JSP001019.lean` declares zero constants — only re-exports the four proof modules — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`23.78s`**, peak RSS **`2,036,884 KB` (~1.94 GiB)**, **`con-ron: accepted 76037 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`55.58s`**, peak RSS **`667,784 KB` (~652 MiB)** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `print_success_message: true`; **`Checked 78383 declarations with no typechecker errors, 1 pretty printer errors: ["Unable to print axioms"]`**).

## Verified Declarations (3/3 Present in Export)

1. `Erdos1214.erdos_1214`
2. `JSP001019.erdos_1214_proof`
3. `JSP001019Audit.fc_erdos_1214_bridge`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 76037 declarations (--verified)
con_ron_time=23.78s rss=2036884KB
```

```text
Checked 78383 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=55.58s rss=667784KB
(exit code 0)
```
