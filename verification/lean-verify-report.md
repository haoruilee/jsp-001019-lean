# Pre-Submission `lean-verify` Report — JSP-001019 (Erdős Problem #1214 / The Support Problem)

## Verdict

**Verification passed.**

At immutable proof commit **`1306a71a14db27aa093ea263edc3679d0635d68d`** (`https://github.com/haoruilee/jsp-001019-lean`, PR #1 server-signed merge `86b914360c7ad0b723fb8b568007955e4470b73d`, identical git tree, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #1214** (`JSP-001019`, Corrales-Rodrigáñez & Schoof, *J. Number Theory* **64** (1997), 276–290):

1. **Exact `FormalConjectures` / Palomar verification target (`Challenge.lean` / `Solution.lean`)**:
   - `Erdos1214.erdos_1214 : ∀ x y : ℕ, x ≥ 1 → y ≥ 1 → (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) → x = y`
2. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP001019Audit.fc_erdos_1214_bridge`: matches `FormalConjectures/ErdosProblems/1214.lean` verbatim with `#guard_msgs in #print axioms`.
3. **Core Proof Theorem (`JSP001019/Main.lean`)**:
   - `JSP001019.erdos_1214_proof`: proved via Bang/Zsigmondy primitive prime divisors (dependent case) and Kummer tower Dedekind zeta residue comparison at `s = 1` (independent case).

All targets build cleanly (`lake build Challenge JSP001019 Solution verification.SemanticBridge`, 7,864 jobs; zero errors, zero warnings outside the intended `Challenge.lean:33:8: declaration uses sorry`), pass `lake env lean --trust=0 -DwarningAsError=true` across all 7 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 6 non-Challenge leaf modules (`JSP001019.Zsigmondy`, `JSP001019.ZetaCompare`, `JSP001019.Kummer`, `JSP001019.Main`, `verification.SemanticBridge`, `Solution`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 3 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `86b914360c7ad0b723fb8b568007955e4470b73d` add only documentation, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `1306a71a14db27aa093ea263edc3679d0635d68d`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-001019` (`problems/catalog-1001-1022.md`) records Erdős Problem #1214 (*"If corresponding powers of two bases minus one always have identical prime-factor sets, must the bases be equal?"*, solved by `[CoSc97]`).
   - `Challenge.lean`, `Solution.lean`, and `verification/SemanticBridge.lean` reproduce `Erdos1214.erdos_1214` verbatim from `FormalConjectures/ErdosProblems/1214.lean`.
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) machine-checks the pure-Mathlib theorem with zero custom identifiers in its type.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `1306a71a14db27aa093ea263edc3679d0635d68d` and server-signed PR #1 merge `86b914360c7ad0b723fb8b568007955e4470b73d` (`git diff --stat` empty).
   - `lake build Challenge JSP001019 Solution verification.SemanticBridge` (7,864 jobs) succeeded with 0 errors and only the intended `Challenge.lean` `sorry` warning (no `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 7 non-Challenge `.lean` files.
   - `leanchecker` exited with code 0 on all 6 non-Challenge leaf modules (`Zsigmondy` `2.41s`, `ZetaCompare` `2.25s`, `Kummer` `2.40s`, `Main` `2.15s`, `verification.SemanticBridge` `2.05s`, `Solution` `2.08s`; umbrella `JSP001019.lean` declares zero constants and only re-exports the four proof modules).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 8872daf64e5eaaac78b76d06e0c8ad61adbb7541675195b217f185390a360204`, run against PR #1 merge `86b914360c7ad0b723fb8b568007955e4470b73d`, identical tree to Commit A) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 3 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-001019` (`problems/catalog-1001-1022.md`), `[CoSc97]` (`doi:10.1006/jnth.1997.2114`), and `FormalConjectures/ErdosProblems/1214.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 7 non-Challenge `.lean` files, `leanchecker` passed on all 6 leaf modules, and both `con-ron` and `nanoda_bin` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP001019.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `1306a71a14db27aa093ea263edc3679d0635d68d`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `7bfb161ecf7d77cfc09ff405d0e9c708cb4c226b46ec238c538740fc3e3bb919`
- `lake-manifest.json`: `619d049d92e09287a69671cb440d50d84a9ecec25c1ae638fdce6a1ce3cb93f9`
- `JSP001019.lean`: `9a3c2dab8b7979f5647719091ee66e8e51c905f3a5ab99f60b14fd7a648ea207`
- `JSP001019/Zsigmondy.lean`: `f40465885ca52f2f37d8ef0d3713cc0c18ba5537d66bd7d22f452556f8b22c15`
- `JSP001019/ZetaCompare.lean`: `04edb8a9ceb3b8d86e62ec57911a28ec6189fab775022b5279f0154b2049af16`
- `JSP001019/Kummer.lean`: `9b4ad054fb2503c956c38153e4e913111018f0d76e94fbea58ceb055ae4b96ed`
- `JSP001019/Main.lean`: `f0c93acf8de33aadcef7e36536858b0416ed96326e43a3ea2c907831571648cb`
- `verification/SemanticBridge.lean`: `eabb73ebd896aef5139002a812d15dff6175c1b8b8e278d2aa8318e1a6990e2d`
- `Challenge.lean`: `583645cc8d7bea69e45aa23291838d716e7a8e6ef10cdc87071c9f50eed83ae8`
- `Solution.lean`: `f3c93f18ebbdce8874a8cc2b4f7238b54f594e02f2e1b119f266fe53eefc4ef0`
- `comparator.json`: `291f888f97329ceac37c75dadfabde4b4885546a7896f331c41bd1cec1cebe32`
- `formalization.yaml`: `db7f79d1523d075bbd123f161b2314851cdfe51251a32618d06ef1476237a2b0`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos1214.erdos_1214` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP001019Audit.fc_erdos_1214_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP001019.erdos_1214_proof` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
