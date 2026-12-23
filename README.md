# JSP-001019 — Formal Proof of Erdős Problem #1214 (The Support Problem for Integers)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #1214** (`JSP-001019`, Corrales-Rodrigáñez & Schoof 1997):

> Let $x, y \ge 1$ be integers such that, for all $n \ge 1$, the set of primes dividing $x^n - 1$ equals the set of primes dividing $y^n - 1$. Must $x = y$?

The answer is **yes**, proved originally by C. Corrales-Rodrigáñez and R. Schoof (*J. Number Theory* **64** (1997), 276–290). This formalization proves the result unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`).

## Main Theorem

In [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean), and [`JSP001019/Main.lean`](JSP001019/Main.lean), matching `FormalConjectures/ErdosProblems/1214.lean` verbatim:

```lean
theorem Erdos1214.erdos_1214 :
    ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
      (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) →
      x = y
```

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP001019/Zsigmondy.lean` | 637 | Elementary proof of Bang/Zsigmondy's theorem (`exists_prime_orderOf_eq`): for $u \ge 2$ and $n \ge 7$, there exists a prime $p$ with $\operatorname{ord}_p(u) = n$. |
| `JSP001019/ZetaCompare.lean` | 856 | Uses Mathlib's simple pole of the Dedekind zeta function at $s = 1$ (`tendsto_sub_one_mul_dedekindZeta_nhdsGT`, `dedekindZeta_residue_pos`) to prove `false_of_degree_one_split`: for $q \ge 2$ and finite $B$, not every degree-1 prime ideal of $\mathcal{O}_L$ outside $B$ splits into $\ge q$ degree-1 primes of $\mathcal{O}_M$. |
| `JSP001019/Kummer.lean` | 1,076 | Kummer irreducibility, unramified valuations in $F = \mathbb{Q}(\zeta_q)$, conductor integer $d > 0$ for $\mathcal{O}_L[\beta] \subseteq \mathcal{O}_M$, Kummer–Dedekind complete splitting away from $B = \operatorname{primeFactors}(qxyd)$, and `false_of_indep_orders`. |
| `JSP001019/Main.lean` | 263 | Reduces $x = 1$ and $x \neq y$ to equal prime support and equal multiplicative orders mod $p \nmid x$; solves the multiplicatively dependent case via Zsigmondy at $7n'$ and the independent case via `false_of_indep_orders`. |
| `JSP001019.lean` | 16 | Umbrella module re-exporting all four proof modules. |
| `verification/SemanticBridge.lean` | 46 | Pure-Mathlib bridge `JSP001019Audit.fc_erdos_1214_bridge` with `#guard_msgs in #print axioms`. |
| `Challenge.lean` / `Solution.lean` | 39 / 39 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting `Erdos1214.erdos_1214`. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `1306a71a14db27aa093ea263edc3679d0635d68d` (PR #1 server-signed merge `86b914360c7ad0b723fb8b568007955e4470b73d`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-001019-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build Challenge JSP001019 Solution verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP001019.lean Solution.lean verification/SemanticBridge.lean
```

All three target and bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (6/6 leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`76,037` declarations, `23.78s`), and `nanoda_bin 0.4.17` (`78,383` declarations with no typechecker errors, `55.58s`).

## Attribution

- **Mathematical proof**: C. Corrales-Rodrigáñez and R. Schoof, *The support problem and its elliptic analogue*, J. Number Theory **64** (1997), 276–290 (`https://doi.org/10.1006/jnth.1997.2114`).
- **Problem origin**: Erdős Problem #1214 (`FormalConjectures/ErdosProblems/1214.lean`).
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
