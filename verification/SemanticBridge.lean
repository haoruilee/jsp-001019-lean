module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Basic
public import JSP001019

@[expose] public section

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-001019 (Erdős Problem #1214)

Verifies without modifying any proof file that `JSP001019.erdos_1214_proof` directly implies
the verbatim `FormalConjectures/ErdosProblems/1214.lean` statement using only standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace JSP001019Audit

/-- Verbatim `FormalConjectures/ErdosProblems/1214.lean` target statement. -/
theorem fc_erdos_1214_bridge :
    ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
      (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) →
      x = y :=
  JSP001019.erdos_1214_proof

/-- info: 'JSP001019Audit.fc_erdos_1214_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fc_erdos_1214_bridge

/-- info: 'JSP001019.erdos_1214_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JSP001019.erdos_1214_proof

end JSP001019Audit
