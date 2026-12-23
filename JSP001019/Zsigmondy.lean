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
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Primitive Prime Divisors (Zsigmondy/Bang) for `n ≥ 7`

For every integer `u ≥ 2` and `n ≥ 7`, there exists a prime `p` such that
`orderOf (u : ZMod p) = n` (in particular, `p ∣ u ^ n - 1` and `p ∤ u ^ d - 1`
for every `1 ≤ d < n`).
-/

namespace JSP001019

open Polynomial Complex
open scoped BigOperators

private lemma cyclotomic_eval_cast (R : Type*) [CommRing R] (n : ℕ) (u : ℤ) :
    (cyclotomic n R).eval (u : R) = (((cyclotomic n ℤ).eval u : ℤ) : R) := by
  have h := Polynomial.eval_map_apply (f := Int.castRingHom R) (p := cyclotomic n ℤ) (x := u)
  rw [map_cyclotomic_int n R] at h
  simpa using h

private lemma cyclotomic_eval_cast_nat (R : Type*) [CommRing R] (n : ℕ) (u : ℕ) :
    (cyclotomic n R).eval (u : R) = (((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : R) := by
  simpa using cyclotomic_eval_cast R n (u : ℤ)

private lemma prim_norm_eq_one {z : ℂ} {n : ℕ} (hprim : IsPrimitiveRoot z n) (hn : 0 < n) :
    ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ n = 1 := by
    rw [← norm_pow, hprim.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp h1

private lemma multiset_norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma cyclotomic_eval_abs_eq_norm_prod {u n : ℕ} :
    |(((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ℝ)| =
      ((cyclotomic n ℂ).roots.map fun z ↦ ‖(u : ℂ) - z‖).prod := by
  have hsp : (cyclotomic n ℂ).Splits := IsAlgClosed.splits _
  have hprod : cyclotomic n ℂ = ((cyclotomic n ℂ).roots.map fun z ↦ X - C z).prod := by
    simpa [(cyclotomic.monic n ℂ).leadingCoeff] using hsp.eq_prod_roots
  have hnorm : ‖(cyclotomic n ℂ).eval (u : ℂ)‖ =
      ((cyclotomic n ℂ).roots.map fun z ↦ ‖(u : ℂ) - z‖).prod := by
    conv_lhs => rw [hprod]
    rw [eval_multiset_prod, multiset_norm_prod, Multiset.map_map]
    refine congrArg Multiset.prod ?_
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ ↦ by simp
  rw [cyclotomic_eval_cast_nat ℂ n u] at hnorm
  simpa [Complex.norm_intCast] using hnorm

private lemma cyclotomic_eval_gt_one_abs {u n : ℕ} (hu : 2 ≤ u) (hn : 2 ≤ n) :
    (1 : ℤ) < |(cyclotomic n ℤ).eval (u : ℤ)| := by
  have hn_pos : 0 < n := by omega
  have hprod := cyclotomic_eval_abs_eq_norm_prod (u := u) (n := n)
  have hmem : ∀ z ∈ (cyclotomic n ℂ).roots, (1 : ℝ) < ‖(u : ℂ) - z‖ := by
    intro z hz
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hprim : IsPrimitiveRoot z n :=
      (Polynomial.isRoot_cyclotomic_iff (n := n) (R := ℂ)).mp
        (Polynomial.isRoot_of_mem_roots hz)
    have hznorm : ‖z‖ = 1 := prim_norm_eq_one hprim hn_pos
    have hzne1 : z ≠ 1 := by
      intro h1
      have := hprim.eq_orderOf
      rw [h1, orderOf_one] at this
      omega
    have hunit : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hznorm
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have hre_lt : z.re < 1 := by
      by_contra hge
      push Not at hge
      have him : z.im = 0 := by nlinarith
      have hre : z.re = 1 := by nlinarith
      exact hzne1 (Complex.ext hre him)
    have hsq : ‖(u : ℂ) - z‖ ^ 2 = (u : ℝ) ^ 2 - 2 * (u : ℝ) * z.re + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, natCast_re, natCast_im]
      nlinarith
    have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hgt : (1 : ℝ) < ‖(u : ℂ) - z‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg ((u : ℂ) - z)]
  have hne : (cyclotomic n ℂ).roots ≠ 0 := by
    intro h0
    have hsp : (cyclotomic n ℂ).Splits := IsAlgClosed.splits _
    have hcard : (cyclotomic n ℂ).natDegree = 0 := by
      rw [hsp.natDegree_eq_card_roots, h0, Multiset.card_zero]
    rw [Polynomial.natDegree_cyclotomic] at hcard
    exact (Nat.totient_pos.mpr hn_pos).ne' hcard
  obtain ⟨z₀, hz₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have hreal : (1 : ℝ) < |(((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ℝ)| := by
    rw [hprod, ← Multiset.cons_erase hz₀, Multiset.map_cons, Multiset.prod_cons]
    have hge1 : (1 : ℝ) ≤ (((cyclotomic n ℂ).roots.erase z₀).map fun z ↦ ‖(u : ℂ) - z‖).prod := by
      refine Multiset.one_le_prod fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact (hmem z (Multiset.mem_of_mem_erase hz)).le
    nlinarith [hmem z₀ hz₀]
  exact_mod_cast hreal

/-- Key polynomial identity: for `q` prime, `a ≥ 1`, `¬ q ∣ m`,
`cyclotomic (q ^ a * m) ℤ * expand ℤ (q ^ (a - 1)) (cyclotomic m ℤ) = expand ℤ (q ^ a) (cyclotomic m ℤ)`. -/
lemma cyclotomic_prime_pow_mul_expand {q a m : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hqm : ¬ q ∣ m) :
    cyclotomic (q ^ a * m) ℤ * expand ℤ (q ^ (a - 1)) (cyclotomic m ℤ) =
      expand ℤ (q ^ a) (cyclotomic m ℤ) := by
  have h1 : expand ℤ q (cyclotomic m ℤ) = cyclotomic (q * m) ℤ * cyclotomic m ℤ := by
    rw [mul_comm q m, cyclotomic_expand_eq_cyclotomic_mul hq hqm ℤ]
  have h2 : ∀ k : ℕ, expand ℤ (q ^ k) (cyclotomic (q * m) ℤ) = cyclotomic (q ^ (k + 1) * m) ℤ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', expand_mul, ih,
        cyclotomic_expand_eq_cyclotomic hq
          (dvd_mul_of_dvd_left (dvd_pow_self q (Nat.succ_ne_zero k)) m) ℤ]
      rw [show q ^ (k + 1) * m * q = q ^ (k + 1 + 1) * m by ring]
  have h3 : expand ℤ (q ^ a) (cyclotomic m ℤ) =
      expand ℤ (q ^ (a - 1)) (expand ℤ q (cyclotomic m ℤ)) := by
    rw [show q ^ a = q ^ (a - 1) * q by rw [← pow_succ, Nat.sub_add_cancel ha], expand_mul]
  rw [h3, h1, map_mul, h2 (a - 1), Nat.sub_add_cancel ha]

/-- Lifting-the-exponent bound: for odd prime `q` and `A : ℤ` with `q ∣ A - 1`,
`¬ q ^ 2 ∣ ∑_{i=0}^{q-1} A^i`. -/
lemma not_sq_dvd_geom_sum_of_odd_prime {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    {A : ℤ} (hA : (q : ℤ) ∣ A - 1) :
    ¬ ((q : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range q, A ^ i) := by
  obtain ⟨k, hk⟩ := hA
  have hAeq : A = 1 + (q : ℤ) * k := by linarith
  have hterm : ∀ i : ℕ, A ^ i ≡ 1 + (i : ℤ) * (q : ℤ) * k [ZMOD (q : ℤ) ^ 2] := by
    intro i
    induction i with
    | zero => simp [Int.ModEq]
    | succ i ih =>
      have hstep : A ^ i * A ≡ (1 + (i : ℤ) * (q : ℤ) * k) * (1 + (q : ℤ) * k) [ZMOD (q : ℤ) ^ 2] :=
        ih.mul (by rw [hAeq])
      rw [← pow_succ] at hstep
      refine hstep.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-((i : ℤ) * k ^ 2), ?_⟩
      push_cast; ring
  have hsum : ∑ i ∈ Finset.range q, A ^ i ≡
      ∑ i ∈ Finset.range q, (1 + (i : ℤ) * (q : ℤ) * k) [ZMOD (q : ℤ) ^ 2] := by
    have hmod_sum : ∀ s : Finset ℕ,
        ∑ i ∈ s, A ^ i ≡ ∑ i ∈ s, (1 + (i : ℤ) * (q : ℤ) * k) [ZMOD (q : ℤ) ^ 2] := by
      intro s
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (hterm a).add ih
    exact hmod_sum _
  have hmod : ∑ i ∈ Finset.range q, A ^ i ≡ (q : ℤ) [ZMOD (q : ℤ) ^ 2] := by
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have htri : ∑ i ∈ Finset.range q, (i : ℤ) * (q : ℤ) * k =
        (∑ i ∈ Finset.range q, (i : ℤ)) * ((q : ℤ) * k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [htri]
    have hgauss : (∑ i ∈ Finset.range q, i) = q * (q - 1) / 2 := Finset.sum_range_id q
    have hq_dvd_gauss : q ∣ ∑ i ∈ Finset.range q, i := by
      rw [hgauss]
      obtain ⟨t, ht⟩ := hodd
      refine ⟨t, ?_⟩
      have : q - 1 = 2 * t := by omega
      rw [this, show q * (2 * t) = (q * t) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
    obtain ⟨c, hc⟩ := hq_dvd_gauss
    rw [Int.modEq_iff_dvd]
    refine ⟨-(c * k), ?_⟩
    have hcZ : (∑ i ∈ Finset.range q, (i : ℤ)) = (q : ℤ) * (c : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hc
      simpa [Nat.cast_sum, Nat.cast_mul] using this
    rw [hcZ]; ring
  intro hsq
  have h0 : ∑ i ∈ Finset.range q, A ^ i ≡ 0 [ZMOD (q : ℤ) ^ 2] :=
    Int.modEq_zero_iff_dvd.mpr hsq
  have hq0 : (q : ℤ) ^ 2 ∣ (q : ℤ) := Int.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)
  have hnat : q ^ 2 ∣ q := Int.natCast_dvd_natCast.mp (by simpa using hq0)
  have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hnat
  nlinarith [hq.two_le]

private lemma nat_add_one_pow_ge (z q : ℕ) (hq : 1 ≤ q) :
    z ^ q + q * z ^ (q - 1) ≤ (z + 1) ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h0 : q = 0
    · subst h0; simp
    · have := ih (by omega)
      calc z ^ (q + 1) + (q + 1) * z ^ q
          = (z ^ q + q * z ^ (q - 1)) * z + z ^ q := by
            have hz : z ^ (q - 1) * z = z ^ q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [pow_succ]; nlinarith
        _ ≤ (z + 1) ^ q * z + (z + 1) ^ q :=
            Nat.add_le_add (Nat.mul_le_mul_right z this) (Nat.pow_le_pow_left (by omega) q)
        _ = (z + 1) ^ (q + 1) := by rw [pow_succ]; ring

private lemma prime_mul_add_one_lt_pow {q z : ℕ} (hq : 5 ≤ q) (hz : 2 ≤ z) :
    q * (z + 1) + 1 < z ^ q := by
  have hbase : ∀ k : ℕ, 5 ≤ k → k * 3 + 1 < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h5 : k = 4
      · subst h5; norm_num
      · have := ih (by omega)
        rw [pow_succ]; omega
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases hz1 : z = 1
    · subst hz1; simpa [mul_comm] using hbase q hq
    · have hz2 : 2 ≤ z := by omega
      have hih := ih hz2
      have hbin := nat_add_one_pow_ge z q (by omega)
      have hz_pow : q < z ^ (q - 1) := by
        have h1 : 2 ^ (q - 1) ≤ z ^ (q - 1) := Nat.pow_le_pow_left hz2 _
        have h2 : q < 2 ^ (q - 1) := by
          have := hbase q hq
          have : 2 ^ q = 2 * 2 ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
          omega
        omega
      nlinarith

private lemma cyclotomic_eval_prime_pow_relation {u n q a m : ℕ}
    (hq : q.Prime) (ha : 1 ≤ a) (hqm : ¬ q ∣ m) (hmul : q ^ a * m = n) :
    (cyclotomic n ℤ).eval (u : ℤ) * (cyclotomic m ℤ).eval ((u ^ (q ^ (a - 1)) : ℕ) : ℤ) =
      (cyclotomic m ℤ).eval (((u ^ (q ^ (a - 1)) : ℕ) ^ q : ℕ) : ℤ) := by
  have hid := cyclotomic_prime_pow_mul_expand hq ha hqm
  have hev := congrArg (Polynomial.eval (u : ℤ)) hid
  simp only [hmul, eval_mul, expand_eval] at hev
  have hzq : (u ^ (q ^ (a - 1))) ^ q = u ^ (q ^ a) := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ha]
  rw [hzq]
  simpa [Nat.cast_pow] using hev

/-- Lower bound on `|eval u (cyclotomic n ℤ)|` when `n = q ^ a * m ≥ 7`, `q` is odd prime, `a ≥ 1`,
`¬ q ∣ m`, and `m ∣ q - 1`. -/
lemma cyclotomic_eval_abs_gt_prime {u n q : ℕ} (hu : 2 ≤ u) (hn : 7 ≤ n) (hq : q.Prime)
    (hodd : Odd q) (hqn : q ∣ n) (hm_dvd : n / q ^ (n.factorization q) ∣ q - 1) :
    (q : ℤ) < |(cyclotomic n ℤ).eval (u : ℤ)| := by
  set a := n.factorization q
  set m := n / q ^ a
  have hn_pos : 0 < n := by omega
  have ha_pos : 1 ≤ a := hq.factorization_pos_of_dvd hn_pos.ne' hqn
  have hmul : q ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn_pos.ne'
  have hm_pos : 0 < m := by
    rcases m.eq_zero_or_pos with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  set z : ℕ := u ^ (q ^ (a - 1))
  have hz2 : 2 ≤ z := le_trans hu (Nat.le_self_pow (pow_ne_zero _ hq.ne_zero) u)
  have hev : (cyclotomic n ℤ).eval (u : ℤ) * (cyclotomic m ℤ).eval (z : ℤ) =
      (cyclotomic m ℤ).eval ((z ^ q : ℕ) : ℤ) :=
    cyclotomic_eval_prime_pow_relation hq ha_pos hqm hmul
  by_cases hq3 : q = 3
  · subst hq3
    have hm12 : m = 1 ∨ m = 2 := by
      have := Nat.le_of_dvd (by norm_num) hm_dvd
      omega
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      rw [ha1] at hmul
      rcases hm12 with hm' | hm' <;> (rw [hm'] at hmul; omega)
    have hz8 : 8 ≤ z := by
      have h1 : 3 ≤ 3 ^ (a - 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (3 ^ (a - 1)) := Nat.pow_le_pow_right (by norm_num) h1
        _ ≤ u ^ (3 ^ (a - 1)) := Nat.pow_le_pow_left hu _
    rcases hm12 with hm' | hm'
    · rw [hm'] at hev
      simp only [cyclotomic_one, eval_sub, eval_X, eval_one, Nat.cast_pow] at hev
      have hz8Z : (8 : ℤ) ≤ (z : ℤ) := by exact_mod_cast hz8
      have heq_val : (cyclotomic n ℤ).eval (u : ℤ) = (z : ℤ) ^ 2 + (z : ℤ) + 1 := by
        apply mul_right_cancel₀ (show (z : ℤ) - 1 ≠ 0 by omega)
        calc (cyclotomic n ℤ).eval (u : ℤ) * ((z : ℤ) - 1) = (z : ℤ) ^ 3 - 1 := hev
          _ = ((z : ℤ) ^ 2 + (z : ℤ) + 1) * ((z : ℤ) - 1) := by ring
      have hpos : (0 : ℤ) < (z : ℤ) ^ 2 + (z : ℤ) + 1 := by nlinarith
      rw [heq_val, abs_of_pos hpos]; push_cast; nlinarith [hz8Z]
    · rw [hm'] at hev
      simp only [cyclotomic_two, eval_add, eval_X, eval_one, Nat.cast_pow] at hev
      have hz8Z : (8 : ℤ) ≤ (z : ℤ) := by exact_mod_cast hz8
      have heq_val : (cyclotomic n ℤ).eval (u : ℤ) = (z : ℤ) ^ 2 - (z : ℤ) + 1 := by
        apply mul_right_cancel₀ (show (z : ℤ) + 1 ≠ 0 by omega)
        calc (cyclotomic n ℤ).eval (u : ℤ) * ((z : ℤ) + 1) = (z : ℤ) ^ 3 + 1 := hev
          _ = ((z : ℤ) ^ 2 - (z : ℤ) + 1) * ((z : ℤ) + 1) := by ring
      have hpos : (0 : ℤ) < (z : ℤ) ^ 2 - (z : ℤ) + 1 := by nlinarith
      rw [heq_val, abs_of_pos hpos]; push_cast; nlinarith [hz8Z]
  · have hq5 : 5 ≤ q := by
      rcases hodd with ⟨t, ht⟩
      have := hq.two_le
      omega
    have hz_prod := cyclotomic_eval_abs_eq_norm_prod (u := z) (n := m)
    have hzq_prod := cyclotomic_eval_abs_eq_norm_prod (u := z ^ q) (n := m)
    have hne : (cyclotomic m ℂ).roots ≠ 0 := by
      intro h0
      have hsp : (cyclotomic m ℂ).Splits := IsAlgClosed.splits _
      have hcard : (cyclotomic m ℂ).natDegree = 0 := by
        rw [hsp.natDegree_eq_card_roots, h0, Multiset.card_zero]
      rw [Polynomial.natDegree_cyclotomic] at hcard
      exact (Nat.totient_pos.mpr hm_pos).ne' hcard
    have hden_pos : ∀ w ∈ (cyclotomic m ℂ).roots, 0 < ‖(z : ℂ) - w‖ := by
      intro w hw
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hprim := (Polynomial.isRoot_cyclotomic_iff (n := m) (R := ℂ)).mp
        (Polynomial.isRoot_of_mem_roots hw)
      have h1 : (z : ℝ) - 1 ≤ ‖(z : ℂ) - w‖ := by
        simpa [prim_norm_eq_one hprim hm_pos, Complex.norm_natCast] using norm_sub_norm_le (z : ℂ) w
      have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      linarith
    have hratio : ∀ w ∈ (cyclotomic m ℂ).roots,
        (q : ℝ) < ‖((z ^ q : ℕ) : ℂ) - w‖ / ‖(z : ℂ) - w‖ := by
      intro w hw
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hprim := (Polynomial.isRoot_cyclotomic_iff (n := m) (R := ℂ)).mp
        (Polynomial.isRoot_of_mem_roots hw)
      have hwn : ‖w‖ = 1 := prim_norm_eq_one hprim hm_pos
      have hlo : (z : ℝ) ^ q - 1 ≤ ‖((z ^ q : ℕ) : ℂ) - w‖ := by
        simpa [hwn, Complex.norm_natCast] using norm_sub_norm_le ((z ^ q : ℕ) : ℂ) w
      have hhi : ‖(z : ℂ) - w‖ ≤ (z : ℝ) + 1 := by
        simpa [hwn, Complex.norm_natCast] using norm_sub_le (z : ℂ) w
      rw [lt_div_iff₀ (hden_pos w hw)]
      have hmain : (q : ℝ) * ((z : ℝ) + 1) < (z : ℝ) ^ q - 1 := by
        have hnat := prime_mul_add_one_lt_pow hq5 hz2
        have : ((q * (z + 1) + 1 : ℕ) : ℝ) < ((z ^ q : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      nlinarith
    have hz_abs_pos : (0 : ℝ) < |(((cyclotomic m ℤ).eval (z : ℤ) : ℤ) : ℝ)| := by
      rw [hz_prod]
      exact Multiset.prod_pos fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
        exact hden_pos w hw
    have hev_abs : |(((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ℝ)| * |(((cyclotomic m ℤ).eval (z : ℤ) : ℤ) : ℝ)| =
        |(((cyclotomic m ℤ).eval ((z ^ q : ℕ) : ℤ) : ℤ) : ℝ)| := by
      rw [← abs_mul]; exact_mod_cast congrArg abs hev
    have hdiv : |(((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ℝ)| =
        ((cyclotomic m ℂ).roots.map fun w ↦ ‖((z ^ q : ℕ) : ℂ) - w‖ / ‖(z : ℂ) - w‖).prod := by
      rw [eq_div_of_mul_eq hz_abs_pos.ne' hev_abs, hzq_prod, hz_prod]
      have : ∀ s : Multiset ℂ, (∀ w ∈ s, ‖(z : ℂ) - w‖ ≠ 0) →
          (s.map fun w ↦ ‖((z ^ q : ℕ) : ℂ) - w‖).prod / (s.map fun w ↦ ‖(z : ℂ) - w‖).prod =
            (s.map fun w ↦ ‖((z ^ q : ℕ) : ℂ) - w‖ / ‖(z : ℂ) - w‖).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          simp only [Multiset.map_cons, Multiset.prod_cons]
          rw [mul_div_mul_comm, ih (fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))]
      exact this _ fun w hw ↦ (hden_pos w hw).ne'
    obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero hne
    have hprod_lt : (q : ℝ) < |(((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ℝ)| := by
      rw [hdiv, ← Multiset.cons_erase hw₀, Multiset.map_cons, Multiset.prod_cons]
      have hge1 : (1 : ℝ) ≤ (((cyclotomic m ℂ).roots.erase w₀).map
          fun w ↦ ‖((z ^ q : ℕ) : ℂ) - w‖ / ‖(z : ℂ) - w‖).prod := by
        refine Multiset.one_le_prod fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
        have := hratio w (Multiset.mem_of_mem_erase hw)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        linarith
      nlinarith [hratio w₀ hw₀]
    exact_mod_cast hprod_lt

private lemma prime_dvd_cyclotomic_implies_prim {u n q : ℕ} (hn : 1 ≤ n)
    (hq : q.Prime) (hqn : q ∣ n)
    (hqd : (q : ℤ) ∣ (cyclotomic n ℤ).eval (u : ℤ)) :
    IsPrimitiveRoot ((u ^ (q ^ (n.factorization q - 1)) : ℕ) : ZMod q)
      (n / q ^ (n.factorization q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hn_pos : 0 < n := by omega
  set a := n.factorization q
  set m := n / q ^ a
  have ha_pos : 1 ≤ a := hq.factorization_pos_of_dvd hn_pos.ne' hqn
  have hmul : q ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn_pos.ne'
  have : NeZero (m : ZMod q) := ⟨fun h0 ↦ hqm ((ZMod.natCast_eq_zero_iff m q).mp h0)⟩
  set z : ℕ := u ^ (q ^ (a - 1))
  have hev : (cyclotomic n ℤ).eval (u : ℤ) * (cyclotomic m ℤ).eval (z : ℤ) =
      (cyclotomic m ℤ).eval ((z ^ q : ℕ) : ℤ) :=
    cyclotomic_eval_prime_pow_relation hq ha_pos hqm hmul
  have hq_dvd_zm : (q : ℤ) ∣ (cyclotomic m ℤ).eval (z : ℤ) := by
    have h0 : (((cyclotomic n ℤ).eval (u : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
    have hl : (((cyclotomic m ℤ).eval ((z ^ q : ℕ) : ℤ) : ℤ) : ZMod q) =
        (cyclotomic m (ZMod q)).eval ((z : ZMod q) ^ q) := by
      simpa using (cyclotomic_eval_cast_nat (ZMod q) m (z ^ q)).symm
    have hr' : (((cyclotomic m ℤ).eval (z : ℤ) : ℤ) : ZMod q) =
        (cyclotomic m (ZMod q)).eval (z : ZMod q) :=
      (cyclotomic_eval_cast_nat (ZMod q) m z).symm
    have hmul0 : (((cyclotomic m ℤ).eval ((z ^ q : ℕ) : ℤ) : ℤ) : ZMod q) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod q) hev
      rw [Int.cast_mul, h0, zero_mul] at this
      exact this.symm
    rw [hl, ZMod.pow_card, ← hr'] at hmul0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmul0
  have hroot : (cyclotomic m (ZMod q)).IsRoot (z : ZMod q) := by
    rw [Polynomial.IsRoot.def, cyclotomic_eval_cast_nat]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_zm
  exact (Polynomial.isRoot_cyclotomic_iff (n := m) (R := ZMod q)).mp hroot

private lemma prime_dvd_cyclotomic_implies_m_dvd {u n q : ℕ} (hn : 1 ≤ n)
    (hq : q.Prime) (hqn : q ∣ n)
    (hqd : (q : ℤ) ∣ (cyclotomic n ℤ).eval (u : ℤ)) :
    n / q ^ (n.factorization q) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hn_pos : 0 < n := by omega
  set m := n / q ^ (n.factorization q)
  have hmul : q ^ (n.factorization q) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hm_pos : 0 < m := by
    rcases m.eq_zero_or_pos with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  have hprim := prime_dvd_cyclotomic_implies_prim hn hq hqn hqd
  have hzne : ((u ^ (q ^ (n.factorization q - 1)) : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have := hprim.pow_eq_one
    rw [h0, zero_pow hm_pos.ne'] at this
    exact zero_ne_one this
  change m ∣ q - 1
  rw [show m = orderOf ((u ^ (q ^ (n.factorization q - 1)) : ℕ) : ZMod q) from hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one hzne

/-- **Bang/Zsigmondy theorem for `n ≥ 7`**: for every `u ≥ 2` and `n ≥ 7`, there exists a prime `p`
with `orderOf (u : ZMod p) = n`. -/
theorem exists_prime_orderOf_eq {u n : ℕ} (hu : 2 ≤ u) (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ orderOf (u : ZMod p) = n := by
  have hn_pos : 0 < n := by omega
  set ΦZ : ℤ := (cyclotomic n ℤ).eval (u : ℤ)
  set Φ : ℕ := ΦZ.natAbs
  have hΦ_dvd_eq : ∀ p : ℕ, p ∣ Φ ↔ (p : ℤ) ∣ ΦZ := fun p ↦ Int.natCast_dvd.symm
  have hΦ_gt1 : 1 < Φ := by
    have h1 := cyclotomic_eval_gt_one_abs (u := u) (n := n) hu (by omega)
    have h2 : (Φ : ℤ) = |ΦZ| := Int.natCast_natAbs ΦZ
    exact_mod_cast (h2 ▸ h1)
  have hprim_of_not_dvd : ∀ p : ℕ, p.Prime → p ∣ Φ → ¬ p ∣ n → orderOf (u : ZMod p) = n := by
    intro p hp hpΦ hpn
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (n : ZMod p) := ⟨fun h0 ↦ hpn ((ZMod.natCast_eq_zero_iff n p).mp h0)⟩
    have hroot : (cyclotomic n (ZMod p)).IsRoot (u : ZMod p) := by
      rw [Polynomial.IsRoot.def, cyclotomic_eval_cast_nat]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((hΦ_dvd_eq p).mp hpΦ)
    exact ((Polynomial.isRoot_cyclotomic_iff (n := n) (R := ZMod p)).mp hroot).eq_orderOf.symm
  by_cases hgood : ∃ p : ℕ, p.Prime ∧ p ∣ Φ ∧ ¬ p ∣ n
  · obtain ⟨p, hp, hpΦ, hpn⟩ := hgood
    exact ⟨p, hp, hprim_of_not_dvd p hp hpΦ hpn⟩
  push Not at hgood
  exfalso
  have huniq : ∀ q₁ q₂ : ℕ, q₁.Prime → q₁ ∣ Φ → q₂.Prime → q₂ ∣ Φ → q₁ = q₂ := by
    have hmax : ∀ q : ℕ, q.Prime → q ∣ Φ → ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q := by
      intro q hq hqΦ r hr hrn
      have hqn : q ∣ n := hgood q hq hqΦ
      have hm_dvd := prime_dvd_cyclotomic_implies_m_dvd (by omega) hq hqn ((hΦ_dvd_eq q).mp hqΦ)
      set a := n.factorization q
      set m := n / q ^ a
      have hmul : q ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hm_pos : 0 < m := by
        rcases m.eq_zero_or_pos with h0 | hp
        · rw [h0, mul_zero] at hmul; omega
        · exact hp
      by_cases hrq : r = q
      · omega
      · have hrm : r ∣ m := by
          rw [← hmul] at hrn
          exact (hr.dvd_mul.mp hrn).resolve_left fun h ↦
            hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
        have h1 : r ≤ m := Nat.le_of_dvd hm_pos hrm
        have h2 : m ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hm_dvd
        omega
    intro q₁ q₂ hq₁ h1 hq₂ h2
    exact le_antisymm (hmax q₂ hq₂ h2 q₁ hq₁ (hgood q₁ hq₁ h1))
      (hmax q₁ hq₁ h1 q₂ hq₂ (hgood q₂ hq₂ h2))
  obtain ⟨q, hq, hqΦ⟩ := Nat.exists_prime_and_dvd hΦ_gt1.ne'
  have hqn : q ∣ n := hgood q hq hqΦ
  have hm_dvd := prime_dvd_cyclotomic_implies_m_dvd (by omega) hq hqn ((hΦ_dvd_eq q).mp hqΦ)
  set a := n.factorization q
  set m := n / q ^ a
  have ha_pos : 1 ≤ a := hq.factorization_pos_of_dvd hn_pos.ne' hqn
  have hmul : q ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn_pos.ne'
  have hm_pos : 0 < m := by
    rcases m.eq_zero_or_pos with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  set z : ℕ := u ^ (q ^ (a - 1))
  have hΦ_gt_q : q < Φ := by
    by_cases hq2 : q = 2
    · have hm1 : m = 1 := Nat.eq_one_of_dvd_one (by simpa [hq2] using hm_dvd)
      have hmul2 : 2 ^ a = n := by rw [← hq2, ← mul_one (q ^ a), ← hm1]; exact hmul
      have ha3 : 3 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hev := cyclotomic_eval_prime_pow_relation (u := u) (n := n) (q := 2) (a := a) (m := 1)
        Nat.prime_two ha_pos (by norm_num) (by simpa [mul_one] using hmul2)
      simp only [cyclotomic_one, eval_sub, eval_X, eval_one, Nat.cast_pow] at hev
      have hz4 : 4 ≤ u ^ (2 ^ (a - 1)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (a - 1)) := Nat.pow_le_pow_right (by norm_num) (by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ u ^ (2 ^ (a - 1)) := Nat.pow_le_pow_left hu _
      have heq_z : ΦZ = (u ^ (2 ^ (a - 1)) : ℕ) + 1 := by
        apply mul_right_cancel₀ (show ((u ^ (2 ^ (a - 1)) : ℕ) : ℤ) - 1 ≠ 0 by omega)
        change (cyclotomic n ℤ).eval (u : ℤ) * _ = _
        push_cast; linarith
      have hΦeq : Φ = u ^ (2 ^ (a - 1)) + 1 := by
        change ΦZ.natAbs = _
        rw [heq_z]; exact_mod_cast Int.natAbs_natCast (u ^ (2 ^ (a - 1)) + 1)
      omega
    · have hodd : Odd q := hq.odd_of_ne_two hq2
      have hgt := cyclotomic_eval_abs_gt_prime hu hn hq hodd hqn hm_dvd
      have hcast : (Φ : ℤ) = |ΦZ| := Int.natCast_natAbs ΦZ
      exact_mod_cast (hcast ▸ hgt)
  obtain ⟨t, ht⟩ := hqΦ
  have ht_gt1 : 1 < t := by nlinarith
  obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht_gt1.ne'
  have hrΦ : r ∣ Φ := dvd_trans hrt (ht ▸ dvd_mul_left t q)
  have hrq : r = q := huniq r q hr hrΦ hq ⟨t, ht⟩
  have hqt : q ∣ t := hrq ▸ hrt
  have hqsq : q ^ 2 ∣ Φ := by
    obtain ⟨s, hs⟩ := hqt
    refine ⟨s, ?_⟩
    rw [ht, hs]; ring
  have hqsqZ : (q : ℤ) ^ 2 ∣ ΦZ := by
    exact_mod_cast (Int.natCast_dvd.mpr hqsq)
  by_cases hq2 : q = 2
  · have hm1 : m = 1 := Nat.eq_one_of_dvd_one (by simpa [hq2] using hm_dvd)
    have hmul2 : 2 ^ a = n := by rw [← hq2, ← mul_one (q ^ a), ← hm1]; exact hmul
    have ha3 : 3 ≤ a := by
      by_contra hlt
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hev := cyclotomic_eval_prime_pow_relation (u := u) (n := n) (q := 2) (a := a) (m := 1)
      Nat.prime_two ha_pos (by norm_num) (by simpa [mul_one] using hmul2)
    simp only [cyclotomic_one, eval_sub, eval_X, eval_one, Nat.cast_pow] at hev
    have hz2 : 2 ≤ u ^ (2 ^ (a - 1)) := le_trans hu (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) u)
    have heq_z : ΦZ = (u ^ (2 ^ (a - 1)) : ℕ) + 1 := by
      apply mul_right_cancel₀ (show ((u ^ (2 ^ (a - 1)) : ℕ) : ℤ) - 1 ≠ 0 by omega)
      change (cyclotomic n ℤ).eval (u : ℤ) * _ = _
      push_cast; linarith
    rw [hq2, heq_z] at hqsqZ
    set w := u ^ (2 ^ (a - 2))
    have hsq_z : u ^ (2 ^ (a - 1)) = w ^ 2 := by
      rw [← pow_mul, ← pow_succ, show a - 2 + 1 = a - 1 by omega]
    rw [hsq_z] at hqsqZ
    have hdvd4 : 4 ∣ w ^ 2 + 1 := Int.natCast_dvd_natCast.mp (by simpa using hqsqZ)
    have : w % 2 = 0 ∨ w % 2 = 1 := by omega
    rcases this with h0 | h1
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [hk] at hdvd4
      have : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
      omega
    · obtain ⟨k, hk⟩ : ∃ k, w = 2 * k + 1 := ⟨w / 2, by omega⟩
      rw [hk] at hdvd4
      have : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
      omega
  · have hodd : Odd q := hq.odd_of_ne_two hq2
    have hprim := prime_dvd_cyclotomic_implies_prim (by omega) hq hqn ((hΦ_dvd_eq q).mp ⟨t, ht⟩)
    have hdvd_geom : ΦZ ∣ ∑ i ∈ Finset.range q, ((z ^ m : ℕ) : ℤ) ^ i := by
      have hdiv_poly : cyclotomic n ℤ ∣ ∑ i ∈ Finset.range q, (X ^ (q ^ (a - 1) * m)) ^ i := by
        have h1 : cyclotomic n ℤ ∣ (X ^ n - 1 : ℤ[X]) := cyclotomic.dvd_X_pow_sub_one n ℤ
        have h2 : (X ^ n - 1 : ℤ[X]) =
            (∑ i ∈ Finset.range q, (X ^ (q ^ (a - 1) * m)) ^ i) * (X ^ (q ^ (a - 1) * m) - 1) := by
          rw [geom_sum_mul, ← pow_mul, show q ^ (a - 1) * m * q = q ^ (a - 1) * q * m by ring,
            ← pow_succ, Nat.sub_add_cancel ha_pos, hmul]
        rw [h2] at h1
        have hd_pos : 0 < q ^ (a - 1) * m := Nat.mul_pos (pow_pos hq.pos _) hm_pos
        have hcop : IsCoprime (cyclotomic n ℚ) (X ^ (q ^ (a - 1) * m) - 1 : ℚ[X]) := by
          refine IsCoprime.symm ?_
          rw [← prod_cyclotomic_eq_X_pow_sub_one hd_pos ℚ]
          refine IsCoprime.prod_left fun d hd ↦ ?_
          refine cyclotomic.isCoprime_rat ?_
          intro heq
          have hd_le : d ≤ q ^ (a - 1) * m :=
            Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors hd)
          have hlt : q ^ (a - 1) * m < n := by
            rw [← hmul]
            exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hq.one_lt (by omega)) hm_pos
          omega
        have hdvdQ : cyclotomic n ℚ ∣
            ∑ i ∈ Finset.range q, (X ^ (q ^ (a - 1) * m)) ^ i := by
          have h1Q : cyclotomic n ℚ ∣
              (∑ i ∈ Finset.range q, (X ^ (q ^ (a - 1) * m)) ^ i) * (X ^ (q ^ (a - 1) * m) - 1) := by
            have := Polynomial.map_dvd (Int.castRingHom ℚ) h1
            simpa [map_cyclotomic_int, Polynomial.map_mul, Polynomial.map_sum] using this
          exact hcop.dvd_of_dvd_mul_right h1Q
        have hprimZ : (cyclotomic n ℤ).IsPrimitive := (cyclotomic.monic n ℤ).isPrimitive
        rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprimZ]
        simpa [map_cyclotomic_int, Polynomial.map_sum] using hdvdQ
      have := Polynomial.eval_dvd (x := (u : ℤ)) hdiv_poly
      have heval : Polynomial.eval (u : ℤ) (∑ i ∈ Finset.range q, (X ^ (q ^ (a - 1) * m)) ^ i) =
          ∑ i ∈ Finset.range q, ((z ^ m : ℕ) : ℤ) ^ i := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [z, pow_mul]
      exact heval ▸ this
    have hA : (q : ℤ) ∣ ((z ^ m : ℕ) : ℤ) - 1 := by
      have : (z : ZMod q) ^ m = 1 := hprim.pow_eq_one
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [this, sub_self]
    exact not_sq_dvd_geom_sum_of_odd_prime hq hodd hA (dvd_trans hqsqZ hdvd_geom)

end JSP001019
