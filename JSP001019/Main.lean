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
import JSP001019.Zsigmondy
import JSP001019.Kummer
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Main Theorem — JSP-001019 (Erdős Problem #1214)

Proves the Corrales-Rodrigáñez–Schoof (1997) integer support theorem: if `x, y ≥ 1` satisfy
`{p | p.Prime ∧ p ∣ x ^ n - 1} = {p | p.Prime ∧ p ∣ y ^ n - 1}` for all `n ≥ 1`, then `x = y`.
-/

namespace JSP001019

private lemma dvd_iff_of_support_eq {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : ∀ n : ℕ, n ≥ 1 →
      { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 })
    {p : ℕ} (hp : p.Prime) : p ∣ x ↔ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have haux : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b →
      (∀ n : ℕ, n ≥ 1 →
        { q : ℕ | q.Prime ∧ q ∣ a ^ n - 1 } = { q : ℕ | q.Prime ∧ q ∣ b ^ n - 1 }) →
      ¬ p ∣ a → ¬ p ∣ b := by
    intro a b ha hb hEq hpa hpb
    have hpow_a : (a : ZMod p) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (fun h0 ↦ hpa ((ZMod.natCast_eq_zero_iff a p).mp h0))
    have h1a : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hdvd_a : p ∣ a ^ (p - 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1a, Nat.cast_pow, Nat.cast_one, hpow_a, sub_self]
    have hmem_a : p ∈ { q : ℕ | q.Prime ∧ q ∣ a ^ (p - 1) - 1 } := ⟨hp, hdvd_a⟩
    rw [hEq (p - 1) (Nat.sub_pos_of_lt hp.one_lt)] at hmem_a
    have h1b : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hdvd_bpow : p ∣ b ^ (p - 1) := dvd_pow hpb (Nat.sub_pos_of_lt hp.one_lt).ne'
    have hsub : p ∣ b ^ (p - 1) - (b ^ (p - 1) - 1) := Nat.dvd_sub hdvd_bpow hmem_a.2
    have h1eq : b ^ (p - 1) - (b ^ (p - 1) - 1) = 1 := by omega
    rw [h1eq] at hsub
    exact hp.not_dvd_one hsub
  constructor
  · intro hpx; by_contra hpy
    exact haux hy hx (fun n hn ↦ (h n hn).symm) hpy hpx
  · intro hpy; by_contra hpx
    exact haux hx hy h hpx hpy

private lemma orderOf_eq_of_support_eq {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : ∀ n : ℕ, n ≥ 1 →
      { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 })
    {p : ℕ} (hp : p.Prime) (hpx : ¬ p ∣ x) :
    orderOf (x : ZMod p) = orderOf (y : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpy : ¬ p ∣ y := fun hy' ↦ hpx ((dvd_iff_of_support_eq hx hy h hp).mpr hy')
  have hfin_dvd : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → ¬ p ∣ a →
      (∀ n : ℕ, n ≥ 1 →
        { q : ℕ | q.Prime ∧ q ∣ a ^ n - 1 } = { q : ℕ | q.Prime ∧ q ∣ b ^ n - 1 }) →
      orderOf (b : ZMod p) ∣ orderOf (a : ZMod p) := by
    intro a b ha hb hpa hEq
    set oa := orderOf (a : ZMod p)
    have ha_ne : (a : ZMod p) ≠ 0 := fun h0 ↦ hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
    have hoa_pos : 1 ≤ oa := by
      have : orderOf ((Units.mk0 (a : ZMod p) ha_ne : (ZMod p)ˣ) : ZMod p) =
          orderOf (Units.mk0 (a : ZMod p) ha_ne) := orderOf_units
      have hpos : 0 < orderOf (Units.mk0 (a : ZMod p) ha_ne) := orderOf_pos _
      exact Nat.succ_le_of_lt (by rw [show oa = orderOf (Units.mk0 (a : ZMod p) ha_ne) from this]; exact hpos)
    have hpow_a : (a : ZMod p) ^ oa = 1 := pow_orderOf_eq_one (a : ZMod p)
    have h1a : 1 ≤ a ^ oa := Nat.one_le_pow _ _ (by omega)
    have hdvd_a : p ∣ a ^ oa - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1a, Nat.cast_pow, Nat.cast_one, hpow_a, sub_self]
    have hmem_a : p ∈ { q : ℕ | q.Prime ∧ q ∣ a ^ oa - 1 } := ⟨hp, hdvd_a⟩
    rw [hEq oa hoa_pos] at hmem_a
    have h1b : 1 ≤ b ^ oa := Nat.one_le_pow _ _ (by omega)
    have hpow_b : (b : ZMod p) ^ oa = 1 := by
      have hz : ((b ^ oa - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hmem_a.2
      rw [Nat.cast_sub h1b, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
      exact hz
    exact orderOf_dvd_of_pow_eq_one hpow_b
  exact Nat.dvd_antisymm
    (hfin_dvd hy hx hpy (fun n hn ↦ (h n hn).symm))
    (hfin_dvd hx hy hpx h)

private lemma false_of_pow_lt {x y m n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hm : 1 ≤ m) (hmn : m < n)
    (h : ∀ k : ℕ, k ≥ 1 →
      { p : ℕ | p.Prime ∧ p ∣ x ^ k - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ k - 1 })
    (hpow : ∃ u : ℕ, 2 ≤ u ∧ x = u ^ m ∧ y = u ^ n) : False := by
  obtain ⟨u, hu, rfl, rfl⟩ := hpow
  obtain ⟨p, hp, hord⟩ := exists_prime_orderOf_eq hu (show 7 ≤ 7 * n by omega)
  have : Fact p.Prime := ⟨hp⟩
  have h1y : 1 ≤ (u ^ n) ^ 7 := Nat.one_le_pow _ _ (by positivity)
  have h1x : 1 ≤ (u ^ m) ^ 7 := Nat.one_le_pow _ _ (by positivity)
  have hdvd_y : p ∣ (u ^ n) ^ 7 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1y, ← pow_mul, Nat.cast_pow, Nat.cast_one,
      mul_comm n 7, ← hord, pow_orderOf_eq_one, sub_self]
  have hmem : p ∈ { q : ℕ | q.Prime ∧ q ∣ (u ^ n) ^ 7 - 1 } := ⟨hp, hdvd_y⟩
  rw [← h 7 (by norm_num)] at hmem
  have hpow_x : (u : ZMod p) ^ (7 * m) = 1 := by
    have hz : (((u ^ m) ^ 7 - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hmem.2
    rw [Nat.cast_sub h1x, ← pow_mul, Nat.cast_pow, Nat.cast_one, mul_comm m 7, sub_eq_zero] at hz
    exact hz
  have hdvd : 7 * n ∣ 7 * m := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow_x
  have hle : 7 * n ≤ 7 * m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Corrales-Rodrigáñez–Schoof (1997): solution to Erdős Problem #1214. -/
theorem erdos_1214_proof :
    ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
      (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) →
      x = y := by
  intro x y hx1 hy1 h
  by_contra hne
  have hnot1 : ∀ {a b : ℕ}, a = 1 → 2 ≤ b →
      (∀ n : ℕ, n ≥ 1 →
        { p : ℕ | p.Prime ∧ p ∣ a ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ b ^ n - 1 }) → False := by
    intro a b ha hb hEq
    subst ha
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (b)
    have hmem : p ∈ { q : ℕ | q.Prime ∧ q ∣ 1 ^ 1 - 1 } := ⟨hp, by simp⟩
    rw [hEq 1 le_rfl] at hmem
    have hle : p ≤ b - 1 := Nat.le_of_dvd (by omega) (by simpa using hmem.2)
    omega
  have hx : 2 ≤ x := by
    by_contra hlt; exact hnot1 (by omega) (by omega) h
  have hy : 2 ≤ y := by
    by_contra hlt; exact hnot1 (by omega) (by omega) (fun n hn ↦ (h n hn).symm)
  have hdiv : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y) := fun p hp ↦ dvd_iff_of_support_eq hx hy h hp
  have hord : ∀ p : ℕ, p.Prime → ¬ p ∣ x → orderOf (x : ZMod p) = orderOf (y : ZMod p) :=
    fun p hp hpx ↦ orderOf_eq_of_support_eq hx hy h hp hpx
  obtain ⟨r₁, hr₁, hr₁x⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  by_cases hdep : ∀ r₂ : ℕ, r₂.Prime →
      x.factorization r₁ * y.factorization r₂ = x.factorization r₂ * y.factorization r₁
  · set m := x.factorization r₁
    set n := y.factorization r₁
    have hm_pos : 1 ≤ m := hr₁.factorization_pos_of_dvd (by omega) hr₁x
    have hn_pos : 1 ≤ n := hr₁.factorization_pos_of_dvd (by omega) ((hdiv r₁ hr₁).mp hr₁x)
    have hpow_eq : x ^ n = y ^ m := by
      refine Nat.eq_of_factorization_eq (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)) fun p ↦ ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      by_cases hp : p.Prime
      · exact (mul_comm n _).trans (hdep p hp).symm
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hmn_ne : m ≠ n := by
      intro heq
      rw [heq] at hpow_eq
      exact hne (Nat.pow_left_injective (show n ≠ 0 by omega) hpow_eq)
    set g := Nat.gcd m n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
    set m' := m / g
    set n' := n / g
    have hm'_mul : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
    have hn'_mul : g * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
    have hm'_pos : 1 ≤ m' := by
      rcases m'.eq_zero_or_pos with h0 | hp
      · rw [h0, mul_zero] at hm'_mul; omega
      · exact hp
    have hn'_pos : 1 ≤ n' := by
      rcases n'.eq_zero_or_pos with h0 | hp
      · rw [h0, mul_zero] at hn'_mul; omega
      · exact hp
    have hmn'_ne : m' ≠ n' := fun heq ↦ hmn_ne (by rw [← hm'_mul, ← hn'_mul, heq])
    have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hpow' : x ^ n' = y ^ m' := by
      apply Nat.pow_left_injective hg_pos.ne'
      dsimp only
      rw [← pow_mul, ← pow_mul, mul_comm n' g, mul_comm m' g, hm'_mul, hn'_mul, hpow_eq]
    have hpf_eq : x.primeFactors = y.primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpx, _⟩; exact ⟨hp, (hdiv p hp).mp hpx, by omega⟩
      · rintro ⟨hp, hpy, _⟩; exact ⟨hp, (hdiv p hp).mpr hpy, by omega⟩
    let u : ℕ := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / m')
    have hfac_rel : ∀ p : ℕ, n' * x.factorization p = m' * y.factorization p := by
      intro p
      have := congrArg (fun k : ℕ ↦ k.factorization p) hpow'
      simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using this
    have hu_fac : ∀ p : ℕ, u.factorization p = x.factorization p / m' := by
      intro p
      dsimp [u]
      have hne0 : ∀ q ∈ x.primeFactors, q ^ (x.factorization q / m') ≠ 0 :=
        fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
      rw [Nat.factorization_prod hne0]
      simp only [Finset.sum_apply']
      by_cases hp : p ∈ x.primeFactors
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
        · intro q hq hqp
          have hqp_ndvd : ¬ p ∣ q := fun hdvd ↦
            hqp (((Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd p hdvd).resolve_left
              (Nat.prime_of_mem_primeFactors hp).ne_one).symm
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hqp_ndvd, mul_zero]
        · intro h; exact (h hp).elim
      · have hzero : x.factorization p = 0 := by
          by_contra hne0
          exact hp (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne0)
        rw [hzero, Nat.zero_div]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hpr : p.Prime
        · have hqp_ndvd : ¬ p ∣ q := fun hdvd ↦
            hp (((Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd p hdvd).resolve_left
              hpr.ne_one ▸ hq)
          rw [Nat.factorization_eq_zero_of_not_dvd hqp_ndvd, mul_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr, mul_zero]
    have hu_ne : u ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    have hxm : x = u ^ m' := by
      refine Nat.eq_of_factorization_eq (by omega) (pow_ne_zero _ hu_ne) fun p ↦ ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hu_fac p]
      have hdvd : m' ∣ x.factorization p :=
        hcop.dvd_of_dvd_mul_left ⟨y.factorization p, hfac_rel p⟩
      exact (Nat.mul_div_cancel' hdvd).symm
    have hyn : y = u ^ n' := by
      refine Nat.eq_of_factorization_eq (by omega) (pow_ne_zero _ hu_ne) fun p ↦ ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hu_fac p]
      have hdvd_x : m' ∣ x.factorization p :=
        hcop.dvd_of_dvd_mul_left ⟨y.factorization p, hfac_rel p⟩
      have hmul_eq : m' * y.factorization p = m' * (n' * (x.factorization p / m')) := by
        calc m' * y.factorization p = n' * x.factorization p := (hfac_rel p).symm
          _ = n' * (m' * (x.factorization p / m')) := by rw [Nat.mul_div_cancel' hdvd_x]
          _ = m' * (n' * (x.factorization p / m')) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    have hu2 : 2 ≤ u := by
      by_contra hlt
      have : u = 1 := by omega
      rw [this, one_pow] at hxm; omega
    rcases lt_or_gt_of_ne hmn'_ne with hlt | hgt
    · exact false_of_pow_lt hx hy hm'_pos hlt h ⟨u, hu2, hxm, hyn⟩
    · exact false_of_pow_lt hy hx hn'_pos hgt (fun k hk ↦ (h k hk).symm) ⟨u, hu2, hyn, hxm⟩
  · push Not at hdep
    obtain ⟨r₂, hr₂, hindep_ne⟩ := hdep
    have hr₂x : r₂ ∣ x := by
      by_contra hndvd
      have hndvd_y : ¬ r₂ ∣ y := fun hy' ↦ hndvd ((hdiv r₂ hr₂).mpr hy')
      have h1 : x.factorization r₂ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have h2 : y.factorization r₂ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_y
      exact hindep_ne (by simp [h1, h2])
    exact false_of_indep_orders hx hy hord
      ⟨r₁, r₂, hr₁, hr₂, hr₁x, hr₂x, by exact_mod_cast hindep_ne⟩

end JSP001019
