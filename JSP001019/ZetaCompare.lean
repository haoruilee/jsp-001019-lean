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
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Ring.Nat

@[expose] public section

/-!
# Dedekind Zeta Comparison for Prime Ideal Splitting

If `L` and `M` are number fields, `q ≥ 2`, `B : Finset ℕ`, and every degree-1 prime ideal
`v` of `𝓞 L` with norm `p ∉ B` has at least `q` distinct prime ideals of `𝓞 M` lying over `v`
with norm `p`, then we derive a contradiction from the simple pole of `dedekindZeta` at `s = 1`.
-/

namespace JSP001019

open Filter IsDedekindDomain NumberField NumberField.Set Ideal
open scoped Topology BigOperators nonZeroDivisors

private lemma lseries_summable_ideals (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) (s : ℂ) := by
  have ht : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have h1 := ht.isBigO_one ℝ
    have h2 : (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ) * (n : ℝ))
        =O[atTop] fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) := h1.mul (Asymptotics.isBigO_refl _ _)
    refine h2.congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp [Nat.cast_ne_zero.mpr hn]
  have hs' : (1 : ℝ) < (s : ℂ).re := by simpa using hs
  have hS := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ ↦ Nat.cast_nonneg _)
    (by norm_num) hs'
  simpa using hS

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Subtype of nonzero integral ideals of `𝓞 K`. -/
abbrev NonzeroIdeal (K : Type*) [Field K] [NumberField K] :=
  {I : Ideal (𝓞 K) // I ≠ 0}

private lemma summable_ideal_absNorm_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s) := by
  have hL := lseries_summable_ideals K hs
  have hsum_nat : Summable fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    refine hL.norm.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_natCast]
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg hpos.le]
  have hfiber : ∀ n : ℕ, Summable fun I : {I : NonzeroIdeal K // absNorm I.1 = n} ↦
      (absNorm I.1.1 : ℝ) ^ (-s) := by
    intro n
    have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq n
    have hfin' : Finite {I : NonzeroIdeal K // absNorm I.1 = n} :=
      Finite.of_injective
        (fun I : {I : NonzeroIdeal K // absNorm I.1 = n} ↦
          (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
        (fun a b h ↦ by
          have hv : a.1.1 = b.1.1 := by simpa using congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hv))
    have := Fintype.ofFinite {I : NonzeroIdeal K // absNorm I.1 = n}
    exact Summable.of_finite
  have hsum_group : Summable fun n : ℕ ↦
      ∑' I : {I : NonzeroIdeal K // absNorm I.1 = n}, (absNorm I.1.1 : ℝ) ^ (-s) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) hsum_nat
    by_cases hn : n = 0
    · subst hn
      have : IsEmpty {I : NonzeroIdeal K // absNorm I.1 = 0} :=
        ⟨fun I ↦ I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
      rw [tsum_empty]; positivity
    · have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq n
      have hfin' : Finite {I : NonzeroIdeal K // absNorm I.1 = n} :=
        Finite.of_injective
          (fun I : {I : NonzeroIdeal K // absNorm I.1 = n} ↦
            (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
          (fun a b h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
      have := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
      have := Fintype.ofFinite {I : NonzeroIdeal K // absNorm I.1 = n}
      rw [tsum_fintype]
      calc ∑ I : {I : NonzeroIdeal K // absNorm I.1 = n}, (absNorm I.1.1 : ℝ) ^ (-s)
          = ∑ _I : {I : NonzeroIdeal K // absNorm I.1 = n}, (n : ℝ) ^ (-s) :=
            Finset.sum_congr rfl fun I _ ↦ by rw [I.2]
        _ = (Fintype.card {I : NonzeroIdeal K // absNorm I.1 = n} : ℝ) * (n : ℝ) ^ (-s) := by simp
        _ ≤ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
            gcongr
            rw [Nat.card_eq_fintype_card]
            exact_mod_cast Fintype.card_le_of_injective
              (fun I : {I : NonzeroIdeal K // absNorm I.1 = n} ↦
                (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
              (fun a b h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  let e : (Σ n : ℕ, {I : NonzeroIdeal K // absNorm I.1 = n}) ≃ NonzeroIdeal K :=
    Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal K ↦ absNorm I.1)
  have hsig : Summable fun p : (Σ n : ℕ, {I : NonzeroIdeal K // absNorm I.1 = n}) ↦
      (absNorm (e p).1 : ℝ) ^ (-s) :=
    (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr ⟨hfiber, hsum_group⟩
  exact e.summable_iff.mp hsig

/-- Equality between `tsum` over nonzero ideals and `(dedekindZeta K s).re` for real `s > 1`. -/
lemma tsum_ideal_absNorm_eq_dedekindZeta_re (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    (∑' I : NonzeroIdeal K, (Ideal.absNorm I.1 : ℝ) ^ (-s)) = (dedekindZeta K s).re := by
  let e : (Σ n : ℕ, {I : NonzeroIdeal K // absNorm I.1 = n}) ≃ NonzeroIdeal K :=
    Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal K ↦ absNorm I.1)
  have hsum : Summable fun p : (Σ n : ℕ, {I : NonzeroIdeal K // absNorm I.1 = n}) ↦
      (absNorm (e p).1 : ℝ) ^ (-s) :=
    e.summable_iff.mpr (summable_ideal_absNorm_rpow K hs)
  have hfiber : ∀ n : ℕ, Summable fun I : {I : NonzeroIdeal K // absNorm I.1 = n} ↦
      (absNorm (e ⟨n, I⟩).1 : ℝ) ^ (-s) := fun n ↦
    hsum.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  rw [← e.tsum_eq, hsum.tsum_sigma' hfiber]
  have hre : (dedekindZeta K s).re =
      ∑' n : ℕ, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    rw [dedekindZeta, LSeries, Complex.re_tsum (lseries_summable_ideals K hs)]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte]
      have hcp : (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le]
      rw [hcp, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
        div_eq_mul_inv, Real.rpow_neg hpos.le]
  rw [hre]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty {I : NonzeroIdeal K // absNorm I.1 = 0} :=
      ⟨fun I ↦ I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    rw [tsum_empty]; simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
  · have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq n
    let heq : {I : NonzeroIdeal K // absNorm I.1 = n} ≃ {I : Ideal (𝓞 K) // absNorm I = n} :=
      { toFun := fun I ↦ ⟨I.1.1, I.2⟩
        invFun := fun I ↦ ⟨⟨I.1, fun h0 ↦ hn (by rw [← I.2, h0, ← bot_eq_zero, Ideal.absNorm_bot])⟩, I.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
    have : Finite {I : NonzeroIdeal K // absNorm I.1 = n} := Finite.of_equiv _ heq.symm
    have := Fintype.ofFinite {I : NonzeroIdeal K // absNorm I.1 = n}
    rw [tsum_fintype]
    calc ∑ I : {I : NonzeroIdeal K // absNorm I.1 = n}, (absNorm (e ⟨n, I⟩).1 : ℝ) ^ (-s)
        = ∑ _I : {I : NonzeroIdeal K // absNorm I.1 = n}, (n : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun I _ ↦ by
            have hI : (e ⟨n, I⟩).1 = I.1.1 := rfl
            rw [hI, I.2]
      _ = (Fintype.card {I : NonzeroIdeal K // absNorm I.1 = n} : ℝ) * (n : ℝ) ^ (-s) := by simp
      _ = (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_congr heq]

/-- Every nonzero prime ideal has `absNorm ≥ 2`. -/
lemma two_le_absNorm_prime {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hne0 ⊢
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero hne0
  have : Nontrivial (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  exact Nat.succ_le_of_lt Finite.one_lt_card

/-- Summability of `∑' v, (absNorm v.asIdeal : ℝ) ^ (-s)` over all nonzero prime ideals for `s > 1`. -/
lemma summable_primeIdeal_rpow (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  let g : HeightOneSpectrum (𝓞 K) → NonzeroIdeal K := fun v ↦ ⟨v.asIdeal, v.ne_bot⟩
  have hg : Function.Injective g := fun _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hsum : Summable ((fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) ∘ g) :=
    (summable_ideal_absNorm_rpow K hs).comp_injective hg
  exact hsum

/-- Multiplicity of `v` in a nonzero ideal `I`. -/
private noncomputable def idealExp {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

/-- Multiplicity of `v` in a finite product `∏ w ∈ F, w.asIdeal ^ e w` equals `e v` for `v ∈ F`. -/
private lemma idealExp_finset_prod {K : Type*} [Field K] [NumberField K]
    (F : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ F) :
    idealExp v (∏ w ∈ F, w.asIdeal ^ e w) = e v := by
  classical
  have hf_eq : ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∈ s, w ≠ v) →
      idealExp v (∏ w ∈ s, w.asIdeal ^ e w) = 0 := by
    intro s hs
    have hne_s : Associates.mk (∏ w ∈ s, w.asIdeal ^ e w) ≠ 0 :=
      Associates.mk_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ w.ne_bot)
    unfold idealExp
    have h_not_dvd : ¬ v.asIdeal ∣ ∏ w ∈ s, w.asIdeal ^ e w := by
      intro hdvd
      have hvp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨w, hw, hvw⟩ := hvp.exists_mem_finset_dvd hdvd
      have hvw' := hvp.dvd_of_dvd_pow hvw
      have hwp : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
      rw [hvp.dvd_prime_iff_associated hwp, associated_iff_eq] at hvw'
      exact hs w hw (HeightOneSpectrum.ext hvw'.symm)
    by_contra hpos
    have h1 : 1 ≤ (Associates.mk v.asIdeal).count
        (Associates.mk (∏ w ∈ s, w.asIdeal ^ e w)).factors := Nat.pos_of_ne_zero hpos
    have h1 : (Associates.mk v.asIdeal) ^ 1 ≤
        Associates.mk (∏ w ∈ s, w.asIdeal ^ e w) :=
      (Associates.prime_pow_dvd_iff_le hne_s v.associates_irreducible).mpr h1
    rw [pow_one] at h1
    exact h_not_dvd (Associates.mk_dvd_mk.mp h1)
  unfold idealExp
  rw [← Finset.mul_prod_erase F _ hv]
  have h1 : v.asIdeal ^ e v ≠ 0 := pow_ne_zero _ v.ne_bot
  have h2 : (∏ w ∈ F.erase v, w.asIdeal ^ e w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ w.ne_bot
  have hmk : Associates.mk (v.asIdeal ^ e v * ∏ w ∈ F.erase v, w.asIdeal ^ e w) =
      Associates.mk (v.asIdeal ^ e v) * Associates.mk (∏ w ∈ F.erase v, w.asIdeal ^ e w) := rfl
  rw [hmk, Associates.count_mul (Associates.mk_ne_zero.mpr h1) (Associates.mk_ne_zero.mpr h2)
    v.associates_irreducible]
  have hc2 : (Associates.mk v.asIdeal).count
      (Associates.mk (∏ w ∈ F.erase v, w.asIdeal ^ e w)).factors = 0 :=
    hf_eq (F.erase v) fun w hw ↦ (Finset.mem_erase.mp hw).1
  rw [hc2, add_zero]
  have hc1 : ∀ k : ℕ, (Associates.mk v.asIdeal).count (Associates.mk (v.asIdeal ^ k)).factors = k := by
    intro k
    induction k with
    | zero =>
      have h := hf_eq ∅ (by simp)
      simp only [Finset.prod_empty] at h
      exact h
    | succ k ih =>
      rw [pow_succ, ← Associates.mk_mul_mk,
        Associates.count_mul (Associates.mk_ne_zero.mpr (pow_ne_zero _ v.ne_bot))
          (Associates.mk_ne_zero.mpr v.ne_bot) v.associates_irreducible, ih,
        Associates.count_self v.associates_irreducible]
  exact hc1 (e v)

/-- Positivity of `(dedekindZeta K s).re` for real `s > 1`. -/
lemma dedekindZeta_re_pos (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    0 < (dedekindZeta K s).re := by
  rw [← tsum_ideal_absNorm_eq_dedekindZeta_re K hs]
  have htop : (⊤ : Ideal (𝓞 K)) ≠ 0 := by
    intro h0
    have : (1 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by rw [bot_eq_zero, ← h0]; trivial
    exact one_ne_zero (Ideal.mem_bot.mp this)
  exact (summable_ideal_absNorm_rpow K hs).tsum_pos (fun _ ↦ by positivity) ⟨⊤, htop⟩ (by simp)

/-- Lower bound: `primeIdealZetaSum Set.univ s ≤ Real.log (dedekindZeta K s).re`. -/
lemma primeIdealZetaSum_le_log_dedekindZeta (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) :
    (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤
      Real.log (dedekindZeta K s).re := by
  classical
  have hsumP := summable_primeIdeal_rpow K hs
  have hsumI := summable_ideal_absNorm_rpow K hs
  rw [← Real.exp_le_exp, Real.exp_log (dedekindZeta_re_pos K hs),
    ← tsum_ideal_absNorm_eq_dedekindZeta_re K hs, primeIdealZetaSum_def,
    tsum_univ fun v : HeightOneSpectrum (𝓞 K) ↦ (absNorm v.asIdeal : ℝ) ^ (-s)]
  refine le_of_tendsto_of_tendsto ((Real.continuous_exp.tendsto _).comp hsumP.hasSum)
    tendsto_const_nhds ?_
  filter_upwards with F
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      Real.exp ((absNorm v.asIdeal : ℝ) ^ (-s)) ≤ (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
    intro v
    have hNv := two_le_absNorm_prime v
    have hlt1 : (absNorm v.asIdeal : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm v.asIdeal by omega)) (by linarith)
    rw [le_inv_comm₀ (Real.exp_pos _) (by linarith), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(absNorm v.asIdeal : ℝ) ^ (-s))]
  have hexp_le : Real.exp (∑ v ∈ F, (absNorm v.asIdeal : ℝ) ^ (-s)) ≤
      ∏ v ∈ F, (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
    rw [Real.exp_sum]
    gcongr with v hv
    exact hterm v
  refine hexp_le.trans ?_
  have hgeom : ∀ v : HeightOneSpectrum (𝓞 K),
      HasSum (fun k : ℕ ↦ ((absNorm v.asIdeal : ℝ) ^ (-s)) ^ k)
        (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := fun v ↦
    hasSum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (show 1 < absNorm v.asIdeal by linarith [two_le_absNorm_prime v]))
        (by linarith))
  have hprod_t : Tendsto (fun M : ℕ ↦ ∏ v ∈ F, ∑ k ∈ Finset.range M, ((absNorm v.asIdeal : ℝ) ^ (-s)) ^ k)
      atTop (𝓝 (∏ v ∈ F, (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹)) := by
    clear hexp_le hterm
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.prod_cons]
      exact (hgeom a).tendsto_sum_nat.mul ih
  refine le_of_tendsto hprod_t ?_
  filter_upwards with M
  rw [Finset.prod_sum]
  let mkIdeal : (∀ v ∈ F, ℕ) → NonzeroIdeal K := fun e ↦
    ⟨∏ v ∈ F.attach, v.1.asIdeal ^ (e v.1 v.2),
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.1.ne_bot⟩
  have hnorm_mk : ∀ e : (∀ v ∈ F, ℕ),
      (absNorm (mkIdeal e).1 : ℝ) ^ (-s) =
        ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (e v.1 v.2) := by
    intro e
    simp only [mkIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
    rw [finset_prod_rpow_nonneg _ _ _ (fun _ _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hinj : Function.Injective mkIdeal := by
    intro e₁ e₂ h
    have hval : ∏ v ∈ F.attach, v.1.asIdeal ^ (e₁ v.1 v.2) =
        ∏ v ∈ F.attach, v.1.asIdeal ^ (e₂ v.1 v.2) := congrArg Subtype.val h
    let ext₁ : HeightOneSpectrum (𝓞 K) → ℕ := fun w ↦ if hw : w ∈ F then e₁ w hw else 0
    let ext₂ : HeightOneSpectrum (𝓞 K) → ℕ := fun w ↦ if hw : w ∈ F then e₂ w hw else 0
    have heq₁ : ∏ v ∈ F.attach, v.1.asIdeal ^ (e₁ v.1 v.2) = ∏ w ∈ F, w.asIdeal ^ ext₁ w := by
      rw [← Finset.prod_attach F]
      exact Finset.prod_congr rfl fun v _ ↦ by simp [ext₁, v.2]
    have heq₂ : ∏ v ∈ F.attach, v.1.asIdeal ^ (e₂ v.1 v.2) = ∏ w ∈ F, w.asIdeal ^ ext₂ w := by
      rw [← Finset.prod_attach F]
      exact Finset.prod_congr rfl fun v _ ↦ by simp [ext₂, v.2]
    rw [heq₁, heq₂] at hval
    funext v hv
    have := congrArg (idealExp v) hval
    rw [idealExp_finset_prod F ext₁ v hv, idealExp_finset_prod F ext₂ v hv] at this
    simpa [ext₁, ext₂, hv] using this
  let S : Finset (NonzeroIdeal K) := (F.pi fun _ ↦ Finset.range M).image mkIdeal
  calc ∑ e ∈ F.pi (fun _ ↦ Finset.range M),
          ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (e v.1 v.2)
      = ∑ e ∈ F.pi (fun _ ↦ Finset.range M), (absNorm (mkIdeal e).1 : ℝ) ^ (-s) :=
        Finset.sum_congr rfl fun e _ ↦ (hnorm_mk e).symm
    _ = ∑ I ∈ S, (absNorm I.1 : ℝ) ^ (-s) := by rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    _ ≤ ∑' I : NonzeroIdeal K, (absNorm I.1 : ℝ) ^ (-s) :=
        hsumI.sum_le_tsum S (fun _ _ ↦ by positivity)

/-- Upper bound: `Real.log (dedekindZeta K s).re ≤ primeIdealZetaSum Set.univ s + C_K` for `s > 1`. -/
lemma log_dedekindZeta_le_primeIdealZetaSum_add (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      Real.log (dedekindZeta K s).re ≤
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s + C := by
  classical
  have hsum2 := summable_primeIdeal_rpow K (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * ∑' v : HeightOneSpectrum (𝓞 K), (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)), fun s hs ↦ ?_⟩
  have hsumP := summable_primeIdeal_rpow K hs
  have hsumI := summable_ideal_absNorm_rpow K hs
  rw [← Real.exp_le_exp, Real.exp_log (dedekindZeta_re_pos K hs),
    ← tsum_ideal_absNorm_eq_dedekindZeta_re K hs, primeIdealZetaSum_def,
    tsum_univ fun v : HeightOneSpectrum (𝓞 K) ↦ (absNorm v.asIdeal : ℝ) ^ (-s)]
  refine le_of_tendsto_of_tendsto hsumI.hasSum tendsto_const_nhds ?_
  filter_upwards with G
  let suppOf : NonzeroIdeal K → Finset (HeightOneSpectrum (𝓞 K)) := fun I ↦
    (Ideal.hasFiniteMulSupport I.2).toFinset
  let F : Finset (HeightOneSpectrum (𝓞 K)) := G.biUnion suppOf
  let M : ℕ := 1 + G.sup fun I ↦ F.sup fun v ↦ idealExp v I.1
  have hfac_eq : ∀ I ∈ G, I.1 = ∏ v ∈ F, v.asIdeal ^ idealExp v I.1 := by
    intro I hI
    have h1 := (Ideal.finprod_heightOneSpectrum_factorization I.2).symm
    have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦ v.maxPowDividing I.1) ⊆ F :=
      fun v hv ↦ Finset.mem_biUnion.mpr ⟨I, hI, (Set.Finite.mem_toFinset _).mpr hv⟩
    conv_lhs => rw [h1, finprod_eq_prod_of_mulSupport_subset _ hsub]
    rfl
  have hle_prod : ∑ I ∈ G, (absNorm I.1 : ℝ) ^ (-s) ≤
      ∏ v ∈ F, ∑ k ∈ Finset.range M, ((absNorm v.asIdeal : ℝ) ^ (-s)) ^ k := by
    rw [Finset.prod_sum]
    let toVec : NonzeroIdeal K → (∀ v ∈ F, ℕ) := fun I v _ ↦ idealExp v I.1
    have hmem : ∀ I ∈ G, toVec I ∈ F.pi (fun _ ↦ Finset.range M) := by
      intro I hI
      rw [Finset.mem_pi]
      intro v hv
      rw [Finset.mem_range]
      have h1 : idealExp v I.1 ≤ F.sup fun w ↦ idealExp w I.1 :=
        Finset.le_sup (f := fun w ↦ idealExp w I.1) hv
      have h2 : (F.sup fun w ↦ idealExp w I.1) ≤ G.sup fun J ↦ F.sup fun w ↦ idealExp w J.1 :=
        Finset.le_sup (f := fun J ↦ F.sup fun w ↦ idealExp w J.1) hI
      dsimp [toVec, M]
      omega
    have hinj : Set.InjOn toVec G := by
      intro I₁ hI₁ I₂ hI₂ heq
      apply Subtype.ext
      rw [hfac_eq I₁ hI₁, hfac_eq I₂ hI₂]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have := congrFun (congrFun heq v) hv
      simp only [toVec] at this
      rw [this]
    have hnorm : ∀ I ∈ G, (absNorm I.1 : ℝ) ^ (-s) =
        ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (toVec I v.1 v.2) := by
      intro I hI
      conv_lhs => rw [hfac_eq I hI]
      rw [map_prod, Nat.cast_prod, finset_prod_rpow_nonneg _ _ _ (fun _ _ ↦ by positivity),
        ← Finset.prod_attach F]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp only [map_pow, Nat.cast_pow, toVec]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc ∑ I ∈ G, (absNorm I.1 : ℝ) ^ (-s)
        = ∑ I ∈ G, ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (toVec I v.1 v.2) :=
          Finset.sum_congr rfl hnorm
      _ = ∑ e ∈ G.image toVec, ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (e v.1 v.2) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ e ∈ F.pi (fun _ ↦ Finset.range M),
            ∏ v ∈ F.attach, ((absNorm v.1.asIdeal : ℝ) ^ (-s)) ^ (e v.1 v.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          intro e he
          rcases Finset.mem_image.mp he with ⟨I, hI, rfl⟩
          exact hmem I hI
  refine hle_prod.trans ?_
  have h1 : ∏ v ∈ F, ∑ k ∈ Finset.range M, ((absNorm v.asIdeal : ℝ) ^ (-s)) ^ k ≤
      ∏ v ∈ F, (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
    gcongr with v hv
    have hlt1 : (absNorm v.asIdeal : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (show 1 < absNorm v.asIdeal by linarith [two_le_absNorm_prime v]))
        (by linarith)
    have hgeom := hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt1
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)
  have h2 : ∀ v : HeightOneSpectrum (𝓞 K),
      (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ ≤
        Real.exp ((absNorm v.asIdeal : ℝ) ^ (-s) + 2 * (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
    intro v
    have hNv := two_le_absNorm_prime v
    set t : ℝ := (absNorm v.asIdeal : ℝ) ^ (-s)
    have ht_nn : 0 ≤ t := by positivity
    have ht_le_half : t ≤ 1 / 2 := by
      have ha : t ≤ (absNorm v.asIdeal : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ absNorm v.asIdeal by omega))
          (by linarith)
      have hb : (absNorm v.asIdeal : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hNv) (by norm_num)
      have hc : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      exact ha.trans (hb.trans hc.le)
    have htsq : t ^ 2 ≤ (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
      by_cases hs2 : s ≤ 2
      · -- Wait: for s ≤ 2, t² = Nv^{-2s} ≤ Nv^{-2} since -2s ≤ -2!
        calc t ^ 2 = (absNorm v.asIdeal : ℝ) ^ (-s * 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (show 1 ≤ absNorm v.asIdeal by omega)) (by linarith)
      · calc t ^ 2 = (absNorm v.asIdeal : ℝ) ^ (-s * 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (show 1 ≤ absNorm v.asIdeal by omega)) (by linarith)
    have hinv_le : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hfac : (1 + t + 2 * t ^ 2) * (1 - t) = 1 + t ^ 2 * (1 - 2 * t) := by ring
      rw [hfac]
      have hnonneg : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
      linarith
    calc (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := hinv_le
      _ ≤ Real.exp (t + 2 * t ^ 2) := by linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
      _ ≤ Real.exp (t + 2 * (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hprod_le : ∏ v ∈ F, (1 - (absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ ≤
      ∏ v ∈ F, Real.exp ((absNorm v.asIdeal : ℝ) ^ (-s) + 2 * (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hlt1 : (absNorm a.asIdeal : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (show 1 < absNorm a.asIdeal by linarith [two_le_absNorm_prime a]))
          (by linarith)
      exact mul_le_mul (h2 a) ih
        (Finset.prod_nonneg fun v _ ↦ by
          have hv1 : (absNorm v.asIdeal : ℝ) ^ (-s) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg
              (by exact_mod_cast (show 1 < absNorm v.asIdeal by linarith [two_le_absNorm_prime v]))
              (by linarith)
          exact inv_nonneg.mpr (by linarith))
        (Real.exp_nonneg _)
  calc ∏ v ∈ F, ∑ k ∈ Finset.range M, ((absNorm v.asIdeal : ℝ) ^ (-s)) ^ k
      ≤ ∏ v ∈ F, Real.exp ((absNorm v.asIdeal : ℝ) ^ (-s) + 2 * (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) :=
        h1.trans hprod_le
    _ = Real.exp (∑ v ∈ F, (absNorm v.asIdeal : ℝ) ^ (-s) +
          2 * ∑ v ∈ F, (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ Real.exp ((∑' v : HeightOneSpectrum (𝓞 K), (absNorm v.asIdeal : ℝ) ^ (-s)) +
          2 * ∑' v : HeightOneSpectrum (𝓞 K), (absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have ha := hsumP.sum_le_tsum F (fun _ _ ↦ by positivity)
        have hb := hsum2.sum_le_tsum F (fun _ _ ↦ by positivity)
        linarith

/-- For any number field `K`, `log (dedekindZeta K s).re / (-log (s - 1)) → 1` as `s → 1⁺`. -/
lemma tendsto_log_dedekindZeta_div_neg_log (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ ↦ Real.log (dedekindZeta K s).re / (-Real.log (s - 1))) (𝓝[>] 1) (𝓝 1) := by
  have hres := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hpos := dedekindZeta_residue_pos K
  have hres_re : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.tendsto _).comp hres
    refine h.congr fun s ↦ ?_
    simp only [Function.comp_apply]
    have hcast : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hlog_res : Tendsto (fun s : ℝ ↦ Real.log ((s - 1) * (dedekindZeta K s).re))
      (𝓝[>] 1) (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hres_re
  have hneg_log : Tendsto (fun s : ℝ ↦ -Real.log (s - 1)) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun s : ℝ ↦ s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_right 1).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have h1 : Tendsto (fun s : ℝ ↦ 1 + Real.log ((s - 1) * (dedekindZeta K s).re) / (-Real.log (s - 1)))
      (𝓝[>] 1) (𝓝 (1 + 0)) := tendsto_const_nhds.add (hlog_res.div_atTop hneg_log)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hneg_log.eventually_gt_atTop 0] with s hs hnl
  have hpos_s : 0 < s - 1 := sub_pos.mpr hs
  have hpos_z : 0 < (dedekindZeta K s).re := dedekindZeta_re_pos K hs
  rw [Real.log_mul hpos_s.ne' hpos_z.ne']
  have hne : Real.log (s - 1) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Non-degree-1 prime ideals of `𝓞 K` have `∑' (absNorm v) ^ (-s)` uniformly bounded for `s > 1`. -/
lemma non_degree_one_primeIdealZetaSum_bounded (K : Type*) [Field K] [NumberField K]
    (B : Finset ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s -
        ({v : HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ B}).primeIdealZetaSum s ≤ C := by
  classical
  let S₁ : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ B}
  let S_bad : Set (HeightOneSpectrum (𝓞 K)) := {v | Ideal.absNorm v.asIdeal ∈ B}
  have hfin_bad : S_bad.Finite := by
    have : S_bad = ⋃ n ∈ (B : Set ℕ), {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} := by
      ext v; simp [S_bad]
    rw [this]
    refine (B.finite_toSet).biUnion fun n _ ↦ ?_
    have hfin : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq n
    refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal) ?_
      (fun a _ b _ h ↦ HeightOneSpectrum.ext h)
    have hfin_set : {I : Ideal (𝓞 K) | absNorm I = n}.Finite := Set.toFinite _
    refine hfin_set.subset ?_
    rintro I ⟨v, hv, rfl⟩
    exact hv
  have hSbad_sum : ∀ s : ℝ, 1 < s → S_bad.primeIdealZetaSum s ≤ S_bad.ncard := fun s hs ↦
    primeIdealZetaSum_le_card_of_finite hfin_bad (by linarith)
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | ¬ (Ideal.absNorm v.asIdeal).Prime}
  have hS₂_bdd : ∃ C₂ : ℝ, ∀ s : ℝ, 1 < s → S₂.primeIdealZetaSum s ≤ C₂ := by
    have hsum_p2 : Summable fun p : Nat.Primes ↦ (p.1 : ℝ) ^ (-(2 : ℝ)) := by
      have hZ : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)) :=
        (Real.summable_nat_rpow_inv.mpr (by norm_num)).congr fun n ↦
          (Real.rpow_neg (Nat.cast_nonneg n) 2).symm
      exact hZ.comp_injective Subtype.val_injective
    refine ⟨(Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 : ℝ)), fun s hs ↦ ?_⟩
    rw [primeIdealZetaSum_def]
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
    have hunder_ne_bot : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.under ℤ v.asIdeal ≠ ⊥ := by
      intro v hbot
      have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ Ideal.under ℤ v.asIdeal := by
        rw [Ideal.mem_comap, map_natCast]
        exact Ideal.absNorm_mem v.asIdeal
      rw [hbot, Ideal.mem_bot] at hmem
      have h0 : Ideal.absNorm v.asIdeal = 0 := by exact_mod_cast hmem
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
    let primeOf : HeightOneSpectrum (𝓞 K) → Nat.Primes := fun v ↦
      ⟨(Ideal.under ℤ v.asIdeal).absNorm, by
        have h1 : (Ideal.under ℤ v.asIdeal).IsPrime := Ideal.IsPrime.comap _
        have h2 : Ideal.under ℤ v.asIdeal ≠ ⊥ := hunder_ne_bot v
        have hnorm : (Ideal.under ℤ v.asIdeal).absNorm =
            (Submodule.IsPrincipal.generator (Ideal.under ℤ v.asIdeal)).natAbs := by
          set g : ℤ := Submodule.IsPrincipal.generator (Ideal.under ℤ v.asIdeal)
          have hsp : Ideal.span {((Ideal.under ℤ v.asIdeal).absNorm : ℤ)} = Ideal.span {g} := by
            rw [Int.ideal_span_absNorm_eq_self, Ideal.span_singleton_generator]
          have hassoc : Associated ((Ideal.under ℤ v.asIdeal).absNorm : ℤ) g :=
            Ideal.span_singleton_eq_span_singleton.mp hsp
          simpa using Int.associated_iff_natAbs.mp hassoc
        rw [hnorm]
        exact Int.prime_iff_natAbs_prime.mp
          ((Ideal.span_singleton_prime (by
            intro hg
            exact h2 (by rw [← Ideal.span_singleton_generator (Ideal.under ℤ v.asIdeal), hg,
              Ideal.span_singleton_zero]))).mp
            (by rwa [Ideal.span_singleton_generator]))⟩
    have hnorm_ge : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S₂ →
        (primeOf v).1 ^ 2 ≤ Ideal.absNorm v.asIdeal := by
      intro v hv
      have hp : (primeOf v).1.Prime := (primeOf v).2
      have hspan : Ideal.under ℤ v.asIdeal = Ideal.span {((primeOf v).1 : ℤ)} :=
        (Int.ideal_span_absNorm_eq_self _).symm
      have : v.asIdeal.IsPrime := v.isPrime
      have : v.asIdeal.LiesOver (Ideal.span {((primeOf v).1 : ℤ)}) := ⟨hspan.symm⟩
      have heq := Ideal.pow_inertiaDeg (primeOf v).1 v.asIdeal
      rw [← heq]
      have hf_ge2 : 2 ≤ v.asIdeal.inertiaDeg ℤ := by
        by_contra hlt
        have hpos_f : 0 < v.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos v.asIdeal ℤ
        have hf1 : v.asIdeal.inertiaDeg ℤ = 1 := by omega
        rw [hf1, pow_one] at heq
        exact hv (heq ▸ hp)
      exact Nat.pow_le_pow_right hp.pos hf_ge2
    have hcard_fiber : ∀ p : Nat.Primes,
        (F.filter fun v ↦ primeOf v.1 = p).card ≤ Module.finrank ℚ K := by
      intro p
      let P : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
      have hpI : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.mp p.2
      have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpI.irreducible
      have hP0 : P ≠ ⊥ := by
        intro h0
        have : (p.1 : ℤ) = 0 := Ideal.span_singleton_eq_bot.mp h0
        exact p.2.ne_zero (by exact_mod_cast this)
      have hfinP : Finite (P.primesOver (𝓞 K)) :=
        Set.Finite.to_subtype <| (primesOverFinset P (𝓞 K)).finite_toSet.subset fun Q hQ ↦
          (mem_primesOverFinset_iff hP0 (𝓞 K)).mpr hQ
      have : Fintype (P.primesOver (𝓞 K)) := Fintype.ofFinite _
      have hsum := Ideal.sum_ramification_inertia_eq_finrank (p := P) (S := 𝓞 K)
      rw [NumberField.RingOfIntegers.rank K] at hsum
      have hge_card : Fintype.card (P.primesOver (𝓞 K)) ≤ Module.finrank ℚ K := by
        rw [← hsum]
        calc Fintype.card (P.primesOver (𝓞 K))
            = ∑ _Q : P.primesOver (𝓞 K), 1 := by simp
          _ ≤ ∑ Q : P.primesOver (𝓞 K), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
              refine Finset.sum_le_sum fun Q _ ↦ ?_
              have : Q.1.IsPrime := Q.2.1
              have : Q.1.LiesOver P := Q.2.2
              have h1 : 1 ≤ Q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ Q.1
              have h2 : 1 ≤ Q.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q.1 ℤ
              exact Nat.mul_pos h1 h2
      refine le_trans ?_ hge_card
      let toOver : (F.filter fun v ↦ primeOf v.1 = p) → P.primesOver (𝓞 K) := fun v ↦
        ⟨v.1.1.asIdeal, v.1.1.isPrime, ⟨by
          have hpv : primeOf v.1.1 = p := (Finset.mem_filter.mp v.2).2
          have hspan : Ideal.under ℤ v.1.1.asIdeal = Ideal.span {((primeOf v.1.1).1 : ℤ)} :=
            (Int.ideal_span_absNorm_eq_self _).symm
          rw [hpv] at hspan
          exact hspan.symm⟩⟩
      have hinj : Function.Injective toOver := fun a b h ↦
        Subtype.ext (Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h)))
      simpa using Fintype.card_le_of_injective toOver hinj
    let Pset : Finset Nat.Primes := F.image fun v ↦ primeOf v.1
    calc ∑ v ∈ F, (absNorm v.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ Pset, ∑ v ∈ F.filter fun w ↦ primeOf w.1 = p, (absNorm v.1.asIdeal : ℝ) ^ (-s) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : S₂ ↦ primeOf w.1)
            (fun v hv ↦ Finset.mem_image_of_mem (fun w : S₂ ↦ primeOf w.1) hv)]
      _ ≤ ∑ p ∈ Pset, (Module.finrank ℚ K : ℝ) * (p.1 : ℝ) ^ (-(2 : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          calc ∑ v ∈ F.filter fun w ↦ primeOf w.1 = p, (absNorm v.1.asIdeal : ℝ) ^ (-s)
              ≤ ∑ _v ∈ F.filter fun w ↦ primeOf w.1 = p, (p.1 : ℝ) ^ (-(2 : ℝ)) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                have hpv : primeOf v.1 = p := (Finset.mem_filter.mp hv).2
                have hge := hnorm_ge v.1 v.2
                rw [hpv] at hge
                have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.pos
                calc (absNorm v.1.asIdeal : ℝ) ^ (-s)
                    ≤ (absNorm v.1.asIdeal : ℝ) ^ (-(1 : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le
                        (by exact_mod_cast (show 1 ≤ absNorm v.1.asIdeal by linarith [two_le_absNorm_prime v.1]))
                        (by linarith)
                  _ ≤ ((p.1 ^ 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
                      Real.rpow_le_rpow_of_nonpos
                        (by exact_mod_cast pow_pos p.2.pos 2) (by exact_mod_cast hge) (by norm_num)
                  _ = (p.1 : ℝ) ^ (-(2 : ℝ)) := by
                      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
            _ = ((F.filter fun w ↦ primeOf w.1 = p).card : ℝ) * (p.1 : ℝ) ^ (-(2 : ℝ)) := by simp
            _ ≤ (Module.finrank ℚ K : ℝ) * (p.1 : ℝ) ^ (-(2 : ℝ)) := by
                gcongr; exact_mod_cast hcard_fiber p
      _ = (Module.finrank ℚ K : ℝ) * ∑ p ∈ Pset, (p.1 : ℝ) ^ (-(2 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 : ℝ)) := by
          gcongr
          exact hsum_p2.sum_le_tsum Pset (fun _ _ ↦ by positivity)
  obtain ⟨C₂, hC₂⟩ := hS₂_bdd
  refine ⟨S_bad.ncard + C₂, fun s hs ↦ ?_⟩
  have hsumP := summable_primeIdeal_rpow K hs
  have hsplit : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤
      S₁.primeIdealZetaSum s + S_bad.primeIdealZetaSum s + S₂.primeIdealZetaSum s := by
    simp only [primeIdealZetaSum_def,
      tsum_univ fun v : HeightOneSpectrum (𝓞 K) ↦ (absNorm v.asIdeal : ℝ) ^ (-s)]
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
    have hpt : ∀ v ∈ F,
        (absNorm v.asIdeal : ℝ) ^ (-s) ≤
          (if v ∈ S₁ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
          (if v ∈ S_bad then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
          (if v ∈ S₂ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) := by
      intro v _
      have hp : 0 ≤ (absNorm v.asIdeal : ℝ) ^ (-s) := by positivity
      by_cases h1 : (absNorm v.asIdeal).Prime
      · by_cases h2 : absNorm v.asIdeal ∈ B
        · have : v ∈ S_bad := h2; split_ifs <;> linarith
        · have : v ∈ S₁ := ⟨h1, h2⟩; split_ifs <;> linarith
      · have : v ∈ S₂ := h1; split_ifs <;> linarith
    have hle_sub : ∀ (S : Set (HeightOneSpectrum (𝓞 K))),
        ∑ v ∈ F, (if v ∈ S then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) ≤
          S.primeIdealZetaSum s := by
      intro S
      rw [primeIdealZetaSum_def, ← Finset.sum_filter]
      let T : Finset S := (F.filter (· ∈ S)).attach.image fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
      calc ∑ v ∈ F.filter (· ∈ S), (absNorm v.asIdeal : ℝ) ^ (-s)
          = ∑ v ∈ (F.filter (· ∈ S)).attach, (absNorm v.1.asIdeal : ℝ) ^ (-s) :=
            (Finset.sum_attach _ _).symm
        _ = ∑ w ∈ T, (absNorm w.1.asIdeal : ℝ) ^ (-s) := by
            symm
            exact Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (congrArg (Subtype.val : S → HeightOneSpectrum (𝓞 K)) h))
        _ ≤ ∑' w : S, (absNorm w.1.asIdeal : ℝ) ^ (-s) :=
            (hsumP.comp_injective Subtype.val_injective).sum_le_tsum T (fun _ _ ↦ by positivity)
    calc ∑ v ∈ F, (absNorm v.asIdeal : ℝ) ^ (-s)
        ≤ ∑ v ∈ F, ((if v ∈ S₁ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
            (if v ∈ S_bad then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
            (if v ∈ S₂ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0)) := Finset.sum_le_sum hpt
      _ = (∑ v ∈ F, if v ∈ S₁ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
          (∑ v ∈ F, if v ∈ S_bad then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) +
          (∑ v ∈ F, if v ∈ S₂ then (absNorm v.asIdeal : ℝ) ^ (-s) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ S₁.primeIdealZetaSum s + S_bad.primeIdealZetaSum s + S₂.primeIdealZetaSum s := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · convert hle_sub S₁
          · convert hle_sub S_bad
          · convert hle_sub S₂
      _ = (∑' 𝔭 : S₁, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) +
          (∑' 𝔭 : S_bad, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) +
          (∑' 𝔭 : S₂, (absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) := by
          simp only [primeIdealZetaSum_def]
  linarith [hSbad_sum s hs, hC₂ s hs]

/-- Key contradiction lemma: given number fields `L, M` with `Algebra (𝓞 L) (𝓞 M)`, `q ≥ 2`, and
a finite bad set `B : Finset ℕ`, it is impossible that every degree-1 prime ideal `v` of `𝓞 L`
with `absNorm v.asIdeal ∉ B` has at least `q` distinct prime ideals `w` of `𝓞 M` with
`w.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = v.asIdeal` and `absNorm w.asIdeal = absNorm v.asIdeal`. -/
theorem false_of_degree_one_split
    (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra (𝓞 L) (𝓞 M)]
    (q : ℕ) (hq : 2 ≤ q) (B : Finset ℕ)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 L),
      (Ideal.absNorm v.asIdeal).Prime → Ideal.absNorm v.asIdeal ∉ B →
      ∃ S : Finset (HeightOneSpectrum (𝓞 M)), q ≤ S.card ∧
        ∀ w ∈ S, w.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = v.asIdeal ∧
          Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal) :
    False := by
  classical
  let S₁ : Set (HeightOneSpectrum (𝓞 L)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ Ideal.absNorm v.asIdeal ∉ B}
  have hchoose : ∀ v : S₁, ∃ f : Fin q ↪ HeightOneSpectrum (𝓞 M),
      ∀ i : Fin q, (f i).asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = v.1.asIdeal ∧
        Ideal.absNorm (f i).asIdeal = Ideal.absNorm v.1.asIdeal := by
    intro v
    obtain ⟨S, hcard, hS⟩ := hsplit v.1 v.2.1 v.2.2
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (by simp [hcard] : Fintype.card (Fin q) ≤ Fintype.card S)
    exact ⟨e.trans (Function.Embedding.subtype _), fun i ↦ hS _ (e i).2⟩
  choose f hf using hchoose
  let Φ : S₁ × Fin q → HeightOneSpectrum (𝓞 M) := fun p ↦ f p.1 p.2
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h
    have hv : v₁ = v₂ := by
      apply Subtype.ext; apply HeightOneSpectrum.ext
      have h1 := (hf v₁ i₁).1
      have h2 := (hf v₂ i₂).1
      rw [show f v₁ i₁ = f v₂ i₂ from h] at h1
      rw [← h1, h2]
    subst hv
    exact Prod.ext rfl ((f v₁).injective h)
  have hmul_le : ∀ s : ℝ, 1 < s →
      (q : ℝ) * S₁.primeIdealZetaSum s ≤
        (Set.univ : Set (HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s := by
    intro s hs
    have hsumM := summable_primeIdeal_rpow M hs
    rw [primeIdealZetaSum_def, primeIdealZetaSum_def,
      tsum_univ fun w : HeightOneSpectrum (𝓞 M) ↦ (absNorm w.asIdeal : ℝ) ^ (-s)]
    have hle_prod : (q : ℝ) * ∑' v : S₁, (absNorm v.1.asIdeal : ℝ) ^ (-s) =
        ∑' p : S₁ × Fin q, (absNorm (Φ p).asIdeal : ℝ) ^ (-s) := by
      have hsumProd : Summable fun p : S₁ × Fin q ↦ (absNorm (Φ p).asIdeal : ℝ) ^ (-s) :=
        hsumM.comp_injective hΦ_inj
      rw [hsumProd.tsum_prod]
      simp_rw [tsum_fintype,
        show ∀ v : S₁, ∀ i : Fin q, absNorm (Φ (v, i)).asIdeal = absNorm v.1.asIdeal from
          fun v i ↦ (hf v i).2]
      simp [tsum_mul_left]
    rw [hle_prod]
    exact (hsumM.comp_injective hΦ_inj).tsum_le_tsum_of_inj Φ hΦ_inj
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsumM
  obtain ⟨CL, hCL⟩ := log_dedekindZeta_le_primeIdealZetaSum_add L
  obtain ⟨CB, hCB⟩ := non_degree_one_primeIdealZetaSum_bounded L B
  have hneg_log : Tendsto (fun s : ℝ ↦ -Real.log (s - 1)) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun s : ℝ ↦ s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_right 1).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have hlow : Tendsto (fun s : ℝ ↦
      (q : ℝ) * (Real.log (dedekindZeta L s).re / (-Real.log (s - 1))) -
        (q : ℝ) * (CL + CB) / (-Real.log (s - 1))) (𝓝[>] 1) (𝓝 ((q : ℝ) * 1 - 0)) :=
    (tendsto_const_nhds.mul (tendsto_log_dedekindZeta_div_neg_log L)).sub
      (tendsto_const_nhds.div_atTop hneg_log)
  simp only [mul_one, sub_zero] at hlow
  have hhigh := tendsto_log_dedekindZeta_div_neg_log M
  have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (q : ℝ) * (Real.log (dedekindZeta L s).re / (-Real.log (s - 1))) -
        (q : ℝ) * (CL + CB) / (-Real.log (s - 1)) ≤
      Real.log (dedekindZeta M s).re / (-Real.log (s - 1)) := by
    filter_upwards [self_mem_nhdsWithin, hneg_log.eventually_gt_atTop 0] with s hs hnl
    have h1 := hCL s hs
    have h2 := hCB s hs
    have h3 := hmul_le s hs
    have h4 := primeIdealZetaSum_le_log_dedekindZeta M hs
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hineq : (q : ℝ) * (Real.log (dedekindZeta L s).re - (CL + CB)) ≤
        Real.log (dedekindZeta M s).re := by nlinarith
    have := div_le_div_of_nonneg_right hineq hnl.le
    calc (q : ℝ) * (Real.log (dedekindZeta L s).re / (-Real.log (s - 1))) -
            (q : ℝ) * (CL + CB) / (-Real.log (s - 1))
        = (q : ℝ) * (Real.log (dedekindZeta L s).re - (CL + CB)) / (-Real.log (s - 1)) := by ring
      _ ≤ Real.log (dedekindZeta M s).re / (-Real.log (s - 1)) := this
  have hq_le_one : (q : ℝ) ≤ 1 := le_of_tendsto_of_tendsto hlow hhigh hle_ev
  have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

end JSP001019
