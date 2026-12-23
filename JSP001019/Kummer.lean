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
public import JSP001019.ZetaCompare
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.KummerDedekind
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Conductor
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

@[expose] public section

/-!
# Kummer Extension Contradiction for Multiplicatively Independent Pairs

If `x, y ≥ 2` have the same prime divisors, equal multiplicative orders modulo every prime not
dividing `x`, and multiplicatively independent prime factorizations, then choosing a sufficiently
large prime `q` yields a Kummer tower `F = ℚ(ζ_q) ⊂ L = F(x^{1/q}) ⊂ M = L(y^{1/q})` where all
but finitely many degree-1 primes of `𝓞 L` split completely in `𝓞 M`, contradicting
`JSP001019.false_of_degree_one_split`.
-/

namespace JSP001019

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

/-! ### Factorization of `X ^ q - C a` from a primitive `q`-th root of unity and one root -/

private lemma X_pow_sub_C_eq_prod_linear {K : Type*} [Field K] {q : ℕ} (hq : 0 < q)
    {ζ r a : K} (hζ : IsPrimitiveRoot ζ q) (hr : r ^ q = a) (ha : a ≠ 0) :
    (X ^ q - C a : K[X]) = ∏ i : Fin q, (X - C (ζ ^ i.1 * r)) := by
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, zero_pow hq.ne'] at hr; exact ha hr.symm
  have hprod_monic : (∏ i : Fin q, (X - C (ζ ^ i.1 * r)) : K[X]).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg_prod : (∏ i : Fin q, (X - C (ζ ^ i.1 * r)) : K[X]).natDegree = q := by
    rw [natDegree_prod _ _ fun _ _ ↦ (monic_X_sub_C _).ne_zero]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdeg_lhs : (X ^ q - C a : K[X]).natDegree = q := natDegree_X_pow_sub_C a
  have hmonic_lhs : (X ^ q - C a : K[X]).Monic := monic_X_pow_sub_C a hq.ne'
  have hinj : Function.Injective (fun i : Fin q ↦ ζ ^ i.1 * r) := by
    intro i j hij
    have hp := mul_right_cancel₀ hr_ne hij
    exact Fin.ext (hζ.pow_inj i.2 j.2 hp)
  have hroot : ∀ i : Fin q, (X ^ q - C a : K[X]).IsRoot (ζ ^ i.1 * r) := by
    intro i
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm i.1 q,
      pow_mul, hζ.pow_eq_one, one_pow, one_mul, hr, sub_self]
  have hdvd : (∏ i : Fin q, (X - C (ζ ^ i.1 * r)) : K[X]) ∣ (X ^ q - C a : K[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ dvd_iff_isRoot.mpr (hroot i)
    intro i _ j _ hij
    exact pairwise_coprime_X_sub_C hinj hij
  exact eq_of_monic_of_associated hmonic_lhs hprod_monic
    (associated_of_dvd_of_natDegree_le hdvd hmonic_lhs.ne_zero (by rw [hdeg_lhs, hdeg_prod])).symm

/-! ### Kummer irreducibility -/

private lemma kummer_irreducible {K : Type*} [Field K] {q : ℕ} (hq : q.Prime)
    {ζ a : K} (hζ : IsPrimitiveRoot ζ q) (ha : a ≠ 0) (hnr : ∀ α : K, α ^ q ≠ a) :
    Irreducible (X ^ q - C a : K[X]) := by
  have hmonic : (X ^ q - C a : K[X]).Monic := monic_X_pow_sub_C a hq.ne_zero
  have hdeg : (X ^ q - C a : K[X]).natDegree = q := natDegree_X_pow_sub_C a
  have hnotu : ¬ IsUnit (X ^ q - C a : K[X]) := by
    intro hu
    have h0 : (X ^ q - C a : K[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    exact hq.ne_zero h0
  refine ⟨hnotu, fun g h hgh ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hg_nu, hh_nu⟩ := hboth
  have hg_ne : g ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    push Not at h0
    have hd0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    rw [eq_C_of_natDegree_eq_zero hd0] at hg_nu hg_ne
    exact hg_nu (isUnit_C.mpr (IsUnit.mk0 _ (by simpa using hg_ne)))
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    push Not at h0
    have hd0 : h.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    rw [eq_C_of_natDegree_eq_zero hd0] at hh_nu hh_ne
    exact hh_nu (isUnit_C.mpr (IsUnit.mk0 _ (by simpa using hh_ne)))
  have hsum_deg : g.natDegree + h.natDegree = q := by
    rw [← natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  set d := g.natDegree
  have hd_lt : d < q := by omega
  let g₁ : K[X] := C g.leadingCoeff⁻¹ * g
  have hlc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
  have hg₁_monic : g₁.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hg₁_deg : g₁.natDegree = d := by
    rw [natDegree_C_mul (inv_ne_zero hlc_ne)]
  have hg₁_dvd : g₁ ∣ (X ^ q - C a : K[X]) := by
    refine ⟨C g.leadingCoeff * h, ?_⟩
    rw [hgh]
    simp only [g₁]
    rw [mul_assoc, ← mul_assoc g, mul_comm g (C g.leadingCoeff), mul_assoc,
      ← mul_assoc (C g.leadingCoeff⁻¹), ← C_mul, inv_mul_cancel₀ hlc_ne, C_1, one_mul]
  let Kbar := AlgebraicClosure K
  let ι : K →+* Kbar := algebraMap K Kbar
  have hι_inj : Function.Injective ι := ι.injective
  have hdeg_map : ((X ^ q - C a : K[X]).map ι).degree ≠ 0 := by
    rw [degree_map_eq_of_injective hι_inj, degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact_mod_cast hq.ne_zero
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root ((X ^ q - C a : K[X]).map ι) hdeg_map
  have hα_pow : α ^ q = ι a := by
    rw [IsRoot.def, eval_map, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hα_root
    exact hα_root
  have hζ_bar : IsPrimitiveRoot (ι ζ) q := hζ.map_of_injective hι_inj
  have ha_bar_ne : ι a ≠ 0 := fun h0 ↦ ha (hι_inj (by rwa [map_zero]))
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow hq.ne_zero] at hα_pow; exact ha_bar_ne hα_pow.symm
  have hfac_all : (X ^ q - C (ι a) : Kbar[X]) = ∏ i : Fin q, (X - C (ι ζ ^ i.1 * α)) :=
    X_pow_sub_C_eq_prod_linear hq.pos hζ_bar hα_pow ha_bar_ne
  have hg₁_map_dvd : g₁.map ι ∣ ∏ i : Fin q, (X - C (ι ζ ^ i.1 * α)) := by
    rw [← hfac_all]
    simpa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using Polynomial.map_dvd ι hg₁_dvd
  have hsplits : (g₁.map ι).Splits := IsAlgClosed.splits _
  have hg₁_map_monic : (g₁.map ι).Monic := hg₁_monic.map ι
  have hprod_roots : g₁.map ι = ((g₁.map ι).roots.map fun r ↦ X - C r).prod := by
    have := hsplits.eq_prod_roots
    rw [hg₁_map_monic.leadingCoeff, C_1, one_mul] at this
    exact this
  have hcard_roots : (g₁.map ι).roots.card = d := by
    rw [← hsplits.natDegree_eq_card_roots, hg₁_monic.natDegree_map, hg₁_deg]
  have hroot_form : ∀ r ∈ (g₁.map ι).roots, ∃ i : Fin q, r = ι ζ ^ i.1 * α := by
    intro r hr
    have h0 : (g₁.map ι).IsRoot r := isRoot_of_mem_roots hr
    have hdvd0 : (∏ i : Fin q, (X - C (ι ζ ^ i.1 * α))).IsRoot r := by
      rcases hg₁_map_dvd with ⟨t, ht⟩
      rw [IsRoot.def, ht, eval_mul, h0.eq_zero, zero_mul]
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hdvd0
    obtain ⟨i, _, hi⟩ := hdvd0
    exact ⟨i, sub_eq_zero.mp (by simpa [eval_sub, eval_X, eval_C] using hi)⟩
  have hprod_mem : ∃ s : ℕ, (g₁.map ι).roots.prod = ι ζ ^ s * α ^ d := by
    have haux : ∀ m : Multiset Kbar, (∀ r ∈ m, ∃ i : Fin q, r = ι ζ ^ i.1 * α) →
        ∃ s : ℕ, m.prod = ι ζ ^ s * α ^ m.card := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons r m ih =>
        obtain ⟨i, rfl⟩ := hm r (Multiset.mem_cons_self r m)
        obtain ⟨s, hs⟩ := ih fun t ht ↦ hm t (Multiset.mem_cons_of_mem ht)
        refine ⟨i.1 + s, ?_⟩
        rw [Multiset.prod_cons, Multiset.card_cons, hs, pow_add, pow_succ']
        ring
    obtain ⟨s, hs⟩ := haux (g₁.map ι).roots hroot_form
    exact ⟨s, by rwa [hcard_roots] at hs⟩
  obtain ⟨s, hs⟩ := hprod_mem
  have heval0 : ι (g₁.eval 0) = (-1 : Kbar) ^ d * (ι ζ ^ s * α ^ d) := by
    have hmap_ev : ι (g₁.eval 0) = (g₁.map ι).eval 0 := by
      rw [← map_zero ι, ← eval_map_apply (p := g₁) (f := ι) 0]
    rw [hmap_ev, hprod_roots, eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub]
    have hneg : ∀ m : Multiset Kbar, (m.map fun r ↦ -r).prod = (-1 : Kbar) ^ m.card * m.prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons r m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih, pow_succ']
        ring
    rw [hneg, hcard_roots, hs]
  have hζ_ne : ζ ≠ 0 := by
    intro h0; have := hζ.pow_eq_one; rw [h0, zero_pow hq.ne_zero] at this; exact zero_ne_one this
  let c : K := g₁.eval 0 * ((-1 : K) ^ d * ζ ^ s)⁻¹
  have hαd : α ^ d = ι c := by
    have hζb_ne : ι ζ ^ s ≠ 0 := pow_ne_zero _ fun h0 ↦ hζ_ne (hι_inj (by rwa [map_zero]))
    have hneg_ne : (-1 : Kbar) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    simp only [c, map_mul, map_inv₀, map_pow, map_neg, map_one]
    rw [heval0]
    field_simp [hζb_ne, hneg_ne]
  have hd_pos_aux : 0 < d := by omega
  have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.le_of_dvd hd_pos_aux hdvd; omega).symm
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q := by
    have := Nat.gcd_eq_gcd_ab d q
    rw [hcop.gcd_eq_one] at this
    simpa using this
  let β : K := c ^ Nat.gcdA d q * a ^ Nat.gcdB d q
  have hβ_map : ι β = α := by
    simp only [β, map_mul, map_zpow₀]
    rw [← hαd, ← hα_pow, ← zpow_natCast α d, ← zpow_natCast α q,
      ← zpow_mul α, ← zpow_mul α, ← zpow_add₀ hα_ne, ← hbez, zpow_one]
  exact hnr β (hι_inj (by rw [map_pow, hβ_map, hα_pow]))

/-! ### Cyclotomic field `𝔭`-adic valuation at unramified primes -/

private noncomputable def idealCount {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (I : Ideal R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

private lemma idealCount_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0) :
    idealCount v (I * J) = idealCount v I + idealCount v J := by
  unfold idealCount
  have hmk : Associates.mk (I * J) = Associates.mk I * Associates.mk J := rfl
  rw [hmk, Associates.count_mul (Associates.mk_ne_zero.mpr hI) (Associates.mk_ne_zero.mpr hJ)
    v.associates_irreducible]

private lemma idealCount_eq_zero_of_not_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ 0) (hle : ¬ I ≤ v.asIdeal) :
    idealCount v I = 0 := by
  by_contra hne
  have h1 : 1 ≤ idealCount v I := Nat.pos_of_ne_zero hne
  have hd : Associates.mk v.asIdeal ^ 1 ≤ Associates.mk I :=
    (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI) v.associates_irreducible).mpr h1
  rw [pow_one] at hd
  have hdvd : v.asIdeal ∣ I := Associates.mk_dvd_mk.mp hd
  exact hle (Ideal.le_of_dvd hdvd)

private lemma idealCount_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ 0) (k : ℕ) :
    idealCount v (I ^ k) = k * idealCount v I := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact idealCount_eq_zero_of_not_le v one_ne_zero fun h ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h (by rw [Ideal.one_eq_top]; exact Submodule.mem_top)) isUnit_one)
  | succ k ih => rw [pow_succ, idealCount_mul v (pow_ne_zero k hI) hI, ih, Nat.succ_mul]

private lemma idealCount_map_prime_eq_one {F : Type*} [Field F] [NumberField F]
    {q r : ℕ} [NeZero q] [IsCyclotomicExtension {q} ℚ F]
    (hr : r.Prime) (hrq : ¬ r ∣ q)
    (v : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver (Ideal.span {(r : ℤ)})] :
    idealCount v (Ideal.span {(r : 𝓞 F)}) = 1 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have hram : Ideal.ramificationIdx v.asIdeal ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd r F v.asIdeal hrq
  have hmap : (Ideal.span {(r : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(r : 𝓞 F)} := by
    simp [Ideal.map_span]
  have hne : (Ideal.span {(r : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hmap]; intro h0
    have : (r : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp h0
    exact hr.ne_zero (by exact_mod_cast this)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (Ideal.span {(r : ℤ)}) v.asIdeal hne] at hram
  rw [← hmap]
  set I := (Ideal.span {(r : ℤ)}).map (algebraMap ℤ (𝓞 F))
  have hiff : ∀ n : ℕ, n ≤ idealCount v I ↔
      n ≤ (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal := by
    intro n
    rw [idealCount, ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hne) v.associates_irreducible,
      ← Associates.mk_pow,
      show Associates.mk (v.asIdeal ^ n) ≤ Associates.mk I ↔ Associates.mk (v.asIdeal ^ n) ∣ Associates.mk I from Iff.rfl,
      Associates.mk_dvd_mk, pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible hne,
      show normalize v.asIdeal = v.asIdeal from by simp, Nat.cast_le]
  exact (le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)).trans hram

private lemma idealCount_nat_eq_factorization {F : Type*} [Field F] [NumberField F]
    {q r n : ℕ} [NeZero q] [IsCyclotomicExtension {q} ℚ F]
    (hr : r.Prime) (hrq : ¬ r ∣ q) (hn : n ≠ 0)
    (v : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver (Ideal.span {(r : ℤ)})] :
    idealCount v (Ideal.span {(n : 𝓞 F)}) = n.factorization r := by
  set k := n.factorization r
  set m := n / r ^ k
  have hmul : r ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n r)
  have hrm : ¬ r ∣ m := Nat.not_dvd_ordCompl hr hn
  have hm_ne : m ≠ 0 := fun h0 ↦ hn (by rw [← hmul, h0, mul_zero])
  have hsp : Ideal.span {(n : 𝓞 F)} =
      (Ideal.span {(r : 𝓞 F)}) ^ k * Ideal.span {(m : 𝓞 F)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      ← Nat.cast_pow, ← Nat.cast_mul, hmul]
  have hm_not_le : ¬ Ideal.span {(m : 𝓞 F)} ≤ v.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem]
    intro hmem
    have hu : (m : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [Ideal.mem_comap, map_natCast]; exact hmem
    have hunder : v.asIdeal.under ℤ = Ideal.span {(r : ℤ)} :=
      (Ideal.LiesOver.over (p := Ideal.span {(r : ℤ)}) (P := v.asIdeal)).symm
    rw [hunder, Ideal.mem_span_singleton] at hu
    exact hrm (Int.natCast_dvd_natCast.mp hu)
  have hr_span_ne : Ideal.span {(r : 𝓞 F)} ≠ 0 := by
    intro h0
    have : (r : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp h0
    exact hr.ne_zero (by exact_mod_cast this)
  have hm_span_ne : Ideal.span {(m : 𝓞 F)} ≠ 0 := by
    intro h0
    have : (m : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp h0
    exact hm_ne (by exact_mod_cast this)
  rw [hsp, idealCount_mul v (pow_ne_zero k hr_span_ne) hm_span_ne,
    idealCount_pow v hr_span_ne k, idealCount_map_prime_eq_one hr hrq v,
    idealCount_eq_zero_of_not_le v hm_span_ne hm_not_le, mul_one, add_zero]

private lemma exists_val_eq_factorization {F : Type*} [Field F] [NumberField F]
    {q r : ℕ} [NeZero q] [IsCyclotomicExtension {q} ℚ F]
    (hr : r.Prime) (hrq : ¬ r ∣ q) :
    ∃ val : F → ℤ,
      (∀ {a b : F}, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b) ∧
      (∀ {a : F}, a ≠ 0 → ∀ k : ℕ, val (a ^ k) = (k : ℤ) * val a) ∧
      (∀ {n : ℕ}, n ≠ 0 → val (n : F) = (n.factorization r : ℤ)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let P : Ideal ℤ := Ideal.span {(r : ℤ)}
  have hpI : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpI.irreducible
  obtain ⟨⟨𝔭, h𝔭_prime, h𝔭_over⟩⟩ := P.nonempty_primesOver (S := 𝓞 F)
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hr_mem : (r : ℤ) ∈ 𝔭.under ℤ := by
      rw [← h𝔭_over.over]; exact Ideal.subset_span rfl
    rw [hbot, Ideal.mem_comap, map_natCast, Ideal.mem_bot] at hr_mem
    exact hr.ne_zero (by exact_mod_cast hr_mem)
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭_prime, h𝔭_ne_bot⟩
  have : v.asIdeal.LiesOver P := h𝔭_over
  let c : 𝓞 F → ℤ := fun a ↦ (idealCount v (Ideal.span {a}) : ℤ)
  have hc_mul : ∀ {a b : 𝓞 F}, a ≠ 0 → b ≠ 0 → c (a * b) = c a + c b := by
    intro a b ha hb
    dsimp [c]
    have hsa : Ideal.span {a} ≠ 0 := fun h0 ↦ ha (Ideal.span_singleton_eq_bot.mp h0)
    have hsb : Ideal.span {b} ≠ 0 := fun h0 ↦ hb (Ideal.span_singleton_eq_bot.mp h0)
    rw [← Ideal.span_singleton_mul_span_singleton, idealCount_mul v hsa hsb, Nat.cast_add]
  have hfrac_well : ∀ {a₁ b₁ a₂ b₂ : 𝓞 F}, b₁ ≠ 0 → b₂ ≠ 0 →
      a₁ ≠ 0 → a₂ ≠ 0 →
      algebraMap (𝓞 F) F a₁ / algebraMap (𝓞 F) F b₁ =
        algebraMap (𝓞 F) F a₂ / algebraMap (𝓞 F) F b₂ →
      c a₁ - c b₁ = c a₂ - c b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ ha₁ ha₂ heq
    have hb₁' : algebraMap (𝓞 F) F b₁ ≠ 0 :=
      fun h0 ↦ hb₁ (FaithfulSMul.algebraMap_injective (𝓞 F) F (by rwa [map_zero]))
    have hb₂' : algebraMap (𝓞 F) F b₂ ≠ 0 :=
      fun h0 ↦ hb₂ (FaithfulSMul.algebraMap_injective (𝓞 F) F (by rwa [map_zero]))
    have hmul' : algebraMap (𝓞 F) F (a₁ * b₂) = algebraMap (𝓞 F) F (a₂ * b₁) := by
      rw [map_mul, map_mul]
      field_simp [hb₁', hb₂'] at heq
      linear_combination heq
    have hmul : a₁ * b₂ = a₂ * b₁ := FaithfulSMul.algebraMap_injective (𝓞 F) F hmul'
    have := congrArg c hmul
    rw [hc_mul ha₁ hb₂, hc_mul ha₂ hb₁] at this
    omega
  let val : F → ℤ := fun γ ↦
    if hγ : γ = 0 then 0
    else
      let h := IsFractionRing.div_surjective (A := 𝓞 F) γ
      c h.choose - c h.choose_spec.choose
  have hval_div : ∀ {a b : 𝓞 F}, a ≠ 0 → b ≠ 0 →
      val (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b) = c a - c b := by
    intro a b ha hb
    have hne : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b ≠ 0 := by
      refine div_ne_zero ?_ ?_
      · exact fun h0 ↦ ha (FaithfulSMul.algebraMap_injective (𝓞 F) F (by rwa [map_zero]))
      · exact fun h0 ↦ hb (FaithfulSMul.algebraMap_injective (𝓞 F) F (by rwa [map_zero]))
    change (if hγ : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b = 0 then 0 else _) = _
    simp only [hne, ↓reduceDIte]
    set h := IsFractionRing.div_surjective (A := 𝓞 F)
      (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b)
    obtain ⟨hb0, hspec_eq⟩ := h.choose_spec.choose_spec
    have hpair2_ne : h.choose_spec.choose ≠ 0 := nonZeroDivisors.ne_zero hb0
    have hpair1_ne : h.choose ≠ 0 := by
      intro h0
      have hzero : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b = 0 := by
        calc algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b
            = algebraMap (𝓞 F) F h.choose / algebraMap (𝓞 F) F h.choose_spec.choose := hspec_eq.symm
          _ = 0 := by
              have hmap0 : algebraMap (𝓞 F) F h.choose = 0 := (congrArg _ h0).trans (map_zero _)
              exact div_eq_zero_iff.mpr (Or.inl hmap0)
      exact hne hzero
    exact hfrac_well hpair2_ne hb hpair1_ne ha hspec_eq
  have hval_mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b := by
    intro a b ha hb
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) b
    have hb₁' : (b₁ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero hb₁
    have hb₂' : (b₂ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero hb₂
    have ha₁' : a₁ ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have ha₂' : a₂ ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have h1 := hval_div ha₁' hb₁'
    have h2 := hval_div ha₂' hb₂'
    have h12 := hval_div (mul_ne_zero ha₁' ha₂') (mul_ne_zero hb₁' hb₂')
    rw [h1, h2, div_mul_div_comm, ← map_mul, ← map_mul, h12,
      hc_mul ha₁' ha₂', hc_mul hb₁' hb₂']
    ring
  have hval_pow : ∀ {a : F}, a ≠ 0 → ∀ k : ℕ, val (a ^ k) = (k : ℤ) * val a := by
    intro a ha k
    induction k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      have := hval_div (a := (1 : 𝓞 F)) (b := (1 : 𝓞 F)) one_ne_zero one_ne_zero
      simpa using this
    | succ k ih =>
      rw [pow_succ, hval_mul (pow_ne_zero k ha) ha, ih, Nat.cast_succ]; ring
  have hval_nat : ∀ {n : ℕ}, n ≠ 0 → val (n : F) = (n.factorization r : ℤ) := by
    intro n hn
    have hn_ne : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have := hval_div (a := (n : 𝓞 F)) (b := (1 : 𝓞 F)) hn_ne one_ne_zero
    simp only [map_natCast, map_one, div_one] at this
    rw [this]
    dsimp [c]
    rw [idealCount_nat_eq_factorization hr hrq hn v, Ideal.span_singleton_one]
    have htop0 : idealCount v (⊤ : Ideal (𝓞 F)) = 0 :=
      idealCount_eq_zero_of_not_le v (by
        intro h0
        have : (1 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := by rw [bot_eq_zero, ← h0]; exact Submodule.mem_top
        exact one_ne_zero (Ideal.mem_bot.mp this)) fun h ↦
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h Submodule.mem_top) isUnit_one)
    rw [htop0, Nat.cast_zero, sub_zero]
  exact ⟨val, hval_mul, hval_pow, hval_nat⟩

/-! ### Conductor integer for `𝓞 L[β] ⊆ 𝓞 M` -/

private lemma exists_conductor_nat
    (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M]
    (pb : PowerBasis L M) (β : 𝓞 M) (hβ : algebraMap (𝓞 M) M β = pb.gen) :
    ∃ d : ℕ, 0 < d ∧ ∀ z : 𝓞 M, (d : 𝓞 M) * z ∈ Algebra.adjoin (𝓞 L) {β} := by
  have hsingle : ∀ z : 𝓞 M, ∃ dz : ℕ, 0 < dz ∧ (dz : 𝓞 M) * z ∈ Algebra.adjoin (𝓞 L) {β} := by
    intro z
    let c : Fin pb.dim → L := fun i ↦ pb.basis.repr (algebraMap (𝓞 M) M z) i
    have hrepr : algebraMap (𝓞 M) M z = ∑ i : Fin pb.dim, algebraMap L M (c i) * pb.gen ^ i.1 := by
      have h := (pb.basis.sum_repr (algebraMap (𝓞 M) M z)).symm
      simpa [c, Algebra.smul_def, pb.basis_eq_pow] using h
    have hden : ∀ i : Fin pb.dim, ∃ a : 𝓞 L, ∃ n : ℕ, 0 < n ∧
        c i = algebraMap (𝓞 L) L a / (n : L) := by
      intro i
      obtain ⟨a, b, hb, hEq⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (c i)
      have hb_ne : (b : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero hb
      let p : ℤ[X] := minpoly ℤ (b : 𝓞 L)
      have hp_int : IsIntegral ℤ (b : 𝓞 L) := Algebra.IsIntegral.isIntegral _
      have hp_monic : p.Monic := minpoly.monic hp_int
      have hp_eval : Polynomial.aeval (b : 𝓞 L) p = 0 := minpoly.aeval ℤ (b : 𝓞 L)
      have hc0_ne : p.coeff 0 ≠ 0 := by
        intro h0
        have hX : X ∣ p := X_dvd_iff.mpr h0
        rcases hX with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := fun h ↦ minpoly.ne_zero hp_int (by change p = 0; rw [hr, h, mul_zero])
        have hr_monic : r.Monic := by
          have : (X * r).Monic := hr ▸ hp_monic
          exact Monic.of_mul_monic_left monic_X this
        have hev : (b : 𝓞 L) * Polynomial.aeval (b : 𝓞 L) r = 0 := by
          simpa [hr, map_mul, aeval_X] using hp_eval
        have hrv : Polynomial.aeval (b : 𝓞 L) r = 0 :=
          (mul_eq_zero.mp hev).resolve_left hb_ne
        have hdeg_le : p.degree ≤ r.degree := minpoly.min ℤ (b : 𝓞 L) hr_monic hrv
        have hndeg_le : p.natDegree ≤ r.natDegree := Polynomial.natDegree_le_natDegree hdeg_le
        have hdeg_eq : p.natDegree = r.natDegree + 1 := by
          rw [hr, natDegree_X_mul hr_ne]
        omega
      let qpoly : ℤ[X] := p.divX
      have hdecomp : p = X * qpoly + C (p.coeff 0) := (Polynomial.X_mul_divX_add p).symm
      have hmul_eq : (b : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly) = (p.coeff 0 : 𝓞 L) := by
        have := hp_eval
        rw [hdecomp, map_add, map_mul, aeval_X, aeval_C] at this
        have h1 : (b : 𝓞 L) * Polynomial.aeval (b : 𝓞 L) qpoly + (p.coeff 0 : 𝓞 L) = 0 := by
          simpa using this
        calc (b : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly)
            = -((b : 𝓞 L) * Polynomial.aeval (b : 𝓞 L) qpoly) := by ring
          _ = (p.coeff 0 : 𝓞 L) := by linear_combination -h1
      let s : ℤ := if 0 < p.coeff 0 then 1 else -1
      let n : ℕ := (p.coeff 0).natAbs
      have hn_pos : 0 < n := Int.natAbs_pos.mpr hc0_ne
      have hs_mul : (s : 𝓞 L) * (p.coeff 0 : 𝓞 L) = (n : 𝓞 L) := by
        have hZ : s * p.coeff 0 = (n : ℤ) := by
          dsimp [s, n]
          split_ifs with hp
          · simp [Int.natAbs_of_nonneg hp.le]
          · simp [Int.ofNat_natAbs_of_nonpos (le_of_not_gt hp)]
        exact_mod_cast hZ
      refine ⟨a * ((s : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly)), n, hn_pos, ?_⟩
      have hbL_ne : algebraMap (𝓞 L) L b ≠ 0 :=
        fun h0 ↦ hb_ne (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rwa [map_zero]))
      have hnL_ne : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hb_mul : algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L ((s : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly)) =
          (n : L) := by
        rw [← map_mul]
        have : (b : 𝓞 L) * ((s : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly)) = (n : 𝓞 L) := by
          calc (b : 𝓞 L) * ((s : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly))
              = (s : 𝓞 L) * ((b : 𝓞 L) * (-Polynomial.aeval (b : 𝓞 L) qpoly)) := by ring
            _ = (s : 𝓞 L) * (p.coeff 0 : 𝓞 L) := by rw [hmul_eq]
            _ = (n : 𝓞 L) := hs_mul
        rw [this, map_natCast]
      rw [← hEq, map_mul]
      field_simp [hbL_ne, hnL_ne]
      rw [mul_assoc, hb_mul]
    choose a n hn_pos hc_eq using hden
    let dz : ℕ := ∏ i : Fin pb.dim, n i
    have hdz_pos : 0 < dz := Finset.prod_pos fun i _ ↦ hn_pos i
    refine ⟨dz, hdz_pos, ?_⟩
    let w : 𝓞 M := ∑ i : Fin pb.dim,
      algebraMap (𝓞 L) (𝓞 M) (((dz / n i : ℕ) : 𝓞 L) * a i) * β ^ i.1
    have hw_mem : w ∈ Algebra.adjoin (𝓞 L) {β} := by
      refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ ?_
      · exact Subalgebra.algebraMap_mem _ _
      · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
    have hEq_M : algebraMap (𝓞 M) M ((dz : 𝓞 M) * z) = algebraMap (𝓞 M) M w := by
      rw [map_mul, map_natCast, hrepr, Finset.mul_sum]
      simp only [w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, hβ]
      have hcomm : algebraMap (𝓞 M) M (algebraMap (𝓞 L) (𝓞 M) (((dz / n i : ℕ) : 𝓞 L) * a i)) =
          algebraMap L M (algebraMap (𝓞 L) L (((dz / n i : ℕ) : 𝓞 L) * a i)) := by
        rw [← IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M,
          IsScalarTower.algebraMap_apply (𝓞 L) L M]
      rw [hcomm, ← mul_assoc, hc_eq i]
      congr 1
      have hdvd : n i ∣ dz := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
      have hni_ne : (n i : L) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos i).ne'
      have hmul_nat : (dz / n i : ℕ) * n i = dz := Nat.div_mul_cancel hdvd
      have hmul_L : ((dz / n i : ℕ) : L) * (n i : L) = (dz : L) := by exact_mod_cast hmul_nat
      calc (dz : M) * algebraMap L M (algebraMap (𝓞 L) L (a i) / (n i : L))
          = algebraMap L M ((dz : L) * (algebraMap (𝓞 L) L (a i) / (n i : L))) := by
              rw [map_mul, map_natCast]
        _ = algebraMap L M (algebraMap (𝓞 L) L (((dz / n i : ℕ) : 𝓞 L) * a i)) := by
              congr 1
              rw [map_mul, map_natCast]
              field_simp [hni_ne]
              rw [← hmul_L]; ring
    have hEq : (dz : 𝓞 M) * z = w := FaithfulSMul.algebraMap_injective (𝓞 M) M hEq_M
    rwa [hEq]
  have hfg : (⊤ : Submodule ℤ (𝓞 M)).FG := Module.Finite.fg_top
  obtain ⟨s, hs⟩ := hfg
  choose dz hdz_pos hdz_mem using hsingle
  let d : ℕ := ∏ z ∈ s, dz z
  have hd_pos : 0 < d := Finset.prod_pos fun z _ ↦ hdz_pos z
  refine ⟨d, hd_pos, fun w ↦ ?_⟩
  have hw_span : w ∈ Submodule.span ℤ (s : Set (𝓞 M)) := by rw [hs]; trivial
  refine Submodule.span_induction (p := fun w _ ↦ (d : 𝓞 M) * w ∈ Algebra.adjoin (𝓞 L) {β})
    ?_ ?_ ?_ ?_ hw_span
  · intro z hz
    have hdvd : dz z ∣ d := Finset.dvd_prod_of_mem dz hz
    have heq : (d : 𝓞 M) * z = algebraMap (𝓞 L) (𝓞 M) ((d / dz z : ℕ) : 𝓞 L) * ((dz z : 𝓞 M) * z) := by
      rw [map_natCast, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [heq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hdz_mem z)
  · simp
  · intro u v _ _ hu hv
    rw [mul_add]; exact Subalgebra.add_mem _ hu hv
  · intro c u _ hu
    rw [mul_smul_comm]
    rw [show c • ((d : 𝓞 M) * u) = (c : 𝓞 M) * ((d : 𝓞 M) * u) from by simp [zsmul_eq_mul]]
    exact Subalgebra.mul_mem _ (by rw [← map_intCast (algebraMap (𝓞 L) (𝓞 M))]; exact Subalgebra.algebraMap_mem _ _) hu

/-! ### Complete splitting of degree-1 primes away from `q * x * y * d` -/

private lemma degree_one_splits_completely
    (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M]
    {q x y d : ℕ} (hq : q.Prime) (hx_pos : 0 < x) (hy_pos : 0 < y) (hd_pos : 0 < d)
    (ζL : 𝓞 L) (hζ_cyc : Polynomial.aeval ζL (cyclotomic q ℤ) = 0)
    (αL : 𝓞 L) (hαL : αL ^ q = (x : 𝓞 L))
    (β : 𝓞 M) (hβ : β ^ q = (y : 𝓞 M))
    (hmin_L : minpoly (𝓞 L) β = X ^ q - C (y : 𝓞 L))
    (hcond : ∀ z : 𝓞 M, (d : 𝓞 M) * z ∈ Algebra.adjoin (𝓞 L) {β})
    (hord : ∀ p : ℕ, p.Prime → ¬ p ∣ x → orderOf (x : ZMod p) = orderOf (y : ZMod p))
    (v : HeightOneSpectrum (𝓞 L))
    (hp : (Ideal.absNorm v.asIdeal).Prime)
    (hnotB : Ideal.absNorm v.asIdeal ∉ (q * x * y * d).primeFactors) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 M)), q ≤ S.card ∧
      ∀ w ∈ S, w.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = v.asIdeal ∧
        Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  classical
  set p := Ideal.absNorm v.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have hp_ndvd_prod : ¬ p ∣ q * x * y * d := fun hdvd ↦
    hnotB (Nat.mem_primeFactors.mpr ⟨hp, hdvd,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hq.ne_zero hx_pos.ne') hy_pos.ne') hd_pos.ne'⟩)
  have hpq : ¬ p ∣ q := fun h ↦ hp_ndvd_prod (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
  have hpx : ¬ p ∣ x := fun h ↦ hp_ndvd_prod (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
  have hpy : ¬ p ∣ y := fun h ↦ hp_ndvd_prod (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hpd : ¬ p ∣ d := fun h ↦ hp_ndvd_prod (dvd_trans h (dvd_mul_left _ _))
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let mkv : 𝓞 L →+* 𝓞 L ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal
  let : Field (𝓞 L ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hcard_Q : Nat.card (𝓞 L ⧸ v.asIdeal) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have : Finite (𝓞 L ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard_Q ▸ hp.ne_zero)
  have : Fintype (𝓞 L ⧸ v.asIdeal) := Fintype.ofFinite _
  have hp_zero : (p : 𝓞 L ⧸ v.asIdeal) = 0 := by
    rw [← map_natCast mkv, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.absNorm_mem v.asIdeal
  have : CharP (𝓞 L ⧸ v.asIdeal) p := by
    have hdvd : ringChar (𝓞 L ⧸ v.asIdeal) ∣ p :=
      ringChar.dvd (by simpa using hp_zero)
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso
      have : (1 : 𝓞 L ⧸ v.asIdeal) = 0 := by
        simpa [h1] using ringChar.spec (𝓞 L ⧸ v.asIdeal) (ringChar (𝓞 L ⧸ v.asIdeal))
      exact one_ne_zero this
    · rw [← hp_eq]; exact ringChar.charP _
  let φ : ZMod p →+* 𝓞 L ⧸ v.asIdeal := ZMod.castHom dvd_rfl (𝓞 L ⧸ v.asIdeal)
  have hφ_bij : Function.Bijective φ := by
    have hinj : Function.Injective φ := φ.injective
    have hcard_eq : Fintype.card (ZMod p) = Fintype.card (𝓞 L ⧸ v.asIdeal) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_Q]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  let e : (𝓞 L ⧸ v.asIdeal) ≃+* ZMod p := (RingEquiv.ofBijective φ hφ_bij).symm
  let π : 𝓞 L →+* ZMod p := e.toRingHom.comp mkv
  have hπ_surj : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have hζ_bar_root : (cyclotomic q (ZMod p)).IsRoot (π ζL) := by
    rw [Polynomial.IsRoot.def, ← map_cyclotomic_int q (ZMod p), eval_map]
    have h0 := congrArg π hζ_cyc
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    have hcomp : π.comp (algebraMap ℤ (𝓞 L)) = Int.castRingHom (ZMod p) := by
      ext n; simp
    rwa [hcomp] at h0
  have : NeZero (q : ZMod p) := ⟨fun h0 ↦ hpq ((ZMod.natCast_eq_zero_iff q p).mp h0)⟩
  have hζ_bar : IsPrimitiveRoot (π ζL) q :=
    (Polynomial.isRoot_cyclotomic_iff (n := q) (R := ZMod p)).mp hζ_bar_root
  have hq_dvd_pm1 : q ∣ p - 1 := by
    have hne : π ζL ≠ 0 := by
      intro h0; have := hζ_bar.pow_eq_one; rw [h0, zero_pow hq.ne_zero] at this; exact zero_ne_one this
    let uζ : (ZMod p)ˣ := Units.mk0 (π ζL) hne
    have hord_u : orderOf uζ = q :=
      (by rw [← orderOf_units] : orderOf uζ = orderOf (uζ : ZMod p)).trans hζ_bar.eq_orderOf.symm
    have hdvd : orderOf uζ ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rwa [hord_u, ZMod.card_units] at hdvd
  have hx_pow_one : (x : ZMod p) ^ ((p - 1) / q) = 1 := by
    have hα_bar : π αL ^ q = (x : ZMod p) := by
      simpa [map_pow, map_natCast] using congrArg π hαL
    have hα_ne : π αL ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne_zero] at hα_bar
      exact hpx ((ZMod.natCast_eq_zero_iff x p).mp hα_bar.symm)
    rw [← hα_bar, ← pow_mul, Nat.mul_div_cancel' hq_dvd_pm1]
    exact ZMod.pow_card_sub_one_eq_one hα_ne
  have hord_x_dvd : orderOf (x : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hx_pow_one
  have hord_y_dvd : orderOf (y : ZMod p) ∣ (p - 1) / q := by rwa [← hord p hp hpx]
  have hy_pow_one : (y : ZMod p) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_y_dvd
  have hy_ne : (y : ZMod p) ≠ 0 := fun h0 ↦ hpy ((ZMod.natCast_eq_zero_iff y p).mp h0)
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ^ q = (y : ZMod p) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let uy : (ZMod p)ˣ := Units.mk0 (y : ZMod p) hy_ne
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg uy)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
    have hpow_g : g ^ (k * (((p - 1) / q : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast]
      ext; exact hy_pow_one
    have hdvd_k : ((p - 1 : ℕ) : ℤ) ∣ k * (((p - 1) / q : ℕ) : ℤ) := by
      have : (orderOf g : ℤ) ∣ k * (((p - 1) / q : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hpow_g
      rwa [hord_g] at this
    have hm_pos : 0 < (p - 1) / q :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hq_dvd_pm1) hq.pos
    have hq_dvd_k : (q : ℤ) ∣ k := by
      rcases hdvd_k with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : (q : ℤ) * (((p - 1) / q : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hq_dvd_pm1
      apply mul_right_cancel₀ (show (((p - 1) / q : ℕ) : ℤ) ≠ 0 by exact_mod_cast hm_pos.ne')
      linear_combination ht - t * hmul
    rcases hq_dvd_k with ⟨t, rfl⟩
    refine ⟨((g ^ t : (ZMod p)ˣ) : ZMod p), ?_⟩
    have : (g ^ t) ^ q = uy := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm t (q : ℤ), hk]
    simpa [uy] using congrArg Units.val this
  have hfac_Z : (X ^ q - C (y : ZMod p) : (ZMod p)[X]) = ∏ i : Fin q, (X - C (π ζL ^ i.1 * r)) :=
    X_pow_sub_C_eq_prod_linear hq.pos hζ_bar hr hy_ne
  choose c hc using fun i : Fin q ↦ hπ_surj (π ζL ^ i.1 * r)
  let Q : Fin q → (𝓞 L)[X] := fun i ↦ X - C (c i)
  have hQ_map_eq : ∀ i : Fin q, (Q i).map mkv = X - C (mkv (c i)) := fun i ↦ by
    simp [Q, Polynomial.map_sub, map_X, map_C]
  have hmin_map : ((minpoly (𝓞 L) β).map mkv) = ∏ i : Fin q, (Q i).map mkv := by
    apply Polynomial.map_injective e.toRingHom e.injective
    rw [Polynomial.map_map, hmin_L, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      map_natCast, hfac_Z, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hQ_map_eq i, Polynomial.map_sub, map_X, map_C]
    change X - C (π ζL ^ i.1 * r) = X - C (π (c i))
    rw [hc i]
  have hQ_mem : ∀ i : Fin q, (Q i).map mkv ∈
      UniqueFactorizationMonoid.normalizedFactors ((minpoly (𝓞 L) β).map mkv) := by
    intro i
    have hirr : Irreducible ((Q i).map mkv) := by
      rw [hQ_map_eq i]; exact Polynomial.irreducible_X_sub_C _
    have hmon : ((Q i).map mkv).Monic := by
      rw [hQ_map_eq i]; exact Polynomial.monic_X_sub_C _
    have hdvd : (Q i).map mkv ∣ (minpoly (𝓞 L) β).map mkv := by
      rw [hmin_map]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hne0 : (minpoly (𝓞 L) β).map mkv ≠ 0 := by
      rw [hmin_map]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hQ_map_eq j]; exact (monic_X_sub_C _).ne_zero
    rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hne0]
    refine ⟨hirr, ?_, hdvd⟩
    exact Polynomial.Monic.normalize_eq_self hmon
  have hQ_inj : Function.Injective fun i : Fin q ↦ (Q i).map mkv := by
    intro i j hij
    have h1 := congrArg (Polynomial.map e.toRingHom) hij
    dsimp only at h1
    rw [hQ_map_eq i, hQ_map_eq j] at h1
    simp only [Polynomial.map_sub, map_X, map_C] at h1
    have h2 : mkv (c i) = mkv (c j) := by
      have := congrArg (fun f ↦ f.coeff 0) h1
      simpa using this
    have h3 : π ζL ^ i.1 * r = π ζL ^ j.1 * r := by
      rw [← hc i, ← hc j]; exact congrArg e h2
    have hr_ne : r ≠ 0 := fun h0 ↦ hy_ne (by rw [← hr, h0, zero_pow hq.ne_zero])
    exact Fin.ext (hζ_bar.pow_inj i.2 j.2 (mul_right_cancel₀ hr_ne h3))
  have hβ_int : IsIntegral (𝓞 L) β := Algebra.IsIntegral.isIntegral β
  have hd_mem_cond : (d : 𝓞 L) ∈ (conductor (𝓞 L) β).comap (algebraMap (𝓞 L) (𝓞 M)) := by
    rw [Ideal.mem_comap, mem_conductor_iff, map_natCast]
    exact hcond
  have hd_not_mem_v : (d : 𝓞 L) ∉ v.asIdeal := by
    intro hmem
    have h0 : (d : 𝓞 L ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast mkv, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
    exact hpd ((CharP.cast_eq_zero_iff (𝓞 L ⧸ v.asIdeal) p d).mp h0)
  have hx_cond : (conductor (𝓞 L) β).comap (algebraMap (𝓞 L) (𝓞 M)) ⊔ v.asIdeal = ⊤ := by
    have hlt : v.asIdeal < (conductor (𝓞 L) β).comap (algebraMap (𝓞 L) (𝓞 M)) ⊔ v.asIdeal :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hd_not_mem_v (by rw [heq]; exact Ideal.mem_sup_left hd_mem_cond)
    by_contra hnt
    exact hlt.ne ((inferInstance : v.asIdeal.IsMaximal).eq_of_le hnt hlt.le)
  let eqv := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
    (inferInstance : v.asIdeal.IsMaximal) v.ne_bot hx_cond hβ_int
  let W_of : Fin q → Ideal (𝓞 M) := fun i ↦ (eqv.symm ⟨(Q i).map mkv, hQ_mem i⟩).val
  have hW_mem_nf : ∀ i : Fin q, W_of i ∈
      UniqueFactorizationMonoid.normalizedFactors (v.asIdeal.map (algebraMap (𝓞 L) (𝓞 M))) :=
    fun i ↦ (eqv.symm ⟨(Q i).map mkv, hQ_mem i⟩).prop
  have hmap_ne : v.asIdeal.map (algebraMap (𝓞 L) (𝓞 M)) ≠ 0 := by
    rw [← bot_eq_zero, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M))]
    exact v.ne_bot
  have hW_prime : ∀ i : Fin q, (W_of i).IsPrime := fun i ↦
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor _ (hW_mem_nf i))
  have hW_ne_bot : ∀ i : Fin q, W_of i ≠ ⊥ := fun i ↦
    (UniqueFactorizationMonoid.prime_of_normalized_factor _ (hW_mem_nf i)).ne_zero
  have hW_span : ∀ i : Fin q,
      W_of i = Ideal.span (v.asIdeal.map (algebraMap (𝓞 L) (𝓞 M)) ∪ {β - algebraMap (𝓞 L) (𝓞 M) (c i)}) :=
    fun i ↦ by
      have := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
        (I := v.asIdeal) (x := β) (inferInstance : v.asIdeal.IsMaximal) (Q := Q i) (hQ_mem i)
        v.ne_bot hx_cond hβ_int
      simpa [W_of, Q, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using this
  let w_of : Fin q → HeightOneSpectrum (𝓞 M) := fun i ↦ ⟨W_of i, hW_prime i, hW_ne_bot i⟩
  have hw_inj : Function.Injective w_of := by
    intro i j hij
    have hval : (eqv.symm ⟨(Q i).map mkv, hQ_mem i⟩).val =
        (eqv.symm ⟨(Q j).map mkv, hQ_mem j⟩).val := congrArg HeightOneSpectrum.asIdeal hij
    have hsub := eqv.symm.injective (Subtype.ext hval)
    exact hQ_inj (congrArg Subtype.val hsub)
  refine ⟨Finset.univ.image w_of, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    have hle_comap : v.asIdeal ≤ (W_of i).comap (algebraMap (𝓞 L) (𝓞 M)) := by
      intro a ha
      rw [Ideal.mem_comap, hW_span i]
      exact Ideal.subset_span (Or.inl (Ideal.mem_map_of_mem _ ha))
    have hcomap_ne_top : (W_of i).comap (algebraMap (𝓞 L) (𝓞 M)) ≠ ⊤ := by
      intro ht
      have h1 : (1 : 𝓞 M) ∈ W_of i := by
        have : (1 : 𝓞 L) ∈ (W_of i).comap (algebraMap (𝓞 L) (𝓞 M)) := by rw [ht]; trivial
        simpa [Ideal.mem_comap] using this
      exact (hW_prime i).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hcomap : (W_of i).comap (algebraMap (𝓞 L) (𝓞 M)) = v.asIdeal :=
      ((inferInstance : v.asIdeal.IsMaximal).eq_of_le hcomap_ne_top hle_comap).symm
    refine ⟨hcomap, ?_⟩
    -- Prove `absNorm (W_of i) = p` by showing `𝓞 L ⧸ v.asIdeal →+* 𝓞 M ⧸ W_of i` is bijective.
    let f : 𝓞 L ⧸ v.asIdeal →+* 𝓞 M ⧸ W_of i :=
      Ideal.quotientMap (W_of i) (algebraMap (𝓞 L) (𝓞 M)) hle_comap
    have : (W_of i).IsPrime := hW_prime i
    have : Nontrivial (𝓞 M ⧸ W_of i) := Ideal.Quotient.nontrivial_iff.mpr (hW_prime i).ne_top
    have hf_inj : Function.Injective f := f.injective
    have hf_surj : Function.Surjective f := by
      intro z_q
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z_q
      have hβ_mod : Ideal.Quotient.mk (W_of i) β =
          Ideal.Quotient.mk (W_of i) (algebraMap (𝓞 L) (𝓞 M) (c i)) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hW_span i]
        exact Ideal.subset_span (Or.inr rfl)
      have hdz_img : ∃ a : 𝓞 L, Ideal.Quotient.mk (W_of i) ((d : 𝓞 M) * z) =
          Ideal.Quotient.mk (W_of i) (algebraMap (𝓞 L) (𝓞 M) a) := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (hcond z)
        · rintro _ rfl; exact ⟨c i, hβ_mod⟩
        · intro a; exact ⟨a, rfl⟩
        · rintro u v _ _ ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a + b, by rw [map_add, ha, hb, ← map_add, ← map_add]⟩
        · rintro u v _ _ ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a * b, by rw [map_mul, ha, hb, ← map_mul, ← map_mul]⟩
      obtain ⟨a, ha⟩ := hdz_img
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
        have := Nat.gcd_eq_gcd_ab d p
        rw [hcop.gcd_eq_one] at this; simpa using this
      have hp_in_W : (p : 𝓞 M) ∈ W_of i := by
        have hp_in_v : (p : 𝓞 L) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
        have : algebraMap (𝓞 L) (𝓞 M) (p : 𝓞 L) ∈ W_of i := hle_comap hp_in_v
        simpa [map_natCast] using this
      have h1_mod : Ideal.Quotient.mk (W_of i) ((Nat.gcdA d p : 𝓞 M) * (d : 𝓞 M)) = 1 := by
        have : (1 : 𝓞 M) - (Nat.gcdA d p : 𝓞 M) * (d : 𝓞 M) = (Nat.gcdB d p : 𝓞 M) * (p : 𝓞 M) := by
          have hZ : (1 : ℤ) - Nat.gcdA d p * (d : ℤ) = Nat.gcdB d p * (p : ℤ) := by linarith
          exact_mod_cast hZ
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (W_of i)), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        have : (Nat.gcdA d p : 𝓞 M) * (d : 𝓞 M) - 1 = -((Nat.gcdB d p : 𝓞 M) * (p : 𝓞 M)) := by
          have hZ : Nat.gcdA d p * (d : ℤ) - 1 = -(Nat.gcdB d p * (p : ℤ)) := by linarith
          exact_mod_cast hZ
        rw [this]
        exact (W_of i).neg_mem ((W_of i).mul_mem_left _ hp_in_W)
      refine ⟨mkv (Nat.gcdA d p * a), ?_⟩
      change Ideal.Quotient.mk (W_of i) (algebraMap (𝓞 L) (𝓞 M) (Nat.gcdA d p * a)) =
        Ideal.Quotient.mk (W_of i) z
      rw [map_mul, map_mul, ← ha, ← map_mul, ← mul_assoc, map_mul, map_intCast, h1_mod, one_mul]
    have hcard_eq : Nat.card (𝓞 M ⧸ W_of i) = Nat.card (𝓞 L ⧸ v.asIdeal) :=
      Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hcard_eq, hcard_Q]

/-! ### Main theorem for multiplicatively independent pairs -/

/-- No pair `x, y ≥ 2` with the same prime divisors, equal multiplicative orders modulo every
prime not dividing `x`, and multiplicatively independent prime factorizations can exist. -/
theorem false_of_indep_orders {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hord : ∀ p : ℕ, p.Prime → ¬ p ∣ x → orderOf (x : ZMod p) = orderOf (y : ZMod p))
    (hindep : ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ∣ x ∧ r₂ ∣ x ∧
      (x.factorization r₁ * y.factorization r₂ : ℤ) ≠
        (x.factorization r₂ * y.factorization r₁ : ℤ)) :
    False := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁x, hr₂x, hdet_ne⟩ := hindep
  set e₁ := x.factorization r₁
  set e₂ := x.factorization r₂
  set f₁ := y.factorization r₁
  set f₂ := y.factorization r₂
  set D : ℤ := (e₁ : ℤ) * (f₂ : ℤ) - (e₂ : ℤ) * (f₁ : ℤ)
  have hD_ne : D ≠ 0 := by intro h0; exact hdet_ne (by linarith)
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max 3 (max (x + 1) (max (y + 1) (D.natAbs + 1))))
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq_ge
  have hqx : x < q := lt_of_lt_of_le (Nat.lt_succ_self x)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge)
  have hqy : y < q := lt_of_lt_of_le (Nat.lt_succ_self y)
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_ge)
  have hqD : D.natAbs < q := by
    have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_ge
    omega
  have hr₁_ne_q : ¬ r₁ ∣ q := fun hdvd ↦ by
    have hq_eq : q = r₁ := ((hq.eq_one_or_self_of_dvd r₁ hdvd).resolve_left hr₁.ne_one).symm
    have := Nat.le_of_dvd (by omega) hr₁x
    omega
  have hr₂_ne_q : ¬ r₂ ∣ q := fun hdvd ↦ by
    have hq_eq : q = r₂ := ((hq.eq_one_or_self_of_dvd r₂ hdvd).resolve_left hr₂.ne_one).symm
    have := Nat.le_of_dvd (by omega) hr₂x
    omega
  -- Build `F = CyclotomicField q ℚ`.
  let F := CyclotomicField q ℚ
  have : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  let ζ : F := IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)
  have hq_not_dvd_D : ¬ (q : ℤ) ∣ D := by
    intro hdvd
    have := Int.natCast_dvd.mp hdvd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) this
    omega
  have he₁_pos : 1 ≤ e₁ := hr₁.factorization_pos_of_dvd (by omega) hr₁x
  have he₁_lt : e₁ < q := by
    have h1 : 2 ^ e₁ ≤ x := by
      calc 2 ^ e₁ ≤ r₁ ^ e₁ := Nat.pow_le_pow_left hr₁.two_le e₁
        _ ≤ x := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x r₁)
    have h2 : e₁ < 2 ^ e₁ := Nat.lt_two_pow_self
    omega
  -- `x` has no `q`-th root in `F`.
  obtain ⟨val₁, hval₁_mul, hval₁_pow, hval₁_nat⟩ := exists_val_eq_factorization (F := F) hr₁ hr₁_ne_q
  obtain ⟨val₂, hval₂_mul, hval₂_pow, hval₂_nat⟩ := exists_val_eq_factorization (F := F) hr₂ hr₂_ne_q
  have hx_no_root : ∀ α : F, α ^ q ≠ (x : F) := by
    intro α hα
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero] at hα
      have : x = 0 := by exact_mod_cast hα.symm
      omega
    have hv := congrArg val₁ hα
    rw [hval₁_pow hα_ne q, hval₁_nat (by omega)] at hv
    have hdvd : q ∣ e₁ := Int.natCast_dvd_natCast.mp ⟨val₁ α, hv.symm⟩
    have := Nat.le_of_dvd he₁_pos hdvd
    omega
  have hirr_x : Irreducible (X ^ q - C (x : F) : F[X]) :=
    kummer_irreducible hq hζ (Nat.cast_ne_zero.mpr (by omega)) hx_no_root
  have : Fact (Irreducible (X ^ q - C (x : F) : F[X])) := ⟨hirr_x⟩
  let L := AdjoinRoot (X ^ q - C (x : F))
  let pbL : PowerBasis F L := AdjoinRoot.powerBasis hirr_x.ne_zero
  have : Module.Finite F L := pbL.finite
  have : Module.Finite ℚ L := Module.Finite.trans F L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : NumberField L := {}
  let α : L := AdjoinRoot.root (X ^ q - C (x : F))
  have hα_pow : α ^ q = (x : L) := by
    have := AdjoinRoot.eval₂_root (X ^ q - C (x : F))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    simpa [α, map_natCast] using this
  have hζL : IsPrimitiveRoot (algebraMap F L ζ) q :=
    hζ.map_of_injective (algebraMap F L).injective
  -- `y` has no `q`-th root in `L`.
  have hy_no_root : ∀ β : L, β ^ q ≠ (y : L) := by
    intro β hβ
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero] at hβ
      have : y = 0 := by exact_mod_cast hβ.symm
      omega
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero] at hα_pow
      have : x = 0 := by exact_mod_cast hα_pow.symm
      omega
    let σ : L →ₐ[F] L := AdjoinRoot.liftAlgHom (X ^ q - C (x : F)) (Algebra.ofId F L)
      (algebraMap F L ζ * α) (by
        change eval₂ (algebraMap F L) (algebraMap F L ζ * α) (X ^ q - C (x : F)) = 0
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow, hζ.pow_eq_one,
          map_one, one_mul, hα_pow]
        simp [map_natCast])
    have hσ_α : σ α = algebraMap F L ζ * α := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hσ_β_pow : (σ β / β) ^ q = 1 := by
      have hσy : σ (y : L) = (y : L) := map_natCast σ y
      rw [div_pow, ← map_pow, hβ, hσy, div_self (Nat.cast_ne_zero.mpr (by omega))]
    have hroot_q : (X ^ q - C (1 : L) : L[X]).IsRoot (σ β / β) := by
      simp [IsRoot.def, hσ_β_pow]
    rw [X_pow_sub_C_eq_prod_linear hq.pos hζL (one_pow q) one_ne_zero, IsRoot.def,
      eval_prod, Finset.prod_eq_zero_iff] at hroot_q
    obtain ⟨a, _, ha_eq⟩ := hroot_q
    have hσ_β : σ β = algebraMap F L ζ ^ a.1 * β := by
      have h1 : σ β / β = algebraMap F L ζ ^ a.1 := by
        have := sub_eq_zero.mp (by simpa [eval_sub, eval_X, eval_C] using ha_eq)
        simpa using this
      exact (div_eq_iff hβ_ne).mp h1
    let γ : L := β / α ^ a.1
    have hσ_γ : σ γ = γ := by
      simp only [γ, map_div₀, hσ_β, map_pow, hσ_α, mul_pow]
      have hne : algebraMap F L ζ ^ a.1 ≠ 0 := by
        intro h0
        have := congrArg (· ^ q) h0
        rw [zero_pow hq.ne_zero, ← pow_mul, mul_comm, pow_mul, hζL.pow_eq_one, one_pow] at this
        exact one_ne_zero this
      field_simp [hne, pow_ne_zero _ hα_ne]
    -- Show `γ ∈ range (algebraMap F L)` from `σ γ = γ` via power basis of `L / F`.
    have hγ_mem : ∃ c : F, algebraMap F L c = γ := by
      let dim : ℕ := pbL.dim
      have hdim : dim = q := by
        have h1 : dim = (X ^ q - C (x : F) : F[X]).natDegree := by
          simp [dim, pbL, AdjoinRoot.powerBasis_dim]
        rw [h1, natDegree_X_pow_sub_C (x : F)]
      let cf : Fin pbL.dim → F := fun i ↦ pbL.basis.repr γ i
      have hrepr : γ = ∑ i : Fin pbL.dim, algebraMap F L (cf i) * α ^ i.1 := by
        have h := (pbL.basis.sum_repr γ).symm
        simpa [cf, pbL, Algebra.smul_def, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen] using h
      have hσ_repr : σ γ = ∑ i : Fin pbL.dim, algebraMap F L (cf i * ζ ^ i.1) * α ^ i.1 := by
        conv_lhs => rw [hrepr]
        simp only [map_sum, map_mul, map_pow, AlgHom.commutes, hσ_α, mul_pow]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcoeff_eq : ∀ i : Fin pbL.dim, cf i * ζ ^ i.1 = cf i := by
        intro i
        have hsum_eq : ∑ j : Fin pbL.dim, (cf j * ζ ^ j.1 - cf j) • pbL.basis j = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
          simpa [pbL, Algebra.smul_def, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen] using
            hσ_repr.symm.trans (hσ_γ.trans hrepr)
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp pbL.basis.linearIndependent
          (fun j ↦ cf j * ζ ^ j.1 - cf j) hsum_eq i)
      have hcf_zero : ∀ i : Fin pbL.dim, i.1 ≠ 0 → cf i = 0 := by
        intro i hi
        have hlt : i.1 < q := by have : pbL.dim = q := hdim; omega
        have hne1 : ζ ^ i.1 ≠ 1 := by
          intro h1
          have := hζ.pow_eq_one_iff_dvd i.1 |>.mp h1
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) this
          omega
        have := hcoeff_eq i
        have : cf i * (ζ ^ i.1 - 1) = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne1)
      let i0 : Fin pbL.dim := ⟨0, by have : pbL.dim = q := hdim; have := hq.pos; omega⟩
      refine ⟨cf i0, ?_⟩
      rw [hrepr, Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hi
        rw [hcf_zero i (fun h0 ↦ hi (Fin.ext h0)), map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    obtain ⟨c, hc⟩ := hγ_mem
    have hβ_eq : β = algebraMap F L c * α ^ a.1 := by
      have := (div_eq_iff (pow_ne_zero _ hα_ne)).mp hc.symm
      exact this
    have hyF : (y : F) = c ^ q * (x : F) ^ a.1 := by
      apply (algebraMap F L).injective
      calc algebraMap F L (y : F) = (y : L) := map_natCast _ _
        _ = β ^ q := hβ.symm
        _ = algebraMap F L c ^ q * (α ^ q) ^ a.1 := by
            rw [hβ_eq, mul_pow, ← pow_mul, mul_comm a.1 q, pow_mul]
        _ = algebraMap F L (c ^ q * (x : F) ^ a.1) := by
            rw [hα_pow]; simp [map_mul, map_pow, map_natCast]
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_pow hq.ne_zero, zero_mul] at hyF
      have : y = 0 := by exact_mod_cast hyF
      omega
    have hv₁ := congrArg val₁ hyF
    rw [hval₁_nat (by omega), hval₁_mul (pow_ne_zero _ hc_ne) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))),
      hval₁_pow hc_ne q, hval₁_pow (Nat.cast_ne_zero.mpr (by omega)) a.1, hval₁_nat (by omega)] at hv₁
    have hv₂ := congrArg val₂ hyF
    rw [hval₂_nat (by omega), hval₂_mul (pow_ne_zero _ hc_ne) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))),
      hval₂_pow hc_ne q, hval₂_pow (Nat.cast_ne_zero.mpr (by omega)) a.1, hval₂_nat (by omega)] at hv₂
    refine hq_not_dvd_D ⟨(e₁ : ℤ) * val₂ c - (e₂ : ℤ) * val₁ c, ?_⟩
    dsimp [D, e₁, e₂, f₁, f₂] at hv₁ hv₂ ⊢
    linear_combination (e₁ : ℤ) * hv₂ - (e₂ : ℤ) * hv₁
  have hirr_y : Irreducible (X ^ q - C (y : L) : L[X]) :=
    kummer_irreducible hq hζL (Nat.cast_ne_zero.mpr (by omega)) hy_no_root
  have : Fact (Irreducible (X ^ q - C (y : L) : L[X])) := ⟨hirr_y⟩
  let M := AdjoinRoot (X ^ q - C (y : L))
  let pbM : PowerBasis L M := AdjoinRoot.powerBasis hirr_y.ne_zero
  have : Module.Finite L M := pbM.finite
  have : Module.Finite ℚ M := Module.Finite.trans L M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  have : NumberField M := {}
  let ζ_int : 𝓞 F := ⟨ζ, hζ.isIntegral hq.pos⟩
  let ζL : 𝓞 L := algebraMap (𝓞 F) (𝓞 L) ζ_int
  have hζ_cyc : Polynomial.aeval ζL (cyclotomic q ℤ) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    have h1 : (cyclotomic q F).IsRoot ζ := (Polynomial.isRoot_cyclotomic_iff).mpr hζ
    have h2 : ((cyclotomic q ℤ).map (algebraMap ℤ F)).eval ζ = 0 := by
      simpa [map_cyclotomic_int] using h1
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have h3 := congrArg (algebraMap F L) h2
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h3
    have hring : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) =
        (algebraMap F L).comp (algebraMap ℤ F) := by ext n; simp
    have helem : algebraMap (𝓞 L) L ζL = algebraMap F L ζ := by
      change algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) ζ_int) = algebraMap F L ζ
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 F) F L]
      rfl
    rwa [hring, helem]
  have hα_int : IsIntegral ℤ α := by
    refine ⟨X ^ q - C (x : ℤ), monic_X_pow_sub_C _ hq.ne_zero, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, hα_pow]
  let αL : 𝓞 L := ⟨α, hα_int⟩
  have hαL_pow : αL ^ q = (x : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    change α ^ q = (x : L); exact hα_pow
  let β_M : M := AdjoinRoot.root (X ^ q - C (y : L))
  have hβM_pow : β_M ^ q = (y : M) := by
    have := AdjoinRoot.eval₂_root (X ^ q - C (y : L))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    simpa [β_M, map_natCast] using this
  have hβ_int : IsIntegral ℤ β_M := by
    refine ⟨X ^ q - C (y : ℤ), monic_X_pow_sub_C _ hq.ne_zero, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, hβM_pow]
  let β : 𝓞 M := ⟨β_M, hβ_int⟩
  have hβ_pow : β ^ q = (y : 𝓞 M) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    change β_M ^ q = (y : M); exact hβM_pow
  have hmin_M : minpoly L β_M = X ^ q - C (y : L) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr_y ?_ (monic_X_pow_sub_C _ hq.ne_zero)).symm
    simp [map_sub, map_pow, aeval_X, hβM_pow]
  have hmin_L : minpoly (𝓞 L) β = X ^ q - C (y : 𝓞 L) := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (R := 𝓞 L) (K := L) (L := M)
      (Algebra.IsIntegral.isIntegral β)]
    change minpoly L β_M = (X ^ q - C (y : 𝓞 L)).map (algebraMap (𝓞 L) L)
    rw [hmin_M, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    simp [map_natCast]
  obtain ⟨d, hd_pos, hcond⟩ := exists_conductor_nat L M pbM β rfl
  let B : Finset ℕ := (q * x * y * d).primeFactors
  exact false_of_degree_one_split L M q hq.two_le B
    (degree_one_splits_completely L M hq (by omega) (by omega) hd_pos ζL hζ_cyc αL hαL_pow β hβ_pow hmin_L hcond hord)

end JSP001019
