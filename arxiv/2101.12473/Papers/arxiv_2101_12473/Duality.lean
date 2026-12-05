module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.ExpPoly.RayAsymptotics
public import PaperLib.Analysis.Complex.ExpPoly.ValueDistribution
public import Papers.arxiv_2101_12473.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Duality, Extremal Multiplier Relations, and Strong Duality for Second-Order Linear ODEs

This module formalizes Theorem 3.1 and its structural intermediate equations from Section 3 of
`arXiv:2101.12473` under standard Lean axioms:

* Exact order equality `exactExpOrder f = exactExpOrder A`, exponential-polynomial duality
  `AreDualExpPoly f A`, nonzero constant base multiplier `expMultiplier q f 0 = fun _ ↦ c`, and
  order reduction `IsExpPolyOfOrderLe (q - 1) B` (`nevanlinnaOrder B ≤ q - 1`) when `f` and `A`
  are transcendental exponential polynomials and `B` is entire with `T(r, B) = o(T(r, A))`.
* Extremal frequency-matching and multiplier identities on the shared ray (`ν_max = -w_min`,
  `-A_{-w_min} G_{w_min} = c B`, and `A_0 G_{w_max} + B F_{w_max} + H_{w_max} = 0`), single-term
  frequency propagation `expFreqSet q f = {w} → expFreqSet q A = {-w}`, and product order-drop
  reduction for `A * deriv f`.
* Equivalence of frequency commensurability `HasCommensurableExpFreqs f ↔
  HasCommensurableExpFreqs A` and upgrade to `AreStronglyDualExpPoly f A`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:457-521` (`\label{dual-thm}`(a), `\eqref{substitution}`):
  `exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE`.
* `main.tex:522-574` (`\eqref{ordered-leading-coefficients}`, `\eqref{B}`, `\eqref{maxcoe.eq}`,
  `\eqref{reduce.eq}`, `\eqref{I.eq}`, `\eqref{II.eq}`):
  `exists_extremal_expFreq_equations_of_secondOrderODE`,
  `expFreqSet_coeff_eq_neg_singleton_of_singleton`,
  `expMultiplier_zero_and_singleton_of_order_mul_deriv_lt`.
* `main.tex:576-598` (`\label{dual-thm}`(b)):
  `hasCommensurableExpFreqs_iff_and_stronglyDual_of_secondOrderODE`,
  `dual_and_stronglyDual_of_secondOrderODE`.
-/

public section

namespace Papers.arxiv_2101_12473

open Asymptotics Complex Filter Function MeromorphicOn Metric Polynomial Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Analytic, Characteristic, and Multiplier Helpers -/

private lemma meromorphic_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Meromorphic g :=
  fun z ↦ ((hg.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt

private lemma mul_ne_zero_of_differentiable {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : (fun z ↦ f z * g z) ≠ 0 := by
  intro hprod
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  exact hg0 (funext fun z ↦
    (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) ((hf.continuous.continuousAt.eventually_ne hz₀).mono
        fun w hw ↦ (mul_eq_zero.mp (congr_fun hprod w)).resolve_left hw) (Set.mem_univ z))

private lemma eventually_ne_zero_codiscrete_of_differentiable {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g ≠ 0) : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
  ((hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left fun h ↦ hg0 (funext fun z ↦ h (Set.mem_univ z))

private lemma isLittleO_const_pow {q : ℕ} (hq : 1 ≤ q) (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun r : ℝ ↦ r ^ q :=
  isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop (by omega))))

private lemma not_pow_isLittleO_self (q : ℕ) :
    ¬ ((fun r : ℝ ↦ r ^ q) =o[atTop] fun r : ℝ ↦ r ^ q) := by
  intro ho
  obtain ⟨r, hr_bd, hr1⟩ :=
    ((ho.bound (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (1 : ℝ))).exists
  have hr_pos : 0 < r ^ q := pow_pos (zero_lt_one.trans_le hr1) q
  rw [Real.norm_of_nonneg hr_pos.le] at hr_bd
  linarith

private lemma isBigO_of_sub_mul_pow_isLittleO {Φ : ℝ → ℝ} {C : ℝ} {q : ℕ}
    (h : (fun r ↦ Φ r - C * r ^ q) =o[atTop] fun r : ℝ ↦ r ^ q) :
    Φ =O[atTop] fun r : ℝ ↦ r ^ q :=
  (h.isBigO.add ((isBigO_refl (fun r : ℝ ↦ r ^ q) atTop).const_mul_left C)).congr_left
    fun r ↦ by ring

private lemma characteristic_isBigO_and_pow_isBigO {g : ℂ → ℂ} (hg : IsExpPoly g)
    (hq : 1 ≤ exactExpOrder g) :
    (ValueDistribution.characteristic g ⊤ =O[atTop] fun r : ℝ ↦ r ^ exactExpOrder g) ∧
      ((fun r : ℝ ↦ r ^ exactExpOrder g) =O[atTop] ValueDistribution.characteristic g ⊤) := by
  let q := exactExpOrder g
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hq
  obtain ⟨w, hw⟩ := expFreqSet_nonempty_of_exactExpOrder hg hq
  let C := convexHullCircumference (conjExpFreqSetZero q g) / (2 * Real.pi)
  have hC_pos : 0 < C :=
    div_pos (convexHullCircumference_insert_zero_pos
      ((mem_conjExpFreqSet_iff _ _ _).mpr (Or.inr (by simpa using hw)))
      (star_ne_zero.mpr (Finset.ne_of_mem_erase hw))) Real.two_pi_pos
  have hst := isLittleO_characteristic_sub_convexHullCircumference_mul_pow hq
    (isExpPolyOfOrderLe_exactExpOrder hg) hg_ne
  refine ⟨isBigO_of_sub_mul_pow_isLittleO hst, IsBigO.of_bound (2 / C) ?_⟩
  filter_upwards [hst.bound (half_pos hC_pos), eventually_ge_atTop (1 : ℝ)] with r hb hr1
  have hrq : 0 ≤ r ^ q := pow_nonneg (zero_le_one.trans hr1) q
  rw [show exactExpOrder g = q from rfl, Real.norm_eq_abs, Real.norm_of_nonneg hrq] at hb
  rw [Real.norm_of_nonneg hrq, Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1)]
  calc r ^ q = (2 / C) * ((C / 2) * r ^ q) := by field_simp [hC_pos.ne']
    _ ≤ (2 / C) * ValueDistribution.characteristic g ⊤ r :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb).1]) (by positivity)

private lemma proximity_neg_top (g : ℂ → ℂ) (r : ℝ) :
    ValueDistribution.proximity (-g) ⊤ r = ValueDistribution.proximity g ⊤ r := by
  simp [ValueDistribution.proximity_top]

private lemma expMultiplier_eq_zero_of_notMem {q : ℕ} (hq : 1 ≤ q) {g : ℂ → ℂ} {u : ℂ}
    (hu0 : u ≠ 0) (hu : u ∉ expFreqSet q g) : expMultiplier q g u = 0 := by
  by_contra hne
  exact hu ((mem_expFreqSet_iff hq).mpr ⟨hu0, hne⟩)

private lemma sum_expMultiplier_of_subset {q : ℕ} (hq : 1 ≤ q) {g : ℂ → ℂ} (hg : IsExpPoly g)
    {U : Finset ℂ} (hsub : insert 0 (expFreqSet q g) ⊆ U) (z : ℂ) :
    ∑ u ∈ U, expMultiplier q g u z * Complex.exp (u * z ^ q) = g z := by
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (zero_notMem_expFreqSet q g), zero_mul, Complex.exp_zero, mul_one]
    exact sum_expMultiplier_mul_cexp q hg z
  · intro u _ hnot
    have hu0 : u ≠ 0 := by rintro rfl; exact hnot (Finset.mem_insert_self 0 _)
    have hm0 := expMultiplier_eq_zero_of_notMem hq hu0 (fun h ↦ hnot (Finset.mem_insert_of_mem h))
    simp [hm0]

private lemma expMultiplier_mul_of_orderLe_pred {q : ℕ} (hq : 1 ≤ q) {g h : ℂ → ℂ}
    (hg : IsExpPolyOfOrderLe (q - 1) g) (hh : IsExpPolyOfOrderLe q h) (w : ℂ) :
    expMultiplier q (fun z ↦ g z * h z) w = fun z ↦ g z * expMultiplier q h w z := by
  classical
  let W' : Finset ℂ := (expFreqSet q h).filter (fun u ↦ (fun z ↦ g z * expMultiplier q h u z) ≠ 0)
  have hsum : ∀ z : ℂ, g z * h z = (g z * expMultiplier q h 0 z) +
      ∑ u ∈ W', (g z * expMultiplier q h u z) * Complex.exp (u * z ^ q) := fun z ↦ by
    have hs := sum_expMultiplier_mul_cexp q hh.isExpPoly z
    have hW' : ∑ u ∈ W', (g z * expMultiplier q h u z) * Complex.exp (u * z ^ q) =
        ∑ u ∈ expFreqSet q h, (g z * expMultiplier q h u z) * Complex.exp (u * z ^ q) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ by
        have h0 : (fun x ↦ g x * expMultiplier q h u x) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
        simp [congr_fun h0 z]
    rw [hW', ← hs, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
  obtain ⟨_, _, hm0, hm_mem, hm_not⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq
    (fun h0 ↦ zero_notMem_expFreqSet q h (Finset.mem_of_mem_filter 0 h0))
    (hg.mul (isExpPolyOfOrderLe_expMultiplier hq hh 0))
    (fun u _ ↦ hg.mul (isExpPolyOfOrderLe_expMultiplier hq hh u))
    (fun u hu ↦ (Finset.mem_filter.mp hu).2) hsum
  rcases eq_or_ne w 0 with rfl | hw0
  · exact hm0
  · by_cases hw : w ∈ W'
    · exact hm_mem w hw
    · rw [hm_not w (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hw0 hw)]
      by_cases hwh : w ∈ expFreqSet q h
      · symm
        by_contra hne
        exact hw (Finset.mem_filter.mpr ⟨hwh, hne⟩)
      · rw [expMultiplier_eq_zero_of_notMem hq hw0 hwh]; ext z; simp

private lemma fiberwise_zero_base_product [DecidableEq ℂ] {q : ℕ} (hq : 1 ≤ q) {U V : Finset ℂ}
    {P Q : ℂ → ℂ → ℂ} (hP : ∀ u ∈ U, IsExpPolyOfOrderLe (q - 1) (P u))
    (hQ : ∀ v ∈ V, IsExpPolyOfOrderLe (q - 1) (Q v)) :
    let M : ℂ → ℂ := fun z ↦
      (∑ u ∈ U, P u z * Complex.exp (u * z ^ q)) * (∑ v ∈ V, Q v z * Complex.exp (v * z ^ q))
    let S : Finset ℂ := (U ×ˢ V).image fun p ↦ p.1 + p.2
    let H : ℂ → ℂ → ℂ := fun y z ↦
      ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = y), P p.1 z * Q p.2 z
    IsExpPolyOfOrderLe q M ∧ expMultiplier q M 0 = H 0 ∧
      ∀ y : ℂ, y ∈ expFreqSet q M ↔ y ∈ S.erase 0 ∧ H y ≠ 0 := by
  classical
  intro M S H
  let S' : Finset ℂ := (S.erase 0).filter (fun y ↦ H y ≠ 0)
  have hH_ep : ∀ y : ℂ, IsExpPolyOfOrderLe (q - 1) (H y) := fun y ↦
    IsExpPolyOfOrderLe.sum fun p hp ↦
      (hP p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).mul
        (hQ p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
  have hM_sum : ∀ z : ℂ, M z = H 0 z + ∑ y ∈ S', H y z * Complex.exp (y * z ^ q) := fun z ↦ by
    have hprod : M z = ∑ p ∈ U ×ˢ V,
        (P p.1 z * Q p.2 z) * Complex.exp ((p.1 + p.2) * z ^ q) := by
      dsimp only [M]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [add_mul, Complex.exp_add]; ring
    have hfib := Finset.sum_fiberwise_of_maps_to (s := U ×ˢ V) (t := S)
      (g := fun p : ℂ × ℂ ↦ p.1 + p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ (P p.1 z * Q p.2 z) * Complex.exp ((p.1 + p.2) * z ^ q))
    have hterm : ∀ y : ℂ, H y z * Complex.exp (y * z ^ q) =
        ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = y),
          (P p.1 z * Q p.2 z) * Complex.exp ((p.1 + p.2) * z ^ q) := fun y ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    have hS'_eq : ∑ y ∈ S', H y z * Complex.exp (y * z ^ q) =
        ∑ y ∈ S.erase 0, H y z * Complex.exp (y * z ^ q) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ by
        have hHy0 : H y = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hy, hne⟩)
        simp [hHy0]
    rw [hprod, ← hfib, hS'_eq]
    by_cases h0 : (0 : ℂ) ∈ S
    · rw [← Finset.add_sum_erase S _ h0]
      exact congrArg₂ (· + ·) (by simpa using (hterm 0).symm)
        (Finset.sum_congr rfl fun y _ ↦ (hterm y).symm)
    · have hfilt0 : (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = 0) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ h0 (Finset.mem_image.mpr
          ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
      rw [show H 0 z = 0 by simp [H, hfilt0], zero_add, Finset.erase_eq_of_notMem h0]
      exact Finset.sum_congr rfl fun y _ ↦ (hterm y).symm
  obtain ⟨hM_ep, hfreq, hm0, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq
    (fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1 rfl) (hH_ep 0)
    (fun y _ ↦ hH_ep y) (fun y hy ↦ (Finset.mem_filter.mp hy).2) hM_sum
  exact ⟨hM_ep, hm0, fun y ↦ by rw [hfreq, Finset.mem_filter]⟩

private lemma expOrderLe_pair_of_eq {f A : ℂ → ℂ} (hf : IsExpPoly f) (hA : IsExpPoly A)
    (hord_eq : exactExpOrder f = exactExpOrder A) :
    IsExpPolyOfOrderLe (exactExpOrder f) f ∧ IsExpPolyOfOrderLe (exactExpOrder f) A :=
  ⟨isExpPolyOfOrderLe_exactExpOrder hf, hord_eq ▸ isExpPolyOfOrderLe_exactExpOrder hA⟩

/-! ### 2. Proof of Theorem 3.1(a): Order Equality, Duality, and Order Bound on `B` -/

private lemma not_exactExpOrder_lt_right {A B f : ℂ → ℂ} (hf : IsExpPoly f)
    (hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤) :
    ¬ exactExpOrder f < exactExpOrder A := by
  intro hlt
  let q_f := exactExpOrder f
  let q_A := exactExpOrder A
  have hA_O := characteristic_isBigO_and_pow_isBigO hA hA_tr
  have hTB_pow := hTB.trans_isBigO hA_O.1
  have hf_ep : IsExpPolyOfOrderLe q_f f := isExpPolyOfOrderLe_exactExpOrder hf
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_tr
  have hdf_ord : exactExpOrder (deriv f) = q_f := exactExpOrder_deriv_eq hf
  have hdf0 : deriv f ≠ 0 := fun h0 ↦ by rw [h0, exactExpOrder_zero] at hdf_ord; omega
  let u₁ : ℂ → ℂ := -(deriv (deriv f) / deriv f)
  let u₂ : ℂ → ℂ := (-B) * (f / deriv f)
  have hu₁_mero : Meromorphic u₁ := (hf.deriv.deriv.meromorphic.div hf.deriv.meromorphic).neg
  have hu₂_mero : Meromorphic u₂ :=
    (meromorphic_of_differentiable hB_diff).neg.mul (hf.meromorphic.div hf.deriv.meromorphic)
  have hA_cod : A =ᶠ[codiscrete ℂ] u₁ + u₂ := by
    filter_upwards [eventually_ne_zero_codiscrete_of_differentiable hf.deriv.differentiable hdf0]
      with z hdfz
    have hz := (isSecondOrderLinearODESolution_iff A B f).mp hode z
    dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, u₁, u₂]
    field_simp [hdfz]; linear_combination hz
  have hu₁_o : ValueDistribution.proximity u₁ ⊤ =o[atTop] fun r : ℝ ↦ r ^ q_A := by
    have h1 := isLittleO_proximity_logDeriv_characteristic hf.deriv (hdf_ord.symm ▸ hf_tr)
    have h2 := (characteristic_isBigO_and_pow_isBigO hf.deriv (hdf_ord.symm ▸ hf_tr)).1
    rw [hdf_ord] at h2
    have hld_eq : logDeriv (deriv f) = deriv (deriv f) / deriv f := by ext z; simp [logDeriv_apply]
    exact ((h1.trans_isBigO h2).trans (isLittleO_pow_pow_atTop_of_lt hlt)).congr_left
      fun r ↦ by rw [proximity_neg_top, hld_eq]
  have hdiv_o : ValueDistribution.proximity (f / deriv f) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q_A :=
    (isBigO_of_sub_mul_pow_isLittleO
      (proximity_div_sub_convexHullCircumference_isLittleO_pow hf_tr hf_ep hf_ep.deriv
        hf0 hdf0)).trans_isLittleO (isLittleO_pow_pow_atTop_of_lt hlt)
  have hB_prox_o : ValueDistribution.proximity (-B) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q_A :=
    hTB_pow.congr_left fun r ↦ by
      rw [proximity_neg_top,
        ValueDistribution.characteristic_top_eq_proximity_of_differentiable hB_diff]
  have hTA_o : ValueDistribution.characteristic A ⊤ =o[atTop] fun r : ℝ ↦ r ^ q_A := by
    refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
      (((hu₁_o.add hB_prox_o).add hdiv_o).add (isLittleO_const_pow hA_tr (Real.log 2)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1),
      ValueDistribution.characteristic_top_eq_proximity_of_differentiable hA.differentiable,
      ValueDistribution.proximity_congr_codiscrete hA_cod (zero_lt_one.trans_le hr1).ne']
    have hadd := ValueDistribution.proximity_add_top_le hu₁_mero hu₂_mero r
    have hmul := ValueDistribution.proximity_mul_top_le
      (meromorphic_of_differentiable hB_diff).neg (hf.meromorphic.div hf.deriv.meromorphic) r
    dsimp only [Pi.add_apply, u₂] at hadd hmul ⊢
    linarith
  exact not_pow_isLittleO_self q_A (hA_O.2.trans_isLittleO hTA_o)

private lemma not_exactExpOrder_lt_left {A B f : ℂ → ℂ} (hf : IsExpPoly f)
    (_hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤) :
    ¬ exactExpOrder A < exactExpOrder f := by
  intro hlt
  let q_A := exactExpOrder A
  let q_f := exactExpOrder f
  have hTB_pow := hTB.trans_isBigO (characteristic_isBigO_and_pow_isBigO hA hA_tr).1
  obtain ⟨θ, δ, hδ_pos, C, hC_pos, R₀, hR₀, hray⟩ :=
    exists_ray_blowup_and_logDeriv_of_order_lt hA_tr hlt
      (isExpPolyOfOrderLe_exactExpOrder hA) rfl (isExpPolyOfOrderLe_exactExpOrder hf) rfl
  let ε_B : ℝ := (δ / 2) / (3 * (2 : ℝ) ^ q_A)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hTB_pow.bound (show 0 < ε_B by positivity))
  have hpoly_ev := (isLittleO_pow_exp_pos_mul_atTop (2 * q_f - 2)
    (half_pos hδ_pos)).bound (inv_pos.mpr hC_pos)
  have hconst_ev := (isLittleO_pow_exp_pos_mul_atTop 0
    (half_pos hδ_pos)).bound (div_pos hδ_pos (by norm_num : (0 : ℝ) < 3))
  obtain ⟨R, ⟨⟨hR_R₀, hR_R₁⟩, hpoly_bd⟩, hconst_bd⟩ :=
    (((eventually_ge_atTop R₀).and (eventually_ge_atTop R₁)).and hpoly_ev).and hconst_ev |>.exists
  have hR1 : 1 ≤ R := hR₀.trans hR_R₀
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  obtain ⟨_, hfz, _, hA_lo, hdf_lo, hddf_hi⟩ := hray R hR_R₀
  have hz_norm : ‖z‖ = R := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp_mono : Real.exp ((δ / 2) * R) ≤ Real.exp ((δ / 2) * R ^ q_A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hR1 (show q_A ≠ 0 by omega)) (half_pos hδ_pos).le)
  have hB_hi : ‖B z‖ ≤ Real.exp ((δ / 2) * R ^ q_A) := by
    have hb := hR₁ (2 * R) (by linarith)
    rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg (by linarith)),
      Real.norm_of_nonneg (pow_nonneg (by positivity) q_A)] at hb
    have hpl := ValueDistribution.posLog_norm_le_characteristic_of_differentiable hB_diff z
      (R := 2 * R) (by rw [hz_norm]; linarith)
    rw [show (2 * R + ‖z‖) / (2 * R - ‖z‖) = 3 by rw [hz_norm]; field_simp [hR_pos.ne']; ring]
      at hpl
    have hpl_le : Real.posLog ‖B z‖ ≤ (δ / 2) * R ^ q_A :=
      hpl.trans ((mul_le_mul_of_nonneg_left hb zero_le_three).trans_eq (by
        dsimp only [ε_B]; rw [mul_pow]; field_simp))
    rcases le_or_gt ‖B z‖ 1 with hle1 | hgt1
    · exact hle1.trans (Real.one_le_exp (by positivity))
    · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl_le
      exact (Real.exp_log (zero_lt_one.trans hgt1)).symm.trans_le (Real.exp_le_exp.mpr hpl_le)
  have hpoly_le : C * R ^ (2 * q_f - 2) ≤ Real.exp ((δ / 2) * R ^ q_A) := by
    rw [Real.norm_of_nonneg (pow_nonneg hR_pos.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hpoly_bd
    have h1 := mul_le_mul_of_nonneg_left hpoly_bd hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h1
    exact h1.trans hexp_mono
  have hode_div : A z * (deriv f z / f z) = -(deriv (deriv f) z / f z) - B z := by
    have hz := (isSecondOrderLinearODESolution_iff A B f).mp hode z
    calc A z * (deriv f z / f z) = (A z * deriv f z) / f z := (mul_div_assoc _ _ _).symm
      _ = (-(deriv (deriv f) z) - B z * f z) / f z := by congr 1; linear_combination hz
      _ = -(deriv (deriv f) z / f z) - B z := by
          rw [sub_div, neg_div, mul_div_cancel_right₀ _ hfz]
  have hup : ‖A z‖ * ‖deriv f z / f z‖ ≤ 2 * Real.exp ((δ / 2) * R ^ q_A) := by
    rw [← norm_mul, hode_div]
    calc ‖-(deriv (deriv f) z / f z) - B z‖
        ≤ ‖deriv (deriv f) z / f z‖ + ‖B z‖ := by
          simpa only [sub_eq_add_neg, norm_neg] using
            norm_add_le (-(deriv (deriv f) z / f z)) (-B z)
      _ ≤ C * R ^ (2 * q_f - 2) + Real.exp ((δ / 2) * R ^ q_A) := add_le_add hddf_hi hB_hi
      _ ≤ 2 * Real.exp ((δ / 2) * R ^ q_A) := by linarith
  rw [pow_zero, norm_one, Real.norm_of_nonneg (Real.exp_pos _).le] at hconst_bd
  have hexp_gt : 2 / δ < Real.exp ((δ / 2) * R ^ q_A) := by
    have h3 : 3 / δ ≤ Real.exp ((δ / 2) * R) := by
      have := mul_le_mul_of_nonneg_left hconst_bd (show 0 ≤ 3 / δ by positivity)
      rwa [mul_one, ← mul_assoc, div_mul_div_cancel₀ hδ_pos.ne', div_self (by norm_num),
        one_mul] at this
    exact ((div_lt_div_of_pos_right (by norm_num) hδ_pos).trans_le h3).trans_le hexp_mono
  have hprod_lo : Real.exp (δ * R ^ q_A) * (δ * R ^ (q_f - 1)) ≤ ‖A z‖ * ‖deriv f z / f z‖ :=
    mul_le_mul hA_lo hdf_lo (by positivity) (norm_nonneg _)
  have hexp_sq : Real.exp (δ * R ^ q_A) =
      Real.exp ((δ / 2) * R ^ q_A) * Real.exp ((δ / 2) * R ^ q_A) := by
    rw [← Real.exp_add]; congr 1; ring
  let E : ℝ := Real.exp ((δ / 2) * R ^ q_A)
  have hE_pos : 0 < E := Real.exp_pos _
  have h2 : 2 < E * δ := (div_lt_iff₀ hδ_pos).mp hexp_gt
  have hlo1 : 2 < E * (δ * R ^ (q_f - 1)) := by
    have : 1 ≤ R ^ (q_f - 1) := one_le_pow₀ hR1
    nlinarith
  have hlo2 : 2 * E < E * (E * (δ * R ^ (q_f - 1))) := by nlinarith
  rw [hexp_sq, mul_assoc] at hprod_lo
  linarith

/-- **Part (a) of the duality theorem**: if `f` and `A` are transcendental exponential polynomials
and `B` is entire with `T(r, B) = o(T(r, A))` solving `f'' + A f' + B f = 0`, then `f` and `A`
are dual exponential polynomials of the same order `q = exactExpOrder f`, the degree-`0`
multiplier of `f` is a nonzero constant, and `B` is an exponential polynomial of order at most
`q - 1`. -/
theorem exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    exactExpOrder f = exactExpOrder A ∧ AreDualExpPoly f A ∧
      (∃ c : ℂ, c ≠ 0 ∧ expMultiplier (exactExpOrder f) f 0 = fun _ ↦ c) ∧
      IsExpPolyOfOrderLe (exactExpOrder f - 1) B ∧
      ValueDistribution.nevanlinnaOrder B ≤ ((exactExpOrder f - 1 : ℕ) : ℝ≥0∞) := by
  have hord_eq : exactExpOrder f = exactExpOrder A :=
    le_antisymm (not_lt.mp (not_exactExpOrder_lt_left hf hf_tr hA hA_tr hB_diff hode hTB))
      (not_lt.mp (not_exactExpOrder_lt_right hf hf_tr hA hA_tr hB_diff hode hTB))
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hf_ep, hA_ep⟩ := expOrderLe_pair_of_eq hf hA hord_eq
  have hTB_pow : ValueDistribution.characteristic B ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
    rw [show q = exactExpOrder A from hord_eq]
    exact hTB.trans_isBigO (characteristic_isBigO_and_pow_isBigO hA hA_tr).1
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_tr
  have hdf0 : deriv f ≠ 0 := fun h0 ↦ by
    have := exactExpOrder_deriv_eq hf; rw [h0, exactExpOrder_zero] at this; omega
  have hprox_Adf : ValueDistribution.proximity (fun z ↦ A z * logDeriv f z) ⊤ =o[atTop]
      fun r : ℝ ↦ r ^ q := by
    let g₁ : ℂ → ℂ := deriv (deriv f) / deriv f
    let g₀ : ℂ → ℂ := deriv f / f
    let v₁ : ℂ → ℂ := -(g₁ * g₀)
    have hg₁_mero : Meromorphic g₁ := hf.deriv.deriv.meromorphic.div hf.deriv.meromorphic
    have hg₀_mero : Meromorphic g₀ := hf.deriv.meromorphic.div hf.meromorphic
    have hcod : (fun z ↦ A z * logDeriv f z) =ᶠ[codiscrete ℂ] v₁ + (-B) := by
      filter_upwards [eventually_ne_zero_codiscrete_of_differentiable hf.differentiable hf0,
        eventually_ne_zero_codiscrete_of_differentiable hf.deriv.differentiable hdf0]
        with z hfz hdfz
      have hz := (isSecondOrderLinearODESolution_iff A B f).mp hode z
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply, v₁, g₁, g₀,
        logDeriv_apply]
      field_simp [hfz, hdfz]; linear_combination hz
    have hlog_o : Real.log =o[atTop] fun r : ℝ ↦ r ^ q :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < q)).congr_right
        fun r ↦ Real.rpow_natCast r q
    have hld1_o : ValueDistribution.proximity g₁ ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
      have h := (ValueDistribution.isBigO_proximity_logDeriv_log hf.deriv.meromorphic
        hf.deriv.isFiniteNevanlinnaOrder).trans_isLittleO hlog_o
      rwa [show logDeriv (deriv f) = g₁ by ext z; simp [g₁, logDeriv_apply]] at h
    have hld0_o : ValueDistribution.proximity g₀ ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
      have h := (ValueDistribution.isBigO_proximity_logDeriv_log hf.meromorphic
        hf.isFiniteNevanlinnaOrder).trans_isLittleO hlog_o
      rwa [show logDeriv f = g₀ by ext z; simp [g₀, logDeriv_apply]] at h
    have hB_o : ValueDistribution.proximity (-B) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q :=
      hTB_pow.congr_left fun r ↦ by
        rw [proximity_neg_top,
          ValueDistribution.characteristic_top_eq_proximity_of_differentiable hB_diff]
    refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
      (((hld1_o.add hld0_o).add hB_o).add (isLittleO_const_pow hq (Real.log 2)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [Real.norm_of_nonneg (ValueDistribution.proximity_nonneg r),
      ValueDistribution.proximity_congr_codiscrete hcod (zero_lt_one.trans_le hr1).ne']
    have hadd := ValueDistribution.proximity_add_top_le (hg₁_mero.mul hg₀_mero).neg
      (meromorphic_of_differentiable hB_diff).neg r
    have hmul := ValueDistribution.proximity_mul_top_le hg₁_mero hg₀_mero r
    have hneg : ValueDistribution.proximity v₁ ⊤ r = ValueDistribution.proximity (g₁ * g₀) ⊤ r :=
      proximity_neg_top _ r
    dsimp only [Pi.add_apply] at hadd hmul ⊢
    linarith
  obtain ⟨hdual, c, hc0, hc_eq⟩ :=
    areDualExpPoly_of_proximity_mul_logDeriv_isLittleO hq hf_ep hA_ep rfl hord_eq.symm hprox_Adf
  have hB_ep : IsExpPolyOfOrderLe (q - 1) B := by
    classical
    let P_rhs : ℂ → ℂ := fun z ↦ -(deriv (deriv f) z + A z * deriv f z)
    have hP_ep : IsExpPolyOfOrderLe q P_rhs := (hf_ep.deriv.deriv.add (hA_ep.mul hf_ep.deriv)).neg
    let U : Finset ℂ := insert 0 (expFreqSet q f ∪ expFreqSet q P_rhs)
    let K : ℂ → ℂ → ℂ := fun u z ↦ B z * expMultiplier q f u z - expMultiplier q P_rhs u z
    have hK_diff : ∀ u ∈ U, Differentiable ℂ (K u) := fun u _ ↦
      (hB_diff.mul (isExpPolyOfOrderLe_expMultiplier hq hf_ep u).differentiable).sub
        (isExpPolyOfOrderLe_expMultiplier hq hP_ep u).differentiable
    have hK_o : ∀ u ∈ U, ValueDistribution.characteristic (K u) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q :=
      fun u _ ↦ by
        have hfu := isExpPolyOfOrderLe_expMultiplier hq hf_ep u
        have hPu := isExpPolyOfOrderLe_expMultiplier hq hP_ep u
        have hBm_o : ValueDistribution.characteristic (B * expMultiplier q f u) ⊤ =o[atTop]
            fun r : ℝ ↦ r ^ q := by
          refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
            (hTB_pow.add (hfu.characteristic_isLittleO_pow hq))
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
          rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1)]
          exact ValueDistribution.characteristic_mul_top_le_add
            (meromorphic_of_differentiable hB_diff) hfu.meromorphic hr1
        refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
          ((hBm_o.add (hPu.characteristic_isLittleO_pow hq)).add
            (isLittleO_const_pow hq (Real.log 2)))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
        have hKu_eq : K u = B * expMultiplier q f u + -expMultiplier q P_rhs u :=
          funext fun z ↦ sub_eq_add_neg _ _
        rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1), hKu_eq,
          ValueDistribution.characteristic_top_eq_proximity_of_differentiable
            ((hB_diff.mul hfu.differentiable).add hPu.differentiable.neg)]
        have hadd := ValueDistribution.proximity_add_top_le
          ((meromorphic_of_differentiable hB_diff).mul hfu.meromorphic) hPu.meromorphic.neg r
        dsimp only [Pi.add_apply] at hadd
        rwa [proximity_neg_top,
          ← ValueDistribution.characteristic_top_eq_proximity_of_differentiable
            (hB_diff.mul hfu.differentiable),
          ← ValueDistribution.characteristic_top_eq_proximity_of_differentiable
            hPu.differentiable] at hadd
    have hK_sum : ∀ z : ℂ, ∑ u ∈ U, K u z * Complex.exp (u * z ^ q) = 0 := fun z ↦ by
      simp_rw [K, sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ U, B z * expMultiplier q f x z * Complex.exp (x * z ^ q) = B z * f z := by
        simp_rw [mul_assoc (B z)]
        rw [← Finset.mul_sum, sum_expMultiplier_of_subset hq hf
          (Finset.insert_subset_insert 0 Finset.subset_union_left) z]
      rw [h1, sum_expMultiplier_of_subset hq hP_ep.isExpPoly
        (Finset.insert_subset_insert 0 Finset.subset_union_right) z]
      have hz := (isSecondOrderLinearODESolution_iff A B f).mp hode z
      dsimp only [P_rhs]; linear_combination hz
    have hK0 := eq_zero_of_sum_mul_cexp_mul_pow_eq_zero hq hK_diff hK_o hK_sum 0
      (Finset.mem_insert_self 0 _)
    have hB_eq : B = fun z ↦ c⁻¹ * expMultiplier q P_rhs 0 z := funext fun z ↦ by
      have hz : B z * c - expMultiplier q P_rhs 0 z = 0 := by
        simpa [K, hc_eq] using congr_fun hK0 z
      calc B z = c⁻¹ * (B z * c) := by field_simp [hc0]
        _ = c⁻¹ * expMultiplier q P_rhs 0 z := by rw [sub_eq_zero.mp hz]
    exact hB_eq ▸ (isExpPolyOfOrderLe_expMultiplier hq hP_ep 0).const_mul c⁻¹
  exact ⟨hord_eq, hdual, ⟨c, hc0, hc_eq⟩, hB_ep, hB_ep.nevanlinnaOrder_le⟩

/-! ### 3. Extremal Frequency Equations and Strong Duality (Theorem 3.1(b)) -/

private lemma star_real_mul (r : ℝ) (u : ℂ) : star ((r : ℂ) * u) = (r : ℂ) * star u := by
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

private lemma circumference_conjExpFreqSet_of_ray {q : ℕ} {g : ℂ → ℂ} {u₀ : ℂ} (hu₀ : ‖u₀‖ = 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hm0 : expMultiplier q g 0 ≠ 0)
    (hmem_b : b ≠ 0 → (b : ℂ) * u₀ ∈ expFreqSet q g)
    (hray : ∀ y ∈ expFreqSet q g, ∃ r : ℝ, 0 ≤ r ∧ r ≤ b ∧ y = (r : ℂ) * u₀) :
    convexHullCircumference (conjExpFreqSet q g) = 2 * b := by
  have hstar_norm : ‖star u₀‖ = 1 := by rw [norm_star, hu₀]
  have ha : ((0 : ℝ) : ℂ) * star u₀ ∈ conjExpFreqSet q g := by
    simp only [Complex.ofReal_zero, zero_mul]
    exact (mem_conjExpFreqSet_iff q g 0).mpr (Or.inl ⟨rfl, hm0⟩)
  have hb : (b : ℂ) * star u₀ ∈ conjExpFreqSet q g := by
    rcases eq_or_ne b 0 with rfl | hne
    · exact ha
    · refine (mem_conjExpFreqSet_iff q g _).mpr (Or.inr ?_)
      rw [← star_real_mul, star_star]
      exact hmem_b hne
  refine (convexHullCircumference_of_subset_ray_segment hstar_norm hb0 ha hb ?_).trans (by ring)
  intro z hz
  rcases (mem_conjExpFreqSet_iff q g z).mp hz with ⟨rfl, -⟩ | hmem
  · exact ⟨0, le_rfl, hb0, by simp⟩
  · obtain ⟨r, hr0, hrb, hyeq⟩ := hray (star z) hmem
    refine ⟨r, hr0, hrb, ?_⟩
    rw [← star_real_mul, ← hyeq, star_star]

private lemma ray_param_of_areDualExpPoly {f A : ℂ → ℂ} (hdual : AreDualExpPoly f A) :
    let q := exactExpOrder f
    ∃ θ : ℝ,
      let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      ‖u₀‖ = 1 ∧
      (∀ w ∈ expFreqSet q f, 0 < ‖w‖ ∧ w = (‖w‖ : ℂ) * u₀) ∧
      (∀ ν ∈ expFreqSet q A, 0 < ‖ν‖ ∧ ν = -(‖ν‖ : ℂ) * u₀) := by
  obtain ⟨_, _, _, hq_eq, θ, hw_ray, hν_ray⟩ := (areDualExpPoly_def f A).mp hdual
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu₀_norm : ‖u₀‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  refine ⟨θ, hu₀_norm, fun w hw ↦ ?_, fun ν hν ↦ ?_⟩
  · obtain ⟨r, hr, hweq⟩ := hw_ray w hw
    have hr_norm : ‖w‖ = r := by
      rw [hweq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hu₀_norm, mul_one]
    exact ⟨hr_norm ▸ hr, by rw [hr_norm, hweq]⟩
  · obtain ⟨r, hr, hνeq⟩ := hν_ray ν (hq_eq ▸ hν)
    have hνeq' : ν = -(r : ℂ) * u₀ := by
      rw [hνeq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      dsimp only [u₀]; ring
    have hr_norm : ‖ν‖ = r := by
      rw [hνeq', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le, hu₀_norm,
        mul_one]
    exact ⟨hr_norm ▸ hr, by rw [hr_norm, hνeq']⟩

private lemma core_duality_structure {A B f : ℂ → ℂ} (hf : IsExpPoly f)
    (hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤) :
    let q := exactExpOrder f
    ∃ θ : ℝ,
      let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      ‖u₀‖ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ expMultiplier q f 0 = (fun _ ↦ c) ∧
      let W_pos : Finset ℝ := (expFreqSet q f).image norm
      let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
      ∃ hW : W_pos.Nonempty, ∃ hΛ : Λ_pos.Nonempty,
        (∀ w ∈ expFreqSet q f, 0 < ‖w‖ ∧ w = (‖w‖ : ℂ) * u₀) ∧
        (∀ ν ∈ expFreqSet q A, 0 < ‖ν‖ ∧ ν = -(‖ν‖ : ℂ) * u₀) ∧
        Λ_pos.max' hΛ = W_pos.min' hW ∧
        (∀ z : ℂ, -expMultiplier q A (-((W_pos.min' hW : ℂ) * u₀)) z *
            expMultiplier q (deriv f) ((W_pos.min' hW : ℂ) * u₀) z = c * B z) ∧
        (∀ z : ℂ, expMultiplier q A 0 z * expMultiplier q (deriv f) ((W_pos.max' hW : ℂ) * u₀) z +
            B z * expMultiplier q f ((W_pos.max' hW : ℂ) * u₀) z +
            expMultiplier q (deriv (deriv f)) ((W_pos.max' hW : ℂ) * u₀) z = 0) ∧
        (∀ t ∈ W_pos, ∀ s ∈ Λ_pos,
          t - s ∈ insert (0 : ℝ) (W_pos.erase (W_pos.max' hW)) ∨
            ∃ s' ∈ Λ_pos, ∃ t' ∈ W_pos, (s', t') ≠ (s, t) ∧ t' - s' = t - s) ∧
        (expMultiplier q A 0 = 0 →
          IsExpPolyOfOrderLe (q - 1) (fun z ↦ A z * deriv f z) →
          W_pos.max' hW = Λ_pos.min' hΛ) := by
  classical
  obtain ⟨hord_eq, hdual, ⟨c, hc0, hc_eq⟩, hB_ep, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hf_ep, hA_ep⟩ := expOrderLe_pair_of_eq hf hA hord_eq
  obtain ⟨θ, hu₀, hw_ray, hν_ray⟩ := ray_param_of_areDualExpPoly hdual
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  let W_pos : Finset ℝ := (expFreqSet q f).image norm
  let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
  have hW : W_pos.Nonempty := (expFreqSet_nonempty_of_exactExpOrder hf hq).image norm
  have hΛ : Λ_pos.Nonempty := by
    have hAn := expFreqSet_nonempty_of_exactExpOrder hA hA_tr
    rw [← hord_eq] at hAn; exact hAn.image norm
  have hmem_W : ∀ {t : ℝ}, t ∈ W_pos ↔ 0 < t ∧ (t : ℂ) * u₀ ∈ expFreqSet q f := fun {t} ↦
    ⟨fun ht ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨(hw_ray w hw).1, (hw_ray w hw).2 ▸ hw⟩,
     fun ⟨ht, hw⟩ ↦ Finset.mem_image.mpr ⟨(t : ℂ) * u₀, hw, by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hu₀, mul_one]⟩⟩
  have hmem_Λ : ∀ {s : ℝ}, s ∈ Λ_pos ↔ 0 < s ∧ -(s : ℂ) * u₀ ∈ expFreqSet q A := fun {s} ↦
    ⟨fun hs ↦ by
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨(hν_ray ν hν).1, (hν_ray ν hν).2 ▸ hν⟩,
     fun ⟨hs, hν⟩ ↦ Finset.mem_image.mpr ⟨-(s : ℂ) * u₀, hν, by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le, hu₀, mul_one]⟩⟩
  let P_A : ℂ → ℂ → ℂ := fun ν z ↦ -expMultiplier q A ν z
  let Q_df : ℂ → ℂ → ℂ := fun w z ↦ expMultiplier q (deriv f) w z
  have hPA_ep : ∀ ν ∈ expFreqSet q A, IsExpPolyOfOrderLe (q - 1) (P_A ν) :=
    fun ν _ ↦ (isExpPolyOfOrderLe_expMultiplier hq hA_ep ν).neg
  have hQdf_ep : ∀ w ∈ expFreqSet q f, IsExpPolyOfOrderLe (q - 1) (Q_df w) :=
    fun w _ ↦ isExpPolyOfOrderLe_expMultiplier hq hf_ep.deriv w
  have hfib := fiberwise_zero_base_product hq hPA_ep hQdf_ep
  let L : ℂ → ℂ := fun z ↦
    (∑ ν ∈ expFreqSet q A, P_A ν z * Complex.exp (ν * z ^ q)) *
      (∑ w ∈ expFreqSet q f, Q_df w z * Complex.exp (w * z ^ q))
  let S : Finset ℂ := (expFreqSet q A ×ˢ expFreqSet q f).image fun p ↦ p.1 + p.2
  let H : ℂ → ℂ → ℂ := fun y z ↦
    ∑ p ∈ (expFreqSet q A ×ˢ expFreqSet q f).filter (fun p ↦ p.1 + p.2 = y),
      P_A p.1 z * Q_df p.2 z
  obtain ⟨_, hL_m0, hL_freq⟩ : IsExpPolyOfOrderLe q L ∧ expMultiplier q L 0 = H 0 ∧
      ∀ y : ℂ, y ∈ expFreqSet q L ↔ y ∈ S.erase 0 ∧ H y ≠ 0 := hfib
  have hdf_m0 : expMultiplier q (deriv f) 0 = 0 := by
    rw [expMultiplier_deriv_zero hq hf_ep, hc_eq]; ext z; exact deriv_const z c
  have hddf_m0 : expMultiplier q (deriv (deriv f)) 0 = 0 := by
    rw [expMultiplier_deriv_zero hq hf_ep.deriv, hdf_m0]; ext z; exact deriv_const z (0 : ℂ)
  have hdf_sum : ∀ z : ℂ, deriv f z =
      ∑ w ∈ expFreqSet q f, Q_df w z * Complex.exp (w * z ^ q) := fun z ↦ by
    have hs := sum_expMultiplier_mul_cexp q hf.deriv z
    rw [hdf_m0, Pi.zero_apply, zero_add, expFreqSet_deriv hq hf_ep] at hs; exact hs.symm
  have hA_sum : ∀ z : ℂ, ∑ ν ∈ expFreqSet q A, P_A ν z * Complex.exp (ν * z ^ q) =
      -(A z - expMultiplier q A 0 z) := fun z ↦ by
    have hs := sum_expMultiplier_mul_cexp q hA z
    dsimp only [P_A]; simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]; linear_combination -hs
  have hL_rhs_eq : L = fun z ↦ (expMultiplier q A 0 z * deriv f z + B z * f z) +
      deriv (deriv f) z := funext fun z ↦ by
    dsimp only [L]; rw [hA_sum z, ← hdf_sum z]
    linear_combination -((isSecondOrderLinearODESolution_iff A B f).mp hode z)
  let M_rhs : ℂ → ℂ → ℂ := fun w z ↦
    expMultiplier q A 0 z * expMultiplier q (deriv f) w z +
      B z * expMultiplier q f w z + expMultiplier q (deriv (deriv f)) w z
  have hL_mult : ∀ w : ℂ, expMultiplier q L w = M_rhs w := fun w ↦ by
    ext z
    have hA0_ep := isExpPolyOfOrderLe_expMultiplier hq hA_ep 0
    rw [hL_rhs_eq,
      expMultiplier_add q ((hA0_ep.isExpPoly.mul hf.deriv).add (hB_ep.isExpPoly.mul hf))
        hf.deriv.deriv w z,
      expMultiplier_add q (hA0_ep.isExpPoly.mul hf.deriv) (hB_ep.isExpPoly.mul hf) w z,
      expMultiplier_mul_of_orderLe_pred hq hA0_ep hf_ep.deriv w,
      expMultiplier_mul_of_orderLe_pred hq hB_ep hf_ep w]
  have hR_m0 : expMultiplier q L 0 = fun z ↦ c * B z := by
    ext z; rw [hL_mult 0]; dsimp only [M_rhs]; rw [hdf_m0, hddf_m0, hc_eq]; simp [mul_comm]
  have hR_freq : expFreqSet q L = (expFreqSet q f).filter (fun w ↦ M_rhs w ≠ 0) := by
    ext w
    rw [mem_expFreqSet_iff hq, Finset.mem_filter, hL_mult w]
    refine ⟨fun ⟨hw0, hM⟩ ↦ ⟨?_, hM⟩, fun ⟨hwf, hM⟩ ↦ ⟨Finset.ne_of_mem_erase hwf, hM⟩⟩
    by_contra hnot
    refine hM ?_
    have hm1 := expMultiplier_eq_zero_of_notMem hq hw0 hnot
    have hm2 := expMultiplier_eq_zero_of_notMem hq hw0 (by rwa [expFreqSet_deriv hq hf_ep])
    have hm3 := expMultiplier_eq_zero_of_notMem hq hw0
      (by rwa [expFreqSet_deriv hq hf_ep.deriv, expFreqSet_deriv hq hf_ep])
    ext z; simp [M_rhs, hm1, hm2, hm3]
  have huniq_fiber : ∀ {s t : ℝ}, s ∈ Λ_pos → t ∈ W_pos →
      (¬ ∃ s' ∈ Λ_pos, ∃ t' ∈ W_pos, (s', t') ≠ (s, t) ∧ t' - s' = t - s) →
      H (((t - s : ℝ) : ℂ) * u₀) =
        (fun z ↦ P_A (-(s : ℂ) * u₀) z * Q_df ((t : ℂ) * u₀) z) ∧
      H (((t - s : ℝ) : ℂ) * u₀) ≠ 0 := by
    intro s t hs ht huniq
    have hν := (hmem_Λ.mp hs).2
    have hw := (hmem_W.mp ht).2
    have hfilt : (expFreqSet q A ×ˢ expFreqSet q f).filter
        (fun p ↦ p.1 + p.2 = ((t - s : ℝ) : ℂ) * u₀) = {(-(s : ℂ) * u₀, (t : ℂ) * u₀)} := by
      ext ⟨ν', w'⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hsum⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨Finset.mem_product.mpr ⟨hν, hw⟩,
        by push_cast; ring⟩⟩
      obtain ⟨hν', hw'⟩ := Finset.mem_product.mp hp
      dsimp only at hsum hν' hw'
      rw [(hν_ray ν' hν').2, (hw_ray w' hw').2] at hsum
      have hdiff_eq : ‖w'‖ - ‖ν'‖ = t - s := Complex.ofReal_injective
        (mul_right_cancel₀ hu₀_ne (by push_cast at hsum ⊢; linear_combination hsum))
      have hpair_eq : (‖ν'‖, ‖w'‖) = (s, t) := by
        by_contra hne
        exact huniq ⟨‖ν'‖, Finset.mem_image_of_mem norm hν', ‖w'‖,
          Finset.mem_image_of_mem norm hw', hne, hdiff_eq⟩
      rw [(hν_ray ν' hν').2, (hw_ray w' hw').2, (Prod.mk.inj hpair_eq).1, (Prod.mk.inj hpair_eq).2]
    have hH_eq : H (((t - s : ℝ) : ℂ) * u₀) =
        fun z ↦ P_A (-(s : ℂ) * u₀) z * Q_df ((t : ℂ) * u₀) z := funext fun z ↦ by
      dsimp only [H]; rw [hfilt, Finset.sum_singleton]
    exact ⟨hH_eq, hH_eq ▸ mul_ne_zero_of_differentiable (hPA_ep _ hν).differentiable
      (hQdf_ep _ hw).differentiable (neg_ne_zero.mpr ((mem_expFreqSet_iff hq).mp hν).2)
      (expMultiplier_deriv_ne_zero hq hf_ep hw)⟩
  let w_min_r : ℝ := W_pos.min' hW
  let w_max_r : ℝ := W_pos.max' hW
  let s_min_r : ℝ := Λ_pos.min' hΛ
  let s_max_r : ℝ := Λ_pos.max' hΛ
  have hw_min_mem : w_min_r ∈ W_pos := Finset.min'_mem W_pos hW
  have hw_max_mem : w_max_r ∈ W_pos := Finset.max'_mem W_pos hW
  have hs_min_mem : s_min_r ∈ Λ_pos := Finset.min'_mem Λ_pos hΛ
  have hs_max_mem : s_max_r ∈ Λ_pos := Finset.max'_mem Λ_pos hΛ
  obtain ⟨hH_min_eq, hH_min_ne⟩ :=
    huniq_fiber hs_max_mem hw_min_mem fun ⟨s', hs', t', ht', hne, _⟩ ↦
      hne (Prod.ext (by linarith [Finset.le_max' Λ_pos s' hs', Finset.min'_le W_pos t' ht'])
        (by linarith [Finset.le_max' Λ_pos s' hs', Finset.min'_le W_pos t' ht']))
  have hs_eq_w : s_max_r = w_min_r := by
    by_contra hne
    have hu_ne0 : ((w_min_r - s_max_r : ℝ) : ℂ) * u₀ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))) hu₀_ne
    have hu_S : ((w_min_r - s_max_r : ℝ) : ℂ) * u₀ ∈ S :=
      Finset.mem_image.mpr ⟨(-(s_max_r : ℂ) * u₀, (w_min_r : ℂ) * u₀),
        Finset.mem_product.mpr ⟨(hmem_Λ.mp hs_max_mem).2, (hmem_W.mp hw_min_mem).2⟩,
        by push_cast; ring⟩
    have hu_freq : ((w_min_r - s_max_r : ℝ) : ℂ) * u₀ ∈ expFreqSet q L :=
      (hL_freq _).mpr ⟨Finset.mem_erase.mpr ⟨hu_ne0, hu_S⟩, hH_min_ne⟩
    rw [hR_freq] at hu_freq
    have hu_Wf := Finset.mem_of_mem_filter _ hu_freq
    have hval : w_min_r - s_max_r = ‖((w_min_r - s_max_r : ℝ) : ℂ) * u₀‖ :=
      Complex.ofReal_injective (mul_right_cancel₀ hu₀_ne (hw_ray _ hu_Wf).2)
    linarith [Finset.min'_le W_pos _ (Finset.mem_image_of_mem norm hu_Wf),
      (hmem_Λ.mp hs_max_mem).1]
  have hB_ident : ∀ z : ℂ, -expMultiplier q A (-((w_min_r : ℂ) * u₀)) z *
      expMultiplier q (deriv f) ((w_min_r : ℂ) * u₀) z = c * B z := fun z ↦ by
    have hm0 := congr_fun (hL_m0.symm.trans hR_m0) z
    rw [← show (((w_min_r - s_max_r : ℝ) : ℂ) * u₀) = 0 by simp [hs_eq_w], hH_min_eq, hs_eq_w]
      at hm0
    simpa [P_A, Q_df] using hm0
  have hcB_ne : expMultiplier q L 0 ≠ 0 := by
    rw [hL_m0, ← show (((w_min_r - s_max_r : ℝ) : ℂ) * u₀) = 0 by simp [hs_eq_w]]
    exact hH_min_ne
  obtain ⟨_, hH_max_ne⟩ := huniq_fiber hs_min_mem hw_max_mem fun ⟨s', hs', t', ht', hne, _⟩ ↦
    hne (Prod.ext (by linarith [Finset.min'_le Λ_pos s' hs', Finset.le_max' W_pos t' ht'])
      (by linarith [Finset.min'_le Λ_pos s' hs', Finset.le_max' W_pos t' ht']))
  have htop_mem_L : w_max_r - s_min_r ≠ 0 →
      ((w_max_r - s_min_r : ℝ) : ℂ) * u₀ ∈ expFreqSet q L := fun hne ↦ by
    have hu_S : ((w_max_r - s_min_r : ℝ) : ℂ) * u₀ ∈ S :=
      Finset.mem_image.mpr ⟨(-(s_min_r : ℂ) * u₀, (w_max_r : ℂ) * u₀),
        Finset.mem_product.mpr ⟨(hmem_Λ.mp hs_min_mem).2, (hmem_W.mp hw_max_mem).2⟩,
        by push_cast; ring⟩
    exact (hL_freq _).mpr ⟨Finset.mem_erase.mpr
      ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) hu₀_ne, hu_S⟩, hH_max_ne⟩
  have hcirc_L : convexHullCircumference (conjExpFreqSet q L) = 2 * (w_max_r - s_min_r) := by
    refine circumference_conjExpFreqSet_of_ray hu₀
      (by linarith [Finset.min'_le Λ_pos _ hs_max_mem, Finset.min'_le W_pos _ hw_max_mem])
      hcB_ne htop_mem_L fun y hy ↦ ?_
    obtain ⟨⟨ν, w⟩, hp, hsum⟩ :=
      Finset.mem_image.mp (Finset.mem_of_mem_erase ((hL_freq y).mp hy).1)
    obtain ⟨hν, hw⟩ := Finset.mem_product.mp hp
    dsimp only at hsum hν hw
    refine ⟨‖w‖ - ‖ν‖,
      by linarith [Finset.min'_le W_pos _ (Finset.mem_image_of_mem norm hw),
        Finset.le_max' Λ_pos _ (Finset.mem_image_of_mem norm hν)],
      by linarith [Finset.le_max' W_pos _ (Finset.mem_image_of_mem norm hw),
        Finset.min'_le Λ_pos _ (Finset.mem_image_of_mem norm hν)], ?_⟩
    calc y = ν + w := hsum.symm
      _ = -(‖ν‖ : ℂ) * u₀ + (‖w‖ : ℂ) * u₀ :=
          congrArg₂ (· + ·) (hν_ray ν hν).2 (hw_ray w hw).2
      _ = ((‖w‖ - ‖ν‖ : ℝ) : ℂ) * u₀ := by push_cast; ring
  have hmax_zero : M_rhs ((w_max_r : ℂ) * u₀) = 0 := by
    by_contra hM_ne
    have hcirc_R : convexHullCircumference (conjExpFreqSet q L) = 2 * w_max_r :=
      circumference_conjExpFreqSet_of_ray hu₀ (hmem_W.mp hw_max_mem).1.le hcB_ne
        (fun _ ↦ by rw [hR_freq]; exact Finset.mem_filter.mpr ⟨(hmem_W.mp hw_max_mem).2, hM_ne⟩)
        fun y hy ↦ by
          rw [hR_freq] at hy
          have hwf := Finset.mem_of_mem_filter _ hy
          exact ⟨‖y‖, (hw_ray y hwf).1.le,
            Finset.le_max' W_pos ‖y‖ (Finset.mem_image_of_mem norm hwf), (hw_ray y hwf).2⟩
    linarith [hcirc_L.symm.trans hcirc_R, (hmem_Λ.mp hs_min_mem).1]
  have hdich : ∀ t ∈ W_pos, ∀ s ∈ Λ_pos,
      t - s ∈ insert (0 : ℝ) (W_pos.erase w_max_r) ∨
        ∃ s' ∈ Λ_pos, ∃ t' ∈ W_pos, (s', t') ≠ (s, t) ∧ t' - s' = t - s := by
    intro t ht s hs
    by_cases h2 : ∃ s' ∈ Λ_pos, ∃ t' ∈ W_pos, (s', t') ≠ (s, t) ∧ t' - s' = t - s
    · exact Or.inr h2
    · refine Or.inl ?_
      obtain ⟨_, hH_ne⟩ := huniq_fiber hs ht h2
      rcases eq_or_ne (t - s) 0 with h0 | hne0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · have hu_S : ((t - s : ℝ) : ℂ) * u₀ ∈ S :=
          Finset.mem_image.mpr ⟨(-(s : ℂ) * u₀, (t : ℂ) * u₀),
            Finset.mem_product.mpr ⟨(hmem_Λ.mp hs).2, (hmem_W.mp ht).2⟩, by push_cast; ring⟩
        have hu_freq : ((t - s : ℝ) : ℂ) * u₀ ∈ expFreqSet q L :=
          (hL_freq _).mpr ⟨Finset.mem_erase.mpr
            ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hne0) hu₀_ne, hu_S⟩, hH_ne⟩
        rw [hR_freq] at hu_freq
        have hu_Wf := Finset.mem_of_mem_filter _ hu_freq
        have hts_eq : t - s = ‖((t - s : ℝ) : ℂ) * u₀‖ :=
          Complex.ofReal_injective (mul_right_cancel₀ hu₀_ne (hw_ray _ hu_Wf).2)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_filter.mp hu_freq).2 (heq ▸ hmax_zero),
           hts_eq ▸ Finset.mem_image_of_mem norm hu_Wf⟩))
  have hdrop : expMultiplier q A 0 = 0 →
      IsExpPolyOfOrderLe (q - 1) (fun z ↦ A z * deriv f z) → w_max_r = s_min_r := by
    intro hA0 hAdf
    by_contra hne
    have hL_eq : L = fun z ↦ -(A z * deriv f z) := funext fun z ↦ by
      dsimp only [L]; rw [hA_sum z, ← hdf_sum z, hA0]; simp
    have hL_empty : expFreqSet q L = ∅ :=
      (eq_zero_and_expFreqSet_eq_of_sum_eq hq (W := ∅) (F₀ := L) (F := fun _ _ ↦ 0)
        (by simp) (hL_eq ▸ hAdf.neg) (by simp) (by simp) (fun z ↦ by simp)).2.1
    exact Finset.notMem_empty _ (hL_empty ▸ htop_mem_L (sub_ne_zero.mpr hne))
  exact ⟨θ, hu₀, c, hc0, hc_eq, hW, hΛ, hw_ray, hν_ray, hs_eq_w, hB_ident,
    fun z ↦ congr_fun hmax_zero z, hdich, hdrop⟩

/-- **Extremal frequency-matching and multiplier identities**: under the hypotheses of the duality
theorem with `q = exactExpOrder f`, the minimum-modulus frequency `w_min` and maximum-modulus
frequency `w_max` of `f` satisfy `-w_min ∈ expFreqSet q A`, `‖ν‖ ≤ ‖w_min‖` for all
`ν ∈ expFreqSet q A`, `-A_{-w_min} G_{w_min} = f_0(0) B`, and
`A_0 G_{w_max} + B F_{w_max} + H_{w_max} = 0`. -/
theorem exists_extremal_expFreq_equations_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    let q := exactExpOrder f
    ∃ w_min ∈ expFreqSet q f, ∃ w_max ∈ expFreqSet q f,
      (∀ w ∈ expFreqSet q f, ‖w_min‖ ≤ ‖w‖ ∧ ‖w‖ ≤ ‖w_max‖) ∧
      -w_min ∈ expFreqSet q A ∧
      (∀ ν ∈ expFreqSet q A, ‖ν‖ ≤ ‖w_min‖) ∧
      (∀ z : ℂ, -expMultiplier q A (-w_min) z * expMultiplier q (deriv f) w_min z =
        expMultiplier q f 0 0 * B z) ∧
      (∀ z : ℂ, expMultiplier q A 0 z * expMultiplier q (deriv f) w_max z +
        B z * expMultiplier q f w_max z +
        expMultiplier q (deriv (deriv f)) w_max z = 0) := by
  obtain ⟨θ, _, c, _, hc_eq, hW, hΛ, hw_ray, hν_ray, hs_eq_w, hB_id, hmax_id, -, -⟩ :=
    core_duality_structure hf hf_tr hA hA_tr hB_diff hode hTB
  let q := exactExpOrder f
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let W_pos : Finset ℝ := (expFreqSet q f).image norm
  let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
  obtain ⟨w_min, hw_min_mem, hw_min_norm⟩ := Finset.mem_image.mp (Finset.min'_mem W_pos hW)
  obtain ⟨w_max, hw_max_mem, hw_max_norm⟩ := Finset.mem_image.mp (Finset.max'_mem W_pos hW)
  obtain ⟨ν_max, hν_max_mem, hν_max_norm⟩ := Finset.mem_image.mp (Finset.max'_mem Λ_pos hΛ)
  have hw_min_eq : w_min = (W_pos.min' hW : ℂ) * u₀ := by
    rw [← hw_min_norm, ← (hw_ray w_min hw_min_mem).2]
  have hw_max_eq : w_max = (W_pos.max' hW : ℂ) * u₀ := by
    rw [← hw_max_norm, ← (hw_ray w_max hw_max_mem).2]
  have hν_max_eq : ν_max = -w_min := by
    rw [(hν_ray ν_max hν_max_mem).2, hν_max_norm, hs_eq_w, hw_min_eq, neg_mul]
  refine ⟨w_min, hw_min_mem, w_max, hw_max_mem, fun w hw ↦
    ⟨hw_min_norm ▸ Finset.min'_le W_pos ‖w‖ (Finset.mem_image_of_mem norm hw),
     hw_max_norm ▸ Finset.le_max' W_pos ‖w‖ (Finset.mem_image_of_mem norm hw)⟩,
    hν_max_eq ▸ hν_max_mem, fun ν hν ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hw_min_norm, ← hs_eq_w]
    exact Finset.le_max' Λ_pos ‖ν‖ (Finset.mem_image_of_mem norm hν)
  · rw [hw_min_eq, congr_fun hc_eq 0]; exact hB_id z
  · rw [hw_max_eq]; exact hmax_id z

/-- **Single-frequency propagation**: under the hypotheses of the duality theorem with
`q = exactExpOrder f`, if `expFreqSet q f = {w}`, then `expFreqSet q A = {-w}`. -/
theorem expFreqSet_coeff_eq_neg_singleton_of_singleton {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤)
    {w : ℂ} (hw_set : expFreqSet (exactExpOrder f) f = {w}) :
    expFreqSet (exactExpOrder f) A = {-w} := by
  obtain ⟨θ, _, _, _, _, hW, hΛ, hw_ray, hν_ray, hs_eq_w, _, _, hdich, -⟩ :=
    core_duality_structure hf hf_tr hA hA_tr hB_diff hode hTB
  let q := exactExpOrder f
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
  have hW_sing : (expFreqSet (exactExpOrder f) f).image norm = {‖w‖} := by
    rw [hw_set, Finset.image_singleton]
  have hW_mem_eq : ∀ x ∈ (expFreqSet (exactExpOrder f) f).image norm, x = ‖w‖ := fun x hx ↦ by
    rw [hW_sing, Finset.mem_singleton] at hx
    exact hx
  have hw_eq : w = (‖w‖ : ℂ) * u₀ :=
    (hw_ray w (by rw [hw_set]; exact Finset.mem_singleton_self w)).2
  ext ν
  rw [Finset.mem_singleton]
  constructor
  · intro hν
    rcases hdich ‖w‖ (by rw [hW_sing]; exact Finset.mem_singleton_self _) ‖ν‖
      (Finset.mem_image_of_mem norm hν) with h1 | ⟨s', _, t', ht', hne, heq⟩
    · rw [hW_mem_eq _ (Finset.max'_mem _ hW), hW_sing, Finset.erase_singleton] at h1
      have hnorm_eq : ‖ν‖ = ‖w‖ := by linarith [show ‖w‖ - ‖ν‖ = 0 by simpa using h1]
      rw [(hν_ray ν hν).2, hnorm_eq, neg_mul, ← hw_eq]
    · have ht'_eq : t' = ‖w‖ := hW_mem_eq t' ht'
      exact absurd (Prod.ext (by linarith) ht'_eq) hne
  · rintro rfl
    obtain ⟨ν_max, hν_max_mem, hν_max_norm⟩ := Finset.mem_image.mp (Finset.max'_mem Λ_pos hΛ)
    have hν_eq : ν_max = -w := by
      rw [(hν_ray ν_max hν_max_mem).2, hν_max_norm, hs_eq_w,
        hW_mem_eq _ (Finset.min'_mem _ hW), neg_mul, ← hw_eq]
    exact hν_eq ▸ hν_max_mem

/-- **Order-drop reduction for `A * deriv f`**: under the hypotheses of the duality theorem with
`q = exactExpOrder f`, if `A * deriv f` has order at most `q - 1`, then `expMultiplier q A 0 = 0`
and `expFreqSet q f` is a singleton `{w}` with `w ≠ 0`. -/
theorem expMultiplier_zero_and_singleton_of_order_mul_deriv_lt {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤)
    (hAdf : IsExpPolyOfOrderLe (exactExpOrder f - 1) (fun z ↦ A z * deriv f z)) :
    expMultiplier (exactExpOrder f) A 0 = 0 ∧
      ∃ w : ℂ, w ≠ 0 ∧ expFreqSet (exactExpOrder f) f = {w} := by
  obtain ⟨hord_eq, _, -, hB_ep, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  obtain ⟨θ, _, _, _, _, hW, hΛ, hw_ray, _, hs_eq_w, _, hmax_id, _, hdrop⟩ :=
    core_duality_structure hf hf_tr hA hA_tr hB_diff hode hTB
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hf_ep, hA_ep⟩ := expOrderLe_pair_of_eq hf hA hord_eq
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let W_pos : Finset ℝ := (expFreqSet q f).image norm
  let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
  let w_max : ℂ := (W_pos.max' hW : ℂ) * u₀
  have hw_max_mem : w_max ∈ expFreqSet q f := by
    obtain ⟨w, hw, hnorm⟩ := Finset.mem_image.mp (Finset.max'_mem W_pos hW)
    rwa [show w_max = w by dsimp only [w_max, u₀]; rw [← hnorm, ← (hw_ray w hw).2]]
  have hAdf_m : expMultiplier q (fun z ↦ A z * deriv f z) w_max = 0 :=
    expMultiplier_eq_zero_of_notMem hq
      (Finset.ne_of_mem_erase hw_max_mem)
      (by
        rw [(eq_zero_and_expFreqSet_eq_of_sum_eq hq (W := ∅) (F₀ := fun z ↦ A z * deriv f z)
          (F := fun _ _ ↦ 0) (by simp) hAdf (by simp) (by simp) (fun z ↦ by simp)).2.1]
        exact Finset.notMem_empty _)
  have hzero_coeff : ∀ z : ℂ, B z * expMultiplier q f w_max z +
      expMultiplier q (deriv (deriv f)) w_max z = 0 := fun z ↦ by
    have hsum0 : (fun x ↦ (deriv (deriv f) x + A x * deriv f x) + B x * f x) = 0 :=
      funext ((isSecondOrderLinearODESolution_iff A B f).mp hode)
    have hm := congr_fun (congrArg (fun g ↦ expMultiplier q g w_max) hsum0) z
    rw [expMultiplier_zero, Pi.zero_apply,
      expMultiplier_add q (hf.deriv.deriv.add hAdf.isExpPoly) (hB_ep.isExpPoly.mul hf),
      expMultiplier_add q hf.deriv.deriv hAdf.isExpPoly, hAdf_m, Pi.zero_apply, add_zero,
      expMultiplier_mul_of_orderLe_pred hq hB_ep hf_ep] at hm
    dsimp only at hm
    linear_combination hm
  have hA0_G0 : (fun z ↦ expMultiplier q A 0 z * expMultiplier q (deriv f) w_max z) = 0 :=
    funext fun z ↦ by
      have hz := hmax_id z
      change expMultiplier q A 0 z * expMultiplier q (deriv f) w_max z +
        B z * expMultiplier q f w_max z + expMultiplier q (deriv (deriv f)) w_max z = 0 at hz
      rw [Pi.zero_apply]
      linear_combination hz - hzero_coeff z
  have hA0 : expMultiplier q A 0 = 0 := by
    by_contra hne
    exact mul_ne_zero_of_differentiable
      (isExpPolyOfOrderLe_expMultiplier hq hA_ep 0).differentiable
      (isExpPolyOfOrderLe_expMultiplier hq hf_ep.deriv w_max).differentiable hne
      (expMultiplier_deriv_ne_zero hq hf_ep hw_max_mem) hA0_G0
  have hw_eq_s : W_pos.max' hW = Λ_pos.min' hΛ := hdrop hA0 hAdf
  refine ⟨hA0, w_max, Finset.ne_of_mem_erase hw_max_mem, ?_⟩
  ext w
  rw [Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hw_max_mem⟩
  have hnorm_eq : ‖w‖ = W_pos.max' hW := by
    linarith [Finset.le_max' W_pos ‖w‖ (Finset.mem_image_of_mem norm hw),
      Finset.min'_le W_pos ‖w‖ (Finset.mem_image_of_mem norm hw),
      Finset.min'_le Λ_pos _ (Finset.max'_mem Λ_pos hΛ)]
  exact (hw_ray w hw).2.trans (by rw [hnorm_eq])

/-- **Part (b) of the duality theorem**: under the hypotheses of the duality theorem, `f` has
commensurable frequencies if and only if `A` has commensurable frequencies, and in either case `f`
and `A` are strongly dual exponential polynomials. -/
theorem hasCommensurableExpFreqs_iff_and_stronglyDual_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    (HasCommensurableExpFreqs f ↔ HasCommensurableExpFreqs A) ∧
      ((HasCommensurableExpFreqs f ∨ HasCommensurableExpFreqs A) →
        AreStronglyDualExpPoly f A) := by
  classical
  obtain ⟨hord_eq, hdual, -, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  obtain ⟨θ, _, _, _, _, hW, hΛ, hw_ray, hν_ray, hs_eq_w, _, _, hdich, -⟩ :=
    core_duality_structure hf hf_tr hA hA_tr hB_diff hode hTB
  let q := exactExpOrder f
  let u₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  let W_pos : Finset ℝ := (expFreqSet q f).image norm
  let Λ_pos : Finset ℝ := (expFreqSet q A).image norm
  let w_min_r : ℝ := W_pos.min' hW
  let w_max_r : ℝ := W_pos.max' hW
  let s_max_r : ℝ := Λ_pos.max' hΛ
  have hw_max_mem : w_max_r ∈ W_pos := Finset.max'_mem W_pos hW
  have hs_max_mem : s_max_r ∈ Λ_pos := Finset.max'_mem Λ_pos hΛ
  have hfwd : ∀ {r₀ : ℝ}, 0 < r₀ → (∀ t ∈ W_pos, ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * r₀) →
      ∀ s ∈ Λ_pos, ∃ m : ℕ, 1 ≤ m ∧ s = (m : ℝ) * r₀ := by
    intro r₀ hr₀ hW_nat
    by_contra! hnot
    obtain ⟨s₀, hs₀, hs₀_not⟩ := hnot
    let Bad : Finset ℝ := Λ_pos.filter (fun s ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ s = (m : ℝ) * r₀)
    have hBad : Bad.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, fun ⟨m, hm, h⟩ ↦ hs₀_not m hm h⟩⟩
    let s_min : ℝ := Bad.min' hBad
    have hs_min_Bad : s_min ∈ Bad := Finset.min'_mem Bad hBad
    have hs_min_Λ : s_min ∈ Λ_pos := Finset.mem_of_mem_filter s_min hs_min_Bad
    have hs_min_not := (Finset.mem_filter.mp hs_min_Bad).2
    obtain ⟨n_max, hn_max1, hw_max_nat⟩ := hW_nat w_max_r hw_max_mem
    rcases hdich w_max_r hw_max_mem s_min hs_min_Λ with h1 | ⟨s', hs', t', ht', hne, heq⟩
    · rcases Finset.mem_insert.mp h1 with h0 | hmem_er
      · exact hs_min_not ⟨n_max, hn_max1, by linarith⟩
      · obtain ⟨n₀, _, ht₀_nat⟩ := hW_nat _ (Finset.mem_of_mem_erase hmem_er)
        obtain ⟨ν, hν, hν_norm⟩ := Finset.mem_image.mp hs_min_Λ
        have hn_lt : n₀ < n_max := by
          have : (n₀ : ℝ) * r₀ < (n_max : ℝ) * r₀ := by linarith [hν_norm ▸ (hν_ray ν hν).1]
          exact_mod_cast lt_of_mul_lt_mul_right this hr₀.le
        exact hs_min_not ⟨n_max - n₀, by omega, by rw [Nat.cast_sub hn_lt.le]; linarith⟩
    · have ht'_lt : t' < w_max_r := lt_of_le_of_ne (Finset.le_max' W_pos t' ht')
        fun ht_eq ↦ hne (Prod.ext (by linarith) ht_eq)
      have hs'_good : ∃ m' : ℕ, 1 ≤ m' ∧ s' = (m' : ℝ) * r₀ := by
        by_contra hbad'
        exact not_le_of_gt (by linarith : s' < s_min)
          (Finset.min'_le Bad s' (Finset.mem_filter.mpr ⟨hs', hbad'⟩))
      obtain ⟨m', hm'1, hs'_nat⟩ := hs'_good
      obtain ⟨n', _, ht'_nat⟩ := hW_nat t' ht'
      have hn'_lt : n' < n_max := by
        have : (n' : ℝ) * r₀ < (n_max : ℝ) * r₀ := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right this hr₀.le
      exact hs_min_not ⟨m' + (n_max - n'), by omega,
        by rw [Nat.cast_add, Nat.cast_sub hn'_lt.le]; linarith⟩
  have hbwd : ∀ {r₀ : ℝ}, 0 < r₀ → (∀ s ∈ Λ_pos, ∃ m : ℕ, 1 ≤ m ∧ s = (m : ℝ) * r₀) →
      ∀ t ∈ W_pos, ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * r₀ := by
    intro r₀ hr₀ hΛ_nat
    by_contra! hnot
    obtain ⟨t₀, ht₀, ht₀_not⟩ := hnot
    let Bad : Finset ℝ := W_pos.filter (fun t ↦ ¬ ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * r₀)
    have hBad : Bad.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, fun ⟨n, hn, h⟩ ↦ ht₀_not n hn h⟩⟩
    let t_min : ℝ := Bad.min' hBad
    have ht_min_Bad : t_min ∈ Bad := Finset.min'_mem Bad hBad
    have ht_min_W : t_min ∈ W_pos := Finset.mem_of_mem_filter t_min ht_min_Bad
    have ht_min_not := (Finset.mem_filter.mp ht_min_Bad).2
    obtain ⟨m_max, hm_max1, hs_max_nat⟩ := hΛ_nat s_max_r hs_max_mem
    have hw_min_lt : w_min_r < t_min := lt_of_le_of_ne (Finset.min'_le W_pos t_min ht_min_W)
      fun heq ↦ ht_min_not ⟨m_max, hm_max1, by linarith [hs_eq_w]⟩
    obtain ⟨ν_m, hν_m, hν_m_norm⟩ := Finset.mem_image.mp hs_max_mem
    have hs_pos : 0 < s_max_r := hν_m_norm ▸ (hν_ray ν_m hν_m).1
    rcases hdich t_min ht_min_W s_max_r hs_max_mem with h1 | ⟨s', hs', t', ht', hne, heq⟩
    · rcases Finset.mem_insert.mp h1 with h0 | hmem_er
      · linarith
      · have ht₁_W : t_min - s_max_r ∈ W_pos := Finset.mem_of_mem_erase hmem_er
        have ht₁_good : ∃ n₁ : ℕ, 1 ≤ n₁ ∧ t_min - s_max_r = (n₁ : ℝ) * r₀ := by
          by_contra hbad₁
          exact not_le_of_gt (by linarith : t_min - s_max_r < t_min)
            (Finset.min'_le Bad _ (Finset.mem_filter.mpr ⟨ht₁_W, hbad₁⟩))
        obtain ⟨n₁, hn₁1, ht₁_nat⟩ := ht₁_good
        exact ht_min_not ⟨n₁ + m_max, by omega, by rw [Nat.cast_add]; linarith⟩
    · have hs'_lt : s' < s_max_r := lt_of_le_of_ne (Finset.le_max' Λ_pos s' hs')
        fun hs_eq ↦ hne (Prod.ext hs_eq (by linarith))
      have ht'_good : ∃ n' : ℕ, 1 ≤ n' ∧ t' = (n' : ℝ) * r₀ := by
        by_contra hbad'
        exact not_le_of_gt (by linarith : t' < t_min)
          (Finset.min'_le Bad t' (Finset.mem_filter.mpr ⟨ht', hbad'⟩))
      obtain ⟨n', hn'1, ht'_nat⟩ := ht'_good
      obtain ⟨m', _, hs'_nat⟩ := hΛ_nat s' hs'
      have hm'_lt : m' < m_max := by
        have : (m' : ℝ) * r₀ < (m_max : ℝ) * r₀ := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right this hr₀.le
      exact ht_min_not ⟨n' + (m_max - m'), by omega,
        by rw [Nat.cast_add, Nat.cast_sub hm'_lt.le]; linarith⟩
  have hmk_strong : ∀ {r₀ : ℝ}, 0 < r₀ →
      (∀ t ∈ W_pos, ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * r₀) →
      (∀ s ∈ Λ_pos, ∃ m : ℕ, 1 ≤ m ∧ s = (m : ℝ) * r₀) →
      AreStronglyDualExpPoly f A := fun {r₀} hr₀ hW_nat hΛ_nat ↦ by
    refine (areStronglyDualExpPoly_def f A).mpr ⟨hdual, (r₀ : ℂ) * u₀,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') hu₀_ne, fun w hw ↦ ?_, fun ν hν ↦ ?_,
      θ, fun w hw ν hν ↦ ?_⟩
    · obtain ⟨n, hn, htn⟩ := hW_nat ‖w‖ (Finset.mem_image_of_mem norm hw)
      exact ⟨n, hn, by rw [(hw_ray w hw).2, htn]; push_cast; ring⟩
    · have hν' : ν ∈ expFreqSet q A := by rwa [show q = exactExpOrder A from hord_eq]
      obtain ⟨m, hm, hsm⟩ := hΛ_nat ‖ν‖ (Finset.mem_image_of_mem norm hν')
      exact ⟨m, hm, by rw [(hν_ray ν hν').2, hsm]; push_cast; ring⟩
    · have hν' : ν ∈ expFreqSet q A := by rwa [show q = exactExpOrder A from hord_eq]
      refine ⟨‖w‖ - ‖ν‖, ?_, ?_⟩
      · linarith [Finset.min'_le W_pos ‖w‖ (Finset.mem_image_of_mem norm hw),
          Finset.le_max' Λ_pos ‖ν‖ (Finset.mem_image_of_mem norm hν')]
      · calc w + ν = (‖w‖ : ℂ) * u₀ + (-(‖ν‖ : ℂ) * u₀) :=
              congrArg₂ (· + ·) (hw_ray w hw).2 (hν_ray ν hν').2
          _ = ((‖w‖ - ‖ν‖ : ℝ) : ℂ) * u₀ := by push_cast; ring
  have hstrong_of_f : HasCommensurableExpFreqs f → AreStronglyDualExpPoly f A := fun hcomm_f ↦ by
    obtain ⟨_, w₀, hw₀, hw₀_mult⟩ := (hasCommensurableExpFreqs_def f).mp hcomm_f
    have hr₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
    have hW_nat : ∀ t ∈ W_pos, ∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * ‖w₀‖ := fun t ht ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨n, hn, hweq⟩ := hw₀_mult w hw
      exact ⟨n, hn, by rw [hweq, norm_mul, Complex.norm_natCast]⟩
    exact hmk_strong hr₀ hW_nat (hfwd hr₀ hW_nat)
  have hstrong_of_A : HasCommensurableExpFreqs A → AreStronglyDualExpPoly f A := fun hcomm_A ↦ by
    obtain ⟨_, ν₀, hν₀, hν₀_mult⟩ := (hasCommensurableExpFreqs_def A).mp hcomm_A
    have hr₀ : 0 < ‖ν₀‖ := norm_pos_iff.mpr hν₀
    have hΛ_nat : ∀ s ∈ Λ_pos, ∃ m : ℕ, 1 ≤ m ∧ s = (m : ℝ) * ‖ν₀‖ := fun s hs ↦ by
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hs
      have hν' : ν ∈ expFreqSet (exactExpOrder A) A := by
        rwa [← show q = exactExpOrder A from hord_eq]
      obtain ⟨m, hm, hνeq⟩ := hν₀_mult ν hν'
      exact ⟨m, hm, by rw [hνeq, norm_mul, Complex.norm_natCast]⟩
    exact hmk_strong hr₀ (hbwd hr₀ hΛ_nat) hΛ_nat
  exact ⟨⟨fun hf_c ↦ (hstrong_of_f hf_c).hasCommensurableExpFreqs_right,
    fun hA_c ↦ (hstrong_of_A hA_c).hasCommensurableExpFreqs_left⟩,
    fun hor ↦ hor.elim hstrong_of_f hstrong_of_A⟩

/-- **Duality and strong-duality theorem for second-order linear differential equations**: suppose
`f` and `A` are transcendental exponential polynomials and `B` is entire with
`T(r, B) = o(T(r, A))` solving `f'' + A f' + B f = 0`.
1. `f` and `A` are dual exponential polynomials of the same order `q = exactExpOrder f`, the
   degree-`0` multiplier of `f` is a nonzero constant, and `B` is an exponential polynomial of
   order at most `q - 1` (`nevanlinnaOrder B ≤ q - 1`).
2. `f` has commensurable frequencies if and only if `A` has commensurable frequencies, and in
   both cases `f` and `A` are strongly dual exponential polynomials. -/
theorem dual_and_stronglyDual_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    AreDualExpPoly f A ∧
      (∃ c : ℂ, c ≠ 0 ∧ expMultiplier (exactExpOrder f) f 0 = fun _ ↦ c) ∧
      IsExpPolyOfOrderLe (exactExpOrder f - 1) B ∧
      ValueDistribution.nevanlinnaOrder B ≤ ((exactExpOrder f - 1 : ℕ) : ℝ≥0∞) ∧
      (HasCommensurableExpFreqs f ↔ HasCommensurableExpFreqs A) ∧
      ((HasCommensurableExpFreqs f ∨ HasCommensurableExpFreqs A) →
        AreStronglyDualExpPoly f A) := by
  obtain ⟨_, hdual, hc, hB_ep, hB_ord⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  obtain ⟨hiff, hstrong⟩ :=
    hasCommensurableExpFreqs_iff_and_stronglyDual_of_secondOrderODE
      hf hf_tr hA hA_tr hB_diff hode hTB
  exact ⟨hdual, hc, hB_ep, hB_ord, hiff, hstrong⟩

end Papers.arxiv_2101_12473
