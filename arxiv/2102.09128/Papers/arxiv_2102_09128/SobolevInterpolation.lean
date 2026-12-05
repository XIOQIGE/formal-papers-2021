module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_09128.StepProjection

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Sobolev Interpolation, Cell-Average Bounds, and Endpoint Poincaré Inequalities

This module formalizes under standard Lean axioms the one-dimensional higher-order Sobolev
estimates on `(0, 1)` used in the convergence analysis of coarse-grid Tikhonov regularization:

1. **Zero-endpoint Poincaré and Rolle bounds**: for `u ∈ H^k(0, 1)` (`1 ≤ k`) vanishing at `0`,
   `‖u‖_{L^2(0, 1)} ≤ ‖u'‖_{L^2(0, 1)}` (`norm_value_le_deriv_of_endpointVal0`,
   `norm_value_le_deriv_of_admissible_zero`); for `u ∈ H^2(0, 1)` vanishing at both `0` and `1`,
   `‖u'‖_{L^2(0, 1)} ≤ ‖u''‖_{L^2(0, 1)}` (`norm_deriv_le_secondDeriv_of_admissible_zero`) and
   `‖u‖_{L^2(0, 1)} ≤ ‖u''‖_{L^2(0, 1)}` (`norm_value_le_secondDeriv_of_admissible_zero`).
2. **One-dimensional Sobolev interpolation on `(0, 1)`**: for `1 ≤ p < ∞`, `1 ≤ m`, and `ε₀ > 0`,
   there exists `K > 0` depending only on `p, m, ε₀` such that every `f ∈ W^{m,p}(0, 1)`,
   `j < m`, and `0 < ε ≤ ε₀` satisfy
   `∫_{(0, 1)} |f^{(j)}|^p ≤ K ε ∫_{(0, 1)} |f^{(m)}|^p + K ε^{-j/(m-j)} ∫_{(0, 1)} |f|^p`
   (`sobolev_interpolation_wkp_Ioo`), proved directly via averaged Newton quotients on `(0, 1)`
   without smooth density, together with its real-exponent companion
   (`sobolev_interpolation_wkp_real`) and `L^2` norm-squared specialization
   (`sobolev_interpolation_wkp_l2_sq`).
3. **Uniform coarse-grid cell-average Sobolev bound**: for `1 ≤ k`, there exists `κ > 0`
   depending only on `k` (independent of `M ≥ k`) such that every `e ∈ H^k(0, 1)` satisfies
   `‖e‖_{L^2(0, 1)} ≤ κ ‖Q_{h_M} e‖_{L^2(0, 1)} + (κ + 1) ‖e^{(k)}‖_{L^2(0, 1)}`
   (`norm_value_le_stepProjL_add_weakDerivLpL`), proved via Taylor decomposition at `0`, Markov's
   inequality, and finite-dimensional injectivity of coarse-grid cell averages on polynomials of
   degree `< k`.

## Main declarations

* `Papers.«arxiv-2102.09128».norm_value_le_deriv_of_endpointVal0`,
  `Papers.«arxiv-2102.09128».norm_value_le_deriv_of_admissible_zero`,
  `Papers.«arxiv-2102.09128».norm_deriv_le_secondDeriv_of_admissible_zero`,
  `Papers.«arxiv-2102.09128».norm_value_le_secondDeriv_of_admissible_zero`
* `Papers.«arxiv-2102.09128».sobolev_interpolation_wkp_Ioo`,
  `Papers.«arxiv-2102.09128».sobolev_interpolation_wkp_real`,
  `Papers.«arxiv-2102.09128».sobolev_interpolation_wkp_l2_sq`
* `Papers.«arxiv-2102.09128».norm_value_le_stepProjL_add_weakDerivLpL`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Lemma 3.7 (`\label{sobolev}`): `sobolev_interpolation_wkp_Ioo`,
    `sobolev_interpolation_wkp_real`, `sobolev_interpolation_wkp_l2_sq`.
  * Section 3, Theorem 3.8 (`\label{main}`, uniform `‖e‖` estimate replacing the unscaled
    `‖e‖^{2(k-1)/k} ≤ 1` assumption): `norm_value_le_stepProjL_add_weakDerivLpL`.
  * Section 3, Remark (`\label{remark}`, `k = 2` boundary-zero bounds):
    `norm_value_le_deriv_of_endpointVal0`, `norm_value_le_deriv_of_admissible_zero`,
    `norm_deriv_le_secondDeriv_of_admissible_zero`,
    `norm_value_le_secondDeriv_of_admissible_zero`.

-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2102_09128

/-! ### 1. Iterated Weak-Derivative Cast Helpers and Zero-Endpoint Poincaré Bounds -/

private lemma weakDerivLpL_wkpCastL {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {m n : ℕ}
    (h : m = n) (hm : j ≤ m) (hn : j ≤ n) (u : TauCeti.Wkp volume unitIntervalOpen p m) :
    weakDerivLpL j n hn (wkpCastL h u) = weakDerivLpL j m hm u := by subst h; rfl

private lemma contRep1DL_wkpCastL {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {m n : ℕ}
    (h : m = n) (hm : j < m) (hn : j < n) (u : TauCeti.Wkp volume unitIntervalOpen p m) :
    contRep1DL j n hn (wkpCastL h u) = contRep1DL j m hm u := by subst h; rfl

private lemma weakDerivLpL_eq_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {j j' k : ℕ} (hj : j = j')
    (hjk : j ≤ k) (hjk' : j' ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    weakDerivLpL j k hjk u = weakDerivLpL j' k hjk' u := by subst hj; rfl

private lemma contRep1DL_eq_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {j j' k : ℕ} (hj : j = j')
    (hjk : j < k) (hjk' : j' < k) (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    contRep1DL j k hjk u = contRep1DL j' k hjk' u := by subst hj; rfl

private lemma weakDerivLpL_iteratedWeakDerivWkpL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (a b k : ℕ) (hbk : b ≤ k) (ha : a ≤ k - b) (hab : a + b ≤ k)
      (u : TauCeti.Wkp volume unitIntervalOpen p k),
      weakDerivLpL a (k - b) ha (iteratedWeakDerivWkpL b k hbk u) = weakDerivLpL (a + b) k hab u
  | a, 0, k, _, ha, hab, u => by
    rw [iteratedWeakDerivWkpL_zero]
    exact weakDerivLpL_eq_of_eq (Nat.add_zero a).symm ha hab u
  | a, b + 1, 0, hbk, _, _, _ => absurd hbk (Nat.not_succ_le_zero b)
  | a, b + 1, k + 1, hbk, ha, hab, u => by
    calc weakDerivLpL a (k + 1 - (b + 1)) ha (iteratedWeakDerivWkpL (b + 1) (k + 1) hbk u)
        = weakDerivLpL a (k - b) (by omega)
            (iteratedWeakDerivWkpL b k (Nat.le_of_succ_le_succ hbk) (lineDerivStepL k u)) := by
          rw [iteratedWeakDerivWkpL_succ_succ,
            weakDerivLpL_wkpCastL a (Nat.succ_sub_succ_eq_sub k b).symm _ ha]
      _ = weakDerivLpL (a + b) k (by omega) (lineDerivStepL k u) :=
          weakDerivLpL_iteratedWeakDerivWkpL a b k _ _ _ _
      _ = weakDerivLpL (a + (b + 1)) (k + 1) hab u :=
          (weakDerivLpL_succ_succ (a + b) k hab u).symm

private lemma contRep1DL_iteratedWeakDerivWkpL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (a b k : ℕ) (hbk : b ≤ k) (ha : a < k - b) (hab : a + b < k)
      (u : TauCeti.Wkp volume unitIntervalOpen p k),
      contRep1DL a (k - b) ha (iteratedWeakDerivWkpL b k hbk u) = contRep1DL (a + b) k hab u
  | a, 0, k, _, ha, hab, u => by
    rw [iteratedWeakDerivWkpL_zero]
    exact contRep1DL_eq_of_eq (Nat.add_zero a).symm ha hab u
  | a, b + 1, 0, hbk, _, _, _ => absurd hbk (Nat.not_succ_le_zero b)
  | a, b + 1, k + 1, hbk, ha, hab, u => by
    calc contRep1DL a (k + 1 - (b + 1)) ha (iteratedWeakDerivWkpL (b + 1) (k + 1) hbk u)
        = contRep1DL a (k - b) (by omega)
            (iteratedWeakDerivWkpL b k (Nat.le_of_succ_le_succ hbk) (lineDerivStepL k u)) := by
          rw [iteratedWeakDerivWkpL_succ_succ,
            contRep1DL_wkpCastL a (Nat.succ_sub_succ_eq_sub k b).symm _ ha]
      _ = contRep1DL (a + b) k (by omega) (lineDerivStepL k u) :=
          contRep1DL_iteratedWeakDerivWkpL a b k _ _ _ _
      _ = contRep1DL (a + (b + 1)) (k + 1) hab u :=
          (contRep1DL_succ_succ (a + b) k hab u).symm

private lemma exists_mem_Ioo_eq_zero_of_pos_at {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hint : ∫ x in a..b, f x = 0)
    {m : ℝ} (hm : m ∈ Set.Ioo a b) (hfm : 0 < f m) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  by_contra hnone
  push Not at hnone
  have hpos : ∀ x ∈ Set.Ioo a b, 0 < f x := fun x hx ↦ by
    by_contra hle
    have hfx : f x ≤ 0 := not_lt.mp hle
    rcases le_total x m with hxm | hmx
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxm
        (hf.mono (Set.Icc_subset_Icc hx.1.le hm.2.le)) ⟨hfx, hfm.le⟩
      exact hnone c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hmx
        (hf.mono (Set.Icc_subset_Icc hm.1.le hx.2.le)) ⟨hfx, hfm.le⟩
      exact hnone c ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hc0
  let a' := (3 * a + b) / 4
  let b' := (a + 3 * b) / 4
  have hab' : a' < b' := by dsimp only [a', b']; linarith
  have ha' : a < a' := by dsimp only [a']; linarith
  have hb' : b' < b := by dsimp only [b']; linarith
  have hIcc_sub : Set.Icc a' b' ⊆ Set.Ioo a b := fun _ hx ↦
    ⟨lt_of_lt_of_le ha' hx.1, lt_of_le_of_lt hx.2 hb'⟩
  have hIoc_sub : Set.Ioc a' b' ⊆ Set.Ioo a b := Set.Ioc_subset_Icc_self.trans hIcc_sub
  have hint_pos' : 0 < ∫ x in a'..b', f x :=
    intervalIntegral.integral_pos hab' (hf.mono (hIcc_sub.trans Set.Ioo_subset_Icc_self))
      (fun x hx ↦ (hpos x (hIoc_sub hx)).le)
      ⟨a', Set.left_mem_Icc.mpr hab'.le, hpos a' (hIcc_sub (Set.left_mem_Icc.mpr hab'.le))⟩
  have hint_mono : ∫ x in a'..b', f x ≤ ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_of_le hab'.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set (hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ (hpos x hx).le))
      (Set.Ioo_subset_Ioo ha'.le hb'.le).eventuallySubset
  linarith

private lemma exists_mem_Ioo_eq_zero_of_integral_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hint : ∫ x in a..b, f x = 0) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  rcases lt_trichotomy (f m) 0 with hneg | hzero | hpos
  · have hneg_int : ∫ x in a..b, (-f) x = 0 := by
      change ∫ x in a..b, -f x = 0
      rw [intervalIntegral.integral_neg, hint, neg_zero]
    obtain ⟨ξ, hξ, hξ0⟩ :=
      exists_mem_Ioo_eq_zero_of_pos_at hab hf.neg hneg_int hm (by simp [hneg])
    exact ⟨ξ, hξ, neg_eq_zero.mp hξ0⟩
  · exact ⟨m, hm, hzero⟩
  · exact exists_mem_Ioo_eq_zero_of_pos_at hab hf hint hm hpos

private lemma norm_value_le_gradient_of_exists_zero
    (w : TauCeti.W1p volume unitIntervalOpen 2)
    (hzero : ∃ ξ : Set.Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w ξ = 0) :
    ‖TauCeti.W1p.value w‖ ≤ ‖TauCeti.W1p.gradient w‖ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  obtain ⟨ξ, hξ⟩ := hzero
  let v := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w
  let g' := TauCeti.W1p.gradient w
  have hg'_int : IntegrableOn (fun x ↦ |g' x|) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_of_lp2 g').norm
  have hg'_l1 : ∫ x in Set.Ioo (0 : ℝ) 1, |g' x| ≤ ‖g'‖ := by
    have h := MeasureTheory.Lp.integral_norm_le_mul_norm g'
    simpa only [coe_unitIntervalOpen, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul,
      Real.norm_eq_abs] using h
  have hpt : ∀ x : Set.Icc (0 : ℝ) 1, |v x| ≤ ‖g'‖ := fun x ↦ by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      (zero_lt_one : (0 : ℝ) < 1) w ξ x
    have hvx : v x = ∫ τ in ξ.val..x.val, g' τ := by
      dsimp only [v, g']; rw [hftc, hξ, sub_zero]
    have hsub : Set.uIoc ξ.val x.val ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ξ.property x.property)
    have hle1 : |v x| ≤ ∫ τ in Set.uIoc ξ.val x.val, |g' τ| := by
      rw [hvx, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g') (a := ξ.val) (b := x.val)
    have hg'_icc : IntegrableOn (fun τ ↦ |g' τ|) (Set.Icc (0 : ℝ) 1) volume := by
      rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    have hle2 : ∫ τ in Set.uIoc ξ.val x.val, |g' τ| ≤ ∫ τ in Set.Icc (0 : ℝ) 1, |g' τ| :=
      setIntegral_mono_set hg'_icc (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset
    rw [← integral_Icc_eq_integral_Ioo] at hg'_l1
    exact hle1.trans (hle2.trans hg'_l1)
  have hsq : ‖TauCeti.W1p.value w‖ ^ 2 ≤ ‖g'‖ ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral]
    have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w
    rw [MeasureTheory.integral_congr_ae (hae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    have hmono : ∫ x in Set.Ioo (0 : ℝ) 1,
        (v (Set.projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2 ≤
        ∫ _ in Set.Ioo (0 : ℝ) 1, ‖g'‖ ^ 2 := by
      refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo fun x _ ↦ ?_
      · exact (((v.continuous.comp continuous_projIcc).pow 2).integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt _) 2
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, one_mul] at hmono
    exact hmono
  have hle := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hle

/-- Zero-left-endpoint Poincaré bound on `(0, 1)`: if `e ∈ H^k(0, 1)` (`1 ≤ k`) satisfies
`e(0) = 0`, then `‖e‖_{L^2(0, 1)} ≤ ‖e'‖_{L^2(0, 1)}`. -/
theorem norm_value_le_deriv_of_endpointVal0 {k : ℕ} (hk : 1 ≤ k)
    (e : TauCeti.Wkp volume unitIntervalOpen 2 k) (he0 : endpointVal0 k hk e = 0) :
    ‖TauCeti.Wkp.value k e‖ ≤ ‖weakDerivLpL 1 k hk e‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let w : TauCeti.W1p volume unitIntervalOpen 2 := TauCeti.Wkp.firstOrder m e
  have hzero : TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    dsimp only [w]
    rw [← contRep1DL_zero_succ m e hk, ← endpointVal0_def]
    exact he0
  have hle := norm_value_le_gradient_of_exists_zero w ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hzero⟩
  dsimp only [w] at hle
  rwa [TauCeti.Wkp.value_firstOrder, ← weakDerivLpL_one_succ m e hk] at hle

/-- Zero-endpoint Poincaré bound for `e ∈ admissibleSet k hk 0 0`:
`‖e‖_{L^2(0, 1)} ≤ ‖e'‖_{L^2(0, 1)}`. -/
theorem norm_value_le_deriv_of_admissible_zero {k : ℕ} (hk : 1 ≤ k)
    (e : TauCeti.Wkp volume unitIntervalOpen 2 k) (he : e ∈ admissibleSet k hk 0 0) :
    ‖TauCeti.Wkp.value k e‖ ≤ ‖weakDerivLpL 1 k hk e‖ :=
  norm_value_le_deriv_of_endpointVal0 hk e he.1

/-- Rolle-type derivative bound in `H^2(0, 1)`: if `e(0) = e(1) = 0`, then
`‖e'‖_{L^2(0, 1)} ≤ ‖e''‖_{L^2(0, 1)}`. -/
theorem norm_deriv_le_secondDeriv_of_admissible_zero
    (e : TauCeti.Wkp volume unitIntervalOpen 2 2) (he : e ∈ admissibleSet 2 (by decide) 0 0) :
    ‖weakDerivLpL 1 2 (by decide) e‖ ≤ ‖weakDerivLpL 2 2 le_rfl e‖ := by
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let g1 := contRep1DL 1 2 (by decide) e
  have hint0 : ∫ τ in (0 : ℝ)..1, weakDerivLpL 1 2 (by decide) e τ = 0 := by
    have hftc := integral_weakDerivLpL_succ_eq_contRep1DL_sub 0 2 (by decide) e p0 p1
    change ∫ τ in (0 : ℝ)..1, weakDerivLpL 1 2 (by decide) e τ =
      endpointVal1 2 (by decide) e - endpointVal0 2 (by decide) e at hftc
    rw [hftc, he.1, he.2, sub_self]
  have hae_icc : (weakDerivLpL 1 2 (by decide) e : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ g1 (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact weakDerivLpL_ae_eq_contRep1DL 1 2 (by decide) e
  have hint_rep : ∫ τ in (0 : ℝ)..1, g1 (Set.projIcc (0 : ℝ) 1 zero_le_one τ) = 0 := by
    have hae' : ∀ᵐ τ, τ ∈ Set.uIoc (0 : ℝ) 1 →
        weakDerivLpL 1 2 (by decide) e τ = g1 (Set.projIcc (0 : ℝ) 1 zero_le_one τ) :=
      (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le zero_le_one])) hae_icc)
    rw [← intervalIntegral.integral_congr_ae hae', hint0]
  have hcont : ContinuousOn (fun τ ↦ g1 (Set.projIcc (0 : ℝ) 1 zero_le_one τ))
      (Set.Icc (0 : ℝ) 1) :=
    (g1.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨ξ, hξIoo, hξ0⟩ :=
    exists_mem_Ioo_eq_zero_of_integral_eq_zero (zero_lt_one : (0 : ℝ) < 1) hcont hint_rep
  have hξIcc : ξ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hξIoo
  rw [Set.projIcc_of_mem zero_le_one hξIcc] at hξ0
  let w : TauCeti.W1p volume unitIntervalOpen 2 := TauCeti.Wkp.firstOrder 0 (lineDerivStepL 1 e)
  have hw_zero : TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w ⟨ξ, hξIcc⟩ =
      0 := by
    dsimp only [w]
    rw [← contRep1DL_zero_succ 0 (lineDerivStepL 1 e) (by decide),
      ← contRep1DL_succ_succ 0 1 (by decide) e]
    exact hξ0
  have hle := norm_value_le_gradient_of_exists_zero w ⟨⟨ξ, hξIcc⟩, hw_zero⟩
  have hval : TauCeti.W1p.value w = weakDerivLpL 1 2 (by decide) e := by
    dsimp only [w]
    rw [TauCeti.Wkp.value_firstOrder, ← weakDerivLpL_zero 1 (lineDerivStepL 1 e),
      ← weakDerivLpL_succ_succ 0 1 (by decide) e]
  have hgrad : TauCeti.W1p.gradient w = weakDerivLpL 2 2 le_rfl e := by
    dsimp only [w]
    rw [← weakDerivLpL_one_succ 0 (lineDerivStepL 1 e) le_rfl,
      ← weakDerivLpL_succ_succ 1 1 le_rfl e]
  rwa [hval, hgrad] at hle

/-- Zero-endpoint `H^2(0, 1)` Poincaré bound: if `e(0) = e(1) = 0`, then
`‖e‖_{L^2(0, 1)} ≤ ‖e''‖_{L^2(0, 1)}`. -/
theorem norm_value_le_secondDeriv_of_admissible_zero
    (e : TauCeti.Wkp volume unitIntervalOpen 2 2) (he : e ∈ admissibleSet 2 (by decide) 0 0) :
    ‖TauCeti.Wkp.value 2 e‖ ≤ ‖weakDerivLpL 2 2 le_rfl e‖ :=
  (norm_value_le_deriv_of_admissible_zero (by decide) e he).trans
    (norm_deriv_le_secondDeriv_of_admissible_zero e he)

/-! ### 2. One-Dimensional Sobolev Interpolation Inequality on `(0, 1)` -/

private lemma add_rpow_le_two_rpow_mul {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q) :
    (A + B) ^ q ≤ (2 : ℝ) ^ q * (A ^ q + B ^ q) := by
  have hmax : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
  have h1 := Real.rpow_le_rpow (add_nonneg hA hB) hmax hq
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hA)] at h1
  have h2 : (max A B) ^ q ≤ A ^ q + B ^ q := by
    rcases le_total A B with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg hA q]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hB q]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma one_le_toReal_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)

private lemma ne_zero_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

private lemma integrableOn_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : MeasureTheory.Lp ℝ p (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact (Lp.memLp g).integrable Fact.out

private lemma integrableOn_abs_rpow_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : MeasureTheory.Lp ℝ p (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ |g x| ^ p.toReal) (Set.Ioo (0 : ℝ) 1) volume := by
  simpa only [IntegrableOn, Real.norm_eq_abs] using
    (Lp.memLp g).integrable_norm_rpow ne_zero_of_fact hp

private lemma integral_abs_rpow_le_of_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1)
    (g : MeasureTheory.Lp ℝ p (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (∫ y in Set.Ioo a b, |g y|) ^ p.toReal ≤
      (b - a) ^ (p.toReal - 1) * ∫ y in Set.Ioo a b, |g y| ^ p.toReal := by
  let q := p.toReal
  have hq1 : 1 ≤ q := one_le_toReal_of_fact hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let μab := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μab := Real.isFiniteMeasure_restrict_Ioo a b
  have hg_ab : MemLp (g : ℝ → ℝ) p μab := by
    simpa only [μab, Measure.restrict_restrict_of_subset hsub] using
      (Lp.memLp g).restrict (Set.Ioo a b)
  have hhold := MemLp.integral_norm_le_mul_eLpNorm (Fact.out : 1 ≤ p) hg_ab
  simp only [Real.norm_eq_abs, μab, Measure.restrict_apply_univ, Real.volume_Ioo] at hhold
  have hvol_pow : (ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)).toReal = (b - a) ^ (1 - 1 / q) := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have heLp_pow : ((eLpNorm (g : ℝ → ℝ) p μab).toReal) ^ q = ∫ y in Set.Ioo a b, |g y| ^ q := by
    have hr := Lp.integral_norm_rpow_eq_norm_rpow (ne_zero_of_fact (p := p)) hp (hg_ab.toLp g)
    rw [Lp.norm_toLp] at hr
    rw [← hr]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hg_ab.coeFn_toLp] with y hy
    rw [Real.norm_eq_abs, hy]
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hhold hq0.le
  rw [hvol_pow, Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _) ENNReal.toReal_nonneg,
    heLp_pow, ← Real.rpow_mul (sub_nonneg.mpr hab.le)] at hpow
  have hexp_eq : (1 - 1 / q) * q = q - 1 := by field_simp [hq0.ne']
  rwa [hexp_eq] at hpow

private lemma sobolev_interp_two_cell {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : TauCeti.Wkp volume unitIntervalOpen p 2) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1) :
    ∫ x in Set.Ioo a b, |weakDerivLpL 1 2 (by decide) u x| ^ p.toReal ≤
      (2 : ℝ) ^ p.toReal * (b - a) ^ p.toReal *
        (∫ τ in Set.Ioo a b, |weakDerivLpL 2 2 le_rfl u τ| ^ p.toReal) +
      (9 : ℝ) ^ p.toReal * (b - a) ^ (-p.toReal) *
        (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ p.toReal) := by
  let q := p.toReal
  have hq1 : 1 ≤ q := one_le_toReal_of_fact hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let ℓ := b - a
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← closure_Ioo hab.ne, ← closure_Ioo zero_ne_one]; exact closure_mono hsub
  let u₀ := contRep1DL 0 2 (by decide) u
  let u₁ := contRep1DL 1 2 (by decide) u
  let U₀ : ℝ → ℝ := fun t ↦ u₀ (Set.projIcc 0 1 zero_le_one t)
  let U₁ : ℝ → ℝ := fun t ↦ u₁ (Set.projIcc 0 1 zero_le_one t)
  let u₂ := weakDerivLpL 2 2 le_rfl u
  have hU₀_cont : Continuous U₀ := u₀.continuous.comp continuous_projIcc
  have hU₁_cont : Continuous U₁ := u₁.continuous.comp continuous_projIcc
  have hae₀ : (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] U₀ := by
    rw [← weakDerivLpL_zero 2 u]; exact weakDerivLpL_ae_eq_contRep1DL 0 2 (by decide) u
  have hae₁ : (weakDerivLpL 1 2 (by decide) u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      U₁ := weakDerivLpL_ae_eq_contRep1DL 1 2 (by decide) u
  have hu₂_int : IntegrableOn (u₂ : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := integrableOn_of_lp u₂
  have hI₀_eq : ∫ y in Set.Ioo a b, |U₀ y| = ∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae₀] with y hy
    rw [hy]
  have hpt : ∀ x ∈ Set.Icc a b,
      |U₁ x| ≤ (9 / (2 * ℓ ^ 2)) * (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y|) +
        ∫ τ in Set.Ioo a b, |u₂ τ| := fun x hx ↦ by
    have hstep : ∀ y₁ ∈ Set.Icc a (a + ℓ / 3),
        (2 * ℓ / 3) * |U₁ x| ≤ |U₀ (y₁ + 2 * ℓ / 3)| + |U₀ y₁| +
          (2 * ℓ / 3) * ∫ τ in Set.Ioo a b, |u₂ τ| := fun y₁ hy₁ ↦ by
      let y₂ := y₁ + 2 * ℓ / 3
      have hy₁Icc : y₁ ∈ Set.Icc a b := ⟨hy₁.1, by linarith [hy₁.2, hℓ]⟩
      have hy₂Icc : y₂ ∈ Set.Icc a b :=
        ⟨by dsimp only [y₂]; linarith [hy₁.1, hℓ], by dsimp only [y₂, ℓ]; linarith [hy₁.2]⟩
      have hx01 := hIcc_sub hx
      have hy₁01 := hIcc_sub hy₁Icc
      have hy₂01 := hIcc_sub hy₂Icc
      have hy₁₂ : y₁ ≤ y₂ := by dsimp only [y₂]; linarith [hℓ]
      have hftc1 : ∫ s in y₁..y₂, U₁ s = U₀ y₂ - U₀ y₁ := by
        have hae_sub : ∀ᵐ s, s ∈ Set.uIoc y₁ y₂ →
            U₁ s = weakDerivLpL 1 2 (by decide) u s := by
          have h1 : Set.uIoc y₁ y₂ ⊆ Set.Icc (0 : ℝ) 1 :=
            Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy₁01 hy₂01)
          have hae_icc : (weakDerivLpL 1 2 (by decide) u : ℝ → ℝ) =ᵐ[
              volume.restrict (Set.Icc (0 : ℝ) 1)] U₁ := by
            rw [← restrict_Ioo_eq_restrict_Icc]; exact hae₁
          exact (ae_restrict_iff' measurableSet_uIoc).mp
            (ae_restrict_of_ae_restrict_of_subset h1 hae_icc.symm)
        rw [intervalIntegral.integral_congr_ae hae_sub]
        have hsub1 := integral_weakDerivLpL_succ_eq_contRep1DL_sub 0 2 (by decide) u
          ⟨y₁, hy₁01⟩ ⟨y₂, hy₂01⟩
        simpa only [U₀, Set.projIcc_of_mem zero_le_one hy₁01,
          Set.projIcc_of_mem zero_le_one hy₂01] using hsub1
      have hdiff_id : (2 * ℓ / 3) * U₁ x =
          (U₀ y₂ - U₀ y₁) + ∫ s in y₁..y₂, (U₁ x - U₁ s) := by
        have hconst : ∫ _ in y₁..y₂, U₁ x = (2 * ℓ / 3) * U₁ x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; dsimp only [y₂]; ring
        have hsplit : ∫ s in y₁..y₂, (U₁ x - U₁ s) =
            (∫ _ in y₁..y₂, U₁ x) - ∫ s in y₁..y₂, U₁ s :=
          intervalIntegral.integral_sub intervalIntegrable_const
            (hU₁_cont.intervalIntegrable y₁ y₂)
        rw [hsplit, hconst, hftc1]; ring
      have hbound_s : ∀ s ∈ Set.uIcc y₁ y₂, |U₁ x - U₁ s| ≤ ∫ τ in Set.Ioo a b, |u₂ τ| :=
        fun s hs ↦ by
        rw [Set.uIcc_of_le hy₁₂] at hs
        have hsIcc : s ∈ Set.Icc a b := ⟨hy₁Icc.1.trans hs.1, hs.2.trans hy₂Icc.2⟩
        have hs01 := hIcc_sub hsIcc
        have hs_eq : U₁ x - U₁ s = ∫ τ in s..x, u₂ τ := by
          have hftc2 := integral_weakDerivLpL_succ_eq_contRep1DL_sub 1 2 (by decide) u
            ⟨s, hs01⟩ ⟨x, hx01⟩
          dsimp only [U₁, u₁, u₂]
          rw [Set.projIcc_of_mem zero_le_one hx01, Set.projIcc_of_mem zero_le_one hs01]
          exact hftc2.symm
        have hu₂_icc : IntegrableOn (fun τ ↦ |u₂ τ|) (Set.Icc a b) volume := by
          rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
          exact IntegrableOn.mono_set hu₂_int.norm hsub
        calc |U₁ x - U₁ s| = ‖∫ τ in s..x, u₂ τ‖ := by rw [hs_eq, Real.norm_eq_abs]
          _ ≤ ∫ τ in Set.uIoc s x, |u₂ τ| := by
              simpa only [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm_uIoc (f := u₂) (a := s) (b := x)
          _ ≤ ∫ τ in Set.Icc a b, |u₂ τ| :=
              setIntegral_mono_set hu₂_icc (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hsIcc hx)).eventuallySubset
          _ = ∫ τ in Set.Ioo a b, |u₂ τ| := integral_Icc_eq_integral_Ioo
      have hbound_int : |∫ s in y₁..y₂, (U₁ x - U₁ s)| ≤
          (2 * ℓ / 3) * ∫ τ in Set.Ioo a b, |u₂ τ| := by
        have hint_diff : IntervalIntegrable (fun s ↦ U₁ x - U₁ s) volume y₁ y₂ :=
          (continuous_const.sub hU₁_cont).intervalIntegrable y₁ y₂
        have h1 : |∫ s in y₁..y₂, (U₁ x - U₁ s)| ≤ ∫ s in y₁..y₂, |U₁ x - U₁ s| :=
          intervalIntegral.abs_integral_le_integral_abs hy₁₂
        have h2 := intervalIntegral.integral_mono_on hy₁₂ hint_diff.abs intervalIntegrable_const
          (fun s hs ↦ hbound_s s (Set.uIcc_of_le hy₁₂ ▸ hs))
        rw [intervalIntegral.integral_const, smul_eq_mul, show y₂ - y₁ = 2 * ℓ / 3 by
          dsimp only [y₂]; ring] at h2
        exact h1.trans h2
      have h0 : |U₀ y₂ - U₀ y₁| ≤ |U₀ y₂| + |U₀ y₁| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (U₀ y₂) (-U₀ y₁)
      have hlen_nn : 0 ≤ 2 * ℓ / 3 := by dsimp only [ℓ]; positivity
      calc (2 * ℓ / 3) * |U₁ x| = |(2 * ℓ / 3) * U₁ x| := by
            rw [abs_mul, abs_of_nonneg hlen_nn]
        _ = |(U₀ y₂ - U₀ y₁) + ∫ s in y₁..y₂, (U₁ x - U₁ s)| := by rw [hdiff_id]
        _ ≤ |U₀ y₂ - U₀ y₁| + |∫ s in y₁..y₂, (U₁ x - U₁ s)| := abs_add_le _ _
        _ ≤ (|U₀ y₂| + |U₀ y₁|) + (2 * ℓ / 3) * ∫ τ in Set.Ioo a b, |u₂ τ| :=
            add_le_add h0 hbound_int
    have ha_le : a ≤ a + ℓ / 3 := by linarith [hℓ]
    let C := ∫ τ in Set.Ioo a b, |u₂ τ|
    have hint_lhs : ∫ _ in a..(a + ℓ / 3), ((2 * ℓ / 3) * |U₁ x|) = (2 * ℓ ^ 2 / 9) * |U₁ x| := by
      rw [intervalIntegral.integral_const, smul_eq_mul, show a + ℓ / 3 - a = ℓ / 3 by ring]; ring
    have hint_rhs : ∫ y₁ in a..(a + ℓ / 3), (|U₀ (y₁ + 2 * ℓ / 3)| + |U₀ y₁| + (2 * ℓ / 3) * C) =
        (∫ y₁ in a..(a + ℓ / 3), |U₀ (y₁ + 2 * ℓ / 3)|) + (∫ y₁ in a..(a + ℓ / 3), |U₀ y₁|) +
          (2 * ℓ ^ 2 / 9) * C := by
      have hi1 : IntervalIntegrable (fun y₁ ↦ |U₀ (y₁ + 2 * ℓ / 3)|) volume a (a + ℓ / 3) :=
        ((hU₀_cont.comp (continuous_id.add continuous_const)).abs).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y₁ ↦ |U₀ y₁|) volume a (a + ℓ / 3) :=
        hU₀_cont.abs.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
        show a + ℓ / 3 - a = ℓ / 3 by ring]
      ring
    have hshift : ∫ y₁ in a..(a + ℓ / 3), |U₀ (y₁ + 2 * ℓ / 3)| =
        ∫ y in (a + 2 * ℓ / 3)..b, |U₀ y| := by
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ |U₀ y|) (2 * ℓ / 3),
        show a + ℓ / 3 + 2 * ℓ / 3 = b by dsimp only [ℓ]; ring]
    have hsum_cells : (∫ y in (a + 2 * ℓ / 3)..b, |U₀ y|) + (∫ y in a..(a + ℓ / 3), |U₀ y|) ≤
        ∫ y in Set.Ioo a b, |U₀ y| := by
      have h1 : IntervalIntegrable (fun y ↦ |U₀ y|) volume a (a + ℓ / 3) :=
        hU₀_cont.abs.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun y ↦ |U₀ y|) volume (a + ℓ / 3) (a + 2 * ℓ / 3) :=
        hU₀_cont.abs.intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun y ↦ |U₀ y|) volume (a + 2 * ℓ / 3) b :=
        hU₀_cont.abs.intervalIntegrable _ _
      have hmid_nn : 0 ≤ ∫ y in (a + ℓ / 3)..(a + 2 * ℓ / 3), |U₀ y| :=
        intervalIntegral.integral_nonneg (by linarith [hℓ]) fun _ _ ↦ abs_nonneg _
      have hfull : (∫ y in a..(a + ℓ / 3), |U₀ y|) +
          (∫ y in (a + ℓ / 3)..(a + 2 * ℓ / 3), |U₀ y|) +
          (∫ y in (a + 2 * ℓ / 3)..b, |U₀ y|) = ∫ y in a..b, |U₀ y| := by
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hfull
      linarith
    have hint_mono : ∫ _ in a..(a + ℓ / 3), ((2 * ℓ / 3) * |U₁ x|) ≤
        ∫ y₁ in a..(a + ℓ / 3), (|U₀ (y₁ + 2 * ℓ / 3)| + |U₀ y₁| + (2 * ℓ / 3) * C) :=
      intervalIntegral.integral_mono_on ha_le (intervalIntegrable_const (μ := volume))
        ((((hU₀_cont.comp (continuous_id.add continuous_const)).abs.add hU₀_cont.abs).add
          continuous_const).intervalIntegrable _ _)
        fun y₁ hy₁ ↦ hstep y₁ hy₁
    rw [hint_lhs, hint_rhs, hshift] at hint_mono
    have hcomb : (2 * ℓ ^ 2 / 9) * |U₁ x| ≤
        (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y|) + (2 * ℓ ^ 2 / 9) * C := by
      rw [← hI₀_eq]; linarith
    have hpos_coeff : 0 < 2 * ℓ ^ 2 / 9 := by positivity
    calc |U₁ x| = (2 * ℓ ^ 2 / 9) * |U₁ x| / (2 * ℓ ^ 2 / 9) := by field_simp [hpos_coeff.ne']
      _ ≤ ((∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y|) + (2 * ℓ ^ 2 / 9) * C) /
          (2 * ℓ ^ 2 / 9) := div_le_div_of_nonneg_right hcomb hpos_coeff.le
      _ = (9 / (2 * ℓ ^ 2)) * (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y|) + C := by
          field_simp [hpos_coeff.ne']
  have hpt_q : ∀ x ∈ Set.Ioo a b,
      |U₁ x| ^ q ≤ (2 : ℝ) ^ q * ℓ ^ (q - 1) * (∫ τ in Set.Ioo a b, |u₂ τ| ^ q) +
        (9 : ℝ) ^ q * ℓ ^ (-q - 1) * (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q) :=
    fun x hx ↦ by
    let I0 := ∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y|
    let I2 := ∫ τ in Set.Ioo a b, |u₂ τ|
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ abs_nonneg _
    have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ abs_nonneg _
    have hpow := Real.rpow_le_rpow (abs_nonneg _) (hpt x (Set.Ioo_subset_Icc_self hx)) hq0.le
    have hrhs :=
      add_rpow_le_two_rpow_mul (show 0 ≤ 9 / (2 * ℓ ^ 2) * I0 by positivity) hI2_nn hq0.le
    have hI0_q := integral_abs_rpow_le_of_Ioo hp hab hsub (TauCeti.Wkp.value 2 u)
    have hI2_q := integral_abs_rpow_le_of_Ioo hp hab hsub u₂
    have hcoeff0 : (2 : ℝ) ^ q * ((9 / (2 * ℓ ^ 2)) * I0) ^ q ≤
        (9 : ℝ) ^ q * ℓ ^ (-q - 1) * (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q) := by
      rw [Real.mul_rpow (by positivity) hI0_nn, ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity),
        show (2 : ℝ) * (9 / (2 * ℓ ^ 2)) = 9 * ℓ ^ (-2 : ℝ) by
          rw [Real.rpow_neg hℓ.le, Real.rpow_two]; field_simp [hℓ.ne'],
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hℓ.le _), ← Real.rpow_mul hℓ.le]
      calc (9 : ℝ) ^ q * ℓ ^ (-2 * q) * I0 ^ q
          ≤ (9 : ℝ) ^ q * ℓ ^ (-2 * q) * (ℓ ^ (q - 1) *
              ∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q) :=
            mul_le_mul_of_nonneg_left hI0_q (by positivity)
        _ = (9 : ℝ) ^ q * (ℓ ^ (-2 * q) * ℓ ^ (q - 1)) *
              ∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q := by ring
        _ = (9 : ℝ) ^ q * ℓ ^ (-q - 1) *
              ∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q := by
            rw [← Real.rpow_add hℓ, show -2 * q + (q - 1) = -q - 1 by ring]
    have hcoeff2 : (2 : ℝ) ^ q * I2 ^ q ≤
        (2 : ℝ) ^ q * ℓ ^ (q - 1) * (∫ τ in Set.Ioo a b, |u₂ τ| ^ q) :=
      (mul_le_mul_of_nonneg_left hI2_q (by positivity)).trans_eq (by ring)
    linarith [hpow.trans hrhs, hcoeff0, hcoeff2]
  have heq_lhs : ∫ x in Set.Ioo a b, |weakDerivLpL 1 2 (by decide) u x| ^ q =
      ∫ x in Set.Ioo a b, |U₁ x| ^ q :=
    MeasureTheory.integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hsub hae₁).mono fun _ hx ↦ congrArg (|·| ^ q) hx)
  have hint_U1 : IntegrableOn (fun x ↦ |U₁ x| ^ q) (Set.Ioo a b) volume :=
    (integrableOn_abs_rpow_of_lp hp (weakDerivLpL 1 2 (by decide) u)).mono_set hsub |>.congr
      ((ae_restrict_of_ae_restrict_of_subset hsub hae₁).mono fun _ hx ↦ congrArg (|·| ^ q) hx)
  have hmono := setIntegral_mono_on hint_U1 (integrableOn_const measure_Ioo_lt_top.ne)
    measurableSet_Ioo hpt_q
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le, ← heq_lhs] at hmono
  have hl1 : ℓ * ((2 : ℝ) ^ q * ℓ ^ (q - 1)) = (2 : ℝ) ^ q * ℓ ^ q := by
    calc ℓ * ((2 : ℝ) ^ q * ℓ ^ (q - 1))
        = (2 : ℝ) ^ q * (ℓ ^ (1 : ℝ) * ℓ ^ (q - 1)) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ q * ℓ ^ q := by rw [← Real.rpow_add hℓ, show (1 : ℝ) + (q - 1) = q by ring]
  have hl0 : ℓ * ((9 : ℝ) ^ q * ℓ ^ (-q - 1)) = (9 : ℝ) ^ q * ℓ ^ (-q) := by
    calc ℓ * ((9 : ℝ) ^ q * ℓ ^ (-q - 1))
        = (9 : ℝ) ^ q * (ℓ ^ (1 : ℝ) * ℓ ^ (-q - 1)) := by rw [Real.rpow_one]; ring
      _ = (9 : ℝ) ^ q * ℓ ^ (-q) := by
          rw [← Real.rpow_add hℓ, show (1 : ℝ) + (-q - 1) = -q by ring]
  calc ∫ x in Set.Ioo a b, |weakDerivLpL 1 2 (by decide) u x| ^ q
      ≤ (ℓ * ((2 : ℝ) ^ q * ℓ ^ (q - 1))) * (∫ τ in Set.Ioo a b, |u₂ τ| ^ q) +
          (ℓ * ((9 : ℝ) ^ q * ℓ ^ (-q - 1))) *
            (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q) := by linarith
    _ = (2 : ℝ) ^ q * ℓ ^ q * (∫ τ in Set.Ioo a b, |u₂ τ| ^ q) +
          (9 : ℝ) ^ q * ℓ ^ (-q) * (∫ y in Set.Ioo a b, |TauCeti.Wkp.value 2 u y| ^ q) := by
        rw [hl1, hl0]

private lemma sobolev_interpolation_wkp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (u : TauCeti.Wkp volume unitIntervalOpen p 2),
      ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL 1 2 (by decide) u t| ^ p.toReal ≤
        K * ε * (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL 2 2 le_rfl u t| ^ p.toReal) +
          K * ε⁻¹ * (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value 2 u t| ^ p.toReal) := by
  let q := p.toReal
  have hq1 : 1 ≤ q := one_le_toReal_of_fact hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let K := max ((2 : ℝ) ^ q / ε₀) ((18 : ℝ) ^ q * ε₀)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {ε} hε hε_le u ↦ ?_⟩
  let x_val := (ε₀ / ε) ^ (1 / q)
  have hx_ge_one : 1 ≤ x_val := Real.one_le_rpow ((one_le_div hε).mpr hε_le) (by positivity)
  let R : ℕ := max 1 ⌈x_val⌉₊
  have hR_ge_one : 1 ≤ R := le_max_left 1 _
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge_one
  have hR_ge_x : x_val ≤ (R : ℝ) := (Nat.le_ceil x_val).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hR_le_two_x : (R : ℝ) ≤ 2 * x_val := by
    have hceil_ge_one : 1 ≤ ⌈x_val⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have : x_val ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
    rw [show R = ⌈x_val⌉₊ from max_eq_right hceil_ge_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x_val by positivity)]
  have hinv_R_q : (coarseMesh R) ^ q ≤ ε / ε₀ := by
    rw [coarseMesh_def, one_div, ← Real.rpow_neg_one (R : ℝ), ← Real.rpow_mul hR_pos.le,
      show (-1 : ℝ) * q = -q by ring]
    have hpos_x : 0 < x_val := by positivity
    have h1 : (R : ℝ) ^ (-q) ≤ x_val ^ (-q) := by
      rw [Real.rpow_neg hR_pos.le, Real.rpow_neg hpos_x.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos_x q) (Real.rpow_le_rpow hpos_x.le hR_ge_x hq0.le)
    have h2 : x_val ^ (-q) = ε / ε₀ := by
      dsimp only [x_val]
      rw [← Real.rpow_mul (by positivity), show (1 / q) * (-q) = (-1 : ℝ) by field_simp [hq0.ne'],
        Real.rpow_neg_one, inv_div]
    exact h1.trans_eq h2
  have hR_q : (coarseMesh R) ^ (-q) ≤ (2 : ℝ) ^ q * ε₀ * ε⁻¹ := by
    rw [coarseMesh_def, one_div, ← Real.rpow_neg_one (R : ℝ), ← Real.rpow_mul hR_pos.le,
      show (-1 : ℝ) * -q = q by ring]
    have h1 := Real.rpow_le_rpow hR_pos.le hR_le_two_x hq0.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have h2 : x_val ^ q = ε₀ / ε := by
      dsimp only [x_val]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
    rw [h2, div_eq_mul_inv] at h1
    linarith
  have hcell_bound : ∀ i : Fin R,
      ∫ x in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
        |weakDerivLpL 1 2 (by decide) u x| ^ q ≤
        (2 : ℝ) ^ q * (coarseMesh R) ^ q *
          (∫ τ in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
            |weakDerivLpL 2 2 le_rfl u τ| ^ q) +
        (9 : ℝ) ^ q * (coarseMesh R) ^ (-q) *
          (∫ y in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
            |TauCeti.Wkp.value 2 u y| ^ q) := fun i ↦ by
    have h := sobolev_interp_two_cell hp u (coarseGrid_lt_succ hR_ge_one i.val)
      (Ioo_coarseGrid_subset R i)
    rwa [coarseGrid_succ_sub] at h
  rw [setIntegral_Ioo_eq_sum_coarseGrid hR_ge_one
      (integrableOn_abs_rpow_of_lp hp (weakDerivLpL 1 2 (by decide) u)),
    setIntegral_Ioo_eq_sum_coarseGrid hR_ge_one
      (integrableOn_abs_rpow_of_lp hp (weakDerivLpL 2 2 le_rfl u)),
    setIntegral_Ioo_eq_sum_coarseGrid hR_ge_one
      (integrableOn_abs_rpow_of_lp hp (TauCeti.Wkp.value 2 u))]
  have hsum_le : ∑ i : Fin R, ∫ x in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
        |weakDerivLpL 1 2 (by decide) u x| ^ q ≤
      (2 : ℝ) ^ q * (coarseMesh R) ^ q *
        (∑ i : Fin R, ∫ τ in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
          |weakDerivLpL 2 2 le_rfl u τ| ^ q) +
      (9 : ℝ) ^ q * (coarseMesh R) ^ (-q) *
        (∑ i : Fin R, ∫ y in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
          |TauCeti.Wkp.value 2 u y| ^ q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcell_bound i
  have hsum2_nn : 0 ≤ ∑ i : Fin R,
      ∫ τ in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
        |weakDerivLpL 2 2 le_rfl u τ| ^ q :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum0_nn : 0 ≤ ∑ i : Fin R,
      ∫ y in Set.Ioo (coarseGrid R i.val) (coarseGrid R (i.val + 1)),
        |TauCeti.Wkp.value 2 u y| ^ q :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc2 : (2 : ℝ) ^ q * (coarseMesh R) ^ q ≤ K * ε := by
    calc (2 : ℝ) ^ q * (coarseMesh R) ^ q ≤ (2 : ℝ) ^ q * (ε / ε₀) :=
          mul_le_mul_of_nonneg_left hinv_R_q (by positivity)
      _ = ((2 : ℝ) ^ q / ε₀) * ε := by ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  have hc0 : (9 : ℝ) ^ q * (coarseMesh R) ^ (-q) ≤ K * ε⁻¹ := by
    calc (9 : ℝ) ^ q * (coarseMesh R) ^ (-q)
        ≤ (9 : ℝ) ^ q * ((2 : ℝ) ^ q * ε₀ * ε⁻¹) :=
          mul_le_mul_of_nonneg_left hR_q (by positivity)
      _ = ((9 : ℝ) ^ q * (2 : ℝ) ^ q * ε₀) * ε⁻¹ := by ring
      _ = ((18 : ℝ) ^ q * ε₀) * ε⁻¹ := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num), show (9 : ℝ) * 2 = 18 by norm_num]
      _ ≤ K * ε⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hε.le)
  exact hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_right hc2 hsum2_nn)
    (mul_le_mul_of_nonneg_right hc0 hsum0_nn))

private lemma sobolev_interpolation_wkp_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {ε₀ : ℝ}, 0 < ε₀ →
      ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (hjm : j < m) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ (f : TauCeti.Wkp volume unitIntervalOpen p m),
        ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL j m hjm.le f t| ^ p.toReal ≤
          K * ε * (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL m m le_rfl f t| ^ p.toReal) +
            K * ε ^ (-(j : ℝ) / ((m : ℝ) - (j : ℝ))) *
              (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value m f t| ^ p.toReal)
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, _, _ => by
    refine ⟨1, zero_lt_one, fun j hjm {ε} hε _ f ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [weakDerivLpL_zero]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, mul_one]
    have hnn : 0 ≤ ε * (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL 1 1 le_rfl f t| ^ p.toReal) :=
      mul_nonneg hε.le (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  | 2, _, ε₀, hε₀ => by
    obtain ⟨K₂, _, hK₂⟩ := sobolev_interpolation_wkp_two hp hε₀
    refine ⟨max 1 K₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j hjm {ε} hε hε_le f ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [weakDerivLpL_zero]
      simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
      have hnn : 0 ≤ max 1 K₂ * ε *
          (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL 2 2 le_rfl f t| ^ p.toReal) :=
        mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hε.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have h1 : 1 * (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value 2 f t| ^ p.toReal) ≤
          max 1 K₂ * (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value 2 f t| ^ p.toReal) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      linarith
    · have h := hK₂ hε hε_le f
      have hexp : -((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      have hI2_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL 2 2 le_rfl f t| ^ p.toReal :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hI0_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value 2 f t| ^ p.toReal :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hle1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K₂) hε.le) hI2_nn
      have hle2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K₂) (inv_nonneg.mpr hε.le)) hI0_nn
      linarith
  | m + 3, _, ε₀, hε₀ => by
    set n := m + 2
    have hn_ge2 : 2 ≤ n := by omega
    obtain ⟨K₂, hK₂_pos, hK₂⟩ := sobolev_interpolation_wkp_two hp hε₀
    obtain ⟨Kn, hKn_pos, hKn⟩ := sobolev_interpolation_wkp_aux hp n (by omega) hε₀
    let C := max 1 (2 * K₂ * Kn)
    have hC_ge1 : 1 ≤ C := le_max_left _ _
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
    let K_top := max (2 * K₂) (2 * K₂ * Kn * C ^ ((n : ℝ) - 1))
    have hK_top_pos : 0 < K_top := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have htop : ∀ {η : ℝ}, 0 < η → η ≤ ε₀ →
        ∀ (f : TauCeti.Wkp volume unitIntervalOpen p (n + 1)),
        ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL n (n + 1) (Nat.le_succ n) f t| ^ p.toReal ≤
          K_top * η *
            (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal) +
          K_top * η ^ (-(n : ℝ)) *
            (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value (n + 1) f t| ^ p.toReal) := by
      intro η hη hη_le f
      let u := wkpCastL (by omega : (n + 1) - (n - 1) = 2)
        (iteratedWeakDerivWkpL (n - 1) (n + 1) (by omega) f)
      have h1_u : weakDerivLpL 1 2 (by decide) u = weakDerivLpL n (n + 1) (Nat.le_succ n) f := by
        dsimp only [u]
        rw [weakDerivLpL_wkpCastL 1 (by omega : (n + 1) - (n - 1) = 2) (by omega) (by decide),
          weakDerivLpL_iteratedWeakDerivWkpL 1 (n - 1) (n + 1) (by omega) (by omega) (by omega)]
        exact weakDerivLpL_eq_of_eq (by omega) _ _ f
      have h2_u : weakDerivLpL 2 2 le_rfl u = weakDerivLpL (n + 1) (n + 1) le_rfl f := by
        dsimp only [u]
        rw [weakDerivLpL_wkpCastL 2 (by omega : (n + 1) - (n - 1) = 2) (by omega) le_rfl,
          weakDerivLpL_iteratedWeakDerivWkpL 2 (n - 1) (n + 1) (by omega) (by omega) (by omega)]
        exact weakDerivLpL_eq_of_eq (by omega) _ _ f
      have h0_u : TauCeti.Wkp.value 2 u =
          weakDerivLpL (n - 1) n (Nat.sub_le n 1) (TauCeti.Wkp.lowerOrder n f) := by
        dsimp only [u]
        rw [← weakDerivLpL_zero 2,
          weakDerivLpL_wkpCastL 0 (by omega : (n + 1) - (n - 1) = 2) (by omega) (by decide),
          weakDerivLpL_iteratedWeakDerivWkpL 0 (n - 1) (n + 1) (by omega) (by omega) (by omega),
          weakDerivLpL_eq_of_eq (Nat.zero_add (n - 1)) (by omega) (by omega) f,
          weakDerivLpL_lowerOrder (n - 1) n (Nat.sub_le n 1) (by omega)]
      have hbound_u := hK₂ hη hη_le u
      rw [h1_u, h2_u, h0_u] at hbound_u
      have hδ2_pos : 0 < η / C := div_pos hη hC_pos
      have hδ2_le : η / C ≤ ε₀ := (div_le_self hη.le hC_ge1).trans hη_le
      have hbound_n := hKn (n - 1) (by omega) hδ2_pos hδ2_le (TauCeti.Wkp.lowerOrder n f)
      rw [← weakDerivLpL_lowerOrder n n le_rfl (Nat.le_succ n) f,
        ← TauCeti.Wkp.value_succ n f] at hbound_n
      have hexp_n : -((n - 1 : ℕ) : ℝ) / ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = -((n : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
        rw [this, div_one]
      rw [hexp_n] at hbound_n
      let In := ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL n (n + 1) (Nat.le_succ n) f t| ^ p.toReal
      let Inp1 :=
        ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal
      let I0 := ∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value (n + 1) f t| ^ p.toReal
      have hcomb : In ≤ K₂ * η * Inp1 +
          K₂ * η⁻¹ * (Kn * (η / C) * In + Kn * (η / C) ^ (-((n : ℝ) - 1)) * I0) :=
        hbound_u.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hbound_n (show 0 ≤ K₂ * η⁻¹ by positivity)))
      have hIn_coeff : K₂ * η⁻¹ * (Kn * (η / C)) ≤ 1 / 2 := by
        calc K₂ * η⁻¹ * (Kn * (η / C)) = (K₂ * Kn) / C := by field_simp [hη.ne', hC_pos.ne']
          _ ≤ (K₂ * Kn) / (2 * K₂ * Kn) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
          _ = 1 / 2 := by field_simp [hK₂_pos.ne', hKn_pos.ne']
      have hI0_coeff : K₂ * η⁻¹ * (Kn * (η / C) ^ (-((n : ℝ) - 1))) =
          (K₂ * Kn * C ^ ((n : ℝ) - 1)) * η ^ (-(n : ℝ)) := by
        have hn_eq : η ^ (-(n : ℝ)) = η⁻¹ * (η ^ ((n : ℝ) - 1))⁻¹ := by
          conv_lhs =>
            rw [Real.rpow_neg hη.le, show (n : ℝ) = 1 + ((n : ℝ) - 1) by ring,
              Real.rpow_add hη, Real.rpow_one, mul_inv]
        rw [Real.div_rpow hη.le hC_pos.le, Real.rpow_neg hη.le, Real.rpow_neg hC_pos.le,
          div_inv_eq_mul, hn_eq]
        ring
      have hIn_nn : 0 ≤ In := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hstep1 : In ≤ K₂ * η * Inp1 + (1 / 2) * In +
          (K₂ * Kn * C ^ ((n : ℝ) - 1)) * η ^ (-(n : ℝ)) * I0 := by
        have hmul1 : K₂ * η⁻¹ * (Kn * (η / C)) * In ≤ (1 / 2) * In :=
          mul_le_mul_of_nonneg_right hIn_coeff hIn_nn
        calc In ≤ K₂ * η * Inp1 + K₂ * η⁻¹ * (Kn * (η / C)) * In +
              K₂ * η⁻¹ * (Kn * (η / C) ^ (-((n : ℝ) - 1))) * I0 := by linarith
          _ ≤ K₂ * η * Inp1 + (1 / 2) * In +
              (K₂ * Kn * C ^ ((n : ℝ) - 1)) * η ^ (-(n : ℝ)) * I0 := by
            rw [hI0_coeff]; linarith
      have hInp1_nn : 0 ≤ Inp1 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hstep2 : In ≤ 2 * K₂ * η * Inp1 +
          (2 * K₂ * Kn * C ^ ((n : ℝ) - 1)) * η ^ (-(n : ℝ)) * I0 := by linarith
      calc In ≤ 2 * K₂ * η * Inp1 + (2 * K₂ * Kn * C ^ ((n : ℝ) - 1)) * η ^ (-(n : ℝ)) * I0 :=
            hstep2
        _ ≤ K_top * η * Inp1 + K_top * η ^ (-(n : ℝ)) * I0 := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
    have hexists_j : ∀ j : Fin (n + 1), ∃ Kj : ℝ, 0 < Kj ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ (f : TauCeti.Wkp volume unitIntervalOpen p (n + 1)),
        ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL j.val (n + 1) j.isLt.le f t| ^ p.toReal ≤
          Kj * ε *
            (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal) +
          Kj * ε ^ (-(j.val : ℝ) / (((n + 1 : ℕ) : ℝ) - (j.val : ℝ))) *
            (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value (n + 1) f t| ^ p.toReal) := by
      intro ⟨j, hj⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · refine ⟨1, zero_lt_one, fun {ε} hε _ f ↦ ?_⟩
        rw [weakDerivLpL_zero]
        simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, mul_one]
        have hnn : 0 ≤ ε *
            (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal) :=
          mul_nonneg hε.le (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        linarith
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
        · refine ⟨K_top, hK_top_pos, fun {ε} hε hε_le f ↦ ?_⟩
          have hexp : -((n : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - (n : ℝ)) = -(n : ℝ) := by
            push_cast; rw [show (n : ℝ) + 1 - n = 1 by ring, div_one]
          rw [hexp]
          exact htop hε hε_le f
        · have hn_sub_j : (0 : ℝ) < (n : ℝ) - j := by
            have : (j : ℝ) < n := Nat.cast_lt.mpr hj_lt
            linarith
          have hn1_sub_j : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - j := by push_cast; linarith
          let α : ℝ := ((n : ℝ) - j) / (((n + 1 : ℕ) : ℝ) - j)
          let β : ℝ := 1 / (((n + 1 : ℕ) : ℝ) - j)
          have hα_pos : 0 < α := div_pos hn_sub_j hn1_sub_j
          have hβ_pos : 0 < β := div_pos zero_lt_one hn1_sub_j
          have hαβ : α + β = 1 := by
            dsimp only [α, β]; rw [← add_div]
            have : (n : ℝ) - j + 1 = ((n + 1 : ℕ) : ℝ) - j := by push_cast; ring
            rw [this, div_self hn1_sub_j.ne']
          let e₁ : ℝ := 1 - (n : ℝ) + (j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)
          let e₂ : ℝ := -(j : ℝ) / ((n : ℝ) - j) + (j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)
          let Kj := max (Kn * K_top * ε₀) (Kn * K_top * ε₀ ^ e₁ + Kn * ε₀ ^ e₂)
          refine ⟨Kj, lt_of_lt_of_le (by positivity) (le_max_left _ _),
            fun {ε} hε hε_le f ↦ ?_⟩
          let t := ε / ε₀
          have ht_pos : 0 < t := div_pos hε hε₀
          have ht_le : t ≤ 1 := (div_le_one hε₀).mpr hε_le
          let δ := ε₀ * t ^ α
          let η := ε₀ * t ^ β
          have hδ_pos : 0 < δ := by positivity
          have hδ_le : δ ≤ ε₀ :=
            mul_le_of_le_one_right hε₀.le (Real.rpow_le_one ht_pos.le ht_le hα_pos.le)
          have hη_pos : 0 < η := by positivity
          have hη_le : η ≤ ε₀ :=
            mul_le_of_le_one_right hε₀.le (Real.rpow_le_one ht_pos.le ht_le hβ_pos.le)
          have hbn := hKn j hj_lt hδ_pos hδ_le (TauCeti.Wkp.lowerOrder n f)
          have hbt := htop hη_pos hη_le f
          rw [← weakDerivLpL_lowerOrder j n hj_lt.le (Nat.le_succ_of_le hj_lt.le) f,
            ← weakDerivLpL_lowerOrder n n le_rfl (Nat.le_succ n) f,
            ← TauCeti.Wkp.value_succ n f] at hbn
          let Inp1 :=
            ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal
          let I0 := ∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value (n + 1) f t| ^ p.toReal
          have hInp1_nn : 0 ≤ Inp1 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          have hcomb := hbn.trans (add_le_add
            (mul_le_mul_of_nonneg_left hbt (show 0 ≤ Kn * δ by positivity)) le_rfl)
          have hδη : δ * η = ε₀ * ε := by
            calc δ * η = ε₀ ^ 2 * (t ^ α * t ^ β) := by dsimp only [δ, η]; ring
              _ = ε₀ ^ 2 * t ^ (α + β) := by rw [← Real.rpow_add ht_pos]
              _ = ε₀ ^ 2 * (ε / ε₀) := by rw [hαβ, Real.rpow_one]
              _ = ε₀ * ε := by field_simp [hε₀.ne']
          have hpow_n : α - (n : ℝ) * β = -(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j) := by
            dsimp only [α, β]; ring
          have hpow_j : α * (-(j : ℝ) / ((n : ℝ) - j)) =
              -(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j) := by
            dsimp only [α]; field_simp [hn_sub_j.ne', hn1_sub_j.ne']
          have ht_split : t ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) =
              ε₀ ^ ((j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) *
                ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by
            dsimp only [t]
            rw [Real.div_rpow hε.le hε₀.le, div_eq_mul_inv, ← Real.rpow_neg hε₀.le,
              show -(-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) =
                (j : ℝ) / (((n + 1 : ℕ) : ℝ) - j) by ring]
            ring
          have hc_δη : Kn * δ * (K_top * η) ≤ Kj * ε := by
            calc Kn * δ * (K_top * η) = (Kn * K_top) * (δ * η) := by ring
              _ = (Kn * K_top * ε₀) * ε := by rw [hδη]; ring
              _ ≤ Kj * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
          have hδ_ηn : δ * η ^ (-(n : ℝ)) =
              ε₀ ^ e₁ * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by
            dsimp only [δ, η]
            rw [Real.mul_rpow hε₀.le (Real.rpow_nonneg ht_pos.le _),
              ← Real.rpow_mul ht_pos.le, show β * -(n : ℝ) = -((n : ℝ) * β) by ring]
            calc ε₀ * t ^ α * (ε₀ ^ (-(n : ℝ)) * t ^ (-((n : ℝ) * β)))
                = (ε₀ ^ (1 : ℝ) * ε₀ ^ (-(n : ℝ))) * (t ^ α * t ^ (-((n : ℝ) * β))) := by
                    rw [Real.rpow_one]; ring
              _ = ε₀ ^ (1 - (n : ℝ)) * t ^ (α - (n : ℝ) * β) := by
                    rw [← Real.rpow_add hε₀, ← Real.rpow_add ht_pos]
                    simp only [sub_eq_add_neg]
              _ = ε₀ ^ (1 - (n : ℝ)) *
                    (ε₀ ^ ((j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) *
                      ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j))) := by rw [hpow_n, ht_split]
              _ = (ε₀ ^ (1 - (n : ℝ)) * ε₀ ^ ((j : ℝ) / (((n + 1 : ℕ) : ℝ) - j))) *
                    ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by ring
              _ = ε₀ ^ e₁ * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by
                    rw [← Real.rpow_add hε₀]
          have hδ_j : δ ^ (-(j : ℝ) / ((n : ℝ) - j)) =
              ε₀ ^ e₂ * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by
            dsimp only [δ]
            rw [Real.mul_rpow hε₀.le (Real.rpow_nonneg ht_pos.le _),
              ← Real.rpow_mul ht_pos.le, hpow_j, ht_split, ← mul_assoc, ← Real.rpow_add hε₀]
          have hc_0 : Kn * δ * (K_top * η ^ (-(n : ℝ))) +
              Kn * δ ^ (-(j : ℝ) / ((n : ℝ) - j)) ≤
              Kj * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by
            rw [show Kn * δ * (K_top * η ^ (-(n : ℝ))) = Kn * K_top * (δ * η ^ (-(n : ℝ))) by
              ring, hδ_ηn, hδ_j]
            calc Kn * K_top * (ε₀ ^ e₁ * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j))) +
                  Kn * (ε₀ ^ e₂ * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)))
                = (Kn * K_top * ε₀ ^ e₁ + Kn * ε₀ ^ e₂) *
                    ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) := by ring
              _ ≤ Kj * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j)) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)
          calc ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL j (n + 1) hj.le f t| ^ p.toReal
              ≤ (Kn * δ * (K_top * η)) * Inp1 +
                  (Kn * δ * (K_top * η ^ (-(n : ℝ))) +
                    Kn * δ ^ (-(j : ℝ) / ((n : ℝ) - j))) * I0 := by linarith
            _ ≤ (Kj * ε) * Inp1 +
                  (Kj * ε ^ (-(j : ℝ) / (((n + 1 : ℕ) : ℝ) - j))) * I0 :=
                add_le_add (mul_le_mul_of_nonneg_right hc_δη hInp1_nn)
                  (mul_le_mul_of_nonneg_right hc_0 hI0_nn)
    choose K_of hK_pos hK_spec using hexists_j
    let K := ∑ i : Fin (n + 1), K_of i
    refine ⟨K, Finset.sum_pos (fun i _ ↦ hK_pos i) Finset.univ_nonempty,
      fun j hjm {ε} hε hε_le f ↦ ?_⟩
    let ji : Fin (n + 1) := ⟨j, hjm⟩
    have hKj_le : K_of ji ≤ K :=
      Finset.single_le_sum (fun i _ ↦ (hK_pos i).le) (Finset.mem_univ ji)
    have hspec := hK_spec ji hε hε_le f
    have hInp1_nn : 0 ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL (n + 1) (n + 1) le_rfl f t| ^ p.toReal :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hI0_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value (n + 1) f t| ^ p.toReal :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hterm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKj_le hε.le) hInp1_nn
    have hterm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKj_le
        (Real.rpow_nonneg hε.le (-(ji.val : ℝ) / (((n + 1 : ℕ) : ℝ) - (ji.val : ℝ))))) hI0_nn
    have hres := hspec.trans (add_le_add hterm1 hterm2)
    simpa only [ji, n] using hres

/-- One-dimensional Sobolev interpolation inequality on `(0, 1)` for `1 ≤ p < ∞` and `1 ≤ m`. -/
theorem sobolev_interpolation_wkp_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (hjm : j < m) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (f : TauCeti.Wkp volume unitIntervalOpen p m),
      ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL j m hjm.le f t| ^ p.toReal ≤
        K * ε * (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL m m le_rfl f t| ^ p.toReal) +
          K * ε ^ (-(j : ℝ) / ((m : ℝ) - (j : ℝ))) *
            (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value m f t| ^ p.toReal) :=
  sobolev_interpolation_wkp_aux hp m hm hε₀

/-- Real-exponent form of the one-dimensional Sobolev interpolation inequality on `(0, 1)`. -/
theorem sobolev_interpolation_wkp_real (p : ℝ) (hp : 1 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (hjm : j < m) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (f : TauCeti.Wkp volume unitIntervalOpen (ENNReal.ofReal p) m),
      ∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL j m hjm.le f t| ^ p ≤
        K * ε * (∫ t in Set.Ioo (0 : ℝ) 1, |weakDerivLpL m m le_rfl f t| ^ p) +
          K * ε ^ (-(j : ℝ) / ((m : ℝ) - (j : ℝ))) *
            (∫ t in Set.Ioo (0 : ℝ) 1, |TauCeti.Wkp.value m f t| ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  obtain ⟨K, hK_pos, hK⟩ := @sobolev_interpolation_wkp_Ioo (ENNReal.ofReal p) hfact
    ENNReal.ofReal_ne_top m hm ε₀ hε₀
  refine ⟨K, hK_pos, fun j hjm {ε} hε hε_le f ↦ ?_⟩
  simpa only [htoReal] using hK j hjm hε hε_le f

/-- Hilbert-Sobolev (`p = 2`) norm-squared specialization of the one-dimensional interpolation
inequality on `(0, 1)`. -/
theorem sobolev_interpolation_wkp_l2_sq {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (hjm : j < k) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (f : TauCeti.Wkp volume unitIntervalOpen 2 k),
      ‖weakDerivLpL j k hjm.le f‖ ^ 2 ≤
        K * ε * ‖weakDerivLpL k k le_rfl f‖ ^ 2 +
          K * ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) * ‖TauCeti.Wkp.value k f‖ ^ 2 := by
  obtain ⟨K, hK_pos, hK⟩ := sobolev_interpolation_wkp_Ioo (p := 2) (by norm_num) hk hε₀
  refine ⟨K, hK_pos, fun j hjm {ε} hε hε_le f ↦ ?_⟩
  have h := hK j hjm hε hε_le f
  have hsq : ∀ g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∫ t in Set.Ioo (0 : ℝ) 1, |g t| ^ (2 : ℝ≥0∞).toReal = ‖g‖ ^ 2 := fun g ↦ by
    rw [ENNReal.toReal_ofNat, l2_norm_sq_eq_setIntegral]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  rwa [hsq, hsq, hsq] at h

/-! ### 3. Uniform Polynomial and Cell-Average Norm Bounds -/

private def polyFun (k : ℕ) (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ r : Fin k, c r * x ^ r.val

private lemma polyFun_def (k : ℕ) (c : Fin k → ℝ) :
    polyFun k c = fun x ↦ ∑ r : Fin k, c r * x ^ r.val := rfl

private lemma contDiff_polyFun (k : ℕ) (c : Fin k → ℝ) : ContDiff ℝ ∞ (polyFun k c) :=
  ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_id.pow r.val)

private lemma contDiffOn_polyFun (k : ℕ) (c : Fin k → ℝ) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (polyFun k c) (Set.Icc (0 : ℝ) 1) :=
  ((contDiff_polyFun k c).of_le (by simp)).contDiffOn

private lemma iteratedDeriv_polyFun_zero (k : ℕ) (c : Fin k → ℝ) (r : Fin k) :
    iteratedDeriv r.val (polyFun k c) 0 = c r * (r.val.factorial : ℝ) := by
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ContDiffAt ℝ r.val (fun x ↦ c i * x ^ i.val) 0 := fun i _ ↦
    (contDiff_const.mul (contDiff_id.pow i.val)).contDiffAt
  rw [polyFun_def, iteratedDeriv_fun_sum hcd, Finset.sum_eq_single r]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro i _ hir
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hir, Nat.cast_zero, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma iteratedDeriv_polyFun_top (k : ℕ) (c : Fin k → ℝ) (x : ℝ) :
    iteratedDeriv k (polyFun k c) x = 0 := by
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ContDiffAt ℝ k (fun t ↦ c i * t ^ i.val) x := fun i _ ↦
    (contDiff_const.mul (contDiff_id.pow i.val)).contDiffAt
  rw [polyFun_def, iteratedDeriv_fun_sum hcd]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt, Nat.cast_zero, zero_mul, mul_zero]

private def polyWkp (k : ℕ) (c : Fin k → ℝ) : TauCeti.Wkp volume unitIntervalOpen 2 k :=
  wkpOfContDiffOn k (polyFun k c) (contDiffOn_polyFun k c)

private lemma polyWkp_def (k : ℕ) (c : Fin k → ℝ) :
    polyWkp k c = wkpOfContDiffOn (p := 2) k (polyFun k c) (contDiffOn_polyFun k c) := rfl

private def polyWkpLM (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] TauCeti.Wkp volume unitIntervalOpen 2 k where
  toFun := polyWkp k
  map_add' c₁ c₂ := by
    apply TauCeti.Wkp.ext k
    rw [TauCeti.Wkp.value_add]
    apply Lp.ext
    filter_upwards [polyWkp_def k (c₁ + c₂) ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k (c₁ + c₂)) (contDiffOn_polyFun k _),
      Lp.coeFn_add (TauCeti.Wkp.value k (polyWkp k c₁)) (TauCeti.Wkp.value k (polyWkp k c₂)),
      polyWkp_def k c₁ ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k c₁) (contDiffOn_polyFun k c₁),
      polyWkp_def k c₂ ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k c₂) (contDiffOn_polyFun k c₂)]
      with x hx hadd hx₁ hx₂
    rw [hx, hadd, Pi.add_apply, hx₁, hx₂, polyFun, polyFun, polyFun, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' a c := by
    apply TauCeti.Wkp.ext k
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    apply Lp.ext
    filter_upwards [polyWkp_def k (a • c) ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k (a • c)) (contDiffOn_polyFun k _),
      Lp.coeFn_smul a (TauCeti.Wkp.value k (polyWkp k c)),
      polyWkp_def k c ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k c) (contDiffOn_polyFun k c)]
      with x hx hsmul hx₁
    rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hx₁, polyFun, polyFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

private def polyOfCoeff (k : ℕ) (c : Fin k → ℝ) : Polynomial ℝ :=
  ∑ r : Fin k, Polynomial.C (c r) * Polynomial.X ^ r.val

private lemma polyFun_eq_polyOfCoeff_eval (k : ℕ) (c : Fin k → ℝ) (x : ℝ) :
    polyFun k c x = (polyOfCoeff k c).eval x := by
  change _ = (Polynomial.evalRingHom x) (∑ r : Fin k, Polynomial.C (c r) * Polynomial.X ^ r.val)
  rw [map_sum]
  simp [polyFun]

private lemma eq_zero_of_polyOfCoeff_eq_zero {k : ℕ} {c : Fin k → ℝ}
    (hP : polyOfCoeff k c = 0) : c = 0 := by
  ext r
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff r.val) hP
  simp only [polyOfCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro i _ hir
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hir
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma polyValueLM_injective (k : ℕ) :
    Function.Injective ((TauCeti.Wkp.valueL k).toLinearMap.comp (polyWkpLM k)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    TauCeti.Wkp.valueL_apply] at hc
  change TauCeti.Wkp.value k (polyWkp k c) = 0 at hc
  have hae : polyFun k c =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
    filter_upwards [polyWkp_def k c ▸
        value_wkpOfContDiffOn_ae (p := 2) k (polyFun k c) (contDiffOn_polyFun k c),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with x hx hz
    rw [← hx, hc, hz]
  have heq : Set.EqOn (polyFun k c) 0 (Set.Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (contDiff_polyFun k c).continuous.continuousOn
      continuousOn_const
  apply eq_zero_of_polyOfCoeff_eq_zero
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono fun x hx ↦ ?_
  change (polyOfCoeff k c).eval x = 0
  rw [← polyFun_eq_polyOfCoeff_eval]
  exact heq hx

private lemma exists_poly_deriv_norm_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ c : Fin k → ℝ,
      ‖weakDerivLpL 1 k hk (polyWkp k c)‖ ≤ B * ‖TauCeti.Wkp.value k (polyWkp k c)‖ := by
  let Φ₀ : (Fin k → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (TauCeti.Wkp.valueL k).toLinearMap.comp (polyWkpLM k)
  let Φ₁ : (Fin k → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (weakDerivLpL 1 k hk).toLinearMap.comp (polyWkpLM k)
  obtain ⟨K₀, _, hK₀⟩ :=
    Φ₀.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr (polyValueLM_injective k))
  let Φ₁L := Φ₁.toContinuousLinearMap
  refine ⟨max 1 (‖Φ₁L‖ * (K₀ : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun c ↦ ?_⟩
  have hΦ₀ : Φ₀ c = TauCeti.Wkp.value k (polyWkp k c) := by
    simp only [Φ₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, TauCeti.Wkp.valueL_apply]
    rfl
  have hΦ₁ : Φ₁ c = weakDerivLpL 1 k hk (polyWkp k c) := rfl
  have hc_le : ‖c‖ ≤ (K₀ : ℝ) * ‖Φ₀ c‖ := by
    simpa only [dist_zero_right, map_zero] using hK₀.le_mul_dist c 0
  calc ‖weakDerivLpL 1 k hk (polyWkp k c)‖ = ‖Φ₁ c‖ := by rw [hΦ₁]
    _ ≤ ‖Φ₁L‖ * ‖c‖ := Φ₁L.le_opNorm c
    _ ≤ ‖Φ₁L‖ * ((K₀ : ℝ) * ‖Φ₀ c‖) := mul_le_mul_of_nonneg_left hc_le (norm_nonneg Φ₁L)
    _ = (‖Φ₁L‖ * (K₀ : ℝ)) * ‖TauCeti.Wkp.value k (polyWkp k c)‖ := by rw [hΦ₀]; ring
    _ ≤ max 1 (‖Φ₁L‖ * (K₀ : ℝ)) * ‖TauCeti.Wkp.value k (polyWkp k c)‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma polyStepProjLM_injective {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    Function.Injective
      ((stepProjL M).toLinearMap.comp ((TauCeti.Wkp.valueL k).toLinearMap.comp (polyWkpLM k))) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, TauCeti.Wkp.valueL_apply] at hc
  change stepProjL M (TauCeti.Wkp.value k (polyWkp k c)) = 0 at hc
  have hM : 1 ≤ M := hk.trans hkM
  have hcell_zero : ∀ i : Fin M, cellAvgLp M i (TauCeti.Wkp.value k (polyWkp k c)) = 0 := fun i ↦ by
    have hae := stepProjL_ae_eq_cellAvgLp_on_cell M i (TauCeti.Wkp.value k (polyWkp k c))
    have hae0 : (stepProjL M (TauCeti.Wkp.value k (polyWkp k c)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))] with x hx
      rw [hc, hx, Pi.zero_apply]
    have hconst : (fun _ : ℝ ↦ cellAvgLp M i (TauCeti.Wkp.value k (polyWkp k c))) =ᵐ[
        volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
        fun _ ↦ (0 : ℝ) := hae.symm.trans hae0
    have hlt := coarseGrid_lt_succ hM i.val
    have : (ae (volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))))).NeBot :=
      ae_restrict_neBot.2 (by simp [Real.volume_Ioo, hlt])
    obtain ⟨_, hx⟩ := hconst.exists
    exact hx
  have hint_zero : ∀ i : Fin M,
      ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), polyFun k c x = 0 := fun i ↦ by
    have havg := hcell_zero i
    rw [cellAvgLp_eq_setIntegral] at havg
    have hh : 0 < 1 / coarseMesh M := one_div_pos.mpr (coarseMesh_pos hM)
    have hint_set :
        ∫ x in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
          TauCeti.Wkp.value k (polyWkp k c) x = 0 := (mul_eq_zero.mp havg).resolve_left hh.ne'
    have hae_val : (TauCeti.Wkp.value k (polyWkp k c) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
        polyFun k c := by
      rw [polyWkp_def]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
        (value_wkpOfContDiffOn_ae (p := 2) k (polyFun k c) (contDiffOn_polyFun k c))
    rw [intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le,
      integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_congr_ae hae_val]
    exact hint_set
  have hroots : ∀ i : Fin M,
      ∃ ξ ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), polyFun k c ξ = 0 := fun i ↦
    exists_mem_Ioo_eq_zero_of_integral_eq_zero (coarseGrid_lt_succ hM i.val)
      (contDiff_polyFun k c).continuous.continuousOn (hint_zero i)
  choose ξ hξ_mem hξ_zero using hroots
  have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_Ioo_coarseGrid M (Finset.mem_univ i) (Finset.mem_univ j) hne)
      (hξ_mem i) (hij ▸ hξ_mem j)
  apply eq_zero_of_polyOfCoeff_eq_zero
  by_contra hPne
  let Z : Finset ℝ := Finset.univ.image ξ
  have hZ_card : Z.card = M := by
    rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_fin]
  have hZ_sub : Z.val ⊆ (polyOfCoeff k c).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Polynomial.mem_roots hPne]
    change (polyOfCoeff k c).eval (ξ i) = 0
    rw [← polyFun_eq_polyOfCoeff_eval]
    exact hξ_zero i
  have hdeg_le := Polynomial.card_le_degree_of_subset_roots hZ_sub
  have hdeg_lt : (polyOfCoeff k c).natDegree < k := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hPne, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [polyOfCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun hmr ↦ absurd (hmr ▸ r.isLt) (not_lt.mpr hm)
  omega

private lemma exists_poly_norm_le_stepProjL_of_le {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Fin k → ℝ,
      ‖TauCeti.Wkp.value k (polyWkp k c)‖ ≤
        C * ‖stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ := by
  let Φ₀ : (Fin k → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (TauCeti.Wkp.valueL k).toLinearMap.comp (polyWkpLM k)
  let ΨM : (Fin k → ℝ) →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (stepProjL M).toLinearMap.comp Φ₀
  obtain ⟨KM, _, hKM⟩ :=
    ΨM.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr (polyStepProjLM_injective hk hkM))
  let Φ₀L := Φ₀.toContinuousLinearMap
  refine ⟨max 1 (‖Φ₀L‖ * (KM : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun c ↦ ?_⟩
  have hΦ₀ : Φ₀ c = TauCeti.Wkp.value k (polyWkp k c) := by
    simp only [Φ₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, TauCeti.Wkp.valueL_apply]
    rfl
  have hΨM : ΨM c = stepProjL M (TauCeti.Wkp.value k (polyWkp k c)) := by
    simp only [ΨM, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hΦ₀]
  have hc_le : ‖c‖ ≤ (KM : ℝ) * ‖ΨM c‖ := by
    simpa only [dist_zero_right, map_zero] using hKM.le_mul_dist c 0
  calc ‖TauCeti.Wkp.value k (polyWkp k c)‖ = ‖Φ₀ c‖ := by rw [hΦ₀]
    _ ≤ ‖Φ₀L‖ * ‖c‖ := Φ₀L.le_opNorm c
    _ ≤ ‖Φ₀L‖ * ((KM : ℝ) * ‖ΨM c‖) := mul_le_mul_of_nonneg_left hc_le (norm_nonneg Φ₀L)
    _ = (‖Φ₀L‖ * (KM : ℝ)) * ‖stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ := by
        rw [hΨM]; ring
    _ ≤ max 1 (‖Φ₀L‖ * (KM : ℝ)) * ‖stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma exists_poly_norm_le_stepProjL_uniform {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), k ≤ M → ∀ c : Fin k → ℝ,
      ‖TauCeti.Wkp.value k (polyWkp k c)‖ ≤
        C * ‖stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ := by
  obtain ⟨B, hB_pos, hB⟩ := exists_poly_deriv_norm_le hk
  let M₀ : ℕ := max k (⌈2 * B⌉₊ + 1)
  have hfinite : ∀ M : Fin M₀, ∃ CM : ℝ, 0 < CM ∧ (k ≤ M.val → ∀ c : Fin k → ℝ,
      ‖TauCeti.Wkp.value k (polyWkp k c)‖ ≤
        CM * ‖stepProjL M.val (TauCeti.Wkp.value k (polyWkp k c))‖) := fun M ↦ by
    by_cases hkM : k ≤ M.val
    · obtain ⟨CM, hCM_pos, hCM⟩ := exists_poly_norm_le_stepProjL_of_le hk hkM
      exact ⟨CM, hCM_pos, fun _ ↦ hCM⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hkM⟩
  choose C_of hC_pos hC_spec using hfinite
  let C := max 2 (∑ M : Fin M₀, C_of M)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun M hkM c ↦ ?_⟩
  by_cases hM_lt : M < M₀
  · let Mi : Fin M₀ := ⟨M, hM_lt⟩
    have hCM_le : C_of Mi ≤ C :=
      (Finset.single_le_sum (fun m _ ↦ (hC_pos m).le) (Finset.mem_univ Mi)).trans
        (le_max_right _ _)
    exact (hC_spec Mi hkM c).trans (mul_le_mul_of_nonneg_right hCM_le (norm_nonneg _))
  · have hM_ge : M₀ ≤ M := not_lt.mp hM_lt
    have hM_pos : 1 ≤ M := hk.trans hkM
    have h2B_lt : 2 * B < (M : ℝ) := by
      have h1 : ⌈2 * B⌉₊ + 1 ≤ M := (le_max_right k _).trans hM_ge
      have h2 : ((⌈2 * B⌉₊ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * B)]
    have hmesh : coarseMesh M * B ≤ 1 / 2 := by
      rw [coarseMesh_def, one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < M)]
      linarith
    have hdiff : ‖TauCeti.Wkp.value k (polyWkp k c) -
          stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ ≤
        (1 / 2) * ‖TauCeti.Wkp.value k (polyWkp k c)‖ := by
      calc _ ≤ coarseMesh M * ‖weakDerivLpL 1 k hk (polyWkp k c)‖ :=
            norm_sub_stepProjL_wkp_le_coarseMesh hM_pos hk (polyWkp k c)
        _ ≤ coarseMesh M * (B * ‖TauCeti.Wkp.value k (polyWkp k c)‖) :=
            mul_le_mul_of_nonneg_left (hB c) (coarseMesh_nonneg M)
        _ = (coarseMesh M * B) * ‖TauCeti.Wkp.value k (polyWkp k c)‖ := by ring
        _ ≤ (1 / 2) * ‖TauCeti.Wkp.value k (polyWkp k c)‖ :=
            mul_le_mul_of_nonneg_right hmesh (norm_nonneg _)
    have hrev := norm_sub_norm_le (TauCeti.Wkp.value k (polyWkp k c))
      (stepProjL M (TauCeti.Wkp.value k (polyWkp k c)))
    have h2 : ‖TauCeti.Wkp.value k (polyWkp k c)‖ ≤
        2 * ‖stepProjL M (TauCeti.Wkp.value k (polyWkp k c))‖ := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma norm_weakDerivLpL_le_top_of_vanish_zero {k : ℕ}
    (e : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    ∀ (n j : ℕ) (hjk : j ≤ k), k - j = n →
      (∀ (r : ℕ) (hr : r < k), j ≤ r →
        contRep1DL r k hr e ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) →
      ‖weakDerivLpL j k hjk e‖ ≤ ‖weakDerivLpL k k le_rfl e‖
  | 0, j, hjk, hn, _ => by
    obtain rfl : j = k := by omega
    exact le_rfl
  | n + 1, j, hjk, hn, hvan => by
    have hj_lt : j < k := by omega
    let w := iteratedWeakDerivWkpL j k hjk e
    have hkj_pos : 1 ≤ k - j := by omega
    have hw0 : endpointVal0 (k - j) hkj_pos w = 0 := by
      dsimp only [w]
      rw [endpointVal0_def, contRep1DL_iteratedWeakDerivWkpL 0 j k hjk hkj_pos (by omega) e,
        contRep1DL_eq_of_eq (Nat.zero_add j) _ hj_lt]
      exact hvan j hj_lt le_rfl
    have hstep := norm_value_le_deriv_of_endpointVal0 hkj_pos w hw0
    have hval : TauCeti.Wkp.value (k - j) w = weakDerivLpL j k hjk e :=
      (weakDerivLpL_def j k hjk e).symm
    have hder : weakDerivLpL 1 (k - j) hkj_pos w = weakDerivLpL (j + 1) k hj_lt e := by
      dsimp only [w]
      rw [weakDerivLpL_iteratedWeakDerivWkpL 1 j k hjk hkj_pos (by omega) e]
      exact weakDerivLpL_eq_of_eq (by omega) _ hj_lt e
    rw [hval, hder] at hstep
    exact hstep.trans (norm_weakDerivLpL_le_top_of_vanish_zero e n (j + 1) hj_lt (by omega)
      fun r hr hjr ↦ hvan r hr (by omega))

/-- Uniform coarse-grid cell-average Sobolev bound on `H^k(0, 1)`: for `1 ≤ k`, there exists
`κ > 0` depending only on `k` (independent of `M ≥ k`) such that every `e ∈ H^k(0, 1)` satisfies
`‖e‖_{L^2(0, 1)} ≤ κ ‖Q_{h_M} e‖_{L^2(0, 1)} + (κ + 1) ‖e^{(k)}‖_{L^2(0, 1)}`. -/
theorem norm_value_le_stepProjL_add_weakDerivLpL {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (M : ℕ), k ≤ M → ∀ (e : TauCeti.Wkp volume unitIntervalOpen 2 k),
      ‖TauCeti.Wkp.value k e‖ ≤
        κ * ‖stepProjL M (TauCeti.Wkp.value k e)‖ +
          (κ + 1) * ‖weakDerivLpL k k le_rfl e‖ := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_poly_norm_le_stepProjL_uniform hk
  refine ⟨κ, hκ_pos, fun M hkM e ↦ ?_⟩
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let c : Fin k → ℝ := fun r ↦ contRep1DL r.val k r.isLt e p0 / (r.val.factorial : ℝ)
  let P := polyWkp k c
  let R := e - P
  have hP_top : weakDerivLpL k k le_rfl P = 0 := by
    apply Lp.ext
    filter_upwards [polyWkp_def k c ▸
        weakDerivLpL_wkpOfContDiffOn_ae (p := 2) k k le_rfl (polyFun k c) (contDiffOn_polyFun k c),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with x hx hz
    rw [hx, iteratedDeriv_polyFun_top, hz, Pi.zero_apply]
  have hR_top : weakDerivLpL k k le_rfl R = weakDerivLpL k k le_rfl e := by
    dsimp only [R]; rw [map_sub, hP_top, sub_zero]
  have hR_van : ∀ (r : ℕ) (hr : r < k), 0 ≤ r → contRep1DL r k hr R p0 = 0 := fun r hr _ ↦ by
    dsimp only [R]; rw [map_sub, ContinuousMap.sub_apply]
    have hPr : contRep1DL r k hr P p0 = contRep1DL r k hr e p0 := by
      dsimp only [P]
      rw [polyWkp_def, contRep1DL_wkpOfContDiff_apply r k hr (polyFun k c)
        ((contDiff_polyFun k c).of_le (by simp)) p0]
      change iteratedDeriv r (polyFun k c) 0 = _
      have hfac : ((⟨r, hr⟩ : Fin k).val.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hit := iteratedDeriv_polyFun_zero k c ⟨r, hr⟩
      dsimp only [c] at hit
      rw [hit]
      field_simp [hfac]
    rw [hPr, sub_self]
  have hR_norm : ‖TauCeti.Wkp.value k R‖ ≤ ‖weakDerivLpL k k le_rfl e‖ := by
    rw [← weakDerivLpL_zero k R, ← hR_top]
    exact norm_weakDerivLpL_le_top_of_vanish_zero R k 0 (Nat.zero_le k) (Nat.sub_zero k) hR_van
  have hstep_le : ∀ g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖stepProjL M g‖ ≤ ‖g‖ := fun g ↦ by
    have hsq : ‖stepProjL M g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      linarith [norm_sub_stepProjL_sq M g, sq_nonneg ‖g - stepProjL M g‖]
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hle
  have he_eq : e = P + R := by dsimp only [R]; abel
  have hval_split : TauCeti.Wkp.value k e = TauCeti.Wkp.value k P + TauCeti.Wkp.value k R := by
    conv_lhs => rw [he_eq]
    exact TauCeti.Wkp.value_add k P R
  have hP_proj : ‖stepProjL M (TauCeti.Wkp.value k P)‖ ≤
      ‖stepProjL M (TauCeti.Wkp.value k e)‖ + ‖TauCeti.Wkp.value k R‖ := by
    have hsub : TauCeti.Wkp.value k P = TauCeti.Wkp.value k e - TauCeti.Wkp.value k R := by
      rw [hval_split, add_sub_cancel_right]
    rw [hsub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hstep_le (TauCeti.Wkp.value k R)))
  calc ‖TauCeti.Wkp.value k e‖
      ≤ ‖TauCeti.Wkp.value k P‖ + ‖TauCeti.Wkp.value k R‖ := by
          rw [hval_split]; exact norm_add_le _ _
    _ ≤ κ * ‖stepProjL M (TauCeti.Wkp.value k P)‖ + ‖TauCeti.Wkp.value k R‖ :=
          add_le_add (hκ M hkM c) le_rfl
    _ ≤ κ * (‖stepProjL M (TauCeti.Wkp.value k e)‖ + ‖TauCeti.Wkp.value k R‖) +
          ‖TauCeti.Wkp.value k R‖ := by gcongr
    _ = κ * ‖stepProjL M (TauCeti.Wkp.value k e)‖ + (κ + 1) * ‖TauCeti.Wkp.value k R‖ := by ring
    _ ≤ κ * ‖stepProjL M (TauCeti.Wkp.value k e)‖ + (κ + 1) * ‖weakDerivLpL k k le_rfl e‖ := by
          gcongr

end Papers.arxiv_2102_09128

end
