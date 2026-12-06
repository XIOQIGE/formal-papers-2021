module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2103_07174.EllipticRegularity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Virial Cutoff Integration by Parts and Whole-Space Pohozaev Identities

Establishes under standard Lean axioms the whole-space Pohozaev virial identities (`\ref{pohozaev}`,
`\ref{J-re}`) for weak solutions in $H^1(\mathbb{R}^3)$ of both the frozen-coefficient critical
elliptic equation (`\ref{weak-solu}`) and the nonlocal Kirchhoff equation (`\ref{K}`).

## Main declarations

* `pohozaev_of_weightedWeakEllipticSol`: $P_\lambda(v) = 0$ for weak solutions of `\ref{weak-solu}`.
* `weightedActionJ_eq_third_gradNormSq`, `weightedActionJ_eq_quarter_decomp`: action identities
  (`\ref{J-re}`).
* `kirchhoffP_eq_zero_of_weakKirchhoffSol`, `pohozaev_of_weakKirchhoffSol`: Kirchhoff Pohozaev
  identities (`\ref{pohozaev}`).

## Source correspondence

Corresponds to `main.tex`: `\label{pohozaev}`, `\label{weak-solu}`,
`\label{J-re}`.

## Formalization notes

* `main.tex:196` (`Lemma \ref{pohozaev}`): $V(c)$ omits $u \in S(c)$; `pohozaev_of_weakKirchhoffSol`
  states membership in the repaired manifold `pohozaevManifold a b p c` under `u \in massSphereS c`,
  alongside the unconstrained identity `kirchhoffP_eq_zero_of_weakKirchhoffSol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instFactOneLeTwoVir : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma abs_rpow_six_eq_pow_six (s : ℝ) : |s| ^ (6 : ℝ) = s ^ 6 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |s| ^ 6 = (|s| ^ 2) ^ 3 by ring, sq_abs]; ring

private lemma abs_rpow_four_mul_self (s : ℝ) : |s| ^ ((6 : ℝ) - 2) * s = s ^ 5 := by
  rw [show (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma abs_rpow_sub_two_mul_self_sq {p : ℝ} (hp : 0 < p) (s : ℝ) :
    |s| ^ (p - 2) * s * s = |s| ^ p := by
  rcases eq_or_lt_of_le (abs_nonneg s) with h0 | hpos
  · rw [abs_eq_zero.mp h0.symm, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  · calc |s| ^ (p - 2) * s * s = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by
          rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
      _ = |s| ^ p := by rw [← Real.rpow_add hpos]; congr 1; ring

private lemma lt_nat_add_one {r : ℝ} {n : ℕ} (hn : Nat.ceil r ≤ n) : r < (n : ℝ) + 1 := by
  have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have h2 : (Nat.ceil r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma integrable_pow_six_value (v : H1R3) :
    Integrable (fun x : R3 ↦ (TauCeti.W1p.value v.1 x) ^ 6) volume :=
  (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl v).congr
    (Eventually.of_forall fun x ↦ abs_rpow_six_eq_pow_six (TauCeti.W1p.value v.1 x))

private lemma integrable_sq_value (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ (TauCeti.W1p.value u x) ^ 2) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq

private lemma integrable_sq_norm_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq

private lemma integrable_norm_value_mul_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ ‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.gradient u x‖) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_def] using
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient u)).norm

private lemma aestronglyMeasurable_value
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    AEStronglyMeasurable (TauCeti.W1p.value u : R3 → ℝ) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.aestronglyMeasurable (TauCeti.W1p.value u)

private lemma aestronglyMeasurable_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    AEStronglyMeasurable (TauCeti.W1p.gradient u : R3 → R3) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)

private lemma hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, g r) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

private lemma contDiff_one_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 1 (fun x ↦ ∫ r in (0 : ℝ)..x, g r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_integral_of_continuous hg t).differentiableAt, ?_⟩
  rwa [show deriv (fun x ↦ ∫ r in (0 : ℝ)..x, g r) = g from
    funext fun t ↦ (hasDerivAt_integral_of_continuous hg t).deriv]


/-! ### Virial cutoff integration by parts and Pohozaev identities -/

section VirialIBP

private def clampedVal (M s : ℝ) : ℝ := max (-M) (min s M)

private def clampedPow (q M s : ℝ) : ℝ := |clampedVal M s| ^ (q - 2) * clampedVal M s

private def clampedPrim (q M t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, clampedPow q M s

private lemma continuous_clampedVal (M : ℝ) : Continuous (clampedVal M) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma abs_clampedVal_le {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |clampedVal M s| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma abs_clampedVal_le_abs {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |clampedVal M s| ≤ |s| := by
  rcases le_or_gt |s| M with hs | hs
  · obtain ⟨h1, h2⟩ := abs_le.mp hs
    simp only [clampedVal, min_eq_left h2, max_eq_right h1, le_refl]
  · exact (abs_clampedVal_le hM s).trans hs.le

private lemma clampedVal_of_abs_le {M t : ℝ} (ht : |t| ≤ M) : clampedVal M t = t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht; simp only [clampedVal, min_eq_left h2, max_eq_right h1]

private lemma clampedVal_odd {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    clampedVal M (-r) = -clampedVal M r := by
  unfold clampedVal
  rcases le_total r M with h1 | h1 <;> rcases le_total (-M) r with h2 | h2
  · rw [min_eq_left (by linarith : -r ≤ M), max_eq_right (by linarith : -M ≤ -r),
      min_eq_left h1, max_eq_right h2]
  · rw [min_eq_right (by linarith : M ≤ -r), max_eq_right (by linarith : -M ≤ M),
      min_eq_left h1, max_eq_left h2, neg_neg]
  · rw [min_eq_left (by linarith : -r ≤ M), max_eq_left (by linarith : -r ≤ -M),
      min_eq_right h1, max_eq_right (by linarith : -M ≤ M)]
  · have hM0 : M = 0 := by linarith
    have hr0 : r = 0 := by linarith
    simp only [hM0, hr0, neg_zero, min_self, max_self]

private lemma continuous_clampedPow {q M : ℝ} (hq : 2 ≤ q) : Continuous (clampedPow q M) :=
  ((continuous_clampedVal M).abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
    (continuous_clampedVal M)

private lemma hasDerivAt_clampedPrim {q M : ℝ} (hq : 2 ≤ q) (t : ℝ) :
    HasDerivAt (clampedPrim q M) (clampedPow q M t) t :=
  hasDerivAt_integral_of_continuous (continuous_clampedPow hq) t

private lemma contDiff_clampedPrim {q M : ℝ} (hq : 2 ≤ q) : ContDiff ℝ 1 (clampedPrim q M) :=
  contDiff_one_integral_of_continuous (continuous_clampedPow hq)

private lemma nnnorm_deriv_clampedPrim_le {q M : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M) (t : ℝ) :
    ‖deriv (clampedPrim q M) t‖₊ ≤ (M ^ (q - 1)).toNNReal := by
  rw [(hasDerivAt_clampedPrim hq t).deriv]
  change |clampedPow q M t| ≤ ((M ^ (q - 1)).toNNReal : ℝ)
  have hc := abs_clampedVal_le hM t
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hM _), clampedPow, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |clampedVal M t| ^ (q - 2) * |clampedVal M t|
      ≤ M ^ (q - 2) * M := mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hc (by linarith)) hc
        (abs_nonneg _) (Real.rpow_nonneg hM _)
    _ = M ^ (q - 1) := by
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · simp only [mul_zero]; symm; exact Real.zero_rpow (by linarith)
        · conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hMpos, Real.rpow_one]

private lemma clampedPrim_even {M : ℝ} (hM : 0 ≤ M) (q t : ℝ) :
    clampedPrim q M (-t) = clampedPrim q M t := by
  have hodd : ∀ r : ℝ, clampedPow q M (-r) = -clampedPow q M r := fun r ↦ by
    rw [clampedPow, clampedPow, clampedVal_odd hM, abs_neg]; ring
  rw [clampedPrim, clampedPrim]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (clampedPow q M)
  simp only [neg_zero, hodd, intervalIntegral.integral_neg] at h1
  rw [intervalIntegral.integral_symm (a := -t) (b := 0), ← h1, neg_neg]

private lemma clampedPrim_of_abs_le {q M t : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M) (ht : |t| ≤ M) :
    clampedPrim q M t = |t| ^ q / q := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ M → clampedPrim q M u = u ^ q / q := fun u hu huM ↦ by
    have hcongr : Set.EqOn (clampedPow q M) (fun r ↦ r ^ (q - 1)) (Set.uIcc 0 u) := fun r hr ↦ by
      rw [Set.uIcc_of_le hu] at hr; dsimp only
      rw [clampedPow, clampedVal_of_abs_le (by rw [abs_of_nonneg hr.1]; exact hr.2.trans huM),
        abs_of_nonneg hr.1]
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · simp only [mul_zero]; symm; exact Real.zero_rpow (by linarith)
      · conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hrpos, Real.rpow_one]
    rw [clampedPrim, intervalIntegral.integral_congr hcongr,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q - 1)),
      show q - 1 + 1 = q by ring, Real.zero_rpow (by linarith : q ≠ 0), sub_zero]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos t h0 ht
  · rw [← clampedPrim_even hM, hpos (-t) (by linarith) (by rwa [abs_of_neg h0] at ht),
      abs_of_neg h0]

private lemma abs_clampedPrim_two_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |clampedPrim 2 M t| ≤ t ^ 2 / 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → |clampedPrim 2 M u| ≤ u ^ 2 / 2 := fun u hu ↦ by
    have hp2 : ∀ r, clampedPow 2 M r = clampedVal M r := fun r ↦ by simp [clampedPow]
    have h0 : 0 ≤ clampedPrim 2 M u := intervalIntegral.integral_nonneg hu fun r hr ↦ by
      rw [hp2, clampedVal]; exact le_max_of_le_right (le_min hr.1 hM)
    have hle : clampedPrim 2 M u ≤ ∫ r in (0 : ℝ)..u, r :=
      intervalIntegral.integral_mono_on hu ((continuous_clampedPow le_rfl).intervalIntegrable 0 u)
        (continuous_id.intervalIntegrable 0 u) fun r hr ↦ by
          rw [hp2, clampedVal]; exact max_le (by linarith [hr.1]) (min_le_left _ _)
    rw [abs_of_nonneg h0]
    exact hle.trans_eq (by
      simpa only [pow_one] using (integral_pow (a := (0 : ℝ)) (b := u) 1).trans (by norm_num))
  rcases le_or_gt 0 t with ht | ht
  · exact hnn t ht
  · rw [← clampedPrim_even hM 2 t]
    simpa only [even_two.neg_pow] using hnn (-t) (by linarith)

private lemma exists_bound_val_and_grad {η : R3 → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |η x| ≤ K) ∧ (∀ x, ‖∇ η x‖ ≤ K) := by
  obtain ⟨C₁, hC₁⟩ := hη.continuous.abs.bddAbove_range_of_hasCompactSupport (hηc.comp_left abs_zero)
  obtain ⟨C₂, hC₂⟩ := ((hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport ((hηc.fderiv ℝ).norm)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hC₁ ⟨x, rfl⟩).trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  · rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact (hC₂ ⟨x, rfl⟩).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))

private lemma integral_mul_abs_rpow_mul_inner_gradient_eq {q M : ℝ}
    (hq : 2 ≤ q) (hM : 0 ≤ M) {v : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2}
    (hv_bd : ∀ᵐ x : R3, |TauCeti.W1p.value v x| ≤ M)
    {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (ξ : R3) :
    ∫ x : R3, η x * (|TauCeti.W1p.value v x| ^ (q - 2) * TauCeti.W1p.value v x) *
        ⟪TauCeti.W1p.gradient v x, ξ⟫_ℝ =
      -(1 / q) * ∫ x : R3, lineDeriv ℝ η x ξ * |TauCeti.W1p.value v x| ^ q := by
  obtain ⟨_, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  let uM := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top
    (contDiff_clampedPrim hq) (nnnorm_deriv_clampedPrim_le hq hM) intervalIntegral.integral_same v
  have hu_val : (TauCeti.W1p.value uM : R3 → ℝ) =ᵐ[volume]
      fun x ↦ |TauCeti.W1p.value v x| ^ q / q := by
    have h := TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
      (contDiff_clampedPrim hq) (nnnorm_deriv_clampedPrim_le hq hM) intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx
    rw [hx, clampedPrim_of_abs_le hq hM hbx]
  have hu_grad : (TauCeti.W1p.gradient uM : R3 → R3) =ᵐ[volume]
      fun x ↦ (|TauCeti.W1p.value v x| ^ (q - 2) * TauCeti.W1p.value v x) •
        TauCeti.W1p.gradient v x := by
    have h := TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
      (contDiff_clampedPrim hq) (nnnorm_deriv_clampedPrim_le hq hM) intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx
    rw [hx, (hasDerivAt_clampedPrim hq _).deriv, clampedPow, clampedVal_of_abs_le hbx]
  have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg ENNReal.ofNat_ne_top
    uM hη_lip hηc (subset_univ _) ξ
  simp only [Opens.coe_top, setIntegral_univ] at hibp
  have hlhs : ∫ x : R3, lineDeriv ℝ η x ξ * TauCeti.W1p.value uM x =
      (1 / q) * ∫ x : R3, lineDeriv ℝ η x ξ * |TauCeti.W1p.value v x| ^ q := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hu_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  have hrhs : ∫ x : R3, η x * ⟪TauCeti.W1p.gradient uM x, ξ⟫_ℝ =
      ∫ x : R3, η x * (|TauCeti.W1p.value v x| ^ (q - 2) * TauCeti.W1p.value v x) *
        ⟪TauCeti.W1p.gradient v x, ξ⟫_ℝ :=
    integral_congr_ae (hu_grad.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_smul_left]; ring)
  rw [hlhs, hrhs] at hibp; linarith [hibp]

private lemma integral_mul_value_mul_inner_gradient_eq
    {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : R3) (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    ∫ x : R3, η x * TauCeti.W1p.value u x * ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : R3, lineDeriv ℝ η x ξ * (TauCeti.W1p.value u x) ^ 2 := by
  obtain ⟨K, hK, hη_le, hgrad_le⟩ := exists_bound_val_and_grad hη hηc
  obtain ⟨_, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  let uf : R3 → ℝ := TauCeti.W1p.value u
  let gf : R3 → R3 := TauCeti.W1p.gradient u
  have hu_m := aestronglyMeasurable_value u
  have hg_m := aestronglyMeasurable_gradient u
  have hld_eq : ∀ x, lineDeriv ℝ η x ξ = ⟪∇ η x, ξ⟫_ℝ := fun x ↦ by
    rw [(hη.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ η x ξ) := by
    rw [funext hld_eq]; exact (ContDiff.continuous_gradient hη (by simp)).inner continuous_const
  have hld_le : ∀ x, |lineDeriv ℝ η x ξ| ≤ K * ‖ξ‖ := fun x ↦ by
    rw [hld_eq x]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_le x) (norm_nonneg _))
  have hstep : ∀ n : ℕ,
      ∫ x : R3, lineDeriv ℝ η x ξ * clampedPrim 2 ((n : ℝ) + 1) (uf x) =
        -∫ x : R3, η x * clampedVal ((n : ℝ) + 1) (uf x) * ⟪gf x, ξ⟫_ℝ := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    let un := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_clampedPrim (q := 2) le_rfl) (nnnorm_deriv_clampedPrim_le le_rfl hn)
      intervalIntegral.integral_same u
    have hval : (TauCeti.W1p.value un : R3 → ℝ) =ᵐ[volume]
        fun x ↦ clampedPrim 2 ((n : ℝ) + 1) (uf x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          (contDiff_clampedPrim (q := 2) le_rfl) (nnnorm_deriv_clampedPrim_le le_rfl hn)
          intervalIntegral.integral_same u
    have hgrad : (TauCeti.W1p.gradient un : R3 → R3) =ᵐ[volume]
        fun x ↦ clampedVal ((n : ℝ) + 1) (uf x) • gf x := by
      have h := TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_clampedPrim (q := 2) le_rfl) (nnnorm_deriv_clampedPrim_le le_rfl hn)
        intervalIntegral.integral_same u
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      refine h.mono fun x hx ↦ ?_
      dsimp only at hx ⊢
      rw [hx, (hasDerivAt_clampedPrim (q := 2) le_rfl _).deriv, clampedPow]
      simp only [sub_self, Real.rpow_zero, one_mul]; rfl
    have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg ENNReal.ofNat_ne_top
      un hη_lip hηc (subset_univ _) ξ
    simp only [Opens.coe_top, setIntegral_univ] at hibp
    have hl : ∫ x : R3, lineDeriv ℝ η x ξ * TauCeti.W1p.value un x =
        ∫ x : R3, lineDeriv ℝ η x ξ * clampedPrim 2 ((n : ℝ) + 1) (uf x) :=
      integral_congr_ae (hval.mono fun x hx ↦ congrArg (lineDeriv ℝ η x ξ * ·) hx)
    have hr : ∫ x : R3, η x * ⟪TauCeti.W1p.gradient un x, ξ⟫_ℝ =
        ∫ x : R3, η x * clampedVal ((n : ℝ) + 1) (uf x) * ⟪gf x, ξ⟫_ℝ :=
      integral_congr_ae (hgrad.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_smul_left]; ring)
    rwa [hl, hr] at hibp
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ x : R3, lineDeriv ℝ η x ξ * clampedPrim 2 ((n : ℝ) + 1) (uf x))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ x : R3, lineDeriv ℝ η x ξ * (uf x) ^ 2)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (K * ‖ξ‖ / 2) * (uf x) ^ 2)
      (fun n ↦ hld_cont.aestronglyMeasurable.mul
        ((contDiff_clampedPrim le_rfl).continuous.comp_aestronglyMeasurable hu_m))
      ((integrable_sq_value u).const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |lineDeriv ℝ η x ξ| * |clampedPrim 2 ((n : ℝ) + 1) (uf x)|
            ≤ (K * ‖ξ‖) * ((uf x) ^ 2 / 2) := mul_le_mul (hld_le x)
              (abs_clampedPrim_two_le (by positivity) (uf x)) (abs_nonneg _)
              (mul_nonneg hK (norm_nonneg _))
          _ = (K * ‖ξ‖ / 2) * (uf x) ^ 2 := by ring)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |uf x|)] with n hn
    rw [clampedPrim_of_abs_le le_rfl (by positivity) (lt_nat_add_one hn).le, Real.rpow_two, sq_abs]
    ring
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ -∫ x : R3, η x * clampedVal ((n : ℝ) + 1) (uf x) * ⟪gf x, ξ⟫_ℝ)
      atTop (𝓝 (-∫ x : R3, η x * uf x * ⟪gf x, ξ⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ (K * ‖ξ‖) * (‖uf x‖ * ‖gf x‖))
      (fun n ↦ ((hη.continuous.aestronglyMeasurable.mul
        ((continuous_clampedVal _).comp_aestronglyMeasurable hu_m)).mul
        (hg_m.inner aestronglyMeasurable_const)))
      ((integrable_norm_value_mul_gradient u).const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        calc |η x| * |clampedVal ((n : ℝ) + 1) (uf x)| * |⟪gf x, ξ⟫_ℝ|
            ≤ (K * |uf x|) * (‖gf x‖ * ‖ξ‖) := mul_le_mul
              (mul_le_mul (hη_le x) (abs_clampedVal_le_abs (by positivity) (uf x))
                (abs_nonneg _) hK)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))
          _ = (K * ‖ξ‖) * (|uf x| * ‖gf x‖) := by ring)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_))
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |uf x|)] with n hn
    rw [clampedVal_of_abs_le (lt_nat_add_one hn).le]
  linarith [tendsto_nhds_unique (hlhs_lim.congr hstep) hrhs_lim]

private def unitBumpR3 : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

private def radCutoff (n : ℕ) (x : R3) : ℝ := unitBumpR3 (((n : ℝ) + 1)⁻¹ • x)

private lemma contDiff_radCutoff (n : ℕ) : ContDiff ℝ ∞ (radCutoff n) :=
  unitBumpR3.contDiff.comp (contDiff_const_smul _)

private lemma hasCompactSupport_radCutoff (n : ℕ) : HasCompactSupport (radCutoff n) :=
  unitBumpR3.hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity)))

private lemma radCutoff_nonneg (n : ℕ) (x : R3) : 0 ≤ radCutoff n x := unitBumpR3.nonneg

private lemma radCutoff_le_one (n : ℕ) (x : R3) : radCutoff n x ≤ 1 := unitBumpR3.le_one

private lemma radCutoff_eventuallyEq_one {n : ℕ} {x : R3} (hx : ‖x‖ < (n : ℝ) + 1) :
    radCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  apply unitBumpR3.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    inv_mul_le_iff₀ hn]
  exact ((mem_ball_zero_iff.1 hy).le).trans (by simp [unitBumpR3])

private lemma radCutoff_eventuallyEq_zero {n : ℕ} {x : R3} (hx : 2 * ((n : ℝ) + 1) < ‖x‖) :
    radCutoff n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  apply unitBumpR3.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), le_inv_mul_iff₀ hn]
  dsimp only [unitBumpR3]; linarith [hy]

private lemma exists_norm_fderiv_unitBumpR3_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R3, ‖fderiv ℝ unitBumpR3 x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((unitBumpR3.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      ((unitBumpR3.hasCompactSupport.fderiv ℝ).norm)
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun x ↦ hC ⟨x, rfl⟩⟩

private lemma norm_mul_gradient_radCutoff_le {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : R3, ‖fderiv ℝ unitBumpR3 x‖ ≤ C) (n : ℕ) (x : R3) :
    ‖x‖ * ‖∇ (radCutoff n) x‖ ≤ 2 * C := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hx : 2 * ((n : ℝ) + 1) < ‖x‖
  · rw [TauCeti.norm_gradient_eq_norm_fderiv, (radCutoff_eventuallyEq_zero hx).fderiv_eq,
      fderiv_const_apply, norm_zero, mul_zero]; linarith
  · push Not at hx
    rw [TauCeti.norm_gradient_eq_norm_fderiv,
      show radCutoff n = fun y : R3 ↦ unitBumpR3 (((n : ℝ) + 1)⁻¹ • y) from rfl,
      fderiv_comp_smul (f := unitBumpR3) (x := x) ((n : ℝ) + 1)⁻¹,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    calc ‖x‖ * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ unitBumpR3 (((n : ℝ) + 1)⁻¹ • x)‖)
        = (‖x‖ * ((n : ℝ) + 1)⁻¹) * ‖fderiv ℝ unitBumpR3 (((n : ℝ) + 1)⁻¹ • x)‖ := by ring
      _ ≤ 2 * C := mul_le_mul ((mul_inv_le_iff₀ hn).mpr hx) (hbound _) (norm_nonneg _) zero_le_two

private lemma abs_grad_radCutoff_cross_le {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : R3, ‖fderiv ℝ unitBumpR3 x‖ ≤ C) (n : ℕ) (x y : R3) :
    |⟪∇ (radCutoff n) x, y⟫_ℝ * ⟪y, x⟫_ℝ| ≤ (2 * C) * ‖y‖ ^ 2 := by
  rw [abs_mul]
  calc |⟪∇ (radCutoff n) x, y⟫_ℝ| * |⟪y, x⟫_ℝ|
      ≤ (‖∇ (radCutoff n) x‖ * ‖y‖) * (‖y‖ * ‖x‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖x‖ * ‖∇ (radCutoff n) x‖) * ‖y‖ ^ 2 := by ring
    _ ≤ (2 * C) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_mul_gradient_radCutoff_le hC hbound n x) (sq_nonneg _)

private lemma gradient_radCutoff_eventually_zero (x : R3) :
    ∀ᶠ n : ℕ in atTop, ∇ (radCutoff n) x = 0 := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  rw [← norm_eq_zero, TauCeti.norm_gradient_eq_norm_fderiv,
    (radCutoff_eventuallyEq_one (lt_nat_add_one hn)).fderiv_eq, fderiv_const_apply, norm_zero]

private lemma tendsto_integral_radCutoff_mul {g : R3 → ℝ} (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : R3, radCutoff n x * g x) atTop (𝓝 (∫ x : R3, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ (contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    hg.norm
    (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x)]
      simpa only [one_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg (g x)))
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  rw [(radCutoff_eventuallyEq_one (lt_nat_add_one hn)).eq_of_nhds, one_mul]

private lemma tendsto_integral_inner_grad_radCutoff_mul {g : R3 → ℝ} (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBumpR3_le
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop
      (𝓝 (∫ _ : R3, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * ‖g x‖)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
        continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (hg.norm.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)).trans
            (norm_mul_gradient_radCutoff_le hC hbound n x)) (abs_nonneg _))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((gradient_radCutoff_eventually_zero x).mono fun n hn ↦ by
          simp only [hn, inner_zero_left, zero_mul]))
  simpa only [integral_zero] using hlim

private lemma tendsto_integral_grad_radCutoff_cross
    (v : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Tendsto (fun n : ℕ ↦ ∫ x : R3, ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
      ⟪TauCeti.W1p.gradient v x, x⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBumpR3_le
  have hgv_m := aestronglyMeasurable_gradient v
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : R3, ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
      ⟪TauCeti.W1p.gradient v x, x⟫_ℝ) atTop (𝓝 (∫ _ : R3, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ (2 * C) * ‖TauCeti.W1p.gradient v x‖ ^ 2)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n)
          (by simp)).aestronglyMeasurable.inner hgv_m).mul
        (hgv_m.inner continuous_id.aestronglyMeasurable)))
      ((integrable_sq_norm_gradient v).const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_grad_radCutoff_cross_le hC hbound n x _)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((gradient_radCutoff_eventually_zero x).mono fun n hn ↦ by
          simp only [hn, inner_zero_left, zero_mul]))
  simpa only [integral_zero] using hlim

private def virialWeight (n : ℕ) (j : Fin 3) (x : R3) : ℝ :=
  radCutoff n x * ⟪x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ

private lemma contDiff_virialWeight (n : ℕ) (j : Fin 3) : ContDiff ℝ ∞ (virialWeight n j) :=
  (contDiff_radCutoff n).mul (contDiff_id.inner ℝ contDiff_const)

private lemma hasCompactSupport_virialWeight (n : ℕ) (j : Fin 3) :
    HasCompactSupport (virialWeight n j) :=
  (hasCompactSupport_radCutoff n).mul_right

private lemma inner_gradient_virialWeight (n : ℕ) (j : Fin 3) (x y : R3) :
    ⟪∇ (virialWeight n j) x, y⟫_ℝ =
      ⟪∇ (radCutoff n) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ +
        radCutoff n x * ⟪y, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ j
  have h1 := ((contDiff_radCutoff n).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : R3 ↦ ⟪z, e⟫_ℝ) (innerSL ℝ e) x := by
    rw [show (fun z : R3 ↦ ⟪z, e⟫_ℝ) = (innerSL ℝ e : R3 → ℝ) from
      funext fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ e).hasFDerivAt
  have hprod : HasFDerivAt (virialWeight n j)
      (radCutoff n x • innerSL ℝ e + ⟪x, e⟫_ℝ • fderiv ℝ (radCutoff n) x) x := h1.mul h2
  rw [inner_gradient_left, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, ← inner_gradient_left]
  rw [real_inner_comm e y]; ring

private lemma integrable_lineDeriv_virialWeight_mul (n : ℕ) (j : Fin 3)
    {g : R3 → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : R3 ↦
      lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin 3) ℝ j) * g x) volume := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨K, _, _, hK_grad⟩ :=
    exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
  have hld_eq : ∀ x, lineDeriv ℝ (virialWeight n j) x (b j) = ⟪∇ (virialWeight n j) x, b j⟫_ℝ :=
    fun x ↦ by rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
      inner_gradient_left]
  have hcont : Continuous (fun x ↦ lineDeriv ℝ (virialWeight n j) x (b j)) := by
    rw [funext hld_eq]
    exact (ContDiff.continuous_gradient (contDiff_virialWeight n j) (by simp)).inner
      continuous_const
  refine (hg.norm.const_mul K).mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, hld_eq x]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |⟪∇ (virialWeight n j) x, b j⟫_ℝ| ≤ ‖∇ (virialWeight n j) x‖ * ‖b j‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖∇ (virialWeight n j) x‖ := by rw [b.orthonormal.1 j, mul_one]
    _ ≤ K := hK_grad x

private lemma integrable_radCutoff_mul (n : ℕ) {g : R3 → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : R3 ↦ radCutoff n x * g x) volume :=
  hg.norm.mono' ((contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x), Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg _))

private lemma sum_integral_lineDeriv_virialWeight_mul (n : ℕ)
    {g : R3 → ℝ} (hg : Integrable g volume) :
    (∑ j : Fin 3, ∫ x : R3,
        lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin 3) ℝ j) * g x) =
      3 * (∫ x : R3, radCutoff n x * g x) + ∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * g x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBumpR3_le
  have hgrad_int : Integrable (fun x : R3 ↦ ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) volume :=
    (hg.norm.const_mul (2 * Cb)).mono'
      ((((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
        continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)).trans
            (norm_mul_gradient_radCutoff_le hCb hCb_bound n x)) (abs_nonneg _))
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ integrable_lineDeriv_virialWeight_mul n j hg)]
  have hsum : ∀ x : R3, (∑ j : Fin 3, lineDeriv ℝ (virialWeight n j) x (b j)) =
      3 * radCutoff n x + ⟪∇ (radCutoff n) x, x⟫_ℝ := fun x ↦ by
    have hterm : ∀ j : Fin 3, lineDeriv ℝ (virialWeight n j) x (b j) =
        ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + radCutoff n x := fun j ↦ by
      have hbb : ⟪b j, b j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
        ← inner_gradient_left, inner_gradient_virialWeight,
        show ⟪b j, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ = 1 from hbb, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (∑ j : Fin 3, ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ) = ⟪∇ (radCutoff n) x, x⟫_ℝ by
      simpa only [real_inner_comm (b _) x] using b.sum_inner_mul_inner (∇ (radCutoff n) x) x,
      add_comm]
  have hcongr : (fun x : R3 ↦ ∑ j : Fin 3, lineDeriv ℝ (virialWeight n j) x (b j) * g x) =
      fun x ↦ 3 * (radCutoff n x * g x) + ⟪∇ (radCutoff n) x, x⟫_ℝ * g x :=
    funext fun x ↦ by rw [← Finset.sum_mul, hsum x]; ring
  rw [hcongr, integral_add ((integrable_radCutoff_mul n hg).const_mul 3) hgrad_int,
    integral_const_mul]

private lemma virial_pow_term {q M : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (hM : 0 ≤ M)
    (n : ℕ) (v : H1R3) (hv_bd : ∀ᵐ x : R3, |TauCeti.W1p.value v.1 x| ≤ M)
    (wj : Fin 3 → TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2)
    (hwj_val : ∀ j : Fin 3, (TauCeti.W1p.value (wj j) : R3 → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x *
        ⟪TauCeti.W1p.gradient v.1 x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) :
    ∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (q - 2) *
        TauCeti.W1p.value v.1 x * TauCeti.W1p.value (∑ j : Fin 3, wj j) x =
      (-3 / q) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ q) -
        (1 / q) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * |TauCeti.W1p.value v.1 x| ^ q) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hval_ae : (TauCeti.W1p.value (∑ j : Fin 3, wj j) : R3 → ℝ) =ᵐ[volume]
      fun x ↦ ∑ j : Fin 3, TauCeti.W1p.value (wj j) x := by
    rw [show TauCeti.W1p.value (∑ j : Fin 3, wj j) = ∑ j : Fin 3, TauCeti.W1p.value (wj j) by
      simp only [← TauCeti.W1p.valueL_apply, map_sum]]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ TauCeti.W1p.value (wj j))
  have h1 : ∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (q - 2) * TauCeti.W1p.value v.1 x *
        TauCeti.W1p.value (∑ j : Fin 3, wj j) x =
      ∑ j : Fin 3, ∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (q - 2) *
        TauCeti.W1p.value v.1 x * TauCeti.W1p.value (wj j) x := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ integrable_rpow_mul_value hq2 hq6 v
      ⟨wj j, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top (wj j)⟩)]
    exact integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx, Finset.mul_sum])
  have hterm : ∀ j : Fin 3, ∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (q - 2) *
        TauCeti.W1p.value v.1 x * TauCeti.W1p.value (wj j) x =
      -(1 / q) * ∫ x : R3,
        lineDeriv ℝ (virialWeight n j) x (b j) * |TauCeti.W1p.value v.1 x| ^ q := fun j ↦
    (integral_congr_ae ((hwj_val j).mono fun x hx ↦ by rw [hx]; ring)).trans
      (integral_mul_abs_rpow_mul_inner_gradient_eq hq2 hM hv_bd
        (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j))
  rw [h1, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n (integrable_abs_rpow_of_two_le_six hq2 hq6 v)]
  ring

private lemma virial_grad_term (n : ℕ)
    (v : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2)
    (d wj : Fin 3 → TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2)
    (hd_val : ∀ j : Fin 3, (TauCeti.W1p.value (d j) : R3 → ℝ) =ᵐ[volume]
      fun x ↦ ⟪TauCeti.W1p.gradient v x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin 3,
      (fun x ↦ ⟪TauCeti.W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪TauCeti.W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
    (hwj_grad : ∀ j : Fin 3, (TauCeti.W1p.gradient (wj j) : R3 → R3) =ᵐ[volume]
      fun x ↦ virialWeight n j x • TauCeti.W1p.gradient (d j) x +
        ⟪TauCeti.W1p.gradient v x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ •
          ∇ (virialWeight n j) x) :
    ⟪TauCeti.W1p.gradient v, TauCeti.W1p.gradient (∑ j : Fin 3, wj j)⟫_ℝ =
      (-1 / 2 : ℝ) * (∫ x : R3, radCutoff n x * ‖TauCeti.W1p.gradient v x‖ ^ 2) +
        (∫ x : R3, ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
          ⟪TauCeti.W1p.gradient v x, x⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hgv_m := aestronglyMeasurable_gradient v
  have hgv_sq := integrable_sq_norm_gradient v
  rw [show TauCeti.W1p.gradient (∑ j : Fin 3, wj j) = ∑ j : Fin 3, TauCeti.W1p.gradient (wj j) by
    simp only [← TauCeti.W1p.gradientL_apply, map_sum], inner_sum]
  have hint_B : ∀ j : Fin 3, Integrable (fun x : R3 ↦ ⟪TauCeti.W1p.gradient v x, b j⟫_ℝ *
      ⟪TauCeti.W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) volume := fun j ↦ by
    obtain ⟨K, _, _, hK_grad⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    refine (hgv_sq.const_mul K).mono'
      ((hgv_m.inner aestronglyMeasurable_const).mul
        (hgv_m.inner (ContDiff.continuous_gradient (contDiff_virialWeight n j)
          (by simp)).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪TauCeti.W1p.gradient v x, b j⟫_ℝ| *
          |⟪TauCeti.W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ|
        ≤ (‖TauCeti.W1p.gradient v x‖ * ‖b j‖) *
            (‖TauCeti.W1p.gradient v x‖ * ‖∇ (virialWeight n j) x‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖TauCeti.W1p.gradient v x‖ * 1) * (‖TauCeti.W1p.gradient v x‖ * K) := by
          rw [b.orthonormal.1 j]; gcongr; exact hK_grad x
      _ = K * ‖TauCeti.W1p.gradient v x‖ ^ 2 := by ring
  have hsplit : ∀ j : Fin 3, ⟪TauCeti.W1p.gradient v, TauCeti.W1p.gradient (wj j)⟫_ℝ =
      (∫ x : R3, virialWeight n j x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ) +
      (∫ x : R3, ⟪TauCeti.W1p.gradient v x, b j⟫_ℝ *
        ⟪TauCeti.W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) := fun j ↦ by
    obtain ⟨K, _, hK_val, _⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    have h1 : Integrable (fun x : R3 ↦ ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ)
        volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
          (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient (d j))
    have hint_A : Integrable (fun x : R3 ↦ virialWeight n j x *
        ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ) volume :=
      (h1.norm.const_mul K).mono'
        ((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hK_val x) (abs_nonneg _))
    rw [MeasureTheory.L2.inner_def]; simp only [Opens.coe_top, setIntegral_univ]
    rw [← integral_add hint_A (hint_B j)]
    exact integral_congr_ae ((hwj_grad j).mono fun x hx ↦ by
      dsimp only; rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right])
  have hterm_A : (∑ j : Fin 3, ∫ x : R3, virialWeight n j x *
        ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ) =
      (-3 / 2 : ℝ) * (∫ x : R3, radCutoff n x * ‖TauCeti.W1p.gradient v x‖ ^ 2) -
        (1 / 2 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
    have hterm_j : ∀ j : Fin 3, ∫ x : R3, virialWeight n j x *
          ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ =
        -(1 / 2 : ℝ) * ∫ x : R3, lineDeriv ℝ (virialWeight n j) x (b j) *
          ‖TauCeti.W1p.gradient v x‖ ^ 2 := fun j ↦ by
      obtain ⟨K, _, hK_val, _⟩ :=
        exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
      have hint_ij : ∀ i : Fin 3, Integrable (fun x : R3 ↦ virialWeight n j x *
          TauCeti.W1p.value (d i) x * ⟪TauCeti.W1p.gradient (d i) x, b j⟫_ℝ) volume := fun i ↦ by
        refine ((integrable_norm_value_mul_gradient (d i)).const_mul K).mono'
          ((((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul
            (aestronglyMeasurable_value (d i))).mul
            ((aestronglyMeasurable_gradient (d i)).inner aestronglyMeasurable_const)))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        calc |virialWeight n j x| * |TauCeti.W1p.value (d i) x| *
              |⟪TauCeti.W1p.gradient (d i) x, b j⟫_ℝ|
            ≤ K * |TauCeti.W1p.value (d i) x| * (‖TauCeti.W1p.gradient (d i) x‖ * ‖b j‖) := by
              gcongr
              · exact hK_val x
              · exact abs_real_inner_le_norm _ _
          _ = K * (|TauCeti.W1p.value (d i) x| * ‖TauCeti.W1p.gradient (d i) x‖) := by
              rw [b.orthonormal.1 j]; ring
      have hexp : ∫ x : R3, virialWeight n j x *
            ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient (d j) x⟫_ℝ =
          ∑ i : Fin 3, ∫ x : R3, virialWeight n j x * TauCeti.W1p.value (d i) x *
            ⟪TauCeti.W1p.gradient (d i) x, b j⟫_ℝ := by
        rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_ij i)]
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hd_val, ae_all_iff.mpr (fun i ↦ hd_symm i j)] with x hdv hds
        rw [← b.sum_inner_mul_inner (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient (d j) x),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (TauCeti.W1p.gradient (d j) x) (b i), ← hdv i, hds i]; ring
      rw [hexp, Finset.sum_congr rfl fun i _ ↦ integral_mul_value_mul_inner_gradient_eq
        (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j) (d i),
        ← Finset.mul_sum]
      congr 1
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_lineDeriv_virialWeight_mul n j (integrable_sq_value (d i))]
      refine integral_congr_ae ((ae_all_iff.mpr hd_val).mono fun x hdv ↦ ?_)
      dsimp only at hdv ⊢; rw [← Finset.mul_sum]; congr 1
      have hnorm := b.sum_inner_mul_inner (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient v x)
      rw [real_inner_self_eq_norm_sq] at hnorm; rw [← hnorm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hdv i, real_inner_comm (b i) (TauCeti.W1p.gradient v x), sq]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, ← Finset.mul_sum,
      sum_integral_lineDeriv_virialWeight_mul n hgv_sq]; ring
  have hterm_B : (∑ j : Fin 3, ∫ x : R3, ⟪TauCeti.W1p.gradient v x, b j⟫_ℝ *
        ⟪TauCeti.W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) =
      (∫ x : R3, radCutoff n x * ‖TauCeti.W1p.gradient v x‖ ^ 2) +
        ∫ x : R3, ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
          ⟪TauCeti.W1p.gradient v x, x⟫_ℝ := by
    obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBumpR3_le
    have hcross_int : Integrable (fun x : R3 ↦ ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
        ⟪TauCeti.W1p.gradient v x, x⟫_ℝ) volume :=
      (hgv_sq.const_mul (2 * Cb)).mono'
        (((ContDiff.continuous_gradient (contDiff_radCutoff n)
          (by simp)).aestronglyMeasurable.inner hgv_m).mul
          (hgv_m.inner continuous_id.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_grad_radCutoff_cross_le hCb hCb_bound n x _)
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_B j),
      ← integral_add (integrable_radCutoff_mul n hgv_sq) hcross_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hinner_j : ∀ j : Fin 3, ⟪TauCeti.W1p.gradient v x, b j⟫_ℝ *
          ⟪TauCeti.W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ =
        radCutoff n x * (⟪TauCeti.W1p.gradient v x, b j⟫_ℝ * ⟪b j, TauCeti.W1p.gradient v x⟫_ℝ) +
        ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v x⟫_ℝ *
          (⟪TauCeti.W1p.gradient v x, b j⟫_ℝ * ⟪b j, x⟫_ℝ) := fun j ↦ by
      rw [real_inner_comm (∇ (virialWeight n j) x) (TauCeti.W1p.gradient v x),
        inner_gradient_virialWeight, real_inner_comm (TauCeti.W1p.gradient v x) (b j),
        real_inner_comm x (b j)]; ring
    dsimp only
    rw [Finset.sum_congr rfl fun j _ ↦ hinner_j j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, hterm_A, hterm_B]; ring

private lemma truncated_weighted_virial {a b A p lam M : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6) (hM : 0 ≤ M) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v)
    (hv_bd : ∀ᵐ x : R3, |TauCeti.W1p.value v.1 x| ≤ M)
    (d : Fin 3 → TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2)
    (hd_val : ∀ j : Fin 3, (TauCeti.W1p.value (d j) : R3 → ℝ) =ᵐ[volume]
      fun x ↦ ⟪TauCeti.W1p.gradient v.1 x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin 3,
      (fun x ↦ ⟪TauCeti.W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪TauCeti.W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
    (n : ℕ) :
    (a + b * A ^ 2) *
        ((-1 / 2 : ℝ) * (∫ x : R3, radCutoff n x * ‖TauCeti.W1p.gradient v.1 x‖ ^ 2) +
          (∫ x : R3, ⟪∇ (radCutoff n) x, TauCeti.W1p.gradient v.1 x⟫_ℝ *
            ⟪TauCeti.W1p.gradient v.1 x, x⟫_ℝ) -
          (1 / 2 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖TauCeti.W1p.gradient v.1 x‖ ^ 2)) -
      lam * ((-3 / 2 : ℝ) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ (2 : ℝ)) -
        (1 / 2 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * |TauCeti.W1p.value v.1 x| ^ (2 : ℝ))) -
      ((-3 / p) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ p) -
        (1 / p) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ * |TauCeti.W1p.value v.1 x| ^ p)) -
      ((-3 / 6 : ℝ) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ (6 : ℝ)) -
        (1 / 6 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ *
          |TauCeti.W1p.value v.1 x| ^ (6 : ℝ))) = 0 := by
  choose K hK hK_val hK_grad using fun j : Fin 3 ↦
    exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
  let wj : Fin 3 → TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2 := fun j ↦
    TauCeti.W1p.contDiffSMul (virialWeight n j) (contDiff_virialWeight n j) (hK j)
      (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
  have hwj_val : ∀ j : Fin 3, (TauCeti.W1p.value (wj j) : R3 → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x *
        ⟪TauCeti.W1p.gradient v.1 x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ := fun j ↦ by
    have h1 := TauCeti.W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens R3)) (p := 2)
      (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hd_val j] with x hx1 hxd
    exact hx1.trans ((smul_eq_mul _ _).trans (congrArg (virialWeight n j x * ·) hxd))
  have hwj_grad : ∀ j : Fin 3, (TauCeti.W1p.gradient (wj j) : R3 → R3) =ᵐ[volume]
      fun x ↦ virialWeight n j x • TauCeti.W1p.gradient (d j) x +
        ⟪TauCeti.W1p.gradient v.1 x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ •
          ∇ (virialWeight n j) x := fun j ↦ by
    have h1 := TauCeti.W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens R3))
      (p := 2) (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x)
      (fun x _ ↦ hK_grad j x) (d j)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hd_val j] with x hx1 hxd
    exact hx1.trans (congrArg (virialWeight n j x • TauCeti.W1p.gradient (d j) x + ·)
      (congrArg (· • ∇ (virialWeight n j) x) hxd))
  let w := ∑ j : Fin 3, wj j
  have hweak := (isWeightedWeakEllipticSol_def a b A p lam v).mp hsol
    ⟨w, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top w⟩
  have hmass : ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value w⟫_ℝ =
      (-3 / 2 : ℝ) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ (2 : ℝ)) -
        (1 / 2 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ *
          |TauCeti.W1p.value v.1 x| ^ (2 : ℝ)) := by
    have h2 := virial_pow_term (q := 2) le_rfl (by norm_num) hM n v hv_bd wj hwj_val
    simp only [sub_self, Real.rpow_zero, one_mul] at h2
    have hin : ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value w⟫_ℝ =
        ∫ x : R3, TauCeti.W1p.value v.1 x * TauCeti.W1p.value w x := by
      simpa only [Opens.coe_top, setIntegral_univ] using
        TauCeti.W1p.inner_value_eq_setIntegral v.1 w
    exact hin.trans h2
  have hcrit : ∫ x : R3, (TauCeti.W1p.value v.1 x) ^ 5 * TauCeti.W1p.value w x =
      (-3 / 6 : ℝ) * (∫ x : R3, radCutoff n x * |TauCeti.W1p.value v.1 x| ^ (6 : ℝ)) -
        (1 / 6 : ℝ) * (∫ x : R3, ⟪∇ (radCutoff n) x, x⟫_ℝ *
          |TauCeti.W1p.value v.1 x| ^ (6 : ℝ)) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [← abs_rpow_four_mul_self (TauCeti.W1p.value v.1 x)])).trans
      (virial_pow_term (q := 6) (by norm_num) le_rfl hM n v hv_bd wj hwj_val)
  change (a + b * A ^ 2) * ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient w⟫_ℝ -
    lam * ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value w⟫_ℝ -
    (∫ x : R3, |TauCeti.W1p.value v.1 x| ^ (p - 2) *
      TauCeti.W1p.value v.1 x * TauCeti.W1p.value w x) -
    (∫ x : R3, (TauCeti.W1p.value v.1 x) ^ 5 * TauCeti.W1p.value w x) = 0 at hweak
  rwa [virial_grad_term n v.1 d wj hd_val hd_symm hwj_grad, hmass,
    virial_pow_term hp2.le hp6.le hM n v hv_bd wj hwj_val, hcrit] at hweak

end VirialIBP

/-! ### Main Pohozaev and action theorems (`\ref{pohozaev}`, `\ref{J-re}`) -/

section MainTheorems

/-- Whole-space Pohozaev identity $P_\lambda(v) = 0$ (`\ref{J-re}`) for weak solutions
$v \in H^1(\mathbb{R}^3)$ of the frozen-coefficient critical elliptic equation (`\ref{weak-solu}`)
with $a + b A^2 > 0$ and $2 < p < 6$. -/
theorem pohozaev_of_weightedWeakEllipticSol {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    weightedPohozaevP a b A p lam v = 0 := by
  obtain ⟨M, hM, hv_bd⟩ := exists_ae_abs_value_le_of_weightedWeakEllipticSol hμ hp2 hp6 hsol
  obtain ⟨d, hd_val, hd_symm⟩ := exists_coord_derivs_of_weightedWeakEllipticSol hμ hp2 hp6 hsol
  have hgv_int := integrable_sq_norm_gradient v.1
  have hv2_int := integrable_abs_rpow_of_two_le_six le_rfl (by norm_num) v
  have hvp_int := integrable_abs_rpow_of_two_le_six hp2.le hp6.le v
  have hv6_int := integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl v
  have hg_lim := ((((tendsto_integral_radCutoff_mul hgv_int).const_mul (-1 / 2 : ℝ)).add
    (tendsto_integral_grad_radCutoff_cross v.1)).sub
    ((tendsto_integral_inner_grad_radCutoff_mul hgv_int).const_mul (1 / 2 : ℝ))).const_mul
    (a + b * A ^ 2)
  have hm_lim := (((tendsto_integral_radCutoff_mul hv2_int).const_mul (-3 / 2 : ℝ)).sub
    ((tendsto_integral_inner_grad_radCutoff_mul hv2_int).const_mul (1 / 2 : ℝ))).const_mul lam
  have hp_lim := ((tendsto_integral_radCutoff_mul hvp_int).const_mul (-3 / p)).sub
    ((tendsto_integral_inner_grad_radCutoff_mul hvp_int).const_mul (1 / p))
  have h6_lim := ((tendsto_integral_radCutoff_mul hv6_int).const_mul (-3 / 6 : ℝ)).sub
    ((tendsto_integral_inner_grad_radCutoff_mul hv6_int).const_mul (1 / 6 : ℝ))
  have heq := tendsto_nhds_unique
    ((((hg_lim.sub hm_lim).sub hp_lim).sub h6_lim).congr fun n ↦
      truncated_weighted_virial hp2 hp6 hM hsol hv_bd d hd_val hd_symm n)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  rw [← gradNormSq_eq_integral v, ← lpIntegral_def 2 v, ← l2NormSq_eq_lpIntegral_two v,
    ← lpIntegral_def p v, ← lpIntegral_def 6 v] at heq
  rw [weightedPohozaevP_def]
  have halg : (a / 2) * gradNormSq v - (3 * lam / 2) * l2NormSq v +
        (b * A ^ 2 / 2) * gradNormSq v - (3 / p) * lpIntegral p v - (1 / 2) * lpIntegral 6 v =
      -((a + b * A ^ 2) * ((-1 / 2 : ℝ) * gradNormSq v + 0 - (1 / 2 : ℝ) * 0) -
        lam * ((-3 / 2 : ℝ) * l2NormSq v - (1 / 2 : ℝ) * 0) -
        ((-3 / p) * lpIntegral p v - (1 / p) * 0) -
        ((-3 / 6 : ℝ) * lpIntegral 6 v - (1 / 6 : ℝ) * 0)) := by ring
  linarith [heq, halg]

/-- First action representation $J_\lambda(v) = \frac{a + b A^2}{3} \|\nabla v\|_2^2$
(`\ref{J-re}`, `main.tex:657`) for weak solutions of `\ref{weak-solu}`. -/
theorem weightedActionJ_eq_third_gradNormSq {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    weightedActionJ a b A p lam v = ((a + b * A ^ 2) / 3) * gradNormSq v := by
  have hpoh := pohozaev_of_weightedWeakEllipticSol hμ hp2 hp6 hsol
  rw [weightedPohozaevP_def] at hpoh
  rw [weightedActionJ_def]
  have halg : (a / 2 * gradNormSq v - lam / 2 * l2NormSq v + b * A ^ 2 / 2 * gradNormSq v -
        1 / p * lpIntegral p v - 1 / 6 * lpIntegral 6 v) - (a + b * A ^ 2) / 3 * gradNormSq v =
      (1 / 3 : ℝ) * (a / 2 * gradNormSq v - 3 * lam / 2 * l2NormSq v +
        b * A ^ 2 / 2 * gradNormSq v - 3 / p * lpIntegral p v - 1 / 2 * lpIntegral 6 v) := by ring
  linarith [hpoh, halg]

/-- Second action decomposition
$J_\lambda(v) = \frac{a + b A^2}{4} \|\nabla v\|_2^2 + \frac{\lambda}{4} \|v\|_2^2 +
\frac{1}{2p} \|v\|_p^p + \frac{1}{12} \|v\|_6^6$ (`\ref{J-re}`, `main.tex:658`) for weak
solutions of `\ref{weak-solu}`. -/
theorem weightedActionJ_eq_quarter_decomp {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    weightedActionJ a b A p lam v =
      ((a + b * A ^ 2) / 4) * gradNormSq v + (lam / 4) * l2NormSq v +
        (1 / (2 * p)) * lpIntegral p v + (1 / 12) * lpIntegral 6 v := by
  have hpoh := pohozaev_of_weightedWeakEllipticSol hμ hp2 hp6 hsol
  rw [weightedPohozaevP_def] at hpoh
  rw [weightedActionJ_def]
  have halg : 4 * ((a / 2 * gradNormSq v - lam / 2 * l2NormSq v +
        b * A ^ 2 / 2 * gradNormSq v - 1 / p * lpIntegral p v - 1 / 6 * lpIntegral 6 v) -
      ((a + b * A ^ 2) / 4 * gradNormSq v + lam / 4 * l2NormSq v +
        1 / (2 * p) * lpIntegral p v + 1 / 12 * lpIntegral 6 v)) =
      2 * (a / 2 * gradNormSq v - 3 * lam / 2 * l2NormSq v +
        b * A ^ 2 / 2 * gradNormSq v - 3 / p * lpIntegral p v - 1 / 2 * lpIntegral 6 v) := by ring
  linarith [hpoh, halg]

/-- Unconstrained Kirchhoff Pohozaev identity $P(u) = 0$ (`Lemma \ref{pohozaev}`) for any weak
solution $(u, \lambda) \in H^1(\mathbb{R}^3) \times \mathbb{R}$ of `\ref{K}` with $a > 0$,
$b \ge 0$, and $2 < p < 6$. -/
theorem kirchhoffP_eq_zero_of_weakKirchhoffSol {a b p lam : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hp2 : 2 < p) (hp6 : p < 6) {u : H1R3}
    (hsol : IsWeakKirchhoffSol a b p u lam) :
    kirchhoffP a b p u = 0 := by
  have hp0 : 0 < p := by linarith
  have hA_sq : ‖TauCeti.W1p.gradient u.1‖ ^ 2 = gradNormSq u := (gradNormSq_def u).symm
  have hμ : 0 < a + b * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    rw [hA_sq]; exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb (gradNormSq_nonneg u))
  have hpoh := pohozaev_of_weightedWeakEllipticSol hμ hp2 hp6
    ((isWeakKirchhoffSol_iff_weighted a b p u lam).mp hsol)
  rw [weightedPohozaevP_def, hA_sq] at hpoh
  have hneh := (isWeakKirchhoffSol_def a b p u lam).mp hsol u
  have hgrad_self : ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient u.1⟫_ℝ = gradNormSq u := by
    rw [real_inner_self_eq_norm_sq, gradNormSq_def]
  have hval_self : ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value u.1⟫_ℝ = l2NormSq u := by
    rw [real_inner_self_eq_norm_sq, l2NormSq_def]
  have hp_self : (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value u.1 x) = lpIntegral p u := by
    rw [lpIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      abs_rpow_sub_two_mul_self_sq hp0 (TauCeti.W1p.value u.1 x))
  have h6_self : (∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value u.1 x) =
      lpIntegral 6 u := by
    rw [lpIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [abs_rpow_six_eq_pow_six (TauCeti.W1p.value u.1 x)]; ring)
  rw [hgrad_self, hval_self, hp_self, h6_self] at hneh
  rw [kirchhoffP_def]
  have hb_eq : 3 / 2 - 3 / p = betaP p := by rw [betaP_def]; field_simp [hp0.ne']
  have hcomb : a * gradNormSq u + b * (gradNormSq u) ^ 2 - betaP p * lpIntegral p u -
        lpIntegral 6 u =
      (3 / 2 : ℝ) * ((a + b * gradNormSq u) * gradNormSq u -
        (lam * l2NormSq u + lpIntegral p u + lpIntegral 6 u)) -
      (a / 2 * gradNormSq u - 3 * lam / 2 * l2NormSq u +
        b * gradNormSq u / 2 * gradNormSq u - 3 / p * lpIntegral p u -
        1 / 2 * lpIntegral 6 u) := by rw [← hb_eq]; ring
  linarith [hneh, hpoh, hcomb]

/-- **Lemma (`\ref{pohozaev}`, `main.tex:193–199`):**
Every normalized weak solution $(u, \lambda) \in S(c) \times \mathbb{R}$ of the Kirchhoff equation
(`\ref{K}`) with $a > 0$, $b > 0$, and $2 < p < 6$ belongs to the Pohozaev manifold $V(c)$. -/
theorem pohozaev_of_weakKirchhoffSol {a b p c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp2 : 2 < p) (hp6 : p < 6) {u : H1R3}
    (hu : u ∈ massSphereS c) (hsol : IsWeakKirchhoffSol a b p u lam) :
    u ∈ pohozaevManifold a b p c :=
  mem_pohozaevManifold_iff.mpr ⟨hu, kirchhoffP_eq_zero_of_weakKirchhoffSol ha hb.le hp2 hp6 hsol⟩

end MainTheorems

end Papers.arxiv_2103_07174
