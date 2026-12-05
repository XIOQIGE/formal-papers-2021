module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.OmegaBarriers
public import Papers.arxiv_2112_00073.OmegaConnectors
public import Papers.arxiv_2112_00073.OmegaNullclines
public import Papers.arxiv_2112_00073.ThetaConnectorsNeg
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2112_00073.BoundStateEquivalence
import Papers.arxiv_2112_00073.CylinderFlows
import Papers.arxiv_2112_00073.SaddleManifoldDeriv
import Papers.arxiv_2112_00073.ThetaConnectors

/-!
# Iteration Theorem and Main Discrete Dirac Spectrum Theorem

This module proves Theorems 3.28 and 2.1 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073`, completing the spectral characterization of the point electron in the
zero-gravity Kerr–Newman spacetime:

1. **Spectral intervals and iteration theorem (Theorem 3.28, `\label{iteration thm}`)**:
   the closed angular-eigenvalue intervals `thetaInterval1`, `thetaInterval2Repaired` (repairing
   the right endpoint `-1/2 + κ - a` in `Draft3.tex:2882` to `-1/2 + κ`), `thetaInterval3`, and
   `thetaInterval4`, together with Banach contraction proofs `iteration_thm_neg` (`N_Θ ≥ 0`,
   `N_Ω ≥ 0`) and `iteration_thm_pos` (`N_Θ ≤ -1`, `N_Ω ≥ 1`) yielding unique simultaneous
   `(Θ, Ω)`-saddles connectors `(E_*, λ_*) ∈ (0, 1) × I` and forbidding connectors with
   `N_Ω ≤ -1` (resp. `N_Ω ≤ 0`).
2. **Separated Dirac bispinor reconstruction and Main Theorem (Theorem 2.1, `\label{main thm}`)**:
   `chandrasekharPsi_solves_diracSeparated_of_boundState` reconstructs the full `L²` separated
   bispinor components `(R₁, R₂, S₁, S₂)` from any `IsSeparatedBoundState` and verifies
   `TRadResidual = 0`, `TAngResidual = 0`, and `diracSeparatedResidual = 0` on `ℝ × (0, π)`.
   `main_thm_nonneg`, `main_thm_neg`, and `main_thm` prove existence and uniqueness of separated
   bound states for `(N_Θ ≥ 0, N_Ω ≥ 0)` and `(N_Θ ≤ -1, N_Ω ≥ 1)` and rule out bound states with
   `N_Ω ≤ -1` (resp. `N_Ω ≤ 0`).
3. **Joint non-vacuity witness**: `main_thm_joint_nonvacuity_witness` instantiates all standing
   hypotheses jointly on `a = 1/8, γ = -1/4, κ = -1/2`.

## Main declarations

* `thetaInterval1`, `thetaInterval2Repaired`, `thetaInterval3`, `thetaInterval4`,
  `thetaRegimeInterval`.
* `iteration_thm_neg`, `iteration_thm_pos`.
* `chandrasekharPsi_solves_diracSeparated_of_boundState`, `boundState_winding_classification`,
  `main_thm_nonneg`, `main_thm_neg`, `main_thm`, `main_thm_joint_nonvacuity_witness`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`):
  Section 3.10 (`I_1, I_2, I_3, I_4` and Theorem `\label{iteration thm}`, Thm. 3.28) and
  Section 2.6 (Theorem `\label{main thm}`, Thm. 2.1).
* Sharp repair of `I_2` (`Draft3.tex:2882`, right endpoint `-1/2 + κ - a` repaired to
  `-1/2 + κ`; see `Papers/arxiv-2112.00073/README.md` (`## Formalization Notes`) and
  `erratum_thm_3_28_I2_counterexample`).
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Closed Spectral Parameter Intervals `I_1, I_2', I_3, I_4` -/

/-- Closed angular spectral interval `I_1` for `N_Θ ≥ 0` and `κ > 0`. -/
def thetaInterval1 (a κ : ℝ) (N_Θ : ℤ) : Set ℝ :=
  Set.Icc (-(2 * (N_Θ : ℝ) + 1) * (1 / 2 + κ) - 2 * a) (-1 / 2 - κ + a)

/-- Repaired closed angular spectral interval `I_2'` for `N_Θ ≥ 0` and `κ < 0`, replacing the
right endpoint `-1/2 + κ - a` in `Draft3.tex:2882` with the sharp upper bound `-1/2 + κ`. -/
def thetaInterval2Repaired (a κ : ℝ) (N_Θ : ℤ) : Set ℝ :=
  Set.Icc (-(2 * (N_Θ : ℝ) + 1) * (1 / 2 - κ) - 2 * a) (-1 / 2 + κ)

/-- Closed angular spectral interval `I_3` for `N_Θ ≤ -1` and `κ > 0`. -/
def thetaInterval3 (a κ : ℝ) (N_Θ : ℤ) : Set ℝ :=
  Set.Icc (1 / 2 + κ - a) (-(2 * (N_Θ : ℝ) + 1) * (1 / 2 + κ) + 2 * a)

/-- Closed angular spectral interval `I_4` for `N_Θ ≤ -1` and `κ < 0`. -/
def thetaInterval4 (a κ : ℝ) (N_Θ : ℤ) : Set ℝ :=
  Set.Icc (1 / 2 - κ - a) (-(2 * (N_Θ : ℝ) + 1) * (1 / 2 - κ) + 2 * a)

/-- Unified closed spectral interval `I` determined by the signs of `N_Θ` and `κ`. -/
def thetaRegimeInterval (a κ : ℝ) (N_Θ : ℤ) : Set ℝ :=
  if 0 ≤ N_Θ then
    if 0 < κ then thetaInterval1 a κ N_Θ else thetaInterval2Repaired a κ N_Θ
  else
    if 0 < κ then thetaInterval3 a κ N_Θ else thetaInterval4 a κ N_Θ

lemma mem_thetaInterval1 {a κ : ℝ} {N_Θ : ℤ} {lam : ℝ} :
    lam ∈ thetaInterval1 a κ N_Θ ↔
      -(2 * (N_Θ : ℝ) + 1) * (1 / 2 + κ) - 2 * a ≤ lam ∧ lam ≤ -1 / 2 - κ + a := Iff.rfl

lemma mem_thetaInterval2Repaired {a κ : ℝ} {N_Θ : ℤ} {lam : ℝ} :
    lam ∈ thetaInterval2Repaired a κ N_Θ ↔
      -(2 * (N_Θ : ℝ) + 1) * (1 / 2 - κ) - 2 * a ≤ lam ∧ lam ≤ -1 / 2 + κ := Iff.rfl

lemma mem_thetaInterval3 {a κ : ℝ} {N_Θ : ℤ} {lam : ℝ} :
    lam ∈ thetaInterval3 a κ N_Θ ↔
      1 / 2 + κ - a ≤ lam ∧ lam ≤ -(2 * (N_Θ : ℝ) + 1) * (1 / 2 + κ) + 2 * a := Iff.rfl

lemma mem_thetaInterval4 {a κ : ℝ} {N_Θ : ℤ} {lam : ℝ} :
    lam ∈ thetaInterval4 a κ N_Θ ↔
      1 / 2 - κ - a ≤ lam ∧ lam ≤ -(2 * (N_Θ : ℝ) + 1) * (1 / 2 - κ) + 2 * a := Iff.rfl

lemma thetaConnectorLam_mem_thetaInterval1 {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) {N_Θ : ℤ} (hN : 0 ≤ N_Θ) :
    thetaConnectorLam a E κ N_Θ ∈ thetaInterval1 a κ N_Θ := by
  have hb := (thetaConnectorLam_bounds_nonneg ha hE hκ.ne' hN).1 hκ
  exact ⟨by linarith, by linarith⟩

lemma thetaConnectorLam_mem_thetaInterval2Repaired {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ < 0) {N_Θ : ℤ} (hN : 0 ≤ N_Θ) :
    thetaConnectorLam a E κ N_Θ ∈ thetaInterval2Repaired a κ N_Θ := by
  have hb := (thetaConnectorLam_bounds_nonneg ha hE hκ.ne hN).2 hκ
  exact ⟨by linarith, by linarith⟩

lemma thetaConnectorLam_mem_thetaInterval3 {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) {N_Θ : ℤ} (hN : N_Θ ≤ -1) :
    thetaConnectorLam a E κ N_Θ ∈ thetaInterval3 a κ N_Θ := by
  have hb := (thetaConnectorLam_bounds_neg ha hE hκ.ne' hN).1 hκ
  exact ⟨by linarith, by linarith⟩

lemma thetaConnectorLam_mem_thetaInterval4 {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ < 0) {N_Θ : ℤ} (hN : N_Θ ≤ -1) :
    thetaConnectorLam a E κ N_Θ ∈ thetaInterval4 a κ N_Θ := by
  have hb := (thetaConnectorLam_bounds_neg ha hE hκ.ne hN).2 hκ
  exact ⟨by linarith, by linarith⟩

lemma thetaConnectorLam_mem_thetaRegimeInterval {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) (N_Θ : ℤ) :
    thetaConnectorLam a E κ N_Θ ∈ thetaRegimeInterval a κ N_Θ := by
  dsimp only [thetaRegimeInterval]
  by_cases hN : 0 ≤ N_Θ <;> by_cases hpos : 0 < κ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact thetaConnectorLam_mem_thetaInterval1 ha hE hpos hN
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h, ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    exact thetaConnectorLam_mem_thetaInterval2Repaired ha hE
      (lt_of_le_of_ne (not_lt.mp hpos) hκ) hN
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact thetaConnectorLam_mem_thetaInterval3 ha hE hpos (by omega)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN, ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    exact thetaConnectorLam_mem_thetaInterval4 ha hE
      (lt_of_le_of_ne (not_lt.mp hpos) hκ) (by omega)

lemma isNegLamOmegaRegime_of_mem_thetaInterval1 {a κ lam : ℝ} {N_Θ : ℤ}
    (hκ : 0 < κ) (hlam : lam ∈ thetaInterval1 a κ N_Θ) :
    IsNegLamOmegaRegime a κ lam :=
  ⟨fun _ ↦ by linarith [hlam.2], fun hneg ↦ absurd hκ (not_lt.mpr hneg.le)⟩

lemma isNegLamOmegaRegime_of_mem_thetaInterval2Repaired {a κ lam : ℝ} {N_Θ : ℤ}
    (hκ : κ < 0) (hlam : lam ∈ thetaInterval2Repaired a κ N_Θ) :
    IsNegLamOmegaRegime a κ lam :=
  ⟨fun hpos ↦ absurd hκ (not_lt.mpr hpos.le), fun _ ↦ by linarith [hlam.2]⟩

lemma isPosLamOmegaRegime_of_mem_thetaInterval3 {a κ lam : ℝ} {N_Θ : ℤ}
    (hκ : 0 < κ) (hlam : lam ∈ thetaInterval3 a κ N_Θ) :
    IsPosLamOmegaRegime a κ lam :=
  ⟨fun _ ↦ hlam.1, fun hneg ↦ absurd hκ (not_lt.mpr hneg.le)⟩

lemma isPosLamOmegaRegime_of_mem_thetaInterval4 {a κ lam : ℝ} {N_Θ : ℤ}
    (hκ : κ < 0) (hlam : lam ∈ thetaInterval4 a κ N_Θ) :
    IsPosLamOmegaRegime a κ lam :=
  ⟨fun hpos ↦ absurd hκ (not_lt.mpr hpos.le), fun _ ↦ hlam.1⟩

lemma isNegLamOmegaRegime_of_mem_thetaRegimeInterval {a κ lam : ℝ} (hκ : κ ≠ 0)
    {N_Θ : ℤ} (hN : 0 ≤ N_Θ) (hlam : lam ∈ thetaRegimeInterval a κ N_Θ) :
    IsNegLamOmegaRegime a κ lam := by
  dsimp only [thetaRegimeInterval] at hlam
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN h)] at hlam
  split_ifs at hlam with hpos
  · exact isNegLamOmegaRegime_of_mem_thetaInterval1 hpos hlam
  · exact isNegLamOmegaRegime_of_mem_thetaInterval2Repaired
      (lt_of_le_of_ne (not_lt.mp hpos) hκ) hlam

lemma isPosLamOmegaRegime_of_mem_thetaRegimeInterval {a κ lam : ℝ} (hκ : κ ≠ 0)
    {N_Θ : ℤ} (hN : N_Θ ≤ -1) (hlam : lam ∈ thetaRegimeInterval a κ N_Θ) :
    IsPosLamOmegaRegime a κ lam := by
  dsimp only [thetaRegimeInterval] at hlam
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hlam
  split_ifs at hlam with hpos
  · exact isPosLamOmegaRegime_of_mem_thetaInterval3 hpos hlam
  · exact isPosLamOmegaRegime_of_mem_thetaInterval4
      (lt_of_le_of_ne (not_lt.mp hpos) hκ) hlam

/-! ### 2. Contraction Fixed-Point Lemma and Iteration Theorem (Theorem 3.28) -/

private lemma exists_unique_fixedPoint_of_contDiffAt_deriv_lt_one
    {c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f (Set.Icc c d) (Set.Icc c d))
    (hf_cd : ∀ x ∈ Set.Icc c d, ContDiffAt ℝ 1 f x)
    (hf_deriv : ∀ x ∈ Set.Icc c d, |deriv f x| < 1) :
    ∃! x ∈ Set.Icc c d, f x = x := by
  rcases eq_or_lt_of_le hcd with rfl | _
  · have hfc : f c = c :=
      le_antisymm (hf_maps ⟨le_rfl, le_rfl⟩).2 (hf_maps ⟨le_rfl, le_rfl⟩).1
    exact ⟨c, ⟨⟨le_rfl, le_rfl⟩, hfc⟩, fun y ⟨hy, _⟩ ↦ le_antisymm hy.2 hy.1⟩
  have hf_cont : ContinuousOn f (Set.Icc c d) :=
    fun x hx ↦ (hf_cd x hx).continuousAt.continuousWithinAt
  have hf_diff : ∀ x ∈ Set.Icc c d, DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf_cd x hx).differentiableAt (by decide)
  have hderiv_cont : ContinuousOn (fun x ↦ |deriv f x|) (Set.Icc c d) := fun x hx ↦ by
    have hfd : ContinuousAt (fderiv ℝ f) x := (hf_cd x hx).continuousAt_fderiv (by decide)
    have h1 : ContinuousAt (fun y ↦ fderiv ℝ f y 1) x := hfd.clm_apply continuousAt_const
    have hd : ContinuousAt (deriv f) x :=
      h1.congr (Eventually.of_forall fun y ↦ fderiv_apply_one_eq_deriv)
    exact hd.abs.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨c, le_rfl, hcd⟩ hderiv_cont
  set K₀ : ℝ := |deriv f x₀|
  have hK₀_lt : K₀ < 1 := hf_deriv x₀ hx₀_mem
  let K : NNReal := ⟨K₀, abs_nonneg _⟩
  have hK_lt : K < 1 := hK₀_lt
  have hLip_pair : ∀ {x y : ℝ}, x ∈ Set.Icc c d → y ∈ Set.Icc c d → x < y →
      dist (f x) (f y) ≤ K₀ * dist x y := by
    intro x y hx hy hxy
    have hsub : Set.Icc x y ⊆ Set.Icc c d := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope f hxy (hf_cont.mono hsub)
      (fun z hz ↦ (hf_diff z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
    have hslope : f y - f x = deriv f ξ * (y - x) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    have hK_xi : |deriv f ξ| ≤ K₀ := hx₀_max (hsub (Ioo_subset_Icc_self hξ_mem))
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y, hslope, abs_mul]
    exact mul_le_mul_of_nonneg_right hK_xi (abs_nonneg _)
  have hLip : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, dist (f x) (f y) ≤ K₀ * dist x y := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hLip_pair hx hy hxy
    · simp
    · simpa only [dist_comm] using hLip_pair hy hx hyx
  let T : Set.Icc c d → Set.Icc c d := hf_maps.restrict f (Set.Icc c d) (Set.Icc c d)
  have hContract : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hLip x.1 x.2 y.1 y.2
  obtain ⟨x_star, hx_mem, hx_fp, _⟩ := hContract.exists_fixedPoint'
    isClosed_Icc.isComplete hf_maps (x := c) ⟨le_rfl, hcd⟩ (edist_ne_top _ _)
  refine ⟨x_star, ⟨hx_mem, hx_fp⟩, fun y ⟨hy_mem, hy_fp⟩ ↦ ?_⟩
  have hsub := hContract.fixedPoint_unique' (x := ⟨y, hy_mem⟩) (y := ⟨x_star, hx_mem⟩)
    (Subtype.ext hy_fp) (Subtype.ext hx_fp)
  exact congrArg Subtype.val hsub

private lemma abs_mul_deriv_lt_one {a b₁ b₂ : ℝ} (ha : 0 < a)
    (hb₁ : |b₁| < 1 / a) (hb₂ : |b₂| < a) : |b₁ * b₂| < 1 := by
  rw [abs_mul]
  have hmul : |b₁| * |b₂| < (1 / a) * a := mul_lt_mul'' hb₁ hb₂ (abs_nonneg _) (abs_nonneg _)
  rwa [one_div_mul_cancel ha.ne'] at hmul

private lemma thetaRegimeInterval_bounds {a κ : ℝ} (ha : 0 < a) (hκ : κ ≠ 0) (N_Θ : ℤ) :
    ∃ c d : ℝ, c ≤ d ∧ thetaRegimeInterval a κ N_Θ = Set.Icc c d := by
  have hc₀ := thetaConnectorLam_mem_thetaRegimeInterval ha
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) hκ N_Θ
  dsimp only [thetaRegimeInterval] at hc₀ ⊢
  by_cases hN : 0 ≤ N_Θ <;> by_cases hpos : 0 < κ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hc₀ ⊢
    exact ⟨_, _, hc₀.1.trans hc₀.2, rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos] at hc₀ ⊢
    exact ⟨_, _, hc₀.1.trans hc₀.2, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hc₀ ⊢
    exact ⟨_, _, hc₀.1.trans hc₀.2, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos] at hc₀ ⊢
    exact ⟨_, _, hc₀.1.trans hc₀.2, rfl⟩

/-- Theorem 3.28 (`\label{iteration thm}`, `N_Θ ≥ 0`, `N_Ω ≥ 0`, `λ < 0` case):
there exist unique `E_* ∈ (0, 1)` and `λ_* ∈ thetaRegimeInterval a κ N_Θ` (`I_1` for `κ > 0`,
repaired `I_2'` for `κ < 0`) solving `E_* = E_{N_Ω}(λ_*)` and `λ_* = λ_{N_Θ}(E_*)`.
Moreover `(E_*, λ_*)` is the unique pair in `(0, 1) × ℝ` admitting simultaneous `(N_Θ, N_Ω)`
saddles connectors, and no `Ω`-saddles connector exists with `M ≤ -1` for any `λ` in
`IsNegLamOmegaRegime a κ λ` (in particular for `λ = λ_{N_Θ}(E)`). -/
theorem iteration_thm_neg {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) {N_Θ N_Ω : ℤ} (hNΘ : 0 ≤ N_Θ) (hNΩ : 0 ≤ N_Ω) :
    let I := thetaRegimeInterval a κ N_Θ
    ∃ E_star ∈ Set.Ioo (0 : ℝ) 1, ∃ lam_star ∈ I,
      lam_star < 0 ∧
      E_star = omegaConnectorEnergy a γ κ lam_star N_Ω ∧
      lam_star = thetaConnectorLam a E_star κ N_Θ ∧
      (∀ E ∈ Set.Icc (0 : ℝ) 1,
        E = omegaConnectorEnergy a γ κ (thetaConnectorLam a E κ N_Θ) N_Ω → E = E_star) ∧
      (∀ lam ∈ I,
        lam = thetaConnectorLam a (omegaConnectorEnergy a γ κ lam N_Ω) κ N_Θ → lam = lam_star) ∧
      (∀ E ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : ℝ,
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam) N_Θ →
        IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω →
        E = E_star ∧ lam = lam_star) ∧
      (∀ lam : ℝ, IsNegLamOmegaRegime a κ lam → ∀ E ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℤ, M ≤ -1 →
        ¬ IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E M) := by
  intro I
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  let φ : ℝ → ℝ := fun E ↦ omegaConnectorEnergy a γ κ (thetaConnectorLam a E κ N_Θ) N_Ω
  let ψ : ℝ → ℝ := fun lam ↦ thetaConnectorLam a (omegaConnectorEnergy a γ κ lam N_Ω) κ N_Θ
  have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro E hE
    have hlam_mem : thetaConnectorLam a E κ N_Θ ∈ I :=
      thetaConnectorLam_mem_thetaRegimeInterval ha hE hκ.ne_zero N_Θ
    have hlam_reg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    exact Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
  have hφ_cd_deriv : ∀ E ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 φ E ∧ |deriv φ E| < 1 := by
    intro E hE
    have hlam_mem : thetaConnectorLam a E κ N_Θ ∈ I :=
      thetaConnectorLam_mem_thetaRegimeInterval ha hE hκ.ne_zero N_Θ
    have hlam_reg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    obtain ⟨h1_cd, h1_bd⟩ := thetaConnectorLam_contDiffAt_deriv ha hE hκ.ne_zero N_Θ
    obtain ⟨h2_cd, h2_bd⟩ := omegaConnectorEnergy_neg_contDiffAt_deriv
      ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    have hcomp : ContDiffAt ℝ 1 φ E :=
      ContDiffAt.comp (f := fun x ↦ thetaConnectorLam a x κ N_Θ)
        (g := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) E h2_cd h1_cd
    refine ⟨hcomp, ?_⟩
    have hd1 : HasDerivAt (fun x ↦ thetaConnectorLam a x κ N_Θ)
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) E) E :=
      (h1_cd.differentiableAt (by decide)).hasDerivAt
    have hd2 : HasDerivAt (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) (thetaConnectorLam a E κ N_Θ))
        (thetaConnectorLam a E κ N_Θ) :=
      (h2_cd.differentiableAt (by decide)).hasDerivAt
    have hd_comp : HasDerivAt φ
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) (thetaConnectorLam a E κ N_Θ) *
          deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) E) E :=
      HasDerivAt.comp (h := fun x ↦ thetaConnectorLam a x κ N_Θ)
        (h₂ := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) E hd2 hd1
    rw [hd_comp.deriv]
    exact abs_mul_deriv_lt_one ha h2_bd h1_bd
  obtain ⟨E_star, ⟨hE_icc, hE_fp⟩, hE_uniq⟩ := exists_unique_fixedPoint_of_contDiffAt_deriv_lt_one
    (zero_le_one : (0 : ℝ) ≤ 1) hφ_maps (fun E hE ↦ (hφ_cd_deriv E hE).1)
    (fun E hE ↦ (hφ_cd_deriv E hE).2)
  obtain ⟨c, d, hcd, hI_eq⟩ := thetaRegimeInterval_bounds ha hκ.ne_zero N_Θ
  have hψ_maps : Set.MapsTo ψ (Set.Icc c d) (Set.Icc c d) := by
    intro lam hlam
    rw [← hI_eq] at hlam ⊢
    have hlam_reg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam
    have hE_icc' := Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
    exact thetaConnectorLam_mem_thetaRegimeInterval ha hE_icc' hκ.ne_zero N_Θ
  have hψ_cd_deriv : ∀ lam ∈ Set.Icc c d, ContDiffAt ℝ 1 ψ lam ∧ |deriv ψ lam| < 1 := by
    intro lam hlam
    rw [← hI_eq] at hlam
    have hlam_reg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam
    have hE_icc' := Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
    obtain ⟨h1_cd, h1_bd⟩ := omegaConnectorEnergy_neg_contDiffAt_deriv
      ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    obtain ⟨h2_cd, h2_bd⟩ := thetaConnectorLam_contDiffAt_deriv ha hE_icc' hκ.ne_zero N_Θ
    have hcomp : ContDiffAt ℝ 1 ψ lam :=
      ContDiffAt.comp (f := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (g := fun x ↦ thetaConnectorLam a x κ N_Θ) lam h2_cd h1_cd
    refine ⟨hcomp, ?_⟩
    have hd1 : HasDerivAt (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) lam) lam :=
      (h1_cd.differentiableAt (by decide)).hasDerivAt
    have hd2 : HasDerivAt (fun x ↦ thetaConnectorLam a x κ N_Θ)
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) (omegaConnectorEnergy a γ κ lam N_Ω))
        (omegaConnectorEnergy a γ κ lam N_Ω) :=
      (h2_cd.differentiableAt (by decide)).hasDerivAt
    have hd_comp : HasDerivAt ψ
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) (omegaConnectorEnergy a γ κ lam N_Ω) *
          deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) lam) lam :=
      HasDerivAt.comp (h := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (h₂ := fun x ↦ thetaConnectorLam a x κ N_Θ) lam hd2 hd1
    rw [hd_comp.deriv, mul_comm]
    exact abs_mul_deriv_lt_one ha h1_bd h2_bd
  obtain ⟨lam_star, ⟨hlam_mem, hlam_fp⟩, hlam_uniq⟩ :=
    exists_unique_fixedPoint_of_contDiffAt_deriv_lt_one hcd hψ_maps
      (fun lam hlam ↦ (hψ_cd_deriv lam hlam).1)
      (fun lam hlam ↦ (hψ_cd_deriv lam hlam).2)
  rw [← hI_eq] at hlam_mem hlam_uniq
  have hlam_reg_star := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
  have hE_star_eq : omegaConnectorEnergy a γ κ lam_star N_Ω = E_star := by
    have hE_mem : omegaConnectorEnergy a γ κ lam_star N_Ω ∈ Set.Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self
        (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam_reg_star hNΩ)
    have hfp : φ (omegaConnectorEnergy a γ κ lam_star N_Ω) =
        omegaConnectorEnergy a γ κ lam_star N_Ω := by
      dsimp only [φ]
      change omegaConnectorEnergy a γ κ (ψ lam_star) N_Ω = _
      rw [hlam_fp]
    exact hE_uniq (omegaConnectorEnergy a γ κ lam_star N_Ω) ⟨hE_mem, hfp⟩
  have hE_ioo : E_star ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hE_star_eq]
    exact omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam_reg_star hNΩ
  have hlam_star_eq : lam_star = thetaConnectorLam a E_star κ N_Θ := by
    rw [← hE_star_eq]
    exact hlam_fp.symm
  refine ⟨E_star, hE_ioo, lam_star, hlam_mem, hlam_reg_star.neg ha_lt hκ,
    hE_star_eq.symm, hlam_star_eq,
    fun E hE hfp ↦ hE_uniq E ⟨hE, hfp.symm⟩,
    fun lam hlam hfp ↦ hlam_uniq lam ⟨hlam, hfp.symm⟩, ?_, ?_⟩
  · intro E hE lam hΘ_conn hΩ_conn
    have hlam_eq : lam = thetaConnectorLam a E κ N_Θ := thetaConnectorLam_unique hκ.ne_zero hΘ_conn
    have hE_eq : E = omegaConnectorEnergy a γ κ lam N_Ω := omegaConnectorEnergy_unique ha hE hΩ_conn
    have hE_is : E = E_star :=
      hE_uniq E ⟨Ioo_subset_Icc_self hE, by dsimp [φ]; rw [← hlam_eq, ← hE_eq]⟩
    refine ⟨hE_is, ?_⟩
    rw [hlam_eq, hE_is, ← hlam_star_eq]
  · intro lam hlam_reg E hE M hM hconn
    have hw_eq := isSaddlesConnector_windingNumber_of_tendsto (omegaFlow_isCylinderReg a γ κ lam)
      (xiOfTau_isBaseFlow a γ κ lam) (omegaFlow_hasCylinderEquilibria ha γ κ lam) hE hconn
    have hlam_bd := hlam_reg.le_neg_half_sub_abs_add ha.le hκ
    have hw_ge := omega_windingNumber_ge_zero ha ha_max hγ_min hγ hκ hlam_bd hE
    omega

/-- Theorem 3.28 (`\label{iteration thm}`, `N_Θ ≤ -1`, `N_Ω ≥ 1`, `λ > 0` case):
there exist unique `E_* ∈ (0, 1)` and `λ_* ∈ thetaRegimeInterval a κ N_Θ` (`I_3` for `κ > 0`,
`I_4` for `κ < 0`) solving `E_* = E_{N_Ω}(λ_*)` and `λ_* = λ_{N_Θ}(E_*)`. Moreover `(E_*, λ_*)` is
the unique pair in `(0, 1) × ℝ` admitting simultaneous `(N_Θ, N_Ω)` saddles connectors, and no
`Ω`-saddles connector exists with `M ≤ 0` for any `λ` in `IsPosLamOmegaRegime a κ λ`. -/
theorem iteration_thm_pos {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) {N_Θ N_Ω : ℤ} (hNΘ : N_Θ ≤ -1) (hNΩ : 1 ≤ N_Ω) :
    let I := thetaRegimeInterval a κ N_Θ
    ∃ E_star ∈ Set.Ioo (0 : ℝ) 1, ∃ lam_star ∈ I,
      0 < lam_star ∧
      E_star = omegaConnectorEnergy a γ κ lam_star N_Ω ∧
      lam_star = thetaConnectorLam a E_star κ N_Θ ∧
      (∀ E ∈ Set.Icc (0 : ℝ) 1,
        E = omegaConnectorEnergy a γ κ (thetaConnectorLam a E κ N_Θ) N_Ω → E = E_star) ∧
      (∀ lam ∈ I,
        lam = thetaConnectorLam a (omegaConnectorEnergy a γ κ lam N_Ω) κ N_Θ → lam = lam_star) ∧
      (∀ E ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : ℝ,
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam) N_Θ →
        IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω →
        E = E_star ∧ lam = lam_star) ∧
      (∀ lam : ℝ, IsPosLamOmegaRegime a κ lam → ∀ E ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℤ, M ≤ 0 →
        ¬ IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E M) := by
  intro I
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  let φ : ℝ → ℝ := fun E ↦ omegaConnectorEnergy a γ κ (thetaConnectorLam a E κ N_Θ) N_Ω
  let ψ : ℝ → ℝ := fun lam ↦ thetaConnectorLam a (omegaConnectorEnergy a γ κ lam N_Ω) κ N_Θ
  have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro E hE
    have hlam_mem : thetaConnectorLam a E κ N_Θ ∈ I :=
      thetaConnectorLam_mem_thetaRegimeInterval ha hE hκ.ne_zero N_Θ
    have hlam_reg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    exact Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
  have hφ_cd_deriv : ∀ E ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 φ E ∧ |deriv φ E| < 1 := by
    intro E hE
    have hlam_mem : thetaConnectorLam a E κ N_Θ ∈ I :=
      thetaConnectorLam_mem_thetaRegimeInterval ha hE hκ.ne_zero N_Θ
    have hlam_reg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    obtain ⟨h1_cd, h1_bd⟩ := thetaConnectorLam_contDiffAt_deriv ha hE hκ.ne_zero N_Θ
    obtain ⟨h2_cd, h2_bd⟩ := omegaConnectorEnergy_pos_contDiffAt_deriv
      ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    have hcomp : ContDiffAt ℝ 1 φ E :=
      ContDiffAt.comp (f := fun x ↦ thetaConnectorLam a x κ N_Θ)
        (g := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) E h2_cd h1_cd
    refine ⟨hcomp, ?_⟩
    have hd1 : HasDerivAt (fun x ↦ thetaConnectorLam a x κ N_Θ)
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) E) E :=
      (h1_cd.differentiableAt (by decide)).hasDerivAt
    have hd2 : HasDerivAt (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) (thetaConnectorLam a E κ N_Θ))
        (thetaConnectorLam a E κ N_Θ) :=
      (h2_cd.differentiableAt (by decide)).hasDerivAt
    have hd_comp : HasDerivAt φ
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) (thetaConnectorLam a E κ N_Θ) *
          deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) E) E :=
      HasDerivAt.comp (h := fun x ↦ thetaConnectorLam a x κ N_Θ)
        (h₂ := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) E hd2 hd1
    rw [hd_comp.deriv]
    exact abs_mul_deriv_lt_one ha h2_bd h1_bd
  obtain ⟨E_star, ⟨hE_icc, hE_fp⟩, hE_uniq⟩ := exists_unique_fixedPoint_of_contDiffAt_deriv_lt_one
    (zero_le_one : (0 : ℝ) ≤ 1) hφ_maps (fun E hE ↦ (hφ_cd_deriv E hE).1)
    (fun E hE ↦ (hφ_cd_deriv E hE).2)
  obtain ⟨c, d, hcd, hI_eq⟩ := thetaRegimeInterval_bounds ha hκ.ne_zero N_Θ
  have hψ_maps : Set.MapsTo ψ (Set.Icc c d) (Set.Icc c d) := by
    intro lam hlam
    rw [← hI_eq] at hlam ⊢
    have hlam_reg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam
    have hE_icc' := Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
    exact thetaConnectorLam_mem_thetaRegimeInterval ha hE_icc' hκ.ne_zero N_Θ
  have hψ_cd_deriv : ∀ lam ∈ Set.Icc c d, ContDiffAt ℝ 1 ψ lam ∧ |deriv ψ lam| < 1 := by
    intro lam hlam
    rw [← hI_eq] at hlam
    have hlam_reg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam
    have hE_icc' := Ioo_subset_Icc_self
      (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam_reg hNΩ)
    obtain ⟨h1_cd, h1_bd⟩ := omegaConnectorEnergy_pos_contDiffAt_deriv
      ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    obtain ⟨h2_cd, h2_bd⟩ := thetaConnectorLam_contDiffAt_deriv ha hE_icc' hκ.ne_zero N_Θ
    have hcomp : ContDiffAt ℝ 1 ψ lam :=
      ContDiffAt.comp (f := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (g := fun x ↦ thetaConnectorLam a x κ N_Θ) lam h2_cd h1_cd
    refine ⟨hcomp, ?_⟩
    have hd1 : HasDerivAt (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) lam) lam :=
      (h1_cd.differentiableAt (by decide)).hasDerivAt
    have hd2 : HasDerivAt (fun x ↦ thetaConnectorLam a x κ N_Θ)
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) (omegaConnectorEnergy a γ κ lam N_Ω))
        (omegaConnectorEnergy a γ κ lam N_Ω) :=
      (h2_cd.differentiableAt (by decide)).hasDerivAt
    have hd_comp : HasDerivAt ψ
        (deriv (fun x ↦ thetaConnectorLam a x κ N_Θ) (omegaConnectorEnergy a γ κ lam N_Ω) *
          deriv (fun l ↦ omegaConnectorEnergy a γ κ l N_Ω) lam) lam :=
      HasDerivAt.comp (h := fun l ↦ omegaConnectorEnergy a γ κ l N_Ω)
        (h₂ := fun x ↦ thetaConnectorLam a x κ N_Θ) lam hd2 hd1
    rw [hd_comp.deriv, mul_comm]
    exact abs_mul_deriv_lt_one ha h1_bd h2_bd
  obtain ⟨lam_star, ⟨hlam_mem, hlam_fp⟩, hlam_uniq⟩ :=
    exists_unique_fixedPoint_of_contDiffAt_deriv_lt_one hcd hψ_maps
      (fun lam hlam ↦ (hψ_cd_deriv lam hlam).1)
      (fun lam hlam ↦ (hψ_cd_deriv lam hlam).2)
  rw [← hI_eq] at hlam_mem hlam_uniq
  have hlam_reg_star := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
  have hE_star_eq : omegaConnectorEnergy a γ κ lam_star N_Ω = E_star := by
    have hE_mem : omegaConnectorEnergy a γ κ lam_star N_Ω ∈ Set.Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self
        (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam_reg_star hNΩ)
    have hfp : φ (omegaConnectorEnergy a γ κ lam_star N_Ω) =
        omegaConnectorEnergy a γ κ lam_star N_Ω := by
      dsimp only [φ]
      change omegaConnectorEnergy a γ κ (ψ lam_star) N_Ω = _
      rw [hlam_fp]
    exact hE_uniq (omegaConnectorEnergy a γ κ lam_star N_Ω) ⟨hE_mem, hfp⟩
  have hE_ioo : E_star ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hE_star_eq]
    exact omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam_reg_star hNΩ
  have hlam_star_eq : lam_star = thetaConnectorLam a E_star κ N_Θ := by
    rw [← hE_star_eq]
    exact hlam_fp.symm
  refine ⟨E_star, hE_ioo, lam_star, hlam_mem, hlam_reg_star.pos ha_lt hκ,
    hE_star_eq.symm, hlam_star_eq,
    fun E hE hfp ↦ hE_uniq E ⟨hE, hfp.symm⟩,
    fun lam hlam hfp ↦ hlam_uniq lam ⟨hlam, hfp.symm⟩, ?_, ?_⟩
  · intro E hE lam hΘ_conn hΩ_conn
    have hlam_eq : lam = thetaConnectorLam a E κ N_Θ := thetaConnectorLam_unique hκ.ne_zero hΘ_conn
    have hE_eq : E = omegaConnectorEnergy a γ κ lam N_Ω := omegaConnectorEnergy_unique ha hE hΩ_conn
    have hE_is : E = E_star :=
      hE_uniq E ⟨Ioo_subset_Icc_self hE, by dsimp [φ]; rw [← hlam_eq, ← hE_eq]⟩
    refine ⟨hE_is, ?_⟩
    rw [hlam_eq, hE_is, ← hlam_star_eq]
  · intro lam hlam_reg E hE M hM hconn
    have hw_eq := isSaddlesConnector_windingNumber_of_tendsto (omegaFlow_isCylinderReg a γ κ lam)
      (xiOfTau_isBaseFlow a γ κ lam) (omegaFlow_hasCylinderEquilibria ha γ κ lam) hE hconn
    have hlam_bd := hlam_reg.ge_half_add_abs_sub hκ
    have hw_ge := omega_windingNumber_ge_one ha ha_max hγ_min hγ hκ hlam_bd hE
    omega

/-! ### 3. Bispinor Dirac Solution and Main Theorem (Theorem 2.1) -/

private lemma ofReal_cos_sub_I_mul_sin (x : ℝ) :
    ((Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ)) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [show (-Complex.I * (x : ℂ)) = (((-x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma ofReal_cos_add_I_mul_sin (x : ℝ) :
    ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [show (Complex.I * (x : ℂ)) = ((x : ℂ) * Complex.I) by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Any separated `L²` bound state `(R, Ω, S, Θ)` yields complex radial spinor components
`R₁ = R e^{-i Ω / 2} = (u - i v)/√2`, `R₂ = R e^{i Ω / 2} = (u + i v)/√2` and real angular
spinor components `S₁ = S cos(Θ / 2)`, `S₂ = S sin(Θ / 2)` solving `(T_rad - E) R⃗ = 0` on `ℝ`,
`(T_ang - λ) S⃗ = 0` on `(0, π)`, and the 4-component separated Dirac equation `(R̂ + Â) Ψ̂ = 0`
on `ℝ × (0, π)`, with all components in `L²`. -/
theorem chandrasekharPsi_solves_diracSeparated_of_boundState
    {E κ γ a lam : ℝ} (ha : 0 < a) {R Ω S Θ : ℝ → ℝ}
    (h : IsSeparatedBoundState E κ γ a lam R Ω S Θ) :
    let u : ℝ → ℝ := fun r ↦ Real.sqrt 2 * R r * Real.cos (Ω r / 2)
    let v : ℝ → ℝ := fun r ↦ Real.sqrt 2 * R r * Real.sin (Ω r / 2)
    let R₁ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (-Complex.I * ((Ω r / 2 : ℝ) : ℂ))
    let R₂ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (Complex.I * ((Ω r / 2 : ℝ) : ℂ))
    let S₁ : ℝ → ℝ := fun θ ↦ S θ * Real.cos (Θ θ / 2)
    let S₂ : ℝ → ℝ := fun θ ↦ S θ * Real.sin (Θ θ / 2)
    (∀ r : ℝ,
      R₁ r = ((u r : ℂ) - Complex.I * (v r : ℂ)) / (Real.sqrt 2 : ℂ) ∧
      R₂ r = ((u r : ℂ) + Complex.I * (v r : ℂ)) / (Real.sqrt 2 : ℂ)) ∧
    (∀ r : ℝ, ∃ R₁' R₂' : ℂ, HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧
      TRadResidual E κ γ a 1 (lam : ℂ) (R₁ r) (R₂ r) R₁' R₂' r = 0) ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ S₁' S₂' : ℝ, HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
      TAngResidual E κ a 1 lam (S₁ θ) (S₂ θ) S₁' S₂' θ = 0) ∧
    (∀ r : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ R₁' R₂' : ℂ, ∃ S₁' S₂' : ℝ,
      HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧ HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
      diracSeparatedResidual E κ γ a 1 (R₁ r) (R₂ r) R₁' R₂'
        (S₁ θ) (S₂ θ) S₁' S₂' r θ = 0) ∧
    (MemLp u 2 volume ∧ MemLp v 2 volume ∧ MemLp R₁ 2 volume ∧ MemLp R₂ 2 volume ∧
      MemLp S₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
      MemLp S₂ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) := by
  intro u v R₁ R₂ S₁ S₂
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hR_eq_uv : ∀ r : ℝ,
      R₁ r = ((u r : ℂ) - Complex.I * (v r : ℂ)) / (Real.sqrt 2 : ℂ) ∧
      R₂ r = ((u r : ℂ) + Complex.I * (v r : ℂ)) / (Real.sqrt 2 : ℂ) := fun r ↦ by
    dsimp only [R₁, R₂, u, v]
    rw [← ofReal_cos_sub_I_mul_sin (Ω r / 2), ← ofReal_cos_add_I_mul_sin (Ω r / 2)]
    constructor <;> · push_cast; field_simp [hs2_ne]
  have hR_deriv : ∀ r : ℝ, HasDerivAt R (R r * pruferRRHS a 1 lam r (Ω r)) r := fun r ↦ by
    have hd := (h.R_deriv r).exp
    have heq : (fun x ↦ Real.exp (Real.log (R x))) = R := funext fun x ↦ Real.exp_log (h.R_pos x)
    rw [heq] at hd
    rwa [Real.exp_log (h.R_pos r)] at hd
  have hS_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt S (S θ * pruferSRHS E κ a 1 θ (Θ θ)) θ := fun θ hθ ↦ by
    have hd := (h.S_deriv θ hθ).exp
    have heq : (fun x ↦ Real.exp (Real.log (S x))) =ᶠ[𝓝 θ] S := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
      exact Real.exp_log (h.S_pos x hx)
    have hd' := hd.congr_of_eventuallyEq heq.symm
    rwa [Real.exp_log (h.S_pos θ hθ)] at hd'
  have hrad_res : ∀ r : ℝ, ∃ R₁' R₂' : ℂ, HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧
      TRadResidual E κ γ a 1 (lam : ℂ) (R₁ r) (R₂ r) R₁' R₂' r = 0 := by
    intro r
    let R' := R r * pruferRRHS a 1 lam r (Ω r)
    let Ω' := pruferOmRHS E κ γ a 1 lam r (Ω r)
    let u' := Real.sqrt 2 * (R' * Real.cos (Ω r / 2) - R r * (Ω' / 2) * Real.sin (Ω r / 2))
    let v' := Real.sqrt 2 * (R' * Real.sin (Ω r / 2) + R r * (Ω' / 2) * Real.cos (Ω r / 2))
    have hcos_om : HasDerivAt (fun x ↦ Real.cos (Ω x / 2))
        (-Real.sin (Ω r / 2) * (Ω' / 2)) r := by
      simpa [Ω'] using ((h.om_deriv r).div_const 2).cos
    have hsin_om : HasDerivAt (fun x ↦ Real.sin (Ω x / 2))
        (Real.cos (Ω r / 2) * (Ω' / 2)) r := by
      simpa [Ω'] using ((h.om_deriv r).div_const 2).sin
    have hu_d : HasDerivAt u u' r := by
      have hd := (((hR_deriv r).const_mul (Real.sqrt 2)).mul hcos_om)
      refine hd.congr_deriv ?_
      dsimp only [u', R', Ω']; ring
    have hv_d : HasDerivAt v v' r := by
      have hd := (((hR_deriv r).const_mul (Real.sqrt 2)).mul hsin_om)
      refine hd.congr_deriv ?_
      dsimp only [v', R', Ω']; ring
    let R₁' : ℂ := ((u' : ℂ) - Complex.I * (v' : ℂ)) / (Real.sqrt 2 : ℂ)
    let R₂' : ℂ := ((u' : ℂ) + Complex.I * (v' : ℂ)) / (Real.sqrt 2 : ℂ)
    have hR₁_d : HasDerivAt R₁ R₁' r := by
      have hsub : HasDerivAt (fun x ↦ ((u x : ℂ) - Complex.I * (v x : ℂ)) / (Real.sqrt 2 : ℂ))
          R₁' r :=
        ((hu_d.ofReal_comp.sub (hv_d.ofReal_comp.const_mul Complex.I)).div_const (Real.sqrt 2 : ℂ))
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hR_eq_uv x).1)
    have hR₂_d : HasDerivAt R₂ R₂' r := by
      have hadd : HasDerivAt (fun x ↦ ((u x : ℂ) + Complex.I * (v x : ℂ)) / (Real.sqrt 2 : ℂ))
          R₂' r :=
        ((hu_d.ofReal_comp.add (hv_d.ofReal_comp.const_mul Complex.I)).div_const (Real.sqrt 2 : ℂ))
      exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hR_eq_uv x).2)
    have hH : HRadResidual E κ γ a 1 lam (u r) (v r) u' v' r = 0 :=
      (rad_ode_iff_prufer (h.R_pos r).ne').mpr
        ⟨rfl, by dsimp [R']; rw [mul_comm, mul_div_cancel_right₀ _ (h.R_pos r).ne']⟩
    have hT : TRadResidual E κ γ a 1 (lam : ℂ) (R₁ r) (R₂ r) R₁' R₂' r = 0 := by
      rw [(hR_eq_uv r).1, (hR_eq_uv r).2]
      exact (TRadResidual_iff_HRadResidual).mpr hH
    exact ⟨R₁', R₂', hR₁_d, hR₂_d, hT⟩
  have hang_res : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∃ S₁' S₂' : ℝ, HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
      TAngResidual E κ a 1 lam (S₁ θ) (S₂ θ) S₁' S₂' θ = 0 := by
    intro θ hθ
    let S' := S θ * pruferSRHS E κ a 1 θ (Θ θ)
    let Θ' := pruferThetaRHS E κ a 1 lam θ (Θ θ)
    let S₁' := S' * Real.cos (Θ θ / 2) - S θ * (Θ' / 2) * Real.sin (Θ θ / 2)
    let S₂' := S' * Real.sin (Θ θ / 2) + S θ * (Θ' / 2) * Real.cos (Θ θ / 2)
    have hcos_th : HasDerivAt (fun x ↦ Real.cos (Θ x / 2))
        (-Real.sin (Θ θ / 2) * (Θ' / 2)) θ := by
      simpa [Θ'] using ((h.th_deriv θ hθ).div_const 2).cos
    have hsin_th : HasDerivAt (fun x ↦ Real.sin (Θ x / 2))
        (Real.cos (Θ θ / 2) * (Θ' / 2)) θ := by
      simpa [Θ'] using ((h.th_deriv θ hθ).div_const 2).sin
    have hS₁_d : HasDerivAt S₁ S₁' θ := by
      have hd := (hS_deriv θ hθ).mul hcos_th
      refine hd.congr_deriv ?_
      dsimp only [S₁', S', Θ']; ring
    have hS₂_d : HasDerivAt S₂ S₂' θ := by
      have hd := (hS_deriv θ hθ).mul hsin_th
      refine hd.congr_deriv ?_
      dsimp only [S₂', S', Θ']; ring
    have hT : TAngResidual E κ a 1 lam (S₁ θ) (S₂ θ) S₁' S₂' θ = 0 :=
      (ang_ode_iff_prufer (h.S_pos θ hθ).ne').mpr
        ⟨rfl, by dsimp [S']; rw [mul_comm, mul_div_cancel_right₀ _ (h.S_pos θ hθ).ne']⟩
    exact ⟨S₁', S₂', hS₁_d, hS₂_d, hT⟩
  have hdirac_res : ∀ r : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ R₁' R₂' : ℂ, ∃ S₁' S₂' : ℝ,
      HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧ HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
      diracSeparatedResidual E κ γ a 1 (R₁ r) (R₂ r) R₁' R₂'
        (S₁ θ) (S₂ θ) S₁' S₂' r θ = 0 := by
    intro r θ hθ
    obtain ⟨R₁', R₂', hR₁', hR₂', hrad⟩ := hrad_res r
    obtain ⟨S₁', S₂', hS₁', hS₂', hang⟩ := hang_res θ hθ
    exact ⟨R₁', R₂', S₁', S₂', hR₁', hR₂', hS₁', hS₂',
      solves_diracSeparatedEq_of_rad_ang ha.ne' hrad hang⟩
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun r ↦ (hR_deriv r).continuousAt
  have hΩ_cont : Continuous Ω :=
    continuous_iff_continuousAt.mpr fun r ↦ (h.om_deriv r).continuousAt
  have hu_lp : MemLp u 2 volume :=
    (memLp_two_rad_uv_iff hR_cont.aestronglyMeasurable hΩ_cont.measurable).mpr h.R_memLp |>.1
  have hv_lp : MemLp v 2 volume :=
    (memLp_two_rad_uv_iff hR_cont.aestronglyMeasurable hΩ_cont.measurable).mpr h.R_memLp |>.2
  have hR₁_lp : MemLp R₁ 2 volume := by
    have heq : R₁ = fun r ↦ (Real.sqrt 2 : ℂ)⁻¹ * ((u r : ℂ) - Complex.I * (v r : ℂ)) :=
      funext fun r ↦ by rw [(hR_eq_uv r).1, div_eq_inv_mul]
    rw [heq]
    exact (hu_lp.ofReal.sub (hv_lp.ofReal.const_mul Complex.I)).const_mul (Real.sqrt 2 : ℂ)⁻¹
  have hR₂_lp : MemLp R₂ 2 volume := by
    have heq : R₂ = fun r ↦ (Real.sqrt 2 : ℂ)⁻¹ * ((u r : ℂ) + Complex.I * (v r : ℂ)) :=
      funext fun r ↦ by rw [(hR_eq_uv r).2, div_eq_inv_mul]
    rw [heq]
    exact (hu_lp.ofReal.add (hv_lp.ofReal.const_mul Complex.I)).const_mul (Real.sqrt 2 : ℂ)⁻¹
  have hS_cont : ContinuousOn S (Set.Ioo 0 Real.pi) :=
    fun θ hθ ↦ (hS_deriv θ hθ).continuousAt.continuousWithinAt
  have hΘ_cont : ContinuousOn Θ (Set.Ioo 0 Real.pi) :=
    fun θ hθ ↦ (h.th_deriv θ hθ).continuousAt.continuousWithinAt
  have hS₁_cont : ContinuousOn S₁ (Set.Ioo 0 Real.pi) :=
    hS_cont.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.comp
      hΘ_cont (fun _ _ ↦ mem_univ _))
  have hS₂_cont : ContinuousOn S₂ (Set.Ioo 0 Real.pi) :=
    hS_cont.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn.comp
      hΘ_cont (fun _ _ ↦ mem_univ _))
  have hS₁_lp : MemLp S₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine h.S_memLp.mono (hS₁_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [S₁]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hS₂_lp : MemLp S₂ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine h.S_memLp.mono (hS₂_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [S₂]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  exact ⟨hR_eq_uv, hrad_res, hang_res, hdirac_res, hu_lp, hv_lp, hR₁_lp, hR₂_lp, hS₁_lp, hS₂_lp⟩

/-- Winding-number classification for ANY separated `L²` bound state with `E ∈ (0, 1)`:
if `N_Θ ≥ 0` then `N_Ω ≥ 0`, and if `N_Θ ≤ -1` then `N_Ω ≥ 1`. -/
theorem boundState_winding_classification {a γ κ E lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hE : E ∈ Set.Ioo (0 : ℝ) 1) {R Ω S Θ : ℝ → ℝ}
    (h : IsSeparatedBoundState E κ γ a lam R Ω S Θ) :
    let N_Θ := windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam)
    let N_Ω := windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E
    IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam) N_Θ ∧
    IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω ∧
    (0 ≤ N_Θ → 0 ≤ N_Ω) ∧
    (N_Θ ≤ -1 → 1 ≤ N_Ω) := by
  intro N_Θ N_Ω
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  obtain ⟨nθ, nω, hΘ_conn, hΩ_conn⟩ :=
    isSeparatedBoundState_saddlesConnectors_with_winding ha ha_lt hγ hκ hE h
  have hnθ : nθ = N_Θ :=
    (isSaddlesConnector_windingNumber_of_tendsto (thetaFlow_isCylinderReg a E κ)
      (thetaOfTau_isBaseFlow a E κ) (thetaFlow_hasCylinderEquilibria a E hκ.ne_zero)
      (by simp : -lam ∈ (thetaFlow a E κ).I) hΘ_conn).symm
  have hnω : nω = N_Ω :=
    (isSaddlesConnector_windingNumber_of_tendsto (omegaFlow_isCylinderReg a γ κ lam)
      (xiOfTau_isBaseFlow a γ κ lam) (omegaFlow_hasCylinderEquilibria ha γ κ lam) hE hΩ_conn).symm
  subst hnθ hnω
  have hlam_eq := thetaConnectorLam_unique hκ.ne_zero hΘ_conn
  refine ⟨hΘ_conn, hΩ_conn, fun hN_nonneg ↦ ?_, fun hN_neg ↦ ?_⟩
  · have hmem := thetaConnectorLam_mem_thetaRegimeInterval ha (Ioo_subset_Icc_self hE)
      hκ.ne_zero N_Θ
    rw [← hlam_eq] at hmem
    have hreg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hN_nonneg hmem
    exact omega_windingNumber_ge_zero ha ha_max hγ_min hγ hκ
      (hreg.le_neg_half_sub_abs_add ha.le hκ) hE
  · have hmem := thetaConnectorLam_mem_thetaRegimeInterval ha (Ioo_subset_Icc_self hE)
      hκ.ne_zero N_Θ
    rw [← hlam_eq] at hmem
    have hreg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hN_neg hmem
    exact omega_windingNumber_ge_one ha ha_max hγ_min hγ hκ
      (hreg.ge_half_add_abs_sub hκ) hE

/-- First branch of Theorem 2.1 (`\label{main thm}`, `N_Θ ≥ 0`):
for every `N_Θ ≥ 0` and `N_Ω ≥ 0`, there is a unique `(E_*, λ_*) ∈ (0, 1) × ℝ` and an `L²`
separated Dirac bound state `(R, Ω, S, Θ)` solving `(2.23)`–`(2.26)` and the separated 4-component
Dirac equation `(R̂ + Â) Ψ̂ = 0` with winding numbers `N_Θ` and `N_Ω`; there are no separated
bound states (`E ∈ (0, 1)`) with `N_Θ ≥ 0` and `N_Ω ≤ -1`. -/
theorem main_thm_nonneg {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) :
    (∀ (N_Θ N_Ω : ℤ), 0 ≤ N_Θ → 0 ≤ N_Ω →
      ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        lam ∈ thetaRegimeInterval a κ N_Θ ∧
        lam < 0 ∧
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam) N_Θ ∧
        IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω ∧
        (∀ E' ∈ Set.Ioo (0 : ℝ) 1, ∀ lam' : ℝ,
          IsSaddlesConnector (thetaFlow a E' κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
            (-lam') N_Θ →
          IsSaddlesConnector (omegaFlow a γ κ lam') xiOfTau sMinusOm sPlusOm E' N_Ω →
          E' = E ∧ lam' = lam)) ∧
    (∀ (N_Θ N_Ω : ℤ), 0 ≤ N_Θ → N_Ω ≤ -1 →
      ¬ ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω) := by
  refine ⟨fun N_Θ N_Ω hNΘ hNΩ ↦ ?_, fun N_Θ N_Ω hNΘ hNΩ h_ex ↦ ?_⟩
  · obtain ⟨E_star, hE_ioo, lam_star, hlam_mem, hlam_neg, hE_eq, hlam_eq, _, _, huniq, _⟩ :=
      iteration_thm_neg ha ha_max hγ_min hγ hκ hNΘ hNΩ
    have hlam_reg := isNegLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    have hΘ_conn : IsSaddlesConnector (thetaFlow a E_star κ) thetaOfTau
        (thetaSMinus κ) (thetaSPlus κ) (-lam_star) N_Θ := by
      rw [hlam_eq]
      exact thetaConnectorLam_isSaddlesConnector ha (Ioo_subset_Icc_self hE_ioo) hκ.ne_zero N_Θ
    have hΩ_conn : IsSaddlesConnector (omegaFlow a γ κ lam_star) xiOfTau
        sMinusOm sPlusOm E_star N_Ω := by
      rw [hE_eq]
      exact omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    obtain ⟨R, Ω, S, Θ, hbs, _, _⟩ :=
      exists_separatedBoundState_of_saddlesConnectors ha hκ.ne_zero hE_ioo hΘ_conn hΩ_conn
    have hw_th := isSaddlesConnector_windingNumber_of_tendsto (thetaFlow_isCylinderReg a E_star κ)
      (thetaOfTau_isBaseFlow a E_star κ) (thetaFlow_hasCylinderEquilibria a E_star hκ.ne_zero)
      (by simp : -lam_star ∈ (thetaFlow a E_star κ).I) hΘ_conn
    have hw_om := isSaddlesConnector_windingNumber_of_tendsto
      (omegaFlow_isCylinderReg a γ κ lam_star) (xiOfTau_isBaseFlow a γ κ lam_star)
      (omegaFlow_hasCylinderEquilibria ha γ κ lam_star) hE_ioo hΩ_conn
    exact ⟨E_star, hE_ioo, lam_star, R, Ω, S, Θ, hlam_mem, hlam_neg, hbs, hΘ_conn, hΩ_conn,
      hw_th, hw_om, huniq⟩
  · obtain ⟨E, hE_ioo, lam, R, Ω, S, Θ, hbs, hw_th, hw_om⟩ := h_ex
    have hcls := boundState_winding_classification ha ha_max hγ_min hγ hκ hE_ioo hbs
    have hge0 := hcls.2.2.1 (by rwa [hw_th])
    omega

/-- Second branch of Theorem 2.1 (`\label{main thm}`, `N_Θ ≤ -1`):
for every `N_Θ ≤ -1` and `N_Ω ≥ 1`, there is a unique `(E_*, λ_*) ∈ (0, 1) × ℝ` and an `L²`
separated Dirac bound state `(R, Ω, S, Θ)` solving `(2.23)`–`(2.26)` and the separated 4-component
Dirac equation `(R̂ + Â) Ψ̂ = 0` with winding numbers `N_Θ` and `N_Ω`; there are no separated
bound states (`E ∈ (0, 1)`) with `N_Θ ≤ -1` and `N_Ω ≤ 0`. -/
theorem main_thm_neg {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) :
    (∀ (N_Θ N_Ω : ℤ), N_Θ ≤ -1 → 1 ≤ N_Ω →
      ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        lam ∈ thetaRegimeInterval a κ N_Θ ∧
        0 < lam ∧
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam) N_Θ ∧
        IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N_Ω ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω ∧
        (∀ E' ∈ Set.Ioo (0 : ℝ) 1, ∀ lam' : ℝ,
          IsSaddlesConnector (thetaFlow a E' κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
            (-lam') N_Θ →
          IsSaddlesConnector (omegaFlow a γ κ lam') xiOfTau sMinusOm sPlusOm E' N_Ω →
          E' = E ∧ lam' = lam)) ∧
    (∀ (N_Θ N_Ω : ℤ), N_Θ ≤ -1 → N_Ω ≤ 0 →
      ¬ ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω) := by
  refine ⟨fun N_Θ N_Ω hNΘ hNΩ ↦ ?_, fun N_Θ N_Ω hNΘ hNΩ h_ex ↦ ?_⟩
  · obtain ⟨E_star, hE_ioo, lam_star, hlam_mem, hlam_pos, hE_eq, hlam_eq, _, _, huniq, _⟩ :=
      iteration_thm_pos ha ha_max hγ_min hγ hκ hNΘ hNΩ
    have hlam_reg := isPosLamOmegaRegime_of_mem_thetaRegimeInterval hκ.ne_zero hNΘ hlam_mem
    have hΘ_conn : IsSaddlesConnector (thetaFlow a E_star κ) thetaOfTau
        (thetaSMinus κ) (thetaSPlus κ) (-lam_star) N_Θ := by
      rw [hlam_eq]
      exact thetaConnectorLam_isSaddlesConnector ha (Ioo_subset_Icc_self hE_ioo) hκ.ne_zero N_Θ
    have hΩ_conn : IsSaddlesConnector (omegaFlow a γ κ lam_star) xiOfTau
        sMinusOm sPlusOm E_star N_Ω := by
      rw [hE_eq]
      exact omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam_reg hNΩ
    obtain ⟨R, Ω, S, Θ, hbs, _, _⟩ :=
      exists_separatedBoundState_of_saddlesConnectors ha hκ.ne_zero hE_ioo hΘ_conn hΩ_conn
    have hw_th := isSaddlesConnector_windingNumber_of_tendsto (thetaFlow_isCylinderReg a E_star κ)
      (thetaOfTau_isBaseFlow a E_star κ) (thetaFlow_hasCylinderEquilibria a E_star hκ.ne_zero)
      (by simp : -lam_star ∈ (thetaFlow a E_star κ).I) hΘ_conn
    have hw_om := isSaddlesConnector_windingNumber_of_tendsto
      (omegaFlow_isCylinderReg a γ κ lam_star) (xiOfTau_isBaseFlow a γ κ lam_star)
      (omegaFlow_hasCylinderEquilibria ha γ κ lam_star) hE_ioo hΩ_conn
    exact ⟨E_star, hE_ioo, lam_star, R, Ω, S, Θ, hlam_mem, hlam_pos, hbs, hΘ_conn, hΩ_conn,
      hw_th, hw_om, huniq⟩
  · obtain ⟨E, hE_ioo, lam, R, Ω, S, Θ, hbs, hw_th, hw_om⟩ := h_ex
    have hcls := boundState_winding_classification ha ha_max hγ_min hγ hκ hE_ioo hbs
    have hge1 := hcls.2.2.2 (by rwa [hw_th])
    omega

/-- Theorem 2.1 (`\label{main thm}`): complete discrete Dirac spectrum characterization for
`a ∈ (0, a_max)`, `γ ∈ (γ_min, 0)`, and `κ ∈ ℤ + 1/2`, combining both winding-number regimes
`(N_Θ ≥ 0, N_Ω ≥ 0)` and `(N_Θ ≤ -1, N_Ω ≥ 1)` together with separated 4-component Dirac
bispinor solutions `(R₁, R₂, S₁, S₂)` in `L²` and nonexistence for `N_Ω ≤ -1` (resp. `N_Ω ≤ 0`). -/
theorem main_thm {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) :
    (∀ (N_Θ N_Ω : ℤ), 0 ≤ N_Θ → 0 ≤ N_Ω →
      ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω ∧
        let R₁ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (-Complex.I * ((Ω r / 2 : ℝ) : ℂ))
        let R₂ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (Complex.I * ((Ω r / 2 : ℝ) : ℂ))
        let S₁ : ℝ → ℝ := fun θ ↦ S θ * Real.cos (Θ θ / 2)
        let S₂ : ℝ → ℝ := fun θ ↦ S θ * Real.sin (Θ θ / 2)
        MemLp R₁ 2 volume ∧ MemLp R₂ 2 volume ∧
        MemLp S₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
        MemLp S₂ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
        (∀ r : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ R₁' R₂' : ℂ, ∃ S₁' S₂' : ℝ,
          HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧
          HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
          diracSeparatedResidual E κ γ a 1 (R₁ r) (R₂ r) R₁' R₂'
            (S₁ θ) (S₂ θ) S₁' S₂' r θ = 0)) ∧
    (∀ (N_Θ N_Ω : ℤ), 0 ≤ N_Θ → N_Ω ≤ -1 →
      ¬ ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω) ∧
    (∀ (N_Θ N_Ω : ℤ), N_Θ ≤ -1 → 1 ≤ N_Ω →
      ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω ∧
        let R₁ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (-Complex.I * ((Ω r / 2 : ℝ) : ℂ))
        let R₂ : ℝ → ℂ := fun r ↦ (R r : ℂ) * Complex.exp (Complex.I * ((Ω r / 2 : ℝ) : ℂ))
        let S₁ : ℝ → ℝ := fun θ ↦ S θ * Real.cos (Θ θ / 2)
        let S₂ : ℝ → ℝ := fun θ ↦ S θ * Real.sin (Θ θ / 2)
        MemLp R₁ 2 volume ∧ MemLp R₂ 2 volume ∧
        MemLp S₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
        MemLp S₂ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
        (∀ r : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ R₁' R₂' : ℂ, ∃ S₁' S₂' : ℝ,
          HasDerivAt R₁ R₁' r ∧ HasDerivAt R₂ R₂' r ∧
          HasDerivAt S₁ S₁' θ ∧ HasDerivAt S₂ S₂' θ ∧
          diracSeparatedResidual E κ γ a 1 (R₁ r) (R₂ r) R₁' R₂'
            (S₁ θ) (S₂ θ) S₁' S₂' r θ = 0)) ∧
    (∀ (N_Θ N_Ω : ℤ), N_Θ ≤ -1 → N_Ω ≤ 0 →
      ¬ ∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
        IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
        windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = N_Θ ∧
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = N_Ω) := by
  obtain ⟨hpos_ex, hpos_no⟩ := main_thm_nonneg ha ha_max hγ_min hγ hκ
  obtain ⟨hneg_ex, hneg_no⟩ := main_thm_neg ha ha_max hγ_min hγ hκ
  refine ⟨fun N_Θ N_Ω hNΘ hNΩ ↦ ?_, hpos_no, fun N_Θ N_Ω hNΘ hNΩ ↦ ?_, hneg_no⟩
  · obtain ⟨E, hE, lam, R, Ω, S, Θ, _, _, hbs, _, _, hw_th, hw_om, _⟩ := hpos_ex N_Θ N_Ω hNΘ hNΩ
    obtain ⟨_, _, _, hdirac, _, _, hR₁, hR₂, hS₁, hS₂⟩ :=
      chandrasekharPsi_solves_diracSeparated_of_boundState ha hbs
    exact ⟨E, hE, lam, R, Ω, S, Θ, hbs, hw_th, hw_om, hR₁, hR₂, hS₁, hS₂, hdirac⟩
  · obtain ⟨E, hE, lam, R, Ω, S, Θ, _, _, hbs, _, _, hw_th, hw_om, _⟩ := hneg_ex N_Θ N_Ω hNΘ hNΩ
    obtain ⟨_, _, _, hdirac, _, _, hR₁, hR₂, hS₁, hS₂⟩ :=
      chandrasekharPsi_solves_diracSeparated_of_boundState ha hbs
    exact ⟨E, hE, lam, R, Ω, S, Θ, hbs, hw_th, hw_om, hR₁, hR₂, hS₁, hS₂, hdirac⟩

/-- Joint non-vacuity witness for `main_thm`: the explicit physical parameters `a = 1/8`,
`γ = -1/4`, `κ = -1/2` jointly satisfy `0 < a < aMax`, `gammaMin < γ < 0`, and `IsHalfInt κ`,
and yield concrete `L²` separated Dirac bound states for both `(N_Θ = 0, N_Ω = 0)` and
`(N_Θ = -1, N_Ω = 1)`. -/
theorem main_thm_joint_nonvacuity_witness :
    let a : ℝ := 1 / 8
    let γ : ℝ := -1 / 4
    let κ : ℝ := -1 / 2
    0 < a ∧ a < aMax ∧ gammaMin < γ ∧ γ < 0 ∧ IsHalfInt κ ∧
    (∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
      IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = 0 ∧
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = 0) ∧
    (∃ E ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, ∃ R Ω S Θ : ℝ → ℝ,
      IsSeparatedBoundState E κ γ a lam R Ω S Θ ∧
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) = -1 ∧
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = 1) := by
  intro a γ κ
  have ha_pos : 0 < a := by norm_num [a]
  have ha_max : a < aMax := by
    rw [aMax_def]
    have hsqrt : (1 : ℝ) / Real.sqrt 2 < 7 / 8 := by
      rw [div_lt_iff₀ (by positivity)]
      have hsq : (1 : ℝ) ^ 2 < ((7 / 8 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    dsimp [a]
    linarith
  have hγ_min : gammaMin < γ := by rw [gammaMin_def]; norm_num [γ]
  have hγ_neg : γ < 0 := by norm_num [γ]
  have hκ_half : IsHalfInt κ := ⟨-1, by norm_num [κ]⟩
  obtain ⟨h0, _, h1, _⟩ := main_thm ha_pos ha_max hγ_min hγ_neg hκ_half
  obtain ⟨E₀, hE₀, lam₀, R₀, Ω₀, S₀, Θ₀, hbs₀, hw_th₀, hw_om₀, _⟩ := h0 0 0 le_rfl le_rfl
  obtain ⟨E₁, hE₁, lam₁, R₁, Ω₁, S₁, Θ₁, hbs₁, hw_th₁, hw_om₁, _⟩ := h1 (-1) 1 le_rfl le_rfl
  exact ⟨ha_pos, ha_max, hγ_min, hγ_neg, hκ_half,
    ⟨E₀, hE₀, lam₀, R₀, Ω₀, S₀, Θ₀, hbs₀, hw_th₀, hw_om₀⟩,
    ⟨E₁, hE₁, lam₁, R₁, Ω₁, S₁, Θ₁, hbs₁, hw_th₁, hw_om₁⟩⟩

end

end Papers.arxiv_2112_00073
