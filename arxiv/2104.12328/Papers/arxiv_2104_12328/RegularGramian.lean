module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Gramian
public import Papers.arxiv_2104_12328.Observability
public import Papers.arxiv_2104_12328.Persistence
public import Papers.arxiv_2104_12328.PicardOperators
public import Papers.arxiv_2104_12328.VariationalFlow

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniform Observability Gramian and Hessian Bounds for Weak Regular Persistence

Formalizes Section 4.3 (Propositions 4.9 and 4.14, Lemma 4.13, and Corollary 4.15) and
Appendices D and E of `arXiv:2104.12328` under standard Lean axioms, together with time-uniform
moving-horizon tube bounds on `MHE.outputSens`, `MHE.outputLp`, and the second Fréchet derivative
of `MHE.cumOutputError` under `C³` regularity, input compactness, and `MHE.IsRegularlyBoundedAt`.

## Main declarations

* `MHE.IsWeaklyRegularlyPersistentWithFiniteSensitivityAt`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_def`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff`,
`MHE.IsWeaklyRegularlyPersistentWithFiniteSensitivityAt.isWeaklyPersistentWithFiniteSensitivityAt`
  and `MHE.IsWeaklyRegularlyPersistentWithFiniteSensitivityAt.isWeaklyRegularlyPersistentAt`.
* `MHE.quadratic_le_cumOutputError_of_hessian_lower_bound`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_hessian_lower_bound`,
  `MHE.isWeaklyRegularlyPersistentAt_of_hessian_lower_bound`.
* `MHE.IsRegularlyBoundedAt.exists_bound_outputSens_two`,
  `MHE.IsRegularlyBoundedAt.exists_bound_outputLp_two`,
  `MHE.IsRegularlyBoundedAt.exists_lipschitz_hessian_cumOutputError`,
  `MHE.IsRegularlyBoundedAt.exists_oscillation_hessian_cumOutputError`,
  `MHE.obsGramian_lower_bound_iff_hessian_lower_bound`.
* `MHE.exists_hessian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_obsGramian_lower_bound`,
  `MHE.isWeaklyRegularlyPersistentAt_of_obsGramian_lower_bound`,
  `MHE.exists_obsGramian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff_obsGramian_lower_bound`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2104_12328.MHE

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "μIcc[" a ", " b "]" => volume.restrict (Icc a b)
local notation "LpIcc[" F ", " a ", " b "]" => Lp F ∞ μIcc[a, b]
local notation "compL[" A ", " B ", " C "]" => ContinuousLinearMap.compL ℝ A B C
local notation "cFlow[" f ", " u ", " s ", " t₁ ", " ξ "]" => controlFlow f u s t₁ ξ
local notation "oS[" f ", " h ", " u ", " s ", " t₁ ", " ξ "]" => outputSens f h u s t₁ ξ
local notation "rB[" f ", " u ", " x₀ ", " t ", " T ", " R "]" =>
  closedBall (refTraj f u x₀ (t - T)) R
local notation "hE[" f ", " h ", " u ", " t ", " T ", " ξ₁ ", " ξ₂ "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ₂' ↦ cumOutputError f h u (t - T) t ξ₁ ξ₂')) ξ₂
local notation "gQ[" f ", " h ", " u ", " x₀ ", " t ", " T ", " v "]" =>
  ⟪obsGramian f h u t T (refTraj f u x₀ (t - T)) v, v⟫_ℝ

section WeakRegularPersistence
variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}

/-- Weak regular persistence at initial state `x₀` with explicit horizon `T > 0` and finite
sensitivity (`prop:converse_hessian_lower_bound_weak_reg_per`). -/
def IsWeaklyRegularlyPersistentWithFiniteSensitivityAt
    (f : Euc[n_x] × Euc[n_u] → Euc[n_x]) (h : Euc[n_x] × Euc[n_u] → Euc[n_y])
    (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (T : ℝ) : Prop :=
  0 < T ∧ ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧ ∀ t ≥ T,
    ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
      κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂
theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_def
    (f : Euc[n_x] × Euc[n_u] → Euc[n_x]) (h : Euc[n_x] × Euc[n_u] → Euc[n_y])
    (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (T : ℝ) :
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T =
      (0 < T ∧ ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧ ∀ t ≥ T,
        ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := by rfl
@[simp, grind =] theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff
    {x₀ : Euc[n_x]} {T : ℝ} : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T ↔
      0 < T ∧ ∃ R > 0, ∃ κ, HasFiniteSensitivity n_x κ ∧ ∀ t ≥ T,
        ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
          κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := by rfl
theorem IsWeaklyRegularlyPersistentWithFiniteSensitivityAt.isWeaklyRegularlyPersistentAt
    {x₀ : Euc[n_x]} {T : ℝ}
    (hfs : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T) :
    IsWeaklyRegularlyPersistentAt f h u x₀ :=
  let ⟨hT, R, hR, κ, hsens, hbound⟩ := hfs; ⟨T, hT, R, hR, κ, hsens.1, hbound⟩
theorem
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt.isWeaklyPersistentWithFiniteSensitivityAt
    {x₀ : Euc[n_x]} {T : ℝ}
    (hfs : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T) :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ :=
  let ⟨hT, R, hR, κ, hsens, hbound⟩ := hfs; ⟨T, hT, fun t ht ↦ ⟨R, hR, κ, hsens, hbound t ht⟩⟩

/-- Uniform quadratic lower bound on `cumOutputError` from a uniform Hessian lower bound on
`closedBall (refTraj f u x₀ (t - T)) R` (`prop:hessian_lower_bound_definite_weak_reg_per`). -/
theorem quadratic_le_cumOutputError_of_hessian_lower_bound (hf : ContDiff ℝ 2 f)
    (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {x₀ : Euc[n_x]} {T R μ : ℝ} (hT : 0 < T) {t : ℝ} (ht : T ≤ t)
    (hhess : ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x],
      μ * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v)
    {ξ₁ ξ₂ : Euc[n_x]} (hξ₁ : ξ₁ ∈ rB[f, u, x₀, t, T, R]) (hξ₂ : ξ₂ ∈ rB[f, u, x₀, t, T, R]) :
    (μ / 2) * ‖ξ₁ - ξ₂‖ ^ 2 ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  have hrem := Convex.quadratic_le_taylorRemainder_of_convex isOpen_univ
    (contDiff_two_cumOutputError_right hf hh hu hflow hs₁ hs₁₂ ξ₁).contDiffOn
    (convex_closedBall _ R) (subset_univ _) (fun z hz v ↦ hhess ξ₁ hξ₁ z hz v) hξ₂ hξ₁
  rw [Convex.taylorRemainder_def, norm_sub_rev] at hrem
  simpa only [cumOutputError_self, fderiv_cumOutputError_self hs₁₂ ξ₁, zero_apply,
    sub_zero] using hrem

/-- Proposition 4.9 (`prop:hessian_lower_bound_definite_weak_reg_per`, finite sensitivity). -/
theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_hessian_lower_bound [NeZero n_x]
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U)
    (hflow : HasGlobalControlFlow f u) {x₀ : Euc[n_x]} {T : ℝ} (hT : 0 < T)
    (hhess : ∃ R > 0, ∃ μ > 0, ∀ t ≥ T, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R],
      ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v) :
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T := by
  obtain ⟨R, hR, μ, hμ, hbound⟩ := hhess
  refine ⟨hT, R, hR, fun r ↦ (μ / 2) * r ^ 2, ?_, fun t ht ξ₁ hξ₁ ξ₂ hξ₂ ↦
    quadratic_le_cumOutputError_of_hessian_lower_bound hf hh hu hflow hT ht (hbound t ht) hξ₁ hξ₂⟩
  rw [hasFiniteSensitivity_iff_exists_quadratic_le]
  exact ⟨(ODE.isClassK_pow (by decide)).const_mul (half_pos hμ),
    1, one_pos, μ / 2, half_pos hμ, fun _ _ ↦ le_rfl⟩

/-- Proposition 4.9 (`prop:hessian_lower_bound_definite_weak_reg_per`): a time-uniform Hessian
lower bound on `closedBall (refTraj f u x₀ (t - T)) R` implies weak regular persistence. -/
theorem isWeaklyRegularlyPersistentAt_of_hessian_lower_bound (hf : ContDiff ℝ 2 f)
    (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {x₀ : Euc[n_x]} (hhess : ∃ T > 0, ∃ R > 0, ∃ μ > 0, ∀ t ≥ T, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R],
      ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v) :
    IsWeaklyRegularlyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, R, hR, μ, hμ, hbound⟩ := hhess
  exact ⟨T, hT, R, hR, fun r ↦ (μ / 2) * r ^ 2,
    (ODE.isClassK_pow (by decide)).const_mul (half_pos hμ), fun t ht ξ₁ hξ₁ ξ₂ hξ₂ ↦
      quadratic_le_cumOutputError_of_hessian_lower_bound hf hh hu hflow
        hT ht (hbound t ht) hξ₁ hξ₂⟩
end WeakRegularPersistence

section UniformTubeAndGramianBounds

private lemma le_opNorm₂ {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E₁ →L[ℝ] E₂ →L[ℝ] F) (v : E₁) (w : E₂) : ‖T v w‖ ≤ ‖T‖ * ‖v‖ * ‖w‖ :=
  ((T v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg w))
private lemma opNorm₂_le {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E₁ →L[ℝ] E₂ →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w, ‖T v w‖ ≤ C * ‖v‖ * ‖w‖) :
    ‖T‖ ≤ C :=
  T.opNorm_le_bound hC fun v ↦
    (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg v)) fun w ↦ h v w
private lemma abs_lpInnerCLM_sub_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) (u₁ u₂ v₁ v₂ : LpIcc[F, a, b]) :
    |lpInnerCLM F hab u₁ v₁ - lpInnerCLM F hab u₂ v₂| ≤
      (b - a) * ‖u₁ - u₂‖ * ‖v₁‖ + (b - a) * ‖u₂‖ * ‖v₁ - v₂‖ := by
  have heq : lpInnerCLM F hab u₁ v₁ - lpInnerCLM F hab u₂ v₂ =
      lpInnerCLM F hab (u₁ - u₂) v₁ + lpInnerCLM F hab u₂ (v₁ - v₂) := by
    rw [map_sub, sub_apply, map_sub]; ring
  rw [heq]; exact (abs_add_le _ _).trans
    (add_le_add (abs_lpInnerCLM_le hab _ _) (abs_lpInnerCLM_le hab _ _))

section BilinearCLMDeriv
variable {E U₁ V₁ W₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]

private lemma hasFDerivAt_comp_clm {A : E → V₁ →L[ℝ] W₁} {Φ : E → U₁ →L[ℝ] V₁}
    {A' : E →L[ℝ] V₁ →L[ℝ] W₁} {Φ' : E →L[ℝ] U₁ →L[ℝ] V₁} {ξ : E}
    (hA : HasFDerivAt A A' ξ) (hΦ : HasFDerivAt Φ Φ' ξ) :
    HasFDerivAt (fun z ↦ (A z).comp (Φ z))
      (compL[U₁, V₁, W₁].precompR E (A ξ) Φ' + (compL[U₁, V₁, W₁].precompL E A') (Φ ξ)) ξ :=
  compL[U₁, V₁, W₁].hasFDerivAt_of_bilinear hA hΦ
private lemma fderiv_comp_clm_apply {A : E → V₁ →L[ℝ] W₁} {Φ : E → U₁ →L[ℝ] V₁}
    {ξ : E} (hA : DifferentiableAt ℝ A ξ) (hΦ : DifferentiableAt ℝ Φ ξ) (v : E) :
    fderiv ℝ (fun z ↦ (A z).comp (Φ z)) ξ v =
      (A ξ).comp (fderiv ℝ Φ ξ v) + (fderiv ℝ A ξ v).comp (Φ ξ) := by
  rw [(hasFDerivAt_comp_clm hA.hasFDerivAt hΦ.hasFDerivAt).fderiv]; rfl
private lemma norm_fderiv_comp_clm_le {A : E → V₁ →L[ℝ] W₁} {Φ : E → U₁ →L[ℝ] V₁}
    {ξ : E} (hA : DifferentiableAt ℝ A ξ) (hΦ : DifferentiableAt ℝ Φ ξ) :
    ‖fderiv ℝ (fun z ↦ (A z).comp (Φ z)) ξ‖ ≤
      ‖A ξ‖ * ‖fderiv ℝ Φ ξ‖ + ‖fderiv ℝ A ξ‖ * ‖Φ ξ‖ := by
  refine (fderiv ℝ (fun z ↦ (A z).comp (Φ z)) ξ).opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [fderiv_comp_clm_apply hA hΦ v]
  have h1 : ‖(A ξ).comp (fderiv ℝ Φ ξ v)‖ ≤ ‖A ξ‖ * (‖fderiv ℝ Φ ξ‖ * ‖v‖) :=
    ((A ξ).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ Φ ξ).le_opNorm v) (norm_nonneg _))
  have h2 : ‖(fderiv ℝ A ξ v).comp (Φ ξ)‖ ≤ (‖fderiv ℝ A ξ‖ * ‖v‖) * ‖Φ ξ‖ :=
    ((fderiv ℝ A ξ v).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ A ξ).le_opNorm v) (norm_nonneg _))
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma norm_fderiv_two_comp_clm_le {A : E → V₁ →L[ℝ] W₁} {Φ : E → U₁ →L[ℝ] V₁}
    (hA : ContDiff ℝ 2 A) (hΦ : ContDiff ℝ 2 Φ) (ξ : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ (A z).comp (Φ z))) ξ‖ ≤
      ‖A ξ‖ * ‖fderiv ℝ (fderiv ℝ Φ) ξ‖ + 2 * ‖fderiv ℝ A ξ‖ * ‖fderiv ℝ Φ ξ‖ +
        ‖fderiv ℝ (fderiv ℝ A) ξ‖ * ‖Φ ξ‖ := by
  let S := fun z ↦ (A z).comp (Φ z)
  have hAd : Differentiable ℝ A := (hA.of_le one_le_two).differentiable one_ne_zero
  have hΦd : Differentiable ℝ Φ := (hΦ.of_le one_le_two).differentiable one_ne_zero
  have hDA_c1 : ContDiff ℝ 1 (fderiv ℝ A) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hA : ContDiff ℝ ((1 : ℕ∞ω) + 1) A)).2.2
  have hDΦ_c1 : ContDiff ℝ 1 (fderiv ℝ Φ) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΦ : ContDiff ℝ ((1 : ℕ∞ω) + 1) Φ)).2.2
  have hDS_c1 : ContDiff ℝ 1 (fderiv ℝ S) := (contDiff_succ_iff_fderiv.mp
    (by exact_mod_cast compL[U₁, V₁, W₁].isBoundedBilinearMap.contDiff.comp (hA.prodMk hΦ) :
      ContDiff ℝ ((1 : ℕ∞ω) + 1) S)).2.2
  refine opNorm₂_le (fderiv ℝ (fderiv ℝ S) ξ) (by positivity) fun v₂ v₁ ↦ ?_
  let apS := ContinuousLinearMap.apply ℝ (U₁ →L[ℝ] W₁) v₁
  let apA := ContinuousLinearMap.apply ℝ (V₁ →L[ℝ] W₁) v₁
  let apΦ := ContinuousLinearMap.apply ℝ (U₁ →L[ℝ] V₁) v₁
  have hlhs : HasFDerivAt (fun z ↦ fderiv ℝ S z v₁) (apS.comp (fderiv ℝ (fderiv ℝ S) ξ)) ξ :=
    apS.hasFDerivAt.comp ξ (hDS_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hQ₁ : HasFDerivAt (fun z ↦ fderiv ℝ Φ z v₁) (apΦ.comp (fderiv ℝ (fderiv ℝ Φ) ξ)) ξ :=
    apΦ.hasFDerivAt.comp ξ (hDΦ_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hP₂ : HasFDerivAt (fun z ↦ fderiv ℝ A z v₁) (apA.comp (fderiv ℝ (fderiv ℝ A) ξ)) ξ :=
    apA.hasFDerivAt.comp ξ (hDA_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hrhs := ((hasFDerivAt_comp_clm (hAd ξ).hasFDerivAt hQ₁).add
    (hasFDerivAt_comp_clm hP₂ (hΦd ξ).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ fderiv_comp_clm_apply (hAd z) (hΦd z) v₁)
  have heq := congr_arg (fun L : E →L[ℝ] U₁ →L[ℝ] W₁ ↦ L v₂) (hlhs.unique hrhs)
  simp only [apS, apA, apΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply] at heq; rw [heq]
  have b1 : ‖(A ξ).comp (fderiv ℝ (fderiv ℝ Φ) ξ v₂ v₁)‖ ≤
      ‖A ξ‖ * (‖fderiv ℝ (fderiv ℝ Φ) ξ‖ * ‖v₂‖ * ‖v₁‖) :=
    ((A ξ).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (le_opNorm₂ _ v₂ v₁) (norm_nonneg _))
  have b2 : ‖(fderiv ℝ A ξ v₂).comp (fderiv ℝ Φ ξ v₁)‖ ≤
      (‖fderiv ℝ A ξ‖ * ‖v₂‖) * (‖fderiv ℝ Φ ξ‖ * ‖v₁‖) :=
    ((fderiv ℝ A ξ v₂).opNorm_comp_le _).trans
      (mul_le_mul ((fderiv ℝ A ξ).le_opNorm v₂) ((fderiv ℝ Φ ξ).le_opNorm v₁)
        (norm_nonneg _) (by positivity))
  have b3 : ‖(fderiv ℝ A ξ v₁).comp (fderiv ℝ Φ ξ v₂)‖ ≤
      (‖fderiv ℝ A ξ‖ * ‖v₁‖) * (‖fderiv ℝ Φ ξ‖ * ‖v₂‖) :=
    ((fderiv ℝ A ξ v₁).opNorm_comp_le _).trans
      (mul_le_mul ((fderiv ℝ A ξ).le_opNorm v₁) ((fderiv ℝ Φ ξ).le_opNorm v₂)
        (norm_nonneg _) (by positivity))
  have b4 : ‖(fderiv ℝ (fderiv ℝ A) ξ v₂ v₁).comp (Φ ξ)‖ ≤
      (‖fderiv ℝ (fderiv ℝ A) ξ‖ * ‖v₂‖ * ‖v₁‖) * ‖Φ ξ‖ :=
    ((fderiv ℝ (fderiv ℝ A) ξ v₂ v₁).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (le_opNorm₂ _ v₂ v₁) (norm_nonneg _))
  have h12 := (norm_add_le _ _).trans (add_le_add b1 b2)
  have h34 := (norm_add_le _ _).trans (add_le_add b3 b4)
  exact ((norm_add_le _ _).trans (add_le_add h12 h34)).trans_eq (by ring)
end BilinearCLMDeriv

variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}

private lemma exists_pos_compact_tube_bound {F : Type*} [NormedAddCommGroup F] {L : ℝ}
    (hU : IsCompact U) {ψ : Euc[n_x] × Euc[n_u] → F} (hψ : Continuous ψ) :
    ∃ σ > 0, ∀ x ∈ closedBall (0 : Euc[n_x]) L, ∀ w ∈ U, ‖ψ (x, w)‖ ≤ σ := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Euc[n_x]) L).prod
    hU).exists_bound_of_continuousOn hψ.continuousOn
  exact ⟨max B 1, lt_max_of_lt_right zero_lt_one,
    fun x hx w hw ↦ (hB (x, w) ⟨hx, hw⟩).trans (le_max_left B 1)⟩
private lemma fderiv_slice_comp_controlFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {G : Euc[n_x] × Euc[n_u] → F} (hG : ContDiff ℝ 1 G) (s t₁ : ℝ) (w : Euc[n_u]) (ξ : Euc[n_x]) :
    fderiv ℝ (fun z ↦ G (cFlow[f, u, s, t₁, z], w)) ξ =
      ((fderiv ℝ G (cFlow[f, u, s, t₁, ξ], w)).comp (.inl ℝ _ _)).comp
        (flowDeriv f u s t₁ ξ) := by
  have hφ : HasFDerivAt (fun z ↦ cFlow[f, u, s, t₁, z]) (flowDeriv f u s t₁ ξ) ξ :=
    ((contDiff_controlFlow_xi le_rfl hf hu hflow s t₁).differentiable one_ne_zero ξ).hasFDerivAt
  have hGw : HasFDerivAt (fun x ↦ G (x, w))
      ((fderiv ℝ G (cFlow[f, u, s, t₁, ξ], w)).comp (.inl ℝ _ _)) cFlow[f, u, s, t₁, ξ] :=
    (hG.differentiable one_ne_zero (cFlow[f, u, s, t₁, ξ], w)).hasFDerivAt.comp
      cFlow[f, u, s, t₁, ξ] ((hasFDerivAt_id _).prodMk (hasFDerivAt_const w _))
  exact (hGw.comp ξ hφ).fderiv

section C3RegularBounded
variable {x₀ : Euc[n_x]} {T : ℝ} (hT : 0 < T) (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h)
  (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
include hT hf hh hU hu hflow

local notation "oLp3[" t ", " T ", " hs₁ ", " hs₁₂ "]" =>
  outputLp f h u (t - T) t (hf.of_le (by norm_num)) hh.continuous hu hflow hs₁ hs₁₂

/-- Uniform moving-horizon tube bounds on `h`, `outputJac`, and `outputSens` together with its
first and second initial-state Fréchet derivatives under `C³` regularity, compact `U`, and
`IsRegularlyBoundedAt`. -/
theorem IsRegularlyBoundedAt.exists_bound_outputSens_two
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ M₀ > 0, ∃ M_J > 0, ∃ M₁ > 0, ∃ M₂ > 0, ∃ M₃ > 0,
      ∀ t ≥ T, ∀ s ∈ Icc (t - T) t, ∀ ξ ∈ rB[f, u, x₀, t, T, R],
        ‖h (cFlow[f, u, s, t - T, ξ], u s)‖ ≤ M₀ ∧
        ‖outputJac h cFlow[f, u, s, t - T, ξ] (u s)‖ ≤ M_J ∧
        ‖oS[f, h, u, s, t - T, ξ]‖ ≤ M₁ ∧
        ‖fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) ξ‖ ≤ M₂ ∧
        ‖fderiv ℝ (fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ'])) ξ‖ ≤ M₃ := by
  obtain ⟨R₂, hR₂, L₁, hL₁, L₂, hL₂, L₃, hL₃, hflowD⟩ :=
    hreg.exists_bound_flowDeriv_three hT hf hU hu hflow
  obtain ⟨R₁, hR₁, L, _, htube⟩ := hreg
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let inl₁ := compL[Euc[n_x], Euc[n_x] × Euc[n_u], Euc[n_x] →L[ℝ] Euc[n_y]].flip (.inl ℝ _ _)
  let inl₂ := compL[Euc[n_x], Euc[n_x] × Euc[n_u],
    Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] Euc[n_y]].flip (.inl ℝ _ _)
  let J₁ : Euc[n_x] × Euc[n_u] → Euc[n_x] →L[ℝ] Euc[n_y] := fun p ↦ outputJac h p.1 p.2
  have hJ₁ : ContDiff ℝ 2 J₁ := contDiff_outputJac (m := 2) hh
  let J₂ := fun p ↦ inl₁ (fderiv ℝ J₁ p)
  have hJ₂ : ContDiff ℝ 1 J₂ := inl₁.contDiff.comp
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hJ₁ : ContDiff ℝ ((1 : ℕ∞ω) + 1) J₁)).2.2
  let J₃ := fun p ↦ inl₂ (fderiv ℝ J₂ p)
  have hJ₃ : Continuous J₃ := inl₂.continuous.comp (hJ₂.continuous_fderiv one_ne_zero)
  obtain ⟨M₀, hM₀, hb₀⟩ := exists_pos_compact_tube_bound (L := L) hU hh.continuous
  obtain ⟨σ₁, hσ₁, hb₁⟩ := exists_pos_compact_tube_bound (L := L) hU hJ₁.continuous
  obtain ⟨σ₂, hσ₂, hb₂⟩ := exists_pos_compact_tube_bound (L := L) hU hJ₂.continuous
  obtain ⟨σ₃, hσ₃, hb₃⟩ := exists_pos_compact_tube_bound (L := L) hU hJ₃
  let C_A1 := σ₂ * L₁; let C_A2 := σ₂ * L₂ + σ₃ * L₁ * L₁
  let M₁ := σ₁ * L₁; let M₂ := σ₁ * L₂ + C_A1 * L₁; let M₃ := σ₁ * L₃ + 2 * C_A1 * L₂ + C_A2 * L₁
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, M₀, hM₀, σ₁, hσ₁, M₁, by positivity, M₂, by positivity,
    M₃, by positivity, fun t ht s hs ξ hξ ↦ ?_⟩
  have hξ₁ : ξ ∈ rB[f, u, x₀, t, T, R₁] :=
    mem_closedBall.mpr ((mem_closedBall.mp hξ).trans (min_le_left _ _))
  have hξ₂ : ξ ∈ rB[f, u, x₀, t, T, R₂] :=
    mem_closedBall.mpr ((mem_closedBall.mp hξ).trans (min_le_right _ _))
  have hxL : cFlow[f, u, s, t - T, ξ] ∈ closedBall (0 : Euc[n_x]) L :=
    mem_closedBall_zero_iff.mpr (htube t ht s hs ξ hξ₁)
  have huU : u s ∈ U := hu.1 s ((sub_nonneg.mpr ht).trans hs.1)
  obtain ⟨hΦ₀, hΦ₁, hΦ₂⟩ := hflowD t ht s hs ξ hξ₂
  let A := fun z ↦ J₁ (cFlow[f, u, s, t - T, z], u s)
  let A₁ := fun z ↦ J₂ (cFlow[f, u, s, t - T, z], u s)
  let Φ := fun z ↦ flowDeriv f u s (t - T) z
  have hφ_c2 : ContDiff ℝ 2 (fun z ↦ cFlow[f, u, s, t - T, z]) :=
    (contDiff_controlFlow_xi (by norm_num) hf hu hflow s (t - T)).of_le (by norm_num)
  have hA_c2 : ContDiff ℝ 2 A := hJ₁.comp (hφ_c2.prodMk contDiff_const)
  have hA₁_c1 : ContDiff ℝ 1 A₁ := hJ₂.comp ((hφ_c2.of_le one_le_two).prodMk contDiff_const)
  have hΦ_c2 : ContDiff ℝ 2 Φ := contDiff_flowDeriv_xi (m := 2) hf hu hflow s (t - T)
  have hDA_eq : fderiv ℝ A = fun z ↦ (A₁ z).comp (Φ z) := funext fun z ↦
    fderiv_slice_comp_controlFlow hf1 hu hflow (hJ₁.of_le one_le_two) s (t - T) (u s) z
  have hDA₁_ξ : fderiv ℝ A₁ ξ = (J₃ (cFlow[f, u, s, t - T, ξ], u s)).comp (Φ ξ) :=
    fderiv_slice_comp_controlFlow hf1 hu hflow hJ₂ s (t - T) (u s) ξ
  have hA_b : ‖A ξ‖ ≤ σ₁ := hb₁ _ hxL _ huU
  have hA₁_b : ‖A₁ ξ‖ ≤ σ₂ := hb₂ _ hxL _ huU
  have hDA_b : ‖fderiv ℝ A ξ‖ ≤ C_A1 := by
    rw [congr_fun hDA_eq ξ]
    exact ((A₁ ξ).opNorm_comp_le _).trans (mul_le_mul hA₁_b hΦ₀ (norm_nonneg _) hσ₂.le)
  have hDA₁_b : ‖fderiv ℝ A₁ ξ‖ ≤ σ₃ * L₁ := by
    rw [hDA₁_ξ]
    exact ((J₃ _).opNorm_comp_le _).trans
      (mul_le_mul (hb₃ _ hxL _ huU) hΦ₀ (norm_nonneg _) hσ₃.le)
  have hD2A_b : ‖fderiv ℝ (fderiv ℝ A) ξ‖ ≤ C_A2 := by
    rw [hDA_eq]
    exact (norm_fderiv_comp_clm_le (hA₁_c1.differentiable one_ne_zero ξ)
      ((hΦ_c2.of_le one_le_two).differentiable one_ne_zero ξ)).trans
        (add_le_add (mul_le_mul hA₁_b hΦ₁ (norm_nonneg _) hσ₂.le)
          (mul_le_mul hDA₁_b hΦ₀ (norm_nonneg _) (by positivity)))
  have hmid : 2 * ‖fderiv ℝ A ξ‖ * ‖fderiv ℝ Φ ξ‖ ≤ 2 * C_A1 * L₂ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hDA_b two_pos.le) hΦ₁ (norm_nonneg _) (by positivity)
  simp_rw [outputSens_def]
  refine ⟨hb₀ _ hxL _ huU, hA_b, ((A ξ).opNorm_comp_le _).trans
    (mul_le_mul hA_b hΦ₀ (norm_nonneg _) hσ₁.le), ?_, ?_⟩
  · exact (norm_fderiv_comp_clm_le ((hA_c2.of_le one_le_two).differentiable one_ne_zero ξ)
      ((hΦ_c2.of_le one_le_two).differentiable one_ne_zero ξ)).trans
        (add_le_add (mul_le_mul hA_b hΦ₁ (norm_nonneg _) hσ₁.le)
          (mul_le_mul hDA_b hΦ₀ (norm_nonneg _) (by positivity)))
  · exact (norm_fderiv_two_comp_clm_le hA_c2 hΦ_c2 ξ).trans
      (add_le_add (add_le_add (mul_le_mul hA_b hΦ₂ (norm_nonneg _) hσ₁.le) hmid)
        (mul_le_mul hD2A_b hΦ₀ (norm_nonneg _) (by positivity)))

/-- Uniform `Lp ∞` norm and Lipschitz bounds on `outputLp` and its first two Fréchet derivatives
on moving-horizon closed balls `closedBall (refTraj f u x₀ (t - T)) R`. -/
theorem IsRegularlyBoundedAt.exists_bound_outputLp_two
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ M₀ > 0, ∃ M₁ > 0, ∃ M₂ > 0, ∃ M₃ > 0, ∀ t ≥ T,
      ∀ (hs₁ : 0 ≤ t - T) (hs₁₂ : t - T ≤ t),
        (∀ ξ ∈ rB[f, u, x₀, t, T, R], ‖oLp3[t, T, hs₁, hs₁₂] ξ‖ ≤ M₀ ∧
          ‖fderiv ℝ oLp3[t, T, hs₁, hs₁₂] ξ‖ ≤ M₁ ∧
          ‖fderiv ℝ (fderiv ℝ oLp3[t, T, hs₁, hs₁₂]) ξ‖ ≤ M₂) ∧
        (∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
          ‖oLp3[t, T, hs₁, hs₁₂] ξ₂ - oLp3[t, T, hs₁, hs₁₂] ξ₁‖ ≤ M₁ * ‖ξ₂ - ξ₁‖ ∧
          ‖fderiv ℝ oLp3[t, T, hs₁, hs₁₂] ξ₂ - fderiv ℝ oLp3[t, T, hs₁, hs₁₂] ξ₁‖ ≤
            M₂ * ‖ξ₂ - ξ₁‖ ∧
          ‖fderiv ℝ (fderiv ℝ oLp3[t, T, hs₁, hs₁₂]) ξ₂ -
            fderiv ℝ (fderiv ℝ oLp3[t, T, hs₁, hs₁₂]) ξ₁‖ ≤ M₃ * ‖ξ₂ - ξ₁‖) := by
  obtain ⟨R, hR, M₀, hM₀, _, _, M₁, hM₁, M₂, hM₂, M₃, hM₃, hsens⟩ :=
    hreg.exists_bound_outputSens_two hT hf hh hU hu hflow
  refine ⟨R, hR, M₀, hM₀, M₁, hM₁, M₂, hM₂, M₃, hM₃, fun t ht hs₁ hs₁₂ ↦ ?_⟩
  have ⟨hf1, hh1⟩ : ContDiff ℝ 1 f ∧ ContDiff ℝ 1 h :=
    ⟨hf.of_le (by norm_num), hh.of_le (by norm_num)⟩
  have ⟨hf2, hh2⟩ : ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h :=
    ⟨hf.of_le (by norm_num), hh.of_le (by norm_num)⟩
  let Out := oLp3[t, T, hs₁, hs₁₂]
  have hOut_c2 : ContDiff ℝ 2 Out := contDiff_outputLp one_le_two hf2 hh2 hu hflow hs₁ hs₁₂
  have hDOut_c1 : ContDiff ℝ 1 (fderiv ℝ Out) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hOut_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Out)).2.2
  have hnorm : ∀ ξ ∈ rB[f, u, x₀, t, T, R],
      ‖Out ξ‖ ≤ M₀ ∧ ‖fderiv ℝ Out ξ‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ Out) ξ‖ ≤ M₂ := by
    intro ξ hξ; refine ⟨?_, ?_, ?_⟩
    · refine norm_lp_top_le_of_ae (Out ξ) hM₀.le ?_
      filter_upwards [outputLp_coeFn_ae hf1 hh.continuous hu hflow hs₁ hs₁₂ ξ,
        ae_restrict_mem measurableSet_Icc] with s hc hs
      rw [hc]; exact (hsens t ht s hs ξ hξ).1
    · refine (fderiv ℝ Out ξ).opNorm_le_bound hM₁.le fun v ↦
        norm_lp_top_le_of_ae _ (mul_nonneg hM₁.le (norm_nonneg v)) ?_
      filter_upwards [fderiv_outputLp_coeFn_ae hf1 hh1 hu hflow hs₁ hs₁₂ ξ v,
        ae_restrict_mem measurableSet_Icc] with s hc hs
      rw [hc]; exact (oS[f, h, u, s, t - T, ξ].le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hsens t ht s hs ξ hξ).2.2.1 (norm_nonneg v))
    · refine opNorm₂_le (fderiv ℝ (fderiv ℝ Out) ξ) hM₂.le fun v w ↦
        norm_lp_top_le_of_ae _ (by positivity) ?_
      filter_upwards [fderiv_two_outputLp_coeFn_ae hf2 hh2 hu hflow hs₁ hs₁₂ ξ v w,
        ae_restrict_mem measurableSet_Icc] with s hc hs
      rw [hc]; exact (le_opNorm₂ _ v w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hsens t ht s hs ξ hξ).2.2.2.1 (norm_nonneg v))
        (norm_nonneg w))
  refine ⟨hnorm, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hOut_c2.of_le one_le_two).differentiable one_ne_zero z)
      (fun z hz ↦ (hnorm z hz).2.1) (convex_closedBall _ R) hξ₁ hξ₂
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDOut_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hnorm z hz).2.2) (convex_closedBall _ R) hξ₁ hξ₂
  · refine opNorm₂_le (fderiv ℝ (fderiv ℝ Out) ξ₂ - fderiv ℝ (fderiv ℝ Out) ξ₁) (by positivity)
      fun v w ↦ norm_lp_top_le_of_ae _ (by positivity) ?_
    let q₂ := fderiv ℝ (fderiv ℝ Out) ξ₂ v w; let q₁ := fderiv ℝ (fderiv ℝ Out) ξ₁ v w
    filter_upwards [Lp.coeFn_sub q₂ q₁,
      fderiv_two_outputLp_coeFn_ae hf2 hh2 hu hflow hs₁ hs₁₂ ξ₂ v w,
      fderiv_two_outputLp_coeFn_ae hf2 hh2 hu hflow hs₁ hs₁₂ ξ₁ v w,
      ae_restrict_mem measurableSet_Icc] with s (hsub : (q₂ - q₁) s = q₂ s - q₁ s) hc₂ hc₁ hs
    simp only [sub_apply]; rw [hsub, hc₂, hc₁]
    have hS_c2 : ContDiff ℝ 2 (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) :=
      contDiff_outputSens_xi (m := 3) (by decide) hf hh hu hflow s (t - T)
    have hDS_c1 : ContDiff ℝ 1 (fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ'])) :=
      (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hS_c2 :
        ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']))).2.2
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDS_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hsens t ht s hs z hz).2.2.2.2) (convex_closedBall _ R) hξ₁ hξ₂
    change ‖(fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) ξ₂ -
      fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) ξ₁) v w‖ ≤ _
    exact (le_opNorm₂ _ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg v)) (norm_nonneg w))

/-- Uniform Lipschitz continuity of the second partial Fréchet derivative `hE` of `cumOutputError`
on `closedBall (refTraj f u x₀ (t - T)) R` across all `t ≥ T`. -/
theorem IsRegularlyBoundedAt.exists_lipschitz_hessian_cumOutputError
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ L_H > 0, ∀ t ≥ T,
      ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
      ∀ ζ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ζ₂ ∈ rB[f, u, x₀, t, T, R],
        ‖hE[f, h, u, t, T, ξ₁, ξ₂] - hE[f, h, u, t, T, ζ₁, ζ₂]‖ ≤
          L_H * (‖ξ₁ - ζ₁‖ + ‖ξ₂ - ζ₂‖) := by
  obtain ⟨R, hR, M₀, hM₀, M₁, hM₁, M₂, hM₂, M₃, hM₃, hOutB⟩ :=
    hreg.exists_bound_outputLp_two hT hf hh hU hu hflow
  let L_H := 2 * T * (3 * M₁ * M₂ + 2 * M₀ * M₃)
  refine ⟨R, hR, L_H, by positivity, fun t ht ξ₁ hξ₁ ξ₂ hξ₂ ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  have hlen : t - (t - T) = T := sub_sub_cancel t T
  obtain ⟨hnorm, hlip⟩ := hOutB t ht hs₁ hs₁₂
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let Out := oLp3[t, T, hs₁, hs₁₂]
  have hOut_c2 : ContDiff ℝ 2 Out := contDiff_outputLp one_le_two
    (hf.of_le (by norm_num)) (hh.of_le (by norm_num)) hu hflow hs₁ hs₁₂
  have hhess_eq : ∀ a b v w, hE[f, h, u, t, T, a, b] v w =
      2 * lpInnerCLM Euc[n_y] hs₁₂ (fderiv ℝ Out b v) (fderiv ℝ Out b w) +
      2 * lpInnerCLM Euc[n_y] hs₁₂ (Out b - Out a) (fderiv ℝ (fderiv ℝ Out) b v w) := by
    intro a b v w; let φ := fun z ↦ Out z - Out a
    have hφ_c2 : ContDiff ℝ 2 φ := hOut_c2.sub contDiff_const
    have hφ_d1 : fderiv ℝ φ = fderiv ℝ Out := funext fun z ↦
      (((hOut_c2.of_le one_le_two).differentiable one_ne_zero z).hasFDerivAt.sub_const _).fderiv
    simp_rw [cumOutputError_eq_lpInnerCLM hf1 hh.continuous hu hflow hs₁ hs₁₂]
    rw [fderiv_two_lpInner_self hs₁₂ hφ_c2 b v w, hφ_d1]
  refine opNorm₂_le (hE[f, h, u, t, T, ξ₁, ξ₂] - hE[f, h, u, t, T, ζ₁, ζ₂]) (by positivity)
    fun v w ↦ ?_
  simp only [sub_apply]; rw [hhess_eq ξ₁ ξ₂ v w, hhess_eq ζ₁ ζ₂ v w, Real.norm_eq_abs]
  let I := lpInnerCLM Euc[n_y] hs₁₂
  have hsplit : (2 * I (fderiv ℝ Out ξ₂ v) (fderiv ℝ Out ξ₂ w) +
        2 * I (Out ξ₂ - Out ξ₁) (fderiv ℝ (fderiv ℝ Out) ξ₂ v w)) -
      (2 * I (fderiv ℝ Out ζ₂ v) (fderiv ℝ Out ζ₂ w) +
        2 * I (Out ζ₂ - Out ζ₁) (fderiv ℝ (fderiv ℝ Out) ζ₂ v w)) =
      2 * (I (fderiv ℝ Out ξ₂ v) (fderiv ℝ Out ξ₂ w) -
        I (fderiv ℝ Out ζ₂ v) (fderiv ℝ Out ζ₂ w)) +
      2 * (I (Out ξ₂ - Out ξ₁) (fderiv ℝ (fderiv ℝ Out) ξ₂ v w) -
        I (Out ζ₂ - Out ζ₁) (fderiv ℝ (fderiv ℝ Out) ζ₂ v w)) := by ring
  rw [hsplit]
  have hd1_v : ‖fderiv ℝ Out ξ₂ v - fderiv ℝ Out ζ₂ v‖ ≤ M₂ * ‖ξ₂ - ζ₂‖ * ‖v‖ :=
    ((fderiv ℝ Out ξ₂ - fderiv ℝ Out ζ₂).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hlip ζ₂ hζ₂ ξ₂ hξ₂).2.1 (norm_nonneg v))
  have hd1_w : ‖fderiv ℝ Out ξ₂ w - fderiv ℝ Out ζ₂ w‖ ≤ M₂ * ‖ξ₂ - ζ₂‖ * ‖w‖ :=
    ((fderiv ℝ Out ξ₂ - fderiv ℝ Out ζ₂).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hlip ζ₂ hζ₂ ξ₂ hξ₂).2.1 (norm_nonneg w))
  have hn1_w : ‖fderiv ℝ Out ξ₂ w‖ ≤ M₁ * ‖w‖ :=
    ((fderiv ℝ Out ξ₂).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hnorm ξ₂ hξ₂).2.1 (norm_nonneg w))
  have hn1_v : ‖fderiv ℝ Out ζ₂ v‖ ≤ M₁ * ‖v‖ :=
    ((fderiv ℝ Out ζ₂).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hnorm ζ₂ hζ₂).2.1 (norm_nonneg v))
  have hp1 : |I (fderiv ℝ Out ξ₂ v) (fderiv ℝ Out ξ₂ w) -
      I (fderiv ℝ Out ζ₂ v) (fderiv ℝ Out ζ₂ w)| ≤
        2 * T * M₁ * M₂ * ‖ξ₂ - ζ₂‖ * ‖v‖ * ‖w‖ := by
    have hb := abs_lpInnerCLM_sub_le hs₁₂ (fderiv ℝ Out ξ₂ v) (fderiv ℝ Out ζ₂ v)
      (fderiv ℝ Out ξ₂ w) (fderiv ℝ Out ζ₂ w)
    rw [hlen] at hb
    exact hb.trans ((add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hd1_v hT.le) hn1_w (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hn1_v hT.le) hd1_w (norm_nonneg _) (by positivity))
      ).trans_eq (by ring))
  have hout_diff : ‖(Out ξ₂ - Out ξ₁) - (Out ζ₂ - Out ζ₁)‖ ≤
      M₁ * (‖ξ₁ - ζ₁‖ + ‖ξ₂ - ζ₂‖) := by
    have hab : (Out ξ₂ - Out ξ₁) - (Out ζ₂ - Out ζ₁) = (Out ξ₂ - Out ζ₂) - (Out ξ₁ - Out ζ₁) := by
      abel
    rw [hab]; exact ((norm_sub_le _ _).trans (add_le_add (hlip ζ₂ hζ₂ ξ₂ hξ₂).1
      (hlip ζ₁ hζ₁ ξ₁ hξ₁).1)).trans_eq (by ring)
  have hout_ζ : ‖Out ζ₂ - Out ζ₁‖ ≤ 2 * M₀ :=
    ((norm_sub_le _ _).trans (add_le_add (hnorm ζ₂ hζ₂).1 (hnorm ζ₁ hζ₁).1)).trans_eq (by ring)
  have hd2_n : ‖fderiv ℝ (fderiv ℝ Out) ξ₂ v w‖ ≤ M₂ * ‖v‖ * ‖w‖ :=
    (le_opNorm₂ _ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnorm ξ₂ hξ₂).2.2 (norm_nonneg v)) (norm_nonneg w))
  have hd2_d : ‖fderiv ℝ (fderiv ℝ Out) ξ₂ v w - fderiv ℝ (fderiv ℝ Out) ζ₂ v w‖ ≤
      M₃ * ‖ξ₂ - ζ₂‖ * ‖v‖ * ‖w‖ :=
    (le_opNorm₂ (fderiv ℝ (fderiv ℝ Out) ξ₂ - fderiv ℝ (fderiv ℝ Out) ζ₂) v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlip ζ₂ hζ₂ ξ₂ hξ₂).2.2
        (norm_nonneg v)) (norm_nonneg w))
  have hp2 : |I (Out ξ₂ - Out ξ₁) (fderiv ℝ (fderiv ℝ Out) ξ₂ v w) -
      I (Out ζ₂ - Out ζ₁) (fderiv ℝ (fderiv ℝ Out) ζ₂ v w)| ≤
        (T * M₁ * M₂ * (‖ξ₁ - ζ₁‖ + ‖ξ₂ - ζ₂‖) + 2 * T * M₀ * M₃ * ‖ξ₂ - ζ₂‖) * ‖v‖ * ‖w‖ := by
    have hb := abs_lpInnerCLM_sub_le hs₁₂ (Out ξ₂ - Out ξ₁) (Out ζ₂ - Out ζ₁)
      (fderiv ℝ (fderiv ℝ Out) ξ₂ v w) (fderiv ℝ (fderiv ℝ Out) ζ₂ v w)
    rw [hlen] at hb
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hout_diff hT.le)
      hd2_n (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hout_ζ hT.le)
      hd2_d (norm_nonneg _) (by positivity)
    exact hb.trans ((add_le_add hm1 hm2).trans_eq (by ring))
  have htri : |2 * (I (fderiv ℝ Out ξ₂ v) (fderiv ℝ Out ξ₂ w) -
        I (fderiv ℝ Out ζ₂ v) (fderiv ℝ Out ζ₂ w)) +
      2 * (I (Out ξ₂ - Out ξ₁) (fderiv ℝ (fderiv ℝ Out) ξ₂ v w) -
        I (Out ζ₂ - Out ζ₁) (fderiv ℝ (fderiv ℝ Out) ζ₂ v w))| ≤
      2 * (2 * T * M₁ * M₂ * ‖ξ₂ - ζ₂‖ * ‖v‖ * ‖w‖) +
        2 * ((T * M₁ * M₂ * (‖ξ₁ - ζ₁‖ + ‖ξ₂ - ζ₂‖) + 2 * T * M₀ * M₃ * ‖ξ₂ - ζ₂‖) *
          ‖v‖ * ‖w‖) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hp1 two_pos.le
    · rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hp2 two_pos.le
  have hle_sum : ‖ξ₂ - ζ₂‖ ≤ ‖ξ₁ - ζ₁‖ + ‖ξ₂ - ζ₂‖ := le_add_of_nonneg_left (norm_nonneg _)
  have hvw : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
  have hcoef : 0 ≤ 2 * T * (2 * M₁ * M₂ + 2 * M₀ * M₃) := by positivity
  exact htri.trans (by
    dsimp only [L_H]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_sum hvw) hcoef])

/-- Uniform Hessian oscillation bound around `(refTraj f u x₀ (t - T), refTraj f u x₀ (t - T))`
(`eq:hessian_upper_bound_mean_value_th`, Appendix D). -/
theorem IsRegularlyBoundedAt.exists_oscillation_hessian_cumOutputError
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ L_H > 0, ∀ t ≥ T,
      ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
        ‖hE[f, h, u, t, T, ξ₁, ξ₂] -
          hE[f, h, u, t, T, refTraj f u x₀ (t - T), refTraj f u x₀ (t - T)]‖ ≤
            L_H * (‖ξ₁ - refTraj f u x₀ (t - T)‖ + ‖ξ₂ - refTraj f u x₀ (t - T)‖) := by
  obtain ⟨R, hR, L_H, hL_H, hlip⟩ :=
    hreg.exists_lipschitz_hessian_cumOutputError hT hf hh hU hu hflow
  exact ⟨R, hR, L_H, hL_H, fun t ht ξ₁ hξ₁ ξ₂ hξ₂ ↦ hlip t ht ξ₁ hξ₁ ξ₂ hξ₂
    (refTraj f u x₀ (t - T)) (mem_closedBall_self hR.le)
    (refTraj f u x₀ (t - T)) (mem_closedBall_self hR.le)⟩

/-- Lemma 4.13 (`lem:obs_gram_hess_regular`): under `C³` regularity, compact `U`, and
`IsRegularlyBoundedAt f u x₀ T`, a uniform observability Gramian lower bound along `refTraj` is
equivalent to a uniform Hessian lower bound on `closedBall (refTraj f u x₀ (t - T)) R`. -/
theorem obsGramian_lower_bound_iff_hessian_lower_bound
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    (∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v]) ↔
      ∃ R > 0, ∃ μ > 0, ∀ t ≥ T, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
        ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v := by
  have ⟨hf2, hh2⟩ : ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h :=
    ⟨hf.of_le (by norm_num), hh.of_le (by norm_num)⟩
  constructor
  · rintro ⟨μ', hμ', hgram⟩
    obtain ⟨R', hR', L_H, hL_H, hosc⟩ :=
      hreg.exists_oscillation_hessian_cumOutputError hT hf hh hU hu hflow
    let R := min R' (μ' / (2 * L_H))
    have hR : 0 < R := lt_min hR' (div_pos hμ' (by positivity))
    refine ⟨R, hR, μ', hμ', fun t ht ξ₁ hξ₁ ξ₂ hξ₂ v ↦ ?_⟩
    let c := refTraj f u x₀ (t - T)
    have hξ₁' : ξ₁ ∈ closedBall c R' :=
      mem_closedBall.mpr ((mem_closedBall.mp hξ₁).trans (min_le_left _ _))
    have hξ₂' : ξ₂ ∈ closedBall c R' :=
      mem_closedBall.mpr ((mem_closedBall.mp hξ₂).trans (min_le_left _ _))
    have hR_le : R ≤ μ' / (2 * L_H) := min_le_right _ _
    have hsum_le : L_H * (‖ξ₁ - c‖ + ‖ξ₂ - c‖) ≤ μ' := by
      have hd₁ : ‖ξ₁ - c‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hξ₁
      have hd₂ : ‖ξ₂ - c‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hξ₂
      calc L_H * (‖ξ₁ - c‖ + ‖ξ₂ - c‖) ≤ L_H * (2 * R) := by nlinarith
        _ ≤ L_H * (2 * (μ' / (2 * L_H))) := by nlinarith
        _ = μ' := by field_simp [hL_H.ne']
    have hop : ‖hE[f, h, u, t, T, ξ₁, ξ₂] - hE[f, h, u, t, T, c, c]‖ ≤ μ' :=
      (hosc t ht ξ₁ hξ₁' ξ₂ hξ₂').trans hsum_le
    have hdiff : |(hE[f, h, u, t, T, ξ₁, ξ₂] - hE[f, h, u, t, T, c, c]) v v| ≤ μ' * ‖v‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact ((le_opNorm₂ _ v v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hop (norm_nonneg v)) (norm_nonneg v))).trans_eq (by ring)
    have hsub : (hE[f, h, u, t, T, ξ₁, ξ₂] - hE[f, h, u, t, T, c, c]) v v =
        hE[f, h, u, t, T, ξ₁, ξ₂] v v - hE[f, h, u, t, T, c, c] v v := by simp only [sub_apply]
    rw [hsub] at hdiff
    have hdiag : 2 * μ' * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, c, c] v v := by
      rw [fderiv_two_cumOutputError_self hf2 hh2 hu hflow hT ht c v v]; linarith [hgram t ht v]
    have hneg : hE[f, h, u, t, T, c, c] v v - hE[f, h, u, t, T, ξ₁, ξ₂] v v ≤ μ' * ‖v‖ ^ 2 :=
      (neg_sub (hE[f, h, u, t, T, ξ₁, ξ₂] v v) (hE[f, h, u, t, T, c, c] v v) ▸
        neg_le_abs _).trans hdiff
    linarith
  · rintro ⟨R, hR, μ, hμ, hhess⟩; refine ⟨μ / 2, half_pos hμ, fun t ht v ↦ ?_⟩
    let c := refTraj f u x₀ (t - T)
    have hc := hhess t ht c (mem_closedBall_self hR.le) c (mem_closedBall_self hR.le) v
    rw [fderiv_two_cumOutputError_self hf2 hh2 hu hflow hT ht c v v] at hc; linarith
end C3RegularBounded

section ConverseAndCorollaries
variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}

private lemma obsGramian_lower_bound_of_finiteSensitivity (hf : ContDiff ℝ 2 f)
    (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {x₀ : Euc[n_x]} {T : ℝ}
    (hfs : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T) :
    ∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v] := by
  rcases Nat.eq_zero_or_pos n_x with rfl | hn
  · refine ⟨1, one_pos, fun t _ v ↦ ?_⟩
    rw [Subsingleton.elim v 0, norm_zero, map_zero, inner_zero_left]; norm_num
  · have : NeZero n_x := ⟨hn.ne'⟩
    obtain ⟨hT, R_p, hR_p, κ, hsens, hbound⟩ := hfs
    obtain ⟨_, r_s, hr_s, μ', hμ', hquad⟩ := hasFiniteSensitivity_iff_exists_quadratic_le.mp hsens
    refine ⟨μ', hμ', fun t ht v ↦ ?_⟩
    let c := refTraj f u x₀ (t - T); let u_cost := fun ξ ↦ cumOutputError f h u (t - T) t c ξ
    let ψ : Euc[n_x] → ℝ := fun ξ ↦ μ' * ‖ξ - c‖ ^ 2
    have hu_c2 : ContDiffAt ℝ 2 u_cost c := (contDiff_two_cumOutputError_right hf hh hu hflow
      (sub_nonneg.mpr ht) (sub_le_self t hT.le) c).contDiffAt
    have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hmin : IsLocalMin (fun ξ ↦ u_cost ξ - ψ ξ) c := by
      rw [IsLocalMin, IsMinFilter]; filter_upwards [ball_mem_nhds c (lt_min hR_p hr_s)] with ξ hξ
      have hξ_R : ξ ∈ closedBall c R_p :=
        mem_closedBall.mpr ((mem_ball.mp hξ).le.trans (min_le_left _ _))
      have hξ_r : ‖c - ξ‖ ∈ Icc 0 r_s := ⟨norm_nonneg _, (norm_sub_rev c ξ).trans_le
        ((dist_eq_norm ξ c).symm.trans_le ((mem_ball.mp hξ).le.trans (min_le_right _ _)))⟩
      have h1 := hquad ‖c - ξ‖ hξ_r; have h2 := hbound t ht c (mem_closedBall_self hR_p.le) ξ hξ_R
      rw [norm_sub_rev] at h1 h2; dsimp only [u_cost, ψ]
      rw [cumOutputError_self, sub_self, norm_zero, sq, zero_mul, mul_zero, sub_zero]; linarith
    have hle := ContDiff.fderiv_two_le_of_isLocalMin hu_c2 hψ_c2.contDiffAt hmin v
    have hψ_d2 : fderiv ℝ (fderiv ℝ ψ) c v v = 2 * (μ' * ‖v‖ ^ 2) :=
      ContDiff.fderiv_two_eq_of_comp_line_quadratic (c₀ := 0) (c₁ := 0) (c₂ := μ' * ‖v‖ ^ 2)
        hψ_c2.contDiffAt <| Eventually.of_forall fun s ↦ by
          simp only [ψ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          rw [mul_pow, sq_abs]; ring
    have hdiag : 2 * (μ' * ‖v‖ ^ 2) ≤ hE[f, h, u, t, T, c, c] v v := by linarith
    rw [fderiv_two_cumOutputError_self hf hh hu hflow hT ht c v v] at hdiag; linarith

/-- Proposition 4.14 (`prop:converse_hessian_lower_bound_weak_reg_per`): converse uniform Hessian
lower bound under weak regular persistence with finite sensitivity and `IsRegularlyBoundedAt`. -/
theorem exists_hessian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt
    (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h) (hU : IsCompact U)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {x₀ : Euc[n_x]} {T : ℝ}
    (hfs : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ R > 0, ∃ μ > 0, ∀ t ≥ T, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
      ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v :=
  (obsGramian_lower_bound_iff_hessian_lower_bound hfs.1 hf hh hU hu hflow hreg).mp
    (obsGramian_lower_bound_of_finiteSensitivity (hf.of_le (by norm_num)) (hh.of_le (by norm_num))
      hu hflow hfs)

/-- Corollary 4.15 (`cor:grammian_bound_definite_weak_reg_per`, finite-sensitivity forward). -/
theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_obsGramian_lower_bound [NeZero n_x]
    {x₀ : Euc[n_x]} {T : ℝ} (hT : 0 < T) (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h)
    (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hreg : IsRegularlyBoundedAt f u x₀ T)
    (hgram : ∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v]) :
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T :=
  isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_hessian_lower_bound
    (hf.of_le (by norm_num)) (hh.of_le (by norm_num)) hu hflow hT
    ((obsGramian_lower_bound_iff_hessian_lower_bound hT hf hh hU hu hflow hreg).mp hgram)

/-- Corollary 4.15 (`cor:grammian_bound_definite_weak_reg_per`, forward direction). -/
theorem isWeaklyRegularlyPersistentAt_of_obsGramian_lower_bound (hf : ContDiff ℝ 3 f)
    (hh : ContDiff ℝ 3 h) (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U)
    (hflow : HasGlobalControlFlow f u) {x₀ : Euc[n_x]}
    (hgram : ∃ T > 0, IsRegularlyBoundedAt f u x₀ T ∧
      ∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v]) :
    IsWeaklyRegularlyPersistentAt f h u x₀ := by
  obtain ⟨T, hT, hreg, hμ⟩ := hgram
  obtain ⟨R, hR, μ, hμ_pos, hhess⟩ :=
    (obsGramian_lower_bound_iff_hessian_lower_bound hT hf hh hU hu hflow hreg).mp hμ
  exact isWeaklyRegularlyPersistentAt_of_hessian_lower_bound (hf.of_le (by norm_num))
    (hh.of_le (by norm_num)) hu hflow ⟨T, hT, R, hR, μ, hμ_pos, hhess⟩

/-- Corollary 4.15 (`cor:grammian_bound_definite_weak_reg_per`, converse direction). -/
theorem exists_obsGramian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt
    (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h) (hU : IsCompact U)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {x₀ : Euc[n_x]} {T : ℝ}
    (hfs : IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    ∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v] :=
  (obsGramian_lower_bound_iff_hessian_lower_bound hfs.1 hf hh hU hu hflow hreg).mpr
    (exists_hessian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt
      hf hh hU hu hflow hfs hreg)

/-- Corollary 4.15 (`cor:grammian_bound_definite_weak_reg_per`, `[NeZero n_x]` equivalence). -/
theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff_obsGramian_lower_bound [NeZero n_x]
    {x₀ : Euc[n_x]} {T : ℝ} (hT : 0 < T) (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h)
    (hU : IsCompact U) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hreg : IsRegularlyBoundedAt f u x₀ T) :
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt f h u x₀ T ↔
      ∃ μ > 0, ∀ t ≥ T, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ gQ[f, h, u, x₀, t, T, v] :=
  ⟨fun hfs ↦ exists_obsGramian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt
    hf hh hU hu hflow hfs hreg,
    isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_obsGramian_lower_bound
      hT hf hh hU hu hflow hreg⟩
end ConverseAndCorollaries
end UniformTubeAndGramianBounds
end Papers.arxiv_2104_12328.MHE
