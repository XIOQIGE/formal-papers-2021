module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.BellmanValue

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Coercive Operator Inversion, Closed-Loop Trajectories, Flows, and Policy Evaluation

This module formalizes bounded operator inversion for symmetric coercive control-cost operators via
Lax–Milgram, closed-loop Carathéodory state trajectories, global closed-loop existence and
uniqueness, the closed-loop state and space-time flow maps $\Phi_\tau^\alpha$ with semigroup
composition, and closed-loop policy evaluation functionals $\mathcal{J}^\alpha(t_0, x)$ under
standard Lean axioms for Section 2 and Section 4 of Oster, Sallandt, and Schneider
(`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.clmInv`,
  `Papers.arxiv_2104_06108.exists_clmInv_of_symm_coercive`,
  `Papers.arxiv_2104_06108.clmInv_smul_id`,
  `Papers.arxiv_2104_06108.clmInv_toEuclideanLin`.
* `Papers.arxiv_2104_06108.closedLoopRHS`,
  `Papers.arxiv_2104_06108.IsClosedLoopTrajOn`,
  `Papers.arxiv_2104_06108.exists_closedLoopTrajOn_univ`,
  `Papers.arxiv_2104_06108.closedLoopTrajectory`.
* `Papers.arxiv_2104_06108.closedLoopStateFlow`,
  `Papers.arxiv_2104_06108.closedLoopFlow`,
  `Papers.arxiv_2104_06108.closedLoopStateFlow_add`,
  `Papers.arxiv_2104_06108.closedLoopFlow_add`.
* `Papers.arxiv_2104_06108.policyStageCost`,
  `Papers.arxiv_2104_06108.policyCostFunctional`,
  `Papers.arxiv_2104_06108.optimalValueFun_le_policyCostFunctional`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - `\label{eq:closed_loop}`, and line 437 (lines 419–438):
    `closedLoopRHS`, `IsClosedLoopTrajOn`, `closedLoopTrajectory`, `closedLoopFlow`,
    `policyCostFunctional`, `optimalValueFun_le_policyCostFunctional`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Bounded Operator Inverse `clmInv` and Lax–Milgram Coercive Self-Adjoint Invertibility -/

section OperatorInverse

section NormedInverse
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Canonical two-sided continuous linear inverse selector on a real normed space, returning `0`
when `L` has no two-sided continuous linear inverse. -/
noncomputable def clmInv (L : U →L[ℝ] U) : U →L[ℝ] U := by
  classical
  exact if h : ∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U then h.choose else 0

/-- Definitional unfolding of `clmInv`. -/
theorem clmInv_def (L : U →L[ℝ] U) :
    clmInv L = @dite _ (∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Uniqueness characterization of `clmInv` from any two-sided continuous linear inverse `M`. -/
theorem eq_clmInv_of_comp_eq_id {L M : U →L[ℝ] U}
    (hLM : L.comp M = .id ℝ U) (hML : M.comp L = .id ℝ U) : clmInv L = M := by
  have hex : ∃ N : U →L[ℝ] U, L.comp N = .id ℝ U ∧ N.comp L = .id ℝ U := ⟨M, hLM, hML⟩
  rw [clmInv_def]; simp only [hex, ↓reduceDIte]
  calc hex.choose = (M.comp L).comp hex.choose := by rw [hML, ContinuousLinearMap.id_comp]
    _ = M := by rw [ContinuousLinearMap.comp_assoc, hex.choose_spec.1, ContinuousLinearMap.comp_id]

/-- Right composition cancellation `L ∘ clmInv L = id` when `L` is invertible. -/
theorem comp_clmInv {L : U →L[ℝ] U}
    (hex : ∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U) :
    L.comp (clmInv L) = .id ℝ U := by
  obtain ⟨M, hLM, hML⟩ := hex; rwa [eq_clmInv_of_comp_eq_id hLM hML]

/-- Left composition cancellation `clmInv L ∘ L = id` when `L` is invertible. -/
theorem clmInv_comp {L : U →L[ℝ] U}
    (hex : ∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U) :
    (clmInv L).comp L = .id ℝ U := by
  obtain ⟨M, hLM, hML⟩ := hex; rwa [eq_clmInv_of_comp_eq_id hLM hML]

/-- Pointwise right cancellation `L (clmInv L u) = u` when `L` is invertible. -/
theorem clmInv_apply_cancel_right {L : U →L[ℝ] U}
    (hex : ∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U) (u : U) :
    L (clmInv L u) = u := by simpa using DFunLike.congr_fun (comp_clmInv hex) u

/-- Pointwise left cancellation `clmInv L (L u) = u` when `L` is invertible. -/
theorem clmInv_apply_cancel_left {L : U →L[ℝ] U}
    (hex : ∃ M : U →L[ℝ] U, L.comp M = .id ℝ U ∧ M.comp L = .id ℝ U) (u : U) :
    clmInv L (L u) = u := by simpa using DFunLike.congr_fun (clmInv_comp hex) u

/-- `clmInv` of a continuous linear equivalence equals its inverse map. -/
theorem clmInv_coe_continuousLinearEquiv (e : U ≃L[ℝ] U) :
    clmInv (e : U →L[ℝ] U) = (e.symm : U →L[ℝ] U) :=
  eq_clmInv_of_comp_eq_id (ContinuousLinearMap.ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ by simp)

@[simp, grind =]
theorem clmInv_id : clmInv (ContinuousLinearMap.id ℝ U) = ContinuousLinearMap.id ℝ U :=
  eq_clmInv_of_comp_eq_id (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _)

@[simp, grind =]
theorem clmInv_zero : clmInv (0 : U →L[ℝ] U) = 0 := by
  by_cases hex : ∃ M : U →L[ℝ] U,
      (0 : U →L[ℝ] U).comp M = .id ℝ U ∧ M.comp (0 : U →L[ℝ] U) = .id ℝ U
  · obtain ⟨M, h0M, _⟩ := hex
    have hid : ContinuousLinearMap.id ℝ U = 0 := by simpa using h0M.symm
    exact eq_clmInv_of_comp_eq_id (by simp [hid]) (by simp [hid])
  · rw [clmInv_def]; simp only [hex, ↓reduceDIte]

/-- Scalar-multiple evaluation `clmInv (κ • id) = κ⁻¹ • id` for all `κ : ℝ`. -/
@[simp, grind =]
theorem clmInv_smul_id (κ : ℝ) :
    clmInv (κ • ContinuousLinearMap.id ℝ U) = κ⁻¹ • ContinuousLinearMap.id ℝ U := by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · exact eq_clmInv_of_comp_eq_id
      (by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.id_comp, smul_smul, mul_inv_cancel₀ hκ, one_smul])
      (by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.id_comp, smul_smul, inv_mul_cancel₀ hκ, one_smul])

/-- One-dimensional `smulRight` evaluation of `clmInv`. -/
theorem clmInv_smulRight_one (κ : ℝ) :
    clmInv (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) κ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) κ⁻¹ := by
  have heq : ∀ c : ℝ, ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c =
      c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by ext; simp
  rw [heq κ, heq κ⁻¹, clmInv_smul_id]
end NormedInverse

/-- Euclidean matrix bridge: for any invertible matrix `A : Matrix n n ℝ`, `clmInv` of its
continuous linear operator on `EuclideanSpace ℝ n` is the operator of `A⁻¹`. -/
theorem clmInv_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    clmInv A.toEuclideanLin.toContinuousLinearMap = A⁻¹.toEuclideanLin.toContinuousLinearMap := by
  have hr : A.toEuclideanLin.comp A⁻¹.toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul,
      Matrix.mul_nonsing_inv A hA, Matrix.toLin_one]
  have hl : A⁻¹.toEuclideanLin.comp A.toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul,
      Matrix.nonsing_inv_mul A hA, Matrix.toLin_one]
  exact eq_clmInv_of_comp_eq_id (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hr x)
    (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hl x)

section LaxMilgramCoercive
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Lax–Milgram invertibility of symmetric coercive operators**: if `L : U →L[ℝ] U` is symmetric
and satisfies `ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ` with `0 < ℓ₀`, then `clmInv L` is a two-sided inverse
of `L`, is itself symmetric, and satisfies `‖clmInv L‖ ≤ ℓ₀⁻¹`. -/
theorem exists_clmInv_of_symm_coercive {L : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hsym : ∀ u w : U, ⟪L u, w⟫_ℝ = ⟪u, L w⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ) :
    L.comp (clmInv L) = .id ℝ U ∧ (clmInv L).comp L = .id ℝ U ∧
      (∀ u w : U, ⟪clmInv L u, w⟫_ℝ = ⟪u, clmInv L w⟫_ℝ) ∧ ‖clmInv L‖ ≤ ℓ₀⁻¹ := by
  let B : U →L[ℝ] U →L[ℝ] ℝ := (innerSL ℝ (E := U)).comp L
  have hB_coerc : IsCoercive B := ⟨ℓ₀, hℓ₀, fun u ↦ by
    change ℓ₀ * ‖u‖ * ‖u‖ ≤ ⟪L u, u⟫_ℝ
    rw [real_inner_comm]; simpa only [sq, mul_assoc] using hcoerc u⟩
  let e : U ≃L[ℝ] U := hB_coerc.continuousLinearEquivOfBilin
  have he_eq : (e : U →L[ℝ] U) = L := ContinuousLinearMap.ext fun v ↦
    (hB_coerc.unique_continuousLinearEquivOfBilin fun _ ↦ rfl).symm
  have hinv_eq : clmInv L = (e.symm : U →L[ℝ] U) := he_eq ▸ clmInv_coe_continuousLinearEquiv e
  have hcomp_r : L.comp (clmInv L) = .id ℝ U := by
    rw [hinv_eq, ← he_eq]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hcomp_l : (clmInv L).comp L = .id ℝ U := by
    rw [hinv_eq, ← he_eq]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hcr : ∀ u : U, L (clmInv L u) = u := fun u ↦ by simpa using DFunLike.congr_fun hcomp_r u
  refine ⟨hcomp_r, hcomp_l, fun u w ↦ ?_, ?_⟩
  · calc ⟪clmInv L u, w⟫_ℝ = ⟪clmInv L u, L (clmInv L w)⟫_ℝ := by rw [hcr w]
      _ = ⟪L (clmInv L u), clmInv L w⟫_ℝ := (hsym _ _).symm
      _ = ⟪u, clmInv L w⟫_ℝ := by rw [hcr u]
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hℓ₀.le) fun u ↦ ?_
    set z := clmInv L u
    by_cases hz : ‖z‖ = 0
    · rw [hz]; positivity
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      have h1 : ℓ₀ * ‖z‖ ^ 2 ≤ ‖z‖ * ‖u‖ :=
        (hcoerc z).trans ((hcr u ▸ real_inner_le_norm z u))
      rw [inv_mul_eq_div, le_div_iff₀ hℓ₀, mul_comm]; nlinarith

/-- Pointwise right cancellation `L (clmInv L u) = u` for symmetric coercive `L`. -/
theorem clmInv_apply_cancel_right_of_symm_coercive {L : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hsym : ∀ u w : U, ⟪L u, w⟫_ℝ = ⟪u, L w⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ) (u : U) : L (clmInv L u) = u := by
  simpa using DFunLike.congr_fun (exists_clmInv_of_symm_coercive hsym hℓ₀ hcoerc).1 u

/-- Pointwise left cancellation `clmInv L (L u) = u` for symmetric coercive `L`. -/
theorem clmInv_apply_cancel_left_of_symm_coercive {L : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hsym : ∀ u w : U, ⟪L u, w⟫_ℝ = ⟪u, L w⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ) (u : U) : clmInv L (L u) = u := by
  simpa using DFunLike.congr_fun (exists_clmInv_of_symm_coercive hsym hℓ₀ hcoerc).2.1 u
end LaxMilgramCoercive
end OperatorInverse

/-! ### 2. Closed-Loop System, Policy Evaluation Functional, and Closed-Loop Flow -/

section ClosedLoopSystem

section ClosedLoopDefs
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {α : ℝ → E → U}

/-- Closed-loop ODE vector field $f(t, y) + g(t, y) \alpha(t, y)$. -/
def closedLoopRHS (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (α : ℝ → E → U)
    (t : ℝ) (y : E) : E := controlAffineRHS f g t y (α t y)

/-- Function-level unfolding of `closedLoopRHS`. -/
theorem closedLoopRHS_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (α : ℝ → E → U) :
    closedLoopRHS f g α = fun t y ↦ controlAffineRHS f g t y (α t y) := by rfl

@[simp, grind =]
theorem closedLoopRHS_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (α : ℝ → E → U)
    (t : ℝ) (y : E) : closedLoopRHS f g α t y = controlAffineRHS f g t y (α t y) := by rfl

/-- Carathéodory closed-loop trajectory predicate on $[t_0, t_1]$ in $\Omega$ under $\alpha$. -/
def IsClosedLoopTrajOn (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (x : E) (y : ℝ → E) : Prop :=
  IsAdmissibleControlTrajOn f g Ω t₀ t₁ x (fun t ↦ α t (y t)) y

/-- Definitional unfolding of `IsClosedLoopTrajOn`. -/
theorem isClosedLoopTrajOn_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (x : E) (y : ℝ → E) :
    IsClosedLoopTrajOn f g Ω α t₀ t₁ x y =
      IsAdmissibleControlTrajOn f g Ω t₀ t₁ x (fun t ↦ α t (y t)) y := by rfl

@[simp, grind =]
theorem isClosedLoopTrajOn_iff {t₀ t₁ : ℝ} {x : E} {y : ℝ → E} :
    IsClosedLoopTrajOn f g Ω α t₀ t₁ x y ↔
      IsAdmissibleControlTrajOn f g Ω t₀ t₁ x (fun t ↦ α t (y t)) y := Iff.rfl

section Accessors
variable {t₀ t₁ : ℝ} {x : E} {y y₁ y₂ : ℝ → E}
/-- Underlying open-loop admissibility of a closed-loop trajectory. -/
theorem IsClosedLoopTrajOn.isAdmissibleControlTrajOn (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) :
    IsAdmissibleControlTrajOn f g Ω t₀ t₁ x (fun t ↦ α t (y t)) y := h
/-- Time ordering $t_0 \le t_1$ of a closed-loop trajectory. -/
theorem IsClosedLoopTrajOn.le (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) : t₀ ≤ t₁ :=
  IsAdmissibleControlTrajOn.le h
/-- Continuity of a closed-loop trajectory on $[t_0, t_1]$. -/
theorem IsClosedLoopTrajOn.continuousOn (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) :
    ContinuousOn y (Icc t₀ t₁) := IsAdmissibleControlTrajOn.continuousOn h
/-- Domain invariance $y(t) \in \Omega$ of a closed-loop trajectory on $[t_0, t_1]$. -/
theorem IsClosedLoopTrajOn.mem_domain (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) :
    ∀ t ∈ Icc t₀ t₁, y t ∈ Ω := IsAdmissibleControlTrajOn.mem_domain h
/-- Initial condition $y(t_0) = x$ of a closed-loop trajectory. -/
theorem IsClosedLoopTrajOn.init_eq (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) : y t₀ = x :=
  IsAdmissibleControlTrajOn.init_eq h
/-- Terminal domain membership $y(t_1) \in \Omega$ of a closed-loop trajectory. -/
theorem IsClosedLoopTrajOn.terminal_mem (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y) : y t₁ ∈ Ω :=
  IsAdmissibleControlTrajOn.terminal_mem h
/-- Invariance of `IsClosedLoopTrajOn` under modifying `y` outside $[t_0, t_1]$. -/
theorem IsClosedLoopTrajOn.congr_traj_on (h : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y₁)
    (hy : EqOn y₁ y₂ (Icc t₀ t₁)) : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y₂ :=
  (h.isAdmissibleControlTrajOn.congr_traj_on hy).congr_control fun t ht ↦ by dsimp only; rw [hy ht]
end Accessors

/-- Zero-length closed-loop trajectory on $[t_0, t_0]$ for any $x \in \Omega$. -/
theorem isClosedLoopTrajOn_refl (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ : ℝ) {x : E} (hx : x ∈ Ω) :
    IsClosedLoopTrajOn f g Ω α t₀ t₀ x (Function.const ℝ x) :=
  (isAdmissibleControlTrajOn_refl f g t₀ hx).congr_control_ae (by simp [Filter.EventuallyEq])

/-- Splicing two closed-loop trajectories of the same policy $\alpha$ across $t_m$. -/
theorem IsClosedLoopTrajOn.splice {t₀ tₘ t₁ : ℝ} {x : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsClosedLoopTrajOn f g Ω α t₀ tₘ x y₁)
    (h₂ : IsClosedLoopTrajOn f g Ω α tₘ t₁ (y₁ tₘ) y₂) :
    IsClosedLoopTrajOn f g Ω α t₀ t₁ x (fun t ↦ if t ≤ tₘ then y₁ t else y₂ t) := by
  refine (h₁.isAdmissibleControlTrajOn.splice h₂.isAdmissibleControlTrajOn).congr_control
    fun t ht ↦ ?_
  by_cases hlt : t < tₘ
  · rw [Set.piecewise_eq_of_mem (Ico t₀ tₘ) _ _ ⟨ht.1, hlt⟩]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  · rw [Set.piecewise_eq_of_notMem (Ico t₀ tₘ) _ _ fun hm ↦ hlt hm.2]; dsimp only
    rcases (le_of_not_gt hlt).eq_or_lt with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, h₂.init_eq]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]

private lemma norm_closedLoopRHS_sub_le {s Lf Lg Mg Mα Lα : ℝ} {z₁ z₂ : E}
    (hLg : 0 ≤ Lg) (hMg : 0 ≤ Mg) (hf : ‖f s z₁ - f s z₂‖ ≤ Lf * ‖z₁ - z₂‖)
    (hg : ‖g s z₁ - g s z₂‖ ≤ Lg * ‖z₁ - z₂‖) (hα : ‖α s z₁ - α s z₂‖ ≤ Lα * ‖z₁ - z₂‖)
    (hα₁ : ‖α s z₁‖ ≤ Mα) (hg₂ : ‖g s z₂‖ ≤ Mg) :
    ‖controlAffineRHS f g s z₁ (α s z₁) - controlAffineRHS f g s z₂ (α s z₂)‖ ≤
      (Lf + Lg * Mα + Mg * Lα) * ‖z₁ - z₂‖ := by
  have hsplit : controlAffineRHS f g s z₁ (α s z₁) - controlAffineRHS f g s z₂ (α s z₂) =
      (controlAffineRHS f g s z₁ (α s z₁) - controlAffineRHS f g s z₂ (α s z₁)) +
        g s z₂ (α s z₁ - α s z₂) := by simp only [controlAffineRHS_apply, map_sub]; abel
  have h1 := (norm_controlAffineRHS_sub_same_control_le hf hg).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hα₁ hLg))
      (norm_nonneg _))
  have h2 : ‖g s z₂ (α s z₁ - α s z₂)‖ ≤ (Mg * Lα) * ‖z₁ - z₂‖ :=
    ((g s z₂).le_opNorm _).trans ((mul_le_mul hg₂ hα (norm_nonneg _) hMg).trans_eq (by ring))
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Uniqueness of closed-loop trajectories** on $[t_0, t_1]$ in $\Omega$ under domain-continuous
`g, α` and state-Lipschitz `f, g, α` on $\Omega$. -/
theorem IsClosedLoopTrajOn.eq_on_of_lipschitzOn {t₀ t₁ L_f L_g L_α : ℝ} {x : E} {y₁ y₂ : ℝ → E}
    (hy₁ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y₁) (hy₂ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y₂)
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ Ω))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ t₁ ×ˢ Ω))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hα_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖α t z₁ - α t z₂‖ ≤ L_α * ‖z₁ - z₂‖) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t := by
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα_cont.comp (continuousOn_id.prodMk hy₁.continuousOn) fun s hs ↦ ⟨hs, hy₁.mem_domain s hs⟩)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.comp (continuousOn_id.prodMk hy₂.continuousOn) fun s hs ↦ ⟨hs, hy₂.mem_domain s hs⟩)
  set K : ℝ := max L_f 0 + max L_g 0 * max Mα 0 + max Mg 0 * max L_α 0
  have hpt : ∀ s ∈ Icc t₀ t₁, ‖controlAffineRHS f g s (y₁ s) (α s (y₁ s)) -
      controlAffineRHS f g s (y₂ s) (α s (y₂ s))‖ ≤ K * ‖y₁ s - y₂ s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    have hz₁ := hy₁.mem_domain s hs; have hz₂ := hy₂.mem_domain s hs
    exact norm_closedLoopRHS_sub_le (le_max_right L_g 0) (le_max_right Mg 0)
      ((hf_lip s hs _ hz₁ _ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _)))
      ((hg_lip s hs _ hz₁ _ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _)))
      ((hα_lip s hs _ hz₁ _ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _)))
      ((hMα s hs).trans (le_max_left _ _)) ((hMg s hs).trans (le_max_left _ _))
  intro t ht
  have hle := hy₁.isAdmissibleControlTrajOn.norm_sub_le_of_rhs_lip hy₂.isAdmissibleControlTrajOn
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ by positivity)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) hpt t ht
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

omit [NormedSpace ℝ U] in
private lemma memLp_two_of_continuousOn_Icc {t₀ t₁ : ℝ} {u : ℝ → U}
    (hu : ContinuousOn u (Icc t₀ t₁)) : MemLp u 2 (volume.restrict (Icc t₀ t₁)) := by
  have : Fact (volume (Icc t₀ t₁) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

/-- Global closed-loop existence on `Set.univ` when `closedLoopRHS f g α` is state-Lipschitz. -/
theorem exists_closedLoopTrajOn_univ_of_rhs_lip [CompleteSpace E] {t₀ t₁ L : ℝ} (ht : t₀ ≤ t₁)
    (x : E) (hf_cont : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ Set.univ))
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ t₁ ×ˢ Set.univ))
    (hrhs_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂,
      ‖closedLoopRHS f g α t y₁ - closedLoopRHS f g α t y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃ y : ℝ → E, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y := by
  let F : ℝ → E → E := closedLoopRHS f g α
  have hF_cont_z : ∀ z : E, ContinuousOn (fun s ↦ F s z) (Icc t₀ t₁) := fun z ↦ by
    have hpz : ContinuousOn (fun s : ℝ ↦ (s, z)) (Icc t₀ t₁) :=
      continuousOn_id.prodMk continuousOn_const
    have hmap : MapsTo (fun s : ℝ ↦ (s, z)) (Icc t₀ t₁) (Icc t₀ t₁ ×ˢ (Set.univ : Set E)) :=
      fun s hs ↦ ⟨hs, mem_univ z⟩
    have hbil := (ContinuousLinearMap.id ℝ (U →L[ℝ] E)).isBoundedBilinearMap.continuous
    exact ((hf_cont.comp hpz hmap).add
      (hbil.comp_continuousOn ((hg_cont.comp hpz hmap).prodMk (hα_cont.comp hpz hmap)))).congr
      fun s _ ↦ by simp [F, closedLoopRHS_apply, controlAffineRHS_apply]
  have hode : ODE.IsCaratheodoryLipschitzOn F t₀ t₁ (fun _ ↦ max L 0) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨ht, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ ↦ le_max_right L 0,
      fun z ↦ (hF_cont_z z).aestronglyMeasurable measurableSet_Icc,
      (hF_cont_z 0).integrableOn_Icc, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z₁ z₂
    exact (hrhs_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  let y := hode.forwardSol x
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := hode.continuousOn_forwardSol x
  have hu_cont : ContinuousOn (fun s ↦ α s (y s)) (Icc t₀ t₁) :=
    hα_cont.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  exact ⟨y, isClosedLoopTrajOn_iff.mpr (isAdmissibleControlTrajOn_iff.mpr
    ⟨ht, hy_cont, fun _ _ ↦ mem_univ _, memLp_two_of_continuousOn_Icc hu_cont,
      (hode.integrableOn_comp hy_cont).congr_fun
        (fun s _ ↦ by simp [F, closedLoopRHS_apply]) measurableSet_Icc,
      fun t htm ↦ by
        simpa [F, closedLoopRHS_apply] using hode.forwardSol_eq_add_intervalIntegral x t htm⟩)⟩

/-- **Global closed-loop trajectory existence on `Set.univ`** under continuous `f, g, α` on
`[t₀, t₁] × E`, state-Lipschitz `f, g, α`, and bounded control operator `g`. -/
theorem exists_closedLoopTrajOn_univ [CompleteSpace E] {t₀ t₁ L_f L_g M_g L_α : ℝ} (ht : t₀ ≤ t₁)
    (x : E) (hf_cont : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ Set.univ))
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ t₁ ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖f t y₁ - f t y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖g t y₁ - g t y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hg_bdd : ∀ t ∈ Icc t₀ t₁, ∀ y, ‖g t y‖ ≤ M_g)
    (hα_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖α t y₁ - α t y₂‖ ≤ L_α * ‖y₁ - y₂‖) :
    ∃ y : ℝ → E, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y := by
  have hp0 : ContinuousOn (fun s : ℝ ↦ (s, (0 : E))) (Icc t₀ t₁) :=
    continuousOn_id.prodMk continuousOn_const
  have hm0 : MapsTo (fun s : ℝ ↦ (s, (0 : E))) (Icc t₀ t₁) (Icc t₀ t₁ ×ˢ (Set.univ : Set E)) :=
    fun s hs ↦ ⟨hs, mem_univ 0⟩
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.comp hp0 hm0)
  obtain ⟨Mα0, hMα0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα_cont.comp hp0 hm0)
  set Lf' := max L_f 0; set Lg' := max L_g 0; set Mg' := max M_g 0; set Lα' := max L_α 0
  set Mf' := max Mf0 0; set Mα' := max Mα0 0; set A := Mf' + Mg' * Mα'; set B := Lf' + Mg' * Lα'
  set R := max 1 ((‖x‖ + A * (t₁ - t₀)) * Real.exp (B * (t₁ - t₀)))
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left 1 _)
  let ρ : E → E := TauCeti.radialRetraction R
  have hρ_lip : LipschitzWith 2 ρ := TauCeti.lipschitzWith_radialRetraction hR0
  let fR : ℝ → E → E := fun t z ↦ f t (ρ z)
  let gR : ℝ → E → (U →L[ℝ] E) := fun t z ↦ g t (ρ z)
  let αR : ℝ → E → U := fun t z ↦ α t (ρ z)
  have hρ_map : MapsTo (fun q : ℝ × E ↦ (q.1, ρ q.2))
      (Icc t₀ t₁ ×ˢ Set.univ) (Icc t₀ t₁ ×ˢ Set.univ) := fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hρ_c : ContinuousOn (fun q : ℝ × E ↦ (q.1, ρ q.2)) (Icc t₀ t₁ ×ˢ Set.univ) :=
    (continuous_fst.prodMk (hρ_lip.continuous.comp continuous_snd)).continuousOn
  have hα_bz : ∀ s ∈ Icc t₀ t₁, ∀ z : E, ‖α s z‖ ≤ Mα' + Lα' * ‖z‖ := fun s hs z ↦ by
    have h1 := (norm_add_le (α s z - α s 0) (α s 0)).trans (add_le_add
      ((hα_lip s hs z 0).trans (mul_le_mul_of_nonneg_right (le_max_left L_α 0) (norm_nonneg _)))
      ((hMα0 s hs).trans (le_max_left Mα0 0)))
    rw [sub_add_cancel, sub_zero] at h1; linarith
  have hf_bz : ∀ s ∈ Icc t₀ t₁, ∀ z : E, ‖f s z‖ ≤ Mf' + Lf' * ‖z‖ := fun s hs z ↦ by
    have h1 := (norm_add_le (f s z - f s 0) (f s 0)).trans (add_le_add
      ((hf_lip s hs z 0).trans (mul_le_mul_of_nonneg_right (le_max_left L_f 0) (norm_nonneg _)))
      ((hMf0 s hs).trans (le_max_left Mf0 0)))
    rw [sub_add_cancel, sub_zero] at h1; linarith
  have hrhsR_lip : ∀ s ∈ Icc t₀ t₁, ∀ z₁ z₂,
      ‖closedLoopRHS fR gR αR s z₁ - closedLoopRHS fR gR αR s z₂‖ ≤
        (2 * (Lf' + Lg' * (Mα' + Lα' * R) + Mg' * Lα')) * ‖z₁ - z₂‖ := fun s hs z₁ z₂ ↦ by
    have hρ_sub : ‖ρ z₁ - ρ z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by simpa using hρ_lip.norm_sub_le z₁ z₂
    have hα₁_le : ‖α s (ρ z₁)‖ ≤ Mα' + Lα' * R := (hα_bz s hs (ρ z₁)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left
        (by rw [TauCeti.norm_radialRetraction hR0]; exact min_le_right _ _) (le_max_right L_α 0)))
    have hbase := norm_closedLoopRHS_sub_le (f := f) (g := g) (α := α) (le_max_right L_g 0)
      (le_max_right M_g 0)
      ((hf_lip s hs (ρ z₁) (ρ z₂)).trans (mul_le_mul_of_nonneg_right (le_max_left L_f 0)
        (norm_nonneg _)))
      ((hg_lip s hs (ρ z₁) (ρ z₂)).trans (mul_le_mul_of_nonneg_right (le_max_left L_g 0)
        (norm_nonneg _)))
      ((hα_lip s hs (ρ z₁) (ρ z₂)).trans (mul_le_mul_of_nonneg_right (le_max_left L_α 0)
        (norm_nonneg _)))
      hα₁_le ((hg_bdd s hs (ρ z₂)).trans (le_max_left M_g 0))
    simp only [closedLoopRHS_apply, controlAffineRHS_apply, fR, gR, αR] at hbase ⊢
    dsimp only [Lf', Lg', Mg', Lα'] at hbase ⊢
    calc ‖f s (ρ z₁) + (g s (ρ z₁)) (α s (ρ z₁)) -
          (f s (ρ z₂) + (g s (ρ z₂)) (α s (ρ z₂)))‖
      _ ≤ (max L_f 0 + max L_g 0 * (Mα' + max L_α 0 * R) + max M_g 0 * max L_α 0) *
            (2 * ‖z₁ - z₂‖) :=
          hbase.trans (mul_le_mul_of_nonneg_left hρ_sub (by positivity))
      _ = 2 * (max L_f 0 + max L_g 0 * (Mα' + max L_α 0 * R) + max M_g 0 * max L_α 0) *
            ‖z₁ - z₂‖ := by ring
  obtain ⟨y, hy⟩ := exists_closedLoopTrajOn_univ_of_rhs_lip (f := fR) (g := gR) (α := αR) ht x
    ((hf_cont.comp hρ_c hρ_map).congr fun _ _ ↦ rfl)
    ((hg_cont.comp hρ_c hρ_map).congr fun _ _ ↦ rfl)
    ((hα_cont.comp hρ_c hρ_map).congr fun _ _ ↦ rfl) hrhsR_lip
  have hy_adm := hy.isAdmissibleControlTrajOn
  have hnorm_rhs : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS fR gR s (y s) (αR s (y s))‖ ≤ A + B * ‖y s‖ := fun s hs ↦ by
    have hρy_le : ‖ρ (y s)‖ ≤ ‖y s‖ := by
      rw [TauCeti.norm_radialRetraction hR0]; exact min_le_left _ _
    rw [controlAffineRHS_apply]
    calc ‖fR s (y s) + gR s (y s) (αR s (y s))‖
      _ ≤ (Mf' + Lf' * ‖ρ (y s)‖) + Mg' * (Mα' + Lα' * ‖ρ (y s)‖) :=
          (norm_add_le _ _).trans (add_le_add (hf_bz s hs _)
            (((g s (ρ (y s))).le_opNorm _).trans (mul_le_mul
              ((hg_bdd s hs _).trans (le_max_left M_g 0)) (hα_bz s hs _)
              (norm_nonneg _) (le_max_right M_g 0))))
      _ = A + B * ‖ρ (y s)‖ := by dsimp only [A, B]; ring
      _ ≤ A + B * ‖y s‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hρy_le (by positivity))
  have hy_gr : ∀ r ∈ Icc t₀ t₁, ‖y r‖ ≤ (‖x‖ + A * (t₁ - t₀)) + ∫ s in t₀..r, B * ‖y s‖ :=
    fun r hr ↦ by
      have hBy_int : IntervalIntegrable (fun s ↦ B * ‖y s‖) volume t₀ r :=
        ((hy_adm.continuousOn.mono (Icc_subset_Icc_right hr.2)).norm.const_mul
          B).intervalIntegrable_of_Icc hr.1
      have hA_mono : A * (r - t₀) ≤ A * (t₁ - t₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t₀) (by positivity)
      calc ‖y r‖ ≤ ‖x‖ + ∫ s in t₀..r, (A + B * ‖y s‖) := by
            rw [hy_adm.eq_add_integral r hr]
            exact (norm_add_le _ _).trans (add_le_add le_rfl
              (intervalIntegral.norm_integral_le_of_norm_le hr.1
                (Filter.Eventually.of_forall fun s hs ↦ hnorm_rhs s ⟨hs.1.le, hs.2.trans hr.2⟩)
                (intervalIntegrable_const.add hBy_int)))
        _ = (‖x‖ + A * (r - t₀)) + ∫ s in t₀..r, B * ‖y s‖ := by
            rw [intervalIntegral.integral_add intervalIntegrable_const hBy_int,
              intervalIntegral.integral_const, smul_eq_mul, mul_comm (r - t₀), add_assoc]
        _ ≤ (‖x‖ + A * (t₁ - t₀)) + ∫ s in t₀..r, B * ‖y s‖ := add_le_add (by linarith) le_rfl
  have hρ_id : ∀ s ∈ Icc t₀ t₁, ρ (y s) = y s := fun s hs ↦ by
    refine TauCeti.radialRetraction_of_norm_le ?_
    have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_adm.continuousOn.norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hy_gr s hs
    have hB_mono : (∫ τ in t₀..s, B) ≤ B * (t₁ - t₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t₀)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t₀) (by positivity)
    exact (hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB_mono)
      (by positivity))).trans (le_max_right 1 _)
  have hrhs_eq : ∀ s ∈ Icc t₀ t₁, controlAffineRHS fR gR s (y s) (αR s (y s)) =
      controlAffineRHS f g s (y s) (α s (y s)) := fun s hs ↦ by
    simp only [controlAffineRHS_apply, fR, gR, αR, hρ_id s hs]
  refine ⟨y, isClosedLoopTrajOn_iff.mpr (isAdmissibleControlTrajOn_iff.mpr
    ⟨ht, hy_adm.continuousOn, fun _ _ ↦ mem_univ _,
      (hy_adm.congr_control fun s hs ↦ by dsimp only [αR]; rw [hρ_id s hs]).memLp_control,
      hy_adm.integrableOn_rhs.congr_fun hrhs_eq measurableSet_Icc, fun t htm ↦ ?_⟩)⟩
  rw [hy_adm.eq_add_integral t htm]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦
    hrhs_eq s ⟨(uIcc_of_le htm.1 ▸ hs).1, (uIcc_of_le htm.1 ▸ hs).2.trans htm.2⟩

/-- Canonical closed-loop state trajectory on $[t_0, t_1]$ starting from $x$ under policy $\alpha$,
falling back to the constant function $x$ if no global closed-loop trajectory exists. -/
noncomputable def closedLoopTrajectory (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (x : E) : ℝ → E := by
  classical
  exact if h : ∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y then
    Set.IccExtend h.choose_spec.le (fun t : Set.Icc t₀ t₁ ↦ h.choose t)
  else Function.const ℝ x

/-- Definitional unfolding of `closedLoopTrajectory`. -/
theorem closedLoopTrajectory_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (x : E) :
    closedLoopTrajectory f g α t₀ t₁ x =
      @dite _ (∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y) (Classical.propDecidable _)
        (fun h ↦ Set.IccExtend h.choose_spec.le (fun t : Set.Icc t₀ t₁ ↦ h.choose t))
        (fun _ ↦ Function.const ℝ x) := by rfl

/-- Whenever a closed-loop trajectory exists on `Set.univ`, `closedLoopTrajectory` is admissible. -/
theorem isClosedLoopTrajOn_closedLoopTrajectory_of_exists {t₀ t₁ : ℝ} {x : E}
    (hex : ∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y) :
    IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x) := by
  rw [closedLoopTrajectory_def]; simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.congr_traj_on fun t ht ↦
    (Set.IccExtend_of_mem hex.choose_spec.le (fun s : Icc t₀ t₁ ↦ hex.choose s) ht).symm

@[simp, grind =]
theorem closedLoopTrajectory_init (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (x : E) : closedLoopTrajectory f g α t₀ t₁ x t₀ = x := by
  by_cases hex : ∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y
  · exact (isClosedLoopTrajOn_closedLoopTrajectory_of_exists hex).init_eq
  · rw [closedLoopTrajectory_def]; simp only [hex, ↓reduceDIte, Function.const_apply]

/-- Specification of `closedLoopTrajectory` under continuous, state-Lipschitz `f, g, α` and
bounded `g`. -/
theorem isClosedLoopTrajOn_closedLoopTrajectory [CompleteSpace E] {t₀ t₁ L_f L_g M_g L_α : ℝ}
    (ht : t₀ ≤ t₁) (x : E) (hf_cont : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ Set.univ))
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ t₁ ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖f t y₁ - f t y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖g t y₁ - g t y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hg_bdd : ∀ t ∈ Icc t₀ t₁, ∀ y, ‖g t y‖ ≤ M_g)
    (hα_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖α t y₁ - α t y₂‖ ≤ L_α * ‖y₁ - y₂‖) :
    IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x) :=
  isClosedLoopTrajOn_closedLoopTrajectory_of_exists
    (exists_closedLoopTrajOn_univ ht x hf_cont hg_cont hα_cont hf_lip hg_lip hg_bdd hα_lip)

/-- Uniqueness agreement of any closed-loop trajectory `y` with `closedLoopTrajectory` on
$[t_0, t_1]$. -/
theorem IsClosedLoopTrajOn.eq_on_closedLoopTrajectory {t₀ t₁ L_f L_g L_α : ℝ} {x : E} {y : ℝ → E}
    (hy : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y)
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ t₁ ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hα_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖α t z₁ - α t z₂‖ ≤ L_α * ‖z₁ - z₂‖) :
    EqOn y (closedLoopTrajectory f g α t₀ t₁ x) (Icc t₀ t₁) := by
  have hy_u : IsClosedLoopTrajOn f g Set.univ α t₀ t₁ x y :=
    hy.isAdmissibleControlTrajOn.mono_domain (subset_univ Ω)
  exact hy_u.eq_on_of_lipschitzOn (isClosedLoopTrajOn_closedLoopTrajectory_of_exists ⟨y, hy_u⟩)
    hg_cont hα_cont (fun t ht z₁ _ z₂ _ ↦ hf_lip t ht z₁ z₂)
    (fun t ht z₁ _ z₂ _ ↦ hg_lip t ht z₁ z₂) (fun t ht z₁ _ z₂ _ ↦ hα_lip t ht z₁ z₂)

/-- Spatial closed-loop flow component $\phi_\tau^\alpha(t_0, x) = y^\alpha(t_0 + \tau)$. -/
noncomputable def closedLoopStateFlow (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (τ t₀ : ℝ) (x : E) : E := closedLoopTrajectory f g α t₀ (t₀ + τ) x (t₀ + τ)

/-- Function-level unfolding of `closedLoopStateFlow`. -/
theorem closedLoopStateFlow_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (α : ℝ → E → U) :
    closedLoopStateFlow f g α =
      fun τ t₀ x ↦ closedLoopTrajectory f g α t₀ (t₀ + τ) x (t₀ + τ) := by rfl

@[simp, grind =]
theorem closedLoopStateFlow_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (τ t₀ : ℝ) (x : E) :
    closedLoopStateFlow f g α τ t₀ x = closedLoopTrajectory f g α t₀ (t₀ + τ) x (t₀ + τ) := by rfl

/-- Space-time closed-loop flow $\Phi_\tau^\alpha(t_0, x) = (t_0 + \tau, y^\alpha(t_0 + \tau))$. -/
noncomputable def closedLoopFlow (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (τ t₀ : ℝ) (x : E) : ℝ × E := (t₀ + τ, closedLoopStateFlow f g α τ t₀ x)

/-- Function-level unfolding of `closedLoopFlow`. -/
theorem closedLoopFlow_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (α : ℝ → E → U) :
    closedLoopFlow f g α = fun τ t₀ x ↦ (t₀ + τ, closedLoopStateFlow f g α τ t₀ x) := by rfl

@[simp, grind =]
theorem closedLoopFlow_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (τ t₀ : ℝ) (x : E) :
    closedLoopFlow f g α τ t₀ x = (t₀ + τ, closedLoopStateFlow f g α τ t₀ x) := by rfl

/-- Zero-horizon evaluation of `closedLoopStateFlow`. -/
theorem closedLoopStateFlow_zero (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ : ℝ) (x : E) : closedLoopStateFlow f g α 0 t₀ x = x := by
  simp [closedLoopStateFlow_apply]

/-- Zero-horizon evaluation of `closedLoopFlow`. -/
theorem closedLoopFlow_zero (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (α : ℝ → E → U) (t₀ : ℝ) (x : E) : closedLoopFlow f g α 0 t₀ x = (t₀, x) := by
  simp [closedLoopFlow_apply]

/-- Semigroup composition of `closedLoopStateFlow` for $\tau_1, \tau_2 \ge 0$ under trajectory
existence and state-Lipschitz uniqueness. -/
theorem closedLoopStateFlow_add {τ₁ τ₂ t₀ L_f L_g L_α : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) {x : E}
    (hex₁ : ∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ (t₀ + τ₁) x y)
    (hex₂ : ∃ y, IsClosedLoopTrajOn f g Set.univ α (t₀ + τ₁) ((t₀ + τ₁) + τ₂)
      (closedLoopStateFlow f g α τ₁ t₀ x) y)
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ (t₀ + (τ₁ + τ₂)) ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ (t₀ + (τ₁ + τ₂)) ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hα_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖α t z₁ - α t z₂‖ ≤ L_α * ‖z₁ - z₂‖) :
    closedLoopStateFlow f g α (τ₁ + τ₂) t₀ x =
      closedLoopStateFlow f g α τ₂ (t₀ + τ₁) (closedLoopStateFlow f g α τ₁ t₀ x) := by
  have ht_eq : (t₀ + τ₁) + τ₂ = t₀ + (τ₁ + τ₂) := add_assoc t₀ τ₁ τ₂
  have hy₁ := isClosedLoopTrajOn_closedLoopTrajectory_of_exists hex₁
  have hy₂ : IsClosedLoopTrajOn f g Set.univ α (t₀ + τ₁) (t₀ + (τ₁ + τ₂))
      (closedLoopTrajectory f g α t₀ (t₀ + τ₁) x (t₀ + τ₁))
      (closedLoopTrajectory f g α (t₀ + τ₁) ((t₀ + τ₁) + τ₂)
        (closedLoopStateFlow f g α τ₁ t₀ x)) := by
    rw [← ht_eq, ← closedLoopStateFlow_apply]
    exact isClosedLoopTrajOn_closedLoopTrajectory_of_exists hex₂
  have heq := (hy₁.splice hy₂).eq_on_closedLoopTrajectory hg_cont hα_cont hf_lip hg_lip hα_lip
    ⟨by linarith, le_rfl⟩
  rw [closedLoopStateFlow_apply, ← heq]
  rcases hτ₂.eq_or_lt with rfl | hτ₂_pos
  · simp only [add_zero, le_rfl, ↓reduceIte, closedLoopStateFlow_apply, closedLoopTrajectory_init]
  · have hnle : ¬ t₀ + (τ₁ + τ₂) ≤ t₀ + τ₁ := by linarith
    simp only [hnle, ↓reduceIte, closedLoopStateFlow_apply, ht_eq]

/-- Space-time flow composition $\Phi_{\tau_1 + \tau_2}^\alpha(t_0, x) =
\Phi_{\tau_2}^\alpha(\Phi_{\tau_1}^\alpha(t_0, x))$ for $\tau_1, \tau_2 \ge 0$. -/
theorem closedLoopFlow_add {τ₁ τ₂ t₀ L_f L_g L_α : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) {x : E}
    (hex₁ : ∃ y, IsClosedLoopTrajOn f g Set.univ α t₀ (t₀ + τ₁) x y)
    (hex₂ : ∃ y, IsClosedLoopTrajOn f g Set.univ α (t₀ + τ₁) ((t₀ + τ₁) + τ₂)
      (closedLoopStateFlow f g α τ₁ t₀ x) y)
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₀ (t₀ + (τ₁ + τ₂)) ×ˢ Set.univ))
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc t₀ (t₀ + (τ₁ + τ₂)) ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hα_lip : ∀ t ∈ Icc t₀ (t₀ + (τ₁ + τ₂)), ∀ z₁ z₂, ‖α t z₁ - α t z₂‖ ≤ L_α * ‖z₁ - z₂‖) :
    closedLoopFlow f g α (τ₁ + τ₂) t₀ x =
      Function.uncurry (closedLoopFlow f g α τ₂) (closedLoopFlow f g α τ₁ t₀ x) := by
  ext
  · simp only [closedLoopFlow_apply, Function.uncurry_apply_pair]; exact (add_assoc t₀ τ₁ τ₂).symm
  · simp only [closedLoopFlow_apply, Function.uncurry_apply_pair]
    exact closedLoopStateFlow_add hτ₁ hτ₂ hex₁ hex₂ hg_cont hα_cont hf_lip hg_lip hα_lip
end ClosedLoopDefs

section PolicyCost
variable {E U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Bolza stage cost evaluated along $y$ under feedback policy $\alpha$. -/
noncomputable def policyStageCost (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ)
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (y : ℝ → E) : ℝ := bolzaStageCost c R ψ t₀ t₁ (fun t ↦ α t (y t)) y

/-- Function-level unfolding of `policyStageCost`. -/
theorem policyStageCost_def (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ) (α : ℝ → E → U) :
    policyStageCost c R ψ α = fun t₀ t₁ y ↦ bolzaStageCost c R ψ t₀ t₁ (fun t ↦ α t (y t)) y := by
  rfl

@[simp, grind =]
theorem policyStageCost_apply (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (ψ : E → ℝ)
    (α : ℝ → E → U) (t₀ t₁ : ℝ) (y : ℝ → E) :
    policyStageCost c R ψ α t₀ t₁ y = bolzaStageCost c R ψ t₀ t₁ (fun t ↦ α t (y t)) y := by rfl

section NormedStatePolicyCost
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-loop policy evaluation functional $\mathcal{J}^\alpha(t_0, x)$ on $[t_0, T]$. -/
noncomputable def policyCostFunctional (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (α : ℝ → E → U)
    (T t₀ : ℝ) (x : E) : ℝ := policyStageCost c R c_T α t₀ T (closedLoopTrajectory f g α t₀ T x)

/-- Function-level unfolding of `policyCostFunctional`. -/
theorem policyCostFunctional_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (α : ℝ → E → U) (T : ℝ) :
    policyCostFunctional f g c R c_T α T =
      fun t₀ x ↦ policyStageCost c R c_T α t₀ T (closedLoopTrajectory f g α t₀ T x) := by rfl

@[simp, grind =]
theorem policyCostFunctional_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (α : ℝ → E → U) (T t₀ : ℝ) (x : E) :
    policyCostFunctional f g c R c_T α T t₀ x =
      policyStageCost c R c_T α t₀ T (closedLoopTrajectory f g α t₀ T x) := by rfl

/-- The optimal value function bounds `policyStageCost` below along any closed-loop trajectory. -/
theorem optimalValueFun_le_policyStageCost {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {α : ℝ → E → U}
    {T t₀ : ℝ} {x : E} {y : ℝ → E} (hbdd : BddBelow (admissibleCostSet f g Ω c R c_T t₀ T x))
    (hy : IsClosedLoopTrajOn f g Ω α t₀ T x y) :
    optimalValueFun f g Ω c R c_T T t₀ x ≤ policyStageCost c R c_T α t₀ T y := by
  rw [optimalValueFun_def, policyStageCost_apply]
  exact localBellmanValue_le_of_admissible hbdd hy.isAdmissibleControlTrajOn

/-- $v^*(t_0, x) \le \mathcal{J}^\alpha(t_0, x)$ whenever `closedLoopTrajectory` stays in
$\Omega$. -/
theorem optimalValueFun_le_policyCostFunctional {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {α : ℝ → E → U}
    {T t₀ : ℝ} {x : E} (hbdd : BddBelow (admissibleCostSet f g Ω c R c_T t₀ T x))
    (hcl : IsClosedLoopTrajOn f g Ω α t₀ T x (closedLoopTrajectory f g α t₀ T x)) :
    optimalValueFun f g Ω c R c_T T t₀ x ≤ policyCostFunctional f g c R c_T α T t₀ x :=
  optimalValueFun_le_policyStageCost hbdd hcl
end NormedStatePolicyCost
end PolicyCost
end ClosedLoopSystem

end Papers.arxiv_2104_06108
