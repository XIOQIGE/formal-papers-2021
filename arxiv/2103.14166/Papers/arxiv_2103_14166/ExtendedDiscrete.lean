module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14166.ExtendedMechanics
public import TauCeti.Geometry.Lie.Exponential.Basic
import PaperLib.Geometry.MetricLieGroup.LeftTrivialization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Extended Lie Group Variational Integrator

Formalization of Section II.B of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, Section II.B): extended discrete paths and
kinematics, discrete Euler–Lagrange equations (Proposition 1), discrete energies and autonomous
energy conservation, and extended discrete Legendre transforms.

## Main declarations

* `Papers.«arxiv-2103.14166».IsDiscreteKinematics`, `discreteActionSum`: extended discrete
  kinematics (`\label{eqn:gkp}`) and extended discrete action sum (`\label{eqn:Gd}`).
* `Papers.«arxiv-2103.14166».leftTrivializedVelocity_inv_mul_exp`,
  `hasDerivAt_discreteLagrangian_exp`: variation of `f_k = g_k⁻¹ g_{k+1}` (`\label{eqn:del_fk}`)
  and one-step discrete Lagrangian variation derivative.
* `Papers.«arxiv-2103.14166».SatisfiesDiscreteEL`, `hasDerivAt_discreteActionSum`,
  `isStationary_discreteActionSum_iff_satisfiesDiscreteEL`: discrete Euler–Lagrange equations
  (`\label{eqn:DEL}`, `\label{eqn:DELt}`) and Proposition 1.
* `Papers.«arxiv-2103.14166».discreteEnergyPlus`, `discreteEnergyMinus`,
  `discreteEnergyPlus_eq_discreteEnergyMinus_iff`,
  `discreteEnergy_conserved_of_timeInvariant`: discrete energies (`\label{eqn:Ep}`,
  `\label{eqn:Em}`), energy-evolution equation (`\label{eqn:DELE}`), and autonomous energy
  conservation.
* `Papers.«arxiv-2103.14166».discreteMomentumMinus`, `discreteMomentumPlus`,
  `extLegendreTransformMinus`, `extLegendreTransformPlus`,
  `satisfiesDiscreteEL_iff_momentum_energy_match`: extended discrete Legendre transforms
  (`\label{eqn:muk}`, `\label{eqn:mukp}`) and matching characterization of `SatisfiesDiscreteEL`.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* `\label{eqn:gkp}`, `\label{eqn:Gd}` (lines 176–186): `IsDiscreteKinematics`,
  `discreteActionSum`.
* `\label{eqn:del_fk}` (lines 198–202): `leftTrivializedVelocity_inv_mul_exp`.
* Proposition 1, `\label{eqn:DEL}`, `\label{eqn:DELt}` (lines 188–213, 221–222):
  `SatisfiesDiscreteEL`, `hasDerivAt_discreteActionSum`,
  `isStationary_discreteActionSum_iff_satisfiesDiscreteEL`.
* `\label{eqn:Ep}`, `\label{eqn:Em}`, `\label{eqn:DELE}` (lines 228–238): `discreteEnergyPlus`,
  `discreteEnergyMinus`, `discreteEnergyPlus_eq_discreteEnergyMinus_iff`,
  `discreteEnergy_conserved_of_timeInvariant`.
* `\label{eqn:muk}`, `\label{eqn:mukp}` (lines 245–262): `discreteMomentumMinus`,
  `discreteMomentumPlus`, `extLegendreTransformMinus`, `extLegendreTransformPlus`,
  `satisfiesDiscreteEL_iff_momentum_energy_match`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Filter Function Manifold Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Extended Discrete Path, Kinematics, and Action Sum -/

section DiscreteKinematics

variable {G : Type*} [Group G]

/-- Discrete kinematics equation $g_{k+1} = g_k f_k$ (`\label{eqn:gkp}`). -/
def IsDiscreteKinematics {N : ℕ} (g : Fin (N + 1) → G) (f : Fin N → G) : Prop :=
  ∀ k : Fin N, g k.succ = g k.castSucc * f k

theorem isDiscreteKinematics_def {N : ℕ} (g : Fin (N + 1) → G) (f : Fin N → G) :
    IsDiscreteKinematics g f = (∀ k : Fin N, g k.succ = g k.castSucc * f k) := by rfl

@[simp]
theorem isDiscreteKinematics_iff {N : ℕ} (g : Fin (N + 1) → G) (f : Fin N → G) :
    IsDiscreteKinematics g f ↔ ∀ k : Fin N, g k.succ = g k.castSucc * f k := by rfl

theorem IsDiscreteKinematics.eq_inv_mul {N : ℕ} {g : Fin (N + 1) → G} {f : Fin N → G}
    (h : IsDiscreteKinematics g f) (k : Fin N) :
    f k = (g k.castSucc)⁻¹ * g k.succ := by
  rw [h k, inv_mul_cancel_left]

theorem isDiscreteKinematics_iff_eq_inv_mul {N : ℕ} (g : Fin (N + 1) → G) (f : Fin N → G) :
    IsDiscreteKinematics g f ↔ ∀ k : Fin N, f k = (g k.castSucc)⁻¹ * g k.succ :=
  ⟨fun h k ↦ h.eq_inv_mul k, fun h k ↦ by rw [h k, mul_inv_cancel_left]⟩

/-- Extended discrete action sum $\mathfrak{G}_d(\{(t_k, g_k)\}_{k=0}^N) = \sum_{k=0}^{N-1}
L_d(t_k, t_{k+1}, g_k, g_k^{-1} g_{k+1})$ (`\label{eqn:Gd}`). -/
def discreteActionSum (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) : ℝ :=
  ∑ k : Fin N, L_d (t k.castSucc) (t k.succ) (g k.castSucc) ((g k.castSucc)⁻¹ * g k.succ)

theorem discreteActionSum_def (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) :
    discreteActionSum L_d t g = ∑ k : Fin N,
      L_d (t k.castSucc) (t k.succ) (g k.castSucc) ((g k.castSucc)⁻¹ * g k.succ) := by rfl

theorem discreteActionSum_eq_sum_of_kinematics (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    {t : Fin (N + 1) → ℝ} {g : Fin (N + 1) → G} {f : Fin N → G}
    (h : IsDiscreteKinematics g f) :
    discreteActionSum L_d t g =
      ∑ k : Fin N, L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) := by
  rw [discreteActionSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← h.eq_inv_mul k]

end DiscreteKinematics

/-! ### 2. Lie-Group Variation Formulas -/

section DiscreteVariations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [BoundarylessManifold I G]

local instance instLieGroupOneDisc : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

private theorem hasMFDerivAt_mul_mulInvariantExp_smul_zero (g : G) (η : GroupLieAlgebra I G) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ g * mulInvariantExp (I := I) (s • η)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η g)) := by
  have hmul : HasMFDerivAt I I (g * ·) (mulInvariantExp (I := I) ((0 : ℝ) • η))
      (mfderiv I I (g * ·) 1) := by
    rw [zero_smul, mulInvariantExp_zero]
    exact (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hcomp := hmul.comp 0 (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) η)
  refine hcomp.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  change mfderiv I I (g * ·) 1 (((1 : ℝ →L[ℝ] ℝ).smulRight η) 1) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η g)) 1
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul, one_smul, GroupLieAlgebra.mulInvariantVectorField_apply]

/-- **Variation of relative configuration** $f_k = g_k^{-1} g_{k+1}$ (`\label{eqn:del_fk}`): along
$g_i(s) = g_i \exp(s \eta_i)$, the left-trivialized velocity at $s = 0$ is
$-\mathrm{Ad}_{f_0^{-1}} \eta_0 + \eta_1$ where $f_0 = g_0^{-1} g_1$. -/
theorem leftTrivializedVelocity_inv_mul_exp (g₀ g₁ : G) (η₀ η₁ : GroupLieAlgebra I G) :
    leftTrivializedVelocity I
        (fun s : ℝ ↦
          (g₀ * mulInvariantExp (I := I) (s • η₀))⁻¹ *
            (g₁ * mulInvariantExp (I := I) (s • η₁))) 0 =
      -adjointContinuousLinearMap (I := I) (g₀⁻¹ * g₁)⁻¹ η₀ + η₁ := by
  let γ₀ : ℝ → G := fun s ↦ g₀ * mulInvariantExp (I := I) (s • η₀)
  let γ₁ : ℝ → G := fun s ↦ g₁ * mulInvariantExp (I := I) (s • η₁)
  have hγ₀ := hasMFDerivAt_mul_mulInvariantExp_smul_zero (I := I) g₀ η₀
  have hγ₁ := hasMFDerivAt_mul_mulInvariantExp_smul_zero (I := I) g₁ η₁
  have h0 : γ₀ 0 = g₀ := by simp [γ₀]
  have h1 : γ₁ 0 = g₁ := by simp [γ₁]
  have hlv0 : leftTrivializedVelocity I γ₀ 0 = η₀ := by
    rw [leftTrivializedVelocity_def, curveVelocity_apply, hγ₀.mfderiv]
    change mfderiv I I ((γ₀ 0)⁻¹ * ·) (γ₀ 0)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η₀ g₀)) 1) = η₀
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, h0,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have hlv1 : leftTrivializedVelocity I γ₁ 0 = η₁ := by
    rw [leftTrivializedVelocity_def, curveVelocity_apply, hγ₁.mfderiv]
    change mfderiv I I ((γ₁ 0)⁻¹ * ·) (γ₁ 0)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η₁ g₁)) 1) = η₁
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, h1,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have hrel := curveVelocity_inv_mul (I := I) hγ₀.mdifferentiableAt hγ₁.mdifferentiableAt
  have h01 : (γ₀ 0)⁻¹ * γ₁ 0 = g₀⁻¹ * g₁ := by rw [h0, h1]
  rw [leftTrivializedVelocity_def]
  change mfderiv I I (((γ₀ 0)⁻¹ * γ₁ 0)⁻¹ * ·) ((γ₀ 0)⁻¹ * γ₁ 0)
    (curveVelocity I (fun r ↦ (γ₀ r)⁻¹ * γ₁ r) 0) = _
  rw [hrel, hlv0, hlv1, h01, map_add, map_neg]
  have hR : mulRightInvariantVectorField η₀ (g₀⁻¹ * g₁) =
      mulInvariantVectorField
        (adjointContinuousLinearMap (I := I) (g₀⁻¹ * g₁)⁻¹ η₀) (g₀⁻¹ * g₁) := by
    have h := mfderiv_mul_right_mulInvariantVectorField (I := I) (g₀⁻¹ * g₁) 1 η₀
    rw [mulInvariantVectorField_one, one_mul] at h
    rw [mulRightInvariantVectorField_apply]; exact h
  rw [hR, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  rfl

private theorem hasMFDerivAt_inv_mul_exp (g₀ g₁ : G) (η₀ η₁ : GroupLieAlgebra I G) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ ↦
        (g₀ * mulInvariantExp (I := I) (s • η₀))⁻¹ *
          (g₁ * mulInvariantExp (I := I) (s • η₁))) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField
          (-adjointContinuousLinearMap (I := I) (g₀⁻¹ * g₁)⁻¹ η₀ + η₁) (g₀⁻¹ * g₁))) := by
  let γ₀ : ℝ → G := fun s ↦ g₀ * mulInvariantExp (I := I) (s • η₀)
  let γ₁ : ℝ → G := fun s ↦ g₁ * mulInvariantExp (I := I) (s • η₁)
  have hγ₀ := hasMFDerivAt_mul_mulInvariantExp_smul_zero (I := I) g₀ η₀
  have hγ₁ := hasMFDerivAt_mul_mulInvariantExp_smul_zero (I := I) g₁ η₁
  have hinv_diff : MDifferentiableAt I I (fun x : G ↦ x⁻¹) (γ₀ 0) :=
    (contMDiff_inv I 1).mdifferentiableAt one_ne_zero
  have hmul_diff : MDifferentiableAt (I.prod I) I
      (fun p : G × G ↦ p.1 * p.2) ((γ₀ 0)⁻¹, γ₁ 0) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ (γ₀ s)⁻¹ * γ₁ s) 0 :=
    hmul_diff.comp 0 ((hinv_diff.comp 0 hγ₀.mdifferentiableAt).prodMk hγ₁.mdifferentiableAt)
  have hvel := hasMFDerivAt_curveVelocity hmd
  have hpt : (γ₀ 0)⁻¹ * γ₁ 0 = g₀⁻¹ * g₁ := by simp [γ₀, γ₁]
  have hlv := leftTrivializedVelocity_inv_mul_exp (I := I) g₀ g₁ η₀ η₁
  change leftTrivializedVelocity I (fun s ↦ (γ₀ s)⁻¹ * γ₁ s) 0 = _ at hlv
  rw [← mulInvariantVectorField_leftTrivializedVelocity (I := I) (fun s ↦ (γ₀ s)⁻¹ * γ₁ s) 0, hpt,
    hlv] at hvel
  exact hpt ▸ hvel

/-- **One-step discrete Lagrangian variation formula**: directional derivative at $s = 0$ of
$s \mapsto L_d(t_0 + s\,\delta t_0, t_1 + s\,\delta t_1, g_0 \exp(s\eta_0),
(g_0 \exp(s\eta_0))^{-1} g_1 \exp(s\eta_1))$. -/
theorem hasDerivAt_discreteLagrangian_exp
    (L_d : ℝ → ℝ → G → G → ℝ) {t₀ t₁ δt₀ δt₁ : ℝ} {g₀ g₁ : G}
    (η₀ η₁ : GroupLieAlgebra I G)
    (hL_diff : MDifferentiableAt
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2) ((t₀, t₁), (g₀, g₀⁻¹ * g₁))) :
    HasDerivAt
      (fun s : ℝ ↦
        L_d (t₀ + s * δt₀) (t₁ + s * δt₁) (g₀ * mulInvariantExp (I := I) (s • η₀))
          ((g₀ * mulInvariantExp (I := I) (s • η₀))⁻¹ *
            (g₁ * mulInvariantExp (I := I) (s • η₁))))
      (leftTrivializedDiff I (fun x ↦ L_d t₀ t₁ x (g₀⁻¹ * g₁)) g₀ η₀ +
        leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g₀ y) (g₀⁻¹ * g₁)
          (-adjointContinuousLinearMap (I := I) (g₀⁻¹ * g₁)⁻¹ η₀ + η₁) +
        deriv (fun τ ↦ L_d τ t₁ g₀ (g₀⁻¹ * g₁)) t₀ * δt₀ +
        deriv (fun τ ↦ L_d t₀ τ g₀ (g₀⁻¹ * g₁)) t₁ * δt₁) 0 := by
  let f₀ := g₀⁻¹ * g₁
  let γ₀ : ℝ → G := fun s ↦ g₀ * mulInvariantExp (I := I) (s • η₀)
  let γ₁ : ℝ → G := fun s ↦ g₁ * mulInvariantExp (I := I) (s • η₁)
  let φ : ℝ → G := fun s ↦ (γ₀ s)⁻¹ * γ₁ s
  have hγ₀ := hasMFDerivAt_mul_mulInvariantExp_smul_zero (I := I) g₀ η₀
  have hφ := hasMFDerivAt_inv_mul_exp (I := I) g₀ g₁ η₀ η₁
  have hmt₀ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ t₀ + s * δt₀) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight δt₀) :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const δt₀).const_add t₀ |>.congr_deriv
      (by simp)).hasFDerivAt.hasMFDerivAt
  have hmt₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ t₁ + s * δt₁) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight δt₁) :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const δt₁).const_add t₁ |>.congr_deriv
      (by simp)).hasFDerivAt.hasMFDerivAt
  let dL : TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) ((t₀, t₁), (g₀, f₀)) →L[ℝ]
      ℝ :=
    mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2) ((t₀, t₁), (g₀, f₀))
  have hL_pt : HasMFDerivAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2)
      ((t₀ + (0 : ℝ) * δt₀, t₁ + (0 : ℝ) * δt₁), (γ₀ 0, φ 0)) dL := by
    have hpt : ((t₀ + (0 : ℝ) * δt₀, t₁ + (0 : ℝ) * δt₁), (γ₀ 0, φ 0)) =
        ((t₀, t₁), (g₀, f₀)) := by
      simp [γ₀, γ₁, φ, f₀]
    rw [hpt]; exact hL_diff.hasMFDerivAt
  have hcomp := hL_pt.comp 0 ((hmt₀.prodMk hmt₁).prodMk (hγ₀.prodMk hφ))
  have hF : HasFDerivAt (fun s : ℝ ↦ L_d (t₀ + s * δt₀) (t₁ + s * δt₁) (γ₀ s) (φ s))
      (dL.comp ((((1 : ℝ →L[ℝ] ℝ).smulRight δt₀).prod ((1 : ℝ →L[ℝ] ℝ).smulRight δt₁)).prod
        (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η₀ g₀)).prod
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (mulInvariantVectorField
              (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀))))) 0 :=
    hcomp.hasFDerivAt
  let vt : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (t₀, t₁) := (δt₀, δt₁)
  let vg : TangentSpace (I.prod I) (g₀, f₀) :=
    ((mulInvariantVectorField η₀ g₀ : E),
      (mulInvariantVectorField (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀ : E))
  let v : TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) ((t₀, t₁), (g₀, f₀)) := (vt, vg)
  refine hF.hasDerivAt.congr_deriv ?_
  have hclm : (dL.comp ((((1 : ℝ →L[ℝ] ℝ).smulRight δt₀).prod
      ((1 : ℝ →L[ℝ] ℝ).smulRight δt₁)).prod
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η₀ g₀)).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀))))) 1 =
      dL v := by
    change dL (((((1 : ℝ →L[ℝ] ℝ).smulRight δt₀) 1, ((1 : ℝ →L[ℝ] ℝ).smulRight δt₁) 1),
      (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField η₀ g₀)) 1 : E),
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField
            (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀)) 1 : E))) = dL v
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]; rfl
  rw [hclm]
  have hL_t : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g₀ f₀) (t₀, t₁) :=
    hL_diff.comp (t₀, t₁) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hL_g : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀) :=
    hL_diff.comp (g₀, f₀) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have ht0_deriv :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ ↦ L_d τ t₁ g₀ f₀) t₀ (δt₀ : ℝ) =
        deriv (fun τ ↦ L_d τ t₁ g₀ f₀) t₀ * δt₀ := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun τ ↦ L_d τ t₁ g₀ f₀) t₀ δt₀ = _
    rw [fderiv_eq_deriv_mul]
  have ht1_deriv :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ ↦ L_d t₀ τ g₀ f₀) t₁ (δt₁ : ℝ) =
        deriv (fun τ ↦ L_d t₀ τ g₀ f₀) t₁ * δt₁ := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun τ ↦ L_d t₀ τ g₀ f₀) t₁ δt₁ = _
    rw [fderiv_eq_deriv_mul]
  have hsplit : dL v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g₀ f₀) (t₀, t₁) vt +
        mfderiv (I.prod I) 𝓘(ℝ, ℝ) (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀) vg :=
    mfderiv_prod_eq_add_apply hL_diff (v := v)
  have hg1 : mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ L_d t₀ t₁ x f₀) g₀ (mulInvariantVectorField η₀ g₀) =
      leftTrivializedDiff I (fun x ↦ L_d t₀ t₁ x f₀) g₀ η₀ :=
    (leftTrivializedDiff_apply _ g₀ η₀).symm
  have hg2 : mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ L_d t₀ t₁ g₀ y) f₀
      (mulInvariantVectorField (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀) =
      leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g₀ y) f₀
        (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) :=
    (leftTrivializedDiff_apply _ f₀ _).symm
  rw [hsplit, mfderiv_prod_eq_add_apply hL_t (v := vt), mfderiv_prod_eq_add_apply hL_g (v := vg)]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ ↦ L_d τ t₁ g₀ f₀) t₀ (δt₀ : ℝ) : ℝ) +
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ ↦ L_d t₀ τ g₀ f₀) t₁ (δt₁ : ℝ) : ℝ) +
      ((mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ L_d t₀ t₁ x f₀) g₀ (mulInvariantVectorField η₀ g₀) : ℝ) +
        (mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ L_d t₀ t₁ g₀ y) f₀
          (mulInvariantVectorField (-adjointContinuousLinearMap (I := I) f₀⁻¹ η₀ + η₁) f₀) :
          ℝ)) = _
  rw [ht0_deriv, ht1_deriv, hg1, hg2]; dsimp only [f₀]; ac_rfl

/-- Dual-adjoint form of `hasDerivAt_discreteLagrangian_exp`, grouping the $\eta_0$ and $\eta_1$
pairings using `dualAd I (g₀⁻¹ * g₁)⁻¹`. -/
theorem hasDerivAt_discreteLagrangian_exp_dualAd
    (L_d : ℝ → ℝ → G → G → ℝ) {t₀ t₁ δt₀ δt₁ : ℝ} {g₀ g₁ : G}
    (η₀ η₁ : GroupLieAlgebra I G)
    (hL_diff : MDifferentiableAt
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2) ((t₀, t₁), (g₀, g₀⁻¹ * g₁))) :
    HasDerivAt
      (fun s : ℝ ↦
        L_d (t₀ + s * δt₀) (t₁ + s * δt₁) (g₀ * mulInvariantExp (I := I) (s • η₀))
          ((g₀ * mulInvariantExp (I := I) (s • η₀))⁻¹ *
            (g₁ * mulInvariantExp (I := I) (s • η₁))))
      ((leftTrivializedDiff I (fun x ↦ L_d t₀ t₁ x (g₀⁻¹ * g₁)) g₀ -
          dualAd I (g₀⁻¹ * g₁)⁻¹
            (leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g₀ y) (g₀⁻¹ * g₁))) η₀ +
        leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g₀ y) (g₀⁻¹ * g₁) η₁ +
        deriv (fun τ ↦ L_d τ t₁ g₀ (g₀⁻¹ * g₁)) t₀ * δt₀ +
        deriv (fun τ ↦ L_d t₀ τ g₀ (g₀⁻¹ * g₁)) t₁ * δt₁) 0 := by
  refine (hasDerivAt_discreteLagrangian_exp L_d η₀ η₁ hL_diff).congr_deriv ?_
  simp only [map_add, map_neg, sub_apply, dualAd_apply]
  ring

end DiscreteVariations

/-! ### 3. Discrete Euler–Lagrange Equations and Proposition 1 -/

section DiscreteELDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I) in
/-- **Discrete Euler–Lagrange equations** (`\label{eqn:DEL}` and `\label{eqn:DELt}`) at all
interior indices $1 \le k \le N - 1$ (indexed by `k : Fin N` with `k.1 + 1 < N`, representing step
`k - 1`, and `k' := ⟨k.1 + 1, hk⟩`, representing step `k`). -/
def SatisfiesDiscreteEL (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G) : Prop :=
  ∀ (k : Fin N) (hk : k.1 + 1 < N),
    let k' : Fin N := ⟨k.1 + 1, hk⟩
    leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) -
        dualAd I (f k')⁻¹
          (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y) (f k')) +
        leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y) (f k) = 0 ∧
      deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
        deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ) = 0

theorem satisfiesDiscreteEL_def (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G) :
    SatisfiesDiscreteEL I L_d t g f =
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) -
            dualAd I (f k')⁻¹
              (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y) (f k')) +
            leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y)
              (f k) = 0 ∧
          deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
            deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ) = 0) := by
  rfl

@[simp]
theorem satisfiesDiscreteEL_iff (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G) :
    SatisfiesDiscreteEL I L_d t g f ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) -
            dualAd I (f k')⁻¹
              (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y) (f k')) +
            leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y)
              (f k) = 0 ∧
          deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
            deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ) = 0 := by
  rfl

end DiscreteELDefs

section DiscreteVariationalPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [BoundarylessManifold I G]

private theorem sum_shift_add_eq {N : ℕ} (u v : Fin N → ℝ)
    (hu0 : ∀ h0 : 0 < N, u ⟨0, h0⟩ = 0)
    (hvN : ∀ h0 : 0 < N, v ⟨N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = 0) :
    ∑ k : Fin N, (u k + v k) =
      ∑ k : Fin N, if hk : k.1 + 1 < N then u ⟨k.1 + 1, hk⟩ + v k else 0 := by
  cases N with
  | zero => simp
  | succ M =>
    have h0 : 0 < M + 1 := Nat.succ_pos M
    have hu : ∑ k : Fin (M + 1), u k = ∑ k : Fin M, u k.succ := by
      rw [Fin.sum_univ_succ]
      have hz : (0 : Fin (M + 1)) = ⟨0, h0⟩ := rfl
      rw [hz, hu0 h0, zero_add]
    have hv : ∑ k : Fin (M + 1), v k = ∑ k : Fin M, v k.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hl : Fin.last M = ⟨(M + 1) - 1, Nat.sub_lt h0 Nat.one_pos⟩ := rfl
      rw [hl, hvN h0, add_zero]
    rw [Finset.sum_add_distrib, hu, hv, Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last M).1 + 1 < M + 1) := by simp
    rw [dite_eq_right hlast, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 + 1 < M + 1 := Nat.succ_lt_succ k.isLt
    rw [dite_eq_left hk]
    rfl

/-- **First variation of the extended discrete action sum** (`CDC21.1.tex` lines 204–213, 221): for
fixed-endpoint variations $\eta_0 = \eta_N = 0$ and $\delta t_0 = \delta t_N = 0$, the derivative
at $s = 0$ of $\mathfrak{G}_d(t(s), g(s))$ reindexes to a sum over interior nodes
$1 \le k \le N - 1$ pairing the discrete Euler–Lagrange residuals with $(\eta_k, \delta t_k)$. -/
theorem hasDerivAt_discreteActionSum
    (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hkin : IsDiscreteKinematics g f)
    (hL_diff : ∀ k : Fin N, MDifferentiableAt
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2)
      ((t k.castSucc, t k.succ), (g k.castSucc, f k)))
    (η : Fin (N + 1) → GroupLieAlgebra I G) (δt : Fin (N + 1) → ℝ)
    (hη0 : η 0 = 0) (hηN : η (Fin.last N) = 0)
    (hδt0 : δt 0 = 0) (hδtN : δt (Fin.last N) = 0) :
    HasDerivAt
      (fun s : ℝ ↦
        discreteActionSum L_d (fun i ↦ t i + s * δt i)
          (fun i ↦ g i * mulInvariantExp (I := I) (s • η i)))
      (∑ k : Fin N,
        if hk : k.1 + 1 < N then
          let k' : Fin N := ⟨k.1 + 1, hk⟩
          (leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) -
              dualAd I (f k')⁻¹
                (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y) (f k')) +
              leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y)
                (f k)) (η k.succ) +
            (deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
              deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ)) * δt k.succ
        else 0) 0 := by
  let A : Fin N → StrongDual ℝ (GroupLieAlgebra I G) := fun k ↦
    leftTrivializedDiff I (fun x ↦ L_d (t k.castSucc) (t k.succ) x (f k)) (g k.castSucc) -
      dualAd I (f k)⁻¹
        (leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y) (f k))
  let B : Fin N → StrongDual ℝ (GroupLieAlgebra I G) := fun k ↦
    leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y) (f k)
  let C : Fin N → ℝ := fun k ↦
    deriv (fun τ ↦ L_d τ (t k.succ) (g k.castSucc) (f k)) (t k.castSucc)
  let D : Fin N → ℝ := fun k ↦
    deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun s : ℝ ↦
        L_d (t k.castSucc + s * δt k.castSucc) (t k.succ + s * δt k.succ)
          (g k.castSucc * mulInvariantExp (I := I) (s • η k.castSucc))
          ((g k.castSucc * mulInvariantExp (I := I) (s • η k.castSucc))⁻¹ *
            (g k.succ * mulInvariantExp (I := I) (s • η k.succ))))
      ((A k (η k.castSucc) + B k (η k.succ)) +
        (C k * δt k.castSucc + D k * δt k.succ)) 0 := fun k _ ↦ by
    have hf : (g k.castSucc)⁻¹ * g k.succ = f k := (hkin.eq_inv_mul k).symm
    have hd := hasDerivAt_discreteLagrangian_exp_dualAd L_d (δt₀ := δt k.castSucc)
      (δt₁ := δt k.succ) (η k.castSucc) (η k.succ) (by rw [hf]; exact hL_diff k)
    refine hd.congr_deriv ?_
    simp only [A, B, C, D, hf]
    ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ k : Fin N, fun s : ℝ ↦
      L_d (t k.castSucc + s * δt k.castSucc) (t k.succ + s * δt k.succ)
        (g k.castSucc * mulInvariantExp (I := I) (s • η k.castSucc))
        ((g k.castSucc * mulInvariantExp (I := I) (s • η k.castSucc))⁻¹ *
          (g k.succ * mulInvariantExp (I := I) (s • η k.succ)))) =
      fun s : ℝ ↦ discreteActionSum L_d (fun i ↦ t i + s * δt i)
        (fun i ↦ g i * mulInvariantExp (I := I) (s • η i)) := by
    funext s; rw [Finset.sum_apply, discreteActionSum_def]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hη_sum : ∑ k : Fin N, (A k (η k.castSucc) + B k (η k.succ)) =
      ∑ k : Fin N, if hk : k.1 + 1 < N then
        (A ⟨k.1 + 1, hk⟩ + B k) (η k.succ) else 0 := by
    have hre := sum_shift_add_eq (fun k : Fin N ↦ A k (η k.castSucc))
      (fun k : Fin N ↦ B k (η k.succ))
      (fun h0 ↦ by have hc : (⟨0, h0⟩ : Fin N).castSucc = 0 := rfl; rw [hc, hη0, map_zero])
      (fun h0 ↦ by
        have hs : (⟨N - 1, Nat.sub_lt h0 Nat.one_pos⟩ : Fin N).succ = Fin.last N := by
          ext; exact Nat.sub_add_cancel h0
        rw [hs, hηN, map_zero])
    refine hre.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    split_ifs with hk
    · have hcs : (⟨k.1 + 1, hk⟩ : Fin N).castSucc = k.succ := rfl
      rw [hcs, add_apply]
    · rfl
  have hδt_sum : ∑ k : Fin N, (C k * δt k.castSucc + D k * δt k.succ) =
      ∑ k : Fin N, if hk : k.1 + 1 < N then
        (D k + C ⟨k.1 + 1, hk⟩) * δt k.succ else 0 := by
    have hre := sum_shift_add_eq (fun k : Fin N ↦ C k * δt k.castSucc)
      (fun k : Fin N ↦ D k * δt k.succ)
      (fun h0 ↦ by have hc : (⟨0, h0⟩ : Fin N).castSucc = 0 := rfl; rw [hc, hδt0, mul_zero])
      (fun h0 ↦ by
        have hs : (⟨N - 1, Nat.sub_lt h0 Nat.one_pos⟩ : Fin N).succ = Fin.last N := by
          ext; exact Nat.sub_add_cancel h0
        rw [hs, hδtN, mul_zero])
    refine hre.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    split_ifs with hk
    · have hcs : (⟨k.1 + 1, hk⟩ : Fin N).castSucc = k.succ := rfl
      rw [hcs]; ring
    · rfl
  rw [Finset.sum_add_distrib, hη_sum, hδt_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · dsimp only [A, B, C, D]
    have hcs : (⟨k.1 + 1, hk⟩ : Fin N).castSucc = k.succ := rfl
    rw [hcs]
  · simp

/-- **Proposition 1** (`CDC21.1.tex` lines 188–213, 221–222): along a discrete path satisfying the
discrete kinematics equation $g_{k+1} = g_k f_k$, the discrete action sum is stationary with respect
to all fixed-endpoint variations $(\eta, \delta t)$ iff $(t, g, f)$ satisfies the discrete
Euler–Lagrange equations (`\label{eqn:DEL}`, `\label{eqn:DELt}`). -/
theorem isStationary_discreteActionSum_iff_satisfiesDiscreteEL
    (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hkin : IsDiscreteKinematics g f)
    (hL_diff : ∀ k : Fin N, MDifferentiableAt
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (I.prod I)) 𝓘(ℝ, ℝ)
      (fun p : (ℝ × ℝ) × (G × G) ↦ L_d p.1.1 p.1.2 p.2.1 p.2.2)
      ((t k.castSucc, t k.succ), (g k.castSucc, f k))) :
    (∀ (η : Fin (N + 1) → GroupLieAlgebra I G) (δt : Fin (N + 1) → ℝ),
      η 0 = 0 → η (Fin.last N) = 0 → δt 0 = 0 → δt (Fin.last N) = 0 →
        deriv (fun s : ℝ ↦
          discreteActionSum L_d (fun i ↦ t i + s * δt i)
            (fun i ↦ g i * mulInvariantExp (I := I) (s • η i))) 0 = 0) ↔
      SatisfiesDiscreteEL I L_d t g f := by
  classical
  constructor
  · intro hstat k hk
    have hne0 : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hneN : k.succ ≠ Fin.last N := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_succ, Fin.val_last] at hval
      omega
    constructor
    · ext v
      rw [zero_apply]
      let η : Fin (N + 1) → GroupLieAlgebra I G := Pi.single k.succ v
      have hη0 : η 0 = 0 := by simp [η, hne0]
      have hηN : η (Fin.last N) = 0 := by simp [η, hneN]
      have h0 := hstat η (fun _ ↦ 0) hη0 hηN rfl rfl
      rw [(hasDerivAt_discreteActionSum L_d t g f hkin hL_diff η (fun _ ↦ 0)
        hη0 hηN rfl rfl).deriv] at h0
      rw [Finset.sum_eq_single k] at h0
      · simp only [hk, ↓reduceDIte, mul_zero, add_zero, η, Pi.single_eq_same] at h0
        exact h0
      · intro j _ hjk
        split_ifs with hj
        · have hne : j.succ ≠ k.succ := fun hs ↦ hjk (Fin.succ_inj.mp hs)
          simp only [η, Pi.single_eq_of_ne hne, map_zero, mul_zero, add_zero]
        · rfl
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
    · let δt : Fin (N + 1) → ℝ := Pi.single k.succ (1 : ℝ)
      have hδt0 : δt 0 = 0 := by simp [δt, hne0]
      have hδtN : δt (Fin.last N) = 0 := by simp [δt, hneN]
      have h0 := hstat (fun _ ↦ 0) δt rfl rfl hδt0 hδtN
      rw [(hasDerivAt_discreteActionSum L_d t g f hkin hL_diff (fun _ ↦ 0) δt
        rfl rfl hδt0 hδtN).deriv] at h0
      rw [Finset.sum_eq_single k] at h0
      · simp only [hk, ↓reduceDIte, map_zero, zero_add, δt, Pi.single_eq_same, mul_one] at h0
        exact h0
      · intro j _ hjk
        split_ifs with hj
        · have hne : j.succ ≠ k.succ := fun hs ↦ hjk (Fin.succ_inj.mp hs)
          simp only [δt, Pi.single_eq_of_ne hne, map_zero, mul_zero, add_zero]
        · rfl
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  · intro hEL η δt hη0 hηN hδt0 hδtN
    rw [(hasDerivAt_discreteActionSum L_d t g f hkin hL_diff η δt hη0 hηN hδt0 hδtN).deriv]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · obtain ⟨hDEL, hDELt⟩ := hEL k hk
      dsimp only at hDEL hDELt ⊢
      rw [hDEL, hDELt, zero_apply, zero_mul, add_zero]
    · rfl

end DiscreteVariationalPrinciple

/-! ### 4. Discrete Energy and Autonomous Energy Conservation -/

section DiscreteEnergy

variable {G : Type*}

/-- Plus discrete energy $E^+_k = -\mathbf{D}_{t_{k+1}} L_d(t_k, t_{k+1}, g_k, f_k)$
(`\label{eqn:Ep}`). -/
def discreteEnergyPlus (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) : ℝ :=
  -deriv (fun τ ↦ L_d t₀ τ g f) t₁

theorem discreteEnergyPlus_def (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    discreteEnergyPlus L_d t₀ t₁ g f = -deriv (fun τ ↦ L_d t₀ τ g f) t₁ := by rfl

/-- Minus discrete energy $E^-_k = \mathbf{D}_{t_k} L_d(t_k, t_{k+1}, g_k, f_k)$
(`\label{eqn:Em}`). -/
def discreteEnergyMinus (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) : ℝ :=
  deriv (fun τ ↦ L_d τ t₁ g f) t₀

theorem discreteEnergyMinus_def (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    discreteEnergyMinus L_d t₀ t₁ g f = deriv (fun τ ↦ L_d τ t₁ g f) t₀ := by rfl

/-- **Discrete energy evolution** (`\label{eqn:DELE}`): $E^+_k = E^-_{k+1}$ if and only if the
time discrete Euler–Lagrange equation (`\label{eqn:DELt}`) holds at the shared node $t_{k+1}$. -/
theorem discreteEnergyPlus_eq_discreteEnergyMinus_iff
    (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ)
    (g : Fin (N + 1) → G) (f : Fin N → G) (k : Fin N) (hk : k.1 + 1 < N) :
    let k' : Fin N := ⟨k.1 + 1, hk⟩
    discreteEnergyPlus L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
        discreteEnergyMinus L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') ↔
      deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
        deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ) = 0 := by
  intro k'
  have hcs : k'.castSucc = k.succ := rfl
  rw [discreteEnergyPlus_def, discreteEnergyMinus_def, hcs, neg_eq_iff_add_eq_zero, add_comm]

/-- For an autonomous (time-invariant) discrete Lagrangian, $E^-_k = E^+_k$ on every step
(auxiliary step for autonomous discrete energy conservation, `CDC21.1.tex` line 238). -/
theorem discreteEnergyMinus_eq_discreteEnergyPlus_of_timeInvariant
    (L_d : ℝ → ℝ → G → G → ℝ)
    (hinv : ∀ s t₀ t₁ : ℝ, ∀ g f : G, L_d (t₀ + s) (t₁ + s) g f = L_d t₀ t₁ g f)
    {t₀ t₁ : ℝ} {g f : G}
    (hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g f) (t₀, t₁)) :
    discreteEnergyMinus L_d t₀ t₁ g f = discreteEnergyPlus L_d t₀ t₁ g f := by
  have hconst : (fun s : ℝ ↦ L_d (t₀ + s) (t₁ + s) g f) = fun _ ↦ L_d t₀ t₁ g f :=
    funext fun s ↦ hinv s t₀ t₁ g f
  have hzero : HasDerivAt (fun s : ℝ ↦ L_d (t₀ + s) (t₁ + s) g f) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (L_d t₀ t₁ g f)
  have hs1 : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t₀
  have hs2 : HasDerivAt (fun s : ℝ ↦ t₁ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t₁
  have hcomp : HasDerivAt (fun s : ℝ ↦ L_d (t₀ + s) (t₁ + s) g f)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g f) (t₀, t₁) ((1 : ℝ), (1 : ℝ))) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hs1.prodMk hs2) (by simp)
  have hsum_zero :
      fderiv ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g f) (t₀, t₁) ((1 : ℝ), (1 : ℝ)) = 0 :=
    hcomp.unique hzero
  have hd1 : deriv (fun τ ↦ L_d τ t₁ g f) t₀ =
      fderiv ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g f) (t₀, t₁) ((1 : ℝ), (0 : ℝ)) := by
    have h := (hdiff.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_left t₀ t₁)).hasDerivAt.deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using h
  have hd2 : deriv (fun τ ↦ L_d t₀ τ g f) t₁ =
      fderiv ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 g f) (t₀, t₁) ((0 : ℝ), (1 : ℝ)) := by
    have h := (hdiff.hasFDerivAt.comp t₁ (hasFDerivAt_prodMk_right t₀ t₁)).hasDerivAt.deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using h
  have hsplit : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> norm_num
  have hadd : deriv (fun τ ↦ L_d τ t₁ g f) t₀ + deriv (fun τ ↦ L_d t₀ τ g f) t₁ = 0 := by
    rw [hd1, hd2, ← map_add, ← hsplit, hsum_zero]
  rw [discreteEnergyMinus_def, discreteEnergyPlus_def]
  linarith

/-- **Conservation of discrete energy for autonomous systems** (`CDC21.1.tex` line 238):
along any trajectory satisfying the time discrete Euler–Lagrange equation (`\label{eqn:DELt}`) for
a time-invariant discrete Lagrangian, both $E^+_k$ and $E^-_k$ are conserved across steps. -/
theorem discreteEnergy_conserved_of_timeInvariant
    (L_d : ℝ → ℝ → G → G → ℝ)
    (hinv : ∀ s t₀ t₁ : ℝ, ∀ g f : G, L_d (t₀ + s) (t₁ + s) g f = L_d t₀ t₁ g f)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hdiff : ∀ k : Fin N,
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ L_d q.1 q.2 (g k.castSucc) (f k))
        (t k.castSucc, t k.succ))
    (hDELt : ∀ (k : Fin N) (hk : k.1 + 1 < N),
      let k' : Fin N := ⟨k.1 + 1, hk⟩
      deriv (fun τ ↦ L_d (t k.castSucc) τ (g k.castSucc) (f k)) (t k.succ) +
        deriv (fun τ ↦ L_d τ (t k'.succ) (g k.succ) (f k')) (t k.succ) = 0) :
    ∀ (k : Fin N) (hk : k.1 + 1 < N),
      let k' : Fin N := ⟨k.1 + 1, hk⟩
      discreteEnergyPlus L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
          discreteEnergyPlus L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') ∧
        discreteEnergyMinus L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
          discreteEnergyMinus L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') := by
  intro k hk
  let k' : Fin N := ⟨k.1 + 1, hk⟩
  have hstep := (discreteEnergyPlus_eq_discreteEnergyMinus_iff L_d t g f k hk).mpr (hDELt k hk)
  have heq_k := discreteEnergyMinus_eq_discreteEnergyPlus_of_timeInvariant L_d hinv (hdiff k)
  have heq_k' := discreteEnergyMinus_eq_discreteEnergyPlus_of_timeInvariant L_d hinv (hdiff k')
  exact ⟨hstep.trans heq_k', heq_k.trans hstep⟩

end DiscreteEnergy

/-! ### 5. Extended Discrete Legendre Transforms -/

section ExtendedDiscreteLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Minus discrete momentum
$\mu_k = -\mathsf{T}_e^*\mathsf{L}_{g_k}(\mathbf{D}_{g_k} L_{d_k}) +
\mathrm{Ad}_{f_k^{-1}}^*(\mathsf{T}_e^*\mathsf{L}_{f_k}(\mathbf{D}_{f_k} L_{d_k}))$
(`\label{eqn:muk}`). -/
def discreteMomentumMinus [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    StrongDual ℝ (GroupLieAlgebra I G) :=
  -leftTrivializedDiff I (fun x ↦ L_d t₀ t₁ x f) g +
    dualAd I f⁻¹ (leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g y) f)

theorem discreteMomentumMinus_def [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    discreteMomentumMinus I L_d t₀ t₁ g f =
      -leftTrivializedDiff I (fun x ↦ L_d t₀ t₁ x f) g +
        dualAd I f⁻¹ (leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g y) f) := by rfl

variable (I) in
/-- Plus discrete momentum
$\mu_{k+1} = \mathsf{T}_e^*\mathsf{L}_{f_k}(\mathbf{D}_{f_k} L_{d_k})$ (`\label{eqn:mukp}`). -/
def discreteMomentumPlus (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    StrongDual ℝ (GroupLieAlgebra I G) :=
  leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g y) f

theorem discreteMomentumPlus_def (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    discreteMomentumPlus I L_d t₀ t₁ g f =
      leftTrivializedDiff I (fun y ↦ L_d t₀ t₁ g y) f := by rfl

variable (I) in
/-- Minus extended discrete Legendre transform
$\mathbb{F}^- L_{d_k}(t_k, t_{k+1}, g_k, f_k) = (t_k, E_k, g_k, \mu_k)$
(`CDC21.1.tex` line 248). -/
def extLegendreTransformMinus [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    ℝ × ℝ × G × StrongDual ℝ (GroupLieAlgebra I G) :=
  (t₀, discreteEnergyMinus L_d t₀ t₁ g f, g, discreteMomentumMinus I L_d t₀ t₁ g f)

theorem extLegendreTransformMinus_def [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    extLegendreTransformMinus I L_d t₀ t₁ g f =
      (t₀, discreteEnergyMinus L_d t₀ t₁ g f, g, discreteMomentumMinus I L_d t₀ t₁ g f) := by rfl

variable (I) in
/-- Plus extended discrete Legendre transform
$\mathbb{F}^+ L_{d_k}(t_k, t_{k+1}, g_k, f_k) = (t_{k+1}, E_{k+1}, g_k f_k, \mu_{k+1})$
(`CDC21.1.tex` line 247). -/
def extLegendreTransformPlus (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    ℝ × ℝ × G × StrongDual ℝ (GroupLieAlgebra I G) :=
  (t₁, discreteEnergyPlus L_d t₀ t₁ g f, g * f, discreteMomentumPlus I L_d t₀ t₁ g f)

theorem extLegendreTransformPlus_def (L_d : ℝ → ℝ → G → G → ℝ) (t₀ t₁ : ℝ) (g f : G) :
    extLegendreTransformPlus I L_d t₀ t₁ g f =
      (t₁, discreteEnergyPlus L_d t₀ t₁ g f, g * f, discreteMomentumPlus I L_d t₀ t₁ g f) := by
  rfl

/-- **Momentum-energy matching characterization of `SatisfiesDiscreteEL`**: the discrete
Euler–Lagrange equations (`\label{eqn:DEL}`, `\label{eqn:DELt}`) hold if and only if at every
interior step $k' = k + 1$, the plus discrete momentum and energy of step $k$ equal the minus
discrete momentum and energy of step $k + 1$ (`CDC21.1.tex` lines 245–260). -/
theorem satisfiesDiscreteEL_iff_momentum_energy_match [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G) :
    SatisfiesDiscreteEL I L_d t g f ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        discreteMomentumPlus I L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
            discreteMomentumMinus I L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') ∧
          discreteEnergyPlus L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
            discreteEnergyMinus L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') := by
  rw [satisfiesDiscreteEL_iff]
  refine forall₂_congr fun k hk ↦ ?_
  dsimp only
  let k' : Fin N := ⟨k.1 + 1, hk⟩
  have hcs : k'.castSucc = k.succ := rfl
  refine and_congr ?_ (discreteEnergyPlus_eq_discreteEnergyMinus_iff L_d t g f k hk).symm
  rw [discreteMomentumPlus_def, discreteMomentumMinus_def, hcs]
  constructor
  · intro h
    calc
      leftTrivializedDiff I (fun y ↦ L_d (t k.castSucc) (t k.succ) (g k.castSucc) y) (f k)
          = -(leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) -
              dualAd I (f k')⁻¹
                (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y)
                  (f k'))) := by
            rw [← add_eq_zero_iff_eq_neg, add_comm]
            exact h
      _ = -leftTrivializedDiff I (fun x ↦ L_d (t k.succ) (t k'.succ) x (f k')) (g k.succ) +
            dualAd I (f k')⁻¹
              (leftTrivializedDiff I (fun y ↦ L_d (t k.succ) (t k'.succ) (g k.succ) y)
                (f k')) := by
            abel
  · intro h
    rw [h]
    abel

/-- Under discrete kinematics $g_{k+1} = g_k f_k$, `SatisfiesDiscreteEL` holds if and only if
the extended discrete Legendre transforms match across every interior node:
$\mathbb{F}^+ L_{d_k}(t_k, t_{k+1}, g_k, f_k) =
\mathbb{F}^- L_{d_{k+1}}(t_{k+1}, t_{k+2}, g_{k+1}, f_{k+1})$. -/
theorem satisfiesDiscreteEL_iff_extLegendreTransform_eq [LieGroup I ∞ G]
    (L_d : ℝ → ℝ → G → G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hkin : IsDiscreteKinematics g f) :
    SatisfiesDiscreteEL I L_d t g f ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        extLegendreTransformPlus I L_d (t k.castSucc) (t k.succ) (g k.castSucc) (f k) =
          extLegendreTransformMinus I L_d (t k'.castSucc) (t k'.succ) (g k'.castSucc) (f k') := by
  rw [satisfiesDiscreteEL_iff_momentum_energy_match]
  refine forall₂_congr fun k hk ↦ ?_
  dsimp only
  let k' : Fin N := ⟨k.1 + 1, hk⟩
  have hcs : k'.castSucc = k.succ := rfl
  rw [extLegendreTransformPlus_def, extLegendreTransformMinus_def, hcs, ← hkin k]
  simp [Prod.mk.injEq, and_comm]

end ExtendedDiscreteLegendre

end Papers.arxiv_2103_14166
