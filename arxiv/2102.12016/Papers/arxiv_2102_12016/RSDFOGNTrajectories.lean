module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.GaussNewtonFullLinearity
public import Papers.arxiv_2102_12016.RSDFOAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# RSDFO-GN Algorithm, Certified Trajectories, Evaluation Bounds, and Witnesses

Formalization of Algorithm 2 (RSDFO-GN, ``), certified RSDFO trajectories,
per-iteration residual evaluation bounds, trajectory invariants, counterexamples to literal
equivalence with `IsRSDFOTrajectory`, and joint non-vacuity witnesses from Section 3
(``) of Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free
Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`).

## Main declarations

- **RSDFO-GN state and certified step/trajectory**: `RSDFOGNState`, `RSDFOGNState.jacobian`,
  `RSDFOGNState.model`, `RSDFOGNState.toRSDFOState`, `IsCertifiedRSDFOStep`,
  `isCertifiedRSDFOStep_def`, `isRSDFOStep_iff_isCertifiedRSDFOStep`, `IsCertifiedRSDFOTrajectory`,
  `isCertifiedRSDFOTrajectory_def`, `IsRSDFOGNStep`, `isRSDFOGNStep_def`, `IsRSDFOGNTrajectory`,
  `isRSDFOGNTrajectory_def`.
- **Evaluation bounds and trajectory embeddings**: `rsdfognStepEvals`, `rsdfognStepEvals_def`,
  `rsdfognStepEvals_le`, `rsdfognTrajectoryEvals_le`,
  `IsRSDFOGNTrajectory.to_isCertifiedRSDFOTrajectory`,
  `IsCertifiedRSDFOStep.to_isRSDFOStep_of_iff`,
  `IsRSDFOGNTrajectory.to_isRSDFOTrajectory_of_isQFullyLinear_imp`,
  `IsRSDFOGNTrajectory.to_isRSDFOTrajectory_of_always_poised`.
- **Trajectory invariants and witnesses**: `IsCertifiedRSDFOTrajectory.delta_bounds`,
  `IsCertifiedRSDFOTrajectory.f_succ_le`, `IsCertifiedRSDFOTrajectory.f_le_init`,
  `IsRSDFOGNTrajectory.delta_pos`, `IsRSDFOGNTrajectory.delta_le_deltaMax`,
  `IsRSDFOGNTrajectory.f_le_init`, `exists_isRSDFOGNTrajectory_not_isRSDFOTrajectory`,
  `exists_isRSDFOGNTrajectory_witness`.

## Source correspondence

`dfbgn.tex` (``, lines 1041–1105):
`` (`RSDFOGNState`, `IsRSDFOGNStep`, `IsRSDFOGNTrajectory`) and
per-iteration evaluation bound (`rsdfognStepEvals`, `rsdfognStepEvals_le`,
`rsdfognTrajectoryEvals_le`, lines 1097–1099).

## Formalization Notes

In `dfbgn.tex` (`arXiv:2102.12016`, lines 1063 and 1091–1095), Algorithm 2 replaces checks of
`Q_k`-full linearity with checks of `Y_k ⊂ B(x_k, Δ_k)` and `Λ`-poisedness, which certifies
`Q_k`-full linearity in one direction (`IsPoisedInBall → IsQFullyLinear`) but is not equivalent to
`IsQFullyLinear` (`exists_isRSDFOGNTrajectory_not_isRSDFOTrajectory` exhibits a 1D affine
trajectory violating literal `IsRSDFOTrajectory`). Replacing `IsQFullyLinear` in `IsRSDFOStep` by an
abstract sound certificate `cert` (`IsCertifiedRSDFOTrajectory`) yields an unconditional embedding
`IsRSDFOGNTrajectory.to_isCertifiedRSDFOTrajectory`.
-/

open scoped Matrix.Norms.L2Operator
namespace Papers.arxiv_2102_12016

/-! ### 5. Algorithm 2 (RSDFO-GN, `alg_dfbgn_theory`), Certified RSDFO, and Evaluation Cost -/
section RSDFOGNAlgorithm
@[expose] public section

/-- State of RSDFO-GN (`alg_dfbgn_theory`) storing iterate `x`, radius `Δ`, `checkModel`,
subspace matrix `Q`, interpolation nodes `sHatNodes`, and subspace step `sHat`. -/
@[ext] structure RSDFOGNState (n p : ℕ) where
  /-- Current iterate in `ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current trust-region radius `Δ > 0`. -/
  Δ : ℝ
  /-- Flag requesting a subspace reuse and poisedness check at this iteration. -/
  checkModel : Bool
  /-- Subspace basis matrix `Q ∈ ℝ^{n × p}`. -/
  Q : Matrix (Fin n) (Fin p) ℝ
  /-- Low-dimensional interpolation node offsets `sHat_1, ..., sHat_p ∈ ℝᵖ`. -/
  sHatNodes : Fin p → EuclideanSpace ℝ (Fin p)
  /-- Subspace trust-region trial step `sHat ∈ ℝᵖ`. -/
  sHat : EuclideanSpace ℝ (Fin p)
section StateDefs
variable {n m p : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (st : RSDFOGNState n p)
/-- Subspace interpolation Jacobian `JHat_k` constructed from `st.sHatNodes`. -/
noncomputable def RSDFOGNState.jacobian : Matrix (Fin m) (Fin p) ℝ :=
  gnSubspaceJacobian r st.Q st.x st.sHatNodes
theorem RSDFOGNState.jacobian_def :
    st.jacobian r = gnSubspaceJacobian r st.Q st.x st.sHatNodes := rfl
/-- Subspace Gauss-Newton quadratic model `mHat_k` induced by `st.jacobian r`. -/
noncomputable def RSDFOGNState.model : ReducedQuadModel p :=
  gnReducedModel r st.x (st.jacobian r)
theorem RSDFOGNState.model_def : st.model r = gnReducedModel r st.x (st.jacobian r) := rfl
/-- Forgetful projection from `RSDFOGNState` to `RSDFOState` equipped with `st.model r`. -/
noncomputable def RSDFOGNState.toRSDFOState : RSDFOState n p :=
  ⟨st.x, st.Δ, st.checkModel, st.Q, st.model r, st.sHat⟩
theorem RSDFOGNState.toRSDFOState_def :
    st.toRSDFOState r = ⟨st.x, st.Δ, st.checkModel, st.Q, st.model r, st.sHat⟩ := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_x : (st.toRSDFOState r).x = st.x := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_Δ : (st.toRSDFOState r).Δ = st.Δ := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_checkModel :
    (st.toRSDFOState r).checkModel = st.checkModel := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_Q : (st.toRSDFOState r).Q = st.Q := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_mHat : (st.toRSDFOState r).mHat = st.model r := rfl
@[simp] theorem RSDFOGNState.toRSDFOState_sHat : (st.toRSDFOState r).sHat = st.sHat := rfl
end StateDefs

/-- Certified one-step transition of repaired Algorithm 1, replacing `IsQFullyLinear` by an
abstract accuracy certificate `cert : Prop` (such as `IsPoisedInBall`). -/
def IsCertifiedRSDFOStep {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (cert : Prop) (st stNext : RSDFOState n p) : Prop :=
  let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
  let accepted := P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ cert)
  st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
    IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → cert) ∧
    (stNext.checkModel = true → stNext.Q = st.Q) ∧
    (IsCriticalityCondition P st.mHat st.Δ cert →
      stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ (stNext.checkModel = true ↔ ¬ cert)) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ cert → ‖st.sHat‖ < P.βF * st.Δ →
      stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ cert)) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ cert → P.βF * st.Δ ≤ ‖st.sHat‖ →
      (accepted → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧ (¬ accepted → stNext.x = st.x) ∧
      (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
      (P.η₁ ≤ ρ → ρ < P.η₂ → cert → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (¬ accepted → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (stNext.checkModel = true ↔ ρ < P.η₂ ∧ ¬ cert))
theorem isCertifiedRSDFOStep_def {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (cert : Prop) (st stNext : RSDFOState n p) :
    IsCertifiedRSDFOStep P f cert st stNext =
      (let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
      let accepted := P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ cert)
      st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
        IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → cert) ∧
        (stNext.checkModel = true → stNext.Q = st.Q) ∧
        (IsCriticalityCondition P st.mHat st.Δ cert →
          stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ (stNext.checkModel = true ↔ ¬ cert)) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ cert → ‖st.sHat‖ < P.βF * st.Δ →
          stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ cert)) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ cert → P.βF * st.Δ ≤ ‖st.sHat‖ →
          (accepted → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧
          (¬ accepted → stNext.x = st.x) ∧
          (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
          (P.η₁ ≤ ρ → ρ < P.η₂ → cert → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (¬ accepted → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (stNext.checkModel = true ↔ ρ < P.η₂ ∧ ¬ cert))) := rfl
/-- `IsRSDFOStep` specializes `IsCertifiedRSDFOStep` to `IsQFullyLinear`. -/
theorem isRSDFOStep_iff_isCertifiedRSDFOStep {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (st stNext : RSDFOState n p) :
    IsRSDFOStep P f st stNext ↔ IsCertifiedRSDFOStep P f
      (IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat) st stNext := by
  rw [isRSDFOStep_def, isCertifiedRSDFOStep_def]
/-- Trajectory predicate for `IsCertifiedRSDFOStep`. -/
def IsCertifiedRSDFOTrajectory {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (cert : ℕ → Prop) (x₀ : EuclideanSpace ℝ (Fin n)) (traj : ℕ → RSDFOState n p) : Prop :=
  (traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
    ∀ k : ℕ, IsCertifiedRSDFOStep P f (cert k) (traj k) (traj (k + 1))
theorem isCertifiedRSDFOTrajectory_def {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (cert : ℕ → Prop) (x₀ : EuclideanSpace ℝ (Fin n))
    (traj : ℕ → RSDFOState n p) : IsCertifiedRSDFOTrajectory P f cert x₀ traj =
      ((traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
        ∀ k : ℕ, IsCertifiedRSDFOStep P f (cert k) (traj k) (traj (k + 1))) := rfl
section TrajectoryDefs
variable {n m p : ℕ} (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (Λ : ℝ)

/-- One-step transition of Algorithm 2 (RSDFO-GN, `alg_dfbgn_theory`): repaired Algorithm 1 with
`IsPoisedInBall st.Q st.sHatNodes st.Δ Λ` replacing `IsQFullyLinear`, and invertible
interpolation matrix `subspaceStepMatrix st.sHatNodes`. -/
def IsRSDFOGNStep (st stNext : RSDFOGNState n p) : Prop :=
  IsUnit (subspaceStepMatrix st.sHatNodes) ∧ IsCertifiedRSDFOStep P (lsObjective r)
    (IsPoisedInBall st.Q st.sHatNodes st.Δ Λ) (st.toRSDFOState r) (stNext.toRSDFOState r)
theorem isRSDFOGNStep_def (st stNext : RSDFOGNState n p) : IsRSDFOGNStep P r Λ st stNext =
    (IsUnit (subspaceStepMatrix st.sHatNodes) ∧ IsCertifiedRSDFOStep P (lsObjective r)
      (IsPoisedInBall st.Q st.sHatNodes st.Δ Λ) (st.toRSDFOState r) (stNext.toRSDFOState r)) := rfl

/-- Trajectory predicate for Algorithm 2 (`alg_dfbgn_theory`). -/
def IsRSDFOGNTrajectory (x₀ : EuclideanSpace ℝ (Fin n)) (traj : ℕ → RSDFOGNState n p) : Prop :=
  (traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
    ∀ k : ℕ, IsRSDFOGNStep P r Λ (traj k) (traj (k + 1))
theorem isRSDFOGNTrajectory_def (x₀ : EuclideanSpace ℝ (Fin n)) (traj : ℕ → RSDFOGNState n p) :
    IsRSDFOGNTrajectory P r Λ x₀ traj = ((traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧
      (traj 0).checkModel = false ∧ ∀ k : ℕ, IsRSDFOGNStep P r Λ (traj k) (traj (k + 1))) := rfl

/-- Per-iteration residual evaluation count in RSDFO-GN (`dfbgn.tex` lines 1097–1099): `p`
evaluations for the interpolation nodes `y_1, ..., y_p` plus `1` for `x_k + Q_k sHat_k` when a
ratio step is evaluated. -/
noncomputable def rsdfognStepEvals (st : RSDFOGNState n p) : ℕ :=
  @ite ℕ (¬ IsCriticalityCondition P (st.model r) st.Δ
      (IsPoisedInBall st.Q st.sHatNodes st.Δ Λ) ∧ P.βF * st.Δ ≤ ‖st.sHat‖)
    (Classical.propDecidable _) (p + 1) p
theorem rsdfognStepEvals_def (st : RSDFOGNState n p) : rsdfognStepEvals P r Λ st =
    @ite ℕ (¬ IsCriticalityCondition P (st.model r) st.Δ
        (IsPoisedInBall st.Q st.sHatNodes st.Δ Λ) ∧ P.βF * st.Δ ≤ ‖st.sHat‖)
      (Classical.propDecidable _) (p + 1) p := rfl
/-- Every iteration of RSDFO-GN performs at most `p + 1` residual evaluations. -/
theorem rsdfognStepEvals_le (st : RSDFOGNState n p) : rsdfognStepEvals P r Λ st ≤ p + 1 := by
  classical rw [rsdfognStepEvals_def]; split_ifs <;> omega
/-- Cumulative residual evaluations over `K` iterations of RSDFO-GN are at most `K * (p + 1)`. -/
theorem rsdfognTrajectoryEvals_le (traj : ℕ → RSDFOGNState n p) (K : ℕ) :
    ∑ k ∈ Finset.range K, rsdfognStepEvals P r Λ (traj k) ≤ K * (p + 1) := by
  calc ∑ k ∈ Finset.range K, rsdfognStepEvals P r Λ (traj k)
      ≤ ∑ _k ∈ Finset.range K, (p + 1) := Finset.sum_le_sum fun k _ ↦ rsdfognStepEvals_le P r Λ _
    _ = K * (p + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
end TrajectoryDefs

/-- Every RSDFO-GN trajectory unconditionally induces a certified RSDFO trajectory for
`lsObjective r` with accuracy certificate `IsPoisedInBall`. -/
theorem IsRSDFOGNTrajectory.to_isCertifiedRSDFOTrajectory {n m p : ℕ} {P : RSDFOParams}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOGNState n p}
    (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj) :
    IsCertifiedRSDFOTrajectory P (lsObjective r)
      (fun k ↦ IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ Λ) x₀
      (fun k ↦ (traj k).toRSDFOState r) :=
  ⟨htraj.1, htraj.2.1, htraj.2.2.1, fun k ↦ (htraj.2.2.2 k).2⟩

/-- When a certified step satisfies `cert ↔ IsQFullyLinear`, it satisfies `IsRSDFOStep`. -/
theorem IsCertifiedRSDFOStep.to_isRSDFOStep_of_iff {n p : ℕ} {P : RSDFOParams}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : Prop} {st stNext : RSDFOState n p}
    (hstep : IsCertifiedRSDFOStep P f cert st stNext)
    (hiff : cert ↔ IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat) :
    IsRSDFOStep P f st stNext := by
  rw [isRSDFOStep_iff_isCertifiedRSDFOStep]; rwa [← hiff]

/-- Every RSDFO-GN trajectory whose models satisfy the certificate-equivalence bridge
induces a literal `IsRSDFOTrajectory` for `lsObjective r`. -/
theorem IsRSDFOGNTrajectory.to_isRSDFOTrajectory_of_isQFullyLinear_imp {n m p : ℕ}
    {P : RSDFOParams} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOGNState n p}
    (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj)
    (hsound : ∀ k : ℕ, IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ Λ →
      IsQFullyLinear (lsObjective r) (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg
        ((traj k).model r))
    (hcomp : ∀ k : ℕ, IsQFullyLinear (lsObjective r) (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg
      ((traj k).model r) → IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ Λ) :
    IsRSDFOTrajectory P (lsObjective r) x₀ (fun k ↦ (traj k).toRSDFOState r) :=
  ⟨htraj.1, htraj.2.1, htraj.2.2.1, fun k ↦
    (htraj.2.2.2 k).2.to_isRSDFOStep_of_iff ⟨hsound k, hcomp k⟩⟩

/-- Every RSDFO-GN trajectory that keeps `IsPoisedInBall` at all iterations and satisfies
`` induces a genuine `IsRSDFOTrajectory` for `lsObjective r`. -/
theorem IsRSDFOGNTrajectory.to_isRSDFOTrajectory_of_always_poised {n m p : ℕ}
    {P : RSDFOParams} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOGNState n p}
    (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj)
    (hpoised : ∀ k : ℕ, IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ Λ)
    (hsound : ∀ k : ℕ, IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ Λ →
      IsQFullyLinear (lsObjective r) (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg
        ((traj k).model r)) :
    IsRSDFOTrajectory P (lsObjective r) x₀ (fun k ↦ (traj k).toRSDFOState r) :=
  htraj.to_isRSDFOTrajectory_of_isQFullyLinear_imp hsound fun k _ ↦ hpoised k
private lemma certStep_delta_bounds {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : Prop} {st stNext : RSDFOState n p}
    (hstep : IsCertifiedRSDFOStep P f cert st stNext)
    (hΔ_pos : 0 < st.Δ) (hΔ_max : st.Δ ≤ P.Δmax) : 0 < stNext.Δ ∧ stNext.Δ ≤ P.Δmax := by
  classical
  have hc := hstep.2.2.2.1; rcases hstep with ⟨_, _, _, _, _, _, hcrit, hsaf, hrat⟩
  by_cases hC : IsCriticalityCondition P st.mHat st.Δ cert
  · rw [(hcrit hC).2.1]; exact ⟨mul_pos hP.γC_pos hΔ_pos,
      (mul_le_of_le_one_left hΔ_pos.le hP.γC_lt_one.le).trans hΔ_max⟩
  · by_cases hF : ‖st.sHat‖ < P.βF * st.Δ
    · rw [(hsaf hC hF).2.1]; exact ⟨mul_pos hP.γF_pos hΔ_pos,
        (mul_le_of_le_one_left hΔ_pos.le hP.γF_lt_one.le).trans hΔ_max⟩
    · have hs := not_lt.mp hF; have hr := hrat hC hs
      set ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
      by_cases h2 : P.η₂ ≤ ρ
      · rw [hr.2.2.1 h2]; exact ⟨lt_min (lt_max_of_lt_left (mul_pos hP.γinc_pos hΔ_pos))
          hP.Δmax_pos, min_le_right _ _⟩
      · by_cases ha : P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ cert)
        · rw [hr.2.2.2.1 (ha.elim (fun h ↦ absurd h h2) And.left) (lt_of_not_ge h2)
            (ha.elim (fun h ↦ absurd h h2) And.right)]
          exact ⟨lt_max_of_lt_left (mul_pos hP.γdec_pos hΔ_pos), (max_le
            (mul_le_of_le_one_left hΔ_pos.le hP.γdec_lt_one.le) hc.norm_le).trans hΔ_max⟩
        · rw [hr.2.2.2.2.1 ha]; exact ⟨lt_min (mul_pos hP.γdec_pos hΔ_pos)
            (lt_of_lt_of_le (mul_pos hP.βF_pos hΔ_pos) hs), (min_le_left _ _).trans
            ((mul_le_of_le_one_left hΔ_pos.le hP.γdec_lt_one.le).trans hΔ_max)⟩
section Invariants
variable {n m p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
  {traj : ℕ → RSDFOState n p}
include hP in
theorem IsCertifiedRSDFOTrajectory.delta_bounds
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (k : ℕ) :
    0 < (traj k).Δ ∧ (traj k).Δ ≤ P.Δmax := by
  induction k with
  | zero => rw [htraj.2.1]; exact ⟨hP.Δ₀_pos, hP.Δ₀_le_Δmax⟩
  | succ k ih => exact certStep_delta_bounds hP (htraj.2.2.2 k) ih.1 ih.2
include hP in
theorem IsCertifiedRSDFOTrajectory.f_succ_le
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (k : ℕ) :
    f (traj (k + 1)).x ≤ f (traj k).x := by
  classical
  have hstep := htraj.2.2.2 k; have hΔ := (htraj.delta_bounds hP k).1
  have hc := hstep.2.2.2.1; rcases hstep with ⟨_, _, _, _, _, _, hcrit, hsaf, hrat⟩
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k)
  · rw [(hcrit hC).1]
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · rw [(hsaf hC hF).1]
    · have hr := hrat hC (not_lt.mp hF)
      set ρ := rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
      by_cases ha : P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ cert k)
      · have hg_pos := lt_of_lt_of_le (lt_min hP.εC_pos (mul_pos (inv_pos.mpr hP.μ_pos) hΔ))
          (norm_gradHat_ge_min_of_not_isCriticalityCondition hC)
        have hden : 0 < (traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat :=
          lt_of_lt_of_le (mul_pos (mul_pos hP.c₁_pos hg_pos) (lt_min hΔ (div_pos hg_pos
            (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))) hc.reduction_ge
        have hdiff := mul_le_sub_of_le_rsdfoRatio hden (ha.elim (le_trans hP.η₁_le_η₂) And.left)
        rw [hr.1 ha]; linarith [mul_nonneg hP.η₁_pos.le hden.le]
      · rw [hr.2.1 ha]
include hP in
theorem IsCertifiedRSDFOTrajectory.f_le_init
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (k : ℕ) : f (traj k).x ≤ f x₀ := by
  induction k with
  | zero => rw [htraj.1]
  | succ k ih => exact (htraj.f_succ_le hP k).trans ih
include hP in
theorem IsRSDFOGNTrajectory.delta_pos {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Λ : ℝ} {trajGN : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ trajGN)
    (k : ℕ) : 0 < (trajGN k).Δ := (htraj.to_isCertifiedRSDFOTrajectory.delta_bounds hP k).1
include hP in
theorem IsRSDFOGNTrajectory.delta_le_deltaMax
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
    {trajGN : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ trajGN) (k : ℕ) :
    (trajGN k).Δ ≤ P.Δmax := (htraj.to_isCertifiedRSDFOTrajectory.delta_bounds hP k).2
include hP in
theorem IsRSDFOGNTrajectory.f_le_init {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Λ : ℝ} {trajGN : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ trajGN)
    (k : ℕ) : lsObjective r (trajGN k).x ≤ lsObjective r x₀ :=
  htraj.to_isCertifiedRSDFOTrajectory.f_le_init hP k
end Invariants
end
section Witnesses
private noncomputable def witnessGNParams : RSDFOParams :=
  ⟨1 / 2, 1, 1 / 2, 2, 2, 1, 1, 1 / 2, 1 / 10, 1 / 2, 1 / 10, 9 / 10, 1, 1, 1, 1 / 2, 1 / 2⟩
private lemma witnessGNParams_isAdmissible : witnessGNParams.IsAdmissible := by
  rw [RSDFOParams.isAdmissible_iff]; dsimp [witnessGNParams]; norm_num
private lemma isUnit_fin1_const {c : ℝ} (hc : c ≠ 0) :
    IsUnit (subspaceStepMatrix (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, subspaceStepMatrix_apply]
  exact isUnit_iff_ne_zero.mpr hc
private lemma isPoisedInBall_fin1 {n : ℕ} {Q : Matrix (Fin n) (Fin 1) ℝ} (hQ : ‖Q‖ ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    IsPoisedInBall Q (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Δ)) Δ 2 := by
  let nodes : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Δ)
  have hnorm : ‖nodes 0‖ = Δ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [nodes, Real.sqrt_sq hΔ.le]
  refine ⟨fun t ↦ ?_, isUnit_fin1_const hΔ.ne', fun s hs ↦ ?_⟩
  · rw [Subsingleton.elim t 0]; exact (norm_toEuclideanLin_le Q (nodes 0)).trans
      (by rw [hnorm]; exact mul_le_of_le_one_left hΔ.le hQ)
  · have hs0 : |s 0| ≤ Δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le s 0).trans hs
    have hdet : IsUnit (subspaceStepMatrix nodes).det := by
      rw [Matrix.det_fin_one, subspaceStepMatrix_apply]; exact isUnit_iff_ne_zero.mpr hΔ.ne'
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (subspaceStepMatrix nodes) hdet) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, subspaceStepMatrix_apply] at h1
    have hinv : (subspaceStepMatrix nodes)⁻¹ 0 0 = Δ⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [nodes] using h1)
    have hl1 : lagrangePolySucc nodes 0 s = s 0 * Δ⁻¹ := by
      rw [lagrangePolySucc_def, PiLp.inner_apply, Fin.sum_univ_one]
      change (subspaceStepMatrix nodes)⁻¹ 0 0 * s 0 = s 0 * Δ⁻¹; rw [hinv, mul_comm]
    have habs : |s 0 * Δ⁻¹| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
      exact (mul_le_mul_of_nonneg_right hs0 (inv_pos.mpr hΔ).le).trans_eq (mul_inv_cancel₀ hΔ.ne')
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [lagrangePolyZero_def, Fin.sum_univ_one, hl1, abs_le]
      exact ⟨by linarith [(abs_le.mp habs).2], by linarith [(abs_le.mp habs).1]⟩
    · rw [Subsingleton.elim t 0, hl1]; exact habs.trans (by norm_num)
private lemma isSmoothResidual_id {n : ℕ} :
    IsSmoothResidual (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      0 witnessGNParams.Δmax 0 := by
  have hL : extendedLevelSet (lsObjective id) 0 witnessGNParams.Δmax ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun z hz ↦ by
    rcases (mem_extendedLevelSet_iff _ _ _ _).mp hz with ⟨y, hy, hzy⟩
    have hy0 : y = 0 := norm_le_zero_iff.mp (sq_eq_zero_iff.mp
      (by rw [lsObjective_def, lsObjective_def] at hy; simp at hy; nlinarith [sq_nonneg ‖y‖])
      |>.le)
    subst hy0; simpa [Metric.mem_closedBall, dist_zero_right, witnessGNParams] using hzy
  refine ⟨by norm_num [witnessGNParams], Metric.isBounded_closedBall.subset hL, contDiff_id,
    le_rfl, ?_⟩
  rw [show fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun _ ↦ ContinuousLinearMap.id ℝ _ by ext x v; simp]
  exact (LipschitzWith.const' _).lipschitzOnWith
private lemma witness_crit_step {n : ℕ} {Q : Matrix (Fin n) (Fin 1) ℝ} (hQ : ‖Q‖ ≤ 1)
    {Δ ΔNext : ℝ} (hΔ : 0 < Δ) (hΔNext : ΔNext = witnessGNParams.γC * Δ)
    {cm cmNext : Bool} {nodes nodesNext : Fin 1 → EuclideanSpace ℝ (Fin 1)}
    (hW : IsUnit (subspaceStepMatrix nodes))
    (hJ : gnSubspaceJacobian (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      Q 0 nodes = Q)
    (hcm : cm = true → IsPoisedInBall Q nodes Δ 2)
    (hcmNext : cmNext = true ↔ ¬ IsPoisedInBall Q nodes Δ 2) :
    IsRSDFOGNStep witnessGNParams (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      ⟨0, Δ, cm, Q, nodes, 0⟩ ⟨0, ΔNext, cmNext, Q, nodesNext, 0⟩ := by
  let st : RSDFOGNState n 1 := ⟨0, Δ, cm, Q, nodes, 0⟩
  have hstJ : st.jacobian id = Q := hJ
  have hgrad : (st.model id).gradHat = 0 := by
    simp [st, RSDFOGNState.model_def, gnReducedModel_gradHat]
  have hcrit : IsCriticalityCondition witnessGNParams (st.model id) Δ
      (IsPoisedInBall Q nodes Δ 2) := by
    rw [isCriticalityCondition_iff, hgrad]
    exact ⟨by simp [witnessGNParams], Or.inl (by
      simp only [norm_zero]; exact mul_pos (inv_pos.mpr witnessGNParams_isAdmissible.μ_pos) hΔ)⟩
  refine ⟨hW, (gnReducedModel_eval_eq id 0 (st.jacobian id) 0).trans (by
    simp [st, lsObjective_def]), gnReducedModel_hessHat_isSymm id _ _, ?_, ⟨by
      simpa [st] using hΔ.le, by
      simp [st, RSDFOGNState.toRSDFOState, hgrad, ReducedQuadModel.eval_def]⟩,
    hcm, fun _ ↦ rfl, fun _ ↦ ⟨rfl, hΔNext, hcmNext⟩,
    fun hC ↦ absurd hcrit hC, fun hC ↦ absurd hcrit hC⟩
  rw [RSDFOGNState.toRSDFOState_mHat, RSDFOGNState.model_def, hstJ, norm_gnReducedModel_hessHat_eq]
  exact (pow_le_pow_left₀ (norm_nonneg Q) hQ 2).trans (by norm_num [witnessGNParams])

/-- **Counterexample to literal `IsRSDFOGNTrajectory → IsRSDFOTrajectory`**: on `ℝ¹` with
smooth linear residual `r = id` at `x₀ = 0`, `IsRSDFOGNTrajectory` fails `IsRSDFOStep` at step
`0` when initial nodes lie outside `B(x₀, Δ₀)` while the linear model is already `Q`-fully
linear. -/
public theorem exists_isRSDFOGNTrajectory_not_isRSDFOTrajectory :
    ∃ (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (traj : ℕ → RSDFOGNState 1 1),
      P.IsAdmissible ∧ IsSmoothResidual r x₀ P.Δmax 0 ∧ IsRSDFOGNTrajectory P r 2 x₀ traj ∧
        ¬ IsRSDFOTrajectory P (lsObjective r) x₀ (fun k ↦ (traj k).toRSDFOState r) := by
  let P := witnessGNParams; let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  have hQ : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ by simp [Matrix.toEuclideanLin]
  have hJ_c : ∀ nodes : Fin 1 → EuclideanSpace ℝ (Fin 1), IsUnit (subspaceStepMatrix nodes) →
      gnSubspaceJacobian r 1 0 nodes = 1 := fun nodes hW ↦
    (gnSubspaceJacobian_eq_of_interp r 1 0 nodes hW fun _ ↦ by simp [r]).symm
  let Δseq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
  have hΔ_pos : ∀ k, 0 < Δseq k := fun k ↦ by dsimp [Δseq]; positivity
  let traj : ℕ → RSDFOGNState 1 1 := fun k ↦
    ⟨0, Δseq k, decide (k = 1), 1, fun _ ↦ WithLp.toLp 2 (fun _ ↦ if k = 0 then 2 else Δseq k), 0⟩
  have hnotP0 : ¬ IsPoisedInBall (traj 0).Q (traj 0).sHatNodes (traj 0).Δ 2 := fun hp ↦ by
    have h := hp.1 0
    have hq : ‖(traj 0).Q.toEuclideanLin ((traj 0).sHatNodes 0)‖ = 2 := by
      rw [show (traj 0).Q.toEuclideanLin ((traj 0).sHatNodes 0) = (traj 0).sHatNodes 0 by
        ext i; fin_cases i; simp [traj, Matrix.toEuclideanLin], EuclideanSpace.norm_eq,
        Fin.sum_univ_one]; simp [traj]
    have hΔ0 : (traj 0).Δ = 1 / 2 := by simp [traj, Δseq]
    rw [hq, hΔ0] at h; norm_num at h
  have hp_succ : ∀ k, 1 ≤ k → IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ 2 :=
    fun k hk ↦ by simpa [traj, Nat.ne_of_gt hk] using isPoisedInBall_fin1 hQ (hΔ_pos k)
  have htraj : IsRSDFOGNTrajectory P r 2 0 traj := ⟨rfl, by simp [traj, Δseq, P, witnessGNParams],
    rfl, fun k ↦ by
      have hW : IsUnit (subspaceStepMatrix (traj k).sHatNodes) := by
        by_cases hk : k = 0
        · subst hk; exact isUnit_fin1_const (by norm_num)
        · simpa [traj, hk] using isUnit_fin1_const (hΔ_pos k).ne'
      refine witness_crit_step hQ (hΔ_pos k)
        (by dsimp [Δseq, P, witnessGNParams]; rw [pow_succ]; ring) hW (hJ_c _ hW)
        (fun hcm ↦ by
          have hk1 : k = 1 := by simpa [traj] using hcm
          rw [hk1]; exact hp_succ 1 le_rfl) ?_
      change decide (k + 1 = 1) = true ↔ ¬ IsPoisedInBall 1 (traj k).sHatNodes (traj k).Δ 2
      rw [decide_eq_true_eq]
      by_cases hk : k = 0
      · subst hk; exact ⟨fun _ ↦ hnotP0, fun _ ↦ rfl⟩
      · exact ⟨fun h1 ↦ absurd (Nat.succ.inj h1) hk,
          fun hnp ↦ absurd (hp_succ k (Nat.pos_of_ne_zero hk)) hnp⟩⟩
  refine ⟨P, r, 0, traj, witnessGNParams_isAdmissible, isSmoothResidual_id, htraj, fun hbad ↦ ?_⟩
  have hfl0 : IsQFullyLinear (lsObjective r) (traj 0).Q (traj 0).x (traj 0).Δ P.κef P.κeg
      ((traj 0).model r) := fun s _ ↦ by
    have hJ0 : (traj 0).jacobian r = 1 := hJ_c _ (isUnit_fin1_const (by norm_num))
    have heq_r : r ((traj 0).x + (traj 0).Q.toEuclideanLin s) =
        r (traj 0).x + ((traj 0).jacobian r).toEuclideanLin s := by
      rw [hJ0]; simp [r, traj, Matrix.toEuclideanLin]
    have hκef : P.κef = 1 := rfl; have hκeg : P.κeg = 1 := rfl
    refine ⟨by rw [RSDFOGNState.model_def, gnReducedModel_eval_eq, ← heq_r, lsObjective_def,
      sub_self, abs_zero, hκef, one_mul]; exact sq_nonneg _, ?_⟩
    have hg_eq : (traj 0).Q.transpose.toEuclideanLin
          (gradient (lsObjective r) ((traj 0).x + (traj 0).Q.toEuclideanLin s)) =
        ((traj 0).model r).gradHat + ((traj 0).model r).hessHat.toEuclideanLin s := by
      rw [gradient_lsObjective (hasFDerivAt_id _) 1 (by ext v i; simp [Matrix.toEuclideanLin]),
        RSDFOGNState.model_def, gnReducedModel_gradHat_add_hessHat, ← heq_r, hJ0]
      simp [r, traj, Matrix.toEuclideanLin]
    rw [hg_eq, sub_self, norm_zero, hκeg, one_mul]; exact (hΔ_pos 0).le
  exact (hbad.2.2.2 0).not_isQFullyLinear_of_checkModel_succ (by simp [traj]) hfl0

/-- Non-vacuity positive witness on `ℝ²` with `p = 1 < n = 2` (`r = id` at `x₀ = 0`):
`IsSmoothResidual`, `IsRSDFOGNTrajectory`, and `IsRSDFOTrajectory` all hold jointly. -/
public theorem exists_isRSDFOGNTrajectory_witness :
    ∃ (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (traj : ℕ → RSDFOGNState 2 1),
      P.IsAdmissible ∧ IsSmoothResidual r x₀ P.Δmax 0 ∧ IsRSDFOGNTrajectory P r 2 x₀ traj ∧
        IsRSDFOTrajectory P (lsObjective r) x₀ (fun k ↦ (traj k).toRSDFOState r) := by
  let P := witnessGNParams; let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let Q0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hQ0_norm : ‖Q0‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Q0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  let Δseq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
  have hΔ_pos : ∀ k, 0 < Δseq k := fun k ↦ by dsimp [Δseq]; positivity
  let traj : ℕ → RSDFOGNState 2 1 := fun k ↦
    ⟨0, Δseq k, false, Q0, fun _ ↦ WithLp.toLp 2 (fun _ ↦ Δseq k), 0⟩
  have hp_all : ∀ k, IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ 2 := fun k ↦
    isPoisedInBall_fin1 hQ0_norm (hΔ_pos k)
  have hJ_all : ∀ k, (traj k).jacobian r = Q0 := fun k ↦
    (gnSubspaceJacobian_eq_of_interp r Q0 0 (traj k).sHatNodes (hp_all k).2.isUnit
      fun _ ↦ by simp [r, traj]).symm
  have htraj : IsRSDFOGNTrajectory P r 2 0 traj := ⟨rfl, by simp [traj, Δseq, P, witnessGNParams],
    rfl, fun k ↦ witness_crit_step hQ0_norm (hΔ_pos k)
      (by dsimp [Δseq, P, witnessGNParams]; rw [pow_succ]; ring) (hp_all k).2.isUnit (hJ_all k)
      (fun h ↦ absurd h Bool.false_ne_true)
      ⟨fun h ↦ absurd h Bool.false_ne_true, fun hnp ↦ absurd (hp_all k) hnp⟩⟩
  refine ⟨P, r, 0, traj, witnessGNParams_isAdmissible, isSmoothResidual_id, htraj, ?_⟩
  refine htraj.to_isRSDFOTrajectory_of_always_poised hp_all fun k _ s _ ↦ ?_
  have heq_r : r ((traj k).x + (traj k).Q.toEuclideanLin s) =
      r (traj k).x + ((traj k).jacobian r).toEuclideanLin s := by rw [hJ_all k]; simp [r, traj]
  have hκef : P.κef = 1 := rfl; have hκeg : P.κeg = 1 := rfl
  refine ⟨by rw [RSDFOGNState.model_def, gnReducedModel_eval_eq, ← heq_r, lsObjective_def,
    sub_self, abs_zero, hκef, one_mul]; exact sq_nonneg _, ?_⟩
  have hg_eq : (traj k).Q.transpose.toEuclideanLin
        (gradient (lsObjective r) ((traj k).x + (traj k).Q.toEuclideanLin s)) =
      ((traj k).model r).gradHat + ((traj k).model r).hessHat.toEuclideanLin s := by
    rw [gradient_lsObjective (hasFDerivAt_id _) 1 (by ext v i; simp [Matrix.toEuclideanLin]),
      RSDFOGNState.model_def, gnReducedModel_gradHat_add_hessHat, ← heq_r, hJ_all k]
    ext i; fin_cases i; simp [r, traj, Q0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [hg_eq, sub_self, norm_zero, hκeg, one_mul]; exact (hΔ_pos k).le
end Witnesses
end RSDFOGNAlgorithm

end Papers.arxiv_2102_12016
