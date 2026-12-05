module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.Defs

/-!
# L-BFGS and Eptctr Algorithm Definitions (`arXiv:2101.07055v1`)

Defines the safeguarded scaled memoryless L-BFGS update, local approximation models,
trust-region ratio, adaptive time-stepping parameters, and Algorithm 1 iteration (`eptctrSeq`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2101_07055

section LbfgsAndModelDefs
variable {n : Type*} [Fintype n]

/-- Matrix-free scaled memoryless L-BFGS search direction applied to `pg`. -/
noncomputable def lbfgsDirection (θ : ℝ) (s y pg : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
    -pg + (⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ) • y + (⟪y, pg⟫_ℝ / ⟪y, s⟫_ℝ) • s
      - (2 * ‖y‖ ^ 2 * ⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ ^ 2) • s
  else -pg

theorem lbfgsDirection_def (θ : ℝ) (s y pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ s y pg =
      if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
        -pg + (⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ) • y + (⟪y, pg⟫_ℝ / ⟪y, s⟫_ℝ) • s
          - (2 * ‖y‖ ^ 2 * ⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ ^ 2) • s
      else -pg := rfl

@[simp] theorem lbfgsDirection_zero_right (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    lbfgsDirection θ s y 0 = 0 := by simp [lbfgsDirection]

@[simp] theorem lbfgsDirection_zero_left (θ : ℝ) (y pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ 0 y pg = -pg := by simp [lbfgsDirection]

/-- Simplified linear-step approximation model `m_k(s)`. -/
noncomputable def eptctrLinearModel (dt : ℝ) (g s : EuclideanSpace ℝ n) : ℝ :=
  ((1 + (1 / 2) * dt) / (1 + dt)) * ⟪g, s⟫_ℝ

theorem eptctrLinearModel_def (dt : ℝ) (g s : EuclideanSpace ℝ n) :
    eptctrLinearModel dt g s = ((1 + (1 / 2) * dt) / (1 + dt)) * ⟪g, s⟫_ℝ := rfl

@[simp] theorem eptctrLinearModel_zero_right (dt : ℝ) (g : EuclideanSpace ℝ n) :
    eptctrLinearModel dt g 0 = 0 := by simp [eptctrLinearModel]

@[simp] theorem eptctrLinearModel_zero_left (dt : ℝ) (s : EuclideanSpace ℝ n) :
    eptctrLinearModel dt 0 s = 0 := by simp [eptctrLinearModel]

/-- Trust-region ratio `ρ_k = (f(x_k) - f(x_{k+1})) / (m_k(0) - m_k(s_k))`. -/
noncomputable def eptctrRatio (fx fxTrial dt : ℝ) (g s : EuclideanSpace ℝ n) : ℝ :=
  (fx - fxTrial) / (eptctrLinearModel dt g 0 - eptctrLinearModel dt g s)

theorem eptctrRatio_def (fx fxTrial dt : ℝ) (g s : EuclideanSpace ℝ n) :
    eptctrRatio fx fxTrial dt g s =
      (fx - fxTrial) / (eptctrLinearModel dt g 0 - eptctrLinearModel dt g s) := rfl

variable [DecidableEq n]

/-- Scaled memoryless L-BFGS inverse-Hessian approximation matrix. -/
noncomputable def lbfgsMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
    1 - (1 / ⟪y, s⟫_ℝ) • (Matrix.vecMulVec y.ofLp s.ofLp + Matrix.vecMulVec s.ofLp y.ofLp)
      + (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp
  else 1

theorem lbfgsMatrix_def (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    lbfgsMatrix θ s y =
      if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
        1 - (1 / ⟪y, s⟫_ℝ) • (Matrix.vecMulVec y.ofLp s.ofLp + Matrix.vecMulVec s.ofLp y.ofLp)
          + (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp
      else 1 := rfl

@[simp] theorem lbfgsMatrix_zero_left (θ : ℝ) (y : EuclideanSpace ℝ n) :
    lbfgsMatrix θ 0 y = 1 := by simp [lbfgsMatrix]

/-- Closed-form Sherman–Morrison–Woodbury inverse of `lbfgsMatrix θ s y`. -/
noncomputable def lbfgsInvMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
    1 - (1 / ‖s‖ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp
      + (1 / ‖y‖ ^ 2) • Matrix.vecMulVec y.ofLp y.ofLp
  else 1

theorem lbfgsInvMatrix_def (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    lbfgsInvMatrix θ s y =
      if θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| then
        1 - (1 / ‖s‖ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp
          + (1 / ‖y‖ ^ 2) • Matrix.vecMulVec y.ofLp y.ofLp
      else 1 := rfl

@[simp] theorem lbfgsInvMatrix_zero_left (θ : ℝ) (y : EuclideanSpace ℝ n) :
    lbfgsInvMatrix θ 0 y = 1 := by simp [lbfgsInvMatrix]

/-- Local quadratic approximation model around `x_k`. -/
noncomputable def eptctrQuadModel (fx : ℝ) (g : EuclideanSpace ℝ n) (Hinv : Matrix n n ℝ)
    (s : EuclideanSpace ℝ n) : ℝ :=
  fx + ⟪s, g⟫_ℝ + (1 / 2) * ⟪s, Hinv.toEuclideanLin s⟫_ℝ

theorem eptctrQuadModel_def (fx : ℝ) (g : EuclideanSpace ℝ n) (Hinv : Matrix n n ℝ)
    (s : EuclideanSpace ℝ n) :
    eptctrQuadModel fx g Hinv s = fx + ⟪s, g⟫_ℝ + (1 / 2) * ⟪s, Hinv.toEuclideanLin s⟫_ℝ := rfl

@[simp] theorem eptctrQuadModel_zero (fx : ℝ) (g : EuclideanSpace ℝ n) (Hinv : Matrix n n ℝ) :
    eptctrQuadModel fx g Hinv 0 = fx := by simp [eptctrQuadModel]

end LbfgsAndModelDefs

/-- Default parameter configuration of the Eptctr method (`Algorithm 1`). -/
noncomputable def EptctrParams.default : EptctrParams where
  ηa := 1 / 10 ^ 6; η₁ := 1 / 4; γ₁ := 2; η₂ := 3 / 4; γ₂ := 1 / 2; θ := 1 / 10 ^ 6; dt₀ := 1 / 100

theorem EptctrParams.default_def :
    EptctrParams.default =
      { ηa := 1 / 10 ^ 6, η₁ := 1 / 4, γ₁ := 2, η₂ := 3 / 4, γ₂ := 1 / 2,
        θ := 1 / 10 ^ 6, dt₀ := 1 / 100 } := rfl

@[simp] theorem EptctrParams.default_ηa : EptctrParams.default.ηa = 1 / 10 ^ 6 := rfl
@[simp] theorem EptctrParams.default_η₁ : EptctrParams.default.η₁ = 1 / 4 := rfl
@[simp] theorem EptctrParams.default_γ₁ : EptctrParams.default.γ₁ = 2 := rfl
@[simp] theorem EptctrParams.default_η₂ : EptctrParams.default.η₂ = 3 / 4 := rfl
@[simp] theorem EptctrParams.default_γ₂ : EptctrParams.default.γ₂ = 1 / 2 := rfl
@[simp] theorem EptctrParams.default_θ : EptctrParams.default.θ = 1 / 10 ^ 6 := rfl
@[simp] theorem EptctrParams.default_dt₀ : EptctrParams.default.dt₀ = 1 / 100 := rfl

/-- Admissibility conditions on `EptctrParams`. -/
def EptctrParams.IsAdmissible (p : EptctrParams) : Prop :=
  0 < p.θ ∧ 0 < p.dt₀ ∧ 0 < p.ηa ∧ 0 < p.η₁ ∧ p.η₁ < p.η₂ ∧ p.η₂ < 1 ∧
    p.ηa ≤ 1 - p.η₂ ∧ 1 < p.γ₁ ∧ 0 < p.γ₂ ∧ p.γ₂ < 1

theorem EptctrParams.isAdmissible_def (p : EptctrParams) :
    p.IsAdmissible =
      (0 < p.θ ∧ 0 < p.dt₀ ∧ 0 < p.ηa ∧ 0 < p.η₁ ∧ p.η₁ < p.η₂ ∧ p.η₂ < 1 ∧
        p.ηa ≤ 1 - p.η₂ ∧ 1 < p.γ₁ ∧ 0 < p.γ₂ ∧ p.γ₂ < 1) := rfl

@[simp] theorem EptctrParams.isAdmissible_iff {p : EptctrParams} :
    p.IsAdmissible ↔
      0 < p.θ ∧ 0 < p.dt₀ ∧ 0 < p.ηa ∧ 0 < p.η₁ ∧ p.η₁ < p.η₂ ∧ p.η₂ < 1 ∧
        p.ηa ≤ 1 - p.η₂ ∧ 1 < p.γ₁ ∧ 0 < p.γ₂ ∧ p.γ₂ < 1 := Iff.rfl

/-- Adaptive trust-region time-stepping update rule. -/
noncomputable def eptctrNextDt (p : EptctrParams) (ρ dt : ℝ) : ℝ :=
  if |1 - ρ| ≤ p.η₁ then p.γ₁ * dt else if |1 - ρ| < p.η₂ then dt else p.γ₂ * dt

theorem eptctrNextDt_def (p : EptctrParams) (ρ dt : ℝ) :
    eptctrNextDt p ρ dt =
      if |1 - ρ| ≤ p.η₁ then p.γ₁ * dt else if |1 - ρ| < p.η₂ then dt else p.γ₂ * dt := rfl

section EptctrIterationDefs
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Initial state of the Eptctr algorithm after orthogonal feasibility preprocessing (`x_0^F`). -/
noncomputable def eptctrInitState (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) : EptctrState n where
  x := feasibleInit A b x₀; dt := p.dt₀; s := 0; y := 0

theorem eptctrInitState_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (p : EptctrParams)
    (x₀ : EuclideanSpace ℝ n) :
    eptctrInitState A b p x₀ = { x := feasibleInit A b x₀, dt := p.dt₀, s := 0, y := 0 } := rfl

@[simp] theorem eptctrInitState_x (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) :
    (eptctrInitState A b p x₀).x = feasibleInit A b x₀ := rfl

@[simp] theorem eptctrInitState_dt (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) : (eptctrInitState A b p x₀).dt = p.dt₀ := rfl

@[simp] theorem eptctrInitState_s (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) : (eptctrInitState A b p x₀).s = 0 := rfl

@[simp] theorem eptctrInitState_y (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) : (eptctrInitState A b p x₀).y = 0 := rfl

/-- Single iteration map of the matrix-free Eptctr method (`Algorithm 1`), retaining `(st.s, st.y)`
when a trial step is rejected (`ρ ≤ p.ηa`). -/
noncomputable def eptctrStep (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (p : EptctrParams) (st : EptctrState n) : EptctrState n :=
  let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
  if pg = 0 then st
  else
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    let xTrial := st.x + sTrial
    let ρ := eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x) sTrial
    let dt' := eptctrNextDt p ρ st.dt
    if ρ ≤ p.ηa then { x := st.x, dt := dt', s := st.s, y := st.y }
    else
      let pg' := (projMatrix A).toEuclideanLin (gradient f xTrial)
      { x := xTrial, dt := dt', s := xTrial - st.x, y := pg' - pg }

theorem eptctrStep_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (p : EptctrParams) (st : EptctrState n) :
    eptctrStep f A p st =
      let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
      if pg = 0 then st
      else
        let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
        let xTrial := st.x + sTrial
        let ρ := eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x) sTrial
        let dt' := eptctrNextDt p ρ st.dt
        if ρ ≤ p.ηa then { x := st.x, dt := dt', s := st.s, y := st.y }
        else
          let pg' := (projMatrix A).toEuclideanLin (gradient f xTrial)
          { x := xTrial, dt := dt', s := xTrial - st.x, y := pg' - pg } := rfl

/-- State trajectory `k ↦ (eptctrStep f A p)^[k] (eptctrInitState A b p x₀)` of `Algorithm 1`. -/
noncomputable def eptctrIter (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    EptctrState n :=
  (eptctrStep f A p)^[k] (eptctrInitState A b p x₀)

theorem eptctrIter_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    eptctrIter f A b p x₀ k = (eptctrStep f A p)^[k] (eptctrInitState A b p x₀) := rfl

@[simp] theorem eptctrIter_zero (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) :
    eptctrIter f A b p x₀ 0 = eptctrInitState A b p x₀ := rfl

@[simp] theorem eptctrIter_succ (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    eptctrIter f A b p x₀ (k + 1) = eptctrStep f A p (eptctrIter f A b p x₀ k) :=
  Function.iterate_succ_apply' (eptctrStep f A p) k (eptctrInitState A b p x₀)

/-- Primal iterate sequence `x_k = (eptctrIter f A b p x₀ k).x` generated by `Algorithm 1`. -/
noncomputable def eptctrSeq (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (eptctrIter f A b p x₀ k).x

theorem eptctrSeq_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    eptctrSeq f A b p x₀ k = (eptctrIter f A b p x₀ k).x := rfl

@[simp] theorem eptctrSeq_zero (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) :
    eptctrSeq f A b p x₀ 0 = feasibleInit A b x₀ := rfl

theorem eptctrSeq_succ (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : EptctrParams) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    eptctrSeq f A b p x₀ (k + 1) = (eptctrStep f A p (eptctrIter f A b p x₀ k)).x := by
  rw [eptctrSeq_def, eptctrIter_succ]

end EptctrIterationDefs

end Papers.arxiv_2101_07055
