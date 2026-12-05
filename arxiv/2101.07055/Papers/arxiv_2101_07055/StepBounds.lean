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

public import Papers.arxiv_2101_07055.GradientFlowQR
public import Papers.arxiv_2101_07055.QuasiNewtonBounds

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Eptctr Model Reduction, Iteration Invariants, and Step-Size Lower Bounds

Formalizes the quadratic-to-linear model bridge, admissibility of default parameters, adaptive
time-step properties, step-case lemmas, model reduction lower bounds, primal feasibility and
objective monotonicity invariants, Lipschitz secant bounds, exit-time segment bootstrap, ratio
accuracy bound, and uniform positive time-step lower bounds for Algorithm 1 of Xin-long Luo,
Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with L-BFGS updating formulas for
linearly constrained optimization problems"* (`arXiv:2101.07055v1`).
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2101_07055

/-! ### Section 2.5: Unconstrained Model Bridge and Adaptive Time-Stepping Properties -/

section UnconstrainedModelBridge
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_mul_apply_sq (M N : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M N).symm

private lemma toEuclideanLin_one_apply_sq (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

/-- Exact unconstrained reduction from the quadratic model increment to `eptctrLinearModel`:
when `IsUnit Hk`, `1 + dt ≠ 0`, and `s = -(dt / (1 + dt)) • Hk.toEuclideanLin g`, the quadratic
model change `eptctrQuadModel fx g Hk⁻¹ s - eptctrQuadModel fx g Hk⁻¹ 0` equals
`eptctrLinearModel dt g s`. -/
theorem eptctrQuadModel_sub_zero_eq_eptctrLinearModel (fx : ℝ) (g : EuclideanSpace ℝ n)
    {Hk : Matrix n n ℝ} {dt : ℝ} {s : EuclideanSpace ℝ n}
    (hUnit : IsUnit Hk) (hdt : 1 + dt ≠ 0) (hs : s = -(dt / (1 + dt)) • Hk.toEuclideanLin g) :
    eptctrQuadModel fx g Hk⁻¹ s - eptctrQuadModel fx g Hk⁻¹ 0 = eptctrLinearModel dt g s := by
  have hdet : IsUnit Hk.det := (Matrix.isUnit_iff_isUnit_det Hk).mp hUnit
  have hinv_s : Hk⁻¹.toEuclideanLin s = -(dt / (1 + dt)) • g := by
    rw [hs, map_smul, ← toEuclideanLin_mul_apply_sq, Hk.nonsing_inv_mul hdet,
      toEuclideanLin_one_apply_sq]
  rw [eptctrQuadModel_zero, eptctrQuadModel_def, eptctrLinearModel_def, hinv_s,
    inner_smul_right, real_inner_comm s g]; field_simp [hdt]; ring

end UnconstrainedModelBridge

/-- The default parameter configuration `EptctrParams.default` satisfies `IsAdmissible`. -/
theorem EptctrParams.isAdmissible_default : EptctrParams.default.IsAdmissible := by
  rw [EptctrParams.isAdmissible_iff]; norm_num

namespace EptctrParams.IsAdmissible
variable {p : EptctrParams}

theorem θ_pos (hp : p.IsAdmissible) : 0 < p.θ := hp.1
theorem dt₀_pos (hp : p.IsAdmissible) : 0 < p.dt₀ := hp.2.1
theorem ηa_pos (hp : p.IsAdmissible) : 0 < p.ηa := hp.2.2.1
theorem η₁_pos (hp : p.IsAdmissible) : 0 < p.η₁ := hp.2.2.2.1
theorem η₁_lt_η₂ (hp : p.IsAdmissible) : p.η₁ < p.η₂ := hp.2.2.2.2.1
theorem η₂_lt_one (hp : p.IsAdmissible) : p.η₂ < 1 := hp.2.2.2.2.2.1
theorem ηa_le_one_sub_η₂ (hp : p.IsAdmissible) : p.ηa ≤ 1 - p.η₂ := hp.2.2.2.2.2.2.1
theorem one_lt_γ₁ (hp : p.IsAdmissible) : 1 < p.γ₁ := hp.2.2.2.2.2.2.2.1
theorem γ₂_pos (hp : p.IsAdmissible) : 0 < p.γ₂ := hp.2.2.2.2.2.2.2.2.1
theorem γ₂_lt_one (hp : p.IsAdmissible) : p.γ₂ < 1 := hp.2.2.2.2.2.2.2.2.2

end EptctrParams.IsAdmissible

/-- When `|ρ - 1| ≤ p.η₁`, `eptctrNextDt` expands the time-step to `p.γ₁ * dt`. -/
theorem eptctrNextDt_of_abs_sub_le {p : EptctrParams} {ρ : ℝ} (h : |ρ - 1| ≤ p.η₁) (dt : ℝ) :
    eptctrNextDt p ρ dt = p.γ₁ * dt := by
  have h' : |1 - ρ| ≤ p.η₁ := by rwa [abs_sub_comm]
  simp only [eptctrNextDt_def, h', ↓reduceIte]

/-- Under `p.IsAdmissible`, any ratio satisfying `|ρ - 1| ≤ p.η₁` strictly exceeds `p.ηa`. -/
theorem eta_lt_of_abs_sub_le {p : EptctrParams} (hp : p.IsAdmissible) {ρ : ℝ}
    (h : |ρ - 1| ≤ p.η₁) : p.ηa < ρ := by
  have h1 : 1 - ρ ≤ p.η₁ := (le_abs_self (1 - ρ)).trans (by rwa [abs_sub_comm])
  linarith [hp.η₁_lt_η₂, hp.ηa_le_one_sub_η₂]

/-- Under `p.IsAdmissible`, any rejected ratio `ρ ≤ p.ηa` satisfies `p.η₂ ≤ |1 - ρ|`. -/
theorem eta2_le_abs_sub_of_le_eta {p : EptctrParams} (hp : p.IsAdmissible) {ρ : ℝ}
    (h : ρ ≤ p.ηa) : p.η₂ ≤ |1 - ρ| :=
  (by linarith [hp.ηa_le_one_sub_η₂] : p.η₂ ≤ 1 - ρ).trans (le_abs_self _)

/-- Under `p.IsAdmissible`, any rejected step (`ρ ≤ p.ηa`) contracts the time-step to
`p.γ₂ * dt`. -/
theorem eptctrNextDt_of_le_eta {p : EptctrParams} (hp : p.IsAdmissible) {ρ : ℝ}
    (h : ρ ≤ p.ηa) (dt : ℝ) : eptctrNextDt p ρ dt = p.γ₂ * dt := by
  have h2 := eta2_le_abs_sub_of_le_eta hp h
  simp only [eptctrNextDt_def, not_le.mpr (hp.η₁_lt_η₂.trans_le h2), not_lt.mpr h2, ↓reduceIte]

/-- Under `p.IsAdmissible`, `eptctrNextDt` preserves strict positivity of `dt`. -/
theorem eptctrNextDt_pos {p : EptctrParams} (hp : p.IsAdmissible) (ρ : ℝ) {dt : ℝ}
    (hdt : 0 < dt) : 0 < eptctrNextDt p ρ dt := by
  rw [eptctrNextDt_def]; split_ifs
  exacts [mul_pos (zero_lt_one.trans hp.one_lt_γ₁) hdt, hdt, mul_pos hp.γ₂_pos hdt]

/-- Under `p.IsAdmissible` and `0 ≤ dt`, `eptctrNextDt p ρ dt` is always at least `p.γ₂ * dt`. -/
theorem eptctrNextDt_ge_gamma2_mul {p : EptctrParams} (hp : p.IsAdmissible) (ρ : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) : p.γ₂ * dt ≤ eptctrNextDt p ρ dt := by
  rw [eptctrNextDt_def]; split_ifs
  · exact mul_le_mul_of_nonneg_right (hp.γ₂_lt_one.le.trans hp.one_lt_γ₁.le) hdt
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.γ₂_lt_one.le hdt
  · exact le_rfl

section AlgorithmStepLemmas
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- When `(projMatrix A).toEuclideanLin (gradient f st.x) = 0`, `eptctrStep` fixes `st`. -/
theorem eptctrStep_of_projGrad_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (p : EptctrParams) {st : EptctrState n}
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) = 0) :
    eptctrStep f A p st = st := by simp only [eptctrStep_def, hpg, ↓reduceIte]

/-- Unfolding of `eptctrStep` on a rejected trial step (`ρ ≤ p.ηa`). -/
theorem eptctrStep_of_reject {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {p : EptctrParams} {st : EptctrState n}
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) ≠ 0)
    (hρ : eptctrRatio (f st.x) (f (st.x + (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y
        ((projMatrix A).toEuclideanLin (gradient f st.x)))) st.dt (gradient f st.x)
      ((st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y
        ((projMatrix A).toEuclideanLin (gradient f st.x))) ≤ p.ηa) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    eptctrStep f A p st =
      { x := st.x,
        dt := eptctrNextDt p
          (eptctrRatio (f st.x) (f (st.x + sTrial)) st.dt (gradient f st.x) sTrial) st.dt,
        s := st.s, y := st.y } := by
  dsimp only at hρ ⊢; rw [eptctrStep_def]; simp only [hpg, hρ, ↓reduceIte]

/-- Unfolding of `eptctrStep` on an accepted trial step (`¬ ρ ≤ p.ηa`). -/
theorem eptctrStep_of_accept {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {p : EptctrParams} {st : EptctrState n}
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) ≠ 0)
    (hρ : ¬ eptctrRatio (f st.x) (f (st.x + (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y
        ((projMatrix A).toEuclideanLin (gradient f st.x)))) st.dt (gradient f st.x)
      ((st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y
        ((projMatrix A).toEuclideanLin (gradient f st.x))) ≤ p.ηa) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let xTrial := st.x + (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    eptctrStep f A p st =
      { x := xTrial,
        dt := eptctrNextDt p
          (eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x) (xTrial - st.x)) st.dt,
        s := xTrial - st.x,
        y := (projMatrix A).toEuclideanLin (gradient f xTrial) - pg } := by
  have hs : ∀ a b : EuclideanSpace ℝ n, a + b - a = b := fun a b ↦ add_sub_cancel_left a b
  dsimp only at hρ ⊢; rw [eptctrStep_def]; simp only [hpg, hρ, ↓reduceIte, hs]

/-- Time-step update formula for `(eptctrStep f A p st).dt` when the projected gradient is nonzero.
-/
theorem eptctrStep_dt_of_ne_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {p : EptctrParams} {st : EptctrState n}
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) ≠ 0) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    (eptctrStep f A p st).dt = eptctrNextDt p
      (eptctrRatio (f st.x) (f (st.x + sTrial)) st.dt (gradient f st.x) sTrial) st.dt := by
  rw [eptctrStep_def]; dsimp only; split_ifs <;> simp_all

end AlgorithmStepLemmas

/-! ### Section 3: Constrained Level Set, Model Reduction, and Iteration Invariants -/

section ConstrainedLevelSet
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Any feasible reference point `x₀ ∈ linearFeasibleSet A b` belongs to
`constrainedLevelSet f A b x₀`. -/
theorem self_mem_constrainedLevelSet_of_mem (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ linearFeasibleSet A b) :
    x₀ ∈ constrainedLevelSet f A b x₀ := ⟨le_rfl, hx₀⟩

end ConstrainedLevelSet

section ModelReductionAndInvariants
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Matrix-free trial-step equivalence: when `(projMatrix A).toEuclideanLin` fixes `s` and `y` and
`A` has full row rank, `(dt / (1 + dt)) • lbfgsDirection θ s y (P ∇f(x_k))` coincides with
`explicitContStep f A (lbfgsMatrix θ s y) dt x_k`. -/
theorem smul_lbfgsDirection_eq_explicitContStep {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (θ dt : ℝ) {s y : EuclideanSpace ℝ n}
    (hs : (projMatrix A).toEuclideanLin s = s) (hy : (projMatrix A).toEuclideanLin y = y)
    (xk : EuclideanSpace ℝ n) :
    (dt / (1 + dt)) • lbfgsDirection θ s y ((projMatrix A).toEuclideanLin (gradient f xk)) =
      explicitContStep f A (lbfgsMatrix θ s y) dt xk := by
  rw [explicitContStep_def, neg_smul, ← smul_neg,
    neg_toEuclideanLin_mul_lbfgsMatrix_eq θ hs hy
      (toEuclideanLin_projMatrix_idem hA (gradient f xk))]

/-- Predicted reduction lower bound for the explicit continuation step with L-BFGS scaling: under
full row rank `A.rank = Fintype.card m`, `0 ≤ dt`, and `0 < θ`, the linear model reduction along
`s_k = explicitContStep f A (lbfgsMatrix θ s y) dt x_k` is bounded below by
`(dt / (4 * (1 + dt))) * ‖(projMatrix A).toEuclideanLin (gradient f x_k)‖ ^ 2`. -/
theorem modelReduction_explicitContStep_ge {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) {dt θ : ℝ} (hdt : 0 ≤ dt) (hθ : 0 < θ)
    (s y xk : EuclideanSpace ℝ n) :
    let pg := (projMatrix A).toEuclideanLin (gradient f xk)
    let sk := explicitContStep f A (lbfgsMatrix θ s y) dt xk
    (dt / (4 * (1 + dt))) * ‖pg‖ ^ 2 ≤
      eptctrLinearModel dt (gradient f xk) 0 - eptctrLinearModel dt (gradient f xk) sk := by
  intro pg sk; have h1dt : 0 < 1 + dt := by linarith
  have hPsk := toEuclideanLin_projMatrix_explicitContStep (f := f) (lbfgsMatrix θ s y) dt xk hA
  have hinner : -⟪gradient f xk, sk⟫_ℝ =
      (dt / (1 + dt)) * ⟪pg, (lbfgsMatrix θ s y).toEuclideanLin pg⟫_ℝ := by
    have hPsk' : (projMatrix A).toEuclideanLin sk = sk := hPsk
    conv_lhs => rw [← hPsk', ← inner_projMatrix_toEuclideanLin_left hA]
    change -⟪pg, explicitContStep f A (lbfgsMatrix θ s y) dt xk⟫_ℝ = _
    rw [explicitContStep_def, toEuclideanLin_mul_apply_sq, inner_smul_right,
      ← inner_projMatrix_toEuclideanLin_left hA, toEuclideanLin_projMatrix_idem hA]; ring
  have hstep : (dt / (2 * (1 + dt))) * ‖pg‖ ^ 2 ≤ -⟪gradient f xk, sk⟫_ℝ := by
    rw [hinner, show dt / (2 * (1 + dt)) * ‖pg‖ ^ 2 =
      (dt / (1 + dt)) * ((1 / 2) * ‖pg‖ ^ 2) by field_simp [h1dt.ne']]
    exact mul_le_mul_of_nonneg_left (half_mul_norm_sq_le_inner_lbfgsMatrix hθ s y pg)
      (div_nonneg hdt h1dt.le)
  have hnn : 0 ≤ -⟪gradient f xk, sk⟫_ℝ :=
    (mul_nonneg (div_nonneg hdt (by positivity)) (sq_nonneg ‖pg‖)).trans hstep
  rw [eptctrLinearModel_zero_right, zero_sub, eptctrLinearModel_def, ← mul_neg]
  calc (dt / (4 * (1 + dt))) * ‖pg‖ ^ 2
      = (1 / 2) * ((dt / (2 * (1 + dt))) * ‖pg‖ ^ 2) := by field_simp [h1dt.ne']; ring
    _ ≤ (1 / 2) * (-⟪gradient f xk, sk⟫_ℝ) := mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ ≤ ((1 + (1 / 2) * dt) / (1 + dt)) * (-⟪gradient f xk, sk⟫_ℝ) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ h1dt).mpr (by linarith)) hnn

/-- Predicted reduction lower bound for the matrix-free L-BFGS trial step when `(projMatrix A)`
fixes `s` and `y`. -/
theorem modelReduction_lbfgsDirection_ge {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) {dt θ : ℝ} (hdt : 0 ≤ dt) (hθ : 0 < θ)
    {s y : EuclideanSpace ℝ n} (hs : (projMatrix A).toEuclideanLin s = s)
    (hy : (projMatrix A).toEuclideanLin y = y) (xk : EuclideanSpace ℝ n) :
    let pg := (projMatrix A).toEuclideanLin (gradient f xk)
    let sk := (dt / (1 + dt)) • lbfgsDirection θ s y pg
    (dt / (4 * (1 + dt))) * ‖pg‖ ^ 2 ≤
      eptctrLinearModel dt (gradient f xk) 0 - eptctrLinearModel dt (gradient f xk) sk := by
  dsimp only; rw [smul_lbfgsDirection_eq_explicitContStep hA θ dt hs hy xk]
  exact modelReduction_explicitContStep_ge hA hdt hθ s y xk

/-- Under `p.IsAdmissible`, every Eptctr state has strictly positive time-step `0 < st_k.dt`. -/
theorem eptctrIter_dt_pos (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {p : EptctrParams} (hp : p.IsAdmissible)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) : 0 < (eptctrIter f A b p x₀ k).dt := by
  induction k with
  | zero => exact hp.dt₀_pos
  | succ k ih =>
    rw [eptctrIter_succ]
    by_cases hpg : (projMatrix A).toEuclideanLin (gradient f (eptctrIter f A b p x₀ k).x) = 0
    · rw [eptctrStep_of_projGrad_eq_zero p hpg]; exact ih
    · rw [eptctrStep_dt_of_ne_zero hpg]; exact eptctrNextDt_pos hp _ ih

/-- Under full row rank, `(projMatrix A).toEuclideanLin` fixes both `st_k.s` and `st_k.y` at every
iteration `k : ℕ`. -/
theorem projMatrix_eptctrIter_s_and_y (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) (p : EptctrParams)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    (projMatrix A).toEuclideanLin (eptctrIter f A b p x₀ k).s = (eptctrIter f A b p x₀ k).s ∧
      (projMatrix A).toEuclideanLin (eptctrIter f A b p x₀ k).y = (eptctrIter f A b p x₀ k).y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eptctrIter_succ, eptctrStep_def]; dsimp only; split_ifs with hpg hρ
    · exact ih
    · exact ih
    · exact ⟨by rw [add_sub_cancel_left, map_smul,
          proj_lbfgsDirection_eq p.θ ih.1 ih.2 (toEuclideanLin_projMatrix_idem hA _)],
        by rw [map_sub, toEuclideanLin_projMatrix_idem hA, toEuclideanLin_projMatrix_idem hA]⟩

/-- Under full row rank, `(projMatrix A).toEuclideanLin` fixes `(eptctrIter f A b p x₀ k).s`. -/
theorem projMatrix_eptctrIter_s (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) (p : EptctrParams)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    (projMatrix A).toEuclideanLin (eptctrIter f A b p x₀ k).s = (eptctrIter f A b p x₀ k).s :=
  (projMatrix_eptctrIter_s_and_y f hA b p x₀ k).1

/-- Under full row rank, `(projMatrix A).toEuclideanLin` fixes `(eptctrIter f A b p x₀ k).y`. -/
theorem projMatrix_eptctrIter_y (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) (p : EptctrParams)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    (projMatrix A).toEuclideanLin (eptctrIter f A b p x₀ k).y = (eptctrIter f A b p x₀ k).y :=
  (projMatrix_eptctrIter_s_and_y f hA b p x₀ k).2

/-- Sequence-level predicted reduction lower bound along `eptctrIter` at iteration `k : ℕ`. -/
theorem modelReduction_eptctrIter_ge (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) {p : EptctrParams}
    (hp : p.IsAdmissible) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    let st := eptctrIter f A b p x₀ k
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    (st.dt / (4 * (1 + st.dt))) * ‖pg‖ ^ 2 ≤
      eptctrLinearModel st.dt (gradient f st.x) 0 -
        eptctrLinearModel st.dt (gradient f st.x) sTrial :=
  modelReduction_lbfgsDirection_ge hA (eptctrIter_dt_pos f A b hp x₀ k).le hp.θ_pos
    (projMatrix_eptctrIter_s f hA b p x₀ k) (projMatrix_eptctrIter_y f hA b p x₀ k)
    (eptctrIter f A b p x₀ k).x

/-- Under full row rank, every primal iterate `eptctrSeq f A b p x₀ k` satisfies `A x_k = b`. -/
theorem eptctrSeq_mem_linearFeasibleSet (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) (p : EptctrParams)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) : eptctrSeq f A b p x₀ k ∈ linearFeasibleSet A b := by
  induction k with
  | zero => exact feasibleInit_mem_linearFeasibleSet hA b x₀
  | succ k ih =>
    rw [eptctrSeq_succ, eptctrStep_def]; dsimp only; split_ifs with hpg hρ
    · exact ih
    · exact ih
    · set st := eptctrIter f A b p x₀ k
      have hd := proj_lbfgsDirection_eq p.θ (projMatrix_eptctrIter_s f hA b p x₀ k)
        (projMatrix_eptctrIter_y f hA b p x₀ k)
        (toEuclideanLin_projMatrix_idem hA (gradient f st.x))
      have hst : A.toEuclideanLin st.x = b := mem_linearFeasibleSet_iff.mp ih
      change A.toEuclideanLin (st.x + _) = b
      rw [map_add, hst, map_smul, ← hd, toEuclideanLin_mul_projMatrix_eq_zero hA, smul_zero,
        add_zero]

/-- Single-step objective monotonicity along `eptctrSeq`: under full row rank and `p.IsAdmissible`,
`f (eptctrSeq f A b p x₀ (k + 1)) ≤ f (eptctrSeq f A b p x₀ k)` for all `k : ℕ`. -/
theorem eptctrSeq_obj_antitone_succ (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) {p : EptctrParams}
    (hp : p.IsAdmissible) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    f (eptctrSeq f A b p x₀ (k + 1)) ≤ f (eptctrSeq f A b p x₀ k) := by
  rw [eptctrSeq_succ, eptctrSeq_def, eptctrStep_def]
  set st := eptctrIter f A b p x₀ k; set pg := (projMatrix A).toEuclideanLin (gradient f st.x)
  dsimp only; split_ifs with hpg hρ
  · exact le_rfl
  · exact le_rfl
  · set sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    have hdt := eptctrIter_dt_pos f A b hp x₀ k
    have hred_pos : 0 < eptctrLinearModel st.dt (gradient f st.x) 0 -
        eptctrLinearModel st.dt (gradient f st.x) sTrial :=
      (mul_pos (div_pos hdt (by linarith : (0 : ℝ) < 4 * (1 + st.dt)))
        (sq_pos_of_pos (norm_pos_iff.mpr hpg))).trans_le
        (modelReduction_eptctrIter_ge f hA b hp x₀ k)
    have hρ_gt := not_le.mp hρ; rw [eptctrRatio_def, lt_div_iff₀ hred_pos] at hρ_gt
    linarith [mul_pos hp.ηa_pos hred_pos]

/-- Objective sequence `k ↦ f (eptctrSeq f A b p x₀ k)` is `Antitone` under full row rank and
`p.IsAdmissible`. -/
theorem eptctrSeq_obj_antitone (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) {p : EptctrParams}
    (hp : p.IsAdmissible) (x₀ : EuclideanSpace ℝ n) :
    Antitone (fun k ↦ f (eptctrSeq f A b p x₀ k)) :=
  antitone_nat_of_succ_le (eptctrSeq_obj_antitone_succ f hA b hp x₀)

/-- Under full row rank and `p.IsAdmissible`, every iterate `eptctrSeq f A b p x₀ k` remains in the
constrained sublevel set `constrainedLevelSet f A b (feasibleInit A b x₀)`. -/
theorem eptctrSeq_mem_constrainedLevelSet (f : EuclideanSpace ℝ n → ℝ) {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (b : EuclideanSpace ℝ m) {p : EptctrParams}
    (hp : p.IsAdmissible) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    eptctrSeq f A b p x₀ k ∈ constrainedLevelSet f A b (feasibleInit A b x₀) :=
  ⟨eptctrSeq_obj_antitone f hA b hp x₀ (Nat.zero_le k),
    eptctrSeq_mem_linearFeasibleSet f hA b p x₀ k⟩

/-- Secant Lipschitz bound along `eptctrIter`: when `gradient f` is `Lc`-Lipschitz on
`constrainedLevelSet f A b (feasibleInit A b x₀)`, every iterate satisfies
`‖st_k.y‖ ≤ max Lc 0 * ‖st_k.s‖`. -/
theorem norm_eptctrIter_y_le {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) {b : EuclideanSpace ℝ m} {p : EptctrParams}
    (hp : p.IsAdmissible) {x₀ : EuclideanSpace ℝ n} {Lc : ℝ}
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) (k : ℕ) :
    ‖(eptctrIter f A b p x₀ k).y‖ ≤ max Lc 0 * ‖(eptctrIter f A b p x₀ k).s‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk := eptctrSeq_mem_constrainedLevelSet f hA b hp x₀ k
    have hms := eptctrSeq_mem_constrainedLevelSet f hA b hp x₀ (k + 1)
    set st := eptctrIter f A b p x₀ k
    by_cases hpg : (projMatrix A).toEuclideanLin (gradient f st.x) = 0
    · rw [eptctrIter_succ, eptctrStep_of_projGrad_eq_zero p hpg]; exact ih
    · set pg := (projMatrix A).toEuclideanLin (gradient f st.x)
      set xTrial := st.x + (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
      by_cases hρ : eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x)
          ((st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg) ≤ p.ηa
      · rw [eptctrIter_succ, eptctrStep_of_reject hpg hρ]; exact ih
      · rw [eptctrSeq_succ, eptctrStep_of_accept hpg hρ] at hms
        rw [eptctrIter_succ, eptctrStep_of_accept hpg hρ]
        calc ‖(projMatrix A).toEuclideanLin (gradient f xTrial) - pg‖
            = ‖(projMatrix A).toEuclideanLin (gradient f xTrial - gradient f st.x)‖ := by
              rw [map_sub]
          _ ≤ ‖gradient f xTrial - gradient f st.x‖ := norm_projMatrix_toEuclideanLin_le hA _
          _ ≤ Lc * ‖xTrial - st.x‖ := hLip xTrial hms st.x hmk
          _ ≤ max Lc 0 * ‖xTrial - st.x‖ :=
              mul_le_mul_of_nonneg_right (le_max_left Lc 0) (norm_nonneg _)

end ModelReductionAndInvariants

/-! ### Section 3: Segment Bootstrap and Time-Step Lower Bound -/

section ExitTimeAndDtLowerBound

private lemma le_of_hasDerivAt_nonpos {ψ ψ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt ψ (ψ' t) t)
    (hnonpos : ∀ t ∈ Set.Icc 0 T, ψ' t ≤ 0) : ψ T ≤ ψ 0 :=
  image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ ψ 0) (B' := fun _ ↦ 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (ψ 0))
    (fun t ht ↦ hnonpos t (Set.Ico_subset_Icc_self ht)) (Set.right_mem_Icc.mpr hT)

private lemma hasDerivAt_line_obj {n : Type*} [Fintype n] {f : EuclideanSpace ℝ n → ℝ}
    (hdf : Differentiable ℝ f) (x s : EuclideanSpace ℝ n) (t : ℝ) :
    HasDerivAt (fun τ ↦ f (x + τ • s)) ⟪gradient f (x + t • s), s⟫_ℝ t := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
    have hid := ((hasDerivAt_id t).smul_const s).const_add x; rwa [one_smul] at hid
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    (hasGradientAt_iff_hasFDerivAt.mp (hdf (x + t • s)).hasGradientAt).comp_hasDerivAt t hγ

private lemma quadratic_remainder_le_of_segment_mem {m n : Type*} [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {xref x s : EuclideanSpace ℝ n} {Lc : ℝ} {T : ℝ} (hdf : Differentiable ℝ f)
    (hLip : ∀ u ∈ constrainedLevelSet f A b xref, ∀ v ∈ constrainedLevelSet f A b xref,
      ‖gradient f u - gradient f v‖ ≤ Lc * ‖u - v‖)
    (hx : x ∈ constrainedLevelSet f A b xref) (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Set.Icc 0 T, x + t • s ∈ constrainedLevelSet f A b xref) :
    |f (x + T • s) - f x - T * ⟪gradient f x, s⟫_ℝ| ≤ (1 / 2) * max Lc 0 * T ^ 2 * ‖s‖ ^ 2 := by
  set L := max Lc 0
  have hdiff : ∀ t ∈ Set.Icc 0 T,
      |⟪gradient f (x + t • s) - gradient f x, s⟫_ℝ| ≤ L * t * ‖s‖ ^ 2 := fun t ht ↦ by
    have hts : ‖x + t • s - x‖ = t * ‖s‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc |⟪gradient f (x + t • s) - gradient f x, s⟫_ℝ|
        ≤ ‖gradient f (x + t • s) - gradient f x‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ ≤ (Lc * (t * ‖s‖)) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (hts ▸ hLip _ (hseg t ht) x hx) (norm_nonneg s)
      _ ≤ (L * (t * ‖s‖)) * ‖s‖ := by
          gcongr; exacts [mul_nonneg ht.1 (norm_nonneg s), le_max_left Lc 0]
      _ = L * t * ‖s‖ ^ 2 := by ring
  let q : ℝ → ℝ := fun t ↦ (1 / 2) * L * (t * t) * ‖s‖ ^ 2
  have hq : ∀ t : ℝ, HasDerivAt q (L * t * ‖s‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ * τ) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have h := (hsq.const_mul ((1 / 2) * L)).mul_const (‖s‖ ^ 2); convert h using 1; ring
  let dlin : ℝ → ℝ := fun t ↦ f (x + t • s) - f x - t * ⟪gradient f x, s⟫_ℝ
  have hd : ∀ t : ℝ, HasDerivAt dlin ⟪gradient f (x + t • s) - gradient f x, s⟫_ℝ t := fun t ↦ by
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, s⟫_ℝ) ⟪gradient f x, s⟫_ℝ t := by
      have hid := (hasDerivAt_id t).mul_const ⟪gradient f x, s⟫_ℝ; rwa [one_mul] at hid
    have hsub := ((hasDerivAt_line_obj hdf x s t).sub_const (f x)).sub h2
    rwa [← inner_sub_left] at hsub
  have hup := le_of_hasDerivAt_nonpos (ψ := fun t ↦ dlin t - q t) hT (fun t _ ↦ (hd t).sub (hq t))
    (fun t ht ↦ sub_nonpos.mpr ((le_abs_self _).trans (hdiff t ht)))
  have hlo := le_of_hasDerivAt_nonpos (ψ := fun t ↦ -dlin t - q t) hT
    (fun t _ ↦ (hd t).neg.sub (hq t))
    (fun t ht ↦ sub_nonpos.mpr ((neg_le_abs _).trans (hdiff t ht)))
  have h0 : dlin 0 = 0 ∧ q 0 = 0 := ⟨by simp [dlin], by simp [q]⟩
  have hqT : q T = (1 / 2) * L * T ^ 2 * ‖s‖ ^ 2 := by simp only [q, sq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma sTrial_bounds {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {p : EptctrParams} {st : EptctrState n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hdt_pos : 0 < st.dt)
    (hs_proj : (projMatrix A).toEuclideanLin st.s = st.s)
    (hy_proj : (projMatrix A).toEuclideanLin st.y = st.y)
    (hy_lip : ‖st.y‖ ≤ max Lc 0 * ‖st.s‖) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    (projMatrix A).toEuclideanLin sTrial = sTrial ∧
      ⟪gradient f st.x, sTrial⟫_ℝ ≤ -(st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 ∧
      ‖sTrial‖ ≤ (st.dt / (1 + st.dt)) * max 1 (2 * max Lc 0 ^ 2 / p.θ ^ 2) * ‖pg‖ := by
  intro pg sTrial; set d := lbfgsDirection p.θ st.s st.y pg
  have h1dt : 0 < 1 + st.dt := by linarith
  have hdiv : 0 < st.dt / (1 + st.dt) := div_pos hdt_pos h1dt
  have hps : (projMatrix A).toEuclideanLin sTrial = sTrial := by
    change (projMatrix A).toEuclideanLin ((st.dt / (1 + st.dt)) • d) = _
    rw [map_smul, proj_lbfgsDirection_eq p.θ hs_proj hy_proj (toEuclideanLin_projMatrix_idem hA _)]
  refine ⟨hps, ?_, ?_⟩
  · have heq : ⟪gradient f st.x, sTrial⟫_ℝ = (st.dt / (1 + st.dt)) * ⟪pg, d⟫_ℝ := by
      conv_lhs => rw [← hps, ← inner_projMatrix_toEuclideanLin_left hA]
      change ⟪pg, (st.dt / (1 + st.dt)) • d⟫_ℝ = _; rw [inner_smul_right]
    rw [heq, show -(st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 =
      (st.dt / (1 + st.dt)) * (-(1 / 2 : ℝ) * ‖pg‖ ^ 2) by field_simp [h1dt.ne']]
    exact mul_le_mul_of_nonneg_left (inner_lbfgsDirection_le_neg_half_norm_sq hp.θ_pos.le _ _ pg)
      hdiv.le
  · change ‖(st.dt / (1 + st.dt)) • d‖ ≤ _; rw [norm_smul, Real.norm_of_nonneg hdiv.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_lbfgsDirection_le hp.θ_pos hy_lip pg) hdiv.le

/-- Exit-time segment bootstrap: when `st.x ∈ S_f`, `pg ≠ 0`, and
`st.dt ≤ p.η₁ / (2 * L * M_H ^ 2 + 1 / 2)`, the entire trial line segment
`t ↦ st.x + t • sTrial` for `t ∈ [0, 1]` remains inside `S_f` without assuming convexity of `f`. -/
theorem eptctr_trial_segment_mem_constrainedLevelSet
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {p : EptctrParams} {xref : EuclideanSpace ℝ n} {st : EptctrState n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ u ∈ constrainedLevelSet f A b xref, ∀ v ∈ constrainedLevelSet f A b xref,
      ‖gradient f u - gradient f v‖ ≤ Lc * ‖u - v‖)
    (hx : st.x ∈ constrainedLevelSet f A b xref) (hdt_pos : 0 < st.dt)
    (hs_proj : (projMatrix A).toEuclideanLin st.s = st.s)
    (hy_proj : (projMatrix A).toEuclideanLin st.y = st.y)
    (hy_lip : ‖st.y‖ ≤ max Lc 0 * ‖st.s‖)
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) ≠ 0)
    (hdt_le : st.dt ≤
      p.η₁ / (2 * max Lc 0 * max 1 (2 * max Lc 0 ^ 2 / p.θ ^ 2) ^ 2 + 1 / 2)) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    ∀ t ∈ Set.Icc (0 : ℝ) 1, st.x + t • sTrial ∈ constrainedLevelSet f A b xref := by
  intro pg sTrial; set L := max Lc 0; set MH := max 1 (2 * L ^ 2 / p.θ ^ 2)
  have hdf := hf.differentiable one_ne_zero; have hL_nn : 0 ≤ L := le_max_right Lc 0
  have hMH_sq_nn : 0 ≤ MH ^ 2 := sq_nonneg MH; have h1dt : 0 < 1 + st.dt := by linarith
  have hLMH : L * MH ^ 2 * st.dt < 1 := by
    have := (le_div_iff₀' (by positivity : 0 < 2 * L * MH ^ 2 + 1 / 2)).mp hdt_le
    linarith [hp.η₁_lt_η₂.trans hp.η₂_lt_one, show 0 ≤ L * MH ^ 2 * st.dt by positivity]
  obtain ⟨hps, hinner_le, hnorm_sT⟩ := sTrial_bounds (f := f) hA hp hdt_pos hs_proj hy_proj hy_lip
  have hfeas : ∀ t : ℝ, st.x + t • sTrial ∈ linearFeasibleSet A b := fun t ↦ by
    have hs' : (projMatrix A).toEuclideanLin sTrial = sTrial := hps
    rw [mem_linearFeasibleSet_iff, map_add, mem_linearFeasibleSet_iff.mp hx.2, map_smul, ← hs',
      toEuclideanLin_mul_projMatrix_eq_zero hA, smul_zero, add_zero]
  have hpg_sq : 0 < ‖pg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpg)
  have hinner_neg : ⟪gradient f st.x, sTrial⟫_ℝ < 0 := by
    linarith [mul_pos (div_pos hdt_pos (by linarith : (0 : ℝ) < 2 * (1 + st.dt))) hpg_sq]
  let φ : ℝ → ℝ := fun t ↦ f (st.x + t • sTrial)
  have hφ_cont : Continuous φ :=
    hdf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f xref < φ t}
  suffices hE_empty : E = ∅ by
    intro t ht; refine ⟨?_, hfeas t⟩; by_contra! hgt
    exact Set.eq_empty_iff_forall_notMem.mp hE_empty t ⟨ht, hgt⟩
  by_contra hE_ne; replace hE_ne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hE_ne
  have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩; set t₁ := sInf E
  have ht₁_le : t₁ ≤ 1 := let ⟨t₀, ht₀⟩ := hE_ne; (csInf_le hE_bdd ht₀).trans ht₀.1.2
  have hφ0 : HasDerivAt φ ⟪gradient f st.x, sTrial⟫_ℝ 0 := by
    simpa only [φ, zero_smul, add_zero] using hasDerivAt_line_obj hdf st.x sTrial 0
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hφ0.tendsto_slope_zero.eventually (gt_mem_nhds hinner_neg))
  have ht₁_pos : 0 < t₁ := by
    refine hδ₀_pos.trans_le (le_csInf hE_ne fun t ht ↦ ?_); by_contra! hlt
    rcases eq_or_lt_of_le ht.1.1 with rfl | ht_pos
    · have : φ 0 = f st.x := by simp [φ]
      linarith [hx.1, ht.2]
    · have hsl := mul_lt_mul_of_pos_left (show t⁻¹ * (φ (0 + t) - φ 0) < 0 by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul] using hδ₀_ball
          ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact hlt,
            ht_pos.ne'⟩) ht_pos
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, zero_add] at hsl
      have hdiff : φ t - f st.x < 0 := by simpa only [φ, zero_smul, add_zero] using hsl
      linarith [hx.1, ht.2]
  have hIcc_le : Set.Icc 0 t₁ ⊆ {t : ℝ | φ t ≤ f xref} := by
    rw [← closure_Ico ht₁_pos.ne]
    exact closure_minimal (fun t ht ↦ by
      by_contra hgt
      exact notMem_of_lt_csInf ht.2 hE_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_le⟩, not_le.mp hgt⟩)
      (isClosed_le hφ_cont continuous_const)
  have ht₁_ge : f xref ≤ φ t₁ := closure_minimal (fun (_ : ℝ) (ht : _ ∈ E) ↦ ht.2.le)
    (isClosed_le continuous_const hφ_cont) (csInf_mem_closure hE_ne hE_bdd)
  have hrem := quadratic_remainder_le_of_segment_mem hdf hLip hx ht₁_pos.le
    fun t ht ↦ ⟨hIcc_le ht, hfeas t⟩
  have hdiv_t₁ : 0 ≤ ⟪gradient f st.x, sTrial⟫_ℝ + (1 / 2) * L * t₁ * ‖sTrial‖ ^ 2 :=
    nonneg_of_mul_nonneg_right (by have := (abs_le.mp hrem).2; nlinarith [hx.1]) ht₁_pos
  have ht₁_s : (1 / 2) * L * t₁ * ‖sTrial‖ ^ 2 ≤
      (1 / 2) * L * 1 * ((st.dt / (1 + st.dt)) * MH * ‖pg‖) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnorm_sT 2; gcongr
  have hcomb : 0 ≤ (st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 *
      (-1 + L * MH ^ 2 * (st.dt / (1 + st.dt))) := by
    rw [show (st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 * (-1 + L * MH ^ 2 * (st.dt / (1 + st.dt))) =
      -(st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 +
        (1 / 2) * L * 1 * ((st.dt / (1 + st.dt)) * MH * ‖pg‖) ^ 2 by field_simp [h1dt.ne']]
    linarith
  have hge_one : 1 ≤ L * MH ^ 2 * (st.dt / (1 + st.dt)) := by
    linarith [nonneg_of_mul_nonneg_right hcomb (mul_pos (div_pos hdt_pos (by linarith)) hpg_sq)]
  linarith [hge_one.trans (mul_le_mul_of_nonneg_left (div_le_self hdt_pos.le (by linarith))
    (by positivity))]

/-- Trust-region ratio accuracy bound: under the hypotheses of the segment bootstrap, the Eptctr
ratio `ρ` satisfies
`|ρ - 1| ≤ (2 * L * M_H ^ 2 + 1 / 2) * st.dt / (1 + (1 / 2) * st.dt) ≤ p.η₁`, so the trial step is
accepted and `eptctrNextDt` expands `st.dt` to `p.γ₁ * st.dt`. -/
theorem eptctr_abs_ratio_sub_one_le
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {p : EptctrParams} {xref : EuclideanSpace ℝ n} {st : EptctrState n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ u ∈ constrainedLevelSet f A b xref, ∀ v ∈ constrainedLevelSet f A b xref,
      ‖gradient f u - gradient f v‖ ≤ Lc * ‖u - v‖)
    (hx : st.x ∈ constrainedLevelSet f A b xref) (hdt_pos : 0 < st.dt)
    (hs_proj : (projMatrix A).toEuclideanLin st.s = st.s)
    (hy_proj : (projMatrix A).toEuclideanLin st.y = st.y)
    (hy_lip : ‖st.y‖ ≤ max Lc 0 * ‖st.s‖)
    (hpg : (projMatrix A).toEuclideanLin (gradient f st.x) ≠ 0)
    (hdt_le : st.dt ≤
      p.η₁ / (2 * max Lc 0 * max 1 (2 * max Lc 0 ^ 2 / p.θ ^ 2) ^ 2 + 1 / 2)) :
    let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    let ρ := eptctrRatio (f st.x) (f (st.x + sTrial)) st.dt (gradient f st.x) sTrial
    let L := max Lc 0; let MH := max 1 (2 * L ^ 2 / p.θ ^ 2)
    |ρ - 1| ≤ (2 * L * MH ^ 2 + 1 / 2) * st.dt / (1 + (1 / 2) * st.dt) ∧ |ρ - 1| ≤ p.η₁ := by
  intro pg sTrial ρ L MH
  have hrem := quadratic_remainder_le_of_segment_mem (hf.differentiable one_ne_zero) hLip hx
    zero_le_one (eptctr_trial_segment_mem_constrainedLevelSet hA hp hf hLip hx hdt_pos hs_proj
      hy_proj hy_lip hpg hdt_le)
  rw [one_smul, one_mul, one_pow, mul_one] at hrem
  set R := f (st.x + sTrial) - f st.x - ⟪gradient f st.x, sTrial⟫_ℝ
  have hL_nn : 0 ≤ L := le_max_right Lc 0; have hMH_sq_nn : 0 ≤ MH ^ 2 := sq_nonneg MH
  have h1dt : 0 < 1 + st.dt := by linarith
  have hhalf : 0 < 1 + (1 / 2) * st.dt := by linarith
  obtain ⟨_, hneg_ge', hnorm_sT⟩ := sTrial_bounds (f := f) hA hp hdt_pos hs_proj hy_proj hy_lip
  have hneg_ge : (st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2 ≤ -⟪gradient f st.x, sTrial⟫_ℝ := by
    linarith
  have hpg_ne : ‖pg‖ ≠ 0 := norm_ne_zero_iff.mpr hpg
  have hpg_sq : 0 < ‖pg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpg)
  have hneg_pos : 0 < -⟪gradient f st.x, sTrial⟫_ℝ :=
    (mul_pos (div_pos hdt_pos (by linarith : (0 : ℝ) < 2 * (1 + st.dt))) hpg_sq).trans_le hneg_ge
  have hR : |R| ≤ (1 / 2) * L * ((st.dt / (1 + st.dt)) * MH * ‖pg‖) ^ 2 :=
    hrem.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_sT 2)
      (by positivity))
  have hρ_split : ρ - 1 =
      -((1 + st.dt) / (1 + (1 / 2) * st.dt)) * (R / (-⟪gradient f st.x, sTrial⟫_ℝ)) +
        ((1 / 2) * st.dt) / (1 + (1 / 2) * st.dt) := by
    have hm : eptctrLinearModel st.dt (gradient f st.x) 0 -
        eptctrLinearModel st.dt (gradient f st.x) sTrial =
        ((1 + (1 / 2) * st.dt) / (1 + st.dt)) * (-⟪gradient f st.x, sTrial⟫_ℝ) := by
      rw [eptctrLinearModel_zero_right, zero_sub, eptctrLinearModel_def]; ring
    have hfx : f st.x - f (st.x + sTrial) = -⟪gradient f st.x, sTrial⟫_ℝ - R := by
      simp only [R]; ring
    change eptctrRatio (f st.x) (f (st.x + sTrial)) st.dt (gradient f st.x) sTrial - 1 = _
    rw [eptctrRatio_def, hm, hfx]
    have hi_ne : ⟪gradient f st.x, sTrial⟫_ℝ ≠ 0 := neg_ne_zero.mp hneg_pos.ne'
    field_simp [h1dt.ne', hhalf.ne', hi_ne]; ring
  have hquot : |R| / (-⟪gradient f st.x, sTrial⟫_ℝ) ≤ (L * MH ^ 2 * st.dt) / (1 + st.dt) := by
    calc |R| / (-⟪gradient f st.x, sTrial⟫_ℝ)
        ≤ ((1 / 2) * L * ((st.dt / (1 + st.dt)) * MH * ‖pg‖) ^ 2) /
            ((st.dt / (2 * (1 + st.dt))) * ‖pg‖ ^ 2) :=
          div_le_div₀ (by positivity) hR
            (mul_pos (div_pos hdt_pos (by linarith : (0 : ℝ) < 2 * (1 + st.dt))) hpg_sq) hneg_ge
      _ = (L * MH ^ 2 * st.dt) / (1 + st.dt) := by field_simp [hdt_pos.ne', h1dt.ne', hpg_ne]
  have hfirst : |ρ - 1| ≤ (2 * L * MH ^ 2 + 1 / 2) * st.dt / (1 + (1 / 2) * st.dt) := by
    rw [hρ_split]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (div_pos h1dt hhalf), abs_div,
      abs_of_pos hneg_pos, abs_of_pos (div_pos (by linarith) hhalf)]
    have ht1 : ((1 + st.dt) / (1 + (1 / 2) * st.dt)) * (|R| / (-⟪gradient f st.x, sTrial⟫_ℝ)) ≤
        (L * MH ^ 2 * st.dt) / (1 + (1 / 2) * st.dt) :=
      (mul_le_mul_of_nonneg_left hquot (div_pos h1dt hhalf).le).trans_eq
        (by field_simp [h1dt.ne', hhalf.ne'])
    have h2L : (L * MH ^ 2 * st.dt) / (1 + (1 / 2) * st.dt) +
        ((1 / 2) * st.dt) / (1 + (1 / 2) * st.dt) ≤
        (2 * L * MH ^ 2 + 1 / 2) * st.dt / (1 + (1 / 2) * st.dt) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right
        (by linarith [show 0 ≤ L * MH ^ 2 * st.dt by positivity]) hhalf.le
    linarith
  exact ⟨hfirst, hfirst.trans ((div_le_self (by positivity) (by linarith)).trans
    ((le_div_iff₀' (by positivity)).mp hdt_le))⟩

/-- Explicit uniform lower bound on the adaptive time-step `(eptctrIter f A b p x₀ k).dt` for all
`k : ℕ`. -/
theorem eptctrIter_dt_ge {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ}
    (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) (k : ℕ) :
    let L := max Lc 0; let MH := max 1 (2 * L ^ 2 / p.θ ^ 2)
    let δ := min p.dt₀ (p.η₁ / (2 * L * MH ^ 2 + 1 / 2))
    p.γ₂ * δ ≤ (eptctrIter f A b p x₀ k).dt := by
  intro L MH δ; have hL_nn : 0 ≤ L := le_max_right Lc 0; have hMH_sq_nn : 0 ≤ MH ^ 2 := sq_nonneg MH
  have hδ_pos : 0 < δ := lt_min hp.dt₀_pos (div_pos hp.η₁_pos (by positivity))
  induction k with
  | zero =>
    rw [eptctrIter_zero, eptctrInitState_dt]
    exact (mul_le_mul_of_nonneg_right hp.γ₂_lt_one.le hδ_pos.le).trans
      ((one_mul δ).symm ▸ min_le_left _ _)
  | succ k ih =>
    set st := eptctrIter f A b p x₀ k; have hdt_pos : 0 < st.dt := eptctrIter_dt_pos f A b hp x₀ k
    rw [eptctrIter_succ]
    by_cases hpg : (projMatrix A).toEuclideanLin (gradient f st.x) = 0
    · rw [eptctrStep_of_projGrad_eq_zero p hpg]; exact ih
    · rw [eptctrStep_dt_of_ne_zero hpg]
      by_cases hdt_le : st.dt ≤ p.η₁ / (2 * L * MH ^ 2 + 1 / 2)
      · have hρ := (eptctr_abs_ratio_sub_one_le hA hp hf hLip
          (eptctrSeq_mem_constrainedLevelSet f hA b hp x₀ k) hdt_pos
          (projMatrix_eptctrIter_s f hA b p x₀ k) (projMatrix_eptctrIter_y f hA b p x₀ k)
          (norm_eptctrIter_y_le hA hp hLip k) hpg hdt_le).2
        rw [eptctrNextDt_of_abs_sub_le hρ]
        calc p.γ₂ * δ ≤ st.dt := ih
          _ = 1 * st.dt := (one_mul st.dt).symm
          _ ≤ p.γ₁ * st.dt := mul_le_mul_of_nonneg_right hp.one_lt_γ₁.le hdt_pos.le
      · exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (not_le.mp hdt_le).le)
          hp.γ₂_pos.le).trans (eptctrNextDt_ge_gamma2_mul hp _ hdt_pos.le)

/-- Positive time-step lower bound for general admissible parameters and arbitrary initial point
`x₀`. -/
theorem exists_eptctr_dt_lower_bound_of_isAdmissible {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n}
    {Lc : ℝ} (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) :
    ∃ δ > 0, ∀ k : ℕ, p.γ₂ * δ ≤ (eptctrIter f A b p x₀ k).dt := by
  let L := max Lc 0; let MH := max 1 (2 * L ^ 2 / p.θ ^ 2)
  have hL_nn : 0 ≤ L := le_max_right Lc 0; have hMH_sq_nn : 0 ≤ MH ^ 2 := sq_nonneg MH
  exact ⟨min p.dt₀ (p.η₁ / (2 * L * MH ^ 2 + 1 / 2)),
    lt_min hp.dt₀_pos (div_pos hp.η₁_pos (by positivity)), eptctrIter_dt_ge hA hp hf hLip⟩

/-- Positive time-step lower bound for general admissible parameters and a feasible initial point
`x₀ ∈ linearFeasibleSet A b`. -/
theorem exists_eptctr_dt_lower_bound_feasible_of_isAdmissible {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {p : EptctrParams} {x₀ : EuclideanSpace ℝ n}
    {Lc : ℝ} (hA : A.rank = Fintype.card m) (hp : p.IsAdmissible)
    (hx₀ : x₀ ∈ linearFeasibleSet A b) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b x₀, ∀ y ∈ constrainedLevelSet f A b x₀,
      ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) :
    ∃ δ > 0, ∀ k : ℕ, p.γ₂ * δ ≤ (eptctrIter f A b p x₀ k).dt :=
  exists_eptctr_dt_lower_bound_of_isAdmissible hA hp hf
    ((feasibleInit_eq_self_iff hA b x₀).mpr hx₀ |>.symm ▸ hLip)

/-- Positive time-step lower bound for `EptctrParams.default` and arbitrary initial point `x₀`. -/
theorem exists_eptctr_dt_lower_bound {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ} (hA : A.rank = Fintype.card m)
    (hf : ContDiff ℝ 1 f) (hLip : ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤ (eptctrIter f A b EptctrParams.default x₀ k).dt :=
  exists_eptctr_dt_lower_bound_of_isAdmissible hA EptctrParams.isAdmissible_default hf hLip

/-- Positive time-step lower bound for `EptctrParams.default` and a feasible initial point
`x₀ ∈ linearFeasibleSet A b`. -/
theorem exists_eptctr_dt_lower_bound_feasible {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {Lc : ℝ} (hA : A.rank = Fintype.card m)
    (hx₀ : x₀ ∈ linearFeasibleSet A b) (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x ∈ constrainedLevelSet f A b x₀, ∀ y ∈ constrainedLevelSet f A b x₀,
      ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤ (eptctrIter f A b EptctrParams.default x₀ k).dt :=
  exists_eptctr_dt_lower_bound_feasible_of_isAdmissible hA EptctrParams.isAdmissible_default
    hx₀ hf hLip

end ExitTimeAndDtLowerBound

end Papers.arxiv_2101_07055
