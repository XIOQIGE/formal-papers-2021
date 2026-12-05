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

public import Papers.arxiv_2101_07055.StepBounds

/-!
# Rejected-Step Secant Retention Counterexample (`Algorithm 1` Discrepancy)

Formalizes the literal unreset step map `eptctrLiteralUnresetStep` (which overwrites `s := sTrial`
while leaving `y := st.y` on a rejected trial step) and proves that even on a smooth strongly
convex quadratic objective with a full-row-rank linear constraint, a rejected step violates the
Lipschitz secant bound `‖y‖ ≤ L_c ‖s‖` and the L-BFGS curvature/eigenvalue upper bounds from
Section 2.5 of Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with
L-BFGS updating formulas for linearly constrained optimization problems"* (`arXiv:2101.07055v1`).

## Main declarations

- `eptctrLiteralUnresetStep`, `eptctrLiteralUnresetStep_def`
- `literal_unreset_step_violates_secant_and_eigenvalue_bounds`

## Source discrepancy

- **Rejected-step displacement retention in `Algorithm 1` (`ptctrlbfgs.tex:782-783`)**: Line 17
  keeps `x_{k+1} = x_k`, `y_k = y_{k-1}` when `ρ_k ≤ η_a` while leaving `s_k` as the rejected
  trial step, breaking `‖y_k‖ ≤ L_c ‖s_k‖` and `λ_max(H_{k+1}) ≤ M_H`
  (`literal_unreset_step_violates_secant_and_eigenvalue_bounds`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2101_07055

/-! ### Section 2.5 Discrepancy: Rejected-Step Secant Retention Counterexample -/

section RejectedStepSecantCounterexample

/-- Literal `Algorithm 1` step that sets `s := sTrial` (omitting `s_k = s_{k-1}`) on a rejected
step (`ρ ≤ p.ηa`) while leaving `y` unchanged (`y := st.y`). -/
noncomputable def eptctrLiteralUnresetStep {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (p : EptctrParams) (st : EptctrState n) : EptctrState n :=
  let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
  if pg = 0 then st
  else
    let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
    let xTrial := st.x + sTrial
    let ρ := eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x) sTrial
    let dt' := eptctrNextDt p ρ st.dt
    if ρ ≤ p.ηa then { x := st.x, dt := dt', s := sTrial, y := st.y }
    else
      let pg' := (projMatrix A).toEuclideanLin (gradient f xTrial)
      { x := xTrial, dt := dt', s := xTrial - st.x, y := pg' - pg }

/-- Definitional formula for `eptctrLiteralUnresetStep`. -/
theorem eptctrLiteralUnresetStep_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (p : EptctrParams) (st : EptctrState n) :
    eptctrLiteralUnresetStep f A p st =
      let pg := (projMatrix A).toEuclideanLin (gradient f st.x)
      if pg = 0 then st
      else
        let sTrial := (st.dt / (1 + st.dt)) • lbfgsDirection p.θ st.s st.y pg
        let xTrial := st.x + sTrial
        let ρ := eptctrRatio (f st.x) (f xTrial) st.dt (gradient f st.x) sTrial
        let dt' := eptctrNextDt p ρ st.dt
        if ρ ≤ p.ηa then { x := st.x, dt := dt', s := sTrial, y := st.y }
        else
          let pg' := (projMatrix A).toEuclideanLin (gradient f xTrial)
          { x := xTrial, dt := dt', s := xTrial - st.x, y := pg' - pg } := rfl

private noncomputable def cexA : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 2 then 1 else 0

private noncomputable def cexF (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (101 / 2 : ℝ) * (x 0) ^ 2 + (303 / 2 : ℝ) * (x 1) ^ 2 + (1 / 2 : ℝ) * (x 2) ^ 2

private noncomputable def cexX₀ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((10 : ℝ) ^ 12), 1, 0]

private noncomputable def cexX₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -2, 0]

private noncomputable def cexS₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-((10 : ℝ) ^ 12), -3, 0]

private noncomputable def cexY₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(101 : ℝ) * 10 ^ 12, -909, 0]

private lemma cexA_mul_transpose : cexA * cexAᵀ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [cexA, Matrix.mul_apply]

private lemma cexA_rank : cexA.rank = Fintype.card (Fin 1) :=
  (rank_eq_card_iff_isUnit_mul_transpose cexA).mpr (cexA_mul_transpose ▸ isUnit_one)

private lemma cexA_toEuclideanLin (v : EuclideanSpace ℝ (Fin 3)) :
    cexA.toEuclideanLin v = WithLp.toLp 2 ![v 2] := by
  ext i; fin_cases i
  simp [cexA, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma cexProj_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (projMatrix cexA).toEuclideanLin v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  have hP : projMatrix cexA = Matrix.of fun i j : Fin 3 ↦ if i = j ∧ i ≠ 2 then (1 : ℝ) else 0 := by
    rw [projMatrix_def, cexA_mul_transpose, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [cexA, Matrix.mul_apply]
  ext i; fin_cases i <;>
    simp [hP, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma cexF_gradient (x : EuclideanSpace ℝ (Fin 3)) :
    gradient cexF x = WithLp.toLp 2 ![101 * x 0, 303 * x 1, x 2] := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  have hsq : ∀ (p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : ℝ),
      HasFDerivAt (fun y ↦ c * (p y) ^ 2) ((2 * c * p x) • p) x := fun p c ↦ by
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    refine Metric.eventually_nhds_iff.mpr
      ⟨ε / (|c| * ‖p‖ ^ 2 + 1), div_pos hε (by positivity), fun {y} hy ↦ ?_⟩
    have hid : c * (p y) ^ 2 - c * (p x) ^ 2 - ((2 * c * p x) • p) (y - x) =
        c * (p (y - x)) ^ 2 := by
      simp [map_sub]; ring
    rw [Real.dist_eq, sub_zero, hid, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖y - x‖⁻¹ * (|c| * |p (y - x)| ^ 2))]
    have hpy : |p (y - x)| ≤ ‖p‖ * ‖y - x‖ := p.le_opNorm (y - x)
    have hpy2 : |p (y - x)| ^ 2 ≤ (‖p‖ * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hpy 2
    have hmul : ‖y - x‖⁻¹ * (|c| * |p (y - x)| ^ 2) ≤ (|c| * ‖p‖ ^ 2) * ‖y - x‖ := by
      rcases eq_or_ne (y - x) 0 with h0 | h0
      · simp [h0]
      · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr h0
        calc ‖y - x‖⁻¹ * (|c| * |p (y - x)| ^ 2)
            ≤ ‖y - x‖⁻¹ * (|c| * (‖p‖ * ‖y - x‖) ^ 2) := by gcongr
          _ = (|c| * ‖p‖ ^ 2) * ‖y - x‖ := by field_simp
    rw [dist_eq_norm] at hy
    calc ‖y - x‖⁻¹ * (|c| * |p (y - x)| ^ 2)
        ≤ (|c| * ‖p‖ ^ 2) * ‖y - x‖ := hmul
      _ ≤ (|c| * ‖p‖ ^ 2 + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (|c| * ‖p‖ ^ 2 + 1) * (ε / (|c| * ‖p‖ ^ 2 + 1)) := by gcongr
      _ = ε := by field_simp
  refine (((hsq (EuclideanSpace.proj 0) (101 / 2)).add
    (hsq (EuclideanSpace.proj 1) (303 / 2))).add
      (hsq (EuclideanSpace.proj 2) (1 / 2))).congr_fderiv ?_
  ext v; simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul,
    show ∀ k (w : EuclideanSpace ℝ (Fin 3)),
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) w = w k from fun _ _ ↦ rfl]
  change 2 * (101 / 2) * x 0 * v 0 + 2 * (303 / 2) * x 1 * v 1 + 2 * (1 / 2) * x 2 * v 2 =
    v 0 * (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 0 +
      v 1 * (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 1 +
      v 2 * (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 2
  rw [show (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 0 = 101 * x 0 from rfl,
    show (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 1 = 303 * x 1 from rfl,
    show (![101 * x 0, 303 * x 1, x 2] : Fin 3 → ℝ) 2 = x 2 from rfl]; ring

private lemma cexF_contDiff : ContDiff ℝ ⊤ cexF := by
  have h (k : Fin 3) : ContDiff ℝ ⊤ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff _
  rw [show cexF = fun y ↦ (101 / 2 : ℝ) • (y 0 * y 0) + (303 / 2 : ℝ) • (y 1 * y 1) +
      (1 / 2 : ℝ) • (y 2 * y 2) by ext y; simp only [cexF, smul_eq_mul]; ring]
  exact ((((h 0).mul (h 0)).const_smul _).add (((h 1).mul (h 1)).const_smul _)).add
    (((h 2).mul (h 2)).const_smul _)

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma cex_step1 :
    eptctrLiteralUnresetStep cexF cexA EptctrParams.default
      (eptctrInitState cexA (0 : EuclideanSpace ℝ (Fin 1)) EptctrParams.default cexX₀) =
      { x := cexX₁, dt := (1 / 100 : ℝ), s := cexS₁, y := cexY₁ } := by
  have hinit_x : (eptctrInitState cexA (0 : EuclideanSpace ℝ (Fin 1))
      EptctrParams.default cexX₀).x = cexX₀ := by
    rw [eptctrInitState_x, (feasibleInit_eq_self_iff cexA_rank 0 cexX₀).mpr (by
      rw [mem_linearFeasibleSet_iff, cexA_toEuclideanLin]; ext i; fin_cases i; simp [cexX₀])]
  have hpg0 : (projMatrix cexA).toEuclideanLin (gradient cexF cexX₀) =
      WithLp.toLp 2 ![(101 : ℝ) * 10 ^ 12, 303, 0] := by
    rw [cexProj_apply, cexF_gradient]; ext i; fin_cases i <;> simp [cexX₀]
  have hpg0_ne : (projMatrix cexA).toEuclideanLin (gradient cexF cexX₀) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0; rw [hpg0] at h1; norm_num at h1
  let sT₀ :=
    ((1 / 100 : ℝ) / (1 + 1 / 100)) • -((projMatrix cexA).toEuclideanLin (gradient cexF cexX₀))
  have hsT₀ : sT₀ = cexS₁ := by
    dsimp only [sT₀]; rw [hpg0]; ext i; fin_cases i <;> simp [cexS₁] <;> norm_num
  have hxT₀ : cexX₀ + sT₀ = cexX₁ := by
    rw [hsT₀]; ext i; fin_cases i <;> simp [cexX₀, cexS₁, cexX₁]; norm_num
  let ρ₀ := eptctrRatio (cexF cexX₀) (cexF (cexX₀ + sT₀)) (1 / 100) (gradient cexF cexX₀) sT₀
  have ⟨h1, h2⟩ : (1 / 4 : ℝ) < ρ₀ ∧ ρ₀ < 3 / 4 := by
    change (1 / 4 : ℝ) < eptctrRatio (cexF cexX₀) (cexF (cexX₀ + sT₀)) (1 / 100)
        (gradient cexF cexX₀) sT₀ ∧
      eptctrRatio (cexF cexX₀) (cexF (cexX₀ + sT₀)) (1 / 100) (gradient cexF cexX₀) sT₀ < 3 / 4
    rw [eptctrRatio_def, eptctrLinearModel_zero_right, zero_sub, eptctrLinearModel_def,
      hxT₀, hsT₀, cexF_gradient]
    simp only [cexF, cexX₀, cexX₁, cexS₁, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three]; constructor <;> norm_num
  rw [eptctrLiteralUnresetStep_def, hinit_x, eptctrInitState_dt, eptctrInitState_s,
    eptctrInitState_y]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpg0_ne), lbfgsDirection_zero_left,
    EptctrParams.default_dt₀]
  change (if ρ₀ ≤ EptctrParams.default.ηa then _ else
    { x := cexX₀ + sT₀, dt := eptctrNextDt EptctrParams.default ρ₀ (1 / 100),
      s := cexX₀ + sT₀ - cexX₀, y := _ } : EptctrState (Fin 3)) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [EptctrParams.default_ηa]; linarith)),
    eptctrNextDt_def, ite_eq_right_iff.mpr (fun h ↦ by
      rw [EptctrParams.default_η₁, abs_of_nonneg (by linarith)] at h; linarith),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by
      rw [EptctrParams.default_η₂, abs_of_nonneg (by linarith)]; linarith) h),
    hxT₀, show cexX₁ - cexX₀ = cexS₁ by rw [← hxT₀, add_sub_cancel_left, hsT₀],
    show (projMatrix cexA).toEuclideanLin (gradient cexF cexX₁) -
        (projMatrix cexA).toEuclideanLin (gradient cexF cexX₀) = cexY₁ by
      rw [hpg0, cexProj_apply, cexF_gradient cexX₁]; ext i; fin_cases i <;> simp [cexX₁, cexY₁]
      norm_num]

private lemma cex_maxeig_from_bounds {s y : EuclideanSpace ℝ (Fin 3)}
    (hs_lo : 25 ≤ ‖s‖ ^ 2) (hs_ub : ‖s‖ ^ 2 ≤ 40) (hy : (101 : ℝ) ^ 2 * 10 ^ 24 ≤ ‖y‖ ^ 2)
    (h1 : (1 : ℝ) ≤ |⟪s, y⟫_ℝ|) (h2 : |⟪s, y⟫_ℝ| ≤ 10000) :
    EptctrParams.default.θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| ∧
      max 1 (2 * (303 : ℝ) ^ 2 / EptctrParams.default.θ ^ 2) <
        (isHermitian_lbfgsMatrix EptctrParams.default.θ s y).maxEigenvalue := by
  have hcurv : EptctrParams.default.θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| := by
    rw [EptctrParams.default_θ]; linarith
  have hsq_ub : ⟪s, y⟫_ℝ ^ 2 ≤ 10 ^ 8 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rw [sq_abs] at this; linarith
  have hsq_pos : 0 < ⟪s, y⟫_ℝ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1) h1 2; rw [sq_abs] at this; linarith
  have hnum : (2 * (101 : ℝ) ^ 2 * 10 ^ 24) * 25 ≤ 2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 := by nlinarith
  have hray_big : max 1 (2 * (303 : ℝ) ^ 2 / EptctrParams.default.θ ^ 2) <
      2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 - 1 := by
    rw [EptctrParams.default_θ, max_lt_iff, lt_sub_iff_add_lt, lt_div_iff₀ hsq_pos,
      lt_sub_iff_add_lt, lt_div_iff₀ hsq_pos]; norm_num; constructor <;> nlinarith
  exact ⟨hcurv, hray_big.trans_le
    (maxEigenvalue_lbfgsMatrix_ge_of_gt EptctrParams.isAdmissible_default.θ_pos.le hcurv)⟩

private lemma cex_main :
    let st₀ := eptctrInitState cexA (0 : EuclideanSpace ℝ (Fin 1)) EptctrParams.default cexX₀
    let st₁ := eptctrLiteralUnresetStep cexF cexA EptctrParams.default st₀
    let st₂ := (eptctrLiteralUnresetStep cexF cexA EptctrParams.default)^[2] st₀
    cexA.rank = Fintype.card (Fin 1) ∧ cexX₀ ∈ linearFeasibleSet cexA 0 ∧ ContDiff ℝ ⊤ cexF ∧
      BddBelow (Set.range cexF) ∧ (∀ x y, ‖gradient cexF x - gradient cexF y‖ ≤ 303 * ‖x - y‖) ∧
      st₂.x = st₁.x ∧ st₂.y ≠ 0 ∧ 303 * ‖st₂.s‖ < ‖st₂.y‖ ∧
      EptctrParams.default.θ * ‖st₂.s‖ ^ 2 < |⟪st₂.s, st₂.y⟫_ℝ| ∧
      max 1 (2 * (303 : ℝ) ^ 2 / EptctrParams.default.θ ^ 2) <
        (isHermitian_lbfgsMatrix EptctrParams.default.θ st₂.s st₂.y).maxEigenvalue := by
  dsimp only; set M : ℝ := (10 : ℝ) ^ 12
  have hx₀ : cexX₀ ∈ linearFeasibleSet cexA 0 := by
    rw [mem_linearFeasibleSet_iff, cexA_toEuclideanLin]; ext i; fin_cases i; simp [cexX₀]
  have hlip : ∀ x y, ‖gradient cexF x - gradient cexF y‖ ≤ 303 * ‖x - y‖ := fun x y ↦ by
    rw [cexF_gradient x, cexF_gradient y]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_fin3, mul_pow, norm_sq_fin3]; simp only [PiLp.sub_apply]
    change (101 * x 0 - 101 * y 0) ^ 2 + (303 * x 1 - 303 * y 1) ^ 2 + (x 2 - y 2) ^ 2 ≤
      303 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hs₁ : ‖cexS₁‖ ^ 2 = M ^ 2 + 9 := by rw [norm_sq_fin3]; simp [cexS₁]; norm_num [M]
  have hy₁ : ‖cexY₁‖ ^ 2 = (101 * M) ^ 2 + 909 ^ 2 := by
    rw [norm_sq_fin3]; simp [cexY₁]; norm_num [M]
  have hs₁y₁ : ⟪cexS₁, cexY₁⟫_ℝ = 101 * M ^ 2 + 2727 := by
    simp [cexS₁, cexY₁, PiLp.inner_apply, Fin.sum_univ_three]; norm_num [M]
  have hy₁s₁ : ⟪cexY₁, cexS₁⟫_ℝ = ⟪cexS₁, cexY₁⟫_ℝ := real_inner_comm cexS₁ cexY₁
  have hcurv₁ : EptctrParams.default.θ * ‖cexS₁‖ ^ 2 < |⟪cexS₁, cexY₁⟫_ℝ| := by
    rw [EptctrParams.default_θ, hs₁, hs₁y₁, abs_of_pos (by positivity)]; norm_num [M]
  set pg₁ := (projMatrix cexA).toEuclideanLin (gradient cexF cexX₁)
  have hpg₁ : pg₁ = WithLp.toLp 2 ![0, -(606 : ℝ), 0] := by
    dsimp only [pg₁]; rw [cexProj_apply, cexF_gradient cexX₁]; ext i; fin_cases i <;> simp [cexX₁]
    norm_num
  set d₁ := lbfgsDirection EptctrParams.default.θ cexS₁ cexY₁ pg₁
  set sT₁ := ((1 / 100 : ℝ) / (1 + 1 / 100)) • d₁
  have hpg₁_ne : pg₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0; rw [hpg₁] at h1; norm_num at h1
  have hpg₁_sq : ‖pg₁‖ ^ 2 = 606 ^ 2 := by
    rw [hpg₁, norm_sq_fin3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  have hs₁_pg₁ : ⟪cexS₁, pg₁⟫_ℝ = 1818 := by
    rw [hpg₁]; simp [cexS₁, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hy₁_pg₁ : ⟪cexY₁, pg₁⟫_ℝ = 550854 := by
    rw [hpg₁]; simp [cexY₁, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hd₁_eq := lbfgsDirection_of_gt hcurv₁ pg₁
  have hs₁y₁_pos : 0 < ⟪cexS₁, cexY₁⟫_ℝ := by rw [hs₁y₁]; positivity
  have hsb : ∀ {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}, 0 ≤ c → c ^ 2 * ‖v‖ ^ 2 ≤ 1 →
      ‖c • v‖ ≤ 1 := fun hc hb ↦ by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp (by rw [mul_pow, one_pow]; exact hb)
  have hpert : ‖d₁ + pg₁‖ ≤ 3 := by
    set t1 := (1818 / ⟪cexS₁, cexY₁⟫_ℝ) • cexY₁; set t2 := (550854 / ⟪cexS₁, cexY₁⟫_ℝ) • cexS₁
    set t3 := (2 * ‖cexY₁‖ ^ 2 * 1818 / ⟪cexS₁, cexY₁⟫_ℝ ^ 2) • cexS₁
    have h1 : ‖t1‖ ≤ 1 := hsb (by positivity) (by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hs₁y₁_pos), hy₁, hs₁y₁]
      norm_num [M])
    have h2 : ‖t2‖ ≤ 1 := hsb (by positivity) (by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hs₁y₁_pos), hs₁, hs₁y₁]
      norm_num [M])
    have h3 : ‖t3‖ ≤ 1 := hsb (by positivity) (by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (sq_pos_of_pos (sq_pos_of_pos hs₁y₁_pos)),
        hy₁, hs₁, hs₁y₁]; norm_num [M])
    rw [show d₁ + pg₁ = (t1 + t2) - t3 by
      change lbfgsDirection EptctrParams.default.θ cexS₁ cexY₁ pg₁ + pg₁ = _
      rw [hd₁_eq, hy₁s₁, hs₁_pg₁, hy₁_pg₁]; dsimp only [t1, t2, t3]; abel]
    linarith [(norm_sub_le (t1 + t2) t3).trans (add_le_add (norm_add_le t1 t2) le_rfl)]
  have hsT_eq : sT₁ = (1 / 101 : ℝ) • d₁ := by dsimp only [sT₁]; norm_num
  have hnorm_sT : 5 ≤ ‖sT₁‖ ∧ ‖sT₁‖ ≤ 609 / 101 := by
    have hp : ‖pg₁‖ = 606 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hpg₁_sq
    have ht1 := (by rw [show (d₁ + pg₁) - d₁ = pg₁ by abel] : ‖pg₁‖ = ‖(d₁ + pg₁) - d₁‖) ▸
      (norm_sub_le (d₁ + pg₁) d₁).trans (add_comm _ _).le
    have ht2 := (by rw [show (d₁ + pg₁) - pg₁ = d₁ by abel] : ‖d₁‖ = ‖(d₁ + pg₁) - pg₁‖) ▸
      norm_sub_le (d₁ + pg₁) pg₁
    rw [hsT_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]; constructor <;> linarith
  have hρ₁_le : eptctrRatio (cexF cexX₁) (cexF (cexX₁ + sT₁)) (1 / 100)
      (gradient cexF cexX₁) sT₁ ≤ EptctrParams.default.ηa := by
    have hred := modelReduction_lbfgsDirection_ge (f := cexF) cexA_rank
      (by norm_num : (0 : ℝ) ≤ 1 / 100) EptctrParams.isAdmissible_default.θ_pos
      (s := cexS₁) (y := cexY₁) (by rw [cexProj_apply]; ext i; fin_cases i <;> simp [cexS₁])
      (by rw [cexProj_apply]; ext i; fin_cases i <;> simp [cexY₁]) cexX₁
    have hred_pos : 0 < eptctrLinearModel (1 / 100) (gradient cexF cexX₁) 0 -
        eptctrLinearModel (1 / 100) (gradient cexF cexX₁) sT₁ := by
      change (1 / 100 / (4 * (1 + 1 / 100))) * ‖pg₁‖ ^ 2 ≤
        eptctrLinearModel (1 / 100) (gradient cexF cexX₁) 0 -
          eptctrLinearModel (1 / 100) (gradient cexF cexX₁) sT₁ at hred
      rw [hpg₁_sq] at hred; linarith
    have hnum_neg : cexF cexX₁ - cexF (cexX₁ + sT₁) ≤ 0 := by
      have hdiff : |(cexX₁ + sT₁) 1 - 4| ≤ 3 / 101 := by
        rw [show |(cexX₁ + sT₁) 1 - 4| = |(sT₁ + (1 / 101 : ℝ) • pg₁) 1| by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpg₁]
          rw [show cexX₁ 1 = -2 from rfl, show (![0, -(606 : ℝ), 0] : Fin 3 → ℝ) 1 = -606 from rfl]
          ring_nf]
        refine (PiLp.norm_apply_le (sT₁ + (1 / 101 : ℝ) • pg₁) 1).trans ?_
        rw [hsT_eq, ← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      have hlo : (3 : ℝ) ≤ (cexX₁ + sT₁) 1 := by linarith [(abs_le.mp hdiff).1]
      have hf1 : cexF cexX₁ = 606 := by simp [cexF, cexX₁]; norm_num
      have hf2 : (606 : ℝ) ≤ cexF (cexX₁ + sT₁) := by
        have h1 : 9 ≤ ((cexX₁ + sT₁) 1) ^ 2 := by nlinarith
        dsimp only [cexF]; nlinarith [sq_nonneg ((cexX₁ + sT₁) 0), sq_nonneg ((cexX₁ + sT₁) 2)]
      linarith
    rw [eptctrRatio_def, EptctrParams.default_ηa]
    exact (div_nonpos_of_nonpos_of_nonneg hnum_neg hred_pos.le).trans (by norm_num)
  have hinner_eq : ⟪sT₁, cexY₁⟫_ℝ = -(18 * ‖cexY₁‖ ^ 2 / ⟪cexS₁, cexY₁⟫_ℝ) := by
    rw [hsT_eq, inner_smul_left]
    change (1 / 101 : ℝ) * ⟪lbfgsDirection EptctrParams.default.θ cexS₁ cexY₁ pg₁, cexY₁⟫_ℝ = _
    rw [hd₁_eq, inner_sub_left, inner_add_left, inner_add_left, inner_neg_left, inner_smul_left,
      inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm pg₁ cexY₁,
      hy₁s₁, hs₁_pg₁]; simp only [starRingEnd_apply, star_trivial]
    field_simp [hs₁y₁_pos.ne']; norm_num; ring
  have hinner_lo : (1 : ℝ) ≤ |⟪sT₁, cexY₁⟫_ℝ| := by
    have hlo : 100 * ⟪cexS₁, cexY₁⟫_ℝ ≤ ‖cexY₁‖ ^ 2 := by rw [hy₁, hs₁y₁]; norm_num [M]
    exact (by rw [hinner_eq, neg_neg, le_div_iff₀ hs₁y₁_pos]; linarith :
      (1 : ℝ) ≤ -⟪sT₁, cexY₁⟫_ℝ).trans (neg_le_abs _)
  have hinner_ub : |⟪sT₁, cexY₁⟫_ℝ| ≤ 10000 := by
    have hub : ‖cexY₁‖ ^ 2 ≤ 102 * ⟪cexS₁, cexY₁⟫_ℝ := by rw [hy₁, hs₁y₁]; norm_num [M]
    rw [hinner_eq, abs_neg, abs_of_pos (div_pos (by positivity) hs₁y₁_pos),
      div_le_iff₀ hs₁y₁_pos]; linarith
  have hstep2 : (eptctrLiteralUnresetStep cexF cexA EptctrParams.default)^[2]
      (eptctrInitState cexA 0 EptctrParams.default cexX₀) =
      { x := cexX₁, dt := eptctrNextDt EptctrParams.default (eptctrRatio (cexF cexX₁)
          (cexF (cexX₁ + sT₁)) (1 / 100) (gradient cexF cexX₁) sT₁) (1 / 100),
        s := sT₁, y := cexY₁ } := by
    rw [Function.iterate_succ_apply', Function.iterate_one, cex_step1, eptctrLiteralUnresetStep_def]
    dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpg₁_ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hρ₁_le h)]
  have hs_sq_lo : 25 ≤ ‖sT₁‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (by norm_num) hnorm_sT.1 2]
  have hs_sq_ub : ‖sT₁‖ ^ 2 ≤ 40 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_sT.2 2]
  have hy_ge : (101 : ℝ) ^ 2 * 10 ^ 24 ≤ ‖cexY₁‖ ^ 2 := by rw [hy₁]; norm_num [M]
  obtain ⟨hcurv₂, hmaxeig⟩ := cex_maxeig_from_bounds hs_sq_lo hs_sq_ub hy_ge hinner_lo hinner_ub
  have hy₁_ne : cexY₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [cexY₁] at h
  have hviol_lip : 303 * ‖sT₁‖ < ‖cexY₁‖ := (sq_lt_sq₀ (by positivity) (norm_nonneg cexY₁)).mp
    (by rw [mul_pow]; linarith [hs_sq_ub, hy_ge])
  rw [cex_step1, hstep2]
  exact ⟨cexA_rank, hx₀, cexF_contDiff, ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ by dsimp [cexF]; positivity⟩,
    hlip, rfl, hy₁_ne, hviol_lip, hcurv₂, hmaxeig⟩

/-- Counterexample showing that if line 17 of `Algorithm 1` overwrites `s` with the rejected trial
displacement `sTrial` while keeping `y` equal to the previous gradient difference, then after a
rejected step `st₂.s` violates `‖y‖ ≤ L_c ‖s‖` and the L-BFGS curvature/eigenvalue upper bounds
fail even on a smooth strongly convex quadratic with full-row-rank linear constraint. -/
theorem literal_unreset_step_violates_secant_and_eigenvalue_bounds :
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (101 / 2 : ℝ) * (x 0) ^ 2 + (303 / 2 : ℝ) * (x 1) ^ 2 + (1 / 2 : ℝ) * (x 2) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![((10 : ℝ) ^ 12), 1, 0]
    let st₀ := eptctrInitState A b EptctrParams.default x₀
    let st₁ := eptctrLiteralUnresetStep f A EptctrParams.default st₀
    let st₂ := (eptctrLiteralUnresetStep f A EptctrParams.default)^[2] st₀
    A.rank = Fintype.card (Fin 1) ∧ x₀ ∈ linearFeasibleSet A b ∧ ContDiff ℝ ⊤ f ∧
      BddBelow (Set.range f) ∧ (∀ x y, ‖gradient f x - gradient f y‖ ≤ 303 * ‖x - y‖) ∧
      st₂.x = st₁.x ∧ st₂.y ≠ 0 ∧ 303 * ‖st₂.s‖ < ‖st₂.y‖ ∧
      EptctrParams.default.θ * ‖st₂.s‖ ^ 2 < |⟪st₂.s, st₂.y⟫_ℝ| ∧
      max 1 (2 * (303 : ℝ) ^ 2 / EptctrParams.default.θ ^ 2) <
        (isHermitian_lbfgsMatrix EptctrParams.default.θ st₂.s st₂.y).maxEigenvalue :=
  cex_main

end RejectedStepSecantCounterexample

end Papers.arxiv_2101_07055
