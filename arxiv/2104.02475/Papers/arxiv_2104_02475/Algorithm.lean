module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_02475.ADMM

import PaperLib.Analysis.Matrix.Cholesky

/-!
# ADMM Algorithm for Large-Scale Quadratic Constrained Basis Pursuit

Formalization of Algorithm 1 (`\label{Alg:QCBPviaADMM}`,
`qcbp_main.tex`, Section 2.2, lines 493–564): iterate state,
single-step ADMM update combining `ℓ₁` soft thresholding, closed-ball Euclidean projection, and
`elimForm1` graph projection, residual and duality-gap stopping certificates, bounded loop
execution, subproblem variational optimality, exact primal–dual KKT optimality at fixed points
and zero-tolerance termination, and a concrete $m = 1 < d = 2$ convergence witness.

## Main declarations

- `Papers.arxiv_2104_02475.QCBPAdmmState`, `Papers.arxiv_2104_02475.qcbpAdmmInit`,
  `Papers.arxiv_2104_02475.qcbpAdmmStep`: ADMM state, initialization, and iteration operator.
- `Papers.arxiv_2104_02475.QCBPAdmmState.dualX`, `Papers.arxiv_2104_02475.QCBPAdmmState.dualZ`,
  `Papers.arxiv_2104_02475.QCBPAdmmState.primalRes`,
  `Papers.arxiv_2104_02475.QCBPAdmmState.dualRes`,
  `Papers.arxiv_2104_02475.QCBPAdmmState.dualityGap`,
  `Papers.arxiv_2104_02475.qcbpAdmmStopCheck`,
  `Papers.arxiv_2104_02475.runQCBPAdmm`: unscaled dual recovery, stopping residuals/gap, and
  bounded iteration loop.
- `Papers.arxiv_2104_02475.qcbpAdmmStep_subproblem_optimality`: variational optimality of every
  ADMM step across the `x`, `z`, `(x', z')`, and dual updates.
- `Papers.arxiv_2104_02475.isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq`,
  `Papers.arxiv_2104_02475.isQCBPOptimal_dualOptimal_of_runQCBPAdmm_eq_some`: exact KKT and
  primal–dual optimality at fixed points and zero-tolerance termination.
- `Papers.arxiv_2104_02475.exists_runQCBPAdmm_converges_fin`,
  `Papers.arxiv_2104_02475.erratum_algDualityGapSign_counterexample`: concrete $m = 1 < d = 2$
  convergence witness and duality-gap sign counterexample.

## Source correspondence

Read against `qcbp_main.tex` (`arXiv:2104.02475v1`, Section 2.2,
lines 493–564): `\label{Sec:Pseudocodes}` and `\label{Alg:QCBPviaADMM}` (lines 503–564).

## Formalization Notes

1. In Algorithm 1, line 526 writes `{X'}^k = \Pi(...)` instead of `{X'}^{k+1}`, and line 528
   writes `\tilde{X}^{k+1} = \tilde{X}^k + \frac{1}{\rho}(X^{k+1} - {X'}^k)` with an extraneous
   `1/\rho` factor (since `\tilde{X}` is already scaled by `1/\rho`) and `{X'}^k` instead of
   `{X'}^{k+1}`.
2. In Algorithm 1, line 536 writes `\delta_g^{k+1} = g(x^{k+1}) + f(z^{k+1}) + f^*(v_z^{k+1}) +
   g^*(v_x^{k+1})` without negating `v_z^{k+1}` and `v_x^{k+1}` (under the augmented Lagrangian
   sign convention of line 327, `(-v_z, -v_x)` are the Section 1 KKT dual variables, witnessed by
   `erratum_algDualityGapSign_counterexample`).
3. Line 519 uses loop guard `k \le MaxIte` while line 549 tests `k \ge MaxIter`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2104_02475

open scoped Matrix InnerProductSpace

/-! ### 1. Algorithm State, Iteration Operator, and Stopping Certificates -/

section Definitions
variable {m d : ℕ}

/-- State of the QCBP ADMM solver at iteration `k`, holding primal block `(x, z)`, graph-coupled
block `(x', z')`, and scaled dual block `(xTilde, zTilde) = (v_x / ρ, v_z / ρ)`. -/
@[ext]
structure QCBPAdmmState (m d : ℕ) where
  /-- Primal sparse variable `x ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Primal residual-ball variable `z ∈ ℝ^m`. -/
  z : EuclideanSpace ℝ (Fin m)
  /-- Graph-constrained copy `x' ∈ ℝ^d`. -/
  x' : EuclideanSpace ℝ (Fin d)
  /-- Graph-constrained copy `z' ∈ ℝ^m`. -/
  z' : EuclideanSpace ℝ (Fin m)
  /-- Scaled dual variable `x̃ = v_x / ρ ∈ ℝ^d`. -/
  xTilde : EuclideanSpace ℝ (Fin d)
  /-- Scaled dual variable `z̃ = v_z / ρ ∈ ℝ^m`. -/
  zTilde : EuclideanSpace ℝ (Fin m)

/-- Initialization of `QCBPAdmmState` with `X⁰ = X'⁰ = (x'₀, z'₀)` and `X̃⁰ = (x̃₀, z̃₀)`. -/
def qcbpAdmmInit (x'₀ xTilde₀ : EuclideanSpace ℝ (Fin d))
    (z'₀ zTilde₀ : EuclideanSpace ℝ (Fin m)) : QCBPAdmmState m d where
  x := x'₀
  z := z'₀
  x' := x'₀
  z' := z'₀
  xTilde := xTilde₀
  zTilde := zTilde₀

/-- One iteration of Algorithm 1:
1. `x^{k+1} = S_{1/ρ}(x'^k - x̃^k)`, `z^{k+1} = Π_Ω(z'^k - z̃^k)`;
2. `(x'^{k+1}, z'^{k+1}) = elimForm1 A (x^{k+1} + x̃^k) (z^{k+1} + z̃^k)`;
3. `(x̃^{k+1}, z̃^{k+1}) = (x̃^k + (x^{k+1} - x'^{k+1}), z̃^k + (z^{k+1} - z'^{k+1}))`. -/
def qcbpAdmmStep (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ)
    (st : QCBPAdmmState m d) : QCBPAdmmState m d :=
  let x₁ := EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde)
  let z₁ := qcbpBallProj y η (st.z' - st.zTilde)
  let p'₁ := elimForm1 A (x₁ + st.xTilde) (z₁ + st.zTilde)
  { x := x₁
    z := z₁
    x' := p'₁.1
    z' := p'₁.2
    xTilde := st.xTilde + (x₁ - p'₁.1)
    zTilde := st.zTilde + (z₁ - p'₁.2) }

/-- Unscaled dual component `v_x = ρ • x̃`. -/
def QCBPAdmmState.dualX (st : QCBPAdmmState m d) (ρ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ρ • st.xTilde

/-- Unscaled dual component `v_z = ρ • z̃`. -/
def QCBPAdmmState.dualZ (st : QCBPAdmmState m d) (ρ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ρ • st.zTilde

/-- Primal residual `r_p = ‖A x - z‖` at state `st`. -/
def QCBPAdmmState.primalRes (st : QCBPAdmmState m d) (A : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  qcbpPrimalResidual A st.x st.z

/-- Dual residual `r_d = ‖Aᵀ v_z + v_x‖` at state `st` and penalty `ρ`. -/
def QCBPAdmmState.dualRes (st : QCBPAdmmState m d) (A : Matrix (Fin m) (Fin d) ℝ) (ρ : ℝ) : ℝ :=
  qcbpDualResidual A (st.dualZ ρ) (st.dualX ρ)

/-- Duality gap `δ_g = g(x) + f(z) + f^*(-v_z) + g^*(-v_x)` evaluated at the KKT dual pair
`(-v_z, -v_x)`. -/
def QCBPAdmmState.dualityGap (st : QCBPAdmmState m d) (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ) : EReal :=
  qcbpDualityGap A y η st.x st.z (-st.dualZ ρ) (-st.dualX ρ)

/-- Stopping criterion `r_p ≤ ε_p ∧ r_d ≤ ε_d ∧ δ_g ≤ ε_{dg}` at state `st`. -/
def qcbpAdmmStopCheck (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ)
    (εp εd εdg : ℝ) (st : QCBPAdmmState m d) : Prop :=
  st.primalRes A ≤ εp ∧ st.dualRes A ρ ≤ εd ∧ st.dualityGap A y η ρ ≤ (εdg : EReal)

/-- Bounded loop execution of Algorithm 1 (`k = 0, ..., maxIter`), returning `some st'` on the
first step satisfying `qcbpAdmmStopCheck` and `none` if `maxIter` steps are exhausted. -/
def runQCBPAdmm (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ) :
    ℕ → ℝ → ℝ → ℝ → QCBPAdmmState m d → Option (QCBPAdmmState m d)
  | 0, εp, εd, εdg, st =>
      let st₁ := qcbpAdmmStep A y η ρ st
      by classical exact if qcbpAdmmStopCheck A y η ρ εp εd εdg st₁ then some st₁ else none
  | n + 1, εp, εd, εdg, st =>
      let st₁ := qcbpAdmmStep A y η ρ st
      by
        classical
        exact if qcbpAdmmStopCheck A y η ρ εp εd εdg st₁ then some st₁
          else runQCBPAdmm A y η ρ n εp εd εdg st₁

end Definitions

/-! ### 2. Subproblem Optimality, Fixed-Point KKT Theorem, and Termination Soundness -/

section ConvergenceAndOptimality
variable {m d : ℕ}

/-- Every iterate `st₁ = qcbpAdmmStep A y η ρ st₀` (`0 ≤ η`, `0 < ρ`) solves the `x`-proximal
subproblem, the `z`-proximal subproblem, the graph-projection ADMM subproblem (`ADMM.IsAdmmZMin`),
and the unscaled dual ascent update (`ADMM.admmDualUpdate`). -/
theorem qcbpAdmmStep_subproblem_optimality (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    (st₀ : QCBPAdmmState m d) :
    let st₁ := qcbpAdmmStep A y η ρ st₀
    IsMinOn (fun x ↦ EuclideanSpace.l1Norm x + (ρ / 2) * ‖x - (st₀.x' - st₀.xTilde)‖ ^ 2)
        Set.univ st₁.x ∧
      IsMinOn (fun z ↦ qcbpBallIndicator y η z +
          (((ρ / 2) * ‖z - (st₀.z' - st₀.zTilde)‖ ^ 2 : ℝ) : EReal))
        Set.univ st₁.z ∧
      ADMM.IsAdmmZMin (qcbpGraphIndicator A)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
        (WithLp.toLp 2 (st₁.x, st₁.z)) (WithLp.toLp 2 (st₀.dualX ρ, st₀.dualZ ρ))
        (WithLp.toLp 2 (st₁.x', st₁.z')) ∧
      WithLp.toLp 2 (st₁.dualX ρ, st₁.dualZ ρ) =
        ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
          (WithLp.toLp 2 (st₁.x, st₁.z)) (WithLp.toLp 2 (st₁.x', st₁.z'))
          (WithLp.toLp 2 (st₀.dualX ρ, st₀.dualZ ρ)) := by
  intro st₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isMinOn_l1_prox_iff_eq_softThreshold hρ _ _).mpr rfl
  · exact (isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj hη hρ _ _).mpr rfl
  · rw [isAdmmZMin_qcbp_iff_eq_elimForm1 A hρ]
    simp only [st₁, qcbpAdmmStep, QCBPAdmmState.dualX, QCBPAdmmState.dualZ,
      qcbpScaledDual_smul hρ.ne']
  · apply WithLp.ofLp_injective 2
    ext i
    · dsimp only [st₁, qcbpAdmmStep, QCBPAdmmState.dualX, QCBPAdmmState.dualZ,
        ADMM.admmDualUpdate_def]
      simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · dsimp only [st₁, qcbpAdmmStep, QCBPAdmmState.dualX, QCBPAdmmState.dualZ,
        ADMM.admmDualUpdate_def]
      simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring

private lemma neg_smul_mem_subdifferential_l1_of_eq_softThreshold {ρ : ℝ} (hρ : 0 < ρ)
    {x xTilde : EuclideanSpace ℝ (Fin d)}
    (hx : x = EuclideanSpace.softThreshold (1 / ρ) (x - xTilde)) :
    -(ρ • xTilde) ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj x := by
  rw [mem_subdifferential_qcbpL1Obj_iff_coord]
  have hcoord : ∀ i : Fin d, |ρ * xTilde i| ≤ 1 ∧ (-ρ * xTilde i) * x i = |x i| := by
    intro i
    have hxi : x i = Real.softThreshold (1 / ρ) (x i - xTilde i) := by
      simpa only [EuclideanSpace.softThreshold_apply, PiLp.sub_apply] using
        congrFun (congrArg WithLp.ofLp hx) i
    rcases lt_trichotomy (1 / ρ) (x i - xTilde i) with hgt | heq | hlt
    · rw [Real.softThreshold_of_ge (by positivity) hgt.le] at hxi
      have hxt : xTilde i = -(1 / ρ) := by linarith
      have hrxt : ρ * xTilde i = -1 := by rw [hxt]; field_simp [hρ.ne']
      have hneg : -ρ * xTilde i = 1 := by linarith
      have hxpos : 0 < x i := by linarith
      refine ⟨?_, ?_⟩
      · rw [hrxt]; norm_num
      · rw [hneg, one_mul, abs_of_pos hxpos]
    · have habs : |x i - xTilde i| ≤ 1 / ρ := by rw [← heq, abs_of_pos (by positivity)]
      rw [Real.softThreshold_of_abs_le habs] at hxi
      rw [hxi, zero_sub, abs_neg] at habs
      have hbound : |ρ * xTilde i| ≤ 1 := by
        rw [abs_mul, abs_of_pos hρ]
        calc ρ * |xTilde i| ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left habs hρ.le
          _ = 1 := mul_one_div_cancel hρ.ne'
      exact ⟨hbound, by simp [hxi]⟩
    · by_cases hlow : x i - xTilde i ≤ -(1 / ρ)
      · rw [Real.softThreshold_of_le_neg (by positivity) hlow] at hxi
        have hxt : xTilde i = 1 / ρ := by linarith
        have hrxt : ρ * xTilde i = 1 := by rw [hxt]; field_simp [hρ.ne']
        have hneg : -ρ * xTilde i = -1 := by linarith
        have hxnonpos : x i ≤ 0 := by
          have hpos1 : 0 < 1 / ρ := by positivity
          linarith [hlow, hxt, hxi]
        refine ⟨?_, ?_⟩
        · rw [hrxt]; norm_num
        · rw [hneg, abs_of_nonpos hxnonpos]; ring
      · push Not at hlow
        have habs : |x i - xTilde i| ≤ 1 / ρ := abs_le.mpr ⟨hlow.le, by linarith⟩
        rw [Real.softThreshold_of_abs_le habs] at hxi
        rw [hxi, zero_sub, abs_neg] at habs
        have hbound : |ρ * xTilde i| ≤ 1 := by
          rw [abs_mul, abs_of_pos hρ]
          calc ρ * |xTilde i| ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left habs hρ.le
            _ = 1 := mul_one_div_cancel hρ.ne'
        exact ⟨hbound, by simp [hxi]⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using (hcoord i).1
  · simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using (hcoord i).2

private lemma neg_smul_mem_subdifferential_ball_of_eq_qcbpBallProj
    {y z zTilde : EuclideanSpace ℝ (Fin m)} {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hz : z = qcbpBallProj y η (z - zTilde)) :
    -(ρ • zTilde) ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) z := by
  rw [mem_subdifferential_qcbpBallIndicator_iff]
  refine ⟨hz ▸ qcbpBallProj_mem hη y (z - zTilde), fun w hw ↦ ?_⟩
  have hunp : z - zTilde ∈ Metric.unpSet (Metric.closedBall y η) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, Metric.mem_closedBall_self hη⟩
      Metric.isClosed_closedBall (convex_closedBall y η)]
    exact Set.mem_univ _
  have hproj := (Metric.mem_metricProjSet_iff_inner_le_zero (convex_closedBall y η)).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp)
  have hinner : ⟪w - z, -zTilde⟫_ℝ ≤ 0 := by
    have h1 := hproj.2 w hw
    rw [← qcbpBallProj_def, ← hz] at h1
    have hdiff : (z - zTilde) - z = -zTilde := by abel
    rw [hdiff, real_inner_comm (w - z) (-zTilde)] at h1
    exact h1
  rw [show -(ρ • zTilde) = ρ • (-zTilde) by module, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hρ.le hinner

/-- **Fixed-point optimality of Algorithm 1**: if `0 ≤ η`, `0 < ρ`, and `st` is a fixed point of
`qcbpAdmmStep A y η ρ`, then `st` satisfies primal and dual feasibility (`r_p = 0`, `r_d = 0`),
zero duality gap (`δ_g = 0`), primal QCBP optimality `IsQCBPOptimal A y η st.x`, and dual QCBP
optimality `IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ)`. -/
theorem isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    {st : QCBPAdmmState m d} (hfix : qcbpAdmmStep A y η ρ st = st) :
    st.x' = st.x ∧ st.z' = st.z ∧ A.toEuclideanLin st.x = st.z ∧
      st.primalRes A = 0 ∧ st.dualRes A ρ = 0 ∧ st.dualityGap A y η ρ = 0 ∧
      IsQCBPOptimal A y η st.x ∧
      IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ) := by
  have hx_eq : EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) = st.x :=
    congrArg QCBPAdmmState.x hfix
  have hz_eq : qcbpBallProj y η (st.z' - st.zTilde) = st.z :=
    congrArg QCBPAdmmState.z hfix
  have hx'_eq : (elimForm1 A (EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) + st.xTilde)
      (qcbpBallProj y η (st.z' - st.zTilde) + st.zTilde)).1 = st.x' :=
    congrArg QCBPAdmmState.x' hfix
  have hz'_eq : (elimForm1 A (EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) + st.xTilde)
      (qcbpBallProj y η (st.z' - st.zTilde) + st.zTilde)).2 = st.z' :=
    congrArg QCBPAdmmState.z' hfix
  have hxT_eq : st.xTilde + (EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) -
      (elimForm1 A (EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) + st.xTilde)
        (qcbpBallProj y η (st.z' - st.zTilde) + st.zTilde)).1) = st.xTilde :=
    congrArg QCBPAdmmState.xTilde hfix
  have hzT_eq : st.zTilde + (qcbpBallProj y η (st.z' - st.zTilde) -
      (elimForm1 A (EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) + st.xTilde)
        (qcbpBallProj y η (st.z' - st.zTilde) + st.zTilde)).2) = st.zTilde :=
    congrArg QCBPAdmmState.zTilde hfix
  rw [hx_eq, hz_eq] at hx'_eq hz'_eq hxT_eq hzT_eq
  rw [hx'_eq] at hxT_eq
  rw [hz'_eq] at hzT_eq
  have hxx' : st.x' = st.x := by
    have h := congrArg (· - st.xTilde) hxT_eq
    exact (sub_eq_zero.mp (by simpa using h)).symm
  have hzz' : st.z' = st.z := by
    have h := congrArg (· - st.zTilde) hzT_eq
    exact (sub_eq_zero.mp (by simpa using h)).symm
  have helim : elimForm1 A (st.x + st.xTilde) (st.z + st.zTilde) = (st.x, st.z) := by
    ext i
    · simpa [hx_eq, hz_eq, hxx'] using congrFun (congrArg WithLp.ofLp hx'_eq) i
    · simpa [hx_eq, hz_eq, hzz'] using congrFun (congrArg WithLp.ofLp hz'_eq) i
  have hproj : WithLp.toLp 2 (st.x, st.z) =
      qcbpGraphProj A (WithLp.toLp 2 (st.x + st.xTilde, st.z + st.zTilde)) := by
    rw [← helim, toLp_elimForm1_eq_qcbpGraphProj]
  obtain ⟨hgraph, hadj⟩ := (toLp_eq_qcbpGraphProj_iff_kktEqs A _ _ _ _).mp hproj
  have hAxz : A.toEuclideanLin st.x = st.z := sub_eq_zero.mp hgraph
  have hadjTilde : Aᵀ.toEuclideanLin st.zTilde + st.xTilde = 0 := by
    rw [map_add] at hadj
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hadj) i
    simp only [PiLp.add_apply] at hi
    simp only [PiLp.add_apply, PiLp.zero_apply]
    linarith
  have hrp : st.primalRes A = 0 := qcbpPrimalResidual_eq_zero_iff.mpr hAxz
  have hrd_pos : st.dualRes A ρ = 0 := by
    rw [QCBPAdmmState.dualRes, qcbpDualResidual_eq_zero_iff, QCBPAdmmState.dualZ,
      QCBPAdmmState.dualX, ← neg_eq_iff_add_eq_zero.mpr hadjTilde, map_smul, smul_neg]
  have hsub_g : -st.dualX ρ ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj st.x :=
    neg_smul_mem_subdifferential_l1_of_eq_softThreshold hρ (hxx' ▸ hx_eq.symm)
  have hsub_f : -st.dualZ ρ ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) st.z :=
    neg_smul_mem_subdifferential_ball_of_eq_qcbpBallProj hη hρ (hzz' ▸ hz_eq.symm)
  have hrd_neg : qcbpDualResidual A (-st.dualZ ρ) (-st.dualX ρ) = 0 := by
    rw [qcbpDualResidual_def, map_neg, ← neg_add, norm_neg]
    exact hrd_pos
  have hfeas : st.x ∈ qcbpFeasible A y η := mem_qcbpFeasible_iff_mem_closedBall.mpr <| by
    rw [hAxz]
    exact ((mem_subdifferential_qcbpBallIndicator_iff y η st.z (-st.dualZ ρ)).mp hsub_f).1
  have hlink : -Aᵀ.toEuclideanLin (-st.dualZ ρ) = -st.dualX ρ :=
    qcbpDualResidual_eq_zero_iff.mp hrd_neg
  have h1 := (mem_subdifferential_qcbpL1Obj_iff st.x (-st.dualX ρ)).mp hsub_g
  have h2 := (mem_subdifferential_qcbpBallIndicator_iff y η st.z (-st.dualZ ρ)).mp hsub_f
  have hxopt : IsQCBPOptimal A y η st.x := by
    refine ⟨hfeas, fun x' hx' ↦ ?_⟩
    have h2w := h2.2 (A.toEuclideanLin x') (mem_qcbpFeasible_iff_mem_closedBall.mp hx')
    have hlin : ⟪-st.dualX ρ, x'⟫_ℝ ≤ EuclideanSpace.l1Norm x' := by
      rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      calc x' i * (-st.dualX ρ) i ≤ |x' i * (-st.dualX ρ) i| := le_abs_self _
        _ = |(-st.dualX ρ) i| * |x' i| := by rw [abs_mul, mul_comm]
        _ ≤ 1 * |x' i| := mul_le_mul_of_nonneg_right (h1.1 i) (abs_nonneg _)
        _ = |x' i| := one_mul _
    have hadj_inner :
        ⟪-st.dualX ρ, x' - st.x⟫_ℝ = -⟪A.toEuclideanLin x' - st.z, -st.dualZ ρ⟫_ℝ := by
      have hcomm : ⟪Aᵀ.toEuclideanLin (-st.dualZ ρ), x' - st.x⟫_ℝ =
          ⟪x' - st.x, Aᵀ.toEuclideanLin (-st.dualZ ρ)⟫_ℝ := real_inner_comm _ _
      rw [← hlink, ← hAxz, ← map_sub, inner_neg_left, hcomm,
        Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
    rw [inner_sub_right] at hadj_inner
    change EuclideanSpace.l1Norm st.x ≤ EuclideanSpace.l1Norm x'
    linarith [h1.2, h2w, hadj_inner, hlin]
  have hdopt : IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ) := by
    refine ⟨hlink, fun v' μ' hμ' ↦ ?_⟩
    subst hμ'
    have hweak := TauCeti.neg_add_fenchelConjugate_le_add qcbpL1Obj_ne_bot
      (fun w ↦ qcbpBallIndicator_ne_bot y w η) (A := A.toEuclideanLin.toContinuousLinearMap) st.x
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v')
    have h2eq := (mem_subdifferential_qcbpBallIndicator_iff_eq hη y st.z (-st.dualZ ρ)).mp hsub_f
    rw [fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj (-st.dualX ρ),
      VariationalAnalysis.charIndicator_of_mem h1.1, add_zero]
    have hval_eq : ⟪y, -st.dualZ ρ⟫_ℝ + η * ‖-st.dualZ ρ‖ =
        -EuclideanSpace.l1Norm st.x := by
      have hsub_inner : ⟪st.z - y, -st.dualZ ρ⟫_ℝ = ⟪st.z, -st.dualZ ρ⟫_ℝ - ⟪y, -st.dualZ ρ⟫_ℝ :=
        inner_sub_left _ _ _
      have hz_inner : ⟪st.z, -st.dualZ ρ⟫_ℝ = -EuclideanSpace.l1Norm st.x := by
        have hcomm : ⟪A.toEuclideanLin st.x, -st.dualZ ρ⟫_ℝ =
            ⟪-st.dualZ ρ, A.toEuclideanLin st.x⟫_ℝ := real_inner_comm _ _
        rw [← hAxz, hcomm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
          ← neg_neg (⟪_, st.x⟫_ℝ), ← inner_neg_left, hlink, h1.2]
      linarith [h2eq.2]
    by_cases hv' : -Aᵀ.toEuclideanLin v' ∈ qcbpInfBall
    · rw [fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj,
        VariationalAnalysis.charIndicator_of_mem hv', add_zero, ← EReal.coe_neg, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      have h1' : TauCeti.fenchelConjugate TauCeti.strongDualPairing qcbpL1Obj
          (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v').comp
            A.toEuclideanLin.toContinuousLinearMap) = 0 := by
        rw [TauCeti.fenchelConjugate_apply]
        have hcongr : (fun x ↦ TauCeti.strongDualPairing x
            (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v').comp
              A.toEuclideanLin.toContinuousLinearMap) - qcbpL1Obj x) =
            (fun x ↦ (innerₗ _) x (-Aᵀ.toEuclideanLin v') - qcbpL1Obj x) := by
          ext x
          rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
            LinearMap.coe_toContinuousLinearMap', InnerProductSpace.toDual_apply_apply,
            Matrix.inner_toEuclideanLin_eq_inner_transpose, innerₗ_apply_apply,
            inner_neg_right, real_inner_comm x]
        rw [hcongr, ← TauCeti.fenchelConjugate_apply, fenchelConjugate_qcbpL1Obj,
          VariationalAnalysis.charIndicator_of_mem hv']
      have h2' : TauCeti.fenchelConjugate TauCeti.strongDualPairing (qcbpBallIndicator y η)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v') =
          ((⟪y, v'⟫_ℝ + η * ‖v'‖ : ℝ) : EReal) := by
        rw [TauCeti.fenchelConjugate_apply]
        have hcongr : (fun z ↦ TauCeti.strongDualPairing z
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v') -
            qcbpBallIndicator y η z) =
            (fun z ↦ (innerₗ _) z v' - qcbpBallIndicator y η z) := by
          ext z
          rw [TauCeti.strongDualPairing_apply, InnerProductSpace.toDual_apply_apply,
            innerₗ_apply_apply, real_inner_comm v']
        rw [hcongr, ← TauCeti.fenchelConjugate_apply, fenchelConjugate_qcbpBallIndicator hη]
      rw [h1', h2', zero_add, LinearMap.coe_toContinuousLinearMap',
        qcbpBallIndicator_of_mem (mem_qcbpFeasible_iff_mem_closedBall.mp hfeas),
        add_zero, qcbpL1Obj_def, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hweak
      linarith
    · rw [fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj,
        VariationalAnalysis.charIndicator_of_notMem hv',
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.neg_top]
      exact bot_le
  have hgap : st.dualityGap A y η ρ = 0 :=
    ((kkt_stopping_criterion_iff A y η st.x st.z (-st.dualZ ρ) (-st.dualX ρ)).mpr
      ⟨hxopt, hAxz, hlink, hdopt, hsub_g, hsub_f⟩).2.2
  exact ⟨hxx', hzz', hAxz, hrp, hrd_pos, hgap, hxopt, hdopt⟩

/-- **Zero-tolerance termination soundness**: if `0 ≤ η`, `0 < ρ`, and
`runQCBPAdmm A y η ρ maxIter 0 0 0 st₀ = some st`, then `st` achieves `r_p = 0`, `r_d = 0`,
`δ_g = 0`, primal optimality `IsQCBPOptimal A y η st.x`, and dual optimality
`IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ)`. -/
theorem isQCBPOptimal_dualOptimal_of_runQCBPAdmm_eq_some (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η ρ : ℝ} (hη : 0 ≤ η) (_hρ : 0 < ρ)
    (maxIter : ℕ) (st₀ st : QCBPAdmmState m d)
    (hrun : runQCBPAdmm A y η ρ maxIter 0 0 0 st₀ = some st) :
    st.primalRes A = 0 ∧ st.dualRes A ρ = 0 ∧ st.dualityGap A y η ρ = 0 ∧
      IsQCBPOptimal A y η st.x ∧
      IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ) := by
  have hstop : qcbpAdmmStopCheck A y η ρ 0 0 0 st := by
    induction maxIter generalizing st₀ with
    | zero =>
      simp only [runQCBPAdmm] at hrun
      split_ifs at hrun with hchk
      cases hrun
      exact hchk
    | succ n ih =>
      simp only [runQCBPAdmm] at hrun
      split_ifs at hrun with hchk
      · cases hrun
        exact hchk
      · exact ih _ hrun
  have hrp : st.primalRes A = 0 :=
    le_antisymm hstop.1 (qcbpPrimalResidual_nonneg A st.x st.z)
  have hrd : st.dualRes A ρ = 0 :=
    le_antisymm hstop.2.1 (qcbpDualResidual_nonneg A (st.dualZ ρ) (st.dualX ρ))
  have hrd_neg : qcbpDualResidual A (-st.dualZ ρ) (-st.dualX ρ) = 0 := by
    rw [qcbpDualResidual_def, map_neg, ← neg_add, norm_neg]
    exact hrd
  have hgap_nonneg : 0 ≤ st.dualityGap A y η ρ :=
    qcbpDualityGap_nonneg_of_residuals_zero hη hrp hrd_neg
  have hgap : st.dualityGap A y η ρ = 0 := le_antisymm hstop.2.2 hgap_nonneg
  obtain ⟨hxopt, _, _, hdopt, _, _⟩ :=
    (kkt_stopping_criterion_iff A y η st.x st.z (-st.dualZ ρ) (-st.dualX ρ)).mp
      ⟨hrp, hrd_neg, hgap⟩
  exact ⟨hrp, hrd, hgap, hxopt, hdopt⟩

/-- Concrete non-degenerate convergence witness in dimensions `m = 1 < d = 2`: at the fixed-point
state `(x, z) = ((1, 0), [1])`, `(x', z') = ((1, 0), [1])`, `(x̃, z̃) = ((-1, -1), [1])` for
`A = [1, 1]`, `y = [2]`, `η = 1`, `ρ = 1`, `runQCBPAdmm` terminates in 1 step (`maxIter = 0`)
and certifies primal and dual QCBP optimality. -/
theorem exists_runQCBPAdmm_converges_fin :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 1)) (η ρ : ℝ)
      (st : QCBPAdmmState 1 2),
      0 < η ∧ 0 < ρ ∧
      runQCBPAdmm A y η ρ 0 0 0 0 st = some st ∧
      st.primalRes A = 0 ∧ st.dualRes A ρ = 0 ∧ st.dualityGap A y η ρ = 0 ∧
      IsQCBPOptimal A y η st.x ∧
      IsQCBPDualOptimal A y η (-st.dualZ ρ) (-st.dualX ρ) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let η : ℝ := 1
  let ρ : ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let xTilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let zTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let st : QCBPAdmmState 1 2 :=
    { x := x, z := z, x' := x, z' := z, xTilde := xTilde, zTilde := zTilde }
  have hsoft : EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) = x := by
    ext i
    fin_cases i
    · simp [st, x, xTilde, ρ, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]; norm_num
    · simp [st, x, xTilde, ρ, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
  have hball : qcbpBallProj y η (st.z' - st.zTilde) = z := by
    have hnorm : ‖(st.z' - st.zTilde) - y‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [st, z, zTilde, y, PiLp.sub_apply, Real.norm_eq_abs, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [qcbpBallProj_of_lt_norm_sub zero_le_one (by rw [hnorm]; norm_num [η]), hnorm]
    ext i; fin_cases i
    simp only [st, z, zTilde, y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    norm_num
  have helim : elimForm1 A (x + st.xTilde) (z + st.zTilde) = (x, z) := by
    have hproj : WithLp.toLp 2 (x, z) =
        qcbpGraphProj A (WithLp.toLp 2 (x + st.xTilde, z + st.zTilde)) := by
      rw [toLp_eq_qcbpGraphProj_iff_kktEqs]
      constructor
      · ext i; fin_cases i; simp [A, x, z, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · ext i; fin_cases i <;>
          simp [st, A, x, z, xTilde, zTilde, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    apply WithLp.toLp_injective 2
    rw [toLp_elimForm1_eq_qcbpGraphProj, ← hproj]
  have hfix : qcbpAdmmStep A y η ρ st = st := by
    ext i
    · exact congrFun (congrArg WithLp.ofLp hsoft) i
    · exact congrFun (congrArg WithLp.ofLp hball) i
    · have h1 := congrArg Prod.fst helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h1]
    · have h2 := congrArg Prod.snd helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h2]
    · have h1 := congrArg Prod.fst helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h1, sub_self, add_zero]
    · have h2 := congrArg Prod.snd helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h2, sub_self, add_zero]
  obtain ⟨_, _, _, hrp, hrd, hgap, hxopt, hdopt⟩ :=
    isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq A y zero_le_one zero_lt_one hfix
  have hrun : runQCBPAdmm A y η ρ 0 0 0 0 st = some st := by
    simp only [runQCBPAdmm, qcbpAdmmStopCheck, hfix, hrp, hrd, hgap, EReal.coe_zero, le_refl,
      and_self, ↓reduceIte, ρ, η]
  exact ⟨A, y, η, ρ, st, zero_lt_one, zero_lt_one, hrun, hrp, hrd, hgap, hxopt, hdopt⟩

/-- Counterexample in dimensions `m = 1 < d = 2` at the exact ADMM fixed point of
`exists_runQCBPAdmm_converges_fin`: evaluating the duality gap with unnegated `(v_z, v_x)`
yields `4 ≠ 0`, whereas the KKT dual pair `(-v_z, -v_x)` yields `0`. -/
theorem erratum_algDualityGapSign_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let η : ℝ := 1
    let ρ : ℝ := 1
    let st : QCBPAdmmState 1 2 :=
      { x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
        z := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
        x' := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
        z' := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
        xTilde := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ))
        zTilde := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) }
    0 < η ∧ 0 < ρ ∧ qcbpAdmmStep A y η ρ st = st ∧
      st.dualityGap A y η ρ = 0 ∧
      qcbpDualityGap A y η st.x st.z (st.dualZ ρ) (st.dualX ρ) = (4 : EReal) ∧
      qcbpDualityGap A y η st.x st.z (st.dualZ ρ) (st.dualX ρ) ≠ 0 := by
  intro A y η ρ st
  have hsoft : EuclideanSpace.softThreshold (1 / ρ) (st.x' - st.xTilde) = st.x := by
    ext i
    fin_cases i
    · simp [st, ρ, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]; norm_num
    · simp [st, ρ, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
  have hball : qcbpBallProj y η (st.z' - st.zTilde) = st.z := by
    have hnorm : ‖(st.z' - st.zTilde) - y‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [st, y, PiLp.sub_apply, Real.norm_eq_abs, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [qcbpBallProj_of_lt_norm_sub zero_le_one (by rw [hnorm]; norm_num [η]), hnorm]
    ext i; fin_cases i
    simp only [st, y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    norm_num
  have helim : elimForm1 A (st.x + st.xTilde) (st.z + st.zTilde) = (st.x, st.z) := by
    have hproj : WithLp.toLp 2 (st.x, st.z) =
        qcbpGraphProj A (WithLp.toLp 2 (st.x + st.xTilde, st.z + st.zTilde)) := by
      rw [toLp_eq_qcbpGraphProj_iff_kktEqs]
      constructor
      · ext i; fin_cases i; simp [st, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · ext i; fin_cases i <;>
          simp [st, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    apply WithLp.toLp_injective 2
    rw [toLp_elimForm1_eq_qcbpGraphProj, ← hproj]
  have hfix : qcbpAdmmStep A y η ρ st = st := by
    ext i
    · exact congrFun (congrArg WithLp.ofLp hsoft) i
    · exact congrFun (congrArg WithLp.ofLp hball) i
    · have h1 := congrArg Prod.fst helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h1]
    · have h2 := congrArg Prod.snd helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h2]
    · have h1 := congrArg Prod.fst helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h1, sub_self, add_zero]
    · have h2 := congrArg Prod.snd helim
      dsimp only [qcbpAdmmStep]
      rw [hsoft, hball, h2, sub_self, add_zero]
  have hgap0 : st.dualityGap A y η ρ = 0 :=
    (isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq A y zero_le_one zero_lt_one hfix).2.2.2.2.2.1
  have hz_mem : st.z ∈ Metric.closedBall y η := by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [st, y, PiLp.sub_apply, Real.norm_eq_abs, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num [η]
  have hvx_mem : st.dualX ρ ∈ qcbpInfBall := by
    intro i; fin_cases i <;> simp [QCBPAdmmState.dualX, st, ρ]
  have hvz_norm : ‖st.dualZ ρ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [QCBPAdmmState.dualZ, st, ρ, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hl1 : EuclideanSpace.l1Norm st.x = 1 := by
    simp [EuclideanSpace.l1Norm_def, st, Fin.sum_univ_two]
  have hyv : ⟪y, st.dualZ ρ⟫_ℝ = 2 := by
    rw [PiLp.inner_apply]; simp [QCBPAdmmState.dualZ, st, y, ρ]
  have hunneg : qcbpDualityGap A y η st.x st.z (st.dualZ ρ) (st.dualX ρ) = (4 : EReal) := by
    rw [qcbpDualityGap_def, qcbpBallIndicator_of_mem hz_mem, add_zero, qcbpL1Obj_def, hl1,
      fenchelConjugate_qcbpBallIndicator (by norm_num [η]), fenchelConjugate_qcbpL1Obj,
      VariationalAnalysis.charIndicator_of_mem hvx_mem, add_zero, hyv, hvz_norm, ← EReal.coe_add]
    norm_num [η]
    rfl
  exact ⟨zero_lt_one, zero_lt_one, hfix, hgap0, hunneg, by
    rw [hunneg]; exact EReal.coe_ne_zero.mpr (by norm_num)⟩

end ConvergenceAndOptimality

end Papers.arxiv_2104_02475

end
