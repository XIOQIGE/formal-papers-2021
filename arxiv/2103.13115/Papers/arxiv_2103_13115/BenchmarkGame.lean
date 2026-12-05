module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2103_13115.GameEquilibrium

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Two-Player Coupled Composite Benchmark Game

Constructs a concrete non-degenerate two-player coupled composite generalized Nash game (`N = 2`,
`d = ![1, 1]`, `m = 1`) satisfying Standing Assumptions 1–4 simultaneously and admitting a
variational generalized Nash equilibrium (and generalized Nash equilibrium), for Section II.A of
Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl,
*"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.benchmarkUnitVec`,
  `Papers.arxiv_2103_13115.benchmarkCouplingBlock`,
  `Papers.arxiv_2103_13115.twoPlayerBenchmarkGame`,
  `Papers.arxiv_2103_13115.twoPlayerBenchmarkGame_pseudogradient_apply`.
- `Papers.arxiv_2103_13115.isStandingAssumption1_twoPlayerBenchmarkGame`,
  `Papers.arxiv_2103_13115.isStandingAssumption2_twoPlayerBenchmarkGame`,
  `Papers.arxiv_2103_13115.isStandingAssumption3_twoPlayerBenchmarkGame`,
  `Papers.arxiv_2103_13115.isStandingAssumption4_twoPlayerBenchmarkGame`,
  `Papers.arxiv_2103_13115.exists_isVariationalGNE_and_isGNE_twoPlayerBenchmarkGame`.

## Source correspondence

Anchored to `Fast-main_v8.tex`, Section II.A (lines 564–643): joint intended-domain witness for
Eq. (1), Standing Assumption 2, Standing Assumption 3, Standing Assumption 4, Eq. (4), and Eq. (6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Non-degenerate two-player coupled benchmark game (`N = 2`, `d = ![1, 1]`, `m = 1`) -/

section BenchmarkGame

/-- Unit basis vector in agent $i$'s one-dimensional strategy space `AgentSpace ![1, 1] i`. -/
def benchmarkUnitVec (i : Fin 2) : AgentSpace ![1, 1] i := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `benchmarkUnitVec`. -/
theorem benchmarkUnitVec_def (i : Fin 2) :
    benchmarkUnitVec i = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem benchmarkUnitVec_apply (i : Fin 2) (r : Fin (![1, 1] i)) :
    benchmarkUnitVec i r = 1 := by rfl

/-- Unit Euclidean norm of `benchmarkUnitVec i`. -/
theorem norm_benchmarkUnitVec (i : Fin 2) : ‖benchmarkUnitVec i‖ = 1 := by
  fin_cases i
  · change ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))‖ = 1; rw [PiLp.norm_eq_of_L2]; simp
  · change ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))‖ = 1; rw [PiLp.norm_eq_of_L2]; simp

/-- Linear coupling block $D_i : \mathbb{R}^1 \to \mathbb{R}^1$ mapping $u_i$ to
$\langle \mathbf{1}_i, u_i \rangle e_0$ for `twoPlayerBenchmarkGame`. -/
noncomputable def benchmarkCouplingBlock (i : Fin 2) :
    AgentSpace ![1, 1] i →L[ℝ] CouplingSpace 1 :=
  (innerSL ℝ (benchmarkUnitVec i)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Definitional unfolding of `benchmarkCouplingBlock`. -/
theorem benchmarkCouplingBlock_def (i : Fin 2) :
    benchmarkCouplingBlock i =
      (innerSL ℝ (benchmarkUnitVec i)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem benchmarkCouplingBlock_apply_zero (i : Fin 2) (ui : AgentSpace ![1, 1] i) :
    benchmarkCouplingBlock i ui 0 = ⟪benchmarkUnitVec i, ui⟫_ℝ := by simp [benchmarkCouplingBlock]

/-- Each `benchmarkCouplingBlock i` is a contraction: $\|D_i u_i\| \le \|u_i\|$. -/
theorem norm_benchmarkCouplingBlock_le (i : Fin 2) (ui : AgentSpace ![1, 1] i) :
    ‖benchmarkCouplingBlock i ui‖ ≤ ‖ui‖ := by
  have he0 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : CouplingSpace 1)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp
  rw [benchmarkCouplingBlock_def, ContinuousLinearMap.smulRight_apply, norm_smul, he0, mul_one,
    innerSL_apply_apply, Real.norm_eq_abs]
  calc |⟪benchmarkUnitVec i, ui⟫_ℝ| ≤ ‖benchmarkUnitVec i‖ * ‖ui‖ := abs_real_inner_le_norm _ _
    _ = ‖ui‖ := by rw [norm_benchmarkUnitVec i, one_mul]

/-- Operator norm bound $\|D_i\|_{\mathrm{op}} \le 1$ for `benchmarkCouplingBlock i`. -/
theorem opNorm_benchmarkCouplingBlock_le (i : Fin 2) : ‖benchmarkCouplingBlock i‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using norm_benchmarkCouplingBlock_le i z

/-- Concrete non-degenerate two-player coupled composite game (`N = 2`, `d = ![1, 1]`, `m = 1`)
with coupled smooth quadratic costs, compact closed-ball indicator potentials
$g_i = \delta_{\overline{B}(0, 1)}$, and shared coupling constraint $u_0 + u_1 \le 1$. -/
noncomputable def twoPlayerBenchmarkGame : CoupledCompositeGame 2 ![1, 1] 1 where
  smoothCost i u :=
    (1 / 2 : ℝ) * ‖u i‖ ^ 2 - 2 * ⟪benchmarkUnitVec i, u i⟫_ℝ + (1 / 2 : ℝ) *
      ⟪benchmarkCouplingBlock i (u i),
        ∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u j)⟫_ℝ
  nonsmoothCost i :=
    VariationalAnalysis.charIndicator (Metric.closedBall (0 : AgentSpace ![1, 1] i) 1)
  couplingBlock := benchmarkCouplingBlock
  couplingRhs _ := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)

@[simp, grind =]
theorem twoPlayerBenchmarkGame_nonsmoothCost (i : Fin 2) :
    twoPlayerBenchmarkGame.nonsmoothCost i =
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : AgentSpace ![1, 1] i) 1) := by rfl

@[simp, grind =]
theorem twoPlayerBenchmarkGame_couplingBlock (i : Fin 2) :
    twoPlayerBenchmarkGame.couplingBlock i = benchmarkCouplingBlock i := by rfl

@[simp, grind =]
theorem twoPlayerBenchmarkGame_couplingRhs (i : Fin 2) :
    twoPlayerBenchmarkGame.couplingRhs i = EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) := by rfl

/-- Standing Assumption 1 holds for `twoPlayerBenchmarkGame`. -/
theorem isStandingAssumption1_twoPlayerBenchmarkGame :
    twoPlayerBenchmarkGame.IsStandingAssumption1 :=
  CoupledCompositeGame.isStandingAssumption1_iff.mpr fun i ↦ by
    have hdom : twoPlayerBenchmarkGame.localDomain i =
        Metric.closedBall (0 : AgentSpace ![1, 1] i) 1 := by
      ext ui; simp [VariationalAnalysis.charIndicator_eq_top_iff]
    exact ⟨⟨VariationalAnalysis.charIndicator_ne_bot _, 0, by simp [twoPlayerBenchmarkGame]⟩,
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_closedBall 0 1),
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr Metric.isClosed_closedBall,
      hdom ▸ isCompact_closedBall (0 : AgentSpace ![1, 1] i) 1,
      hdom ▸ convex_closedBall (0 : AgentSpace ![1, 1] i) 1⟩

private noncomputable def benchmarkTilt (i : Fin 2)
    (u : CollectivePrimalSpace ![1, 1]) : AgentSpace ![1, 1] i :=
  (1 / 2 : ℝ) • (benchmarkCouplingBlock i).adjoint
      (∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u j)) -
    (2 : ℝ) • benchmarkUnitVec i

private lemma unilateral_smoothCost_eq (i : Fin 2) (u : CollectivePrimalSpace ![1, 1]) :
    (fun ui ↦ twoPlayerBenchmarkGame.smoothCost i (twoPlayerBenchmarkGame.updateAction u i ui)) =
      fun ui ↦ (1 / 2 : ℝ) * ‖ui‖ ^ 2 + ⟪benchmarkTilt i u, ui⟫_ℝ := by
  ext ui
  let u' := twoPlayerBenchmarkGame.updateAction u i ui
  have hsum : (∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u' j)) =
      ∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp [u']
      rw [CoupledCompositeGame.updateAction_apply_of_ne _ _ _ (Finset.ne_of_mem_erase hj)]
  have hself : u' i = ui := CoupledCompositeGame.updateAction_apply_self _ _ _ _
  change (1 / 2 : ℝ) * ‖u' i‖ ^ 2 - 2 * ⟪benchmarkUnitVec i, u' i⟫_ℝ + (1 / 2 : ℝ) *
      ⟪benchmarkCouplingBlock i (u' i),
        ∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u' j)⟫_ℝ =
    (1 / 2 : ℝ) * ‖ui‖ ^ 2 + ⟪benchmarkTilt i u, ui⟫_ℝ
  dsimp only [benchmarkTilt]
  rw [hself, hsum, inner_sub_left, inner_smul_left, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, ← real_inner_comm (benchmarkCouplingBlock i ui)]
  simp only [RCLike.conj_to_real]; ring

private lemma half_norm_sq_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]

/-- Standing Assumption 2 holds for `twoPlayerBenchmarkGame`. -/
theorem isStandingAssumption2_twoPlayerBenchmarkGame :
    twoPlayerBenchmarkGame.IsStandingAssumption2 :=
  CoupledCompositeGame.isStandingAssumption2_iff.mpr fun i u ↦ by
    rw [unilateral_smoothCost_eq i u]
    exact ⟨half_norm_sq_convexOn.add ((innerSL ℝ (benchmarkTilt i u)).toLinearMap.convexOn
        convex_univ),
      ((contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)).add
        (innerSL ℝ (benchmarkTilt i u)).contDiff⟩

/-- Standing Assumption 3 holds for `twoPlayerBenchmarkGame`, witnessed by $\mathbf{0}$ where
$(D\mathbf{0} - b)_0 = -1 < 0$. -/
theorem isStandingAssumption3_twoPlayerBenchmarkGame :
    twoPlayerBenchmarkGame.IsStandingAssumption3 :=
  CoupledCompositeGame.isStandingAssumption3_iff.mpr
    ⟨0, CoupledCompositeGame.mem_collectiveDomain_iff.mpr fun _ ↦ by simp [twoPlayerBenchmarkGame],
      fun r ↦ by fin_cases r; simp⟩

private lemma pseudogradient_twoPlayerBenchmarkGame_apply (u : CollectivePrimalSpace ![1, 1])
    (i : Fin 2) :
    twoPlayerBenchmarkGame.pseudogradient u i = u i + benchmarkTilt i u := by
  rw [CoupledCompositeGame.pseudogradient_apply, unilateral_smoothCost_eq i u]
  have hf1 : HasFDerivAt (fun ui : AgentSpace ![1, 1] i ↦ (1 / 2 : ℝ) * ‖ui‖ ^ 2)
      ((1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ (u i)) (u i) :=
    ((hasStrictFDerivAt_norm_sq (u i)).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hf2 : HasFDerivAt (fun ui : AgentSpace ![1, 1] i ↦ ⟪benchmarkTilt i u, ui⟫_ℝ)
      (innerSL ℝ (benchmarkTilt i u)) (u i) :=
    (innerSL ℝ (benchmarkTilt i u)).hasFDerivAt (x := u i)
  have hderiv_eq : (1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ (u i) + innerSL ℝ (benchmarkTilt i u) =
      InnerProductSpace.toDual ℝ (AgentSpace ![1, 1] i) (u i + benchmarkTilt i u) := by
    ext z
    change (1 / 2 : ℝ) * ((2 : ℕ) • ⟪u i, z⟫_ℝ) + ⟪benchmarkTilt i u, z⟫_ℝ =
      ⟪u i + benchmarkTilt i u, z⟫_ℝ
    rw [nsmul_eq_mul, inner_add_left]; push_cast; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr ((hf1.add hf2).congr_fderiv hderiv_eq)).gradient

/-- Explicit coordinatewise pseudogradient formula for `twoPlayerBenchmarkGame`. -/
theorem twoPlayerBenchmarkGame_pseudogradient_apply (u : CollectivePrimalSpace ![1, 1])
    (i : Fin 2) :
    twoPlayerBenchmarkGame.pseudogradient u i = u i +
      ((1 / 2 : ℝ) • (benchmarkCouplingBlock i).adjoint
        (∑ j ∈ Finset.univ.erase i, benchmarkCouplingBlock j (u j)) -
      (2 : ℝ) • benchmarkUnitVec i) :=
  pseudogradient_twoPlayerBenchmarkGame_apply u i

/-- Standing Assumption 4 holds for `twoPlayerBenchmarkGame` with Lipschitz constant $\ell = 2$. -/
theorem isStandingAssumption4_twoPlayerBenchmarkGame :
    twoPlayerBenchmarkGame.IsStandingAssumption4 2 := by
  rw [CoupledCompositeGame.isStandingAssumption4_iff]
  have herase : ∀ i : Fin 2, Finset.univ.erase i = {1 - i} := fun i ↦ by fin_cases i <;> decide
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  have hsq_norm : ∀ w : CollectivePrimalSpace ![1, 1], ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hadj_norm : ∀ (i : Fin 2) (y : CouplingSpace 1),
      ‖(benchmarkCouplingBlock i).adjoint y‖ ≤ ‖y‖ := fun i y ↦ by
    calc ‖(benchmarkCouplingBlock i).adjoint y‖
        ≤ ‖(benchmarkCouplingBlock i).adjoint‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
      _ = ‖benchmarkCouplingBlock i‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (opNorm_benchmarkCouplingBlock_le i) (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  have hdiff : ∀ (i : Fin 2) (u v : CollectivePrimalSpace ![1, 1]),
      (twoPlayerBenchmarkGame.pseudogradient u - twoPlayerBenchmarkGame.pseudogradient v) i =
        (u i - v i) + (1 / 2 : ℝ) • (benchmarkCouplingBlock i).adjoint
          (benchmarkCouplingBlock (1 - i) (u (1 - i) - v (1 - i))) := fun i u v ↦ by
    rw [PiLp.sub_apply, pseudogradient_twoPlayerBenchmarkGame_apply,
      pseudogradient_twoPlayerBenchmarkGame_apply]
    simp only [benchmarkTilt, herase i, Finset.sum_singleton, map_sub]; module
  refine ⟨fun u v ↦ ?_, lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two, hdiff 0 u v, hdiff 1 u v, h10, h11]
    dsimp only [PiLp.sub_apply]
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ← real_inner_comm (benchmarkCouplingBlock 0 (u 0 - v 0))]
    have hcs : |⟪benchmarkCouplingBlock 1 (u 1 - v 1), benchmarkCouplingBlock 0 (u 0 - v 0)⟫_ℝ| ≤
        ‖u 1 - v 1‖ * ‖u 0 - v 0‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_benchmarkCouplingBlock_le 1 _)
        (norm_benchmarkCouplingBlock_le 0 _) (norm_nonneg _) (norm_nonneg _))
    nlinarith [neg_le_of_abs_le hcs, sq_nonneg (‖u 0 - v 0‖ - ‖u 1 - v 1‖)]
  · have hd : ∀ i : Fin 2, ‖(twoPlayerBenchmarkGame.pseudogradient u -
          twoPlayerBenchmarkGame.pseudogradient v) i‖ ≤
        ‖u i - v i‖ + (1 / 2 : ℝ) * ‖u (1 - i) - v (1 - i)‖ := fun i ↦ by
      rw [hdiff i u v]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr; exact (hadj_norm i _).trans (norm_benchmarkCouplingBlock_le (1 - i) _)
    have hsq_le : ‖twoPlayerBenchmarkGame.pseudogradient u -
          twoPlayerBenchmarkGame.pseudogradient v‖ ^ 2 ≤ ((2 : ℝ≥0) * ‖u - v‖) ^ 2 := by
      rw [hsq_norm, mul_pow, hsq_norm (u - v)]
      have h0_sq := pow_le_pow_left₀ (norm_nonneg _) (hd 0) 2
      have h1_sq := pow_le_pow_left₀ (norm_nonneg _) (hd 1) 2
      rw [h10] at h0_sq; rw [h11] at h1_sq
      dsimp only [PiLp.sub_apply] at h0_sq h1_sq ⊢
      simp only [NNReal.coe_ofNat]
      nlinarith [sq_nonneg (‖u 0 - v 0‖ - ‖u 1 - v 1‖), norm_nonneg (u 0 - v 0),
        norm_nonneg (u 1 - v 1)]
    exact le_of_sq_le_sq hsq_le (by positivity)

/-- Joint satisfiability and equilibrium existence check on `twoPlayerBenchmarkGame`: Standing
Assumptions 1–4 hold simultaneously and `twoPlayerBenchmarkGame` admits a variational generalized
Nash equilibrium that is also a generalized Nash equilibrium. -/
theorem exists_isVariationalGNE_and_isGNE_twoPlayerBenchmarkGame :
    ∃ uStar : CollectivePrimalSpace ![1, 1],
      twoPlayerBenchmarkGame.IsVariationalGNE uStar ∧ twoPlayerBenchmarkGame.IsGNE uStar := by
  exact twoPlayerBenchmarkGame.exists_isVariationalGNE_and_isGNE
    isStandingAssumption1_twoPlayerBenchmarkGame
    isStandingAssumption2_twoPlayerBenchmarkGame
    isStandingAssumption3_twoPlayerBenchmarkGame
    isStandingAssumption4_twoPlayerBenchmarkGame

end BenchmarkGame

end Papers.arxiv_2103_13115
