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

public import Papers.arxiv_2103_13115.BenchmarkGame
public import Papers.arxiv_2103_13115.FundamentalRecursion
public import Papers.arxiv_2103_13115.StochasticAlgorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FinCases

/-!
# Genuine-Carrier Counterexamples for Paper Discrepancies

Constructs concrete two-player coupled composite generalized Nash games (`N = 2`, `d = ![1, 1]`,
`m = 1`), communication graphs, diagonal step-size preconditioners, and probability spaces
satisfying Standing Assumptions 1–7 of Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V.
Shanbhag, and Mathias Staudigl, *"A relaxed-inertial forward-backward-forward algorithm for
Stochastic Generalized Nash equilibrium seeking"* (`arXiv:2103.13115v1`), proved under standard
Lean axioms:

1. Under the literal inverted step-size interval $\lambda_{\min}(\Psi) \in (0, \frac{1 - \nu}{2
   \ell_V})$ on `errataQuadraticGame` and `errataSwapGraph`, the RISFBF primal iterates diverge to
   $+\infty$.
2. Under $\frac{2\ell_V}{1-\nu} < \lambda_{\min}(\Psi)$ on `errataSmallCouplingGame` ($\ell =
   1/100 > 0$), `errataScaledGraph`, and `errataQuarterStepSizes`, the warped-resolvent residual
   bound fails if $r_\Psi$ is evaluated via `euclResidualPsi`.
3. On `(errataSmallCouplingGame, errataScaledGraph, errataQuarterStepSizes)` with uniform product
   measure `errataPairMeasure` on `Fin 3 × Fin 3` and zero-mean oracle `errataPerturbedEstimator`,
   the fundamental recursion at $k = 0$ fails on $\{(1, 2)\}$ under unweighted $\|W_0 - U_0\|^2$.
4. On `twoPlayerBenchmarkGame` ($\ell = 2 > 0$, $D_i \neq 0$) and `errataSwapGraph` under Standing
   Assumptions 1–7 and $\frac{2\ell_V}{1 - \nu} < \lambda_{\min}(\Psi)$, the literal Algorithm 1
   Step (2) and Step (3) coordinate formulas differ from the analyzed operator recursion
   Eq. (17).

## Main declarations

- `Papers.arxiv_2103_13115.errataBatchSizes`,
  `Papers.arxiv_2103_13115.isStandingAssumption6_errataBatchSizes`.
- `Papers.arxiv_2103_13115.errataQuadraticGame`, `Papers.arxiv_2103_13115.errataSwapGraph`,
  `Papers.arxiv_2103_13115.errataLargeStepSizes`,
  `Papers.arxiv_2103_13115.counterexample_theorem1_literal_minEigenvalue_interval`.
- `Papers.arxiv_2103_13115.errataSmallCouplingGame`,
  `Papers.arxiv_2103_13115.errataScaledGraph`,
  `Papers.arxiv_2103_13115.errataQuarterStepSizes`,
  `Papers.arxiv_2103_13115.counterexample_lemma4_unweighted_euclResidualPsi`.
- `Papers.arxiv_2103_13115.errataTernaryMeasure`, `Papers.arxiv_2103_13115.errataPairMeasure`,
  `Papers.arxiv_2103_13115.errataPerturbedEstimator`,
  `Papers.arxiv_2103_13115.errataSampleXi`, `Papers.arxiv_2103_13115.errataSampleEta`,
  `Papers.arxiv_2103_13115.isStandingAssumption7_errataPerturbedEstimator`,
  `Papers.arxiv_2103_13115.counterexample_lemma5_unweighted_combinedErr_norm`.
- `Papers.arxiv_2103_13115.alg1LiteralUMd`, `Papers.arxiv_2103_13115.alg1LiteralLamMd`,
  `Papers.arxiv_2103_13115.alg1LiteralMuMd`, `Papers.arxiv_2103_13115.alg1LiteralLamNext`,
  `Papers.arxiv_2103_13115.alg1ErrataStepSizes`,
  `Papers.arxiv_2103_13115.isPositive_alg1ErrataStepSizes`,
  `Papers.arxiv_2103_13115.counterexample_algorithm1_display_vs_eq_alg2`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Section III (Theorem 1, line 826): `errataQuadraticGame`, `errataSwapGraph`,
  `errataLargeStepSizes`, `counterexample_theorem1_literal_minEigenvalue_interval`.
- Section V.A (Lemma 4, lines 1007, 1043, 1049): `errataSmallCouplingGame`,
  `errataScaledGraph`, `errataQuarterStepSizes`,
  `counterexample_lemma4_unweighted_euclResidualPsi`.
- Section V.B (Eq. (20), line 1091 vs line 1218): `errataPairMeasure`,
  `errataPerturbedEstimator`, `counterexample_lemma5_unweighted_combinedErr_norm`.
- Section III (Algorithm 1, lines 762–783 vs Eq. (17), lines 794–798):
  `alg1LiteralUMd`, `alg1LiteralLamMd`, `alg1LiteralMuMd`, `alg1LiteralLamNext`,
  `counterexample_algorithm1_display_vs_eq_alg2`.

## Formalization notes

Documents four statement discrepancies in `arXiv:2103.13115v1`: (1) line 826 writes
$\lambda_{\min}(\Psi) \in (0, \frac{1 - \nu}{2\ell_V})$ in place of $\frac{2\ell_V}{1 - \nu} <
\lambda_{\min}(\Psi)$; (2) lines 1007 and 1049 omit the $\Psi$-subscript on $r_\Psi(x)$; (3)
line 1091 omits the $\Psi^{-1}$-subscript on $\|\mathtt{e}_k\|_{\Psi^{-1}}^2$ in $\Delta M_k$;
and (4) lines 762–783 in the Algorithm 1 display contain index, missing-subscript, and sign errors
relative to Eq. (17) (lines 794–798).
-/

public section

namespace Papers.arxiv_2103_13115

open Filter MeasureTheory MonotoneOperator ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Shared batch schedule and closed-ball / uniform-preconditioner helpers -/

section SharedHelpers

/-- Quadratic mini-batch schedule $S_k = (k + 1)^2$ satisfying Standing Assumption 6. -/
def errataBatchSizes (k : ℕ) : ℕ := (k + 1) ^ 2

/-- Definitional unfolding of `errataBatchSizes`. -/
theorem errataBatchSizes_def (k : ℕ) : errataBatchSizes k = (k + 1) ^ 2 := by rfl

@[simp, grind =]
theorem errataBatchSizes_apply (k : ℕ) : errataBatchSizes k = (k + 1) ^ 2 := by rfl

/-- `errataBatchSizes` satisfies Standing Assumption 6. -/
theorem isStandingAssumption6_errataBatchSizes : IsStandingAssumption6 errataBatchSizes := by
  rw [isStandingAssumption6_iff]
  refine ⟨fun k ↦ Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k),
    fun a b hab ↦ pow_le_pow_left' (Nat.add_le_add_right hab 1) 2, ?_⟩
  simpa [errataBatchSizes_def, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma closedBall_isProper {H : Type*} [NormedAddCommGroup H] :
    VariationalAnalysis.IsProperPotential
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) :=
  ⟨VariationalAnalysis.charIndicator_ne_bot _, 0, by simp⟩

private lemma zero_mem_subdiff_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : H} (hx : x ∈ Metric.closedBall (0 : H) 1) :
    (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) x := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    closedBall_isProper.ne_bot (by simp [hx])).mpr fun z hz ↦ ?_
  have hz_mem : z ∈ Metric.closedBall (0 : H) 1 := by
    by_contra hnot; exact hz (VariationalAnalysis.charIndicator_of_notMem hnot)
  simp [hx, hz_mem]

private lemma closedBall_proximalOp_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) {x : H}
    (hx : x ∈ Metric.closedBall (0 : H) 1) :
    VariationalAnalysis.proximalOp
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) τ x = x := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential closedBall_isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_closedBall (0 : H) 1))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr Metric.isClosed_closedBall) hτ,
    sub_self, smul_zero]
  exact zero_mem_subdiff_closedBall hx

private lemma closedBall_proximalOp_smul_of_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) {e : H} (he : ‖e‖ = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    VariationalAnalysis.proximalOp
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) τ (t • e) = e := by
  have he_mem : e ∈ Metric.closedBall (0 : H) 1 := by simp [he]
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential closedBall_isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_closedBall (0 : H) 1))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr Metric.isClosed_closedBall) hτ]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    closedBall_isProper.ne_bot (by simp [he_mem])).mpr fun z hz ↦ ?_
  have hz_mem : z ∈ Metric.closedBall (0 : H) 1 := by
    by_contra hnot; exact hz (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hznorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem
  have hcs : ⟪z, e⟫_ℝ ≤ 1 := (le_abs_self _).trans
    ((abs_real_inner_le_norm z e).trans (by rw [he, mul_one]; exact hznorm))
  rw [VariationalAnalysis.charIndicator_of_mem he_mem,
    VariationalAnalysis.charIndicator_of_mem hz_mem, EReal.toReal_zero, zero_add,
    innerₗ_apply_apply, show t • e - e = (t - 1) • e by rw [sub_smul, one_smul], smul_smul,
    real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (inv_nonneg.mpr (NNReal.coe_pos.mpr hτ).le) (sub_nonneg.mpr ht)) (by linarith)

private lemma closedBall_proximalOp_smul_of_le_neg_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) {e : H} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ≤ -1) :
    VariationalAnalysis.proximalOp
      (VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1)) τ (t • e) = -e := by
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have h1 := closedBall_proximalOp_smul_of_one_le hτ he' (t := -t) (by linarith)
  rwa [smul_neg, neg_smul, neg_neg] at h1

private lemma norm_sq_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ Set.univ (fun x : E ↦ (c / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  nlinarith [mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))),
    mul_le_mul_of_nonneg_left h1 hc]

private lemma decoupled_game_props {G : CoupledCompositeGame 2 ![1, 1] 1} {ℓ : ℝ≥0}
    (hf : ∀ i u, G.smoothCost i u = ((ℓ : ℝ) / 2) * ‖u i‖ ^ 2)
    (hg : ∀ i, G.nonsmoothCost i =
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : AgentSpace ![1, 1] i) 1))
    (hD : ∀ i, G.couplingBlock i = 0)
    (hb : ∀ i, G.couplingRhs i = EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
    G.IsStandingAssumption1 ∧ G.IsStandingAssumption2 ∧ G.IsStandingAssumption3 ∧
    (∀ u, G.pseudogradient u = (ℓ : ℝ) • u) ∧ G.IsStandingAssumption4 ℓ := by
  have h1 : G.IsStandingAssumption1 := CoupledCompositeGame.isStandingAssumption1_iff.mpr fun i ↦ by
    have hdom : G.localDomain i = Metric.closedBall (0 : AgentSpace ![1, 1] i) 1 := by
      ext ui; simp [hg i, VariationalAnalysis.charIndicator_eq_top_iff]
    rw [hg i]
    exact ⟨closedBall_isProper,
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_closedBall 0 1),
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr Metric.isClosed_closedBall,
      hdom ▸ isCompact_closedBall _ 1, hdom ▸ convex_closedBall _ 1⟩
  have h2 : G.IsStandingAssumption2 := CoupledCompositeGame.isStandingAssumption2_iff.mpr
    fun i u ↦ by
      have heq : (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) =
          fun ui ↦ ((ℓ : ℝ) / 2) * ‖ui‖ ^ 2 := by ext ui; simp [hf]
      rw [heq]; exact ⟨norm_sq_convexOn ℓ.coe_nonneg, contDiff_const.mul (contDiff_norm_sq ℝ)⟩
  have h3 : G.IsStandingAssumption3 := CoupledCompositeGame.isStandingAssumption3_iff.mpr
    ⟨0, CoupledCompositeGame.mem_collectiveDomain_iff.mpr fun i ↦ by simp [hg i],
      fun r ↦ by fin_cases r; simp [hD, hb]⟩
  have hpg : ∀ u, G.pseudogradient u = (ℓ : ℝ) • u := fun u ↦ by
    apply PiLp.ext; intro i
    have heq : (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) =
        fun ui ↦ ((ℓ : ℝ) / 2) * ‖ui‖ ^ 2 := by ext ui; simp [hf]
    have hfd : HasFDerivAt (fun ui : AgentSpace ![1, 1] i ↦ ((ℓ : ℝ) / 2) * ‖ui‖ ^ 2)
        (InnerProductSpace.toDual ℝ (AgentSpace ![1, 1] i) ((ℓ : ℝ) • u i)) (u i) := by
      refine (((hasStrictFDerivAt_norm_sq (u i)).hasFDerivAt).const_mul _).congr_fderiv ?_
      ext z; change ((ℓ : ℝ) / 2) * ((2 : ℕ) • ⟪u i, z⟫_ℝ) = ⟪(ℓ : ℝ) • u i, z⟫_ℝ
      rw [nsmul_eq_mul, real_inner_smul_left]; push_cast; ring
    rw [CoupledCompositeGame.pseudogradient_apply, heq,
      (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient, PiLp.smul_apply]
  have h4 : G.IsStandingAssumption4 ℓ := by
    rw [CoupledCompositeGame.isStandingAssumption4_iff, funext hpg]
    refine ⟨fun u v ↦ ?_, lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_⟩
    · rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_nonneg ℓ.coe_nonneg (sq_nonneg _)
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ℓ.coe_nonneg]
  exact ⟨h1, h2, h3, hpg, h4⟩

private lemma blockCouplingMap_eq_zero_of_zero {G : CoupledCompositeGame 2 ![1, 1] 1}
    (hD : ∀ i, G.couplingBlock i = 0) : G.blockCouplingMap = 0 := by
  ext u i r; simp [hD]

private lemma isStandingAssumption5_two_offDiag {c : ℝ} (hc : 0 < c) :
    IsStandingAssumption5 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else c) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else c
  refine isStandingAssumption5_iff.mpr ⟨by ext i j; dsimp [W]; simp [Function.swap, eq_comm],
    ⟨fun i j ↦ by dsimp [W]; split_ifs <;> linarith, fun u v ↦ ?_⟩⟩
  let : Quiver (Fin 2) := Matrix.toQuiver W
  have h01 : (0 : Fin 2) ⟶ 1 := ⟨by simp [W, hc]⟩
  have h10 : (1 : Fin 2) ⟶ 0 := ⟨by simp [W, hc]⟩
  fin_cases u <;> fin_cases v
  · exact ⟨(Quiver.Path.nil.cons h01).cons h10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons h01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons h10, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons h10).cons h01, by simp⟩

private lemma precondOp_const {s : AgentStepSizes 2} {c : ℝ}
    (hγ : ∀ i, s.γ i = c) (hσ : ∀ i, s.σ i = c) (hτ : ∀ i, s.τ i = c)
    (x : PrimalDualSpace ![1, 1] 1) : precondOp ![1, 1] 1 s x = c⁻¹ • x := by
  apply primalDualSpace_ext <;> ext i r <;> simp [hγ, hσ, hτ]

private lemma invPrecondOp_const {s : AgentStepSizes 2} {c : ℝ}
    (hγ : ∀ i, s.γ i = c) (hσ : ∀ i, s.σ i = c) (hτ : ∀ i, s.τ i = c)
    (x : PrimalDualSpace ![1, 1] 1) : invPrecondOp ![1, 1] 1 s x = c • x := by
  apply primalDualSpace_ext <;> ext i r <;> simp [hγ, hσ, hτ]

end SharedHelpers

/-! ### 1. Divergence under the literal inverted step-size interval -/

section CounterexampleTheorem1

/-- Two-player decoupled quadratic game with $f_i(\mathbf{u}) = \frac{1}{2}\|u_i\|^2$,
$g_i = \delta_{\overline{B}(0, 1)}$, $D_i = 0$, and $b_i = e_0$. -/
noncomputable def errataQuadraticGame : CoupledCompositeGame 2 ![1, 1] 1 where
  smoothCost i u := ((1 : ℝ) / 2) * ‖u i‖ ^ 2
  nonsmoothCost i :=
    VariationalAnalysis.charIndicator (Metric.closedBall (0 : AgentSpace ![1, 1] i) 1)
  couplingBlock _ := 0
  couplingRhs _ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Two-player unit-weight swap adjacency matrix with zero diagonal and unit off-diagonal weights.
-/
def errataSwapGraph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `errataSwapGraph`. -/
theorem errataSwapGraph_def :
    errataSwapGraph = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

/-- Uniform step-size tuple $\gamma_i = \sigma_i = \tau_i = 100$ with $\lambda_{\min}(\Psi) =
1/100$. -/
def errataLargeStepSizes : AgentStepSizes 2 := ⟨fun _ ↦ 100, fun _ ↦ 100, fun _ ↦ 100⟩

/-- Definitional unfolding of `errataLargeStepSizes`. -/
theorem errataLargeStepSizes_def :
    errataLargeStepSizes = ⟨fun _ ↦ 100, fun _ ↦ 100, fun _ ↦ 100⟩ := by rfl

private lemma errataQuadraticGame_all :
    errataQuadraticGame.IsStandingAssumption1 ∧ errataQuadraticGame.IsStandingAssumption2 ∧
    errataQuadraticGame.IsStandingAssumption3 ∧
    (∀ u, errataQuadraticGame.pseudogradient u = ((1 : ℝ≥0) : ℝ) • u) ∧
    errataQuadraticGame.IsStandingAssumption4 1 :=
  decoupled_game_props (ℓ := 1) (fun _ _ ↦ by simp [errataQuadraticGame])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Standing Assumption 1 holds for `errataQuadraticGame`. -/
theorem isStandingAssumption1_errataQuadraticGame : errataQuadraticGame.IsStandingAssumption1 :=
  errataQuadraticGame_all.1

/-- Standing Assumption 2 holds for `errataQuadraticGame`. -/
theorem isStandingAssumption2_errataQuadraticGame : errataQuadraticGame.IsStandingAssumption2 :=
  errataQuadraticGame_all.2.1

/-- Standing Assumption 3 holds for `errataQuadraticGame`. -/
theorem isStandingAssumption3_errataQuadraticGame : errataQuadraticGame.IsStandingAssumption3 :=
  errataQuadraticGame_all.2.2.1

/-- The pseudogradient of `errataQuadraticGame` is the identity operator. -/
@[simp]
theorem pseudogradient_errataQuadraticGame (u : CollectivePrimalSpace ![1, 1]) :
    errataQuadraticGame.pseudogradient u = u := by
  simpa using errataQuadraticGame_all.2.2.2.1 u

/-- Standing Assumption 4 holds for `errataQuadraticGame` with $\ell = 1$. -/
theorem isStandingAssumption4_errataQuadraticGame : errataQuadraticGame.IsStandingAssumption4 1 :=
  errataQuadraticGame_all.2.2.2.2

/-- `0` is the unique variational generalized Nash equilibrium of `errataQuadraticGame`. -/
theorem isVariationalGNE_errataQuadraticGame_iff (uStar : CollectivePrimalSpace ![1, 1]) :
    errataQuadraticGame.IsVariationalGNE uStar ↔ uStar = 0 := by
  rw [CoupledCompositeGame.isVariationalGNE_iff]
  refine ⟨fun ⟨lamStar, hkkt⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · apply PiLp.ext; intro i
    have hsub := (CoupledCompositeGame.isKKTVariationalPair_iff.mp hkkt).2.1 i
    rw [pseudogradient_errataQuadraticGame, show errataQuadraticGame.couplingBlock i = 0 from rfl,
      map_zero, zero_apply, add_zero] at hsub
    dsimp only [errataQuadraticGame] at hsub
    have h0_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (AgentSpace ![1, 1] i)) hsub
      (show VariationalAnalysis.charIndicator _ (0 : AgentSpace ![1, 1] i) ≠ ⊤ by simp)
    have hu_mem : uStar i ∈ Metric.closedBall (0 : AgentSpace ![1, 1] i) 1 := by
      by_contra hnot
      exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (AgentSpace ![1, 1] i)) hsub
        (VariationalAnalysis.charIndicator_of_notMem hnot)
    rw [VariationalAnalysis.charIndicator_of_mem hu_mem,
      VariationalAnalysis.charIndicator_of_mem (Metric.mem_closedBall_self zero_le_one),
      EReal.toReal_zero, zero_add, innerₗ_apply_apply, zero_sub, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_self_eq_norm_sq] at h0_le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0_le (sq_nonneg _)))
  · subst h0
    refine ⟨0, CoupledCompositeGame.isKKTVariationalPair_iff.mpr
      ⟨(ProperCone.nonnegOrthant (Fin 1)).zero_mem, fun i ↦ ?_, ?_⟩⟩
    · rw [pseudogradient_errataQuadraticGame, PiLp.zero_apply,
        show errataQuadraticGame.couplingBlock i = 0 from rfl, map_zero, add_zero, neg_zero]
      exact zero_mem_subdiff_closedBall (Metric.mem_closedBall_self zero_le_one)
    · rw [mem_convexNormalCone_nonnegOrthant_iff_mul_eq_zero]
      exact ⟨(ProperCone.nonnegOrthant (Fin 1)).zero_mem,
        fun r ↦ by fin_cases r; simp [errataQuadraticGame], fun _ ↦ by simp⟩

/-- Standing Assumption 5 holds for `errataSwapGraph`. -/
theorem isStandingAssumption5_errataSwapGraph : IsStandingAssumption5 errataSwapGraph :=
  isStandingAssumption5_two_offDiag zero_lt_one

/-- Exact operator norm $\|\mathbf{L}\|_{\mathrm{op}} = 2$ of `weightedLaplacian errataSwapGraph`.
-/
theorem norm_weightedLaplacian_errataSwapGraph : ‖weightedLaplacian errataSwapGraph‖ = 2 := by
  obtain ⟨hSymm, hIrr⟩ := isStandingAssumption5_iff.mp isStandingAssumption5_errataSwapGraph
  have hdeg : ∀ i : Fin 2, weightedDegree errataSwapGraph i = 1 := fun i ↦ by
    fin_cases i <;> simp [weightedDegree_def, errataSwapGraph_def, Fin.sum_univ_two]
  have hmax : maxWeightedDegree errataSwapGraph = 1 := by
    rw [maxWeightedDegree_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hdeg i).le)
      ((hdeg 0).symm.trans_le (Finset.le_sup' (weightedDegree errataSwapGraph) (Finset.mem_univ 0)))
  have hle : ‖weightedLaplacian errataSwapGraph‖ ≤ 2 := by
    simpa [hmax] using norm_weightedLaplacian_le_two_mul_maxWeightedDegree hSymm hIrr.nonneg
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else -1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
    have h0 : v 0 = 0 := by rw [hv0, PiLp.zero_apply]
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hLv : weightedLaplacian errataSwapGraph v = (2 : ℝ) • v := by
    ext i; rw [weightedLaplacian_apply_eq_sum_sub]
    fin_cases i <;> · dsimp [v, errataSwapGraph]; norm_num [Fin.sum_univ_two]
  have hge := ContinuousLinearMap.le_opNorm (weightedLaplacian errataSwapGraph) v
  rw [hLv, norm_smul, Real.norm_of_nonneg zero_le_two] at hge
  exact le_antisymm hle (le_of_mul_le_mul_right hge hv_pos)

/-- Exact forward Lipschitz constant $\ell_V = 5$ for `(errataQuadraticGame, errataSwapGraph, 1)`.
-/
theorem forwardLipschitzConst_errataQuadraticGame :
    forwardLipschitzConst errataQuadraticGame errataSwapGraph 1 = 5 := by
  ext; rw [forwardLipschitzConst_def, blockCouplingMap_eq_zero_of_zero (fun _ ↦ rfl)]
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm,
    norm_weightedLaplacian_errataSwapGraph, norm_zero]; norm_num

/-- Positivity of `errataLargeStepSizes`. -/
theorem isPositive_errataLargeStepSizes : errataLargeStepSizes.IsPositive := by
  rw [AgentStepSizes.isPositive_iff]; intro _; norm_num [errataLargeStepSizes_def]

/-- Minimum eigenvalue $\lambda_{\min}(\Psi) = 1 / 100$ of `errataLargeStepSizes`. -/
theorem minEigenvalue_errataLargeStepSizes : errataLargeStepSizes.minEigenvalue = 1 / 100 := by
  rw [AgentStepSizes.minEigenvalue_def]; norm_num [errataLargeStepSizes_def]

private lemma risfbf_largeStep_step {c cPrev ρk : ℝ} (hcPrev : 1 ≤ cPrev) (hmono : cPrev ≤ c)
    (k : ℕ) :
    let uOne : CollectivePrimalSpace ![1, 1] := WithLp.toLp 2 benchmarkUnitVec
    let fEst : ℕ → CollectivePrimalSpace ![1, 1] → Unit → CollectivePrimalSpace ![1, 1] :=
      fun _ u _ ↦ errataQuadraticGame.pseudogradient u
    let zk := mkPrimalDual (c • uOne) 0 0 +
      (1 / 2 : ℝ) • (mkPrimalDual (c • uOne) 0 0 - mkPrimalDual (cPrev • uOne) 0 0)
    let ak := stochasticForwardOp errataQuadraticGame errataSwapGraph fEst k zk ()
    let yk := warpedResolvent errataQuadraticGame errataLargeStepSizes
      (zk - invPrecondOp ![1, 1] 1 errataLargeStepSizes ak)
    let bk := stochasticForwardOp errataQuadraticGame errataSwapGraph fEst k yk ()
    (1 - ρk) • zk + ρk • (yk - invPrecondOp ![1, 1] 1 errataLargeStepSizes (bk - ak)) =
      mkPrimalDual (((1 + 99 * ρk) * (c + (1 / 2 : ℝ) * (c - cPrev)) + 99 * ρk) • uOne) 0 0 := by
  intro uOne fEst zk ak yk bk
  let zScalar := c + (1 / 2 : ℝ) * (c - cPrev)
  have hzScalar : 1 ≤ zScalar := by dsimp only [zScalar]; linarith
  have hmk : ∀ t : ℝ, mkPrimalDual (t • uOne) (0 : CollectiveDualSpace 2 1) 0 =
      t • mkPrimalDual uOne 0 0 := fun t ↦ by rw [← mkPrimalDual_smul, smul_zero]
  have hzk : zk = mkPrimalDual (zScalar • uOne) 0 0 := by
    dsimp only [zk, zScalar]; rw [hmk c, hmk cPrev, hmk]; module
  have hD0 := blockCouplingMap_eq_zero_of_zero (G := errataQuadraticGame) fun _ ↦ rfl
  have hak : ak = mkPrimalDual (zScalar • uOne) 0 errataQuadraticGame.stackedCouplingRhs := by
    apply primalDualSpace_ext <;> simp [ak, hzk, fEst, hD0]
  have hinv := invPrecondOp_const (s := errataLargeStepSizes) (c := 100)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have harg : zk - invPrecondOp ![1, 1] 1 errataLargeStepSizes ak =
      mkPrimalDual (((-99) * zScalar) • uOne) 0
        ((-100 : ℝ) • errataQuadraticGame.stackedCouplingRhs) := by
    rw [hinv, hzk, hak, ← mkPrimalDual_smul, ← mkPrimalDual_sub]; congr 1 <;> module
  have hyk : yk = mkPrimalDual (-uOne) 0 0 := by
    have hs := isPositive_errataLargeStepSizes
    apply primalDualSpace_ext
    · apply PiLp.ext; intro i
      rw [primalProj_warpedResolvent isStandingAssumption1_errataQuadraticGame hs, harg]
      have hτ_eq : (⟨errataLargeStepSizes.γ i, (hs.γ_pos i).le⟩ : ℝ≥0) = (100 : ℝ≥0) := by
        ext; rfl
      simp only [hτ_eq, primalProj_mkPrimalDual, PiLp.smul_apply, PiLp.neg_apply]
      dsimp only [errataQuadraticGame]
      exact closedBall_proximalOp_smul_of_le_neg_one (by norm_num) (norm_benchmarkUnitVec i)
        (by linarith)
    · rw [auxProj_warpedResolvent isStandingAssumption1_errataQuadraticGame hs, harg]; simp
    · ext i r; rw [dualProj_warpedResolvent isStandingAssumption1_errataQuadraticGame hs, harg]
      fin_cases r; simp [errataQuadraticGame]
  have hbk : bk = mkPrimalDual (-uOne) 0 errataQuadraticGame.stackedCouplingRhs := by
    apply primalDualSpace_ext <;> simp [bk, hyk, fEst, hD0]
  have hba : invPrecondOp ![1, 1] 1 errataLargeStepSizes (bk - ak) =
      mkPrimalDual ((-100 * (1 + zScalar)) • uOne) 0 0 := by
    rw [hinv, hbk, hak, ← mkPrimalDual_sub, ← mkPrimalDual_smul]; congr 1 <;> module
  rw [hzk, hyk, hba, ← mkPrimalDual_sub, ← mkPrimalDual_smul, ← mkPrimalDual_smul,
    ← mkPrimalDual_add]
  congr 1 <;> module

/-- **Counterexample to the literal inverted step-size interval**: under Standing Assumptions 1–7,
$\nu = 1/2 \in (0, 1)$, $\alpha_k = \bar{\alpha} = 1/2 \in (0, 1)$, and
$\lambda_{\min}(\Psi) = 1/100 \in (0, \frac{1 - \nu}{2\ell_V}) = (0, 1/20)$, the RISFBF primal
iterates diverge to $+\infty$ and fail to converge almost surely to any variational GNE. -/
theorem counterexample_theorem1_literal_minEigenvalue_interval :
    let P : Measure Unit := Measure.dirac ()
    let fEst : ℕ → CollectivePrimalSpace ![1, 1] → Unit → CollectivePrimalSpace ![1, 1] :=
      fun _ u _ ↦ errataQuadraticGame.pseudogradient u
    let ν : ℝ := 1 / 2; let αBar : ℝ := 1 / 2; let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℓVPsi : ℝ := precondLipschitzConst errataQuadraticGame errataSwapGraph 1
      errataLargeStepSizes
    let ρ : ℕ → ℝ := fun k ↦ risfbfRho ν αBar ℓVPsi (α k)
    let x₀ : Unit → PrimalDualSpace ![1, 1] 1 :=
      fun _ ↦ mkPrimalDual (WithLp.toLp 2 benchmarkUnitVec) 0 0
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    IsProbabilityMeasure P ∧ errataQuadraticGame.IsStandingAssumption1 ∧
    errataQuadraticGame.IsStandingAssumption2 ∧ errataQuadraticGame.IsStandingAssumption3 ∧
    errataQuadraticGame.IsStandingAssumption4 1 ∧ IsStandingAssumption5 errataSwapGraph ∧
    IsStandingAssumption6 errataBatchSizes ∧
    IsStandingAssumption7 errataQuadraticGame errataSwapGraph fEst errataBatchSizes
      x₀ x₀ ξ ξ P 1 ∧
    errataLargeStepSizes.IsPositive ∧ ν ∈ Ioo 0 1 ∧
    errataLargeStepSizes.minEigenvalue ∈
      Ioo 0 ((1 - ν) /
        (2 * (forwardLipschitzConst errataQuadraticGame errataSwapGraph 1 : ℝ))) ∧
    (∀ k, 0 < α k ∧ α k ≤ αBar) ∧ αBar < 1 ∧
    Tendsto (fun k ↦ primalProj ![1, 1] 1
      (risfbfX errataQuadraticGame errataSwapGraph errataLargeStepSizes
        fEst α ρ x₀ x₀ ξ ξ k ()) 0 ⟨0, Nat.zero_lt_one⟩) atTop atTop ∧
    ¬ (∀ᵐ ω ∂P, ∃ uStar : CollectivePrimalSpace ![1, 1],
      errataQuadraticGame.IsVariationalGNE uStar ∧
      Tendsto (fun k ↦ primalProj ![1, 1] 1
        (risfbfX errataQuadraticGame errataSwapGraph errataLargeStepSizes
          fEst α ρ x₀ x₀ ξ ξ k ω)) atTop (𝓝 uStar)) := by
  intro P fEst ν αBar α ℓVPsi ρ x₀ ξ
  have hℓVPsi : ℓVPsi = 500 := by
    dsimp only [ℓVPsi]
    rw [precondLipschitzConst_def, forwardLipschitzConst_errataQuadraticGame,
      minEigenvalue_errataLargeStepSizes]
    norm_num
  let ρ₀ : ℝ := risfbfRho (1 / 2) (1 / 2) ℓVPsi (1 / 2)
  have hρ₀ : ρ₀ = 5 / 8016 := by dsimp only [ρ₀]; rw [risfbfRho_def, hℓVPsi]; norm_num
  let uOne : CollectivePrimalSpace ![1, 1] := WithLp.toLp 2 benchmarkUnitVec
  have hind : ∀ k : ℕ, ∃ c cPrev : ℝ, 1 ≤ cPrev ∧ cPrev ≤ c ∧ 1 + (k : ℝ) * (99 * ρ₀) ≤ c ∧
      risfbfX errataQuadraticGame errataSwapGraph errataLargeStepSizes fEst α ρ x₀ x₀ ξ ξ k () =
        mkPrimalDual (c • uOne) 0 0 ∧
      risfbfPrev errataQuadraticGame errataSwapGraph errataLargeStepSizes fEst α ρ x₀ x₀ ξ ξ k () =
        mkPrimalDual (cPrev • uOne) 0 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨1, 1, le_rfl, le_rfl, by simp, by simp [x₀, uOne], by simp [x₀, uOne]⟩
    | succ k ih =>
      obtain ⟨c, cPrev, hcPrev, hmono, hlow, hXk, hPrevk⟩ := ih
      let cNext := (1 + 99 * ρ₀) * (c + (1 / 2 : ℝ) * (c - cPrev)) + 99 * ρ₀
      refine ⟨cNext, c, hcPrev.trans hmono, by dsimp [cNext]; nlinarith [hρ₀],
        by push_cast; dsimp [cNext]; nlinarith [hρ₀], ?_, by simpa [risfbfPrev_succ] using hXk⟩
      simpa only [risfbfX_succ, risfbfZ_eq, risfbfA_eq, risfbfY_eq, risfbfB_eq, hXk, hPrevk] using
        risfbf_largeStep_step (ρk := ρ₀) hcPrev hmono k
  have hdiv : Tendsto (fun k ↦ primalProj ![1, 1] 1
      (risfbfX errataQuadraticGame errataSwapGraph errataLargeStepSizes
        fEst α ρ x₀ x₀ ξ ξ k ()) 0 ⟨0, Nat.zero_lt_one⟩) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ 1 + (k : ℝ) * (99 * ρ₀)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by rw [hρ₀]; positivity))
    refine tendsto_atTop_mono (fun k ↦ ?_) hlin
    obtain ⟨c, _, _, _, hlow, hXk, _⟩ := hind k
    rw [hXk, primalProj_mkPrimalDual, PiLp.smul_apply, show uOne 0 = benchmarkUnitVec 0 from rfl,
      PiLp.smul_apply, benchmarkUnitVec_apply, smul_eq_mul, mul_one]
    exact hlow
  refine ⟨inferInstance, isStandingAssumption1_errataQuadraticGame,
    isStandingAssumption2_errataQuadraticGame, isStandingAssumption3_errataQuadraticGame,
    isStandingAssumption4_errataQuadraticGame, isStandingAssumption5_errataSwapGraph,
    isStandingAssumption6_errataBatchSizes,
    isStandingAssumption7_deterministic errataSwapGraph isStandingAssumption4_errataQuadraticGame
      errataBatchSizes P zero_lt_one measurable_const measurable_const
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const),
    isPositive_errataLargeStepSizes, ⟨by norm_num [ν], by norm_num [ν]⟩,
    by rw [minEigenvalue_errataLargeStepSizes, forwardLipschitzConst_errataQuadraticGame]
       exact ⟨by norm_num, by norm_num [ν]⟩,
    fun _ ↦ ⟨by norm_num [α], le_rfl⟩, by norm_num [αBar], hdiv, fun hae ↦ ?_⟩
  have hunit : ∃ uStar : CollectivePrimalSpace ![1, 1],
      errataQuadraticGame.IsVariationalGNE uStar ∧
      Tendsto (fun k ↦ primalProj ![1, 1] 1
        (risfbfX errataQuadraticGame errataSwapGraph errataLargeStepSizes
          fEst α ρ x₀ x₀ ξ ξ k ())) atTop (𝓝 uStar) := by
    by_contra hnot
    have h0 : P {()} = 0 :=
      measure_mono_null (fun ω hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hnot) (ae_iff.mp hae)
    simp [P] at h0
  obtain ⟨uStar, _, hconv⟩ := hunit
  exact not_tendsto_atTop_of_tendsto_nhds
    ((((PiLp.continuous_apply 2 (fun _ : Fin (![1, 1] 0) ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
      (PiLp.continuous_apply 2 (AgentSpace ![1, 1]) 0)).tendsto uStar).comp hconv) hdiv

end CounterexampleTheorem1

/-! ### 2. Failure of the warped-resolvent residual bound in the unweighted Euclidean norm -/

section CounterexampleLemma4

/-- Two-player game with quadratic smooth cost $f_i(\mathbf{u}) = \frac{1}{200}\|u_i\|^2$
($\ell = 1 / 100 > 0$), unit closed-ball indicator potentials, zero coupling blocks, and unit
coupling right-hand sides. -/
noncomputable def errataSmallCouplingGame : CoupledCompositeGame 2 ![1, 1] 1 where
  smoothCost i u := (1 / 200 : ℝ) * ‖u i‖ ^ 2
  nonsmoothCost i :=
    VariationalAnalysis.charIndicator (Metric.closedBall (0 : AgentSpace ![1, 1] i) 1)
  couplingBlock _ := 0
  couplingRhs _ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Scaled two-player swap graph with off-diagonal weight $1 / 100$. -/
noncomputable def errataScaledGraph : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 100 : ℝ)

/-- Definitional unfolding of `errataScaledGraph`. -/
theorem errataScaledGraph_def :
    errataScaledGraph = Matrix.of fun i j ↦ if i = j then 0 else (1 / 100 : ℝ) := by rfl

/-- Uniform step-size tuple $\gamma_i = \sigma_i = \tau_i = 4$ with $\lambda_{\min}(\Psi) = 1/4$.
-/
def errataQuarterStepSizes : AgentStepSizes 2 := ⟨fun _ ↦ 4, fun _ ↦ 4, fun _ ↦ 4⟩

/-- Definitional unfolding of `errataQuarterStepSizes`. -/
theorem errataQuarterStepSizes_def :
    errataQuarterStepSizes = ⟨fun _ ↦ 4, fun _ ↦ 4, fun _ ↦ 4⟩ := by rfl

private lemma errataSmallCouplingGame_all :
    errataSmallCouplingGame.IsStandingAssumption1 ∧ errataSmallCouplingGame.IsStandingAssumption2 ∧
    errataSmallCouplingGame.IsStandingAssumption3 ∧
    (∀ u, errataSmallCouplingGame.pseudogradient u = ((1 / 100 : ℝ≥0) : ℝ) • u) ∧
    errataSmallCouplingGame.IsStandingAssumption4 (1 / 100) :=
  decoupled_game_props (ℓ := 1 / 100)
    (fun _ _ ↦ by
      simp only [errataSmallCouplingGame, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      norm_num)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Standing Assumption 1 holds for `errataSmallCouplingGame`. -/
theorem isStandingAssumption1_errataSmallCouplingGame :
    errataSmallCouplingGame.IsStandingAssumption1 := errataSmallCouplingGame_all.1

/-- Standing Assumption 2 holds for `errataSmallCouplingGame`. -/
theorem isStandingAssumption2_errataSmallCouplingGame :
    errataSmallCouplingGame.IsStandingAssumption2 := errataSmallCouplingGame_all.2.1

/-- Standing Assumption 3 holds for `errataSmallCouplingGame`. -/
theorem isStandingAssumption3_errataSmallCouplingGame :
    errataSmallCouplingGame.IsStandingAssumption3 := errataSmallCouplingGame_all.2.2.1

/-- The pseudogradient of `errataSmallCouplingGame` is $(1 / 100)\,\mathrm{id}$. -/
@[simp]
theorem pseudogradient_errataSmallCouplingGame (u : CollectivePrimalSpace ![1, 1]) :
    errataSmallCouplingGame.pseudogradient u = (1 / 100 : ℝ) • u := by
  simpa using errataSmallCouplingGame_all.2.2.2.1 u

/-- Standing Assumption 4 holds for `errataSmallCouplingGame` with strictly positive constant
$\ell = 1 / 100 > 0$. -/
theorem isStandingAssumption4_errataSmallCouplingGame :
    errataSmallCouplingGame.IsStandingAssumption4 (1 / 100) := errataSmallCouplingGame_all.2.2.2.2

/-- Standing Assumption 5 holds for `errataScaledGraph`. -/
theorem isStandingAssumption5_errataScaledGraph : IsStandingAssumption5 errataScaledGraph :=
  isStandingAssumption5_two_offDiag (by positivity)

/-- Exact forward Lipschitz constant $\ell_V = 1 / 20$ for `(errataSmallCouplingGame,
errataScaledGraph, 1 / 100)`. -/
theorem forwardLipschitzConst_errataSmallCouplingGame :
    forwardLipschitzConst errataSmallCouplingGame errataScaledGraph (1 / 100) = 1 / 20 := by
  have hscale : weightedLaplacian errataScaledGraph =
      (1 / 100 : ℝ) • weightedLaplacian errataSwapGraph := by
    ext x i; rw [weightedLaplacian_apply_eq_sum_sub, smul_apply, PiLp.smul_apply, smul_eq_mul,
      weightedLaplacian_apply_eq_sum_sub]
    fin_cases i <;> simp [errataScaledGraph_def, errataSwapGraph_def, Fin.sum_univ_two]
  have hnorm : ‖weightedLaplacian errataScaledGraph‖ = 1 / 50 := by
    rw [hscale, norm_smul, norm_weightedLaplacian_errataSwapGraph]; norm_num
  ext; rw [forwardLipschitzConst_def, blockCouplingMap_eq_zero_of_zero (fun _ ↦ rfl)]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
    coe_nnNorm, hnorm, norm_zero]
  norm_num

/-- Positivity of `errataQuarterStepSizes`. -/
theorem isPositive_errataQuarterStepSizes : errataQuarterStepSizes.IsPositive := by
  rw [AgentStepSizes.isPositive_iff]; intro _; norm_num [errataQuarterStepSizes_def]

/-- Minimum eigenvalue $\lambda_{\min}(\Psi) = 1 / 4$ of `errataQuarterStepSizes`. -/
theorem minEigenvalue_errataQuarterStepSizes : errataQuarterStepSizes.minEigenvalue = 1 / 4 := by
  rw [AgentStepSizes.minEigenvalue_def]; norm_num [errataQuarterStepSizes_def]

/-- The origin `0` belongs to $\mathrm{zer}(V + T)$ for `(errataSmallCouplingGame,
errataScaledGraph)`. -/
theorem zero_mem_zeroSet_errataSmallCouplingGame :
    (0 : PrimalDualSpace ![1, 1] 1) ∈
      MonotoneOperator.zeroSet
        (distributedInclusionOp errataSmallCouplingGame errataScaledGraph) := by
  have hD0 := blockCouplingMap_eq_zero_of_zero (G := errataSmallCouplingGame) fun _ ↦ rfl
  rw [mem_zeroSet_distributedInclusionOp_iff, mem_distributedSubdiffOp_iff]
  refine ⟨fun i ↦ ?_, by simp, convexNormalCone_collectiveNonnegOrthant_eq.mpr fun i ↦ ?_⟩
  · simp only [map_neg, primalProj_distributedForwardOp, map_zero,
      pseudogradient_errataSmallCouplingGame, smul_zero, hD0, add_zero, neg_zero, PiLp.zero_apply]
    exact zero_mem_subdiff_closedBall (Metric.mem_closedBall_self zero_le_one)
  · rw [mem_convexNormalCone_nonnegOrthant_iff_mul_eq_zero]
    exact ⟨by simp, fun r ↦ by fin_cases r; simp [errataSmallCouplingGame], fun _ ↦ by simp⟩

private def playerZeroVec (c : ℝ) : PrimalDualSpace ![1, 1] 1 :=
  mkPrimalDual (WithLp.toLp 2 fun i ↦ if i = 0 then c • benchmarkUnitVec i else 0) 0 0

private lemma playerZeroVec_eq_smul (c : ℝ) : playerZeroVec c = c • playerZeroVec 1 := by
  apply primalDualSpace_ext
  · apply PiLp.ext; intro i; by_cases hi : i = 0 <;> simp [playerZeroVec, hi]
  · simp [playerZeroVec]
  · simp [playerZeroVec]

private lemma playerZeroVec_zero : playerZeroVec 0 = 0 := by
  rw [playerZeroVec_eq_smul, zero_smul]

private lemma norm_sq_playerZeroVec (c : ℝ) : ‖playerZeroVec c‖ ^ 2 = c ^ 2 := by
  rw [playerZeroVec, norm_sq_primalDualSpace, primalProj_mkPrimalDual, auxProj_mkPrimalDual,
    dualProj_mkPrimalDual, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [norm_smul, norm_benchmarkUnitVec 0, mul_one, Real.norm_eq_abs, sq_abs]

private lemma warpedResolvent_playerZeroVec {c : ℝ} (hc : 0 ≤ c) :
    warpedResolvent errataSmallCouplingGame errataQuarterStepSizes
      (playerZeroVec c - invPrecondOp ![1, 1] 1 errataQuarterStepSizes
        (distributedForwardOp errataSmallCouplingGame errataScaledGraph (playerZeroVec c))) =
      playerZeroVec (min ((24 / 25 : ℝ) * c) 1) := by
  have hs := isPositive_errataQuarterStepSizes
  have hD0 := blockCouplingMap_eq_zero_of_zero (G := errataSmallCouplingGame) fun _ ↦ rfl
  have hV : distributedForwardOp errataSmallCouplingGame errataScaledGraph (playerZeroVec c) =
      mkPrimalDual
        (WithLp.toLp 2 fun i ↦ if i = 0 then ((1 / 100 : ℝ) * c) • benchmarkUnitVec i else 0)
        0 errataSmallCouplingGame.stackedCouplingRhs := by
    apply primalDualSpace_ext
    · apply PiLp.ext; intro i
      simp only [primalProj_distributedForwardOp, pseudogradient_errataSmallCouplingGame, hD0,
        map_zero, playerZeroVec, primalProj_mkPrimalDual, PiLp.toLp_apply]
      by_cases hi : i = 0
      · simp only [dualProj_mkPrimalDual, zero_apply, add_zero, PiLp.smul_apply, smul_ite,
          smul_zero]
        split_ifs <;> rw [smul_smul]
      · simp [hi]
    · simp [playerZeroVec]
    · simp [playerZeroVec, hD0]
  have harg : playerZeroVec c - invPrecondOp ![1, 1] 1 errataQuarterStepSizes
      (distributedForwardOp errataSmallCouplingGame errataScaledGraph (playerZeroVec c)) =
      mkPrimalDual
        (WithLp.toLp 2 fun i ↦ if i = 0 then ((24 / 25 : ℝ) * c) • benchmarkUnitVec i else 0)
        0 ((-4 : ℝ) • errataSmallCouplingGame.stackedCouplingRhs) := by
    rw [hV, invPrecondOp_const (s := errataQuarterStepSizes) (c := 4)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    apply primalDualSpace_ext
    · apply PiLp.ext; intro i
      simp only [playerZeroVec, map_sub, map_smul, primalProj_mkPrimalDual, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.toLp_apply]
      by_cases hi : i = 0
      · simp only [smul_ite, smul_zero]
        split_ifs <;> (rw [smul_smul, ← sub_smul]; congr 1; ring)
      · simp [hi]
    · simp [playerZeroVec]
    · simp [playerZeroVec]
  apply primalDualSpace_ext
  · apply PiLp.ext; intro i
    rw [primalProj_warpedResolvent isStandingAssumption1_errataSmallCouplingGame hs, harg]
    have hτ_eq : (⟨errataQuarterStepSizes.γ i, (hs.γ_pos i).le⟩ : ℝ≥0) = (4 : ℝ≥0) := by ext; rfl
    have hτ : (0 : ℝ≥0) < 4 := by norm_num
    rw [hτ_eq, primalProj_mkPrimalDual, playerZeroVec, primalProj_mkPrimalDual]
    dsimp only [errataSmallCouplingGame]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]
      have hc24 : 0 ≤ (24 / 25 : ℝ) * c := mul_nonneg (by norm_num) hc
      rcases le_total ((24 / 25 : ℝ) * c) 1 with hc1 | hc1
      · rw [min_eq_left hc1]
        refine closedBall_proximalOp_of_mem hτ ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_benchmarkUnitVec 0, mul_one,
          Real.norm_of_nonneg hc24]
        exact hc1
      · rw [min_eq_right hc1, one_smul]
        exact closedBall_proximalOp_smul_of_one_le hτ (norm_benchmarkUnitVec 0) hc1
    · simp only [hi, ↓reduceIte]
      exact closedBall_proximalOp_of_mem hτ (Metric.mem_closedBall_self zero_le_one)
  · rw [auxProj_warpedResolvent isStandingAssumption1_errataSmallCouplingGame hs, harg]
    simp [playerZeroVec]
  · ext i r; rw [dualProj_warpedResolvent isStandingAssumption1_errataSmallCouplingGame hs, harg]
    fin_cases r; simp [playerZeroVec, errataSmallCouplingGame]

/-- **Counterexample to the unweighted Euclidean residual in the warped-resolvent bound**: under
Standing Assumptions 1–7 ($\ell = 1 / 100 > 0$) and $\frac{2\ell_V}{1 - \nu} = \frac{1}{5} <
\frac{1}{4} = \lambda_{\min}(\Psi)$, at $z_0 = ((2, 0), 0, 0)$ with $u_{\mathrm{err}} = 0$, the
$\Psi$-weighted LHS equals $-1/4$ whereas the unweighted Euclidean RHS equals $-1/2$. -/
theorem counterexample_lemma4_unweighted_euclResidualPsi :
    let P : Measure Unit := Measure.dirac ()
    let fEst : ℕ → CollectivePrimalSpace ![1, 1] → Unit → CollectivePrimalSpace ![1, 1] :=
      fun _ u _ ↦ errataSmallCouplingGame.pseudogradient u
    let ν : ℝ := 1 / 2
    let z₀ : PrimalDualSpace ![1, 1] 1 :=
      mkPrimalDual (WithLp.toLp 2 fun i ↦ if i = 0 then (2 : ℝ) • benchmarkUnitVec i else 0) 0 0
    let aVal := distributedForwardOp errataSmallCouplingGame errataScaledGraph z₀
    let y₀ := warpedResolvent errataSmallCouplingGame errataQuarterStepSizes
      (z₀ - invPrecondOp ![1, 1] 1 errataQuarterStepSizes aVal)
    let uErr := aVal - distributedForwardOp errataSmallCouplingGame errataScaledGraph z₀
    IsProbabilityMeasure P ∧ errataSmallCouplingGame.IsStandingAssumption1 ∧
    errataSmallCouplingGame.IsStandingAssumption2 ∧
    errataSmallCouplingGame.IsStandingAssumption3 ∧
    (0 : ℝ≥0) < 1 / 100 ∧
    errataSmallCouplingGame.IsStandingAssumption4 (1 / 100) ∧
    IsStandingAssumption5 errataScaledGraph ∧
    IsStandingAssumption6 errataBatchSizes ∧
    IsStandingAssumption7 errataSmallCouplingGame errataScaledGraph fEst errataBatchSizes
      (fun _ ↦ z₀) (fun _ ↦ z₀) (fun _ _ ↦ ()) (fun _ _ ↦ ()) P 1 ∧
    errataQuarterStepSizes.IsPositive ∧ ν ∈ Ioo 0 1 ∧
    2 * (forwardLipschitzConst errataSmallCouplingGame errataScaledGraph (1 / 100) : ℝ) / (1 - ν) <
      errataQuarterStepSizes.minEigenvalue ∧
    -metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (z₀ - y₀) ^ 2 = -1 / 4 ∧
    metricNorm (invPrecondOp ![1, 1] 1 errataQuarterStepSizes) uErr ^ 2 -
      (1 / 2) * euclResidualPsi errataSmallCouplingGame errataScaledGraph
        errataQuarterStepSizes z₀ ^ 2 = -1 / 2 ∧
    ¬ (-metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (z₀ - y₀) ^ 2 ≤
      metricNorm (invPrecondOp ![1, 1] 1 errataQuarterStepSizes) uErr ^ 2 -
        (1 / 2) * euclResidualPsi errataSmallCouplingGame errataScaledGraph
          errataQuarterStepSizes z₀ ^ 2) := by
  intro P fEst ν z₀ aVal y₀ uErr
  have hs := isPositive_errataQuarterStepSizes
  have hy₀ : y₀ = playerZeroVec 1 := by
    dsimp only [y₀, aVal]
    rw [show z₀ = playerZeroVec 2 from rfl, warpedResolvent_playerZeroVec (by norm_num)]
    norm_num
  have hdiff : z₀ - y₀ = playerZeroVec 1 := by
    rw [show z₀ = playerZeroVec 2 from rfl, hy₀, playerZeroVec_eq_smul 2]; module
  have hlhs : -metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (z₀ - y₀) ^ 2 = -1 / 4 := by
    rw [metricNorm_sq (isMetricOperator_precondOp hs), precondOp_const (s := errataQuarterStepSizes)
      (c := 4) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), real_inner_smul_right,
      real_inner_self_eq_norm_sq, hdiff, norm_sq_playerZeroVec]; norm_num
  have hrhs : metricNorm (invPrecondOp ![1, 1] 1 errataQuarterStepSizes) uErr ^ 2 -
      (1 / 2) * euclResidualPsi errataSmallCouplingGame errataScaledGraph
        errataQuarterStepSizes z₀ ^ 2 = -1 / 2 := by
    have heucl : euclResidualPsi errataSmallCouplingGame errataScaledGraph
        errataQuarterStepSizes z₀ ^ 2 = 1 := by
      rw [euclResidualPsi_def]; change ‖z₀ - y₀‖ ^ 2 = 1
      rw [hdiff, norm_sq_playerZeroVec]; norm_num
    rw [show uErr = 0 from sub_self aVal, metricNorm_zero, heucl]; norm_num
  refine ⟨inferInstance, isStandingAssumption1_errataSmallCouplingGame,
    isStandingAssumption2_errataSmallCouplingGame, isStandingAssumption3_errataSmallCouplingGame,
    by norm_num, isStandingAssumption4_errataSmallCouplingGame,
    isStandingAssumption5_errataScaledGraph, isStandingAssumption6_errataBatchSizes,
    isStandingAssumption7_deterministic errataScaledGraph
      isStandingAssumption4_errataSmallCouplingGame errataBatchSizes P zero_lt_one
      measurable_const measurable_const (fun _ ↦ measurable_const) (fun _ ↦ measurable_const),
    hs, ⟨by norm_num [ν], by norm_num [ν]⟩,
    by rw [forwardLipschitzConst_errataSmallCouplingGame, minEigenvalue_errataQuarterStepSizes]
       norm_num [ν],
    hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end CounterexampleLemma4

/-! ### 3. Failure of the fundamental recursion under unweighted $\|\mathtt{e}_k\|^2$ -/

section CounterexampleLemma5

/-- Uniform probability measure on `Fin 3`, assigning weight $1/3$ to each outcome. -/
noncomputable def errataTernaryMeasure : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • ∑ θ : Fin 3, Measure.dirac θ

/-- Definitional unfolding of `errataTernaryMeasure`. -/
theorem errataTernaryMeasure_def :
    errataTernaryMeasure = (1 / 3 : ℝ≥0∞) • ∑ θ : Fin 3, Measure.dirac θ := by rfl

private lemma errataTernaryMeasure_singleton (θ : Fin 3) :
    errataTernaryMeasure {θ} = 1 / 3 := by
  rw [errataTernaryMeasure_def, Fin.sum_univ_three]; fin_cases θ <;> simp

/-- `errataTernaryMeasure` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureErrataTernaryMeasure :
    IsProbabilityMeasure errataTernaryMeasure := by
  refine ⟨?_⟩; rw [errataTernaryMeasure_def, Fin.sum_univ_three]
  simp only [smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, one_div, ENNReal.inv_mul_cancel] <;> norm_num

/-- Product uniform probability measure on `Fin 3 × Fin 3`, assigning weight $1/9$ to each pair.
-/
noncomputable def errataPairMeasure : Measure (Fin 3 × Fin 3) :=
  errataTernaryMeasure.prod errataTernaryMeasure

/-- Definitional unfolding of `errataPairMeasure`. -/
theorem errataPairMeasure_def :
    errataPairMeasure = errataTernaryMeasure.prod errataTernaryMeasure := by rfl

/-- `errataPairMeasure` is a probability measure on `Fin 3 × Fin 3`. -/
instance instIsProbabilityMeasureErrataPairMeasure :
    IsProbabilityMeasure errataPairMeasure := by rw [errataPairMeasure_def]; infer_instance

/-- Each outcome $\omega \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ has probability $1/9$. -/
theorem errataPairMeasure_singleton (ω : Fin 3 × Fin 3) : errataPairMeasure {ω} = 1 / 9 := by
  rcases ω with ⟨a, b⟩
  rw [errataPairMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    errataTernaryMeasure_singleton, errataTernaryMeasure_singleton, one_div, one_div,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

/-- Stochastic pseudogradient oracle injecting symmetric zero-mean noise $(-1, 0, +1)$ on player
$0$ at round $k = 0$ and exact pseudogradient for $k \ge 1$. -/
noncomputable def errataPerturbedEstimator :
    ℕ → CollectivePrimalSpace ![1, 1] → Fin 3 → CollectivePrimalSpace ![1, 1]
  | 0, u, θ => errataSmallCouplingGame.pseudogradient u +
      WithLp.toLp 2 fun i ↦ if i = 0 then (((θ : ℕ) : ℝ) - 1) • benchmarkUnitVec i else 0
  | _ + 1, u, _ => errataSmallCouplingGame.pseudogradient u

/-- First-stage sample stream $\xi_0(\omega) = \omega_1$ and $\xi_{k+1}(\omega) = 1$. -/
def errataSampleXi : ℕ → Fin 3 × Fin 3 → Fin 3
  | 0, ω => ω.1
  | _ + 1, _ => 1

/-- Second-stage sample stream $\eta_0(\omega) = \omega_2$ and $\eta_{k+1}(\omega) = 1$. -/
def errataSampleEta : ℕ → Fin 3 × Fin 3 → Fin 3
  | 0, ω => ω.2
  | _ + 1, _ => 1

private lemma stochasticError_errataPerturbed_zero (x : PrimalDualSpace ![1, 1] 1) (θ : Fin 3) :
    stochasticError errataSmallCouplingGame errataScaledGraph errataPerturbedEstimator 0 x θ =
      playerZeroVec (((θ : ℕ) : ℝ) - 1) := by
  rw [stochasticError_eq_mkPrimalDual]; simp only [errataPerturbedEstimator, add_sub_cancel_left]
  rfl

private lemma stochasticError_errataPerturbed_succ (n : ℕ)
    (x : Fin 3 × Fin 3 → PrimalDualSpace ![1, 1] 1) (ζ : Fin 3 × Fin 3 → Fin 3) :
    (fun ω ↦ stochasticError errataSmallCouplingGame errataScaledGraph
      errataPerturbedEstimator (n + 1) (x ω) (ζ ω)) = 0 ∧
    (fun ω ↦ ‖stochasticError errataSmallCouplingGame errataScaledGraph
      errataPerturbedEstimator (n + 1) (x ω) (ζ ω)‖ ^ 2) = 0 := by
  have h1 : (fun ω ↦ stochasticError errataSmallCouplingGame errataScaledGraph
      errataPerturbedEstimator (n + 1) (x ω) (ζ ω)) = 0 := by
    ext ω; simp [stochasticError_eq_mkPrimalDual, errataPerturbedEstimator]
  exact ⟨h1, by ext ω; simp [congr_fun h1 ω]⟩

private lemma integral_errataPairMeasure_errVec {π : Fin 3 × Fin 3 → Fin 3} (hπ : Measurable π)
    (hmap : errataPairMeasure.map π = errataTernaryMeasure) :
    (∫ ω, playerZeroVec (((π ω : ℕ) : ℝ) - 1) ∂errataPairMeasure = 0) ∧
    (∫ ω, ‖playerZeroVec (((π ω : ℕ) : ℝ) - 1)‖ ^ 2 ∂errataPairMeasure = 2 / 3) := by
  have hreal : ∀ θ : Fin 3, errataTernaryMeasure.real {θ} = 1 / 3 := fun θ ↦ by
    rw [measureReal_def, errataTernaryMeasure_singleton]; norm_num
  have hint1 : ∫ θ : Fin 3, playerZeroVec (((θ : ℕ) : ℝ) - 1) ∂errataTernaryMeasure = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hreal, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    rw [playerZeroVec_eq_smul (0 - 1), playerZeroVec_eq_smul (1 - 1), playerZeroVec_eq_smul (2 - 1)]
    module
  have hint2 : ∫ θ : Fin 3, ‖playerZeroVec (((θ : ℕ) : ℝ) - 1)‖ ^ 2 ∂errataTernaryMeasure =
      2 / 3 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hreal, smul_eq_mul, norm_sq_playerZeroVec, Fin.sum_univ_three]; norm_num
  exact ⟨by rw [← hint1, ← hmap,
      integral_map hπ.aemeasurable Measurable.of_discrete.aestronglyMeasurable],
    by rw [← hint2, ← hmap,
      integral_map hπ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]⟩

private lemma indep_snd_fst_errataPairMeasure :
    Indep (MeasurableSpace.comap (Prod.snd : Fin 3 × Fin 3 → Fin 3) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Fin 3 × Fin 3 → Fin 3) inferInstance)
      errataPairMeasure := by
  rw [Indep_iff]; rintro t₁ t₂ ⟨B, _, rfl⟩ ⟨A, _, rfl⟩
  rw [show Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A = A ×ˢ B by ext ⟨a, b⟩; simp [and_comm],
    show Prod.snd ⁻¹' B = (Set.univ : Set (Fin 3)) ×ˢ B by ext ⟨a, b⟩; simp,
    show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Fin 3)) by ext ⟨a, b⟩; simp,
    errataPairMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, mul_one, mul_comm]

/-- Standing Assumption 7 holds for `errataPerturbedEstimator` on `errataPairMeasure` with
$\sigma = 1$ from zero initial states. -/
theorem isStandingAssumption7_errataPerturbedEstimator :
    IsStandingAssumption7 errataSmallCouplingGame errataScaledGraph errataPerturbedEstimator
      errataBatchSizes (fun _ ↦ 0) (fun _ ↦ 0) errataSampleXi errataSampleEta
      errataPairMeasure 1 := by
  have hF0 : risfbfSigmaF (fun _ : Fin 3 × Fin 3 ↦ (0 : PrimalDualSpace ![1, 1] 1))
      (fun _ ↦ 0) errataSampleXi errataSampleEta 0 = ⊥ := by
    simp [risfbfSigmaF_zero, MeasurableSpace.comap_const]
  have hG0 : risfbfSigmaG (fun _ : Fin 3 × Fin 3 ↦ (0 : PrimalDualSpace ![1, 1] 1))
      (fun _ ↦ 0) errataSampleXi errataSampleEta 0 =
      MeasurableSpace.comap (Prod.fst : Fin 3 × Fin 3 → Fin 3) inferInstance := by
    rw [risfbfSigmaG_def, hF0, bot_sup_eq]; rfl
  obtain ⟨hint1, hint1_sq⟩ := integral_errataPairMeasure_errVec measurable_fst
    (by rw [errataPairMeasure_def]; exact Measure.fst_prod)
  obtain ⟨hint2, hint2_sq⟩ := integral_errataPairMeasure_errVec measurable_snd
    (by rw [errataPairMeasure_def]; exact Measure.snd_prod)
  rw [isStandingAssumption7_iff]
  refine ⟨zero_lt_one, measurable_const, measurable_const, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ Measurable.of_discrete, fun k ↦ ?_, fun k x _ _ ↦ ?_, fun k y _ _ ↦ ?_⟩
  · cases k with
    | zero =>
      exact (isStandingAssumption4_errataSmallCouplingGame.continuous.measurable.comp
        measurable_fst).add
        ((Measurable.of_discrete (f := fun θ : Fin 3 ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then (((θ : ℕ) : ℝ) - 1) • benchmarkUnitVec i else 0))).comp
          measurable_snd)
    | succ _ =>
      exact isStandingAssumption4_errataSmallCouplingGame.continuous.measurable.comp measurable_fst
  · cases k with
    | zero =>
      simp only [stochasticError_errataPerturbed_zero, hF0]
      refine ⟨MemLp.of_discrete, by rw [condExp_bot]; exact Eventually.of_forall fun _ ↦ hint1, ?_⟩
      rw [condExp_bot, show (fun ω : Fin 3 × Fin 3 ↦
        ‖playerZeroVec (((errataSampleXi 0 ω : ℕ) : ℝ) - 1)‖ ^ 2) =
        fun ω ↦ ‖playerZeroVec (((ω.1 : ℕ) : ℝ) - 1)‖ ^ 2 from rfl, hint1_sq,
        errataBatchSizes_apply]
      exact Eventually.of_forall fun _ ↦ by norm_num
    | succ n =>
      obtain ⟨herr, hnsq⟩ := stochasticError_errataPerturbed_succ n x (errataSampleXi (n + 1))
      rw [herr, hnsq]
      refine ⟨MemLp.zero, condExp_zero.eventuallyEq,
        condExp_zero.eventuallyEq.le.trans (Eventually.of_forall fun _ ↦ ?_)⟩
      change (0 : ℝ) ≤ 1 ^ 2 / (errataBatchSizes (n + 1) : ℝ); positivity
  · cases k with
    | zero =>
      simp only [stochasticError_errataPerturbed_zero, hG0]
      change MemLp (fun ω : Fin 3 × Fin 3 ↦ playerZeroVec (((ω.2 : ℕ) : ℝ) - 1)) 2 _ ∧
        errataPairMeasure[fun ω : Fin 3 × Fin 3 ↦ playerZeroVec (((ω.2 : ℕ) : ℝ) - 1) | _] =ᵐ[_]
          0 ∧
        errataPairMeasure[fun ω : Fin 3 × Fin 3 ↦ ‖playerZeroVec (((ω.2 : ℕ) : ℝ) - 1)‖ ^ 2 | _]
          ≤ᵐ[_] _
      have hce1 := condExp_indep_eq (Measurable.comap_le measurable_snd)
        (Measurable.comap_le measurable_fst)
        ((Measurable.of_discrete (f := fun θ : Fin 3 ↦
          playerZeroVec (((θ : ℕ) : ℝ) - 1))).stronglyMeasurable.comp_measurable
          (comap_measurable Prod.snd)) indep_snd_fst_errataPairMeasure
      have hce2 := condExp_indep_eq (Measurable.comap_le measurable_snd)
        (Measurable.comap_le measurable_fst)
        ((Measurable.of_discrete (f := fun θ : Fin 3 ↦
          ‖playerZeroVec (((θ : ℕ) : ℝ) - 1)‖ ^ 2)).stronglyMeasurable.comp_measurable
          (comap_measurable Prod.snd)) indep_snd_fst_errataPairMeasure
      refine ⟨MemLp.of_discrete, hce1.trans (Eventually.of_forall fun _ ↦ hint2),
        hce2.le.trans (Eventually.of_forall fun _ ↦ ?_)⟩
      dsimp only [Function.comp_def]; rw [hint2_sq, errataBatchSizes_apply]; norm_num
    | succ n =>
      obtain ⟨herr, hnsq⟩ := stochasticError_errataPerturbed_succ n y (errataSampleEta (n + 1))
      rw [herr, hnsq]
      refine ⟨MemLp.zero, condExp_zero.eventuallyEq,
        condExp_zero.eventuallyEq.le.trans (Eventually.of_forall fun _ ↦ ?_)⟩
      change (0 : ℝ) ≤ 1 ^ 2 / (errataBatchSizes (n + 1) : ℝ); positivity

/-- **Counterexample to the unweighted Euclidean combined-error norm in the fundamental
recursion**: under Standing Assumptions 1–7 ($\ell = 1 / 100 > 0$),
$\frac{2\ell_V}{1 - \nu} = \frac{1}{5} < \frac{1}{4} = \lambda_{\min}(\Psi)$, and
$p = 0 \in \mathrm{zer}(V + T)$, at $k = 0$ and $\omega_0 = (1, 2)$ ($P(\{\omega_0\}) = 1/9$),
replacing $\|W_0 - U_0\|_{\Psi^{-1}}^2$ in $\Delta M_0$ by $\|W_0 - U_0\|^2$ violates the
fundamental recursion (and its $P$-almost sure counterpart). -/
theorem counterexample_lemma5_unweighted_combinedErr_norm :
    let ν : ℝ := 1 / 2; let αBar : ℝ := 1 / 2; let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℓVPsi : ℝ := precondLipschitzConst errataSmallCouplingGame errataScaledGraph (1 / 100)
      errataQuarterStepSizes
    let ρ : ℕ → ℝ := fun k ↦ risfbfRho ν αBar ℓVPsi (α k)
    let x₀ : Fin 3 × Fin 3 → PrimalDualSpace ![1, 1] 1 := fun _ ↦ 0
    let X := risfbfX errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let Xprev := risfbfPrev errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let Z := risfbfZ errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let A := risfbfA errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let Y := risfbfY errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let B := risfbfB errataSmallCouplingGame errataScaledGraph errataQuarterStepSizes
      errataPerturbedEstimator α ρ x₀ x₀ errataSampleXi errataSampleEta
    let p : PrimalDualSpace ![1, 1] 1 := 0
    let uErr := fun ω ↦ A 0 ω - distributedForwardOp errataSmallCouplingGame errataScaledGraph
      (Z 0 ω)
    let wErr := fun ω ↦ B 0 ω - distributedForwardOp errataSmallCouplingGame errataScaledGraph
      (Y 0 ω)
    let unweightedDeltaM0 := fun ω ↦ (3 - ν) * ρ 0 / (1 + ℓVPsi) * ‖wErr ω - uErr ω‖ ^ 2 +
      ν * ρ 0 * metricNorm (invPrecondOp ![1, 1] 1 errataQuarterStepSizes) (uErr ω) ^ 2
    let rhsUnweighted := fun ω ↦
      (1 + α 0) * metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 0 ω - p) ^ 2 -
        α 0 * metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (Xprev 0 ω - p) ^ 2 +
        unweightedDeltaM0 ω + fundamentalDeltaN (ρ 0) (wErr ω) (Y 0 ω) p -
        (ν * ρ 0 / 2) * metricResidualPsi errataSmallCouplingGame errataScaledGraph
          errataQuarterStepSizes (Z 0 ω) ^ 2 +
        α 0 * metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 0 ω - Xprev 0 ω) ^ 2 *
          (2 * α 0 + (3 - ν) * (1 - α 0) / (2 * ρ 0 * (1 + ℓVPsi))) -
        (1 - α 0) * ((3 - ν) / (2 * ρ 0 * (1 + ℓVPsi)) - 1) *
          metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 ω - X 0 ω) ^ 2
    IsProbabilityMeasure errataPairMeasure ∧ errataPairMeasure {(1, 2)} = 1 / 9 ∧
    errataSmallCouplingGame.IsStandingAssumption1 ∧
    errataSmallCouplingGame.IsStandingAssumption2 ∧
    errataSmallCouplingGame.IsStandingAssumption3 ∧
    (0 : ℝ≥0) < 1 / 100 ∧
    errataSmallCouplingGame.IsStandingAssumption4 (1 / 100) ∧
    IsStandingAssumption5 errataScaledGraph ∧
    IsStandingAssumption6 errataBatchSizes ∧
    IsStandingAssumption7 errataSmallCouplingGame errataScaledGraph errataPerturbedEstimator
      errataBatchSizes x₀ x₀ errataSampleXi errataSampleEta errataPairMeasure 1 ∧
    p ∈ MonotoneOperator.zeroSet
      (distributedInclusionOp errataSmallCouplingGame errataScaledGraph) ∧
    errataQuarterStepSizes.IsPositive ∧ ν ∈ Ioo 0 1 ∧
    2 * (forwardLipschitzConst errataSmallCouplingGame errataScaledGraph (1 / 100) : ℝ) / (1 - ν) <
      errataQuarterStepSizes.minEigenvalue ∧
    (∀ k, 0 < α k ∧ α k ≤ αBar) ∧ αBar < 1 ∧
    ¬ (metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 (1, 2) - p) ^ 2 ≤
      rhsUnweighted (1, 2)) ∧
    ¬ (∀ᵐ ω ∂errataPairMeasure,
      metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 ω - p) ^ 2 ≤
        rhsUnweighted ω) := by
  intro ν αBar α ℓVPsi ρ x₀ X Xprev Z A Y B p uErr wErr unweightedDeltaM0 rhsUnweighted
  have hs := isPositive_errataQuarterStepSizes
  let ω₀ : Fin 3 × Fin 3 := (1, 2)
  have hX0 : X 0 ω₀ = 0 := by simp [X, x₀]
  have hPrev0 : Xprev 0 ω₀ = 0 := by simp [Xprev, x₀]
  have hZ0 : Z 0 ω₀ = 0 := by simp [Z, x₀]
  have huErr0 : uErr ω₀ = 0 := by
    dsimp only [uErr, A, Z]
    rw [risfbfA_eq, ← stochasticError_def, stochasticError_errataPerturbed_zero]
    have h1 : (((errataSampleXi 0 ω₀ : ℕ) : ℝ) - 1) = 0 := by norm_num [errataSampleXi, ω₀]
    rw [h1, playerZeroVec_zero]
  have hA0 : A 0 ω₀ = distributedForwardOp errataSmallCouplingGame errataScaledGraph 0 := by
    have h := sub_eq_zero.mp huErr0; rwa [hZ0] at h
  have hY0 : Y 0 ω₀ = 0 := by
    have hy : Y 0 ω₀ = warpedResolvent errataSmallCouplingGame errataQuarterStepSizes
        (Z 0 ω₀ - invPrecondOp ![1, 1] 1 errataQuarterStepSizes (A 0 ω₀)) :=
      risfbfY_eq _ _ _ _ _ _ _ _ _ _ 0 ω₀
    rw [hy, hZ0, hA0, ← playerZeroVec_zero, warpedResolvent_playerZeroVec le_rfl]
    norm_num [playerZeroVec_zero]
  have hwErr0 : wErr ω₀ = playerZeroVec 1 := by
    dsimp only [wErr, B, Y]
    rw [risfbfB_eq, ← stochasticError_def, stochasticError_errataPerturbed_zero]
    congr 1; norm_num [errataSampleEta, ω₀]
  have hB_sub_A : B 0 ω₀ - A 0 ω₀ = playerZeroVec 1 := by
    have hw := hwErr0; dsimp only [wErr] at hw; rw [hY0] at hw
    rw [sub_eq_iff_eq_add'.mp hw, hA0, add_sub_cancel_left]
  have hX1 : X 1 ω₀ = (-4 * ρ 0) • playerZeroVec 1 := by
    have hx1 : X 1 ω₀ = (1 - ρ 0) • Z 0 ω₀ + ρ 0 • (Y 0 ω₀ -
        invPrecondOp ![1, 1] 1 errataQuarterStepSizes (B 0 ω₀ - A 0 ω₀)) :=
      risfbfX_succ _ _ _ _ _ _ _ _ _ _ 0 ω₀
    rw [hx1, hZ0, hY0, hB_sub_A, invPrecondOp_const (s := errataQuarterStepSizes) (c := 4)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), smul_zero, zero_add, zero_sub, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have hX1_sq : metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 ω₀) ^ 2 =
      4 * ρ 0 ^ 2 := by
    rw [metricNorm_sq (isMetricOperator_precondOp hs), precondOp_const (s := errataQuarterStepSizes)
      (c := 4) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), real_inner_smul_right,
      real_inner_self_eq_norm_sq, hX1, norm_smul, mul_pow, norm_sq_playerZeroVec,
      Real.norm_eq_abs, sq_abs]; ring
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs
  have hν_mem : ν ∈ Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hαBar_mem : αBar ∈ Ico 0 1 := ⟨by norm_num [αBar], by norm_num [αBar]⟩
  have hρ0_pos : 0 < ρ 0 := risfbfRho_pos hν_mem hαBar_mem hℓ (α 0)
  have hratio : (3 - ν) / (2 * ρ 0 * (1 + ℓVPsi)) = 4 :=
    (risfbfRho_inv_ratio hν_mem hαBar_mem hℓ (α 0)).trans (by norm_num [α, αBar])
  have hcoeff_M : (3 - ν) * ρ 0 / (1 + ℓVPsi) = 8 * ρ 0 ^ 2 := by
    have h1ℓ : 0 < 1 + ℓVPsi := by linarith
    have hmul : 3 - ν = 8 * ρ 0 * (1 + ℓVPsi) := by
      have := (div_eq_iff (show 2 * ρ 0 * (1 + ℓVPsi) ≠ 0 by positivity)).mp hratio; linarith
    rw [hmul]; field_simp [h1ℓ.ne']
  have hres0 : metricResidualPsi errataSmallCouplingGame errataScaledGraph
      errataQuarterStepSizes 0 = 0 :=
    (metricResidualPsi_eq_zero_iff_mem_zeroSet
      isStandingAssumption1_errataSmallCouplingGame hs).mpr zero_mem_zeroSet_errataSmallCouplingGame
  have hrhs_val : rhsUnweighted ω₀ = 2 * ρ 0 ^ 2 := by
    dsimp only [rhsUnweighted, unweightedDeltaM0, p]
    rw [hX0, hPrev0, hZ0, hY0, huErr0, hwErr0, fundamentalDeltaN_def]
    simp only [sub_zero, metricNorm_zero, inner_zero_right, hres0, hX1_sq, hratio, hcoeff_M,
      norm_sq_playerZeroVec]
    norm_num [α]; ring
  have hnot_pt : ¬ (metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 ω₀ - p) ^ 2 ≤
      rhsUnweighted ω₀) := by
    dsimp only [p]; rw [sub_zero, hX1_sq, hrhs_val]; nlinarith [sq_pos_of_pos hρ0_pos]
  have hnot_ae : ¬ (∀ᵐ ω ∂errataPairMeasure,
      metricNorm (precondOp ![1, 1] 1 errataQuarterStepSizes) (X 1 ω - p) ^ 2 ≤
        rhsUnweighted ω) := fun hae ↦ by
    have h0 : errataPairMeasure {ω₀} = 0 :=
      measure_mono_null (fun ω hω ↦ (Set.mem_singleton_iff.mp hω) ▸ hnot_pt) (ae_iff.mp hae)
    rw [errataPairMeasure_singleton ω₀] at h0; norm_num at h0
  refine ⟨inferInstance, errataPairMeasure_singleton (1, 2),
    isStandingAssumption1_errataSmallCouplingGame, isStandingAssumption2_errataSmallCouplingGame,
    isStandingAssumption3_errataSmallCouplingGame, by norm_num,
    isStandingAssumption4_errataSmallCouplingGame, isStandingAssumption5_errataScaledGraph,
    isStandingAssumption6_errataBatchSizes, isStandingAssumption7_errataPerturbedEstimator,
    zero_mem_zeroSet_errataSmallCouplingGame, hs, hν_mem,
    by rw [forwardLipschitzConst_errataSmallCouplingGame, minEigenvalue_errataQuarterStepSizes]
       norm_num [ν],
    fun _ ↦ ⟨by norm_num [α], le_rfl⟩, by norm_num [αBar], hnot_pt, hnot_ae⟩

end CounterexampleLemma5

/-! ### 4. Discrepancy between literal Algorithm 1 display and `\eqref{eq:alg2}` -/

section CounterexampleAlgorithm1Display

/-- Literal Algorithm 1 Step (2) primal midpoint formula (`Fast-main_v8.tex`, line 769), which
prints $\lambda_{i,k}$ instead of the inertial dual $\lambda^{\mathrm{in}}_{i,k}$. -/
noncomputable def alg1LiteralUMd {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) {s : AgentStepSizes N} (hs : s.IsPositive)
    (fEst : CollectivePrimalSpace d → CollectivePrimalSpace d)
    (x z : PrimalDualSpace d m) (i : Fin N) : AgentSpace d i :=
  VariationalAnalysis.proximalOp (G.nonsmoothCost i) ⟨s.γ i, (hs.γ_pos i).le⟩
    (primalProj d m z i -
      s.γ i • (fEst (primalProj d m z) i + (G.couplingBlock i).adjoint (dualProj d m x i)))

/-- Literal Algorithm 1 Step (2) dual multiplier midpoint formula (`Fast-main_v8.tex`, lines
771–772), taking a scalar $\tau$ without agent subscript. -/
noncomputable def alg1LiteralLamMd {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
    (s : AgentStepSizes N) (τ : ℝ) (z : PrimalDualSpace d m) (i : Fin N) : CouplingSpace m :=
  (ProperCone.nonnegOrthant (Fin m)).proj
    (dualProj d m z i +
      s.τ i • (G.couplingBlock i (primalProj d m z i) - G.couplingRhs i) +
      τ • ∑ j : Fin N, W i j •
        ((auxProj d m z i - auxProj d m z j) - (dualProj d m z i - dualProj d m z j)))

/-- Literal Algorithm 1 Step (2) auxiliary consensus midpoint formula (`Fast-main_v8.tex`,
line 770), which writes $+\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{j,k} -
\lambda^{\mathrm{md}}_{i,k})$. -/
noncomputable def alg1LiteralMuMd {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    (z : PrimalDualSpace d m) (lamMd : Fin N → CouplingSpace m) (i : Fin N) :
    CouplingSpace m :=
  auxProj d m z i + s.σ i • ∑ j : Fin N, W i j • (dualProj d m z j - lamMd i)

/-- Literal Algorithm 1 Step (3) dual multiplier update (`Fast-main_v8.tex`, lines 781–783),
which reverses the signs on $\tau_i D_i(u^{\mathrm{in}}_{i,k} - u^{\mathrm{md}}_{i,k})$ and
$-\tau_i \sum_j w_{i,j}[(\mu^{\mathrm{md}}_{i,k} - \mu^{\mathrm{md}}_{j,k}) -
(\mu^{\mathrm{in}}_{i,k} - \mu^{\mathrm{in}}_{j,k})]$. -/
noncomputable def alg1LiteralLamNext {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
    (s : AgentStepSizes N) (ρk : ℝ) (z : PrimalDualSpace d m)
    (uMd : ∀ i : Fin N, AgentSpace d i) (muMd lamMd : Fin N → CouplingSpace m)
    (i : Fin N) : CouplingSpace m :=
  (1 - ρk) • dualProj d m z i +
    ρk • (lamMd i +
      s.τ i • G.couplingBlock i (primalProj d m z i - uMd i) -
      s.τ i • ∑ j : Fin N, W i j •
        ((muMd i - muMd j) - (auxProj d m z i - auxProj d m z j)) +
      s.τ i • ∑ j : Fin N, W i j •
        ((dualProj d m z i - dualProj d m z j) - (lamMd i - lamMd j)))

/-- Uniform step sizes $\gamma_i = \sigma_i = \tau_i = 1 / 30$ with $\lambda_{\min}(\Psi) = 30 >
28 \ge \frac{2\ell_V}{1 - \nu}$ for `twoPlayerBenchmarkGame` and `errataSwapGraph`. -/
noncomputable def alg1ErrataStepSizes : AgentStepSizes 2 :=
  ⟨fun _ ↦ 1 / 30, fun _ ↦ 1 / 30, fun _ ↦ 1 / 30⟩

/-- Definitional unfolding of `alg1ErrataStepSizes`. -/
theorem alg1ErrataStepSizes_def :
    alg1ErrataStepSizes = ⟨fun _ ↦ 1 / 30, fun _ ↦ 1 / 30, fun _ ↦ 1 / 30⟩ := by rfl

/-- Strict positivity of `alg1ErrataStepSizes`. -/
theorem isPositive_alg1ErrataStepSizes : alg1ErrataStepSizes.IsPositive := by
  rw [AgentStepSizes.isPositive_iff]; intro _; norm_num [alg1ErrataStepSizes_def]

private lemma minEigenvalue_alg1ErrataStepSizes : alg1ErrataStepSizes.minEigenvalue = 30 := by
  rw [AgentStepSizes.minEigenvalue_def]
  have hentry : ∀ i : Fin 2, min (alg1ErrataStepSizes.γ i)⁻¹
      (min (alg1ErrataStepSizes.σ i)⁻¹ (alg1ErrataStepSizes.τ i)⁻¹) = 30 :=
    fun _ ↦ by norm_num [alg1ErrataStepSizes_def]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hentry 0))
    (Finset.le_inf' _ _ fun i _ ↦ (hentry i).ge)

private lemma forwardLipschitzConst_twoPlayerBenchmarkGame_swap_le :
    (forwardLipschitzConst twoPlayerBenchmarkGame errataSwapGraph 2 : ℝ) ≤ 7 := by
  have hbc : ‖twoPlayerBenchmarkGame.blockCouplingMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [CoupledCompositeGame.blockCouplingMap_apply, twoPlayerBenchmarkGame_couplingBlock]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_benchmarkCouplingBlock_le i (u i)) 2
  rw [forwardLipschitzConst_def]; push_cast
  linarith [norm_weightedLaplacian_errataSwapGraph, hbc]

private lemma benchmarkCouplingBlock_adjoint_smul_single (i : Fin 2) (c : ℝ) :
    (benchmarkCouplingBlock i).adjoint (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      c • benchmarkUnitVec i := by
  apply ext_inner_right ℝ; intro z
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_one]
  simp [EuclideanSpace.single, real_inner_smul_left]; ring

private lemma pseudogradient_twoPlayerBenchmarkGame_zero (i : Fin 2) :
    twoPlayerBenchmarkGame.pseudogradient 0 i = (-2 : ℝ) • benchmarkUnitVec i := by
  rw [twoPlayerBenchmarkGame_pseudogradient_apply]
  simp only [PiLp.zero_apply, map_zero, Finset.sum_const_zero, smul_zero, zero_sub, zero_add,
    ← neg_smul]

private lemma proj_smul_single_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (ProperCone.nonnegOrthant (Fin 1)).proj
        (c • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : CouplingSpace 1)) =
      c • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : CouplingSpace 1) :=
  (ProperCone.nonnegOrthant (Fin 1)).proj_of_mem
    (ProperCone.mem_nonnegOrthant_iff.mpr fun r ↦ by fin_cases r; simp [hc])

private lemma single_ne_of_ne {a b : ℝ} (hab : a ≠ b) :
    a • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : CouplingSpace 1) ≠
      b • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : CouplingSpace 1) := by
  intro heq
  have h0 := congr_arg (fun v : CouplingSpace 1 ↦ v 0) heq
  simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte,
    mul_one] at h0
  exact hab h0

/-- **Counterexample distinguishing literal Algorithm 1 (`Fast-main_v8.tex`, lines 769–783) from
`\eqref{eq:alg2}` (lines 794–798)**: on `twoPlayerBenchmarkGame` ($\ell = 2 > 0$, $D_i \neq 0$)
and `errataSwapGraph` under Standing Assumptions 1–7, $\frac{2\ell_V}{1 - \nu} <
\lambda_{\min}(\Psi)$, and nonnegative initial multipliers $\lambda_{i,0} \in \mathbb{R}^m_{\ge 0}$,
at $k = 0$ the literal Algorithm 1 Step (2) updates `alg1LiteralUMd` and `alg1LiteralMuMd` differ
from `\eqref{eq:alg2}` (`primalProj_risfbfY`, `auxProj_risfbfY`), and the literal Step (3) dual
update `alg1LiteralLamNext` differs from `dualProj_risfbfX_succ` both when applied to the
`\eqref{eq:alg2}` midpoint `Y 0 ()` and when applied to the literal Step (2) iterates. -/
theorem counterexample_algorithm1_display_vs_eq_alg2 :
    let e0 : CouplingSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure Unit := Measure.dirac ()
    let fEst : ℕ → CollectivePrimalSpace ![1, 1] → Unit → CollectivePrimalSpace ![1, 1] :=
      fun _ u _ ↦ twoPlayerBenchmarkGame.pseudogradient u
    let ν : ℝ := 1 / 2; let αBar : ℝ := 1 / 2; let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℓVPsi : ℝ := precondLipschitzConst twoPlayerBenchmarkGame errataSwapGraph 2
      alg1ErrataStepSizes
    let ρ : ℕ → ℝ := fun k ↦ risfbfRho ν αBar ℓVPsi (α k)
    let x₀ : Unit → PrimalDualSpace ![1, 1] 1 :=
      fun _ ↦ mkPrimalDual 0 0 (WithLp.toLp 2 fun i ↦ if i = 0 then (2 : ℝ) • e0 else 0)
    let xPrev₀ : Unit → PrimalDualSpace ![1, 1] 1 := fun _ ↦ 0
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let X := risfbfX twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      fEst α ρ x₀ xPrev₀ ξ ξ
    let Z := risfbfZ twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      fEst α ρ x₀ xPrev₀ ξ ξ
    let Y := risfbfY twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      fEst α ρ x₀ xPrev₀ ξ ξ
    let uMdLit := alg1LiteralUMd twoPlayerBenchmarkGame isPositive_alg1ErrataStepSizes
      (fun u ↦ fEst 0 u ()) (X 0 ()) (Z 0 ())
    let lamMdLit := alg1LiteralLamMd twoPlayerBenchmarkGame errataSwapGraph
      alg1ErrataStepSizes (1 / 30) (Z 0 ())
    let muMdLit := alg1LiteralMuMd errataSwapGraph alg1ErrataStepSizes (Z 0 ()) lamMdLit
    IsProbabilityMeasure P ∧ twoPlayerBenchmarkGame.IsStandingAssumption1 ∧
    twoPlayerBenchmarkGame.IsStandingAssumption2 ∧
    twoPlayerBenchmarkGame.IsStandingAssumption3 ∧
    (0 : ℝ≥0) < 2 ∧ twoPlayerBenchmarkGame.IsStandingAssumption4 2 ∧
    IsStandingAssumption5 errataSwapGraph ∧ IsStandingAssumption6 errataBatchSizes ∧
    IsStandingAssumption7 twoPlayerBenchmarkGame errataSwapGraph fEst errataBatchSizes
      x₀ xPrev₀ ξ ξ P 1 ∧
    alg1ErrataStepSizes.IsPositive ∧ ν ∈ Ioo 0 1 ∧
    2 * (forwardLipschitzConst twoPlayerBenchmarkGame errataSwapGraph 2 : ℝ) / (1 - ν) <
      alg1ErrataStepSizes.minEigenvalue ∧
    (∀ k, 0 < α k ∧ α k ≤ αBar) ∧ αBar < 1 ∧
    (∀ i, dualProj ![1, 1] 1 (x₀ ()) i ∈ ProperCone.nonnegOrthant (Fin 1)) ∧
    0 < ρ 0 ∧
    uMdLit 0 ≠ primalProj ![1, 1] 1 (Y 0 ()) 0 ∧
    muMdLit 0 ≠ auxProj ![1, 1] 1 (Y 0 ()) 0 ∧
    alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes (ρ 0) (Z 0 ())
      (fun i ↦ primalProj ![1, 1] 1 (Y 0 ()) i)
      (fun i ↦ auxProj ![1, 1] 1 (Y 0 ()) i)
      (fun i ↦ dualProj ![1, 1] 1 (Y 0 ()) i) 0 ≠ dualProj ![1, 1] 1 (X 1 ()) 0 ∧
    alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes (ρ 0) (Z 0 ())
      uMdLit muMdLit lamMdLit 0 ≠ dualProj ![1, 1] 1 (X 1 ()) 0 := by
  intro e0 P fEst ν αBar α ℓVPsi ρ x₀ xPrev₀ ξ X Z Y uMdLit lamMdLit muMdLit
  have hs := isPositive_alg1ErrataStepSizes
  have h1 := isStandingAssumption1_twoPlayerBenchmarkGame
  have h4 := isStandingAssumption4_twoPlayerBenchmarkGame
  have hZdef : risfbfZ twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      fEst α ρ x₀ xPrev₀ ξ ξ = Z := rfl
  have hYdef : risfbfY twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      fEst α ρ x₀ xPrev₀ ξ ξ = Y := rfl
  have hZ0_u : primalProj ![1, 1] 1 (Z 0 ()) = 0 := by
    apply PiLp.ext; intro i; simp [Z, x₀, xPrev₀]
  have hZ0_mu : auxProj ![1, 1] 1 (Z 0 ()) = 0 := by
    apply PiLp.ext; intro i; simp [Z, x₀, xPrev₀]
  have hZ0_lam0 : dualProj ![1, 1] 1 (Z 0 ()) 0 = (3 : ℝ) • e0 := by
    dsimp only [Z]; rw [dualProj_risfbfZ]
    simp only [risfbfX_zero, risfbfPrev_zero, x₀, xPrev₀, α, dualProj_mkPrimalDual,
      PiLp.toLp_apply, ↓reduceIte, map_zero, PiLp.zero_apply, sub_zero]
    module
  have hZ0_lam1 : dualProj ![1, 1] 1 (Z 0 ()) 1 = 0 := by
    dsimp only [Z]; rw [dualProj_risfbfZ]; simp [x₀, xPrev₀, α]
  have hY0_u0 : primalProj ![1, 1] 1 (Y 0 ()) 0 = (-1 / 30 : ℝ) • benchmarkUnitVec 0 := by
    dsimp only [Y]; rw [primalProj_risfbfY errataSwapGraph h1 hs, hZdef,
      twoPlayerBenchmarkGame_nonsmoothCost]
    have harg : primalProj ![1, 1] 1 (Z 0 ()) 0 - alg1ErrataStepSizes.γ 0 •
          (fEst 0 (primalProj ![1, 1] 1 (Z 0 ())) () 0 +
            (twoPlayerBenchmarkGame.couplingBlock 0).adjoint (dualProj ![1, 1] 1 (Z 0 ()) 0)) =
        (-1 / 30 : ℝ) • benchmarkUnitVec 0 := by
      simp only [hZ0_u, PiLp.zero_apply, fEst, pseudogradient_twoPlayerBenchmarkGame_zero 0,
        twoPlayerBenchmarkGame_couplingBlock, hZ0_lam0, e0,
        benchmarkCouplingBlock_adjoint_smul_single, alg1ErrataStepSizes_def]
      module
    rw [harg]
    refine closedBall_proximalOp_of_mem (Subtype.mk_lt_mk.mpr (hs.γ_pos 0)) ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_benchmarkUnitVec 0, mul_one]
    norm_num
  have huMdLit_0 : uMdLit 0 = 0 := by
    dsimp only [uMdLit, alg1LiteralUMd]
    rw [twoPlayerBenchmarkGame_nonsmoothCost]
    have hX0_lam0 : dualProj ![1, 1] 1 (X 0 ()) 0 = (2 : ℝ) • e0 := by simp [X, x₀]
    have harg : primalProj ![1, 1] 1 (Z 0 ()) 0 - alg1ErrataStepSizes.γ 0 •
          (fEst 0 (primalProj ![1, 1] 1 (Z 0 ())) () 0 +
            (twoPlayerBenchmarkGame.couplingBlock 0).adjoint (dualProj ![1, 1] 1 (X 0 ()) 0)) =
        0 := by
      simp only [hZ0_u, PiLp.zero_apply, fEst, pseudogradient_twoPlayerBenchmarkGame_zero 0,
        twoPlayerBenchmarkGame_couplingBlock, hX0_lam0, e0,
        benchmarkCouplingBlock_adjoint_smul_single, alg1ErrataStepSizes_def]
      module
    rw [harg]
    exact closedBall_proximalOp_of_mem (Subtype.mk_lt_mk.mpr (hs.γ_pos 0))
      (Metric.mem_closedBall_self zero_le_one)
  have hY0_lam0 : dualProj ![1, 1] 1 (Y 0 ()) 0 = (173 / 60 : ℝ) • e0 := by
    dsimp only [Y]; rw [dualProj_risfbfY errataSwapGraph h1 hs, hZdef]
    refine Eq.trans (congr_arg _ ?_) (proj_smul_single_of_nonneg (by norm_num))
    ext r; fin_cases r
    simp [Fin.sum_univ_two, hZ0_u, hZ0_mu, hZ0_lam0, hZ0_lam1, errataSwapGraph_def,
      alg1ErrataStepSizes_def, e0]
    norm_num
  have hY0_lam1 : dualProj ![1, 1] 1 (Y 0 ()) 1 = (1 / 12 : ℝ) • e0 := by
    dsimp only [Y]; rw [dualProj_risfbfY errataSwapGraph h1 hs, hZdef]
    refine Eq.trans (congr_arg _ ?_) (proj_smul_single_of_nonneg (by norm_num))
    ext r; fin_cases r
    simp [Fin.sum_univ_two, hZ0_u, hZ0_mu, hZ0_lam0, hZ0_lam1, errataSwapGraph_def,
      alg1ErrataStepSizes_def, e0]
    norm_num
  have hlamMdLit_eq : ∀ i, lamMdLit i = dualProj ![1, 1] 1 (Y 0 ()) i := fun i ↦ by
    dsimp only [lamMdLit, alg1LiteralLamMd, Y]
    rw [dualProj_risfbfY errataSwapGraph h1 hs, hZdef]
    exact congr_arg _ (by simp [alg1ErrataStepSizes_def])
  have hY0_mu : ∀ i : Fin 2, auxProj ![1, 1] 1 (Y 0 ()) i =
      (if i = 0 then (-1 / 10 : ℝ) else 1 / 10) • e0 := fun i ↦ by
    dsimp only [Y]; rw [auxProj_risfbfY errataSwapGraph h1 hs, hZdef]
    ext r; fin_cases r; fin_cases i
    · simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hZ0_lam1, errataSwapGraph_def,
        alg1ErrataStepSizes_def, e0]; norm_num
    · simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hZ0_lam1, errataSwapGraph_def,
        alg1ErrataStepSizes_def, e0]; norm_num
  have hmuMdLit : ∀ i : Fin 2, muMdLit i =
      (if i = 0 then (-173 / 1800 : ℝ) else 35 / 360) • e0 := fun i ↦ by
    dsimp only [muMdLit, alg1LiteralMuMd]
    rw [hlamMdLit_eq i]
    ext r; fin_cases r; fin_cases i
    · simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam1, hY0_lam0, errataSwapGraph_def,
        alg1ErrataStepSizes_def, e0]; norm_num
    · simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hY0_lam1, errataSwapGraph_def,
        alg1ErrataStepSizes_def, e0]; norm_num
  have hX1_lam0 : dualProj ![1, 1] 1 (X 1 ()) 0 =
      ((1 - ρ 0) * 3 + ρ 0 * (1297 / 450)) • e0 := by
    have hD : twoPlayerBenchmarkGame.couplingBlock 0
        (primalProj ![1, 1] 1 (Y 0 ()) 0 - primalProj ![1, 1] 1 (Z 0 ()) 0) =
        benchmarkCouplingBlock 0 ((-1 / 30 : ℝ) • benchmarkUnitVec 0) := by
      rw [twoPlayerBenchmarkGame_couplingBlock, hY0_u0, hZ0_u, PiLp.zero_apply, sub_zero]
    dsimp only [X]; rw [dualProj_risfbfX_succ, hZdef, hYdef, hD]
    ext r; fin_cases r
    simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hZ0_lam1, hY0_mu 0, hY0_mu 1,
      hY0_lam0, hY0_lam1, errataSwapGraph_def, alg1ErrataStepSizes_def,
      norm_benchmarkUnitVec 0, e0]
    ring
  have hLit1_lam0 : alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      (ρ 0) (Z 0 ()) (fun i ↦ primalProj ![1, 1] 1 (Y 0 ()) i)
      (fun i ↦ auxProj ![1, 1] 1 (Y 0 ()) i) (fun i ↦ dualProj ![1, 1] 1 (Y 0 ()) i) 0 =
      ((1 - ρ 0) * 3 + ρ 0 * (652 / 225)) • e0 := by
    have hD : twoPlayerBenchmarkGame.couplingBlock 0
        (primalProj ![1, 1] 1 (Z 0 ()) 0 - primalProj ![1, 1] 1 (Y 0 ()) 0) =
        benchmarkCouplingBlock 0 ((1 / 30 : ℝ) • benchmarkUnitVec 0) := by
      rw [twoPlayerBenchmarkGame_couplingBlock, hZ0_u, hY0_u0, PiLp.zero_apply, zero_sub,
        ← neg_smul]
      congr 2; norm_num
    dsimp only [alg1LiteralLamNext]; rw [hD]
    ext r; fin_cases r
    simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hZ0_lam1, hY0_mu 0, hY0_mu 1,
      hY0_lam0, hY0_lam1, errataSwapGraph_def, alg1ErrataStepSizes_def,
      norm_benchmarkUnitVec 0, e0]
    ring
  have hLit2_lam0 : alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      (ρ 0) (Z 0 ()) uMdLit muMdLit lamMdLit 0 =
      ((1 - ρ 0) * 3 + ρ 0 * (6517 / 2250)) • e0 := by
    have hD : twoPlayerBenchmarkGame.couplingBlock 0
        (primalProj ![1, 1] 1 (Z 0 ()) 0 - uMdLit 0) = 0 := by
      rw [twoPlayerBenchmarkGame_couplingBlock, hZ0_u, huMdLit_0, PiLp.zero_apply, sub_self,
        map_zero]
    dsimp only [alg1LiteralLamNext]; rw [hD]
    ext r; fin_cases r
    simp [Fin.sum_univ_two, hZ0_mu, hZ0_lam0, hZ0_lam1, hmuMdLit 0, hmuMdLit 1,
      hlamMdLit_eq 0, hlamMdLit_eq 1, hY0_lam0, hY0_lam1, errataSwapGraph_def,
      alg1ErrataStepSizes_def, e0]
    ring
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs
  have hν_mem : ν ∈ Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hαBar_mem : αBar ∈ Ico 0 1 := ⟨by norm_num [αBar], by norm_num [αBar]⟩
  have hρ0_pos : 0 < ρ 0 := risfbfRho_pos hν_mem hαBar_mem hℓ (α 0)
  have hu_ne : uMdLit 0 ≠ primalProj ![1, 1] 1 (Y 0 ()) 0 := by
    rw [huMdLit_0, hY0_u0]; intro heq
    have h0 := congr_arg (fun v : AgentSpace ![1, 1] 0 ↦ v ⟨0, Nat.zero_lt_one⟩) heq
    simp only [PiLp.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      benchmarkUnitVec_def] at h0
    norm_num at h0
  have hmu_ne : muMdLit 0 ≠ auxProj ![1, 1] 1 (Y 0 ()) 0 := by
    rw [hmuMdLit 0, hY0_mu 0]; exact single_ne_of_ne (by norm_num)
  have hlam1_ne : alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      (ρ 0) (Z 0 ()) (fun i ↦ primalProj ![1, 1] 1 (Y 0 ()) i)
      (fun i ↦ auxProj ![1, 1] 1 (Y 0 ()) i)
      (fun i ↦ dualProj ![1, 1] 1 (Y 0 ()) i) 0 ≠ dualProj ![1, 1] 1 (X 1 ()) 0 := by
    rw [hLit1_lam0, hX1_lam0]; exact single_ne_of_ne (by nlinarith [hρ0_pos])
  have hlam2_ne : alg1LiteralLamNext twoPlayerBenchmarkGame errataSwapGraph alg1ErrataStepSizes
      (ρ 0) (Z 0 ()) uMdLit muMdLit lamMdLit 0 ≠ dualProj ![1, 1] 1 (X 1 ()) 0 := by
    rw [hLit2_lam0, hX1_lam0]; exact single_ne_of_ne (by nlinarith [hρ0_pos])
  refine ⟨inferInstance, h1, isStandingAssumption2_twoPlayerBenchmarkGame,
    isStandingAssumption3_twoPlayerBenchmarkGame, by norm_num, h4,
    isStandingAssumption5_errataSwapGraph, isStandingAssumption6_errataBatchSizes,
    isStandingAssumption7_deterministic errataSwapGraph h4 errataBatchSizes P zero_lt_one
      measurable_const measurable_const (fun _ ↦ measurable_const) (fun _ ↦ measurable_const),
    hs, hν_mem, ?_, fun _ ↦ ⟨by norm_num [α], le_rfl⟩, by norm_num [αBar], ?_, hρ0_pos,
    hu_ne, hmu_ne, hlam1_ne, hlam2_ne⟩
  · rw [minEigenvalue_alg1ErrataStepSizes]
    have hL := forwardLipschitzConst_twoPlayerBenchmarkGame_swap_le
    norm_num [ν]; linarith
  · intro i; rw [ProperCone.mem_nonnegOrthant_iff]; intro r; fin_cases r
    fin_cases i
    · simp [x₀, e0]
    · simp [x₀]

end CounterexampleAlgorithm1Display

end Papers.arxiv_2103_13115
