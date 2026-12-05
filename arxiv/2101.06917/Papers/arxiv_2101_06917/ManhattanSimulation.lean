module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2101_06917.CollaborativeTraining
public import Papers.arxiv_2101_06917.DegreeTailoring
public import Papers.arxiv_2101_06917.InsiderAttack
public import Papers.arxiv_2101_06917.ManhattanNetwork

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Manhattan Least-Squares Simulation, Empirical ROC Evaluation, and Joint Witnesses

This module formalizes the Section V simulation problem (`\eqref{eq.example}`), dataset counts,
empirical ROC probabilities (`\eqref{P_nd}`–`\eqref{P_lf}`), and joint
intended-domain inhabitation witnesses on the $9$-agent Manhattan torus for Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`), building on `Papers.arxiv_2101_06917.ManhattanNetwork`, `InsiderAttack`,
`CollaborativeTraining`, and `DegreeTailoring` using standard Lean axioms:

1. **Least-squares distributed convex objective (`leastSquaresLocalObj`, `leastSquaresGlobalObj`,
   `mkLeastSquaresProblem`, `\eqref{eq.example}`)**:
   quadratic regression loss `f_i(\mathbf{x}) = (\boldsymbol{\theta}_i^\top \mathbf{x} -
   \phi_i)^2`, global convexity, subgradient characterization
   `2(\boldsymbol{\theta}_i^\top \mathbf{x} - \phi_i)\boldsymbol{\theta}_i \in \partial
   f_i(\mathbf{x})`, and exact global optimality at `\mathbf{x}^\star` when `\phi_i =
   \boldsymbol{\theta}_i^\top \mathbf{x}^\star`.
2. **Dataset counts and empirical ROC probabilities
   (`\eqref{P_nd}`–`\eqref{P_lf}`)**:
   exact sample splits (`30,000` ND train / `18,000` ND test; `10,000` NL train / `6,000` NL
   test), empirical detection and false-alarm rates `P_{nd}^i, P_{nf}^i, P_{ld}^i, P_{lf}^i`, and
   direct identification with `ProbabilityTheory.empiricalTpr` and `ProbabilityTheory.empiricalFpr`.
3. **Joint intended-domain witnesses (`manhattan_benign_dps_joint_witness`,
   `manhattan_attack_joint_witness`, `manhattan_trainingDataProcess_witness`,
   `manhattan_detectors_and_collaborative_witness`)**:
   explicit non-degenerate realizations on `manhattanGraph`, `manhattanNetwork`,
   `manhattanCutEdge12`, `manhattanCutEdge125`, and `manhattanTransition` verifying joint
   satisfiability of `fact1_consensus_convergence`, `fact1_objective_convergence` (with
   `optimalValue manhattanExampleProblem = 0`), `fact2_attack_convergence_of_compact` and
   `fact2_attack_convergence`, `HasTrainingDataProcess`, non-zero-weight
   `[4, 200, 100, 50, out]` FFNN detectors, irregular-degree tailoring (`p ∈ {1, 2}`), non-zero
   `gossipSgdRound` updates, and `expected_gossipMergeState_eq manhattanTransition`.

## Main declarations

- `Papers.arxiv_2101_06917.leastSquaresLocalObj`,
  `Papers.arxiv_2101_06917.leastSquaresGlobalObj`,
  `Papers.arxiv_2101_06917.mkLeastSquaresProblem`.
- `Papers.arxiv_2101_06917.ndDetectionProb`,
  `Papers.arxiv_2101_06917.ndFalseAlarmProb`,
  `Papers.arxiv_2101_06917.nlLocalizationProb`,
  `Papers.arxiv_2101_06917.nlFalseAlarmProb`.
- `Papers.arxiv_2101_06917.manhattan_benign_dps_joint_witness`,
  `Papers.arxiv_2101_06917.manhattan_attack_joint_witness`,
  `Papers.arxiv_2101_06917.manhattan_trainingDataProcess_witness`,
  `Papers.arxiv_2101_06917.manhattan_detectors_and_collaborative_witness`.

## Source correspondence

- `\eqref{eq.example}`: `leastSquaresLocalObj`, `leastSquaresGlobalObj`,
  `convexOn_leastSquaresLocalObj`, `leastSquaresGlobalObj_isMinOn`, `mkLeastSquaresProblem`.
- `\label{ass:net}`, `\eqref{P_nd}`–`\eqref{P_lf}`: `ndTrainTotalCount`,
  `ndTestTotalCount`, `nlTrainCount`, `nlTestCount`, `ndDetectionProb`, `ndFalseAlarmProb`,
  `nlLocalizationProb`, `nlFalseAlarmProb`, `ndDetectionProb_eq_empiricalTpr`,
  `ndFalseAlarmProb_eq_empiricalFpr`, `manhattan_trainingDataProcess_witness`.
- Section V & V-C: `manhattan_benign_dps_joint_witness`, `manhattan_attack_joint_witness`,
  `manhattan_detectors_and_collaborative_witness`.

## Formalization notes

None.
-/

public section

open Filter Finset Topology
open scoped BigOperators Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2101_06917

/-! ### 1. Least-Squares Optimization Problem -/

section LeastSquaresProblem

/-- Local least-squares objective `f_i(x) = (\langle \theta_i, x \rangle - \phi_i)^2` at agent
`i`. -/
noncomputable def leastSquaresLocalObj {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪θ, x⟫_ℝ - φ) ^ 2

/-- Definitional unfolding of `leastSquaresLocalObj`. -/
theorem leastSquaresLocalObj_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    leastSquaresLocalObj θ φ x = (⟪θ, x⟫_ℝ - φ) ^ 2 := by
  unfold leastSquaresLocalObj; rfl

/-- Global least-squares objective `f(x) = \sum_{i \in V} (\langle \theta_i, x \rangle -
\phi_i)^2`. -/
noncomputable def leastSquaresGlobalObj {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : V, leastSquaresLocalObj (θ i) (φ i) x

/-- Definitional unfolding of `leastSquaresGlobalObj`. -/
theorem leastSquaresGlobalObj_def {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    leastSquaresGlobalObj θ φ x = ∑ i : V, leastSquaresLocalObj (θ i) (φ i) x := by
  unfold leastSquaresGlobalObj; rfl

theorem leastSquaresLocalObj_nonneg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ leastSquaresLocalObj θ φ x :=
  sq_nonneg _

theorem leastSquaresGlobalObj_nonneg {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ leastSquaresGlobalObj θ φ x :=
  Finset.sum_nonneg fun i _ ↦ leastSquaresLocalObj_nonneg (θ i) (φ i) x

/-- Global convexity of `leastSquaresLocalObj` on `ℝ^d`. -/
theorem convexOn_leastSquaresLocalObj {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (φ : ℝ) :
    ConvexOn ℝ Set.univ (leastSquaresLocalObj θ φ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [leastSquaresLocalObj_def, smul_eq_mul, inner_add_right, inner_smul_right]
  have hlin : a * ⟪θ, x⟫_ℝ + b * ⟪θ, y⟫_ℝ - φ =
      a * (⟪θ, x⟫_ℝ - φ) + b * (⟪θ, y⟫_ℝ - φ) := by
    calc a * ⟪θ, x⟫_ℝ + b * ⟪θ, y⟫_ℝ - φ
        = a * ⟪θ, x⟫_ℝ + b * ⟪θ, y⟫_ℝ - (a + b) * φ := by rw [hab, one_mul]
      _ = a * (⟪θ, x⟫_ℝ - φ) + b * (⟪θ, y⟫_ℝ - φ) := by ring
  rw [hlin]
  have hid : a * (⟪θ, x⟫_ℝ - φ) ^ 2 + b * (⟪θ, y⟫_ℝ - φ) ^ 2 -
      (a * (⟪θ, x⟫_ℝ - φ) + b * (⟪θ, y⟫_ℝ - φ)) ^ 2 =
      a * b * ((⟪θ, x⟫_ℝ - φ) - (⟪θ, y⟫_ℝ - φ)) ^ 2 +
        (1 - (a + b)) * (a * (⟪θ, x⟫_ℝ - φ) ^ 2 + b * (⟪θ, y⟫_ℝ - φ) ^ 2) := by ring
  rw [hab] at hid
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((⟪θ, x⟫_ℝ - φ) - (⟪θ, y⟫_ℝ - φ)))]

/-- Global convexity of `leastSquaresGlobalObj` on `ℝ^d`. -/
theorem convexOn_leastSquaresGlobalObj {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) :
    ConvexOn ℝ Set.univ (leastSquaresGlobalObj θ φ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [leastSquaresGlobalObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (convexOn_leastSquaresLocalObj (θ i) (φ i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Exact gradient subdifferential membership
`2(\langle \theta, x \rangle - \phi) \theta \in \partial f_i(x)`. -/
theorem two_smul_sub_smul_mem_hilbertSubdiff_leastSquares {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (φ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (2 * (⟪θ, x⟫_ℝ - φ)) • θ ∈ Optimization.hilbertSubdiff (leastSquaresLocalObj θ φ) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  simp only [leastSquaresLocalObj_def, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
  nlinarith [sq_nonneg (⟪θ, y⟫_ℝ - ⟪θ, x⟫_ℝ)]

/-- Exact optimality at `xStar` when `\phi_i = \langle \theta_i, x^\star \rangle` (Section V,
line 600). -/
theorem leastSquaresGlobalObj_eq_zero_of_inner {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) :
    leastSquaresGlobalObj θ (fun i ↦ ⟪θ i, xStar⟫_ℝ) xStar = 0 := by
  simp [leastSquaresGlobalObj_def, leastSquaresLocalObj_def]

theorem leastSquaresGlobalObj_isMinOn {V : Type*} [Fintype V] {d : ℕ}
    (θ : V → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (leastSquaresGlobalObj θ (fun i ↦ ⟪θ i, xStar⟫_ℝ)) Set.univ xStar := by
  intro x _
  rw [leastSquaresGlobalObj_eq_zero_of_inner]
  exact leastSquaresGlobalObj_nonneg θ _ x

/-- Constructs a `DistributedConvexProblem V d` from least-squares parameters `(\theta_i, \phi_i)`
and any nonempty closed convex constraint set `X \subseteq \mathbb{R}^d`. -/
noncomputable def mkLeastSquaresProblem {V : Type*} {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hconv : Convex ℝ X) (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) :
    DistributedConvexProblem V d where
  constraintSet := X
  localObj i := leastSquaresLocalObj (θ i) (φ i)
  nonempty_constraint := hne
  isClosed_constraint := hcl
  convex_constraint := hconv
  convexOn_localObj i := convexOn_leastSquaresLocalObj (θ i) (φ i)

/-- Definitional unfolding of `mkLeastSquaresProblem`. -/
theorem mkLeastSquaresProblem_def {V : Type*} {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hconv : Convex ℝ X) (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) :
    mkLeastSquaresProblem X hne hcl hconv θ φ =
      { constraintSet := X
        localObj := fun i ↦ leastSquaresLocalObj (θ i) (φ i)
        nonempty_constraint := hne
        isClosed_constraint := hcl
        convex_constraint := hconv
        convexOn_localObj := fun i ↦ convexOn_leastSquaresLocalObj (θ i) (φ i) } := by
  unfold mkLeastSquaresProblem; rfl

@[simp, grind =]
theorem mkLeastSquaresProblem_constraintSet {V : Type*} {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hconv : Convex ℝ X) (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) :
    (mkLeastSquaresProblem X hne hcl hconv θ φ).constraintSet = X := by
  unfold mkLeastSquaresProblem; rfl

@[simp, grind =]
theorem mkLeastSquaresProblem_localObj {V : Type*} {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (hcl : IsClosed X)
    (hconv : Convex ℝ X) (θ : V → EuclideanSpace ℝ (Fin d)) (φ : V → ℝ) (i : V) :
    (mkLeastSquaresProblem X hne hcl hconv θ φ).localObj i =
      leastSquaresLocalObj (θ i) (φ i) := by
  unfold mkLeastSquaresProblem; rfl

end LeastSquaresProblem

/-! ### 2. Dataset Splits (`Table 2`) and Empirical ROC Probabilities (`P_nd`–`P_lf`) -/

section EmpiricalEvaluation

/-- Table 2: training sample count for ND under `\mathcal{H}_0^i`. -/
def ndTrainH0Count : ℕ := 10000

/-- Definitional unfolding of `ndTrainH0Count`. -/
theorem ndTrainH0Count_def : ndTrainH0Count = 10000 := by unfold ndTrainH0Count; rfl

/-- Table 2: training sample count for ND under
`\mathcal{H}_1^i (j \in \mathcal{N}_i)`. -/
def ndTrainH1NextCount : ℕ := 10000

/-- Definitional unfolding of `ndTrainH1NextCount`. -/
theorem ndTrainH1NextCount_def : ndTrainH1NextCount = 10000 := by unfold ndTrainH1NextCount; rfl

/-- Table 2: training sample count for ND under
`\mathcal{H}_1^i (j \notin \mathcal{N}_i)`. -/
def ndTrainH1FarCount : ℕ := 10000

/-- Definitional unfolding of `ndTrainH1FarCount`. -/
theorem ndTrainH1FarCount_def : ndTrainH1FarCount = 10000 := by unfold ndTrainH1FarCount; rfl

/-- Table 2: total ND training sample count (`30,000`). -/
def ndTrainTotalCount : ℕ := 30000

/-- Definitional unfolding of `ndTrainTotalCount`. -/
theorem ndTrainTotalCount_def : ndTrainTotalCount = 30000 := by unfold ndTrainTotalCount; rfl

/-- Table 2: testing sample count for ND under `\mathcal{H}_0^i`. -/
def ndTestH0Count : ℕ := 6000

/-- Definitional unfolding of `ndTestH0Count`. -/
theorem ndTestH0Count_def : ndTestH0Count = 6000 := by unfold ndTestH0Count; rfl

/-- Table 2: testing sample count for ND under
`\mathcal{H}_1^i (j \in \mathcal{N}_i)`. -/
def ndTestH1NextCount : ℕ := 6000

/-- Definitional unfolding of `ndTestH1NextCount`. -/
theorem ndTestH1NextCount_def : ndTestH1NextCount = 6000 := by unfold ndTestH1NextCount; rfl

/-- Table 2: testing sample count for ND under
`\mathcal{H}_1^i (j \notin \mathcal{N}_i)`. -/
def ndTestH1FarCount : ℕ := 6000

/-- Definitional unfolding of `ndTestH1FarCount`. -/
theorem ndTestH1FarCount_def : ndTestH1FarCount = 6000 := by unfold ndTestH1FarCount; rfl

/-- Table 2: total ND testing sample count (`18,000`). -/
def ndTestTotalCount : ℕ := 18000

/-- Definitional unfolding of `ndTestTotalCount`. -/
theorem ndTestTotalCount_def : ndTestTotalCount = 18000 := by unfold ndTestTotalCount; rfl

/-- Table 2: NL training sample count (`10,000`). -/
def nlTrainCount : ℕ := 10000

/-- Definitional unfolding of `nlTrainCount`. -/
theorem nlTrainCount_def : nlTrainCount = 10000 := by unfold nlTrainCount; rfl

/-- Table 2: NL testing sample count (`6,000`). -/
def nlTestCount : ℕ := 6000

/-- Definitional unfolding of `nlTestCount`. -/
theorem nlTestCount_def : nlTestCount = 6000 := by unfold nlTestCount; rfl

theorem table2_nd_counts_eq :
    ndTrainH0Count + ndTrainH1NextCount + ndTrainH1FarCount = ndTrainTotalCount ∧
      ndTestH0Count + ndTestH1NextCount + ndTestH1FarCount = ndTestTotalCount := by
  unfold ndTrainH0Count ndTrainH1NextCount ndTrainH1FarCount ndTrainTotalCount
    ndTestH0Count ndTestH1NextCount ndTestH1FarCount ndTestTotalCount
  decide

/-- Empirical probability of detection `P_{nd}^i = \frac{1}{N_{nd}} \sum_{n=1}^{N_{nd}}
I(y_i^{(n)} = \hat{y}_i^{(n)} = 1)` over `N_{nd}` positive ND test samples. -/
noncomputable def ndDetectionProb {N_nd : ℕ} (yPredPos : Fin N_nd → Bool) : ℝ :=
  ((Finset.univ.filter fun n ↦ yPredPos n = true).card : ℝ) / (N_nd : ℝ)

/-- Definitional unfolding of `ndDetectionProb`. -/
theorem ndDetectionProb_def {N_nd : ℕ} (yPredPos : Fin N_nd → Bool) :
    ndDetectionProb yPredPos =
      ((Finset.univ.filter fun n ↦ yPredPos n = true).card : ℝ) / (N_nd : ℝ) := by
  unfold ndDetectionProb; rfl

/-- Empirical probability of false alarm `P_{nf}^i = \frac{1}{N_{nf}} \sum_{n=1}^{N_{nf}}
I(y_i^{(n)} = 0 \wedge \hat{y}_i^{(n)} = 1)` over `N_{nf}` negative ND test samples. -/
noncomputable def ndFalseAlarmProb {N_nf : ℕ} (yPredNeg : Fin N_nf → Bool) : ℝ :=
  ((Finset.univ.filter fun n ↦ yPredNeg n = true).card : ℝ) / (N_nf : ℝ)

/-- Definitional unfolding of `ndFalseAlarmProb`. -/
theorem ndFalseAlarmProb_def {N_nf : ℕ} (yPredNeg : Fin N_nf → Bool) :
    ndFalseAlarmProb yPredNeg =
      ((Finset.univ.filter fun n ↦ yPredNeg n = true).card : ℝ) / (N_nf : ℝ) := by
  unfold ndFalseAlarmProb; rfl

/-- Empirical probability of localization `P_{ld}^i = \frac{1}{N_{ld}} \sum_{n=1}^{N_{ld}}
I(z_{ij}^{(n)} = \hat{z}_{ij}^{(n)} = 1)` over `N_{ld}` positive NL test samples. -/
noncomputable def nlLocalizationProb {N_ld : ℕ} (zPredPos : Fin N_ld → Bool) : ℝ :=
  ((Finset.univ.filter fun n ↦ zPredPos n = true).card : ℝ) / (N_ld : ℝ)

/-- Definitional unfolding of `nlLocalizationProb`. -/
theorem nlLocalizationProb_def {N_ld : ℕ} (zPredPos : Fin N_ld → Bool) :
    nlLocalizationProb zPredPos =
      ((Finset.univ.filter fun n ↦ zPredPos n = true).card : ℝ) / (N_ld : ℝ) := by
  unfold nlLocalizationProb; rfl

/-- Empirical probability of localization false alarm `P_{lf}^i = \frac{1}{N_{lf}}
\sum_{n=1}^{N_{lf}} I(z_{ij}^{(n)} = 0 \wedge \hat{z}_{ij}^{(n)} = 1)` over `N_{lf}` negative NL
test samples. -/
noncomputable def nlFalseAlarmProb {N_lf : ℕ} (zPredNeg : Fin N_lf → Bool) : ℝ :=
  ((Finset.univ.filter fun n ↦ zPredNeg n = true).card : ℝ) / (N_lf : ℝ)

/-- Definitional unfolding of `nlFalseAlarmProb`. -/
theorem nlFalseAlarmProb_def {N_lf : ℕ} (zPredNeg : Fin N_lf → Bool) :
    nlFalseAlarmProb zPredNeg =
      ((Finset.univ.filter fun n ↦ zPredNeg n = true).card : ℝ) / (N_lf : ℝ) := by
  unfold nlFalseAlarmProb; rfl

/-- **Exact ROC-curve bridge for ND detection (`\eqref{P_nd}`)**: thresholded neural detection
`nnDetectDecision (posScores n) δ` coincides with `ProbabilityTheory.empiricalTpr posScores δ`. -/
theorem ndDetectionProb_eq_empiricalTpr {N_nd : ℕ} (posScores : Fin N_nd → ℝ) (δ : ℝ) :
    ndDetectionProb (fun n ↦ nnDetectDecision (posScores n) δ) =
      ProbabilityTheory.empiricalTpr posScores δ := by
  rw [ndDetectionProb_def, ProbabilityTheory.empiricalTpr_def, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun n ↦ nnDetectDecision (posScores n) δ = true).card =
      (Finset.univ.filter fun n ↦ δ < posScores n).card :=
    congrArg Finset.card (Finset.filter_congr fun n _ ↦ nnDetectDecision_eq_true_iff _ _)
  rw [hcard]

/-- **Exact ROC-curve bridge for ND false alarm (`\eqref{P_nf}`)**: thresholded neural false
alarm coincides with `ProbabilityTheory.empiricalFpr negScores δ`. -/
theorem ndFalseAlarmProb_eq_empiricalFpr {N_nf : ℕ} (negScores : Fin N_nf → ℝ) (δ : ℝ) :
    ndFalseAlarmProb (fun n ↦ nnDetectDecision (negScores n) δ) =
      ProbabilityTheory.empiricalFpr negScores δ := by
  rw [ndFalseAlarmProb_def, ProbabilityTheory.empiricalFpr_def, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun n ↦ nnDetectDecision (negScores n) δ = true).card =
      (Finset.univ.filter fun n ↦ δ < negScores n).card :=
    congrArg Finset.card (Finset.filter_congr fun n _ ↦ nnDetectDecision_eq_true_iff _ _)
  rw [hcard]

/-- **Exact ROC-curve bridge for NL localization (`\eqref{P_ld}`)** at slot `m : Fin M`. -/
theorem nlLocalizationProb_eq_empiricalTpr {N_ld M : ℕ} (posVecs : Fin N_ld → Fin M → ℝ)
    (m : Fin M) (δ : ℝ) :
    nlLocalizationProb (fun n ↦ nnLocalizeDecision (posVecs n) δ m) =
      ProbabilityTheory.empiricalTpr (fun n ↦ posVecs n m) δ := by
  rw [nlLocalizationProb_def, ProbabilityTheory.empiricalTpr_def, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun n ↦ nnLocalizeDecision (posVecs n) δ m = true).card =
      (Finset.univ.filter fun n ↦ δ < posVecs n m).card :=
    congrArg Finset.card (Finset.filter_congr fun n _ ↦ nnLocalizeDecision_eq_true_iff _ _ _)
  rw [hcard]

/-- **Exact ROC-curve bridge for NL false alarm (`\eqref{P_lf}`)** at slot `m : Fin M`. -/
theorem nlFalseAlarmProb_eq_empiricalFpr {N_lf M : ℕ} (negVecs : Fin N_lf → Fin M → ℝ)
    (m : Fin M) (δ : ℝ) :
    nlFalseAlarmProb (fun n ↦ nnLocalizeDecision (negVecs n) δ m) =
      ProbabilityTheory.empiricalFpr (fun n ↦ negVecs n m) δ := by
  rw [nlFalseAlarmProb_def, ProbabilityTheory.empiricalFpr_def, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun n ↦ nnLocalizeDecision (negVecs n) δ m = true).card =
      (Finset.univ.filter fun n ↦ δ < negVecs n m).card :=
    congrArg Finset.card (Finset.filter_congr fun n _ ↦ nnLocalizeDecision_eq_true_iff _ _ _)
  rw [hcard]

theorem ndDetectionProb_mem_Icc {N_nd : ℕ} (posScores : Fin N_nd → ℝ) (δ : ℝ) :
    ndDetectionProb (fun n ↦ nnDetectDecision (posScores n) δ) ∈ Set.Icc 0 1 := by
  rw [ndDetectionProb_eq_empiricalTpr]
  exact ProbabilityTheory.empiricalTpr_mem_Icc posScores δ

theorem ndFalseAlarmProb_mem_Icc {N_nf : ℕ} (negScores : Fin N_nf → ℝ) (δ : ℝ) :
    ndFalseAlarmProb (fun n ↦ nnDetectDecision (negScores n) δ) ∈ Set.Icc 0 1 := by
  rw [ndFalseAlarmProb_eq_empiricalFpr]
  exact ProbabilityTheory.empiricalFpr_mem_Icc negScores δ

end EmpiricalEvaluation

/-! ### 3. Joint Intended-Domain Inhabitation Witnesses on the Manhattan Network -/

section JointWitnesses

/-- Compact closed ball `B(0, 2) ⊆ ℝ^2` used as the convex constraint set in the Manhattan
simulation witnesses. -/
noncomputable def manhattanConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2

/-- Definitional unfolding of `manhattanConstraintSet`. -/
theorem manhattanConstraintSet_def :
    manhattanConstraintSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  unfold manhattanConstraintSet; rfl

/-- Common regressor `\theta_i = (1, 1) \in ℝ^2` (`\in [0.5, 2.5]^2`). -/
noncomputable def manhattanRegressor : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `manhattanRegressor`. -/
theorem manhattanRegressor_def :
    manhattanRegressor = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  unfold manhattanRegressor; rfl

/-- Ground-truth parameter `x^\star = (1 / 2, 1 / 2) \in [0, 1]^2 \subseteq B(0, 2)`. -/
noncomputable def manhattanGroundTruth : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Definitional unfolding of `manhattanGroundTruth`. -/
theorem manhattanGroundTruth_def :
    manhattanGroundTruth = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] := by
  unfold manhattanGroundTruth; rfl

/-- Malicious target state `\alpha = (1 / 4, 1 / 4) \in [-0.5, 0.5]^2 \subseteq B(0, 2)`. -/
noncomputable def manhattanAttackTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 4, 1 / 4]

/-- Definitional unfolding of `manhattanAttackTarget`. -/
theorem manhattanAttackTarget_def :
    manhattanAttackTarget = WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4] := by
  unfold manhattanAttackTarget; rfl

/-- Decaying attacker perturbation `r_0(t) = (11 / 12)^t \cdot (1 / 8, 1 / 8)` governed by the
Manhattan second eigenvalue `\lambda_2 = 11 / 12` (Section V, line 599). -/
noncomputable def manhattanAttackNoise (t : ℕ) (_j : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  ((11 / 12 : ℝ) ^ t) • (WithLp.toLp 2 ![(1 / 8 : ℝ), 1 / 8] : EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `manhattanAttackNoise`. -/
theorem manhattanAttackNoise_def (t : ℕ) (j : Fin 9) :
    manhattanAttackNoise t j =
      ((11 / 12 : ℝ) ^ t) • (WithLp.toLp 2 ![(1 / 8 : ℝ), 1 / 8] : EuclideanSpace ℝ (Fin 2)) := by
  unfold manhattanAttackNoise; rfl

theorem manhattanGroundTruth_mem_constraint :
    manhattanGroundTruth ∈ manhattanConstraintSet := by
  rw [manhattanConstraintSet_def, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖manhattanGroundTruth‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [manhattanGroundTruth_def, Fin.sum_univ_two]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

theorem manhattanAttackTarget_mem_constraint :
    manhattanAttackTarget ∈ manhattanConstraintSet := by
  rw [manhattanConstraintSet_def, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖manhattanAttackTarget‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [manhattanAttackTarget_def, Fin.sum_univ_two]
    norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Concrete $9$-agent least-squares `DistributedConvexProblem (Fin 9) 2` on the Manhattan
network (`\eqref{eq.example}`). -/
noncomputable def manhattanExampleProblem : DistributedConvexProblem (Fin 9) 2 :=
  mkLeastSquaresProblem manhattanConstraintSet
    ⟨manhattanGroundTruth, manhattanGroundTruth_mem_constraint⟩
    (manhattanConstraintSet_def.symm ▸ Metric.isClosed_closedBall)
    (manhattanConstraintSet_def.symm ▸ convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (fun _ ↦ manhattanRegressor)
    (fun _ ↦ ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)

/-- Definitional unfolding of `manhattanExampleProblem`. -/
theorem manhattanExampleProblem_def :
    manhattanExampleProblem =
      mkLeastSquaresProblem manhattanConstraintSet
        ⟨manhattanGroundTruth, manhattanGroundTruth_mem_constraint⟩
        (manhattanConstraintSet_def.symm ▸ Metric.isClosed_closedBall)
        (manhattanConstraintSet_def.symm ▸ convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
        (fun _ ↦ manhattanRegressor)
        (fun _ ↦ ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ) := by
  unfold manhattanExampleProblem; rfl

@[simp, grind =]
theorem manhattanExampleProblem_constraintSet :
    manhattanExampleProblem.constraintSet = manhattanConstraintSet := by
  unfold manhattanExampleProblem mkLeastSquaresProblem; rfl

@[simp, grind =]
theorem manhattanExampleProblem_localObj (i : Fin 9) :
    manhattanExampleProblem.localObj i =
      leastSquaresLocalObj manhattanRegressor ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ := by
  unfold manhattanExampleProblem mkLeastSquaresProblem; rfl

/-- Recursive DPS trajectory on `manhattanNetwork` under insider attack by agent `0` (`1`),
starting at `manhattanAttackTarget` and updating all trustworthy agents via `dpsStep`. -/
noncomputable def manhattanAttackState : ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2)
  | 0, _ => manhattanAttackTarget
  | 1, i =>
      if i = 0 then manhattanAttackTarget + manhattanAttackNoise 1 0 else manhattanAttackTarget
  | t + 2, i =>
      if i = 0 then
        manhattanAttackTarget + manhattanAttackNoise (t + 2) 0
      else
        let xbar := neighborFusion manhattanWeight (manhattanAttackState (t + 1)) i
        let grad := (2 * (⟪manhattanRegressor, xbar⟫_ℝ -
          ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)) • manhattanRegressor
        dpsStep manhattanConstraintSet (1 / ((t + 1 : ℕ) : ℝ)) grad xbar

theorem manhattanAttackState_zero (i : Fin 9) :
    manhattanAttackState 0 i = manhattanAttackTarget := by
  unfold manhattanAttackState; rfl

theorem manhattanAttackState_one (i : Fin 9) :
    manhattanAttackState 1 i =
      if i = 0 then manhattanAttackTarget +
        manhattanAttackNoise 1 0 else manhattanAttackTarget := by
  unfold manhattanAttackState; rfl

theorem manhattanAttackState_add_two (t : ℕ) (i : Fin 9) :
    manhattanAttackState (t + 2) i =
      if i = 0 then
        manhattanAttackTarget + manhattanAttackNoise (t + 2) 0
      else
        let xbar := neighborFusion manhattanWeight (manhattanAttackState (t + 1)) i
        let grad := (2 * (⟪manhattanRegressor, xbar⟫_ℝ -
          ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)) • manhattanRegressor
        dpsStep manhattanConstraintSet (1 / ((t + 1 : ℕ) : ℝ)) grad xbar := by
  unfold manhattanAttackState; rfl

private lemma exists_manhattanExampleProblem_hasBoundedSubgradOn :
    ∃ C : ℝ, ∀ i : Fin 9,
      Optimization.HasBoundedSubgradOn manhattanExampleProblem.constraintSet
        (manhattanExampleProblem.localObj i) C := by
  have hlip : ∃ L : ℝ≥0,
      LipschitzOnWith L (leastSquaresLocalObj manhattanRegressor
        ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ) (Metric.closedBall 0 3) :=
    (convexOn_leastSquaresLocalObj _ _).locallyLipschitz.locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 3)
  obtain ⟨L, hL⟩ := hlip
  refine ⟨(L : ℝ), fun i z hz g hg ↦ ?_⟩
  rw [manhattanExampleProblem_constraintSet, manhattanConstraintSet_def] at hz
  rw [manhattanExampleProblem_localObj] at hg
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hz_norm : ‖z‖ ≤ 2 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have hz_mem : z ∈ Metric.closedBall 0 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    set y : EuclideanSpace ℝ (Fin 2) := z + ‖g‖⁻¹ • g
    have hyz : y - z = ‖g‖⁻¹ • g := add_sub_cancel_left z _
    have hyz_norm : ‖y - z‖ = 1 := by
      rw [hyz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
    have hy_mem : y ∈ Metric.closedBall 0 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖z + (y - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ 3 := by linarith
    have hsub_ineq : leastSquaresLocalObj manhattanRegressor
        ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ z + ‖g‖ ≤
        leastSquaresLocalObj manhattanRegressor
          ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ y := by
      have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg y
      have hinner : ⟪g, y - z⟫_ℝ = ‖g‖ := by
        rw [hyz, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0), one_mul]
      linarith
    have hlip_ineq : leastSquaresLocalObj manhattanRegressor
        ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ y -
        leastSquaresLocalObj manhattanRegressor
          ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ z ≤ (L : ℝ) := by
      have hd := hL.dist_le_mul y hy_mem z hz_mem
      rw [Real.dist_eq, dist_eq_norm, hyz_norm, mul_one] at hd
      exact (le_abs_self _).trans hd
    linarith

/-- **Joint intended-domain inhabitation witness for benign DPS (`Fact 1`) on the $9$-agent
Manhattan network**: `manhattanNetwork`, `manhattanExampleProblem`, step sizes
`\gamma(t) = 1 / t`, and the stationary optimal trajectory at `manhattanGroundTruth` jointly
satisfy all hypotheses of `fact1_consensus_convergence` and `fact1_objective_convergence`, with
`optimalValue manhattanExampleProblem = 0`. -/
theorem manhattan_benign_dps_joint_witness :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let x : ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ manhattanGroundTruth
    let g : ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    ∃ C₁ : ℝ,
      IsPeriodicNetworkWithSelfLoops manhattanNetwork (1 / 5) 1 ∧
      IsDPSTrajectory manhattanNetwork manhattanExampleProblem γ x g ∧
      (∀ i : Fin 9, Optimization.HasBoundedSubgradOn
        manhattanExampleProblem.constraintSet (manhattanExampleProblem.localObj i) C₁) ∧
      BddBelow (globalObj manhattanExampleProblem '' manhattanExampleProblem.constraintSet) ∧
      (∀ t : ℕ, 1 ≤ t → 0 < γ t) ∧
      (¬ Summable (fun t : ℕ ↦ γ (t + 1))) ∧
      Summable (fun t : ℕ ↦ (γ (t + 1)) ^ 2) ∧
      optimalValue manhattanExampleProblem = 0 := by
  dsimp only
  obtain ⟨C₁, hC₁⟩ := exists_manhattanExampleProblem_hasBoundedSubgradOn
  have hbdd : BddBelow (globalObj manhattanExampleProblem '' manhattanExampleProblem.constraintSet)
    := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [globalObj_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ by
        rw [manhattanExampleProblem_localObj]; exact leastSquaresLocalObj_nonneg _ _ x)
  refine ⟨C₁, manhattanNetwork_isPeriodicWithSelfLoops, ?_, hC₁, hbdd, ?_, ?_, ?_, ?_⟩
  · refine (isDPSTrajectory_iff _ _ _ _ _).mpr
      ⟨fun _ ↦ manhattanExampleProblem_constraintSet ▸ manhattanGroundTruth_mem_constraint,
       fun t _ i ↦ ?_, fun t _ i ↦ ?_⟩
    · have hfus : neighborFusion (manhattanNetwork.weight t)
          (fun _ : Fin 9 ↦ manhattanGroundTruth) i = manhattanGroundTruth := by
        simp only [neighborFusion_apply, manhattanNetwork_weight, ← Finset.sum_smul,
          manhattanWeight_row_sum i, one_smul]
      rw [hfus, manhattanExampleProblem_localObj]
      have hsub := two_smul_sub_smul_mem_hilbertSubdiff_leastSquares
        manhattanRegressor ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ manhattanGroundTruth
      have hzero : (2 * (⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ -
          ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)) • manhattanRegressor = 0 := by simp
      rwa [hzero] at hsub
    · have hfus : neighborFusion (manhattanNetwork.weight t)
          (fun _ : Fin 9 ↦ manhattanGroundTruth) i = manhattanGroundTruth := by
        simp only [neighborFusion_apply, manhattanNetwork_weight, ← Finset.sum_smul,
          manhattanWeight_row_sum i, one_smul]
      rw [hfus, dpsStep_apply, smul_zero, sub_zero, manhattanExampleProblem_constraintSet]
      exact (Optimization.metricProj_eq_self manhattanGroundTruth_mem_constraint).symm
  · intro t ht; positivity
  · simp only [one_div]
    exact mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp
      Real.not_summable_natCast_inv
  · have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa [one_div, inv_pow] using (summable_nat_add_iff 1).mpr h2
  · rw [optimalValue_def]
    have hzero : globalObj manhattanExampleProblem manhattanGroundTruth = 0 := by
      rw [globalObj_def]
      simp [manhattanExampleProblem_localObj, leastSquaresLocalObj_def]
    have hmem :
        (0 : ℝ) ∈ globalObj manhattanExampleProblem '' manhattanExampleProblem.constraintSet :=
      ⟨manhattanGroundTruth,
        manhattanExampleProblem_constraintSet ▸ manhattanGroundTruth_mem_constraint,
        hzero⟩
    refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨0, hmem⟩ ?_)
    rintro _ ⟨x, _, rfl⟩
    rw [globalObj_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ by
        rw [manhattanExampleProblem_localObj]; exact leastSquaresLocalObj_nonneg _ _ x)

/-- **Joint intended-domain inhabitation witness for insider-attack state steering (`Fact 2`) on
the $9$-agent Manhattan network**: with agent `0` (`1`) malicious, `manhattanAttackState` under
`\lambda_2 = 11 / 12` decaying noise jointly satisfies every hypothesis of both
`fact2_attack_convergence_of_compact` and `fact2_attack_convergence`. -/
theorem manhattan_attack_joint_witness :
    let γ : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
    let g : ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ (2 * (⟪manhattanRegressor,
        neighborFusion manhattanWeight (manhattanAttackState t) i⟫_ℝ -
        ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)) • manhattanRegressor
    ∃ C₂ : ℝ,
      IsPeriodicNetworkWithSelfLoops manhattanNetwork (1 / 5) 1 ∧
      IsCompact manhattanExampleProblem.constraintSet ∧
      IsAttackConnected manhattanNetwork manhattanSingleAttackerPartition 1 1 ∧
      Tendsto γ atTop (𝓝 0) ∧
      manhattanAttackTarget ∈ manhattanExampleProblem.constraintSet ∧
      IsAttackTrajectory manhattanNetwork manhattanExampleProblem
        manhattanSingleAttackerPartition γ manhattanAttackTarget manhattanAttackNoise
        manhattanAttackState g ∧
      (∀ j ∈ manhattanSingleAttackerPartition.malicious,
        Tendsto (fun t ↦ manhattanAttackNoise t j) atTop (𝓝 0)) ∧
      (∀ i : Fin 9, Optimization.HasBoundedSubgradOn
        manhattanExampleProblem.constraintSet (manhattanExampleProblem.localObj i) C₂) := by
  dsimp only
  obtain ⟨C₂, hC₂⟩ := exists_manhattanExampleProblem_hasBoundedSubgradOn
  refine ⟨C₂, manhattanNetwork_isPeriodicWithSelfLoops, ?_,
    manhattanSingleAttacker_isAttackConnected,
    ?_, manhattanExampleProblem_constraintSet ▸ manhattanAttackTarget_mem_constraint, ?_, ?_, hC₂⟩
  · rw [manhattanExampleProblem_constraintSet, manhattanConstraintSet_def]
    exact isCompact_closedBall 0 2
  · have h : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using h
  · refine (isAttackTrajectory_iff _ _ _ _ _ _ _ _).mpr ⟨fun t _ i _ ↦ ?_, fun t ht i hi ↦ ?_,
      fun t ht j hj ↦ ?_⟩
    · rw [manhattanNetwork_weight, manhattanExampleProblem_localObj]
      exact two_smul_sub_smul_mem_hilbertSubdiff_leastSquares
        manhattanRegressor ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ _
    · have hi0 : i ≠ 0 := by simpa [manhattanSingleAttackerPartition_trustworthy] using hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [show (m + 1) + 1 = m + 2 by omega, manhattanAttackState_add_two]
      simp [manhattanExampleProblem_constraintSet, manhattanNetwork_weight, hi0]
    · have hj0 : j = 0 := by simpa [manhattanSingleAttackerPartition_malicious] using hj
      subst hj0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rcases m with _ | k
      · simp [manhattanAttackState_one]
      · simp [manhattanAttackState_add_two]
  · intro j _
    have hpow : Tendsto (fun t : ℕ ↦ (11 / 12 : ℝ) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim := hpow.smul_const (WithLp.toLp 2 ![(1 / 8 : ℝ), 1 / 8] : EuclideanSpace ℝ (Fin 2))
    simpa [manhattanAttackNoise_def] using hlim

/-- Sample trajectory on the $9$-agent Manhattan network for Assumption 4:
at `t = 0`, attacker `0` starts at `manhattanAttackTarget` and trustworthy agents start at
`manhattanGroundTruth` (satisfying `HasInitialStatePriors` with `\bar{\alpha} \neq \bar{\beta}`),
and for `t ≥ 1` all agents follow `manhattanAttackState`. -/
noncomputable def manhattanTrainingTraj (_p : Fin 1) (_ω : Unit) (_k : Fin 1)
    (t : ℕ) (i : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then
    if i = 0 then manhattanAttackTarget else manhattanGroundTruth
  else
    manhattanAttackState t i

/-- Definitional unfolding of `manhattanTrainingTraj`. -/
theorem manhattanTrainingTraj_def (p : Fin 1) (ω : Unit) (k : Fin 1) (t : ℕ) (i : Fin 9) :
    manhattanTrainingTraj p ω k t i =
      if t = 0 then
        if i = 0 then manhattanAttackTarget else manhattanGroundTruth
      else
        manhattanAttackState t i := by
  unfold manhattanTrainingTraj; rfl

/-- **Joint intended-domain inhabitation witness for Assumption 4 (`HasTrainingDataProcess`) on
the $9$-agent Manhattan network**: verifies `HasTrainingDataProcess` with
`P = 1`, `K = 1`, `d = 2`, attacker `0`, and positive ND labels recorded at both next-to (`1`,
`EventND1`) and far-from (`4`, `EventND0`) trustworthy monitoring agents. -/
theorem manhattan_trainingDataProcess_witness :
    let G : Fin 1 → SimpleGraph (Fin 9) := fun _ ↦ manhattanGraph
    let ℙ : Fin 1 → MeasureTheory.Measure Unit := fun _ ↦ MeasureTheory.Measure.dirac ()
    let net : Fin 1 → TimeVaryingNetwork (Fin 9) := fun _ ↦ manhattanNetwork
    let prob : Fin 1 → DistributedConvexProblem (Fin 9) 2 := fun _ ↦ manhattanExampleProblem
    let part : Fin 1 → AgentPartition (Fin 9) := fun _ ↦ manhattanSingleAttackerPartition
    let γ : Fin 1 → ℕ → ℝ := fun _ t ↦ 1 / (t : ℝ)
    let α : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ manhattanAttackTarget
    let r : Fin 1 → Unit → ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ manhattanAttackNoise
    let g : Fin 1 → Unit → Fin 1 → ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ t i ↦ (2 * (⟪manhattanRegressor,
        neighborFusion manhattanWeight (manhattanAttackState t) i⟫_ℝ -
        ⟪manhattanRegressor, manhattanGroundTruth⟫_ℝ)) • manhattanRegressor
    let αBar : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ manhattanAttackTarget
    let βBar : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ manhattanGroundTruth
    let ndLabel : Fin 1 → Fin 9 → Bool := fun _ _ ↦ true
    HasTrainingDataProcess G ℙ net prob part γ α r manhattanTrainingTraj g αBar βBar ndLabel ∧
      EventND1 (G 0) (part 0).malicious 1 ∧
      EventND0 (G 0) (part 0).malicious 4 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, htraj_att, _, _⟩ := manhattan_attack_joint_witness
  refine ⟨(hasTrainingDataProcess_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, fun p ↦ ?_, fun _ t _ ↦ ?_, fun p ↦ ?_,
     fun p ω k ↦ ?_, fun _ _ _ ↦ rfl⟩, ?_, ?_⟩
  · fin_cases p
    rw [manhattanSingleAttackerPartition_malicious]
    decide
  · rw [manhattanNetwork_adj]
  · refine (hasInitialStatePriors_iff _ _ _ _ _ _).mpr
      ⟨inferInstance, fun k j hj ↦ ?_, fun k i hi ↦ ?_, ?_⟩
    · have hj0 : j = 0 := by simpa [manhattanSingleAttackerPartition_malicious] using hj
      subst hj0
      simp [manhattanTrainingTraj_def, MeasureTheory.integral_const]
    · have hi0 : i ≠ 0 := by simpa [manhattanSingleAttackerPartition_trustworthy] using hi
      simp [manhattanTrainingTraj_def, hi0, MeasureTheory.integral_const]
    · intro heq
      have h0 : (manhattanAttackTarget : Fin 2 → ℝ) 0 =
          (manhattanGroundTruth : Fin 2 → ℝ) 0 := congrArg (fun v ↦ v 0) heq
      simp [manhattanAttackTarget_def, manhattanGroundTruth_def] at h0
  · rw [isAttackTrajectory_iff] at htraj_att ⊢
    rcases htraj_att with ⟨hsub, hstep, hmal⟩
    refine ⟨fun t ht i hi ↦ ?_, fun t ht i hi ↦ ?_, fun t ht j hj ↦ ?_⟩
    · have ht0 : t ≠ 0 := by omega
      have hfun : manhattanTrainingTraj p ω k t = manhattanAttackState t := by
        ext u; simp [manhattanTrainingTraj_def, ht0]
      rw [hfun]
      exact hsub t ht i hi
    · have ht0 : t ≠ 0 := by omega
      have hfun : manhattanTrainingTraj p ω k t = manhattanAttackState t := by
        ext u; simp [manhattanTrainingTraj_def, ht0]
      have hval : manhattanTrainingTraj p ω k (t + 1) i = manhattanAttackState (t + 1) i := by
        simp [manhattanTrainingTraj_def]
      rw [hfun, hval]
      exact hstep t ht i hi
    · have ht0 : t ≠ 0 := by omega
      have hval : manhattanTrainingTraj p ω k t j = manhattanAttackState t j := by
        simp [manhattanTrainingTraj_def, ht0]
      rw [hval]
      exact hmal t ht j hj
  · rw [eventND1_iff, manhattanSingleAttackerPartition_malicious, Finset.not_disjoint_iff]
    refine ⟨0, ?_, by decide⟩
    rw [SimpleGraph.mem_neighborFinset, manhattanGraph_adj_iff]
    decide
  · rw [eventND0_iff, manhattanSingleAttackerPartition_malicious, Finset.disjoint_left]
    intro u hu hmem
    have hu0 : u = 0 := by simpa using hmem
    subst hu0
    rw [SimpleGraph.mem_neighborFinset, manhattanGraph_adj_iff] at hu
    revert hu
    decide

private lemma one_half_lt_sigmoid_of_pos {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < Real.sigmoid x := by
  simpa only [one_div, Real.sigmoid_zero] using Real.sigmoid_lt hx

private lemma one_half_lt_sigmoid_posBias_paperFFNN {out : ℕ}
    (W₁ : Matrix (Fin 200) (Fin 4) ℝ) (W₂ : Matrix (Fin 100) (Fin 200) ℝ)
    (W₃ : Matrix (Fin 50) (Fin 100) ℝ)
    (W₄ : Matrix (Fin out) (Fin 50) ℝ) (hW₄ : ∀ m k, 0 ≤ W₄ m k)
    (b₁ : Fin 200 → ℝ) (b₂ : Fin 100 → ℝ) (b₃ : Fin 50 → ℝ)
    (b₄ : Fin out → ℝ) (hb₄ : ∀ m, 0 < b₄ m)
    (hin : (mkPaperFFNN 4 out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).inDim = 4)
    (hout : (mkPaperFFNN 4 out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).outDim = out)
    (x : Fin 4 → ℝ) (m : Fin out) :
    (1 / 2 : ℝ) <
      Real.sigmoid ((mkPaperFFNN 4 out W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄).realizeAt
        NeuralNetwork.relu hin hout x m) := by
  rw [mkPaperFFNN_realizeAt]
  dsimp only [Pi.add_apply]
  refine one_half_lt_sigmoid_of_pos ?_
  have hsum_nn : 0 ≤ W₄.mulVec
      (NeuralNetwork.multidimAct NeuralNetwork.relu
        (W₃.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
          (W₂.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (W₁.mulVec x + b₁)) + b₂)) +
          b₃)) m := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW₄ m k) ?_
    exact NeuralNetwork.relu_nonneg _
  linarith [hb₄ m]

/-- **Joint witness for non-zero `[4, 200, 100, 50, out]` FFNN detectors, irregular-degree
tailoring (`p = 1` on `manhattanCutEdge12` and `p = 2` on `manhattanCutEdge125`), non-zero
collaborative `gossipSgdRound` updates, and `expected_gossipMergeState_eq manhattanTransition`**
(Sections III-B, IV-B, IV-C, and V-C). -/
theorem manhattan_detectors_and_collaborative_witness :
    let W₁ : Matrix (Fin 200) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b₁ : Fin 200 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let W₂ : Matrix (Fin 100) (Fin 200) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b₂ : Fin 100 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let W₃ : Matrix (Fin 50) (Fin 100) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b₃ : Fin 50 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let W₄nd : Matrix (Fin 1) (Fin 50) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b₄nd : Fin 1 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let W₄nl : Matrix (Fin 4) (Fin 50) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b₄nl : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let ndNet := mkPaperFFNN 4 1 W₁ b₁ W₂ b₂ W₃ b₃ W₄nd b₄nd
    let nlNet := mkPaperFFNN 4 4 W₁ b₁ W₂ b₂ W₃ b₃ W₄nl b₄nl
    let traj : Fin 1 → ℕ → Fin 9 → EuclideanSpace ℝ (Fin 2) :=
      fun _ t i ↦ manhattanAttackState t i
    let feat1 := sdFeatureVec manhattanGraph traj 2 1 manhattanNbr1
    let padDeg3 := sdTailoredFeatureVec manhattanCutEdge12 4 traj 2 1 manhattanNbr1Cut12
    let padDeg2 := sdTailoredFeatureVec manhattanCutEdge125 4 traj 2 1 manhattanNbr1Cut125
    let W_r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let W_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let g_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let hinNd := inDim_mkPaperFFNN 4 1 W₁ b₁ W₂ b₂ W₃ b₃ W₄nd b₄nd
    let houtNd := outDim_mkPaperFFNN 4 1 W₁ b₁ W₂ b₂ W₃ b₃ W₄nd b₄nd
    let hinNl := inDim_mkPaperFFNN 4 4 W₁ b₁ W₂ b₂ W₃ b₃ W₄nl b₄nl
    let houtNl := outDim_mkPaperFFNN 4 4 W₁ b₁ W₂ b₂ W₃ b₃ W₄nl b₄nl
    IsPaperFFNNArch ndNet 4 1 ∧
      IsPaperFFNNArch nlNet 4 4 ∧
      manhattanCutEdge12.degree 1 = 3 ∧
      manhattanCutEdge125.degree 1 = 2 ∧
      nnDetectScore ndNet NeuralNetwork.relu hinNd houtNd feat1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      nnDetectScore ndNet NeuralNetwork.relu hinNd houtNd padDeg3 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      nnDetectScore ndNet NeuralNetwork.relu hinNd houtNd padDeg2 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      (∀ m : Fin 4,
        nnLocalizeVec nlNet NeuralNetwork.relu hinNl houtNl feat1 m ∈ Set.Ioo (1 / 2 : ℝ) 1) ∧
      gossipSgdRound (1 / 2) (1 / 10) W_r W_i g_i = WithLp.toLp 2 ![(9 / 20 : ℝ), 9 / 20] ∧
      gossipSgdRound (1 / 2) (1 / 10) W_r W_i g_i ≠ 0 ∧
      (∀ (W : Fin 9 → EuclideanSpace ℝ (Fin 2)) (u : Fin 9),
        (Fintype.card (Fin 9) : ℝ)⁻¹ •
            ∑ i : Fin 9, ∑ j : Fin 9, manhattanTransition i j • gossipMergeState i j W u =
          ∑ v : Fin 9, expectedManhattanGossip u v • W v) := by
  dsimp only
  have hsgd : gossipSgdRound (1 / 2) (1 / 10)
      (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![(0 : ℝ), 1])
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) =
      WithLp.toLp 2 ![(9 / 20 : ℝ), 9 / 20] := by
    rw [gossipSgdRound_def]
    ext k
    fin_cases k <;> simp <;> norm_num
  have hsgd_ne : gossipSgdRound (1 / 2) (1 / 10)
      (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![(0 : ℝ), 1])
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) ≠ 0 := by
    rw [hsgd]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp at h0
  refine ⟨mkPaperFFNN_isPaperFFNNArch _ _ _ _ _ _ _ _ _ _,
    mkPaperFFNN_isPaperFFNNArch _ _ _ _ _ _ _ _ _ _,
    manhattanCutEdge12_degree_one, manhattanCutEdge125_degree_one, ?_, ?_, ?_, ?_, hsgd, hsgd_ne,
    ?_⟩
  · refine ⟨?_, nnDetectScore_lt_one _ _ _ _ _⟩
    rw [nnDetectScore_def]
    exact one_half_lt_sigmoid_posBias_paperFFNN _ _ _ _ (fun _ _ ↦ zero_le_one) _ _ _ _
      (fun _ ↦ by norm_num) _ _ _ 0
  · refine ⟨?_, nnDetectScore_lt_one _ _ _ _ _⟩
    rw [nnDetectScore_def]
    exact one_half_lt_sigmoid_posBias_paperFFNN _ _ _ _ (fun _ _ ↦ zero_le_one) _ _ _ _
      (fun _ ↦ by norm_num) _ _ _ 0
  · refine ⟨?_, nnDetectScore_lt_one _ _ _ _ _⟩
    rw [nnDetectScore_def]
    exact one_half_lt_sigmoid_posBias_paperFFNN _ _ _ _ (fun _ _ ↦ zero_le_one) _ _ _ _
      (fun _ ↦ by norm_num) _ _ _ 0
  · intro m
    refine ⟨?_, (nnLocalizeVec_mem_Ioo _ _ _ _ _ m).2⟩
    rw [nnLocalizeVec_apply]
    exact one_half_lt_sigmoid_posBias_paperFFNN _ _ _ _ (fun _ _ ↦ zero_le_one) _ _ _ _
      (fun _ ↦ by norm_num) _ _ _ m
  · intro W u
    rw [expected_gossipMergeState_eq manhattanTransition manhattanTransition_diag
      manhattanTransition_row_sum W u, expectedManhattanGossip_eq]
    have h2n : 2 * (Fintype.card (Fin 9) : ℝ) = 18 := by norm_num
    have hdiag_fn : (fun a : Fin 9 ↦ ∑ b : Fin 9,
        (manhattanTransition a b + manhattanTransition b a)) = fun _ ↦ (2 : ℝ) := by
      funext a
      rw [Finset.sum_add_distrib, manhattanTransition_row_sum a]
      have hcol : ∑ b : Fin 9, manhattanTransition b a = 1 := by
        simpa only [manhattanTransition_isSymm.apply] using manhattanTransition_row_sum a
      rw [hcol]
      norm_num
    rw [h2n, hdiag_fn]

end JointWitnesses

end Papers.arxiv_2101_06917
