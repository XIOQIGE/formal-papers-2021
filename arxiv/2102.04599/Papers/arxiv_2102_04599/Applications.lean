/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.SphereSobolevWce
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2102_04599.Asymptotics

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.NumericalAnalysis.SphericalDesign.QmcDesignError
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Minimax Spherical Designs: L1-PCA, Probabilistic Jittered Sampling, and Spherical QMC

Formalizes Section 4 (`\label{sec: application}`) and the probabilistic formulation of Corollary
`\label{cor: asymptotic minimax design}` from `arXiv:2102.04599`:

1. **Section 4.1 (`L1-Principal Component Analysis`)**:
   - Classical $L^2$-PCA objective $\|X w\|_2$ and quadratic-form identity
     $\|X w\|_2^2 = w^\top X^\top X w$ (`l2PcaObjective`, `l2PcaObjective_sq_eq_quadForm`,
     `IsFirstL2PrincipalComponent`, `exists_isFirstL2PrincipalComponent`).
   - Robust $L^1$-PCA objective $\|X v\|_1 = \sum_{i=1}^n |\langle x_i, v \rangle|$
     (`l1PcaObjective`, `l1PcaObjective_eq_sum_abs_inner`, `IsFirstL1PrincipalComponent`,
     `exists_isFirstL1PrincipalComponent`).
   - Normalized data matrices (`dataMatrixOfSphere`, `IsNormalizedDataMatrix`), exact bridge to
     `directionalEnergy`, `maxEnergy`, and `minimalEnergy` (`l1PcaObjective_dataMatrixOfSphere`,
     `sSup_l1PcaObjective_dataMatrixOfSphere`, `sInf_max_l1PcaObjective_eq_minimalEnergy`),
     explained-proportion range $[0, 1]$ (`l1ExplainedProportion`,
     `l1ExplainedProportion_mem_Icc`), and collinear best-case characterization up to sign flip
     (`l1Pca_collinear_best_case`, `exists_collinear_l1Pca_witness`).
   - Proposition `\label{prop: L1 PCA}`: fixed-dimension bounds (`l1Pca_fixed_dim_bounds`),
     unconditional arbitrary-dimension lower bound (`l1Pca_arbitrary_dim_lower`), counterexample
     witness at $(n, p) = (1, 2)$ (`not_l1Pca_arbitrary_dim_upper_one_two`), exact necessary and
     sufficient upper-bound criterion $4 p \le 5 n$ (`l1Pca_arbitrary_dim_upper_iff`), and
     repaired two-sided bounds for $p < n$ (`l1Pca_arbitrary_dim_bounds`,
     `l1Pca_arbitrary_dim_strict_bounds`).
2. **Probabilistic Formulation of Corollary `\label{cor: asymptotic minimax design}`**:
   - Product conditional uniform measure `sphereJitteredMeasure` over cells of an area-regular
     partition on `UnitSphere p`, probability-measure and almost-sure cell-membership properties
     (`isProbabilityMeasure_sphereJitteredMeasure`, `ae_mem_cell_sphereJitteredMeasure`), and
     almost-sure / expectation convergence $\mathbb{E}[E_{n,p}(u^\star) / \mathcal{E}_{n,p}] \to 1$
     (`ae_and_expectation_tendsto_maxEnergy_div_minimalEnergy_one`,
     `exists_probabilistic_asymptotic_minimax_design`).
3. **Section 4.2 (`Quasi-Monte Carlo for surface integrals on the unit sphere`)**:
   - Standard-Lean-axioms counterexample `not_bddAbove_unnormalized_sphereSobolev_error` showing
     that without unit-ball normalization $\|f\|_{H^s} \le 1$, the worst-case Sobolev quadrature
     error in `\eqref{eqn:qmc convergence}` is unbounded above for every $p \ge 2$, $n \ge 1$,
     $s \in \mathbb{R}$, and node configuration $u$.
   - Standard-Lean-axioms counterexample `exists_circle_qmcRmse_seven_quarters_le` and
     `not_qmc_literal_dim_exponent_lower_bound` on $S^1$ ($p = 2$, $s = 7/4 \in (p/2, p/2 + 1)$)
     showing via Chebyshev zonal kernels that equal-arc jittered QMC achieves $O(N^{-1}) =
     o(N^{-s/p}) = o(N^{-7/8})$, refuting the literal ambient-dimension exponent $n^{-s/p}$.
   - Repaired Theorem `\label{thm: qmc design}` (`qmc_design_sobolev_error_bounds`,
     `exists_asymptotic_minimax_qmc_design`, `exists_deterministic_minimax_qmc_nodes`) on
     `UnitSphere p` ($p \ge 2$) over the unit ball of $H^s(S^{p-1})$ for
     $(p - 1) / 2 < s < (p - 1) / 2 + 1$ with optimal two-sided rate $n^{-s/(p-1)}$.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 3, Corollary `\label{cor: asymptotic minimax design}` (lines 1081–1083):
  `sphereJitteredMeasure`, `isProbabilityMeasure_sphereJitteredMeasure`,
  `ae_mem_cell_sphereJitteredMeasure`,
  `ae_and_expectation_tendsto_maxEnergy_div_minimalEnergy_one`,
  `exists_probabilistic_asymptotic_minimax_design`.
- Section 4.1, `\eqref{eqn: L2PCA}`, `\eqref{eqn: L1PCA}`, Proposition `\label{prop: L1 PCA}`
  (`\eqref{eqn: L1 PCA p fixed}`–`\eqref{eqn: L1 PCA p arbitrary}`), and statistical discussion
  (lines 1130–1155): `l2PcaObjective`, `l2PcaObjective_sq_eq_quadForm`,
  `IsFirstL2PrincipalComponent`, `exists_isFirstL2PrincipalComponent`, `l1PcaObjective`,
  `l1PcaObjective_eq_sum_abs_inner`, `IsFirstL1PrincipalComponent`,
  `exists_isFirstL1PrincipalComponent`, `dataMatrixOfSphere`, `IsNormalizedDataMatrix`,
  `isNormalizedDataMatrix_iff_exists_dataMatrixOfSphere`, `l1PcaObjective_dataMatrixOfSphere`,
  `sSup_l1PcaObjective_dataMatrixOfSphere`, `sInf_max_l1PcaObjective_eq_minimalEnergy`,
  `l1ExplainedProportion`, `l1ExplainedProportion_mem_Icc`, `l1Pca_collinear_best_case`,
  `exists_collinear_l1Pca_witness`, `l1Pca_fixed_dim_bounds`, `l1Pca_arbitrary_dim_lower`,
  `not_l1Pca_arbitrary_dim_upper_one_two`, `l1Pca_arbitrary_dim_upper_iff`,
  `l1Pca_arbitrary_dim_bounds`, `l1Pca_arbitrary_dim_strict_bounds`.
- Section 4.2, Theorem `\label{thm: qmc design}` and `\eqref{eqn:qmc convergence}`
  (lines 1156–1169): `sphereWceSq`, `sphereQmcRmse`,
  `not_bddAbove_unnormalized_sphereSobolev_error`,
  `exists_circle_qmcRmse_seven_quarters_le`,
  `not_qmc_literal_dim_exponent_lower_bound`, `qmc_design_sobolev_error_bounds`,
  `exists_asymptotic_minimax_qmc_design`, `exists_deterministic_minimax_qmc_nodes`.

## Formalization notes

1. Proposition `\label{prop: L1 PCA}`, `\eqref{eqn: L1 PCA p arbitrary}` (lines 1147–1150) drops the
   hypothesis $n > p$ from Theorem `\label{thm: asymptotics, arbitrary p}`; when $5 n < 4 p$ (e.g.,
   $n = 1, p = 2$), $\mathcal{E}_{n,p} / n = 1 / \sqrt{n} > \sqrt{5 / (4 p)}$
   (`not_l1Pca_arbitrary_dim_upper_one_two`), with exact characterization $4 p \le 5 n$ proved in
   `l1Pca_arbitrary_dim_upper_iff`.
2. Theorem `\label{thm: qmc design}` (`\eqref{eqn:qmc convergence}`, lines 1162–1168) omits the
   unit-ball normalization $\|f\|_{H^s} \le 1$ (`not_bddAbove_unnormalized_sphereSobolev_error`) and
   writes ambient dimension $p$ instead of intrinsic sphere dimension $d = p - 1$ in
   $s \in (p / 2, p / 2 + 1)$ and $n^{-s / p}$ (`not_qmc_literal_dim_exponent_lower_bound`). See
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace MvPolynomial Topology

namespace Papers.arxiv_2102_04599

private lemma continuous_sum_univ' {α ι E : Type*} [TopologicalSpace α] [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : ι → α → E}
    (hf : ∀ i, Continuous (f i)) : Continuous fun a ↦ ∑ i, f i a := by
  classical
  exact Finset.univ.induction_on (by simp [continuous_const]) fun i s hi ih ↦ by
    simpa only [Finset.sum_insert hi, Pi.add_def] using (hf i).add ih

/-! ### Section 4.1: Classical L2-PCA and Robust L1-PCA -/

/-- Classical $L^2$-PCA objective $\|X w\|_2$ (`\eqref{eqn: L2PCA}`) for a data matrix
`X : Matrix (Fin n) (Fin p) ℝ` and unit direction `w : UnitSphere p`. -/
def l2PcaObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w : UnitSphere p) : ℝ :=
  ‖WithLp.toLp 2 (X.mulVec fun j ↦ w.1 j)‖

/-- Definitional unfolding of `l2PcaObjective`. -/
theorem l2PcaObjective_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w : UnitSphere p) :
    l2PcaObjective X w = ‖WithLp.toLp 2 (X.mulVec fun j ↦ w.1 j)‖ :=
  (rfl)

/-- Nonnegativity of `l2PcaObjective`. -/
theorem l2PcaObjective_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w : UnitSphere p) :
    0 ≤ l2PcaObjective X w :=
  norm_nonneg _

/-- Quadratic-form identity `\|X w\|_2^2 = w^\top X^\top X w` in `\eqref{eqn: L2PCA}`. -/
theorem l2PcaObjective_sq_eq_quadForm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (w : UnitSphere p) :
    l2PcaObjective X w ^ 2 =
      dotProduct (fun j ↦ w.1 j) ((X.transpose * X).mulVec fun j ↦ w.1 j) := by
  rw [l2PcaObjective_def, EuclideanSpace.norm_sq_eq]
  have hsq (i : Fin n) : ‖(WithLp.toLp 2 (X.mulVec fun j ↦ w.1 j)) i‖ ^ 2 =
      (∑ j : Fin p, X i j * w.1 j) * (∑ k : Fin p, X i k * w.1 k) := by
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  simp_rw [hsq]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i : Fin n, (∑ j : Fin p, X i j * w.1 j) * (∑ k : Fin p, X i k * w.1 k)
      = ∑ i : Fin n, ∑ j : Fin p, ∑ k : Fin p, w.1 j * (X i j * X i k * w.1 k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin p, w.1 j * (X i j * X i k * w.1 k) := Finset.sum_comm
    _ = ∑ j : Fin p, w.1 j * ∑ k : Fin p, (∑ i : Fin n, X i j * X i k) * w.1 k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_mul]

/-- Continuity of `l2PcaObjective X` on `UnitSphere p`. -/
theorem continuous_l2PcaObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Continuous (l2PcaObjective X) := by
  have hvec : Continuous (fun w : UnitSphere p ↦ WithLp.toLp 2 (X.mulVec fun j ↦ w.1 j)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_sum_univ' fun j ↦ continuous_const.mul ?_
    exact (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  exact continuous_norm.comp hvec

/-- Predicate that `w : UnitSphere p` is a first principal component of $L^2$-PCA for `X`
(`\eqref{eqn: L2PCA}`). -/
def IsFirstL2PrincipalComponent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (w : UnitSphere p) : Prop :=
  IsMaxOn (l2PcaObjective X) Set.univ w

/-- Equivalence unfolding of `IsFirstL2PrincipalComponent`. -/
@[simp]
theorem isFirstL2PrincipalComponent_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (w : UnitSphere p) :
    IsFirstL2PrincipalComponent X w ↔ ∀ u : UnitSphere p, l2PcaObjective X u ≤ l2PcaObjective X w :=
  ⟨fun h u ↦ h (Set.mem_univ u), fun h u _ ↦ h u⟩

/-- Existence of a first $L^2$-principal component on `UnitSphere p` for `1 ≤ p`. -/
theorem exists_isFirstL2PrincipalComponent {n p : ℕ} (hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ w : UnitSphere p, IsFirstL2PrincipalComponent X w := by
  have := nonempty_unitSphere hp
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_l2PcaObjective X).continuousOn
  exact ⟨w, hw⟩

/-- Robust $L^1$-PCA objective $\|X v\|_1 = \sum_{i=1}^n |(X v)_i|$ (`\eqref{eqn: L1PCA}`). -/
def l1PcaObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : UnitSphere p) : ℝ :=
  ∑ i : Fin n, |X.mulVec (fun j ↦ v.1 j) i|

/-- Definitional unfolding of `l1PcaObjective`. -/
theorem l1PcaObjective_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : UnitSphere p) :
    l1PcaObjective X v = ∑ i : Fin n, |X.mulVec (fun j ↦ v.1 j) i| :=
  (rfl)

/-- Nonnegativity of `l1PcaObjective`. -/
theorem l1PcaObjective_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : UnitSphere p) :
    0 ≤ l1PcaObjective X v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Row-wise inner-product formula `\|X v\|_1 = \sum_{i=1}^n |\langle x_i, v \rangle|` in
`\eqref{eqn: L1PCA}`. -/
theorem l1PcaObjective_eq_sum_abs_inner {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : UnitSphere p) :
    l1PcaObjective X v = ∑ i : Fin n, |⟪WithLp.toLp 2 (X i), v.1⟫_ℝ| := by
  rw [l1PcaObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg abs ?_
  simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Continuity of `l1PcaObjective X` on `UnitSphere p`. -/
theorem continuous_l1PcaObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Continuous (l1PcaObjective X) := by
  rw [show l1PcaObjective X = fun v ↦ ∑ i : Fin n, |⟪WithLp.toLp 2 (X i), v.1⟫_ℝ| from
    funext (l1PcaObjective_eq_sum_abs_inner X)]
  exact continuous_sum_univ' fun i ↦ (continuous_const.inner continuous_subtype_val).abs

/-- Predicate that `v : UnitSphere p` is a first principal component of $L^1$-PCA for `X`
(`\eqref{eqn: L1PCA}`). -/
def IsFirstL1PrincipalComponent {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : UnitSphere p) : Prop :=
  IsMaxOn (l1PcaObjective X) Set.univ v

/-- Equivalence unfolding of `IsFirstL1PrincipalComponent`. -/
@[simp]
theorem isFirstL1PrincipalComponent_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : UnitSphere p) :
    IsFirstL1PrincipalComponent X v ↔ ∀ w : UnitSphere p, l1PcaObjective X w ≤ l1PcaObjective X v :=
  ⟨fun h w ↦ h (Set.mem_univ w), fun h w _ ↦ h w⟩

/-- Existence of a first $L^1$-principal component on `UnitSphere p` for `1 ≤ p`. -/
theorem exists_isFirstL1PrincipalComponent {n p : ℕ} (hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ v : UnitSphere p, IsFirstL1PrincipalComponent X v := by
  have := nonempty_unitSphere hp
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_l1PcaObjective X).continuousOn
  exact ⟨v, hv⟩

/-- Data matrix $X \in \mathbb{R}^{n \times p}$ whose rows are the unit vectors `u i`. -/
def dataMatrixOfSphere {n p : ℕ} (u : Fin n → UnitSphere p) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j ↦ (u i).1 j

/-- Definitional unfolding of `dataMatrixOfSphere`. -/
theorem dataMatrixOfSphere_apply {n p : ℕ} (u : Fin n → UnitSphere p) (i : Fin n) (j : Fin p) :
    dataMatrixOfSphere u i j = (u i).1 j :=
  (rfl)

/-- Predicate that every row of `X : Matrix (Fin n) (Fin p) ℝ` lies on the unit sphere $S^{p-1}$. -/
def IsNormalizedDataMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ i : Fin n, WithLp.toLp 2 (X i) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1

/-- Every `dataMatrixOfSphere u` is a normalized data matrix. -/
theorem isNormalizedDataMatrix_dataMatrixOfSphere {n p : ℕ} (u : Fin n → UnitSphere p) :
    IsNormalizedDataMatrix (dataMatrixOfSphere u) := fun i ↦ by
  have heq : WithLp.toLp 2 (dataMatrixOfSphere u i) = (u i).1 := by
    ext j; rfl
  rw [heq]
  exact (u i).2

/-- `IsNormalizedDataMatrix X` holds iff `X = dataMatrixOfSphere u` for some `u`. -/
theorem isNormalizedDataMatrix_iff_exists_dataMatrixOfSphere {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) :
    IsNormalizedDataMatrix X ↔ ∃ u : Fin n → UnitSphere p, X = dataMatrixOfSphere u := by
  refine ⟨fun hX ↦ ⟨fun i ↦ ⟨WithLp.toLp 2 (X i), hX i⟩, ?_⟩, ?_⟩
  · ext i j; rfl
  · rintro ⟨u, rfl⟩
    exact isNormalizedDataMatrix_dataMatrixOfSphere u

/-- Exact identification between `l1PcaObjective (dataMatrixOfSphere u)` and `directionalEnergy u`
(journal line 1140). -/
@[simp, grind =]
theorem l1PcaObjective_dataMatrixOfSphere {n p : ℕ} (u : Fin n → UnitSphere p)
    (v : UnitSphere p) :
    l1PcaObjective (dataMatrixOfSphere u) v = directionalEnergy u v := by
  rw [l1PcaObjective_eq_sum_abs_inner, directionalEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : WithLp.toLp 2 (dataMatrixOfSphere u i) = (u i).1 := by ext j; rfl
  rw [hrow]

/-- Supremum of `l1PcaObjective (dataMatrixOfSphere u)` over `UnitSphere p` equals `maxEnergy u`. -/
@[simp, grind =]
theorem sSup_l1PcaObjective_dataMatrixOfSphere {n p : ℕ} (u : Fin n → UnitSphere p) :
    sSup (Set.range (l1PcaObjective (dataMatrixOfSphere u))) = maxEnergy u := by
  rw [maxEnergy_def, funext (l1PcaObjective_dataMatrixOfSphere u)]

/-- Infimum over all normalized $n \times p$ data matrices of $\sup_{v \in S^{p-1}} \|X v\|_1$
equals `minimalEnergy n p`. -/
theorem sInf_max_l1PcaObjective_eq_minimalEnergy (n p : ℕ) :
    sInf { e : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ,
      IsNormalizedDataMatrix X ∧ e = sSup (Set.range (l1PcaObjective X)) } =
      minimalEnergy n p := by
  rw [minimalEnergy_def]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨u, rfl⟩ := (isNormalizedDataMatrix_iff_exists_dataMatrixOfSphere X).mp hX
    exact ⟨u, (sSup_l1PcaObjective_dataMatrixOfSphere u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨dataMatrixOfSphere u, isNormalizedDataMatrix_dataMatrixOfSphere u,
      (sSup_l1PcaObjective_dataMatrixOfSphere u).symm⟩

/-- Proportion of a normalized data matrix explained by the first $L^1$-principal component:
$(\sup_{v \in S^{p-1}} \|X v\|_1) / n$ (journal line 1153). -/
def l1ExplainedProportion {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  sSup (Set.range (l1PcaObjective X)) / (n : ℝ)

/-- Definitional unfolding of `l1ExplainedProportion`. -/
theorem l1ExplainedProportion_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    l1ExplainedProportion X = sSup (Set.range (l1PcaObjective X)) / (n : ℝ) :=
  (rfl)

/-- On `dataMatrixOfSphere u`, `l1ExplainedProportion` equals `maxEnergy u / n`. -/
@[simp, grind =]
theorem l1ExplainedProportion_dataMatrixOfSphere {n p : ℕ} (u : Fin n → UnitSphere p) :
    l1ExplainedProportion (dataMatrixOfSphere u) = maxEnergy u / (n : ℝ) := by
  rw [l1ExplainedProportion_def, sSup_l1PcaObjective_dataMatrixOfSphere]

/-- For every normalized data matrix `X`, `l1ExplainedProportion X ∈ [0, 1]` (journal line 1153). -/
theorem l1ExplainedProportion_mem_Icc {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsNormalizedDataMatrix X) :
    l1ExplainedProportion X ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨u, rfl⟩ := (isNormalizedDataMatrix_iff_exists_dataMatrixOfSphere X).mp hX
  rw [l1ExplainedProportion_dataMatrixOfSphere]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨div_nonneg (maxEnergy_nonneg u) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
    exact maxEnergy_le_natCast u

/-- **Collinear Best-Case Characterization of $L^1$-PCA** (journal lines 1153–1154): if all rows
`u i` lie on the line spanned by `u ⟨0, hn⟩` (`u i = ± u ⟨0, hn⟩`), then the explained proportion
equals `1` and the first $L^1$-principal components are precisely `± u ⟨0, hn⟩`. -/
theorem l1Pca_collinear_best_case {n p : ℕ} (hn : 1 ≤ n) {u : Fin n → UnitSphere p}
    (hcol : ∀ i : Fin n, u i = u ⟨0, hn⟩ ∨ u i = -u ⟨0, hn⟩) :
    l1ExplainedProportion (dataMatrixOfSphere u) = 1 ∧
      (∀ v : UnitSphere p,
        IsFirstL1PrincipalComponent (dataMatrixOfSphere u) v ↔
          v = u ⟨0, hn⟩ ∨ v = -u ⟨0, hn⟩) := by
  let x₀ : UnitSphere p := u ⟨0, hn⟩
  have hdir_x0 : directionalEnergy u x₀ = n := by
    rw [directionalEnergy_def]
    have hterm (i : Fin n) : |⟪(u i).1, x₀.1⟫_ℝ| = 1 := by
      rcases hcol i with hi | hi
      · rw [hi, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀]; norm_num
      · rw [hi]
        simp only [coe_neg_sphere, inner_neg_left, abs_neg]
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀]
        norm_num
    simp [hterm]
  have hmax : maxEnergy u = n :=
    le_antisymm (maxEnergy_le_natCast u) ((hdir_x0 ▸ directionalEnergy_le_maxEnergy u x₀))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨by rw [l1ExplainedProportion_dataMatrixOfSphere, hmax, div_self hn_pos.ne'], fun v ↦ ?_⟩
  rw [isFirstL1PrincipalComponent_iff]
  simp_rw [l1PcaObjective_dataMatrixOfSphere]
  constructor
  · intro hv
    have hv_eq : directionalEnergy u v = n :=
      le_antisymm (directionalEnergy_le_natCast u v) (hdir_x0 ▸ hv x₀)
    have hsum_zero : ∑ i : Fin n, (1 - |⟪(u i).1, v.1⟫_ℝ|) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← directionalEnergy_def, hv_eq, sub_self]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - |⟪(u i).1, v.1⟫_ℝ| := fun i _ ↦ by
      have hcs := abs_real_inner_le_norm (u i).1 v.1
      rw [norm_eq_of_mem_sphere (u i), norm_eq_of_mem_sphere v, mul_one] at hcs
      linarith
    have h0_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero ⟨0, hn⟩
      (Finset.mem_univ _)
    have habs_eq : |⟪x₀.1, v.1⟫_ℝ| = 1 := by dsimp [x₀]; linarith
    rcases abs_eq zero_le_one |>.mp habs_eq with hin1 | hin_neg1
    · left
      apply Subtype.ext
      have hsq : ‖v.1 - x₀.1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere x₀,
          real_inner_comm x₀.1 v.1, hin1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right
      apply Subtype.ext
      have hsq : ‖v.1 + x₀.1‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere x₀,
          real_inner_comm x₀.1 v.1, hin_neg1]
        ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | rfl) w
    · exact (directionalEnergy_le_natCast u w).trans_eq hdir_x0.symm
    · rw [directionalEnergy_neg_right]
      exact (directionalEnergy_le_natCast u w).trans_eq hdir_x0.symm

/-- Non-vacuity witness for `l1Pca_collinear_best_case`: for `1 ≤ n` and `1 ≤ p`, there exists a
normalized $n \times p$ data matrix with explained proportion `1`. -/
theorem exists_collinear_l1Pca_witness {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∃ X : Matrix (Fin n) (Fin p) ℝ,
      IsNormalizedDataMatrix X ∧ l1ExplainedProportion X = 1 := by
  let e₀ : UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
  let u : Fin n → UnitSphere p := fun _ ↦ e₀
  exact ⟨dataMatrixOfSphere u, isNormalizedDataMatrix_dataMatrixOfSphere u,
    (l1Pca_collinear_best_case hn (u := u) fun _ ↦ Or.inl rfl).1⟩

/-- **Proposition `prop: L1 PCA`, Part 1 (`\eqref{eqn: L1 PCA p fixed}`)**: for every fixed
`1 ≤ p`, there exists `C_p > 0` such that for all `1 ≤ n`, the worst-case $L^1$-PCA explained
proportion over normalized $n \times p$ data matrices satisfies
`gammaRatio p ≤ inf_X l1ExplainedProportion X ≤ gammaRatio p + C_p * n ^ (-1 / p)`. -/
theorem l1Pca_fixed_dim_bounds {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1,
      let wc := sInf { e : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ,
        IsNormalizedDataMatrix X ∧ e = l1ExplainedProportion X }
      gammaRatio p ≤ wc ∧ wc ≤ gammaRatio p + C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
  obtain ⟨C_p, hC_pos, hbound⟩ := minimalEnergy_div_asymptotics hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  have hwc_eq : sInf { e : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ,
      IsNormalizedDataMatrix X ∧ e = l1ExplainedProportion X } =
      minimalEnergy n p / (n : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := exists_maxEnergy_eq_minimalEnergy (n := n) hp
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨dataMatrixOfSphere u₀, isNormalizedDataMatrix_dataMatrixOfSphere u₀,
        by rw [l1ExplainedProportion_dataMatrixOfSphere, hu₀]⟩
      rintro _ ⟨X, hX, rfl⟩
      exact (l1ExplainedProportion_mem_Icc hX).1
    · refine le_csInf ⟨_, dataMatrixOfSphere u₀, isNormalizedDataMatrix_dataMatrixOfSphere u₀,
        rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨u, rfl⟩ := (isNormalizedDataMatrix_iff_exists_dataMatrixOfSphere X).mp hX
      rw [l1ExplainedProportion_dataMatrixOfSphere]
      exact div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy u) (Nat.cast_nonneg n)
  dsimp only
  rw [hwc_eq]
  exact hbound n hn

/-- Unconditional arbitrary-dimension lower bound in `\eqref{eqn: L1 PCA p arbitrary}`: for ALL
positive integers `1 ≤ p` and `1 ≤ n` (without requiring `p < n`),
`Real.sqrt (2 / (Real.pi * (p + 1))) < minimalEnergy n p / n`. -/
theorem l1Pca_arbitrary_dim_lower {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    Real.sqrt (2 / (Real.pi * ((p : ℝ) + 1))) < minimalEnergy n p / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases lt_or_ge p n with hpn | hnp
  · have hlow := (minimalEnergy_arbitrary_dim_bounds hp hpn).1
    have hrew : Real.sqrt (2 / Real.pi) * ((n : ℝ) / Real.sqrt ((p : ℝ) + 1)) / (n : ℝ) =
        Real.sqrt (2 / (Real.pi * ((p : ℝ) + 1))) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
        Real.sqrt_mul Real.pi_pos.le]
      field_simp [hn_pos.ne']
    exact hrew ▸ (div_lt_div_of_pos_right hlow hn_pos)
  · rw [← averageEnergy_def, averageEnergy_eq_inv_sqrt_of_le hn hnp]
    have hlt_sq : 2 / (Real.pi * ((p : ℝ) + 1)) < ((Real.sqrt n)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hn_pos.le]
      have hp_ge : (n : ℝ) ≤ p := by exact_mod_cast hnp
      have hden : 2 * (n : ℝ) < Real.pi * ((p : ℝ) + 1) := by
        nlinarith [Real.pi_gt_three, hn_pos]
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * (n : ℝ) * (n : ℝ)⁻¹ = 2 := mul_inv_cancel_right₀ hn_pos.ne' 2
      nlinarith [mul_lt_mul_of_pos_right hden (inv_pos.mpr hn_pos)]
    exact (Real.sqrt_lt_sqrt (by positivity) hlt_sq).trans_eq
      (Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg n)))

/-- **Source Erratum Witness (`\eqref{eqn: L1 PCA p arbitrary}`)**: at `n = 1, p = 2`, the literal
upper bound `minimalEnergy n p / n ≤ Real.sqrt (5 / (4 * p))` is false (`1 > √(5/8)`). -/
theorem not_l1Pca_arbitrary_dim_upper_one_two :
    ¬ (minimalEnergy 1 2 / (1 : ℝ) ≤ Real.sqrt (5 / (4 * (2 : ℝ)))) := by
  rw [div_one, (minimalEnergy_eq_sqrt_iff_le (by decide : 1 ≤ 2)).mpr (by decide : 1 ≤ 2),
    Nat.cast_one, Real.sqrt_one]
  intro hle
  have hsq := pow_le_pow_left₀ zero_le_one hle 2
  rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- **Exact Sharp Characterization of the Upper Bound in `\eqref{eqn: L1 PCA p arbitrary}`**: for
all positive integers `1 ≤ p` and `1 ≤ n`,
`minimalEnergy n p / n ≤ Real.sqrt (5 / (4 * p))` holds if and only if `4 * p ≤ 5 * n`. -/
theorem l1Pca_arbitrary_dim_upper_iff {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    minimalEnergy n p / (n : ℝ) ≤ Real.sqrt (5 / (4 * (p : ℝ))) ↔ 4 * p ≤ 5 * n := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases lt_or_ge p n with hpn | hnp
  · refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
    have hup := (minimalEnergy_arbitrary_dim_bounds hp hpn).2
    have hdiv := (div_lt_div_of_pos_right hup hn_pos).le
    have hrhs : (Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p) / (n : ℝ) =
        Real.sqrt (5 / (4 * (p : ℝ))) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
    rwa [hrhs] at hdiv
  · rw [← averageEnergy_def, averageEnergy_eq_inv_sqrt_of_le hn hnp]
    rw [← sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg n)) (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
    constructor
    · intro hle
      have hmul : 4 * (p : ℝ) ≤ 5 * (n : ℝ) := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (p : ℝ))).mp hle
        have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hcancel : (n : ℝ) * ((n : ℝ)⁻¹ * (4 * (p : ℝ))) = 4 * (p : ℝ) := by
          field_simp [hn_pos.ne']
        linarith
      exact_mod_cast hmul
    · intro h45
      have hmul : 4 * (p : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast h45
      rw [le_div_iff₀ (by positivity)]
      calc (n : ℝ)⁻¹ * (4 * (p : ℝ))
          ≤ (n : ℝ)⁻¹ * (5 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
        _ = 5 := by field_simp [hn_pos.ne']

/-- **Proposition `prop: L1 PCA`, Part 2 (`\eqref{eqn: L1 PCA p arbitrary}`, strict repaired form
for `p < n`)**: for `1 ≤ p` and `p < n`,
`Real.sqrt (2 / (Real.pi * (p + 1))) < minimalEnergy n p / n < Real.sqrt (5 / (4 * p))`. -/
theorem l1Pca_arbitrary_dim_strict_bounds {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    Real.sqrt (2 / (Real.pi * ((p : ℝ) + 1))) < minimalEnergy n p / (n : ℝ) ∧
      minimalEnergy n p / (n : ℝ) < Real.sqrt (5 / (4 * (p : ℝ))) := by
  have hn : 1 ≤ n := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨l1Pca_arbitrary_dim_lower hp hn, ?_⟩
  have hup := (minimalEnergy_arbitrary_dim_bounds hp hpn).2
  have hdiv := div_lt_div_of_pos_right hup hn_pos
  have hrhs : (Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p) / (n : ℝ) =
      Real.sqrt (5 / (4 * (p : ℝ))) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
  rwa [hrhs] at hdiv

/-- **Proposition `prop: L1 PCA`, Part 2 (`\eqref{eqn: L1 PCA p arbitrary}`, non-strict repaired
form under `4 * p ≤ 5 * n`)**. -/
theorem l1Pca_arbitrary_dim_bounds {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (h45 : 4 * p ≤ 5 * n) :
    Real.sqrt (2 / (Real.pi * ((p : ℝ) + 1))) ≤ minimalEnergy n p / (n : ℝ) ∧
      minimalEnergy n p / (n : ℝ) ≤ Real.sqrt (5 / (4 * (p : ℝ))) :=
  ⟨(l1Pca_arbitrary_dim_lower hp hn).le, (l1Pca_arbitrary_dim_upper_iff hp hn).mpr h45⟩

/-! ### Probabilistic Formulation of Corollary `cor: asymptotic minimax design` -/

/-- Product probability law on `(UnitSphere p)^n` sampling each coordinate `u i` independently and
uniformly from cell `R i` (`journal_submission.tex:1081-1083`). -/
def sphereJitteredMeasure (p n : ℕ) (R : Fin n → Set (UnitSphere p)) :
    Measure (Fin n → UnitSphere p) :=
  Measure.pi fun i : Fin n ↦
    ProbabilityTheory.cond (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) (R i)

/-- Definitional unfolding of `sphereJitteredMeasure`. -/
theorem sphereJitteredMeasure_def (p n : ℕ) (R : Fin n → Set (UnitSphere p)) :
    sphereJitteredMeasure p n R =
      Measure.pi fun i : Fin n ↦
        ProbabilityTheory.cond (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) (R i) :=
  (rfl)

/-- `sphereJitteredMeasure p n R` is always a finite measure. -/
instance instIsFiniteMeasureSphereJitteredMeasure (p n : ℕ) (R : Fin n → Set (UnitSphere p)) :
    IsFiniteMeasure (sphereJitteredMeasure p n R) := by
  rw [sphereJitteredMeasure_def]
  infer_instance

/-- For any area-regular partition `R` of `UnitSphere p`, `sphereJitteredMeasure p n R` is a
probability measure. -/
theorem isProbabilityMeasure_sphereJitteredMeasure {p n : ℕ} {R : Fin n → Set (UnitSphere p)}
    (hR : IsAreaRegularSpherePartition p n R) :
    IsProbabilityMeasure (sphereJitteredMeasure p n R) := by
  obtain ⟨hn, _, _, _, hmeas⟩ := (isAreaRegularSpherePartition_iff p n R).mp hR
  have hcoord : ∀ i : Fin n, IsProbabilityMeasure
      (ProbabilityTheory.cond (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) (R i)) := by
    intro i
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    intro h0
    have hreal := hmeas i
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    linarith
  rw [sphereJitteredMeasure_def]
  exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ hcoord

/-- Under `sphereJitteredMeasure p n R` for an area-regular partition `R`, almost every sampled
configuration `u` satisfies `∀ i, u i ∈ R i`. -/
theorem ae_mem_cell_sphereJitteredMeasure {p n : ℕ} {R : Fin n → Set (UnitSphere p)}
    (hR : IsAreaRegularSpherePartition p n R) :
    ∀ᵐ u ∂(sphereJitteredMeasure p n R), ∀ i : Fin n, u i ∈ R i := by
  obtain ⟨hn, hclosed, _, _, hmeas⟩ := (isAreaRegularSpherePartition_iff p n R).mp hR
  let μJ := sphereJitteredMeasure p n R
  have hprob : IsProbabilityMeasure μJ := isProbabilityMeasure_sphereJitteredMeasure hR
  let S : Set (Fin n → UnitSphere p) := Set.univ.pi R
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i ↦ (hclosed i).measurableSet
  have hS_prob : μJ S = 1 := by
    dsimp only [μJ, S]
    rw [sphereJitteredMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine ProbabilityTheory.cond_apply_self ?_ (measure_ne_top _ _)
    intro h0
    have hreal := hmeas i
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    linarith
  have hS_ae : ∀ᵐ u ∂μJ, u ∈ S := by
    rw [ae_iff]
    have hcompl : μJ Sᶜ = 0 := by
      rw [measure_compl hS_meas (measure_ne_top μJ S), hS_prob, hprob.measure_univ, tsub_self]
    simpa [Set.compl_def] using hcompl
  filter_upwards [hS_ae] with u hu i
  exact hu i (Set.mem_univ i)

/-- **Probabilistic Corollary `cor: asymptotic minimax design`** (`2 ≤ p`): under cellwise
uniform jittered sampling `sphereJitteredMeasure p n (R n)` over any sequence of area-regular
partitions with cellwise Euclidean diameters `≤ C * n ^ (-1 / p)`, the sampled energy ratio
`maxEnergy u / minimalEnergy n p` is almost surely sandwiched in `[1, (gammaRatio p + C n^{-1/p}) /
(minimalEnergy n p / n)]` and its expectation converges to `1` as `n → ∞`. -/
theorem ae_and_expectation_tendsto_maxEnergy_div_minimalEnergy_one {p : ℕ} (hp : 2 ≤ p) {C : ℝ}
    {R : (n : ℕ) → Fin n → Set (UnitSphere p)}
    (hR : ∀ n, 1 ≤ n → IsAreaRegularSpherePartition p n (R n))
    (hdiam : ∀ n, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) :
    (∀ n, 1 ≤ n → ∀ᵐ u ∂(sphereJitteredMeasure p n (R n)),
      minimalEnergy n p / (n : ℝ) ≤ maxEnergy u / (n : ℝ) ∧
        maxEnergy u / (n : ℝ) ≤ gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) ∧
      Tendsto (fun n ↦ ∫ u, (maxEnergy u / (n : ℝ)) ∂(sphereJitteredMeasure p n (R n)))
        atTop (𝓝 (gammaRatio p)) ∧
      Tendsto (fun n ↦ ∫ u, (maxEnergy u / minimalEnergy n p) ∂(sphereJitteredMeasure p n (R n)))
        atTop (𝓝 1) := by
  have hp1 : 1 ≤ p := by omega
  have hae : ∀ n, 1 ≤ n → ∀ᵐ u ∂(sphereJitteredMeasure p n (R n)),
      minimalEnergy n p / (n : ℝ) ≤ maxEnergy u / (n : ℝ) ∧
        maxEnergy u / (n : ℝ) ≤ gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
    intro n hn
    filter_upwards [ae_mem_cell_sphereJitteredMeasure (hR n hn)] with u hu
    exact ⟨div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy u) (Nat.cast_nonneg n),
      maxEnergy_div_le_of_isAreaRegularSpherePartition hp1 hn (hR n hn) hu (hdiam n hn)⟩
  have hmin : Tendsto (fun n : ℕ ↦ minimalEnergy n p / (n : ℝ)) atTop (𝓝 (gammaRatio p)) :=
    tendsto_minimalEnergy_div_atTop hp1
  have hrpow : Tendsto (fun n : ℕ ↦ gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)))
      atTop (𝓝 (gammaRatio p)) := by
    have hp_pos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp [neg_div]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hint_bounds : ∀ n, 1 ≤ n →
      minimalEnergy n p / (n : ℝ) ≤
        ∫ u, (maxEnergy u / (n : ℝ)) ∂(sphereJitteredMeasure p n (R n)) ∧
      ∫ u, (maxEnergy u / (n : ℝ)) ∂(sphereJitteredMeasure p n (R n)) ≤
        gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
    intro n hn
    let μJ := sphereJitteredMeasure p n (R n)
    have hprob : IsProbabilityMeasure μJ := isProbabilityMeasure_sphereJitteredMeasure (hR n hn)
    have hint_fn : Integrable (fun u : Fin n → UnitSphere p ↦ maxEnergy u / (n : ℝ)) μJ :=
      (continuous_maxEnergy.div_const (n : ℝ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlo : minimalEnergy n p / (n : ℝ) ≤ ∫ u, (maxEnergy u / (n : ℝ)) ∂μJ := by
      have hc : minimalEnergy n p / (n : ℝ) =
          ∫ _ : Fin n → UnitSphere p, (minimalEnergy n p / (n : ℝ)) ∂μJ := by
        rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul]
      rw [hc]
      refine integral_mono_ae (integrable_const _) hint_fn ?_
      filter_upwards [hae n hn] with u hu using hu.1
    have hhi : ∫ u, (maxEnergy u / (n : ℝ)) ∂μJ ≤
        gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
      have hc : gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) =
          ∫ _ : Fin n → UnitSphere p,
            (gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) ∂μJ := by
        rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul]
      rw [hc]
      refine integral_mono_ae hint_fn (integrable_const _) ?_
      filter_upwards [hae n hn] with u hu using hu.2
    exact ⟨hlo, hhi⟩
  have hexp_div : Tendsto (fun n ↦ ∫ u, (maxEnergy u / (n : ℝ)) ∂(sphereJitteredMeasure p n (R n)))
      atTop (𝓝 (gammaRatio p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hrpow
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hint_bounds n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hint_bounds n hn).2⟩)
  have hexp_ratio : Tendsto
      (fun n ↦ ∫ u, (maxEnergy u / minimalEnergy n p) ∂(sphereJitteredMeasure p n (R n)))
      atTop (𝓝 1) := by
    have hdiv := hexp_div.div hmin (gammaRatio_pos hp1).ne'
    rw [div_self (gammaRatio_pos hp1).ne'] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Pi.div_apply]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hmin_pos : 0 < minimalEnergy n p :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) (gammaRatio_pos hp1))
        (gammaRatio_mul_le_minimalEnergy hp1)
    have hrew : (fun u : Fin n → UnitSphere p ↦ maxEnergy u / minimalEnergy n p) =
        fun u ↦ ((minimalEnergy n p / (n : ℝ))⁻¹) * (maxEnergy u / (n : ℝ)) := by
      funext u
      field_simp [hn_ne, hmin_pos.ne']
    rw [hrew, integral_const_mul]
    field_simp [(div_pos hmin_pos (Nat.cast_pos.mpr hn)).ne']
  exact ⟨hae, hexp_div, hexp_ratio⟩

/-- Existence of area-regular partitions on `UnitSphere p` (`2 ≤ p`) whose jittered uniform
designs satisfy probabilistic asymptotic minimaxity. -/
theorem exists_probabilistic_asymptotic_minimax_design {p : ℕ} (hp : 2 ≤ p) :
    ∃ (C_p : ℝ) (R : (n : ℕ) → Fin n → Set (UnitSphere p)),
      0 < C_p ∧
      (∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition p n (R n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ i : Fin n, euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) ∧
      Tendsto (fun n ↦ ∫ u, (maxEnergy u / minimalEnergy n p) ∂(sphereJitteredMeasure p n (R n)))
        atTop (𝓝 1) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularSpherePartition_euclidDiam_le hp
  let R : (n : ℕ) → Fin n → Set (UnitSphere p) := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hpart n hn) else fun _ ↦ Set.univ
  have hR : ∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition p n (R n) := fun n hn ↦ by
    dsimp only [R]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hpart n hn)).1
  have hdiam : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := fun n hn ↦ by
    dsimp only [R]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hpart n hn)).2
  exact ⟨C_p, R, hC_pos, hR, hdiam,
    (ae_and_expectation_tendsto_maxEnergy_div_minimalEnergy_one hp hR hdiam).2.2⟩

/-! ### Section 4.2: Spherical Quasi-Monte Carlo, Sobolev Counterexamples, and Optimal Rate -/

/-- Squared worst-case quadrature error on `UnitSphere p` over the unit ball of the fractional
spherical Sobolev space $H^s(S^{p-1})$. -/
def sphereWceSq (p n : ℕ) (s : ℝ) (u : Fin n → UnitSphere p) : ℝ :=
  sSup { e : ℝ | ∃ f : C(UnitSphere p, ℝ),
    MvPolynomial.HasSphereSobolev (Fin p) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) ℝ f) ∧
    MvPolynomial.sphereSobolevNorm (Fin p) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) ℝ f) ≤ 1 ∧
    e = ((n : ℝ)⁻¹ * ∑ i : Fin n, f (u i) -
      ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))) ^ 2 }

/-- Definitional unfolding of `sphereWceSq`. -/
theorem sphereWceSq_def (p n : ℕ) (s : ℝ) (u : Fin n → UnitSphere p) :
    sphereWceSq p n s u =
      sSup { e : ℝ | ∃ f : C(UnitSphere p, ℝ),
        MvPolynomial.HasSphereSobolev (Fin p) s
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) ℝ f) ∧
        MvPolynomial.sphereSobolevNorm (Fin p) s
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) ℝ f) ≤ 1 ∧
        e = ((n : ℝ)⁻¹ * ∑ i : Fin n, f (u i) -
          ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))) ^ 2 } :=
  (rfl)

/-- Nonnegativity of `sphereWceSq`. -/
theorem sphereWceSq_nonneg (p n : ℕ) (s : ℝ) (u : Fin n → UnitSphere p) :
    0 ≤ sphereWceSq p n s u := by
  rw [sphereWceSq_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact sq_nonneg _

/-- Root-mean-square worst-case Sobolev quadrature error on `UnitSphere p` under
`sphereJitteredMeasure p n R` (`\eqref{eqn:qmc convergence}`). -/
def sphereQmcRmse (p n : ℕ) (s : ℝ) (R : Fin n → Set (UnitSphere p)) : ℝ :=
  Real.sqrt (∫ u, sphereWceSq p n s u ∂(sphereJitteredMeasure p n R))

/-- Definitional unfolding of `sphereQmcRmse`. -/
theorem sphereQmcRmse_def (p n : ℕ) (s : ℝ) (R : Fin n → Set (UnitSphere p)) :
    sphereQmcRmse p n s R =
      Real.sqrt (∫ u, sphereWceSq p n s u ∂(sphereJitteredMeasure p n R)) :=
  (rfl)

private lemma sphereJitteredMeasure_succ_eq_quadrature (d n : ℕ)
    (R : Fin n → Set (UnitSphere (d + 1))) :
    sphereJitteredMeasure (d + 1) n R = Quadrature.jitteredSampleMeasure d n R := by
  rw [sphereJitteredMeasure_def, Quadrature.jitteredSampleMeasure_def,
    Quadrature.sphereProbMeasure_def]

/-- Bridge at `p = d + 1`: `sphereWceSq (d + 1) n s` coincides with
`Quadrature.sphereSobolevWceSq d n s`. -/
@[simp, grind =]
theorem sphereWceSq_succ_eq_quadrature (d n : ℕ) (s : ℝ) (u : Fin n → UnitSphere (d + 1)) :
    sphereWceSq (d + 1) n s u = Quadrature.sphereSobolevWceSq d n s u := by
  rw [sphereWceSq_def, Quadrature.sphereSobolevWceSq_def, Quadrature.sphereProbMeasure_def]

/-- Bridge at `p = d + 1`: `sphereQmcRmse (d + 1) n s` coincides with
`Quadrature.qmcJitteredRmse d n s`. -/
@[simp, grind =]
theorem sphereQmcRmse_succ_eq_quadrature (d n : ℕ) (s : ℝ)
    (R : Fin n → Set (UnitSphere (d + 1))) :
    sphereQmcRmse (d + 1) n s R = Quadrature.qmcJitteredRmse d n s R := by
  rw [sphereQmcRmse_def, Quadrature.qmcJitteredRmse_def, sphereJitteredMeasure_succ_eq_quadrature]
  simp_rw [sphereWceSq_succ_eq_quadrature]

/-- **Source Erratum Witness #6a (Unnormalized Supremum Unbounded)** under standard Lean axioms:
for every `2 ≤ p`, `1 ≤ n`, `s : ℝ`, and configuration `u : Fin n → UnitSphere p`, omitting the
unit-ball constraint `sphereSobolevNorm ≤ 1` in `\eqref{eqn:qmc convergence}` makes the set of
squared quadrature errors over $H^s(S^{p-1})$ unbounded above. -/
theorem not_bddAbove_unnormalized_sphereSobolev_error {p n : ℕ} (hp : 2 ≤ p) (_hn : 1 ≤ n)
    (s : ℝ) (u : Fin n → UnitSphere p) :
    ¬ BddAbove { e : ℝ | ∃ f : C(UnitSphere p, ℝ),
      MvPolynomial.HasSphereSobolev (Fin p) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) ℝ f) ∧
      e = ((n : ℝ)⁻¹ * ∑ i : Fin n, f (u i) -
        ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))) ^ 2 } := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  let P : MvPolynomial (Fin (d + 1)) ℝ :=
    ∏ i : Fin n, ∑ k : Fin (d + 1),
      (MvPolynomial.X k - MvPolynomial.C ((u i).1 k)) ^ 2
  let g₀ : C(UnitSphere (d + 1), ℝ) := MvPolynomial.sphereEval P
  have hg₀_apply (x : UnitSphere (d + 1)) :
      g₀ x = ∏ i : Fin n, ‖x.1 - (u i).1‖ ^ 2 := by
    dsimp only [g₀]
    rw [MvPolynomial.sphereEval_apply]
    simp only [P, map_prod, map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hg₀_nn (x : UnitSphere (d + 1)) : 0 ≤ g₀ x := by
    rw [hg₀_apply]; exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hg₀_nodes (i : Fin n) : g₀ (u i) = 0 := by
    rw [hg₀_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hI_pos : 0 < ∫ y, g₀ y ∂(Quadrature.sphereProbMeasure d) := by
    have hint : Integrable g₀ (Quadrature.sphereProbMeasure d) :=
      g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn_int : 0 ≤ ∫ y, g₀ y ∂(Quadrature.sphereProbMeasure d) := integral_nonneg hg₀_nn
    rcases eq_or_lt_of_le hnn_int with hzero | hpos
    · exfalso
      have hae_zero : g₀ =ᵐ[Quadrature.sphereProbMeasure d] 0 :=
        (integral_eq_zero_iff_of_nonneg hg₀_nn hint).mp hzero.symm
      have hall_zero : ∀ x : UnitSphere (d + 1), g₀ x = 0 :=
        Quadrature.eq_zero_of_continuous_ae_eq_zero g₀.continuous hae_zero
      have hcover : (Set.univ : Set (UnitSphere (d + 1))) ⊆ ⋃ i : Fin n, {u i} := by
        intro x _
        have hx0 := hall_zero x
        rw [hg₀_apply, Finset.prod_eq_zero_iff] at hx0
        obtain ⟨i, -, hi0⟩ := hx0
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_singleton_iff.mpr <|
          Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)))⟩
      have hunion0 : Quadrature.sphereProbMeasure d (⋃ i : Fin n, {u i}) = 0 :=
        measure_iUnion_null fun i ↦ Quadrature.sphereProbMeasure_singleton_eq_zero hd (u i)
      have h1le0 : (1 : ℝ≥0∞) ≤ 0 := by
        calc (1 : ℝ≥0∞) = Quadrature.sphereProbMeasure d Set.univ :=
              (IsProbabilityMeasure.measure_univ (μ := Quadrature.sphereProbMeasure d)).symm
          _ ≤ Quadrature.sphereProbMeasure d (⋃ i : Fin n, {u i}) := measure_mono hcover
          _ = 0 := hunion0
      exact not_lt_of_ge h1le0 zero_lt_one
    · exact hpos
  rintro ⟨M, hM⟩
  set I₀ := ∫ y, g₀ y ∂(Quadrature.sphereProbMeasure d)
  let c : ℝ := (Real.sqrt (max M 0) + 1) / I₀
  let f : C(UnitSphere (d + 1), ℝ) := c • g₀
  have hf_sob : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f) := by
    rw [show ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f =
      c • ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g₀ from
      map_smul _ c g₀]
    exact (MvPolynomial.mem_sphereSobolevLpSubmodule_iff.mp
      (MvPolynomial.toLp_sphereEval_mem_sphereSobolevLpSubmodule s P)).smul c
  have herr_val : ((n : ℝ)⁻¹ * ∑ i : Fin n, f (u i) -
      ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) ^ 2 =
      (Real.sqrt (max M 0) + 1) ^ 2 := by
    have hsum0 : ∑ i : Fin n, f (u i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [f, hg₀_nodes i]
    have hint_f : ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = c * I₀ := by
      have hfun : (fun y : UnitSphere (d + 1) ↦ f y) = fun y ↦ c * g₀ y := funext fun _ ↦ rfl
      rw [hfun, ← Quadrature.sphereProbMeasure_def, integral_const_mul]
    rw [hsum0, mul_zero, hint_f, zero_sub, neg_sq]
    dsimp [c]
    rw [div_mul_cancel₀ _ hI_pos.ne']
  have hle_M : (Real.sqrt (max M 0) + 1) ^ 2 ≤ M := herr_val ▸ hM ⟨f, hf_sob, rfl⟩
  have hgt_M : M < (Real.sqrt (max M 0) + 1) ^ 2 := by
    have hsq : max M 0 = Real.sqrt (max M 0) ^ 2 := (Real.sq_sqrt (le_max_right M 0)).symm
    exact (le_max_left M 0).trans_lt (by nlinarith [Real.sqrt_nonneg (max M 0)])
  linarith

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have hsin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma norm_zonalHarmonic_sub_sq (j : ℕ) (ξ η : Quadrature.UnitSphere 1) :
    ‖MvPolynomial.sphericalHarmonicEquivLp j
      (MvPolynomial.zonalHarmonic j ξ - MvPolynomial.zonalHarmonic j η)‖ ^ 2 =
      ((MvPolynomial.zonalHarmonic j ξ : C(Quadrature.UnitSphere 1, ℝ)) ξ -
        (MvPolynomial.zonalHarmonic j η : C(Quadrature.UnitSphere 1, ℝ)) ξ) -
      ((MvPolynomial.zonalHarmonic j ξ : C(Quadrature.UnitSphere 1, ℝ)) η -
        (MvPolynomial.zonalHarmonic j η : C(Quadrature.UnitSphere 1, ℝ)) η) := by
  have hsub : MvPolynomial.sphericalHarmonicEquivLp j
      (MvPolynomial.zonalHarmonic j ξ - MvPolynomial.zonalHarmonic j η) =
      MvPolynomial.sphericalHarmonicEquivLp j (MvPolynomial.zonalHarmonic j ξ) -
        MvPolynomial.sphericalHarmonicEquivLp j (MvPolynomial.zonalHarmonic j η) :=
    map_sub _ _ _
  have hexp (u v : MvPolynomial.sphericalHarmonicLpSubmodule (Fin 2) j) :
      ‖u - v‖ ^ 2 = (⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ) - (⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  exact (congrArg (fun w ↦ ‖w‖ ^ 2) hsub).trans <|
    (hexp _ _).trans <| congrArg₂ Sub.sub
      (congrArg₂ Sub.sub
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic j ξ _)
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic j ξ _))
      (congrArg₂ Sub.sub
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic j η _)
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic j η _))

private lemma norm_zonalHarmonic_sub_circle_le (j : ℕ) (θ₁ θ₂ : ℝ) :
    ‖MvPolynomial.sphericalHarmonicEquivLp j
      (MvPolynomial.zonalHarmonic j
          (TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))) -
        MvPolynomial.zonalHarmonic j
          (TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi))))‖ ≤
      Real.sqrt 2 * (j : ℝ) * |θ₁ - θ₂| := by
  let instFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsq_le :
      ‖MvPolynomial.sphericalHarmonicEquivLp j
        (MvPolynomial.zonalHarmonic j
            (TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))) -
          MvPolynomial.zonalHarmonic j
            (TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi))))‖ ^ 2 ≤
        (Real.sqrt 2 * (j : ℝ) * |θ₁ - θ₂|) ^ 2 := by
    rw [norm_zonalHarmonic_sub_sq]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [MvPolynomial.zonalHarmonic_zero]
    · have hinner_eval (a b : ℝ) :
          (MvPolynomial.zonalHarmonic j
              (TauCeti.circleSphereHomeomorph (a : AddCircle (2 * Real.pi))) :
              C(Quadrature.UnitSphere 1, ℝ))
            (TauCeti.circleSphereHomeomorph (b : AddCircle (2 * Real.pi))) =
            2 * Real.cos ((j : ℝ) * (b - a)) := by
        rw [MvPolynomial.zonalHarmonic_fin_two_apply]
        simp only [hj, ↓reduceIte]
        rw [TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub, Function.Periodic.lift_coe]
        exact congrArg (2 * ·) (by simp [Polynomial.Chebyshev.T_real_cos])
      rw [hinner_eval θ₁ θ₁, hinner_eval θ₂ θ₁, hinner_eval θ₁ θ₂, hinner_eval θ₂ θ₂]
      simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
      have hsymm : Real.cos ((j : ℝ) * (θ₂ - θ₁)) = Real.cos ((j : ℝ) * (θ₁ - θ₂)) := by
        rw [show (j : ℝ) * (θ₂ - θ₁) = -((j : ℝ) * (θ₁ - θ₂)) by ring, Real.cos_neg]
      rw [hsymm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      nlinarith [one_sub_cos_le_half_sq ((j : ℝ) * (θ₁ - θ₂))]
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq (by positivity))

private def circleHarmonicSubPiece (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin 2) m :=
  (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin 2) m).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin 2) m
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g),
      MvPolynomial.sphereHarmonicProj_apply_mem m _⟩

private def circleHarmonicPiece (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) :
    C(Quadrature.UnitSphere 1, ℝ) :=
  (circleHarmonicSubPiece g m : C(Quadrature.UnitSphere 1, ℝ))

private def circleProjNorm (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) : ℝ :=
  ‖MvPolynomial.sphereHarmonicProj (Fin 2) m
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g)‖

private lemma circleProjNorm_nonneg (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) :
    0 ≤ circleProjNorm g m :=
  norm_nonneg _

private lemma norm_equivLp_circleHarmonicSubPiece (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) :
    ‖MvPolynomial.sphericalHarmonicEquivLp m (circleHarmonicSubPiece g m)‖ =
      circleProjNorm g m := by
  unfold circleHarmonicSubPiece circleProjNorm
  rw [LinearEquiv.apply_symm_apply]
  rfl

private lemma toLp_circleHarmonicPiece (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
        (circleHarmonicPiece g m) =
      MvPolynomial.sphereHarmonicProj (Fin 2) m
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) := by
  unfold circleHarmonicPiece circleHarmonicSubPiece
  rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply, LinearEquiv.apply_symm_apply]

private lemma norm_circleHarmonicPiece_succ_le (g : C(Quadrature.UnitSphere 1, ℝ)) (k : ℕ) :
    ‖circleHarmonicPiece g (k + 1)‖ ≤ Real.sqrt 2 * circleProjNorm g (k + 1) := by
  have h0 := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp (k + 1)
    (circleHarmonicSubPiece g (k + 1))
  rw [show (circleHarmonicSubPiece g (k + 1) : C(Quadrature.UnitSphere 1, ℝ)) =
    circleHarmonicPiece g (k + 1) from rfl, toLp_circleHarmonicPiece,
    MvPolynomial.finrank_harmonicSubmodule_fin_two] at h0
  simpa [circleProjNorm] using h0

private lemma abs_circleHarmonicPiece_sub_le (g : C(Quadrature.UnitSphere 1, ℝ)) (m : ℕ)
    (θ₁ θ₂ : ℝ) :
    |circleHarmonicPiece g m (TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))) -
      circleHarmonicPiece g m (TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi)))| ≤
      Real.sqrt 2 * (m : ℝ) * |θ₁ - θ₂| * circleProjNorm g m := by
  set ξ : Quadrature.UnitSphere 1 :=
    TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))
  set η : Quadrature.UnitSphere 1 :=
    TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi))
  have hsub : MvPolynomial.sphericalHarmonicEquivLp m
      (MvPolynomial.zonalHarmonic m ξ - MvPolynomial.zonalHarmonic m η) =
      MvPolynomial.sphericalHarmonicEquivLp m (MvPolynomial.zonalHarmonic m ξ) -
        MvPolynomial.sphericalHarmonicEquivLp m (MvPolynomial.zonalHarmonic m η) :=
    map_sub _ _ _
  have hrep : circleHarmonicPiece g m ξ - circleHarmonicPiece g m η =
      ⟪MvPolynomial.sphericalHarmonicEquivLp m
        (MvPolynomial.zonalHarmonic m ξ - MvPolynomial.zonalHarmonic m η),
        MvPolynomial.sphericalHarmonicEquivLp m (circleHarmonicSubPiece g m)⟫_ℝ := by
    symm
    exact (congrArg (fun u ↦ ⟪u, _⟫_ℝ) hsub).trans <|
      (inner_sub_left _ _ _).trans <| congrArg₂ Sub.sub
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic m ξ _)
        (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic m η _)
  rw [hrep]
  calc |⟪MvPolynomial.sphericalHarmonicEquivLp m
          (MvPolynomial.zonalHarmonic m ξ - MvPolynomial.zonalHarmonic m η),
          MvPolynomial.sphericalHarmonicEquivLp m (circleHarmonicSubPiece g m)⟫_ℝ|
      ≤ ‖MvPolynomial.sphericalHarmonicEquivLp m
          (MvPolynomial.zonalHarmonic m ξ - MvPolynomial.zonalHarmonic m η)‖ *
          ‖MvPolynomial.sphericalHarmonicEquivLp m (circleHarmonicSubPiece g m)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (Real.sqrt 2 * (m : ℝ) * |θ₁ - θ₂|) * circleProjNorm g m := by
        rw [norm_equivLp_circleHarmonicSubPiece]
        exact mul_le_mul_of_nonneg_right (norm_zonalHarmonic_sub_circle_le m θ₁ θ₂)
          (circleProjNorm_nonneg g m)

private lemma summable_and_tsum_circleProjNorm {g : C(Quadrature.UnitSphere 1, ℝ)}
    (hg_sob : MvPolynomial.HasSphereSobolev (Fin 2) (7 / 4 : ℝ)
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g))
    (hg_norm : MvPolynomial.sphereSobolevNorm (Fin 2) (7 / 4 : ℝ)
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) ≤ 1) :
    (Summable fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) * circleProjNorm g (k + 1) ^ 2) ∧
    (∑' k : ℕ,
      (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) * circleProjNorm g (k + 1) ^ 2 ≤ 1) := by
  have hw := MvPolynomial.hasSphereSobolev_iff_add_one.mp hg_sob
  have htail : Summable fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) * circleProjNorm g (k + 1) ^ 2 :=
    (summable_nat_add_iff 1).mpr hw
  refine ⟨htail, ?_⟩
  have hsplit := hw.sum_add_tsum_nat_add 1
  have hnn0 : 0 ≤ ∑ m ∈ Finset.range 1,
      ((m : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) *
        ‖MvPolynomial.sphereHarmonicProj (Fin 2) m
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g)‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_le_one) (sq_nonneg _)
  have hnorm_sq : MvPolynomial.sphereSobolevNormSq (Fin 2) (7 / 4 : ℝ)
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) ≤ 1 := by
    have hsq := pow_le_pow_left₀ (MvPolynomial.sphereSobolevNorm_nonneg (7 / 4 : ℝ) _) hg_norm 2
    rwa [MvPolynomial.sphereSobolevNorm_def,
      Real.sq_sqrt (MvPolynomial.sphereSobolevNormSq_nonneg (7 / 4 : ℝ) _), one_pow] at hsq
  rw [MvPolynomial.sphereSobolevNormSq_def] at hnorm_sq
  change ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) *
      ‖MvPolynomial.sphereHarmonicProj (Fin 2) (k + 1)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g)‖ ^ 2 ≤ 1
  exact (le_add_of_nonneg_left hnn0).trans (hsplit.trans_le hnorm_sq)

private lemma circle_sobolev_seven_quarters_lipschitz :
    ∃ L > 0, ∀ g : C(Quadrature.UnitSphere 1, ℝ),
      MvPolynomial.HasSphereSobolev (Fin 2) (7 / 4 : ℝ)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) →
      MvPolynomial.sphereSobolevNorm (Fin 2) (7 / 4 : ℝ)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) ≤ 1 →
      ∀ θ₁ θ₂ : ℝ,
        |g (TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))) -
          g (TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi)))| ≤
          L * |θ₁ - θ₂| := by
  have hp_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
  set S₃ : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hS₃_pos : 0 < S₃ := by
    have h0 : (1 : ℝ) ≤ S₃ := by
      have ht0 : (1 : ℝ) = (((0 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by simp
      rw [ht0]
      exact hp_sum.le_tsum 0 fun _ _ ↦ by positivity
    linarith
  refine ⟨Real.sqrt (2 * S₃), Real.sqrt_pos.mpr (by positivity), fun g hg_sob hg_norm θ₁ θ₂ ↦ ?_⟩
  obtain ⟨hw_tail, hw_tsum⟩ := summable_and_tsum_circleProjNorm hg_sob hg_norm
  set a : ℕ → ℝ := fun k ↦ Real.sqrt ((((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
  set b : ℕ → ℝ := fun k ↦ Real.sqrt ((((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) *
    circleProjNorm g (k + 1) ^ 2)
  have ha2_eq (k : ℕ) : a k ^ 2 = (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    Real.sq_sqrt (by positivity)
  have hb2_eq (k : ℕ) : b k ^ 2 =
      (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) * circleProjNorm g (k + 1) ^ 2 :=
    Real.sq_sqrt (mul_nonneg
      (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
      (sq_nonneg _))
  have ha_sum : Summable fun k : ℕ ↦ a k ^ 2 := hp_sum.congr fun k ↦ (ha2_eq k).symm
  have hb_sum : Summable fun k : ℕ ↦ b k ^ 2 := hw_tail.congr fun k ↦ (hb2_eq k).symm
  have hterm_le (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) * circleProjNorm g (k + 1) ≤ a k * b k := by
    have hx_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow : (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
        ((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) = ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos, ← Real.rpow_two]
      norm_num
    have hsq : (((k + 1 : ℕ) : ℝ) * circleProjNorm g (k + 1)) ^ 2 ≤ (a k * b k) ^ 2 := by
      rw [mul_pow, mul_pow, ha2_eq, hb2_eq, ← hpow, mul_assoc]
      gcongr
      linarith
    have hab_nn : 0 ≤ a k * b k := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hab_nn)
  have hY_sum_C : Summable (circleHarmonicPiece g) := by
    rw [← summable_nat_add_iff 1]
    have hdom_ab : Summable fun k : ℕ ↦ (a k ^ 2 + b k ^ 2) / 2 :=
      ((ha_sum.add hb_sum).mul_left (1 / 2 : ℝ)).congr fun k ↦ by ring
    have hab : Summable fun k : ℕ ↦ a k * b k :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (fun k ↦ by nlinarith [sq_nonneg (a k - b k)]) hdom_ab
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hab.mul_left (Real.sqrt 2)))
    refine (norm_circleHarmonicPiece_succ_le g k).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2))
    have h1 : circleProjNorm g (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * circleProjNorm g (k + 1) :=
      le_mul_of_one_le_left (circleProjNorm_nonneg g (k + 1)) (by exact_mod_cast Nat.succ_pos k)
    exact h1.trans (hterm_le k)
  have hY_hasSum : HasSum (circleHarmonicPiece g) g :=
    ContinuousMap.hasSum_of_hasSum_Lp hY_sum_C
      ((MvPolynomial.hasSum_sphereHarmonicProj _).congr_fun fun m ↦ toLp_circleHarmonicPiece g m)
  set ξ : Quadrature.UnitSphere 1 :=
    TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))
  set η : Quadrature.UnitSphere 1 :=
    TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi))
  have hdiff_hasSum :
      HasSum (fun m : ℕ ↦ circleHarmonicPiece g m ξ - circleHarmonicPiece g m η) (g ξ - g η) :=
    ((ContinuousMap.evalCLM ℝ ξ).hasSum hY_hasSum).sub
      ((ContinuousMap.evalCLM ℝ η).hasSum hY_hasSum)
  have hpartial (K : ℕ) :
      |∑ m ∈ Finset.range K, (circleHarmonicPiece g m ξ - circleHarmonicPiece g m η)| ≤
        Real.sqrt (2 * S₃) * |θ₁ - θ₂| := by
    rcases K with _ | K
    · rw [Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
    · rw [Finset.sum_range_succ']
      have h0 : circleHarmonicPiece g 0 ξ - circleHarmonicPiece g 0 η = 0 := by
        have hz := abs_circleHarmonicPiece_sub_le g 0 θ₁ θ₂
        simp only [Nat.cast_zero, mul_zero, zero_mul, abs_nonpos_iff] at hz
        exact hz
      rw [h0, add_zero]
      have ha_part : ∑ k ∈ Finset.range K, a k ^ 2 ≤ S₃ := by
        have heq : ∑' k : ℕ, a k ^ 2 = S₃ := tsum_congr ha2_eq
        rw [← heq]
        exact ha_sum.sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _
      have hb_part : ∑ k ∈ Finset.range K, b k ^ 2 ≤ 1 := by
        have heq : ∑' k : ℕ, b k ^ 2 =
            ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (2 * (7 / 4 : ℝ)) + 1) *
              circleProjNorm g (k + 1) ^ 2 := tsum_congr hb2_eq
        exact (hb_sum.sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _).trans
          (heq.trans_le hw_tsum)
      have hcs : ∑ k ∈ Finset.range K, a k * b k ≤ Real.sqrt S₃ := by
        refine Real.le_sqrt_of_sq_le ?_
        calc (∑ k ∈ Finset.range K, a k * b k) ^ 2
            ≤ (∑ k ∈ Finset.range K, a k ^ 2) * (∑ k ∈ Finset.range K, b k ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) a b
          _ ≤ S₃ * 1 :=
              mul_le_mul ha_part hb_part (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS₃_pos.le
          _ = S₃ := mul_one S₃
      calc |∑ k ∈ Finset.range K,
              (circleHarmonicPiece g (k + 1) ξ - circleHarmonicPiece g (k + 1) η)|
          ≤ ∑ k ∈ Finset.range K,
              |circleHarmonicPiece g (k + 1) ξ - circleHarmonicPiece g (k + 1) η| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, (Real.sqrt 2 * |θ₁ - θ₂|) * (a k * b k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc |circleHarmonicPiece g (k + 1) ξ - circleHarmonicPiece g (k + 1) η|
                ≤ Real.sqrt 2 * ((k + 1 : ℕ) : ℝ) * |θ₁ - θ₂| * circleProjNorm g (k + 1) :=
                  abs_circleHarmonicPiece_sub_le g (k + 1) θ₁ θ₂
              _ = (Real.sqrt 2 * |θ₁ - θ₂|) * (((k + 1 : ℕ) : ℝ) * circleProjNorm g (k + 1)) := by
                  ring
              _ ≤ (Real.sqrt 2 * |θ₁ - θ₂|) * (a k * b k) :=
                  mul_le_mul_of_nonneg_left (hterm_le k) (by positivity)
        _ = (Real.sqrt 2 * |θ₁ - θ₂|) * ∑ k ∈ Finset.range K, a k * b k :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.sqrt 2 * |θ₁ - θ₂|) * Real.sqrt S₃ :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = Real.sqrt (2 * S₃) * |θ₁ - θ₂| := by
            rw [Real.sqrt_mul (by norm_num)]
            ring
  exact le_of_tendsto'
    (continuous_abs.continuousAt.tendsto.comp hdiff_hasSum.tendsto_sum_nat) hpartial

/-- **Source Erratum Witness #6b (Fast Circle QMC Rate at $s = 7 / 4$)** under standard Lean
axioms: on `UnitSphere 2` ($S^1$, $p = 2$) at Sobolev smoothness $s = 7 / 4$, equal-arc partitions
are area-regular with cellwise Euclidean diameter $\le 2\pi n^{-1/2}$ and achieve jittered QMC
root-mean-square error $O(n^{-1})$. -/
theorem exists_circle_qmcRmse_seven_quarters_le :
    ∃ (C : ℝ) (R : (n : ℕ) → Fin n → Set (UnitSphere 2)),
      0 < C ∧
      (∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition 2 n (R n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
        euclidDiam (R n i) ≤ (2 * Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → sphereQmcRmse 2 n (7 / 4 : ℝ) (R n) ≤ C * (n : ℝ)⁻¹) := by
  obtain ⟨L, hL_pos, hLip⟩ := circle_sobolev_seven_quarters_lipschitz
  let R : (n : ℕ) → Fin n → Set (UnitSphere 2) := fun n ↦ Quadrature.equalArcPartition n
  have hR : ∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition 2 n (R n) := fun n hn ↦ by
    simpa [R, isAreaRegularSpherePartition_iff, Quadrature.isAreaRegularPartition_iff,
      Quadrature.sphereProbMeasure_def] using
      Quadrature.isAreaRegularPartition_equalArcPartition hn
  have hdiam : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ (2 * Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) := by
    intro n hn i
    refine euclidDiam_le_of_forall_le (by positivity) fun x hx y hy ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : (n : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc ‖x.1 - y.1‖
        ≤ sphericalDist x y := norm_sub_le_sphericalDist x y
      _ ≤ Quadrature.partitionNorm (Quadrature.equalArcPartition n) :=
          Quadrature.sphericalDist_le_partitionNorm _ hx hy
      _ ≤ (2 * Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) :=
          Quadrature.partitionNorm_equalArcPartition_le hn
      _ ≤ (2 * Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  refine ⟨2 * Real.pi * L, R, by positivity, hR, hdiam, fun N hN ↦ ?_⟩
  rw [sphereQmcRmse_succ_eq_quadrature]
  have hR_Q := Quadrature.isAreaRegularPartition_equalArcPartition hN
  let μ := Quadrature.sphereProbMeasure 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcell_osc : ∀ (i : Fin N) {x y : Quadrature.UnitSphere 1}, x ∈ R N i → y ∈ R N i →
      ∀ g : C(Quadrature.UnitSphere 1, ℝ),
        MvPolynomial.HasSphereSobolev (Fin 2) (7 / 4 : ℝ)
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) →
        MvPolynomial.sphereSobolevNorm (Fin 2) (7 / 4 : ℝ)
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ g) ≤ 1 →
        |g x - g y| ≤ (2 * Real.pi * L) * (N : ℝ)⁻¹ := by
    intro i x y hx hy g hg_sob hg_norm
    dsimp only [R] at hx hy
    rw [Quadrature.equalArcPartition_def] at hx hy
    rcases hx with ⟨_, ⟨θ₁, hθ₁, rfl⟩, rfl⟩
    rcases hy with ⟨_, ⟨θ₂, hθ₂, rfl⟩, rfl⟩
    have hθ_diff : |θ₁ - θ₂| ≤ 2 * Real.pi / (N : ℝ) := by
      have hlen : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (i : ℝ) / (N : ℝ) =
          2 * Real.pi / (N : ℝ) := by ring
      rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hlen]
    calc |g (TauCeti.circleSphereHomeomorph (θ₁ : AddCircle (2 * Real.pi))) -
            g (TauCeti.circleSphereHomeomorph (θ₂ : AddCircle (2 * Real.pi)))|
        ≤ L * |θ₁ - θ₂| := hLip g hg_sob hg_norm θ₁ θ₂
      _ ≤ L * (2 * Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_left hθ_diff hL_pos.le
      _ = (2 * Real.pi * L) * (N : ℝ)⁻¹ := by ring
  have hwce_le : ∀ u : Fin N → Quadrature.UnitSphere 1, (∀ i : Fin N, u i ∈ R N i) →
      Quadrature.sphereSobolevWceSq 1 N (7 / 4 : ℝ) u ≤
        ((2 * Real.pi * L) * (N : ℝ)⁻¹) ^ 2 := by
    intro u hu
    rw [Quadrature.sphereSobolevWceSq_def]
    refine csSup_le ⟨0, 0, MvPolynomial.HasSphereSobolev.zero _, by simp, by simp⟩ ?_
    rintro _ ⟨g, hg_sob, hg_norm, rfl⟩
    have hg_int : Integrable g μ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have havg : (N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) =
        ∑ i : Fin N, ∫ _y in R N i, g (u i) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, hR_Q.measureReal_eq i]
    have hint_tot : ∫ y, g y ∂μ = ∑ i : Fin N, ∫ y in R N i, g y ∂μ :=
      (hR_Q.sum_setIntegral_eq g.continuous).symm
    have hdiff_le : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂μ| ≤
        (2 * Real.pi * L) * (N : ℝ)⁻¹ := by
      rw [havg, hint_tot, ← Finset.sum_sub_distrib]
      have hcell_err (i : Fin N) :
          |(∫ _y in R N i, g (u i) ∂μ) - ∫ y in R N i, g y ∂μ| ≤
            (N : ℝ)⁻¹ * ((2 * Real.pi * L) * (N : ℝ)⁻¹) := by
        rw [← integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hg_int.integrableOn]
        calc |∫ y in R N i, (g (u i) - g y) ∂μ|
            ≤ ∫ y in R N i, |g (u i) - g y| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _y in R N i, ((2 * Real.pi * L) * (N : ℝ)⁻¹) ∂μ := by
              refine setIntegral_mono_on
                ((continuous_const.sub g.continuous).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn
                (integrableOn_const (hs := measure_ne_top _ _))
                (hR_Q.isClosed_cell i).measurableSet fun y hy ↦ ?_
              exact hcell_osc i (hu i) hy g hg_sob hg_norm
          _ = (N : ℝ)⁻¹ * ((2 * Real.pi * L) * (N : ℝ)⁻¹) := by
              rw [setIntegral_const, smul_eq_mul, hR_Q.measureReal_eq i]
      calc |∑ i : Fin N, ((∫ _y in R N i, g (u i) ∂μ) - ∫ y in R N i, g y ∂μ)|
          ≤ ∑ i : Fin N, |(∫ _y in R N i, g (u i) ∂μ) - ∫ y in R N i, g y ∂μ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (N : ℝ)⁻¹ * ((2 * Real.pi * L) * (N : ℝ)⁻¹) :=
            Finset.sum_le_sum fun i _ ↦ hcell_err i
        _ = (2 * Real.pi * L) * (N : ℝ)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    rw [← sq_abs ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have hae : ∀ᵐ u ∂(Quadrature.jitteredSampleMeasure 1 N (R N)),
      Quadrature.sphereSobolevWceSq 1 N (7 / 4 : ℝ) u ≤
        ((2 * Real.pi * L) * (N : ℝ)⁻¹) ^ 2 := by
    have hmem : ∀ᵐ u ∂(Quadrature.jitteredSampleMeasure 1 N (R N)),
        ∀ i : Fin N, u i ∈ R N i := by
      rw [← sphereJitteredMeasure_succ_eq_quadrature]
      exact ae_mem_cell_sphereJitteredMeasure (hR N hN)
    filter_upwards [hmem] with u hu using hwce_le u hu
  let μJ := Quadrature.jitteredSampleMeasure 1 N (R N)
  have hprob : IsProbabilityMeasure μJ :=
    Quadrature.isProbabilityMeasure_jitteredSampleMeasure hR_Q
  have hint_le : ∫ u, Quadrature.sphereSobolevWceSq 1 N (7 / 4 : ℝ) u ∂μJ ≤
      ((2 * Real.pi * L) * (N : ℝ)⁻¹) ^ 2 := by
    have hconst : ((2 * Real.pi * L) * (N : ℝ)⁻¹) ^ 2 =
        ∫ _ : Fin N → Quadrature.UnitSphere 1, (((2 * Real.pi * L) * (N : ℝ)⁻¹) ^ 2) ∂μJ := by
      rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul]
    rw [hconst]
    exact integral_mono_ae
      (Quadrature.integrable_sphereSobolevWceSq le_rfl (by norm_num) hN (R N))
      (integrable_const _) hae
  rw [Quadrature.qmcJitteredRmse_def]
  exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Source Erratum Witness #6b (Refutation of Ambient-Dimension Exponent `n^{-s/p}`)** under
standard Lean axioms: at $p = 2$ and $s = 7 / 4 \in (p / 2, p / 2 + 1)$, equal-arc partitions on
`UnitSphere 2` satisfy the area-regularity and $O(n^{-1/p})$ diameter hypotheses of Corollary
`cor: asymptotic minimax design`, yet refute the literal lower bound $\beta' n^{-s/p}$ in
`\eqref{eqn:qmc convergence}`. -/
theorem not_qmc_literal_dim_exponent_lower_bound :
    ∃ R : (n : ℕ) → Fin n → Set (UnitSphere 2),
      (∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition 2 n (R n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
        euclidDiam (R n i) ≤ (2 * Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / (2 : ℝ))) ∧
      ((7 / 4 : ℝ) ∈ Set.Ioo ((2 : ℝ) / 2) ((2 : ℝ) / 2 + 1)) ∧
      ¬ ∃ β' > 0, ∀ {n : ℕ}, 1 ≤ n →
        β' * (n : ℝ) ^ (-(7 / 4 : ℝ) / (2 : ℝ)) ≤ sphereQmcRmse 2 n (7 / 4 : ℝ) (R n) := by
  obtain ⟨C, R, hC_pos, hR, hdiam, hC⟩ := exists_circle_qmcRmse_seven_quarters_le
  refine ⟨R, hR, hdiam, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨β', hβ'_pos, hβ'⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((C / β') ^ (8 : ℕ))
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hboth : β' * (N : ℝ) ^ (-(7 / 4 : ℝ) / (2 : ℝ)) ≤ C * (N : ℝ)⁻¹ :=
    (hβ' hN1).trans (hC N hN1)
  have hmul := mul_le_mul_of_nonneg_right hboth hN_pos.le
  have hpowL : (N : ℝ) ^ (-(7 / 4 : ℝ) / (2 : ℝ)) * (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 8) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]
    norm_num
  rw [mul_assoc, hpowL, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
  have hgt_N : (C / β') ^ (8 : ℕ) < (N : ℝ) :=
    hN0.trans_le (by exact_mod_cast le_max_right 1 N0)
  have hrpow_gt : C / β' < (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have hpow8 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = (N : ℝ) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hN_pos.le]; norm_num
    by_contra hle; push Not at hle
    have hp := pow_le_pow_left₀ (by positivity) hle 8
    rw [hpow8] at hp; linarith
  have hcontra : C < β' * (N : ℝ) ^ ((1 : ℝ) / 8) := by
    calc C = β' * (C / β') := by field_simp [hβ'_pos.ne']
      _ < β' * (N : ℝ) ^ ((1 : ℝ) / 8) := mul_lt_mul_of_pos_left hrpow_gt hβ'_pos
  linarith

/-- **Theorem `thm: qmc design` (Repaired Formulation of `\eqref{eqn:qmc convergence}`)**: for
every ambient dimension `2 ≤ p`, intrinsic sphere dimension $d = p - 1$, Sobolev smoothness
$(p - 1) / 2 < s < (p - 1) / 2 + 1$, and Euclidean diameter constant `B > 0`, there exist
constants `β' > 0` and `β > 0` such that every `n`-cell area-regular partition `R` of
`UnitSphere p` with cellwise chordal diameters `≤ B * n ^ (-1 / (p - 1))` satisfies
`β' * n ^ (-s / (p - 1)) ≤ sphereQmcRmse p n s R ≤ β * n ^ (-s / (p - 1))`. -/
theorem qmc_design_sobolev_error_bounds {p : ℕ} (hp : 2 ≤ p) {s : ℝ}
    (hs_lo : ((p - 1 : ℕ) : ℝ) / 2 < s) (hs_hi : s < ((p - 1 : ℕ) : ℝ) / 2 + 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ β' > 0, ∃ β > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ R : Fin n → Set (UnitSphere p),
        IsAreaRegularSpherePartition p n R →
        (∀ i : Fin n, euclidDiam (R i) ≤ B * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) →
        β' * (n : ℝ) ^ (-s / ((p - 1 : ℕ) : ℝ)) ≤ sphereQmcRmse p n s R ∧
          sphereQmcRmse p n s R ≤ β * (n : ℝ) ^ (-s / ((p - 1 : ℕ) : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  simp only [Nat.add_sub_cancel] at hs_lo hs_hi ⊢
  obtain ⟨β', hβ', β, hβ, hbounds⟩ := Quadrature.brauchart_qmc_jittered_error_bounds hd hs_lo hs_hi
    (B := (Real.pi / 2) * B) (by positivity)
  refine ⟨β', hβ', β, hβ, fun {n} hn R hR hdiam ↦ ?_⟩
  have hR_Q : Quadrature.IsAreaRegularPartition d n R := by
    simpa [isAreaRegularSpherePartition_iff, Quadrature.isAreaRegularPartition_iff,
      Quadrature.sphereProbMeasure_def] using hR
  have hnorm : Quadrature.partitionNorm R ≤
      ((Real.pi / 2) * B) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [Quadrature.partitionNorm_le_iff hn]
    intro i
    refine Quadrature.cellGeodesicDiam_le_of_forall_le (by positivity) fun x hx y hy ↦ ?_
    calc sphericalDist x y
        ≤ (Real.pi / 2) * ‖x.1 - y.1‖ := sphericalDist_le_pi_div_two_mul_norm_sub x y
      _ ≤ (Real.pi / 2) * euclidDiam (R i) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_euclidDiam hx hy) (by positivity)
      _ ≤ (Real.pi / 2) * (B * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdiam i) (by positivity)
      _ = ((Real.pi / 2) * B) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by ring
  rw [sphereQmcRmse_succ_eq_quadrature]
  exact hbounds hn R hR_Q hnorm

/-- **Combined Asymptotic Minimax & Optimal QMC Design Theorem**
(`journal_submission.tex:1161-1168`):
for `2 ≤ p` and $(p - 1) / 2 < s < (p - 1) / 2 + 1$, there exists a sequence of area-regular
partitions `R n` of `UnitSphere p` whose jittered uniform designs simultaneously achieve
asymptotic minimax energy optimality and the optimal two-sided Sobolev QMC convergence rate
$n^{-s / (p - 1)}$. -/
theorem exists_asymptotic_minimax_qmc_design {p : ℕ} (hp : 2 ≤ p) {s : ℝ}
    (hs_lo : ((p - 1 : ℕ) : ℝ) / 2 < s) (hs_hi : s < ((p - 1 : ℕ) : ℝ) / 2 + 1) :
    ∃ (C_p β' β : ℝ) (R : (n : ℕ) → Fin n → Set (UnitSphere p)),
      0 < C_p ∧ 0 < β' ∧ 0 < β ∧
      (∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition p n (R n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
        euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) ∧
      Tendsto (fun n ↦ ∫ u, (maxEnergy u / minimalEnergy n p) ∂(sphereJitteredMeasure p n (R n)))
        atTop (𝓝 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        β' * (n : ℝ) ^ (-s / ((p - 1 : ℕ) : ℝ)) ≤ sphereQmcRmse p n s (R n) ∧
          sphereQmcRmse p n s (R n) ≤ β * (n : ℝ) ^ (-s / ((p - 1 : ℕ) : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularSpherePartition_euclidDiam_le_sharp hp
  let R : (n : ℕ) → Fin n → Set (UnitSphere p) := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hpart n hn) else fun _ ↦ Set.univ
  have hR : ∀ n : ℕ, 1 ≤ n → IsAreaRegularSpherePartition p n (R n) := fun n hn ↦ by
    dsimp only [R]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hpart n hn)).1
  have hdiam_sharp : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := fun n hn ↦ by
    dsimp only [R]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hpart n hn)).2
  have hdiam_p : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := fun n hn i ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hrpow : (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hp1_pos hp1_le
    exact (hdiam_sharp n hn i).trans (mul_le_mul_of_nonneg_left hrpow hC_pos.le)
  obtain ⟨β', hβ', β, hβ, hqmc⟩ := qmc_design_sobolev_error_bounds hp hs_lo hs_hi hC_pos
  refine ⟨C_p, β', β, R, hC_pos, hβ', hβ, hR, hdiam_sharp,
    (ae_and_expectation_tendsto_maxEnergy_div_minimalEnergy_one hp hR hdiam_p).2.2,
    fun n hn ↦ hqmc hn (R n) (hR n hn) (hdiam_sharp n hn)⟩

/-- Deterministic node extraction from `exists_asymptotic_minimax_qmc_design`: for `2 ≤ p` and
$(p - 1) / 2 < s < (p - 1) / 2 + 1$, there exists a deterministic sequence of configurations
`u : (n : ℕ) → Fin n → UnitSphere p` that is asymptotically minimax
(`maxEnergy (u n) / minimalEnergy n p → 1`) and achieves worst-case Sobolev quadrature error
`Real.sqrt (sphereWceSq p n s (u n)) ≤ β * n ^ (-s / (p - 1))`. -/
theorem exists_deterministic_minimax_qmc_nodes {p : ℕ} (hp : 2 ≤ p) {s : ℝ}
    (hs_lo : ((p - 1 : ℕ) : ℝ) / 2 < s) (hs_hi : s < ((p - 1 : ℕ) : ℝ) / 2 + 1) :
    ∃ (β : ℝ) (u : (n : ℕ) → Fin n → UnitSphere p),
      0 < β ∧
      Tendsto (fun n ↦ maxEnergy (u n) / minimalEnergy n p) atTop (𝓝 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        Real.sqrt (sphereWceSq p n s (u n)) ≤ β * (n : ℝ) ^ (-s / ((p - 1 : ℕ) : ℝ))) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨C_p, _, β, R, hC_pos, _, hβ, hR, hdiam_sharp, _, hqmc⟩ :=
    exists_asymptotic_minimax_qmc_design hp hs_lo hs_hi
  simp only [Nat.add_sub_cancel] at hs_lo hs_hi hdiam_sharp hqmc ⊢
  have hextract : ∀ n : ℕ, 1 ≤ n → ∃ v : Fin n → UnitSphere (d + 1),
      (∀ i : Fin n, v i ∈ R n i) ∧
        Real.sqrt (sphereWceSq (d + 1) n s v) ≤ β * (n : ℝ) ^ (-s / (d : ℝ)) := by
    intro n hn
    have hR_Q : Quadrature.IsAreaRegularPartition d n (R n) := by
      simpa [isAreaRegularSpherePartition_iff, Quadrature.isAreaRegularPartition_iff,
        Quadrature.sphereProbMeasure_def] using hR n hn
    obtain ⟨v, hv_mem, hv_wce⟩ :=
      Quadrature.exists_mem_pi_sphereSobolevWceSq_le hd hs_lo hR_Q
    refine ⟨v, hv_mem, ?_⟩
    have hqmc_le : Quadrature.qmcJitteredRmse d n s (R n) ≤ β * (n : ℝ) ^ (-s / (d : ℝ)) := by
      simpa only [sphereQmcRmse_succ_eq_quadrature] using (hqmc n hn).2
    rw [sphereWceSq_succ_eq_quadrature]
    exact hv_wce.trans hqmc_le
  let e₀ : UnitSphere (d + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let u : (n : ℕ) → Fin n → UnitSphere (d + 1) := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hextract n hn) else fun _ ↦ e₀
  have hu_mem : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n, u n i ∈ R n i := fun n hn ↦ by
    dsimp only [u]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hextract n hn)).1
  have hu_wce : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (sphereWceSq (d + 1) n s (u n)) ≤ β * (n : ℝ) ^ (-s / (d : ℝ)) := fun n hn ↦ by
    dsimp only [u]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hextract n hn)).2
  have hdiam_p : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R n i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := fun n hn i ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    have hrpow : (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hd_pos hd_le
    exact (hdiam_sharp n hn i).trans (mul_le_mul_of_nonneg_left hrpow hC_pos.le)
  exact ⟨β, u, hβ, (tendsto_maxEnergy_div_minimalEnergy_one hp hR hdiam_p hu_mem).2.2, hu_wce⟩

end Papers.arxiv_2102_04599
