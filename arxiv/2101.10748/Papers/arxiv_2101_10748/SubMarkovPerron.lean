module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Manzo, Matteo Quattropani,
   Elisabetta Scoppola, "A probabilistic proof of Cooper and Frieze's \"First Visit Time Lemma\"",
   arXiv:2101.10748v1, https://arxiv.org/abs/2101.10748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Killed Sub-Markovian Kernels, Quasi-Stationary Distributions, and Doob's h-Transform

Formalizes the Perron–Frobenius spectral data of killed sub-Markovian transition matrices $[P]_x$,
quasi-stationary distributions $\mu^\star_x$, right Perron eigenvectors $\gamma_x$, survival-tail
asymptotics, Doob's $h$-transform $\widetilde{P}$, and separation-distance inequalities from
Section 1.1 (Eqs. (1.4)–(1.19)) and Section 4 of Manzo, Quattropani, and Scoppola
(`arXiv:2101.10748v1`).

## Main declarations

* `Papers.«arxiv-2101.10748».submatrixCompl`: the killed sub-Markovian matrix $[P]_x$ on
  $\mathcal{X} \setminus \{x\}$.
* `Papers.«arxiv-2101.10748».perronEigenvalue`, `Papers.«arxiv-2101.10748».qsd`,
  `Papers.«arxiv-2101.10748».rightEigenvec`: Perron root $\lambda_x \in (0, 1)$, quasi-stationary
  probability distribution $\mu^\star_x$ (extended by $0$ at $x$), and right eigenvector
  $\gamma_x$ normalized by $\langle \mu^\star_x, \gamma_x \rangle = 1$, together with their
  uniqueness (`qsdProb_unique`, `rightEigenvecNorm_unique`).
* `Papers.«arxiv-2101.10748».survivalProbVec`, `Papers.«arxiv-2101.10748».survivalProb`:
  $t$-step avoidance probabilities $\mathbb{P}_z(\tau_x > t)$ and $\mathbb{P}_\alpha(\tau_x > t)$.
* `Papers.«arxiv-2101.10748».tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec`,
  `Papers.«arxiv-2101.10748».tendsto_survivalProbVec_div`,
  `Papers.«arxiv-2101.10748».tendsto_survivalProb_div`: Perron–Frobenius ratio limits for
  avoidance probabilities.
* `Papers.«arxiv-2101.10748».doobMatrix`, `Papers.«arxiv-2101.10748».doobStationary`,
  `Papers.«arxiv-2101.10748».doobSepPoint`, `Papers.«arxiv-2101.10748».doobSepMax`,
  `Papers.«arxiv-2101.10748».doobTilt`, `Papers.«arxiv-2101.10748».doobSepTilt`:
  Doob's $h$-transform $\widetilde{P}$ on $\mathcal{X} \setminus \{x\}$, its primitivity, its
  invariant measure $\nu_x(y) = \gamma_x(y) \mu^\star_x(y)$, separation distances,
  submultiplicativity, and two-sided avoidance bounds.

## Source correspondence

* `fvtl_arxiv_26012021.tex` (`arXiv:2101.10748v1`):
  * Section 1.1 (Eq. (1.5) `\label{quasi0}`, Eq. (1.6) `\label{gamma}`,
    Eq. (1.7) `\label{quasiexp}`, Eq. (1.8) `\label{eq:gamma-ratio}`):
    `submatrixCompl`, `perronEigenvalue`, `qsd`, `rightEigenvec`, `qsdProb_unique`,
    `rightEigenvecNorm_unique`, `survivalProb_qsdProb`, `tendsto_survivalProbVec_div`.
  * Section 1.1 (Eq. (1.9) `\label{tildeP}`, Eq. (1.10) `\label{tildePt}`,
    Eq. (1.13) `\label{starting}`, Eq. (1.17) `\label{ubrozzo}`,
    Eq. (1.19) `\label{eq:bounds}`, `fvtl_arxiv_26012021.tex:784`):
    `doobMatrix`, `doobMatrix_pow_apply`, `doobMatrix_isPrimitive`, `doobStationary`,
    `doobSepMax`, `doobSepMax_nonneg`, `doobSepMax_le_one`, `doobSepMax_add_le`, `doobTilt`,
    `survivalProb_eq_doob`, `survivalProb_bounds`.
  * Section 4 (Eqs. (4.1)–(4.2) `\label{419}`, Eq. (4.3) `\label{eq:defnew2}`):
    `tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec`, `tendsto_survivalProb_div`.

## Formalization notes

None.
-/

public section

open Filter Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2101_10748

section KilledSubmatrix

variable {X : Type*}

/-- The sub-Markovian matrix $[P]_x$ obtained by deleting row $x$ and column $x$ from $P$. -/
@[expose] def submatrixCompl (P : Matrix X X ℝ) (x : X) :
    Matrix {y : X // y ≠ x} {y : X // y ≠ x} ℝ :=
  P.submatrix Subtype.val Subtype.val

theorem submatrixCompl_def (P : Matrix X X ℝ) (x : X) :
    submatrixCompl P x = P.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem submatrixCompl_apply (P : Matrix X X ℝ) (x : X) (y z : {w : X // w ≠ x}) :
    submatrixCompl P x y z = P y.1 z.1 := rfl

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If $P$ is row-stochastic, then $[P]_x$ is row-substochastic. -/
theorem isRowSubstochastic_submatrixCompl {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) (x : X) :
    (submatrixCompl P x).IsRowSubstochastic :=
  (Matrix.IsRowSubstochastic.of_mem_rowStochastic hP).submatrixClass {y : X | y ≠ x}

/-- If $P$ is row-stochastic and irreducible and $[P]_x$ is irreducible, then the Perron root
$\lambda_x$ of $[P]_x$ satisfies $0 < \lambda_x < 1$. -/
theorem perronRoot_submatrixCompl_pos_and_lt_one {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible) (x : X)
    [Nonempty {y : X // y ≠ x}] (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    0 < Matrix.perronRoot (submatrixCompl P x) ∧
      Matrix.perronRoot (submatrixCompl P x) < 1 := by
  have hSub : (submatrixCompl P x).IsRowSubstochastic := isRowSubstochastic_submatrixCompl hP x
  have hPos : 0 < Matrix.perronRoot (submatrixCompl P x) :=
    Matrix.perronRoot_pos_of_isIrreducible hIrrSub
  refine ⟨hPos, Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hSub fun y ↦ ?_⟩
  refine Matrix.exists_pow_rowSum_lt_one_of_reaches_compl
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hP) {w : X | w ≠ x} y ?_
  refine ⟨x, by simp, ?_⟩
  exact ((Matrix.isIrreducible_iff_forall_transGen hIrr.nonneg).mp hIrr y.1 x).to_reflTransGen

end KilledSubmatrix

section PerronSpectralData

private structure PerronSpec {X : Type*} (instF : Fintype X) (instD : DecidableEq X)
    (P : Matrix X X ℝ) (x : X) (hne : Nonempty {y : X // y ≠ x}) where
  leftVec : {y : X // y ≠ x} → ℝ
  rightVec : {y : X // y ≠ x} → ℝ
  leftPos : ∀ y, 0 < leftVec y
  rightPos : ∀ y, 0 < rightVec y
  dotOne : leftVec ⬝ᵥ rightVec = 1
  rightEig : submatrixCompl P x *ᵥ rightVec =
    Matrix.perronRoot (submatrixCompl P x) • rightVec
  leftEig : leftVec ᵥ* submatrixCompl P x =
    Matrix.perronRoot (submatrixCompl P x) • leftVec

private noncomputable def perronEigenpairSpec {X : Type*} [Finite X]
    {P : Matrix X X ℝ} {x : X} (hne : Nonempty {y : X // y ≠ x})
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    PerronSpec (Fintype.ofFinite X) (Classical.decEq X) P x hne := by
  classical
  let _ := Fintype.ofFinite X
  let hEx := Matrix.exists_left_right_perron_eigenvectors hIrrSub
  let r := Classical.choose hEx
  let u := Classical.choose (Classical.choose_spec hEx)
  let v := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
  let hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
  have hr_eq : Matrix.perronRoot (submatrixCompl P x) = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hIrrSub hSpec.1.le hSpec.2.1 hSpec.2.2.2.1
  exact ⟨v, u, hSpec.2.2.1, hSpec.2.1, hSpec.2.2.2.2.2, hr_eq ▸ hSpec.2.2.2.1,
    hr_eq ▸ hSpec.2.2.2.2.1⟩

section PointwiseEigenvecs

variable {X : Type*} [Finite X]

/-- Quasi-stationary distribution $\mu^\star_x$ on $\mathcal{X}$, supported on
$\mathcal{X} \setminus \{x\}$ with $\mu^\star_x(x) = 0$. -/
noncomputable def qsd {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) : ℝ := by
  classical
  exact if hne : Nonempty {w : X // w ≠ x} then
    if hy : y ≠ x then (@perronEigenpairSpec X _ P x hne hIrrSub).leftVec ⟨y, hy⟩ else 0
  else 0

/-- Right Perron eigenvector $\gamma_x$ of $[P]_x$, extended by $\gamma_x(x) = 0$ and normalized
by $\langle \mu^\star_x, \gamma_x \rangle = 1$. -/
noncomputable def rightEigenvec {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) : ℝ := by
  classical
  exact if hne : Nonempty {w : X // w ≠ x} then
    if hy : y ≠ x then (@perronEigenpairSpec X _ P x hne hIrrSub).rightVec ⟨y, hy⟩ else 0
  else 0

@[simp]
theorem qsd_self {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) : qsd hIrrSub x = 0 := by
  classical rw [qsd]; split_ifs with h1 h2 <;> [exact absurd rfl h2; rfl; rfl]

@[simp]
theorem rightEigenvec_self {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) : rightEigenvec hIrrSub x = 0 := by
  classical rw [rightEigenvec]; split_ifs with h1 h2 <;> [exact absurd rfl h2; rfl; rfl]

@[simp]
private theorem qsd_of_ne {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    qsd hIrrSub y = (@perronEigenpairSpec X _ P x ⟨⟨y, hy⟩⟩ hIrrSub).leftVec ⟨y, hy⟩ := by
  classical rw [qsd, dite_eq_left ⟨⟨y, hy⟩⟩, dite_eq_left hy]

@[simp]
private theorem rightEigenvec_of_ne {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    rightEigenvec hIrrSub y =
      (@perronEigenpairSpec X _ P x ⟨⟨y, hy⟩⟩ hIrrSub).rightVec ⟨y, hy⟩ := by
  classical rw [rightEigenvec, dite_eq_left ⟨⟨y, hy⟩⟩, dite_eq_left hy]

/-- Strict positivity of $\mu^\star_x(y)$ for all $y \ne x$. -/
theorem qsd_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    0 < qsd hIrrSub y := by
  rw [qsd_of_ne hIrrSub hy]
  exact (@perronEigenpairSpec X _ P x ⟨⟨y, hy⟩⟩ hIrrSub).leftPos ⟨y, hy⟩

/-- Nonnegativity of $\mu^\star_x(y)$ for all $y \in \mathcal{X}$. -/
theorem qsd_nonneg {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) :
    0 ≤ qsd hIrrSub y := by
  by_cases hy : y = x
  · subst hy; simp
  · exact (qsd_pos hIrrSub hy).le

/-- Strict positivity of $\gamma_x(y)$ for all $y \ne x$. -/
theorem rightEigenvec_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    0 < rightEigenvec hIrrSub y := by
  rw [rightEigenvec_of_ne hIrrSub hy]
  exact (@perronEigenpairSpec X _ P x ⟨⟨y, hy⟩⟩ hIrrSub).rightPos ⟨y, hy⟩

/-- Nonnegativity of $\gamma_x(y)$ for all $y \in \mathcal{X}$. -/
theorem rightEigenvec_nonneg {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) :
    0 ≤ rightEigenvec hIrrSub y := by
  by_cases hy : y = x
  · subst hy; simp
  · exact (rightEigenvec_pos hIrrSub hy).le

end PointwiseEigenvecs

section NormalizedEigenvecs

variable {X : Type*} [Fintype X]

/-- Biorthogonal normalization $\langle \mu^\star_x, \gamma_x \rangle = 1$. -/
theorem qsd_dot_rightEigenvec {P : Matrix X X ℝ} {x : X} [hne : Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    qsd hIrrSub ⬝ᵥ rightEigenvec hIrrSub = 1 := by
  classical
  have hdot : (@perronEigenpairSpec X _ P x hne hIrrSub).leftVec ⬝ᵥ
      (@perronEigenpairSpec X _ P x hne hIrrSub).rightVec = 1 := by
    have h := (@perronEigenpairSpec X _ P x hne hIrrSub).dotOne; convert h
  simp only [dotProduct] at hdot ⊢
  have hsub : ∑ w : {u : X // u ≠ x}, qsd hIrrSub w.1 * rightEigenvec hIrrSub w.1 =
      ∑ y : X, qsd hIrrSub y * rightEigenvec hIrrSub y := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
      (fun w ↦ by simp) (fun y ↦ qsd hIrrSub y * rightEigenvec hIrrSub y), Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w = x <;> simp [hw]
  rw [← hsub]
  exact (Finset.sum_congr rfl fun w _ ↦ by simp [w.2]).trans hdot

/-- Normalization constant $\sum_y \mu^\star_x(y)$ prior to probability scaling. -/
@[expose] noncomputable def qsdNormConst {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) : ℝ :=
  ∑ y : X, qsd hIrrSub y

theorem qsdNormConst_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    qsdNormConst hIrrSub = ∑ y : X, qsd hIrrSub y := rfl

theorem qsdNormConst_pos {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    0 < qsdNormConst hIrrSub := by
  obtain ⟨y₀⟩ := ‹Nonempty {y : X // y ≠ x}›
  exact Finset.sum_pos' (fun y _ ↦ qsd_nonneg hIrrSub y)
    ⟨y₀.1, Finset.mem_univ y₀.1, qsd_pos hIrrSub y₀.2⟩

/-- Probability-normalized quasi-stationary distribution $\mu^\star_x$ with
$\sum_y \mu^\star_x(y) = 1$. -/
@[expose] noncomputable def qsdProb {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) : ℝ :=
  (qsdNormConst hIrrSub)⁻¹ * qsd hIrrSub y

theorem qsdProb_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) :
    qsdProb hIrrSub y = (qsdNormConst hIrrSub)⁻¹ * qsd hIrrSub y := rfl

/-- Normalized right eigenvector $\gamma_x$ with $\langle \mu^\star_x, \gamma_x \rangle = 1$. -/
@[expose] noncomputable def rightEigenvecNorm {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) : ℝ :=
  qsdNormConst hIrrSub * rightEigenvec hIrrSub y

theorem rightEigenvecNorm_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) :
    rightEigenvecNorm hIrrSub y = qsdNormConst hIrrSub * rightEigenvec hIrrSub y := rfl

@[simp]
theorem qsdProb_self {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) : qsdProb hIrrSub x = 0 := by simp [qsdProb]

@[simp]
theorem rightEigenvecNorm_self {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    rightEigenvecNorm hIrrSub x = 0 := by simp [rightEigenvecNorm]

theorem qsdProb_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    0 < qsdProb hIrrSub y := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨⟨y, hy⟩⟩
  exact mul_pos (inv_pos.mpr (qsdNormConst_pos hIrrSub)) (qsd_pos hIrrSub hy)

theorem qsdProb_nonneg {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) : 0 ≤ qsdProb hIrrSub y := by
  by_cases hne : Nonempty {w : X // w ≠ x}
  · have _ := hne
    exact mul_nonneg (inv_nonneg.mpr (qsdNormConst_pos hIrrSub).le) (qsd_nonneg hIrrSub y)
  · simp [qsdProb, show qsd hIrrSub y = 0 by classical rw [qsd]; simp [hne]]

theorem rightEigenvecNorm_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    0 < rightEigenvecNorm hIrrSub y := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨⟨y, hy⟩⟩
  exact mul_pos (qsdNormConst_pos hIrrSub) (rightEigenvec_pos hIrrSub hy)

theorem rightEigenvecNorm_nonneg {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : X) :
    0 ≤ rightEigenvecNorm hIrrSub y := by
  by_cases hne : Nonempty {w : X // w ≠ x}
  · have _ := hne
    exact mul_nonneg (qsdNormConst_pos hIrrSub).le (rightEigenvec_nonneg hIrrSub y)
  · simp [rightEigenvecNorm, show rightEigenvec hIrrSub y = 0 by
      classical rw [rightEigenvec]; simp [hne]]

/-- Total mass of $\mu^\star_x$ is $1$. -/
theorem sum_qsdProb {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) : ∑ y : X, qsdProb hIrrSub y = 1 := by
  simp only [qsdProb, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (qsdNormConst_pos hIrrSub).ne'

/-- $\mu^\star_x$ is a probability distribution on $\mathcal{X}$. -/
theorem isProbDist_qsdProb {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    IsProbDist (qsdProb hIrrSub) :=
  ⟨qsdProb_nonneg hIrrSub, sum_qsdProb hIrrSub⟩

/-- Biorthogonal normalization $\langle \mu^\star_x, \gamma_x \rangle = 1$ for normalized
$\mu^\star_x$ and $\gamma_x$. -/
theorem qsdProb_dot_rightEigenvecNorm {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    qsdProb hIrrSub ⬝ᵥ rightEigenvecNorm hIrrSub = 1 := by
  have hc : qsdNormConst hIrrSub ≠ 0 := (qsdNormConst_pos hIrrSub).ne'
  calc qsdProb hIrrSub ⬝ᵥ rightEigenvecNorm hIrrSub
      = ∑ y : X, qsd hIrrSub y * rightEigenvec hIrrSub y :=
        Finset.sum_congr rfl fun y _ ↦ by simp only [qsdProb, rightEigenvecNorm]; field_simp [hc]
    _ = 1 := qsd_dot_rightEigenvec hIrrSub

private lemma nonempty_compl_of_sum_ne_zero {x : X} {f : X → ℝ}
    (hfx : f x = 0) (hf : ∑ y : X, f y ≠ 0) : Nonempty {w : X // w ≠ x} := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  exact hf (Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : y = x
    · subst hy; exact hfx
    · exact False.elim (hempty.false ⟨y, hy⟩))

private lemma nonempty_compl_of_dot_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) : Nonempty {w : X // w ≠ x} :=
  nonempty_compl_of_sum_ne_zero (f := fun w ↦ α w * rightEigenvecNorm hIrrSub w)
    (by simp) (by simpa [dotProduct] using hα_pos.ne')

end NormalizedEigenvecs

section EigenEquationsAndLimits

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

/-- Leading Perron eigenvalue $\lambda_x$ of $[P]_x$. -/
@[expose] noncomputable def perronEigenvalue (P : Matrix X X ℝ) (x : X) : ℝ :=
  Matrix.perronRoot (submatrixCompl P x)

theorem perronEigenvalue_def (P : Matrix X X ℝ) (x : X) :
    perronEigenvalue P x = Matrix.perronRoot (submatrixCompl P x) := rfl

private lemma perronEigenpairSpec_leftEig {P : Matrix X X ℝ} {x : X}
    (hne : Nonempty {y : X // y ≠ x}) (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    (@perronEigenpairSpec X _ P x hne hIrrSub).leftVec ᵥ* submatrixCompl P x =
      Matrix.perronRoot (submatrixCompl P x) •
        (@perronEigenpairSpec X _ P x hne hIrrSub).leftVec := by
  have h := (@perronEigenpairSpec X _ P x hne hIrrSub).leftEig
  convert h

private lemma perronEigenpairSpec_rightEig {P : Matrix X X ℝ} {x : X}
    (hne : Nonempty {y : X // y ≠ x}) (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    submatrixCompl P x *ᵥ (@perronEigenpairSpec X _ P x hne hIrrSub).rightVec =
      Matrix.perronRoot (submatrixCompl P x) •
        (@perronEigenpairSpec X _ P x hne hIrrSub).rightVec := by
  have h := (@perronEigenpairSpec X _ P x hne hIrrSub).rightEig
  convert h

/-- Left eigen-equation $\mu^\star_x [P]_x = \lambda_x \mu^\star_x$
on $\mathcal{X} \setminus \{x\}$. -/
theorem qsd_left_eigen {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    ∑ z : X, qsd hIrrSub z * (if z ≠ x then P z y else 0) =
      perronEigenvalue P x * qsd hIrrSub y := by
  have hvec := congrFun (perronEigenpairSpec_leftEig ⟨⟨y, hy⟩⟩ hIrrSub) ⟨y, hy⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hvec
  rw [← sum_subtype_ne_eq x (fun z : X ↦ qsd hIrrSub z * (if z ≠ x then P z y else 0)) (by simp)]
  have h1 : ∑ w : {u : X // u ≠ x}, qsd hIrrSub w.1 * (if w.1 ≠ x then P w.1 y else 0) =
      ((@perronEigenpairSpec X _ P x ⟨⟨y, hy⟩⟩ hIrrSub).leftVec ᵥ* submatrixCompl P x) ⟨y, hy⟩ := by
    simp only [Matrix.vecMul, dotProduct, submatrixCompl_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
  rw [h1, hvec, perronEigenvalue, qsd_of_ne hIrrSub hy]

/-- Right eigen-equation $[P]_x \gamma_x = \lambda_x \gamma_x$ on $\mathcal{X} \setminus \{x\}$. -/
theorem rightEigenvec_right_eigen {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {z : X} (hz : z ≠ x) :
    ∑ y : X, (if y ≠ x then P z y else 0) * rightEigenvec hIrrSub y =
      perronEigenvalue P x * rightEigenvec hIrrSub z := by
  have hvec := congrFun (perronEigenpairSpec_rightEig ⟨⟨z, hz⟩⟩ hIrrSub) ⟨z, hz⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hvec
  rw [← sum_subtype_ne_eq x
    (fun y : X ↦ (if y ≠ x then P z y else 0) * rightEigenvec hIrrSub y) (by simp)]
  have h1 : ∑ w : {u : X // u ≠ x},
      (if w.1 ≠ x then P z w.1 else 0) * rightEigenvec hIrrSub w.1 =
      (submatrixCompl P x *ᵥ
        (@perronEigenpairSpec X _ P x ⟨⟨z, hz⟩⟩ hIrrSub).rightVec) ⟨z, hz⟩ := by
    simp only [Matrix.mulVec, dotProduct, submatrixCompl_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
  rw [h1, hvec, perronEigenvalue, rightEigenvec_of_ne hIrrSub hz]

/-- Left eigen-equation for probability-normalized $\mu^\star_x$:
$(\mu^\star_x [P]_x)(y) = \lambda_x \mu^\star_x(y)$. -/
theorem qsdProb_left_eigen {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y : X} (hy : y ≠ x) :
    ∑ z : X, qsdProb hIrrSub z * (if z ≠ x then P z y else 0) =
      perronEigenvalue P x * qsdProb hIrrSub y := by
  simp only [qsdProb, mul_assoc, ← Finset.mul_sum, qsd_left_eigen hIrrSub hy]; ring

/-- Right eigen-equation for normalized $\gamma_x$:
$([P]_x \gamma_x)(z) = \lambda_x \gamma_x(z)$. -/
theorem rightEigenvecNorm_right_eigen {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {z : X} (hz : z ≠ x) :
    ∑ y : X, (if y ≠ x then P z y else 0) * rightEigenvecNorm hIrrSub y =
      perronEigenvalue P x * rightEigenvecNorm hIrrSub z := by
  simp only [rightEigenvecNorm, mul_left_comm _ (qsdNormConst hIrrSub), ← Finset.mul_sum,
    rightEigenvec_right_eigen hIrrSub hz]

private lemma transpose_submatrixCompl_mulVec {P : Matrix X X ℝ} {x : X} {f : X → ℝ} {r : ℝ}
    (hf : ∀ y ≠ x, ∑ z, f z * (if z ≠ x then P z y else 0) = r * f y) :
    (submatrixCompl P x)ᵀ *ᵥ (fun w : {u : X // u ≠ x} ↦ f w.1) =
      r • (fun w : {u : X // u ≠ x} ↦ f w.1) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, submatrixCompl_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← hf y.1 y.2, ← sum_subtype_ne_eq x (fun z : X ↦ f z * (if z ≠ x then P z y.1 else 0))
    (by simp)]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [z.2, mul_comm]

private lemma submatrixCompl_mulVec {P : Matrix X X ℝ} {x : X} {g : X → ℝ} {r : ℝ}
    (hg : ∀ z ≠ x, ∑ y, (if y ≠ x then P z y else 0) * g y = r * g z) :
    submatrixCompl P x *ᵥ (fun w : {u : X // u ≠ x} ↦ g w.1) =
      r • (fun w : {u : X // u ≠ x} ↦ g w.1) := by
  ext z
  simp only [Matrix.mulVec, dotProduct, submatrixCompl_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hg z.1 z.2, ← sum_subtype_ne_eq x (fun y : X ↦ (if y ≠ x then P z.1 y else 0) * g y)
    (by simp)]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [y.2]

/-- Uniqueness of the quasi-stationary distribution $\mu^\star_x$ (Eq. (`\label{quasi0}`)):
any nonnegative probability vector $\mu$ supported on $\mathcal{X} \setminus \{x\}$ satisfying
$\mu [P]_x = \lambda_x \mu$ on $\mathcal{X} \setminus \{x\}$ equals $\mu^\star_x$. -/
theorem qsdProb_unique {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {μ : X → ℝ}
    (hμ_x : μ x = 0) (hμ_nn : ∀ y, 0 ≤ μ y) (hμ_sum : ∑ y, μ y = 1)
    (hμ_eig : ∀ y ≠ x,
      ∑ z, μ z * (if z ≠ x then P z y else 0) = perronEigenvalue P x * μ y) :
    μ = qsdProb hIrrSub := by
  have _ : Nonempty {w : X // w ≠ x} := nonempty_compl_of_sum_ne_zero hμ_x (by linarith)
  let π : {w : X // w ≠ x} → ℝ := fun w ↦ qsdProb hIrrSub w.1
  let ν : {w : X // w ≠ x} → ℝ := fun w ↦ μ w.1
  have hν0 : ν ≠ 0 := fun h ↦ by
    have h0 := sum_subtype_ne_eq x μ hμ_x
    simp only [ν, h, Pi.zero_apply, Finset.sum_const_zero] at h0; linarith
  obtain ⟨c, _, hc⟩ := hIrrSub.transpose.exists_pos_eq_smul_of_mulVec_eq_smul
    (fun w ↦ qsdProb_pos hIrrSub w.2)
    (transpose_submatrixCompl_mulVec fun y hy ↦ qsdProb_left_eigen hIrrSub hy)
    (fun w ↦ hμ_nn w.1) hν0 (transpose_submatrixCompl_mulVec hμ_eig)
  have hc1 : c = 1 := by
    have hsum_eq : ∑ w : {u : X // u ≠ x}, ν w = c * ∑ w : {u : X // u ≠ x}, π w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc w
    have h1 : ∑ w : {u : X // u ≠ x}, ν w = 1 := by
      dsimp only [ν]; rw [sum_subtype_ne_eq x μ hμ_x, hμ_sum]
    have h2 : ∑ w : {u : X // u ≠ x}, π w = 1 := by
      dsimp only [π]
      rw [sum_subtype_ne_eq x (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb hIrrSub]
    rw [h1, h2, mul_one] at hsum_eq; exact hsum_eq.symm
  ext y
  by_cases hy : y = x
  · subst hy; simp [hμ_x]
  · simpa only [ν, π, hc1, one_smul] using congrFun hc ⟨y, hy⟩

/-- Uniqueness of the normalized right Perron eigenvector $\gamma_x$ (Eq. (`\label{gamma}`)):
any nonnegative vector $\gamma$ with $\gamma(x) = 0$, $\langle \mu^\star_x, \gamma \rangle = 1$,
and $[P]_x \gamma = \lambda_x \gamma$ on $\mathcal{X} \setminus \{x\}$ equals $\gamma_x$. -/
theorem rightEigenvecNorm_unique {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {γ : X → ℝ}
    (hγ_x : γ x = 0) (hγ_nn : ∀ y, 0 ≤ γ y)
    (hγ_dot : qsdProb hIrrSub ⬝ᵥ γ = 1)
    (hγ_eig : ∀ z ≠ x,
      ∑ y, (if y ≠ x then P z y else 0) * γ y = perronEigenvalue P x * γ z) :
    γ = rightEigenvecNorm hIrrSub := by
  have _ : Nonempty {w : X // w ≠ x} :=
    nonempty_compl_of_sum_ne_zero (f := fun y ↦ qsdProb hIrrSub y * γ y)
      (by simp) (by intro h0; rw [← dotProduct] at h0; linarith)
  have hv0 : (fun w : {u : X // u ≠ x} ↦ γ w.1) ≠ 0 := fun h ↦ by
    have h0 : qsdProb hIrrSub ⬝ᵥ γ = 0 := by
      simp only [dotProduct]
      rw [← sum_subtype_ne_eq x (fun y : X ↦ qsdProb hIrrSub y * γ y) (by simp)]
      exact Finset.sum_eq_zero fun w _ ↦ by have hw : γ w.1 = 0 := congrFun h w; simp [hw]
    linarith
  obtain ⟨c, _, hc⟩ := hIrrSub.exists_pos_eq_smul_of_mulVec_eq_smul
    (fun w ↦ rightEigenvecNorm_pos hIrrSub w.2)
    (submatrixCompl_mulVec fun z hz ↦ rightEigenvecNorm_right_eigen hIrrSub hz)
    (fun w ↦ hγ_nn w.1) hv0 (submatrixCompl_mulVec hγ_eig)
  have hc1 : c = 1 := by
    have hdot_eq : qsdProb hIrrSub ⬝ᵥ γ =
        c * (qsdProb hIrrSub ⬝ᵥ rightEigenvecNorm hIrrSub) := by
      simp only [dotProduct]
      rw [← sum_subtype_ne_eq x (fun y : X ↦ qsdProb hIrrSub y * γ y) (by simp),
        ← sum_subtype_ne_eq x
          (fun y : X ↦ qsdProb hIrrSub y * rightEigenvecNorm hIrrSub y) (by simp),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw : γ w.1 = c * rightEigenvecNorm hIrrSub w.1 := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc w
      rw [hw]; ring
    rw [hγ_dot, qsdProb_dot_rightEigenvecNorm hIrrSub, mul_one] at hdot_eq; exact hdot_eq.symm
  ext y
  by_cases hy : y = x
  · subst hy; simp [hγ_x]
  · simpa only [hc1, one_smul] using congrFun hc ⟨y, hy⟩

/-- Perron rank-one power convergence for $[P]_x$ in terms of normalized $\gamma_x$ and
$\mu^\star_x$: $\lambda_x^{-t} ([P]_x)^t(z, y) \to \gamma_x(z) \mu^\star_x(y)$. -/
theorem tendsto_inv_perronEigenvalue_pow_mul_submatrixCompl_pow {P : Matrix X X ℝ} {x : X}
    (hPrim : (submatrixCompl P x).IsPrimitive) (z y : {w : X // w ≠ x}) :
    Tendsto (fun t : ℕ ↦ (perronEigenvalue P x)⁻¹ ^ t * ((submatrixCompl P x) ^ t) z y)
      atTop (𝓝 (rightEigenvecNorm hPrim.isIrreducible z.1 *
        qsdProb hPrim.isIrreducible y.1)) := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
  have hIrrSub : (submatrixCompl P x).IsIrreducible := hPrim.isIrreducible
  have hper : (submatrixCompl P x).matrixPeriod = 1 :=
    (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hPrim).2
  have hr : 0 < perronEigenvalue P x := Matrix.perronRoot_pos_of_isIrreducible hIrrSub
  have hvA : (fun w : {u : X // u ≠ x} ↦ qsdProb hIrrSub w.1) ᵥ* submatrixCompl P x =
      perronEigenvalue P x • (fun w : {u : X // u ≠ x} ↦ qsdProb hIrrSub w.1) := by
    rw [← Matrix.mulVec_transpose]
    exact transpose_submatrixCompl_mulVec fun w hw ↦ qsdProb_left_eigen hIrrSub hw
  have hvu : (fun w : {u : X // u ≠ x} ↦ qsdProb hIrrSub w.1) ⬝ᵥ
      (fun w : {u : X // u ≠ x} ↦ rightEigenvecNorm hIrrSub w.1) = 1 := by
    simp only [dotProduct]
    rw [sum_subtype_ne_eq x (fun a : X ↦ qsdProb hIrrSub a * rightEigenvecNorm hIrrSub a)
      (by simp)]
    exact qsdProb_dot_rightEigenvecNorm hIrrSub
  have hmat := Matrix.tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hIrrSub hper hr
    (fun w ↦ rightEigenvecNorm_pos hIrrSub w.2) (fun w ↦ qsdProb_pos hIrrSub w.2)
    (submatrixCompl_mulVec fun w hw ↦ rightEigenvecNorm_right_eigen hIrrSub hw) hvA hvu
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] using
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat z) y

end EigenEquationsAndLimits

end PerronSpectralData

section SurvivalAndDoob

section Survival

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Point-started $t$-step avoidance probability $\mathbb{P}_z(\tau_x > t) =
\sum_{y \ne x} ([P]_x)^t(z, y)$ for $z \ne x$, and $0$ for $z = x$. -/
@[expose] def survivalProbVec (P : Matrix X X ℝ) (x : X) (t : ℕ) (z : X) : ℝ :=
  if hz : z ≠ x then ∑ y : {w : X // w ≠ x}, ((submatrixCompl P x) ^ t) ⟨z, hz⟩ y else 0

/-- Mixture $t$-step avoidance probability $\mathbb{P}_\alpha(\tau_x > t) =
\sum_{z \in \mathcal{X}} \alpha(z) \mathbb{P}_z(\tau_x > t)$. -/
@[expose] def survivalProb (P : Matrix X X ℝ) (x : X) (α : X → ℝ) (t : ℕ) : ℝ :=
  ∑ z : X, α z * survivalProbVec P x t z

theorem survivalProb_def (P : Matrix X X ℝ) (x : X) (α : X → ℝ) (t : ℕ) :
    survivalProb P x α t = ∑ z : X, α z * survivalProbVec P x t z := rfl

@[simp]
theorem survivalProbVec_self (P : Matrix X X ℝ) (x : X) (t : ℕ) :
    survivalProbVec P x t x = 0 := by
  simp [survivalProbVec]

@[simp]
theorem survivalProbVec_of_ne (P : Matrix X X ℝ) {x z : X} (hz : z ≠ x) (t : ℕ) :
    survivalProbVec P x t z = ∑ y : {w : X // w ≠ x}, ((submatrixCompl P x) ^ t) ⟨z, hz⟩ y := by
  simp [survivalProbVec, hz]

theorem survivalProbVec_zero_of_ne (P : Matrix X X ℝ) {x z : X} (hz : z ≠ x) :
    survivalProbVec P x 0 z = 1 := by simp [hz, Matrix.one_apply]

theorem survivalProbVec_nonneg {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) (t : ℕ) (z : X) : 0 ≤ survivalProbVec P x t z := by
  by_cases hz : z = x
  · simp [hz]
  · rw [survivalProbVec_of_ne P hz]
    exact Finset.sum_nonneg fun y _ ↦
      ((isRowSubstochastic_submatrixCompl hP x).pow t).nonneg ⟨z, hz⟩ y

theorem survivalProbVec_le_one {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) (t : ℕ) (z : X) : survivalProbVec P x t z ≤ 1 := by
  by_cases hz : z = x
  · simp [hz]
  · rw [survivalProbVec_of_ne P hz]
    exact ((isRowSubstochastic_submatrixCompl hP x).pow t).rowSum_le_one ⟨z, hz⟩

theorem survivalProbVec_antitone {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) (z : X) : Antitone (fun t : ℕ ↦ survivalProbVec P x t z) := by
  by_cases hz : z = x
  · intro a b _; simp [hz]
  · intro a b hab
    dsimp only; rw [survivalProbVec_of_ne P hz, survivalProbVec_of_ne P hz]
    exact (isRowSubstochastic_submatrixCompl hP x).rowSum_pow_antitone ⟨z, hz⟩ hab

theorem survivalProb_nonneg {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z) (t : ℕ) : 0 ≤ survivalProb P x α t :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (hα z) (survivalProbVec_nonneg hP x t z)

theorem survivalProb_le_one {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) {α : X → ℝ} (hα : IsProbDist α) (t : ℕ) : survivalProb P x α t ≤ 1 := by
  calc survivalProb P x α t ≤ ∑ z : X, α z * 1 :=
        Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (survivalProbVec_le_one hP x t z) (hα.nonneg z)
    _ = 1 := by simp [hα.sum_eq_one]

theorem survivalProb_antitone {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z) :
    Antitone (fun t : ℕ ↦ survivalProb P x α t) := fun _ _ hab ↦
  Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (survivalProbVec_antitone hP x z hab) (hα z)

/-- Exact exponential tail starting from the quasi-stationary distribution:
$\mathbb{P}_{\mu^\star_x}(\tau_x > t) = \lambda_x^t$ for all $t \ge 0$. -/
theorem survivalProb_qsdProb {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) :
    survivalProb P x (qsdProb hIrrSub) t = (perronEigenvalue P x) ^ t := by
  induction t with
  | zero =>
    simp only [survivalProb, pow_zero]
    rw [← sum_qsdProb hIrrSub]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z = x
    · simp [hz]
    · rw [survivalProbVec_zero_of_ne P hz, mul_one]
  | succ t ih =>
    have hstep : survivalProb P x (qsdProb hIrrSub) (t + 1) =
        perronEigenvalue P x * survivalProb P x (qsdProb hIrrSub) t := by
      simp only [survivalProb]
      have hrewrite (z : X) :
          qsdProb hIrrSub z * survivalProbVec P x (t + 1) z =
            ∑ w : X, (qsdProb hIrrSub z * (if z ≠ x then P z w else 0)) *
              survivalProbVec P x t w := by
        by_cases hz : z = x
        · simp [hz]
        · rw [survivalProbVec_of_ne P hz, pow_succ', Finset.mul_sum]
          simp only [Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm, ← sum_subtype_ne_eq x (fun w : X ↦
            (qsdProb hIrrSub z * (if z ≠ x then P z w else 0)) * survivalProbVec P x t w)
            (by simp)]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [hz, w.2, Finset.mul_sum, mul_assoc]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      have hcol (w : X) :
          ∑ z : X, (qsdProb hIrrSub z * (if z ≠ x then P z w else 0)) * survivalProbVec P x t w =
            perronEigenvalue P x * (qsdProb hIrrSub w * survivalProbVec P x t w) := by
        rw [← Finset.sum_mul]
        by_cases hw : w = x
        · simp [hw]
        · rw [qsdProb_left_eigen hIrrSub hw]; ring
      simp_rw [hcol, ← Finset.mul_sum]
    rw [hstep, ih, pow_succ']

/-- For irreducible $[P]_x$ and $z \ne x$, $\mathbb{P}_z(\tau_x > t) > 0$ for all $t \ge 0$. -/
theorem survivalProbVec_pos {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {x : X} (hIrrSub : (submatrixCompl P x).IsIrreducible) {z : X} (hz : z ≠ x) (t : ℕ) :
    0 < survivalProbVec P x t z := by
  have hSub := isRowSubstochastic_submatrixCompl hP x
  induction t generalizing z with
  | zero => simp [survivalProbVec_of_ne P hz, Matrix.one_apply]
  | succ t ih =>
    obtain ⟨w, hw⟩ :=
      ((Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hIrrSub.nonneg).mp
        hIrrSub).2 ⟨z, hz⟩
    rw [survivalProbVec_of_ne P hz, pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hSub.nonneg _ _) ((hSub.pow t).nonneg _ _))
      ⟨w, Finset.mem_univ w, ?_⟩
    rw [← Finset.mul_sum]
    have hih := ih w.2
    rw [survivalProbVec_of_ne P w.2] at hih
    exact mul_pos hw hih

/-- Survival-tail ratio limit $\lim_{t \to \infty} \lambda_x^{-t} \mathbb{P}_z(\tau_x > t) =
\gamma_x(z)$ for all $z \ne x$. -/
theorem tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec {P : Matrix X X ℝ} {x : X}
    (hPrim : (submatrixCompl P x).IsPrimitive) {z : X} (hz : z ≠ x) :
    Tendsto (fun t : ℕ ↦ (perronEigenvalue P x)⁻¹ ^ t * survivalProbVec P x t z)
      atTop (𝓝 (rightEigenvecNorm hPrim.isIrreducible z)) := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨⟨z, hz⟩⟩
  have hsum := tendsto_finsetSum Finset.univ fun y _ ↦
    tendsto_inv_perronEigenvalue_pow_mul_submatrixCompl_pow hPrim ⟨z, hz⟩ y
  have hfn : (fun t : ℕ ↦ ∑ y : {w : X // w ≠ x},
      (perronEigenvalue P x)⁻¹ ^ t * ((submatrixCompl P x) ^ t) ⟨z, hz⟩ y) =
      (fun t : ℕ ↦ (perronEigenvalue P x)⁻¹ ^ t * survivalProbVec P x t z) := by
    ext t; simp [hz, Finset.mul_sum]
  have hlim : ∑ y : {w : X // w ≠ x},
      rightEigenvecNorm hPrim.isIrreducible z * qsdProb hPrim.isIrreducible y.1 =
      rightEigenvecNorm hPrim.isIrreducible z := by
    rw [← Finset.mul_sum, sum_subtype_ne_eq x (qsdProb hPrim.isIrreducible)
      (qsdProb_self hPrim.isIrreducible), sum_qsdProb, mul_one]
  rwa [hfn, hlim] at hsum

/-- Asymptotic tail ratio for arbitrary measures $\alpha, \alpha'$ with
$\langle \gamma_x, \alpha \rangle > 0$:
$\lim_{t \to \infty} \frac{\mathbb{P}_{\alpha'}(\tau_x > t)}{\mathbb{P}_\alpha(\tau_x > t)} =
\frac{\langle \gamma_x, \alpha' \rangle}{\langle \gamma_x, \alpha \rangle}$. -/
theorem tendsto_survivalProb_div {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X} (hPrim : (submatrixCompl P x).IsPrimitive)
    {α α' : X → ℝ} (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hPrim.isIrreducible) :
    Tendsto (fun t : ℕ ↦ survivalProb P x α' t / survivalProb P x α t)
      atTop (𝓝 ((α' ⬝ᵥ rightEigenvecNorm hPrim.isIrreducible) /
        (α ⬝ᵥ rightEigenvecNorm hPrim.isIrreducible))) := by
  have _ := nonempty_compl_of_dot_pos hPrim.isIrreducible hα_pos
  have hlam_pos : 0 < perronEigenvalue P x :=
    (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hPrim.isIrreducible).1
  have hlim_vec (β : X → ℝ) :
      Tendsto (fun t : ℕ ↦ (perronEigenvalue P x)⁻¹ ^ t * survivalProb P x β t)
        atTop (𝓝 (β ⬝ᵥ rightEigenvecNorm hPrim.isIrreducible)) := by
    have h1 : Tendsto (fun t : ℕ ↦ ∑ z : X,
        β z * ((perronEigenvalue P x)⁻¹ ^ t * survivalProbVec P x t z))
        atTop (𝓝 (∑ z : X, β z * rightEigenvecNorm hPrim.isIrreducible z)) := by
      refine tendsto_finsetSum Finset.univ fun z _ ↦ ?_
      by_cases hz : z = x
      · subst hz; simp
      · exact (tendsto_inv_perronEigenvalue_pow_mul_survivalProbVec hPrim hz).const_mul (β z)
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [survivalProb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  refine ((hlim_vec α').div (hlim_vec α) hα_pos.ne').congr' (Eventually.of_forall fun t ↦ ?_)
  have hpow_ne : (perronEigenvalue P x)⁻¹ ^ t ≠ 0 := pow_ne_zero t (inv_ne_zero hlam_pos.ne')
  simp only [Pi.div_apply]; field_simp [hpow_ne]

/-- Pointwise asymptotic tail ratio $\lim_{t \to \infty} \frac{\mathbb{P}_y(\tau_x > t)}
{\mathbb{P}_z(\tau_x > t)} = \frac{\gamma_x(y)}{\gamma_x(z)}$ for $z \ne x$. -/
theorem tendsto_survivalProbVec_div {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X} (hPrim : (submatrixCompl P x).IsPrimitive)
    (y : X) {z : X} (hz : z ≠ x) :
    Tendsto (fun t : ℕ ↦ survivalProbVec P x t y / survivalProbVec P x t z)
      atTop (𝓝 (rightEigenvecNorm hPrim.isIrreducible y /
        rightEigenvecNorm hPrim.isIrreducible z)) := by
  have h := tendsto_survivalProb_div hP hIrr hPrim
    (α := Pi.single z 1) (α' := Pi.single y 1)
    (by simp [rightEigenvecNorm_pos hPrim.isIrreducible hz])
  have h1 (t : ℕ) : survivalProb P x (Pi.single y 1) t / survivalProb P x (Pi.single z 1) t =
      survivalProbVec P x t y / survivalProbVec P x t z := by
    simp [survivalProb, Pi.single_apply]
  simpa [h1] using h

end Survival

section DoobDefs

variable {X : Type*} [Fintype X]

/-- Stationary measure $\nu_x(y) := \gamma_x(y) \mu^\star_x(y)$ of Doob's $h$-transform. -/
@[expose] noncomputable def doobStationary {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : {w : X // w ≠ x}) : ℝ :=
  rightEigenvecNorm hIrrSub y.1 * qsdProb hIrrSub y.1

theorem doobStationary_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : {w : X // w ≠ x}) :
    doobStationary hIrrSub y = rightEigenvecNorm hIrrSub y.1 * qsdProb hIrrSub y.1 := rfl

theorem doobStationary_pos {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (y : {w : X // w ≠ x}) :
    0 < doobStationary hIrrSub y :=
  mul_pos (rightEigenvecNorm_pos hIrrSub y.2) (qsdProb_pos hIrrSub y.2)

/-- $h$-tilted initial measure $\tilde{\alpha}(y) := \frac{\alpha(y) \gamma_x(y)}
{\langle \alpha, \gamma_x \rangle}$ on $\mathcal{X} \setminus \{x\}$. -/
@[expose] noncomputable def doobTilt {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (α : X → ℝ) (y : {w : X // w ≠ x}) : ℝ :=
  (α y.1 * rightEigenvecNorm hIrrSub y.1) / (α ⬝ᵥ rightEigenvecNorm hIrrSub)

theorem doobTilt_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (α : X → ℝ) (y : {w : X // w ≠ x}) :
    doobTilt hIrrSub α y =
      (α y.1 * rightEigenvecNorm hIrrSub y.1) / (α ⬝ᵥ rightEigenvecNorm hIrrSub) := rfl

end DoobDefs

section Doob

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Doob's $h$-transform transition matrix $\widetilde{P}$ on $\mathcal{X} \setminus \{x\}$:
$\widetilde{P}(z, y) := \frac{\gamma_x(y)}{\gamma_x(z)} \frac{P(z, y)}{\lambda_x}$. -/
@[expose] noncomputable def doobMatrix {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    Matrix {y : X // y ≠ x} {y : X // y ≠ x} ℝ :=
  fun z y ↦
    (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
      (P z.1 y.1 / perronEigenvalue P x)

@[simp, grind =]
theorem doobMatrix_apply {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (z y : {w : X // w ≠ x}) :
    doobMatrix hIrrSub z y =
      (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
        (P z.1 y.1 / perronEigenvalue P x) := rfl

/-- $\nu_x$ is a probability distribution on $\mathcal{X} \setminus \{x\}$. -/
theorem isProbDist_doobStationary {P : Matrix X X ℝ} {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    IsProbDist (doobStationary hIrrSub) := by
  refine ⟨fun y ↦ (doobStationary_pos hIrrSub y).le, ?_⟩
  have hsub := sum_subtype_ne_eq x
    (fun w : X ↦ qsdProb hIrrSub w * rightEigenvecNorm hIrrSub w) (by simp)
  rw [← qsdProb_dot_rightEigenvecNorm hIrrSub, dotProduct, ← hsub]
  exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _

private lemma doobTilt_sum_eq_one {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z = 1 := by
  simp only [doobTilt, ← Finset.sum_div]
  rw [sum_subtype_ne_eq x (fun w : X ↦ α w * rightEigenvecNorm hIrrSub w) (by simp),
    ← dotProduct, div_self hα_pos.ne']

private lemma isProbDist_doobTilt {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    IsProbDist (doobTilt hIrrSub α) :=
  ⟨fun z ↦ div_nonneg (mul_nonneg (hα z.1) (rightEigenvecNorm_nonneg hIrrSub z.1)) hα_pos.le,
    doobTilt_sum_eq_one hIrrSub hα_pos⟩

private lemma doobMatrix_pow_apply_aux {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (hlam : perronEigenvalue P x ≠ 0)
    (t : ℕ) (z y : {w : X // w ≠ x}) :
    ((doobMatrix hIrrSub) ^ t) z y =
      (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
        (((submatrixCompl P x) ^ t) z y / (perronEigenvalue P x) ^ t) := by
  induction t generalizing z y with
  | zero =>
    by_cases hzy : z = y
    · subst hzy; simp [div_self (rightEigenvecNorm_pos hIrrSub z.2).ne']
    · simp [hzy]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    simp_rw [ih, doobMatrix_apply, submatrixCompl_apply]
    have hcongr : ∑ w : {u : X // u ≠ x},
        (rightEigenvecNorm hIrrSub w.1 / rightEigenvecNorm hIrrSub z.1) *
          (((submatrixCompl P x) ^ t) z w / perronEigenvalue P x ^ t) *
        ((rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub w.1) *
          (P w.1 y.1 / perronEigenvalue P x)) =
        ∑ w : {u : X // u ≠ x},
          (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
            (((submatrixCompl P x) ^ t) z w * P w.1 y.1 / perronEigenvalue P x ^ (t + 1)) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [pow_succ]; field_simp [(rightEigenvecNorm_pos hIrrSub w.2).ne', hlam]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_div]

/-- Exact formula for $t$-step powers of Doob's $h$-transform:
$\widetilde{P}^t(z, y) = \frac{\gamma_x(y)}{\gamma_x(z)} \frac{([P]_x)^t(z, y)}{\lambda_x^t}$. -/
theorem doobMatrix_pow_apply {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) (z y : {w : X // w ≠ x}) :
    ((doobMatrix hIrrSub) ^ t) z y =
      (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
        (((submatrixCompl P x) ^ t) z y / (perronEigenvalue P x) ^ t) := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
  exact doobMatrix_pow_apply_aux hIrrSub
    (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1.ne' t z y

/-- Doob's $h$-transform $\widetilde{P}$ is row-stochastic on $\mathcal{X} \setminus \{x\}$. -/
theorem doobMatrix_mem_rowStochastic {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    doobMatrix hIrrSub ∈ Matrix.rowStochastic ℝ {y : X // y ≠ x} := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun z y ↦ ?_, fun z ↦ ?_⟩
  · have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
    have hlam : 0 < perronEigenvalue P x :=
      (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1
    exact mul_nonneg (div_nonneg (rightEigenvecNorm_nonneg hIrrSub y.1)
      (rightEigenvecNorm_nonneg hIrrSub z.1))
      (div_nonneg (Matrix.nonneg_of_mem_rowStochastic hP) hlam.le)
  · have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
    have hlam : 0 < perronEigenvalue P x :=
      (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1
    have heig' : ∑ w : {u : X // u ≠ x}, P z.1 w.1 * rightEigenvecNorm hIrrSub w.1 =
        perronEigenvalue P x * rightEigenvecNorm hIrrSub z.1 := by
      rw [← rightEigenvecNorm_right_eigen hIrrSub z.2, ← sum_subtype_ne_eq x
        (fun w : X ↦ (if w ≠ x then P z.1 w else 0) * rightEigenvecNorm hIrrSub w) (by simp)]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
    have hsum_eq : ∑ y : {u : X // u ≠ x}, doobMatrix hIrrSub z y =
        (∑ y : {u : X // u ≠ x}, P z.1 y.1 * rightEigenvecNorm hIrrSub y.1) /
          (rightEigenvecNorm hIrrSub z.1 * perronEigenvalue P x) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ by simp only [doobMatrix_apply]; ring
    rw [hsum_eq, heig', mul_comm (perronEigenvalue P x)]
    exact div_self (mul_ne_zero (rightEigenvecNorm_pos hIrrSub z.2).ne' hlam.ne')

/-- Primitivity of Doob's $h$-transform $\widetilde{P}$ on $\mathcal{X} \setminus \{x\}$ when
$[P]_x$ is primitive. -/
theorem doobMatrix_isPrimitive {P : Matrix X X ℝ} {x : X}
    (hPrim : (submatrixCompl P x).IsPrimitive) :
    (doobMatrix hPrim.isIrreducible).IsPrimitive := by
  refine ⟨fun z y ↦ ?_, ?_⟩
  · have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
    have hlam : 0 < perronEigenvalue P x :=
      Matrix.perronRoot_pos_of_isIrreducible hPrim.isIrreducible
    rw [doobMatrix_apply]
    exact mul_nonneg (div_nonneg (rightEigenvecNorm_nonneg hPrim.isIrreducible y.1)
      (rightEigenvecNorm_nonneg hPrim.isIrreducible z.1))
      (div_nonneg (hPrim.nonneg z y) hlam.le)
  · obtain ⟨k, hk_pos, hk⟩ := hPrim.exists_pos_pow
    refine ⟨k, hk_pos, fun z y ↦ ?_⟩
    have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
    have hlam : 0 < perronEigenvalue P x :=
      Matrix.perronRoot_pos_of_isIrreducible hPrim.isIrreducible
    rw [doobMatrix_pow_apply_aux hPrim.isIrreducible hlam.ne' k z y]
    exact mul_pos (div_pos (rightEigenvecNorm_pos hPrim.isIrreducible y.2)
      (rightEigenvecNorm_pos hPrim.isIrreducible z.2)) (div_pos (hk z y) (pow_pos hlam k))

/-- Stationarity $\nu_x \widetilde{P} = \nu_x$ on $\mathcal{X} \setminus \{x\}$. -/
theorem doobStationary_vecMul_doobMatrix {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    doobStationary hIrrSub ᵥ* doobMatrix hIrrSub = doobStationary hIrrSub := by
  ext y
  have _ : Nonempty {w : X // w ≠ x} := ⟨y⟩
  have hlam : perronEigenvalue P x ≠ 0 :=
    (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1.ne'
  simp only [Matrix.vecMul, dotProduct, doobStationary, doobMatrix_apply]
  have heig' : ∑ w : {u : X // u ≠ x}, qsdProb hIrrSub w.1 * P w.1 y.1 =
      perronEigenvalue P x * qsdProb hIrrSub y.1 := by
    rw [← qsdProb_left_eigen hIrrSub y.2, ← sum_subtype_ne_eq x
      (fun w : X ↦ qsdProb hIrrSub w * (if w ≠ x then P w y.1 else 0)) (by simp)]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
  have hfact : ∑ z : {u : X // u ≠ x},
      rightEigenvecNorm hIrrSub z.1 * qsdProb hIrrSub z.1 *
        ((rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
          (P z.1 y.1 / perronEigenvalue P x)) =
      (rightEigenvecNorm hIrrSub y.1 / perronEigenvalue P x) *
        ∑ z : {u : X // u ≠ x}, qsdProb hIrrSub z.1 * P z.1 y.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      field_simp [(rightEigenvecNorm_pos hIrrSub z.2).ne', hlam]
  rw [hfact, heig']; field_simp [hlam]

/-- Pointwise separation discrepancy $\tilde{s}^z(t, y) :=
1 - \frac{\widetilde{P}^t(z, y)}{\nu_x(y)}$ for Doob's $h$-transform. -/
@[expose] noncomputable def doobSepPoint {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) (z y : {w : X // w ≠ x}) : ℝ :=
  1 - ((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y

theorem doobSepPoint_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) (z y : {w : X // w ≠ x}) :
    doobSepPoint hIrrSub t z y =
      1 - ((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y := rfl

/-- Maximum separation distance $\tilde{s}(t) := \sup_{z, y \ne x} \tilde{s}^z(t, y)$. -/
@[expose] noncomputable def doobSepMax {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) : ℝ :=
  @dite ℝ (Nonempty {w : X // w ≠ x}) (Classical.propDecidable _)
    (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun p : {w : X // w ≠ x} × {w : X // w ≠ x} ↦ doobSepPoint hIrrSub t p.1 p.2))
    (fun _ ↦ 0)

theorem doobSepMax_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) :
    doobSepMax hIrrSub t =
      @dite ℝ (Nonempty {w : X // w ≠ x}) (Classical.propDecidable _)
        (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun p : {w : X // w ≠ x} × {w : X // w ≠ x} ↦ doobSepPoint hIrrSub t p.1 p.2))
        (fun _ ↦ 0) := rfl

@[simp]
theorem doobSepMax_eq_sup' {P : Matrix X X ℝ} {x : X} [hne : Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) :
    doobSepMax hIrrSub t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : {w : X // w ≠ x} × {w : X // w ≠ x} ↦ doobSepPoint hIrrSub t p.1 p.2) := by
  rw [doobSepMax]; simp only [hne, ↓reduceDIte]

private lemma doobSepMax_eq_zero_of_not_nonempty {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (hne : ¬ Nonempty {w : X // w ≠ x})
    (t : ℕ) : doobSepMax hIrrSub t = 0 := by
  rw [doobSepMax]; simp only [hne, ↓reduceDIte]

private lemma one_sub_doobSepMax_mul_doobStationary_le {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) (z y : {w : X // w ≠ x}) :
    (1 - doobSepMax hIrrSub t) * doobStationary hIrrSub y ≤ ((doobMatrix hIrrSub) ^ t) z y := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨z⟩
  have h1 := Finset.le_sup' (fun p : {w : X // w ≠ x} × {w : X // w ≠ x} ↦
    doobSepPoint hIrrSub t p.1 p.2) (Finset.mem_univ (z, y))
  rw [doobSepPoint_def, ← doobSepMax_eq_sup'] at h1
  exact (le_div_iff₀ (doobStationary_pos hIrrSub y)).mp (by linarith)

/-- Nonnegativity of maximum Doob separation distance $\tilde{s}(t) \ge 0$ (Eq. (1.9)). -/
theorem doobSepMax_nonneg {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) :
    0 ≤ doobSepMax hIrrSub t := by
  by_cases hne : Nonempty {w : X // w ≠ x}
  · have _ := hne
    obtain ⟨z₀⟩ := hne
    have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
    by_contra hlt
    push Not at hlt
    have hall : ∀ y : {w : X // w ≠ x},
        doobStationary hIrrSub y < ((doobMatrix hIrrSub) ^ t) z₀ y := fun y ↦ by
      have hle := one_sub_doobSepMax_mul_doobStationary_le hIrrSub t z₀ y
      have hpos := doobStationary_pos hIrrSub y
      nlinarith
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hall y
    rw [(isProbDist_doobStationary hIrrSub).sum_eq_one,
      Matrix.sum_row_of_mem_rowStochastic (pow_mem hSto t) z₀] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  · rw [doobSepMax_eq_zero_of_not_nonempty hIrrSub hne]

/-- Upper bound $\tilde{s}(t) \le 1$ on maximum Doob separation distance (Eq. (1.9)). -/
theorem doobSepMax_le_one {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t : ℕ) :
    doobSepMax hIrrSub t ≤ 1 := by
  by_cases hne : Nonempty {w : X // w ≠ x}
  · have _ := hne
    have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
    simp only [doobSepMax_eq_sup']
    refine Finset.sup'_le _ _ fun ⟨z, y⟩ _ ↦ ?_
    simp only [doobSepPoint]
    have hdiv : 0 ≤ ((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y :=
      div_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hSto t))
        (doobStationary_pos hIrrSub y).le
    linarith
  · rw [doobSepMax_eq_zero_of_not_nonempty hIrrSub hne]; exact zero_le_one

/-- Tilted separation distance $\tilde{s}^{\tilde{\alpha}}(t) :=
\sup_{y \ne x} \sum_{z \ne x} \tilde{\alpha}(z) \tilde{s}^z(t, y)$. -/
@[expose] noncomputable def doobSepTilt {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (α : X → ℝ) (t : ℕ) : ℝ :=
  @dite ℝ (Nonempty {w : X // w ≠ x}) (Classical.propDecidable _)
    (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y : {w : X // w ≠ x} ↦
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y))
    (fun _ ↦ 0)

theorem doobSepTilt_def {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (α : X → ℝ) (t : ℕ) :
    doobSepTilt hIrrSub α t =
      @dite ℝ (Nonempty {w : X // w ≠ x}) (Classical.propDecidable _)
        (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun y : {w : X // w ≠ x} ↦
            ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y))
        (fun _ ↦ 0) := rfl

@[simp]
theorem doobSepTilt_eq_sup' {P : Matrix X X ℝ} {x : X} [hne : Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (α : X → ℝ) (t : ℕ) :
    doobSepTilt hIrrSub α t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : {w : X // w ≠ x} ↦
          ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y) := by
  rw [doobSepTilt]; simp only [hne, ↓reduceDIte]

private lemma sum_doobTilt_mul_doobSepPoint {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) (y : {w : X // w ≠ x}) :
    ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y =
      1 - (∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y) /
        doobStationary hIrrSub y := by
  simp only [doobSepPoint, mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc,
    Finset.sum_div]
  rw [doobTilt_sum_eq_one hIrrSub hα_pos]

private lemma one_sub_doobSepTilt_mul_doobStationary_le {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) (y : {w : X // w ≠ x}) :
    (1 - doobSepTilt hIrrSub α t) * doobStationary hIrrSub y ≤
      ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨y⟩
  have h1 := Finset.le_sup' (fun u : {w : X // w ≠ x} ↦
    ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z u) (Finset.mem_univ y)
  rw [sum_doobTilt_mul_doobSepPoint hIrrSub hα_pos, ← doobSepTilt_eq_sup'] at h1
  exact (le_div_iff₀ (doobStationary_pos hIrrSub y)).mp (by linarith)

/-- Nonnegativity of tilted Doob separation distance $\tilde{s}^{\tilde{\alpha}}(t) \ge 0$. -/
theorem doobSepTilt_nonneg {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    0 ≤ doobSepTilt hIrrSub α t := by
  have _ := nonempty_compl_of_dot_pos hIrrSub hα_pos
  have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
  have hTilt := isProbDist_doobTilt hIrrSub hα hα_pos
  by_contra hlt
  push Not at hlt
  have hall : ∀ y : {w : X // w ≠ x},
      doobStationary hIrrSub y <
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y := fun y ↦ by
    have hle := one_sub_doobSepTilt_mul_doobStationary_le hIrrSub hα_pos t y
    have hpos := doobStationary_pos hIrrSub y
    nlinarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hall y
  have hrhs : ∑ y : {w : X // w ≠ x}, ∑ z : {w : X // w ≠ x},
      doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (pow_mem hSto t), mul_one]
    exact hTilt.sum_eq_one
  rw [(isProbDist_doobStationary hIrrSub).sum_eq_one, hrhs] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- Upper bound $\tilde{s}^{\tilde{\alpha}}(t) \le 1$ for nonnegative $\alpha$. -/
theorem doobSepTilt_le_one {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    doobSepTilt hIrrSub α t ≤ 1 := by
  have _ := nonempty_compl_of_dot_pos hIrrSub hα_pos
  have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
  have hTilt := isProbDist_doobTilt hIrrSub hα hα_pos
  simp only [doobSepTilt_eq_sup']
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  calc ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y
      ≤ ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * 1 := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hTilt.nonneg z)
        simp only [doobSepPoint]
        have hdiv : 0 ≤ ((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y :=
          div_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hSto t))
            (doobStationary_pos hIrrSub y).le
        linarith
    _ = 1 := by simp only [mul_one, hTilt.sum_eq_one]

/-- Monotonicity of tilted Doob separation distance: $t \mapsto \tilde{s}^{\tilde{\alpha}}(t)$
is nonincreasing. -/
theorem doobSepTilt_antitone {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    Antitone (doobSepTilt hIrrSub α) := by
  have _ := nonempty_compl_of_dot_pos hIrrSub hα_pos
  have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
  have hStat := doobStationary_vecMul_doobMatrix hP hIrr hIrrSub
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hle (y : {w : X // w ≠ x}) :
      ∑ z : {u : X // u ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub (t + 1) z y ≤
        doobSepTilt hIrrSub α t := by
    have hstep : (1 - doobSepTilt hIrrSub α t) * doobStationary hIrrSub y ≤
        ∑ z : {u : X // u ≠ x},
          doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ (t + 1)) z y := by
      calc (1 - doobSepTilt hIrrSub α t) * doobStationary hIrrSub y
          = (1 - doobSepTilt hIrrSub α t) *
              ∑ w : {u : X // u ≠ x}, doobStationary hIrrSub w * doobMatrix hIrrSub w y := by
            rw [← congrFun hStat y]; rfl
        _ = ∑ w : {u : X // u ≠ x}, ((1 - doobSepTilt hIrrSub α t) *
              doobStationary hIrrSub w) * doobMatrix hIrrSub w y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
        _ ≤ ∑ w : {u : X // u ≠ x},
              (∑ z : {u : X // u ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z w) *
                doobMatrix hIrrSub w y :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
              (one_sub_doobSepTilt_mul_doobStationary_le hIrrSub hα_pos t w)
              (Matrix.nonneg_of_mem_rowStochastic hSto)
        _ = ∑ z : {u : X // u ≠ x},
              doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ (t + 1)) z y := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]
    have hdiv := (le_div_iff₀ (doobStationary_pos hIrrSub y)).mpr hstep
    rw [sum_doobTilt_mul_doobSepPoint hIrrSub hα_pos]; linarith
  rw [doobSepTilt_eq_sup']
  exact Finset.sup'_le _ _ fun y _ ↦ hle y

/-- Pointwise sub-Markovian lower bound from tilted Doob separation distance:
$(1 - \tilde{s}^{\tilde{\alpha}}(t)) \lambda_x^t \langle \alpha, \gamma_x \rangle
\mu^\star_x(y) \le \sum_{z \ne x} \alpha(z) ([P]_x)^t(z, y)$ for all $y \ne x$. -/
theorem doobSepTilt_fundamental_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) (y : {w : X // w ≠ x}) :
    (1 - doobSepTilt hIrrSub α t) * (perronEigenvalue P x) ^ t *
      (α ⬝ᵥ rightEigenvecNorm hIrrSub) * qsdProb hIrrSub y.1 ≤
      ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨y⟩
  have hlam : 0 < perronEigenvalue P x :=
    (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1
  have h2 := one_sub_doobSepTilt_mul_doobStationary_le hIrrSub hα_pos t y
  have hrhs : ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y =
      (rightEigenvecNorm hIrrSub y.1 /
          ((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub))) *
        ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [doobTilt_def, doobMatrix_pow_apply hP hIrr hIrrSub t z y]
      field_simp [(rightEigenvecNorm_pos hIrrSub z.2).ne', (pow_pos hlam t).ne', hα_pos.ne']
  rw [doobStationary_def, hrhs] at h2
  have hden_pos : 0 < (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) :=
    mul_pos (pow_pos hlam t) hα_pos
  have h3 : (1 - doobSepTilt hIrrSub α t) * (rightEigenvecNorm hIrrSub y.1 * qsdProb hIrrSub y.1) *
      ((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub)) ≤
      rightEigenvecNorm hIrrSub y.1 *
        ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    refine (mul_le_mul_of_nonneg_right h2 hden_pos.le).trans_eq ?_
    field_simp [hden_pos.ne']
  exact le_of_mul_le_mul_left (by linarith) (rightEigenvecNorm_pos hIrrSub y.2)

/-- Submultiplicativity of Doob separation distance $\tilde{s}(t + u) \le \tilde{s}(t) \tilde{s}(u)$
(Levin–Peres Lemma 4.11). -/
theorem doobSepMax_add_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (t u : ℕ) :
    doobSepMax hIrrSub (t + u) ≤ doobSepMax hIrrSub t * doobSepMax hIrrSub u := by
  by_cases hne : Nonempty {w : X // w ≠ x}
  · have _ := hne
    have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
    have hStat := doobStationary_vecMul_doobMatrix hP hIrr hIrrSub
    have hStatPow : doobStationary hIrrSub ᵥ* (doobMatrix hIrrSub) ^ u =
      doobStationary hIrrSub := by
      induction u with | zero => simp | succ u ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih,
        hStat]
    set st := doobSepMax hIrrSub t
    set su := doobSepMax hIrrSub u
    have hle_pair (z y : {v : X // v ≠ x}) : doobSepPoint hIrrSub (t + u) z y ≤ st * su := by
      have hprod_sum : 0 ≤ ((doobMatrix hIrrSub) ^ (t + u)) z y -
          (1 - st * su) * doobStationary hIrrSub y := by
        have hnn : 0 ≤ ∑ w : {v : X // v ≠ x},
            (((doobMatrix hIrrSub) ^ t) z w - (1 - st) * doobStationary hIrrSub w) *
              (((doobMatrix hIrrSub) ^ u) w y - (1 - su) * doobStationary hIrrSub y) :=
          Finset.sum_nonneg fun w _ ↦ mul_nonneg
            (sub_nonneg.mpr (one_sub_doobSepMax_mul_doobStationary_le hIrrSub t z w))
            (sub_nonneg.mpr (one_sub_doobSepMax_mul_doobStationary_le hIrrSub u w y))
        refine hnn.trans_eq ?_
        have hterm (w : {v : X // v ≠ x}) :
            (((doobMatrix hIrrSub) ^ t) z w - (1 - st) * doobStationary hIrrSub w) *
              (((doobMatrix hIrrSub) ^ u) w y - (1 - su) * doobStationary hIrrSub y) =
            ((doobMatrix hIrrSub) ^ t) z w * ((doobMatrix hIrrSub) ^ u) w y -
              (1 - st) * (doobStationary hIrrSub w * ((doobMatrix hIrrSub) ^ u) w y) -
              (1 - su) * doobStationary hIrrSub y * ((doobMatrix hIrrSub) ^ t) z w +
              (1 - st) * (1 - su) * doobStationary hIrrSub y * doobStationary hIrrSub w := by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← Matrix.mul_apply, ← pow_add,
          show ∑ w : {v : X // v ≠ x}, doobStationary hIrrSub w * ((doobMatrix hIrrSub) ^ u) w y =
            doobStationary hIrrSub y from congrFun hStatPow y,
          Matrix.sum_row_of_mem_rowStochastic (pow_mem hSto t) z,
          (isProbDist_doobStationary hIrrSub).sum_eq_one]
        ring
      rw [doobSepPoint_def]
      linarith [(le_div_iff₀ (doobStationary_pos hIrrSub y)).mpr
        (by linarith : (1 - st * su) * doobStationary hIrrSub y ≤
          ((doobMatrix hIrrSub) ^ (t + u)) z y)]
    rw [doobSepMax_eq_sup']
    exact Finset.sup'_le _ _ fun ⟨z, y⟩ _ ↦ hle_pair z y
  · simp only [doobSepMax_eq_zero_of_not_nonempty hIrrSub hne]; norm_num

/-- Exact representation of $\mathbb{P}_\alpha(\tau_x > t)$ via Doob separation distance
(Eq. (1.17), `\label{ubrozzo}`):
$\mathbb{P}_\alpha(\tau_x > t) = \lambda_x^t \langle \alpha, \gamma_x \rangle
\bigl(1 - \sum_{y \ne x} \mu^\star_x(y) \tilde{s}^{\tilde{\alpha}}(t, y)\bigr)$. -/
theorem survivalProb_eq_doob {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    survivalProb P x α t =
      (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
        (1 - ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 *
          ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y) := by
  have _ := nonempty_compl_of_dot_pos hIrrSub hα_pos
  have hlam : perronEigenvalue P x ≠ 0 :=
    (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1.ne'
  have htilde_sum := doobTilt_sum_eq_one hIrrSub hα_pos
  have hq_sum : ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 = 1 := by
    rw [sum_subtype_ne_eq x (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb]
  have hinner :
      1 - ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 *
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y =
      ∑ y : {w : X // w ≠ x}, ∑ z : {w : X // w ≠ x},
        doobTilt hIrrSub α z * qsdProb hIrrSub y.1 *
          (((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y) := by
    have hsplit (y : {w : X // w ≠ x}) : qsdProb hIrrSub y.1 *
          ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y =
        qsdProb hIrrSub y.1 - ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * qsdProb hIrrSub y.1 *
            (((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y) := by
      simp only [doobSepPoint, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, htilde_sum, mul_one]
      congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, hq_sum]; ring
  rw [hinner]
  simp only [doobTilt, doobStationary, doobMatrix_pow_apply hP hIrr hIrrSub]
  have hlhs : survivalProb P x α t =
      ∑ z : {w : X // w ≠ x}, ∑ y : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    simp only [survivalProb]
    rw [← sum_subtype_ne_eq x (fun w : X ↦ α w * survivalProbVec P x t w) (by simp)]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [survivalProbVec_of_ne P z.2, Finset.mul_sum]
  rw [hlhs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    field_simp [hα_pos.ne', (rightEigenvecNorm_pos hIrrSub z.2).ne',
      (rightEigenvecNorm_pos hIrrSub y.2).ne', (qsdProb_pos hIrrSub y.2).ne', pow_ne_zero t hlam]

/-- Two-sided avoidance bounds in terms of the tilted Doob separation distance
$\tilde{s}^{\tilde{\alpha}}(t)$ (Eq. (1.19), `\label{eq:bounds}`,
`fvtl_arxiv_26012021.tex:784`). -/
theorem survivalProb_bounds {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
        (1 - doobSepTilt hIrrSub α t) ≤
      survivalProb P x α t ∧
    survivalProb P x α t ≤
      (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
        (1 + doobSepTilt hIrrSub α t *
          ((Finset.univ.inf' Finset.univ_nonempty
            (fun y : {w : X // w ≠ x} ↦ rightEigenvecNorm hIrrSub y.1))⁻¹ - 1)) := by
  have hSto := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
  have hlam_pos := (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1
  have hpref_nonneg := mul_nonneg (pow_nonneg hlam_pos.le t) hα_pos.le
  have hq_sum : ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 = 1 := by
    rw [sum_subtype_ne_eq x (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb]
  have htilde_sum := doobTilt_sum_eq_one hIrrSub hα_pos
  rw [survivalProb_eq_doob hP hIrr hIrrSub hα_pos t]
  simp only [doobSepTilt_eq_sup']
  set st := Finset.univ.sup' Finset.univ_nonempty
    (fun u : {w : X // w ≠ x} ↦
      ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z u)
  have hle_st (y : {w : X // w ≠ x}) :
      ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y ≤ st :=
    Finset.le_sup' (fun u : {w : X // w ≠ x} ↦
      ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z u) (Finset.mem_univ y)
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
    have hle : ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 *
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y ≤ st :=
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hle_st y)
        (qsdProb_nonneg hIrrSub y.1)).trans_eq (by rw [← Finset.sum_mul, hq_sum, one_mul])
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
    set gmin := Finset.univ.inf' Finset.univ_nonempty
      (fun y : {w : X // w ≠ x} ↦ rightEigenvecNorm hIrrSub y.1)
    have hgmin_pos : 0 < gmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun y _ ↦ rightEigenvecNorm_pos hIrrSub y.2
    have hzero : ∑ y : {w : X // w ≠ x}, doobStationary hIrrSub y *
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y = 0 := by
      simp only [doobSepPoint, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
      have hsum1 : ∑ y : {w : X // w ≠ x}, ∑ z : {w : X // w ≠ x},
          doobStationary hIrrSub y * doobTilt hIrrSub α z = 1 := by
        simp_rw [← Finset.mul_sum, htilde_sum, mul_one,
          (isProbDist_doobStationary hIrrSub).sum_eq_one]
      have hsum2 : ∑ y : {w : X // w ≠ x}, ∑ z : {w : X // w ≠ x},
          doobStationary hIrrSub y * (doobTilt hIrrSub α z *
            (((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y)) = 1 := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans htilde_sum
        have h2 (y : {w : X // w ≠ x}) : doobStationary hIrrSub y * (doobTilt hIrrSub α z *
              (((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y)) =
            doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y := by
          field_simp [(doobStationary_pos hIrrSub y).ne']
        simp_rw [h2, ← Finset.mul_sum,
          Matrix.sum_row_of_mem_rowStochastic (pow_mem hSto t) z, mul_one]
      rw [hsum1, hsum2, sub_self]
    have hsum_q : st - ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 *
        ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y ≤ st / gmin := by
      calc _ = ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 *
            (st - ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
        _ ≤ ∑ y : {w : X // w ≠ x}, (doobStationary hIrrSub y / gmin) *
            (st - ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y) := by
            refine Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hle_st y))
            rw [le_div_iff₀ hgmin_pos, doobStationary]
            exact (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ y))
              (qsdProb_nonneg hIrrSub y.1)).trans_eq (mul_comm _ _)
        _ = (∑ y : {w : X // w ≠ x}, doobStationary hIrrSub y *
            (st - ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y)) /
            gmin := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = st / gmin := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              (isProbDist_doobStationary hIrrSub).sum_eq_one, one_mul, hzero, sub_zero]
    have hgoal : st / gmin - st = st * (gmin⁻¹ - 1) := by ring
    linarith

end Doob

end SurvivalAndDoob

end Papers.arxiv_2101_10748
