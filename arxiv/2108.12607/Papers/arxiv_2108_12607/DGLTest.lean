module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hüseyin Afşer, "Statistical Classification
   via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds", arXiv:2108.12607 (v1),
   https://arxiv.org/abs/2108.12607, DOI: https://doi.org/10.1109/LSP.2021.3119230. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12607.StatisticalDistances

import Mathlib.Probability.Moments.SubGaussian

/-!
# Yatracos Sets, DGL Test Rule, and Non-Asymptotic Error Bounds (`arXiv:2108.12607v1`)

This module formalizes Sections II-B and II-C of Hüseyin Afşer, *Statistical Classification via
Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds* (`arXiv:2108.12607v1`):

1. **Yatracos sets and empirical subset frequencies (`\eqref{eq:DGL_test_rule}`)**:
   - Strictly ordered pairs `strictPairs M` with `2 * (strictPairs M).card + M = M * M`.
   - Deterministic sequence frequency `empiricalSubsetFreqSeq`, random-variable frequency
     `empiricalSubsetFreq`, Yatracos threshold sets `yatracosSet T i j`, and Yatracos class
     `yatracosClass T` with `2 * |(yatracosClass T)| ≤ M * (M - 1)` and
     `|(yatracosClass T)| ≤ (M - 1)^2`.
2. **DGL test statistic, canonical decision rule, and robustness (`\eqref{eq:DGL_robustnes}`)**:
   - Deterministic `dglStatSeq` and canonical smallest-index minimizer `dglDecisionSeq`, together
     with random-variable wrappers `dglStat` and `dglDecision`, `IsDGLAccepted`,
     `IsDGLRobustAt`, `IsDGLRobust`, and deterministic Yatracos separation
     `exists_mem_yatracosClass_ge_half_delta_of_dglStat_le`.
   - Finite-sample factorization measurability lemma `measurableSet_comp_pi`.
3. **Two-sided subset Hoeffding inequality and DGL error bounds (`\eqref{eq:dgl_bound}`)**:
   - One- and two-sided empirical subset Hoeffding bounds
     (`measureReal_empiricalSubsetFreq_sub_ge_le`,
     `measureReal_abs_empiricalSubsetFreq_sub_ge_le`).
   - Single-hypothesis DGL error bounds (`dgl_error_prob_hypothesis_le`,
     `dglDecision_error_prob_hypothesis_le`, `dgl_error_prob_hypothesis_le_mul_M`), uniform
     sum bound (`dgl_error_prob_le`), and Bayesian prior-averaged DGL bound
     (`dgl_bayesian_error_prob_le`).

## Main declarations

- `Papers.arxiv_2108_12607.strictPairs`, `Papers.arxiv_2108_12607.empiricalSubsetFreqSeq`,
  `Papers.arxiv_2108_12607.empiricalSubsetFreq`, `Papers.arxiv_2108_12607.yatracosSet`,
  `Papers.arxiv_2108_12607.yatracosClass`,
  `Papers.arxiv_2108_12607.card_yatracosClass_le_sub_one_sq`
- `Papers.arxiv_2108_12607.dglStatSeq`, `Papers.arxiv_2108_12607.dglStat`,
  `Papers.arxiv_2108_12607.IsDGLAccepted`, `Papers.arxiv_2108_12607.dglDecisionSeq`,
  `Papers.arxiv_2108_12607.dglDecision`, `Papers.arxiv_2108_12607.IsDGLRobustAt`,
  `Papers.arxiv_2108_12607.IsDGLRobust`, `Papers.arxiv_2108_12607.measurableSet_comp_pi`
- `Papers.arxiv_2108_12607.dgl_error_prob_hypothesis_le`,
  `Papers.arxiv_2108_12607.dglDecision_error_prob_hypothesis_le`,
  `Papers.arxiv_2108_12607.dgl_error_prob_hypothesis_le_mul_M`,
  `Papers.arxiv_2108_12607.dgl_error_prob_le`,
  `Papers.arxiv_2108_12607.dgl_bayesian_error_prob_le`

## Source correspondence

- Section II-B and Section II-C (`\eqref{eq:DGL_robustnes}`, `\eqref{eq:DGL_test_rule}`,
  `\eqref{eq:dgl_bound}`) in `Afser2020.tex`.

## Formalization Notes

- Minor LaTeX notation typo at `Afser2020.tex:171`: `\eqref{eq:DGL_test_rule}` prints
  `\max_{A \in \mathcal{A}} \sum_A |T_i - \mu_n(A)|` instead of
  `\max_{A \in \mathcal{A}} |T_i(A) - \mu_n(A)|` (logged in `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Yatracos Sets, Strictly Ordered Pairs, and DGL Decision Rule -/

section DGLRule

variable {M n : ℕ} {X : Type*}

/-- The set of strictly ordered hypothesis pairs
$\{(i, j) \in \mathrm{Fin}\,M \times \mathrm{Fin}\,M \mid i < j\}$. -/
def strictPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2)

/-- Unfolding formula for `strictPairs`. -/
lemma strictPairs_def (M : ℕ) :
    strictPairs M = Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 < p.2) := by
  unfold strictPairs; rfl

/-- For $M \ge 2$, the set `strictPairs M` of strictly ordered pairs is nonempty. -/
lemma strictPairs_nonempty (hM : 2 ≤ M) : (strictPairs M).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [strictPairs_def]

/-- Membership characterization for `strictPairs M`. -/
@[simp, grind =]
lemma mem_strictPairs_iff {p : Fin M × Fin M} :
    p ∈ strictPairs M ↔ p.1 < p.2 := by
  simp [strictPairs_def]

/-- Exact cardinality identity $2 |\{(i, j) \mid i < j\}| + M = M^2$. -/
lemma two_mul_card_strictPairs_add_eq (M : ℕ) :
    2 * (strictPairs M).card + M = M * M := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M × Fin M))) (p := fun p : Fin M × Fin M ↦ p.1 = p.2)
  have hdiag :
      (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 = p.2)).card = M := by
    have heq :
        Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin M ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.injEq i i j j).mp h |>.1),
      Finset.card_univ, Fintype.card_fin]
  have hoff :
      Finset.univ.filter (fun p : Fin M × Fin M ↦ ¬ p.1 = p.2) = offDiagPairs M := by
    ext ⟨i, j⟩
    simp [mem_offDiagPairs_iff]
  rw [hdiag, hoff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
  have hpart2 := Finset.card_filter_add_card_filter_not
    (s := offDiagPairs M) (p := fun p : Fin M × Fin M ↦ p.1 < p.2)
  have hlt :
      (offDiagPairs M).filter (fun p : Fin M × Fin M ↦ p.1 < p.2) = strictPairs M := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_offDiagPairs_iff, mem_strictPairs_iff,
      and_iff_right_iff_imp]
    exact ne_of_lt
  have hgt :
      (offDiagPairs M).filter (fun p : Fin M × Fin M ↦ ¬ p.1 < p.2) =
        (strictPairs M).image Prod.swap := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_offDiagPairs_iff, mem_strictPairs_iff, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hnotlt⟩
      exact ⟨j, i, lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨(ne_of_lt hab).symm, not_lt.mpr (le_of_lt hab)⟩
  have hcard_swap :
      ((strictPairs M).image Prod.swap).card = (strictPairs M).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  rw [hlt, hgt, hcard_swap] at hpart2
  omega

/-- Over $\mathbb{R}$, the number of strictly ordered pairs satisfies
$2 |\{(i, j) \mid i < j\}| = M (M - 1)$. -/
lemma two_mul_card_strictPairs_cast (M : ℕ) :
    2 * ((strictPairs M).card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
  have h := congr_arg (Nat.cast : ℕ → ℝ) (two_mul_card_strictPairs_add_eq M)
  push_cast at h
  linarith

/-- Deterministic empirical subset frequency $\mu_n(A) = \frac{1}{n} \sum_{k=1}^n I_{x_k \in A}$
of a concrete test sequence $x : \mathrm{Fin}\,n \to X$ on a finite subset $A \subseteq X$. -/
def empiricalSubsetFreqSeq (x : Fin n → X) (A : Finset X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, by classical exact if x k ∈ A then (1 : ℝ) else 0

/-- Unfolding formula for `empiricalSubsetFreqSeq`. -/
lemma empiricalSubsetFreqSeq_def [DecidableEq X] (x : Fin n → X) (A : Finset X) :
    empiricalSubsetFreqSeq x A = (n : ℝ)⁻¹ * ∑ k : Fin n, if x k ∈ A then (1 : ℝ) else 0 := by
  unfold empiricalSubsetFreqSeq
  congr 2 with k
  split_ifs <;> rfl

/-- Empirical subset frequency $\mu_n(A) = \frac{1}{n} \sum_{k=1}^n I_{X_k(\omega) \in A} =
\sum_{a \in A} \hat{\mu}_n(a)$ of a random test sequence $X : \mathrm{Fin}\,n \to \Omega \to X$
at outcome $\omega \in \Omega$. -/
def empiricalSubsetFreq {Ω : Type*} [DecidableEq X]
    (X_seq : Fin n → Ω → X) (ω : Ω) (A : Finset X) : ℝ :=
  subsetMass (empiricalFreq X_seq ω) A

/-- Unfolding formula for `empiricalSubsetFreq`. -/
lemma empiricalSubsetFreq_def {Ω : Type*} [DecidableEq X]
    (X_seq : Fin n → Ω → X) (ω : Ω) (A : Finset X) :
    empiricalSubsetFreq X_seq ω A = subsetMass (empiricalFreq X_seq ω) A := by
  unfold empiricalSubsetFreq; rfl

/-- Sample-average indicator representation
$\mu_n(A) = n^{-1} \sum_{k=1}^n I_{x_k \in A}$ of `empiricalSubsetFreq`. -/
lemma empiricalSubsetFreq_eq_inv_mul_sum_ite {Ω : Type*} [DecidableEq X]
    (X_seq : Fin n → Ω → X) (ω : Ω) (A : Finset X) :
    empiricalSubsetFreq X_seq ω A =
      (n : ℝ)⁻¹ * ∑ k : Fin n, if X_seq k ω ∈ A then (1 : ℝ) else 0 := by
  rw [empiricalSubsetFreq_def, subsetMass_def]
  exact sum_finset_empiricalFreq X_seq ω A

/-- Agreement between the random-variable `empiricalSubsetFreq` and the deterministic sequence
functional `empiricalSubsetFreqSeq`. -/
@[simp, grind =]
lemma empiricalSubsetFreq_eq_seq {Ω : Type*} [DecidableEq X]
    (X_seq : Fin n → Ω → X) (ω : Ω) (A : Finset X) :
    empiricalSubsetFreq X_seq ω A = empiricalSubsetFreqSeq (fun k ↦ X_seq k ω) A := by
  rw [empiricalSubsetFreq_eq_inv_mul_sum_ite, empiricalSubsetFreqSeq_def]

variable [Fintype X]

/-- The Yatracos pairwise threshold set $A_{i, j} = \{a \in X \mid T_i(a) \ge T_j(a)\}$ for
nominal distributions $T_i, T_j : X \to \mathbb{R}$ (`\eqref{eq:DGL_test_rule}`). -/
def yatracosSet (T : Fin M → X → ℝ) (i j : Fin M) : Finset X :=
  Finset.univ.filter (fun a : X ↦ T j a ≤ T i a)

/-- Unfolding formula for `yatracosSet`. -/
lemma yatracosSet_def (T : Fin M → X → ℝ) (i j : Fin M) :
    yatracosSet T i j = Finset.univ.filter (fun a : X ↦ T j a ≤ T i a) := by
  unfold yatracosSet; rfl

/-- On the Yatracos set $A_{i, j} = \{a \in X \mid T_i(a) \ge T_j(a)\}$ of two equal-sum
distributions $T_i, T_j$, the mass difference $|T_i(A_{i, j}) - T_j(A_{i, j})|$ equals the total
variation distance $V(T_i, T_j)$. -/
lemma abs_subsetMass_sub_yatracosSet_eq_finTvDist {T : Fin M → X → ℝ} (i j : Fin M)
    (hsum : ∑ a : X, T i a = ∑ a : X, T j a) :
    |subsetMass (T i) (yatracosSet T i j) - subsetMass (T j) (yatracosSet T i j)| =
      finTvDist (T i) (T j) := by
  rw [yatracosSet_def, subsetMass_sub_filter_le_eq_finTvDist_of_sum_eq hsum,
    abs_of_nonneg (finTvDist_nonneg _ _)]

/-- The DGL collection $\mathcal{A} = \{A_{i, j} \mid 1 \le i < j \le M\}$ of at most
$M(M - 1) / 2$ Yatracos sets (`\eqref{eq:DGL_test_rule}`). -/
def yatracosClass [DecidableEq X] (T : Fin M → X → ℝ) : Finset (Finset X) :=
  (strictPairs M).image (fun p ↦ yatracosSet T p.1 p.2)

/-- Unfolding formula for `yatracosClass`. -/
lemma yatracosClass_def [DecidableEq X] (T : Fin M → X → ℝ) :
    yatracosClass T = (strictPairs M).image (fun p ↦ yatracosSet T p.1 p.2) := by
  unfold yatracosClass; rfl

/-- For $M \ge 2$, the Yatracos collection `yatracosClass T` is nonempty. -/
lemma yatracosClass_nonempty [DecidableEq X] (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    (yatracosClass T).Nonempty := by
  rw [yatracosClass_def]
  exact (strictPairs_nonempty hM).image _

/-- Twice the cardinality of `yatracosClass T` is at most $M (M - 1)$. -/
lemma two_mul_card_yatracosClass_le [DecidableEq X] (T : Fin M → X → ℝ) :
    2 * ((yatracosClass T).card : ℝ) ≤ (M : ℝ) * ((M : ℝ) - 1) := by
  rw [yatracosClass_def]
  have hcard :
      (((strictPairs M).image (fun p ↦ yatracosSet T p.1 p.2)).card : ℝ) ≤
        ((strictPairs M).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  linarith [two_mul_card_strictPairs_cast M]

/-- For $M \ge 2$, the cardinality of `yatracosClass T` is at most $(M - 1)^2$. -/
lemma card_yatracosClass_le_sub_one_sq [DecidableEq X] (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    ((yatracosClass T).card : ℝ) ≤ ((M : ℝ) - 1) ^ 2 := by
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 := two_mul_card_yatracosClass_le T
  nlinarith

/-- For any distinct indices $i \ne j$ and probability distributions $T : \mathrm{Fin}\,M \to X
\to \mathbb{R}$, there exists a Yatracos set $A \in \mathcal{A}$ separating $T_i$ and $T_j$ by
their exact total variation distance $|T_i(A) - T_j(A)| = V(T_i, T_j)$. -/
lemma exists_mem_yatracosClass_abs_sub_eq_finTvDist [DecidableEq X]
    {T : Fin M → X → ℝ} (hT : ∀ k, IsProbDist (T k)) {i j : Fin M} (hij : i ≠ j) :
    ∃ A ∈ yatracosClass T,
      |subsetMass (T i) A - subsetMass (T j) A| = finTvDist (T i) (T j) := by
  rw [yatracosClass_def]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨yatracosSet T i j, Finset.mem_image.mpr ⟨(i, j), mem_strictPairs_iff.mpr hlt, rfl⟩,
      ?_⟩
    exact abs_subsetMass_sub_yatracosSet_eq_finTvDist i j
      ((hT i).sum_eq_one.trans (hT j).sum_eq_one.symm)
  · refine ⟨yatracosSet T j i, Finset.mem_image.mpr ⟨(j, i), mem_strictPairs_iff.mpr hgt, rfl⟩,
      ?_⟩
    rw [abs_sub_comm,
      abs_subsetMass_sub_yatracosSet_eq_finTvDist j i
        ((hT j).sum_eq_one.trans (hT i).sum_eq_one.symm),
      finTvDist_comm]

/-- Deterministic **DGL test statistic** $\Psi_T(j, \vec{x}^n) = \max_{A \in \mathcal{A}}
|T_j(A) - \mu_n(A)|$ evaluated on a sequence $x : \mathrm{Fin}\,n \to X$
(`\eqref{eq:DGL_test_rule}`). -/
def dglStatSeq [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) (j : Fin M) : ℝ :=
  (yatracosClass T).sup' (yatracosClass_nonempty hM T)
    (fun A ↦ |subsetMass (T j) A - empiricalSubsetFreqSeq x A|)

/-- Unfolding formula for `dglStatSeq`. -/
lemma dglStatSeq_def [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) (j : Fin M) :
    dglStatSeq hM T x j =
      (yatracosClass T).sup' (yatracosClass_nonempty hM T)
        (fun A ↦ |subsetMass (T j) A - empiricalSubsetFreqSeq x A|) := by
  unfold dglStatSeq; rfl

/-- The **DGL test statistic** $\Psi_T(j, \vec{x}^n) = \max_{A \in \mathcal{A}} |T_j(A) - \mu_n(A)|$
for hypothesis $j \in \mathrm{Fin}\,M$ ($M \ge 2$) given nominal distributions $T$ and observed
test sequence $X_{\mathrm{seq}}$ at outcome $\omega$ (`\eqref{eq:DGL_test_rule}`). -/
def dglStat {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (j : Fin M) : ℝ :=
  dglStatSeq hM T (fun k ↦ X_seq k ω) j

/-- Unfolding formula for `dglStat`. -/
lemma dglStat_def {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (j : Fin M) :
    dglStat hM T X_seq ω j =
      (yatracosClass T).sup' (yatracosClass_nonempty hM T)
        (fun A ↦ |subsetMass (T j) A - empiricalSubsetFreq X_seq ω A|) := by
  unfold dglStat dglStatSeq
  simp_rw [empiricalSubsetFreq_eq_seq]

/-- Sequence-factorization identity for `dglStat`. -/
@[simp, grind =]
lemma dglStat_eq_seq {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (j : Fin M) :
    dglStat hM T X_seq ω j = dglStatSeq hM T (fun k ↦ X_seq k ω) j := by
  unfold dglStat; rfl

/-- For every Yatracos set $A \in \mathcal{A}$, $|T_j(A) - \mu_n(A)| \le \Psi_T(j, \vec{x}^n)$. -/
lemma abs_subsetMass_sub_empiricalSubsetFreq_le_dglStat {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (j : Fin M)
    {A : Finset X} (hA : A ∈ yatracosClass T) :
    |subsetMass (T j) A - empiricalSubsetFreq X_seq ω A| ≤ dglStat hM T X_seq ω j := by
  rw [dglStat_def]
  exact Finset.le_sup'
    (f := fun B : Finset X ↦ |subsetMass (T j) B - empiricalSubsetFreq X_seq ω B|) hA

/-- The **DGL test acceptance condition (`\eqref{eq:DGL_test_rule}`)**: hypothesis $i \in
\mathrm{Fin}\,M$ is accepted at outcome $\omega$ if it minimizes the DGL test statistic
$\max_{A \in \mathcal{A}} |T_j(A) - \mu_n(A)|$ across all $j \in \mathrm{Fin}\,M$. -/
def IsDGLAccepted {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (i : Fin M) : Prop :=
  ∀ j : Fin M, dglStat hM T X_seq ω i ≤ dglStat hM T X_seq ω j

/-- Unfolding formula for `IsDGLAccepted`. -/
lemma isDGLAccepted_def {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (i : Fin M) :
    IsDGLAccepted hM T X_seq ω i =
      (∀ j : Fin M, dglStat hM T X_seq ω i ≤ dglStat hM T X_seq ω j) := by
  unfold IsDGLAccepted; rfl

@[simp, grind =]
lemma isDGLAccepted_iff {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) (i : Fin M) :
    IsDGLAccepted hM T X_seq ω i ↔
      ∀ j : Fin M, dglStat hM T X_seq ω i ≤ dglStat hM T X_seq ω j := by
  rw [isDGLAccepted_def]

private def dglMinimizers [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter
    (fun i : Fin M ↦ ∀ j : Fin M, dglStatSeq hM T x i ≤ dglStatSeq hM T x j)

private lemma dglMinimizers_nonempty [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) :
    (dglMinimizers hM T x).Nonempty := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (dglStatSeq hM T x) hne
  refine ⟨i, ?_⟩
  unfold dglMinimizers
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Canonical deterministic **DGL decision rule** $X^n \to \mathrm{Fin}\,M$ selecting the smallest
index $i \in \mathrm{Fin}\,M$ minimizing the DGL test statistic `\eqref{eq:DGL_test_rule}`. -/
def dglDecisionSeq [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) : Fin M :=
  (dglMinimizers hM T x).min' (dglMinimizers_nonempty hM T x)

/-- Unfolding characterization: `dglDecisionSeq hM T x` always minimizes `dglStatSeq`. -/
lemma dglDecisionSeq_minimizes [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) (j : Fin M) :
    dglStatSeq hM T x (dglDecisionSeq hM T x) ≤ dglStatSeq hM T x j := by
  classical
  unfold dglDecisionSeq
  have hmem := Finset.min'_mem (dglMinimizers hM T x) (dglMinimizers_nonempty hM T x)
  unfold dglMinimizers at hmem
  exact (Finset.mem_filter.mp hmem).2 j

/-- If every `dglStatSeq` alternative $j \ne i$ strictly exceeds hypothesis $i$'s statistic, then
`dglDecisionSeq hM T x = i`. -/
lemma dglDecisionSeq_eq_of_strict_min [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (x : Fin n → X) {i : Fin M}
    (hmin : ∀ j : Fin M, j ≠ i → dglStatSeq hM T x i < dglStatSeq hM T x j) :
    dglDecisionSeq hM T x = i := by
  by_contra hne
  have h1 := dglDecisionSeq_minimizes hM T x i
  have h2 := hmin (dglDecisionSeq hM T x) hne
  linarith

/-- Canonical **DGL decision rule** on random test sequences $X_{\mathrm{seq}}$, defined as
`dglDecisionSeq hM T (fun k ↦ X_seq k ω)` (`\eqref{eq:DGL_test_rule}`). -/
def dglDecision {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) : Fin M :=
  dglDecisionSeq hM T (fun k ↦ X_seq k ω)

/-- Sequence-factorization identity for `dglDecision`. -/
lemma dglDecision_def {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) :
    dglDecision hM T X_seq ω = dglDecisionSeq hM T (fun k ↦ X_seq k ω) := by
  unfold dglDecision; rfl

/-- The canonical DGL decision rule `dglDecision` always satisfies `IsDGLAccepted`. -/
lemma isDGLAccepted_dglDecision {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) :
    IsDGLAccepted hM T X_seq ω (dglDecision hM T X_seq ω) := by
  rw [isDGLAccepted_iff, dglDecision_def]
  intro j
  simp only [dglStat_eq_seq]
  exact dglDecisionSeq_minimizes hM T (fun k ↦ X_seq k ω) j

/-- If `dglDecision hM T X_seq ω ≠ i`, then there exists $j \ne i$ whose DGL test statistic is at
most that of hypothesis $i$. -/
lemma exists_ne_dglStat_le_of_dglDecision_ne {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) {i : Fin M}
    (hne : dglDecision hM T X_seq ω ≠ i) :
    ∃ j : Fin M, j ≠ i ∧ dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i :=
  ⟨dglDecision hM T X_seq ω, hne, isDGLAccepted_dglDecision hM T X_seq ω i⟩

/-- For every outcome $\omega \in \Omega$, there exists at least one hypothesis $i \in
\mathrm{Fin}\,M$ accepted by the DGL test rule `\eqref{eq:DGL_test_rule}`. -/
lemma exists_isDGLAccepted {Ω : Type*} [DecidableEq X] (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) (X_seq : Fin n → Ω → X) (ω : Ω) :
    ∃ i : Fin M, IsDGLAccepted hM T X_seq ω i :=
  ⟨dglDecision hM T X_seq ω, isDGLAccepted_dglDecision hM T X_seq ω⟩

/-- **DGL robustness condition at hypothesis $i$ (`\eqref{eq:DGL_robustnes}`).** Nominal
distributions $T_1, \dots, T_M$ are $\Delta$-robust for testing hypothesis $\mathcal{H}_i$ with
true distribution $P_i$ if
$$V(P_i, T_i) \le \frac{\min_{j \ne i} V(T_i, T_j) - \Delta}{2}.$$ -/
def IsDGLRobustAt (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) (i : Fin M) : Prop :=
  finTvDist (P i) (T i) ≤ (minPairwiseTvDistFrom hM T i - Δ) / 2

/-- Unfolding formula for `IsDGLRobustAt`. -/
lemma isDGLRobustAt_def (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) (i : Fin M) :
    IsDGLRobustAt hM P T Δ i =
      (finTvDist (P i) (T i) ≤ (minPairwiseTvDistFrom hM T i - Δ) / 2) := by
  unfold IsDGLRobustAt; rfl

@[simp, grind =]
lemma isDGLRobustAt_iff (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) (i : Fin M) :
    IsDGLRobustAt hM P T Δ i ↔
      finTvDist (P i) (T i) ≤ (minPairwiseTvDistFrom hM T i - Δ) / 2 := by
  rw [isDGLRobustAt_def]

/-- **Uniform DGL robustness condition across all hypotheses $\bigcup_{i=1}^M \mathcal{H}_i$.** -/
def IsDGLRobust (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) : Prop :=
  ∀ i : Fin M, IsDGLRobustAt hM P T Δ i

/-- Unfolding formula for `IsDGLRobust`. -/
lemma isDGLRobust_def (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) :
    IsDGLRobust hM P T Δ = (∀ i : Fin M, IsDGLRobustAt hM P T Δ i) := by
  unfold IsDGLRobust; rfl

@[simp, grind =]
lemma isDGLRobust_iff (hM : 2 ≤ M) (P T : Fin M → X → ℝ) (Δ : ℝ) :
    IsDGLRobust hM P T Δ ↔ ∀ i : Fin M, IsDGLRobustAt hM P T Δ i := by
  rw [isDGLRobust_def]

/-- **Deterministic DGL separation lemma.** If $P_i$ and $T_1, \dots, T_M$ are probability
distributions satisfying the DGL robustness condition `IsDGLRobustAt hM P T Δ i`, and some
alternative hypothesis $j \ne i$ achieves $\Psi_T(j, \vec{x}^n) \le \Psi_T(i, \vec{x}^n)$, then
there exists a Yatracos set $A \in \mathcal{A}$ such that
$$\frac{\Delta}{2} \le |P_i(A) - \mu_n(A)|.$$ -/
lemma exists_mem_yatracosClass_ge_half_delta_of_dglStat_le {Ω : Type*} [DecidableEq X]
    (hM : 2 ≤ M) {P T : Fin M → X → ℝ} {i : Fin M} (hPi : IsProbDist (P i))
    (hT : ∀ k, IsProbDist (T k)) {Δ : ℝ} (hrob : IsDGLRobustAt hM P T Δ i)
    {X_seq : Fin n → Ω → X} {ω : Ω} {j : Fin M} (hij : j ≠ i)
    (hle : dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i) :
    ∃ A ∈ yatracosClass T, Δ / 2 ≤ |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A| := by
  obtain ⟨A₀, hA₀_mem, hA₀_eq⟩ := exists_mem_yatracosClass_abs_sub_eq_finTvDist hT hij.symm
  have htri_A₀ :
      finTvDist (T i) (T j) ≤ dglStat hM T X_seq ω i + dglStat hM T X_seq ω j := by
    rw [← hA₀_eq]
    calc
      |subsetMass (T i) A₀ - subsetMass (T j) A₀|
          = |(subsetMass (T i) A₀ - empiricalSubsetFreq X_seq ω A₀) -
              (subsetMass (T j) A₀ - empiricalSubsetFreq X_seq ω A₀)| := by ring_nf
      _ ≤ |subsetMass (T i) A₀ - empiricalSubsetFreq X_seq ω A₀| +
            |subsetMass (T j) A₀ - empiricalSubsetFreq X_seq ω A₀| := abs_sub _ _
      _ ≤ dglStat hM T X_seq ω i + dglStat hM T X_seq ω j :=
        add_le_add
          (abs_subsetMass_sub_empiricalSubsetFreq_le_dglStat hM T X_seq ω i hA₀_mem)
          (abs_subsetMass_sub_empiricalSubsetFreq_le_dglStat hM T X_seq ω j hA₀_mem)
  have hmin_le : minPairwiseTvDistFrom hM T i ≤ 2 * dglStat hM T X_seq ω i := by
    have h1 := minPairwiseTvDistFrom_le hM T hij
    linarith
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_mem_eq_sup' (yatracosClass_nonempty hM T)
    (fun B ↦ |subsetMass (T i) B - empiricalSubsetFreq X_seq ω B|)
  have hdgl_eq : dglStat hM T X_seq ω i =
      |subsetMass (T i) A - empiricalSubsetFreq X_seq ω A| := by
    rw [dglStat_def]; exact hA_max
  have htri_A :
      |subsetMass (T i) A - empiricalSubsetFreq X_seq ω A| ≤
        finTvDist (P i) (T i) + |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A| := by
    have htv_A : |subsetMass (T i) A - subsetMass (P i) A| ≤ finTvDist (P i) (T i) := by
      rw [abs_sub_comm]
      exact abs_subsetMass_sub_le_finTvDist_of_sum_eq
        (hPi.sum_eq_one.trans (hT i).sum_eq_one.symm) A
    have h_abs :
        |subsetMass (T i) A - empiricalSubsetFreq X_seq ω A| ≤
          |subsetMass (T i) A - subsetMass (P i) A| +
            |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A| := by
      have heq :
          subsetMass (T i) A - empiricalSubsetFreq X_seq ω A =
            (subsetMass (T i) A - subsetMass (P i) A) +
              (subsetMass (P i) A - empiricalSubsetFreq X_seq ω A) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  rw [isDGLRobustAt_iff] at hrob
  refine ⟨A, hA_mem, ?_⟩
  linarith

end DGLRule

/-! ### 2. Measurability of Finite-Alphabet Sample Events and Hoeffding DGL Bounds -/

section DGLConcentration

variable {M n : ℕ} {X : Type*}

/-- **Finite-alphabet sample measurability lemma.** If `ι` and `X` are finite, singletons in `X`
are measurable, and `f k : Ω → X` is measurable for every `k : ι`, then any pullback event
`{ω | (fun k ↦ f k ω) ∈ S}` for `S : Set (ι → X)` is measurable. -/
lemma measurableSet_comp_pi {Ω ι β : Type*} [MeasurableSpace Ω] [Finite ι] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : ι → Ω → β}
    (hf : ∀ k, Measurable (f k)) (S : Set (ι → β)) :
    MeasurableSet {ω : Ω | (fun k ↦ f k ω) ∈ S} := by
  have heq :
      {ω : Ω | (fun k ↦ f k ω) ∈ S} =
        ⋃ g ∈ S, ⋂ k : ι, f k ⁻¹' {g k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ f k ω, h, fun _ ↦ rfl⟩,
      fun ⟨g, hgS, hg⟩ ↦ by rwa [show (fun k ↦ f k ω) = g from funext hg]⟩
  rw [heq]
  exact Set.toFinite S |>.measurableSet_biUnion fun g _ ↦
    MeasurableSet.iInter fun k ↦ hf k (measurableSet_singleton (g k))

private lemma measurable_of_finite_singleton {S β : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace β] (g : S → β) :
    Measurable g :=
  fun t _ ↦ (Set.toFinite (g ⁻¹' t)).measurableSet

private lemma integral_ite_eq_measureReal_local {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S] {μ : Measure Ω}
    {Y : Ω → S} (hY : AEMeasurable Y μ) (s : S) :
    (∫ ω, if Y ω = s then (1 : ℝ) else 0 ∂μ) = μ.real {ω | Y ω = s} := by
  have hfun_ae :
      (fun ω ↦ if Y ω = s then (1 : ℝ) else 0) =ᵐ[μ] (hY.mk Y ⁻¹' {s}).indicator 1 := by
    filter_upwards [hY.ae_eq_mk] with ω hω
    by_cases hs : hY.mk Y ω = s <;> simp [hω, hs]
  have hset_ae : ({ω | Y ω = s} : Set Ω) =ᵐ[μ] hY.mk Y ⁻¹' {s} := by
    filter_upwards [hY.ae_eq_mk] with ω hω; simp [hω]
  rw [integral_congr_ae hfun_ae,
    integral_indicator_one (hY.measurable_mk (measurableSet_singleton s)),
    measureReal_congr hset_ae]

/-- **One-sided Hoeffding tail bound for empirical subset frequency.** For $n > 0$ mutually
independent random variables $X_{\mathrm{seq}} : \mathrm{Fin}\,n \to \Omega \to X$ with common
marginal law $p_0 : X \to \mathbb{R}$, any subset $A \subseteq X$, and any threshold $t \ge 0$,
$$\mu.\mathrm{real}\{\omega \mid t \le \mu_n(A) - p_0(A)\} \le \exp(-2 n t^2)$$
and
$$\mu.\mathrm{real}\{\omega \mid t \le p_0(A) - \mu_n(A)\} \le \exp(-2 n t^2).$$ -/
lemma measureReal_empiricalSubsetFreq_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    [Finite X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n)
    {X_seq : Fin n → Ω → X} (hX : ∀ k, AEMeasurable (X_seq k) μ)
    (h_indep : iIndepFun X_seq μ) {p₀ : X → ℝ}
    (hlaw : ∀ k a, μ.real {ω | X_seq k ω = a} = p₀ a)
    (A : Finset X) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ empiricalSubsetFreq X_seq ω A - subsetMass p₀ A} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2) ∧
      μ.real {ω | t ≤ subsetMass p₀ A - empiricalSubsetFreq X_seq ω A} ≤
        Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let pA : ℝ := subsetMass p₀ A
  let φ : X → ℝ := fun a ↦ (if a ∈ A then (1 : ℝ) else 0) - pA
  let Z : Fin n → Ω → ℝ := fun k ↦ φ ∘ X_seq k
  have hφ_meas : Measurable φ := measurable_of_finite_singleton φ
  have hZ_indep : iIndepFun Z μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZneg_indep : iIndepFun (fun k ω ↦ -Z k ω) μ :=
    h_indep.comp (fun _ a ↦ -φ a) (fun _ ↦ hφ_meas.neg)
  let cSub : ℝ≥0 := (‖(1 - pA) - (-pA)‖₊ / 2) ^ 2
  have hZ_subG : ∀ k : Fin n, HasSubgaussianMGF (Z k) cSub μ := fun k ↦ by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hφ_meas.comp_aemeasurable (hX k))
      (ae_of_all _ fun ω ↦ by
        dsimp only [Z, Function.comp_apply, φ]; by_cases hmem : X_seq k ω ∈ A <;> simp [hmem]) ?_
    have hdecomp : ∀ ω, Z k ω = (∑ a ∈ A, if X_seq k ω = a then (1 : ℝ) else 0) - pA := fun ω ↦ by
      dsimp only [Z, Function.comp_apply, φ]; rw [Finset.sum_ite_eq]
    simp_rw [hdecomp]
    have hint_ind : ∀ a ∈ A, Integrable (fun ω ↦ if X_seq k ω = a then (1 : ℝ) else 0) μ :=
      fun a _ ↦ Integrable.of_mem_Icc 0 1 ((measurable_of_finite_singleton
        (fun x : X ↦ if x = a then (1 : ℝ) else 0)).comp_aemeasurable (hX k))
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
    rw [integral_sub (integrable_finsetSum A hint_ind) (integrable_const pA),
      integral_finsetSum A hint_ind]
    simp [pA, subsetMass_def, integral_ite_eq_measureReal_local (hX k), hlaw k]
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
    (s := Finset.univ) (fun k _ ↦ hZ_subG k) (ε := (n : ℝ) * t) (by positivity)
  have hlow := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZneg_indep
    (s := Finset.univ) (fun k _ ↦ (hZ_subG k).neg) (ε := (n : ℝ) * t) (by positivity)
  have hexp_eq :
      Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ∑ _k : Fin n, (cSub : ℝ))) =
        Real.exp (-2 * (n : ℝ) * t ^ 2) := by
    congr 1
    have hc : (‖(1 - pA) - (-pA)‖₊ : ℝ) = 1 := by
      rw [show (1 - pA) - (-pA) = (1 : ℝ) by ring]; simp
    simp only [cSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hc]
    field_simp [hn_ne]
  have hsumZ : ∀ ω, ∑ k : Fin n, Z k ω =
      (n : ℝ) * (empiricalSubsetFreq X_seq ω A - subsetMass p₀ A) := fun ω ↦ by
    dsimp only [Z, Function.comp_apply, φ, pA]
    rw [Finset.sum_sub_distrib, empiricalSubsetFreq_eq_inv_mul_sum_ite]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hevent_up :
      {ω | t ≤ empiricalSubsetFreq X_seq ω A - subsetMass p₀ A} =
        {ω | (n : ℝ) * t ≤ ∑ k : Fin n, Z k ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsumZ, mul_le_mul_iff_right₀ hn_pos]
  have hevent_low :
      {ω | t ≤ subsetMass p₀ A - empiricalSubsetFreq X_seq ω A} =
        {ω | (n : ℝ) * t ≤ ∑ k : Fin n, -Z k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, hsumZ]
    rw [show -((n : ℝ) * (empiricalSubsetFreq X_seq ω A - subsetMass p₀ A)) =
        (n : ℝ) * (subsetMass p₀ A - empiricalSubsetFreq X_seq ω A) by ring,
      mul_le_mul_iff_right₀ hn_pos]
  refine ⟨?_, ?_⟩
  · rw [hevent_up]; exact hup.trans_eq (by simpa [NNReal.coe_sum] using hexp_eq)
  · rw [hevent_low]; exact hlow.trans_eq (by simpa [NNReal.coe_sum] using hexp_eq)

/-- **Two-sided Hoeffding tail bound for empirical subset frequency.** For $n > 0$ mutually
independent random variables $X_{\mathrm{seq}} : \mathrm{Fin}\,n \to \Omega \to X$ with common
marginal law $p_0 : X \to \mathbb{R}$, any subset $A \subseteq X$, and any threshold $t \ge 0$,
$$\mu.\mathrm{real}\{\omega \mid t \le |\mu_n(A) - p_0(A)|\} \le 2 \exp(-2 n t^2).$$ -/
lemma measureReal_abs_empiricalSubsetFreq_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    [Finite X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n)
    {X_seq : Fin n → Ω → X} (hX : ∀ k, AEMeasurable (X_seq k) μ)
    (h_indep : iIndepFun X_seq μ) {p₀ : X → ℝ}
    (hlaw : ∀ k a, μ.real {ω | X_seq k ω = a} = p₀ a)
    (A : Finset X) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |subsetMass p₀ A - empiricalSubsetFreq X_seq ω A|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  obtain ⟨hup, hlow⟩ := measureReal_empiricalSubsetFreq_sub_ge_le hn hX h_indep hlaw A ht
  have hsub :
      {ω | t ≤ |subsetMass p₀ A - empiricalSubsetFreq X_seq ω A|} ⊆
        {ω | t ≤ empiricalSubsetFreq X_seq ω A - subsetMass p₀ A} ∪
          {ω | t ≤ subsetMass p₀ A - empiricalSubsetFreq X_seq ω A} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inr h1
    · refine Or.inl ?_; linarith
  calc
    μ.real {ω | t ≤ |subsetMass p₀ A - empiricalSubsetFreq X_seq ω A|}
        ≤ μ.real ({ω | t ≤ empiricalSubsetFreq X_seq ω A - subsetMass p₀ A} ∪
            {ω | t ≤ subsetMass p₀ A - empiricalSubsetFreq X_seq ω A}) :=
          measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ empiricalSubsetFreq X_seq ω A - subsetMass p₀ A} +
          μ.real {ω | t ≤ subsetMass p₀ A - empiricalSubsetFreq X_seq ω A} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) + Real.exp (-2 * (n : ℝ) * t ^ 2) :=
          add_le_add hup hlow
    _ = 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by ring

variable [Fintype X]

/-- **Non-asymptotic DGL error probability bound under hypothesis $\mathcal{H}_i$
(`\eqref{eq:dgl_bound}`, single-hypothesis form).** Under hypothesis $\mathcal{H}_i$ ($M \ge 2$,
$n > 0$), when the test sequence $X_{\mathrm{seq}} : \mathrm{Fin}\,n \to \Omega \to X$ is i.i.d.
from $P_i$ and the DGL robustness condition `IsDGLRobustAt hM P T Δ i` holds with $\Delta \ge 0$,
the probability that any alternative $j \ne i$ achieves
$\Psi_T(j, \vec{x}^n) \le \Psi_T(i, \vec{x}^n)$ satisfies:
$$\mu.\mathrm{real}\{\omega \mid \exists j \ne i, \, \Psi_T(j, \vec{x}^n) \le \Psi_T(i, \vec{x}^n)\}
  \le 2 \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right).$$ -/
theorem dgl_error_prob_hypothesis_le {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hM : 2 ≤ M) (hn : 0 < n)
    {P T : Fin M → X → ℝ} {i : Fin M} (hPi : IsProbDist (P i)) (hT : ∀ k, IsProbDist (T k))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hrob : IsDGLRobustAt hM P T Δ i)
    {X_seq : Fin n → Ω → X} (hX : ∀ k, AEMeasurable (X_seq k) μ)
    (h_indep : iIndepFun X_seq μ) (hlaw : ∀ k a, μ.real {ω | X_seq k ω = a} = P i a) :
    μ.real {ω | ∃ j : Fin M, j ≠ i ∧ dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i} ≤
      2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
  have hsub :
      {ω | ∃ j : Fin M, j ≠ i ∧ dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i} ⊆
        ⋃ A ∈ yatracosClass T,
          {ω | Δ / 2 ≤ |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A|} := by
    intro ω ⟨j, hij, hle⟩
    obtain ⟨A, hA_mem, hA_ge⟩ :=
      exists_mem_yatracosClass_ge_half_delta_of_dglStat_le hM hPi hT hrob hij hle
    exact Set.mem_biUnion hA_mem hA_ge
  have hA_bound : ∀ A ∈ yatracosClass T,
      μ.real {ω | Δ / 2 ≤ |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A|} ≤
        2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2)) := fun A _ ↦ by
    refine (measureReal_abs_empiricalSubsetFreq_sub_ge_le hn hX h_indep hlaw A
      (div_nonneg hΔ (by norm_num))).trans_eq ?_
    congr 2; ring
  have hM_sub_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have hM_cast : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hcard_le := card_yatracosClass_le_sub_one_sq hM T
  calc
    μ.real {ω | ∃ j : Fin M, j ≠ i ∧ dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i}
        ≤ μ.real (⋃ A ∈ yatracosClass T,
            {ω | Δ / 2 ≤ |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A|}) :=
          measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ A ∈ yatracosClass T,
          μ.real {ω | Δ / 2 ≤ |subsetMass (P i) A - empiricalSubsetFreq X_seq ω A|} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ yatracosClass T, 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2)) :=
          Finset.sum_le_sum hA_bound
    _ = ((yatracosClass T).card : ℝ) * (2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ) - 1) ^ 2 * (2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
          have hsq : ((M : ℝ) - 1) ^ 2 = Real.exp (2 * Real.log ((M : ℝ) - 1)) := by
            rw [← Real.exp_log (sq_pos_of_pos hM_sub_pos), Real.log_pow, Nat.cast_ofNat]
          rw [hsq]
          calc
            Real.exp (2 * Real.log ((M : ℝ) - 1)) * (2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2)))
                = 2 * (Real.exp (-(n : ℝ) * (Δ ^ 2 / 2)) *
                    Real.exp (2 * Real.log ((M : ℝ) - 1))) := by ring
            _ = 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2) + 2 * Real.log ((M : ℝ) - 1)) := by
                rw [← Real.exp_add]
            _ = 2 * Real.exp
                  (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
                congr 2; field_simp [hn_ne]; ring

/-- **DGL decision-rule error probability bound under hypothesis $\mathcal{H}_i$** with prefactor
$2$:
$$\mu.\mathrm{real}\{\omega \mid \mathrm{dglDecision}(hM, T, X_{\mathrm{seq}}, \omega) \ne i\}
  \le 2 \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right).$$ -/
theorem dglDecision_error_prob_hypothesis_le {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hM : 2 ≤ M) (hn : 0 < n)
    {P T : Fin M → X → ℝ} {i : Fin M} (hPi : IsProbDist (P i)) (hT : ∀ k, IsProbDist (T k))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hrob : IsDGLRobustAt hM P T Δ i)
    {X_seq : Fin n → Ω → X} (hX : ∀ k, AEMeasurable (X_seq k) μ)
    (h_indep : iIndepFun X_seq μ) (hlaw : ∀ k a, μ.real {ω | X_seq k ω = a} = P i a) :
    μ.real {ω | dglDecision hM T X_seq ω ≠ i} ≤
      2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
  have hsub :
      {ω | dglDecision hM T X_seq ω ≠ i} ⊆
        {ω | ∃ j : Fin M, j ≠ i ∧ dglStat hM T X_seq ω j ≤ dglStat hM T X_seq ω i} :=
    fun ω hω ↦ exists_ne_dglStat_le_of_dglDecision_ne hM T X_seq ω hω
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (dgl_error_prob_hypothesis_le hM hn hPi hT hΔ hrob hX h_indep hlaw)

/-- **DGL error probability bound under hypothesis $\mathcal{H}_i$ with prefactor $M$.**
Using $2 \le M$, the DGL test error probability under any single hypothesis $\mathcal{H}_i$ is
bounded by:
$$\mu.\mathrm{real}\{\omega \mid \mathrm{dglDecision}(hM, T, X_{\mathrm{seq}}, \omega) \ne i\}
  \le M \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right).$$ -/
theorem dgl_error_prob_hypothesis_le_mul_M {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hM : 2 ≤ M) (hn : 0 < n)
    {P T : Fin M → X → ℝ} {i : Fin M} (hPi : IsProbDist (P i)) (hT : ∀ k, IsProbDist (T k))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hrob : IsDGLRobustAt hM P T Δ i)
    {X_seq : Fin n → Ω → X} (hX : ∀ k, AEMeasurable (X_seq k) μ)
    (h_indep : iIndepFun X_seq μ) (hlaw : ∀ k a, μ.real {ω | X_seq k ω = a} = P i a) :
    μ.real {ω | dglDecision hM T X_seq ω ≠ i} ≤
      (M : ℝ) * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
  have h2_le_M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  calc
    μ.real {ω | dglDecision hM T X_seq ω ≠ i}
        ≤ 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) :=
          dglDecision_error_prob_hypothesis_le hM hn hPi hT hΔ hrob hX h_indep hlaw
    _ ≤ (M : ℝ) * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2_le_M (Real.exp_nonneg _)

/-- **Uniform non-asymptotic DGL error probability bound (`\eqref{eq:dgl_bound}`).** Across all
$M \ge 2$ hypotheses $\bigcup_{i=1}^M \mathcal{H}_i$ satisfying `IsDGLRobust hM P T Δ`, the total
DGL error probability summed over $i \in \mathrm{Fin}\,M$ satisfies:
$$\sum_{i=1}^M \Pr_{P_i^n}[e_{\mathrm{DGL}} \mid \mathcal{H}_i] \le
  2 M \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right).$$ -/
theorem dgl_error_prob_le {Ω : Fin M → Type*} [∀ i, MeasurableSpace (Ω i)]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] (hM : 2 ≤ M) (hn : 0 < n)
    {P T : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i)) (hT : ∀ i, IsProbDist (T i))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hrob : IsDGLRobust hM P T Δ)
    {X_seq : ∀ i, Fin n → Ω i → X} (hX : ∀ i k, AEMeasurable (X_seq i k) (μ i))
    (h_indep : ∀ i, iIndepFun (X_seq i) (μ i))
    (hlaw : ∀ i k a, (μ i).real {ω | X_seq i k ω = a} = P i a) :
    (∑ i : Fin M, (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i}) ≤
      2 * (M : ℝ) *
        Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i} ≤
        2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) :=
    fun i _ ↦
      dglDecision_error_prob_hypothesis_le hM hn (hP i) hT hΔ (hrob i) (hX i) (h_indep i) (hlaw i)
  calc
    (∑ i : Fin M, (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i})
        ≤ ∑ _i : Fin M,
            2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = 2 * (M : ℝ) *
          Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Bayesian non-asymptotic DGL error probability bound (`\eqref{eq:dgl_bound}`).** For any
prior distribution $\pi$ on $\mathrm{Fin}\,M$ (`IsProbDist π`), under `IsDGLRobust hM P T Δ`,
$$\sum_{i=1}^M \pi(i) \Pr_{P_i^n}[e_{\mathrm{DGL}} \mid \mathcal{H}_i] \le
  2 \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right) \le
  2 M \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2 \ln(M - 1)}{n}\right)\right).$$ -/
theorem dgl_bayesian_error_prob_le {Ω : Fin M → Type*} [∀ i, MeasurableSpace (Ω i)]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] (hM : 2 ≤ M) (hn : 0 < n)
    {π : Fin M → ℝ} (hπ : IsProbDist π)
    {P T : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i)) (hT : ∀ i, IsProbDist (T i))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hrob : IsDGLRobust hM P T Δ)
    {X_seq : ∀ i, Fin n → Ω i → X} (hX : ∀ i k, AEMeasurable (X_seq i k) (μ i))
    (h_indep : ∀ i, iIndepFun (X_seq i) (μ i))
    (hlaw : ∀ i k a, (μ i).real {ω | X_seq i k ω = a} = P i a) :
    (∑ i : Fin M, π i * (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i}) ≤
      2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) ∧
      (∑ i : Fin M, π i * (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i}) ≤
        2 * (M : ℝ) *
          Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
  set B : ℝ := 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))
  have h1 :
      (∑ i : Fin M, π i * (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i}) ≤ B := by
    calc
      (∑ i : Fin M, π i * (μ i).real {ω | dglDecision hM T (X_seq i) ω ≠ i})
          ≤ ∑ i : Fin M, π i * B := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (dglDecision_error_prob_hypothesis_le hM hn (hP i) hT hΔ (hrob i)
                (hX i) (h_indep i) (hlaw i))
              (hπ.nonneg i)
      _ = (∑ i : Fin M, π i) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hπ.sum_eq_one, one_mul]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨h1, h1.trans ?_⟩
  calc
    B = 1 * B := (one_mul B).symm
    _ ≤ (M : ℝ) * B := mul_le_mul_of_nonneg_right hM1 hB_nn
    _ = 2 * (M : ℝ) *
          Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
          dsimp [B]; ring

end DGLConcentration

end Papers.arxiv_2108_12607
