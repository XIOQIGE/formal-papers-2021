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

public import PaperLib.Probability.Concentration.EmpiricalL1
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statistical Distances and Error-Exponent Comparisons (`arXiv:2108.12607v1`)

This module formalizes Section II-A and the error-exponent comparison
identities `\eqref{eq:dgl_exponent}`–`\eqref{eq:bayes_exponent}` from Section III-A of
Hüseyin Afşer, *Statistical Classification via Robust Hypothesis Testing: Non-Asymptotic and
Simple Bounds* (`arXiv:2108.12607v1`):

1. **Total variation distance (`\eqref{eq:V_def1}`, `\eqref{eq:V_def2}`)**:
   - Subset-deviation total variation distance `tvDistSupSubset` and its equality
     `tvDistSupSubset_eq_finTvDist` with `ProbabilityTheory.finTvDist` via Scheffé's identity.
   - Upper bound `finTvDist_le_one` and four-distribution triangle inequality
     `finTvDist_le_add_three`.
2. **Chernoff distance and Sason's inequality (`\eqref{eq:Sason_ineq}`)**:
   - Bhattacharyya coefficient `bhattacharyyaCoeff`, Chernoff affinity `chernoffAffinity`,
     base-$2$ Chernoff distance `chernoffDist`, and extended Chernoff distance `echernoffDist`.
   - Kraft–Le Cam bound `bhattacharyyaCoeff_sq_le_one_sub_finTvDist_sq` and Sason's inequality
     `chernoffDist_ge_neg_half_logb_one_sub_sq` (guarded by `finTvDist P Q < 1`) together with
     its unconditional `ℝ≥0∞` form `echernoffDist_ge_sason`.
3. **Minimum pairwise distances and error-exponent comparisons (`\eqref{eq:dgl_exponent}`,
   `\eqref{eq:bayes_exponent}`)**:
   - Global minimum `minPairwiseTvDist`, rowwise minimum `minPairwiseTvDistFrom`, and
     minimum pairwise Chernoff distance `minPairwiseChernoffDist`.
   - Error-exponent chain `half_minPairwiseTvDist_sq_le_neg_half_log` and
     `neg_half_log_one_sub_minPairwiseTvDist_sq_le_chernoff`.

## Main declarations

- `Papers.arxiv_2108_12607.subsetMass`, `Papers.arxiv_2108_12607.tvDistSupSubset`,
  `Papers.arxiv_2108_12607.tvDistSupSubset_eq_finTvDist`
- `Papers.arxiv_2108_12607.bhattacharyyaCoeff`, `Papers.arxiv_2108_12607.chernoffAffinity`,
  `Papers.arxiv_2108_12607.chernoffDist`, `Papers.arxiv_2108_12607.echernoffDist`,
  `Papers.arxiv_2108_12607.chernoffDist_ge_neg_half_logb_one_sub_sq`,
  `Papers.arxiv_2108_12607.echernoffDist_ge_sason`
- `Papers.arxiv_2108_12607.minPairwiseTvDist`, `Papers.arxiv_2108_12607.minPairwiseTvDistFrom`,
  `Papers.arxiv_2108_12607.minPairwiseChernoffDist`,
  `Papers.arxiv_2108_12607.half_minPairwiseTvDist_sq_le_neg_half_log`,
  `Papers.arxiv_2108_12607.neg_half_log_one_sub_minPairwiseTvDist_sq_le_chernoff`

## Source correspondence

- Section II-A (`\eqref{eq:V_def1}`, `\eqref{eq:V_def2}`, `\eqref{eq:Sason_ineq}`) and Section
  III-A (`\eqref{eq:dgl_exponent}`, `\eqref{eq:bayes_exponent}`) in
  `Afser2020.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Total Variation Distance and Scheffé's Subset Representation -/

section TotalVariation

variable {X : Type*}

/-- Total probability mass $P(F) = \sum_{a \in F} P(a)$ assigned by $P : X \to \mathbb{R}$ to a
finite subset $F \subseteq X$. -/
def subsetMass (P : X → ℝ) (F : Finset X) : ℝ :=
  ∑ a ∈ F, P a

/-- Unfolding formula for `subsetMass`. -/
lemma subsetMass_def (P : X → ℝ) (F : Finset X) :
    subsetMass P F = ∑ a ∈ F, P a := by unfold subsetMass; rfl

@[simp, grind =]
lemma subsetMass_empty (P : X → ℝ) : subsetMass P ∅ = 0 := by
  simp [subsetMass_def]

@[simp, grind =]
lemma subsetMass_singleton (P : X → ℝ) (a : X) :
    subsetMass P ({a} : Finset X) = P a := by
  simp [subsetMass_def]

variable [Fintype X]

@[simp, grind =]
lemma subsetMass_univ (P : X → ℝ) : subsetMass P Finset.univ = ∑ a : X, P a := by
  rw [subsetMass_def]

/-- Complement identity $P(F^c) = \sum_{a \in X} P(a) - P(F)$ on a finite alphabet $X$. -/
lemma subsetMass_compl [DecidableEq X] (P : X → ℝ) (F : Finset X) :
    subsetMass P Fᶜ = (∑ a : X, P a) - subsetMass P F := by
  rw [subsetMass_def, subsetMass_def]
  have h := Finset.sum_sdiff (Finset.subset_univ F) (f := P)
  rw [← Finset.compl_eq_univ_sdiff] at h
  linarith

/-- For equal-sum functions $P, Q : X \to \mathbb{R}$, complementary subsets have opposite signed
mass differences: $P(F^c) - Q(F^c) = -(P(F) - Q(F))$. -/
lemma subsetMass_sub_compl [DecidableEq X] {P Q : X → ℝ}
    (hsum : ∑ a : X, P a = ∑ a : X, Q a) (F : Finset X) :
    subsetMass P Fᶜ - subsetMass Q Fᶜ = -(subsetMass P F - subsetMass Q F) := by
  rw [subsetMass_compl, subsetMass_compl, hsum]
  ring

/-- For equal-sum functions $P, Q : X \to \mathbb{R}$, $|P(F^c) - Q(F^c)| = |P(F) - Q(F)|$. -/
lemma abs_subsetMass_sub_compl [DecidableEq X] {P Q : X → ℝ}
    (hsum : ∑ a : X, P a = ∑ a : X, Q a) (F : Finset X) :
    |subsetMass P Fᶜ - subsetMass Q Fᶜ| = |subsetMass P F - subsetMass Q F| := by
  rw [subsetMass_sub_compl hsum, abs_neg]

/-- Subset-supremum total variation distance
$V_{\sup}(P, Q) = \max_{F \subseteq X} |P(F) - Q(F)|$ corresponding to `\eqref{eq:V_def1}`. -/
def tvDistSupSubset (P Q : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun F : Finset X ↦ |subsetMass P F - subsetMass Q F|)

/-- Unfolding formula for `tvDistSupSubset`. -/
lemma tvDistSupSubset_def (P Q : X → ℝ) :
    tvDistSupSubset P Q =
      Finset.univ.sup' Finset.univ_nonempty
        (fun F : Finset X ↦ |subsetMass P F - subsetMass Q F|) := by
  unfold tvDistSupSubset; rfl

/-- Every subset mass deviation $|P(F) - Q(F)|$ is bounded above by `tvDistSupSubset P Q`. -/
lemma abs_subsetMass_sub_le_tvDistSupSubset (P Q : X → ℝ) (F : Finset X) :
    |subsetMass P F - subsetMass Q F| ≤ tvDistSupSubset P Q :=
  Finset.le_sup' (fun A : Finset X ↦ |subsetMass P A - subsetMass Q A|) (Finset.mem_univ F)

/-- For equal-sum functions $P, Q : X \to \mathbb{R}$ and any subset $F \subseteq X$,
$|P(F) - Q(F)| \le \frac{1}{2} \sum_{a \in X} |P(a) - Q(a)|$. -/
lemma abs_subsetMass_sub_le_finTvDist_of_sum_eq {P Q : X → ℝ}
    (hsum : ∑ a : X, P a = ∑ a : X, Q a) (F : Finset X) :
    |subsetMass P F - subsetMass Q F| ≤ finTvDist P Q := by
  rw [subsetMass_def, subsetMass_def, ← Finset.sum_sub_distrib, finTvDist_apply]
  have h1 := two_mul_sum_sub_le_l1Dist_of_sum_eq hsum.symm F
  have h2 := two_mul_sum_sub_le_l1Dist_of_sum_eq hsum F
  have h2' : 2 * -(∑ a ∈ F, (P a - Q a)) ≤ ∑ a : X, |P a - Q a| := by
    calc
      2 * -(∑ a ∈ F, (P a - Q a)) = 2 * ∑ a ∈ F, (Q a - P a) := by
        rw [← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ a : X, |Q a - P a| := h2
      _ = ∑ a : X, |P a - Q a| := Finset.sum_congr rfl fun a _ ↦ abs_sub_comm (Q a) (P a)
  rw [abs_le]
  constructor <;> linarith

/-- On the Scheffé positive-excess set $F = \{a \in X \mid Q(a) \le P(a)\}$ of two equal-sum
functions $P, Q : X \to \mathbb{R}$, the signed difference $P(F) - Q(F)$ equals
$\mathrm{finTvDist}(P, Q) = \frac{1}{2} \sum_{a \in X} |P(a) - Q(a)|$. -/
lemma subsetMass_sub_filter_le_eq_finTvDist_of_sum_eq {P Q : X → ℝ}
    (hsum : ∑ a : X, P a = ∑ a : X, Q a) :
    subsetMass P (Finset.univ.filter (fun a ↦ Q a ≤ P a)) -
      subsetMass Q (Finset.univ.filter (fun a ↦ Q a ≤ P a)) = finTvDist P Q := by
  rw [subsetMass_def, subsetMass_def, ← Finset.sum_sub_distrib, finTvDist_apply]
  have hscheffe := l1Dist_eq_two_mul_sum_filter_of_sum_eq hsum.symm
  linarith

/-- **Equivalence of total variation definitions `\eqref{eq:V_def1}` and `\eqref{eq:V_def2}`
(equal-sum form).** For any $P, Q : X \to \mathbb{R}$ on a finite alphabet $X$ with
$\sum_{a \in X} P(a) = \sum_{a \in X} Q(a)$,
$$\max_{F \subseteq X} |P(F) - Q(F)| = \frac{1}{2} \sum_{a \in X} |P(a) - Q(a)|.$$ -/
theorem tvDistSupSubset_eq_finTvDist_of_sum_eq {P Q : X → ℝ}
    (hsum : ∑ a : X, P a = ∑ a : X, Q a) :
    tvDistSupSubset P Q = finTvDist P Q := by
  apply le_antisymm
  · rw [tvDistSupSubset_def, Finset.sup'_le_iff]
    intro F _
    exact abs_subsetMass_sub_le_finTvDist_of_sum_eq hsum F
  · let F₀ : Finset X := Finset.univ.filter (fun a ↦ Q a ≤ P a)
    have hF₀ : subsetMass P F₀ - subsetMass Q F₀ = finTvDist P Q :=
      subsetMass_sub_filter_le_eq_finTvDist_of_sum_eq hsum
    calc
      finTvDist P Q ≤ |finTvDist P Q| := le_abs_self _
      _ = |subsetMass P F₀ - subsetMass Q F₀| := by rw [hF₀]
      _ ≤ tvDistSupSubset P Q := abs_subsetMass_sub_le_tvDistSupSubset P Q F₀

/-- **Equivalence of total variation definitions `\eqref{eq:V_def1}` and `\eqref{eq:V_def2}` for
probability distributions.** For any probability distributions $P, Q$ on a finite alphabet $X$,
$$\max_{F \subseteq X} |P(F) - Q(F)| = \frac{1}{2} \sum_{a \in X} |P(a) - Q(a)|.$$ -/
theorem tvDistSupSubset_eq_finTvDist {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    tvDistSupSubset P Q = finTvDist P Q :=
  tvDistSupSubset_eq_finTvDist_of_sum_eq (hP.sum_eq_one.trans hQ.sum_eq_one.symm)

/-- For any probability distributions $P, Q$ on a finite alphabet $X$, total variation distance is
at most $1$: $V(P, Q) \le 1$. -/
lemma finTvDist_le_one {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist P Q ≤ 1 := by
  rw [finTvDist_apply]
  have hle : ∑ a : X, |P a - Q a| ≤ ∑ a : X, (P a + Q a) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hPa := hP.nonneg a
    have hQa := hQ.nonneg a
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, hP.sum_eq_one, hQ.sum_eq_one] at hle
  linarith

/-- Four-distribution total variation triangle inequality:
$V(P_i, P_j) \le V(T_i, T_j) + V(T_i, P_i) + V(T_j, P_j)$. -/
lemma finTvDist_le_add_three (P_i P_j T_i T_j : X → ℝ) :
    finTvDist P_i P_j ≤ finTvDist T_i T_j + finTvDist T_i P_i + finTvDist T_j P_j := by
  have h1 : finTvDist P_i P_j ≤ finTvDist P_i T_i + finTvDist T_i P_j :=
    finTvDist_triangle P_i T_i P_j
  have h2 : finTvDist T_i P_j ≤ finTvDist T_i T_j + finTvDist T_j P_j :=
    finTvDist_triangle T_i T_j P_j
  rw [finTvDist_comm P_i T_i] at h1
  linarith

end TotalVariation

/-! ### 2. Chernoff Distance and Sason's Inequality -/

section ChernoffAndSason

variable {X : Type*} [Fintype X]

/-- The Bhattacharyya coefficient (Hellinger affinity at order $1/2$)
$\mathrm{BC}(P, Q) = \sum_{a \in X} \sqrt{P(a)} \sqrt{Q(a)}$ on a finite alphabet $X$. -/
def bhattacharyyaCoeff (P Q : X → ℝ) : ℝ :=
  ∑ a : X, Real.sqrt (P a) * Real.sqrt (Q a)

/-- Unfolding formula for `bhattacharyyaCoeff`. -/
lemma bhattacharyyaCoeff_def (P Q : X → ℝ) :
    bhattacharyyaCoeff P Q = ∑ a : X, Real.sqrt (P a) * Real.sqrt (Q a) := by
  unfold bhattacharyyaCoeff; rfl

/-- The Bhattacharyya coefficient is nonnegative. -/
lemma bhattacharyyaCoeff_nonneg (P Q : X → ℝ) : 0 ≤ bhattacharyyaCoeff P Q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The Chernoff affinity (moment-generating sum)
$\sum_{a \in X} P(a)^\lambda Q(a)^{1-\lambda}$ of order $\lambda \in \mathbb{R}$ between
$P, Q : X \to \mathbb{R}$. -/
def chernoffAffinity (P Q : X → ℝ) (lam : ℝ) : ℝ :=
  ∑ a : X, P a ^ lam * Q a ^ (1 - lam)

/-- Unfolding formula for `chernoffAffinity`. -/
lemma chernoffAffinity_def (P Q : X → ℝ) (lam : ℝ) :
    chernoffAffinity P Q lam = ∑ a : X, P a ^ lam * Q a ^ (1 - lam) := by
  unfold chernoffAffinity; rfl

/-- For nonnegative distributions $P, Q$, `chernoffAffinity P Q lam` is nonnegative for every
$\lambda \in \mathbb{R}$. -/
lemma chernoffAffinity_nonneg {P Q : X → ℝ} (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) (lam : ℝ) :
    0 ≤ chernoffAffinity P Q lam :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg (Real.rpow_nonneg (hP a) lam) (Real.rpow_nonneg (hQ a) (1 - lam))

/-- At $\lambda = 1 / 2$, the Chernoff affinity equals the Bhattacharyya coefficient
$\sum_{a \in X} \sqrt{P(a)} \sqrt{Q(a)}$. -/
lemma chernoffAffinity_one_half (P Q : X → ℝ) :
    chernoffAffinity P Q (1 / 2) = bhattacharyyaCoeff P Q := by
  rw [chernoffAffinity_def, bhattacharyyaCoeff_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private lemma rpow_mul_rpow_le_weighted {p q lam : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    p ^ lam * q ^ (1 - lam) ≤ lam * p + (1 - lam) * q := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp
  rcases hlam1.eq_or_lt with rfl | hlam_lt
  · simp
  rcases hp.eq_or_lt with rfl | hp_pos
  · rw [Real.zero_rpow hlam_pos.ne', zero_mul, mul_zero, zero_add]
    exact mul_nonneg (sub_nonneg.mpr hlam1) hq
  rcases hq.eq_or_lt with rfl | hq_pos
  · rw [Real.zero_rpow (sub_pos.mpr hlam_lt).ne', mul_zero, mul_zero, add_zero]
    exact mul_nonneg hlam0 hp_pos.le
  set m : ℝ := lam * p + (1 - lam) * q
  have hm_pos : 0 < m := by positivity
  have h1 : Real.log (p / m) ≤ p / m - 1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hm_pos)
  have h2 : Real.log (q / m) ≤ q / m - 1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hm_pos)
  have hlin : lam * Real.log (p / m) + (1 - lam) * Real.log (q / m) ≤ 0 := by
    have hmul : lam * (p / m - 1) + (1 - lam) * (q / m - 1) = 0 := by
      dsimp [m]; field_simp [hm_pos.ne']; ring
    have h1' := mul_le_mul_of_nonneg_left h1 hlam0
    have h2' := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlam1)
    linarith
  have hlog_prod :
      Real.log (p ^ lam * q ^ (1 - lam) / m) =
        lam * Real.log (p / m) + (1 - lam) * Real.log (q / m) := by
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hq_pos _)).ne'
        hm_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hp_pos _).ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_rpow hp_pos, Real.log_rpow hq_pos, Real.log_div hp_pos.ne' hm_pos.ne',
      Real.log_div hq_pos.ne' hm_pos.ne']
    ring
  rw [← hlog_prod] at hlin
  have hle1 : p ^ lam * q ^ (1 - lam) / m ≤ 1 := by
    by_contra! hgt
    have : 0 < Real.log (p ^ lam * q ^ (1 - lam) / m) := Real.log_pos hgt
    linarith
  exact (div_le_one hm_pos).mp hle1

/-- For probability distributions $P, Q$ on $X$ and $\lambda \in [0, 1]$, the Chernoff affinity is
at most $1$. -/
lemma chernoffAffinity_le_one {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    chernoffAffinity P Q lam ≤ 1 := by
  rw [chernoffAffinity_def]
  have hle : ∑ a : X, P a ^ lam * Q a ^ (1 - lam) ≤ ∑ a : X, (lam * P a + (1 - lam) * Q a) :=
    Finset.sum_le_sum fun a _ ↦
      rpow_mul_rpow_le_weighted (hP.nonneg a) (hQ.nonneg a) hlam.1 hlam.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.sum_eq_one,
    hQ.sum_eq_one] at hle
  linarith

/-- Base-$2$ **Chernoff distance** between two distributions $P, Q$ on a finite alphabet $X$,
defined as $C(P, Q) = -\inf_{\lambda \in [0, 1]} \log_2 \left(\sum_{a \in X} P(a)^\lambda
Q(a)^{1-\lambda}\right) = -\log_2 \left(\inf_{\lambda \in [0, 1]} \sum_{a \in X} P(a)^\lambda
Q(a)^{1-\lambda}\right)$. When $P$ and $Q$ have disjoint supports (`finTvDist P Q = 1`),
`echernoffDist` captures the extended value $\top = +\infty$. -/
def chernoffDist (P Q : X → ℝ) : ℝ :=
  -Real.logb 2 (sInf (chernoffAffinity P Q '' Set.Icc 0 1))

/-- Unfolding formula for `chernoffDist`. -/
lemma chernoffDist_def (P Q : X → ℝ) :
    chernoffDist P Q = -Real.logb 2 (sInf (chernoffAffinity P Q '' Set.Icc 0 1)) := by
  unfold chernoffDist; rfl

/-- Extended-nonnegative base-$2$ **Chernoff distance** on `ℝ≥0∞`, equal to `⊤` when
$\inf_{\lambda \in [0, 1]} \mathrm{chernoffAffinity}(P, Q, \lambda) \le 0$ and
`ENNReal.ofReal (chernoffDist P Q)` otherwise. -/
def echernoffDist (P Q : X → ℝ) : ℝ≥0∞ :=
  if sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ 0 then ⊤
  else ENNReal.ofReal (chernoffDist P Q)

/-- Unfolding formula for `echernoffDist`. -/
lemma echernoffDist_def (P Q : X → ℝ) :
    echernoffDist P Q =
      if sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ 0 then ⊤
      else ENNReal.ofReal (chernoffDist P Q) := by
  unfold echernoffDist; rfl

/-- For nonnegative functions $P, Q : X \to \mathbb{R}$, the image of $[0, 1]$ under
`chernoffAffinity P Q` is bounded below by $0$. -/
lemma bddBelow_image_chernoffAffinity {P Q : X → ℝ} (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) :
    BddBelow (chernoffAffinity P Q '' Set.Icc 0 1) :=
  ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact chernoffAffinity_nonneg hP hQ lam⟩

/-- For nonnegative functions $P, Q : X \to \mathbb{R}$, the infimum of `chernoffAffinity P Q` over
$[0, 1]$ is nonnegative. -/
lemma sInf_chernoffAffinity_nonneg {P Q : X → ℝ} (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) :
    0 ≤ sInf (chernoffAffinity P Q '' Set.Icc 0 1) :=
  le_csInf (Set.Nonempty.image _ ⟨0, by norm_num⟩)
    (by rintro _ ⟨lam, _, rfl⟩; exact chernoffAffinity_nonneg hP hQ lam)

/-- For nonnegative functions $P, Q : X \to \mathbb{R}$ and any $\lambda \in [0, 1]$,
$\inf_{\mu \in [0, 1]} \mathrm{chernoffAffinity}(P, Q, \mu) \le
\mathrm{chernoffAffinity}(P, Q, \lambda)$. -/
lemma sInf_chernoffAffinity_le {P Q : X → ℝ} (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ chernoffAffinity P Q lam :=
  csInf_le (bddBelow_image_chernoffAffinity hP hQ) ⟨lam, hlam, rfl⟩

/-- The real-valued Chernoff distance `chernoffDist P Q` is nonnegative for all probability
distributions $P, Q$. -/
lemma chernoffDist_nonneg {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    0 ≤ chernoffDist P Q := by
  have h0 : 0 ≤ sInf (chernoffAffinity P Q '' Set.Icc 0 1) :=
    sInf_chernoffAffinity_nonneg hP.nonneg hQ.nonneg
  have h1 : sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ 1 :=
    (sInf_chernoffAffinity_le hP.nonneg hQ.nonneg (lam := 0) ⟨by norm_num, by norm_num⟩).trans
      (chernoffAffinity_le_one hP hQ (lam := 0) ⟨by norm_num, by norm_num⟩)
  rw [chernoffDist_def]
  rcases h0.eq_or_lt with h0_eq | h0_pos
  · rw [← h0_eq, Real.logb_zero, neg_zero]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0_pos.le h1) hlog2_pos.le

/-- **Kraft–Le Cam Bhattacharyya bound.** For any two probability distributions $P, Q$ on a finite
alphabet $X$,
$$\mathrm{BC}(P, Q)^2 \le 1 - V(P, Q)^2.$$ -/
theorem bhattacharyyaCoeff_sq_le_one_sub_finTvDist_sq {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    bhattacharyyaCoeff P Q ^ 2 ≤ 1 - finTvDist P Q ^ 2 := by
  let u : X → ℝ := fun a ↦ |Real.sqrt (P a) - Real.sqrt (Q a)|
  let v : X → ℝ := fun a ↦ Real.sqrt (P a) + Real.sqrt (Q a)
  have huv : ∀ a : X, u a * v a = |P a - Q a| := fun a ↦ by
    dsimp only [u, v]
    have hpos : |Real.sqrt (P a) + Real.sqrt (Q a)| = Real.sqrt (P a) + Real.sqrt (Q a) :=
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hdiff :
        (Real.sqrt (P a) - Real.sqrt (Q a)) * (Real.sqrt (P a) + Real.sqrt (Q a)) = P a - Q a := by
      calc
        (Real.sqrt (P a) - Real.sqrt (Q a)) * (Real.sqrt (P a) + Real.sqrt (Q a)) =
            Real.sqrt (P a) ^ 2 - Real.sqrt (Q a) ^ 2 := by ring
        _ = P a - Q a := by rw [Real.sq_sqrt (hP.nonneg a), Real.sq_sqrt (hQ.nonneg a)]
    rw [← hpos, ← abs_mul, hdiff]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) u v
  simp_rw [huv] at hcs
  have hu2 : ∑ a : X, u a ^ 2 = 2 - 2 * bhattacharyyaCoeff P Q := by
    have hpt : ∀ a : X, u a ^ 2 = P a + Q a - 2 * (Real.sqrt (P a) * Real.sqrt (Q a)) := fun a ↦ by
      dsimp only [u]
      rw [sq_abs, sub_sq, Real.sq_sqrt (hP.nonneg a), Real.sq_sqrt (hQ.nonneg a)]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP.sum_eq_one, hQ.sum_eq_one, bhattacharyyaCoeff_def]
    ring
  have hv2 : ∑ a : X, v a ^ 2 = 2 + 2 * bhattacharyyaCoeff P Q := by
    have hpt : ∀ a : X, v a ^ 2 = P a + Q a + 2 * (Real.sqrt (P a) * Real.sqrt (Q a)) := fun a ↦ by
      dsimp only [v]
      rw [add_sq, Real.sq_sqrt (hP.nonneg a), Real.sq_sqrt (hQ.nonneg a)]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP.sum_eq_one, hQ.sum_eq_one, bhattacharyyaCoeff_def]
    ring
  rw [hu2, hv2] at hcs
  have htv : ∑ a : X, |P a - Q a| = 2 * finTvDist P Q := by
    rw [finTvDist_apply]; ring
  rw [htv] at hcs
  nlinarith

/-- If two probability distributions $P, Q$ on a finite alphabet $X$ satisfy $V(P, Q) < 1$, then
they have overlapping support: there exists $a \in X$ with $0 < P(a)$ and $0 < Q(a)$. -/
lemma exists_pos_mul_pos_of_finTvDist_lt_one {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hlt : finTvDist P Q < 1) :
    ∃ a : X, 0 < P a ∧ 0 < Q a := by
  by_contra! hdisj
  have habs : ∀ a : X, |P a - Q a| = P a + Q a := fun a ↦ by
    rcases (hP.nonneg a).eq_or_lt with hPa | hPa
    · rw [← hPa, zero_sub, zero_add, abs_neg, abs_of_nonneg (hQ.nonneg a)]
    · have hQa : Q a = 0 := le_antisymm (hdisj a hPa) (hQ.nonneg a)
      rw [hQa, sub_zero, add_zero, abs_of_pos hPa]
  have htv : finTvDist P Q = 1 := by
    rw [finTvDist_apply]
    simp_rw [habs, Finset.sum_add_distrib, hP.sum_eq_one, hQ.sum_eq_one]
    ring
  linarith

/-- When two probability distributions $P, Q$ on a finite alphabet $X$ satisfy $V(P, Q) < 1$, the
infimum $\inf_{\lambda \in [0, 1]} \sum_{a \in X} P(a)^\lambda Q(a)^{1-\lambda}$ is strictly
positive. -/
lemma sInf_chernoffAffinity_pos_of_finTvDist_lt_one {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hlt : finTvDist P Q < 1) :
    0 < sInf (chernoffAffinity P Q '' Set.Icc 0 1) := by
  obtain ⟨a₀, hPa₀, hQa₀⟩ := exists_pos_mul_pos_of_finTvDist_lt_one hP hQ hlt
  let m : ℝ := min (P a₀) (Q a₀)
  have hm_pos : 0 < m := lt_min hPa₀ hQa₀
  refine lt_of_lt_of_le hm_pos (le_csInf (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_)
  rintro _ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
  have hsingle : P a₀ ^ lam * Q a₀ ^ (1 - lam) ≤ chernoffAffinity P Q lam := by
    rw [chernoffAffinity_def]
    exact Finset.single_le_sum
      (fun a _ ↦ mul_nonneg (Real.rpow_nonneg (hP.nonneg a) _) (Real.rpow_nonneg (hQ.nonneg a) _))
      (Finset.mem_univ a₀)
  have hm_le : m ≤ P a₀ ^ lam * Q a₀ ^ (1 - lam) := by
    have h1 : m ^ lam ≤ P a₀ ^ lam :=
      Real.rpow_le_rpow hm_pos.le (min_le_left _ _) hlam0
    have h2 : m ^ (1 - lam) ≤ Q a₀ ^ (1 - lam) :=
      Real.rpow_le_rpow hm_pos.le (min_le_right _ _) (sub_nonneg.mpr hlam1)
    calc
      m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
      _ = m ^ (lam + (1 - lam)) := by ring_nf
      _ = m ^ lam * m ^ (1 - lam) := Real.rpow_add hm_pos lam (1 - lam)
      _ ≤ P a₀ ^ lam * Q a₀ ^ (1 - lam) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hPa₀.le _)
  exact hm_le.trans hsingle

/-- **Sason's inequality between Chernoff distance and total variation (`\eqref{eq:Sason_ineq}`).**
For any two probability distributions $P, Q$ on a finite alphabet $X$ with overlapping support
($V(P, Q) < 1$, so $C(P, Q) < +\infty$),
$$C(P, Q) \ge -\frac{1}{2} \log_2 \left(1 - V(P, Q)^2\right).$$ -/
theorem chernoffDist_ge_neg_half_logb_one_sub_sq {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hlt : finTvDist P Q < 1) :
    -(1 / 2 : ℝ) * Real.logb 2 (1 - finTvDist P Q ^ 2) ≤ chernoffDist P Q := by
  have htv_nn : 0 ≤ finTvDist P Q := finTvDist_nonneg P Q
  have hbc_sq := bhattacharyyaCoeff_sq_le_one_sub_finTvDist_sq hP hQ
  have hinf_le_bc : sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ bhattacharyyaCoeff P Q := by
    rw [← chernoffAffinity_one_half]
    exact sInf_chernoffAffinity_le hP.nonneg hQ.nonneg ⟨by norm_num, by norm_num⟩
  have hpos_inf : 0 < sInf (chernoffAffinity P Q '' Set.Icc 0 1) :=
    sInf_chernoffAffinity_pos_of_finTvDist_lt_one hP hQ hlt
  have hinf_sq :
      sInf (chernoffAffinity P Q '' Set.Icc 0 1) ^ 2 ≤ 1 - finTvDist P Q ^ 2 := by
    have hsq_le :
        sInf (chernoffAffinity P Q '' Set.Icc 0 1) ^ 2 ≤ bhattacharyyaCoeff P Q ^ 2 :=
      pow_le_pow_left₀ hpos_inf.le hinf_le_bc 2
    exact hsq_le.trans hbc_sq
  have hlog_le :
      Real.log (sInf (chernoffAffinity P Q '' Set.Icc 0 1) ^ 2) ≤
        Real.log (1 - finTvDist P Q ^ 2) :=
    Real.log_le_log (sq_pos_of_pos hpos_inf) hinf_sq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [chernoffDist_def, Real.logb, Real.logb]
  have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlog_le
  rw [mul_div_assoc] at hdiv
  linarith

/-- When $V(P, Q) = 1$, the extended Chernoff distance equals $\top$. -/
lemma echernoffDist_eq_top_of_finTvDist_eq_one {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (heq : finTvDist P Q = 1) :
    echernoffDist P Q = ⊤ := by
  have hbc_sq := bhattacharyyaCoeff_sq_le_one_sub_finTvDist_sq hP hQ
  rw [heq, one_pow, sub_self] at hbc_sq
  have hbc0 : bhattacharyyaCoeff P Q = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hbc_sq (sq_nonneg _))
  have hinf_le_bc : sInf (chernoffAffinity P Q '' Set.Icc 0 1) ≤ bhattacharyyaCoeff P Q := by
    rw [← chernoffAffinity_one_half]
    exact sInf_chernoffAffinity_le hP.nonneg hQ.nonneg (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [echernoffDist_def, ite_eq_left (hinf_le_bc.trans_eq hbc0)]

/-- When $V(P, Q) < 1$, `echernoffDist P Q = ENNReal.ofReal (chernoffDist P Q)`. -/
lemma echernoffDist_eq_ofReal_of_finTvDist_lt_one {P Q : X → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hlt : finTvDist P Q < 1) :
    echernoffDist P Q = ENNReal.ofReal (chernoffDist P Q) := by
  have hpos := sInf_chernoffAffinity_pos_of_finTvDist_lt_one hP hQ hlt
  rw [echernoffDist_def, ite_eq_right (not_le.mpr hpos)]

/-- **Unconditional extended Sason inequality (`\eqref{eq:Sason_ineq}`).**
For all probability distributions $P, Q$ on $X$ (including disjoint-support pairs where
$V(P, Q) = 1$ and both sides evaluate to $\top$),
$$\text{if } V(P, Q) = 1 \text{ then } \top \text{ else }
  \mathrm{ENNReal.ofReal}\left(-\frac{1}{2} \log_2(1 - V(P, Q)^2)\right)
  \le \mathrm{echernoffDist}(P, Q).$$ -/
theorem echernoffDist_ge_sason {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    (if finTvDist P Q = 1 then ⊤
     else ENNReal.ofReal (-(1 / 2 : ℝ) * Real.logb 2 (1 - finTvDist P Q ^ 2))) ≤
      echernoffDist P Q := by
  rcases (finTvDist_le_one hP hQ).eq_or_lt with h1 | hlt
  · rw [ite_eq_left h1, echernoffDist_eq_top_of_finTvDist_eq_one hP hQ h1]
  · rw [ite_eq_right hlt.ne, echernoffDist_eq_ofReal_of_finTvDist_lt_one hP hQ hlt]
    exact ENNReal.ofReal_le_ofReal (chernoffDist_ge_neg_half_logb_one_sub_sq hP hQ hlt)

end ChernoffAndSason

/-! ### 3. Minimum Pairwise Distances and Error-Exponent Comparisons -/

section PairwiseDistances

variable {M : ℕ} {X : Type*}

/-- The set of distinct ordered hypothesis pairs $\{(i, j) \in \mathrm{Fin}\,M \times
\mathrm{Fin}\,M \mid i \ne j\}$. -/
def offDiagPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)

/-- For $M \ge 2$, the set `offDiagPairs M` of distinct ordered pairs is nonempty. -/
lemma offDiagPairs_nonempty (hM : 2 ≤ M) : (offDiagPairs M).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs]

/-- Membership characterization for `offDiagPairs M`. -/
@[simp, grind =]
lemma mem_offDiagPairs_iff {p : Fin M × Fin M} :
    p ∈ offDiagPairs M ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs]

/-- For $M \ge 2$ and $i \in \mathrm{Fin}\,M$, the punctured set `Finset.univ.erase i` is
nonempty. -/
lemma univ_erase_nonempty (hM : 2 ≤ M) (i : Fin M) :
    (Finset.univ.erase i).Nonempty := by
  by_cases hi : i = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    rw [hi]
    simp
  · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩

variable [Fintype X]

/-- Minimum pairwise total variation distance $\min_{i \ne j} V(P_i, P_j)$ across $M \ge 2$
distributions $P_1, \dots, P_M$ on a finite alphabet $X$. -/
def minPairwiseTvDist (hM : 2 ≤ M) (P : Fin M → X → ℝ) : ℝ :=
  (offDiagPairs M).inf' (offDiagPairs_nonempty hM) (fun p ↦ finTvDist (P p.1) (P p.2))

/-- Unfolding formula for `minPairwiseTvDist`. -/
lemma minPairwiseTvDist_def (hM : 2 ≤ M) (P : Fin M → X → ℝ) :
    minPairwiseTvDist hM P =
      (offDiagPairs M).inf' (offDiagPairs_nonempty hM) (fun p ↦ finTvDist (P p.1) (P p.2)) := by
  unfold minPairwiseTvDist; rfl

/-- For any distinct indices $i \ne j$, $\min_{k \ne l} V(P_k, P_l) \le V(P_i, P_j)$. -/
lemma minPairwiseTvDist_le (hM : 2 ≤ M) (P : Fin M → X → ℝ) {i j : Fin M} (hij : i ≠ j) :
    minPairwiseTvDist hM P ≤ finTvDist (P i) (P j) := by
  rw [minPairwiseTvDist_def]
  exact Finset.inf'_le (f := fun p : Fin M × Fin M ↦ finTvDist (P p.1) (P p.2))
    (mem_offDiagPairs_iff (p := (i, j)).mpr hij)

/-- A real number $c$ is at most $\min_{i \ne j} V(P_i, P_j)$ if and only if $c \le V(P_i, P_j)$
for all $i \ne j$. -/
lemma le_minPairwiseTvDist_iff (hM : 2 ≤ M) (P : Fin M → X → ℝ) {c : ℝ} :
    c ≤ minPairwiseTvDist hM P ↔ ∀ i j : Fin M, i ≠ j → c ≤ finTvDist (P i) (P j) := by
  rw [minPairwiseTvDist_def, Finset.le_inf'_iff]
  exact ⟨fun h i j hij ↦ h (i, j) (mem_offDiagPairs_iff.mpr hij),
    fun h p hp ↦ h p.1 p.2 (mem_offDiagPairs_iff.mp hp)⟩

/-- There exists an off-diagonal pair $(i, j)$ attaining `minPairwiseTvDist hM P`. -/
lemma exists_eq_minPairwiseTvDist (hM : 2 ≤ M) (P : Fin M → X → ℝ) :
    ∃ i j : Fin M, i ≠ j ∧ minPairwiseTvDist hM P = finTvDist (P i) (P j) := by
  rw [minPairwiseTvDist_def]
  obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
    (fun p : Fin M × Fin M ↦ finTvDist (P p.1) (P p.2))
  exact ⟨i, j, mem_offDiagPairs_iff.mp hij, heq⟩

/-- Minimum pairwise total variation distance is nonnegative. -/
lemma minPairwiseTvDist_nonneg (hM : 2 ≤ M) (P : Fin M → X → ℝ) :
    0 ≤ minPairwiseTvDist hM P :=
  (le_minPairwiseTvDist_iff hM P).mpr fun i j _ ↦ finTvDist_nonneg (P i) (P j)

/-- For a family of probability distributions $P : \mathrm{Fin}\,M \to X \to \mathbb{R}$,
$\min_{i \ne j} V(P_i, P_j) \le 1$. -/
lemma minPairwiseTvDist_le_one (hM : 2 ≤ M) {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i)) :
    minPairwiseTvDist hM P ≤ 1 := by
  have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by simp
  exact (minPairwiseTvDist_le hM P h01).trans (finTvDist_le_one (hP _) (hP _))

/-- Minimum pairwise Chernoff distance $\min_{i \ne j} C(P_i, P_j)$ across $M \ge 2$
distributions $P_1, \dots, P_M$ on a finite alphabet $X$. -/
def minPairwiseChernoffDist (hM : 2 ≤ M) (P : Fin M → X → ℝ) : ℝ :=
  (offDiagPairs M).inf' (offDiagPairs_nonempty hM) (fun p ↦ chernoffDist (P p.1) (P p.2))

/-- Unfolding formula for `minPairwiseChernoffDist`. -/
lemma minPairwiseChernoffDist_def (hM : 2 ≤ M) (P : Fin M → X → ℝ) :
    minPairwiseChernoffDist hM P =
      (offDiagPairs M).inf' (offDiagPairs_nonempty hM) (fun p ↦ chernoffDist (P p.1) (P p.2)) := by
  unfold minPairwiseChernoffDist; rfl

/-- For any distinct indices $i \ne j$, $\min_{k \ne l} C(P_k, P_l) \le C(P_i, P_j)$. -/
lemma minPairwiseChernoffDist_le (hM : 2 ≤ M) (P : Fin M → X → ℝ) {i j : Fin M} (hij : i ≠ j) :
    minPairwiseChernoffDist hM P ≤ chernoffDist (P i) (P j) := by
  rw [minPairwiseChernoffDist_def]
  exact Finset.inf'_le (f := fun p : Fin M × Fin M ↦ chernoffDist (P p.1) (P p.2))
    (mem_offDiagPairs_iff (p := (i, j)).mpr hij)

/-- A real number $c$ is at most $\min_{i \ne j} C(P_i, P_j)$ if and only if $c \le C(P_i, P_j)$
for all $i \ne j$. -/
lemma le_minPairwiseChernoffDist_iff (hM : 2 ≤ M) (P : Fin M → X → ℝ) {c : ℝ} :
    c ≤ minPairwiseChernoffDist hM P ↔ ∀ i j : Fin M, i ≠ j → c ≤ chernoffDist (P i) (P j) := by
  rw [minPairwiseChernoffDist_def, Finset.le_inf'_iff]
  exact ⟨fun h i j hij ↦ h (i, j) (mem_offDiagPairs_iff.mpr hij),
    fun h p hp ↦ h p.1 p.2 (mem_offDiagPairs_iff.mp hp)⟩

/-- **First error-exponent comparison (`\eqref{eq:dgl_exponent}`).** For any family of
distributions $P : \mathrm{Fin}\,M \to X \to \mathbb{R}$ ($M \ge 2$) with
$\min_{i \ne j} V(P_i, P_j) < 1$,
$$\frac{\min_{i \ne j} V(P_i, P_j)^2}{2} \le
  -\frac{\ln\left(1 - \min_{i \ne j} V(P_i, P_j)^2\right)}{2}.$$ -/
theorem half_minPairwiseTvDist_sq_le_neg_half_log (hM : 2 ≤ M) (P : Fin M → X → ℝ)
    (hlt : minPairwiseTvDist hM P < 1) :
    minPairwiseTvDist hM P ^ 2 / 2 ≤ -Real.log (1 - minPairwiseTvDist hM P ^ 2) / 2 := by
  have hnn : 0 ≤ minPairwiseTvDist hM P := minPairwiseTvDist_nonneg hM P
  have hpos : 0 < 1 - minPairwiseTvDist hM P ^ 2 := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- **Second error-exponent comparison (`\eqref{eq:bayes_exponent}`).** For any family of
probability distributions $P : \mathrm{Fin}\,M \to X \to \mathbb{R}$ ($M \ge 2$) with pairwise
non-orthogonal supports ($V(P_i, P_j) < 1$ for all $i \ne j$, so $C(P_i, P_j)$ is finite),
$$-\frac{\ln\left(1 - \min_{i \ne j} V(P_i, P_j)^2\right)}{2} \le
  \min_{i \ne j} C(P_i, P_j) \ln 2.$$ -/
theorem neg_half_log_one_sub_minPairwiseTvDist_sq_le_chernoff (hM : 2 ≤ M)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    (hlt : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1) :
    -Real.log (1 - minPairwiseTvDist hM P ^ 2) / 2 ≤
      minPairwiseChernoffDist hM P * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← div_le_iff₀ hlog2_pos, le_minPairwiseChernoffDist_iff]
  intro i j hij
  have htv_lt : finTvDist (P i) (P j) < 1 := hlt i j hij
  refine le_trans ?_ (chernoffDist_ge_neg_half_logb_one_sub_sq (hP i) (hP j) htv_lt)
  have hmin_le : minPairwiseTvDist hM P ≤ finTvDist (P i) (P j) :=
    minPairwiseTvDist_le hM P hij
  have hmin_nn : 0 ≤ minPairwiseTvDist hM P := minPairwiseTvDist_nonneg hM P
  have hpos_ij : 0 < 1 - finTvDist (P i) (P j) ^ 2 := by nlinarith
  have hsub_le : 1 - finTvDist (P i) (P j) ^ 2 ≤ 1 - minPairwiseTvDist hM P ^ 2 := by
    nlinarith
  have hlog_le :
      Real.log (1 - finTvDist (P i) (P j) ^ 2) ≤
        Real.log (1 - minPairwiseTvDist hM P ^ 2) :=
    Real.log_le_log hpos_ij hsub_le
  have hdiv_le :
      Real.log (1 - finTvDist (P i) (P j) ^ 2) / Real.log 2 ≤
        Real.log (1 - minPairwiseTvDist hM P ^ 2) / Real.log 2 :=
    (div_le_div_iff_of_pos_right hlog2_pos).mpr hlog_le
  have hrew :
      -Real.log (1 - minPairwiseTvDist hM P ^ 2) / 2 / Real.log 2 =
        -(1 / 2) * (Real.log (1 - minPairwiseTvDist hM P ^ 2) / Real.log 2) := by ring
  rw [Real.logb]
  linarith

/-- Minimum pairwise total variation distance $\min_{j \ne i} V(T_i, T_j)$ from a fixed
hypothesis $i \in \mathrm{Fin}\,M$ ($M \ge 2$) to all other hypotheses $j \ne i$. -/
def minPairwiseTvDistFrom (hM : 2 ≤ M) (T : Fin M → X → ℝ) (i : Fin M) : ℝ :=
  (Finset.univ.erase i).inf' (univ_erase_nonempty hM i) (fun j ↦ finTvDist (T i) (T j))

/-- Unfolding formula for `minPairwiseTvDistFrom`. -/
lemma minPairwiseTvDistFrom_def (hM : 2 ≤ M) (T : Fin M → X → ℝ) (i : Fin M) :
    minPairwiseTvDistFrom hM T i =
      (Finset.univ.erase i).inf' (univ_erase_nonempty hM i) (fun j ↦ finTvDist (T i) (T j)) := by
  unfold minPairwiseTvDistFrom; rfl

/-- For any $j \ne i$, $\min_{k \ne i} V(T_i, T_k) \le V(T_i, T_j)$. -/
lemma minPairwiseTvDistFrom_le (hM : 2 ≤ M) (T : Fin M → X → ℝ) {i j : Fin M} (hij : j ≠ i) :
    minPairwiseTvDistFrom hM T i ≤ finTvDist (T i) (T j) := by
  rw [minPairwiseTvDistFrom_def]
  exact Finset.inf'_le (f := fun k : Fin M ↦ finTvDist (T i) (T k))
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

/-- A real number $c$ is at most $\min_{j \ne i} V(T_i, T_j)$ if and only if $c \le V(T_i, T_j)$
for all $j \ne i$. -/
lemma le_minPairwiseTvDistFrom_iff (hM : 2 ≤ M) (T : Fin M → X → ℝ) (i : Fin M) {c : ℝ} :
    c ≤ minPairwiseTvDistFrom hM T i ↔ ∀ j : Fin M, j ≠ i → c ≤ finTvDist (T i) (T j) := by
  rw [minPairwiseTvDistFrom_def, Finset.le_inf'_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
    fun h j hj ↦ h j (Finset.mem_erase.mp hj).1⟩

/-- The global minimum $\min_{k \ne l} V(T_k, T_l)$ is at most the single-row minimum
$\min_{j \ne i} V(T_i, T_j)$ for every $i \in \mathrm{Fin}\,M$. -/
lemma minPairwiseTvDist_le_minPairwiseTvDistFrom (hM : 2 ≤ M) (T : Fin M → X → ℝ) (i : Fin M) :
    minPairwiseTvDist hM T ≤ minPairwiseTvDistFrom hM T i := by
  rw [le_minPairwiseTvDistFrom_iff]
  intro j hj
  exact minPairwiseTvDist_le hM T hj.symm

end PairwiseDistances

end Papers.arxiv_2108_12607
