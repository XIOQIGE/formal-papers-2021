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

public import Papers.arxiv_2108_12607.ClassificationBounds

import PaperLib.Probability.Concentration.EmpiricalPMF

/-!
# DGL Test-Based Statistical Classification: Large Alphabet Case (`arXiv:2108.12607v1`)

This module formalizes the sound results of Section III-B (Large Alphabet Case) of Hüseyin Afşer,
*Statistical Classification via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds*
(`arXiv:2108.12607v1`):

1. **Linear Alphabet Scaling Threshold (`\eqref{eq:lin_scale}`)**:
   - Equivalence `linearAlphabetScaling_iff_pos_exponent` characterizing when the alphabet-size
     penalty $\frac{|\mathcal{X}| \ln 2}{n}$ in Corollary 1 is strictly smaller than the leading
     exponent $\frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2(2 + \sqrt{\alpha})^2}$.
2. **Large-Alphabet Margin and Proposition 2 Specialization (`\eqref{eq:delta_2}`)**:
   - Optimal large-alphabet margin `optimalDeltaLargeAlphabet` (`\eqref{eq:delta_2}`), exponent
     equalization (`optimalDeltaLargeAlphabet_exponents_eq`), and Proposition 2 specialization
     at $\epsilon(\alpha) = \frac{|\mathcal{X}|}{|\mathcal{X}| + 2\sqrt{\alpha}}$
     (`minPairwiseTvDist_sq_ge_of_eps_largeAlphabet`).
3. **Unconditional Corollary 2 and Large-Alphabet Source Family**:
   - Deterministic good-training event `corollary2GoodTrainingEvent` (`\Phi_{\mathrm{Cor2}}`),
     three-part plug-in bound (`corollary2_plugIn_error_and_training_bound`), full joint
     training-test Bayesian classification bound (`corollary2_joint_bayesian_error_le`) without
     artificial strict separation assumptions, and exponent substitution
     (`corollary2_exponent_bound_le`).
   - Block-partitioned large-alphabet family `kellyLargeAlphabetDist` (lines 334–340) on
     $\mathcal{X} = \mathrm{Fin}\,M \times \mathrm{Fin}\,b$ with exact pairwise separation
     $\min_{i \ne j} V(P_i, P_j) = \frac{c - 1}{M - 1}$ and concrete intended-domain witness
     `corollary2_kellyLargeAlphabetDist_nonvacuous` with $|\mathcal{X}| = 1200 > n = 1000$.

## Main declarations

- `Papers.arxiv_2108_12607.linearAlphabetScaling_iff_pos_exponent`
- `Papers.arxiv_2108_12607.optimalDeltaLargeAlphabet`,
  `Papers.arxiv_2108_12607.optimalDeltaLargeAlphabet_exponents_eq`,
  `Papers.arxiv_2108_12607.minPairwiseTvDist_sq_ge_of_eps_largeAlphabet`
- `Papers.arxiv_2108_12607.corollary2GoodTrainingEvent`,
  `Papers.arxiv_2108_12607.corollary2_plugIn_error_and_training_bound`,
  `Papers.arxiv_2108_12607.corollary2_joint_bayesian_error_le`,
  `Papers.arxiv_2108_12607.corollary2_exponent_bound_le`
- `Papers.arxiv_2108_12607.kellyLargeAlphabetDist`,
  `Papers.arxiv_2108_12607.isProbDist_kellyLargeAlphabetDist`,
  `Papers.arxiv_2108_12607.minPairwiseTvDist_kellyLargeAlphabetDist_eq`,
  `Papers.arxiv_2108_12607.corollary2_kellyLargeAlphabetDist_nonvacuous`

## Source correspondence

- Section III-B of `Afser2020.tex` (`\eqref{eq:lin_scale}`,
  `\eqref{eq:delta_2}`, block-partitioned source family at lines 334–340).

## Formalization Notes

- Proposition 3 (`\eqref{eq:phi_bound_2}`), `\eqref{eq:phi_upper_bound_2}`, and Theorem 2
  (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`) treat random empirical distributions
  $T_i = \hat{T}_i(\omega_{\mathrm{train}})$ as deterministic constants inside Hoeffding and
  unquantified upper bounds; their formal refutations appear in
  `Papers.arxiv_2108_12607.RefutedLargeAlphabet` (see `README.md#formalization-notes`). Corollary
  2 is proved
  here directly and unconditionally via `corollary2GoodTrainingEvent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Linear Alphabet Scaling Threshold and Large-Alphabet Optimal Margin -/

section LargeAlphabetBounds

variable {M N n : ℕ} {X Ω_train : Type*} [Fintype X]

/-- **Linear alphabet scaling threshold (`\eqref{eq:lin_scale}`, Section III-B, line 285).**
For $n > 0$, the alphabet-growth penalty $\frac{|\mathcal{X}| \ln 2}{n}$ in Corollary 1 is
strictly smaller than the leading exponent
$\frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2(2 + \sqrt{\alpha})^2}$ if and only if
$$|\mathcal{X}| < n \left( \frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2 \ln 2
  \left(2 + \sqrt{\alpha}\right)^2} \right).$$ -/
theorem linearAlphabetScaling_iff_pos_exponent (hM : 2 ≤ M) (N : ℕ) {n : ℕ} (hn : 0 < n)
    (P : Fin M → X → ℝ) :
    (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ) <
        trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) ↔
      (Fintype.card X : ℝ) <
        (n : ℝ) *
          (trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
            (2 * Real.log 2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hn_pos, ← lt_div_iff₀ hlog2_pos]
  have hrew :
      trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) * (n : ℝ) / Real.log 2 =
        (n : ℝ) *
          (trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
            (2 * Real.log 2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2)) := by
    rw [mul_comm _ (n : ℝ), mul_div_assoc, div_div]
    ring
  rw [hrew]

/-- The optimal large-alphabet margin parameter
$$\Delta = \frac{2\sqrt{\alpha}}{|\mathcal{X}| + 2\sqrt{\alpha}} \min_{i \ne j} V(T_i, T_j)$$
from Section III-B (`\eqref{eq:delta_2}`, line 311). -/
def optimalDeltaLargeAlphabet (N n : ℕ) (hM : 2 ≤ M) (T : Fin M → X → ℝ) : ℝ :=
  2 * Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM T /
    ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))

/-- Unfolding formula for `optimalDeltaLargeAlphabet`. -/
lemma optimalDeltaLargeAlphabet_def (N n : ℕ) (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    optimalDeltaLargeAlphabet N n hM T =
      2 * Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM T /
        ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) := by
  unfold optimalDeltaLargeAlphabet; rfl

/-- When $N > 0$, $n > 0$, and $\min_{i \ne j} V(T_i, T_j) > 0$, the optimal large-alphabet
margin `optimalDeltaLargeAlphabet N n hM T` is strictly positive. -/
lemma optimalDeltaLargeAlphabet_pos (hN : 0 < N) (hn : 0 < n) (hM : 2 ≤ M)
    {T : Fin M → X → ℝ} (hT_pos : 0 < minPairwiseTvDist hM T) :
    0 < optimalDeltaLargeAlphabet N n hM T := by
  rw [optimalDeltaLargeAlphabet_def]
  have hα : 0 < trainingTestRatio N n := trainingTestRatio_pos hN hn
  have hsqrt : 0 < Real.sqrt (trainingTestRatio N n) := Real.sqrt_pos.mpr hα
  positivity

/-- Complement identity
$$\min_{i \ne j} V(T_i, T_j) - \Delta =
  \frac{|\mathcal{X}| \min_{i \ne j} V(T_i, T_j)}{|\mathcal{X}| + 2\sqrt{\alpha}}$$
for $\Delta = \text{optimalDeltaLargeAlphabet } N\,n\,hM\,T$ on a nonempty alphabet $X$. -/
lemma sub_optimalDeltaLargeAlphabet_eq [Nonempty X] (N n : ℕ) (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) :
    minPairwiseTvDist hM T - optimalDeltaLargeAlphabet N n hM T =
      (Fintype.card X : ℝ) * minPairwiseTvDist hM T /
        ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) := by
  rw [optimalDeltaLargeAlphabet_def]
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_nn : 0 ≤ Real.sqrt (trainingTestRatio N n) := Real.sqrt_nonneg _
  have hden : (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- When $X$ is nonempty and $\min_{i \ne j} V(T_i, T_j) > 0$,
$\text{optimalDeltaLargeAlphabet } N\,n\,hM\,T < \min_{i \ne j} V(T_i, T_j)$. -/
lemma optimalDeltaLargeAlphabet_lt_minPairwiseTvDist [Nonempty X] (N n : ℕ) (hM : 2 ≤ M)
    {T : Fin M → X → ℝ} (hT_pos : 0 < minPairwiseTvDist hM T) :
    optimalDeltaLargeAlphabet N n hM T < minPairwiseTvDist hM T := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_nn : 0 ≤ Real.sqrt (trainingTestRatio N n) := Real.sqrt_nonneg _
  have hsub : 0 < minPairwiseTvDist hM T - optimalDeltaLargeAlphabet N n hM T := by
    rw [sub_optimalDeltaLargeAlphabet_eq]
    positivity
  linarith

/-- **Leading exponent equalization identity (`\eqref{eq:delta_2}`).**
On a nonempty finite alphabet $X$, for $N > 0$ and $n > 0$, at
$\Delta = \text{optimalDeltaLargeAlphabet } N\,n\,hM\,T$:
1. $\frac{\Delta^2}{2} =
   \frac{2 \alpha \min_{i \ne j} V(T_i, T_j)^2}{(|\mathcal{X}| + 2\sqrt{\alpha})^2}$, and
2. $2\alpha \left(\frac{\min_{i \ne j} V(T_i, T_j) - \Delta}{|\mathcal{X}|}\right)^2 =
   \frac{2 \alpha \min_{i \ne j} V(T_i, T_j)^2}{(|\mathcal{X}| + 2\sqrt{\alpha})^2}$. -/
lemma optimalDeltaLargeAlphabet_exponents_eq [Nonempty X] (hN : 0 < N) (hn : 0 < n)
    (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    optimalDeltaLargeAlphabet N n hM T ^ 2 / 2 =
        2 * trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 ∧
      2 * trainingTestRatio N n *
          ((minPairwiseTvDist hM T - optimalDeltaLargeAlphabet N n hM T) /
            (Fintype.card X : ℝ)) ^ 2 =
        2 * trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 := by
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  set K : ℝ := (Fintype.card X : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have hKs_ne : K + 2 * s ≠ 0 := by
    have := Real.sqrt_nonneg α
    linarith
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα_pos.le
  constructor
  · rw [optimalDeltaLargeAlphabet_def]
    change (2 * s * minPairwiseTvDist hM T / (K + 2 * s)) ^ 2 / 2 =
      2 * α * minPairwiseTvDist hM T ^ 2 / (K + 2 * s) ^ 2
    have hnum : (2 * s * minPairwiseTvDist hM T) ^ 2 =
        4 * s ^ 2 * minPairwiseTvDist hM T ^ 2 := by ring
    rw [div_pow, hnum, hs_sq]
    ring
  · rw [sub_optimalDeltaLargeAlphabet_eq]
    change 2 * α * (K * minPairwiseTvDist hM T / (K + 2 * s) / K) ^ 2 =
      2 * α * minPairwiseTvDist hM T ^ 2 / (K + 2 * s) ^ 2
    have hK_cancel : K * minPairwiseTvDist hM T / (K + 2 * s) / K =
        minPairwiseTvDist hM T / (K + 2 * s) := by
      field_simp [hK_ne, hKs_ne]
    rw [hK_cancel, div_pow, mul_div_assoc']

/-! ### 2. Proposition 2 Specialization and Unconditional Corollary 2 (Section III-B) -/

/-- **Specialization of Proposition 2 for Section III-B (`\epsilon(\alpha) =
\frac{|\mathcal{X}|}{|\mathcal{X}| + 2\sqrt{\alpha}}`, lines 320–322).**
On a nonempty finite alphabet $X$, when $N > 0$, $n > 0$, and
$V(T_i, P_i) \le \frac{|\mathcal{X}|}{|\mathcal{X}| + 2\sqrt{\alpha}} \min_{j \ne k} V(T_j, T_k)$
for all $i$,
$$\frac{2\alpha \min_{i \ne j} V(T_i, T_j)^2}{(|\mathcal{X}| + 2\sqrt{\alpha})^2} \ge
  \frac{2\alpha \min_{i \ne j} V(P_i, P_j)^2}{(3|\mathcal{X}| + 2\sqrt{\alpha})^2}.$$ -/
lemma minPairwiseTvDist_sq_ge_of_eps_largeAlphabet [Nonempty X] (hM : 2 ≤ M)
    (hN : 0 < N) (hn : 0 < n) (T P : Fin M → X → ℝ)
    (hTP : ∀ i : Fin M,
      finTvDist (T i) (P i) ≤
        ((Fintype.card X : ℝ) /
          ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))) *
          minPairwiseTvDist hM T) :
    2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 ≤
      2 * trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
        ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 := by
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  set K : ℝ := (Fintype.card X : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg α
  have hε : 0 < 1 + 2 * (K / (K + 2 * s)) := by positivity
  have hprop2 := proposition2_minPairwiseTvDist_ge hM T P hε hTP
  have h1 : 1 + 2 * (K / (K + 2 * s)) = (3 * K + 2 * s) / (K + 2 * s) := by
    have : K + 2 * s ≠ 0 := by linarith
    field_simp [this]
    ring
  rw [h1] at hprop2
  have hdiv_nn : 0 ≤ minPairwiseTvDist hM P / ((3 * K + 2 * s) / (K + 2 * s)) := by
    have := minPairwiseTvDist_nonneg hM P
    positivity
  have hsq :
      (minPairwiseTvDist hM P / ((3 * K + 2 * s) / (K + 2 * s))) ^ 2 ≤
        minPairwiseTvDist hM T ^ 2 :=
    pow_le_pow_left₀ hdiv_nn hprop2 2
  have hmul :
      2 * α * (minPairwiseTvDist hM P / ((3 * K + 2 * s) / (K + 2 * s))) ^ 2 ≤
        2 * α * minPairwiseTvDist hM T ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hden_pos : 0 < (K + 2 * s) ^ 2 := by positivity
  have hdiv_le := (div_le_div_iff_of_pos_right hden_pos).mpr hmul
  have halg :
      2 * α * (minPairwiseTvDist hM P / ((3 * K + 2 * s) / (K + 2 * s))) ^ 2 /
          (K + 2 * s) ^ 2 =
        2 * α * minPairwiseTvDist hM P ^ 2 / (3 * K + 2 * s) ^ 2 := by
    have hKs : K + 2 * s ≠ 0 := by linarith
    have h3Ks : 3 * K + 2 * s ≠ 0 := by linarith
    field_simp [hKs, h3Ks]
  rwa [halg] at hdiv_le

/-- The deterministic good-training event for Corollary 2, defined purely in terms of the true
distributions $P_1, \dots, P_M$ via symbol-wise upper deviations:
$$\Phi_{\mathrm{Cor2}} = \left\{\omega_{\mathrm{train}} \in \Omega_{\mathrm{train}} \;\middle|\;
  \forall k \in \mathrm{Fin}\,M,\; \forall a \in X,\;
  \hat{T}_k(\omega_{\mathrm{train}})(a) - P_k(a) \le
    \frac{\min_{i \ne j} V(P_i, P_j)}{3|\mathcal{X}| + 2\sqrt{\alpha}}\right\}.$$ -/
def corollary2GoodTrainingEvent [DecidableEq X] (hM : 2 ≤ M) (N n : ℕ) (P : Fin M → X → ℝ)
    (Y_train : Fin M → Fin N → Ω_train → X) : Set Ω_train :=
  {ω : Ω_train | ∀ (k : Fin M) (a : X),
    empiricalNominalDist Y_train ω k a - P k a ≤
      minPairwiseTvDist hM P /
        (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))}

/-- Membership characterization for `corollary2GoodTrainingEvent`. -/
@[simp, grind =]
lemma mem_corollary2GoodTrainingEvent_iff [DecidableEq X] (hM : 2 ≤ M) (N n : ℕ)
    (P : Fin M → X → ℝ) (Y_train : Fin M → Fin N → Ω_train → X) {ω : Ω_train} :
    ω ∈ corollary2GoodTrainingEvent hM N n P Y_train ↔
      ∀ (k : Fin M) (a : X),
        empiricalNominalDist Y_train ω k a - P k a ≤
          minPairwiseTvDist hM P /
            (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) := by
  unfold corollary2GoodTrainingEvent; exact Iff.rfl

/-- Measurability of `corollary2GoodTrainingEvent` when training sample coordinates and
singletons are measurable. -/
lemma measurableSet_corollary2GoodTrainingEvent [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω_train]
    (hM : 2 ≤ M) (N n : ℕ) (P : Fin M → X → ℝ)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k)) :
    MeasurableSet (corollary2GoodTrainingEvent hM N n P Y_train) := by
  let Q : (Fin M → Fin N → X) → Prop := fun y ↦
    ∀ (k : Fin M) (a : X),
      empiricalNominalDistSeq y k a - P k a ≤
        minPairwiseTvDist hM P /
          (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))
  have heq : corollary2GoodTrainingEvent hM N n P Y_train =
      {ω : Ω_train | Q (fun i k ↦ Y_train i k ω)} := by
    ext ω
    have hT : empiricalNominalDist Y_train ω =
        empiricalNominalDistSeq (fun i k ↦ Y_train i k ω) := by
      ext i a
      exact empiricalNominalDist_eq_seq Y_train ω i a
    simp only [mem_corollary2GoodTrainingEvent_iff, Set.mem_ofPred_eq, hT, Q]
  rw [heq]
  exact measurableSet_train_sample hY_meas Q

private lemma abs_subsetMass_sub_le_card_mul {Q P : X → ℝ}
    (hQ : IsProbDist Q) (hP : IsProbDist P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hQP : ∀ a : X, Q a - P a ≤ δ) (A : Finset X) :
    |subsetMass Q A - subsetMass P A| ≤ (Fintype.card X : ℝ) * δ := by
  classical
  have hupper : ∀ B : Finset X, subsetMass Q B - subsetMass P B ≤ (B.card : ℝ) * δ := by
    intro B
    rw [subsetMass_def, subsetMass_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun a _ ↦ hQP a).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : subsetMass Q A - subsetMass P A ≤ (Fintype.card X : ℝ) * δ := by
    have hcard : (A.card : ℝ) ≤ (Fintype.card X : ℝ) := by
      exact_mod_cast Finset.card_le_univ A
    exact (hupper A).trans (mul_le_mul_of_nonneg_right hcard hδ)
  have h2 : -(subsetMass Q A - subsetMass P A) ≤ (Fintype.card X : ℝ) * δ := by
    rw [← subsetMass_sub_compl (hQ.sum_eq_one.trans hP.sum_eq_one.symm) A]
    have hcard : (Aᶜ.card : ℝ) ≤ (Fintype.card X : ℝ) := by
      exact_mod_cast Finset.card_le_univ Aᶜ
    exact (hupper Aᶜ).trans (mul_le_mul_of_nonneg_right hcard hδ)
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma finTvDist_sub_finTvDist_le_card_mul {T_i T_j P_i P_j : X → ℝ}
    (hTi : IsProbDist T_i) (hTj : IsProbDist T_j)
    (hPi : IsProbDist P_i) (hPj : IsProbDist P_j)
    {δ : ℝ} (hTi_le : ∀ a : X, T_i a - P_i a ≤ δ) (hTj_le : ∀ a : X, T_j a - P_j a ≤ δ) :
    finTvDist P_i P_j - finTvDist T_i T_j ≤ (Fintype.card X : ℝ) * δ := by
  classical
  set F : Finset X := Finset.univ.filter (fun x : X ↦ P_j x ≤ P_i x)
  have hP_eq : finTvDist P_i P_j = subsetMass P_i F - subsetMass P_j F :=
    (subsetMass_sub_filter_le_eq_finTvDist_of_sum_eq
      (hPi.sum_eq_one.trans hPj.sum_eq_one.symm)).symm
  have hT_ge : subsetMass T_i F - subsetMass T_j F ≤ finTvDist T_i T_j := by
    refine (le_abs_self _).trans ?_
    exact abs_subsetMass_sub_le_finTvDist_of_sum_eq (hTi.sum_eq_one.trans hTj.sum_eq_one.symm) F
  have hPi_sub_Ti :
      subsetMass P_i F - subsetMass T_i F = subsetMass T_i Fᶜ - subsetMass P_i Fᶜ := by
    have hcompl := subsetMass_sub_compl (hTi.sum_eq_one.trans hPi.sum_eq_one.symm) F
    linarith
  have hFc_le : subsetMass T_i Fᶜ - subsetMass P_i Fᶜ ≤ (Fᶜ.card : ℝ) * δ := by
    rw [subsetMass_def, subsetMass_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun a _ ↦ hTi_le a).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hF_le : subsetMass T_j F - subsetMass P_j F ≤ (F.card : ℝ) * δ := by
    rw [subsetMass_def, subsetMass_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun a _ ↦ hTj_le a).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcards : (Fᶜ.card : ℝ) + (F.card : ℝ) = (Fintype.card X : ℝ) := by
    exact_mod_cast Finset.card_compl_add_card F
  have hcards_mul : (Fᶜ.card : ℝ) * δ + (F.card : ℝ) * δ = (Fintype.card X : ℝ) * δ := by
    rw [← add_mul, hcards]
  linarith

/-- On $\Phi_{\mathrm{Cor2}}$, the plug-in empirical nominal distributions
$\hat{T}(\omega_{\mathrm{train}}) = \text{empiricalNominalDist } Y_{\mathrm{train}}\,
\omega_{\mathrm{train}}$ automatically satisfy the DGL robustness condition (`IsDGLRobust`) with
deterministic margin
$\Delta_P = \frac{2\sqrt{\alpha} \min_{i \ne j} V(P_i, P_j)}{3|\mathcal{X}| + 2\sqrt{\alpha}}$.
-/
lemma isDGLRobust_of_mem_corollary2GoodTrainingEvent [DecidableEq X] [Nonempty X]
    (hM : 2 ≤ M) (hN : 0 < N) (n : ℕ) {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    (Y_train : Fin M → Fin N → Ω_train → X)
    {ω : Ω_train} (hω : ω ∈ corollary2GoodTrainingEvent hM N n P Y_train) :
    IsDGLRobust hM P (empiricalNominalDist Y_train ω)
      (2 * Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM P /
        (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))) := by
  rw [isDGLRobust_iff]
  intro i
  rw [isDGLRobustAt_iff, finTvDist_comm]
  set s : ℝ := Real.sqrt (trainingTestRatio N n)
  set K : ℝ := (Fintype.card X : ℝ)
  set d_P : ℝ := minPairwiseTvDist hM P
  set δ : ℝ := d_P / (3 * K + 2 * s)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hden_pos : 0 < 3 * K + 2 * s := by linarith
  have hdP_nn : 0 ≤ d_P := minPairwiseTvDist_nonneg hM P
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hω_mem := (mem_corollary2GoodTrainingEvent_iff hM N n P Y_train).mp hω
  have hT_prob : ∀ k, IsProbDist (empiricalNominalDist Y_train ω k) :=
    isProbDist_empiricalNominalDist hN Y_train ω
  have hi_le : finTvDist (empiricalNominalDist Y_train ω i) (P i) ≤ K * δ := by
    rw [← tvDistSupSubset_eq_finTvDist (hT_prob i) (hP i), tvDistSupSubset_def,
      Finset.sup'_le_iff]
    intro A _
    exact abs_subsetMass_sub_le_card_mul (hT_prob i) (hP i) hδ_nn (hω_mem i) A
  have hrow_ge :
      d_P - K * δ ≤ minPairwiseTvDistFrom hM (empiricalNominalDist Y_train ω) i := by
    rw [le_minPairwiseTvDistFrom_iff]
    intro j hj
    have hP_ij : d_P ≤ finTvDist (P i) (P j) := minPairwiseTvDist_le hM P hj.symm
    have hsub_le := finTvDist_sub_finTvDist_le_card_mul (hT_prob i) (hT_prob j)
      (hP i) (hP j) (hω_mem i) (hω_mem j)
    linarith
  have hmargin :
      (d_P - K * δ - 2 * s * d_P / (3 * K + 2 * s)) / 2 = K * δ := by
    dsimp [δ]
    field_simp [hden_pos.ne']
    ring
  linarith

/-- **Corollary 2: Sliced Plug-In DGL Large-Alphabet Bound (`\label{thm:cor_2}`, line 326).**
Without requiring strict separation $\min_{i \ne j} V(P_i, P_j) > 0$, on $\Phi_{\mathrm{Cor2}}$
the test-sample DGL misclassification probability has prefactor $2$ (and hence $\le M$), and the
training failure probability $\mu_{\mathrm{train}}(\Phi_{\mathrm{Cor2}}^c)$ has prefactor $M$,
so their sum satisfies Corollary 2 with prefactor $2 M$. -/
theorem corollary2_plugIn_error_and_training_bound {Ω_test : Type*}
    [DecidableEq X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
    [MeasurableSpace Ω_test] (μ_test : Measure Ω_test) [IsProbabilityMeasure μ_test]
    (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    (hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
    (hY_dist : ∀ (i : Fin M) (k : Fin N) (x : X),
      μ_train.real {ω | Y_train i k ω = x} = P i x)
    {i₀ : Fin M} {X_seq : Fin n → Ω_test → X}
    (hX_meas : ∀ k : Fin n, Measurable (X_seq k))
    (hX_indep : iIndepFun X_seq μ_test)
    (hX_dist : ∀ (k : Fin n) (x : X), μ_test.real {ω | X_seq k ω = x} = P i₀ x) :
    let E_Cor2 :=
      2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2
    (∀ ω_train ∈ corollary2GoodTrainingEvent hM N n P Y_train,
      μ_test.real {ω_test : Ω_test |
        dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} ≤
        2 * Real.exp (-(n : ℝ) *
          (E_Cor2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))) ∧
    μ_train.real (corollary2GoodTrainingEvent hM N n P Y_train)ᶜ ≤
      (M : ℝ) * Real.exp (-(n : ℝ) *
        (E_Cor2 - Real.log (Fintype.card X : ℝ) / (n : ℝ))) ∧
    (∀ ω_train ∈ corollary2GoodTrainingEvent hM N n P Y_train,
      μ_test.real {ω_test : Ω_test |
          dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} +
        μ_train.real (corollary2GoodTrainingEvent hM N n P Y_train)ᶜ ≤
        2 * (M : ℝ) * Real.exp (-(n : ℝ) *
          (E_Cor2 -
            max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
              (Real.log (Fintype.card X : ℝ) / (n : ℝ))))) := by
  intro E_Cor2
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  set K : ℝ := (Fintype.card X : ℝ)
  set d_P : ℝ := minPairwiseTvDist hM P
  set Δ_P : ℝ := 2 * s * d_P / (3 * K + 2 * s)
  set δ : ℝ := d_P / (3 * K + 2 * s)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα_pos
  have h3Ks_pos : 0 < 3 * K + 2 * s := by linarith
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdP_nn : 0 ≤ d_P := minPairwiseTvDist_nonneg hM P
  have hΔ_nn : 0 ≤ Δ_P := by dsimp [Δ_P]; positivity
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hΔ_sq : Δ_P ^ 2 / 2 = E_Cor2 := by
    change (2 * s * d_P / (3 * K + 2 * s)) ^ 2 / 2 = 2 * α * d_P ^ 2 / (3 * K + 2 * s) ^ 2
    have hnum : (2 * s * d_P) ^ 2 = 4 * s ^ 2 * d_P ^ 2 := by ring
    rw [div_pow, hnum, hs_sq]
    ring
  have hpart1 :
      ∀ ω_train ∈ corollary2GoodTrainingEvent hM N n P Y_train,
        μ_test.real {ω_test : Ω_test |
          dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} ≤
          2 * Real.exp (-(n : ℝ) *
            (E_Cor2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
    intro ω_train hω
    have hrob : IsDGLRobust hM P (empiricalNominalDist Y_train ω_train) Δ_P :=
      isDGLRobust_of_mem_corollary2GoodTrainingEvent hM hN n hP Y_train hω
    have hT_prob : ∀ k, IsProbDist (empiricalNominalDist Y_train ω_train k) :=
      isProbDist_empiricalNominalDist hN Y_train ω_train
    have hdgl := dglDecision_error_prob_hypothesis_le hM hn (hP i₀) hT_prob hΔ_nn
      ((isDGLRobust_iff hM P _ _).mp hrob i₀) (fun k ↦ (hX_meas k).aemeasurable) hX_indep hX_dist
    rwa [hΔ_sq] at hdgl
  have hpart2 :
      μ_train.real (corollary2GoodTrainingEvent hM N n P Y_train)ᶜ ≤
        (M : ℝ) * Real.exp (-(n : ℝ) *
          (E_Cor2 - Real.log (Fintype.card X : ℝ) / (n : ℝ))) := by
    have hsub :
        (corollary2GoodTrainingEvent hM N n P Y_train)ᶜ ⊆
          ⋃ k ∈ (Finset.univ : Finset (Fin M)),
            ⋃ a ∈ (Finset.univ : Finset X),
              {ω : Ω_train | δ ≤
                empiricalSubsetFreq (Y_train k) ω ({a} : Finset X) -
                  subsetMass (P k) ({a} : Finset X)} := by
      intro ω hω
      simp only [mem_corollary2GoodTrainingEvent_iff, Set.mem_compl_iff, not_forall, not_le]
        at hω
      obtain ⟨k, a, hka⟩ := hω
      rw [empiricalNominalDist_eq_empiricalSubsetFreq_singleton,
        ← subsetMass_singleton (P k) a] at hka
      exact Set.mem_biUnion (Finset.mem_univ k)
        (Set.mem_biUnion (Finset.mem_univ a) hka.le)
    have h1 :
        μ_train.real (corollary2GoodTrainingEvent hM N n P Y_train)ᶜ ≤
          ∑ k ∈ (Finset.univ : Finset (Fin M)),
            ∑ a ∈ (Finset.univ : Finset X),
              μ_train.real {ω : Ω_train | δ ≤
                empiricalSubsetFreq (Y_train k) ω ({a} : Finset X) -
                  subsetMass (P k) ({a} : Finset X)} := by
      refine (measureReal_mono hsub (measure_ne_top μ_train _)).trans ?_
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    have h2 :
        ∑ k ∈ (Finset.univ : Finset (Fin M)),
            ∑ a ∈ (Finset.univ : Finset X),
              μ_train.real {ω : Ω_train | δ ≤
                empiricalSubsetFreq (Y_train k) ω ({a} : Finset X) -
                  subsetMass (P k) ({a} : Finset X)} ≤
          ∑ _k ∈ (Finset.univ : Finset (Fin M)),
            ∑ _a ∈ (Finset.univ : Finset X),
              Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
      exact (measureReal_empiricalSubsetFreq_sub_ge_le hN
        (fun j ↦ (hY_meas k j).aemeasurable) (hY_indep k) (hY_dist k)
        ({a} : Finset X) hδ_nn).1
    have hN_eq : (N : ℝ) = α * (n : ℝ) := (trainingTestRatio_mul_cast N hn).symm
    have hexp_eq :
        K * Real.exp (-2 * (N : ℝ) * δ ^ 2) =
          Real.exp (-(n : ℝ) * (E_Cor2 - Real.log K / (n : ℝ))) := by
      conv_lhs => rw [← Real.exp_log hK_pos]
      rw [← Real.exp_add]
      congr 1
      change Real.log K + -2 * (N : ℝ) * (d_P / (3 * K + 2 * s)) ^ 2 =
        -(n : ℝ) * (2 * α * d_P ^ 2 / (3 * K + 2 * s) ^ 2 - Real.log K / (n : ℝ))
      have hNr : 2 * (N : ℝ) * (d_P / (3 * K + 2 * s)) ^ 2 =
          (n : ℝ) * (2 * α * d_P ^ 2 / (3 * K + 2 * s) ^ 2) := by
        rw [hN_eq, div_pow]
        ring
      have hnlog : (n : ℝ) * (Real.log K / (n : ℝ)) = Real.log K :=
        mul_div_cancel₀ _ hn_ne
      linarith
    refine h1.trans (h2.trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (M : ℝ) * (K * Real.exp (-2 * (N : ℝ) * δ ^ 2)) = _
    rw [hexp_eq]
  refine ⟨hpart1, hpart2, fun ω_train hω ↦ ?_⟩
  have hp1 := hpart1 ω_train hω
  set c₁ : ℝ := 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)
  set c₂ : ℝ := Real.log K / (n : ℝ)
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc₁ : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
  have hc₂ : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
  have hexp1 :
      Real.exp (-(n : ℝ) * (E_Cor2 - c₁)) ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 :
      Real.exp (-(n : ℝ) * (E_Cor2 - c₂)) ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) := Real.exp_nonneg _
  nlinarith

/-- **Corollary 2: Unconditional Joint Bayesian Large-Alphabet Bound (`\label{thm:cor_2}`,
Section III-B, line 326).**
On the full joint product space $(\Omega_{\mathrm{train}} \times \Omega_{\mathrm{test}},
\mu_{\mathrm{train}} \otimes \mu_{\mathrm{test}})$ for any $M \ge 2$, $N > 0$, $n > 0$ on a
nonempty finite alphabet $X$, any true source distributions $P_1, \dots, P_M$ (`IsProbDist (P i)`),
and any Bayesian prior distribution $\pi$ (`IsProbDist π`), without assuming
$\min_{i \ne j} V(P_i, P_j) > 0$:
1. For every true hypothesis $i_0 \in \mathrm{Fin}\,M$,
   $$(\mu_{\mathrm{train}} \otimes \mu_{\mathrm{test}}(i_0))[e_{\mathrm{CL}}] \le
     2 M \exp\left(-n \left(\frac{2\alpha \min_{i \ne j} V(P_i, P_j)^2}{(3|\mathcal{X}| +
       2\sqrt{\alpha})^2} - \max\left\{\frac{2\ln(M-1)}{n},
       \frac{\ln |\mathcal{X}|}{n}\right\}\right)\right);$$
2. Averaged over the prior $\pi$,
   $$\mathrm{bayesianPlugInError} \le
     2 M \exp\left(-n \left(\frac{2\alpha \min_{i \ne j} V(P_i, P_j)^2}{(3|\mathcal{X}| +
       2\sqrt{\alpha})^2} - \max\left\{\frac{2\ln(M-1)}{n},
       \frac{\ln |\mathcal{X}|}{n}\right\}\right)\right).$$ -/
theorem corollary2_joint_bayesian_error_le {Ω_test : Fin M → Type*}
    [DecidableEq X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
    [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
    [∀ i, IsProbabilityMeasure (μ_test i)]
    (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    {π : Fin M → ℝ} (hπ : IsProbDist π)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    (hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
    (hY_dist : ∀ (i : Fin M) (k : Fin N) (x : X),
      μ_train.real {ω | Y_train i k ω = x} = P i x)
    {X_seq : ∀ i, Fin n → Ω_test i → X}
    (hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
    (hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
    (hX_dist : ∀ (i : Fin M) (k : Fin n) (x : X),
      (μ_test i).real {ω | X_seq i k ω = x} = P i x) :
    let E_Cor2 :=
      2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2
    let rhs :=
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (E_Cor2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card X : ℝ) / (n : ℝ))))
    (∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
        {p : Ω_train × Ω_test i₀ |
          dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤ rhs) ∧
      bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤ rhs := by
  intro E_Cor2 rhs
  set Φ₂ : Set Ω_train := corollary2GoodTrainingEvent hM N n P Y_train
  have hΦ₂_meas : MeasurableSet Φ₂ :=
    measurableSet_corollary2GoodTrainingEvent hM N n P hY_meas
  have hhyp : ∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
        {p : Ω_train × Ω_test i₀ |
          dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤ rhs := by
    intro i₀
    obtain ⟨h1, h2, _⟩ := corollary2_plugIn_error_and_training_bound μ_train (μ_test i₀)
      hM hN hn hP hY_meas hY_indep hY_dist (hX_meas i₀) (hX_indep i₀) (hX_dist i₀)
    let E : Set (Ω_train × Ω_test i₀) :=
      {p | dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀}
    let Φ_prod : Set (Ω_train × Ω_test i₀) := Φ₂ ×ˢ Set.univ
    have hE_meas : MeasurableSet E :=
      measurableSet_dglDecision_plugIn_ne hM hY_meas (hX_meas i₀) i₀
    have hΦ_prod_meas : MeasurableSet Φ_prod := hΦ₂_meas.prod MeasurableSet.univ
    have hcompl_eq : Φ_prodᶜ = Φ₂ᶜ ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩; simp [Φ_prod]
    have hcompl_meas :
        (μ_train.prod (μ_test i₀)).real Φ_prodᶜ = μ_train.real Φ₂ᶜ := by
      rw [hcompl_eq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    set B₁ : ℝ :=
      2 * Real.exp (-(n : ℝ) * (E_Cor2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))
    have hB₁_nn : 0 ≤ B₁ := by positivity
    have hslice : ∀ ω_train : Ω_train,
        (μ_test i₀).real (Prod.mk ω_train ⁻¹' (E ∩ Φ_prod)) ≤ B₁ := by
      intro ω_train
      by_cases hω : ω_train ∈ Φ₂
      · have hpre_sub : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) ⊆
            {ω_test : Ω_test i₀ |
              dglDecision hM (empiricalNominalDist Y_train ω_train) (X_seq i₀) ω_test ≠ i₀} :=
          fun _ h ↦ h.1
        exact (measureReal_mono hpre_sub (measure_ne_top _ _)).trans (h1 ω_train hω)
      · have hpre_empty : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) = ∅ := by
          ext ω_test; simp [Φ_prod, hω]
        rw [hpre_empty, measureReal_empty]
        exact hB₁_nn
    have hinter := measureReal_prod_le_of_forall_slice_le μ_train (μ_test i₀)
      (hE_meas.inter hΦ_prod_meas) hB₁_nn hslice
    have htot := measureReal_error_le_inter_add_compl (μ_train.prod (μ_test i₀)) E Φ_prod
    set c₁ : ℝ := 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)
    set c₂ : ℝ := Real.log (Fintype.card X : ℝ) / (n : ℝ)
    have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp1 :
        Real.exp (-(n : ℝ) * (E_Cor2 - c₁)) ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_left c₁ c₂])
    have hexp2 :
        Real.exp (-(n : ℝ) * (E_Cor2 - c₂)) ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_right c₁ c₂])
    have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂)) := Real.exp_nonneg _
    change (μ_train.prod (μ_test i₀)).real E ≤
      2 * (M : ℝ) * Real.exp (-(n : ℝ) * (E_Cor2 - max c₁ c₂))
    nlinarith
  refine ⟨hhyp, ?_⟩
  rw [bayesianPlugInError_def]
  calc
    (∑ i : Fin M, π i *
        (μ_train.prod (μ_test i)).real
          {p : Ω_train × Ω_test i |
            dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i) p.2 ≠ i})
        ≤ ∑ i : Fin M, π i * rhs :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhyp i) (hπ.nonneg i)
    _ = (∑ i : Fin M, π i) * rhs := (Finset.sum_mul _ _ _).symm
    _ = rhs := by rw [hπ.sum_eq_one, one_mul]

/-- Substitution of Proposition 2 (`minPairwiseTvDist_sq_ge_of_eps_largeAlphabet`) into the
exponent of Theorem 2 yields the Corollary 2 upper bound exponent. -/
theorem corollary2_exponent_bound_le [Nonempty X] (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    (T P : Fin M → X → ℝ)
    (hTP : ∀ i : Fin M,
      finTvDist (T i) (P i) ≤
        ((Fintype.card X : ℝ) /
          ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n))) *
          minPairwiseTvDist hM T) :
    2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (2 * trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card X : ℝ) / (n : ℝ)))) ≤
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (3 * (Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  have hsq := minPairwiseTvDist_sq_ge_of_eps_largeAlphabet hM hN hn T P hTP
  have hM_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_nn
  nlinarith

end LargeAlphabetBounds

/-! ### 3. Block-Partitioned Large-Alphabet Family and Non-Vacuity Witness -/

section LargeAlphabetBenchmark

/-- The block-partitioned large-alphabet distribution family $P_1, \dots, P_M$ on
$\mathcal{X} = \mathrm{Fin}\,M \times \mathrm{Fin}\,b$ (alphabet size $|\mathcal{X}| = M b$
partitioned into $M$ equal blocks of size $b > 0$) from Section III-B (lines 334–340):
$$P_i(j, r) = \begin{cases}
  \frac{c}{|\mathcal{X}|} & \text{if } j = i, \\
  \frac{M - c}{(M - 1)|\mathcal{X}|} & \text{if } j \ne i,
\end{cases}$$
where $1 \le c \le M$ is a real parameter (e.g. $c = 1.4$ in the simulation of Figure 2). -/
def kellyLargeAlphabetDist (M b : ℕ) (c : ℝ) (i : Fin M) (x : Fin M × Fin b) : ℝ :=
  if x.1 = i then
    c / ((M : ℝ) * (b : ℝ))
  else
    ((M : ℝ) - c) / (((M : ℝ) - 1) * ((M : ℝ) * (b : ℝ)))

/-- Unfolding formula for `kellyLargeAlphabetDist`. -/
lemma kellyLargeAlphabetDist_def (M b : ℕ) (c : ℝ) (i : Fin M) (x : Fin M × Fin b) :
    kellyLargeAlphabetDist M b c i x =
      if x.1 = i then
        c / ((M : ℝ) * (b : ℝ))
      else
        ((M : ℝ) - c) / (((M : ℝ) - 1) * ((M : ℝ) * (b : ℝ))) := by
  unfold kellyLargeAlphabetDist; rfl

/-- For $M \ge 2$, $b > 0$, and $1 \le c \le M$, each distribution `kellyLargeAlphabetDist M b c i`
is a valid probability distribution on `Fin M × Fin b`. -/
theorem isProbDist_kellyLargeAlphabetDist {M b : ℕ} (hM : 2 ≤ M) (hb : 0 < b)
    {c : ℝ} (hc1 : 1 ≤ c) (hcM : c ≤ (M : ℝ)) (i : Fin M) :
    IsProbDist (kellyLargeAlphabetDist M b c i) := by
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  set A : ℝ := c / ((M : ℝ) * (b : ℝ))
  set B : ℝ := ((M : ℝ) - c) / (((M : ℝ) - 1) * ((M : ℝ) * (b : ℝ)))
  constructor
  · intro x
    change 0 ≤ if x.1 = i then A else B
    by_cases hxi : x.1 = i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxi).elim]
      dsimp [A]
      positivity
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxi h).elim]
      dsimp [B]
      have hMc_nn : 0 ≤ (M : ℝ) - c := by linarith
      positivity
  · change (∑ x : Fin M × Fin b, if x.1 = i then A else B) = 1
    rw [Fintype.sum_prod_type]
    have hinner :
        ∀ j : Fin M,
          (∑ _r : Fin b, if j = i then A else B) =
            (b : ℝ) * B + (if j = i then (b : ℝ) * (A - B) else 0) := by
      intro j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hji : j = i
      · simp [hji, mul_sub]
      · simp [hji]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ (b : ℝ) * (A - B))]
    simp only [Finset.mem_univ, ite_true]
    dsimp [A, B]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
    have hM1_ne : (M : ℝ) - 1 ≠ 0 := hM1_pos.ne'
    field_simp [hM_ne, hb_ne, hM1_ne]
    ring

/-- For any distinct hypotheses $i \ne j \in \mathrm{Fin}\,M$ ($M \ge 2$, $b > 0$, $1 \le c$),
the pairwise total variation distance between `kellyLargeAlphabetDist M b c i` and
`kellyLargeAlphabetDist M b c j` is identically
$$V(P_i, P_j) = \frac{c - 1}{M - 1}.$$ -/
theorem finTvDist_kellyLargeAlphabetDist_eq {M b : ℕ} (hM : 2 ≤ M) (hb : 0 < b)
    {c : ℝ} (hc1 : 1 ≤ c) {i j : Fin M} (hij : i ≠ j) :
    finTvDist (kellyLargeAlphabetDist M b c i) (kellyLargeAlphabetDist M b c j) =
      (c - 1) / ((M : ℝ) - 1) := by
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := hM1_pos.ne'
  set A : ℝ := c / ((M : ℝ) * (b : ℝ))
  set B : ℝ := ((M : ℝ) - c) / (((M : ℝ) - 1) * ((M : ℝ) * (b : ℝ)))
  have hAB_diff : A - B = (c - 1) / (((M : ℝ) - 1) * (b : ℝ)) := by
    dsimp [A, B]
    field_simp [hM_ne, hb_ne, hM1_ne]
    ring
  have hAB_nn : 0 ≤ A - B := by
    rw [hAB_diff]
    have : 0 ≤ c - 1 := by linarith
    positivity
  rw [finTvDist_apply]
  change (1 / 2 : ℝ) * (∑ x : Fin M × Fin b,
      |(if x.1 = i then A else B) - (if x.1 = j then A else B)|) =
    (c - 1) / ((M : ℝ) - 1)
  rw [Fintype.sum_prod_type]
  have hinner :
      ∀ l : Fin M,
        (∑ _r : Fin b, |(if l = i then A else B) - (if l = j then A else B)|) =
          (if l = i then (b : ℝ) * (A - B) else 0) +
            (if l = j then (b : ℝ) * (A - B) else 0) := by
    intro l
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hli : l = i
    · simp [hli, hij, abs_of_nonneg hAB_nn]
    · by_cases hlj : l = j
      · simp [hlj, hij.symm, abs_sub_comm B A, abs_of_nonneg hAB_nn]
      · simp [hli, hlj]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i (fun _ ↦ (b : ℝ) * (A - B)),
    Finset.sum_ite_eq' Finset.univ j (fun _ ↦ (b : ℝ) * (A - B))]
  simp only [Finset.mem_univ, ite_true, hAB_diff]
  field_simp [hb_ne, hM1_ne]
  ring

/-- **Section III-B large-alphabet minimum pairwise separation (line 340).**
For $M \ge 2$, $b > 0$, and $1 \le c$, the block-partitioned distribution family
`kellyLargeAlphabetDist M b c` satisfies
$$\min_{i \ne j} V(P_i, P_j) = \frac{c - 1}{M - 1}.$$ -/
theorem minPairwiseTvDist_kellyLargeAlphabetDist_eq {M b : ℕ} (hM : 2 ≤ M) (hb : 0 < b)
    {c : ℝ} (hc1 : 1 ≤ c) :
    minPairwiseTvDist hM (kellyLargeAlphabetDist M b c) =
      (c - 1) / ((M : ℝ) - 1) := by
  apply le_antisymm
  · have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by simp
    exact (minPairwiseTvDist_le hM (kellyLargeAlphabetDist M b c) h01).trans_eq
      (finTvDist_kellyLargeAlphabetDist_eq hM hb hc1 h01)
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    exact (finTvDist_kellyLargeAlphabetDist_eq hM hb hc1 hij).ge

/-- **Intended-domain non-vacuity witness for Corollary 2 on `kellyLargeAlphabetDist`.**
Taking $M = 3$, $b = 400$ ($|\mathcal{X}| = 1200 > n = 1000$, strictly in the large-alphabet
regime $|\mathcal{X}| > n$), $c = 7/5$ ($\min_{i \ne j} V(P_i, P_j) = 1/5$), uniform prior
$\pi \equiv 1/3$, and $N = 324000000000$ ($\alpha = 324000000$, $\sqrt{\alpha} = 18000$), all
hypotheses of `corollary2_joint_bayesian_error_le` hold jointly and yield
`bayesianPlugInError < 1`. -/
theorem corollary2_kellyLargeAlphabetDist_nonvacuous :
    let M := 3
    let b := 400
    let c : ℝ := 7 / 5
    let N := 324000000000
    let n := 1000
    let hM : 2 ≤ M := by decide
    let P := kellyLargeAlphabetDist M b c
    let π : Fin M → ℝ := fun _ ↦ 1 / 3
    let P_meas : Fin M → Measure (Fin M × Fin b) :=
      fun i ↦ (isProbDist_kellyLargeAlphabetDist hM (by decide : 0 < b) (c := c)
        (by norm_num [c]) (by norm_num [c, M]) i).toPMF.toMeasure
    let μ_train : Measure (Fin M × Fin N → Fin M × Fin b) :=
      Measure.pi fun p : Fin M × Fin N ↦ P_meas p.1
    let μ_test : Fin M → Measure (Fin n → Fin M × Fin b) :=
      fun i ↦ Measure.pi fun _ : Fin n ↦ P_meas i
    let Y_train : Fin M → Fin N → (Fin M × Fin N → Fin M × Fin b) → Fin M × Fin b :=
      fun i k ω ↦ ω (i, k)
    let X_seq : Fin M → Fin n → (Fin n → Fin M × Fin b) → Fin M × Fin b :=
      fun _ k ω ↦ ω k
    IsProbDist π ∧
      n < Fintype.card (Fin M × Fin b) ∧
      bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
        2 * (M : ℝ) * Real.exp (-(n : ℝ) *
          (2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
            (3 * (Fintype.card (Fin M × Fin b) : ℝ) +
              2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
            max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
              (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ)))) ∧
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (3 * (Fintype.card (Fin M × Fin b) : ℝ) +
            2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ)))) < 1 := by
  intro M b c N n hM P π P_meas μ_train μ_test Y_train X_seq
  have hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [π, M]⟩
  have hcard_lt : n < Fintype.card (Fin M × Fin b) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num [M, b, n]
  have hP_prob : ∀ i, IsProbDist (P i) := fun i ↦
    isProbDist_kellyLargeAlphabetDist hM (by decide : 0 < b)
      (by norm_num [c]) (by norm_num [c, M]) i
  have hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k) := fun i k ↦
    measurable_pi_apply (i, k)
  have hY_full_indep :
      iIndepFun (fun p (ω : Fin M × Fin N → Fin M × Fin b) ↦ ω p) μ_train :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train := fun i ↦
    hY_full_indep.precomp fun k₁ k₂ h ↦ (Prod.mk.inj h).2
  have hY_dist : ∀ (i : Fin M) (k : Fin N) (x : Fin M × Fin b),
      μ_train.real {ω | Y_train i k ω = x} = P i x := fun i k x ↦ by
    have hmap :=
      (MeasureTheory.measurePreserving_eval (fun p : Fin M × Fin N ↦ P_meas p.1) (i, k)).map_eq
    have hset : {ω : Fin M × Fin N → Fin M × Fin b | Y_train i k ω = x} =
        (fun ω ↦ ω (i, k)) ⁻¹' {x} := rfl
    rw [measureReal_def, hset, ← Measure.map_apply (hY_meas i k) (measurableSet_singleton x)]
    change ((μ_train.map (fun ω ↦ ω (i, k))) {x}).toReal = _
    rw [hmap]
    simp only [P_meas]
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      (hP_prob i).toReal_toPMF_apply]
  have hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k) := fun _ k ↦
    measurable_pi_apply k
  have hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i) := fun _ ↦
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX_dist : ∀ (i : Fin M) (k : Fin n) (x : Fin M × Fin b),
      (μ_test i).real {ω | X_seq i k ω = x} = P i x := fun i k x ↦ by
    have hmap :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P_meas i) k).map_eq
    have hset : {ω : Fin n → Fin M × Fin b | X_seq i k ω = x} =
        (fun ω ↦ ω k) ⁻¹' {x} := rfl
    rw [measureReal_def, hset, ← Measure.map_apply (hX_meas i k) (measurableSet_singleton x)]
    change ((μ_test i).map (fun ω ↦ ω k) {x}).toReal = _
    rw [hmap]
    simp only [P_meas]
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      (hP_prob i).toReal_toPMF_apply]
  have hbound := (corollary2_joint_bayesian_error_le μ_train μ_test hM (by decide : 0 < N)
    (by decide : 0 < n) hπ hP_prob hY_meas hY_indep hY_dist hX_meas hX_indep hX_dist).2
  refine ⟨hπ, hcard_lt, hbound, ?_⟩
  have hmin : minPairwiseTvDist hM P = 1 / 5 := by
    rw [show P = kellyLargeAlphabetDist M b c from rfl,
      minPairwiseTvDist_kellyLargeAlphabetDist_eq hM (by decide : 0 < b) (by norm_num [c])]
    norm_num [c, M]
  have hcard : (Fintype.card (Fin M × Fin b) : ℝ) = 1200 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num [M, b]
  have hα : trainingTestRatio N n = 324000000 := by
    rw [trainingTestRatio_def]; norm_num [N, n]
  have hsqrt : Real.sqrt (trainingTestRatio N n) = 18000 := by
    rw [hα, show (324000000 : ℝ) = 18000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hlog2 : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlogM : 2 * Real.log ((M : ℝ) - 1) < 11 := by
    have h2eq : ((M : ℝ) - 1) = 2 := by norm_num [M]
    rw [h2eq]
    linarith
  have hlogK : Real.log (Fintype.card (Fin M × Fin b) : ℝ) < 11 := by
    rw [hcard]
    have hpow : (1200 : ℝ) < Real.exp 11 := by
      calc (1200 : ℝ) < (2 : ℝ) ^ 11 := by norm_num
        _ < (Real.exp 1) ^ 11 := by gcongr
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 1200 < Real.log (Real.exp 11) := Real.log_lt_log (by norm_num) hpow
      _ = 11 := Real.log_exp 11
  have hmax_le :
      max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
        (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ)) < 11 / (n : ℝ) := by
    rw [max_lt_iff]
    exact ⟨div_lt_div_of_pos_right hlogM (by norm_num [n]),
      div_lt_div_of_pos_right hlogK (by norm_num [n])⟩
  have harg_gt :
      (3 : ℝ) < (n : ℝ) *
        (2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (3 * (Fintype.card (Fin M × Fin b) : ℝ) +
            2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ))) := by
    rw [hmin, hsqrt, hα, hcard]
    have hn_eq : (n : ℝ) = 1000 := by norm_num [n]
    rw [hn_eq]
    have hmax_num :
        max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
          (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ)) < 11 / (n : ℝ) := hmax_le
    rw [hn_eq, hcard] at hmax_num
    have hlead :
        (14 : ℝ) / 1000 <
          2 * 324000000 * (1 / 5 : ℝ) ^ 2 / (3 * 1200 + 2 * 18000) ^ 2 := by
      norm_num
    linarith
  have hexp_lt :
      Real.exp (-(n : ℝ) *
        (2 * trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (3 * (Fintype.card (Fin M × Fin b) : ℝ) +
            2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            (Real.log (Fintype.card (Fin M × Fin b) : ℝ) / (n : ℝ)))) < Real.exp (-3) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hexp_neg3 : 6 * Real.exp (-3) < 1 := by
    have he3 : (6 : ℝ) < Real.exp 3 := by
      calc (6 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    rw [hinv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact he3
  have hM_eq : 2 * (M : ℝ) = 6 := by norm_num [M]
  linarith

end LargeAlphabetBenchmark

end Papers.arxiv_2108_12607
