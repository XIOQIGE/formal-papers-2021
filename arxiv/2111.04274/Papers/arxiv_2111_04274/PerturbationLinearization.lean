module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04274.SurvivalBounds
public import Papers.arxiv_2111_04274.SevastyanovAndExamples

/-!
# Section 3.3 General Perturbation Linearization Engine

Formalizes the general perturbation linearization steps (`\eqref{rys}` $\Rightarrow$
`\eqref{luh}` $\Rightarrow$ `\eqref{afo}`, lines 637–675) for an arbitrary $[0, 1]$-valued
function $q : \mathbb{R} \to \mathbb{R}$ and target constant $h_* = h(d_*)$ from Serik Sagitov,
*Critical branching as a pure death process coming down from infinity* (`arXiv:2111.04274`).

## Main declarations

- `Papers.arxiv_2111_04274.gwoGenW`,
  `Papers.arxiv_2111_04274.gwoGenW_gwoSurvivalProbReal_eq_gwoW`:
  generalized $W$-functional and identification with $W(t)$ when $q = Q$.
- `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoGen_luh`:
  general Section 3.3 transition from `\eqref{rys}` to `\eqref{luh}`.
- `Papers.arxiv_2111_04274.tendsto_mul_gwoGen_afo`:
  general Section 3.3 transition from `\eqref{luh}` to `\eqref{afo}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. General $W$-Functional and Shared Helper Lemmas -/

/-- General $W$-functional for an arbitrary function $q : \mathbb{R} \to \mathbb{R}$ and target
constant $h \in \mathbb{R}$, generalizing (3.4) and (4.8):
$W_q(h, t) = (1 - h t^{-1})^N + N h t^{-1} - \sum_{j=1}^N q(t - \tau_j) -
\prod_{j=1}^N (1 - q(t - \tau_j))$. -/
def gwoGenW (q : ℝ → ℝ) (h t : ℝ) (r : ℕ × List ℕ) : ℝ :=
  (1 - h * t⁻¹) ^ r.2.length + (r.2.length : ℝ) * h * t⁻¹ -
    (∑ j ∈ Finset.range r.2.length, q (t - (r.2.getD j 0 : ℝ))) -
    (∏ j ∈ Finset.range r.2.length, (1 - q (t - (r.2.getD j 0 : ℝ))))

/-- Definitional unfolding of `gwoGenW`. -/
theorem gwoGenW_def (q : ℝ → ℝ) (h t : ℝ) (r : ℕ × List ℕ) :
    gwoGenW q h t r =
      (1 - h * t⁻¹) ^ r.2.length + (r.2.length : ℝ) * h * t⁻¹ -
        (∑ j ∈ Finset.range r.2.length, q (t - (r.2.getD j 0 : ℝ))) -
        (∏ j ∈ Finset.range r.2.length, (1 - q (t - (r.2.getD j 0 : ℝ)))) := by rfl

/-- When $q = Q$ and $h = h(d)$, `gwoGenW` agrees identically with `gwoW`. -/
theorem gwoGenW_gwoSurvivalProbReal_eq_gwoW (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (d t : ℝ) (r : ℕ × List ℕ) :
    gwoGenW (gwoSurvivalProbReal μ) (asymptoticSurvivalConst μ d) t r = gwoW μ d t r := by
  rw [gwoGenW_def, gwoW_def, gwoDaughterSurvivalSum_def, gwoDaughterExtinctionProd_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  linarith [gwoExtinctionProbReal_add_gwoSurvivalProbReal μ (t - (r.2.getD j 0 : ℝ))]

private lemma orderedBirthLife_getD {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) {j : ℕ}
    (hj : j ∈ Finset.range r.2.length) : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ r.1 := by
  have hlt : j < r.2.length := Finset.mem_range.mp hj
  have hmem : r.2.getD j 0 ∈ r.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact ((isOrderedBirthLife_iff r).mp hr).2.2 _ hmem

private lemma sum_Icc_one_eq_sum_range (k : ℕ) (h : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 k, h i) = ∑ j ∈ Finset.range k, h (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma prod_Icc_one_eq_prod_range (k : ℕ) (h : ℕ → ℝ) :
    (∏ i ∈ Finset.Icc 1 k, h i) = ∏ j ∈ Finset.range k, h (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]

private lemma prod_one_sub_mem_Icc (s : Finset ℕ) (h : ℕ → ℝ)
    (h0 : ∀ m ∈ s, 0 ≤ h m) (h1 : ∀ m ∈ s, h m ≤ 1) :
    0 ≤ ∏ m ∈ s, (1 - h m) ∧ ∏ m ∈ s, (1 - h m) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨ih0, ih1⟩ := ih (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    exact ⟨by nlinarith, by nlinarith⟩

private lemma one_sub_prod_one_sub_le_sum (s : Finset ℕ) (h : ℕ → ℝ)
    (h0 : ∀ m ∈ s, 0 ≤ h m) (h1 : ∀ m ∈ s, h m ≤ 1) :
    1 - ∏ m ∈ s, (1 - h m) ≤ ∑ m ∈ s, h m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨_, hprod_le⟩ := prod_one_sub_mem_Icc s h
      (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    have ih' := ih (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    nlinarith

private lemma one_sub_pow_sub_one_add_mul_bounds (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (1 - z) ^ n - 1 + (n : ℝ) * z ∧
      (1 - z) ^ n - 1 + (n : ℝ) * z ≤ (n : ℝ) ^ 2 * z ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_le : (1 - z) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hpow_ge : 1 - (n : ℝ) * z ≤ (1 - z) ^ n := by linarith [ih.1]
    have hstep : (1 - z) ^ (n + 1) - 1 + ((n + 1 : ℕ) : ℝ) * z =
        ((1 - z) ^ n - 1 + (n : ℝ) * z) + z * (1 - (1 - z) ^ n) := by
      rw [pow_succ, Nat.cast_succ]; ring
    have hnn : 0 ≤ z * (1 - (1 - z) ^ n) := mul_nonneg hz0 (by linarith)
    have hub : z * (1 - (1 - z) ^ n) ≤ (n : ℝ) * z ^ 2 := by nlinarith
    have hsq : (n : ℝ) ^ 2 * z ^ 2 + (n : ℝ) * z ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * z ^ 2 := by
      rw [Nat.cast_succ]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sq_nonneg z]
    exact ⟨by linarith, by linarith⟩

private lemma gwoGenW_eq_sum_one_sub_prodCoeff (q : ℝ → ℝ) (h t : ℝ) (r : ℕ × List ℕ) :
    gwoGenW q h t r =
      ∑ j ∈ Finset.range r.2.length,
        (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ))) *
          (1 - gwoProdCoeff r.2.length (fun _ ↦ h * t⁻¹)
            (fun i ↦ q (t - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) := by
  let f : ℕ → ℝ := fun _ ↦ h * t⁻¹
  let g : ℕ → ℝ := fun i ↦ q (t - (r.2.getD (i - 1) 0 : ℝ))
  have h1 : (∏ i ∈ Finset.Icc 1 r.2.length, (1 - f i)) = (1 - h * t⁻¹) ^ r.2.length := by
    rw [prod_Icc_one_eq_prod_range]; dsimp only [f]; rw [Finset.prod_const, Finset.card_range]
  have h2 : (∏ i ∈ Finset.Icc 1 r.2.length, (1 - g i)) =
      ∏ j ∈ Finset.range r.2.length, (1 - q (t - (r.2.getD j 0 : ℝ))) := by
    rw [prod_Icc_one_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [g]; rw [Nat.add_sub_cancel]
  have h3 : (∑ j ∈ Finset.range r.2.length, (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ)))) =
      (r.2.length : ℝ) * h * t⁻¹ - ∑ j ∈ Finset.range r.2.length, q (t - (r.2.getD j 0 : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hdiff := prod_one_sub_sub_prod_one_sub_eq r.2.length f g
  rw [h1, h2, sum_Icc_one_eq_sum_range] at hdiff
  have hdiff' : (1 - h * t⁻¹) ^ r.2.length -
      (∏ j ∈ Finset.range r.2.length, (1 - q (t - (r.2.getD j 0 : ℝ)))) =
      - ∑ j ∈ Finset.range r.2.length,
        (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ))) *
          gwoProdCoeff r.2.length f g (j + 1) := by
    have hsum_eq : (∑ j ∈ Finset.range r.2.length,
        (f (j + 1) - g (j + 1)) * gwoProdCoeff r.2.length f g (j + 1)) =
        ∑ j ∈ Finset.range r.2.length,
          (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ))) * gwoProdCoeff r.2.length f g (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, g]; rw [Nat.add_sub_cancel]
    linarith
  rw [gwoGenW_def]
  have hRHS : (∑ j ∈ Finset.range r.2.length,
      (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ))) * (1 - gwoProdCoeff r.2.length f g (j + 1))) =
      (∑ j ∈ Finset.range r.2.length, (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ)))) -
      (∑ j ∈ Finset.range r.2.length,
        (h * t⁻¹ - q (t - (r.2.getD j 0 : ℝ))) * gwoProdCoeff r.2.length f g (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hRHS, h3]; linarith

private lemma tendsto_setIntegral_offspringSq_gt_life (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [← integral_indicator MeasurableSet.of_discrete]
  rw [show (0 : ℝ) = ∫ _r : ℕ × List ℕ, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    IsCriticalGWOLaw.integrable_offspringSq
    (fun t ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
  · by_cases hr : (t : ℝ) * y < (r.1 : ℝ)
    · rw [Set.indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hr, norm_zero]; exact sq_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((r.1 : ℝ) / y))] with t ht
    have hle : (r.1 : ℝ) ≤ (t : ℝ) * y :=
      (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    simp [not_lt.mpr hle]

private lemma tendsto_setIntegral_offspringSq_gt_offspring (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℕ ↦
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * ε < (r.2.length : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [← integral_indicator MeasurableSet.of_discrete]
  rw [show (0 : ℝ) = ∫ _r : ℕ × List ℕ, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    IsCriticalGWOLaw.integrable_offspringSq
    (fun t ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
  · by_cases hr : (t : ℝ) * ε < (r.2.length : ℝ)
    · rw [Set.indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hr, norm_zero]; exact sq_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((r.2.length : ℝ) / ε))] with t ht
    have hle : (r.2.length : ℝ) ≤ (t : ℝ) * ε :=
      (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    simp [not_lt.mpr hle]

private lemma tendsto_gwoTruncExpect_offspringMulSubOne (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      gwoTruncExpect μ ((t : ℝ) * y)
        (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)))
      atTop (𝓝 (2 * offspringHalfVar μ)) := by
  rw [← integral_offspringMulSubOne_eq_two_mul_offspringHalfVar μ]
  simp_rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  refine tendsto_integral_of_dominated_convergence
    (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    IsCriticalGWOLaw.integrable_offspringSq
    (fun t ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
  · by_cases hr : (r.1 : ℝ) ≤ (t : ℝ) * y
    · rw [Set.indicator_of_mem hr]
      have hnn : 0 ≤ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1) := by
        cases h : r.2.length with
        | zero => simp
        | succ n => rw [Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_of_nonneg hnn]
      have hlen : (0 : ℝ) ≤ (r.2.length : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [Set.indicator_of_notMem hr, norm_zero]; exact sq_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((r.1 : ℝ) / y))] with t ht
    have hle : (r.1 : ℝ) ≤ (t : ℝ) * y :=
      (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    simp [hle]

private lemma integrable_genDaughterSum (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (t : ℝ) :
    Integrable (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length, q (t - (r.2.getD j 0 : ℝ))) μ := by
  refine (integrable_offspring μ).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hq01 _).1)]
  calc ∑ j ∈ Finset.range r.2.length, q (t - (r.2.getD j 0 : ℝ))
      ≤ ∑ _j ∈ Finset.range r.2.length, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hq01 _).2
    _ = (r.2.length : ℝ) := by simp

private lemma integrable_gwoGenW (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1) {h t : ℝ} (hh0 : 0 ≤ h) (ht : h ≤ t)
    (ht_pos : 0 < t) :
    Integrable (gwoGenW q h t) μ := by
  have hz0 : 0 ≤ h * t⁻¹ := mul_nonneg hh0 (inv_nonneg.mpr ht_pos.le)
  have hz1 : h * t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr ht
  have h1 : Integrable (fun r : ℕ × List ℕ ↦ (1 - h * t⁻¹) ^ r.2.length) μ :=
    (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith))
  have h2 : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * h * t⁻¹) μ := by
    have hEq : (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * h * t⁻¹) =
        fun r ↦ (r.2.length : ℝ) * (h * t⁻¹) := by ext r; ring
    rw [hEq]; exact (integrable_offspring μ).mul_const (h * t⁻¹)
  have h3 := integrable_genDaughterSum μ hq01 t
  have h4 : Integrable (fun r : ℕ × List ℕ ↦
      ∏ j ∈ Finset.range r.2.length, (1 - q (t - (r.2.getD j 0 : ℝ)))) μ :=
    (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        have ⟨h0, hle⟩ := prod_one_sub_mem_Icc (Finset.range r.2.length)
          (fun j ↦ q (t - (r.2.getD j 0 : ℝ))) (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2)
        rw [Real.norm_of_nonneg h0]; exact hle)
  exact ((h1.add h2).sub h3).sub h4

private lemma integrableOn_inv_sub_y (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {y : ℝ} (hy1 : y < 1) {t : ℕ} (ht_pos : 0 < (t : ℝ)) :
    IntegrableOn (fun r : ℕ × List ℕ ↦
        ∑ j ∈ Finset.range r.2.length, (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))))
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y} μ := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  rw [← integrable_indicator_iff MeasurableSet.of_discrete]
  refine ((integrable_offspring μ).const_mul (1 / ((t : ℝ) * (1 - y)))).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
  by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ) * y
  · rw [Set.indicator_of_mem hrt]
    have hterm : ∀ j ∈ Finset.range r.2.length,
        0 ≤ 1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) ∧
        1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) ≤ 1 / ((t : ℝ) * (1 - y)) := fun j hj ↦ by
      have hτ := orderedBirthLife_getD hr hj
      have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hrt
      have hsub_ge : (t : ℝ) * (1 - y) ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
      have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) :=
        lt_of_lt_of_le (mul_pos ht_pos h1y) hsub_ge
      exact ⟨by positivity, one_div_le_one_div_of_le (mul_pos ht_pos h1y) hsub_ge⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ (hterm j hj).1)]
    calc ∑ j ∈ Finset.range r.2.length, 1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))
        ≤ ∑ _j ∈ Finset.range r.2.length, (1 / ((t : ℝ) * (1 - y))) :=
          Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
      _ = (1 / ((t : ℝ) * (1 - y))) * (r.2.length : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hrt, norm_zero]; positivity

private lemma integrableOn_inv_sub_diff_y (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {y : ℝ} (hy1 : y < 1) {t : ℕ} (ht_pos : 0 < (t : ℝ)) :
    IntegrableOn (fun r : ℕ × List ℕ ↦
        ∑ j ∈ Finset.range r.2.length, (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)))
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y} μ := by
  have hEq : (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length, (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ))) =
      fun r ↦ (∑ j ∈ Finset.range r.2.length, (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)))) -
        (r.2.length : ℝ) * (1 / (t : ℝ)) := by
    ext r; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hEq]
  exact (integrableOn_inv_sub_y μ hy1 ht_pos).sub
    ((integrable_offspring μ).mul_const (1 / (t : ℝ))).integrableOn

private lemma sum_range_getD_eq_sum (l : List ℕ) :
    (∑ j ∈ Finset.range l.length, (l.getD j 0 : ℝ)) = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.cast_add, ← ih, add_comm]; simp

private lemma gwoProdCoeff_gen_bounds {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {hS q₂ y : ℝ} {t₀ t : ℕ} (hhS_pos : 0 < hS) (hq₂_gt : hS < q₂)
    (hq_upper : ∀ s : ℕ, t₀ ≤ s → (s : ℝ) * q (s : ℝ) ≤ q₂)
    (hy0 : 0 < y) (hy1 : y < 1) (ht_pos : 0 < (t : ℝ)) (hth : hS ≤ (t : ℝ))
    (ht0_le : (t₀ : ℝ) ≤ (t : ℝ) * (1 - y)) {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r)
    (hru : (r.1 : ℝ) ≤ (t : ℝ) * y) {j : ℕ} (hj : j ∈ Finset.range r.2.length) :
    let rc := gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
      (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
    let rr := gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
      (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
    let Qm := q₂ / ((t : ℝ) * (1 - y))
    (0 ≤ rc ∧ rc ≤ 1) ∧ (1 - rc ≤ (r.2.length : ℝ) * Qm) ∧
      (0 ≤ rr ∧ rr ≤ (r.2.length : ℝ) * Qm ∧ rr ≤ (r.2.length : ℝ) ^ 2 * Qm ^ 2) := by
  have hq₂_pos : 0 < q₂ := lt_trans hhS_pos hq₂_gt
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hj' : j + 1 ∈ Finset.Icc 1 r.2.length :=
    Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  have hf0 : ∀ i ∈ Finset.Icc 1 r.2.length, 0 ≤ hS * (t : ℝ)⁻¹ :=
    fun _ _ ↦ mul_nonneg hhS_pos.le (inv_nonneg.mpr ht_pos.le)
  have hf1 : ∀ i ∈ Finset.Icc 1 r.2.length, hS * (t : ℝ)⁻¹ ≤ 1 := fun _ _ ↦ by
    rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hth
  have hfq : ∀ i ∈ Finset.Icc 1 r.2.length, hS * (t : ℝ)⁻¹ ≤ q₂ / ((t : ℝ) * (1 - y)) :=
    fun _ _ ↦ by
      rw [← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right hq₂_gt.le ht_pos.le).trans
        (div_le_div_of_nonneg_left hq₂_pos.le (mul_pos ht_pos h1y_pos)
          (mul_le_of_le_one_right ht_pos.le (by linarith)))
  have hgq : ∀ i ∈ Finset.Icc 1 r.2.length,
      q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) ≤ q₂ / ((t : ℝ) * (1 - y)) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hτ := orderedBirthLife_getD hr (Finset.mem_range.mpr (by omega : i - 1 < r.2.length))
    have hτ_le : (r.2.getD (i - 1) 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
    have hτt : r.2.getD (i - 1) 0 ≤ t := Nat.cast_le (α := ℝ).mp (by nlinarith)
    have hcast : (t : ℝ) - (r.2.getD (i - 1) 0 : ℝ) = ((t - r.2.getD (i - 1) 0 : ℕ) : ℝ) :=
      (Nat.cast_sub hτt).symm
    have hsub_ge : (t : ℝ) * (1 - y) ≤ ((t - r.2.getD (i - 1) 0 : ℕ) : ℝ) := by
      rw [← hcast]; linarith
    have hsub_pos : 0 < ((t - r.2.getD (i - 1) 0 : ℕ) : ℝ) :=
      lt_of_lt_of_le (mul_pos ht_pos h1y_pos) hsub_ge
    rw [hcast]
    exact ((le_div_iff₀ hsub_pos).mpr (by
      rw [mul_comm]; exact hq_upper _ (Nat.cast_le.mp (ht0_le.trans hsub_ge)))).trans
      (div_le_div_of_nonneg_left hq₂_pos.le (mul_pos ht_pos h1y_pos) hsub_ge)
  have hQm_nn : 0 ≤ q₂ / ((t : ℝ) * (1 - y)) := by positivity
  refine ⟨⟨gwoProdCoeff_nonneg r.2.length _ _ hj' hf1 (fun _ _ ↦ (hq01 _).2),
    gwoProdCoeff_le_one r.2.length _ _ hj' hf0 hf1 (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2)⟩,
    (one_sub_gwoProdCoeff_le r.2.length _ _ hj' hf0 hf1 (fun _ _ ↦ (hq01 _).1)
      (fun _ _ ↦ (hq01 _).2) hfq hgq).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ 1)) hQm_nn),
    gwoProdRem_nonneg r.2.length _ _ hj' hf0 hf1 (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2),
    gwoProdRem_le_mul r.2.length _ _ hj' hQm_nn hf0 hf1 (fun _ _ ↦ (hq01 _).1)
      (fun _ _ ↦ (hq01 _).2) hfq hgq,
    gwoProdRem_le_sq_mul r.2.length _ _ hj' hQm_nn hf0 hf1 (fun _ _ ↦ (hq01 _).1)
      (fun _ _ ↦ (hq01 _).2) hfq hgq⟩

/-! ### 2. General Section 3.3 Steps: `\eqref{rys}` $\Rightarrow$ `\eqref{luh}` $\Rightarrow$
`\eqref{afo}` -/

/-- General Section 3.3 transition from `\eqref{rys}` to `\eqref{luh}` (lines 637–640) for an
arbitrary $[0, 1]$-valued function $q$ and target constant $h_* = h(d_*)$. -/
theorem tendsto_sq_mul_gwoGen_luh (μ : Measure (ℕ × List ℕ)) (d dStar : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    (hdStar : 0 ≤ dStar) {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hrys : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (q (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q (asymptoticSurvivalConst μ dStar) (t : ℝ)) +
        meanGenerationLength μ * asymptoticSurvivalConst μ dStar * ((t : ℝ) ^ 2)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 *
        ((((t : ℝ) * q (t : ℝ) - asymptoticSurvivalConst μ dStar) / (t : ℝ)) -
          gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            (∑ j ∈ Finset.range r.2.length,
              ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) -
                asymptoticSurvivalConst μ dStar) /
                ((t : ℝ) - (r.2.getD j 0 : ℝ)))) +
            gwoGenW q (asymptoticSurvivalConst μ dStar) (t : ℝ) r)))
      atTop (𝓝 0) := by
  let hS : ℝ := asymptoticSurvivalConst μ dStar
  have hhS_pos : 0 < hS := asymptoticSurvivalConst_pos μ ha hdStar
  have hL2 := tendsto_sq_mul_gwoTruncExpect_inv_sub μ d hd ha hy0 hy1
  have hL3 := tendsto_mul_integral_offspring_gt μ d hd hy0
  have hcorr : Tendsto (fun t : ℕ ↦
      hS * ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) -
          meanGenerationLength μ) -
      hS * ((t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ∂μ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦
        hS * ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length,
              ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) -
            meanGenerationLength μ))
        atTop (𝓝 (hS * (meanGenerationLength μ - meanGenerationLength μ))) :=
      (hL2.sub tendsto_const_nhds).const_mul hS
    have h2 : Tendsto (fun t : ℕ ↦
        hS * ((t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          (r.2.length : ℝ) ∂μ))
        atTop (𝓝 (hS * 0)) := hL3.const_mul hS
    simpa using h1.sub h2
  have hsum : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (q (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q hS (t : ℝ)) +
        meanGenerationLength μ * hS * ((t : ℝ) ^ 2)⁻¹) +
      (hS * ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) -
          meanGenerationLength μ) -
        hS * ((t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          (r.2.length : ℝ) ∂μ)))
      atTop (𝓝 0) := by simpa using hrys.add hcorr
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil hS))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hth : hS ≤ (t : ℝ) :=
    (Nat.le_ceil hS).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y}
  let fQ : ℕ × List ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))
  let fH : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length, hS * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)))
  let fPhi : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
        ((t : ℝ) - (r.2.getD j 0 : ℝ)))
  have hfQ_int : IntegrableOn fQ S μ := (integrable_genDaughterSum μ hq01 (t : ℝ)).integrableOn
  have hfH_int : IntegrableOn fH S μ := by
    have hEq : fH = fun r ↦ hS * ∑ j ∈ Finset.range r.2.length,
        (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) := by ext r; simp [fH, Finset.mul_sum]
    rw [hEq]; exact (integrableOn_inv_sub_y μ hy1 ht_pos).const_mul hS
  have hfW_int : IntegrableOn (gwoGenW q hS (t : ℝ)) S μ :=
    (integrable_gwoGenW μ hq01 hhS_pos.le hth ht_pos).integrableOn
  have hae_eq : ∀ᵐ r ∂μ.restrict S, fPhi r = fQ r - fH r := by
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    dsimp only [fPhi, fQ, fH]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
    have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) := by nlinarith
    have hτt : r.2.getD j 0 ≤ t := Nat.cast_le (α := ℝ).mp (by linarith)
    have hcast : ((t - r.2.getD j 0 : ℕ) : ℝ) = (t : ℝ) - (r.2.getD j 0 : ℝ) :=
      Nat.cast_sub hτt
    rw [hcast]
    have hne : (t : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
    field_simp
  have hfPhi_int : IntegrableOn fPhi S μ :=
    (hfQ_int.sub hfH_int).congr (EventuallyEq.symm hae_eq)
  have hPhiW : gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦ fPhi r + gwoGenW q hS (t : ℝ) r) =
      gwoTruncExpect μ ((t : ℝ) * y) fQ - gwoTruncExpect μ ((t : ℝ) * y) fH +
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q hS (t : ℝ)) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def, gwoTruncExpect_def, gwoTruncExpect_def,
      integral_add hfPhi_int hfW_int, integral_congr_ae hae_eq, integral_sub hfQ_int hfH_int]
  have hsplitN : (∫ r in S, (r.2.length : ℝ) ∂μ) +
      (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) = 1 := by
    have hcompl : {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} = Sᶜ := by
      ext r; simp [S]
    rw [hcompl, integral_add_compl MeasurableSet.of_discrete (integrable_offspring μ),
      ← offspringMean_def, IsCriticalGWOLaw.offspringMean_eq_one (μ := μ)]
  have hfH_eq : gwoTruncExpect μ ((t : ℝ) * y) fH =
      hS * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
        ∑ j ∈ Finset.range r.2.length, ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) +
      (hS / (t : ℝ)) * ∫ r in S, (r.2.length : ℝ) ∂μ := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_inv_sub_diff_y μ hy1 ht_pos).const_mul hS)
        ((integrable_offspring μ).const_mul (hS / (t : ℝ))).integrableOn]
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun r _ ↦ ?_
    dsimp only [fH]
    rw [Finset.mul_sum]
    have hconst : (hS / (t : ℝ)) * (r.2.length : ℝ) =
        ∑ _j ∈ Finset.range r.2.length, (hS / (t : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplitH : (hS / (t : ℝ)) * (∫ r in S, (r.2.length : ℝ) ∂μ) =
      hS / (t : ℝ) - (hS / (t : ℝ)) *
        (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) := by
    linarith [congrArg ((hS / (t : ℝ)) * ·) hsplitN]
  have hq_eq : ((t : ℝ) * q (t : ℝ) - hS) / (t : ℝ) = q (t : ℝ) - hS / (t : ℝ) := by
    field_simp
  rw [hPhiW, hfH_eq, hsplitH, hq_eq]
  field_simp; ring

/-- General Section 3.3 transition from `\eqref{rys}` and two-sided bounds to `\eqref{afo}`
(lines 642–675) for an arbitrary $[0, 1]$-valued function $q$ and target constant $h_* = h(d_*)$. -/
theorem tendsto_mul_gwoGen_afo (μ : Measure (ℕ × List ℕ)) (d dStar : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    (hdStar : 0 ≤ dStar) {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {q₂ : ℝ} {t₀ : ℕ} (hq₂_gt : asymptoticSurvivalConst μ dStar < q₂)
    (hq_upper : ∀ t : ℕ, t₀ ≤ t → (t : ℝ) * q (t : ℝ) ≤ q₂)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hrys : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (q (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q (asymptoticSurvivalConst μ dStar) (t : ℝ)) +
        meanGenerationLength μ * asymptoticSurvivalConst μ dStar * ((t : ℝ) ^ 2)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) *
        (((t : ℝ) * q (t : ℝ) - asymptoticSurvivalConst μ dStar) -
          gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length,
              (((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) -
                asymptoticSurvivalConst μ dStar) *
                gwoProdCoeff r.2.length (fun _ ↦ asymptoticSurvivalConst μ dStar * (t : ℝ)⁻¹)
                  (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) *
                ((t : ℝ) / ((t : ℝ) - (r.2.getD j 0 : ℝ))))))
      atTop (𝓝 0) := by
  let hS : ℝ := asymptoticSurvivalConst μ dStar
  have hhS_pos : 0 < hS := asymptoticSurvivalConst_pos μ ha hdStar
  have hq₂_pos : 0 < q₂ := lt_trans hhS_pos hq₂_gt
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hluh := tendsto_sq_mul_gwoGen_luh μ d dStar hd ha hdStar hq01 hy0 hy1 hrys
  let rem (t : ℕ) : ℝ :=
    gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
      ∑ j ∈ Finset.range r.2.length,
        (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
          (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)))
  have hrem_zero : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * rem t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have ha_pos : 0 < meanGenerationLength μ := meanGenerationLength_pos μ ha
    let ε : ℝ := (δ / 2) / ((q₂ * hS / (1 - y)) * (meanGenerationLength μ + 1))
    have hε_pos : 0 < ε := by positivity
    have hev_L2 : ∀ᶠ t : ℕ in atTop,
        (t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) <
          meanGenerationLength μ + 1 :=
      (tendsto_sq_mul_gwoTruncExpect_inv_sub μ d hd ha hy0 hy1).eventually
        (Iio_mem_nhds (by linarith))
    have hev_tail : ∀ᶠ t : ℕ in atTop,
        (q₂ * hS / (1 - y) ^ 2) *
          (∫ r in {r : ℕ × List ℕ | (t : ℝ) * ε < (r.2.length : ℝ)},
            (r.2.length : ℝ) ^ 2 ∂μ) < δ / 2 := by
      have ht := (tendsto_setIntegral_offspringSq_gt_offspring μ hε_pos).const_mul
        (q₂ * hS / (1 - y) ^ 2)
      rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (by linarith))
    let T_min : ℕ := max 1 (max (Nat.ceil hS) (Nat.ceil ((t₀ : ℝ) / (1 - y))))
    have hev := (eventually_ge_atTop T_min).and (hev_L2.and hev_tail)
    rw [eventually_atTop] at hev; rcases hev with ⟨T, hT⟩
    refine ⟨T, fun t ht ↦ ?_⟩
    rcases hT t ht with ⟨ht_min, hL2_lt, htail_lt⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht_min
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
    have hth : hS ≤ (t : ℝ) := (Nat.le_ceil hS).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_min))
    have ht0_le : (t₀ : ℝ) ≤ (t : ℝ) * (1 - y) :=
      (div_le_iff₀ h1y_pos).mp ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_min)))
    let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y}
    let A : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (t : ℝ) * ε < (r.2.length : ℝ)}
    have h1r_bound : ∀ r : ℕ × List ℕ, IsOrderedBirthLife r → (r.1 : ℝ) ≤ (t : ℝ) * y →
        ∀ j ∈ Finset.range r.2.length,
          0 ≤ 1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) ∧
          1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) ≤
            (r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y))) := fun r hr hru j hj ↦ by
      have hb := gwoProdCoeff_gen_bounds hq01 hhS_pos hq₂_gt hq_upper hy0 hy1 ht_pos hth ht0_le
        hr hru hj
      exact ⟨sub_nonneg.mpr hb.1.2, hb.2.1⟩
    let gRem : ℕ × List ℕ → ℝ := S.indicator (fun r ↦
      ∑ j ∈ Finset.range r.2.length,
        (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
          (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)))
    let gMaj : ℕ × List ℕ → ℝ := fun r ↦
      (q₂ * ε * hS / (1 - y)) *
        (S.indicator (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) r) +
      (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) *
        (A.indicator (fun r ↦ (r.2.length : ℝ) ^ 2) r)
    have hgMaj_int : Integrable gMaj μ :=
      (((integrable_indicator_iff MeasurableSet.of_discrete).mpr
        (integrableOn_inv_sub_diff_y μ hy1 ht_pos)).const_mul _).add
      (((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).indicator
        MeasurableSet.of_discrete).const_mul _)
    have hpt_bound : ∀ᵐ r ∂μ, 0 ≤ gRem r ∧ gRem r ≤ gMaj r := by
      filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
      by_cases hru : (r.1 : ℝ) ≤ (t : ℝ) * y
      · have hnn_sum : 0 ≤ gRem r := by
          dsimp only [gRem]; rw [Set.indicator_of_mem hru]
          refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (h1r_bound r hr hru j hj).1
          have hτ := orderedBirthLife_getD hr hj
          have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
          exact sub_nonneg.mpr (div_le_div_of_nonneg_left hhS_pos.le (by nlinarith) (by linarith))
        refine ⟨hnn_sum, ?_⟩
        dsimp only [gRem, gMaj]; rw [Set.indicator_of_mem hru, Set.indicator_of_mem hru]
        by_cases hN : (t : ℝ) * ε < (r.2.length : ℝ)
        · have hA : r ∈ A := hN
          have hS_nn : 0 ≤ (q₂ * ε * hS / (1 - y)) *
              ∑ j ∈ Finset.range r.2.length,
                ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) := by
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
            have hτ := orderedBirthLife_getD hr hj
            have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
            exact sub_nonneg.mpr (one_div_le_one_div_of_le (by nlinarith) (by linarith))
          have hterm_ub : ∀ j ∈ Finset.range r.2.length,
              (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
                (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                  (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) ≤
                (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) * (r.2.length : ℝ) := fun j hj ↦ by
            have hτ := orderedBirthLife_getD hr hj
            have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
            have hsub_ge : (t : ℝ) * (1 - y) ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
            have h1 : hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ) ≤
                hS / ((t : ℝ) * (1 - y)) := by
              have hle1 := div_le_div_of_nonneg_left hhS_pos.le (mul_pos ht_pos h1y_pos) hsub_ge
              have hht : 0 ≤ hS / (t : ℝ) := by positivity
              linarith
            have h2 := h1r_bound r hr hru j hj
            calc (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
                  (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                    (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))
                ≤ (hS / ((t : ℝ) * (1 - y))) *
                    ((r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y)))) :=
                  mul_le_mul h1 h2.2 h2.1 (by positivity)
              _ = (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) * (r.2.length : ℝ) := by
                  have hne1 : (t : ℝ) ≠ 0 := ht_pos.ne'
                  have hne2 : 1 - y ≠ 0 := h1y_pos.ne'
                  field_simp
          have hsum_le : (∑ j ∈ Finset.range r.2.length,
              (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
                (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                  (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))) ≤
              (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) * (r.2.length : ℝ) ^ 2 := by
            calc _ ≤ ∑ _j ∈ Finset.range r.2.length,
                    ((q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) * (r.2.length : ℝ)) :=
                  Finset.sum_le_sum hterm_ub
              _ = (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) * (r.2.length : ℝ) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [Set.indicator_of_mem hA]; linarith
        · have hN_le : (r.2.length : ℝ) ≤ (t : ℝ) * ε := not_lt.mp hN
          have hA_nn : 0 ≤ (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) *
              (A.indicator (fun r ↦ (r.2.length : ℝ) ^ 2) r) := by
            rw [Set.indicator_of_notMem hN]; simp
          have hsum_le : (∑ j ∈ Finset.range r.2.length,
              (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
                (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                  (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))) ≤
              (q₂ * ε * hS / (1 - y)) * ∑ j ∈ Finset.range r.2.length,
                ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hτ := orderedBirthLife_getD hr hj
            have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
            have hdiff_nn : 0 ≤ 1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le (by nlinarith) (by linarith))
            have h1r_eps : 1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) ≤
                q₂ * ε / (1 - y) := by
              have h1 := (h1r_bound r hr hru j hj).2
              have h2 : (r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y))) ≤
                  ((t : ℝ) * ε) * (q₂ / ((t : ℝ) * (1 - y))) :=
                mul_le_mul_of_nonneg_right hN_le (by positivity)
              have h3 : ((t : ℝ) * ε) * (q₂ / ((t : ℝ) * (1 - y))) = q₂ * ε / (1 - y) := by
                have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp
              linarith
            calc (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
                  (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                    (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))
                = (hS * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ))) *
                    (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                      (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) := by ring
              _ ≤ (hS * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ))) *
                    (q₂ * ε / (1 - y)) :=
                  mul_le_mul_of_nonneg_left h1r_eps (mul_nonneg hhS_pos.le hdiff_nn)
              _ = (q₂ * ε * hS / (1 - y)) *
                    (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) := by ring
          linarith
      · dsimp only [gRem, gMaj]
        rw [Set.indicator_of_notMem hru, Set.indicator_of_notMem hru, mul_zero, zero_add]
        refine ⟨le_rfl, mul_nonneg (by positivity) ?_⟩
        by_cases hA : r ∈ A
        · rw [Set.indicator_of_mem hA]; exact sq_nonneg _
        · rw [Set.indicator_of_notMem hA]
    have hrem_int : Integrable gRem μ :=
      hgMaj_int.mono' (measurable_of_countable _).aestronglyMeasurable
        (hpt_bound.mono fun r ⟨h0, hle⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact hle)
    have hrem_nn : 0 ≤ rem t := by
      dsimp only [rem]; rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
      exact integral_nonneg_of_ae (hpt_bound.mono fun _ h ↦ h.1)
    have hrem_le : rem t ≤ ∫ r, gMaj r ∂μ := by
      dsimp only [rem]; rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
      exact integral_mono_ae hrem_int hgMaj_int (hpt_bound.mono fun _ h ↦ h.2)
    have hgMaj_eval : (∫ r, gMaj r ∂μ) =
        (q₂ * ε * hS / (1 - y)) * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) +
        (q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) *
          ∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ := by
      dsimp only [gMaj]
      rw [integral_add
          (((integrable_indicator_iff MeasurableSet.of_discrete).mpr
            (integrableOn_inv_sub_diff_y μ hy1 ht_pos)).const_mul _)
          (((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).indicator
            MeasurableSet.of_discrete).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator MeasurableSet.of_discrete,
        integral_indicator MeasurableSet.of_discrete, gwoTruncExpect_def]
    rw [hgMaj_eval] at hrem_le
    have hmul_le : (t : ℝ) ^ 2 * rem t ≤
        (q₂ * ε * hS / (1 - y)) *
          ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length,
              ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))))) +
        (q₂ * hS / (1 - y) ^ 2) * ∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ := by
      have h1 := mul_le_mul_of_nonneg_left hrem_le (sq_nonneg (t : ℝ))
      have h2 : (t : ℝ) ^ 2 * ((q₂ * hS / ((t : ℝ) ^ 2 * (1 - y) ^ 2)) *
          ∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ) =
          (q₂ * hS / (1 - y) ^ 2) * ∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ := by
        have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp
      linarith
    have hfirst : (q₂ * ε * hS / (1 - y)) *
        ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))))) ≤ δ / 2 := by
      have h1 : (q₂ * ε * hS / (1 - y)) *
          ((t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length,
              ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))))) ≤
          (q₂ * ε * hS / (1 - y)) * (meanGenerationLength μ + 1) :=
        mul_le_mul_of_nonneg_left hL2_lt.le (by positivity)
      have h2 : (q₂ * ε * hS / (1 - y)) * (meanGenerationLength μ + 1) = δ / 2 := by
        dsimp only [ε]
        have hne1 : 1 - y ≠ 0 := h1y_pos.ne'
        have hne2 : q₂ * hS ≠ 0 := by positivity
        have hne3 : meanGenerationLength μ + 1 ≠ 0 := by positivity
        field_simp
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hrem_nn)]
    linarith
  have hcomb : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 *
        ((((t : ℝ) * q (t : ℝ) - hS) / (t : ℝ)) -
          gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            (∑ j ∈ Finset.range r.2.length,
              ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
                ((t : ℝ) - (r.2.getD j 0 : ℝ)))) +
            gwoGenW q hS (t : ℝ) r)) -
      (t : ℝ) ^ 2 * rem t)
      atTop (𝓝 0) := by simpa using hluh.sub hrem_zero
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil hS))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hth : hS ≤ (t : ℝ) :=
    (Nat.le_ceil hS).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y}
  let f1 : ℕ × List ℕ → ℝ := fun r ↦
    (∑ j ∈ Finset.range r.2.length,
      ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
        ((t : ℝ) - (r.2.getD j 0 : ℝ)))) +
    gwoGenW q hS (t : ℝ) r
  let f2 : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
        (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
          (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))
  let f3 : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
        ((t : ℝ) - (r.2.getD j 0 : ℝ))) *
        gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
          (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
  have hf1_int : IntegrableOn f1 S μ := by
    have hsum_int : IntegrableOn (fun r : ℕ × List ℕ ↦
        ∑ j ∈ Finset.range r.2.length,
          ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
            ((t : ℝ) - (r.2.getD j 0 : ℝ)))) S μ := by
      have hae : ∀ᵐ r ∂μ.restrict S,
          (∑ j ∈ Finset.range r.2.length,
            ((((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) /
              ((t : ℝ) - (r.2.getD j 0 : ℝ)))) =
          (∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
            hS * ∑ j ∈ Finset.range r.2.length, (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) := by
        refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
          (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hτ := orderedBirthLife_getD hr hj
        have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
        have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) := by nlinarith
        have hτt : r.2.getD j 0 ≤ t := Nat.cast_le (α := ℝ).mp (by linarith)
        rw [Nat.cast_sub hτt]
        have hne : (t : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
        field_simp
      exact ((integrable_genDaughterSum μ hq01 (t : ℝ)).integrableOn.sub
        ((integrableOn_inv_sub_y μ hy1 ht_pos).const_mul hS)).congr (EventuallyEq.symm hae)
    exact hsum_int.add (integrable_gwoGenW μ hq01 hhS_pos.le hth ht_pos).integrableOn
  have hf2_int : IntegrableOn f2 S μ := by
    rw [← integrable_indicator_iff MeasurableSet.of_discrete]
    refine (((integrable_indicator_iff MeasurableSet.of_discrete).mpr
      (integrableOn_inv_sub_diff_y μ hy1 ht_pos)).const_mul hS).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
    by_cases hru : (r.1 : ℝ) ≤ (t : ℝ) * y
    · rw [Set.indicator_of_mem hru, Set.indicator_of_mem hru]
      dsimp only [f2]
      have hterm : ∀ j ∈ Finset.range r.2.length,
          0 ≤ (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
            (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
              (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) ∧
          (hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ)) *
            (1 - gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
              (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) ≤
            hS * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) := fun j hj ↦ by
        have hτ := orderedBirthLife_getD hr hj
        have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
        have hj' : j + 1 ∈ Finset.Icc 1 r.2.length := by
          rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hf0 : ∀ i ∈ Finset.Icc 1 r.2.length, 0 ≤ hS * (t : ℝ)⁻¹ :=
          fun _ _ ↦ mul_nonneg hhS_pos.le (inv_nonneg.mpr ht_pos.le)
        have hf1 : ∀ i ∈ Finset.Icc 1 r.2.length, hS * (t : ℝ)⁻¹ ≤ 1 := fun _ _ ↦ by
          rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hth
        have hr0 := gwoProdCoeff_nonneg r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
          (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) hj' hf1 (fun _ _ ↦ (hq01 _).2)
        have hr1 := gwoProdCoeff_le_one r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
          (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) hj' hf0 hf1
          (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2)
        have hdiff_nn : 0 ≤ hS / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - hS / (t : ℝ) :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left hhS_pos.le (by nlinarith) (by linarith))
        refine ⟨mul_nonneg hdiff_nn (by linarith), ?_⟩
        have hle := mul_le_of_le_one_right hdiff_nn (sub_le_self 1 hr0)
        exact hle.trans_eq (by ring)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ (hterm j hj).1), Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
    · rw [Set.indicator_of_notMem hru, Set.indicator_of_notMem hru, norm_zero, mul_zero]
  have hae_add : ∀ᵐ r ∂μ.restrict S, f1 r + f2 r = f3 r := by
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    dsimp only [f1, f2, f3]
    rw [gwoGenW_eq_sum_one_sub_prodCoeff, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
    have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) := by nlinarith
    have hτt : r.2.getD j 0 ≤ t := Nat.cast_le (α := ℝ).mp (by linarith)
    rw [Nat.cast_sub hτt]
    have hne : (t : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
    field_simp; ring
  have hE_eq : gwoTruncExpect μ ((t : ℝ) * y) f1 + rem t =
      gwoTruncExpect μ ((t : ℝ) * y) f3 := by
    dsimp only [rem]
    rw [gwoTruncExpect_def, gwoTruncExpect_def, gwoTruncExpect_def,
      ← integral_add hf1_int hf2_int, integral_congr_ae hae_add]
  have hmul_E : (t : ℝ) * gwoTruncExpect μ ((t : ℝ) * y) f3 =
      gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
        ∑ j ∈ Finset.range r.2.length,
          (((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) *
            gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
              (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) *
            ((t : ℝ) / ((t : ℝ) - (r.2.getD j 0 : ℝ)))) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def, ← integral_const_mul]
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun r _ ↦ ?_
    dsimp only [f3]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hLHS_alg : (t : ℝ) ^ 2 * ((((t : ℝ) * q (t : ℝ) - hS) / (t : ℝ)) -
      gwoTruncExpect μ ((t : ℝ) * y) f1) - (t : ℝ) ^ 2 * rem t =
      (t : ℝ) * (((t : ℝ) * q (t : ℝ) - hS) -
        (t : ℝ) * (gwoTruncExpect μ ((t : ℝ) * y) f1 + rem t)) := by
    field_simp; ring
  rw [hLHS_alg, hE_eq, hmul_E]


end Papers.arxiv_2111_04274
