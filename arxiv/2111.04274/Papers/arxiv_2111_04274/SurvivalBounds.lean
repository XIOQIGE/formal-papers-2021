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

public import Papers.arxiv_2111_04274.Lemmas
public import Papers.arxiv_2111_04274.SevastyanovAndExamples

/-!
# Section 3.2 Propositions 1 and 2: Upper and Lower Survival Bounds

Formalizes the generating-function decomposition (3.15), upper bound (3.16), Proposition 1,
strict positivity $Q(t) > 0$, lower bound (3.17), Proposition 2, and the combined two-sided
survival bound (3.7) from Section 3.1–3.2 of Serik Sagitov, *Critical branching as a pure death
process
coming down from infinity* (`arXiv:2111.04274`, lines 383–395 and 532–606).

## Main declarations

- `Papers.arxiv_2111_04274.gwoPhi_gwoSurvivalProb_eq`,
  `Papers.arxiv_2111_04274.gwoPhi_gwoSurvivalProb_le`:
  identity (3.15) and upper bound (3.16).
- `Papers.arxiv_2111_04274.exists_upper_bound_mul_gwoSurvivalProb`,
  `Papers.arxiv_2111_04274.isBoundedUnder_mul_gwoSurvivalProb`:
  Proposition 1: $\limsup_{t \to \infty} t Q(t) < \infty$.
- `Papers.arxiv_2111_04274.gwoSurvivalProb_pos`:
  strict positivity $Q(t) > 0$ for all $t \in \mathbb{N}$ under a critical GWO law.
- `Papers.arxiv_2111_04274.gwoSurvivalProdCoeff`,
  `Papers.arxiv_2111_04274.gwoPhi_gwoSurvivalProb_ge`:
  product-difference coefficient $r_j^*(t)$ and lower bound (3.17).
- `Papers.arxiv_2111_04274.exists_lower_bound_mul_gwoSurvivalProb`,
  `Papers.arxiv_2111_04274.exists_bounds_mul_gwoSurvivalProb`:
  Proposition 2 and combined two-sided bound (3.7).
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Identity (3.15) and Upper Bound (3.16) -/

private lemma orderedBirthLife_getD {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) {j : ℕ}
    (hj : j ∈ Finset.range r.2.length) : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ r.1 := by
  have hlt : j < r.2.length := Finset.mem_range.mp hj
  have hmem : r.2.getD j 0 ∈ r.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact ((isOrderedBirthLife_iff r).mp hr).2.2 _ hmem

private lemma prod_mem_Icc (s : Finset ℕ) (h : ℕ → ℝ)
    (h0 : ∀ m ∈ s, 0 ≤ h m) (h1 : ∀ m ∈ s, h m ≤ 1) :
    0 ≤ ∏ m ∈ s, h m ∧ ∏ m ∈ s, h m ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨ih0, ih1⟩ := ih (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    exact ⟨mul_nonneg ha0 ih0, by nlinarith⟩

private lemma gwoDaughterExtinctionProd_mem_Icc (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℝ) (r : ℕ × List ℕ) :
    0 ≤ gwoDaughterExtinctionProd μ t r ∧ gwoDaughterExtinctionProd μ t r ≤ 1 := by
  rw [gwoDaughterExtinctionProd_def]
  exact prod_mem_Icc _ _ (fun _ _ ↦ gwoExtinctionProbReal_nonneg μ _)
    (fun _ _ ↦ gwoExtinctionProbReal_le_one μ _)

private lemma integrable_gwoDaughterExtinctionProd (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℝ) : Integrable (gwoDaughterExtinctionProd μ t) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      have ⟨h0, h1⟩ := gwoDaughterExtinctionProd_mem_Icc μ t r
      rw [Real.norm_of_nonneg h0]; exact h1)

private lemma pow_gwoExtinctionProb_mem_Icc (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t n : ℕ) :
    0 ≤ (gwoExtinctionProb μ t) ^ n ∧ (gwoExtinctionProb μ t) ^ n ≤ 1 :=
  ⟨pow_nonneg (gwoExtinctionProb_nonneg μ t) n,
    pow_le_one₀ (gwoExtinctionProb_nonneg μ t) (gwoExtinctionProb_le_one μ t)⟩

private lemma integrable_pow_gwoExtinctionProb (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℕ) :
    Integrable (fun r : ℕ × List ℕ ↦ (gwoExtinctionProb μ t) ^ r.2.length) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      have ⟨h0, h1⟩ := pow_gwoExtinctionProb_mem_Icc μ t r.2.length
      rw [Real.norm_of_nonneg h0]; exact h1)

private lemma prod_Icc_one_eq_prod_range (k : ℕ) (h : ℕ → ℝ) :
    (∏ i ∈ Finset.Icc 1 k, h i) = ∏ j ∈ Finset.range k, h (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]

private lemma sum_Icc_one_eq_sum_range (k : ℕ) (h : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 k, h i) = ∑ j ∈ Finset.range k, h (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

/-- Product-difference coefficient $r_j^*(t)$ from the proof of Proposition 2 (`\label{Ly}`,
lines 575–578), defined via Lemma 4 (`gwoProdCoeff`) with $f_i = Q(t - \tau_i)$ and
$g_i = Q(t)$ for $0$-indexed child $j \in \{0, \dots, N - 1\}$. -/
def gwoSurvivalProdCoeff (μ : Measure (ℕ × List ℕ)) (t : ℕ) (r : ℕ × List ℕ) (j : ℕ) : ℝ :=
  gwoProdCoeff r.2.length
    (fun i ↦ gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ)))
    (fun _ ↦ gwoSurvivalProb μ t)
    (j + 1)

/-- Definitional unfolding of `gwoSurvivalProdCoeff`. -/
theorem gwoSurvivalProdCoeff_def (μ : Measure (ℕ × List ℕ)) (t : ℕ) (r : ℕ × List ℕ) (j : ℕ) :
    gwoSurvivalProdCoeff μ t r j =
      gwoProdCoeff r.2.length
        (fun i ↦ gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ)))
        (fun _ ↦ gwoSurvivalProb μ t)
        (j + 1) := by rfl

/-- Nonnegativity $0 \le r_j^*(t)$ of `gwoSurvivalProdCoeff`. -/
theorem gwoSurvivalProdCoeff_nonneg (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    (t : ℕ) (r : ℕ × List ℕ) {j : ℕ} (hj : j ∈ Finset.range r.2.length) :
    0 ≤ gwoSurvivalProdCoeff μ t r j := by
  rw [gwoSurvivalProdCoeff_def]
  have hj' : j + 1 ∈ Finset.Icc 1 r.2.length := by
    rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact gwoProdCoeff_nonneg r.2.length _ _ hj'
    (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _) (fun _ _ ↦ gwoSurvivalProb_le_one μ t)

/-- Upper bound $r_j^*(t) \le 1$ of `gwoSurvivalProdCoeff`. -/
theorem gwoSurvivalProdCoeff_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    (t : ℕ) (r : ℕ × List ℕ) {j : ℕ} (hj : j ∈ Finset.range r.2.length) :
    gwoSurvivalProdCoeff μ t r j ≤ 1 := by
  rw [gwoSurvivalProdCoeff_def]
  have hj' : j + 1 ∈ Finset.Icc 1 r.2.length := by
    rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact gwoProdCoeff_le_one r.2.length _ _ hj'
    (fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _) (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)
    (fun _ _ ↦ gwoSurvivalProb_nonneg μ t) (fun _ _ ↦ gwoSurvivalProb_le_one μ t)

/-- Algebraic representation $P(t)^N - \prod_{j=1}^N P(t - \tau_j) = \sum_{j=1}^N (Q(t - \tau_j) -
Q(t)) r_j^*(t)$ from the proofs of Propositions 1 and 2 (lines 544 and 575). -/
theorem pow_gwoExtinctionProb_sub_gwoDaughterExtinctionProd (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℕ) (r : ℕ × List ℕ) :
    (gwoExtinctionProb μ t) ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r =
      ∑ j ∈ Finset.range r.2.length,
        (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t) *
          gwoSurvivalProdCoeff μ t r j := by
  let f : ℕ → ℝ := fun i ↦ gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))
  let g : ℕ → ℝ := fun _ ↦ gwoSurvivalProb μ t
  have h1 : (∏ i ∈ Finset.Icc 1 r.2.length, (1 - g i)) = (gwoExtinctionProb μ t) ^ r.2.length := by
    rw [prod_Icc_one_eq_prod_range]
    have hEq : ∀ j ∈ Finset.range r.2.length, 1 - g (j + 1) = gwoExtinctionProb μ t := fun _ _ ↦ by
      dsimp only [g]; linarith [gwoExtinctionProb_add_gwoSurvivalProb μ t]
    rw [Finset.prod_congr rfl hEq, Finset.prod_const, Finset.card_range]
  have h2 : (∏ i ∈ Finset.Icc 1 r.2.length, (1 - f i)) =
      gwoDaughterExtinctionProd μ (t : ℝ) r := by
    rw [prod_Icc_one_eq_prod_range, gwoDaughterExtinctionProd_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [f]; rw [Nat.add_sub_cancel]
    linarith [gwoExtinctionProbReal_add_gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ))]
  rw [← h1, ← h2, prod_one_sub_sub_prod_one_sub_eq, sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f, g]; rw [Nat.add_sub_cancel, ← gwoSurvivalProdCoeff_def]

/-- Decomposition (3.15) (`\label{Nad}`, lines 537–539): for $u \le t$,
$\Phi(Q(t)) = \mathrm{E}_u(P(t)^N - \prod_{j=1}^N P(t - \tau_j)) + \mathrm{P}(L > u) -
\mathrm{E}(1 - P(t)^N; L > u) - \mathrm{E}(\prod_{j=1}^N P(t - \tau_j); u < L \le t)$. -/
theorem gwoPhi_gwoSurvivalProb_eq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {u : ℝ} {t : ℕ} (hut : u ≤ (t : ℝ)) :
    gwoPhi μ (gwoSurvivalProb μ t) =
      gwoTruncExpect μ u
        (fun r ↦ (gwoExtinctionProb μ t) ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r) +
      μ.real {r : ℕ × List ℕ | u < (r.1 : ℝ)} -
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
        (1 - (gwoExtinctionProb μ t) ^ r.2.length) ∂μ) -
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
        gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ) := by
  let P : ℝ := gwoExtinctionProb μ t
  let Q : ℝ := gwoSurvivalProb μ t
  have hPQ : 1 - Q = P := by
    dsimp only [P, Q]; linarith [gwoExtinctionProb_add_gwoSurvivalProb μ t]
  have hP_int : Integrable (fun r : ℕ × List ℕ ↦ P ^ r.2.length) μ :=
    integrable_pow_gwoExtinctionProb μ t
  have hsub_int : Integrable (fun r : ℕ × List ℕ ↦ P ^ r.2.length - 1) μ :=
    hP_int.sub (integrable_const 1)
  have hN_int : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * Q) μ :=
    (integrable_offspring μ).mul_const Q
  have hD_int : Integrable (gwoDaughterExtinctionProd μ (t : ℝ)) μ :=
    integrable_gwoDaughterExtinctionProd μ (t : ℝ)
  have hphi : gwoPhi μ Q = (∫ r, P ^ r.2.length ∂μ) - P := by
    rw [gwoPhi_def]; simp_rw [hPQ]
    rw [integral_add hsub_int hN_int, integral_sub hP_int (integrable_const 1), integral_const,
      probReal_univ, one_smul, integral_mul_const, ← offspringMean_def,
      IsCriticalGWOLaw.offspringMean_eq_one (μ := μ), one_mul]
    linarith
  have hP_eq : P = ∫ r, {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)}.indicator
      (gwoDaughterExtinctionProd μ (t : ℝ)) r ∂μ := by
    dsimp only [P]
    rw [gwoExtinctionProb_eq_gwoTruncExpect μ t, gwoTruncExpect_def,
      ← integral_indicator MeasurableSet.of_discrete]
  let g₁ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}.indicator
    (fun r ↦ P ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r)
  let g₂ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | u < (r.1 : ℝ)}.indicator (fun _ ↦ (1 : ℝ))
  let g₃ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | u < (r.1 : ℝ)}.indicator
    (fun r ↦ 1 - P ^ r.2.length)
  let g₄ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}.indicator
    (gwoDaughterExtinctionProd μ (t : ℝ))
  have hg₁ : Integrable g₁ μ := (hP_int.sub hD_int).indicator MeasurableSet.of_discrete
  have hg₂ : Integrable g₂ μ := (integrable_const 1).indicator MeasurableSet.of_discrete
  have hg₃ : Integrable g₃ μ :=
    ((integrable_const 1).sub hP_int).indicator MeasurableSet.of_discrete
  have hg₄ : Integrable g₄ μ := hD_int.indicator MeasurableSet.of_discrete
  have hpt : ∀ r : ℕ × List ℕ,
      P ^ r.2.length - {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)}.indicator
        (gwoDaughterExtinctionProd μ (t : ℝ)) r =
      g₁ r + g₂ r - g₃ r - g₄ r := fun r ↦ by
    dsimp only [g₁, g₂, g₃, g₄]
    by_cases hru : (r.1 : ℝ) ≤ u
    · have hrt : (r.1 : ℝ) ≤ (t : ℝ) := hru.trans hut
      have h1 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h2 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := not_lt.mpr hru
      have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
      have h4 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} :=
        fun h ↦ (not_lt.mpr hru) h.1
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h2, Set.indicator_of_notMem h4]; ring
    · have hru' : u < (r.1 : ℝ) := not_le.mp hru
      have h1 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h2 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := hru'
      by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ)
      · have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
        have h4 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} := ⟨hru', hrt⟩
        rw [Set.indicator_of_mem h3, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h2, Set.indicator_of_mem h4]; ring
      · have h3 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
        have h4 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} := fun h ↦ hrt h.2
        rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h2, Set.indicator_of_notMem h4]; ring
  have h_diff : (∫ r, P ^ r.2.length ∂μ) - P =
      ∫ r, (g₁ r + g₂ r - g₃ r - g₄ r) ∂μ := by
    calc (∫ r, P ^ r.2.length ∂μ) - P
        = (∫ r, P ^ r.2.length ∂μ) -
            ∫ r, {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)}.indicator
              (gwoDaughterExtinctionProd μ (t : ℝ)) r ∂μ := by rw [← hP_eq]
      _ = ∫ r, (g₁ r + g₂ r - g₃ r - g₄ r) ∂μ := by
          rw [← integral_sub hP_int (hD_int.indicator MeasurableSet.of_discrete)]
          exact integral_congr_ae (Eventually.of_forall hpt)
  have h12 := integral_add hg₁ hg₂
  have h123 := integral_sub (hg₁.add hg₂) hg₃
  have h1234 := integral_sub ((hg₁.add hg₂).sub hg₃) hg₄
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
  have hI₁ : (∫ r, g₁ r ∂μ) = gwoTruncExpect μ u
      (fun r ↦ P ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r) := by
    dsimp only [g₁]; rw [gwoTruncExpect_def, integral_indicator MeasurableSet.of_discrete]
  have hI₂ : (∫ r, g₂ r ∂μ) = μ.real {r : ℕ × List ℕ | u < (r.1 : ℝ)} := by
    dsimp only [g₂]
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have hI₃ : (∫ r, g₃ r ∂μ) =
      ∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)}, (1 - P ^ r.2.length) ∂μ := by
    dsimp only [g₃]; rw [integral_indicator MeasurableSet.of_discrete]
  have hI₄ : (∫ r, g₄ r ∂μ) =
      ∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
        gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ := by
    dsimp only [g₄]; rw [integral_indicator MeasurableSet.of_discrete]
  linarith

private lemma integrable_daughterSurvivalDiff (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (t : ℕ) :
    Integrable (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length,
        (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t)) μ := by
  refine (integrable_offspring μ).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ (norm_sum_le _ _).trans ?_)
  have hle : ∀ j ∈ Finset.range r.2.length,
      ‖gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t‖ ≤ 1 :=
    fun j _ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := gwoSurvivalProbReal_nonneg μ ((t : ℝ) - (r.2.getD j 0 : ℝ))
      have h2 := gwoSurvivalProbReal_le_one μ ((t : ℝ) - (r.2.getD j 0 : ℝ))
      have h3 := gwoSurvivalProb_nonneg μ t
      have h4 := gwoSurvivalProb_le_one μ t
      constructor <;> linarith
  simpa using Finset.sum_le_sum hle

/-- Upper bound (3.16) (`\label{13}`, line 546): for $u \le t$,
$\Phi(Q(t)) \le \mathrm{E}_u(\sum_{j=1}^N (Q(t - \tau_j) - Q(t))) + \mathrm{P}(L > u)$. -/
theorem gwoPhi_gwoSurvivalProb_le (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {u : ℝ} {t : ℕ} (hut : u ≤ (t : ℝ)) :
    gwoPhi μ (gwoSurvivalProb μ t) ≤
      gwoTruncExpect μ u
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t)) +
      μ.real {r : ℕ × List ℕ | u < (r.1 : ℝ)} := by
  rw [gwoPhi_gwoSurvivalProb_eq μ hut]
  have h1 : 0 ≤ ∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
      (1 - (gwoExtinctionProb μ t) ^ r.2.length) ∂μ :=
    setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ by
      linarith [(pow_gwoExtinctionProb_mem_Icc μ t r.2.length).2]
  have h2 : 0 ≤ ∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
      gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ :=
    setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦
      (gwoDaughterExtinctionProd_mem_Icc μ (t : ℝ) r).1
  have h3 : gwoTruncExpect μ u
      (fun r ↦ (gwoExtinctionProb μ t) ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r) ≤
      gwoTruncExpect μ u
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t)) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def]
    refine setIntegral_mono_ae_restrict
      ((integrable_pow_gwoExtinctionProb μ t).sub
        (integrable_gwoDaughterExtinctionProd μ (t : ℝ))).integrableOn
      (integrable_daughterSurvivalDiff μ t).integrableOn ?_
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    dsimp only
    rw [pow_gwoExtinctionProb_sub_gwoDaughterExtinctionProd]
    have hrt : r.1 ≤ t := Nat.cast_le.mp (hru.trans hut)
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hτt : r.2.getD j 0 ≤ t := hτ.2.trans hrt
    have hcast : (t : ℝ) - (r.2.getD j 0 : ℝ) = ((t - r.2.getD j 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hτt]
    have hdiff_nn : 0 ≤ gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) -
        gwoSurvivalProb μ t := by
      rw [hcast, gwoSurvivalProbReal_natCast, sub_nonneg]
      exact gwoSurvivalProb_anti μ (Nat.sub_le t _)
    exact mul_le_of_le_one_right hdiff_nn (gwoSurvivalProdCoeff_le_one μ t r hj)
  linarith

/-! ### 2. Proposition 1: Upper Bound on $t Q(t)$ -/

private lemma eventually_sq_mul_measureReal_half_le (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsProbabilityMeasure μ] (hd : HasLifespanTailIndex μ d) :
    ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)} ≤
        16 * (d + 1) := by
  have hev : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1} < d + 1 :=
    (((hasLifespanTailIndex_iff μ d).mp hd).2).eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hev ⊢; rcases hev with ⟨K₀, hK₀⟩
  refine ⟨2 * (K₀ + 2), fun t ht ↦ ?_⟩
  let k : ℕ := t / 2
  have hk_ge : K₀ + 2 ≤ k := by omega
  have ht_le : (t : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : t ≤ 4 * k)
  have htsq_le : (t : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hsub : {r : ℕ × List ℕ | (t : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)} ⊆
      {r : ℕ × List ℕ | k < r.1} := fun r hr ↦ by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    have hkt : (k : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) := by
      have hcast : (2 : ℝ) * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.mul_div_le t 2)
      linarith
    exact Nat.cast_lt.mp (lt_of_le_of_lt hkt hr)
  have hm_le : μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)} ≤
      μ.real {r : ℕ × List ℕ | k < r.1} := measureReal_mono hsub (measure_ne_top μ _)
  have hk_bound : (k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1} ≤ d + 1 :=
    (hK₀ k (by omega)).le
  calc (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)}
      ≤ (16 * (k : ℝ) ^ 2) * μ.real {r : ℕ × List ℕ | k < r.1} :=
        mul_le_mul htsq_le hm_le measureReal_nonneg (by positivity)
    _ = 16 * ((k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1}) := by ring
    _ ≤ 16 * (d + 1) := mul_le_mul_of_nonneg_left hk_bound (by positivity)

private lemma integrable_inv_sub (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    (ha : HasFiniteGenerationLength μ) (t : ℕ) :
    IntegrableOn
      (fun r : ℕ × List ℕ ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))))
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ)} μ := by
  rw [← integrable_indicator_iff MeasurableSet.of_discrete]
  refine (((hasFiniteGenerationLength_iff μ).mp ha).const_mul 2).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
  by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ)
  · rw [Set.indicator_of_mem hrt]
    have hL1 : (1 : ℝ) ≤ (r.1 : ℝ) := Nat.one_le_cast.mpr ((isOrderedBirthLife_iff r).mp hr).1
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range r.2.length,
        ‖(1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))‖ ≤ 2 := fun j hj ↦ by
      have hτ := orderedBirthLife_getD hr hj
      have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr hτ.2).trans hrt
      have hτ_nn : 0 ≤ (r.2.getD j 0 : ℝ) := Nat.cast_nonneg _
      have hsub_ge : (1 : ℝ) ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
      have h1 : 1 / (t : ℝ) ≤ 1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : 1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) ≤ 1 := div_le_self zero_le_one hsub_ge
      have h3 : 0 ≤ 1 / (t : ℝ) := by positivity
      rw [Real.norm_of_nonneg (sub_nonneg.mpr h1)]; linarith
    calc ∑ j ∈ Finset.range r.2.length,
          ‖(1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))‖
        ≤ ∑ _j ∈ Finset.range r.2.length, (2 : ℝ) := Finset.sum_le_sum hterm
      _ = 2 * (r.2.length : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (r.2.sum : ℝ) :=
        mul_le_mul_of_nonneg_left (cast_length_le_cast_sum_of_isOrderedBirthLife hr) zero_le_two
  · rw [Set.indicator_of_notMem hrt, norm_zero]
    exact mul_nonneg zero_le_two (Nat.cast_nonneg _)

/-- Proposition 1 (`\label{Lx}`, line 383, proof at lines 532–564): under (1.1), (1.3), and
$a < \infty$, there exists $q_2 > h$ such that $t Q(t) \le q_2$ for all $t \in \mathbb{N}$. -/
theorem exists_upper_bound_mul_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    ∃ q₂ : ℝ, asymptoticSurvivalConst μ d < q₂ ∧
      ∀ t : ℕ, (t : ℝ) * gwoSurvivalProb μ t ≤ q₂ := by
  obtain ⟨c₀, hc₀, hphi_ge⟩ := exists_pos_mul_sq_le_gwoPhi μ
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  have ha_pos : 0 < meanGenerationLength μ := meanGenerationLength_pos μ ha
  have hh_pos : 0 < asymptoticSurvivalConst μ d := asymptoticSurvivalConst_pos μ ha hd0
  have hev1 : ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * (1 / 2 : ℝ))
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) <
        meanGenerationLength μ + 1 :=
    (tendsto_sq_mul_gwoTruncExpect_inv_sub μ d hd ha
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually
      (Iio_mem_nhds (by linarith))
  have hev2 := eventually_sq_mul_measureReal_half_le μ d hd
  have hev := (eventually_ge_atTop 2).and (hev1.and hev2)
  rw [eventually_atTop] at hev; rcases hev with ⟨T₀, hT₀⟩
  let q₂ : ℝ := max ((T₀ : ℝ) + 1)
    (max (asymptoticSurvivalConst μ d + 1)
      ((meanGenerationLength μ + 1 + 16 * (d + 1) + 1) / c₀ + 1))
  have hq₂_gt_h : asymptoticSurvivalConst μ d < q₂ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq₂_ge_T : (T₀ : ℝ) < q₂ := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hq₂_gt_c : (meanGenerationLength μ + 1 + 16 * (d + 1) + 1) / c₀ < q₂ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hq₂_pos : 0 < q₂ := lt_trans hh_pos hq₂_gt_h
  refine ⟨q₂, hq₂_gt_h, fun t ↦ ?_⟩
  by_contra hnot
  have hex : ∃ s : ℕ, q₂ < (s : ℝ) * gwoSurvivalProb μ s := ⟨t, not_le.mp hnot⟩
  classical
  let t₀ : ℕ := Nat.find hex
  have ht₀_spec : q₂ < (t₀ : ℝ) * gwoSurvivalProb μ t₀ := Nat.find_spec hex
  have ht₀_min : ∀ s < t₀, (s : ℝ) * gwoSurvivalProb μ s ≤ q₂ :=
    fun s hs ↦ not_lt.mp (Nat.find_min hex hs)
  have ht₀_ge_q₂ : q₂ ≤ (t₀ : ℝ) := by
    have hQ1 : gwoSurvivalProb μ t₀ ≤ 1 := gwoSurvivalProb_le_one μ t₀
    have ht0_nn : 0 ≤ (t₀ : ℝ) := Nat.cast_nonneg t₀
    nlinarith
  have ht₀_pos : 0 < (t₀ : ℝ) := lt_of_lt_of_le hq₂_pos ht₀_ge_q₂
  have ht₀_ge_T₀ : T₀ ≤ t₀ := Nat.cast_le.mp (hq₂_ge_T.le.trans ht₀_ge_q₂)
  rcases hT₀ t₀ ht₀_ge_T₀ with ⟨_, hL2_bound, htail_bound⟩
  have hdiv_le_Q : q₂ / (t₀ : ℝ) ≤ gwoSurvivalProb μ t₀ :=
    (div_le_iff₀ ht₀_pos).mpr (by linarith [ht₀_spec.le])
  have hdiv_mem : q₂ / (t₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one ht₀_pos).mpr ht₀_ge_q₂⟩
  have hQ_mem : gwoSurvivalProb μ t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gwoSurvivalProb_nonneg μ t₀, gwoSurvivalProb_le_one μ t₀⟩
  have hphi_lower : c₀ * (q₂ / (t₀ : ℝ)) ^ 2 ≤ gwoPhi μ (gwoSurvivalProb μ t₀) :=
    (hphi_ge _ hdiv_mem).trans (monotoneOn_gwoPhi μ hdiv_mem hQ_mem hdiv_le_Q)
  have hut : (t₀ : ℝ) * (1 / 2 : ℝ) ≤ (t₀ : ℝ) := by linarith
  have hphi_upper := gwoPhi_gwoSurvivalProb_le μ hut
  have htrunc_le : gwoTruncExpect μ ((t₀ : ℝ) * (1 / 2 : ℝ))
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        (gwoSurvivalProbReal μ ((t₀ : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t₀)) ≤
      q₂ * gwoTruncExpect μ ((t₀ : ℝ) * (1 / 2 : ℝ))
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict (integrable_daughterSurvivalDiff μ t₀).integrableOn
      ((integrable_inv_sub μ ha t₀).const_mul q₂) ?_
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t₀ : ℝ) * (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr hτ.2).trans hru
    have hτ_lt : r.2.getD j 0 < t₀ := (Nat.cast_lt (α := ℝ)).mp (by linarith)
    have hsub_lt : t₀ - r.2.getD j 0 < t₀ := Nat.sub_lt (by omega) hτ.1
    have hsub_pos : 0 < ((t₀ - r.2.getD j 0 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hτ_lt)
    have hcast : (t₀ : ℝ) - (r.2.getD j 0 : ℝ) = ((t₀ - r.2.getD j 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hτ_lt.le]
    have hmin_s : gwoSurvivalProb μ (t₀ - r.2.getD j 0) ≤
        q₂ / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) :=
      (le_div_iff₀ hsub_pos).mpr (by
        rw [mul_comm]; exact ht₀_min (t₀ - r.2.getD j 0) hsub_lt)
    rw [hcast, gwoSurvivalProbReal_natCast]
    have halg : q₂ * (1 / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) - 1 / (t₀ : ℝ)) =
        q₂ / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) - q₂ / (t₀ : ℝ) := by ring
    rw [halg]; linarith
  have hcomb : c₀ * (q₂ / (t₀ : ℝ)) ^ 2 ≤
      q₂ * gwoTruncExpect μ ((t₀ : ℝ) * (1 / 2 : ℝ))
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) +
      μ.real {r : ℕ × List ℕ | (t₀ : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)} := by
    linarith [hphi_lower, hphi_upper, htrunc_le]
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (t₀ : ℝ))
  have hLHS : (t₀ : ℝ) ^ 2 * (c₀ * (q₂ / (t₀ : ℝ)) ^ 2) = c₀ * q₂ ^ 2 := by
    have : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'; field_simp
  have hRHS : (t₀ : ℝ) ^ 2 *
      (q₂ * gwoTruncExpect μ ((t₀ : ℝ) * (1 / 2 : ℝ))
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) +
      μ.real {r : ℕ × List ℕ | (t₀ : ℝ) * (1 / 2 : ℝ) < (r.1 : ℝ)}) ≤
      q₂ * (meanGenerationLength μ + 1) + 16 * (d + 1) := by
    nlinarith [hL2_bound.le, htail_bound]
  have hq₂_ge_one : 1 ≤ q₂ := by
    have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (hT₀ T₀ le_rfl).1
    linarith
  have hc_lt : meanGenerationLength μ + 1 + 16 * (d + 1) + 1 < q₂ * c₀ :=
    (div_lt_iff₀ hc₀).mp hq₂_gt_c
  nlinarith

/-- Proposition 1 (`\label{Lx}`, line 383): under (1.1), (1.3), and $a < \infty$,
$\limsup_{t \to \infty} t Q(t) < \infty$, stated in Mathlib filter form as `IsBoundedUnder`. -/
theorem isBoundedUnder_mul_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ ↦ (t : ℝ) * gwoSurvivalProb μ t) := by
  obtain ⟨q₂, _, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  exact ⟨q₂, eventually_map.mpr (Eventually.of_forall hq₂)⟩

/-! ### 3. Strict Positivity $Q(t) > 0$, Inequality (3.17), and Proposition 2 -/

private lemma measureReal_offspring_pos (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    0 < μ.real {r : ℕ × List ℕ | 1 ≤ r.2.length} := by
  by_contra hle
  have h0 : μ.real {r : ℕ × List ℕ | 1 ≤ r.2.length} = 0 :=
    le_antisymm (not_lt.mp hle) measureReal_nonneg
  have hm0 : μ {r : ℕ × List ℕ | 1 ≤ r.2.length} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
  have hae : ∀ᵐ r ∂μ, (r.2.length : ℝ) = (fun _ : ℕ × List ℕ ↦ (0 : ℝ)) r := by
    rw [ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) hm0
    simp only [Set.mem_ofPred_eq, Nat.cast_eq_zero] at hr ⊢
    omega
  have hmean : offspringMean μ = 0 := by
    rw [offspringMean_def, integral_congr_ae hae, integral_zero]
  linarith [IsCriticalGWOLaw.offspringMean_eq_one (μ := μ)]

/-- Under a critical GWO life law, the survival probability is strictly positive at every discrete
time $t \in \mathbb{N}$: $Q(t) > 0$. -/
theorem gwoSurvivalProb_pos (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] (t : ℕ) :
    0 < gwoSurvivalProb μ t := by
  induction t with
  | zero => rw [gwoSurvivalProb_zero]; exact zero_lt_one
  | succ t ih =>
    have hQ : gwoSurvivalProb μ (t + 1) =
        ∫ r, (1 - {r : ℕ × List ℕ | r.1 ≤ t + 1}.indicator
          (gwoDaughterExtinctionProd μ ((t + 1 : ℕ) : ℝ)) r) ∂μ := by
      have h1 := gwoExtinctionProb_add_gwoSurvivalProb μ (t + 1)
      have h2 := gwoExtinctionProb_eq_integral μ (t + 1)
      rw [← integral_indicator MeasurableSet.of_discrete] at h2
      rw [integral_sub (integrable_const 1)
          ((integrable_gwoDaughterExtinctionProd μ _).indicator MeasurableSet.of_discrete),
        integral_const, probReal_univ, one_smul]
      linarith
    have hstep : gwoSurvivalProb μ t * μ.real {r : ℕ × List ℕ | 1 ≤ r.2.length} ≤
        gwoSurvivalProb μ (t + 1) := by
      rw [hQ]
      have hLHS : gwoSurvivalProb μ t * μ.real {r : ℕ × List ℕ | 1 ≤ r.2.length} =
          ∫ r, {r : ℕ × List ℕ | 1 ≤ r.2.length}.indicator
            (fun _ ↦ gwoSurvivalProb μ t) r ∂μ := by
        rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
      rw [hLHS]
      refine integral_mono_ae
        ((integrable_const _).indicator MeasurableSet.of_discrete)
        ((integrable_const 1).sub
          ((integrable_gwoDaughterExtinctionProd μ _).indicator MeasurableSet.of_discrete)) ?_
      filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
      by_cases hN : 1 ≤ r.2.length
      · rw [Set.indicator_of_mem hN]
        by_cases hrt : r.1 ≤ t + 1
        · rw [Set.indicator_of_mem hrt]
          have hj0 : 0 ∈ Finset.range r.2.length := Finset.mem_range.mpr hN
          have hτ := orderedBirthLife_getD hr hj0
          have hτt : r.2.getD 0 0 ≤ t + 1 := hτ.2.trans hrt
          have hcast : ((t + 1 : ℕ) : ℝ) - (r.2.getD 0 0 : ℝ) =
              ((t + 1 - r.2.getD 0 0 : ℕ) : ℝ) := by rw [Nat.cast_sub hτt]
          have hprod_le : gwoDaughterExtinctionProd μ ((t + 1 : ℕ) : ℝ) r ≤
              gwoExtinctionProbReal μ (((t + 1 : ℕ) : ℝ) - (r.2.getD 0 0 : ℝ)) := by
            rw [gwoDaughterExtinctionProd_def, ← Finset.mul_prod_erase _ _ hj0]
            have ⟨_, hrest⟩ := prod_mem_Icc ((Finset.range r.2.length).erase 0)
              (fun j ↦ gwoExtinctionProbReal μ (((t + 1 : ℕ) : ℝ) - (r.2.getD j 0 : ℝ)))
              (fun _ _ ↦ gwoExtinctionProbReal_nonneg μ _)
              (fun _ _ ↦ gwoExtinctionProbReal_le_one μ _)
            exact mul_le_of_le_one_right (gwoExtinctionProbReal_nonneg μ _) hrest
          rw [hcast, gwoExtinctionProbReal_natCast] at hprod_le
          have hmono : gwoExtinctionProb μ (t + 1 - r.2.getD 0 0) ≤ gwoExtinctionProb μ t :=
            gwoExtinctionProb_mono μ (by omega)
          linarith [gwoExtinctionProb_add_gwoSurvivalProb μ t]
        · rw [Set.indicator_of_notMem hrt]; linarith [gwoSurvivalProb_le_one μ t]
      · rw [Set.indicator_of_notMem hN]
        by_cases hrt : r.1 ≤ t + 1
        · rw [Set.indicator_of_mem hrt]
          linarith [(gwoDaughterExtinctionProd_mem_Icc μ ((t + 1 : ℕ) : ℝ) r).2]
        · rw [Set.indicator_of_notMem hrt]; norm_num
    exact lt_of_lt_of_le (mul_pos ih (measureReal_offspring_pos μ)) hstep

/-- Bound $1 - r_j^*(t) \le (N - 1) Q(t - L)$ from the proof of Proposition 2 (line 578). -/
theorem one_sub_gwoSurvivalProdCoeff_le (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {t : ℕ} {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) (hrt : r.1 ≤ t)
    {j : ℕ} (hj : j ∈ Finset.range r.2.length) :
    1 - gwoSurvivalProdCoeff μ t r j ≤
      ((r.2.length - 1 : ℕ) : ℝ) * gwoSurvivalProb μ (t - r.1) := by
  rw [gwoSurvivalProdCoeff_def]
  have hj' : j + 1 ∈ Finset.Icc 1 r.2.length := by
    rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine one_sub_gwoProdCoeff_le r.2.length _ _ hj'
    (fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _)
    (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)
    (fun _ _ ↦ gwoSurvivalProb_nonneg μ t)
    (fun _ _ ↦ gwoSurvivalProb_le_one μ t)
    (fun i hi ↦ ?_)
    (fun _ _ ↦ gwoSurvivalProb_anti μ (Nat.sub_le t r.1))
  rw [Finset.mem_Icc] at hi
  have hi_mem : i - 1 ∈ Finset.range r.2.length := Finset.mem_range.mpr (by omega)
  have hτ := orderedBirthLife_getD hr hi_mem
  have hτt : r.2.getD (i - 1) 0 ≤ t := hτ.2.trans hrt
  have hcast : (t : ℝ) - (r.2.getD (i - 1) 0 : ℝ) = ((t - r.2.getD (i - 1) 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hτt]
  rw [hcast, gwoSurvivalProbReal_natCast]
  exact gwoSurvivalProb_anti μ (by omega)

/-- Lower bound (3.17) (`\label{cont}`, line 581): for $y \le 1$ and $t \in \mathbb{N}$,
$\Phi(Q(t)) \ge \mathrm{E}_{t y}(\sum_{j=1}^N (Q(t - \tau_j) - Q(t)) r_j^*(t)) -
\mathrm{E}(1 - P(t)^N; L > t y)$. -/
theorem gwoPhi_gwoSurvivalProb_ge (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {y : ℝ} (hy1 : y ≤ 1) (t : ℕ) :
    gwoTruncExpect μ ((t : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t) *
          gwoSurvivalProdCoeff μ t r j) -
    (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
      (1 - (gwoExtinctionProb μ t) ^ r.2.length) ∂μ) ≤
    gwoPhi μ (gwoSurvivalProb μ t) := by
  have hut : (t : ℝ) * y ≤ (t : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg t) hy1
  rw [gwoPhi_gwoSurvivalProb_eq μ hut]
  have htrunc_eq : gwoTruncExpect μ ((t : ℝ) * y)
      (fun r ↦ (gwoExtinctionProb μ t) ^ r.2.length - gwoDaughterExtinctionProd μ (t : ℝ) r) =
      gwoTruncExpect μ ((t : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t) *
            gwoSurvivalProdCoeff μ t r j) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def]
    exact setIntegral_congr_fun MeasurableSet.of_discrete fun r _ ↦
      pow_gwoExtinctionProb_sub_gwoDaughterExtinctionProd μ t r
  rw [htrunc_eq]
  have hrem_le : (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
      gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ) ≤
      μ.real {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} := by
    have h1 : (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
        gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ) ≤
        ∫ _r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}, (1 : ℝ) ∂μ :=
      setIntegral_mono (integrable_gwoDaughterExtinctionProd μ (t : ℝ)).integrableOn
        (integrable_const 1).integrableOn fun r ↦ (gwoDaughterExtinctionProd_mem_Icc μ (t : ℝ) r).2
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    exact h1.trans (measureReal_mono (fun _ hr ↦ hr.1) (measure_ne_top μ _))
  linarith

private lemma one_sub_one_sub_pow_le_mul (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - (1 - z) ^ k ≤ (k : ℝ) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - (1 - z) ^ (k + 1) = z + (1 - z) * (1 - (1 - z) ^ k) := by
      rw [pow_succ]; ring
    have h2 : (1 - z) * (1 - (1 - z) ^ k) ≤ 1 * ((k : ℝ) * z) :=
      mul_le_mul (by linarith) ih
        (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) zero_le_one
    rw [h1, Nat.cast_succ]; linarith

private lemma one_sub_pow_sub_one_add_mul_le (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - z) ^ n - 1 + (n : ℝ) * z ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * z ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 - z) ^ (n + 1) - 1 + ((n + 1 : ℕ) : ℝ) * z =
        ((1 - z) ^ n - 1 + (n : ℝ) * z) + z * (1 - (1 - z) ^ n) := by
      rw [pow_succ, Nat.cast_succ]; ring
    have h2 : z * (1 - (1 - z) ^ n) ≤ (n : ℝ) * z ^ 2 := by
      nlinarith [one_sub_one_sub_pow_le_mul n hz0 hz1]
    have h3 : (n : ℝ) * ((n : ℝ) - 1) / 2 * z ^ 2 + (n : ℝ) * z ^ 2 =
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * z ^ 2 := by
      rw [Nat.cast_succ]; ring
    linarith

/-- Quadratic upper bound $\Phi(z) \le b z^2$ for all $z \in [0, 1]$ (from (3.15/L1), used in the
proof of Proposition 2, line 598). -/
theorem gwoPhi_le_offspringHalfVar_mul_sq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    gwoPhi μ z ≤ offspringHalfVar μ * z ^ 2 := by
  rw [gwoPhi_def]
  have hP_int : Integrable (fun r : ℕ × List ℕ ↦ (1 - z) ^ r.2.length) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith))
  have hLHS_int : Integrable
      (fun r : ℕ × List ℕ ↦ (1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) μ :=
    (hP_int.sub (integrable_const 1)).add ((integrable_offspring μ).mul_const z)
  have hRHS_int : Integrable
      (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1) * (z ^ 2 / 2)) μ :=
    (integrable_offspringMulSubOne μ).mul_const (z ^ 2 / 2)
  calc (∫ r : ℕ × List ℕ, ((1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) ∂μ)
      ≤ ∫ r : ℕ × List ℕ, ((r.2.length : ℝ) * ((r.2.length : ℝ) - 1) * (z ^ 2 / 2)) ∂μ :=
        integral_mono hLHS_int hRHS_int fun r ↦ by
          linarith [one_sub_pow_sub_one_add_mul_le r.2.length hz0 hz1]
    _ = offspringHalfVar μ * z ^ 2 := by
        rw [integral_mul_const, integral_offspringMulSubOne_eq_two_mul_offspringHalfVar]
        ring

private lemma integrable_daughterSurvivalWeighted (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (t : ℕ) :
    Integrable (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length,
        (gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t) *
          gwoSurvivalProdCoeff μ t r j) μ := by
  refine (integrable_offspring μ).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ (norm_sum_le _ _).trans ?_)
  have hle : ∀ j ∈ Finset.range r.2.length,
      ‖(gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t) *
        gwoSurvivalProdCoeff μ t r j‖ ≤ 1 := fun j hj ↦ by
    rw [norm_mul]
    have h1 : ‖gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have ha1 := gwoSurvivalProbReal_nonneg μ ((t : ℝ) - (r.2.getD j 0 : ℝ))
      have ha2 := gwoSurvivalProbReal_le_one μ ((t : ℝ) - (r.2.getD j 0 : ℝ))
      have hb1 := gwoSurvivalProb_nonneg μ t
      have hb2 := gwoSurvivalProb_le_one μ t
      constructor <;> linarith
    have h2 : ‖gwoSurvivalProdCoeff μ t r j‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (gwoSurvivalProdCoeff_nonneg μ t r hj)]
      exact gwoSurvivalProdCoeff_le_one μ t r hj
    nlinarith [norm_nonneg (gwoSurvivalProdCoeff μ t r j)]
  simpa using Finset.sum_le_sum hle

private lemma integrableOn_inv_sub_all (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    (ha : HasFiniteGenerationLength μ) (t : ℕ) {y : ℝ} (hy1 : y ≤ 1 / 2) :
    IntegrableOn
      (fun r : ℕ × List ℕ ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))))
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y} μ :=
  (integrable_inv_sub μ ha t).mono_set fun _ hr ↦
    hr.trans (mul_le_mul_of_nonneg_left hy1 (Nat.cast_nonneg t))

private lemma integrableOn_inv_sub_weighted (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    (ha : HasFiniteGenerationLength μ) (t : ℕ) {y : ℝ} (hy1 : y ≤ 1 / 2) :
    IntegrableOn
      (fun r : ℕ × List ℕ ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
          gwoSurvivalProdCoeff μ t r j)
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y} μ := by
  rw [← integrable_indicator_iff MeasurableSet.of_discrete]
  refine ((integrable_indicator_iff MeasurableSet.of_discrete).mpr
    (integrableOn_inv_sub_all μ ha t hy1)).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
  by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ) * y
  · rw [Set.indicator_of_mem hrt, Set.indicator_of_mem hrt]
    have hL1 : (1 : ℝ) ≤ (r.1 : ℝ) := Nat.one_le_cast.mpr ((isOrderedBirthLife_iff r).mp hr).1
    have ht_pos : 0 < (t : ℝ) := by
      have : (r.1 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) :=
        hrt.trans (mul_le_mul_of_nonneg_left hy1 (Nat.cast_nonneg t))
      linarith
    have hterm : ∀ j ∈ Finset.range r.2.length,
        0 ≤ (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)) := fun j hj ↦ by
      have hτ := orderedBirthLife_getD hr hj
      have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) :=
        ((Nat.cast_le.mpr hτ.2).trans hrt).trans
          (mul_le_mul_of_nonneg_left hy1 (Nat.cast_nonneg t))
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hterm j hj) (gwoSurvivalProdCoeff_nonneg μ t r hj))]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_of_le_one_right (hterm j hj) (gwoSurvivalProdCoeff_le_one μ t r hj)
  · simp [hrt]

private lemma gwoTruncExpect_inv_sub_weighted_ge (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (ha : HasFiniteGenerationLength μ) {q₂ y : ℝ} (hq₂_pos : 0 < q₂)
    (hq₂ : ∀ s : ℕ, (s : ℝ) * gwoSurvivalProb μ s ≤ q₂)
    (hy0 : 0 < y) (hy_half : y ≤ 1 / 2) {t : ℕ} (ht_pos : 0 < (t : ℝ)) :
    gwoTruncExpect μ ((t : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) -
    (q₂ / ((t : ℝ) * (1 - y))) * (y / ((t : ℝ) * (1 - y))) *
      (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) ^ 2) ∂μ) ≤
    gwoTruncExpect μ ((t : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
          gwoSurvivalProdCoeff μ t r j) := by
  have h1y_pos : 0 < 1 - y := by linarith
  let c : ℝ := (q₂ / ((t : ℝ) * (1 - y))) * (y / ((t : ℝ) * (1 - y)))
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let f_all : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length, ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))
  let f_w : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) * gwoSurvivalProdCoeff μ t r j
  have hf_sub_int : IntegrableOn (fun r ↦ f_all r - f_w r)
      {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y} μ :=
    (integrableOn_inv_sub_all μ ha t hy_half).sub (integrableOn_inv_sub_weighted μ ha t hy_half)
  have hsub_int : (∫ r in {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y},
      (f_all r - f_w r) ∂μ) ≤
      ∫ r, c * (r.2.length : ℝ) ^ 2 ∂μ := by
    rw [← integral_indicator MeasurableSet.of_discrete]
    refine integral_mono_ae
      ((integrable_indicator_iff MeasurableSet.of_discrete).mpr hf_sub_int)
      ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).const_mul c) ?_
    filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
    by_cases hru : (r.1 : ℝ) ≤ (t : ℝ) * y
    · rw [Set.indicator_of_mem hru]
      dsimp only [f_all, f_w]
      rw [← Finset.sum_sub_distrib]
      have hrt : r.1 ≤ t := Nat.cast_le.mp (hru.trans (by nlinarith))
      have hL_ge : (t : ℝ) * (1 - y) ≤ ((t - r.1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hrt]; linarith
      have hL_pos : 0 < ((t - r.1 : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_pos ht_pos h1y_pos) hL_ge
      have hQL_le : gwoSurvivalProb μ (t - r.1) ≤ q₂ / ((t : ℝ) * (1 - y)) := by
        have h1 : gwoSurvivalProb μ (t - r.1) ≤ q₂ / ((t - r.1 : ℕ) : ℝ) :=
          (le_div_iff₀ hL_pos).mpr (by rw [mul_comm]; exact hq₂ (t - r.1))
        exact h1.trans (div_le_div_of_nonneg_left hq₂_pos.le (mul_pos ht_pos h1y_pos) hL_ge)
      have hterm : ∀ j ∈ Finset.range r.2.length,
          ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) -
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
              gwoSurvivalProdCoeff μ t r j ≤
            c * (r.2.length : ℝ) := fun j hj ↦ by
        have hτ := orderedBirthLife_getD hr hj
        have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
        have hsub_ge : (t : ℝ) * (1 - y) ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
        have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) :=
          lt_of_lt_of_le (mul_pos ht_pos h1y_pos) hsub_ge
        have hdiff_le : (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)) ≤
            y / ((t : ℝ) * (1 - y)) := by
          have halg : (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)) =
              (r.2.getD j 0 : ℝ) / (((t : ℝ) - (r.2.getD j 0 : ℝ)) * (t : ℝ)) := by
            have h1 : (t : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
            have h2 : (t : ℝ) ≠ 0 := ht_pos.ne'
            field_simp; ring
          rw [halg]
          calc (r.2.getD j 0 : ℝ) / (((t : ℝ) - (r.2.getD j 0 : ℝ)) * (t : ℝ))
              ≤ ((t : ℝ) * y) / (((t : ℝ) * (1 - y)) * (t : ℝ)) :=
                div_le_div₀ (by positivity) hτ_le
                  (mul_pos (mul_pos ht_pos h1y_pos) ht_pos)
                  (mul_le_mul_of_nonneg_right hsub_ge ht_pos.le)
            _ = y / ((t : ℝ) * (1 - y)) := by
                have h1 : (t : ℝ) ≠ 0 := ht_pos.ne'
                have h2 : 1 - y ≠ 0 := h1y_pos.ne'
                field_simp
        have h1r_le : 1 - gwoSurvivalProdCoeff μ t r j ≤
            (r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y))) := by
          have h1 := one_sub_gwoSurvivalProdCoeff_le μ hr hrt hj
          have h2 : ((r.2.length - 1 : ℕ) : ℝ) ≤ (r.2.length : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le _ 1)
          exact h1.trans (mul_le_mul h2 hQL_le
            (gwoSurvivalProb_nonneg μ _) (Nat.cast_nonneg _))
        have h1r_nn : 0 ≤ 1 - gwoSurvivalProdCoeff μ t r j :=
          sub_nonneg.mpr (gwoSurvivalProdCoeff_le_one μ t r hj)
        calc ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) -
              ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
                gwoSurvivalProdCoeff μ t r j
            = ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
                (1 - gwoSurvivalProdCoeff μ t r j) := by ring
          _ ≤ (y / ((t : ℝ) * (1 - y))) *
                ((r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y)))) :=
              mul_le_mul hdiff_le h1r_le h1r_nn (by positivity)
          _ = c * (r.2.length : ℝ) := by dsimp only [c]; ring
      calc ∑ j ∈ Finset.range r.2.length,
            (((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) -
              ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ))) *
                gwoSurvivalProdCoeff μ t r j)
          ≤ ∑ _j ∈ Finset.range r.2.length, c * (r.2.length : ℝ) :=
            Finset.sum_le_sum hterm
        _ = c * (r.2.length : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · rw [Set.indicator_of_notMem hru]
      exact mul_nonneg hc_nn (sq_nonneg _)
  rw [integral_sub (integrableOn_inv_sub_all μ ha t hy_half)
    (integrableOn_inv_sub_weighted μ ha t hy_half), integral_const_mul] at hsub_int
  dsimp only [f_all, f_w, c] at hsub_int
  rw [gwoTruncExpect_def, gwoTruncExpect_def]
  linarith

/-- Proposition 2 (`\label{Ly}`, line 387, proof at lines 568–605): under (1.1), (1.3), and
$a < \infty$, there exists $q_1 \in (0, h)$ such that $q_1 \le t Q(t)$ for all $t \ge 1$. -/
theorem exists_lower_bound_mul_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    ∃ q₁ : ℝ, 0 < q₁ ∧ q₁ < asymptoticSurvivalConst μ d ∧
      ∀ t : ℕ, 1 ≤ t → q₁ ≤ (t : ℝ) * gwoSurvivalProb μ t := by
  obtain ⟨q₂, hq₂_gt_h, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  have ha_pos : 0 < meanGenerationLength μ := meanGenerationLength_pos μ ha
  have hb_pos : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  have hh_pos : 0 < asymptoticSurvivalConst μ d := asymptoticSurvivalConst_pos μ ha hd0
  have hq₂_pos : 0 < q₂ := lt_trans hh_pos hq₂_gt_h
  let EN2 : ℝ := ∫ r : ℕ × List ℕ, ((r.2.length : ℝ) ^ 2) ∂μ
  have hEN2_pos : 0 < EN2 := by
    dsimp only [EN2]
    rw [integral_offspringSq_eq_two_mul_offspringHalfVar_add_one]; linarith
  let C₂ : ℝ := 4 * EN2 * q₂
  have hC₂_pos : 0 < C₂ := by positivity
  let y : ℝ := min (1 / 2) (meanGenerationLength μ / (4 * C₂))
  have hy0 : 0 < y := lt_min (by norm_num) (by positivity)
  have hy_half : y ≤ 1 / 2 := min_le_left _ _
  have hy1 : y < 1 := lt_of_le_of_lt hy_half (by norm_num)
  have h1y_pos : 0 < 1 - y := by linarith
  have hC₂y_le : EN2 * q₂ * y / (1 - y) ^ 2 ≤ meanGenerationLength μ / 4 := by
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 - y) ^ 2 := by nlinarith
    have hdiv : EN2 * q₂ * y / (1 - y) ^ 2 ≤ EN2 * q₂ * y / (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq_ge
    have hy_le : y ≤ meanGenerationLength μ / (4 * C₂) := min_le_right _ _
    have hEq : EN2 * q₂ * (meanGenerationLength μ / (4 * C₂)) / (1 / 4 : ℝ) =
        meanGenerationLength μ / 4 := by
      dsimp only [C₂]; have : EN2 * q₂ ≠ 0 := by positivity
      field_simp
    exact hdiv.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy_le (by positivity)) (by norm_num)).trans_eq hEq)
  have hev1 : ∀ᶠ t : ℕ in atTop,
      3 * meanGenerationLength μ / 4 <
        (t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y)
          (fun r ↦ ∑ j ∈ Finset.range r.2.length,
            ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) :=
    (tendsto_sq_mul_gwoTruncExpect_inv_sub μ d hd ha hy0 hy1).eventually
      (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t : ℕ in atTop,
      (t : ℝ) * (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) <
        meanGenerationLength μ / 8 :=
    (tendsto_mul_integral_offspring_gt μ d hd hy0).eventually (Iio_mem_nhds (by linarith))
  have hev := (eventually_ge_atTop 2).and (hev1.and hev2)
  rw [eventually_atTop] at hev; rcases hev with ⟨T, hT⟩
  have hT_ge2 : 2 ≤ T := (hT T le_rfl).1
  let S_fin : Finset ℝ := (Finset.Icc 1 T).image (fun s : ℕ ↦ (s : ℝ) * gwoSurvivalProb μ s)
  have hS_ne : S_fin.Nonempty :=
    Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ _
  let ε₀ : ℝ := S_fin.min' hS_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hs
    have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    exact mul_pos hs_pos (gwoSurvivalProb_pos μ s)
  let q₁ : ℝ := min (ε₀ / 2)
    (min (asymptoticSurvivalConst μ d / 2) (meanGenerationLength μ / (16 * offspringHalfVar μ)))
  have hq₁_pos : 0 < q₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hq₁_lt_ε₀ : q₁ < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hq₁_lt_h : q₁ < asymptoticSurvivalConst μ d :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hh_pos)
  have hbq₁_lt : offspringHalfVar μ * q₁ < meanGenerationLength μ / 8 := by
    have hle : q₁ ≤ meanGenerationLength μ / (16 * offspringHalfVar μ) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hb_pos.le
    have hEq : offspringHalfVar μ * (meanGenerationLength μ / (16 * offspringHalfVar μ)) =
        meanGenerationLength μ / 16 := by
      have : offspringHalfVar μ ≠ 0 := hb_pos.ne'; field_simp
    linarith
  refine ⟨q₁, hq₁_pos, hq₁_lt_h, fun t ht ↦ ?_⟩
  by_contra hnot
  have hex : ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) * gwoSurvivalProb μ s < q₁ := ⟨t, ht, not_le.mp hnot⟩
  classical
  let t₀ : ℕ := Nat.find hex
  have ht₀_spec : 1 ≤ t₀ ∧ (t₀ : ℝ) * gwoSurvivalProb μ t₀ < q₁ := Nat.find_spec hex
  have ht₀_min : ∀ s < t₀, 1 ≤ s → q₁ ≤ (s : ℝ) * gwoSurvivalProb μ s := fun s hs hs1 ↦
    not_lt.mp fun hlt ↦ Nat.find_min hex hs ⟨hs1, hlt⟩
  have ht₀_gt_T : T < t₀ := by
    by_contra hle
    have hmem : (t₀ : ℝ) * gwoSurvivalProb μ t₀ ∈ S_fin :=
      Finset.mem_image.mpr ⟨t₀, Finset.mem_Icc.mpr ⟨ht₀_spec.1, not_lt.mp hle⟩, rfl⟩
    have hge : ε₀ ≤ (t₀ : ℝ) * gwoSurvivalProb μ t₀ := Finset.min'_le S_fin _ hmem
    linarith
  rcases hT t₀ ht₀_gt_T.le with ⟨ht₀_ge2, hL2_gt, hL3_lt⟩
  have ht₀_pos : 0 < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < t₀)
  have hQ_le_div : gwoSurvivalProb μ t₀ ≤ q₁ / (t₀ : ℝ) :=
    (le_div_iff₀ ht₀_pos).mpr (by rw [mul_comm]; exact ht₀_spec.2.le)
  have hq₁_le_t₀ : q₁ ≤ (t₀ : ℝ) := by
    have hmem1 : ((1 : ℕ) : ℝ) * gwoSurvivalProb μ 1 ∈ S_fin :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hε₀_le1 : ε₀ ≤ 1 :=
      (Finset.min'_le S_fin _ hmem1).trans (by simpa using gwoSurvivalProb_le_one μ 1)
    have : (2 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀_ge2
    linarith
  have hdiv_mem : q₁ / (t₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one ht₀_pos).mpr hq₁_le_t₀⟩
  have hQ_mem : gwoSurvivalProb μ t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gwoSurvivalProb_nonneg μ t₀, gwoSurvivalProb_le_one μ t₀⟩
  have hphi_upper : gwoPhi μ (gwoSurvivalProb μ t₀) ≤
      offspringHalfVar μ * (q₁ / (t₀ : ℝ)) ^ 2 :=
    (monotoneOn_gwoPhi μ hQ_mem hdiv_mem hQ_le_div).trans
      (gwoPhi_le_offspringHalfVar_mul_sq μ hdiv_mem.1 hdiv_mem.2)
  have hphi_lower := gwoPhi_gwoSurvivalProb_ge μ hy1.le t₀
  have htail_le : (∫ r in {r : ℕ × List ℕ | (t₀ : ℝ) * y < (r.1 : ℝ)},
      (1 - (gwoExtinctionProb μ t₀) ^ r.2.length) ∂μ) ≤
      (q₁ / (t₀ : ℝ)) * ∫ r in {r : ℕ × List ℕ | (t₀ : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono
      (((integrable_const 1).sub (integrable_pow_gwoExtinctionProb μ t₀)).integrableOn)
      (((integrable_offspring μ).const_mul (q₁ / (t₀ : ℝ))).integrableOn) fun r ↦ ?_
    have hPQ : gwoExtinctionProb μ t₀ = 1 - gwoSurvivalProb μ t₀ := by
      linarith [gwoExtinctionProb_add_gwoSurvivalProb μ t₀]
    rw [hPQ]
    calc 1 - (1 - gwoSurvivalProb μ t₀) ^ r.2.length
        ≤ (r.2.length : ℝ) * gwoSurvivalProb μ t₀ :=
          one_sub_one_sub_pow_le_mul r.2.length hQ_mem.1 hQ_mem.2
      _ ≤ (q₁ / (t₀ : ℝ)) * (r.2.length : ℝ) := by
          rw [mul_comm (q₁ / (t₀ : ℝ))]
          exact mul_le_mul_of_nonneg_left hQ_le_div (Nat.cast_nonneg _)
  have htrunc_ge1 : q₁ * gwoTruncExpect μ ((t₀ : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ))) *
          gwoSurvivalProdCoeff μ t₀ r j) ≤
      gwoTruncExpect μ ((t₀ : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          (gwoSurvivalProbReal μ ((t₀ : ℝ) - (r.2.getD j 0 : ℝ)) - gwoSurvivalProb μ t₀) *
            gwoSurvivalProdCoeff μ t₀ r j) := by
    rw [gwoTruncExpect_def, gwoTruncExpect_def, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict
      ((integrableOn_inv_sub_weighted μ ha t₀ hy_half).const_mul q₁)
      (integrable_daughterSurvivalWeighted μ t₀).integrableOn ?_
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t₀ : ℝ) * (1 / 2 : ℝ) :=
      ((Nat.cast_le.mpr hτ.2).trans hru).trans
        (mul_le_mul_of_nonneg_left hy_half (Nat.cast_nonneg t₀))
    have hτ_lt : r.2.getD j 0 < t₀ := (Nat.cast_lt (α := ℝ)).mp (by linarith)
    have hsub_ge1 : 1 ≤ t₀ - r.2.getD j 0 := by omega
    have hsub_lt : t₀ - r.2.getD j 0 < t₀ := Nat.sub_lt (by omega) hτ.1
    have hsub_pos : 0 < ((t₀ - r.2.getD j 0 : ℕ) : ℝ) := by exact_mod_cast hsub_ge1
    have hcast : (t₀ : ℝ) - (r.2.getD j 0 : ℝ) = ((t₀ - r.2.getD j 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hτ_lt.le]
    have hmin_s : q₁ / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) ≤
        gwoSurvivalProb μ (t₀ - r.2.getD j 0) :=
      (div_le_iff₀ hsub_pos).mpr (by
        rw [mul_comm]; exact ht₀_min (t₀ - r.2.getD j 0) hsub_lt hsub_ge1)
    rw [hcast, gwoSurvivalProbReal_natCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (gwoSurvivalProdCoeff_nonneg μ t₀ r hj)
    have halg : q₁ * (1 / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) - 1 / (t₀ : ℝ)) =
        q₁ / ((t₀ - r.2.getD j 0 : ℕ) : ℝ) - q₁ / (t₀ : ℝ) := by ring
    rw [halg]; linarith
  have htrunc_ge2 : gwoTruncExpect μ ((t₀ : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) -
      (q₂ / ((t₀ : ℝ) * (1 - y))) * (y / ((t₀ : ℝ) * (1 - y))) * EN2 ≤
      gwoTruncExpect μ ((t₀ : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ))) *
            gwoSurvivalProdCoeff μ t₀ r j) :=
    gwoTruncExpect_inv_sub_weighted_ge μ ha hq₂_pos hq₂ hy0 hy_half ht₀_pos
  have hcomb : q₁ * (gwoTruncExpect μ ((t₀ : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length,
        ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) -
      (q₂ / ((t₀ : ℝ) * (1 - y))) * (y / ((t₀ : ℝ) * (1 - y))) * EN2) -
      (q₁ / (t₀ : ℝ)) * ∫ r in {r : ℕ × List ℕ | (t₀ : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ∂μ ≤
      offspringHalfVar μ * (q₁ / (t₀ : ℝ)) ^ 2 := by
    have hmul_q₁ := mul_le_mul_of_nonneg_left htrunc_ge2 hq₁_pos.le
    linarith [hphi_lower, hphi_upper, htail_le, htrunc_ge1]
  have hscale := mul_le_mul_of_nonneg_left hcomb (div_nonneg (sq_nonneg (t₀ : ℝ)) hq₁_pos.le)
  have hR_eq : ((t₀ : ℝ) ^ 2 / q₁) * (offspringHalfVar μ * (q₁ / (t₀ : ℝ)) ^ 2) =
      offspringHalfVar μ * q₁ := by
    have h1 : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'
    have h2 : q₁ ≠ 0 := hq₁_pos.ne'
    field_simp
  have hL_eq : ((t₀ : ℝ) ^ 2 / q₁) *
      (q₁ * (gwoTruncExpect μ ((t₀ : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) -
        (q₂ / ((t₀ : ℝ) * (1 - y))) * (y / ((t₀ : ℝ) * (1 - y))) * EN2) -
      (q₁ / (t₀ : ℝ)) * ∫ r in {r : ℕ × List ℕ | (t₀ : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ∂μ) =
      (t₀ : ℝ) ^ 2 * gwoTruncExpect μ ((t₀ : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t₀ : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t₀ : ℝ)))) -
      (EN2 * q₂ * y / (1 - y) ^ 2) -
      (t₀ : ℝ) * ∫ r in {r : ℕ × List ℕ | (t₀ : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ∂μ := by
    have h1 : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'
    have h2 : q₁ ≠ 0 := hq₁_pos.ne'
    have h3 : 1 - y ≠ 0 := h1y_pos.ne'
    field_simp
  rw [hL_eq, hR_eq] at hscale
  linarith

/-- Combined two-sided survival bound (3.7) (`\label{ca}`, line 394): under (1.1), (1.3), and
$a < \infty$, there exist $q_1, q_2 \in \mathbb{R}$ and $t_0 \in \mathbb{N}$ with $1 \le t_0$
and $0 < q_1 < h < q_2$ such that $q_1 \le t Q(t) \le q_2$ for all $t \ge t_0$. -/
theorem exists_bounds_mul_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    ∃ q₁ q₂ : ℝ, ∃ t₀ : ℕ,
      1 ≤ t₀ ∧ 0 < q₁ ∧ q₁ < asymptoticSurvivalConst μ d ∧
      asymptoticSurvivalConst μ d < q₂ ∧
      ∀ t ≥ t₀,
        q₁ ≤ (t : ℝ) * gwoSurvivalProb μ t ∧ (t : ℝ) * gwoSurvivalProb μ t ≤ q₂ := by
  obtain ⟨q₁, hq₁_pos, hq₁_lt, hq₁⟩ := exists_lower_bound_mul_gwoSurvivalProb μ d hd ha
  obtain ⟨q₂, hq₂_gt, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  exact ⟨q₁, q₂, 1, le_rfl, hq₁_pos, hq₁_lt, hq₂_gt, fun t ht ↦ ⟨hq₁ t ht, hq₂ t⟩⟩

end Papers.arxiv_2111_04274
