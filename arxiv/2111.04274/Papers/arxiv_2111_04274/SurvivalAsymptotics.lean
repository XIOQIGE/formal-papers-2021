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

public import Papers.arxiv_2111_04274.PerturbationLinearization
public import Papers.arxiv_2111_04274.SurvivalBounds
public import Papers.arxiv_2111_04274.SevastyanovAndExamples

/-!
# Section 3.3–3.4 Survival Asymptotics: Proof of $t Q(t) \to h$

Formalizes the Section 3.4 logarithmic-maximum bound $M(t) / \ln t \to 0$,
remainder decay $D(ty, t) = o(t^{-2})$, equations (3.8)–(3.10), $\phi(t) \to 0$, and the
discrete- and continuous-time survival
asymptotics $t Q(t) \to h$ (`\label{ad}`, Theorem 2) from Serik Sagitov, *Critical branching as
a pure death process coming down from infinity* (`arXiv:2111.04274`, lines 396–427 and 608–773).

## Main declarations

- `Papers.arxiv_2111_04274.tendsto_mul_of_gwoRys`:
  general Section 3.4 perturbation-to-zero theorem from `\eqref{rys}` to $t q(t) \to h_*$.
- `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoD`,
  `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoSurvivalProb_rys`,
  `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoPhiRem_luh`,
  `Papers.arxiv_2111_04274.tendsto_mul_gwoPhiRem_afo`:
  Section 3.3 asymptotics.
- `Papers.arxiv_2111_04274.tendsto_gwoMaxLogRem_div_log`,
  `Papers.arxiv_2111_04274.tendsto_gwoPhiRem`,
  `Papers.arxiv_2111_04274.tendsto_mul_gwoSurvivalProb`,
  `Papers.arxiv_2111_04274.tendsto_mul_gwoSurvivalProbReal`:
  Section 3.4 logarithmic-maximum bound, $\phi(t) \to 0$, and $t Q(t) \to h$.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

private lemma orderedBirthLife_getD {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) {j : ℕ}
    (hj : j ∈ Finset.range r.2.length) : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ r.1 := by
  have hlt : j < r.2.length := Finset.mem_range.mp hj
  have hmem : r.2.getD j 0 ∈ r.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact ((isOrderedBirthLife_iff r).mp hr).2.2 _ hmem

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


/-! ### 3. General Section 3.4 Engine: $M(t)/\ln t \to 0$ and $t q(t) \to h_*$ -/

private def gwoGenLogRem (q : ℝ → ℝ) (h : ℝ) (t : ℕ) : ℝ :=
  |(t : ℝ) * q (t : ℝ) - h| * Real.log (t : ℝ)

private def gwoGenMaxLogRem (q : ℝ → ℝ) (h : ℝ) (t : ℕ) : ℝ :=
  if ht : 1 ≤ t then
    ((Finset.Icc 1 t).image (gwoGenLogRem q h)).max'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ _)
  else 0

private lemma gwoGenMaxLogRem_le_of_mem {q : ℝ → ℝ} {h : ℝ} {j t : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    gwoGenLogRem q h j ≤ gwoGenMaxLogRem q h t := by
  have ht1 : 1 ≤ t := hj1.trans hjt
  simp only [gwoGenMaxLogRem, ht1, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjt⟩, rfl⟩)

private lemma gwoGenMaxLogRem_nonneg (q : ℝ → ℝ) (h : ℝ) (t : ℕ) :
    0 ≤ gwoGenMaxLogRem q h t := by
  by_cases ht : 1 ≤ t
  · have h1 := gwoGenMaxLogRem_le_of_mem (q := q) (h := h) le_rfl ht
    simpa [gwoGenLogRem] using h1
  · simp [gwoGenMaxLogRem, ht]

private lemma gwoGenMaxLogRem_mono (q : ℝ → ℝ) (h : ℝ) : Monotone (gwoGenMaxLogRem q h) :=
  fun s t hst ↦ by
    by_cases hs : 1 ≤ s
    · have ht : 1 ≤ t := hs.trans hst
      simp only [gwoGenMaxLogRem, hs, ht, ↓reduceDIte]
      refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hst⟩,
        rfl⟩)
    · have hs0 : gwoGenMaxLogRem q h s = 0 := by simp [gwoGenMaxLogRem, hs]
      rw [hs0]; exact gwoGenMaxLogRem_nonneg q h t

private lemma exists_record_attaining_gwoGenMaxLogRem (q : ℝ → ℝ) (h : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ s ∈ Finset.Icc 1 t,
      gwoGenLogRem q h s = gwoGenMaxLogRem q h t ∧
      gwoGenLogRem q h s = gwoGenMaxLogRem q h s := by
  have hmem := Finset.max'_mem ((Finset.Icc 1 t).image (gwoGenLogRem q h))
    (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨s, hs, hEq⟩
  have hMt : gwoGenLogRem q h s = gwoGenMaxLogRem q h t := by
    simpa [gwoGenMaxLogRem, ht] using hEq
  rw [Finset.mem_Icc] at hs
  refine ⟨s, Finset.mem_Icc.mpr hs, hMt, le_antisymm ?_ ?_⟩
  · exact gwoGenMaxLogRem_le_of_mem hs.1 le_rfl
  · exact (gwoGenMaxLogRem_mono q h hs.2).trans_eq hMt.symm

private lemma log_ratio_sub_one_bounds {t u : ℝ} (hu : 0 ≤ u) (htu : 1 < t - u) :
    0 ≤ (t * Real.log t) / ((t - u) * Real.log (t - u)) - 1 ∧
      (t * Real.log t) / ((t - u) * Real.log (t - u)) - 1 ≤
        u * (1 + Real.log t) / ((t - u) * Real.log (t - u)) := by
  have hsub_pos : 0 < t - u := by linarith
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog_sub_pos : 0 < Real.log (t - u) := Real.log_pos htu
  have hlog_t_pos : 0 < Real.log t := Real.log_pos ht1
  have hdenom_pos : 0 < (t - u) * Real.log (t - u) := mul_pos hsub_pos hlog_sub_pos
  have hlog_le : Real.log (t - u) ≤ Real.log t := Real.log_le_log hsub_pos (by linarith)
  have hprod_le : (t - u) * Real.log (t - u) ≤ t * Real.log t :=
    mul_le_mul (by linarith) hlog_le hlog_sub_pos.le ht_pos.le
  refine ⟨sub_nonneg.mpr ((one_le_div hdenom_pos).mpr hprod_le), ?_⟩
  have hlog_diff : Real.log t - Real.log (t - u) ≤ u / (t - u) := by
    rw [← Real.log_div ht_pos.ne' hsub_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht_pos hsub_pos)
    have h2 : t / (t - u) - 1 = u / (t - u) := by
      have hne : t - u ≠ 0 := hsub_pos.ne'; field_simp; ring
    linarith
  have hmul : (t - u) * (Real.log t - Real.log (t - u)) ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left hlog_diff hsub_pos.le
    have h2 : (t - u) * (u / (t - u)) = u := mul_div_cancel₀ u hsub_pos.ne'
    linarith
  have hnum : t * Real.log t - (t - u) * Real.log (t - u) ≤ u * (1 + Real.log t) := by linarith
  have hdiv : (t * Real.log t) / ((t - u) * Real.log (t - u)) - 1 =
      (t * Real.log t - (t - u) * Real.log (t - u)) / ((t - u) * Real.log (t - u)) := by
    have hne : (t - u) * Real.log (t - u) ≠ 0 := hdenom_pos.ne'; field_simp
  rw [hdiv]
  exact div_le_div_of_nonneg_right hnum hdenom_pos.le

private lemma tendsto_one_add_log_div_log_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ (1 + Real.log (t : ℝ)) / Real.log ((t : ℝ) * c)) atTop (𝓝 1) := by
  have hlog_inf : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ ↦ (Real.log (t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_inf
  have hlim : Tendsto (fun t : ℕ ↦
      ((Real.log (t : ℝ))⁻¹ + 1) / (1 + Real.log c * (Real.log (t : ℝ))⁻¹))
      atTop (𝓝 ((0 + 1) / (1 + Real.log c * 0))) :=
    (hinv.add tendsto_const_nhds).div
      (tendsto_const_nhds.add (hinv.const_mul (Real.log c))) (by simp)
  simp only [zero_add, mul_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (2 / c)))] with t ht
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have hlog_ne : Real.log (t : ℝ) ≠ 0 := (Real.log_pos ht_gt1).ne'
  rw [Real.log_mul ht_pos.ne' hc.ne']
  field_simp

private lemma sum_range_cast_eq (N : ℕ) :
    (∑ j ∈ Finset.range N, (j : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_sub_one_eq (N : ℕ) :
    (∑ _j ∈ Finset.range N, ((N - 1 : ℕ) : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  cases N with
  | zero => simp
  | succ N => simp [Nat.cast_succ]

private lemma tendsto_mul_gwoTruncExpect_prodRem (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {hS q₂ y : ℝ} {t₀ : ℕ} (hhS_pos : 0 < hS) (hq₂_gt : hS < q₂)
    (hq_upper : ∀ t : ℕ, t₀ ≤ t → (t : ℝ) * q (t : ℝ) ≤ q₂)
    (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
        ∑ j ∈ Finset.range r.2.length,
          gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)))
      atTop (𝓝 0) := by
  have hq₂_pos : 0 < q₂ := lt_trans hhS_pos hq₂_gt
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  rw [Metric.tendsto_atTop]; intro δ hδ
  let EN2 : ℝ := ∫ r : ℕ × List ℕ, (r.2.length : ℝ) ^ 2 ∂μ
  have hEN2_pos : 0 < EN2 := by
    dsimp only [EN2]; rw [integral_offspringSq_eq_two_mul_offspringHalfVar_add_one]
    linarith [IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)]
  let ε : ℝ := (δ / 2) / ((q₂ ^ 2 / (1 - y) ^ 2) * EN2)
  have hε_pos : 0 < ε := by positivity
  have hev_tail : ∀ᶠ t : ℕ in atTop,
      (q₂ / (1 - y)) * (∫ r in {r : ℕ × List ℕ | (t : ℝ) * ε < (r.2.length : ℝ)},
        (r.2.length : ℝ) ^ 2 ∂μ) < δ / 2 := by
    have ht := (tendsto_setIntegral_offspringSq_gt_offspring μ hε_pos).const_mul (q₂ / (1 - y))
    rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (by linarith))
  let T_min : ℕ := max 1 (max (Nat.ceil hS) (Nat.ceil ((t₀ : ℝ) / (1 - y))))
  have hev := (eventually_ge_atTop T_min).and hev_tail
  rw [eventually_atTop] at hev; rcases hev with ⟨T, hT⟩
  refine ⟨T, fun t ht ↦ ?_⟩; rcases hT t ht with ⟨ht_min, htail_lt⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht_min
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have hth : hS ≤ (t : ℝ) := (Nat.le_ceil hS).trans
    (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_min))
  have ht0_le : (t₀ : ℝ) ≤ (t : ℝ) * (1 - y) :=
    (div_le_iff₀ h1y_pos).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_min)))
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y}
  let A : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (t : ℝ) * ε < (r.2.length : ℝ)}
  let gR : ℕ × List ℕ → ℝ := S.indicator (fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
        (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))
  let gMaj : ℕ × List ℕ → ℝ := fun r ↦
    (q₂ / ((t : ℝ) * (1 - y))) * (A.indicator (fun r ↦ (r.2.length : ℝ) ^ 2) r) +
    (q₂ ^ 2 * ε / ((t : ℝ) * (1 - y) ^ 2)) * (r.2.length : ℝ) ^ 2
  have hgMaj_int : Integrable gMaj μ :=
    (((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).indicator
      MeasurableSet.of_discrete).const_mul _).add
    ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).const_mul _)
  have hpt : ∀ᵐ r ∂μ, 0 ≤ gR r ∧ gR r ≤ gMaj r := by
    filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
    by_cases hru : (r.1 : ℝ) ≤ (t : ℝ) * y
    · dsimp only [gR, gMaj]; rw [Set.indicator_of_mem hru]
      have hbd := fun (j : ℕ) (hj : j ∈ Finset.range r.2.length) ↦
        gwoProdCoeff_gen_bounds hq01 hhS_pos hq₂_gt hq_upper hy0 hy1 ht_pos hth ht0_le hr hru hj
      refine ⟨Finset.sum_nonneg fun j hj ↦ (hbd j hj).2.2.1, ?_⟩
      by_cases hN : (t : ℝ) * ε < (r.2.length : ℝ)
      · rw [Set.indicator_of_mem (show r ∈ A from hN)]
        have hsum_le : (∑ j ∈ Finset.range r.2.length,
            gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
              (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) ≤
            (q₂ / ((t : ℝ) * (1 - y))) * (r.2.length : ℝ) ^ 2 := by
          calc _ ≤ ∑ _j ∈ Finset.range r.2.length,
                  ((r.2.length : ℝ) * (q₂ / ((t : ℝ) * (1 - y)))) :=
                Finset.sum_le_sum fun j hj ↦ (hbd j hj).2.2.2.1
            _ = (q₂ / ((t : ℝ) * (1 - y))) * (r.2.length : ℝ) ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have : 0 ≤ (q₂ ^ 2 * ε / ((t : ℝ) * (1 - y) ^ 2)) * (r.2.length : ℝ) ^ 2 := by positivity
        linarith
      · have hN_le : (r.2.length : ℝ) ≤ (t : ℝ) * ε := not_lt.mp hN
        rw [Set.indicator_of_notMem hN, mul_zero, zero_add]
        calc _ ≤ ∑ _j ∈ Finset.range r.2.length,
                ((r.2.length : ℝ) ^ 2 * (q₂ / ((t : ℝ) * (1 - y))) ^ 2) :=
              Finset.sum_le_sum fun j hj ↦ (hbd j hj).2.2.2.2
          _ = (r.2.length : ℝ) * ((r.2.length : ℝ) ^ 2 * (q₂ / ((t : ℝ) * (1 - y))) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((t : ℝ) * ε) * ((r.2.length : ℝ) ^ 2 * (q₂ / ((t : ℝ) * (1 - y))) ^ 2) :=
              mul_le_mul_of_nonneg_right hN_le (by positivity)
          _ = (q₂ ^ 2 * ε / ((t : ℝ) * (1 - y) ^ 2)) * (r.2.length : ℝ) ^ 2 := by
              have h1 : (t : ℝ) ≠ 0 := ht_pos.ne'
              have h2 : 1 - y ≠ 0 := h1y_pos.ne'
              field_simp
    · dsimp only [gR, gMaj]; rw [Set.indicator_of_notMem hru]
      refine ⟨le_rfl, add_nonneg (mul_nonneg (by positivity) ?_) (by positivity)⟩
      by_cases hA : r ∈ A
      · rw [Set.indicator_of_mem hA]; exact sq_nonneg _
      · rw [Set.indicator_of_notMem hA]
  have hgR_int : Integrable gR μ :=
    hgMaj_int.mono' (measurable_of_countable _).aestronglyMeasurable
      (hpt.mono fun r ⟨h0, hle⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact hle)
  have hE_nn : 0 ≤ ∫ r, gR r ∂μ := integral_nonneg_of_ae (hpt.mono fun _ h ↦ h.1)
  have hE_le : (∫ r, gR r ∂μ) ≤ ∫ r, gMaj r ∂μ :=
    integral_mono_ae hgR_int hgMaj_int (hpt.mono fun _ h ↦ h.2)
  have hMaj_eq : (∫ r, gMaj r ∂μ) =
      (q₂ / ((t : ℝ) * (1 - y))) * (∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ) +
      (q₂ ^ 2 * ε / ((t : ℝ) * (1 - y) ^ 2)) * EN2 := by
    dsimp only [gMaj, EN2]
    rw [integral_add
        (((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).indicator
          MeasurableSet.of_discrete).const_mul _)
        ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator MeasurableSet.of_discrete]
  have hEqE : gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
      ∑ j ∈ Finset.range r.2.length,
        gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
          (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) = ∫ r, gR r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  rw [hEqE, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht_pos.le hE_nn)]
  have h1 := mul_le_mul_of_nonneg_left (hE_le.trans_eq hMaj_eq) ht_pos.le
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have h1y_ne : 1 - y ≠ 0 := h1y_pos.ne'
  have h2 : (t : ℝ) * ((q₂ / ((t : ℝ) * (1 - y))) * (∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ) +
      (q₂ ^ 2 * ε / ((t : ℝ) * (1 - y) ^ 2)) * EN2) =
      (q₂ / (1 - y)) * (∫ r in A, (r.2.length : ℝ) ^ 2 ∂μ) + δ / 2 := by
    dsimp only [ε]
    have h3 : q₂ ^ 2 ≠ 0 := by positivity
    have h4 : (1 - y) ^ 2 ≠ 0 := by positivity
    have h5 : EN2 ≠ 0 := hEN2_pos.ne'
    field_simp
  linarith

private lemma record_time_upper_ineq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (ha : HasFiniteGenerationLength μ) {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {hS y : ℝ} {s : ℕ} (hhS_pos : 0 < hS) (hy0 : 0 < y) (hy1 : y < 1)
    (hs2 : 2 ≤ s) (hsh : hS ≤ (s : ℝ)) (hs_ge2 : (2 : ℝ) ≤ (s : ℝ) * (1 - y))
    (hrec : gwoGenLogRem q hS s = gwoGenMaxLogRem q hS s) :
    let M := gwoGenMaxLogRem q hS s
    let rC := fun r j ↦ gwoProdCoeff r.2.length (fun _ ↦ hS * (s : ℝ)⁻¹)
      (fun i ↦ q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
    let o1 := |(s : ℝ) * (((s : ℝ) * q (s : ℝ) - hS) -
      gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦
        ∑ j ∈ Finset.range r.2.length,
          (((s - r.2.getD j 0 : ℕ) : ℝ) * q ((s - r.2.getD j 0 : ℕ) : ℝ) - hS) *
            rC r j * ((s : ℝ) / ((s : ℝ) - (r.2.getD j 0 : ℝ)))))|
    M * gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ ∑ j ∈ Finset.range r.2.length, (1 - rC r j)) ≤
      M * (meanGenerationLength μ * (1 + Real.log (s : ℝ)) /
        ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)))) +
      (o1 / (s : ℝ)) * Real.log (s : ℝ) := by
  intro M rC o1
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos hs_gt1
  have hlog_sy_pos : 0 < Real.log ((s : ℝ) * (1 - y)) := Real.log_pos (by linarith)
  have hM_nn : 0 ≤ M := gwoGenMaxLogRem_nonneg q hS s
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (s : ℝ) * y}
  have hr_bounds : ∀ r : ℕ × List ℕ, ∀ j ∈ Finset.range r.2.length,
      0 ≤ rC r j ∧ rC r j ≤ 1 := fun r j hj ↦ by
    have hj' : j + 1 ∈ Finset.Icc 1 r.2.length :=
      Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    have hf0 : ∀ i ∈ Finset.Icc 1 r.2.length, 0 ≤ hS * (s : ℝ)⁻¹ :=
      fun _ _ ↦ mul_nonneg hhS_pos.le (inv_nonneg.mpr hs_pos.le)
    have hf1 : ∀ i ∈ Finset.Icc 1 r.2.length, hS * (s : ℝ)⁻¹ ≤ 1 := fun _ _ ↦ by
      rw [← div_eq_mul_inv]; exact (div_le_one hs_pos).mpr hsh
    exact ⟨gwoProdCoeff_nonneg r.2.length _ _ hj' hf1 (fun _ _ ↦ (hq01 _).2),
      gwoProdCoeff_le_one r.2.length _ _ hj' hf0 hf1
        (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2)⟩
  have h1_int : Integrable (fun r : ℕ × List ℕ ↦ ∑ j ∈ Finset.range r.2.length, rC r j) μ :=
    (integrable_offspring μ).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ (hr_bounds r j hj).1)]
        calc _ ≤ ∑ _j ∈ Finset.range r.2.length, (1 : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ (hr_bounds r j hj).2
          _ = (r.2.length : ℝ) := by simp)
  let cLog : ℝ := (1 + Real.log (s : ℝ)) / ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)))
  have hcLog_nn : 0 ≤ cLog := by dsimp only [cLog]; positivity
  let fAfo : ℕ × List ℕ → ℝ := fun r ↦
    ∑ j ∈ Finset.range r.2.length,
      (((s - r.2.getD j 0 : ℕ) : ℝ) * q ((s - r.2.getD j 0 : ℕ) : ℝ) - hS) *
        rC r j * ((s : ℝ) / ((s : ℝ) - (r.2.getD j 0 : ℝ)))
  let fAbs : ℕ × List ℕ → ℝ := fun r ↦
    M * (∑ j ∈ Finset.range r.2.length, rC r j) + (M * cLog) * (r.2.sum : ℝ)
  have hfAbs_int : IntegrableOn fAbs S μ :=
    ((h1_int.const_mul M).add (((hasFiniteGenerationLength_iff μ).mp ha).const_mul _)).integrableOn
  have hfAfo_le : ∀ᵐ r ∂μ.restrict S, |fAfo r| * Real.log (s : ℝ) ≤ fAbs r := by
    refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
      (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
    have hfAbs_rw : fAbs r = ∑ j ∈ Finset.range r.2.length,
        (M * rC r j + M * ((r.2.getD j 0 : ℝ) * cLog)) := by
      dsimp only [fAbs]; rw [Finset.sum_add_distrib, Finset.mul_sum, ← sum_range_getD_eq_sum r.2,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfAbs_rw]
    calc |fAfo r| * Real.log (s : ℝ)
        ≤ (∑ j ∈ Finset.range r.2.length,
            |(((s - r.2.getD j 0 : ℕ) : ℝ) * q ((s - r.2.getD j 0 : ℕ) : ℝ) - hS) *
              rC r j * ((s : ℝ) / ((s : ℝ) - (r.2.getD j 0 : ℝ)))|) * Real.log (s : ℝ) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hlogs_pos.le
      _ = ∑ j ∈ Finset.range r.2.length,
            |(((s - r.2.getD j 0 : ℕ) : ℝ) * q ((s - r.2.getD j 0 : ℕ) : ℝ) - hS) *
              rC r j * ((s : ℝ) / ((s : ℝ) - (r.2.getD j 0 : ℝ)))| * Real.log (s : ℝ) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range r.2.length, (M * rC r j + M * ((r.2.getD j 0 : ℝ) * cLog)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hτ := orderedBirthLife_getD hr hj
          have hτ_le : (r.2.getD j 0 : ℝ) ≤ (s : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
          have hsub_ge : (s : ℝ) * (1 - y) ≤ (s : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
          have hsub_gt1 : 1 < (s : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
          have hsub_pos : 0 < (s : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
          have hτs : r.2.getD j 0 ≤ s := Nat.cast_le (α := ℝ).mp (by linarith)
          have hcast : ((s - r.2.getD j 0 : ℕ) : ℝ) = (s : ℝ) - (r.2.getD j 0 : ℝ) :=
            Nat.cast_sub hτs
          have hsub_ge1 : 1 ≤ s - r.2.getD j 0 :=
            Nat.cast_le (α := ℝ).mp (by rw [hcast, Nat.cast_one]; linarith)
          have hmj_le : gwoGenLogRem q hS (s - r.2.getD j 0) ≤ M :=
            gwoGenMaxLogRem_le_of_mem hsub_ge1 (Nat.sub_le s _)
          have hlog_sub_pos : 0 < Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ)) :=
            Real.log_pos hsub_gt1
          have hratio := (log_ratio_sub_one_bounds (Nat.cast_nonneg (r.2.getD j 0)) hsub_gt1).2
          have hdenom_le : (s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)) ≤
              ((s : ℝ) - (r.2.getD j 0 : ℝ)) * Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ)) :=
            mul_le_mul hsub_ge (Real.log_le_log (by linarith) hsub_ge) hlog_sy_pos.le hsub_pos.le
          have hratio_ub : ((s : ℝ) * Real.log (s : ℝ)) /
                (((s : ℝ) - (r.2.getD j 0 : ℝ)) * Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ))) ≤
              1 + (r.2.getD j 0 : ℝ) * cLog := by
            have h1 : (r.2.getD j 0 : ℝ) * (1 + Real.log (s : ℝ)) /
                  (((s : ℝ) - (r.2.getD j 0 : ℝ)) * Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ))) ≤
                (r.2.getD j 0 : ℝ) * cLog := by
              rw [show (r.2.getD j 0 : ℝ) * cLog = (r.2.getD j 0 : ℝ) * (1 + Real.log (s : ℝ)) /
                ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y))) by dsimp only [cLog]; ring]
              exact div_le_div_of_nonneg_left (by positivity)
                (mul_pos (mul_pos hs_pos h1y_pos) hlog_sy_pos) hdenom_le
            linarith
          have hrc := hr_bounds r j hj
          rw [abs_mul, abs_mul, abs_of_nonneg hrc.1,
            abs_of_nonneg (div_nonneg hs_pos.le hsub_pos.le)]
          have hrew : |((s - r.2.getD j 0 : ℕ) : ℝ) * q ((s - r.2.getD j 0 : ℕ) : ℝ) - hS| *
              rC r j * ((s : ℝ) / ((s : ℝ) - (r.2.getD j 0 : ℝ))) * Real.log (s : ℝ) =
              gwoGenLogRem q hS (s - r.2.getD j 0) * rC r j *
                (((s : ℝ) * Real.log (s : ℝ)) /
                  (((s : ℝ) - (r.2.getD j 0 : ℝ)) * Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ)))) := by
            dsimp only [gwoGenLogRem]; rw [hcast]
            have h1 : (s : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
            have h2 : Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ)) ≠ 0 := hlog_sub_pos.ne'
            field_simp
          rw [hrew]
          have hstep1 : gwoGenLogRem q hS (s - r.2.getD j 0) * rC r j *
                (((s : ℝ) * Real.log (s : ℝ)) /
                  (((s : ℝ) - (r.2.getD j 0 : ℝ)) * Real.log ((s : ℝ) - (r.2.getD j 0 : ℝ)))) ≤
              M * rC r j * (1 + (r.2.getD j 0 : ℝ) * cLog) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmj_le hrc.1) hratio_ub
              (by positivity) (mul_nonneg hM_nn hrc.1)
          have hstep2 : M * rC r j * ((r.2.getD j 0 : ℝ) * cLog) ≤
              M * ((r.2.getD j 0 : ℝ) * cLog) :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM_nn hrc.2) (by positivity)
          linarith
  have hfAfo_int : IntegrableOn fAfo S μ :=
    (hfAbs_int.div_const (Real.log (s : ℝ))).mono' (measurable_of_countable _).aestronglyMeasurable
      (hfAfo_le.mono fun r hr ↦ by rw [Real.norm_eq_abs, le_div_iff₀ hlogs_pos]; exact hr)
  have htri : M ≤ (∫ r in S, fAbs r ∂μ) + (o1 / (s : ℝ)) * Real.log (s : ℝ) := by
    have herr : |(s : ℝ) * q (s : ℝ) - hS| ≤
        |gwoTruncExpect μ ((s : ℝ) * y) fAfo| + o1 / (s : ℝ) := by
      have h1 : o1 / (s : ℝ) =
          |((s : ℝ) * q (s : ℝ) - hS) - gwoTruncExpect μ ((s : ℝ) * y) fAfo| := by
        dsimp only [o1, fAfo]
        rw [abs_mul, abs_of_nonneg hs_pos.le, mul_div_cancel_left₀ _ hs_pos.ne']
      rw [h1]; linarith [abs_sub_abs_le_abs_sub ((s : ℝ) * q (s : ℝ) - hS)
        (gwoTruncExpect μ ((s : ℝ) * y) fAfo)]
    have hint_abs : |gwoTruncExpect μ ((s : ℝ) * y) fAfo| * Real.log (s : ℝ) ≤
        ∫ r in S, fAbs r ∂μ := by
      rw [gwoTruncExpect_def]
      calc |∫ r in S, fAfo r ∂μ| * Real.log (s : ℝ)
          ≤ (∫ r in S, |fAfo r| ∂μ) * Real.log (s : ℝ) :=
            mul_le_mul_of_nonneg_right abs_integral_le_integral_abs hlogs_pos.le
        _ = ∫ r in S, (|fAfo r| * Real.log (s : ℝ)) ∂μ := (integral_mul_const _ _).symm
        _ ≤ ∫ r in S, fAbs r ∂μ := integral_mono_ae (hfAfo_int.abs.mul_const _) hfAbs_int hfAfo_le
    have hm_eq : M = |(s : ℝ) * q (s : ℝ) - hS| * Real.log (s : ℝ) := hrec.symm
    have hmul := mul_le_mul_of_nonneg_right herr hlogs_pos.le
    linarith
  have hfAbs_le : (∫ r in S, fAbs r ∂μ) ≤
      M * gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ ∑ j ∈ Finset.range r.2.length, rC r j) +
      M * (meanGenerationLength μ * cLog) := by
    dsimp only [fAbs]
    rw [integral_add (h1_int.const_mul M).integrableOn
        (((hasFiniteGenerationLength_iff μ).mp ha).const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, ← gwoTruncExpect_def]
    have hsum_le : (∫ r in S, (r.2.sum : ℝ) ∂μ) ≤ meanGenerationLength μ := by
      rw [meanGenerationLength_def]
      exact setIntegral_le_integral ((hasFiniteGenerationLength_iff μ).mp ha)
        (Eventually.of_forall fun r ↦ Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hM_nn hcLog_nn)
    linarith
  have hone_sub : gwoTruncExpect μ ((s : ℝ) * y)
      (fun r ↦ ∑ j ∈ Finset.range r.2.length, (1 - rC r j)) ≤
      1 - gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ ∑ j ∈ Finset.range r.2.length, rC r j) := by
    have hN_le1 : (∫ r in S, (r.2.length : ℝ) ∂μ) ≤ 1 :=
      (setIntegral_le_integral (integrable_offspring μ)
        (Eventually.of_forall fun r ↦ Nat.cast_nonneg _)).trans_eq
        (by rw [← offspringMean_def, IsCriticalGWOLaw.offspringMean_eq_one (μ := μ)])
    have hEq : (fun r : ℕ × List ℕ ↦ ∑ j ∈ Finset.range r.2.length, (1 - rC r j)) =
        fun r ↦ (r.2.length : ℝ) - ∑ j ∈ Finset.range r.2.length, rC r j := by
      ext r; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [gwoTruncExpect_def, gwoTruncExpect_def, hEq,
      integral_sub (integrable_offspring μ).integrableOn h1_int.integrableOn]
    linarith
  have hM1 := mul_le_mul_of_nonneg_left hone_sub hM_nn
  have hEqc : M * (meanGenerationLength μ * cLog) =
      M * (meanGenerationLength μ * (1 + Real.log (s : ℝ)) /
        ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)))) := by dsimp only [cLog]; ring
  linarith

private lemma record_time_lower_ineq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    {hS q₁ y : ℝ} {t₀ s : ℕ} (hhS_pos : 0 < hS) (hq₁_lt : q₁ < hS)
    (hq_lower : ∀ t : ℕ, t₀ ≤ t → q₁ ≤ (t : ℝ) * q (t : ℝ))
    (_hy0 : 0 < y) (hy1 : y < 1) (hs_pos : 0 < (s : ℝ)) (hsh : hS ≤ (s : ℝ))
    (hs_t0 : (t₀ : ℝ) ≤ (s : ℝ) * (1 - y)) :
    let rC := fun r j ↦ gwoProdCoeff r.2.length (fun _ ↦ hS * (s : ℝ)⁻¹)
      (fun i ↦ q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
    let rR := fun r j ↦ gwoProdRem r.2.length (fun _ ↦ hS * (s : ℝ)⁻¹)
      (fun i ↦ q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)
    (hS + (q₁ - hS) / (2 * (1 - y))) * (s : ℝ)⁻¹ *
        gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) ≤
      gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ ∑ j ∈ Finset.range r.2.length, (1 - rC r j)) +
      gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦ ∑ j ∈ Finset.range r.2.length, rR r j) := by
  intro rC rR
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (s : ℝ) * y}
  have hf0 : ∀ n, ∀ i ∈ Finset.Icc 1 n, 0 ≤ hS * (s : ℝ)⁻¹ :=
    fun _ _ _ ↦ mul_nonneg hhS_pos.le (inv_nonneg.mpr hs_pos.le)
  have hf1 : ∀ n, ∀ i ∈ Finset.Icc 1 n, hS * (s : ℝ)⁻¹ ≤ 1 := fun _ _ _ ↦ by
    rw [← div_eq_mul_inv]; exact (div_le_one hs_pos).mpr hsh
  have h1r_int : IntegrableOn (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length, (1 - rC r j)) S μ := by
    refine (integrable_offspring μ).integrableOn.mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    have h01 : ∀ j ∈ Finset.range r.2.length, 0 ≤ rC r j ∧ rC r j ≤ 1 := fun j hj ↦ by
      have hj' : j + 1 ∈ Finset.Icc 1 r.2.length :=
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
      exact ⟨gwoProdCoeff_nonneg r.2.length _ _ hj' (hf1 _) (fun _ _ ↦ (hq01 _).2),
        gwoProdCoeff_le_one r.2.length _ _ hj' (hf0 _) (hf1 _)
          (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2)⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr (h01 j hj).2)]
    calc _ ≤ ∑ _j ∈ Finset.range r.2.length, (1 : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by linarith [(h01 j hj).1]
      _ = (r.2.length : ℝ) := by simp
  have hRem_int : IntegrableOn (fun r : ℕ × List ℕ ↦
      ∑ j ∈ Finset.range r.2.length, rR r j) S μ := by
    refine (IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).integrableOn.mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ gwoProdRem_nonneg r.2.length _ _
      (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (hf0 _) (hf1 _) (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2))]
    calc _ ≤ ∑ _j ∈ Finset.range r.2.length, ((r.2.length : ℝ) * 1) :=
          Finset.sum_le_sum fun j hj ↦ gwoProdRem_le_mul r.2.length _ _
            (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
            zero_le_one (hf0 _) (hf1 _) (fun _ _ ↦ (hq01 _).1) (fun _ _ ↦ (hq01 _).2) (hf1 _)
            (fun _ _ ↦ (hq01 _).2)
      _ = (r.2.length : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [gwoTruncExpect_def, gwoTruncExpect_def, gwoTruncExpect_def, ← integral_const_mul,
    ← integral_add h1r_int hRem_int]
  refine setIntegral_mono_ae_restrict
    ((integrable_offspringMulSubOne μ).const_mul _).integrableOn (h1r_int.add hRem_int) ?_
  refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
    (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hru ↦ ?_)
  dsimp only; rw [← Finset.sum_add_distrib]
  have hstep_j : ∀ j ∈ Finset.range r.2.length,
      ((r.2.length - 1 : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹) +
        (j : ℝ) * ((q₁ - hS) / ((s : ℝ) * (1 - y))) ≤
      (1 - rC r j) + rR r j := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj
    have hj' : j + 1 ∈ Finset.Icc 1 r.2.length := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq4 := one_sub_gwoProdCoeff_eq r.2.length (fun _ ↦ hS * (s : ℝ)⁻¹)
      (fun i ↦ q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) hj'
    have h1 : (1 - rC r j) + rR r j =
        (∑ i ∈ Finset.Ico 1 (j + 1), q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) +
        (∑ _i ∈ Finset.Icc (j + 2) r.2.length, hS * (s : ℝ)⁻¹) := by dsimp only [rC, rR]; linarith
    rw [h1]
    have hIco_lb : (j : ℝ) * (hS * (s : ℝ)⁻¹ + (q₁ - hS) / ((s : ℝ) * (1 - y))) ≤
        ∑ i ∈ Finset.Ico 1 (j + 1), q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by
      calc (j : ℝ) * (hS * (s : ℝ)⁻¹ + (q₁ - hS) / ((s : ℝ) * (1 - y)))
          = ∑ _i ∈ Finset.Ico 1 (j + 1), (hS * (s : ℝ)⁻¹ + (q₁ - hS) / ((s : ℝ) * (1 - y))) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico 1 (j + 1), q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            have hτ := orderedBirthLife_getD hr
              (Finset.mem_range.mpr (by omega : i - 1 < r.2.length))
            have hτ_le : (r.2.getD (i - 1) 0 : ℝ) ≤ (s : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hru
            have hτs : r.2.getD (i - 1) 0 ≤ s := Nat.cast_le (α := ℝ).mp (by nlinarith)
            have hcast : (s : ℝ) - (r.2.getD (i - 1) 0 : ℝ) =
                ((s - r.2.getD (i - 1) 0 : ℕ) : ℝ) := (Nat.cast_sub hτs).symm
            have hsub_ge : (s : ℝ) * (1 - y) ≤ (s : ℝ) - (r.2.getD (i - 1) 0 : ℝ) := by linarith
            have hsub_pos : 0 < (s : ℝ) - (r.2.getD (i - 1) 0 : ℝ) := by nlinarith
            have hq1_le : q₁ / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) ≤
                q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by
              rw [hcast, div_le_iff₀ (by rw [← hcast]; exact hsub_pos), mul_comm]
              exact hq_lower _ (Nat.cast_le (α := ℝ).mp (by rw [← hcast]; linarith))
            have hhS_le : hS * (s : ℝ)⁻¹ ≤ hS / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by
              rw [← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left hhS_pos.le hsub_pos (by linarith)
            have hneg_le : (q₁ - hS) / ((s : ℝ) * (1 - y)) ≤
                (q₁ - hS) / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by
              have hinv := one_div_le_one_div_of_le (mul_pos hs_pos h1y_pos) hsub_ge
              simpa [div_eq_mul_inv] using
                mul_le_mul_of_nonpos_left hinv (by linarith : q₁ - hS ≤ 0)
            have hsplit : q₁ / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) =
                hS / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) +
                (q₁ - hS) / ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ)) := by ring
            linarith
    have hIcc_eq : (∑ _i ∈ Finset.Icc (j + 2) r.2.length, hS * (s : ℝ)⁻¹) =
        ((r.2.length - (j + 1) : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      congr 1; exact_mod_cast (by omega : r.2.length + 1 - (j + 2) = r.2.length - (j + 1))
    rw [hIcc_eq]
    have hnat_sum : (j : ℝ) + ((r.2.length - (j + 1) : ℕ) : ℝ) = ((r.2.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + (r.2.length - (j + 1)) = r.2.length - 1)
    have halg : ((r.2.length - 1 : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹) =
        (j : ℝ) * (hS * (s : ℝ)⁻¹) + ((r.2.length - (j + 1) : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹) := by
      rw [← add_mul, hnat_sum]
    linarith
  calc (hS + (q₁ - hS) / (2 * (1 - y))) * (s : ℝ)⁻¹ *
        ((r.2.length : ℝ) * ((r.2.length : ℝ) - 1))
      = (∑ _j ∈ Finset.range r.2.length, ((r.2.length - 1 : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹)) +
        (∑ j ∈ Finset.range r.2.length, (j : ℝ) * ((q₁ - hS) / ((s : ℝ) * (1 - y)))) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, sum_range_sub_one_eq, sum_range_cast_eq]
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have h1y_ne : 1 - y ≠ 0 := h1y_pos.ne'
        field_simp
    _ = ∑ j ∈ Finset.range r.2.length,
          (((r.2.length - 1 : ℕ) : ℝ) * (hS * (s : ℝ)⁻¹) +
            (j : ℝ) * ((q₁ - hS) / ((s : ℝ) * (1 - y)))) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ j ∈ Finset.range r.2.length, ((1 - rC r j) + rR r j) := Finset.sum_le_sum hstep_j

private lemma tendsto_gwoGenMaxLogRem_div_log_of_gwoRys (μ : Measure (ℕ × List ℕ))
    (d dStar : ℝ) [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d)
    (ha : HasFiniteGenerationLength μ) (hdStar : 0 ≤ dStar)
    {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hbounds : ∃ q₁ q₂ : ℝ, ∃ t₀ : ℕ, 1 ≤ t₀ ∧ 0 < q₁ ∧
      q₁ < asymptoticSurvivalConst μ dStar ∧ asymptoticSurvivalConst μ dStar < q₂ ∧
      ∀ t : ℕ, t₀ ≤ t → q₁ ≤ (t : ℝ) * q (t : ℝ) ∧ (t : ℝ) * q (t : ℝ) ≤ q₂)
    (hrys : ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * (q (t : ℝ) -
          gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
          gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q (asymptoticSurvivalConst μ dStar) (t : ℝ)) +
          meanGenerationLength μ * asymptoticSurvivalConst μ dStar * ((t : ℝ) ^ 2)⁻¹))
        atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ gwoGenMaxLogRem q (asymptoticSurvivalConst μ dStar) t / Real.log (t : ℝ))
      atTop (𝓝 0) := by
  let hS : ℝ := asymptoticSurvivalConst μ dStar
  let b : ℝ := offspringHalfVar μ
  let a : ℝ := meanGenerationLength μ
  have hb_pos : 0 < b := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  have hhS_pos : 0 < hS := asymptoticSurvivalConst_pos μ ha hdStar
  have hbh_ge_a : a ≤ b * hS :=
    ((div_le_iff₀ hb_pos).mp (div_offspringHalfVar_le_asymptoticSurvivalConst μ ha hdStar)).trans_eq
      (mul_comm hS b)
  rcases hbounds with ⟨q₁, q₂, t₀, _ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, hq_b⟩
  let M : ℕ → ℝ := gwoGenMaxLogRem q hS
  let m : ℕ → ℝ := gwoGenLogRem q hS
  by_cases hbdd : ∃ C : ℝ, ∀ t : ℕ, M t ≤ C
  · rcases hbdd with ⟨C, hC⟩
    have hC_div : Tendsto (fun t : ℕ ↦ C / Real.log (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with t ht
      exact div_nonneg (gwoGenMaxLogRem_nonneg q hS t)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).le
    · filter_upwards [eventually_ge_atTop 2] with t ht
      exact div_le_div_of_nonneg_right (hC t)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).le
  · push Not at hbdd
    let y : ℝ := q₁ / (4 * hS)
    have hy0 : 0 < y := by dsimp only [y]; positivity
    have hy1 : y < 1 := by dsimp only [y]; rw [div_lt_one (by positivity)]; linarith
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
    have hafo := tendsto_mul_gwoGen_afo μ d dStar hd ha hdStar hq01 hq₂_gt
      (fun t ht ↦ (hq_b t ht).2) hy0 hy1 (hrys y hy0 hy1)
    let o₁ : ℕ → ℝ := fun t ↦
      |(t : ℝ) * (((t : ℝ) * q (t : ℝ) - hS) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            (((t - r.2.getD j 0 : ℕ) : ℝ) * q ((t - r.2.getD j 0 : ℕ) : ℝ) - hS) *
              gwoProdCoeff r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
                (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) *
              ((t : ℝ) / ((t : ℝ) - (r.2.getD j 0 : ℝ)))))|
    have ho₁_zero : Tendsto o₁ atTop (𝓝 0) := by simpa [o₁] using hafo.abs
    let o₂ : ℕ → ℝ := fun t ↦
      a * (1 - y)⁻¹ * ((1 + Real.log (t : ℝ)) / Real.log ((t : ℝ) * (1 - y)) - 1)
    have ho₂_zero : Tendsto o₂ atTop (𝓝 0) := by
      have hsub := (tendsto_one_add_log_div_log_mul h1y_pos).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [o₂] using hsub.const_mul (a * (1 - y)⁻¹)
    let o₃ : ℕ → ℝ := fun t ↦
      (t : ℝ) * gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
        ∑ j ∈ Finset.range r.2.length,
          gwoProdRem r.2.length (fun _ ↦ hS * (t : ℝ)⁻¹)
            (fun i ↦ q ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1))
    have ho₃_zero : Tendsto o₃ atTop (𝓝 0) :=
      tendsto_mul_gwoTruncExpect_prodRem μ hq01 hhS_pos hq₂_gt (fun t ht ↦ (hq_b t ht).2) hy0 hy1
    let cY : ℝ := hS + (q₁ - hS) / (2 * (1 - y))
    have hcoeff_lim : Tendsto (fun t : ℕ ↦
        cY * gwoTruncExpect μ ((t : ℝ) * y)
          (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) -
        (a * (1 - y)⁻¹ + o₂ t + o₃ t))
        atTop (𝓝 (cY * (2 * b) - (a * (1 - y)⁻¹ + 0 + 0))) :=
      ((tendsto_gwoTruncExpect_offspringMulSubOne μ hy0).const_mul cY).sub
        ((tendsto_const_nhds.add ho₂_zero).add ho₃_zero)
    have hlim_ge : b * q₁ / 2 ≤ cY * (2 * b) - (a * (1 - y)⁻¹ + 0 + 0) := by
      have h1y_ne : 1 - y ≠ 0 := h1y_pos.ne'
      have hEq : cY * (2 * b) - (a * (1 - y)⁻¹ + 0 + 0) =
          (2 * b * hS * (1 - y) + b * q₁ - b * hS - a) / (1 - y) := by
        dsimp only [cY]; field_simp; ring
      rw [hEq]
      have hy_val : 2 * b * hS * y = b * q₁ / 2 := by
        dsimp only [y]; have : hS ≠ 0 := hhS_pos.ne'; field_simp; ring
      have hnum_ge : b * q₁ / 2 ≤ 2 * b * hS * (1 - y) + b * q₁ - b * hS - a := by linarith
      have h1 : b * q₁ / 2 ≤ (b * q₁ / 2) / (1 - y) := by
        rw [le_div_iff₀ h1y_pos]; nlinarith [mul_pos hb_pos hq₁_pos]
      exact h1.trans (div_le_div_of_nonneg_right hnum_ge h1y_pos.le)
    have hcoeff_ev : ∀ᶠ t : ℕ in atTop,
        b * q₁ / 4 < cY * gwoTruncExpect μ ((t : ℝ) * y)
          (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) -
        (a * (1 - y)⁻¹ + o₂ t + o₃ t) :=
      hcoeff_lim.eventually (Ioi_mem_nhds (by linarith [mul_pos hb_pos hq₁_pos]))
    let T_min : ℕ := max 2 (max (Nat.ceil hS) (Nat.ceil ((max (t₀ : ℝ) 2) / (1 - y))))
    have hev_all := (eventually_ge_atTop T_min).and hcoeff_ev
    rw [eventually_atTop] at hev_all; rcases hev_all with ⟨T₁, hT₁⟩
    have hrecord : ∀ s : ℕ, T₁ ≤ s → m s = M s →
        (b * q₁ / 4) * M s ≤ o₁ s * Real.log (s : ℝ) := fun s hs hrec ↦ by
      rcases hT₁ s hs with ⟨hs_min, hcoeff_gt⟩
      have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs_min
      have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hsh : hS ≤ (s : ℝ) := (Nat.le_ceil hS).trans
        (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_min))
      have hs_y_ge : max (t₀ : ℝ) 2 ≤ (s : ℝ) * (1 - y) :=
        (div_le_iff₀ h1y_pos).mp ((Nat.le_ceil _).trans
          (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_min)))
      have hup := record_time_upper_ineq μ ha hq01 hhS_pos hy0 hy1 hs2 hsh
        ((le_max_right _ _).trans hs_y_ge) hrec
      have hlo := record_time_lower_ineq μ hq01 hhS_pos hq₁_lt (fun t ht ↦ (hq_b t ht).1)
        hy0 hy1 hs_pos hsh ((le_max_left _ _).trans hs_y_ge)
      have hMs_nn : 0 ≤ M s := gwoGenMaxLogRem_nonneg q hS s
      have hcomb := mul_le_mul_of_nonneg_left hlo hMs_nn
      have hstep : M s * (cY * (s : ℝ)⁻¹ * gwoTruncExpect μ ((s : ℝ) * y)
            (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1))) ≤
          M s * (a * (1 + Real.log (s : ℝ)) /
            ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)))) +
          M s * (o₃ s / (s : ℝ)) + (o₁ s / (s : ℝ)) * Real.log (s : ℝ) := by
        have ho3_eq : o₃ s / (s : ℝ) = gwoTruncExpect μ ((s : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length,
              gwoProdRem r.2.length (fun _ ↦ hS * (s : ℝ)⁻¹)
                (fun i ↦ q ((s : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1)) := by
          dsimp only [o₃]; exact mul_div_cancel_left₀ _ hs_pos.ne'
        rw [ho3_eq]; dsimp only [cY, M, a, o₁] at hup hcomb ⊢; linarith
      have hmul_s := mul_le_mul_of_nonneg_left hstep hs_pos.le
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      have h1y_ne : 1 - y ≠ 0 := h1y_pos.ne'
      have hlog_sy_ne : Real.log ((s : ℝ) * (1 - y)) ≠ 0 :=
        (Real.log_pos (by linarith [(le_max_right (t₀ : ℝ) 2).trans hs_y_ge])).ne'
      have hL_alg : (s : ℝ) * (M s * (cY * (s : ℝ)⁻¹ * gwoTruncExpect μ ((s : ℝ) * y)
            (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)))) =
          M s * (cY * gwoTruncExpect μ ((s : ℝ) * y)
            (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1))) := by field_simp
      have hR_alg : (s : ℝ) * (M s * (a * (1 + Real.log (s : ℝ)) /
            ((s : ℝ) * (1 - y) * Real.log ((s : ℝ) * (1 - y)))) +
          M s * (o₃ s / (s : ℝ)) + (o₁ s / (s : ℝ)) * Real.log (s : ℝ)) =
          M s * (a * (1 - y)⁻¹ + o₂ s + o₃ s) + o₁ s * Real.log (s : ℝ) := by
        dsimp only [o₂]; field_simp; ring
      rw [hL_alg, hR_alg] at hmul_s
      have hbq : (b * q₁ / 4) * M s ≤
          M s * (cY * gwoTruncExpect μ ((s : ℝ) * y)
            (fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) -
            (a * (1 - y)⁻¹ + o₂ s + o₃ s)) := by nlinarith
      linarith
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev_o1 : ∀ᶠ s : ℕ in atTop, o₁ s < ε * (b * q₁ / 4) :=
      ho₁_zero.eventually (Iio_mem_nhds (by positivity))
    rw [eventually_atTop] at hev_o1; rcases hev_o1 with ⟨S₁, hS₁⟩
    let S₀ : ℕ := max 2 (max T₁ S₁)
    obtain ⟨T₀, hT₀⟩ := hbdd (M S₀)
    refine ⟨max 2 T₀, fun t ht ↦ ?_⟩
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have ht_T0 : T₀ ≤ t := le_trans (le_max_right _ _) ht
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    obtain ⟨s, hs_mem, hms_Mt, hms_Ms⟩ :=
      exists_record_attaining_gwoGenMaxLogRem q hS (by omega : 1 ≤ t)
    rw [Finset.mem_Icc] at hs_mem
    have hs_gt_S0 : S₀ < s := by
      by_contra hle
      have h2 : m s ≤ M S₀ := gwoGenMaxLogRem_le_of_mem hs_mem.1 (not_lt.mp hle)
      have h3 : M T₀ ≤ M t := gwoGenMaxLogRem_mono q hS ht_T0
      linarith
    have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs_gt_S0.le
    have hs_T1 : T₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_gt_S0.le
    have hs_S1 : S₁ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_gt_S0.le
    have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
    have hMs_lt : M s / Real.log (s : ℝ) < ε := by
      have h1 : (b * q₁ / 4) * M s < (ε * (b * q₁ / 4)) * Real.log (s : ℝ) :=
        lt_of_le_of_lt (hrecord s hs_T1 hms_Ms) (mul_lt_mul_of_pos_right (hS₁ s hs_S1) hlogs_pos)
      exact (div_lt_iff₀ hlogs_pos).mpr (by nlinarith [mul_pos hb_pos hq₁_pos])
    have hdiv_le : M t / Real.log (t : ℝ) ≤ M s / Real.log (s : ℝ) := by
      rw [show M t = M s by linarith]
      exact div_le_div_of_nonneg_left (gwoGenMaxLogRem_nonneg q hS s) hlogs_pos
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (Nat.cast_le.mpr hs_mem.2))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (gwoGenMaxLogRem_nonneg q hS t) hlogt_pos.le)]
    linarith

/-- General Section 3.3–3.4 perturbation-to-zero theorem: under a critical GWO life law with
lifespan tail index $d$ and finite mean generation length $a < \infty$, any $[0, 1]$-valued
function $q : \mathbb{R} \to \mathbb{R}$ satisfying two-sided bounds $q_1 \le t q(t) \le q_2$
($0 < q_1 < h_* < q_2$) and the `\eqref{rys}` asymptotic for every $y \in (0, 1)$ satisfies
$t q(t) \to h_* := h(d_*)$ as $t \to \infty$. -/
theorem tendsto_mul_of_gwoRys (μ : Measure (ℕ × List ℕ)) (d dStar : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    (hdStar : 0 ≤ dStar) {q : ℝ → ℝ} (hq01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hbounds : ∃ q₁ q₂ : ℝ, ∃ t₀ : ℕ, 1 ≤ t₀ ∧ 0 < q₁ ∧
      q₁ < asymptoticSurvivalConst μ dStar ∧ asymptoticSurvivalConst μ dStar < q₂ ∧
      ∀ t : ℕ, t₀ ≤ t → q₁ ≤ (t : ℝ) * q (t : ℝ) ∧ (t : ℝ) * q (t : ℝ) ≤ q₂)
    (hrys : ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * (q (t : ℝ) -
          gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
            ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
          gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q (asymptoticSurvivalConst μ dStar) (t : ℝ)) +
          meanGenerationLength μ * asymptoticSurvivalConst μ dStar * ((t : ℝ) ^ 2)⁻¹))
        atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * q (t : ℝ)) atTop (𝓝 (asymptoticSurvivalConst μ dStar)) := by
  have hM := tendsto_gwoGenMaxLogRem_div_log_of_gwoRys μ d dStar hd ha hdStar hq01 hbounds hrys
  have habs_zero : Tendsto (fun t : ℕ ↦ ‖(t : ℝ) * q (t : ℝ) - asymptoticSurvivalConst μ dStar‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    rw [Real.norm_eq_abs, le_div_iff₀ hlog_pos]
    exact gwoGenMaxLogRem_le_of_mem (by omega) le_rfl
  have hsub_zero : Tendsto (fun t : ℕ ↦ (t : ℝ) * q (t : ℝ) - asymptoticSurvivalConst μ dStar)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr habs_zero
  simpa using hsub_zero.add_const (asymptoticSurvivalConst μ dStar)

/-! ### 4. Section 3.3–3.4 Named Theorems for $Q(t)$ and $\phi(t)$ -/

private lemma tendsto_sq_mul_measureReal_gt_scaled (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    (hd : HasLifespanTailIndex μ d) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * c < (r.1 : ℝ)})
      atTop (𝓝 (d / c ^ 2)) := by
  let k : ℕ → ℕ := fun t ↦ Nat.floor ((t : ℝ) * c)
  have hk_inf : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    refine ⟨Nat.ceil ((N : ℝ) / c), fun t ht ↦ Nat.le_floor ?_⟩
    exact (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
  have hk_ratio : Tendsto (fun t : ℕ ↦ (k t : ℝ) / (t : ℝ)) atTop (𝓝 c) := by
    have hlow : Tendsto (fun t : ℕ ↦ c - (t : ℝ)⁻¹) atTop (𝓝 c) := by
      have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := c)).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      have hlt : (t : ℝ) * c - 1 < (k t : ℝ) := by linarith [Nat.lt_floor_add_one ((t : ℝ) * c)]
      have hdiv : ((t : ℝ) * c - 1) / (t : ℝ) = c - (t : ℝ)⁻¹ := by
        have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp
      rw [← hdiv]; exact (div_le_div_of_nonneg_right hlt.le ht_pos.le)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      exact (div_le_iff₀ ht_pos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
  have htail : Tendsto (fun t : ℕ ↦ (k t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k t < r.1})
      atTop (𝓝 d) := ((hasLifespanTailIndex_iff μ d).mp hd).2.comp hk_inf
  have hprod : Tendsto (fun t : ℕ ↦
      ((k t : ℝ) / (t : ℝ))⁻¹ ^ 2 * ((k t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k t < r.1}))
      atTop (𝓝 (c⁻¹ ^ 2 * d)) := ((hk_ratio.inv₀ hc.ne').pow 2).mul htail
  have hlim_eq : c⁻¹ ^ 2 * d = d / c ^ 2 := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (1 / c)))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have ht_ge : (Nat.ceil (1 / c) : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) ht
  have hk_ge1 : 1 ≤ k t :=
    Nat.le_floor (by rw [Nat.cast_one, ← div_le_iff₀ hc]; exact (Nat.le_ceil _).trans ht_ge)
  have hk_ne : (k t : ℝ) ≠ 0 := by exact_mod_cast (by omega : k t ≠ 0)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hset : {r : ℕ × List ℕ | k t < r.1} = {r : ℕ × List ℕ | (t : ℝ) * c < (r.1 : ℝ)} := by
    ext r; simp only [Set.mem_ofPred_eq, k]; exact Nat.floor_lt (by positivity)
  rw [hset]; field_simp

/-- Equation (3.19) (`\label{cov}`, line 618, proof at lines 620–628): under (1.1), (1.3), and
$a < \infty$, $t^2 D(t y, t) \to 0$ as $t \to \infty$ for any fixed $0 < y < 1$. -/
theorem tendsto_sq_mul_gwoD (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * gwoD μ d ((t : ℝ) * y) (t : ℝ)) atTop (𝓝 0) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  let h : ℝ := asymptoticSurvivalConst μ d
  have hh_pos : 0 < h := asymptoticSurvivalConst_pos μ ha hd0
  obtain ⟨q₂, hq₂_gt, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  have hq₂_pos : 0 < q₂ := lt_trans hh_pos hq₂_gt
  have hI₂ : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 *
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
        ((1 - h * (t : ℝ)⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * h * (t : ℝ)⁻¹) ∂μ)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℕ ↦ h ^ 2 *
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      simpa using (tendsto_setIntegral_offspringSq_gt_life μ hy0).const_mul (h ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil h))] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
      have hth : h ≤ (t : ℝ) :=
        (Nat.le_ceil h).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
      have hz0 : 0 ≤ h * (t : ℝ)⁻¹ := mul_nonneg hh_pos.le (inv_nonneg.mpr ht_pos.le)
      have hz1 : h * (t : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hth
      refine mul_nonneg (sq_nonneg _) (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ ?_)
      simpa [mul_assoc] using (one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1).1
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil h))] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      have hth : h ≤ (t : ℝ) :=
        (Nat.le_ceil h).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
      have hz0 : 0 ≤ h * (t : ℝ)⁻¹ := mul_nonneg hh_pos.le (inv_nonneg.mpr ht_pos.le)
      have hz1 : h * (t : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hth
      have hint_ub : (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          ((1 - h * (t : ℝ)⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * h * (t : ℝ)⁻¹) ∂μ) ≤
          (h * (t : ℝ)⁻¹) ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
            (r.2.length : ℝ) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        have hLHS_int : IntegrableOn (fun r : ℕ × List ℕ ↦
            (1 - h * (t : ℝ)⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * h * (t : ℝ)⁻¹)
            {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} μ := by
          refine ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).const_mul
            ((h * (t : ℝ)⁻¹) ^ 2)).integrableOn.mono'
            (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
          have hb := one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1
          rw [mul_assoc, Real.norm_of_nonneg hb.1]; linarith
        refine setIntegral_mono hLHS_int
          ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).const_mul _).integrableOn fun r ↦ ?_
        have hb := (one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1).2
        rw [mul_assoc]; linarith
      have hmul := mul_le_mul_of_nonneg_left hint_ub (sq_nonneg (t : ℝ))
      have hEq : (t : ℝ) ^ 2 * ((h * (t : ℝ)⁻¹) ^ 2 *
          ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ) =
          h ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ := by
        field_simp
      linarith
  have hI₁ : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 *
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
        (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    let ε : ℝ := min ((1 - y) / 2) (min (1 / 2) (δ / (32 * (d + 1))))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_lt_1y : ε < 1 - y := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1ε_pos : 0 < 1 - ε := by linarith
    have hlim_diff : Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1})
        atTop (𝓝 (d / (1 - ε) ^ 2 - d)) :=
      (tendsto_sq_mul_measureReal_gt_scaled μ d hd h1ε_pos).sub
        ((hasLifespanTailIndex_iff μ d).mp hd).2
    have hdiff_lt : d / (1 - ε) ^ 2 - d < δ / 2 := by
      have h1 : d / (1 - ε) ^ 2 - d = d * (ε * (2 - ε) / (1 - ε) ^ 2) := by
        have : 1 - ε ≠ 0 := h1ε_pos.ne'; field_simp; ring
      have h2 : ε * (2 - ε) / (1 - ε) ^ 2 ≤ 8 * ε := by
        have hsq : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
        have hnum : ε * (2 - ε) ≤ 2 * ε := by nlinarith
        calc ε * (2 - ε) / (1 - ε) ^ 2 ≤ (2 * ε) / (1 / 4 : ℝ) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hsq
          _ = 8 * ε := by ring
      have hε_δ : ε ≤ δ / (32 * (d + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : 8 * ε * d ≤ δ / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hε_δ (by positivity : 0 ≤ 8 * d)
        have hle : 8 * d * (δ / (32 * (d + 1))) ≤ δ / 4 := by
          have hd1 : d + 1 ≠ 0 := by linarith
          rw [show 8 * d * (δ / (32 * (d + 1))) = (δ / 4) * (d / (d + 1)) by field_simp; ring]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith))
        linarith
      rw [h1]; nlinarith
    have hev1 : ∀ᶠ t : ℕ in atTop,
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1} < δ / 2 :=
      hlim_diff.eventually (Iio_mem_nhds hdiff_lt)
    have hev2 : ∀ᶠ t : ℕ in atTop,
        (q₂ / ε) * ((t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          (r.2.length : ℝ) ∂μ) < δ / 2 := by
      have ht := (tendsto_mul_integral_offspring_gt μ d hd hy0).const_mul (q₂ / ε)
      rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (by linarith))
    have hev := (eventually_ge_atTop (max 1 (Nat.ceil (1 / ε)))).and (hev1.and hev2)
    rw [eventually_atTop] at hev; rcases hev with ⟨T, hT⟩
    refine ⟨T, fun t ht ↦ ?_⟩; rcases hT t ht with ⟨ht_min, htail_lt, hL3_lt⟩
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht_min)
    let S := {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}
    let S₁ := {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ) * (1 - ε)}
    let S₂ := {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}
    have hS_eq : S = S₁ ∪ S₂ := by
      ext r; simp only [S, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hmid : (r.1 : ℝ) ≤ (t : ℝ) * (1 - ε)
        · exact Or.inl ⟨h1, hmid⟩
        · exact Or.inr ⟨not_le.mp hmid, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (mul_le_of_le_one_right ht_pos.le (by linarith))⟩
        · exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) h1, h2⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun r h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hP_eq : ∀ r : ℕ × List ℕ, gwoDaughterExtinctionProd μ (t : ℝ) r =
        ∏ j ∈ Finset.range r.2.length,
          (1 - gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ))) := fun r ↦ by
      rw [gwoDaughterExtinctionProd_def]
      exact Finset.prod_congr rfl fun j _ ↦ by
        linarith [gwoExtinctionProbReal_add_gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ))]
    have hP01 : ∀ r : ℕ × List ℕ,
        0 ≤ gwoDaughterExtinctionProd μ (t : ℝ) r ∧
          gwoDaughterExtinctionProd μ (t : ℝ) r ≤ 1 := fun r ↦ by
      rw [hP_eq r]
      exact prod_one_sub_mem_Icc _ _ (fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _)
        (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)
    have h1P_int : Integrable (fun r : ℕ × List ℕ ↦ 1 - gwoDaughterExtinctionProd μ (t : ℝ) r) μ :=
      (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ by
          have := hP01 r; rw [Real.norm_of_nonneg (by linarith)]; linarith)
    have hnn : 0 ≤ ∫ r in S, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ :=
      setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ by linarith [(hP01 r).2]
    have hsplit : (∫ r in S, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) =
        (∫ r in S₁, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) +
        (∫ r in S₂, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) := by
      rw [hS_eq, setIntegral_union hdisj MeasurableSet.of_discrete h1P_int.integrableOn
        h1P_int.integrableOn]
    have hbound1 : (∫ r in S₁, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) ≤
        (q₂ / ((t : ℝ) * ε)) *
          ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ := by
      have hstep1 : (∫ r in S₁, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) ≤
          ∫ r in S₁, ((q₂ / ((t : ℝ) * ε)) * (r.2.length : ℝ)) ∂μ := by
        refine setIntegral_mono_ae_restrict h1P_int.integrableOn
          ((integrable_offspring μ).const_mul _).integrableOn ?_
        refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
          (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hr1 ↦ ?_)
        dsimp only; rw [hP_eq r]
        calc 1 - ∏ j ∈ Finset.range r.2.length,
                (1 - gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)))
            ≤ ∑ j ∈ Finset.range r.2.length,
                gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) :=
              one_sub_prod_one_sub_le_sum _ _ (fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _)
                (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)
          _ ≤ ∑ _j ∈ Finset.range r.2.length, (q₂ / ((t : ℝ) * ε)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hτ := orderedBirthLife_getD hr hj
              have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * (1 - ε) :=
                (Nat.cast_le.mpr hτ.2).trans hr1.2
              have hτt : r.2.getD j 0 ≤ t := Nat.cast_le (α := ℝ).mp (by nlinarith)
              have hcast : (t : ℝ) - (r.2.getD j 0 : ℝ) = ((t - r.2.getD j 0 : ℕ) : ℝ) :=
                (Nat.cast_sub hτt).symm
              have hsub_ge : (t : ℝ) * ε ≤ ((t - r.2.getD j 0 : ℕ) : ℝ) := by rw [← hcast]; linarith
              have hsub_pos : 0 < ((t - r.2.getD j 0 : ℕ) : ℝ) :=
                lt_of_lt_of_le (mul_pos ht_pos hε_pos) hsub_ge
              rw [hcast, gwoSurvivalProbReal_natCast]
              exact ((le_div_iff₀ hsub_pos).mpr (by rw [mul_comm]; exact hq₂ _)).trans
                (div_le_div_of_nonneg_left hq₂_pos.le (mul_pos ht_pos hε_pos) hsub_ge)
          _ = (q₂ / ((t : ℝ) * ε)) * (r.2.length : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [integral_const_mul] at hstep1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact setIntegral_mono_set (integrable_offspring μ).integrableOn
        (Eventually.of_forall fun r ↦ Nat.cast_nonneg _)
        (Eventually.of_forall fun _ h ↦ h.1)
    have hbound2 : (∫ r in S₂, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) ≤
        μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        μ.real {r : ℕ × List ℕ | t < r.1} := by
      have h1 : (∫ r in S₂, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) ≤ μ.real S₂ := by
        calc _ ≤ ∫ _r in S₂, (1 : ℝ) ∂μ :=
              setIntegral_mono h1P_int.integrableOn (integrable_const 1).integrableOn
                fun r ↦ by linarith [(hP01 r).1]
          _ = μ.real S₂ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      have hS₂_diff : S₂ = {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} \
          {r : ℕ × List ℕ | t < r.1} := by
        ext r; simp only [S₂, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Nat.cast_le]
      have hsub : {r : ℕ × List ℕ | t < r.1} ⊆ {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} :=
        fun r hr ↦ lt_of_le_of_lt (mul_le_of_le_one_right ht_pos.le (by linarith))
          (Nat.cast_lt.mpr hr)
      have hmeas_eq : μ.real S₂ = μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
          μ.real {r : ℕ × List ℕ | t < r.1} := by
        rw [hS₂_diff, measureReal_sdiff hsub MeasurableSet.of_discrete]
      exact h1.trans_eq hmeas_eq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hsplit, hbound1, hbound2] :
      (∫ r in S, (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) ≤
        (q₂ / ((t : ℝ) * ε)) *
          (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) +
        (μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
          μ.real {r : ℕ × List ℕ | t < r.1})) (sq_nonneg (t : ℝ))
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have halg : (t : ℝ) ^ 2 * ((q₂ / ((t : ℝ) * ε)) *
        (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) +
        (μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
          μ.real {r : ℕ × List ℕ | t < r.1})) =
        (q₂ / ε) * ((t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          (r.2.length : ℝ) ∂μ) +
        ((t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
          (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1}) := by field_simp
    linarith
  have hsum : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * gwoD μ d ((t : ℝ) * y) (t : ℝ)) atTop (𝓝 0) := by
    have hEq : (fun t : ℕ ↦ (t : ℝ) ^ 2 * gwoD μ d ((t : ℝ) * y) (t : ℝ)) =
        fun t : ℕ ↦ (t : ℝ) ^ 2 *
          (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
            (1 - gwoDaughterExtinctionProd μ (t : ℝ) r) ∂μ) +
        (t : ℝ) ^ 2 * (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          ((1 - h * (t : ℝ)⁻¹) ^ r.2.length - 1 + (r.2.length : ℝ) * h * (t : ℝ)⁻¹) ∂μ) := by
      ext t; rw [gwoD_def, mul_add]
    rw [hEq]; simpa using hI₁.add hI₂
  exact hsum

/-- Equation (3.8) (`\label{rys}`, line 398, proof at lines 630–637): for any fixed $0 < y < 1$,
$Q(t) = \mathrm{E}_{ty}(\sum_{j=1}^N Q(t - \tau_j)) + \mathrm{E}_{ty}(W(t)) - a h t^{-2} +
o(t^{-2})$. -/
theorem tendsto_sq_mul_gwoSurvivalProb_rys (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (gwoSurvivalProb μ t -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoDaughterSurvivalSum μ (t : ℝ)) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoW μ d (t : ℝ)) +
        meanGenerationLength μ * asymptoticSurvivalConst μ d * ((t : ℝ) ^ 2)⁻¹))
      atTop (𝓝 0) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  let h : ℝ := asymptoticSurvivalConst μ d
  have hh_pos : 0 < h := asymptoticSurvivalConst_pos μ ha hd0
  have hphi_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * gwoPhi μ (h * (t : ℝ)⁻¹))
      atTop (𝓝 (offspringHalfVar μ * h ^ 2)) := by
    have hgt : Tendsto (fun t : ℕ ↦ h * (t : ℝ)⁻¹) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul h,
        ?_⟩
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact mul_pos hh_pos (inv_pos.mpr (by exact_mod_cast ht))
    have h1 := ((tendsto_gwoPhi_div_sq μ).comp hgt).const_mul (h ^ 2)
    rw [mul_comm (h ^ 2)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hh_ne : h ≠ 0 := hh_pos.ne'
    dsimp only [Function.comp_apply]; field_simp
  have htail := ((hasLifespanTailIndex_iff μ d).mp hd).2
  have hD := tendsto_sq_mul_gwoD μ d hd ha hy0 hy1
  have hcomb : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1} -
      (t : ℝ) ^ 2 * gwoPhi μ (h * (t : ℝ)⁻¹) +
      meanGenerationLength μ * h +
      (t : ℝ) ^ 2 * gwoD μ d ((t : ℝ) * y) (t : ℝ))
      atTop (𝓝 (d - offspringHalfVar μ * h ^ 2 + meanGenerationLength μ * h + 0)) :=
    ((htail.sub hphi_lim).add tendsto_const_nhds).add hD
  have hzero : d - offspringHalfVar μ * h ^ 2 + meanGenerationLength μ * h + 0 = 0 := by
    linarith [asymptoticSurvivalConst_quad_eq μ ha hd0]
  rw [hzero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil h))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hth : h ≤ (t : ℝ) := (Nat.le_ceil h).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
  have hL1 := gwoPhi_div_eq_lemma1 μ d (mul_pos ht_pos hy0)
    (mul_le_of_le_one_right ht_pos.le hy1.le) hth
  have hset : {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} = {r : ℕ × List ℕ | t < r.1} := by
    ext r; simp
  rw [hset] at hL1
  have hstep : gwoSurvivalProb μ t -
      gwoTruncExpect μ ((t : ℝ) * y) (gwoDaughterSurvivalSum μ (t : ℝ)) -
      gwoTruncExpect μ ((t : ℝ) * y) (gwoW μ d (t : ℝ)) =
      μ.real {r : ℕ × List ℕ | t < r.1} -
        gwoPhi μ (h * (t : ℝ)⁻¹) + gwoD μ d ((t : ℝ) * y) (t : ℝ) := by
    dsimp only [h]; linarith
  rw [hstep]; field_simp; ring

private lemma tendsto_sq_mul_gwoSurvivalProb_rys_gen (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (gwoSurvivalProbReal μ (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y)
          (gwoGenW (gwoSurvivalProbReal μ) (asymptoticSurvivalConst μ d) (t : ℝ)) +
        meanGenerationLength μ * asymptoticSurvivalConst μ d * ((t : ℝ) ^ 2)⁻¹))
      atTop (𝓝 0) :=
  (tendsto_sq_mul_gwoSurvivalProb_rys μ d hd ha hy0 hy1).congr fun t ↦ by
    have h1 : gwoDaughterSurvivalSum μ (t : ℝ) =
        fun r ↦ ∑ j ∈ Finset.range r.2.length,
          gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD j 0 : ℝ)) :=
      funext fun r ↦ gwoDaughterSurvivalSum_def μ (t : ℝ) r
    have h2 : gwoGenW (gwoSurvivalProbReal μ) (asymptoticSurvivalConst μ d) (t : ℝ) =
        gwoW μ d (t : ℝ) := funext fun r ↦ gwoGenW_gwoSurvivalProbReal_eq_gwoW μ d (t : ℝ) r
    rw [gwoSurvivalProbReal_natCast, h1, h2]

/-- Equation (3.9) (`\label{luh}`, line 410, proof at lines 637–640): for any fixed $0 < y < 1$,
$\frac{\phi(t)}{t} = \mathrm{E}_{ty}(\sum_{j=1}^N \frac{\phi(t - \tau_j)}{t - \tau_j} + W(t)) +
o(t^{-2})$. -/
theorem tendsto_sq_mul_gwoPhiRem_luh (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * (gwoPhiRem μ d t / (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          (∑ j ∈ Finset.range r.2.length,
            gwoPhiRem μ d (t - r.2.getD j 0) / ((t : ℝ) - (r.2.getD j 0 : ℝ))) +
          gwoW μ d (t : ℝ) r)))
      atTop (𝓝 0) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  refine (tendsto_sq_mul_gwoGen_luh μ d d hd ha hd0
    (fun s ↦ ⟨gwoSurvivalProbReal_nonneg μ s, gwoSurvivalProbReal_le_one μ s⟩)
    hy0 hy1 (tendsto_sq_mul_gwoSurvivalProb_rys_gen μ d hd ha hy0 hy1)).congr fun t ↦ ?_
  simp_rw [gwoSurvivalProbReal_natCast, ← gwoPhiRem_def, gwoGenW_gwoSurvivalProbReal_eq_gwoW]

/-- Equation (3.10) (`\label{afo}`, line 415, proof at lines 642–675): for any fixed $0 < y < 1$,
$\phi(t) = \mathrm{E}_{ty}(\sum_{j=1}^N \phi(t - \tau_j) r_j(t) \frac{t}{t - \tau_j}) +
o(t^{-1})$. -/
theorem tendsto_mul_gwoPhiRem_afo (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) * (gwoPhiRem μ d t -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length,
            gwoPhiRem μ d (t - r.2.getD j 0) *
              gwoProdCoeff r.2.length (fun _ ↦ asymptoticSurvivalConst μ d * (t : ℝ)⁻¹)
                (fun i ↦ gwoSurvivalProbReal μ ((t : ℝ) - (r.2.getD (i - 1) 0 : ℝ))) (j + 1) *
              ((t : ℝ) / ((t : ℝ) - (r.2.getD j 0 : ℝ))))))
      atTop (𝓝 0) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  obtain ⟨q₂, hq₂_gt, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  refine (tendsto_mul_gwoGen_afo μ d d hd ha hd0
    (fun s ↦ ⟨gwoSurvivalProbReal_nonneg μ s, gwoSurvivalProbReal_le_one μ s⟩) (t₀ := 0)
    hq₂_gt (fun t _ ↦ by simpa using hq₂ t) hy0 hy1
    (tendsto_sq_mul_gwoSurvivalProb_rys_gen μ d hd ha hy0 hy1)).congr fun t ↦ ?_
  simp_rw [gwoSurvivalProbReal_natCast, ← gwoPhiRem_def]

/-- Equation (3.22) (`\label{dog}`, line 689): under (1.1), (1.3), and $a < \infty$, the running
maximum $M(t) = \max_{1 \le j \le t} |\phi(j)| \ln j$ satisfies $M(t) / \ln t \to 0$. -/
theorem tendsto_gwoMaxLogRem_div_log (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    Tendsto (fun t : ℕ ↦ gwoMaxLogRem μ d t / Real.log (t : ℝ)) atTop (𝓝 0) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  obtain ⟨q₁, q₂, t₀, ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, hq_b⟩ :=
    exists_bounds_mul_gwoSurvivalProb μ d hd ha
  have hM := tendsto_gwoGenMaxLogRem_div_log_of_gwoRys μ d d hd ha hd0
    (q := gwoSurvivalProbReal μ)
    (fun s ↦ ⟨gwoSurvivalProbReal_nonneg μ s, gwoSurvivalProbReal_le_one μ s⟩)
    ⟨q₁, q₂, t₀, ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, fun t ht ↦ by simpa using hq_b t ht⟩
    fun y hy0 hy1 ↦ tendsto_sq_mul_gwoSurvivalProb_rys_gen μ d hd ha hy0 hy1
  refine hM.congr fun t ↦ ?_
  have hEq : gwoGenMaxLogRem (gwoSurvivalProbReal μ) (asymptoticSurvivalConst μ d) t =
      gwoMaxLogRem μ d t := by
    rw [gwoMaxLogRem_def]; unfold gwoGenMaxLogRem
    have hlog_eq : gwoGenLogRem (gwoSurvivalProbReal μ) (asymptoticSurvivalConst μ d) =
        gwoLogRem μ d := funext fun s ↦ by
      simp [gwoGenLogRem, gwoLogRem_def, gwoPhiRem_def]
    simp [hlog_eq]
  rw [hEq]

/-- Equation (1.4) (`\label{ad}`, line 151): under (1.1), (1.3), and $a < \infty$, the discrete-time
survival probability satisfies $t Q(t) \to h$ as $t \to \infty$. -/
theorem tendsto_mul_gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoSurvivalProb μ t)
      atTop (𝓝 (asymptoticSurvivalConst μ d)) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  obtain ⟨q₁, q₂, t₀, ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, hq_b⟩ :=
    exists_bounds_mul_gwoSurvivalProb μ d hd ha
  have hlim := tendsto_mul_of_gwoRys μ d d hd ha hd0
    (q := gwoSurvivalProbReal μ)
    (fun s ↦ ⟨gwoSurvivalProbReal_nonneg μ s, gwoSurvivalProbReal_le_one μ s⟩)
    ⟨q₁, q₂, t₀, ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, fun t ht ↦ by simpa using hq_b t ht⟩
    fun y hy0 hy1 ↦ tendsto_sq_mul_gwoSurvivalProb_rys_gen μ d hd ha hy0 hy1
  simpa using hlim

/-- Section 3.4 headline (lines 678 and 772): under (1.1), (1.3), and $a < \infty$, the rescaled
survival remainder satisfies $\phi(t) = t Q(t) - h \to 0$ as $t \to \infty$. -/
theorem tendsto_gwoPhiRem (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    Tendsto (fun t : ℕ ↦ gwoPhiRem μ d t) atTop (𝓝 0) := by
  simpa [gwoPhiRem_def] using
    (tendsto_mul_gwoSurvivalProb μ d hd ha).sub
      (tendsto_const_nhds (x := asymptoticSurvivalConst μ d))

/-- Continuous-time version of (1.4): under (1.1), (1.3), and $a < \infty$, the
real-time survival probability satisfies $s Q(s) \to h$ as $s \to \infty$. -/
theorem tendsto_mul_gwoSurvivalProbReal (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ) :
    Tendsto (fun s : ℝ ↦ s * gwoSurvivalProbReal μ s)
      atTop (𝓝 (asymptoticSurvivalConst μ d)) := by
  have hnat := tendsto_mul_gwoSurvivalProb μ d hd ha
  have hfl : Tendsto (fun s : ℝ ↦ Nat.floor s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n : ℕ ↦ ⟨(n : ℝ), fun s hs ↦ Nat.le_floor hs⟩
  have hlow : Tendsto (fun s : ℝ ↦ (Nat.floor s : ℝ) * gwoSurvivalProb μ (Nat.floor s))
      atTop (𝓝 (asymptoticSurvivalConst μ d)) := hnat.comp hfl
  have hratio : Tendsto (fun s : ℝ ↦ ((Nat.floor s : ℝ) + 1) / (Nat.floor s : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv :
        Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    exact h1.comp hfl
  have hhigh : Tendsto (fun s : ℝ ↦
      (((Nat.floor s : ℝ) + 1) / (Nat.floor s : ℝ)) *
        ((Nat.floor s : ℝ) * gwoSurvivalProb μ (Nat.floor s)))
      atTop (𝓝 (asymptoticSurvivalConst μ d)) := by simpa using hratio.mul hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hQ : gwoSurvivalProbReal μ s = gwoSurvivalProb μ (Nat.floor s) := by
      rw [gwoSurvivalProbReal_def, gwoSurvivalProb_def]
      congr 1; ext ω; simp [gwoPopReal_of_nonneg ω (by linarith : 0 ≤ s)]
    rw [hQ]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (gwoSurvivalProb_nonneg μ _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hQ : gwoSurvivalProbReal μ s = gwoSurvivalProb μ (Nat.floor s) := by
      rw [gwoSurvivalProbReal_def, gwoSurvivalProb_def]
      congr 1; ext ω; simp [gwoPopReal_of_nonneg ω (by linarith : 0 ≤ s)]
    rw [hQ]
    have hfl_ge1 : 1 ≤ Nat.floor s := Nat.le_floor (by exact_mod_cast hs : ((1 : ℕ) : ℝ) ≤ s)
    have hfl_ne : (Nat.floor s : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.floor s ≠ 0)
    have hEq : (((Nat.floor s : ℝ) + 1) / (Nat.floor s : ℝ)) *
        ((Nat.floor s : ℝ) * gwoSurvivalProb μ (Nat.floor s)) =
        ((Nat.floor s : ℝ) + 1) * gwoSurvivalProb μ (Nat.floor s) := by field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one s).le (gwoSurvivalProb_nonneg μ _)

end Papers.arxiv_2111_04274
