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

public import Papers.arxiv_2111_04274.MultiDimGenerating
public import Papers.arxiv_2111_04274.SurvivalAsymptotics
public import Papers.arxiv_2111_04274.PureDeathLimit

/-!
# Section 4.1–4.2: Multi-Time Tail Asymptotics, $D_k(ty, t) = o(t^{-2})$, and Counterexample

Formalizes the Section 4.1 lifespan-interval tail asymptotics (lines 887–892), the remainder
asymptotic $t^2 D_k(t y, t) \to 0$ (for $d = 0$ and for Sevastyanov laws at arbitrary $d \ge 0$),
the standing-hypothesis non-vacuity witness `exists_critical_gwo_positive_tail_index`, and the
explicit counterexample on `heavyTailCriticalGWOLaw` ($d = 1 > 0, k = 2$) refuting (4.5),
(4.11), and Theorem 1 in the heavy-tailed
regime $d > 0$ for Serik Sagitov, *Critical branching as a pure death process coming down from
infinity* (`arXiv:2111.04274`, Section 2 lines 179–207 and Section 4 lines 775–939).

## Main declarations

- `Papers.arxiv_2111_04274.gwoGk_const_one`:
  identity $g_k(\mathbf{1}, \bar z) = 1 - \prod_{i=1}^k z_i$.
- `Papers.arxiv_2111_04274.tendsto_sq_mul_tail_sub_scaled`,
  `Papers.arxiv_2111_04274.tendsto_sq_mul_tail_sub_shifted`:
  scaled (lines 887–892) and fixed-shift lifespan-interval tail asymptotics.
- `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoDk`,
  `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoDk_of_isSevastyanovLaw`:
  multi-time remainder asymptotic $t^2 D_k(t y, t) \to 0$.
- `Papers.arxiv_2111_04274.exists_critical_gwo_positive_tail_index`:
  unconditional standing-hypothesis non-vacuity witness for $d > 0$.
- `Papers.arxiv_2111_04274.not_tendsto_mul_gwoMultiQ_heavyTailCriticalGWOLaw`,
  `Papers.arxiv_2111_04274.not_tendsto_gwoMultiQ_div_gwoSurvivalProb_heavyTailCriticalGWOLaw`,
  `Papers.arxiv_2111_04274.not_tendsto_gwoCondMultiPGF_heavyTailCriticalGWOLaw`:
  explicit $d = 1 > 0, k = 2$ disproofs of (4.5), (4.11), and
  Theorem 1 on `heavyTailCriticalGWOLaw`.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Lifespan Interval Tail Asymptotics (Lines 887–892) -/

private lemma filter_val_lt_succ_fin {k n : ℕ} (hn : n < k) :
    Finset.univ.filter (fun m : Fin k ↦ m.val < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter (fun m : Fin k ↦ m.val < n)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma filter_lt_eq_filter_val_lt {k n : ℕ} (hn : n < k) :
    Finset.filter (· < (⟨n, hn⟩ : Fin k)) Finset.univ =
      Finset.univ.filter (fun m : Fin k ↦ m.val < n) := by
  ext m; simp [Fin.lt_def]

private lemma filter_le_eq_filter_val_lt_succ {k n : ℕ} (hn : n < k) :
    Finset.filter (· ≤ (⟨n, hn⟩ : Fin k)) Finset.univ =
      Finset.univ.filter (fun m : Fin k ↦ m.val < n + 1) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

private lemma sum_prod_lt_mul_one_sub_partial {k : ℕ} (zVec : Fin k → ℝ) :
    ∀ (n : ℕ), n ≤ k →
      (∑ i ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < n),
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i)) =
        1 - ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < n), zVec m
  | 0, _ => by simp
  | n + 1, hn => by
    have hn' : n < k := by omega
    have hnot : (⟨n, hn'⟩ : Fin k) ∉ Finset.univ.filter (fun m : Fin k ↦ m.val < n) := by simp
    rw [filter_val_lt_succ_fin hn', Finset.sum_insert hnot, Finset.prod_insert hnot,
      sum_prod_lt_mul_one_sub_partial zVec n (by omega), filter_lt_eq_filter_val_lt hn']
    ring

/-- At the unit time vector $\bar y = (1, \dots, 1)$, the multi-time weight $g_k$ telescopes to
$g_k(\mathbf{1}, \bar z) = 1 - \prod_{i=1}^k z_i$. -/
theorem gwoGk_const_one (k : ℕ) (zVec : Fin k → ℝ) :
    gwoGk k (fun _ ↦ 1) zVec = 1 - ∏ i : Fin k, zVec i := by
  rw [gwoGk_def]
  have hall : Finset.univ.filter (fun m : Fin k ↦ m.val < k) = Finset.univ := by
    ext m; simp
  have h := sum_prod_lt_mul_one_sub_partial zVec k le_rfl
  rw [hall] at h
  simpa only [one_pow, div_one] using h

private lemma sum_by_parts_fin_partial {k : ℕ} (a zVec : Fin k → ℝ) :
    ∀ (n : ℕ), n ≤ k →
      (∑ i ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < n),
        (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
          (a i - if h : i.val + 1 < k then a ⟨i.val + 1, h⟩ else 0)) +
      (∑ i ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < n),
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) * a i) =
      (if h0 : 0 < k then a ⟨0, h0⟩ else 0) -
        (∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < n), zVec m) *
          (if hn : n < k then a ⟨n, hn⟩ else 0)
  | 0, _ => by simp
  | n + 1, hn => by
    have hn' : n < k := by omega
    have hnot : (⟨n, hn'⟩ : Fin k) ∉ Finset.univ.filter (fun m : Fin k ↦ m.val < n) := by simp
    have ih := sum_by_parts_fin_partial a zVec n (by omega)
    rw [filter_val_lt_succ_fin hn', Finset.sum_insert hnot, Finset.sum_insert hnot,
      Finset.prod_insert hnot, filter_le_eq_filter_val_lt_succ hn', filter_val_lt_succ_fin hn',
      Finset.prod_insert hnot, filter_lt_eq_filter_val_lt hn']
    simp only [hn', ↓reduceDIte] at ih ⊢
    linarith

private lemma measureReal_gwoLifespanInterval (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (tVec : Fin k → ℝ) (ht_mono : Monotone tVec) (i : Fin k) :
    μ.real (gwoLifespanInterval k tVec i) =
      μ.real {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} -
        if h : i.val + 1 < k then
          μ.real {r : ℕ × List ℕ | tVec ⟨i.val + 1, h⟩ < (r.1 : ℝ)}
        else 0 := by
  rw [gwoLifespanInterval_def]
  split_ifs with h
  · have hsub : {r : ℕ × List ℕ | tVec ⟨i.val + 1, h⟩ < (r.1 : ℝ)} ⊆
        {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} := fun r hr ↦ by
      have hle : tVec i ≤ tVec ⟨i.val + 1, h⟩ := ht_mono (Fin.le_def.mpr (Nat.le_succ i.val))
      exact lt_of_le_of_lt hle hr
    have hdiff : {r : ℕ × List ℕ | tVec i < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ tVec ⟨i.val + 1, h⟩} =
        {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} \
          {r : ℕ × List ℕ | tVec ⟨i.val + 1, h⟩ < (r.1 : ℝ)} := by
      ext r; simp [not_lt]
    rw [hdiff, measureReal_sdiff (μ := μ) hsub MeasurableSet.of_discrete]
  · simp

private lemma tail_sub_sum_gwoLifespanInterval (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (tVec zVec : Fin k → ℝ)
    (ht_mono : Monotone tVec) :
    μ.real {r : ℕ × List ℕ | tVec ⟨0, hk⟩ < (r.1 : ℝ)} -
      (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        μ.real (gwoLifespanInterval k tVec i)) =
      ∑ i : Fin k, (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) *
        μ.real {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} := by
  have hall : Finset.univ.filter (fun m : Fin k ↦ m.val < k) = Finset.univ := by ext m; simp
  have h := sum_by_parts_fin_partial (fun i : Fin k ↦ μ.real {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)})
    zVec k le_rfl
  rw [hall] at h
  simp only [hk, ↓reduceDIte, lt_irrefl, mul_zero, sub_zero] at h
  have hcongr : (∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
      μ.real (gwoLifespanInterval k tVec i)) =
      ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        (μ.real {r : ℕ × List ℕ | tVec i < (r.1 : ℝ)} -
          if h : i.val + 1 < k then
            μ.real {r : ℕ × List ℕ | tVec ⟨i.val + 1, h⟩ < (r.1 : ℝ)}
          else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [measureReal_gwoLifespanInterval μ tVec ht_mono i]
  linarith

private lemma tendsto_sq_mul_tail_scaled (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    (hd : HasLifespanTailIndex μ d) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * c < (r.1 : ℝ)})
      atTop (𝓝 (d / c ^ 2)) := by
  have hfloor_top : Tendsto (fun t : ℕ ↦ Nat.floor ((t : ℝ) * c)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨Nat.ceil ((N : ℝ) / c), fun t ht ↦ Nat.le_floor ?_⟩
    exact (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
  have h1 : Tendsto (fun t : ℕ ↦
      ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) ^ 2 *
        μ.real {r : ℕ × List ℕ | Nat.floor ((t : ℝ) * c) < r.1}) atTop (𝓝 d) :=
    ((hasLifespanTailIndex_iff μ d).mp hd).2.comp hfloor_top
  have hratio : Tendsto (fun t : ℕ ↦ ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) / (t : ℝ))
      atTop (𝓝 c) := by
    have hlow : Tendsto (fun t : ℕ ↦ c - (t : ℝ)⁻¹) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      have hlt : (t : ℝ) * c - 1 ≤ (Nat.floor ((t : ℝ) * c) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((t : ℝ) * c)]
      rw [le_div_iff₀ ht_pos]
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      calc (c - (t : ℝ)⁻¹) * (t : ℝ) = (t : ℝ) * c - 1 := by field_simp
        _ ≤ (Nat.floor ((t : ℝ) * c) : ℝ) := hlt
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      rw [div_le_iff₀ ht_pos]
      exact (Nat.floor_le (by positivity)).trans_eq (mul_comm _ _)
  have hinv_sq : Tendsto (fun t : ℕ ↦ ((t : ℝ) / (Nat.floor ((t : ℝ) * c) : ℝ)) ^ 2)
      atTop (𝓝 (1 / c ^ 2)) := by
    have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ) / (Nat.floor ((t : ℝ) * c) : ℝ))
        atTop (𝓝 c⁻¹) := by
      simpa [inv_div] using hratio.inv₀ hc.ne'
    simpa [inv_pow, one_div] using hinv.pow 2
  have hprod := hinv_sq.mul h1
  rw [one_div_mul_eq_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [hfloor_top.eventually (eventually_ge_atTop 1)] with t ht
  have hk_ne : ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (Nat.floor ((t : ℝ) * c) : ℝ) := by exact_mod_cast ht
    exact this.ne'
  have hset : {r : ℕ × List ℕ | Nat.floor ((t : ℝ) * c) < r.1} =
      {r : ℕ × List ℕ | (t : ℝ) * c < (r.1 : ℝ)} := by
    ext r; simp only [Set.mem_ofPred_eq, Nat.floor_lt (by positivity : 0 ≤ (t : ℝ) * c)]
  rw [hset]
  field_simp

private lemma tendsto_sq_mul_tail_shifted (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    (hd : HasLifespanTailIndex μ d) (s : ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) + s < (r.1 : ℝ)})
      atTop (𝓝 d) := by
  have hfloor_top : Tendsto (fun t : ℕ ↦ Nat.floor ((t : ℝ) + s)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨Nat.ceil ((N : ℝ) - s), fun t ht ↦ Nat.le_floor ?_⟩
    have h1 : (N : ℝ) - s ≤ (t : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
    linarith
  have h1 : Tendsto (fun t : ℕ ↦
      ((Nat.floor ((t : ℝ) + s) : ℕ) : ℝ) ^ 2 *
        μ.real {r : ℕ × List ℕ | Nat.floor ((t : ℝ) + s) < r.1}) atTop (𝓝 d) :=
    ((hasLifespanTailIndex_iff μ d).mp hd).2.comp hfloor_top
  have hratio : Tendsto (fun t : ℕ ↦ ((Nat.floor ((t : ℝ) + s) : ℕ) : ℝ) / (t : ℝ))
      atTop (𝓝 1) := by
    have hlow : Tendsto (fun t : ℕ ↦ 1 + (s - 1) * (t : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (s - 1))
    have hhigh : Tendsto (fun t : ℕ ↦ 1 + s * (t : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      rw [le_div_iff₀ ht_pos]
      have hlt : (t : ℝ) + s - 1 ≤ (Nat.floor ((t : ℝ) + s) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((t : ℝ) + s)]
      calc (1 + (s - 1) * (t : ℝ)⁻¹) * (t : ℝ) = (t : ℝ) + s - 1 := by field_simp; ring
        _ ≤ (Nat.floor ((t : ℝ) + s) : ℝ) := hlt
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (-s)))] with t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      have hts_nn : 0 ≤ (t : ℝ) + s := by
        have h2 : -s ≤ (t : ℝ) :=
          (Nat.le_ceil (-s)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
        linarith
      rw [div_le_iff₀ ht_pos]
      calc (Nat.floor ((t : ℝ) + s) : ℝ) ≤ (t : ℝ) + s := Nat.floor_le hts_nn
        _ = (1 + s * (t : ℝ)⁻¹) * (t : ℝ) := by field_simp
  have hinv_sq : Tendsto (fun t : ℕ ↦ ((t : ℝ) / (Nat.floor ((t : ℝ) + s) : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ) / (Nat.floor ((t : ℝ) + s) : ℝ))
        atTop (𝓝 1) := by
      simpa [inv_div] using hratio.inv₀ one_ne_zero
    simpa using hinv.pow 2
  have hprod := hinv_sq.mul h1
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [(hfloor_top.eventually (eventually_ge_atTop 1)).and
    (eventually_ge_atTop (Nat.ceil (-s)))] with t ⟨htk, hts⟩
  have hk_ne : ((Nat.floor ((t : ℝ) + s) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (Nat.floor ((t : ℝ) + s) : ℝ) := by exact_mod_cast htk
    exact this.ne'
  have hts_nn : 0 ≤ (t : ℝ) + s := by
    have h2 : -s ≤ (t : ℝ) := (Nat.le_ceil (-s)).trans (Nat.cast_le.mpr hts)
    linarith
  have hset : {r : ℕ × List ℕ | Nat.floor ((t : ℝ) + s) < r.1} =
      {r : ℕ × List ℕ | (t : ℝ) + s < (r.1 : ℝ)} := by
    ext r; simp only [Set.mem_ofPred_eq, Nat.floor_lt hts_nn]
  rw [hset]
  field_simp

private lemma tendsto_finset_sum_atTop' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun t : ℕ ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Scaled lifespan-interval tail asymptotic (Section 4.1, lines 887–892): under (1.3) with tail
index $d$, for $k \ge 1$ and monotone $\bar y$ with $y_1 = 1$,
$t^2 (\mathrm{P}(L > t) - \sum_{i=1}^k z_1 \cdots z_i \mathrm{P}(t y_i < L \le t y_{i+1})) \to
d g_k(\bar y, \bar z)$. -/
theorem tendsto_sq_mul_tail_sub_scaled (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsProbabilityMeasure μ] (hd : HasLifespanTailIndex μ d)
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : yVec ⟨0, hk⟩ = 1) (hy_mono : Monotone yVec) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 *
        (μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} -
          ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
            μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) * yVec m) i)))
      atTop (𝓝 (d * gwoGk k yVec zVec)) := by
  have hlim : Tendsto (fun t : ℕ ↦
      ∑ i : Fin k,
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) *
          ((t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * yVec i < (r.1 : ℝ)}))
      atTop (𝓝 (∑ i : Fin k,
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) *
          (d / (yVec i) ^ 2))) := by
    refine tendsto_finset_sum_atTop' Finset.univ _ _ fun i _ ↦ ?_
    have hyi_pos : 0 < yVec i := by
      have h1 : 1 ≤ yVec i := hy0 ▸ hy_mono (Fin.le_def.mpr (Nat.zero_le i.val))
      linarith
    exact (tendsto_sq_mul_tail_scaled μ d hd hyi_pos).const_mul _
  have hrhs : (∑ i : Fin k,
      (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) *
        (d / (yVec i) ^ 2)) = d * gwoGk k yVec zVec := by
    rw [gwoGk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs] at hlim
  refine hlim.congr fun t ↦ ?_
  have ht_mono : Monotone (fun m : Fin k ↦ (t : ℝ) * yVec m) :=
    fun i j hij ↦ mul_le_mul_of_nonneg_left (hy_mono hij) (Nat.cast_nonneg t)
  have ht0 : (t : ℝ) * yVec ⟨0, hk⟩ = (t : ℝ) := by rw [hy0, mul_one]
  have htel := tail_sub_sum_gwoLifespanInterval μ hk (fun m ↦ (t : ℝ) * yVec m) zVec ht_mono
  rw [ht0] at htel
  rw [htel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fixed-shift lifespan-interval tail asymptotic: under (1.3) with tail index $d$, for $k \ge 1$
and a fixed monotone shift vector $\bar t$ with $t_1 = 0$,
$t^2 (\mathrm{P}(L > t) - \sum_{i=1}^k z_1 \cdots z_i \mathrm{P}(t + t_i < L \le t + t_{i+1})) \to
d (1 - \prod_{i=1}^k z_i)$. -/
theorem tendsto_sq_mul_tail_sub_shifted (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsProbabilityMeasure μ] (hd : HasLifespanTailIndex μ d)
    {k : ℕ} (hk : 0 < k) (tShift zVec : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) (ht_mono : Monotone tShift) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 *
        (μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} -
          ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
            μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i)))
      atTop (𝓝 (d * (1 - ∏ i : Fin k, zVec i))) := by
  have hlim : Tendsto (fun t : ℕ ↦
      ∑ i : Fin k,
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) *
          ((t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) + tShift i < (r.1 : ℝ)}))
      atTop (𝓝 (∑ i : Fin k,
        (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) * d)) := by
    refine tendsto_finset_sum_atTop' Finset.univ _ _ fun i _ ↦
      (tendsto_sq_mul_tail_shifted μ d hd (tShift i)).const_mul _
  have hrhs : (∑ i : Fin k,
      (∏ m ∈ Finset.filter (· < i) Finset.univ, zVec m) * (1 - zVec i) * d) =
      d * (1 - ∏ i : Fin k, zVec i) := by
    rw [← gwoGk_const_one k zVec, gwoGk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs] at hlim
  refine hlim.congr fun t ↦ ?_
  have hmono : Monotone (fun m : Fin k ↦ (t : ℝ) + tShift m) :=
    fun _ _ hij ↦ by dsimp only; linarith [ht_mono hij]
  have h0 : (t : ℝ) + tShift ⟨0, hk⟩ = (t : ℝ) := by rw [ht0, add_zero]
  have htel := tail_sub_sum_gwoLifespanInterval μ hk (fun m ↦ (t : ℝ) + tShift m) zVec hmono
  rw [h0] at htel
  rw [htel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 2. Multi-Time Remainder Asymptotic $D_k(t y, t) = o(t^{-2})$ -/

private lemma prod_mem_Icc_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨ih0, ih1⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg ha0 ih0, by nlinarith⟩

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨ih0, ih1⟩ := prod_mem_Icc_real s f
      (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma one_sub_pow_sub_one_add_mul_bounds (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (1 - z) ^ n - 1 + (n : ℝ) * z ∧
      (1 - z) ^ n - 1 + (n : ℝ) * z ≤ (n : ℝ) ^ 2 * z ^ 2 := by
  have h1 : ∀ m : ℕ, 0 ≤ 1 - (1 - z) ^ m ∧ 1 - (1 - z) ^ m ≤ (m : ℝ) * z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp0 : 0 ≤ (1 - z) ^ m := pow_nonneg (sub_nonneg.mpr hz1) m
      have hp1 : (1 - z) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hz1) (by linarith)
      rw [pow_succ, Nat.cast_succ]
      constructor <;> nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (1 - z) ^ (n + 1) - 1 + ((n + 1 : ℕ) : ℝ) * z =
        ((1 - z) ^ n - 1 + (n : ℝ) * z) + z * (1 - (1 - z) ^ n) := by
      rw [pow_succ, Nat.cast_succ]; ring
    rw [hstep, Nat.cast_succ]
    have ⟨hn0, hn1⟩ := h1 n
    have hz_nonneg : 0 ≤ z * (1 - (1 - z) ^ n) := mul_nonneg hz0 hn0
    have hz_le : z * (1 - (1 - z) ^ n) ≤ (n : ℝ) * z ^ 2 := by nlinarith
    have hnsq : (n : ℝ) ^ 2 * z ^ 2 + (n : ℝ) * z ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * z ^ 2 := by
      have : 0 ≤ ((n : ℝ) + 1) * z ^ 2 := by positivity
      nlinarith
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma tendsto_setIntegral_offspringSq_gt' (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [← integral_indicator MeasurableSet.of_discrete]
  have h0 : (0 : ℝ) = ∫ _r : ℕ × List ℕ, (0 : ℝ) ∂μ := by simp
  rw [h0]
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

private lemma tendsto_sq_mul_gwoDk_term2 (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {hk_const y : ℝ} (hhk : 0 ≤ hk_const) (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
        ((1 - hk_const * (t : ℝ)⁻¹) ^ r.2.length - 1 +
          (r.2.length : ℝ) * hk_const * (t : ℝ)⁻¹) ∂μ)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun t : ℕ ↦
      hk_const ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
        (r.2.length : ℝ) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_offspringSq_gt' μ hy).const_mul (hk_const ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil hk_const))] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
    have hz0 : 0 ≤ hk_const * (t : ℝ)⁻¹ := mul_nonneg hhk (inv_nonneg.mpr ht_pos.le)
    have hz1 : hk_const * (t : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one ht_pos]
      exact (Nat.le_ceil hk_const).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
    refine mul_nonneg (sq_nonneg (t : ℝ))
      (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ ?_)
    have hb := (one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1).1
    linarith
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil hk_const))] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have hz0 : 0 ≤ hk_const * (t : ℝ)⁻¹ := mul_nonneg hhk (inv_nonneg.mpr ht_pos.le)
    have hz1 : hk_const * (t : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one ht_pos]
      exact (Nat.le_ceil hk_const).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
    have hint : Integrable (fun r : ℕ × List ℕ ↦
        (1 - hk_const * (t : ℝ)⁻¹) ^ r.2.length - 1 +
          (r.2.length : ℝ) * hk_const * (t : ℝ)⁻¹) μ := by
      refine (IsCriticalGWOLaw.integrable_offspringSq.const_mul
        ((hk_const * (t : ℝ)⁻¹) ^ 2)).mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      have hb := one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1
      rw [Real.norm_of_nonneg (by linarith [hb.1])]
      nlinarith [hb.2]
    have hmono : (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
        ((1 - hk_const * (t : ℝ)⁻¹) ^ r.2.length - 1 +
          (r.2.length : ℝ) * hk_const * (t : ℝ)⁻¹) ∂μ) ≤
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          ((hk_const * (t : ℝ)⁻¹) ^ 2 * (r.2.length : ℝ) ^ 2) ∂μ := by
      refine setIntegral_mono hint.integrableOn
        (IsCriticalGWOLaw.integrable_offspringSq.const_mul _).integrableOn fun r ↦ ?_
      have hb := (one_sub_pow_sub_one_add_mul_bounds r.2.length hz0 hz1).2
      linarith
    rw [integral_const_mul] at hmono
    calc (t : ℝ) ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
          ((1 - hk_const * (t : ℝ)⁻¹) ^ r.2.length - 1 +
            (r.2.length : ℝ) * hk_const * (t : ℝ)⁻¹) ∂μ
        ≤ (t : ℝ) ^ 2 * ((hk_const * (t : ℝ)⁻¹) ^ 2 *
            ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg (t : ℝ))
      _ = hk_const ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)},
            (r.2.length : ℝ) ^ 2 ∂μ := by field_simp

private lemma gwoShiftedMultiPGF_prod_mem_Icc (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (tShift zVec : Fin k → ℝ)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℝ) (r : ℕ × List ℕ) :
    0 ≤ (∏ j ∈ Finset.range r.2.length,
        gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ∧
      (∏ j ∈ Finset.range r.2.length,
        gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) ≤ 1 :=
  prod_mem_Icc_real (Finset.range r.2.length) _
    (fun _ _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_nonneg μ k _ hz0)
    (fun _ _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_le_one μ k _ hz0 hz1)

private lemma integrable_one_sub_gwoShiftedMultiPGF_prod (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {k : ℕ} (tShift zVec : Fin k → ℝ)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℝ) :
    Integrable (fun r : ℕ × List ℕ ↦
      1 - ∏ j ∈ Finset.range r.2.length,
        gwoShiftedMultiPGF μ k tShift zVec (t - (r.2.getD j 0 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      have ⟨h0, h1⟩ := gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 t r
      rw [Real.norm_of_nonneg (by linarith)]; linarith)

private lemma tendsto_sq_mul_gwoDk_term1 (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (tShift zVec : Fin k → ℝ) (htShift : ∀ i, 0 ≤ tShift i)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
        (1 - ∏ j ∈ Finset.range r.2.length,
          gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨q₂, hq₂_gt, hq₂⟩ := exists_upper_bound_mul_gwoSurvivalProb μ d hd ha
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  have hq₂_pos : 0 < q₂ := lt_trans (asymptoticSurvivalConst_pos μ ha hd0) hq₂_gt
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont_eps : Tendsto (fun ε : ℝ ↦ d / (1 - ε) ^ 2 - d) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ 2) (𝓝 0) (𝓝 ((1 - 0) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).pow 2
    have h := ((tendsto_const_nhds (x := d)).div h1 (by norm_num)).sub
      (tendsto_const_nhds (x := d))
    simpa using h
  have heps_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), d / (1 - ε) ^ 2 - d < δ / 2 :=
    hcont_eps.eventually (Iio_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at heps_ev
  rcases heps_ev with ⟨η, hη, hη_prop⟩
  let ε : ℝ := min (min (η / 2) ((1 - y) / 2)) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_η : ε < η :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hε_lt_1y : ε < 1 - y :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hε_bound : d / (1 - ε) ^ 2 - d < δ / 2 := by
    refine hη_prop ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt_η
  have hlim_a : Tendsto (fun t : ℕ ↦
      (q₂ / ε) * ((t : ℝ) *
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ))
      atTop (𝓝 0) := by
    simpa using (tendsto_mul_integral_offspring_gt μ d hd hy0).const_mul (q₂ / ε)
  have hlim_b : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)})
      atTop (𝓝 (d / (1 - ε) ^ 2 - d)) := by
    simpa using (tendsto_sq_mul_tail_scaled μ d hd h1ε_pos).sub
      (tendsto_sq_mul_tail_scaled μ d hd zero_lt_one)
  have hev_a : ∀ᶠ t : ℕ in atTop,
      (q₂ / ε) * ((t : ℝ) *
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) < δ / 2 :=
    hlim_a.eventually (Iio_mem_nhds (by linarith))
  have hev_b : ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)} < δ / 2 :=
    hlim_b.eventually (Iio_mem_nhds hε_bound)
  have hev := (eventually_ge_atTop (max 1 (Nat.ceil (1 / ε)))).and (hev_a.and hev_b)
  rw [eventually_atTop] at hev
  rcases hev with ⟨T, hT⟩
  refine ⟨T, fun t ht ↦ ?_⟩
  rcases hT t ht with ⟨ht_ge, ha_lt, hb_lt⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  let F : ℕ × List ℕ → ℝ := fun r ↦
    1 - ∏ j ∈ Finset.range r.2.length,
      gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))
  have hF_bounds : ∀ r, 0 ≤ F r ∧ F r ≤ 1 := fun r ↦ by
    have ⟨h0, h1⟩ := gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r
    exact ⟨by linarith, by linarith⟩
  have hF_int : Integrable F μ :=
    integrable_one_sub_gwoShiftedMultiPGF_prod μ tShift zVec hz0 hz1 (t : ℝ)
  let A : Set (ℕ × List ℕ) :=
    {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ) * (1 - ε)}
  let B : Set (ℕ × List ℕ) :=
    {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}
  have hAB_union : {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} = A ∪ B := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hmid : (r.1 : ℝ) ≤ (t : ℝ) * (1 - ε)
      · exact Or.inl ⟨h1, hmid⟩
      · exact Or.inr ⟨not_le.mp hmid, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (mul_le_of_le_one_right ht_pos.le (by linarith))⟩
      · exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) h1, h2⟩
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun r hA hB ↦ not_lt.mpr hA.2 hB.1
  have hsplit : (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
      F r ∂μ) = (∫ r in A, F r ∂μ) + (∫ r in B, F r ∂μ) := by
    rw [hAB_union, setIntegral_union hAB_disj MeasurableSet.of_discrete
      hF_int.integrableOn hF_int.integrableOn]
  have hnn : 0 ≤ (t : ℝ) ^ 2 *
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}, F r ∂μ :=
    mul_nonneg (sq_nonneg (t : ℝ)) (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦
      (hF_bounds r).1)
  have hA_le : (∫ r in A, F r ∂μ) ≤
      (q₂ / ((t : ℝ) * ε)) *
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ := by
    have hA_sub : A ⊆ {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} := fun r hr ↦ hr.1
    have hstep1 : (∫ r in A, F r ∂μ) ≤
        ∫ r in A, ((q₂ / ((t : ℝ) * ε)) * (r.2.length : ℝ)) ∂μ := by
      refine setIntegral_mono_ae_restrict hF_int.integrableOn
        ((integrable_offspring μ).const_mul _).integrableOn ?_
      refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
        (IsGWOLifeLaw.ae_orderedBirthLife.mono fun r hr hrA ↦ ?_)
      have hsum_le : F r ≤ ∑ j ∈ Finset.range r.2.length,
          gwoShiftedMultiQ μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ)) := by
        have h1 := one_sub_prod_le_sum_one_sub (Finset.range r.2.length)
          (fun j ↦ gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ)))
          (fun _ _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_nonneg μ k _ hz0)
          (fun _ _ ↦ by rw [gwoShiftedMultiPGF_def]; exact gwoMultiPGF_le_one μ k _ hz0 hz1)
        refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        linarith [gwoShiftedMultiPGF_add_gwoShiftedMultiQ μ k tShift zVec
          ((t : ℝ) - (r.2.getD j 0 : ℝ))]
      refine hsum_le.trans ?_
      have hterm : ∀ j ∈ Finset.range r.2.length,
          gwoShiftedMultiQ μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ)) ≤
            q₂ / ((t : ℝ) * ε) := fun j hj ↦ by
        have hj' : j < r.2.length := Finset.mem_range.mp hj
        have hmem : r.2.getD j 0 ∈ r.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        have hτ_le_L : r.2.getD j 0 ≤ r.1 := (((isOrderedBirthLife_iff r).mp hr).2.2 _ hmem).2
        have hτ_le : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * (1 - ε) :=
          (Nat.cast_le.mpr hτ_le_L).trans hrA.2
        have hsub_ge : (t : ℝ) * ε ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
        have hτ_le_t : r.2.getD j 0 ≤ t := by
          exact_mod_cast (hτ_le.trans (mul_le_of_le_one_right ht_pos.le (by linarith)))
        have hcast : (t : ℝ) - (r.2.getD j 0 : ℝ) = ((t - r.2.getD j 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hτ_le_t]
        have hsub_pos : 0 < ((t - r.2.getD j 0 : ℕ) : ℝ) := by
          rw [← hcast]; exact lt_of_lt_of_le (mul_pos ht_pos hε_pos) hsub_ge
        calc gwoShiftedMultiQ μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))
            = gwoShiftedMultiQ μ k tShift zVec ((t - r.2.getD j 0 : ℕ) : ℝ) := by rw [hcast]
          _ ≤ gwoSurvivalProb μ (t - r.2.getD j 0) :=
              gwoShiftedMultiQ_le_gwoSurvivalProb μ k tShift htShift hz0 hz1 _
          _ ≤ q₂ / ((t - r.2.getD j 0 : ℕ) : ℝ) :=
              (le_div_iff₀ hsub_pos).mpr (by rw [mul_comm]; exact hq₂ _)
          _ ≤ q₂ / ((t : ℝ) * ε) := by
              rw [← hcast]
              exact div_le_div_of_nonneg_left hq₂_pos.le (mul_pos ht_pos hε_pos) hsub_ge
      calc ∑ j ∈ Finset.range r.2.length,
            gwoShiftedMultiQ μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))
          ≤ ∑ _j ∈ Finset.range r.2.length, (q₂ / ((t : ℝ) * ε)) := Finset.sum_le_sum hterm
        _ = (q₂ / ((t : ℝ) * ε)) * (r.2.length : ℝ) := by
            simp [mul_comm]
    refine hstep1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_set (integrable_offspring μ).integrableOn
      (Eventually.of_forall fun r ↦ Nat.cast_nonneg _) hA_sub.eventuallySubset
  have hB_le : (∫ r in B, F r ∂μ) ≤
      μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
        μ.real {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)} := by
    have h1 : (∫ r in B, F r ∂μ) ≤ ∫ _r in B, (1 : ℝ) ∂μ :=
      setIntegral_mono hF_int.integrableOn (integrable_const 1).integrableOn
        fun r ↦ (hF_bounds r).2
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have hB_eq : B = {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} \
        {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)} := by
      ext r; simp [B, not_lt]
    have hsub : {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)} ⊆
        {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} := fun r hr ↦
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) hr
    have hmeas_B : μ.real B =
        μ.real {r : ℕ × List ℕ | (t : ℝ) * (1 - ε) < (r.1 : ℝ)} -
          μ.real {r : ℕ × List ℕ | (t : ℝ) * 1 < (r.1 : ℝ)} := by
      rw [hB_eq, measureReal_sdiff (μ := μ) hsub MeasurableSet.of_discrete]
    exact h1.trans_eq hmeas_B
  have ht2A : (t : ℝ) ^ 2 * (∫ r in A, F r ∂μ) < δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hA_le (sq_nonneg (t : ℝ))
    have halg : (t : ℝ) ^ 2 * ((q₂ / ((t : ℝ) * ε)) *
        ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) =
        (q₂ / ε) * ((t : ℝ) *
          ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ) := by
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      field_simp
    linarith
  have ht2B : (t : ℝ) ^ 2 * (∫ r in B, F r ∂μ) < δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hB_le (sq_nonneg (t : ℝ))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  change (t : ℝ) ^ 2 * (∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)},
    F r ∂μ) < δ
  rw [hsplit, mul_add]
  linarith

/-- Multi-time remainder asymptotic $t^2 D_k(t y, t) \to 0$ when $d = 0$ (Section 4.1). -/
theorem tendsto_sq_mul_gwoDk (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (hk : 0 < k) (tShift zVec : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) (ht_mono : Monotone tShift)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1)
    {hk_const y : ℝ} (hhk : 0 ≤ hk_const) (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * gwoDk μ k tShift zVec hk_const ((t : ℝ) * y) (t : ℝ))
      atTop (𝓝 0) := by
  have htShift : ∀ i : Fin k, 0 ≤ tShift i := fun i ↦ by
    have := ht_mono (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, hk⟩ : Fin k) ≤ i)
    linarith
  have hT1 := tendsto_sq_mul_gwoDk_term1 μ 0 hd ha tShift zVec htShift hz0 hz1 hy0 hy1
  have hT2 := tendsto_sq_mul_gwoDk_term2 μ hhk hy0
  have hT3 : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)}) atTop (𝓝 0) := by
      simpa using tendsto_sq_mul_tail_shifted μ 0 hd 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
    · refine mul_nonneg (sq_nonneg (t : ℝ)) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (Finset.prod_nonneg fun m _ ↦ hz0 m)
        (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ ?_))
      linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).2]
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (t : ℝ))
      have htel := tail_sub_sum_gwoLifespanInterval μ hk (fun m ↦ (t : ℝ) + tShift m)
        (fun _ ↦ (1 : ℝ)) (fun _ _ hij ↦ by dsimp only; linarith [ht_mono hij])
      simp only [ht0, add_zero, Finset.prod_const_one, one_mul, sub_self, zero_mul,
        Finset.sum_const_zero] at htel
      have hsum_eq : (∑ i : Fin k, μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i)) =
          μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} := by linarith
      rw [← hsum_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hprod_le : (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) ≤ 1 :=
        (prod_mem_Icc_real _ zVec (fun m _ ↦ hz0 m) (fun m _ ↦ hz1 m)).2
      have hprod_nn : 0 ≤ ∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m :=
        Finset.prod_nonneg fun m _ ↦ hz0 m
      have hint_nn : 0 ≤ ∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ :=
        setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ by
          linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).2]
      have hint_le : (∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ) ≤
          μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i) := by
        calc _ ≤ ∫ _r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i, (1 : ℝ) ∂μ :=
              setIntegral_mono
                (integrable_one_sub_gwoShiftedMultiPGF_prod μ tShift zVec hz0 hz1
                  (t : ℝ)).integrableOn
                (integrable_const 1).integrableOn fun r ↦ by
                  linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).1]
          _ = μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i) := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
      exact (mul_le_of_le_one_left hint_nn hprod_le).trans hint_le
  have hsum := (hT1.add hT2).add hT3
  simp only [add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [gwoDk_def]; ring

/-- Multi-time remainder asymptotic $t^2 D_k(t y, t) \to 0$ for any Sevastyanov life law at
arbitrary tail index $d \ge 0$ (including $k = 1, \bar t = 0$). -/
theorem tendsto_sq_mul_gwoDk_of_isSevastyanovLaw (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hSev : IsSevastyanovLaw μ)
    (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (hk : 0 < k) (tShift zVec : Fin k → ℝ)
    (ht0 : tShift ⟨0, hk⟩ = 0) (ht_mono : Monotone tShift)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1)
    {hk_const y : ℝ} (hhk : 0 ≤ hk_const) (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * gwoDk μ k tShift zVec hk_const ((t : ℝ) * y) (t : ℝ))
      atTop (𝓝 0) := by
  have htShift : ∀ i : Fin k, 0 ≤ tShift i := fun i ↦ by
    have := ht_mono (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, hk⟩ : Fin k) ≤ i)
    linarith
  have hT1 := tendsto_sq_mul_gwoDk_term1 μ d hd ha tShift zVec htShift hz0 hz1 hy0 hy1
  have hT2 := tendsto_sq_mul_gwoDk_term2 μ hhk hy0
  have hT3_each : ∀ i : Fin k, Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * ((∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ))
      atTop (𝓝 0) := fun i ↦ by
    by_cases hi : i.val + 1 < k
    · have hupper : Tendsto (fun t : ℕ ↦
          (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) + tShift i < (r.1 : ℝ)} -
            (t : ℝ) ^ 2 *
              μ.real {r : ℕ × List ℕ | (t : ℝ) + tShift ⟨i.val + 1, hi⟩ < (r.1 : ℝ)})
          atTop (𝓝 0) := by
        simpa using (tendsto_sq_mul_tail_shifted μ d hd (tShift i)).sub
          (tendsto_sq_mul_tail_shifted μ d hd (tShift ⟨i.val + 1, hi⟩))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
      · refine mul_nonneg (sq_nonneg (t : ℝ)) (mul_nonneg
          (Finset.prod_nonneg fun m _ ↦ hz0 m)
          (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ ?_))
        linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).2]
      · have hprod_le : (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) ≤ 1 :=
          (prod_mem_Icc_real _ zVec (fun m _ ↦ hz0 m) (fun m _ ↦ hz1 m)).2
        have hint_nn : 0 ≤ ∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
            (1 - ∏ j ∈ Finset.range r.2.length,
              gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ :=
          setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ by
            linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).2]
        have hint_le : (∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
            (1 - ∏ j ∈ Finset.range r.2.length,
              gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ) ≤
            μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i) := by
          calc _ ≤ ∫ _r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i, (1 : ℝ) ∂μ :=
                setIntegral_mono
                  (integrable_one_sub_gwoShiftedMultiPGF_prod μ tShift zVec hz0 hz1
                    (t : ℝ)).integrableOn
                  (integrable_const 1).integrableOn fun r ↦ by
                    linarith [(gwoShiftedMultiPGF_prod_mem_Icc μ tShift zVec hz0 hz1 (t : ℝ) r).1]
            _ = μ.real (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i) := by
                rw [setIntegral_const, smul_eq_mul, mul_one]
        have hmeas := measureReal_gwoLifespanInterval μ (fun m ↦ (t : ℝ) + tShift m)
          (fun _ _ hab ↦ by dsimp only; linarith [ht_mono hab]) i
        simp only [hi, ↓reduceDIte] at hmeas
        have hle := (mul_le_of_le_one_left hint_nn hprod_le).trans hint_le
        rw [hmeas] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (t : ℝ))
        linarith
    · refine tendsto_const_nhds.congr fun t ↦ ?_
      have hint0 : (∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ) = 0 := by
        have hae : ∀ᵐ r ∂(μ.restrict (gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i)),
            (1 - ∏ j ∈ Finset.range r.2.length,
              gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) = 0 := by
          refine (ae_restrict_iff' MeasurableSet.of_discrete).mpr
            (((isSevastyanovLaw_iff μ).mp hSev).2.mono fun r hr hrI ↦ ?_)
          rw [gwoLifespanInterval_def] at hrI
          simp only [hi, ↓reduceDIte, Set.mem_ofPred_eq] at hrI
          have hprod1 : (∏ j ∈ Finset.range r.2.length,
              gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            have hj' : j < r.2.length := Finset.mem_range.mp hj
            have hmem : r.2.getD j 0 ∈ r.2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
              exact List.getElem_mem hj'
            have hτ : r.2.getD j 0 = r.1 := hr _ hmem
            rw [gwoShiftedMultiPGF_def, gwoMultiPGF_def]
            have hpt : ∀ ω : List ℕ → ℕ × List ℕ,
                (∏ m : Fin k, zVec m ^ gwoPopReal ω ((t : ℝ) - (r.2.getD j 0 : ℝ) + tShift m)) =
                  1 := fun ω ↦ by
              refine Finset.prod_eq_one fun m _ ↦ ?_
              have hmi : m ≤ i := Fin.le_def.mpr (by have := m.isLt; omega)
              have hneg : (t : ℝ) - (r.2.getD j 0 : ℝ) + tShift m < 0 := by
                have hle := ht_mono hmi
                rw [hτ]; linarith
              rw [gwoPopReal_of_lt_zero ω hneg, pow_zero]
            simp_rw [hpt]
            simp
          linarith
        rw [integral_congr_ae hae, integral_zero]
      rw [hint0, mul_zero, mul_zero]
  have hT3 : Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * ∑ i : Fin k, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
        ∫ r in gwoLifespanInterval k (fun m ↦ (t : ℝ) + tShift m) i,
          (1 - ∏ j ∈ Finset.range r.2.length,
            gwoShiftedMultiPGF μ k tShift zVec ((t : ℝ) - (r.2.getD j 0 : ℝ))) ∂μ)
      atTop (𝓝 0) := by
    have hsum := tendsto_finset_sum_atTop' Finset.univ _ _ fun i _ ↦ hT3_each i
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun t ↦ by rw [Finset.mul_sum]
  have hsum := (hT1.add hT2).add hT3
  simp only [add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [gwoDk_def]; ring

/-! ### 3. Explicit $d > 0, k = 2$ Counterexample on `heavyTailCriticalGWOLaw` -/

/-- For $\bar y = (1, 2)$ and $\bar z = (1/2, 0)$, the multi-time weight is
$g_2(\bar y, \bar z) = 5 / 8$. -/
theorem gwoGk_heavyTail_example :
    gwoGk 2 ![1, 2] ![1 / 2, 0] = 5 / 8 := by
  rw [gwoGk_def, Fin.sum_univ_two]
  have h0 : Finset.filter (· < (0 : Fin 2)) Finset.univ = ∅ := by
    ext m; fin_cases m <;> simp
  have h1 : Finset.filter (· < (1 : Fin 2)) Finset.univ = {(0 : Fin 2)} := by
    ext m; fin_cases m <;> simp
  rw [h0, h1]
  norm_num

/-- On `heavyTailCriticalGWOLaw` ($d = 1, a = 1, b = 1/2, c = 2$) with $\bar y = (1, 2)$ and
$\bar z = (1/2, 0)$, the claimed Section 4.1 limit constant is $h_2 = 5 / 2$. -/
theorem gwoHk_heavyTail_example :
    gwoHk heavyTailCriticalGWOLaw 1 2 ![1, 2] ![1 / 2, 0] = 5 / 2 := by
  rw [gwoHk_eq_quad_root heavyTailCriticalGWOLaw
      hasFiniteGenerationLength_heavyTailCriticalGWOLaw 1,
    meanGenerationLength_heavyTailCriticalGWOLaw, offspringHalfVar_heavyTailCriticalGWOLaw,
    gwoGk_heavyTail_example]
  have hrad : (1 : ℝ) ^ 2 + 4 * (1 / 2) * 1 * (5 / 8) = (3 / 2 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

private lemma heavyTailCriticalGWOLaw_real_fst (S : ℕ → Prop) :
    heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | S r.1} =
      heavyTailLifespanMeasure.real {L : ℕ | S L} := by
  have hmeas : heavyTailCriticalGWOLaw {r : ℕ × List ℕ | S r.1} =
      heavyTailLifespanMeasure {L : ℕ | S L} := by
    rw [heavyTailCriticalGWOLaw_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have hpre0 : (fun L : ℕ ↦ (L, ([] : List ℕ))) ⁻¹' {r : ℕ × List ℕ | S r.1} =
        {L : ℕ | S L} := rfl
    have hpre2 : (fun L : ℕ ↦ (L, [1, 1])) ⁻¹' {r : ℕ × List ℕ | S r.1} =
        {L : ℕ | S L} := rfl
    rw [hpre0, hpre2, ← add_mul,
      show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by simp [ENNReal.inv_two_add_inv_two], one_mul]
  rw [Measure.real, Measure.real, hmeas]

private lemma setIntegral_snd_heavyTailCriticalGWOLaw (S : ℕ → Prop) (g : List ℕ → ℝ) :
    (∫ r in {r : ℕ × List ℕ | S r.1}, g r.2 ∂heavyTailCriticalGWOLaw) =
      ((g [] + g [1, 1]) / 2) * heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | S r.1} := by
  rw [← integral_indicator MeasurableSet.of_discrete]
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hint_map : ∀ l : List ℕ,
      Integrable ({r : ℕ × List ℕ | S r.1}.indicator (fun r ↦ g r.2))
        ((1 / 2 : ℝ≥0∞) • Measure.map (fun L : ℕ ↦ (L, l)) heavyTailLifespanMeasure) := fun l ↦ by
    refine ((integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr ?_).smul_measure hhalf_ne
    have hcomp : ({r : ℕ × List ℕ | S r.1}.indicator (fun r ↦ g r.2) ∘
        fun L : ℕ ↦ (L, l)) = {L : ℕ | S L}.indicator (fun _ ↦ g l) := by
      ext L; dsimp only [Function.comp_apply]; by_cases hL : S L <;> simp [hL]
    rw [hcomp]
    exact (integrable_const (g l)).indicator MeasurableSet.of_discrete
  have heval_map : ∀ l : List ℕ,
      (∫ r, {r : ℕ × List ℕ | S r.1}.indicator (fun r ↦ g r.2) r
        ∂Measure.map (fun L : ℕ ↦ (L, l)) heavyTailLifespanMeasure) =
        heavyTailLifespanMeasure.real {L : ℕ | S L} * g l := fun l ↦ by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    have hcomp : (fun L : ℕ ↦ {r : ℕ × List ℕ | S r.1}.indicator (fun r ↦ g r.2) (L, l)) =
        {L : ℕ | S L}.indicator (fun _ ↦ g l) := by
      ext L; by_cases hL : S L <;> simp [hL]
    rw [hcomp, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul]
  rw [heavyTailCriticalGWOLaw_def, integral_add_measure (hint_map []) (hint_map [1, 1]),
    integral_smul_measure, integral_smul_measure, heval_map [], heval_map [1, 1],
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by simp, smul_eq_mul, smul_eq_mul,
    ← heavyTailCriticalGWOLaw_def, heavyTailCriticalGWOLaw_real_fst S]
  ring

private lemma heavyTailCriticalGWOLaw_tail_real (n : ℕ) :
    heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | (n : ℝ) < (r.1 : ℝ)} =
      1 / ((n + 1 : ℝ) ^ 2) := by
  have hset : {r : ℕ × List ℕ | (n : ℝ) < (r.1 : ℝ)} = {r : ℕ × List ℕ | n < r.1} := by
    ext r; simp [Nat.cast_lt]
  rw [hset, heavyTailCriticalGWOLaw_tail]

/-- Exact one-step recurrence for the two-time PGF of `heavyTailCriticalGWOLaw` at times
$(m, m + t)$ and arguments $(1/2, 0)$ for $m \ge 1$. -/
theorem gwoMultiPGF_heavyTail_two_step {m t : ℕ} (hm : 1 ≤ m) :
    gwoMultiPGF heavyTailCriticalGWOLaw 2 ![(m : ℝ), (m + t : ℝ)] ![1 / 2, 0] =
      (1 - (1 / 2) / ((m + 1 : ℝ) ^ 2) - (1 / 2) / ((m + t + 1 : ℝ) ^ 2)) *
        ((1 + (gwoMultiPGF heavyTailCriticalGWOLaw 2
          ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] ![1 / 2, 0]) ^ 2) / 2) := by
  let tVec : Fin 2 → ℝ := ![(m : ℝ), (m + t : ℝ)]
  let zVec : Fin 2 → ℝ := ![1 / 2, 0]
  have ht0 : ∀ i : Fin 2, 0 ≤ tVec i := fun i ↦ by
    fin_cases i <;> dsimp [tVec] <;> positivity
  have ht_mono : Monotone tVec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [tVec]
  have hz0 : ∀ i : Fin 2, 0 ≤ zVec i := fun i ↦ by fin_cases i <;> norm_num [zVec]
  have hz1 : ∀ i : Fin 2, zVec i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [zVec]
  have hapes := gwoMultiPGF_eq_apes heavyTailCriticalGWOLaw (by omega : 0 < 2)
    tVec zVec ht0 ht_mono hz0 hz1
  let p : ℝ := gwoMultiPGF heavyTailCriticalGWOLaw 2
    ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] zVec
  let g : List ℕ → ℝ := fun l ↦
    ∏ j ∈ Finset.range l.length,
      gwoMultiPGF heavyTailCriticalGWOLaw 2 (fun i ↦ tVec i - (l.getD j 0 : ℝ)) zVec
  have hg_nil : g [] = 1 := by simp [g]
  have hg_two : g [1, 1] = p ^ 2 := by
    have hshift : (fun i : Fin 2 ↦ tVec i - ((1 : ℕ) : ℝ)) =
        ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] := by
      ext i; fin_cases i <;> simp [tVec, Nat.cast_sub hm]; ring
    dsimp only [g]
    rw [List.length_cons, List.length_cons, List.length_nil, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    simp only [List.getD_cons_zero, List.getD_cons_succ, hshift]
    dsimp only [p]; ring
  have hInt_fst : ∀ S : ℕ → Prop,
      (∫ r in {r : ℕ × List ℕ | S r.1}, g r.2 ∂heavyTailCriticalGWOLaw) =
        ((1 + p ^ 2) / 2) * heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | S r.1} := fun S ↦ by
    rw [setIntegral_snd_heavyTailCriticalGWOLaw S g, hg_nil, hg_two]
  have hTrunc : gwoTruncExpect heavyTailCriticalGWOLaw (tVec ⟨0, by omega⟩)
      (fun r ↦ g r.2) =
      ((1 + p ^ 2) / 2) * (1 - 1 / ((m + 1 : ℝ) ^ 2)) := by
    rw [gwoTruncExpect_def]
    have hset : {r : ℕ × List ℕ | (r.1 : ℝ) ≤ tVec ⟨0, by omega⟩} =
        {r : ℕ × List ℕ | r.1 ≤ m} := by
      ext r; simp [tVec]
    rw [hset, hInt_fst (fun L ↦ L ≤ m)]
    have hcompl : {r : ℕ × List ℕ | r.1 ≤ m} = {r : ℕ × List ℕ | m < r.1}ᶜ := by
      ext r; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, heavyTailCriticalGWOLaw_tail]
  have h01 : (⟨(0 : Fin 2).val + 1, by simp⟩ : Fin 2) = 1 := rfl
  have hI0_set : gwoLifespanInterval 2 tVec 0 =
      {r : ℕ × List ℕ | m < r.1 ∧ r.1 ≤ m + t} := by
    rw [gwoLifespanInterval_def]
    have hlt : (0 : Fin 2).val + 1 < 2 := by simp
    simp only [hlt, ↓reduceDIte, h01]
    ext r
    simp only [Set.mem_ofPred_eq, tVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_lt]
    have hle : (r.1 : ℝ) ≤ (m : ℝ) + (t : ℝ) ↔ r.1 ≤ m + t := by exact_mod_cast Iff.rfl
    rw [hle]
  have hI0_meas : heavyTailCriticalGWOLaw.real (gwoLifespanInterval 2 tVec 0) =
      1 / ((m + 1 : ℝ) ^ 2) - 1 / ((m + t + 1 : ℝ) ^ 2) := by
    rw [measureReal_gwoLifespanInterval heavyTailCriticalGWOLaw tVec ht_mono 0]
    have hlt : (0 : Fin 2).val + 1 < 2 := by simp
    simp only [hlt, ↓reduceDIte, h01, tVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hset1 : {r : ℕ × List ℕ | (m : ℝ) + (t : ℝ) < (r.1 : ℝ)} =
        {r : ℕ × List ℕ | ((m + t : ℕ) : ℝ) < (r.1 : ℝ)} := by
      ext r; simp
    rw [heavyTailCriticalGWOLaw_tail_real m, hset1, heavyTailCriticalGWOLaw_tail_real (m + t)]
    push_cast; rfl
  have hF0 : Finset.filter (· ≤ (0 : Fin 2)) Finset.univ = {(0 : Fin 2)} := by
    ext i; fin_cases i <;> simp
  have hF1 : Finset.filter (· ≤ (1 : Fin 2)) Finset.univ = Finset.univ := by
    ext i; fin_cases i <;> simp
  have hP0 : (∏ i ∈ Finset.filter (· ≤ (0 : Fin 2)) Finset.univ, zVec i) = 1 / 2 := by
    rw [hF0]; simp [zVec]
  have hP1 : (∏ i ∈ Finset.filter (· ≤ (1 : Fin 2)) Finset.univ, zVec i) = 0 := by
    rw [hF1, Fin.prod_univ_two]; simp [zVec]
  have hI0_sub : (∫ r in gwoLifespanInterval 2 tVec 0, (1 - g r.2) ∂heavyTailCriticalGWOLaw) =
      heavyTailCriticalGWOLaw.real (gwoLifespanInterval 2 tVec 0) -
        ((1 + p ^ 2) / 2) * heavyTailCriticalGWOLaw.real (gwoLifespanInterval 2 tVec 0) := by
    have hg_int : Integrable (fun r : ℕ × List ℕ ↦ g r.2) heavyTailCriticalGWOLaw := by
      refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      have ⟨h0, h1⟩ := prod_mem_Icc_real (Finset.range r.2.length)
        (fun j ↦ gwoMultiPGF heavyTailCriticalGWOLaw 2 (fun i ↦ tVec i - (r.2.getD j 0 : ℝ)) zVec)
        (fun _ _ ↦ gwoMultiPGF_nonneg heavyTailCriticalGWOLaw 2 _ hz0)
        (fun _ _ ↦ gwoMultiPGF_le_one heavyTailCriticalGWOLaw 2 _ hz0 hz1)
      rw [Real.norm_of_nonneg h0]; exact h1
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hg_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, hI0_set,
      hInt_fst (fun L ↦ m < L ∧ L ≤ m + t), ← hI0_set]
  change gwoMultiPGF heavyTailCriticalGWOLaw 2 tVec zVec = _
  rw [hapes]
  change gwoTruncExpect heavyTailCriticalGWOLaw (tVec ⟨0, by omega⟩) (fun r ↦ g r.2) +
    (∑ i : Fin 2, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
      heavyTailCriticalGWOLaw.real (gwoLifespanInterval 2 tVec i)) -
    (∑ i : Fin 2, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, zVec m) *
      ∫ r in gwoLifespanInterval 2 tVec i, (1 - g r.2) ∂heavyTailCriticalGWOLaw) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hP0, hP1, zero_mul, zero_mul, add_zero, add_zero,
    hTrunc, hI0_sub, hI0_meas]
  dsimp only [p, zVec]
  ring

/-- One-step quadratic upper inequality for the two-time complementary PGF $q(m, t)$ on
`heavyTailCriticalGWOLaw` for $m \ge 1$. -/
theorem gwoMultiQ_heavyTail_two_le_step {m t : ℕ} (hm : 1 ≤ m) :
    gwoMultiQ heavyTailCriticalGWOLaw 2 ![(m : ℝ), (m + t : ℝ)] ![1 / 2, 0] ≤
      gwoMultiQ heavyTailCriticalGWOLaw 2
        ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] ![1 / 2, 0] -
      (1 / 2) * (gwoMultiQ heavyTailCriticalGWOLaw 2
        ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] ![1 / 2, 0]) ^ 2 +
      (1 / 2) / ((m + 1 : ℝ) ^ 2) + (1 / 2) / ((m + t + 1 : ℝ) ^ 2) := by
  have hz0 : ∀ i : Fin 2, 0 ≤ (![1 / 2, 0] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hz1 : ∀ i : Fin 2, (![1 / 2, 0] : Fin 2 → ℝ) i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num
  set q₀ := gwoMultiQ heavyTailCriticalGWOLaw 2
    ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] ![1 / 2, 0]
  set p₀ := gwoMultiPGF heavyTailCriticalGWOLaw 2
    ![((m - 1 : ℕ) : ℝ), ((m - 1 : ℕ) + t : ℝ)] ![1 / 2, 0]
  have hpq : p₀ = 1 - q₀ := by dsimp only [q₀, p₀]; rw [gwoMultiQ_def]; ring
  have hq0_nn : 0 ≤ q₀ := gwoMultiQ_nonneg heavyTailCriticalGWOLaw 2 _ hz0 hz1
  have hq0_le1 : q₀ ≤ 1 := gwoMultiQ_le_one heavyTailCriticalGWOLaw 2 _ hz0
  set α : ℝ := (1 / 2) / ((m + 1 : ℝ) ^ 2) + (1 / 2) / ((m + t + 1 : ℝ) ^ 2)
  have hα_nn : 0 ≤ α := by positivity
  have hx_nn : 0 ≤ q₀ - (1 / 2) * q₀ ^ 2 := by nlinarith
  rw [gwoMultiQ_def, gwoMultiPGF_heavyTail_two_step hm]
  have hid : 1 - (1 - (1 / 2) / ((m + 1 : ℝ) ^ 2) - (1 / 2) / ((m + t + 1 : ℝ) ^ 2)) *
      ((1 + p₀ ^ 2) / 2) =
      q₀ - (1 / 2) * q₀ ^ 2 + (1 / 2) / ((m + 1 : ℝ) ^ 2) + (1 / 2) / ((m + t + 1 : ℝ) ^ 2) -
        α * (q₀ - (1 / 2) * q₀ ^ 2) := by
    rw [hpq]; dsimp only [α]; ring
  have hαx : 0 ≤ α * (q₀ - (1 / 2) * q₀ ^ 2) := mul_nonneg hα_nn hx_nn
  change 1 - (1 - (1 / 2) / ((m + 1 : ℝ) ^ 2) - (1 / 2) / ((m + t + 1 : ℝ) ^ 2)) *
    ((1 + p₀ ^ 2) / 2) ≤
    q₀ - (1 / 2) * q₀ ^ 2 + (1 / 2) / ((m + 1 : ℝ) ^ 2) + (1 / 2) / ((m + t + 1 : ℝ) ^ 2)
  linarith

/-- Explicit rational barrier function
$B(m, t) := \frac{121 / 50}{m + 1} + \frac{13 / 100}{m + t + 1}$ certifying the strict upper
bound on $t Q_2(t \bar y, \bar z)$ for `heavyTailCriticalGWOLaw`. -/
def heavyTailBarrier (m t : ℕ) : ℝ :=
  (121 / 50 : ℝ) / ((m : ℝ) + 1) + (13 / 100 : ℝ) / ((m : ℝ) + (t : ℝ) + 1)

/-- Definitional unfolding of `heavyTailBarrier`. -/
theorem heavyTailBarrier_def (m t : ℕ) :
    heavyTailBarrier m t =
      (121 / 50 : ℝ) / ((m : ℝ) + 1) + (13 / 100 : ℝ) / ((m : ℝ) + (t : ℝ) + 1) := by rfl

private lemma heavyTailBarrier_le_one {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    heavyTailBarrier m t ≤ 1 := by
  rw [heavyTailBarrier_def]
  have hm1 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have hmt1 : (3 : ℝ) ≤ (m : ℝ) + (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have h1 : (121 / 50 : ℝ) / ((m : ℝ) + 1) ≤ (121 / 50 : ℝ) / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm1
  have h2 : (13 / 100 : ℝ) / ((m : ℝ) + (t : ℝ) + 1) ≤ (13 / 100 : ℝ) / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmt1
  linarith

private lemma heavyTailBarrier_step_le {m t : ℕ} (hmt : m + 1 ≤ t) :
    heavyTailBarrier m t - (1 / 2) * (heavyTailBarrier m t) ^ 2 +
        (1 / 2) / ((m + 2 : ℝ) ^ 2) + (1 / 2) / ((m + t + 2 : ℝ) ^ 2) ≤
      heavyTailBarrier (m + 1) t := by
  set u : ℝ := (m : ℝ) + 1
  set v : ℝ := (m : ℝ) + (t : ℝ) + 1
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have h2u_le_v : 2 * u ≤ v := by
    have : (m : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hmt
    dsimp only [u, v]; linarith
  have hBm : heavyTailBarrier m t = (121 / 50 : ℝ) / u + (13 / 100 : ℝ) / v := by
    rw [heavyTailBarrier_def]
  have hBm1 : heavyTailBarrier (m + 1) t =
      (121 / 50 : ℝ) / (u + 1) + (13 / 100 : ℝ) / (v + 1) := by
    rw [heavyTailBarrier_def]; push_cast; dsimp only [u, v]; ring_nf
  have hm2 : (m + 2 : ℝ) = u + 1 := by dsimp only [u]; ring
  have hmt2 : (m + t + 2 : ℝ) = v + 1 := by dsimp only [v]; ring
  rw [hBm, hBm1, hm2, hmt2]
  have hdiff_u : (121 / 50 : ℝ) / u - (121 / 50 : ℝ) / (u + 1) ≤ (121 / 50 : ℝ) / u ^ 2 := by
    have hid : (121 / 50 : ℝ) / u - (121 / 50 : ℝ) / (u + 1) =
        (121 / 50 : ℝ) / (u * (u + 1)) := by field_simp; ring
    rw [hid]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hu) (by nlinarith)
  have hsq_u : (1 / 2 : ℝ) / (u + 1) ^ 2 ≤ (1 / 2 : ℝ) / u ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hu) (by nlinarith)
  have hdiff_v : (13 / 100 : ℝ) / v - (13 / 100 : ℝ) / (v + 1) ≤ (13 / 100 : ℝ) / v ^ 2 := by
    have hid : (13 / 100 : ℝ) / v - (13 / 100 : ℝ) / (v + 1) =
        (13 / 100 : ℝ) / (v * (v + 1)) := by field_simp; ring
    rw [hid]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv) (by nlinarith)
  have hsq_v : (1 / 2 : ℝ) / (v + 1) ^ 2 ≤ (1 / 2 : ℝ) / v ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv) (by nlinarith)
  have huv : 2 / v ^ 2 ≤ 1 / (u * v) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hv) (mul_pos hu hv)]
    nlinarith
  have hquad : (1 / 2 : ℝ) * ((121 / 50 : ℝ) / u + (13 / 100 : ℝ) / v) ^ 2 =
      ((121 / 50 : ℝ) ^ 2 / 2) / u ^ 2 +
      ((121 / 50 : ℝ) * (13 / 100 : ℝ)) * (1 / (u * v)) +
      ((13 / 100 : ℝ) ^ 2 / 2) / v ^ 2 := by field_simp; ring
  have hcoeff_u : ((121 / 50 : ℝ) + 1 / 2) / u ^ 2 ≤ ((121 / 50 : ℝ) ^ 2 / 2) / u ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg u)
  have hcoeff_v : ((13 / 100 : ℝ) + 1 / 2) / v ^ 2 ≤
      ((121 / 50 : ℝ) * (13 / 100 : ℝ)) * (2 / v ^ 2) + ((13 / 100 : ℝ) ^ 2 / 2) / v ^ 2 := by
    have hid : ((121 / 50 : ℝ) * (13 / 100 : ℝ)) * (2 / v ^ 2) +
        ((13 / 100 : ℝ) ^ 2 / 2) / v ^ 2 =
        (2 * (121 / 50 : ℝ) * (13 / 100 : ℝ) + (13 / 100 : ℝ) ^ 2 / 2) / v ^ 2 := by ring
    rw [hid]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg v)
  have hcross : ((121 / 50 : ℝ) * (13 / 100 : ℝ)) * (2 / v ^ 2) ≤
      ((121 / 50 : ℝ) * (13 / 100 : ℝ)) * (1 / (u * v)) :=
    mul_le_mul_of_nonneg_left huv (by norm_num)
  have hadd_u : (121 / 50 : ℝ) / u ^ 2 + (1 / 2 : ℝ) / u ^ 2 =
      ((121 / 50 : ℝ) + 1 / 2) / u ^ 2 := by ring
  have hadd_v : (13 / 100 : ℝ) / v ^ 2 + (1 / 2 : ℝ) / v ^ 2 =
      ((13 / 100 : ℝ) + 1 / 2) / v ^ 2 := by ring
  linarith

private lemma quad_step_mono {x y : ℝ} (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x - (1 / 2) * x ^ 2 ≤ y - (1 / 2) * y ^ 2 := by
  nlinarith

private lemma gwoMultiQ_heavyTail_two_le_barrier {m t : ℕ} (hm : 2 ≤ m) (hmt : m ≤ t) :
    gwoMultiQ heavyTailCriticalGWOLaw 2 ![(m : ℝ), (m + t : ℝ)] ![1 / 2, 0] ≤
      heavyTailBarrier m t := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have hz0 : ∀ i : Fin 2, 0 ≤ (![1 / 2, 0] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
      have hq0_le1 : gwoMultiQ heavyTailCriticalGWOLaw 2
          ![((0 : ℕ) : ℝ), ((0 : ℕ) + t : ℝ)] ![1 / 2, 0] ≤ 1 :=
        gwoMultiQ_le_one heavyTailCriticalGWOLaw 2 _ hz0
      have hq1_step := gwoMultiQ_heavyTail_two_le_step (m := 1) (t := t) le_rfl
      have hq1_le : gwoMultiQ heavyTailCriticalGWOLaw 2 ![(1 : ℝ), (1 + t : ℝ)] ![1 / 2, 0] ≤
          21 / 32 := by
        have hq1_le' : gwoMultiQ heavyTailCriticalGWOLaw 2 ![(1 : ℝ), (1 + t : ℝ)] ![1 / 2, 0] ≤
            1 - (1 / 2) * 1 ^ 2 + (1 / 2) / ((1 + 1 : ℝ) ^ 2) +
              (1 / 2) / ((1 + t + 1 : ℝ) ^ 2) := by
          have hm1 := quad_step_mono hq0_le1 le_rfl
          simpa using hq1_step.trans (by linarith)
        have ht2 : (4 : ℝ) ≤ (1 + (t : ℝ) + 1) := by
          have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
          linarith
        have hdiv : (1 / 2 : ℝ) / ((1 + (t : ℝ) + 1) ^ 2) ≤ (1 / 2 : ℝ) / (4 ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      have hq2_step := gwoMultiQ_heavyTail_two_le_step (m := 2) (t := t) (by omega)
      have hq2_le : gwoMultiQ heavyTailCriticalGWOLaw 2 ![(2 : ℝ), (2 + t : ℝ)] ![1 / 2, 0] ≤
          21 / 32 - (1 / 2) * (21 / 32) ^ 2 + (1 / 2) / ((2 + 1 : ℝ) ^ 2) +
            (1 / 2) / ((2 + t + 1 : ℝ) ^ 2) := by
        have hm2 := quad_step_mono hq1_le (by norm_num : (21 / 32 : ℝ) ≤ 1)
        simpa using hq2_step.trans (by linarith)
      have ht3 : (5 : ℝ) ≤ (2 + (t : ℝ) + 1) := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
        linarith
      have hdiv2 : (1 / 2 : ℝ) / ((2 + (t : ℝ) + 1) ^ 2) ≤ (1 / 2 : ℝ) / (5 ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have hB2 : (121 / 150 : ℝ) ≤ heavyTailBarrier 2 t := by
        rw [heavyTailBarrier_def]
        have : 0 ≤ (13 / 100 : ℝ) / ((2 : ℝ) + (t : ℝ) + 1) := by positivity
        norm_num at *
        linarith
      have hcast2 : ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [hcast2]
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hq_ih := ih hk2 (by omega)
      have hB_le1 := heavyTailBarrier_le_one hk2 t
      have hstep := gwoMultiQ_heavyTail_two_le_step (m := k + 1) (t := t) (by omega)
      have hsub : (k + 1 - 1 : ℕ) = k := Nat.add_sub_cancel k 1
      simp only [hsub] at hstep
      have hmono := quad_step_mono hq_ih hB_le1
      have hBstep := heavyTailBarrier_step_le (m := k) (t := t) hmt
      have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      have hcast2 : ((k + 1 : ℕ) : ℝ) + (t : ℝ) + 1 = (k : ℝ) + (t : ℝ) + 2 := by push_cast; ring
      rw [hcast1, hcast2] at hstep
      linarith

/-- Uniform strict upper bound $t Q_2(t, 2t; 1/2, 0) \le 497 / 200 < 5 / 2 = h_2$ for all
$t \ge 2$ on `heavyTailCriticalGWOLaw`. -/
theorem mul_gwoMultiQ_heavyTail_two_le {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) * gwoMultiQ heavyTailCriticalGWOLaw 2 ![(t : ℝ) * 1, (t : ℝ) * 2] ![1 / 2, 0] ≤
      497 / 200 := by
  have hvec : ![(t : ℝ) * 1, (t : ℝ) * 2] = ![(t : ℝ), (t + t : ℝ)] := by
    ext i; fin_cases i <;> simp; ring
  rw [hvec]
  have hbar := gwoMultiQ_heavyTail_two_le_barrier ht le_rfl
  calc (t : ℝ) * gwoMultiQ heavyTailCriticalGWOLaw 2 ![(t : ℝ), (t + t : ℝ)] ![1 / 2, 0]
      ≤ (t : ℝ) * heavyTailBarrier t t :=
        mul_le_mul_of_nonneg_left hbar (Nat.cast_nonneg t)
    _ = (121 / 50 : ℝ) * ((t : ℝ) / ((t : ℝ) + 1)) +
          (13 / 100 : ℝ) * ((t : ℝ) / ((t : ℝ) + (t : ℝ) + 1)) := by
        rw [heavyTailBarrier_def]; ring
    _ ≤ (121 / 50 : ℝ) * 1 + (13 / 100 : ℝ) * (1 / 2) := by
        have h1 : (t : ℝ) / ((t : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have h2 : (t : ℝ) / ((t : ℝ) + (t : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
    _ = 497 / 200 := by norm_num

/-- Unconditional joint standing-hypothesis non-vacuity witness for the heavy-tailed regime
$d > 0$: `heavyTailCriticalGWOLaw` satisfies criticality and positive finite variance (1.1),
lifespan tail index (1.3) with $d = 1 > 0$, and finite mean generation length $a < \infty$. -/
theorem exists_critical_gwo_positive_tail_index :
    ∃ (μ : Measure (ℕ × List ℕ)) (d : ℝ),
      0 < d ∧ IsCriticalGWOLaw μ ∧ HasLifespanTailIndex μ d ∧ HasFiniteGenerationLength μ :=
  ⟨heavyTailCriticalGWOLaw, 1, zero_lt_one, inferInstance,
    hasLifespanTailIndex_heavyTailCriticalGWOLaw,
    hasFiniteGenerationLength_heavyTailCriticalGWOLaw⟩

/-- Counterexample to the unadjusted Section 4.1 limit (4.5) (`\label{dm}`, line 804) for
$d > 0, k = 2$: on `heavyTailCriticalGWOLaw` ($d = 1, a = 1, b = 1/2, c = 2$, satisfying all
standing hypotheses), $t Q_2(t, 2t; 1/2, 0)$ does not converge to $h_2 = 5/2$ as $t \to \infty$. -/
theorem not_tendsto_mul_gwoMultiQ_heavyTailCriticalGWOLaw :
    ¬ Tendsto
      (fun t : ℕ ↦
        (t : ℝ) * gwoMultiQ heavyTailCriticalGWOLaw 2
          (fun i ↦ (t : ℝ) * (![1, 2] i)) ![1 / 2, 0])
      atTop (𝓝 (gwoHk heavyTailCriticalGWOLaw 1 2 ![1, 2] ![1 / 2, 0])) := by
  intro hlim
  rw [gwoHk_heavyTail_example] at hlim
  have hle : (5 / 2 : ℝ) ≤ 497 / 200 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    have hvec : (fun i : Fin 2 ↦ (t : ℝ) * (![1, 2] i)) = ![(t : ℝ) * 1, (t : ℝ) * 2] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    exact mul_gwoMultiQ_heavyTail_two_le ht
  norm_num at hle

/-- Disproof of Section 4.1 ratio limit (4.11) (`\label{love}`, line 904) for $d > 0, k = 2$:
on `heavyTailCriticalGWOLaw` ($d = 1 > 0, a = 1, b = 1/2, c = 2$, satisfying all standing
hypotheses), $Q_2(t, 2t; 1/2, 0) / Q(t)$ does not converge to
$\frac{1 + \sqrt{1 + c g_2}}{1 + \sqrt{1 + c}}$ as $t \to \infty$. -/
theorem not_tendsto_gwoMultiQ_div_gwoSurvivalProb_heavyTailCriticalGWOLaw :
    ¬ Tendsto
      (fun t : ℕ ↦
        gwoMultiQ heavyTailCriticalGWOLaw 2
          (fun i ↦ (t : ℝ) * (![1, 2] i)) ![1 / 2, 0] /
          gwoSurvivalProb heavyTailCriticalGWOLaw t)
      atTop
      (𝓝 ((1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
          gwoGk 2 ![1, 2] ![1 / 2, 0])) /
        (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1)))) := by
  intro hratio
  have hQ : Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoSurvivalProb heavyTailCriticalGWOLaw t)
      atTop (𝓝 (asymptoticSurvivalConst heavyTailCriticalGWOLaw 1)) :=
    tendsto_mul_gwoSurvivalProb heavyTailCriticalGWOLaw 1
      hasLifespanTailIndex_heavyTailCriticalGWOLaw
      hasFiniteGenerationLength_heavyTailCriticalGWOLaw
  have hprod : Tendsto
      (fun t : ℕ ↦
        ((t : ℝ) * gwoSurvivalProb heavyTailCriticalGWOLaw t) *
          (gwoMultiQ heavyTailCriticalGWOLaw 2
            (fun i ↦ (t : ℝ) * (![1, 2] i)) ![1 / 2, 0] /
            gwoSurvivalProb heavyTailCriticalGWOLaw t))
      atTop
      (𝓝 (asymptoticSurvivalConst heavyTailCriticalGWOLaw 1 *
        ((1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
            gwoGk 2 ![1, 2] ![1 / 2, 0])) /
          (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1))))) :=
    hQ.mul hratio
  have hlim_eq :
      asymptoticSurvivalConst heavyTailCriticalGWOLaw 1 *
        ((1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
            gwoGk 2 ![1, 2] ![1 / 2, 0])) /
          (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1))) =
      gwoHk heavyTailCriticalGWOLaw 1 2 ![1, 2] ![1 / 2, 0] := by
    rw [gwoHk_def]; ring
  rw [hlim_eq] at hprod
  have hcongr : Tendsto
      (fun t : ℕ ↦
        (t : ℝ) * gwoMultiQ heavyTailCriticalGWOLaw 2
          (fun i ↦ (t : ℝ) * (![1, 2] i)) ![1 / 2, 0])
      atTop (𝓝 (gwoHk heavyTailCriticalGWOLaw 1 2 ![1, 2] ![1 / 2, 0])) := by
    refine hprod.congr fun t ↦ ?_
    have hpos : gwoSurvivalProb heavyTailCriticalGWOLaw t ≠ 0 :=
      (gwoSurvivalProb_pos heavyTailCriticalGWOLaw t).ne'
    field_simp
  exact not_tendsto_mul_gwoMultiQ_heavyTailCriticalGWOLaw hcongr

/-- Disproof of Theorem 1 (`\label{thL}`, Section 2, lines 179–207) in the heavy-tailed regime
$d > 0$: on `heavyTailCriticalGWOLaw` ($d = 1 > 0, a = 1, b = 1/2, c = 2$, satisfying all standing
hypotheses (1.1), (1.3), and $a < \infty$), for $k = 2, j = 0, \bar y = (1, 2), \bar z = (1/2, 0)$,
the conditioned finite-dimensional PGF $\mathrm{E}(z_1^{Z(ty_1)} z_2^{Z(ty_2)} \mid Z(t) > 0)$ does
not converge to the claimed limiting pure death PGF `pureDeathMultiPGF c 2 0 ![1, 2] ![1/2, 0]`. -/
theorem not_tendsto_gwoCondMultiPGF_heavyTailCriticalGWOLaw :
    ¬ Tendsto
      (fun t : ℕ ↦ gwoCondMultiPGF heavyTailCriticalGWOLaw 2 (t : ℝ) ![1, 2] ![1 / 2, 0])
      atTop
      (𝓝 (pureDeathMultiPGF (gwoCompoundParam heavyTailCriticalGWOLaw 1) 2 0 ![1, 2] ![1 / 2,
        0])) := by
  intro hcond
  have hlim_val :
      pureDeathMultiPGF (gwoCompoundParam heavyTailCriticalGWOLaw 1) 2 0 ![1, 2] ![1 / 2, 0] =
        1 - (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
            gwoGk 2 ![1, 2] ![1 / 2, 0])) /
          (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1)) := by
    rw [pureDeathMultiPGF_def, gwoGk_heavyTail_example, gwoCompoundParam_heavyTailCriticalGWOLaw]
    simp only [Nat.ofNat_pos, ↓reduceDIte, ↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero,
      pureDeathGamma_def, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext m; fin_cases m <;> simp
    have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {(0 : Fin 2)} := by
      ext m; fin_cases m <;> simp
    rw [h0, h1]
    norm_num
  rw [hlim_val] at hcond
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcond
  have hlim_sub :
      (1 : ℝ) -
        (1 - (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
            gwoGk 2 ![1, 2] ![1 / 2, 0])) /
          (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1))) =
      (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
          gwoGk 2 ![1, 2] ![1 / 2, 0])) /
        (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1)) := by ring
  rw [hlim_sub] at hsub
  have hratio : Tendsto
      (fun t : ℕ ↦
        gwoMultiQ heavyTailCriticalGWOLaw 2
          (fun i ↦ (t : ℝ) * (![1, 2] i)) ![1 / 2, 0] /
          gwoSurvivalProb heavyTailCriticalGWOLaw t)
      atTop
      (𝓝 ((1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1 *
          gwoGk 2 ![1, 2] ![1 / 2, 0])) /
        (1 + Real.sqrt (1 + gwoCompoundParam heavyTailCriticalGWOLaw 1)))) := by
    refine hsub.congr fun t ↦ ?_
    have hQ_ne : gwoSurvivalProbReal heavyTailCriticalGWOLaw (t : ℝ) ≠ 0 := by
      rw [gwoSurvivalProbReal_natCast]
      exact (gwoSurvivalProb_pos heavyTailCriticalGWOLaw t).ne'
    have hy : ∀ i : Fin 2, (1 : ℝ) ≤ (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hz0 : ∀ i : Fin 2, (0 : ℝ) ≤ (![1 / 2, 0] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hz1 : ∀ i : Fin 2, (![1 / 2, 0] : Fin 2 → ℝ) i ≤ 1 := fun i ↦ by
      fin_cases i <;> norm_num
    rw [gwoCondMultiPGF_eq_of_ge_one heavyTailCriticalGWOLaw 2 (Nat.cast_nonneg t) hQ_ne
      ![1, 2] ![1 / 2, 0] hy hz0 hz1, gwoSurvivalProbReal_natCast]
    ring
  exact not_tendsto_gwoMultiQ_div_gwoSurvivalProb_heavyTailCriticalGWOLaw hratio

end Papers.arxiv_2111_04274
