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

public import Papers.arxiv_2111_04274.MultiDimAsymptotics

/-!
# Short-Lived Limit ($d = 0$), Sevastyanov $k = 1$ Limit, and Case-2 Refutations

Formalizes the positive multi-dimensional asymptotics in the short-lived regime $d = 0$
(equations (4.5) `\label{dm}`, (4.11) `\label{love}`, and Theorem 1 `\label{thL}`), the positive
$k = 1, y \ge 1$ limit for Sevastyanov life laws at arbitrary tail index $d \ge 0$, and the
universally-quantified Case-2 refutations of (4.5), (4.11), and Theorem 1 under all standing and
local hypotheses for Serik Sagitov, *Critical branching as a pure death process coming down from
infinity* (`arXiv:2111.04274`).

## Main declarations

- `Papers.arxiv_2111_04274.tendsto_mul_gwoMultiQ_one_of_zero_tail`,
  `Papers.arxiv_2111_04274.tendsto_mul_gwoMultiQ_of_zero_tail`,
  `Papers.arxiv_2111_04274.tendsto_mul_gwoMultiQ_scaled_of_zero_tail`:
  short-lived ($d = 0$) multi-time complementary PGF asymptotics (4.5).
- `Papers.arxiv_2111_04274.tendsto_gwoMultiQ_div_gwoSurvivalProb_of_zero_tail`,
  `Papers.arxiv_2111_04274.tendsto_gwoCondMultiPGF_of_zero_tail`:
  short-lived ($d = 0$) ratio limit (4.11) and pure death limit Theorem 1.
- `Papers.arxiv_2111_04274.tendsto_mul_gwoMultiQ_one_of_isSevastyanovLaw`,
  `Papers.arxiv_2111_04274.tendsto_gwoCondMultiPGF_one_of_isSevastyanovLaw`:
  one-dimensional ($k = 1, y \ge 1$) asymptotics for Sevastyanov life laws at arbitrary
  $d \ge 0$.
- `Papers.arxiv_2111_04274.not_forall_tendsto_mul_gwoMultiQ`,
  `Papers.arxiv_2111_04274.not_forall_tendsto_gwoMultiQ_div_gwoSurvivalProb`,
  `Papers.arxiv_2111_04274.not_forall_tendsto_gwoCondMultiPGF`:
  universally-quantified disproofs of (4.5), (4.11), and Theorem 1 across general critical GWO
  laws with $d \ge 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Shared One-Dimensional Perturbation and Scaling Helpers -/

private lemma gwoHk_zero (μ : Measure (ℕ × List ℕ)) (k : ℕ) (yVec zVec : Fin k → ℝ) :
    gwoHk μ 0 k yVec zVec = asymptoticSurvivalConst μ 0 := by
  rw [gwoHk_def, gwoCompoundParam_def]; simp

private lemma gwoHk_one_const (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (ha : HasFiniteGenerationLength μ) (d z : ℝ) :
    gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z) = asymptoticSurvivalConst μ (d * (1 - z)) := by
  rw [gwoHk_eq_asymptoticSurvivalConst_mul μ ha d, gwoGk_const_one, Fin.prod_univ_one]

private lemma mul_asymptoticSurvivalConst_le (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (ha : HasFiniteGenerationLength μ) {d z : ℝ} (hd : 0 ≤ d) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - z) * asymptoticSurvivalConst μ d ≤ asymptoticSurvivalConst μ (d * (1 - z)) := by
  rw [asymptoticSurvivalConst_def, asymptoticSurvivalConst_def]
  set a := meanGenerationLength μ
  set b := offspringHalfVar μ
  have ha_pos : 0 < a := meanGenerationLength_pos μ ha
  have hb_pos : 0 < b := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  have h1z_nn : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have h1z_le1 : 1 - z ≤ 1 := sub_le_self 1 hz0
  have ha_le : (1 - z) * a ≤ a := mul_le_of_le_one_left ha_pos.le h1z_le1
  have hsq_le : (1 - z) ^ 2 ≤ 1 - z := by nlinarith
  have hsq_le1 : (1 - z) ^ 2 ≤ 1 := by nlinarith
  have hrad_le : (1 - z) * Real.sqrt (a ^ 2 + 4 * b * d) ≤
      Real.sqrt (a ^ 2 + 4 * b * (d * (1 - z))) := by
    have h1 : (1 - z) * Real.sqrt (a ^ 2 + 4 * b * d) =
        Real.sqrt ((1 - z) ^ 2 * (a ^ 2 + 4 * b * d)) := by
      conv_lhs => rw [← Real.sqrt_sq h1z_nn, ← Real.sqrt_mul (sq_nonneg _)]
    rw [h1]
    refine Real.sqrt_le_sqrt ?_
    have h4bd : 0 ≤ 4 * b * d := by positivity
    nlinarith [sq_nonneg a]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma tendsto_mul_gwoMultiQ_one_of_dk (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hDk : ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * gwoDk μ 1 (fun _ ↦ 0) (fun _ ↦ z)
          (gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z)) ((t : ℝ) * y) (t : ℝ))
        atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ z))
      atTop (𝓝 (gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z))) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  let dStar : ℝ := d * (1 - z)
  have hdStar : 0 ≤ dStar := mul_nonneg hd0 (by linarith)
  have hHk_eq : gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z) = asymptoticSurvivalConst μ dStar :=
    gwoHk_one_const μ ha d z
  rw [hHk_eq]
  let hStar : ℝ := asymptoticSurvivalConst μ dStar
  have hhStar_pos : 0 < hStar := asymptoticSurvivalConst_pos μ ha hdStar
  let q : ℝ → ℝ := gwoShiftedMultiQ μ 1 (fun _ ↦ 0) (fun _ ↦ z)
  have hq01 : ∀ s : ℝ, 0 ≤ q s ∧ q s ≤ 1 := fun s ↦ by
    dsimp only [q]; rw [gwoShiftedMultiQ_def]
    exact ⟨gwoMultiQ_nonneg μ 1 _ (fun _ ↦ hz0) (fun _ ↦ hz1.le),
      gwoMultiQ_le_one μ 1 _ (fun _ ↦ hz0)⟩
  have hbounds : ∃ q₁ q₂ : ℝ, ∃ t₀ : ℕ, 1 ≤ t₀ ∧ 0 < q₁ ∧ q₁ < hStar ∧ hStar < q₂ ∧
      ∀ t : ℕ, t₀ ≤ t → q₁ ≤ (t : ℝ) * q (t : ℝ) ∧ (t : ℝ) * q (t : ℝ) ≤ q₂ := by
    obtain ⟨q₁, q₂, t₀, ht₀1, hq₁_pos, hq₁_lt, hq₂_gt, hq_b⟩ :=
      exists_bounds_mul_gwoSurvivalProb μ d hd ha
    refine ⟨(1 - z) * q₁, q₂, t₀, ht₀1, mul_pos (by linarith) hq₁_pos, ?_, ?_, fun t ht ↦ ?_⟩
    · exact (mul_lt_mul_of_pos_left hq₁_lt (by linarith)).trans_le
        (mul_asymptoticSurvivalConst_le μ ha hd0 hz0 hz1.le)
    · have hd_le : dStar ≤ d := mul_le_of_le_one_right hd0 (by linarith)
      have hb_pos : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
      have hle : hStar ≤ asymptoticSurvivalConst μ d := by
        dsimp only [hStar]; rw [asymptoticSurvivalConst_def, asymptoticSurvivalConst_def]
        exact div_le_div_of_nonneg_right
          (add_le_add_right (Real.sqrt_le_sqrt (by nlinarith)) _) (by positivity)
      exact hle.trans_lt hq₂_gt
    · have hlow := mul_gwoSurvivalProb_le_gwoShiftedMultiQ μ (by omega : 0 < 1)
        (fun _ ↦ 0) rfl (fun _ ↦ hz0) (fun _ ↦ hz1.le) t
      have hhigh := gwoShiftedMultiQ_le_gwoSurvivalProb μ 1 (fun _ ↦ 0) (fun _ ↦ le_rfl)
        (fun _ ↦ hz0) (fun _ ↦ hz1.le) t
      have ht_nn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      refine ⟨?_, (mul_le_mul_of_nonneg_left hhigh ht_nn).trans (hq_b t ht).2⟩
      calc (1 - z) * q₁ ≤ (1 - z) * ((t : ℝ) * gwoSurvivalProb μ t) :=
            mul_le_mul_of_nonneg_left (hq_b t ht).1 (by linarith)
        _ = (t : ℝ) * ((1 - z) * gwoSurvivalProb μ t) := by ring
        _ ≤ (t : ℝ) * q (t : ℝ) := mul_le_mul_of_nonneg_left hlow ht_nn
  have hrys : ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * (q (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q hStar (t : ℝ)) +
        meanGenerationLength μ * hStar * ((t : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := fun y hy0 hy1 ↦ by
    have hphi_lim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * gwoPhi μ (hStar * (t : ℝ)⁻¹))
        atTop (𝓝 (offspringHalfVar μ * hStar ^ 2)) := by
      have h0 : Tendsto (fun t : ℕ ↦ hStar * (t : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul hStar
      have hgt : Tendsto (fun t : ℕ ↦ hStar * (t : ℝ)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h0, by
          filter_upwards [eventually_ge_atTop 1] with t ht
          exact mul_pos hhStar_pos (inv_pos.mpr (by exact_mod_cast ht))⟩
      have h1 := ((tendsto_gwoPhi_div_sq μ).comp hgt).const_mul (hStar ^ 2)
      rw [mul_comm (hStar ^ 2)] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have hh_ne : hStar ≠ 0 := hhStar_pos.ne'
      dsimp only [Function.comp_apply]; field_simp
    have htail_sub : Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * (μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} -
          ∑ i : Fin 1, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, (fun _ : Fin 1 ↦ z) m) *
            μ.real (gwoLifespanInterval 1 (fun m ↦ (t : ℝ) + (fun _ : Fin 1 ↦ (0 : ℝ)) m) i)))
        atTop (𝓝 dStar) := by
      simpa [dStar] using tendsto_sq_mul_tail_sub_shifted μ d hd (by omega : 0 < 1)
        (fun _ ↦ 0) (fun _ ↦ z) rfl (fun _ _ _ ↦ le_rfl)
    have hDk_lim : Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ 2 * gwoDk μ 1 (fun _ ↦ 0) (fun _ ↦ z) hStar ((t : ℝ) * y) (t : ℝ))
        atTop (𝓝 0) := by simpa [hHk_eq] using hDk y hy0 hy1
    have hcomb := ((htail_sub.sub hphi_lim).add
      (tendsto_const_nhds (x := meanGenerationLength μ * hStar))).add hDk_lim
    have hzero : dStar - offspringHalfVar μ * hStar ^ 2 + meanGenerationLength μ * hStar + 0 =
        0 := by linarith [asymptoticSurvivalConst_quad_eq μ ha hdStar]
    rw [hzero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil hStar))] with t ht
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have hth : hStar ≤ (t : ℝ) :=
      (Nat.le_ceil hStar).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) ht))
    have hL5 := gwoPhi_gwoHk_eq_lemma5 μ d (by omega : 0 < 1)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ z) rfl (fun _ _ _ ↦ le_rfl)
      (fun _ ↦ hz0) (fun _ ↦ hz1.le) (mul_pos ht_pos hy0)
      (mul_le_of_le_one_right ht_pos.le hy1.le)
      (by rw [hHk_eq]; exact hhStar_pos.le) (by rw [hHk_eq]; exact hth)
    rw [hHk_eq] at hL5
    have hWk_eq : gwoWk μ 1 (fun _ ↦ 0) (fun _ ↦ z) hStar (t : ℝ) = gwoGenW q hStar (t : ℝ) := by
      ext r; rw [gwoWk_def, gwoGenW_def]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      linarith [gwoShiftedMultiPGF_add_gwoShiftedMultiQ μ 1 (fun _ ↦ 0) (fun _ ↦ z)
        ((t : ℝ) - (r.2.getD j 0 : ℝ))]
    rw [hWk_eq] at hL5
    have hstep : q (t : ℝ) -
        gwoTruncExpect μ ((t : ℝ) * y) (fun r ↦
          ∑ j ∈ Finset.range r.2.length, q ((t : ℝ) - (r.2.getD j 0 : ℝ))) -
        gwoTruncExpect μ ((t : ℝ) * y) (gwoGenW q hStar (t : ℝ)) =
        (μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} -
          ∑ i : Fin 1, (∏ m ∈ Finset.filter (· ≤ i) Finset.univ, (fun _ : Fin 1 ↦ z) m) *
            μ.real (gwoLifespanInterval 1 (fun m ↦ (t : ℝ) + (fun _ : Fin 1 ↦ (0 : ℝ)) m) i)) -
        gwoPhi μ (hStar * (t : ℝ)⁻¹) +
        gwoDk μ 1 (fun _ ↦ 0) (fun _ ↦ z) hStar ((t : ℝ) * y) (t : ℝ) := by
      change gwoShiftedMultiQ μ 1 (fun _ ↦ 0) (fun _ ↦ z) (t : ℝ) - _ - _ = _; linarith
    rw [hstep]; field_simp; ring
  exact (tendsto_mul_of_gwoRys μ d dStar hd ha hdStar hq01 hbounds hrys).congr fun t ↦ by
    dsimp only [q]; rw [gwoShiftedMultiQ_def]; simp only [add_zero]

private lemma tendsto_mul_comp_floor_mul {f : ℕ → ℝ} {L c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ) * f n) atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * f (Nat.floor ((t : ℝ) * c))) atTop (𝓝 (L / c)) := by
  have hfl_top : Tendsto (fun t : ℕ ↦ Nat.floor ((t : ℝ) * c)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨Nat.ceil ((N : ℝ) / c), fun t ht ↦
      Nat.le_floor ((div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht)))⟩
  have hratio : Tendsto (fun t : ℕ ↦ ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) / (t : ℝ))
      atTop (𝓝 c) := by
    have hlow : Tendsto (fun t : ℕ ↦ c - (t : ℝ)⁻¹) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      rw [le_div_iff₀ ht_pos]
      calc (c - (t : ℝ)⁻¹) * (t : ℝ) = (t : ℝ) * c - 1 := by field_simp
        _ ≤ (Nat.floor ((t : ℝ) * c) : ℝ) := by linarith [Nat.lt_floor_add_one ((t : ℝ) * c)]
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
      rw [div_le_iff₀ ht_pos]
      exact (Nat.floor_le (by positivity)).trans_eq (mul_comm _ _)
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ))
      atTop (𝓝 (1 / c)) := by simpa [inv_div, one_div] using hratio.inv₀ hc.ne'
  have hprod := hinv.mul (hf.comp hfl_top)
  rw [one_div_mul_eq_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [hfl_top.eventually (eventually_ge_atTop 1)] with t ht
  have hk_ne : ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ((Nat.floor ((t : ℝ) * c) : ℕ) : ℝ) := by exact_mod_cast ht
    exact this.ne'
  dsimp only [Function.comp_apply]; field_simp

private lemma prod_le_one_of_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ih0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ih1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma integrable_gwoMultiPGF (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    {k : ℕ} (tVec : Fin k → ℝ) {zVec : Fin k → ℝ}
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) :
    Integrable (fun ω : List ℕ → ℕ × List ℕ ↦ ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i))
      (gwoTreeMeasure μ) := by
  have hm : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦
      ∏ i : Fin k, zVec i ^ gwoPopReal ω (tVec i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_of_countable (fun n : ℕ ↦ zVec i ^ n)).comp (measurable_gwoPopReal (tVec i))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz0 i) _)]
  exact prod_le_one_of_le' Finset.univ _ (fun i _ ↦ pow_nonneg (hz0 i) _)
    (fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i))

private lemma gwoMultiQ_one_floor_le_gwoMultiQ (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : 0 < yVec ⟨0, hk⟩) (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    gwoMultiQ μ 1 (fun _ ↦ ((Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩) : ℕ) : ℝ))
        (fun _ ↦ zVec ⟨0, hk⟩) ≤
      gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec := by
  rw [gwoMultiQ_def, gwoMultiQ_def]
  suffices hle : gwoMultiPGF μ k (fun i ↦ (t : ℝ) * yVec i) zVec ≤
      gwoMultiPGF μ 1 (fun _ ↦ ((Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩) : ℕ) : ℝ))
        (fun _ ↦ zVec ⟨0, hk⟩) by linarith
  rw [gwoMultiPGF_def, gwoMultiPGF_def]
  refine integral_mono (integrable_gwoMultiPGF μ (fun i ↦ (t : ℝ) * yVec i) hz0 hz1)
    (integrable_gwoMultiPGF μ (fun _ : Fin 1 ↦ ((Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩) : ℕ) : ℝ))
      (fun _ ↦ hz0 ⟨0, hk⟩) (fun _ ↦ hz1 ⟨0, hk⟩)) fun ω ↦ ?_
  rw [Fin.prod_univ_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hk⟩),
    show gwoPopReal ω ((t : ℝ) * yVec ⟨0, hk⟩) =
      gwoPopReal ω ((Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩) : ℕ) : ℝ) by
        rw [gwoPopReal_natCast, gwoPopReal_of_nonneg ω (mul_nonneg (Nat.cast_nonneg t) hy0.le)]]
  exact mul_le_of_le_one_right (pow_nonneg (hz0 ⟨0, hk⟩) _)
    (prod_le_one_of_le' (Finset.univ.erase ⟨0, hk⟩) _ (fun i _ ↦ pow_nonneg (hz0 i) _)
      (fun i _ ↦ pow_le_one₀ (hz0 i) (hz1 i)))

private lemma gwoMultiQ_le_gwoSurvivalProb_floor (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ]
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : 0 < yVec ⟨0, hk⟩) (hy_mono : Monotone yVec)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i ≤ 1) (t : ℕ) :
    gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec ≤
      gwoSurvivalProb μ (Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩)) := by
  set n : ℕ := Nat.floor ((t : ℝ) * yVec ⟨0, hk⟩)
  let tShift : Fin k → ℝ := fun i ↦ (t : ℝ) * yVec i - (n : ℝ)
  have htShift : ∀ i, 0 ≤ tShift i := fun i ↦ by
    have h1 : (n : ℝ) ≤ (t : ℝ) * yVec ⟨0, hk⟩ :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg t) hy0.le)
    have h2 : (t : ℝ) * yVec ⟨0, hk⟩ ≤ (t : ℝ) * yVec i :=
      mul_le_mul_of_nonneg_left (hy_mono (Fin.le_def.mpr (Nat.zero_le i.val))) (Nat.cast_nonneg t)
    dsimp only [tShift]; linarith
  have hup := gwoShiftedMultiQ_le_gwoSurvivalProb μ k tShift htShift hz0 hz1 n
  rw [gwoShiftedMultiQ_def,
    show (fun i : Fin k ↦ (n : ℝ) + tShift i) = fun i ↦ (t : ℝ) * yVec i from
      funext fun i ↦ by dsimp only [tShift]; ring] at hup
  exact hup

/-! ### 2. Short-Lived Regime ($d = 0$): Equations (4.5), (4.11), and Theorem 1 -/

/-- One-dimensional short-lived ($d = 0$) limit (4.5):
$t Q_1(t; z) \to h = a / b$ as $t \to \infty$ for $0 \le z < 1$. -/
theorem tendsto_mul_gwoMultiQ_one_of_zero_tail (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ z))
      atTop (𝓝 (asymptoticSurvivalConst μ 0)) := by
  rw [← gwoHk_zero μ 1 (fun _ ↦ 1) (fun _ ↦ z)]
  exact tendsto_mul_gwoMultiQ_one_of_dk μ 0 hd ha hz0 hz1 fun y hy0 hy1 ↦
    tendsto_sq_mul_gwoDk μ hd ha (by omega : 0 < 1) (fun _ ↦ 0) (fun _ ↦ z)
      rfl (fun _ _ _ ↦ le_rfl) (fun _ ↦ hz0) (fun _ ↦ hz1.le)
      (gwoHk_pos μ ha le_rfl 1 (fun _ ↦ 1) (fun _ ↦ hz0) (fun _ ↦ hz1.le)).le hy0 hy1

/-- Multi-dimensional short-lived ($d = 0$) limit (4.5) with $y_1 = 1$:
$t Q_k(t \bar y, \bar z) \to h_k = h$ as $t \to \infty$ for monotone $\bar y$ with $y_1 = 1$
and $0 \le z_i < 1$. -/
theorem tendsto_mul_gwoMultiQ_of_zero_tail (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : yVec ⟨0, hk⟩ = 1) (hy_mono : Monotone yVec)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec)
      atTop (𝓝 (gwoHk μ 0 k yVec zVec)) := by
  rw [gwoHk_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_mul_gwoMultiQ_one_of_zero_tail μ hd ha (hz0 ⟨0, hk⟩) (hz1 ⟨0, hk⟩))
    (tendsto_mul_gwoSurvivalProb μ 0 hd ha) (fun t ↦ ?_) (fun t ↦ ?_)
  · let tShift : Fin k → ℝ := fun i ↦ (t : ℝ) * (yVec i - 1)
    have hle := gwoMultiQ_one_le_gwoShiftedMultiQ μ hk tShift (by simp [tShift, hy0])
      hz0 (fun i ↦ (hz1 i).le) t
    rw [gwoShiftedMultiQ_def,
      show (fun i : Fin k ↦ (t : ℝ) + tShift i) = fun i ↦ (t : ℝ) * yVec i from
        funext fun i ↦ by dsimp only [tShift]; ring] at hle
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg t)
  · let tShift : Fin k → ℝ := fun i ↦ (t : ℝ) * (yVec i - 1)
    have hle := gwoShiftedMultiQ_le_gwoSurvivalProb μ k tShift
      (fun i ↦ mul_nonneg (Nat.cast_nonneg t)
        (sub_nonneg.mpr (hy0 ▸ hy_mono (Fin.le_def.mpr (Nat.zero_le i.val)))))
      hz0 (fun i ↦ (hz1 i).le) t
    rw [gwoShiftedMultiQ_def,
      show (fun i : Fin k ↦ (t : ℝ) + tShift i) = fun i ↦ (t : ℝ) * yVec i from
        funext fun i ↦ by dsimp only [tShift]; ring] at hle
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg t)

/-- Scaled short-lived ($d = 0$) limit (4.5) for arbitrary $y_1 > 0$:
$t Q_k(t \bar y, \bar z) \to h / y_1$ as $t \to \infty$ for monotone $\bar y$ with $y_1 > 0$
and $0 \le z_i < 1$. -/
theorem tendsto_mul_gwoMultiQ_scaled_of_zero_tail (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : 0 < yVec ⟨0, hk⟩) (hy_mono : Monotone yVec)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec)
      atTop (𝓝 (asymptoticSurvivalConst μ 0 / yVec ⟨0, hk⟩)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_mul_comp_floor_mul hy0
      (tendsto_mul_gwoMultiQ_one_of_zero_tail μ hd ha (hz0 ⟨0, hk⟩) (hz1 ⟨0, hk⟩)))
    (tendsto_mul_comp_floor_mul hy0 (tendsto_mul_gwoSurvivalProb μ 0 hd ha))
    (fun t ↦ mul_le_mul_of_nonneg_left
      (gwoMultiQ_one_floor_le_gwoMultiQ μ hk yVec zVec hy0 hz0 (fun i ↦ (hz1 i).le) t)
      (Nat.cast_nonneg t))
    (fun t ↦ mul_le_mul_of_nonneg_left
      (gwoMultiQ_le_gwoSurvivalProb_floor μ hk yVec zVec hy0 hy_mono hz0 (fun i ↦ (hz1 i).le) t)
      (Nat.cast_nonneg t))

/-- Short-lived ($d = 0$) multi-time ratio limit (4.11):
$Q_k(t \bar y, \bar z) / Q(t) \to 1 / y_1$ as $t \to \infty$ for monotone $\bar y$ with $y_1 > 0$
and $0 \le z_i < 1$. -/
theorem tendsto_gwoMultiQ_div_gwoSurvivalProb_of_zero_tail (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {k : ℕ} (hk : 0 < k) (yVec zVec : Fin k → ℝ)
    (hy0 : 0 < yVec ⟨0, hk⟩) (hy_mono : Monotone yVec)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i < 1) :
    Tendsto (fun t : ℕ ↦ gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec / gwoSurvivalProb μ t)
      atTop (𝓝 (1 / yVec ⟨0, hk⟩)) := by
  have hh_ne : asymptoticSurvivalConst μ 0 ≠ 0 := (asymptoticSurvivalConst_pos μ ha le_rfl).ne'
  have hdiv := (tendsto_mul_gwoMultiQ_scaled_of_zero_tail μ hd ha hk yVec zVec hy0 hy_mono hz0
    hz1).div (tendsto_mul_gwoSurvivalProb μ 0 hd ha) hh_ne
  rw [show (asymptoticSurvivalConst μ 0 / yVec ⟨0, hk⟩) / asymptoticSurvivalConst μ 0 =
    1 / yVec ⟨0, hk⟩ by field_simp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hQ_ne : gwoSurvivalProb μ t ≠ 0 := (gwoSurvivalProb_pos μ t).ne'
  dsimp only [Pi.div_apply]; field_simp

private lemma pureDeathMultiPGF_zero_compound (c : ℝ) (hc : c = 0) {k : ℕ} (hk : 0 < k)
    (j : ℕ) (yVec zVec : Fin k → ℝ) (hy0 : yVec ⟨0, hk⟩ ≠ 0) :
    pureDeathMultiPGF c k j yVec zVec = if j = 0 then 1 - 1 / yVec ⟨0, hk⟩ else 0 := by
  subst hc; rw [pureDeathMultiPGF_def]
  simp only [hk, ↓reduceDIte, pureDeathGamma_def, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, Real.sqrt_one]
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; field_simp
  · simp only [hj, ↓reduceIte]; ring

/-- Theorem 1 in the short-lived regime $d = 0$: under (1.1), (1.3) with $d = 0$,
and $a < \infty$, for any $0 \le j \le k$ ($k \ge 1$), monotone $\bar y$ with
$0 < y_1 \le \dots \le y_j < 1 \le y_{j+1} \le \dots \le y_k$, and $0 \le z_i < 1$,
$\mathrm{E}(z_1^{Z(ty_1)} \cdots z_k^{Z(ty_k)} \mid Z(t) > 0) \to
\mathrm{E}(z_1^{\eta(y_1)} \cdots z_k^{\eta(y_k)})$ as $t \to \infty$. -/
theorem tendsto_gwoCondMultiPGF_of_zero_tail (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    (hd : HasLifespanTailIndex μ 0) (ha : HasFiniteGenerationLength μ)
    {k j : ℕ} (hk : 0 < k) (hjk : j ≤ k) (yVec zVec : Fin k → ℝ)
    (hy0 : 0 < yVec ⟨0, hk⟩) (hy_mono : Monotone yVec)
    (hy_lt : ∀ i : Fin k, i.val < j → yVec i < 1)
    (hy_ge : ∀ i : Fin k, j ≤ i.val → 1 ≤ yVec i)
    (hz0 : ∀ i, 0 ≤ zVec i) (hz1 : ∀ i, zVec i < 1) :
    Tendsto (fun t : ℕ ↦ gwoCondMultiPGF μ k (t : ℝ) yVec zVec)
      atTop (𝓝 (pureDeathMultiPGF (gwoCompoundParam μ 0) k j yVec zVec)) := by
  have hc0 : gwoCompoundParam μ 0 = 0 := by simp [gwoCompoundParam_def]
  rw [pureDeathMultiPGF_zero_compound (gwoCompoundParam μ 0) hc0 hk j yVec zVec hy0.ne']
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_gwoMultiQ_div_gwoSurvivalProb_of_zero_tail μ hd ha hk yVec zVec
        hy0 hy_mono hz0 hz1)).congr fun t ↦ ?_
    have hQ_ne : gwoSurvivalProbReal μ (t : ℝ) ≠ 0 := by
      rw [gwoSurvivalProbReal_natCast]; exact (gwoSurvivalProb_pos μ t).ne'
    rw [gwoCondMultiPGF_eq_of_ge_one μ k (Nat.cast_nonneg t) hQ_ne yVec zVec
      (fun i ↦ hy_ge i (Nat.zero_le _)) hz0 (fun i ↦ (hz1 i).le), gwoSurvivalProbReal_natCast]
  · simp only [hj, ↓reduceIte]
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj
    let ySub : Fin j → ℝ := fun i ↦ yVec (Fin.castLE hjk i)
    let zSub : Fin j → ℝ := fun i ↦ zVec (Fin.castLE hjk i)
    let yStar : Fin (j + 1) → ℝ := Fin.snoc ySub 1
    let zStar : Fin (j + 1) → ℝ := Fin.snoc zSub 0
    have hyStar0_eq : yStar ⟨0, Nat.succ_pos j⟩ = yVec ⟨0, hk⟩ := by
      have h0_eq : (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) = Fin.castSucc ⟨0, hj_pos⟩ := rfl
      dsimp only [yStar, ySub]; rw [h0_eq, Fin.snoc_castSucc]; rfl
    have hyStar_mono : Monotone yStar := fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last => rw [le_antisymm (Fin.le_last b) hab]
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          dsimp only [yStar, ySub]; rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact (hy_lt (Fin.castLE hjk a') a'.isLt).le
        | cast b' =>
          dsimp only [yStar, ySub]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hy_mono (Fin.castSucc_le_castSucc_iff.mp hab)
    have hStar_lim := tendsto_gwoMultiQ_div_gwoSurvivalProb_of_zero_tail μ hd ha
      (Nat.succ_pos j) yStar zStar (hyStar0_eq ▸ hy0) hyStar_mono
      (fun i ↦ Fin.lastCases (by simp [zStar]) (fun i' ↦ by simp [zStar, zSub, hz0]) i)
      (fun i ↦ Fin.lastCases (by simp [zStar]) (fun i' ↦ by simp [zStar, zSub, hz1]) i)
    rw [hyStar0_eq] at hStar_lim
    have hdiff := hStar_lim.sub (tendsto_gwoMultiQ_div_gwoSurvivalProb_of_zero_tail μ hd ha
      hk yVec zVec hy0 hy_mono hz0 hz1)
    rw [sub_self] at hdiff
    refine hdiff.congr fun t ↦ ?_
    rw [gwoCondMultiPGF_eq_of_pivotal μ hjk (Nat.cast_nonneg t) yVec zVec
      hy_ge hz0 (fun i ↦ (hz1 i).le), gwoSurvivalProbReal_natCast,
      gwoMultiStarQ_eq_gwoMultiQ_snoc,
      show Fin.snoc (fun i : Fin j ↦ (t : ℝ) * yVec (Fin.castLE hjk i)) (t : ℝ) =
        fun i : Fin (j + 1) ↦ (t : ℝ) * yStar i from
          funext fun i ↦ Fin.lastCases (by simp [yStar]) (fun i' ↦ by simp [yStar, ySub]) i]

/-! ### 3. One-Dimensional ($k = 1, y \ge 1$) Limit for Sevastyanov Laws at $d \ge 0$ -/

/-- One-dimensional limit (4.5) for Sevastyanov life laws at arbitrary $d \ge 0$:
$t Q_1(t; z) \to h_1(1, z) = h(d(1 - z))$ as $t \to \infty$ for $0 \le z < 1$. -/
theorem tendsto_mul_gwoMultiQ_one_of_isSevastyanovLaw (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hSev : IsSevastyanovLaw μ)
    (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ 1 (fun _ ↦ (t : ℝ)) (fun _ ↦ z))
      atTop (𝓝 (gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z))) :=
  tendsto_mul_gwoMultiQ_one_of_dk μ d hd ha hz0 hz1 fun y hy0 hy1 ↦
    tendsto_sq_mul_gwoDk_of_isSevastyanovLaw μ d hSev hd ha (by omega : 0 < 1)
      (fun _ ↦ 0) (fun _ ↦ z) rfl (fun _ _ _ ↦ le_rfl) (fun _ ↦ hz0) (fun _ ↦ hz1.le)
      (gwoHk_pos μ ha ((hasLifespanTailIndex_iff μ d).mp hd).1 1 (fun _ ↦ 1)
        (fun _ ↦ hz0) (fun _ ↦ hz1.le)).le hy0 hy1

/-- One-dimensional conditioned PGF limit (Theorem 1 `\label{thL}` for $k = 1, y \ge 1$) for
Sevastyanov life laws at arbitrary $d \ge 0$:
$\mathrm{E}(z^{Z(ty)} \mid Z(t) > 0) \to 1 - \frac{1 + \sqrt{1 + c(1 - z)}}{(1 + \sqrt{1 + c}) y}$
as $t \to \infty$ for $y \ge 1$ and $0 \le z < 1$. -/
theorem tendsto_gwoCondMultiPGF_one_of_isSevastyanovLaw (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hSev : IsSevastyanovLaw μ)
    (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y z : ℝ} (hy : 1 ≤ y) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun t : ℕ ↦ gwoCondMultiPGF μ 1 (t : ℝ) (fun _ ↦ y) (fun _ ↦ z))
      atTop (𝓝 (pureDeathPGF (gwoCompoundParam μ d) y z)) := by
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  have hy_pos : 0 < y := by linarith
  have hdiv := (tendsto_mul_comp_floor_mul hy_pos
    (tendsto_mul_gwoMultiQ_one_of_isSevastyanovLaw μ d hSev hd ha hz0 hz1)).div
    (tendsto_mul_gwoSurvivalProb μ d hd ha) (asymptoticSurvivalConst_pos μ ha hd0).ne'
  have hlim_eq :
      1 - (gwoHk μ d 1 (fun _ ↦ 1) (fun _ ↦ z) / y) / asymptoticSurvivalConst μ d =
      pureDeathPGF (gwoCompoundParam μ d) y z := by
    rw [gwoHk_def, gwoGk_const_one, Fin.prod_univ_one, pureDeathPGF_def]
    simp only [not_lt.mpr hy, ↓reduceIte]
    have hh_ne : asymptoticSurvivalConst μ d ≠ 0 := (asymptoticSurvivalConst_pos μ ha hd0).ne'
    have h1c_ne : 1 + Real.sqrt (1 + gwoCompoundParam μ d) ≠ 0 := by positivity
    have hy_ne : y ≠ 0 := hy_pos.ne'
    field_simp
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rw [hlim_eq] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hQ_ne : gwoSurvivalProb μ t ≠ 0 := (gwoSurvivalProb_pos μ t).ne'
  have hQR_ne : gwoSurvivalProbReal μ (t : ℝ) ≠ 0 := by
    rw [gwoSurvivalProbReal_natCast]; exact hQ_ne
  rw [gwoCondMultiPGF_eq_of_ge_one μ 1 (Nat.cast_nonneg t) hQR_ne (fun _ ↦ y) (fun _ ↦ z)
    (fun _ ↦ hy) (fun _ ↦ hz0) (fun _ ↦ hz1.le), gwoSurvivalProbReal_natCast]
  have hQ1_eq : gwoMultiQ μ 1 (fun _ ↦ ((Nat.floor ((t : ℝ) * y) : ℕ) : ℝ)) (fun _ ↦ z) =
      gwoMultiQ μ 1 (fun _ ↦ (t : ℝ) * y) (fun _ ↦ z) := by
    rw [gwoMultiQ_def, gwoMultiQ_def, gwoMultiPGF_def, gwoMultiPGF_def]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Fin.prod_univ_one]
    rw [gwoPopReal_natCast, gwoPopReal_of_nonneg ω (mul_nonneg ht_pos.le hy_pos.le)]
  dsimp only [Pi.div_apply]; rw [hQ1_eq]; field_simp

/-! ### 4. Universally-Quantified Case-2 Refutations Across General $d \ge 0$ -/

private lemma strictMono_vec_one_two : StrictMono (![1, 2] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Case-2 refutation of the universally-quantified multi-time asymptotic (4.5)
across general critical GWO life laws with $d \ge 0$. -/
theorem not_forall_tendsto_mul_gwoMultiQ :
    ¬ ∀ (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ],
      HasLifespanTailIndex μ d → HasFiniteGenerationLength μ →
      ∀ (k : ℕ) (hk : 0 < k) (yVec zVec : Fin k → ℝ),
        yVec ⟨0, hk⟩ = 1 → StrictMono yVec →
        (∀ i, 0 ≤ zVec i) → (∀ i, zVec i < 1) →
        Tendsto (fun t : ℕ ↦ (t : ℝ) * gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec)
          atTop (𝓝 (gwoHk μ d k yVec zVec)) := fun h ↦
  not_tendsto_mul_gwoMultiQ_heavyTailCriticalGWOLaw <|
    h heavyTailCriticalGWOLaw 1 hasLifespanTailIndex_heavyTailCriticalGWOLaw
      hasFiniteGenerationLength_heavyTailCriticalGWOLaw 2 (by omega) ![1, 2] ![1 / 2, 0]
      rfl strictMono_vec_one_two
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Case-2 refutation of the universally-quantified multi-time ratio limit (4.11)
across general critical GWO life laws with $d \ge 0$. -/
theorem not_forall_tendsto_gwoMultiQ_div_gwoSurvivalProb :
    ¬ ∀ (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ],
      HasLifespanTailIndex μ d → HasFiniteGenerationLength μ →
      ∀ (k : ℕ) (hk : 0 < k) (yVec zVec : Fin k → ℝ),
        yVec ⟨0, hk⟩ = 1 → StrictMono yVec →
        (∀ i, 0 ≤ zVec i) → (∀ i, zVec i < 1) →
        Tendsto (fun t : ℕ ↦
            gwoMultiQ μ k (fun i ↦ (t : ℝ) * yVec i) zVec / gwoSurvivalProb μ t)
          atTop
          (𝓝 ((1 + Real.sqrt (1 + gwoCompoundParam μ d * gwoGk k yVec zVec)) /
            (1 + Real.sqrt (1 + gwoCompoundParam μ d)))) := fun h ↦
  not_tendsto_gwoMultiQ_div_gwoSurvivalProb_heavyTailCriticalGWOLaw <|
    h heavyTailCriticalGWOLaw 1 hasLifespanTailIndex_heavyTailCriticalGWOLaw
      hasFiniteGenerationLength_heavyTailCriticalGWOLaw 2 (by omega) ![1, 2] ![1 / 2, 0]
      rfl strictMono_vec_one_two
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Case-2 refutation of the universally-quantified Theorem 1 across general
critical GWO life laws with $d \ge 0$. -/
theorem not_forall_tendsto_gwoCondMultiPGF :
    ¬ ∀ (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ],
      HasLifespanTailIndex μ d → HasFiniteGenerationLength μ →
      ∀ (k j : ℕ), 0 < k → j ≤ k → ∀ (yVec zVec : Fin k → ℝ),
        (∀ i, 0 < yVec i) → StrictMono yVec →
        (∀ i : Fin k, i.val < j → yVec i < 1) →
        (∀ i : Fin k, j ≤ i.val → 1 ≤ yVec i) →
        (∀ i, 0 ≤ zVec i) → (∀ i, zVec i < 1) →
        Tendsto (fun t : ℕ ↦ gwoCondMultiPGF μ k (t : ℝ) yVec zVec)
          atTop (𝓝 (pureDeathMultiPGF (gwoCompoundParam μ d) k j yVec zVec)) := fun h ↦
  not_tendsto_gwoCondMultiPGF_heavyTailCriticalGWOLaw <|
    h heavyTailCriticalGWOLaw 1 hasLifespanTailIndex_heavyTailCriticalGWOLaw
      hasFiniteGenerationLength_heavyTailCriticalGWOLaw 2 0 (by omega) (by omega) ![1, 2] ![1 / 2,
        0]
      (fun i ↦ by fin_cases i <;> norm_num) strictMono_vec_one_two (fun _ hi ↦ by omega)
      (fun i _ ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)

end Papers.arxiv_2111_04274
