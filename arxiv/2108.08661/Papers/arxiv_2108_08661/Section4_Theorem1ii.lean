module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section4_Kolmogorov

/-!
# Theorem 1(ii): Kolmogorov Distance Convergence Rate

This module formalizes the interval decomposition (`\ref{eq separation interval}`) and
**Theorem 1(ii)** (`` (ii), ``, together with the Remark after
Theorem 1) of Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking
functions* (`arXiv:2108.08661v1`, `main.tex`):

* `Papers.arxiv_2108_08661.bellinAlpha`, `Papers.arxiv_2108_08661.bellinAlpha_sub_half_gt`,
  `Papers.arxiv_2108_08661.bellinAlpha_mem_Ioo`: Bellin's critical exponent base
  `α = exp(-e⁻¹) ∈ (1/2, 1)` satisfying `α - 1/2 > 19/100`.
* `Papers.arxiv_2108_08661.isBigO_dK_of_isLittleO_of_sqrt_isLittleO`: **Theorem 1(ii)**
  (`` (ii), ``), proving
  `d_K(k_n, n) = O(√n / k_n + (k_n / n)^{19/100})` when `k_n = o(n)` and `√n = o(k_n)`.
* `Papers.arxiv_2108_08661.tendsto_dK_of_isLittleO`: Remark after Theorem 1, proving
  `d_K(k_n, n) → 0` whenever `k_n = o(n)`.

## Main declarations

* `Papers.arxiv_2108_08661.bellinAlpha`
* `Papers.arxiv_2108_08661.bellinAlpha_sub_half_gt`
* `Papers.arxiv_2108_08661.bellinAlpha_mem_Ioo`
* `Papers.arxiv_2108_08661.isBigO_dK_of_isLittleO_of_sqrt_isLittleO`
* `Papers.arxiv_2108_08661.tendsto_dK_of_isLittleO`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Theorem `` (ii) (``), Remark after Theorem 1.
  * Section 4 (``): Eq. (`\ref{eq separation interval}`) and proof of
    Theorem `` (ii).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private def canonWalkCoord (n : ℕ) : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i

private lemma hasLaw_canonWalkCoord (n : ℕ) (i : Fin (n + 1)) :
    HasLaw (canonWalkCoord n i) (poissonMeasure 1) (poissonPiMeasure (n + 1)) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ poissonMeasure 1) i).map_eq⟩

private lemma iIndepFun_canonWalkCoord (n : ℕ) :
    iIndepFun (canonWalkCoord n) (poissonPiMeasure (n + 1)) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

private noncomputable def excMeasure (n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]

private instance isProbabilityMeasure_excMeasure (n : ℕ) : IsProbabilityMeasure (excMeasure n) :=
  isProbabilityMeasure_cond_excursionEvent
    (iIndepFun_pi_poissonMeasure n) (hasLaw_pi_poissonMeasure n)

private noncomputable def excursionFinset (n : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (Finset.univ.image fun f : Fin (n + 1) → Fin (n + 1) ↦ fun r ↦ (f r).1).filter
    (· ∈ excursionEvent (canonWalkCoord n))

private lemma mem_excursionFinset_iff {n : ℕ} {c : Fin (n + 1) → ℕ} :
    c ∈ excursionFinset n ↔ c ∈ excursionEvent (canonWalkCoord n) := by
  classical
  simp only [excursionFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hc
  have hsum : ∑ r : Fin (n + 1), c r = n := (mem_excursionEvent.mp hc).2
  refine ⟨fun r ↦ ⟨c r, ?_⟩, rfl⟩
  have hle : c r ≤ ∑ s : Fin (n + 1), c s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

private lemma integrable_excMeasure (n : ℕ) (g : (Fin (n + 1) → ℕ) → ℝ) :
    Integrable g (excMeasure n) := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ c ∈ excursionFinset n, ‖g c‖) ?_
  rw [ae_iff]
  have hnull : (excMeasure n) (excursionEvent (canonWalkCoord n))ᶜ = 0 := by
    rw [excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self,
      measure_empty, mul_zero]
  refine measure_mono_null (fun c hc ↦ ?_) hnull
  rw [Set.mem_ofPred_eq, not_le] at hc
  exact fun hexc ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
    (mem_excursionFinset_iff.mpr hexc)).not_gt hc

private lemma integral_finset_sum_excMeasure {ι : Type*} {n : ℕ} (S : Finset ι)
    (f : ι → (Fin (n + 1) → ℕ) → ℝ) :
    (∫ c, ∑ i ∈ S, f i c ∂(excMeasure n)) = ∑ i ∈ S, ∫ c, f i c ∂(excMeasure n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (integrable_excMeasure n _) (integrable_excMeasure n _), ih]

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hafg := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hsfg := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hafg hsfg hs0 (ha0.trans hafg)

/-! ### Interval Decomposition (`\ref{eq separation interval}`) and Theorem 1(ii)
(``) -/

/-- Bellin's critical exponent base `α = exp(-e⁻¹) ≈ 0.6922 > 0.69`. -/
noncomputable def bellinAlpha : ℝ := Real.exp (-Real.exp (-1))

private lemma exp_one_ge_163_div_60 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one] at hsum
  linarith

private lemma exp_neg_one_lt : Real.exp (-1) < 369 / 1000 := by
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hge := exp_one_ge_163_div_60
  nlinarith

private lemma bellinAlpha_gt_69_div_100 : (69 / 100 : ℝ) < bellinAlpha := by
  set x : ℝ := Real.exp (-1)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt : x < 369 / 1000 := exp_neg_one_lt
  have habs : |-x| ≤ 1 := by rw [abs_neg, abs_of_pos hx_pos]; linarith
  have hb := Real.exp_bound habs (by decide : 0 < 5)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, abs_neg, abs_of_pos hx_pos] at hb
  have hlo := (abs_sub_le_iff.mp hb).2
  have hx2 : x ^ 2 ≤ (369 / 1000 : ℝ) ^ 2 := by nlinarith
  have hx3 : x ^ 3 ≤ (369 / 1000 : ℝ) ^ 3 := by nlinarith
  have hx4 : x ^ 4 ≤ (369 / 1000 : ℝ) ^ 4 := by nlinarith
  have hx5 : x ^ 5 ≤ (369 / 1000 : ℝ) ^ 5 := by nlinarith
  have hx3_lo : 0 ≤ x ^ 3 := by positivity
  have hx4_lo : 0 ≤ x ^ 4 := by positivity
  change (69 / 100 : ℝ) < Real.exp (-x)
  nlinarith

/-- Lower bound `19 / 100 < bellinAlpha - 1 / 2` (`exp(-e⁻¹) - 1/2 ≈ 0.1922 > 0.19`). -/
theorem bellinAlpha_sub_half_gt : (19 / 100 : ℝ) < bellinAlpha - 1 / 2 := by
  linarith [bellinAlpha_gt_69_div_100]

/-- Strict bounds `1 / 2 < bellinAlpha < 1`. -/
theorem bellinAlpha_mem_Ioo : bellinAlpha ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  refine ⟨by linarith [bellinAlpha_gt_69_div_100], ?_⟩
  rw [bellinAlpha, Real.exp_lt_one_iff, Left.neg_neg_iff]
  exact Real.exp_pos _

private lemma natCast_le_bellinAlpha_inv_pow {m : ℕ} (hm1 : 1 ≤ m) :
    (m : ℝ) ≤ (bellinAlpha ^ m)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hexp_mul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 := Real.add_one_le_exp ((m : ℝ) * Real.exp (-1) - 1)
  have h2 : Real.exp 1 * Real.exp ((m : ℝ) * Real.exp (-1) - 1) =
      Real.exp ((m : ℝ) * Real.exp (-1)) := by rw [← Real.exp_add]; congr 1; ring
  have hinv_eq : (bellinAlpha ^ m)⁻¹ = Real.exp ((m : ℝ) * Real.exp (-1)) := by
    rw [bellinAlpha, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have hm_eq : (m : ℝ) = Real.exp 1 * ((m : ℝ) * Real.exp (-1)) := by
    calc (m : ℝ) = (m : ℝ) * (Real.exp 1 * Real.exp (-1)) := by rw [hexp_mul, mul_one]
      _ = Real.exp 1 * ((m : ℝ) * Real.exp (-1)) := by ring
  rw [hinv_eq]; nlinarith [Real.exp_pos 1]

private lemma rpow_bellinAlpha_tendsto_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ ↦ x ^ (bellinAlpha ^ m)) atTop (nhds 1) := by
  have h0 : Tendsto (fun m : ℕ ↦ bellinAlpha ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [bellinAlpha_mem_Ioo.1])
      bellinAlpha_mem_Ioo.2
  have hcomp := (Real.continuousAt_const_rpow hx.ne').tendsto.comp h0
  rwa [Real.rpow_zero] at hcomp

private lemma exists_max_bellinAlpha_iter {k n : ℕ} (hn1 : 1 ≤ n) (hk4 : 4 * k ≤ n)
    (hsqrt4 : 4 * Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    ∃ M : ℕ, (n : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (bellinAlpha ^ M) ∧
      (k : ℝ) ^ (bellinAlpha ^ (M + 1)) < (n : ℝ) / (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnk_ge4 : (4 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; exact_mod_cast (by omega : 4 * k ≤ n)
  have hnk_lt_k : (n : ℝ) / (k : ℝ) < (k : ℝ) := by
    rw [div_lt_iff₀ hk_pos]; nlinarith [Real.sq_sqrt hn_pos.le]
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have h0_mem : (n : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (bellinAlpha ^ 0) := by simpa using hnk_lt_k.le
  have hev_lt : ∃ m : ℕ, (k : ℝ) ^ (bellinAlpha ^ m) < (n : ℝ) / (k : ℝ) :=
    ((rpow_bellinAlpha_tendsto_one hk_pos).eventually
      (gt_mem_nhds (by linarith : (1 : ℝ) < (n : ℝ) / (k : ℝ)))).exists
  classical
  let m₀ := Nat.find hev_lt
  have hm₀_spec : (k : ℝ) ^ (bellinAlpha ^ m₀) < (n : ℝ) / (k : ℝ) := Nat.find_spec hev_lt
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0; have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀_spec; linarith
  refine ⟨m₀ - 1, le_of_not_gt (Nat.find_min hev_lt (by omega : m₀ - 1 < m₀)), ?_⟩
  have hsucc : m₀ - 1 + 1 = m₀ := by omega
  rwa [hsucc]

private lemma interval_partition_block_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P)
    {r : ℕ} (ι : Fin r → Fin n) {b : ℝ} (hb0 : 0 ≤ b)
    (hι_le : ∀ j : Fin r, (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ b) (B : ℝ)
    (hS_bound : ∀ j : Fin r,
      ∫ ω, (centeredPoissonWalk X ((ι j).1 + 1) ω : ℝ) ∂(P[|excursionEvent X]) ≤ B) :
    |∫ ω, (∏ j : Fin r,
          (((centeredPoissonWalk X ((ι j).1 + 1) ω : ℝ) + (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
        ∂(P[|excursionEvent X]) -
      ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
      (B / (n : ℝ)) * ∑ j : Fin r, b ^ j.1 := by
  let _ := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_cond_excursionEvent hindep hlaw
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [probReal_univ]
  have hn1 : 1 ≤ n := by have := (ι ⟨0, hr1⟩).2; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hXae_cond : AEMeasurable (fun ω i ↦ X i ω) (P[|excursionEvent X]) :=
    hXae.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hmap_cond : (P[|excursionEvent X]).map (fun ω i ↦ X i ω) = excMeasure n := by
    refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hXae_cond (measurableSet_singleton c),
      ← measureReal_def, cond_excursion_real_preimage hindep hlaw {c}]
    rfl
  have hpush :
      ∫ ω, (∏ j : Fin r,
            (((centeredPoissonWalk X ((ι j).1 + 1) ω : ℝ) + (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂(P[|excursionEvent X]) =
      ∫ c, (∏ j : Fin r,
            (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
              (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂(excMeasure n) := by
    rw [← hmap_cond, integral_map hXae_cond Measurable.of_discrete.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [centeredPoissonWalk_def, canonWalkCoord]
  rw [hpush]
  have hae_mem : ∀ᵐ c ∂(excMeasure n), c ∈ excursionEvent (canonWalkCoord n) := by
    rw [ae_iff, excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete]
    have hemp_set : ({a | a ∉ excursionEvent (canonWalkCoord n)} ∩
        excursionEvent (canonWalkCoord n)) = ∅ := by ext c; simp
    rw [hemp_set, measure_empty, mul_zero]
  have hsub_int :
      ∫ c, (∏ j : Fin r,
              (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
                (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)) -
            ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ)))
          ∂(excMeasure n) =
      (∫ c, (∏ j : Fin r,
              (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
                (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂(excMeasure n)) -
        ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [integral_sub (integrable_excMeasure n _) (integrable_excMeasure n _), integral_const,
      probReal_univ, one_smul]
  have hpt_ae : ∀ᵐ c ∂(excMeasure n),
      |∏ j : Fin r,
          (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
            (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)) -
        ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
      ∑ j : Fin r,
        ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) / (n : ℝ)) * b ^ j.1 := by
    filter_upwards [hae_mem] with c hc
    have hS_nn : ∀ j : Fin r,
        0 ≤ (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) := fun j ↦ by
      exact_mod_cast centeredPoissonWalk_nonneg_of_mem_excursionEvent hc
        (by omega : (ι j).1 + 1 ≤ n)
    have hw_bound : ∀ j : Fin r,
        |((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
            (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)| ≤ 1 := by
      intro j
      have hnonneg : 0 ≤ ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
          (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ) :=
        div_nonneg (add_nonneg (hS_nn j) (by positivity)) hn_pos.le
      rw [abs_of_nonneg hnonneg, div_le_one hn_pos]
      have hle_n : ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℤ) +
          (((ι j).1 + 1 : ℕ) : ℤ)) ≤ (n : ℤ) :=
        centeredPoissonWalk_add_le_of_mem_excursionEvent hc (by omega : (ι j).1 + 1 ≤ n)
      exact_mod_cast hle_n
    have hz_bound : ∀ j : Fin r, |(((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ)| ≤ b := fun j ↦ by
      rw [abs_of_nonneg (by positivity)]; exact hι_le j
    have hbill := abs_prod_sub_prod_le_sum_mul_pow
      (fun j : Fin r ↦
        ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
          (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ))
      (fun j : Fin r ↦ (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))
      zero_le_one hb0 hw_bound hz_bound
    refine hbill.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff :
        ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
          (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ) -
        (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ) =
        (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (hS_nn j) hn_pos.le), one_pow, mul_one]
  calc |∫ c, (∏ j : Fin r,
            (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
              (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂(excMeasure n) -
        ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))|
      = |∫ c, (∏ j : Fin r,
              (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
                (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)) -
            ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ)))
          ∂(excMeasure n)| := by rw [← hsub_int]
    _ ≤ ∫ c, |∏ j : Fin r,
              (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) +
                (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)) -
            ∏ j : Fin r, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))|
          ∂(excMeasure n) := abs_integral_le_integral_abs
    _ ≤ ∫ c, ∑ j : Fin r,
          ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) / (n : ℝ)) * b ^ j.1
          ∂(excMeasure n) :=
        integral_mono_ae (integrable_excMeasure n _) (integrable_excMeasure n _) hpt_ae
    _ = ∑ j : Fin r,
          ((∫ c, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) ∂(excMeasure n)) /
            (n : ℝ)) * b ^ j.1 := by
        rw [integral_finset_sum_excMeasure Finset.univ _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfn :
            (fun c ↦ ((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) / (n : ℝ)) *
              b ^ j.1) =
            (fun c ↦ (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) *
              ((n : ℝ)⁻¹ * b ^ j.1)) := by
          ext c; ring
        rw [hfn, integral_mul_const]; ring
    _ ≤ ∑ j : Fin r, (B / (n : ℝ)) * b ^ j.1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ?_ hn_pos.le) (pow_nonneg hb0 _)
        have hpush_j :
            ∫ c, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) c : ℝ) ∂(excMeasure n) =
            ∫ ω, (centeredPoissonWalk X ((ι j).1 + 1) ω : ℝ) ∂(P[|excursionEvent X]) := by
          rw [← hmap_cond, integral_map hXae_cond Measurable.of_discrete.aestronglyMeasurable]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          simp [centeredPoissonWalk_def, canonWalkCoord]
        rw [hpush_j]
        exact hS_bound j
    _ = (B / (n : ℝ)) * ∑ j : Fin r, b ^ j.1 := by rw [← Finset.mul_sum]

private lemma geom_sum_le_inv_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (r : ℕ) :
    ∑ j : Fin r, b ^ j.1 ≤ (1 - b)⁻¹ := by
  have hsub_pos : 0 < 1 - b := by linarith
  have hsum_range : ∑ j : Fin r, b ^ j.1 = ∑ m ∈ Finset.range r, b ^ m :=
    Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_range.mpr j.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_range, ← one_div]
  have hgeom := geom_sum_mul_neg b r
  have hr_nn : 0 ≤ b ^ r := pow_nonneg hb0 r
  exact (le_div_iff₀ hsub_pos).mpr (by linarith)

private noncomputable def bellinPartitionBoundary (n k M m : ℕ) : ℝ :=
  if m = 0 then 1
  else if m ≤ M + 1 then (n : ℝ) - (k : ℝ) ^ (bellinAlpha ^ (m - 1))
  else if m = M + 2 then (n : ℝ) - (n : ℝ) / (k : ℝ)
  else (n : ℝ) + 1

private lemma interval_decomposition_mid_sum_bound {n k M : ℕ} {C₂ : ℝ}
    (hk : k ≤ n) (hk32 : 32 * (k : ℝ) ≤ (n : ℝ))
    (hsqrt4 : 4 * Real.sqrt (n : ℝ) ≤ (k : ℝ))
    (hC₂_pos : 0 < C₂)
    (hC₂_pow : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n k d : ℕ},
      2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d → ∀ {X : Fin (n + 1) → Ω → ℕ},
        iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
        ∫ ω, (centeredPoissonWalk X (n - k) ω : ℝ) ^ d ∂(P[|excursionEvent X]) ≤
          ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₂ * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2))
    (hM_ge : (n : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (bellinAlpha ^ M))
    (hM_lt : (k : ℝ) ^ (bellinAlpha ^ (M + 1)) < (n : ℝ) / (k : ℝ))
    (u : Fin k → Fin n) (part : Fin k → ℕ)
    (hpart_spec : ∀ r : Fin k, part r ∈ Finset.range (M + 3) ∧
      bellinPartitionBoundary n k M (part r) ≤ (((u r).1 + 1 : ℕ) : ℝ) ∧
      (((u r).1 + 1 : ℕ) : ℝ) < bellinPartitionBoundary n k M (part r + 1)) :
    let J : ℕ → Finset (Fin k) := fun m ↦ Finset.univ.filter fun r ↦ part r = m
    let W : ℕ → (Fin (n + 1) → ℕ) → ℝ := fun m ω ↦
      ∏ r ∈ J m, (((centeredPoissonWalk (canonWalkCoord n)
        ((u r).1 + 1) ω : ℝ) + (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))
    let Z : ℕ → ℝ := fun m ↦ ∏ r ∈ J m, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))
    ∑ m ∈ Finset.Icc 1 (M + 1), |∫ ω, W m ω ∂(excMeasure n) - Z m| ≤
      20 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
  intro J W Z
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hk0 : k = 0 := by omega
    rw [hn0, hk0, Nat.cast_zero, zero_div,
      Real.zero_rpow (pow_ne_zero _ (by linarith [bellinAlpha_mem_Ioo.1]))] at hM_lt
    exact lt_irrefl _ hM_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkn_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hk
  have hkn_le32 : (k : ℝ) / (n : ℝ) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  let α : ℝ := bellinAlpha
  have hα_lo : (1 / 2 : ℝ) < α := bellinAlpha_mem_Ioo.1
  have hα_hi : α < 1 := bellinAlpha_mem_Ioo.2
  have hα_19 : (19 / 100 : ℝ) < α - 1 / 2 := bellinAlpha_sub_half_gt
  have hlaw_pi := hasLaw_canonWalkCoord n
  have hindep_pi := iIndepFun_canonWalkCoord n
  have hmid_bound : ∀ s ∈ Finset.range (M + 1),
      |∫ ω, W (M + 1 - s) ω ∂(excMeasure n) - Z (M + 1 - s)| ≤
        4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) := by
    intro s hs
    have hs_le : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let m := M + 1 - s
    have hm1 : 1 ≤ m := by omega
    have hm_le : m ≤ M + 1 := by omega
    have hm_sub : m - 1 = M - s := by omega
    let eJ := ((J m).equivFin).symm
    let ι : Fin (J m).card → Fin n := fun j ↦ u (eJ j).1
    have hreidx : |∫ ω, W m ω ∂(excMeasure n) - Z m| =
        |∫ ω, (∏ j : Fin (J m).card,
              (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ) +
                (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
            ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) -
          ∏ j : Fin (J m).card, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))| := by
      dsimp only [W, Z]
      have h1 : (fun ω ↦ ∏ r ∈ J m, (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
            (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))) =
          (fun ω ↦ ∏ j : Fin (J m).card,
            (((centeredPoissonWalk (canonWalkCoord n) ((u (eJ j).1).1 + 1) ω : ℝ) +
              (((u (eJ j).1).1 + 1 : ℕ) : ℝ)) / (n : ℝ))) := funext fun ω ↦ by
        rw [← Finset.prod_coe_sort (J m)]; exact (Fintype.prod_equiv eJ _ _ fun _ ↦ rfl).symm
      have h2 : (∏ r ∈ J m, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
          ∏ j : Fin (J m).card, ((((u (eJ j).1).1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Finset.prod_coe_sort (J m)]; exact (Fintype.prod_equiv eJ _ _ fun _ ↦ rfl).symm
      rw [h1, h2]; rfl
    rw [hreidx]
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
      have : (n : ℝ) / (k : ℝ) < (k : ℝ) := by
        rw [div_lt_iff₀ hk_pos]; nlinarith [Real.sq_sqrt hn_pos.le]
      linarith
    have hα_pow_pos : ∀ r : ℕ, 0 < α ^ r := fun r ↦ pow_pos (by linarith) r
    have hα_pow_le1 : ∀ r : ℕ, α ^ r ≤ 1 := fun r ↦ pow_le_one₀ (by linarith) hα_hi.le
    have hk_rpow_le : ∀ r : ℕ, (k : ℝ) ^ (α ^ r) ≤ (k : ℝ) := fun r ↦
      (Real.rpow_le_rpow_of_exponent_le hk_gt1.le (hα_pow_le1 r)).trans_eq (Real.rpow_one _)
    have hk_rpow_pos : ∀ r : ℕ, 0 < (k : ℝ) ^ (α ^ r) := fun r ↦ Real.rpow_pos_of_pos hk_pos _
    let βm : ℝ := 1 - (k : ℝ) ^ (α ^ m) / (n : ℝ)
    have hβm_0 : 0 ≤ βm := by
      dsimp [βm]; rw [sub_nonneg, div_le_one hn_pos]
      exact (hk_rpow_le m).trans (by exact_mod_cast hk)
    have hβm_lt1 : βm < 1 := by
      dsimp [βm]; have : 0 < (k : ℝ) ^ (α ^ m) / (n : ℝ) := div_pos (hk_rpow_pos m) hn_pos
      linarith
    have hι_le : ∀ j : Fin (J m).card, (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ βm := by
      intro j
      have hpartm : part (eJ j).1 = m := (Finset.mem_filter.mp (eJ j).2).2
      have hlt := (hpart_spec (eJ j).1).2.2
      rw [hpartm] at hlt
      have hb_upper : bellinPartitionBoundary n k M (m + 1) ≤ (n : ℝ) - (k : ℝ) ^ (α ^ m) := by
        dsimp [bellinPartitionBoundary, α]
        split_ifs with hle heq2
        · simp
        · have hm_eq : m = M + 1 := by omega
          rw [hm_eq]; linarith [hM_lt]
        · omega
      dsimp [ι, βm]
      rw [div_le_iff₀ hn_pos, sub_mul, one_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
    let Bm : ℝ := 4 * Real.sqrt C₂ * (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s))
    have hS_bound : ∀ j : Fin (J m).card,
        ∫ ω, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ)
          ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) ≤ Bm := by
      intro j
      have hpartm : part (eJ j).1 = m := (Finset.mem_filter.mp (eJ j).2).2
      have hge := (hpart_spec (eJ j).1).2.1
      rw [hpartm] at hge; dsimp [bellinPartitionBoundary] at hge
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, hm_le, ↓reduceIte, hm_sub] at hge
      let t := n - ((ι j).1 + 1)
      have hlt_n_strict : (u (eJ j).1).1 + 1 < n := by
        have hlt := (hpart_spec (eJ j).1).2.2
        rw [hpartm] at hlt
        have hb_upper :
            bellinPartitionBoundary n k M (m + 1) ≤ (n : ℝ) - (k : ℝ) ^ (bellinAlpha ^ m) := by
          dsimp [bellinPartitionBoundary, α]
          split_ifs with hle heq2
          · simp
          · have hm_eq : m = M + 1 := by omega
            rw [hm_eq]; linarith [hM_lt]
          · omega
        have hlt_R : (((u (eJ j).1).1 + 1 : ℕ) : ℝ) < (n : ℝ) := by
          linarith [hk_rpow_pos m]
        exact Nat.cast_lt.mp hlt_R
      have ht1 : 1 ≤ t := by dsimp [t, ι]; omega
      have htn : t ≤ n - 1 := Nat.sub_le_sub_left (Nat.le_add_left 1 _) n
      have hsub_t : n - t = (ι j).1 + 1 := by dsimp [t, ι]; omega
      have ht_le_pow : (t : ℝ) ≤ (k : ℝ) ^ (α ^ (M - s)) := by
        have hcast : (t : ℝ) = (n : ℝ) - (((ι j).1 + 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
        dsimp [ι, α] at hcast ⊢; linarith
      have hratio_le : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 := by
        have hle2 : (n : ℝ) / ((n - t : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 1 ≤ n - t))]
          have hnt_ge : (n : ℝ) - (k : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
            rw [hsub_t]; dsimp [ι]; linarith [hk_rpow_le (M - s)]
          linarith
        calc ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
            ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle2 (by positivity)
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hpow2 := hC₂_pow (by omega : 2 ≤ n) ht1 htn (le_refl 1) hindep_pi hlaw_pi
      conv_lhs at hpow2 => rw [hsub_t]
      simp only [pow_one, Nat.cast_one, mul_one] at hpow2
      have hsqrt_t : (C₂ * (t : ℝ)) ^ (1 / 2 : ℝ) ≤
          Real.sqrt C₂ * (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) := by
        rw [Real.mul_rpow hC₂_pos.le (Nat.cast_nonneg t), ← Real.sqrt_eq_rpow]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        calc (t : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((k : ℝ) ^ (α ^ (M - s))) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le_pow (by positivity)
          _ = (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) := by
              rw [← Real.rpow_mul hk_pos.le]; congr 1; ring
      dsimp [Bm]
      calc ∫ ω, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ)
              ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)])
          ≤ ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₂ * (t : ℝ)) ^ (1 / 2 : ℝ) := hpow2
        _ ≤ 4 * (Real.sqrt C₂ * (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s))) :=
            mul_le_mul hratio_le hsqrt_t (by positivity) (by norm_num)
        _ = 4 * Real.sqrt C₂ * (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) := by ring
    have hblk := interval_partition_block_bound hindep_pi hlaw_pi ι hβm_0 hι_le Bm hS_bound
    have hgeom := geom_sum_le_inv_one_sub hβm_0 hβm_lt1 (J m).card
    have hinv_eq : (1 - βm)⁻¹ = (n : ℝ) / (k : ℝ) ^ (α ^ m) := by
      dsimp [βm]; rw [sub_sub_cancel, inv_div]
    have hpow_comb :
        (Bm / (n : ℝ)) * ((n : ℝ) / (k : ℝ) ^ (α ^ m)) =
        4 * Real.sqrt C₂ * (k : ℝ) ^ (-((α - 1 / 2) * α ^ (M - s))) := by
      dsimp [Bm]
      have hm_eq_succ : m = (M - s) + 1 := by omega
      have hsub_rpow :
          (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) / (k : ℝ) ^ (α ^ m) =
          (k : ℝ) ^ (-((α - 1 / 2) * α ^ (M - s))) := by
        rw [← Real.rpow_sub hk_pos]; congr 1; rw [hm_eq_succ, pow_succ]; ring
      calc (4 * Real.sqrt C₂ * (k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) / (n : ℝ)) *
              ((n : ℝ) / (k : ℝ) ^ (α ^ m))
          = 4 * Real.sqrt C₂ *
              ((k : ℝ) ^ ((1 / 2 : ℝ) * α ^ (M - s)) / (k : ℝ) ^ (α ^ m)) := by
            field_simp [hn_pos.ne', (hk_rpow_pos m).ne']
        _ = 4 * Real.sqrt C₂ * (k : ℝ) ^ (-((α - 1 / 2) * α ^ (M - s))) := by rw [hsub_rpow]
    have hnk_iter :
        (k : ℝ) ^ (-((α - 1 / 2) * α ^ (M - s))) ≤
        ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) := by
      have hM_split : α ^ M = α ^ (M - s) * α ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs_le]
      have hbase_le : ((n : ℝ) / (k : ℝ)) ^ (α ^ s)⁻¹ ≤ (k : ℝ) ^ (α ^ (M - s)) := by
        calc ((n : ℝ) / (k : ℝ)) ^ (α ^ s)⁻¹
            ≤ ((k : ℝ) ^ (α ^ M)) ^ (α ^ s)⁻¹ :=
              Real.rpow_le_rpow (by positivity) hM_ge (by positivity)
          _ = (k : ℝ) ^ (α ^ M * (α ^ s)⁻¹) := (Real.rpow_mul hk_pos.le _ _).symm
          _ = (k : ℝ) ^ (α ^ (M - s)) := by
              congr 1; rw [hM_split, mul_inv_cancel_right₀ (hα_pow_pos s).ne']
      have hinv_rpow : ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) =
          (((n : ℝ) / (k : ℝ)) ^ (α ^ s)⁻¹) ^ (-(α - 1 / 2)) := by
        have hflip : (k : ℝ) / (n : ℝ) = ((n : ℝ) / (k : ℝ))⁻¹ := (inv_div _ _).symm
        rw [hflip, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hrpow_rhs : ((k : ℝ) ^ (α ^ (M - s))) ^ (α - 1 / 2) =
          (k : ℝ) ^ ((α - 1 / 2) * α ^ (M - s)) := by
        rw [← Real.rpow_mul hk_pos.le]; congr 1; ring
      rw [hinv_rpow, Real.rpow_neg hk_pos.le, Real.rpow_neg (by positivity), ← hrpow_rhs]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) hbase_le (by linarith : 0 ≤ α - 1 / 2))
    calc _ ≤ (Bm / (n : ℝ)) * ∑ j : Fin (J m).card, βm ^ j.1 := hblk
      _ ≤ (Bm / (n : ℝ)) * (1 - βm)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by dsimp [Bm]; positivity)
      _ = 4 * Real.sqrt C₂ * (k : ℝ) ^ (-((α - 1 / 2) * α ^ (M - s))) := by
          rw [hinv_eq, hpow_comb]
      _ ≤ 4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) :=
          mul_le_mul_of_nonneg_left hnk_iter (by positivity)
  have hbij :
      ∑ m ∈ Finset.Icc 1 (M + 1), |∫ ω, W m ω ∂(excMeasure n) - Z m| =
      ∑ s ∈ Finset.range (M + 1),
        |∫ ω, W (M + 1 - s) ω ∂(excMeasure n) - Z (M + 1 - s)| := by
    refine Finset.sum_bij (fun m _ ↦ M + 1 - m)
      (fun m hm ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hm with ⟨hlo, hhi⟩; omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        rcases Finset.mem_Icc.mp hm₁ with ⟨hlo1, hhi1⟩
        rcases Finset.mem_Icc.mp hm₂ with ⟨hlo2, hhi2⟩; omega)
      (fun s hs ↦ ⟨M + 1 - s, Finset.mem_Icc.mpr ⟨by
        have := Finset.mem_range.mp hs; omega, by
        have := Finset.mem_range.mp hs; omega⟩, by
        have := Finset.mem_range.mp hs; omega⟩)
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hlo, hhi⟩
        have hsub : M + 1 - (M + 1 - m) = m := by omega
        rw [hsub])
  rw [hbij]
  let r₀ : ℝ := ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ)
  have hr₀_0 : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_le : r₀ ≤ 3 / 4 := by
    dsimp [r₀]
    have h32 : ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) ≤ (1 / 32 : ℝ) ^ (19 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hkn_le32 (by positivity)
    have h6 : ((3 / 4 : ℝ) ^ (6 : ℝ)) = (3 / 4 : ℝ) ^ (6 : ℕ) := Real.rpow_natCast _ 6
    have hnum : (1 / 32 : ℝ) ^ (19 / 100 : ℝ) ≤ (3 / 4 : ℝ) := by
      calc (1 / 32 : ℝ) ^ (19 / 100 : ℝ)
          ≤ ((3 / 4 : ℝ) ^ (6 : ℝ)) ^ (19 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by rw [h6]; norm_num) (by positivity)
        _ = (3 / 4 : ℝ) ^ ((6 : ℝ) * (19 / 100 : ℝ)) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ ≤ (3 / 4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 3 / 4 := Real.rpow_one _
    linarith
  have hterm_s : ∀ s ∈ Finset.range (M + 1),
      ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) ≤ r₀ ^ max 1 s := by
    intro s _
    have hexp_ge : (19 / 100 : ℝ) * (max 1 s : ℕ) ≤ (α - 1 / 2) * (α ^ s)⁻¹ := by
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · simp; linarith
      · rw [Nat.max_eq_right hs1]
        have hinv_s := natCast_le_bellinAlpha_inv_pow hs1
        nlinarith
    dsimp [r₀]
    rw [← Real.rpow_natCast (((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ)) (max 1 s)]
    calc ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹)
        ≤ ((k : ℝ) / (n : ℝ)) ^ ((19 / 100 : ℝ) * ((max 1 s : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 hexp_ge
      _ = (((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ)) ^ ((max 1 s : ℕ) : ℝ) :=
          Real.rpow_mul (by positivity) _ _
  have hsum_r₀ : ∑ s ∈ Finset.range (M + 1), r₀ ^ max 1 s ≤ 5 * r₀ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.max_eq_left (Nat.zero_le _), pow_one]
    have htail : ∑ m ∈ Finset.range M, r₀ ^ max 1 (m + 1) = r₀ * ∑ m ∈ Finset.range M, r₀ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.max_eq_right (by omega : 1 ≤ m + 1), pow_succ']
    rw [htail]
    have hgeom_M : ∑ m ∈ Finset.range M, r₀ ^ m ≤ 4 := by
      have hle1 : ∑ m ∈ Finset.range M, r₀ ^ m ≤ 1 / (1 - r₀) := by
        have hgeom_eq := geom_sum_mul_neg r₀ M
        have hrpow_nn : 0 ≤ r₀ ^ M := pow_nonneg hr₀_0 M
        rw [le_div_iff₀ (by linarith : 0 < 1 - r₀)]; linarith
      have hdiv4 : 1 / (1 - r₀) ≤ 4 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - r₀)]; linarith
      linarith
    nlinarith
  calc ∑ s ∈ Finset.range (M + 1),
          |∫ ω, W (M + 1 - s) ω ∂(excMeasure n) - Z (M + 1 - s)|
      ≤ ∑ s ∈ Finset.range (M + 1),
          4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) :=
        Finset.sum_le_sum hmid_bound
    _ = 4 * Real.sqrt C₂ *
          ∑ s ∈ Finset.range (M + 1), ((k : ℝ) / (n : ℝ)) ^ ((α - 1 / 2) * (α ^ s)⁻¹) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * Real.sqrt C₂ * ∑ s ∈ Finset.range (M + 1), r₀ ^ max 1 s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_s) (by positivity)
    _ ≤ 4 * Real.sqrt C₂ * (5 * r₀) :=
        mul_le_mul_of_nonneg_left hsum_r₀ (by positivity)
    _ = 20 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by dsimp [r₀]; ring

private lemma interval_decomposition_pointwise_bound {n k M : ℕ} {C₁ C₂ : ℝ}
    (hn256 : 256 ≤ n) (hk : k ≤ n) (hk32 : 32 * (k : ℝ) ≤ (n : ℝ))
    (hsqrt4 : 4 * Real.sqrt (n : ℝ) ≤ (k : ℝ))
    (hC₁_pos : 0 < C₁)
    (hC₁_pow : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n k d : ℕ},
      k ≤ n → 1 ≤ d → ∀ {X : Fin (n + 1) → Ω → ℕ},
        iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
        ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[|excursionEvent X]) ≤
          (C₁ * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d)
    (hC₂_pos : 0 < C₂)
    (hC₂_pow : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n k d : ℕ},
      2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d → ∀ {X : Fin (n + 1) → Ω → ℕ},
        iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
        ∫ ω, (centeredPoissonWalk X (n - k) ω : ℝ) ^ d ∂(P[|excursionEvent X]) ≤
          ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₂ * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2))
    (hM_ge : (n : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (bellinAlpha ^ M))
    (hM_lt : (k : ℝ) ^ (bellinAlpha ^ (M + 1)) < (n : ℝ) / (k : ℝ))
    (u : Fin k → Fin n) :
    |∫ ω, (∏ r : Fin k,
        ((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
          (((u r).1 + 1 : ℕ) : ℝ)))
        ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) -
      ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)| / (n : ℝ) ^ k ≤
    C₁ * (Real.sqrt (n : ℝ) / (k : ℝ)) +
      20 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) +
      4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    simp [this] at hk_pos
  have hk_32_nat : 32 * k ≤ n := by exact_mod_cast hk32
  have hkn_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hk
  let α : ℝ := bellinAlpha
  have hα_hi : α < 1 := bellinAlpha_mem_Ioo.2
  have hlaw_pi := hasLaw_canonWalkCoord n
  have hindep_pi := iIndepFun_canonWalkCoord n
  let b := bellinPartitionBoundary n k M
  have hb_cover : ∀ x : Fin n, ∃ m ∈ Finset.range (M + 3),
      b m ≤ ((x.1 + 1 : ℕ) : ℝ) ∧ ((x.1 + 1 : ℕ) : ℝ) < b (m + 1) := by
    intro x
    have hx_lo : b 0 ≤ ((x.1 + 1 : ℕ) : ℝ) := by
      dsimp [b, bellinPartitionBoundary]; exact_mod_cast (by omega : 1 ≤ x.1 + 1)
    have hx_hi : ((x.1 + 1 : ℕ) : ℝ) < b (M + 3) := by
      dsimp [b, bellinPartitionBoundary]
      simp only [show ¬M + 3 ≤ M + 1 by omega, show M + 3 ≠ M + 2 by omega, ↓reduceIte]
      have : x.1 + 1 < n + 1 := by omega
      exact_mod_cast this
    let S := (Finset.range (M + 4)).filter fun m ↦ b m ≤ ((x.1 + 1 : ℕ) : ℝ)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx_lo⟩⟩
    let m := S.max' hS_ne
    have hm_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
    have hm_lt_3 : m < M + 3 := by
      have hm_le : m ≤ M + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem.1)
      rcases eq_or_lt_of_le hm_le with heq | hlt
      · have hbm : b m ≤ ((x.1 + 1 : ℕ) : ℝ) := hm_mem.2
        rw [heq] at hbm
        linarith
      · exact hlt
    refine ⟨m, Finset.mem_range.mpr hm_lt_3, hm_mem.2, ?_⟩
    by_contra hnot
    push Not at hnot
    have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have := S.le_max' (m + 1) hm1_mem
    omega
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hdiv_eq :
      |∫ ω, (∏ r : Fin k,
          ((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
            (((u r).1 + 1 : ℕ) : ℝ)))
          ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) -
        ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)| / (n : ℝ) ^ k =
      |∫ ω, (∏ r : Fin k,
            (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
              (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂(excMeasure n) -
        ∏ r : Fin k, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))| := by
    conv_rhs =>
      simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pow_pos)]; rfl
  rw [hdiv_eq]
  let part : Fin k → ℕ := fun r ↦ Classical.choose (hb_cover (u r))
  have hpart_spec : ∀ r : Fin k, part r ∈ Finset.range (M + 3) ∧
      b (part r) ≤ (((u r).1 + 1 : ℕ) : ℝ) ∧ (((u r).1 + 1 : ℕ) : ℝ) < b (part r + 1) :=
    fun r ↦ Classical.choose_spec (hb_cover (u r))
  let J : ℕ → Finset (Fin k) := fun m ↦ Finset.univ.filter fun r ↦ part r = m
  have hdisj_J : Set.PairwiseDisjoint (Finset.range (M + 3) : Set ℕ) J := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion_J : (Finset.range (M + 3)).biUnion J = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, J]
    exact ⟨part r, Finset.mem_range.mp (hpart_spec r).1, rfl⟩
  let W : ℕ → (Fin (n + 1) → ℕ) → ℝ := fun m ω ↦
    ∏ r ∈ J m, (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
      (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))
  let Z : ℕ → ℝ := fun m ↦ ∏ r ∈ J m, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))
  have hprod_W : ∀ ω, (∏ r : Fin k,
        (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
          (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))) =
      ∏ m ∈ Finset.range (M + 3), W m ω := fun ω ↦ by
    rw [← hunion_J, Finset.prod_biUnion hdisj_J]
  have hprod_Z : (∏ r : Fin k, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
      ∏ m ∈ Finset.range (M + 3), Z m := by
    rw [← hunion_J, Finset.prod_biUnion hdisj_J]
  let eR : Fin (M + 3) ≃ ↥(Finset.range (M + 3)) :=
    { toFun := fun m ↦ ⟨m.1, Finset.mem_range.mpr m.2⟩
      invFun := fun m ↦ ⟨m.1, Finset.mem_range.mp m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hae_mem : ∀ᵐ c ∂(excMeasure n), c ∈ excursionEvent (canonWalkCoord n) := by
    rw [ae_iff, excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete]
    have hemp_set : ({a | a ∉ excursionEvent (canonWalkCoord n)} ∩
        excursionEvent (canonWalkCoord n)) = ∅ := by ext c; simp
    rw [hemp_set, measure_empty, mul_zero]
  have hsep_ae : ∀ᵐ ω ∂(excMeasure n),
      |∏ m ∈ Finset.range (M + 3), W m ω - ∏ m ∈ Finset.range (M + 3), Z m| ≤
        ∑ m ∈ Finset.range (M + 3), |W m ω - Z m| := by
    filter_upwards [hae_mem] with ω hω
    have hW_le1 : ∀ m : Fin (M + 3), |W (eR m).1 ω| ≤ 1 := by
      intro m; dsimp [W]; rw [Finset.abs_prod]
      refine finset_prod_le_one_of_nonneg _ _ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
      have hS_nn : 0 ≤ (centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) := by
        exact_mod_cast centeredPoissonWalk_nonneg_of_mem_excursionEvent hω
          (by omega : (u r).1 + 1 ≤ n)
      rw [abs_of_nonneg (div_nonneg (add_nonneg hS_nn (by positivity)) hn_pos.le),
        div_le_one hn_pos]
      have hle_n : ((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℤ) +
          (((u r).1 + 1 : ℕ) : ℤ)) ≤ (n : ℤ) :=
        centeredPoissonWalk_add_le_of_mem_excursionEvent hω (by omega : (u r).1 + 1 ≤ n)
      exact_mod_cast hle_n
    have hZ_le1 : ∀ m : Fin (M + 3), |Z (eR m).1| ≤ 1 := fun m ↦ by
      dsimp [Z]; rw [Finset.abs_prod]
      refine finset_prod_le_one_of_nonneg _ _ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
      rw [abs_of_nonneg (by positivity), div_le_one hn_pos]
      exact_mod_cast (by omega : (u r).1 + 1 ≤ n)
    have hbill := abs_prod_sub_prod_le_sum_mul_pow
      (fun m : Fin (M + 3) ↦ W (eR m).1 ω) (fun m : Fin (M + 3) ↦ Z (eR m).1)
      zero_le_one zero_le_one hW_le1 hZ_le1
    simp only [one_pow, mul_one] at hbill
    rw [← Finset.prod_coe_sort (Finset.range (M + 3)) (fun m ↦ W m ω),
      ← Finset.prod_coe_sort (Finset.range (M + 3)) Z,
      ← Finset.sum_coe_sort (Finset.range (M + 3)) (fun m ↦ |W m ω - Z m|),
      ← Fintype.prod_equiv eR _ _ fun _ ↦ rfl,
      ← Fintype.prod_equiv eR _ _ fun _ ↦ rfl,
      ← Fintype.sum_equiv eR _ _ fun _ ↦ rfl]
    exact hbill
  have hZ_le_W_ae : ∀ᵐ ω ∂(excMeasure n),
      ∀ m ∈ Finset.range (M + 3), Z m ≤ W m ω := by
    filter_upwards [hae_mem] with ω hω m _
    dsimp [W, Z]
    refine finset_prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ by positivity) fun r _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hS_nn : 0 ≤ (centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) := by
      exact_mod_cast centeredPoissonWalk_nonneg_of_mem_excursionEvent hω
        (by omega : (u r).1 + 1 ≤ n)
    linarith
  have hblock_abs : ∀ m ∈ Finset.range (M + 3),
      ∫ ω, |W m ω - Z m| ∂(excMeasure n) = |∫ ω, W m ω ∂(excMeasure n) - Z m| := by
    intro m hm
    have hae_eq : ∀ᵐ ω ∂(excMeasure n), |W m ω - Z m| = W m ω - Z m := by
      filter_upwards [hZ_le_W_ae] with ω hω
      exact abs_of_nonneg (sub_nonneg.mpr (hω m hm))
    have hconst_m : Z m = ∫ _ω : Fin (n + 1) → ℕ, Z m ∂(excMeasure n) := by
      simp [integral_const, probReal_univ]
    have hdiff_eq : ∫ ω, (W m ω - Z m) ∂(excMeasure n) =
        ∫ ω, W m ω ∂(excMeasure n) - Z m := by
      rw [integral_sub (integrable_excMeasure n _) (integrable_excMeasure n _), ← hconst_m]
    have hnonneg_int : 0 ≤ ∫ ω, W m ω ∂(excMeasure n) - Z m := by
      rw [← hdiff_eq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hZ_le_W_ae] with ω hω
      exact sub_nonneg.mpr (hω m hm)
    rw [integral_congr_ae hae_eq, hdiff_eq, abs_of_nonneg hnonneg_int]
  have hblock_reidx : ∀ m : ℕ,
      let eJ : Fin (J m).card ≃ ↥(J m) := ((J m).equivFin).symm
      let ι : Fin (J m).card → Fin n := fun j ↦ u (eJ j).1
      |∫ ω, W m ω ∂(excMeasure n) - Z m| =
      |∫ ω, (∏ j : Fin (J m).card,
            (((centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ) +
              (((ι j).1 + 1 : ℕ) : ℝ)) / (n : ℝ)))
          ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) -
        ∏ j : Fin (J m).card, ((((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ))| := by
    intro m; dsimp only [W, Z]
    let eJ : Fin (J m).card ≃ ↥(J m) := ((J m).equivFin).symm
    have h1 : ∀ ω, (∏ r ∈ J m, (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
          (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))) =
        ∏ j : Fin (J m).card,
          (((centeredPoissonWalk (canonWalkCoord n) ((u (eJ j).1).1 + 1) ω : ℝ) +
            (((u (eJ j).1).1 + 1 : ℕ) : ℝ)) / (n : ℝ)) := fun ω ↦ by
      rw [← Finset.prod_coe_sort (J m)]; exact (Fintype.prod_equiv eJ _ _ fun _ ↦ rfl).symm
    have h2 : (∏ r ∈ J m, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        ∏ j : Fin (J m).card, ((((u (eJ j).1).1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Finset.prod_coe_sort (J m)]; exact (Fintype.prod_equiv eJ _ _ fun _ ↦ rfl).symm
    simp_rw [h1, h2]; rfl
  have hm0_bound : |∫ ω, W 0 ω ∂(excMeasure n) - Z 0| ≤
      C₁ * (Real.sqrt (n : ℝ) / (k : ℝ)) := by
    rw [hblock_reidx 0]
    let eJ := ((J 0).equivFin).symm
    let ι : Fin (J 0).card → Fin n := fun j ↦ u (eJ j).1
    let β₀ : ℝ := 1 - (k : ℝ) / (n : ℝ)
    have hβ₀_0 : 0 ≤ β₀ := sub_nonneg.mpr hkn_le1
    have hβ₀_lt1 : β₀ < 1 := by
      dsimp [β₀]
      have : 0 < (k : ℝ) / (n : ℝ) := by positivity
      linarith
    have hι_le : ∀ j : Fin (J 0).card, (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ β₀ := by
      intro j
      have hpart0 : part (eJ j).1 = 0 := (Finset.mem_filter.mp (eJ j).2).2
      have hlt := (hpart_spec (eJ j).1).2.2
      rw [hpart0] at hlt; dsimp [b, bellinPartitionBoundary] at hlt
      simp only [pow_zero, Real.rpow_one] at hlt
      dsimp [ι, β₀]
      rw [div_le_iff₀ hn_pos, sub_mul, one_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
    have hS_bound : ∀ j : Fin (J 0).card,
        ∫ ω, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ)
          ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) ≤
          C₁ * Real.sqrt (n : ℝ) := by
      intro j
      have hpow1 := hC₁_pow (by omega : (ι j).1 + 1 ≤ n) (le_refl 1) hindep_pi hlaw_pi
      simp only [pow_one, Nat.cast_one, mul_one] at hpow1
      exact hpow1.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (ι j).1 + 1 ≤ n))) hC₁_pos.le)
    have hblk := interval_partition_block_bound hindep_pi hlaw_pi ι hβ₀_0 hι_le
      (C₁ * Real.sqrt (n : ℝ)) hS_bound
    have hgeom := geom_sum_le_inv_one_sub hβ₀_0 hβ₀_lt1 (J 0).card
    have hinv_eq : (1 - β₀)⁻¹ = (n : ℝ) / (k : ℝ) := by
      dsimp [β₀]; rw [sub_sub_cancel, inv_div]
    calc _ ≤ (C₁ * Real.sqrt (n : ℝ) / (n : ℝ)) * ∑ j : Fin (J 0).card, β₀ ^ j.1 := hblk
      _ ≤ (C₁ * Real.sqrt (n : ℝ) / (n : ℝ)) * (1 - β₀)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C₁ * (Real.sqrt (n : ℝ) / (k : ℝ)) := by
          rw [hinv_eq]; field_simp [hn_pos.ne', hk_pos.ne']
  have hsum_mid :
      ∑ m ∈ Finset.Icc 1 (M + 1), |∫ ω, W m ω ∂(excMeasure n) - Z m| ≤
        20 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) :=
    interval_decomposition_mid_sum_bound hk hk32 hsqrt4 hC₂_pos hC₂_pow hM_ge hM_lt u part
      hpart_spec
  have hlast_bound : |∫ ω, W (M + 2) ω ∂(excMeasure n) - Z (M + 2)| ≤
      4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
    rw [hblock_reidx (M + 2)]
    let eJ := ((J (M + 2)).equivFin).symm
    let ι : Fin (J (M + 2)).card → Fin n := fun j ↦ u (eJ j).1
    have hι_le : ∀ j : Fin (J (M + 2)).card, (((ι j).1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := fun j ↦ by
      rw [div_le_one hn_pos]; exact_mod_cast (by omega : (ι j).1 + 1 ≤ n)
    let Blast : ℝ := 4 * Real.sqrt C₂ * Real.sqrt ((n : ℝ) / (k : ℝ))
    have hS_bound : ∀ j : Fin (J (M + 2)).card,
        ∫ ω, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ)
          ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) ≤ Blast := by
      intro j
      have hpart_last : part (eJ j).1 = M + 2 := (Finset.mem_filter.mp (eJ j).2).2
      have hge := (hpart_spec (eJ j).1).2.1
      rw [hpart_last] at hge; dsimp [b, bellinPartitionBoundary] at hge
      simp only [show ¬M + 2 ≤ M + 1 by omega, ↓reduceIte] at hge
      let t := n - ((ι j).1 + 1)
      rcases Nat.eq_zero_or_pos t with ht0 | ht1
      · have heq_n : (ι j).1 + 1 = n := by omega
        rw [heq_n]
        have hae0 : ∀ᵐ ω ∂(excMeasure n),
            (centeredPoissonWalk (canonWalkCoord n) n ω : ℝ) = 0 := by
          filter_upwards [hae_mem] with ω hω
          rw [centeredPoissonWalk_n_eq_zero_of_mem_excursionEvent hω, Int.cast_zero]
        change ∫ ω, (centeredPoissonWalk (canonWalkCoord n) n ω : ℝ) ∂(excMeasure n) ≤ Blast
        rw [integral_eq_zero_of_ae hae0]; dsimp [Blast]; positivity
      · have hlt_n : (ι j).1 + 1 ≤ n := (ι j).2
        have htn : t ≤ n - 1 := by omega
        have hsub_t : n - t = (ι j).1 + 1 := by omega
        have ht_le_nk : (t : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
          have hcast : (t : ℝ) = (n : ℝ) - (((ι j).1 + 1 : ℕ) : ℝ) := Nat.cast_sub hlt_n
          dsimp [ι] at hcast; linarith
        have hratio_le : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 := by
          have hle2 : (n : ℝ) / ((n - t : ℕ) : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 1 ≤ n - t))]
            have hnt_ge : (n : ℝ) - (n : ℝ) / (k : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
              rw [hsub_t]; dsimp [ι]; exact hge
            have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
              exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ^ 2 ≤ n))
            have hnk_le_half : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 2 := by
              rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
              have : (2 : ℝ) ≤ (k : ℝ) := by linarith
              nlinarith
            linarith
          calc ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
              ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle2 (by positivity)
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        have hpow2 := hC₂_pow (by omega : 2 ≤ n) ht1 htn (le_refl 1) hindep_pi hlaw_pi
        conv_lhs at hpow2 => rw [hsub_t]
        simp only [pow_one, Nat.cast_one, mul_one] at hpow2
        have hsqrt_t : (C₂ * (t : ℝ)) ^ (1 / 2 : ℝ) ≤
            Real.sqrt C₂ * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
          rw [Real.mul_rpow hC₂_pos.le (Nat.cast_nonneg t), ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_le_nk) (Real.sqrt_nonneg _)
        dsimp [Blast]
        calc ∫ ω, (centeredPoissonWalk (canonWalkCoord n) ((ι j).1 + 1) ω : ℝ)
                ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)])
            ≤ ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                (C₂ * (t : ℝ)) ^ (1 / 2 : ℝ) := hpow2
          _ ≤ 4 * (Real.sqrt C₂ * Real.sqrt ((n : ℝ) / (k : ℝ))) :=
              mul_le_mul hratio_le hsqrt_t (by positivity) (by norm_num)
          _ = 4 * Real.sqrt C₂ * Real.sqrt ((n : ℝ) / (k : ℝ)) := by ring
    have hblk := interval_partition_block_bound hindep_pi hlaw_pi ι zero_le_one hι_le Blast
      hS_bound
    have hcard_le : ((J (M + 2)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_le_univ (J (M + 2)))
    have hsqrt_prod :
        (Blast / (n : ℝ)) * (k : ℝ) = 4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by
      dsimp [Blast]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hn_pos.le _, Real.sqrt_div (Nat.cast_nonneg _) _]
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hsrk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      calc (4 * Real.sqrt C₂ * (Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) / (n : ℝ)) * (k : ℝ)
          = (4 * Real.sqrt C₂ * (Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) /
              (Real.sqrt (n : ℝ) ^ 2)) * (Real.sqrt (k : ℝ) ^ 2) := by rw [hsq_n, hsq_k]
        _ = 4 * Real.sqrt C₂ * (Real.sqrt (k : ℝ) / Real.sqrt (n : ℝ)) := by
            field_simp [hsqrt_pos.ne', hsrk_pos.ne']
    have hrpow_half_le : ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) ≤
        ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 (by norm_num)
    calc _ ≤ (Blast / (n : ℝ)) * ∑ _j : Fin (J (M + 2)).card, (1 : ℝ) ^ _j.1 := hblk
      _ = (Blast / (n : ℝ)) * ((J (M + 2)).card : ℝ) := by simp
      _ ≤ (Blast / (n : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le (by dsimp [Blast]; positivity)
      _ = 4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := hsqrt_prod
      _ ≤ 4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_half_le (by positivity)
  have hsplit_range :
      ∑ m ∈ Finset.range (M + 3), |∫ ω, W m ω ∂(excMeasure n) - Z m| =
      |∫ ω, W 0 ω ∂(excMeasure n) - Z 0| +
        (∑ m ∈ Finset.Icc 1 (M + 1), |∫ ω, W m ω ∂(excMeasure n) - Z m|) +
        |∫ ω, W (M + 2) ω ∂(excMeasure n) - Z (M + 2)| := by
    have hdecomp : Finset.range (M + 3) =
        insert 0 (insert (M + 2) (Finset.Icc 1 (M + 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hdecomp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsub_int :
      ∫ ω, (∏ m ∈ Finset.range (M + 3), W m ω - ∏ m ∈ Finset.range (M + 3), Z m)
        ∂(excMeasure n) =
      (∫ ω, ∏ m ∈ Finset.range (M + 3), W m ω ∂(excMeasure n)) -
        ∏ m ∈ Finset.range (M + 3), Z m := by
    rw [integral_sub (integrable_excMeasure n _) (integrable_excMeasure n _), integral_const,
      probReal_univ, one_smul]
  calc |∫ ω, (∏ r : Fin k, (((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
            (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ))) ∂(excMeasure n) -
        ∏ r : Fin k, ((((u r).1 + 1 : ℕ) : ℝ) / (n : ℝ))|
      = |∫ ω, (∏ m ∈ Finset.range (M + 3), W m ω - ∏ m ∈ Finset.range (M + 3), Z m)
          ∂(excMeasure n)| := by simp_rw [hprod_W, hprod_Z]; rw [← hsub_int]
    _ ≤ ∫ ω, |∏ m ∈ Finset.range (M + 3), W m ω - ∏ m ∈ Finset.range (M + 3), Z m|
          ∂(excMeasure n) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ∑ m ∈ Finset.range (M + 3), |W m ω - Z m| ∂(excMeasure n) :=
        integral_mono_ae (integrable_excMeasure n _) (integrable_excMeasure n _) hsep_ae
    _ = ∑ m ∈ Finset.range (M + 3), ∫ ω, |W m ω - Z m| ∂(excMeasure n) :=
        integral_finset_sum_excMeasure (Finset.range (M + 3)) _
    _ = ∑ m ∈ Finset.range (M + 3), |∫ ω, W m ω ∂(excMeasure n) - Z m| :=
        Finset.sum_congr rfl hblock_abs
    _ = |∫ ω, W 0 ω ∂(excMeasure n) - Z 0| +
          (∑ m ∈ Finset.Icc 1 (M + 1), |∫ ω, W m ω ∂(excMeasure n) - Z m|) +
          |∫ ω, W (M + 2) ω ∂(excMeasure n) - Z (M + 2)| := hsplit_range
    _ ≤ C₁ * (Real.sqrt (n : ℝ) / (k : ℝ)) +
          20 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) +
          4 * Real.sqrt C₂ * ((k : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by linarith

/-- **Kolmogorov distance convergence rate for super-`√n`, sublinear parking prefixes**: if
`k_n ≤ n` for all `n`, `k_n = o(n)`, and `√n = o(k_n)`, then
`d_K(k_n, n) = O(√n / k_n + (k_n / n)^{19/100})`. -/
theorem isBigO_dK_of_isLittleO_of_sqrt_isLittleO {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n : ℕ ↦ (k n : ℝ)) (fun n : ℕ ↦ (n : ℝ)))
    (hsqrt_o : IsLittleO atTop (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (fun n : ℕ ↦ (k n : ℝ))) :
    IsBigO atTop (fun n : ℕ ↦ dK (hk n))
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (k n : ℝ) +
        ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁_pow⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le
  obtain ⟨C₂, hC₂_pos, hC₂_pow⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii
  let Ctot : ℝ := C₁ + 24 * Real.sqrt C₂ + 2
  refine IsBigO.of_bound Ctot ?_
  have hk_ev_32 : ∀ᶠ n : ℕ in atTop, 32 * (k n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [hk_o.bound (by norm_num : (0 : ℝ) < 1 / 32)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
    linarith
  have hsqrt_ev_4 : ∀ᶠ n : ℕ in atTop, 4 * Real.sqrt (n : ℝ) ≤ (k n : ℝ) := by
    filter_upwards [hsqrt_o.bound (by norm_num : (0 : ℝ) < 1 / 4)] with n hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
    linarith
  filter_upwards [eventually_ge_atTop 256, hk_ev_32, hsqrt_ev_4] with n hn256 hk32 hsqrt4
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by linarith
  have hk_32_nat : 32 * k n ≤ n := by exact_mod_cast hk32
  have hkn_le1 : (k n : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hk n
  obtain ⟨M, hM_ge, hM_lt⟩ := exists_max_bellinAlpha_iter hn1 (by omega : 4 * k n ≤ n) hsqrt4
  have hlaw_pi := hasLaw_canonWalkCoord n
  have hindep_pi := iIndepFun_canonWalkCoord n
  have hkol := dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add
    hn1 (hk n) hindep_pi hlaw_pi
  have hsup_le :
      (Finset.univ.sup' (@Finset.univ_nonempty _ _ (nonempty_fin_fun (hk n)))
        fun u : Fin (k n) → Fin n ↦
          |∫ ω, (∏ r : Fin (k n),
              ((centeredPoissonWalk (canonWalkCoord n) ((u r).1 + 1) ω : ℝ) +
                (((u r).1 + 1 : ℕ) : ℝ)))
              ∂((poissonPiMeasure (n + 1))[|excursionEvent (canonWalkCoord n)]) -
            ∏ r : Fin (k n), (((u r).1 + 1 : ℕ) : ℝ)|) / (n : ℝ) ^ (k n) ≤
      C₁ * (Real.sqrt (n : ℝ) / (k n : ℝ)) +
        24 * Real.sqrt C₂ * ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (k n)), Finset.sup'_le_iff]
    intro u _
    have hu := interval_decomposition_pointwise_bound hn256 (hk n) hk32 hsqrt4
      hC₁_pos hC₁_pow hC₂_pos hC₂_pow hM_ge hM_lt u
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (k n))] at hu
    linarith
  have hkn_rpow : (k n : ℝ) / (n : ℝ) ≤ ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
    calc (k n : ℝ) / (n : ℝ) = ((k n : ℝ) / (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hkn_le1 (by norm_num)
  have h2kn : 2 * (k n : ℝ) / (n : ℝ) ≤ 2 * ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hkn_rpow (by norm_num)
  rw [Real.norm_of_nonneg (dK_nonneg (hk n)),
    Real.norm_of_nonneg (by positivity :
      0 ≤ Real.sqrt (n : ℝ) / (k n : ℝ) + ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ))]
  have h1 : 0 ≤ C₁ * ((k n : ℝ) / (n : ℝ)) ^ (19 / 100 : ℝ) := by positivity
  have h2 : 0 ≤ 24 * Real.sqrt C₂ * (Real.sqrt (n : ℝ) / (k n : ℝ)) := by positivity
  have h3 : 0 ≤ 2 * (Real.sqrt (n : ℝ) / (k n : ℝ)) := by positivity
  simp only [Ctot, add_mul, mul_add]
  linarith

private lemma isLittleO_rpow_natCast {p q : ℝ} (hpq : p < q) :
    IsLittleO atTop (fun n : ℕ ↦ (n : ℝ) ^ p) (fun n : ℕ ↦ (n : ℝ) ^ q) := by
  rw [isLittleO_iff]; intro c hc
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (q - p))⁻¹) atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop
      ((tendsto_rpow_atTop (by linarith : 0 < q - p)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hinv hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hmul : (n : ℝ) ^ p = ((n : ℝ) ^ (q - p))⁻¹ * (n : ℝ) ^ q := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  rw [hmul]; exact mul_le_mul_of_nonneg_right hinv.le (by positivity)

private lemma tendsto_div_zero_of_isLittleO {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ᶠ n in atTop, 0 < g n) (hfg : IsLittleO atTop f g) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfg.bound (half_pos hε))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hg
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hb := hN n (le_of_max_le_left hn)
  have hgn := hM n (le_of_max_le_right hn)
  rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg hgn.le] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hf n) hgn.le), div_lt_iff₀ hgn]
  nlinarith

/-- **Kolmogorov convergence across all sublinear regimes `k_n = o(n)`**: if `k_n ≤ n` for all `n`
and `k_n = o(n)`, then `d_K(k_n, n) → 0` as `n → ∞`. -/
theorem tendsto_dK_of_isLittleO {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n : ℕ ↦ (k n : ℝ)) (fun n : ℕ ↦ (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ dK (hk n)) atTop (nhds 0) := by
  let k' : ℕ → ℕ := fun n ↦ max (k n) (Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)))
  have hk'_le : ∀ n, k' n ≤ n := by
    intro n; dsimp [k']; refine max_le (hk n) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp
    · exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)).trans_eq
          (Real.rpow_one _))
  have hk'_o : IsLittleO atTop (fun n : ℕ ↦ (k' n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isLittleO_iff] at hk_o ⊢; intro c hc
    have hpow_o : IsLittleO atTop (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
      have h_id : (fun n : ℕ ↦ (n : ℝ)) = (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) :=
        funext fun _ ↦ (Real.rpow_one _).symm
      rw [h_id]; exact isLittleO_rpow_natCast (by norm_num : (3 / 4 : ℝ) < 1)
    filter_upwards [hk_o hc, hpow_o.bound hc, eventually_ge_atTop 1] with n h1 h2 _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1 ⊢
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
    dsimp [k']; rw [Nat.cast_max]; exact max_le h1 ((Nat.floor_le (by positivity)).trans h2)
  have hsqrt_o : IsLittleO atTop (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (fun n : ℕ ↦ (k' n : ℝ)) := by
    rw [isLittleO_iff]; intro c hc
    have h12_34 : IsLittleO atTop (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) :=
      isLittleO_rpow_natCast (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    filter_upwards [h12_34.bound (half_pos hc), eventually_ge_atTop 16] with n h1 hn16
    have hpow_ge : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h16_eq : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
      have h8_eq : (8 : ℝ) = (16 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [h16_eq, ← Real.rpow_mul (by norm_num),
          show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hle8 : (8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [h8_eq]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn16) (by norm_num)
      linarith
    have hfloor_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (k' n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (3 / 4 : ℝ))
      have hle_max : (Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)) : ℝ) ≤ (k' n : ℝ) := by
        dsimp [k']; rw [Nat.cast_max]; exact le_max_right _ _
      linarith
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
    rw [Real.sqrt_eq_rpow]; nlinarith
  have hk'_pos_ev : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (k' n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hle : (Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)) : ℝ) ≤ (k' n : ℝ) := by
      dsimp [k']; rw [Nat.cast_max]; exact le_max_right _ _
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (3 / 4 : ℝ))
    linarith
  have ht1 := tendsto_div_zero_of_isLittleO (fun _ ↦ Real.sqrt_nonneg _) hk'_pos_ev hsqrt_o
  have hdiv0 := tendsto_div_zero_of_isLittleO (fun _ ↦ Nat.cast_nonneg _)
    (by filter_upwards [eventually_ge_atTop 1] with n hn1; exact Nat.cast_pos.mpr hn1) hk'_o
  have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 19 / 100)).tendsto 0
  rw [Real.zero_rpow (by norm_num : (19 / 100 : ℝ) ≠ 0)] at hcont
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((isBigO_dK_of_isLittleO_of_sqrt_isLittleO hk'_le hk'_o hsqrt_o).trans_tendsto
      (by simpa using ht1.add (hcont.comp hdiv0)))
    (Eventually.of_forall fun n ↦ dK_nonneg (hk n))
    (Eventually.of_forall fun n ↦ dK_mono_left (le_max_left (k n) _) (hk'_le n))

end Papers.arxiv_2108_08661
