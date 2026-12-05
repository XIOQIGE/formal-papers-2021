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

public import Papers.arxiv_2108_08661.Section3_Moments

import Mathlib.Analysis.MeanInequalities

/-!
# Multi-Index Excursion Moment Bound and Theorem 1(i) (`d_{TV}(k_n, n) = O(k_n / √n)`)

This module formalizes Section 1 Theorem 1(i) (`` (i), ``) and
Section 3.4 of Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking
functions* (`arXiv:2108.08661v1`, `main.tex`):

* `Papers.arxiv_2108_08661.exists_const_integral_prod_centeredPoissonWalk_le`: multi-index
  excursion moment bound `E_n[S_{i_1} ⋯ S_{i_d}] ≤ (C d)^d √(i_1 ⋯ i_d)` (`\ref{eq bound1}`).
* `Papers.arxiv_2108_08661.exists_const_deltaTV_le`: quantitative bound
  `δ(k, n) ≤ C₀ (k / √n)` for `k ≤ c √n` (`\ref{eq borne ikn}`).
* `Papers.arxiv_2108_08661.isBigO_dTV_of_isLittleO_sqrt`: Theorem 1(i) (`` (i),
  ``), proving `d_{TV}(k_n, n) = O(k_n / √n)` whenever `k_n = o(√n)`.

## Main declarations

* `Papers.arxiv_2108_08661.exists_const_integral_prod_centeredPoissonWalk_le`
* `Papers.arxiv_2108_08661.exists_const_deltaTV_le`
* `Papers.arxiv_2108_08661.isBigO_dTV_of_isLittleO_sqrt`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Theorem `` (i) (``).
  * Section 3.4: Eq. (`\ref{eq borne ikn}`), Eq. (`\ref{eq bound1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08661

open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private noncomputable def excMeasure (n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]

private instance isProbabilityMeasure_excMeasure (n : ℕ) :
    IsProbabilityMeasure (excMeasure n) :=
  isProbabilityMeasure_cond_excursionEvent (iIndepFun_pi_poissonMeasure n)
    (hasLaw_pi_poissonMeasure n)

private noncomputable def excursionFinset (n : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (Finset.univ.image fun f : Fin (n + 1) → Fin (n + 1) ↦ fun r ↦ (f r).1).filter
    (· ∈ excursionEvent (fun i c ↦ c i))

private lemma mem_excursionFinset_iff {n : ℕ} {c : Fin (n + 1) → ℕ} :
    c ∈ excursionFinset n ↔ c ∈ excursionEvent (fun i c ↦ c i) := by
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
  have hnull : (excMeasure n) (excursionEvent (fun i c ↦ c i))ᶜ = 0 := by
    rw [excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self, measure_empty,
      mul_zero]
  refine measure_mono_null (fun c hc ↦ ?_) hnull
  rw [Set.mem_ofPred_eq, not_le] at hc
  intro hexc
  have hmem : c ∈ excursionFinset n := mem_excursionFinset_iff.mpr hexc
  exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).not_gt hc

private lemma integral_fin_sum_excMeasure {n d : ℕ} (f : Fin d → (Fin (n + 1) → ℕ) → ℝ) :
    (∫ c, ∑ r : Fin d, f r c ∂(excMeasure n)) = ∑ r : Fin d, ∫ c, f r c ∂(excMeasure n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp_rw [Fin.sum_univ_succ]
    rw [integral_add (integrable_excMeasure n _) (integrable_excMeasure n _), ih]

private lemma ae_excMeasure_mem_excursionEvent (n : ℕ) :
    ∀ᵐ c ∂(excMeasure n), c ∈ excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i := by
  rw [ae_iff, excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.of_discrete]
  have hempty : ({a | a ∉ excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i} ∩
      excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i) = ∅ :=
    Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 h2, False.elim⟩
  rw [hempty, measure_empty, mul_zero]

private lemma real_sqrt_prod_fin {d : ℕ} {a : Fin d → ℝ} (ha : ∀ r, 0 ≤ a r) :
    Real.sqrt (∏ r : Fin d, a r) = ∏ r : Fin d, Real.sqrt (a r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Real.sqrt_mul (ha 0), ih (fun r ↦ ha r.succ)]

/-- **Multi-index excursion moment bound**: there exists `C > 0` such that for all `n, d : ℕ` with
`1 ≤ d` and any `u : Fin d → Fin n`,
`E_n[∏ r, S_{(u r).1 + 1}] ≤ (C * d)^d * √(∏ r, ((u r).1 + 1))`. -/
theorem exists_const_integral_prod_centeredPoissonWalk_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n d : ℕ}, 1 ≤ d → ∀ (u : Fin d → Fin n),
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      ∫ ω, (∏ r : Fin d, (centeredPoissonWalk X ((u r).1 + 1) ω : ℝ))
          ∂(P[| excursionEvent X]) ≤
        (C * (d : ℝ)) ^ d * Real.sqrt (∏ r : Fin d, (((u r).1 + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC_pos, hC_pow⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le
  refine ⟨C, hC_pos, fun {Ω} _ {P n d} hd1 u {X} hindep hlaw ↦ ?_⟩
  let _ := hindep.isProbabilityMeasure
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hXae_cond : AEMeasurable (fun ω i ↦ X i ω) (P[| excursionEvent X]) :=
    hXae.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hmap_cond : (P[| excursionEvent X]).map (fun ω i ↦ X i ω) = excMeasure n := by
    refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hXae_cond (measurableSet_singleton c),
      ← measureReal_def, cond_excursion_real_preimage hindep hlaw {c}]
    rfl
  have hpush_prod :
      ∫ ω, (∏ r : Fin d, (centeredPoissonWalk X ((u r).1 + 1) ω : ℝ))
          ∂(P[| excursionEvent X]) =
        ∫ c, (∏ r : Fin d, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ))
          ∂(excMeasure n) := by
    rw [← hmap_cond, integral_map hXae_cond Measurable.of_discrete.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [centeredPoissonWalk_def, canonX]
  rw [hpush_prod]
  let M : Fin d → ℝ := fun r ↦ C * (d : ℝ) * Real.sqrt (((u r).1 + 1 : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hM_pos : ∀ r : Fin d, 0 < M r := fun r ↦ by
    dsimp [M]; positivity
  have hprod_M : (∏ r : Fin d, M r) =
      (C * (d : ℝ)) ^ d * Real.sqrt (∏ r : Fin d, (((u r).1 + 1 : ℕ) : ℝ)) := by
    dsimp [M]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      real_sqrt_prod_fin (fun r ↦ by positivity)]
  have hmoment_r : ∀ r : Fin d,
      ∫ c, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d ∂(excMeasure n) ≤ M r ^ d := by
    intro r
    have hpush_r :
        ∫ c, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d ∂(excMeasure n) =
        ∫ ω, (centeredPoissonWalk X ((u r).1 + 1) ω : ℝ) ^ d ∂(P[| excursionEvent X]) := by
      rw [← hmap_cond, integral_map hXae_cond Measurable.of_discrete.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [centeredPoissonWalk_def, canonX]
    rw [hpush_r]
    exact hC_pow (by omega : (u r).1 + 1 ≤ n) hd1 hindep hlaw
  have hpt_ae : ∀ᵐ c ∂(excMeasure n),
      (∏ r : Fin d, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ)) ≤
        (∏ r : Fin d, M r) *
          ∑ r : Fin d, (d : ℝ)⁻¹ *
            ((centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d / M r ^ d) := by
    filter_upwards [ae_excMeasure_mem_excursionEvent n] with c hc
    have hS_nn : ∀ r : Fin d,
        0 ≤ (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) := fun r ↦ by
      exact_mod_cast
        centeredPoissonWalk_nonneg_of_mem_excursionEvent hc (by omega : (u r).1 + 1 ≤ n)
    let a : Fin d → ℝ := fun r ↦
      ((centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) / M r) ^ d
    have ha_nn : ∀ r : Fin d, 0 ≤ a r := fun r ↦ pow_nonneg (div_nonneg (hS_nn r) (hM_pos r).le) d
    have hw_sum : ∑ _r : Fin d, (d : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d ↦ (d : ℝ)⁻¹) a (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum
      (fun r _ ↦ ha_nn r)
    have harpow : ∀ r : Fin d, a r ^ (d : ℝ)⁻¹ =
        (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) / M r := fun r ↦ by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hS_nn r) (hM_pos r).le),
        mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
    simp_rw [harpow, Finset.prod_div_distrib] at hamgm
    have hprodM_pos : 0 < ∏ r : Fin d, M r := Finset.prod_pos fun r _ ↦ hM_pos r
    rw [div_le_iff₀ hprodM_pos] at hamgm
    calc ∏ r : Fin d, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ)
        ≤ (∑ r : Fin d, (d : ℝ)⁻¹ * a r) * ∏ r : Fin d, M r := hamgm
      _ = (∏ r : Fin d, M r) *
            ∑ r : Fin d, (d : ℝ)⁻¹ *
              ((centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d / M r ^ d) := by
          rw [mul_comm]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp [a]; rw [div_pow]
  calc ∫ c, (∏ r : Fin d, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ)) ∂(excMeasure n)
      ≤ ∫ c, (∏ r : Fin d, M r) *
          ∑ r : Fin d, (d : ℝ)⁻¹ *
            ((centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d / M r ^ d)
          ∂(excMeasure n) :=
        integral_mono_ae (integrable_excMeasure n _) (integrable_excMeasure n _) hpt_ae
    _ = (∏ r : Fin d, M r) *
          ∑ r : Fin d, (d : ℝ)⁻¹ *
            ((∫ c, (centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) ^ d ∂(excMeasure n)) /
              M r ^ d) := by
        rw [integral_const_mul, integral_fin_sum_excMeasure]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [div_eq_mul_inv, ← mul_assoc, integral_mul_const, integral_const_mul]
    _ ≤ (∏ r : Fin d, M r) * ∑ _r : Fin d, (d : ℝ)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
          (Finset.prod_nonneg fun r _ ↦ (hM_pos r).le)
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_pos.le)
        rw [div_le_one (pow_pos (hM_pos r) d)]
        exact hmoment_r r
    _ = (C * (d : ℝ)) ^ d * Real.sqrt (∏ r : Fin d, (((u r).1 + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          mul_inv_cancel₀ hd_pos.ne', mul_one, hprod_M]

private lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (Real.sqrt (m : ℝ))⁻¹ ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by linarith
      rw [inv_le_comm₀ hs1 (by
        have hlt : Real.sqrt (n : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n < n + 1))
        linarith)]
      have hdiff_sq :
          (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        calc (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
              (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))
            = Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 := by ring
          _ = ((n + 1 : ℕ) : ℝ) - (n : ℝ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          _ = 1 := by push_cast; ring
      have hprod_le : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ n + 1))
        linarith
      calc (2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)))⁻¹
          = (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) / 2 := by
            rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
              inv_mul_eq_iff_eq_mul₀ (by
                have hlt : Real.sqrt (n : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
                  Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n < n + 1))
                linarith)]
            linarith [hdiff_sq]
        _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by linarith
    linarith

private lemma choose_mul_pow_le_exp_mul_pow (k d : ℕ) :
    (Nat.choose k d : ℝ) * (d : ℝ) ^ d ≤ (Real.exp 1 * (k : ℝ)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdesc_le : (Nat.choose k d : ℝ) * (d.factorial : ℝ) ≤ (k : ℝ) ^ d := by
    have hnat : Nat.choose k d * d.factorial ≤ k ^ d := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow k d
    exact_mod_cast hnat
  have hexp_ge : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1) ^ d := by
    have hsingle : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ m ∈ Finset.range (d + 1), (d : ℝ) ^ m / (m.factorial : ℝ) :=
      Finset.single_le_sum (f := fun m ↦ (d : ℝ) ^ m / (m.factorial : ℝ))
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hsum_le : ∑ m ∈ Finset.range (d + 1), (d : ℝ) ^ m / (m.factorial : ℝ) ≤
        Real.exp (d : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
    have hexp_eq : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  calc (Nat.choose k d : ℝ) * (d : ℝ) ^ d
      = ((Nat.choose k d : ℝ) * (d.factorial : ℝ)) * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
        field_simp [hfac_pos.ne']
    _ ≤ (k : ℝ) ^ d * (Real.exp 1) ^ d :=
        mul_le_mul hdesc_le hexp_ge (by positivity) (by positivity)
    _ = (Real.exp 1 * (k : ℝ)) ^ d := by rw [← mul_pow, mul_comm]

private lemma factorial_mul_pow_div_le_exp_two {k n : ℕ} (h2k : 2 * k ≤ n) (hk_sq : k ^ 2 ≤ n) :
    ((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) ≤ Real.exp 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hne]
  have hn1 : 1 ≤ n := by omega
  have hk : k ≤ n := by omega
  have hfac_eq : (n.factorial : ℝ) = ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
  have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
  have hfac_nk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_eq : ((n - k).factorial : ℝ) * (n : ℝ) ^ k / (n.factorial : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) / ((n - i : ℕ) : ℝ)) := by
    rw [hfac_eq, mul_div_mul_left _ _ hfac_nk_ne, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_eq]
  have hterm : ∀ i ∈ Finset.range k,
      (n : ℝ) / ((n - i : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) / (n : ℝ)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (n : ℝ) / ((n - i : ℕ) : ℝ) = 1 + (i : ℝ) / ((n - i : ℕ) : ℝ) := by
      rw [one_add_div hni_pos.ne']
      congr 1
      have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]; ring
    have hfrac_le : (i : ℝ) / ((n - i : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hni_pos (Nat.cast_pos.mpr hn1)]
      have h1 : (i : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hik.le) (Nat.cast_nonneg _)
      have h2 : (n : ℝ) ≤ 2 * ((n - i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - i))
      have h3 : (k : ℝ) * (n : ℝ) ≤ (k : ℝ) * (2 * ((n - i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      linarith
    calc (n : ℝ) / ((n - i : ℕ) : ℝ)
        = 1 + (i : ℝ) / ((n - i : ℕ) : ℝ) := hsplit
      _ ≤ Real.exp ((i : ℝ) / ((n - i : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp ((i : ℝ) / ((n - i : ℕ) : ℝ))]
      _ ≤ Real.exp (2 * (k : ℝ) / (n : ℝ)) := Real.exp_le_exp.mpr hfrac_le
  have hprod_le : ∏ i ∈ Finset.range k, ((n : ℝ) / ((n - i : ℕ) : ℝ)) ≤
      ∏ _i ∈ Finset.range k, Real.exp (2 * (k : ℝ) / (n : ℝ)) := by
    have hind : ∀ m ≤ k, ∏ i ∈ Finset.range m, ((n : ℝ) / ((n - i : ℕ) : ℝ)) ≤
        ∏ _i ∈ Finset.range m, Real.exp (2 * (k : ℝ) / (n : ℝ)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmk
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (by omega))
          (hterm m (Finset.mem_range.mpr (by omega)))
          (by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    exact hind k le_rfl
  calc ∏ i ∈ Finset.range k, ((n : ℝ) / ((n - i : ℕ) : ℝ))
      ≤ ∏ _i ∈ Finset.range k, Real.exp (2 * (k : ℝ) / (n : ℝ)) := hprod_le
    _ = Real.exp (2 * (k : ℝ) ^ 2 / (n : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
        congr 1; ring
    _ ≤ Real.exp 2 := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn1)]
        have hksqR : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hk_sq
        linarith

/-- **Quantitative `O(k / √n)` bound for `δ(k, n)`**: there exist constants `c > 0` and `C₀ > 0`
such that for all `k, n : ℕ` with `1 ≤ n`, `k ≤ n`, and `(k : ℝ) ≤ c * Real.sqrt (n : ℝ)`,
`deltaTV hk ≤ C₀ * ((k : ℝ) / Real.sqrt (n : ℝ))`. -/
theorem exists_const_deltaTV_le :
    ∃ c > 0, ∃ C₀ > 0, ∀ {k n : ℕ} (hk : k ≤ n), 1 ≤ n →
      (k : ℝ) ≤ c * Real.sqrt (n : ℝ) →
      deltaTV hk ≤ C₀ * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC_mult⟩ := exists_const_integral_prod_centeredPoissonWalk_le
  let c : ℝ := min (1 / 2) (1 / (4 * Real.exp 1 * C))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc_pos, Real.exp 2 * (4 * Real.exp 1 * C), by positivity, ?_⟩
  intro k n hk hn1 hk_small
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [deltaTV_def]
    have h0 : ∑ u ∈ Finset.univ.filter
        (fun u : Fin 0 → Fin n ↦ u ∈ distinctSet 0 n ∩ goodSet hk),
        ((parkingLaw n).real {π | ∀ j : Fin 0, π (j.castLE hk) = u j} -
          (((n - 0).factorial : ℝ) / (n.factorial : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have huniv : {π : Fin n → Fin n | ∀ j : Fin 0, π (j.castLE hk) = u j} = Set.univ := by
        ext π; simp
      rw [huniv, probReal_univ, Nat.sub_zero,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), sub_self]
    rw [h0]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_rate : c ≤ 1 / (4 * Real.exp 1 * C) := min_le_right _ _
  have hk_half : (k : ℝ) ≤ (1 / 2) * Real.sqrt (n : ℝ) :=
    hk_small.trans (mul_le_mul_of_nonneg_right hc_half hsqrt_pos.le)
  have hksq_R : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc (k : ℝ) ^ 2 ≤ ((1 / 2) * Real.sqrt (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_half 2
      _ = (1 / 4) * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
      _ ≤ (n : ℝ) := by linarith
  have hksq : k ^ 2 ≤ n := by exact_mod_cast hksq_R
  have h2k : 2 * k ≤ n := by
    rcases lt_or_ge k 2 with hk_lt2 | hk_ge2
    · have hk_eq1 : k = 1 := by omega
      have hn_ge4 : 4 ≤ n := by
        have h1 : (1 : ℝ) ≤ (1 / 2) * Real.sqrt (n : ℝ) := by
          have hk1' : ((1 : ℕ) : ℝ) ≤ (1 / 2) * Real.sqrt (n : ℝ) := hk_eq1 ▸ hk_half
          linarith
        have h2 : (1 : ℝ) ≤ ((1 / 2) * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
        have h3 : (4 : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt hn_pos.le]
        exact_mod_cast h3
      omega
    · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge2
      nlinarith [show k * k = k ^ 2 by ring]
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i d ↦ d i
  have hlaw_pi : ∀ i : Fin (n + 1),
      HasLaw (canonX i) (poissonMeasure 1) (poissonPiMeasure (n + 1)) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ poissonMeasure 1) i).map_eq⟩
  have hindep_pi : iIndepFun canonX (poissonPiMeasure (n + 1)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let q : ℝ := ((n - k).factorial : ℝ) / (n.factorial : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let Pset := (Finset.univ : Finset (Finset (Fin k))).filter (fun J : Finset (Fin k) ↦ J.Nonempty)
  let F : Finset (Fin k) → (Fin k → Fin n) → ℝ := fun J u ↦
    ∫ d, (∏ r ∈ J,
      ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) / (((u r).1 + 1 : ℕ) : ℝ)))
    ∂(excMeasure n)
  have hterm_le : ∀ u ∈ Finset.univ.filter
      (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk),
      ((parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} - q) ≤
        q * ∑ J ∈ Pset, F J u := by
    intro u hu
    have hu_mem := (Finset.mem_filter.mp hu).2
    have hu_inj : Function.Injective u := (mem_distinctSet_iff.mp hu_mem.1)
    rw [parkingLaw_real_forall_castLE_eq_of_injective hk hu_inj hindep_pi hlaw_pi]
    change q * ∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) - q ≤ _
    have hprod_u_pos : 0 < ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun r _ ↦ by positivity
    have hmaj := prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add
      hu_inj hindep_pi hlaw_pi
    change (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) *
        ∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) ≤
      ∫ d, (∏ r : Fin k,
          ((centeredPoissonWalk canonX ((u r).1 + 1) d + (((u r).1 + 1 : ℕ) : ℤ) : ℤ) : ℝ))
        ∂(excMeasure n) at hmaj
    have hdiv_maj :
        ∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) ≤
        ∫ d, (∏ r : Fin k,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
              (((u r).1 + 1 : ℕ) : ℝ) + 1))
          ∂(excMeasure n) := by
      refine le_of_mul_le_mul_left ?_ hprod_u_pos
      have hmul_eq :
          (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) *
            ∫ d, (∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1))
            ∂(excMeasure n) =
          ∫ d, (∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d + (((u r).1 + 1 : ℕ) : ℤ) : ℤ) : ℝ))
            ∂(excMeasure n) := by
        rw [← integral_const_mul]
        congr 1; funext d
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hden0 : (((u r).1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hden0]
      rw [hmul_eq]
      exact hmaj
    have hexpand : ∀ d : Fin (n + 1) → ℕ,
        (∏ r : Fin k,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
              (((u r).1 + 1 : ℕ) : ℝ) + 1)) - 1 =
        ∑ J ∈ Pset,
          ∏ r ∈ J,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) / (((u r).1 + 1 : ℕ) : ℝ)) := by
      intro d
      rw [Fintype.prod_add]
      have hsplit : ∑ J : Finset (Fin k),
          (∏ r ∈ J, ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
            (((u r).1 + 1 : ℕ) : ℝ))) * (∏ _r ∈ Jᶜ, (1 : ℝ)) =
          1 + ∑ J ∈ Pset,
            ∏ r ∈ J, ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
              (((u r).1 + 1 : ℕ) : ℝ)) := by
        simp_rw [Finset.prod_const_one, mul_one]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun J : Finset (Fin k) ↦ J.Nonempty)]
        rw [add_comm]
        congr 1
        have hflt_empty :
            (Finset.univ : Finset (Finset (Fin k))).filter
              (fun J : Finset (Fin k) ↦ ¬J.Nonempty) = {∅} := by
          ext J; simp [Finset.not_nonempty_iff_eq_empty]
        rw [hflt_empty, Finset.sum_singleton, Finset.prod_empty]
      linarith
    have hint_expand :
        ∫ d, (∏ r : Fin k,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
              (((u r).1 + 1 : ℕ) : ℝ) + 1)) ∂(excMeasure n) - 1 =
        ∑ J ∈ Pset, F J u := by
      have h1 : (1 : ℝ) = ∫ _d : Fin (n + 1) → ℕ, (1 : ℝ) ∂(excMeasure n) := by
        rw [integral_const, probReal_univ, one_smul]
      have hsub_int :
          (∫ d, (∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1)) ∂(excMeasure n)) -
            (∫ _d : Fin (n + 1) → ℕ, (1 : ℝ) ∂(excMeasure n)) =
          ∫ d, ((∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1)) - 1) ∂(excMeasure n) :=
        (integral_sub (integrable_excMeasure n _) (integrable_excMeasure n _)).symm
      have hint_eq :
          (∫ d, ((∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1)) - 1) ∂(excMeasure n)) =
          ∫ d, ∑ J ∈ Pset, ∏ r ∈ J,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) / (((u r).1 + 1 : ℕ) : ℝ))
            ∂(excMeasure n) :=
        integral_congr_ae (Filter.Eventually.of_forall hexpand)
      have hsum_int : ∀ S : Finset (Finset (Fin k)),
          (∫ d, ∑ J ∈ S, ∏ r ∈ J,
            ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) / (((u r).1 + 1 : ℕ) : ℝ))
            ∂(excMeasure n)) =
          ∑ J ∈ S, F J u := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert J S hJS ih =>
          simp_rw [Finset.sum_insert hJS]
          rw [integral_add (integrable_excMeasure n _) (integrable_excMeasure n _), ih]
      calc ∫ d, (∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1)) ∂(excMeasure n) - 1
          = (∫ d, (∏ r : Fin k,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) /
                (((u r).1 + 1 : ℕ) : ℝ) + 1)) ∂(excMeasure n)) -
              (∫ _d : Fin (n + 1) → ℕ, (1 : ℝ) ∂(excMeasure n)) := by
            congr 1
        _ = ∫ d, ∑ J ∈ Pset, ∏ r ∈ J,
              ((centeredPoissonWalk canonX ((u r).1 + 1) d : ℝ) / (((u r).1 + 1 : ℕ) : ℝ))
              ∂(excMeasure n) := hsub_int.trans hint_eq
        _ = ∑ J ∈ Pset, F J u := hsum_int Pset
    have hsub_le :
        ∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) - 1 ≤
        ∑ J ∈ Pset, F J u := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_le hq_pos.le
    linarith [show q * (∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) - 1) =
      q * ∫ d, (∏ r : Fin k, (d (u r).castSucc : ℝ)) ∂(excMeasure n) - q by ring]
  have hterm_nonneg : ∀ (u : Fin k → Fin n) (J : Finset (Fin k)), 0 ≤ F J u := by
    intro u J
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_excMeasure_mem_excursionEvent n] with d hd
    refine Finset.prod_nonneg fun r _ ↦ div_nonneg ?_ (by positivity)
    exact_mod_cast centeredPoissonWalk_nonneg_of_mem_excursionEvent hd (by omega : (u r).1 + 1 ≤ n)
  have hsum_all : deltaTV hk ≤ q * ∑ J ∈ Pset, ∑ u : Fin k → Fin n, F J u := by
    rw [deltaTV_def]
    calc ∑ u ∈ Finset.univ.filter
            (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk),
            ((parkingLaw n).real {π | ∀ j : Fin k, π (j.castLE hk) = u j} - q)
        ≤ ∑ u ∈ Finset.univ.filter
              (fun u : Fin k → Fin n ↦ u ∈ distinctSet k n ∩ goodSet hk),
            q * ∑ J ∈ Pset, F J u := Finset.sum_le_sum hterm_le
      _ ≤ ∑ u : Fin k → Fin n, q * ∑ J ∈ Pset, F J u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun u _ _ ↦ mul_nonneg hq_pos.le (Finset.sum_nonneg fun J _ ↦ hterm_nonneg u J))
      _ = q * ∑ J ∈ Pset, ∑ u : Fin k → Fin n, F J u := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hJ_bound : ∀ J ∈ Pset,
      ∑ u : Fin k → Fin n, F J u ≤
        (n : ℝ) ^ k * (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card := by
    intro J hJ
    have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
    let d := J.card
    have hd1 : 1 ≤ d := hJne.card_pos
    let eJ : Fin d ≃ ↥J := (J.equivFin).symm
    let splitEquiv : (Fin k → Fin n) ≃ (Fin d → Fin n) × ({r : Fin k // r ∉ J} → Fin n) :=
      { toFun := fun u ↦ (fun j ↦ u (eJ j).1, fun r ↦ u r.1)
        invFun := fun p r ↦ if hr : r ∈ J then p.1 (eJ.symm ⟨r, hr⟩) else p.2 ⟨r, hr⟩
        left_inv := fun u ↦ by
          ext r; by_cases hr : r ∈ J <;> simp [hr]
        right_inv := fun p ↦ by
          ext j
          · simp
          · simp [j.2] }
    have hreidx_sum :
        ∑ u : Fin k → Fin n, F J u =
        (n : ℝ) ^ (k - d) *
          ∑ v : Fin d → Fin n,
            ∫ c, (∏ j : Fin d,
              ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
            ∂(excMeasure n) := by
      rw [Fintype.sum_bijective splitEquiv splitEquiv.bijective
        (fun u ↦ F J u)
        (fun p ↦ ∫ c, (∏ j : Fin d,
          ((centeredPoissonWalk canonX ((p.1 j).1 + 1) c : ℝ) / (((p.1 j).1 + 1 : ℕ) : ℝ)))
          ∂(excMeasure n))
        (fun u ↦ by
          dsimp [F, splitEquiv]
          congr 1; funext c
          rw [← Finset.prod_coe_sort J (fun r ↦
            ((centeredPoissonWalk canonX ((u r).1 + 1) c : ℝ) / (((u r).1 + 1 : ℕ) : ℝ)))]
          exact (Fintype.prod_equiv eJ _ _ fun _ ↦ rfl).symm)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hcomp_card : Fintype.card {r : Fin k // r ∉ J} = k - d := by
        rw [Fintype.card_subtype_compl (fun r : Fin k ↦ r ∈ J), Fintype.card_fin,
          Fintype.card_coe]
      rw [hcomp_card, nsmul_eq_mul, Nat.cast_pow]
    rw [hreidx_sum]
    have hv_bound : ∀ v : Fin d → Fin n,
        ∫ c, (∏ j : Fin d,
          ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
        ∂(excMeasure n) ≤
        (C * (d : ℝ)) ^ d * ∏ j : Fin d, (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ))⁻¹ := by
      intro v
      have hden_pos : 0 < ∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ) :=
        Finset.prod_pos fun j _ ↦ by positivity
      have hpull :
          ∫ c, (∏ j : Fin d,
            ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
          ∂(excMeasure n) =
          (∫ c, (∏ j : Fin d, (centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ)) ∂(excMeasure n)) /
            ∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ) := by
        simp_rw [Finset.prod_div_distrib, div_eq_mul_inv, integral_mul_const]
      rw [hpull]
      have hmom := hC_mult hd1 v hindep_pi hlaw_pi
      change ∫ c, (∏ j : Fin d, (centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ)) ∂(excMeasure n) ≤
        (C * (d : ℝ)) ^ d * Real.sqrt (∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ)) at hmom
      calc (∫ c, (∏ j : Fin d, (centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ)) ∂(excMeasure n)) /
              ∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ)
          ≤ ((C * (d : ℝ)) ^ d * Real.sqrt (∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ))) /
              ∏ j : Fin d, (((v j).1 + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hmom hden_pos.le
        _ = (C * (d : ℝ)) ^ d * ∏ j : Fin d, (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ))⁻¹ := by
            rw [real_sqrt_prod_fin (fun j ↦ by positivity), mul_div_assoc,
              ← Finset.prod_div_distrib]
            congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hsr : 0 < Real.sqrt (((v j).1 + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
            calc Real.sqrt (((v j).1 + 1 : ℕ) : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)
                = Real.sqrt (((v j).1 + 1 : ℕ) : ℝ) /
                    (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ) * Real.sqrt (((v j).1 + 1 : ℕ) : ℝ)) := by
                  rw [Real.mul_self_sqrt (by positivity)]
              _ = (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ))⁻¹ := by
                  field_simp [hsr.ne']
    have hsum_v :
        ∑ v : Fin d → Fin n,
          ∫ c, (∏ j : Fin d,
            ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
          ∂(excMeasure n) ≤
        (C * (d : ℝ)) ^ d * (2 * Real.sqrt (n : ℝ)) ^ d := by
      calc ∑ v : Fin d → Fin n,
              ∫ c, (∏ j : Fin d,
                ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
              ∂(excMeasure n)
          ≤ ∑ v : Fin d → Fin n,
              (C * (d : ℝ)) ^ d * ∏ j : Fin d, (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun v _ ↦ hv_bound v
        _ = (C * (d : ℝ)) ^ d *
              ∑ v : Fin d → Fin n, ∏ j : Fin d, (Real.sqrt (((v j).1 + 1 : ℕ) : ℝ))⁻¹ := by
            rw [← Finset.mul_sum]
        _ = (C * (d : ℝ)) ^ d *
              (∑ x : Fin n, (Real.sqrt ((x.1 + 1 : ℕ) : ℝ))⁻¹) ^ d := by
            congr 1
            rw [← Fintype.prod_sum (fun (_j : Fin d) (x : Fin n) ↦
                  (Real.sqrt ((x.1 + 1 : ℕ) : ℝ))⁻¹),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (C * (d : ℝ)) ^ d * (2 * Real.sqrt (n : ℝ)) ^ d := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
            have hbij : ∑ x : Fin n, (Real.sqrt ((x.1 + 1 : ℕ) : ℝ))⁻¹ =
                ∑ m ∈ Finset.Icc 1 n, (Real.sqrt (m : ℝ))⁻¹ := by
              refine Finset.sum_bij (fun x _ ↦ x.1 + 1)
                (fun x _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun x₁ _ x₂ _ h ↦ Fin.ext (by omega))
                (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
              have hm_mem := Finset.mem_Icc.mp hm
              exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
            rw [hbij]
            exact sum_inv_sqrt_le n
    have hd_le_k : d ≤ k := by simpa [d] using Finset.card_le_univ J
    have hpow_n : (n : ℝ) ^ (k - d) * (2 * Real.sqrt (n : ℝ)) ^ d =
        (n : ℝ) ^ k * (2 / Real.sqrt (n : ℝ)) ^ d := by
      have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - d) * (n : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd_le_k]
      have hnd : (n : ℝ) ^ d = Real.sqrt (n : ℝ) ^ d * Real.sqrt (n : ℝ) ^ d := by
        rw [← mul_pow, Real.mul_self_sqrt hn_pos.le]
      rw [hnk, hnd, mul_pow, div_pow]
      have hsr_ne : Real.sqrt (n : ℝ) ^ d ≠ 0 := pow_ne_zero d hsqrt_pos.ne'
      field_simp [hsr_ne]
    calc (n : ℝ) ^ (k - d) *
            ∑ v : Fin d → Fin n,
              ∫ c, (∏ j : Fin d,
                ((centeredPoissonWalk canonX ((v j).1 + 1) c : ℝ) / (((v j).1 + 1 : ℕ) : ℝ)))
              ∂(excMeasure n)
        ≤ (n : ℝ) ^ (k - d) * ((C * (d : ℝ)) ^ d * (2 * Real.sqrt (n : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = ((n : ℝ) ^ (k - d) * (2 * Real.sqrt (n : ℝ)) ^ d) * (C * (d : ℝ)) ^ d := by ring
      _ = (n : ℝ) ^ k * (2 * C * (d : ℝ) / Real.sqrt (n : ℝ)) ^ d := by
          rw [hpow_n, mul_assoc, ← mul_pow]
          have hinner : (2 / Real.sqrt (n : ℝ)) * (C * (d : ℝ)) =
              2 * C * (d : ℝ) / Real.sqrt (n : ℝ) := by ring
          rw [hinner]
  let r : ℝ := 2 * Real.exp 1 * C * ((k : ℝ) / Real.sqrt (n : ℝ))
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_half : r ≤ 1 / 2 := by
    dsimp [r]
    have hk_bound : (k : ℝ) ≤ (1 / (4 * Real.exp 1 * C)) * Real.sqrt (n : ℝ) :=
      hk_small.trans (mul_le_mul_of_nonneg_right hc_rate hsqrt_pos.le)
    have h1 : 2 * Real.exp 1 * C * (k : ℝ) ≤ (1 / 2) * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_bound (by positivity : 0 ≤ 2 * Real.exp 1 * C)
      have heq : (2 * Real.exp 1 * C) * ((1 / (4 * Real.exp 1 * C)) * Real.sqrt (n : ℝ)) =
          (1 / 2) * Real.sqrt (n : ℝ) := by
        field_simp [Real.exp_ne_zero 1, hC_pos.ne']; norm_num
      linarith
    rw [← mul_div_assoc, div_le_iff₀ hsqrt_pos]
    exact h1
  have hgroup :
      ∑ J ∈ Pset, (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card ≤
        ∑ d ∈ Finset.Icc 1 k, r ^ d := by
    have hfiber :
        ∑ J ∈ Pset, (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card =
        ∑ d ∈ Finset.Icc 1 k,
          (Nat.choose k d : ℝ) * (2 * C * (d : ℝ) / Real.sqrt (n : ℝ)) ^ d := by
      have hmap : ∀ J ∈ Pset, J.card ∈ Finset.Icc 1 k := fun J hJ ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hJ).2.card_pos,
          by simpa using Finset.card_le_univ J⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_mem := Finset.mem_Icc.mp hd
      have hcard_fib :
          (Pset.filter fun J : Finset (Fin k) ↦ J.card = d).card = Nat.choose k d := by
        have hflt_eq :
            Pset.filter (fun J : Finset (Fin k) ↦ J.card = d) =
              Finset.powersetCard d (Finset.univ : Finset (Fin k)) := by
          ext J
          simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
          exact ⟨fun ⟨_, hc⟩ ↦ ⟨Finset.subset_univ _, hc⟩,
            fun ⟨_, hc⟩ ↦ ⟨Finset.card_pos.mp (hc ▸ hd_mem.1), hc⟩⟩
        rw [hflt_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hconst :
          ∑ J ∈ Pset.filter (fun J : Finset (Fin k) ↦ J.card = d),
            (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card =
          ∑ _J ∈ Pset.filter (fun J : Finset (Fin k) ↦ J.card = d),
            (2 * C * (d : ℝ) / Real.sqrt (n : ℝ)) ^ d :=
        Finset.sum_congr rfl fun J hJ ↦ by
          rw [(Finset.mem_filter.mp hJ).2]
      rw [hconst, Finset.sum_const, hcard_fib, nsmul_eq_mul]
    rw [hfiber]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hch := choose_mul_pow_le_exp_mul_pow k d
    calc (Nat.choose k d : ℝ) * (2 * C * (d : ℝ) / Real.sqrt (n : ℝ)) ^ d
        = ((Nat.choose k d : ℝ) * (d : ℝ) ^ d) * (2 * C / Real.sqrt (n : ℝ)) ^ d := by
          rw [div_pow, mul_pow, mul_pow]; ring
      _ ≤ (Real.exp 1 * (k : ℝ)) ^ d * (2 * C / Real.sqrt (n : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = r ^ d := by
          dsimp [r]; rw [← mul_pow]; congr 1; ring
  have hgeom : ∑ d ∈ Finset.Icc 1 k, r ^ d ≤ 2 * r := by
    have hshift : ∑ d ∈ Finset.Icc 1 k, r ^ d = r * ∑ m ∈ Finset.range k, r ^ m := by
      have hbij : ∑ d ∈ Finset.Icc 1 k, r ^ d = ∑ m ∈ Finset.range k, r ^ (m + 1) := by
        refine Finset.sum_bij (fun d _ ↦ d - 1)
          (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
          (fun d₁ hd₁ d₂ hd₂ h ↦ by
            have h1 := Finset.mem_Icc.mp hd₁
            have h2 := Finset.mem_Icc.mp hd₂
            omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
          (fun d hd ↦ by
            have h1 := Finset.mem_Icc.mp hd
            congr 1; omega)
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ']
    have hsub1 : 0 < 1 - r := by linarith
    have hrange_le : ∑ m ∈ Finset.range k, r ^ m ≤ 2 := by
      have hle1 : ∑ m ∈ Finset.range k, r ^ m ≤ 1 / (1 - r) := by
        have hgeom_eq := geom_sum_mul_neg r k
        have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr_nonneg k
        rw [le_div_iff₀ hsub1]
        linarith
      have hdiv2 : 1 / (1 - r) ≤ 2 := by
        rw [div_le_iff₀ hsub1]; linarith
      linarith
    rw [hshift]
    nlinarith
  have hqn_le : q * (n : ℝ) ^ k ≤ Real.exp 2 := by
    dsimp [q]; rw [div_mul_eq_mul_div]
    exact factorial_mul_pow_div_le_exp_two h2k hksq
  calc deltaTV hk
      ≤ q * ∑ J ∈ Pset, ∑ u : Fin k → Fin n, F J u := hsum_all
    _ ≤ q * ∑ J ∈ Pset,
          (n : ℝ) ^ k * (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJ_bound) hq_pos.le
    _ = (q * (n : ℝ) ^ k) *
          ∑ J ∈ Pset, (2 * C * (J.card : ℝ) / Real.sqrt (n : ℝ)) ^ J.card := by
        rw [← Finset.mul_sum]; ring
    _ ≤ Real.exp 2 * (2 * r) :=
        mul_le_mul hqn_le (hgroup.trans hgeom) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Real.exp_nonneg _)
    _ = Real.exp 2 * (4 * Real.exp 1 * C) * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
        dsimp [r]; ring

/-- **Total variation convergence rate for sub-`√n` parking prefixes**: if `k_n ≤ n` for all `n`
and `k_n = o(√n)`, then `d_{TV}(k_n, n) = O(k_n / √n)`. -/
theorem isBigO_dTV_of_isLittleO_sqrt {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ))) :
    IsBigO atTop (fun n ↦ dTV (hk n)) (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨c, hc_pos, C₀, hC₀_pos, hbound⟩ := exists_const_deltaTV_le
  have hδ : IsBigO atTop (fun n ↦ deltaTV (hk n)) (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hk_ev : ∀ᶠ n in atTop, (k n : ℝ) ≤ c * Real.sqrt (n : ℝ) := by
      have hb := hk_o.bound hc_pos
      filter_upwards [hb] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
      exact hn
    refine IsBigO.of_bound C₀ ?_
    filter_upwards [eventually_ge_atTop 1, hk_ev] with n hn1 hkn_c
    rw [Real.norm_of_nonneg (deltaTV_nonneg (hk n)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (k n : ℝ) / Real.sqrt (n : ℝ))]
    exact hbound (hk n) hn1 hkn_c
  exact isBigO_dTV_of_isBigO_deltaTV hk hk_o hδ

end Papers.arxiv_2108_08661
