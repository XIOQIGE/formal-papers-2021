module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Moment Inequalities and Leave-One-Out Concentration for Stein's Berry–Esseen Proof

Provides the Lyapunov/Cauchy–Schwarz moment helpers and the leave-one-out interval concentration
bound (`leave_one_out_interval_prob_le`) of Chen, Goldstein, and Shao (2011, p. 54) used in
`Papers.arxiv_2104_05041.SteinBerryEsseen` to establish Stein's Berry–Esseen inequality with
explicit constant `9.4`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      have hf_s : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [h1, integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum' s hf_s),
        Finset.sum_insert ha, ih hf_s]

lemma integrable_abs_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {k n : ℕ} (hkn : k ≤ n) (hX : AEMeasurable X P)
    (hn : Integrable (fun ω ↦ |X ω| ^ n) P) :
    Integrable (fun ω ↦ |X ω| ^ k) P := by
  refine (hn.add (integrable_const (1 : ℝ))).mono' (hX.norm.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  rcases le_total |X ω| 1 with hle | hge
  · exact (pow_le_one₀ (abs_nonneg _) hle).trans
      (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _))
  · exact (pow_le_pow_right₀ hge hkn).trans (le_add_of_nonneg_right zero_le_one)

lemma integral_abs_sq_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : AEMeasurable U P)
    (h2 : Integrable (fun ω ↦ U ω ^ 2) P) :
    (∫ ω, |U ω| ∂P) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ |U ω|) P := by
    simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 2) hU
      (by simpa [sq_abs] using h2)
  set r : ℝ := ∫ ω, |U ω| ∂P
  have hsub_int : Integrable (fun ω ↦ U ω ^ 2 - 2 * r * |U ω|) P :=
    h2.sub (h1.const_mul (2 * r))
  have hsq_int : Integrable (fun ω ↦ (|U ω| - r) ^ 2) P := by
    have h1' : Integrable (fun ω ↦ U ω ^ 2 - 2 * r * |U ω| + r ^ 2) P :=
      hsub_int.add (integrable_const (r ^ 2))
    refine h1'.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← sq_abs (U ω)]
    ring
  have hnonneg : 0 ≤ ∫ ω, (|U ω| - r) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have heval : ∫ ω, (|U ω| - r) ^ 2 ∂P = (∫ ω, U ω ^ 2 ∂P) - r ^ 2 := by
    have hpt : (fun ω ↦ (|U ω| - r) ^ 2) = fun ω ↦ U ω ^ 2 - 2 * r * |U ω| + r ^ 2 := by
      ext ω; rw [← sq_abs (U ω)]; ring
    rw [hpt, integral_add hsub_int (integrable_const _),
      integral_sub h2 (h1.const_mul (2 * r)), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change (∫ ω, U ω ^ 2 ∂P) - 2 * r * r + r ^ 2 = (∫ ω, U ω ^ 2 ∂P) - r ^ 2
    ring
  linarith

lemma integral_abs_mul_integral_sq_le_integral_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h3 : Integrable (fun ω ↦ |X ω| ^ 3) P) :
    (∫ ω, |X ω| ∂P) * (∫ ω, X ω ^ 2 ∂P) ≤ ∫ ω, |X ω| ^ 3 ∂P := by
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := by
    simpa [sq_abs] using integrable_abs_pow_of_le (by omega : 2 ≤ 3) hX h3
  have h1 : Integrable (fun ω ↦ |X ω|) P := by
    simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 3) hX h3
  set m3 : ℝ := ∫ ω, |X ω| ^ 3 ∂P
  have hm3_nonneg : 0 ≤ m3 := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  rcases eq_or_lt_of_le hm3_nonneg with hm3_zero | hm3_pos
  · have h2_zero : ∫ ω, X ω ^ 2 ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun ω ↦ sq_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t : ℝ := min ε 1
      have ht : 0 < t := lt_min hε zero_lt_one
      have ht_le_eps : t ≤ ε := min_le_left _ _
      have ht_le_one : t ≤ 1 := min_le_right _ _
      have hpoly_int : ∫ ω, (3 * t * X ω ^ 2) ∂P ≤ ∫ ω, (2 * |X ω| ^ 3 + t ^ 3) ∂P := by
        refine integral_mono (h2.const_mul _) ((h3.const_mul 2).add (integrable_const _)) fun ω ↦ ?_
        have hnonneg : 0 ≤ (|X ω| - t) ^ 2 * (2 * |X ω| + t) := by positivity
        rw [← sq_abs (X ω)]
        nlinarith [abs_nonneg (X ω)]
      rw [integral_const_mul, integral_add (h3.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hpoly_int
      change 3 * t * ∫ ω, X ω ^ 2 ∂P ≤ 2 * m3 + t ^ 3 at hpoly_int
      rw [← hm3_zero, mul_zero, zero_add] at hpoly_int
      have hle' : 3 * t * ∫ ω, X ω ^ 2 ∂P ≤ 3 * t * (0 + ε) := by
        nlinarith [sq_nonneg t]
      exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 3 * t)).mp hle'
    rw [h2_zero, mul_zero, ← hm3_zero]
  · set t : ℝ := m3 ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := rpow_pos_of_pos hm3_pos _
    have ht_cube : t ^ 3 = m3 := by
      dsimp only [t]
      rw [← rpow_natCast, ← rpow_mul hm3_pos.le]
      norm_num
    have hbound2 : ∫ ω, X ω ^ 2 ∂P ≤ t ^ 2 := by
      have hpoly_int : ∫ ω, (3 * t * X ω ^ 2) ∂P ≤ ∫ ω, (2 * |X ω| ^ 3 + t ^ 3) ∂P := by
        refine integral_mono (h2.const_mul _) ((h3.const_mul 2).add (integrable_const _)) fun ω ↦ ?_
        have hnonneg : 0 ≤ (|X ω| - t) ^ 2 * (2 * |X ω| + t) := by positivity
        rw [← sq_abs (X ω)]
        nlinarith [abs_nonneg (X ω)]
      rw [integral_const_mul, integral_add (h3.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hpoly_int
      change 3 * t * ∫ ω, X ω ^ 2 ∂P ≤ 2 * m3 + t ^ 3 at hpoly_int
      nlinarith [ht_cube]
    have hbound1 : ∫ ω, |X ω| ∂P ≤ t := by
      have hpoly_int : ∫ ω, (3 * t ^ 2 * |X ω|) ∂P ≤ ∫ ω, (|X ω| ^ 3 + 2 * t ^ 3) ∂P := by
        refine integral_mono (h1.const_mul _) (h3.add (integrable_const _)) fun ω ↦ ?_
        have hnonneg : 0 ≤ (|X ω| - t) ^ 2 * (|X ω| + 2 * t) := by positivity
        nlinarith [abs_nonneg (X ω)]
      rw [integral_const_mul, integral_add h3 (integrable_const _),
        integral_const, probReal_univ, one_smul] at hpoly_int
      change 3 * t ^ 2 * ∫ ω, |X ω| ∂P ≤ m3 + 2 * t ^ 3 at hpoly_int
      nlinarith [ht_cube, sq_pos_of_pos ht_pos]
    have h1_nonneg : 0 ≤ ∫ ω, |X ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
    calc (∫ ω, |X ω| ∂P) * (∫ ω, X ω ^ 2 ∂P)
        ≤ t * t ^ 2 := mul_le_mul hbound1 hbound2 (integral_nonneg fun _ ↦ sq_nonneg _) ht_pos.le
      _ = t ^ 3 := by ring
      _ = m3 := ht_cube

private lemma leave_one_out_truncation_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Fin d → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ j, Measurable (Z j))
    (hmean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (h3 : ∀ j, Integrable (fun ω ↦ |Z j ω| ^ 3) P)
    (hvar : ∑ j : Fin d, ∫ ω, Z j ω ^ 2 ∂P = 1)
    {γ : ℝ} (hγ_def : γ = ∑ j : Fin d, ∫ ω, |Z j ω| ^ 3 ∂P)
    (hγ_pos : 0 < γ) (hγ_small : (47 / 5 : ℝ) * γ < 1)
    (j : Fin d) :
    (∫ ω, Z j ω ^ 2 ∂P) < 9 / 40 ∧
    (∫ ω, |∑ k ∈ Finset.univ.erase j, Z k ω| ∂P) ≤ 1 - (∫ ω, Z j ω ^ 2 ∂P) / 2 ∧
    5 / 8 - (∫ ω, Z j ω ^ 2 ∂P) ≤
      ∫ ω, (∑ k ∈ Finset.univ.erase j, min (Z k ω ^ 2) (((2 / 3 : ℝ) * γ) * |Z k ω|)) ∂P ∧
    (∫ ω, |(∑ k ∈ Finset.univ.erase j, min (Z k ω ^ 2) (((2 / 3 : ℝ) * γ) * |Z k ω|)) -
      ∫ ω', (∑ k ∈ Finset.univ.erase j, min (Z k ω' ^ 2) (((2 / 3 : ℝ) * γ) * |Z k ω'|)) ∂P| ∂P) ≤
      (82 / 100 : ℝ) * γ := by
  have h2 : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) P := fun k ↦ by
    simpa [sq_abs] using integrable_abs_pow_of_le (by omega : 2 ≤ 3) (hmeas k).aemeasurable (h3 k)
  have hZ1 : ∀ k, Integrable (Z k) P := fun k ↦ by
    have habs : Integrable (fun ω ↦ |Z k ω|) P := by
      simpa [pow_one] using
        integrable_abs_pow_of_le (by omega : 1 ≤ 3) (hmeas k).aemeasurable (h3 k)
    exact habs.mono' (hmeas k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  set sj : ℝ := ∫ ω, Z j ω ^ 2 ∂P
  have hsj_nonneg : 0 ≤ sj := integral_nonneg fun ω ↦ sq_nonneg _
  have hsj_lt : sj < 9 / 40 := by
    set m3j : ℝ := ∫ ω, |Z j ω| ^ 3 ∂P
    have hm3j_nonneg : 0 ≤ m3j := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
    have hm3j_le_γ : m3j ≤ γ := by
      rw [hγ_def]
      exact Finset.single_le_sum (f := fun k : Fin d ↦ ∫ ω, |Z k ω| ^ 3 ∂P)
        (fun k _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3) (Finset.mem_univ j)
    have hsj_cube : sj ^ 3 ≤ m3j ^ 2 := by
      rcases eq_or_lt_of_le hm3j_nonneg with hm0 | hmpos
      · have hsj0 : sj = 0 := by
          have hlyap :=
            integral_abs_mul_integral_sq_le_integral_abs_cube (hmeas j).aemeasurable (h3 j)
          change (∫ ω, |Z j ω| ∂P) * sj ≤ m3j at hlyap
          rw [← hm0] at hlyap
          have h1_nn : 0 ≤ ∫ ω, |Z j ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
          rcases eq_or_lt_of_le hsj_nonneg with hz | hpos
          · exact hz.symm
          · exfalso
            have h1_zero : ∫ ω, |Z j ω| ∂P = 0 := by nlinarith
            have h1_int : Integrable (fun ω ↦ |Z j ω|) P := by
              simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 3)
                (hmeas j).aemeasurable (h3 j)
            have hae0 : (fun ω ↦ |Z j ω|) =ᵐ[P] 0 :=
              (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg _) h1_int).mp h1_zero
            have haesq : (fun ω ↦ Z j ω ^ 2) =ᵐ[P] 0 := by
              filter_upwards [hae0] with ω hω
              simp [abs_eq_zero.mp hω]
            have : sj = 0 := integral_eq_zero_of_ae haesq
            linarith
        rw [hsj0, ← hm0]; norm_num
      · set t : ℝ := m3j ^ ((1 : ℝ) / 3)
        have ht_pos : 0 < t := rpow_pos_of_pos hmpos _
        have ht_cube : t ^ 3 = m3j := by
          dsimp only [t]; rw [← rpow_natCast, ← rpow_mul hmpos.le]; norm_num
        have hpoly_int : ∫ ω, (3 * t * Z j ω ^ 2) ∂P ≤ ∫ ω, (2 * |Z j ω| ^ 3 + t ^ 3) ∂P := by
          refine integral_mono ((h2 j).const_mul _) (((h3 j).const_mul 2).add (integrable_const _))
            fun ω ↦ ?_
          have hnonneg : 0 ≤ (|Z j ω| - t) ^ 2 * (2 * |Z j ω| + t) := by positivity
          rw [← sq_abs (Z j ω)]
          nlinarith [abs_nonneg (Z j ω)]
        rw [integral_const_mul, integral_add ((h3 j).const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hpoly_int
        change 3 * t * sj ≤ 2 * m3j + t ^ 3 at hpoly_int
        have hsj_le_t2 : sj ≤ t ^ 2 := by nlinarith [ht_cube]
        calc sj ^ 3 ≤ (t ^ 2) ^ 3 := pow_le_pow_left₀ hsj_nonneg hsj_le_t2 3
          _ = (t ^ 3) ^ 2 := by ring
          _ = m3j ^ 2 := by rw [ht_cube]
    have hm3j_sq : m3j ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hm3j_nonneg hm3j_le_γ 2
    nlinarith [sq_nonneg sj, sq_nonneg γ]
  let S : Finset (Fin d) := Finset.univ.erase j
  let W' : Ω → ℝ := fun ω ↦ ∑ k ∈ S, Z k ω
  have hW'_meas : Measurable W' := Finset.measurable_sum _ fun k _ ↦ hmeas k
  have hW'_int2 : Integrable (fun ω ↦ W' ω ^ 2) P := by
    have hmem : ∀ k ∈ S, MemLp (Z k) 2 P := fun k _ ↦
      (memLp_two_iff_integrable_sq_norm (hmeas k).aestronglyMeasurable).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using h2 k)
    have hmemW' : MemLp W' 2 P :=
      (memLp_finsetSum' S hmem).ae_eq (ae_of_all _ fun ω ↦ by simp [W'])
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hW'_meas.aestronglyMeasurable).mp hmemW'
  have hW'_sq_sum : ∫ ω, W' ω ^ 2 ∂P = 1 - sj := by
    have hvar_S : ∑ k ∈ S, ∫ ω, Z k ω ^ 2 ∂P = 1 - sj := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin d ↦ ∫ ω, Z k ω ^ 2 ∂P)
        (Finset.mem_univ j)
      change sj + ∑ k ∈ S, ∫ ω, Z k ω ^ 2 ∂P = ∑ k : Fin d, ∫ ω, Z k ω ^ 2 ∂P at hadd
      linarith
    rw [← hvar_S]
    have hpt : (fun ω ↦ W' ω ^ 2) = fun ω ↦
        (∑ k ∈ S, Z k ω ^ 2) + ∑ k ∈ S, ∑ m ∈ S.erase k, Z k ω * Z m ω := by
      ext ω; dsimp only [W']; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.add_sum_erase S (fun m ↦ Z k ω * Z m ω) hk, sq]
    have hint_diag : Integrable (fun ω ↦ ∑ k ∈ S, Z k ω ^ 2) P :=
      integrable_finset_sum' S fun k _ ↦ h2 k
    have hint_off : ∀ k ∈ S, ∀ m ∈ S.erase k, Integrable (fun ω ↦ Z k ω * Z m ω) P := by
      intro k _ m hm
      have hne : k ≠ m := (Finset.mem_erase.mp hm).1.symm
      exact (hindep.indepFun hne).integrable_mul (hZ1 k) (hZ1 m)
    rw [hpt, integral_add hint_diag
      (integrable_finset_sum' S fun k hk ↦ integrable_finset_sum' (S.erase k) fun m hm ↦
        hint_off k hk m hm),
      integral_finset_sum' S fun k _ ↦ h2 k]
    have hoff_zero : ∫ ω, (∑ k ∈ S, ∑ m ∈ S.erase k, Z k ω * Z m ω) ∂P = 0 := by
      rw [integral_finset_sum' S fun k hk ↦ integrable_finset_sum' (S.erase k) fun m hm ↦
        hint_off k hk m hm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_finset_sum' (S.erase k) fun m hm ↦ hint_off k hk m hm]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : k ≠ m := (Finset.mem_erase.mp hm).1.symm
      rw [(hindep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hZ1 k).aestronglyMeasurable (hZ1 m).aestronglyMeasurable, hmean k, zero_mul]
    linarith
  have hW'_abs_le : ∫ ω, |W' ω| ∂P ≤ 1 - sj / 2 := by
    have hcs := integral_abs_sq_le_integral_sq hW'_meas.aemeasurable hW'_int2
    rw [hW'_sq_sum] at hcs
    have h1_nn : 0 ≤ ∫ ω, |W' ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
    nlinarith [sq_nonneg sj]
  set δ₀ : ℝ := (2 / 3 : ℝ) * γ
  have hδ₀_pos : 0 < δ₀ := by positivity
  let Y : Fin d → Ω → ℝ := fun k ω ↦ min (Z k ω ^ 2) (δ₀ * |Z k ω|)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    ((hmeas k).pow_const 2).min (measurable_const.mul (continuous_abs.measurable.comp (hmeas k)))
  have hY_nonneg : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦
    le_min (sq_nonneg _) (mul_nonneg hδ₀_pos.le (abs_nonneg _))
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦
    (h2 k).mono' (hY_meas k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_nonneg k ω)]
      exact min_le_left _ _)
  have hY_sq_int : ∀ k, Integrable (fun ω ↦ Y k ω ^ 2) P := fun k ↦
    ((h3 k).const_mul δ₀).mono' ((hY_meas k).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle1 : Y k ω ≤ Z k ω ^ 2 := min_le_left _ _
        have hle2 : Y k ω ≤ δ₀ * |Z k ω| := min_le_right _ _
        calc Y k ω ^ 2 = Y k ω * Y k ω := sq _
          _ ≤ (δ₀ * |Z k ω|) * Z k ω ^ 2 :=
              mul_le_mul hle2 hle1 (hY_nonneg k ω) (mul_nonneg hδ₀_pos.le (abs_nonneg _))
          _ = δ₀ * |Z k ω| ^ 3 := by rw [← sq_abs (Z k ω)]; ring)
  let V : Ω → ℝ := fun ω ↦ ∑ k ∈ S, Y k ω
  have hV_meas : Measurable V := Finset.measurable_sum _ fun k _ ↦ hY_meas k
  have hV_int : Integrable V P := integrable_finset_sum' S fun k _ ↦ hY_int k
  have hV_mean_ge : 5 / 8 - sj ≤ ∫ ω, V ω ∂P := by
    have hdiff_le : ∀ k : Fin d, ∫ ω, (Z k ω ^ 2 - Y k ω) ∂P ≤
        (1 / (4 * δ₀)) * ∫ ω, |Z k ω| ^ 3 ∂P := by
      intro k
      refine (integral_mono ((h2 k).sub (hY_int k)) ((h3 k).const_mul (1 / (4 * δ₀)))
        fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
      change Z k ω ^ 2 - min (Z k ω ^ 2) (δ₀ * |Z k ω|) ≤ _
      rcases le_total (Z k ω ^ 2) (δ₀ * |Z k ω|) with hle | hge
      · rw [min_eq_left hle, sub_self]
        positivity
      · rw [min_eq_right hge, ← sq_abs (Z k ω)]
        have hpoly : 4 * δ₀ * (|Z k ω| ^ 2 - δ₀ * |Z k ω|) ≤ |Z k ω| ^ 3 := by
          have hsq : 0 ≤ |Z k ω| * (|Z k ω| - 2 * δ₀) ^ 2 := by positivity
          linarith [show |Z k ω| ^ 3 - 4 * δ₀ * (|Z k ω| ^ 2 - δ₀ * |Z k ω|) =
            |Z k ω| * (|Z k ω| - 2 * δ₀) ^ 2 by ring]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
    have hsum_diff : ∑ k ∈ S, ∫ ω, (Z k ω ^ 2 - Y k ω) ∂P ≤ (1 / (4 * δ₀)) * γ := by
      calc ∑ k ∈ S, ∫ ω, (Z k ω ^ 2 - Y k ω) ∂P
          ≤ ∑ k ∈ S, (1 / (4 * δ₀)) * ∫ ω, |Z k ω| ^ 3 ∂P :=
            Finset.sum_le_sum fun k _ ↦ hdiff_le k
        _ = (1 / (4 * δ₀)) * ∑ k ∈ S, ∫ ω, |Z k ω| ^ 3 ∂P := by rw [← Finset.mul_sum]
        _ ≤ (1 / (4 * δ₀)) * γ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hγ_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun k _ _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
    have hV_eq : ∫ ω, V ω ∂P = (1 - sj) - ∑ k ∈ S, ∫ ω, (Z k ω ^ 2 - Y k ω) ∂P := by
      dsimp only [V]
      rw [integral_finset_sum' S fun k _ ↦ hY_int k]
      simp_rw [integral_sub (h2 _) (hY_int _), Finset.sum_sub_distrib]
      have hvar_S : ∑ k ∈ S, ∫ ω, Z k ω ^ 2 ∂P = 1 - sj := by
        have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin d ↦ ∫ ω, Z k ω ^ 2 ∂P)
          (Finset.mem_univ j)
        change sj + ∑ k ∈ S, ∫ ω, Z k ω ^ 2 ∂P = ∑ k : Fin d, ∫ ω, Z k ω ^ 2 ∂P at hadd
        linarith
      linarith
    have hinv : (1 / (4 * δ₀)) * γ = 3 / 8 := by
      dsimp only [δ₀]; field_simp [hγ_pos.ne']; ring
    linarith
  let U : Fin d → Ω → ℝ := fun k ω ↦ Y k ω - ∫ ω', Y k ω' ∂P
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (hY_meas k).sub measurable_const
  have hU_int : ∀ k, Integrable (U k) P := fun k ↦ (hY_int k).sub (integrable_const _)
  have hU_sq_int : ∀ k, Integrable (fun ω ↦ U k ω ^ 2) P := fun k ↦ by
    have h1' : Integrable (fun ω ↦ Y k ω ^ 2 - 2 * (∫ ω', Y k ω' ∂P) * Y k ω +
        (∫ ω', Y k ω' ∂P) ^ 2) P :=
      ((hY_sq_int k).sub ((hY_int k).const_mul _)).add (integrable_const _)
    exact h1'.congr (ae_of_all _ fun ω ↦ by dsimp only [U]; ring)
  have hU_mean : ∀ k, ∫ ω, U k ω ∂P = 0 := fun k ↦ by
    dsimp only [U]
    rw [integral_sub (hY_int k) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hU_indep : iIndepFun U P :=
    hindep.comp (fun k x ↦ min (x ^ 2) (δ₀ * |x|) - ∫ ω', Y k ω' ∂P) fun k ↦
      ((measurable_id.pow_const 2).min (measurable_const.mul continuous_abs.measurable)).sub
        measurable_const
  have hV_cen_int2 : Integrable (fun ω ↦ (V ω - ∫ ω', V ω' ∂P) ^ 2) P := by
    have h1' : Integrable (fun ω ↦ V ω ^ 2 - 2 * (∫ ω', V ω' ∂P) * V ω +
        (∫ ω', V ω' ∂P) ^ 2) P := by
      have hV_sq : Integrable (fun ω ↦ V ω ^ 2) P := by
        have hmem : ∀ k ∈ S, MemLp (Y k) 2 P := fun k _ ↦
          (memLp_two_iff_integrable_sq_norm (hY_meas k).aestronglyMeasurable).mpr
            (by simpa [Real.norm_eq_abs, sq_abs] using hY_sq_int k)
        have hmemV : MemLp V 2 P :=
          (memLp_finsetSum' S hmem).ae_eq (ae_of_all _ fun ω ↦ by simp [V])
        simpa [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hV_meas.aestronglyMeasurable).mp hmemV
      exact (hV_sq.sub (hV_int.const_mul _)).add (integrable_const _)
    exact h1'.congr (ae_of_all _ fun ω ↦ by ring)
  have hV_var_le : ∫ ω, (V ω - ∫ ω', V ω' ∂P) ^ 2 ∂P ≤ ((82 / 100 : ℝ) * γ) ^ 2 := by
    have hcen_eq : (fun ω ↦ V ω - ∫ ω', V ω' ∂P) = fun ω ↦ ∑ k ∈ S, U k ω := by
      ext ω; dsimp only [V, U]
      rw [integral_finset_sum' S fun k _ ↦ hY_int k, ← Finset.sum_sub_distrib]
    have hcen_ω : ∀ ω, V ω - ∫ ω', V ω' ∂P = ∑ k ∈ S, U k ω := congrFun hcen_eq
    have hpt : (fun ω ↦ (V ω - ∫ ω', V ω' ∂P) ^ 2) = fun ω ↦
        (∑ k ∈ S, U k ω ^ 2) + ∑ k ∈ S, ∑ m ∈ S.erase k, U k ω * U m ω := by
      ext ω; rw [hcen_ω ω, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.add_sum_erase S (fun m ↦ U k ω * U m ω) hk, sq]
    have hint_diag : Integrable (fun ω ↦ ∑ k ∈ S, U k ω ^ 2) P :=
      integrable_finset_sum' S fun k _ ↦ hU_sq_int k
    have hint_off : ∀ k ∈ S, ∀ m ∈ S.erase k, Integrable (fun ω ↦ U k ω * U m ω) P := by
      intro k _ m hm
      have hne : k ≠ m := (Finset.mem_erase.mp hm).1.symm
      exact (hU_indep.indepFun hne).integrable_mul (hU_int k) (hU_int m)
    rw [hpt, integral_add hint_diag
      (integrable_finset_sum' S fun k hk ↦ integrable_finset_sum' (S.erase k) fun m hm ↦
        hint_off k hk m hm),
      integral_finset_sum' S fun k _ ↦ hU_sq_int k]
    have hoff_zero : ∫ ω, (∑ k ∈ S, ∑ m ∈ S.erase k, U k ω * U m ω) ∂P = 0 := by
      rw [integral_finset_sum' S fun k hk ↦ integrable_finset_sum' (S.erase k) fun m hm ↦
        hint_off k hk m hm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_finset_sum' (S.erase k) fun m hm ↦ hint_off k hk m hm]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : k ≠ m := (Finset.mem_erase.mp hm).1.symm
      rw [(hU_indep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hU_int k).aestronglyMeasurable (hU_int m).aestronglyMeasurable, hU_mean k, zero_mul]
    have hdiag_le : ∑ k ∈ S, ∫ ω, U k ω ^ 2 ∂P ≤ δ₀ * γ := by
      have hk_le : ∀ k : Fin d, ∫ ω, U k ω ^ 2 ∂P ≤ δ₀ * ∫ ω, |Z k ω| ^ 3 ∂P := by
        intro k
        have heval : ∫ ω, U k ω ^ 2 ∂P = (∫ ω, Y k ω ^ 2 ∂P) - (∫ ω', Y k ω' ∂P) ^ 2 := by
          have hsub_k : Integrable (fun ω ↦ Y k ω ^ 2 - 2 * (∫ ω', Y k ω' ∂P) * Y k ω) P :=
            (hY_sq_int k).sub ((hY_int k).const_mul _)
          have hptk : (fun ω ↦ U k ω ^ 2) = fun ω ↦ Y k ω ^ 2 - 2 * (∫ ω', Y k ω' ∂P) * Y k ω +
              (∫ ω', Y k ω' ∂P) ^ 2 := by ext ω; dsimp only [U]; ring
          rw [hptk, integral_add hsub_k (integrable_const _),
            integral_sub (hY_sq_int k) ((hY_int k).const_mul _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
          ring
        have hY2_le : ∫ ω, Y k ω ^ 2 ∂P ≤ δ₀ * ∫ ω, |Z k ω| ^ 3 ∂P := by
          refine (integral_mono (hY_sq_int k) ((h3 k).const_mul δ₀) fun ω ↦ ?_).trans_eq
            (integral_const_mul _ _)
          have hle1 : Y k ω ≤ Z k ω ^ 2 := min_le_left _ _
          have hle2 : Y k ω ≤ δ₀ * |Z k ω| := min_le_right _ _
          calc Y k ω ^ 2 = Y k ω * Y k ω := sq _
            _ ≤ (δ₀ * |Z k ω|) * Z k ω ^ 2 :=
                mul_le_mul hle2 hle1 (hY_nonneg k ω) (mul_nonneg hδ₀_pos.le (abs_nonneg _))
            _ = δ₀ * |Z k ω| ^ 3 := by rw [← sq_abs (Z k ω)]; ring
        nlinarith [sq_nonneg (∫ ω', Y k ω' ∂P)]
      calc ∑ k ∈ S, ∫ ω, U k ω ^ 2 ∂P
          ≤ ∑ k ∈ S, δ₀ * ∫ ω, |Z k ω| ^ 3 ∂P := Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = δ₀ * ∑ k ∈ S, ∫ ω, |Z k ω| ^ 3 ∂P := by rw [← Finset.mul_sum]
        _ ≤ δ₀ * γ := by
            refine mul_le_mul_of_nonneg_left ?_ hδ₀_pos.le
            rw [hγ_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun k _ _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
    have hconst_sq : δ₀ * γ ≤ ((82 / 100 : ℝ) * γ) ^ 2 := by
      dsimp only [δ₀]; nlinarith [sq_nonneg γ]
    linarith
  have hV_abs_le : ∫ ω, |V ω - ∫ ω', V ω' ∂P| ∂P ≤ (82 / 100 : ℝ) * γ := by
    have hcs := integral_abs_sq_le_integral_sq (hV_meas.sub measurable_const).aemeasurable
      hV_cen_int2
    simp only [Pi.sub_apply] at hcs
    have h1_nn : 0 ≤ ∫ ω, |V ω - ∫ ω', V ω' ∂P| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
    nlinarith [sq_nonneg γ]
  exact ⟨hsj_lt, hW'_abs_le, hV_mean_ge, hV_abs_le⟩

/-- Leave-one-out interval concentration inequality for `W' = ∑_{k ≠ j} Z_k`
(Chen, Goldstein, and Shao 2011, p. 54): when `(47 / 5) * γ < 1`,
`ℙ(c ≤ W' ≤ d₀) ≤ (111 / 100) * (d₀ - c) + (354 / 100) * γ`. -/
lemma leave_one_out_interval_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Fin d → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ j, Measurable (Z j))
    (hmean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (h3 : ∀ j, Integrable (fun ω ↦ |Z j ω| ^ 3) P)
    (hvar : ∑ j : Fin d, ∫ ω, Z j ω ^ 2 ∂P = 1)
    {γ : ℝ} (hγ_def : γ = ∑ j : Fin d, ∫ ω, |Z j ω| ^ 3 ∂P)
    (hγ_pos : 0 < γ) (hγ_small : (47 / 5 : ℝ) * γ < 1)
    (j : Fin d) {c d₀ : ℝ} (hcd : c ≤ d₀) :
    P.real {ω | c ≤ ∑ k ∈ Finset.univ.erase j, Z k ω ∧
        ∑ k ∈ Finset.univ.erase j, Z k ω ≤ d₀} ≤
      (111 / 100 : ℝ) * (d₀ - c) + (354 / 100 : ℝ) * γ := by
  obtain ⟨hsj_lt, hW'_abs_le, hV_mean_ge, hV_abs_le⟩ :=
    leave_one_out_truncation_bounds hindep hmeas hmean h3 hvar hγ_def hγ_pos hγ_small j
  have h2 : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) P := fun k ↦ by
    simpa [sq_abs] using integrable_abs_pow_of_le (by omega : 2 ≤ 3) (hmeas k).aemeasurable (h3 k)
  have hZ1 : ∀ k, Integrable (Z k) P := fun k ↦ by
    have habs : Integrable (fun ω ↦ |Z k ω|) P := by
      simpa [pow_one] using
        integrable_abs_pow_of_le (by omega : 1 ≤ 3) (hmeas k).aemeasurable (h3 k)
    exact habs.mono' (hmeas k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  set sj : ℝ := ∫ ω, Z j ω ^ 2 ∂P
  let S : Finset (Fin d) := Finset.univ.erase j
  let W' : Ω → ℝ := fun ω ↦ ∑ k ∈ S, Z k ω
  have hW'_meas : Measurable W' := Finset.measurable_sum _ fun k _ ↦ hmeas k
  have hW'_int2 : Integrable (fun ω ↦ W' ω ^ 2) P := by
    have hmem : ∀ k ∈ S, MemLp (Z k) 2 P := fun k _ ↦
      (memLp_two_iff_integrable_sq_norm (hmeas k).aestronglyMeasurable).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using h2 k)
    have hmemW' : MemLp W' 2 P :=
      (memLp_finsetSum' S hmem).ae_eq (ae_of_all _ fun ω ↦ by simp [W'])
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hW'_meas.aestronglyMeasurable).mp hmemW'
  set δ₀ : ℝ := (2 / 3 : ℝ) * γ
  have hδ₀_pos : 0 < δ₀ := by positivity
  let Y : Fin d → Ω → ℝ := fun k ω ↦ min (Z k ω ^ 2) (δ₀ * |Z k ω|)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    ((hmeas k).pow_const 2).min (measurable_const.mul (continuous_abs.measurable.comp (hmeas k)))
  have hY_nonneg : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦
    le_min (sq_nonneg _) (mul_nonneg hδ₀_pos.le (abs_nonneg _))
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦
    (h2 k).mono' (hY_meas k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_nonneg k ω)]
      exact min_le_left _ _)
  let V : Ω → ℝ := fun ω ↦ ∑ k ∈ S, Y k ω
  have hV_meas : Measurable V := Finset.measurable_sum _ fun k _ ↦ hY_meas k
  have hV_int : Integrable V P := integrable_finset_sum' S fun k _ ↦ hY_int k
  set a : ℝ := c - δ₀
  set b : ℝ := d₀ + δ₀
  set L : ℝ := b - a
  have hL_pos : 0 < L := by dsimp only [L, a, b]; linarith
  let g : ℝ → ℝ := fun w ↦ max (-(L / 2)) (min (L / 2) (w - (a + b) / 2))
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_abs : ∀ w, |g w| ≤ L / 2 := fun w ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_mono : ∀ x y, x ≤ y → g x ≤ g y := fun x y hxy ↦
    max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hxy _))
  have hg_linear : ∀ w ∈ Set.Icc a b, g w = w - (a + b) / 2 := by
    intro w hw
    have h1 : w - (a + b) / 2 ≤ L / 2 := by dsimp only [L]; linarith [hw.2]
    have h2 : -(L / 2) ≤ w - (a + b) / 2 := by dsimp only [L]; linarith [hw.1]
    simp [g, min_eq_right h1, max_eq_right h2]
  have hg_top : ∀ w, b ≤ w → g w = L / 2 := by
    intro w hw
    have h1 : L / 2 ≤ w - (a + b) / 2 := by dsimp only [L]; linarith
    simp [g, min_eq_left h1]
    linarith
  have hg_bot : ∀ w, w ≤ a → g w = -(L / 2) := by
    intro w hw
    have h1 : w - (a + b) / 2 ≤ -(L / 2) := by dsimp only [L]; linarith
    have h2 : min (L / 2) (w - (a + b) / 2) ≤ -(L / 2) := (min_le_right _ _).trans h1
    simp [g, max_eq_left h2]
  have hub_Wg : ∫ ω, W' ω * g (W' ω) ∂P ≤ (L / 2) * (1 - sj / 2) := by
    have hWg_int : Integrable (fun ω ↦ W' ω * g (W' ω)) P := by
      have hW'1 : Integrable (fun ω ↦ |W' ω|) P := by
        simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 2) hW'_meas.aemeasurable
          (by simpa [sq_abs] using hW'_int2)
      refine (hW'1.const_mul (L / 2)).mono'
        (hW'_meas.mul (hg_cont.measurable.comp hW'_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (L / 2)]
      exact mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
    calc ∫ ω, W' ω * g (W' ω) ∂P
        ≤ ∫ ω, (L / 2) * |W' ω| ∂P := by
          refine integral_mono hWg_int
            (((integrable_abs_pow_of_le (by omega : 1 ≤ 2) hW'_meas.aemeasurable
              (by simpa [sq_abs] using hW'_int2)).congr (ae_of_all _ fun ω ↦ by simp)).const_mul
              (L / 2)) fun ω ↦ ?_
          calc W' ω * g (W' ω) ≤ |W' ω * g (W' ω)| := le_abs_self _
            _ = |W' ω| * |g (W' ω)| := abs_mul _ _
            _ ≤ |W' ω| * (L / 2) := mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
            _ = (L / 2) * |W' ω| := by ring
      _ = (L / 2) * ∫ ω, |W' ω| ∂P := integral_const_mul _ _
      _ ≤ (L / 2) * (1 - sj / 2) := mul_le_mul_of_nonneg_left hW'_abs_le (by positivity)
  let E : Set Ω := {ω | c ≤ W' ω ∧ W' ω ≤ d₀}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const hW'_meas).inter (measurableSet_le hW'_meas measurable_const)
  have hlb_Wg : (∫ ω, V ω ∂P) * P.real E - (82 / 100 : ℝ) * γ ≤ ∫ ω, W' ω * g (W' ω) ∂P := by
    have hsplit_Wg : ∫ ω, W' ω * g (W' ω) ∂P =
        ∑ k ∈ S, ∫ ω, Z k ω * (g (W' ω) - g (W' ω - Z k ω)) ∂P := by
      have hpt : (fun ω ↦ W' ω * g (W' ω)) = fun ω ↦ ∑ k ∈ S, Z k ω * g (W' ω) := by
        ext ω; dsimp only [W']; rw [Finset.sum_mul]
      have hZg_int : ∀ k ∈ S, Integrable (fun ω ↦ Z k ω * g (W' ω)) P := fun k _ ↦
        ((hZ1 k).norm.const_mul (L / 2)).mono'
          ((hmeas k).mul (hg_cont.measurable.comp hW'_meas)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (L / 2)]
            exact mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _))
      rw [hpt, integral_finset_sum' S hZg_int]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      let W'k : Ω → ℝ := fun ω ↦ ∑ m ∈ S.erase k, Z m ω
      have hW'k_split : ∀ ω, W' ω - Z k ω = W'k ω := fun ω ↦ by
        dsimp only [W', W'k]
        rw [← Finset.add_sum_erase S (fun m ↦ Z m ω) hk, add_sub_cancel_left]
      have hW'k_meas : Measurable W'k := Finset.measurable_sum _ fun m _ ↦ hmeas m
      have hindep_k : IndepFun (Z k) W'k P := by
        have hW'k_fn : (∑ m ∈ S.erase k, Z m) = W'k := by ext ω; simp [W'k]
        rw [← hW'k_fn]
        exact (hindep.indepFun_finsetSum_of_notMem hmeas (Finset.notMem_erase k S)).symm
      have hZgW'k_int : Integrable (fun ω ↦ Z k ω * g (W'k ω)) P :=
        ((hZ1 k).norm.const_mul (L / 2)).mono'
          ((hmeas k).mul (hg_cont.measurable.comp hW'k_meas)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (L / 2)]
            exact mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _))
      have hZgW'k_zero : ∫ ω, Z k ω * g (W'k ω) ∂P = 0 := by
        have hind_g : IndepFun (Z k) (fun ω ↦ g (W'k ω)) P :=
          hindep_k.comp measurable_id hg_cont.measurable
        rw [hind_g.integral_fun_mul_eq_mul_integral (hZ1 k).aestronglyMeasurable
          (hg_cont.measurable.comp hW'k_meas).aestronglyMeasurable, hmean k, zero_mul]
      have hsub := integral_sub (hZg_int k hk) hZgW'k_int
      have hptk : (fun ω ↦ Z k ω * (g (W' ω) - g (W' ω - Z k ω))) =
          fun ω ↦ Z k ω * g (W' ω) - Z k ω * g (W'k ω) := by
        ext ω; rw [hW'k_split ω]; ring
      rw [hptk, hsub, hZgW'k_zero, sub_zero]
    have hpt_lb : ∀ k ∈ S, ∀ ω,
        Y k ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤
          Z k ω * (g (W' ω) - g (W' ω - Z k ω)) := by
      intro k _ ω
      by_cases hE : ω ∈ E
      · rw [Set.indicator_of_mem hE, mul_one]
        have hw1 : W' ω ∈ Set.Icc a b :=
          ⟨by dsimp [a]; linarith [hE.1], by dsimp [b]; linarith [hE.2]⟩
        dsimp only [Y]
        rcases le_total (Z k ω) 0 with hZnonpos | hZnonneg
        · rw [abs_of_nonpos hZnonpos]
          by_cases hZge : -δ₀ ≤ Z k ω
          · have hw2 : W' ω - Z k ω ∈ Set.Icc a b :=
              ⟨by dsimp [a]; linarith [hE.1], by dsimp [b]; linarith [hE.2]⟩
            have hmin : min (Z k ω ^ 2) (δ₀ * -Z k ω) ≤ Z k ω ^ 2 := min_le_left _ _
            rw [hg_linear _ hw1, hg_linear _ hw2]
            linarith [show Z k ω * (W' ω - (a + b) / 2 - (W' ω - Z k ω - (a + b) / 2)) =
              Z k ω ^ 2 by ring]
          · push Not at hZge
            have hmin : min (Z k ω ^ 2) (δ₀ * -Z k ω) ≤ δ₀ * -Z k ω := min_le_right _ _
            have hdiff_le : g (W' ω) - g (W' ω - Z k ω) ≤ -δ₀ := by
              rw [hg_linear _ hw1]
              by_cases hw2b : b ≤ W' ω - Z k ω
              · rw [hg_top _ hw2b]; dsimp only [L, a, b]; linarith [hE.2]
              · push Not at hw2b
                have hw2 : W' ω - Z k ω ∈ Set.Icc a b :=
                  ⟨by dsimp [a]; linarith [hE.1], hw2b.le⟩
                rw [hg_linear _ hw2]; linarith
            nlinarith
        · rw [abs_of_nonneg hZnonneg]
          by_cases hZle : Z k ω ≤ δ₀
          · have hw2 : W' ω - Z k ω ∈ Set.Icc a b :=
              ⟨by dsimp [a]; linarith [hE.1], by dsimp [b]; linarith [hE.2]⟩
            have hmin : min (Z k ω ^ 2) (δ₀ * Z k ω) ≤ Z k ω ^ 2 := min_le_left _ _
            rw [hg_linear _ hw1, hg_linear _ hw2]
            linarith [show Z k ω * (W' ω - (a + b) / 2 - (W' ω - Z k ω - (a + b) / 2)) =
              Z k ω ^ 2 by ring]
          · push Not at hZle
            have hmin : min (Z k ω ^ 2) (δ₀ * Z k ω) ≤ δ₀ * Z k ω := min_le_right _ _
            have hdiff_ge : δ₀ ≤ g (W' ω) - g (W' ω - Z k ω) := by
              rw [hg_linear _ hw1]
              by_cases hw2a : W' ω - Z k ω ≤ a
              · rw [hg_bot _ hw2a]; dsimp only [L, a, b]; linarith [hE.1]
              · push Not at hw2a
                have hw2 : W' ω - Z k ω ∈ Set.Icc a b :=
                  ⟨hw2a.le, by dsimp [b]; linarith [hE.2]⟩
                rw [hg_linear _ hw2]; linarith
            nlinarith
      · rw [Set.indicator_of_notMem hE, mul_zero]
        rcases le_total 0 (Z k ω) with hZ0 | hZ0
        · exact mul_nonneg hZ0 (sub_nonneg.mpr (hg_mono _ _ (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos hZ0 (sub_nonpos.mpr (hg_mono _ _ (by linarith)))
    have hVI_int : Integrable (fun ω ↦ V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) P := by
      refine hV_int.norm.mono'
        ((hV_meas.mul (measurable_const.indicator hE_meas)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hE : ω ∈ E <;> simp [hE]
    have hsum_lb : ∫ ω, V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P ≤
        ∑ k ∈ S, ∫ ω, Z k ω * (g (W' ω) - g (W' ω - Z k ω)) ∂P := by
      have hptV : (fun ω ↦ V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) =
          fun ω ↦ ∑ k ∈ S, Y k ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω := by
        ext ω; dsimp only [V]; rw [Finset.sum_mul]
      have hYI_int : ∀ k ∈ S,
          Integrable (fun ω ↦ Y k ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) P := by
        intro k _
        refine (hY_int k).norm.mono'
          ((hY_meas k).mul (measurable_const.indicator hE_meas)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hE : ω ∈ E <;> simp [hE]
      have hterm_int : ∀ k ∈ S, Integrable (fun ω ↦ Z k ω * (g (W' ω) - g (W' ω - Z k ω))) P := by
        intro k _
        refine ((hZ1 k).norm.const_mul L).mono'
          ((hmeas k).mul ((hg_cont.measurable.comp hW'_meas).sub
            (hg_cont.measurable.comp (hW'_meas.sub (hmeas k))))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm L]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_sub (g (W' ω)) (g (W' ω - Z k ω)), hg_abs (W' ω), hg_abs (W' ω - Z k ω)]
      rw [hptV, integral_finset_sum' S hYI_int]
      exact Finset.sum_le_sum fun k hk ↦ integral_mono (hYI_int k hk) (hterm_int k hk) (hpt_lb k hk)
    have hVI_decomp : (∫ ω, V ω ∂P) * P.real E - (82 / 100 : ℝ) * γ ≤
        ∫ ω, V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
      have h1 : ∫ ω, V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P =
          (∫ ω, V ω ∂P) * P.real E +
            ∫ ω, (V ω - ∫ ω', V ω' ∂P) * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
        have hI_int : Integrable (E.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
          (integrable_const 1).indicator hE_meas
        have hpt1 : (fun ω ↦ V ω * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) =
            fun ω ↦ (∫ ω', V ω' ∂P) * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω +
              (V ω - ∫ ω', V ω' ∂P) * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω := by
          ext ω; ring
        have hdiff_int : Integrable (fun ω ↦ (V ω - ∫ ω', V ω' ∂P) *
            E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) P :=
          (hVI_int.sub (hI_int.const_mul _)).congr
            (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
        rw [hpt1, integral_add (hI_int.const_mul _) hdiff_int, integral_const_mul,
          integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
      have h2 : -(∫ ω, |V ω - ∫ ω', V ω' ∂P| ∂P) ≤
          ∫ ω, (V ω - ∫ ω', V ω' ∂P) * E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
        have hdiff_int : Integrable (fun ω ↦ (V ω - ∫ ω', V ω' ∂P) *
            E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) P :=
          (hVI_int.sub (((integrable_const 1).indicator hE_meas).const_mul _)).congr
            (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
        have habs_int : Integrable (fun ω ↦ |V ω - ∫ ω', V ω' ∂P|) P :=
          (hV_int.sub (integrable_const _)).norm
        have hle' := integral_mono habs_int.neg hdiff_int fun ω ↦ by
          dsimp only
          by_cases hE : ω ∈ E
          · simp [hE]
            linarith [neg_abs_le (V ω - ∫ ω', V ω' ∂P)]
          · simp [hE, abs_nonneg]
        simp only [Pi.neg_apply] at hle'
        rw [integral_neg] at hle'
        exact hle'
      linarith
    linarith
  have hPE_nn : 0 ≤ P.real E := measureReal_nonneg
  have hcomb : (5 / 8 - sj) * P.real E ≤ (L / 2) * (1 - sj / 2) + (82 / 100 : ℝ) * γ := by
    have hmul : (5 / 8 - sj) * P.real E ≤ (∫ ω, V ω ∂P) * P.real E :=
      mul_le_mul_of_nonneg_right hV_mean_ge hPE_nn
    linarith
  have hden_gt : 2 / 5 < 5 / 8 - sj := by linarith
  have hnum_lt : 1 - sj / 2 < (222 / 100 : ℝ) * (5 / 8 - sj) := by nlinarith
  have hL_eq : L = d₀ - c + (4 / 3 : ℝ) * γ := by dsimp only [L, a, b, δ₀]; ring
  have hstep1 : (5 / 8 - sj) * P.real E ≤
      (222 / 100 : ℝ) * (5 / 8 - sj) * (L / 2) + (82 / 100 : ℝ) * γ := by
    nlinarith [hL_pos]
  have hstep2 : (2 / 5 : ℝ) * P.real E ≤ (5 / 8 - sj) * P.real E :=
    mul_le_mul_of_nonneg_right hden_gt.le hPE_nn
  have hcancel : (5 / 8 - sj) * ((2 / 5 : ℝ) * P.real E) ≤
      (5 / 8 - sj) * ((2 / 5 : ℝ) * ((111 / 100 : ℝ) * L) + (82 / 100 : ℝ) * γ) := by
    nlinarith
  have hfinal : (2 / 5 : ℝ) * P.real E ≤
      (2 / 5 : ℝ) * ((111 / 100 : ℝ) * L) + (82 / 100 : ℝ) * γ :=
    (mul_le_mul_iff_of_pos_left (by linarith : 0 < 5 / 8 - sj)).mp hcancel
  dsimp only [E] at hfinal
  rw [hL_eq] at hfinal
  linarith

end Papers.arxiv_2104_05041
