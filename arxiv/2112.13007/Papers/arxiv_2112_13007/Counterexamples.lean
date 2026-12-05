module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.EffectiveRadiusBounds

/-!
# Counterexample to the Drift Exponent in `Proposition \ref{prop-bnd-I}(ii)`

This module provides a formal counterexample (`not_prop_bnd_I_two_exp_in_dim_three`) showing that
the `a^{-2} \vee 1` exponent stated in `Proposition \ref{prop-bnd-I}(ii)` (`main.tex` line 624)
cannot hold uniformly in `a > 0` and `N ≥ 1` in dimension `d = 3`: taking `N = M^2` and
`a = (2 M)^{-1}` yields `I_1 ≥ (1 / 54) M^9`, whereas `C (a^{-2} \vee 1) N^3 = 4 C M^8`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-- Auxiliary polynomial-vs-Gaussian tail bound for `M ≥ 1`:
`((2 M^2 + 1)^3)^2 * 3 * exp(-(M / 12)^2 / 432) ≤ K_tail / M^2`. -/
private lemma exists_tail_const :
    ∃ K_tail : ℕ, 0 < K_tail ∧
      ∀ M : ℕ, 1 ≤ M →
        ((2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 3) ^ 2 * 3 *
            Real.exp (-(((M : ℝ) / 4) / 3) ^ 2 / (2 * 216)) ≤
          (K_tail : ℝ) / (M : ℝ) ^ 2 := by
  refine ⟨3 * 6 ^ 6 * Nat.factorial 7 * 62208 ^ 7, by positivity, fun M hM1 ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let x : ℝ := (M : ℝ) ^ 2 / 62208
  have hx_pos : 0 < x := by positivity
  have harg : -(((M : ℝ) / 4) / 3) ^ 2 / (2 * 216) = -x := by
    dsimp [x]; ring
  have hexp_bound : Real.exp (-x) ≤ (Nat.factorial 7 : ℝ) / x ^ 7 := by
    have hterm : x ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 8
      exact (Finset.single_le_sum (fun k _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega))).trans hsum
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
    exact hterm
  have hpoly : ((2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 3) ^ 2 * 3 ≤ 3 * 6 ^ 6 * (M : ℝ) ^ 12 := by
    have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    have h1 : 2 * ((M ^ 2 : ℕ) : ℝ) + 1 ≤ 6 * (M : ℝ) ^ 2 := by
      push_cast; linarith
    have h2 : ((2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 3) ^ 2 = (2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 6 := by ring
    have h3 : (2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 6 ≤ (6 * (M : ℝ) ^ 2) ^ 6 :=
      pow_le_pow_left₀ (by positivity) h1 6
    have h4 : (6 * (M : ℝ) ^ 2) ^ 6 * 3 = 3 * 6 ^ 6 * (M : ℝ) ^ 12 := by ring
    linarith
  calc
    ((2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 3) ^ 2 * 3 *
        Real.exp (-(((M : ℝ) / 4) / 3) ^ 2 / (2 * 216))
      = ((2 * ((M ^ 2 : ℕ) : ℝ) + 1) ^ 3) ^ 2 * 3 * Real.exp (-x) := by rw [harg]
    _ ≤ (3 * 6 ^ 6 * (M : ℝ) ^ 12) * ((Nat.factorial 7 : ℝ) / x ^ 7) :=
        mul_le_mul hpoly hexp_bound (Real.exp_pos _).le (by positivity)
    _ = ((3 * 6 ^ 6 * Nat.factorial 7 * 62208 ^ 7 : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
        dsimp [x]
        push_cast
        field_simp [hM_pos.ne']
        ring

/-- Formal counterexample to the `a^{-2} \vee 1` exponent in `Proposition \ref{prop-bnd-I}(ii)`
(`main.tex` line 624) in dimension `d = 3`: for `N = M^2` and `a = (2 M)^{-1}` (`M ≥ 1`),
`driftCollisionEnergy 3 N 1 1 a ≥ (1 / 54) * M^9`, whereas `C * 1 * ((a⁻¹)^2 ∨ 1) * N^3 =
4 C M^8`. -/
theorem not_prop_bnd_I_two_exp_in_dim_three :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ {a : ℝ}, 0 < a →
        driftCollisionEnergy 3 N 1 1 a ≤ C * 1 * max ((a⁻¹) ^ 2) 1 * (N : ℝ) ^ 3 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨K_tail, _hK_tail_pos, htail_bound⟩ := exists_tail_const
  let M : ℕ := max 1 (max (⌊216 * C⌋₊ + 1) (2 * K_tail))
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_C_nat : ⌊216 * C⌋₊ + 1 ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
  have hM_K_nat : 2 * K_tail ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hC_lt_M : 216 * C < (M : ℝ) := by
    have h1 : 216 * C < (⌊216 * C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (216 * C)
    have h2 : ((⌊216 * C⌋₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM_C_nat
    push_cast at h2
    linarith
  have hK_le_M : 2 * (K_tail : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_K_nat
  let N : ℕ := M ^ 2
  have hN1 : 1 ≤ N := one_le_pow₀ hM1
  have hN_cast : (N : ℝ) = (M : ℝ) ^ 2 := by simp [N]
  let a : ℝ := (2 * (M : ℝ))⁻¹
  have ha_pos : 0 < a := by positivity
  let r : ℝ := (M : ℝ) / 4
  have hr_pos : 0 < r := by positivity
  have hP_gt :
      (dgffMeasure 3 3 N 1).real {v : FieldSpace 3 3 N | r < effectiveRadius 3 3 N v} ≤
        1 / 2 := by
    have hP := dgffMeasure_effectiveRadius_gt_le (d := 3) (D := 3) (N := N) (by decide)
      (by norm_num : (0 : ℝ) < 216) hr_pos fun i z w ↦
        (variance_dgff_increment_le_three (d := 3) (D := 3) (N := N)
          (by decide) hN1 zero_lt_one i w z).trans_eq (by norm_num)
    have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    calc
      (dgffMeasure 3 3 N 1).real {v : FieldSpace 3 3 N | r < effectiveRadius 3 3 N v}
        ≤ ((2 * (N : ℝ) + 1) ^ 3) ^ 2 * 3 * Real.exp (-(r / 3) ^ 2 / (2 * 216)) := hP
      _ ≤ (K_tail : ℝ) / (M : ℝ) ^ 2 := htail_bound M hM1
      _ ≤ (K_tail : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pos hM_le_M2
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hM_pos (by norm_num)]
          linarith
  let E : Set (FieldSpace 3 3 N) := {v : FieldSpace 3 3 N | effectiveRadius 3 3 N v ≤ r}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_effectiveRadius 3 3 N) measurable_const
  have hE_prob : (1 / 2 : ℝ) ≤ (dgffMeasure 3 3 N 1).real E := by
    let Ec : Set (FieldSpace 3 3 N) := {v : FieldSpace 3 3 N | r < effectiveRadius 3 3 N v}
    have hEc_meas : MeasurableSet Ec :=
      measurableSet_lt measurable_const (measurable_effectiveRadius 3 3 N)
    have hcompl : Ecᶜ = E := by ext v; simp [Ec, E]
    have hadd := measureReal_add_measureReal_compl (μ := dgffMeasure 3 3 N 1) hEc_meas
    have huniv : (dgffMeasure 3 3 N 1).real Set.univ = 1 := by simp [Measure.real]
    rw [hcompl] at hadd
    linarith
  have hE_lower :
      ∀ v ∈ E,
        (1 / 27 : ℝ) * (M : ℝ) ^ 9 ≤
          ∫ y : EuclideanSpace ℝ (Fin 3),
            localTime 3 3 N y (v + linearDriftField 3 N a) ^ 2 := by
    intro v hv
    have hrad : effectiveRadius 3 3 N (v + linearDriftField 3 N a) < 3 * (M : ℝ) := by
      rw [effectiveRadius_def, Finset.sup'_lt_iff]
      intro p _
      have hv_pair : ‖v p.1 - v p.2‖ ≤ r :=
        (norm_sub_le_effectiveRadius 3 3 N v p.1 p.2).trans hv
      have hdrift_coord :
          ∀ i : Fin 3,
            |((linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2).ofLp i)| ≤ (M : ℝ) := by
        intro i
        rw [WithLp.ofLp_sub, Pi.sub_apply, linearDriftField_apply, linearDriftField_apply,
          ← mul_sub, abs_mul, abs_of_pos ha_pos]
        have hp1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp p.1.2 i)
        have hp2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp p.2.2 i)
        have hdiff_le : |(p.1.1 i : ℝ) - (p.2.1 i : ℝ)| ≤ 2 * (M : ℝ) ^ 2 := by
          rw [abs_le]
          have h1 : -(N : ℝ) ≤ (p.1.1 i : ℝ) := by exact_mod_cast hp1.1
          have h2 : (p.1.1 i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp1.2
          have h3 : -(N : ℝ) ≤ (p.2.1 i : ℝ) := by exact_mod_cast hp2.1
          have h4 : (p.2.1 i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp2.2
          rw [hN_cast] at h1 h2 h3 h4
          constructor <;> linarith
        calc
          a * |(p.1.1 i : ℝ) - (p.2.1 i : ℝ)| ≤ a * (2 * (M : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le ha_pos.le
          _ = (M : ℝ) := by
            dsimp [a]; field_simp [hM_pos.ne']
      have hdrift_norm :
          ‖linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2‖ ≤ 2 * (M : ℝ) := by
        have hsq :
            ‖linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2‖ ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum_le :
              (∑ i : Fin 3,
                ‖(linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2).ofLp i‖ ^ 2) ≤
                ∑ _i : Fin 3, (M : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdrift_coord i) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
          have h3_cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
          rw [h3_cast] at hsum_le
          have hM2_nn : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
          have h4M2 : (2 * (M : ℝ)) ^ 2 = 4 * (M : ℝ) ^ 2 := by ring
          linarith
        calc
          ‖linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2‖
            = Real.sqrt (‖linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((2 * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * (M : ℝ) := Real.sqrt_sq (by positivity)
      have htri :
          ‖(v + linearDriftField 3 N a) p.1 - (v + linearDriftField 3 N a) p.2‖ ≤
            ‖v p.1 - v p.2‖ + ‖linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2‖ := by
        have heq :
            (v + linearDriftField 3 N a) p.1 - (v + linearDriftField 3 N a) p.2 =
              (v p.1 - v p.2) + (linearDriftField 3 N a p.1 - linearDriftField 3 N a p.2) := by
          simp only [Pi.add_apply]; abel
        rw [heq]
        exact norm_add_le _ _
      dsimp [r] at hv_pair
      linarith
    have h3M1 : 1 ≤ 3 * (M : ℝ) := by linarith
    have hr3_pos : 0 < 3 * (M : ℝ) := by positivity
    have hlt :=
      integral_localTime_sq_ge_of_effectiveRadius_lt (by decide : 1 ≤ 3) hN1 hr3_pos hrad
    rw [max_eq_left h3M1] at hlt
    have hsimp :
        ((4 / 3 : ℝ) ^ 3) * (N : ℝ) ^ (2 * 3) / (3 * (M : ℝ)) ^ 3 =
          (64 / 729 : ℝ) * (M : ℝ) ^ 9 := by
      rw [hN_cast]
      field_simp [hM_pos.ne']
      ring
    rw [hsimp] at hlt
    have hM9_nn : 0 ≤ (M : ℝ) ^ 9 := pow_nonneg hM_pos.le 9
    linarith
  have hI1_ge : (1 / 54 : ℝ) * (M : ℝ) ^ 9 ≤ driftCollisionEnergy 3 N 1 1 a := by
    rw [driftCollisionEnergy_def, one_mul, shiftedDgffMeasure_eq_map_add (by decide) N 1 a]
    have hmeas_add : Measurable (fun v : FieldSpace 3 3 N ↦ v + linearDriftField 3 N a) :=
      continuous_id.add continuous_const |>.measurable
    have hint_s :
        Integrable
          (fun u : FieldSpace 3 3 N ↦
            ∫ y : EuclideanSpace ℝ (Fin 3), localTime 3 3 N y u ^ 2)
          (shiftedDgffMeasure 3 N 1 a) :=
      integrable_integral_localTime_sq
    have hint_s' :
        Integrable
          (fun u : FieldSpace 3 3 N ↦
            ∫ y : EuclideanSpace ℝ (Fin 3), localTime 3 3 N y u ^ 2)
          ((dgffMeasure 3 3 N 1).map (fun v ↦ v + linearDriftField 3 N a)) := by
      rwa [← shiftedDgffMeasure_eq_map_add (by decide) N 1 a]
    have hint_full :
        Integrable
          (fun v : FieldSpace 3 3 N ↦
            ∫ y : EuclideanSpace ℝ (Fin 3),
              localTime 3 3 N y (v + linearDriftField 3 N a) ^ 2)
          (dgffMeasure 3 3 N 1) :=
      (integrable_map_measure hint_s'.aestronglyMeasurable hmeas_add.aemeasurable).mp hint_s'
    rw [integral_map hmeas_add.aemeasurable hint_s'.aestronglyMeasurable]
    calc
      (1 / 54 : ℝ) * (M : ℝ) ^ 9
        = ((1 / 27 : ℝ) * (M : ℝ) ^ 9) * (1 / 2 : ℝ) := by ring
      _ ≤ ((1 / 27 : ℝ) * (M : ℝ) ^ 9) * (dgffMeasure 3 3 N 1).real E :=
            mul_le_mul_of_nonneg_left hE_prob (by positivity)
      _ = ∫ _v in E, ((1 / 27 : ℝ) * (M : ℝ) ^ 9) ∂(dgffMeasure 3 3 N 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ v in E,
            (∫ y : EuclideanSpace ℝ (Fin 3),
              localTime 3 3 N y (v + linearDriftField 3 N a) ^ 2)
            ∂(dgffMeasure 3 3 N 1) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp)) hint_full.integrableOn
              hE_meas hE_lower
      _ ≤ ∫ v : FieldSpace 3 3 N,
            (∫ y : EuclideanSpace ℝ (Fin 3),
              localTime 3 3 N y (v + linearDriftField 3 N a) ^ 2)
            ∂(dgffMeasure 3 3 N 1) :=
            setIntegral_le_integral hint_full
              (Filter.Eventually.of_forall fun v ↦
                integral_nonneg fun _ ↦ sq_nonneg _)
  have hupper := hbound N hN1 ha_pos
  have ha_inv_sq : (a⁻¹) ^ 2 = 4 * (M : ℝ) ^ 2 := by
    dsimp [a]; rw [inv_inv]; ring
  have hmax_a : max ((a⁻¹) ^ 2) 1 = 4 * (M : ℝ) ^ 2 := by
    rw [ha_inv_sq]
    exact max_eq_left (by nlinarith)
  rw [hmax_a, hN_cast] at hupper
  have hrhs : C * 1 * (4 * (M : ℝ) ^ 2) * ((M : ℝ) ^ 2) ^ 3 = 4 * C * (M : ℝ) ^ 8 := by ring
  rw [hrhs] at hupper
  have hM8_pos : (0 : ℝ) < (M : ℝ) ^ 8 := by positivity
  have hstrict : 4 * C * (M : ℝ) ^ 8 < (1 / 54 : ℝ) * (M : ℝ) ^ 9 := by
    have : (1 / 54 : ℝ) * (M : ℝ) ^ 9 = ((1 / 54 : ℝ) * (M : ℝ)) * (M : ℝ) ^ 8 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right (by linarith) hM8_pos
  linarith

end Papers.arxiv_2112_13007
