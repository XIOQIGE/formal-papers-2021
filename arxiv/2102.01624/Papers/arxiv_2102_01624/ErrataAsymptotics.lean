module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.DeterministicEquivalent
public import Papers.arxiv_2102_01624.StatisticalAsymptotics
public import Papers.arxiv_2102_01624.TopologicalCSIT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Asymptotic and Topological Discrepancy Counterexamples (`arXiv:2102.01624v1`)

Genuine-carrier formal counterexamples documenting discrepancies 4–6 in `arXiv:2102.01624v1`
(`main.tex`, lines 404–599), formalized under standard Lean
axioms:

4. **Proposition 1 (`\label{eq:pjoint2}`) & `\eqref{eq:e1_deter}`**:
   `Papers.«arxiv-2102.01624».exists_counterexample_prop1_without_hconc` (failure of convergence
   both in probability and in expectation without dense-network link concentration) and
   `Papers.«arxiv-2102.01624».exists_counterexample_e1_deter_subscript` (strict discrepancy from
   the denominator subscript typo in `\eqref{eq:e1_deter}`).
5. **Section 4.3 (`\eqref{eq:gamma_jkworst}`, `\eqref{eq:r_lower}`, and proportional scaling)**:
   `Papers.«arxiv-2102.01624».exists_counterexample_d2d_pathloss_upper_bound`,
   `Papers.«arxiv-2102.01624».exists_counterexample_r_lower_missing_half`, and
   `Papers.«arxiv-2102.01624».exists_counterexample_proportional_scaling_bounded`.
6. **Eq. `\eqref{eq:P_2_topol}`**:
   `Papers.«arxiv-2102.01624».exists_counterexample_topoPhaseTwo_strict_lt` (strict gap between
   coherent `topoPhaseTwoCoherentProb` and non-coherent `topoPhaseTwoProb` on `toyTwoSectorsSet`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
  Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2102_01624

/-! ### 4. Proposition 1 and `\eqref{eq:e1_deter}` Discrepancies -/

section Erratum4

/-- Counterexample showing that Proposition 1 (`\label{eq:pjoint2}`) fails without a dense-network
link concentration condition: when relay `0` dominates all D2D links into `k ≥ 1`,
`detJointSuccessProb` converges to `1`, whereas `condJointSuccessProb` fails to converge in
probability to `detJointSuccessProb` and `statJointSuccessProb - detJointSuccessProb` fails to
converge to `0`. -/
theorem exists_counterexample_prop1_without_hconc :
    ∃ (M : ℕ) (Γ : Matrix.HermFrobenius (Fin M)) (K : ℕ → ℕ) (ξ₀ r : ℕ → ℝ)
      (γ θ : ∀ n, Fin (K n) → ℝ)
      (γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ)
      (ξ : ∀ n, Fin (K n) → ℝ),
      M = 2 ∧ IsTransmitCov Γ ∧ Tendsto K atTop atTop ∧
      (∀ n, 0 < ξ₀ n) ∧ (∀ n, 0 < r n) ∧
      (∀ n k, 0 < γ n k) ∧ (∀ n j k, 0 < γd2d n j k) ∧ (∀ n j, 0 < ξ n j) ∧
      (∀ n k, 0 < expectedRelayGain (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) k) ∧
      Tendsto (fun n ↦ detJointSuccessProb (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n))
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ (stdComplexGaussianMeasure (Fin (K n))).real
        {η | (1 / 2 : ℝ) ≤ |condJointSuccessProb (ξ₀ n) (γ n)
          (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) η -
          detJointSuccessProb (ξ₀ n) (γ n)
            (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n)|})
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ statJointSuccessProb (ξ₀ n) (γ n)
        (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n) -
        detJointSuccessProb (ξ₀ n) (γ n)
          (fun j ↦ quadForm Γ (ulaArrayVector M (θ n j))) (γd2d n) (ξ n) (r n))
        atTop (𝓝 0) := by
  let I₂ : Matrix.HermFrobenius (Fin 2) :=
    Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let Γ : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • I₂
  have hΓ_cov : IsTransmitCov Γ := by
    rw [isTransmitCov_iff]; refine ⟨?_, ?_⟩
    · change (((1 / 2 : ℝ) • I₂).toMatrix).PosSemidef
      rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
        Matrix.trace_one, Fintype.card_fin]
      norm_num
  have hq : quadForm Γ (ulaArrayVector 2 0) = 1 := by
    rw [quadForm_smul_left, quadForm_eq_re_dotProduct,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
    have hdot : (star (ulaArrayVector 2 0).ofLp ⬝ᵥ (ulaArrayVector 2 0).ofLp).re =
        ‖ulaArrayVector 2 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hdot, norm_sq_ulaArrayVector]; norm_num
  let K : ℕ → ℕ := fun n ↦ n + 2
  have hK : Tendsto K atTop atTop := Filter.tendsto_add_atTop_nat 2
  let γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ := fun n j k ↦
    if j.val = 0 ∧ k.val ≠ 0 then ((n : ℝ) + 2) ^ 2
    else if j.val ≠ 0 ∧ k.val ≠ 0 then 1 / ((n : ℝ) + 2) ^ 2
    else 1
  have hγd2d_pos (n : ℕ) (j k : Fin (K n)) : 0 < γd2d n j k := by
    dsimp [γd2d]; split_ifs <;> positivity
  let aGa (n : ℕ) : Fin (K n) → ℝ := fun _ ↦ quadForm Γ (ulaArrayVector 2 0)
  let p₀ : ℝ := Real.exp (-1)
  have hp₀_pos : 0 < p₀ := Real.exp_pos (-1)
  have hp₀_lt1 : p₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp1_eq : statPhaseOneProb 1 1 1 1 = p₀ := by rw [statPhaseOneProb_def]; norm_num [p₀]
  have haGa_eq (n : ℕ) (j : Fin (K n)) : aGa n j = 1 := hq
  have hD_pos (n : ℕ) (k : Fin (K n)) :
      0 < expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k := by
    rw [expectedRelayGain_def]
    have hne : (Finset.univ.erase k).Nonempty := by
      rw [Finset.erase_nonempty (Finset.mem_univ k), Finset.univ_nontrivial_iff]
      exact Fintype.one_lt_card_iff_nontrivial.mp (by dsimp [K]; simp)
    refine Finset.sum_pos (fun j _ ↦ ?_) hne
    rw [haGa_eq n j, hp1_eq]
    exact mul_pos (mul_pos hp₀_pos (hγd2d_pos n j k)) zero_lt_one
  have hD0 (n : ℕ) :
      expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 ⟨0, by dsimp [K]; omega⟩ =
        ((n : ℝ) + 1) * p₀ := by
    rw [expectedRelayGain_def]
    have hterm : ∀ j ∈ Finset.univ.erase (⟨0, by dsimp [K]; omega⟩ : Fin (K n)),
        statPhaseOneProb 1 1 (aGa n j) 1 * γd2d n j ⟨0, by dsimp [K]; omega⟩ * 1 = p₀ := by
      intro j _
      rw [haGa_eq n j, hp1_eq]; dsimp [γd2d]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    simp [K, nsmul_eq_mul]
  have hDk_ge (n : ℕ) (k : Fin (K n)) (hk : k.val ≠ 0) :
      p₀ * ((n : ℝ) + 2) ^ 2 ≤
        expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k := by
    rw [expectedRelayGain_def]
    let z₀ : Fin (K n) := ⟨0, by dsimp [K]; omega⟩
    have hz₀_mem : z₀ ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨fun heq ↦ hk (congrArg Fin.val heq).symm, Finset.mem_univ _⟩
    have hle := Finset.single_le_sum (f := fun j ↦
        statPhaseOneProb 1 1 (aGa n j) 1 * γd2d n j k * 1)
      (fun j _ ↦ by
        rw [haGa_eq n j, hp1_eq]
        exact mul_nonneg (mul_nonneg hp₀_pos.le (hγd2d_pos n j k).le) zero_le_one)
      hz₀_mem
    have hγz : γd2d n z₀ k = ((n : ℝ) + 2) ^ 2 := by
      dsimp [γd2d, z₀]; simp [hk]
    have hz_val : statPhaseOneProb 1 1 (aGa n z₀) 1 * γd2d n z₀ k * 1 =
        p₀ * ((n : ℝ) + 2) ^ 2 := by
      rw [haGa_eq n z₀, hp1_eq, hγz, mul_one]
    exact hz_val ▸ hle
  have hdet_tend :
      Tendsto (fun n ↦ detJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1)
        atTop (𝓝 1) := by
    let S (n : ℕ) : ℝ := ∑ k : Fin (K n), ((2 : ℝ) ^ (1 : ℝ) - 1) *
      (1 - statPhaseOneProb 1 1 (aGa n k) 1) /
      expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k
    have hdet_eq (n : ℕ) :
        detJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 = Real.exp (-S n) := by
      rw [detJointSuccessProb_eq_exp_sum 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1)
        zero_lt_one (hD_pos n)]
    have hS_nn (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun k _ ↦ by
      rw [haGa_eq n k, hp1_eq]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp₀_lt1.le)) (hD_pos n k).le
    have hS_le (n : ℕ) : S n ≤ (1 - p₀) / (((n : ℝ) + 1) * p₀) +
        (1 - p₀) / (((n : ℝ) + 2) * p₀) := by
      let z₀ : Fin (K n) := ⟨0, by dsimp [K]; omega⟩
      dsimp only [S]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
      have ht0 : ((2 : ℝ) ^ (1 : ℝ) - 1) * (1 - statPhaseOneProb 1 1 (aGa n z₀) 1) /
          expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 z₀ =
          (1 - p₀) / (((n : ℝ) + 1) * p₀) := by
        rw [haGa_eq n z₀, hp1_eq, hD0 n]; ring
      have hrest : (∑ k ∈ Finset.univ.erase z₀, ((2 : ℝ) ^ (1 : ℝ) - 1) *
          (1 - statPhaseOneProb 1 1 (aGa n k) 1) /
          expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k) ≤
          (1 - p₀) / (((n : ℝ) + 2) * p₀) := by
        have hterm (k : Fin (K n)) (hk : k ∈ Finset.univ.erase z₀) :
            ((2 : ℝ) ^ (1 : ℝ) - 1) * (1 - statPhaseOneProb 1 1 (aGa n k) 1) /
              expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k ≤
              (1 - p₀) / (p₀ * ((n : ℝ) + 2) ^ 2) := by
          have hk0 : k.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
          rw [haGa_eq n k, hp1_eq]
          calc ((2 : ℝ) ^ (1 : ℝ) - 1) * (1 - p₀) /
                expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k
              = (1 - p₀) /
                  expectedRelayGain 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 k := by ring
            _ ≤ (1 - p₀) / (p₀ * ((n : ℝ) + 2) ^ 2) :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr hp₀_lt1.le) (by positivity)
                  (hDk_ge n k hk0)
        calc _ ≤ ∑ _k ∈ Finset.univ.erase z₀, (1 - p₀) / (p₀ * ((n : ℝ) + 2) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = ((n : ℝ) + 1) * ((1 - p₀) / (p₀ * ((n : ℝ) + 2) ^ 2)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              simp [K, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 2) * ((1 - p₀) / (p₀ * ((n : ℝ) + 2) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (1 - p₀) / (((n : ℝ) + 2) * p₀) := by
              have hnp2 : (n : ℝ) + 2 ≠ 0 := by positivity
              field_simp [hnp2, hp₀_pos.ne']
      linarith
    have ht1 : Tendsto (fun n : ℕ ↦ (1 - p₀) / (((n : ℝ) + 1) * p₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const
          hp₀_pos)
    have ht2 : Tendsto (fun n : ℕ ↦ (1 - p₀) / (((n : ℝ) + 2) * p₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).atTop_mul_const
          hp₀_pos)
    have hS_tend : Tendsto S atTop (𝓝 0) := by
      have hsum := ht1.add ht2; rw [add_zero] at hsum
      exact squeeze_zero hS_nn hS_le hsum
    have hS_neg : Tendsto (fun n ↦ -S n) atTop (𝓝 0) := by simpa using hS_tend.neg
    simp_rw [hdet_eq]
    have hexp := (Real.continuous_exp.tendsto 0).comp hS_neg
    rw [Real.exp_zero] at hexp
    exact hexp
  have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4lt : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h4lt
  let E (n : ℕ) : Set (Fin (K n) → ℂ) :=
    {η | (⟨0, by dsimp [K]; omega⟩ : Fin (K n)) ∉ statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η ∧
         (⟨1, by dsimp [K]; omega⟩ : Fin (K n)) ∉ statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η}
  have hE_meas (n : ℕ) : MeasurableSet (E n) := by
    have hm (k : Fin (K n)) : MeasurableSet
        {η : Fin (K n) → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * 1 * ‖η k‖ ^ 2 * aGa n k)} := by
      refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
    have hEq : E n =
        {η : Fin (K n) → ℂ | (1 : ℝ) ≤ Real.logb 2
          (1 + 1 * 1 * ‖η ⟨0, by dsimp [K]; omega⟩‖ ^ 2 * aGa n ⟨0, by dsimp [K]; omega⟩)}ᶜ ∩
        {η : Fin (K n) → ℂ | (1 : ℝ) ≤ Real.logb 2
          (1 + 1 * 1 * ‖η ⟨1, by dsimp [K]; omega⟩‖ ^ 2 * aGa n ⟨1, by dsimp [K]; omega⟩)}ᶜ := by
      ext η; simp [E, mem_statRelaySet_iff]
    rw [hEq]; exact (hm _).compl.inter (hm _).compl
  have hE_prob (n : ℕ) : (stdComplexGaussianMeasure (Fin (K n))).real (E n) = (1 - p₀) ^ 2 := by
    let z₀ : Fin (K n) := ⟨0, by dsimp [K]; omega⟩
    let z₁ : Fin (K n) := ⟨1, by dsimp [K]; omega⟩
    have hz01 : z₀ ≠ z₁ := fun h01 ↦ by simpa [z₀, z₁] using congrArg Fin.val h01
    let S : Finset (Fin (K n)) := {z₀, z₁}
    let T : Fin (K n) → Set ℝ := fun _ ↦ {0}
    have hpre : E n = ⋂ k ∈ S, (fun η ↦ statZ1 1 (fun _ ↦ 1) (aGa n) 1 η k) ⁻¹' T k := by
      ext η
      simp only [E, S, T, Finset.mem_insert, Finset.mem_singleton, mem_iInter, mem_preimage,
        mem_singleton_iff, mem_statRelaySet_iff, statZ1_def, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1⟩ k (rfl | rfl)
        · exact ite_eq_right h0
        · exact ite_eq_right h1
      · intro hall
        refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · have h0 := hall z₀ (Or.inl rfl)
          rw [ite_eq_left hle] at h0; norm_num at h0
        · have h1 := hall z₁ (Or.inr rfl)
          rw [ite_eq_left hle] at h1; norm_num at h1
    have hmeas : ∀ k ∈ S, MeasurableSet (T k) := fun _ _ ↦ measurableSet_singleton 0
    have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.1
      (iIndepFun_statZ1 1 (fun _ ↦ 1) (aGa n) 1)) S hmeas
    have hk_prob (k : Fin (K n)) :
        (stdComplexGaussianMeasure (Fin (K n)))
          ((fun η ↦ statZ1 1 (fun _ ↦ 1) (aGa n) 1 η k) ⁻¹' T k) =
          ENNReal.ofReal (1 - p₀) := by
      have hcomp : (fun η ↦ statZ1 1 (fun _ ↦ 1) (aGa n) 1 η k) ⁻¹' T k =
          {η : Fin (K n) → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * 1 * ‖η k‖ ^ 2 * 1)}ᶜ := by
        ext η; simp [T, statZ1_def, haGa_eq n k]
      have hS_meas : MeasurableSet
          {η : Fin (K n) → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * 1 * ‖η k‖ ^ 2 * 1)} := by
        refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
      have hreal : (stdComplexGaussianMeasure (Fin (K n))).real
          ((fun η ↦ statZ1 1 (fun _ ↦ 1) (aGa n) 1 η k) ⁻¹' T k) = 1 - p₀ := by
        rw [hcomp, measureReal_compl hS_meas,
          show (stdComplexGaussianMeasure (Fin (K n))).real univ = 1 by simp [measureReal_def],
          prob_phaseOne_ge_eq_statPhaseOneProb k (zero_le_one : (0 : ℝ) ≤ 1)
            (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1) 1, hp1_eq]
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [measureReal_def, hpre, hind]
    have hS_prod : ∏ k ∈ S, (stdComplexGaussianMeasure (Fin (K n)))
        ((fun η ↦ statZ1 1 (fun _ ↦ 1) (aGa n) 1 η k) ⁻¹' T k) =
        ENNReal.ofReal ((1 - p₀) ^ 2) := by
      rw [show S = insert z₀ {z₁} from rfl, Finset.prod_insert (Finset.notMem_singleton.mpr hz01),
        Finset.prod_singleton, hk_prob z₀, hk_prob z₁,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hp₀_lt1.le), sq]
    rw [hS_prod, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hcond_E_le (n : ℕ) (η : Fin (K n) → ℂ) (hη : η ∈ E n) :
      condJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 η ≤ 1 / 4 := by
    rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    dsimp only; split_ifs with hbad
    · norm_num
    · push Not at hbad
      let z₁ : Fin (K n) := ⟨1, by dsimp [K]; omega⟩
      have hz₁_not : z₁ ∉ statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η := hη.2
      have hD1_pos : 0 < ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁,
          γd2d n j z₁ * 1 := hbad z₁ hz₁_not
      have hD1_le : ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁,
          γd2d n j z₁ * 1 ≤ 1 / ((n : ℝ) + 2) := by
        have hterm (j : Fin (K n))
            (hj : j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁) :
            γd2d n j z₁ * 1 = 1 / ((n : ℝ) + 2) ^ 2 := by
          have hj0 : j.val ≠ 0 := by
            intro h0
            have hj_eq : j = (⟨0, by dsimp [K]; omega⟩ : Fin (K n)) := Fin.ext h0
            exact hη.1 (hj_eq ▸ Finset.mem_of_mem_erase hj)
          have hz1_ne : z₁.val ≠ 0 := by simp [z₁]
          dsimp [γd2d]; rw [ite_eq_right (fun h ↦ hj0 h.1), ite_eq_left ⟨hj0, hz1_ne⟩, mul_one]
        have hcard : ((statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁).card ≤ n + 2 :=
          (Finset.card_le_univ _).trans_eq (by simp [K])
        have hcardR : (((statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁).card : ℝ) ≤
            (n : ℝ) + 2 := by
          exact_mod_cast hcard
        have hnp2 : (n : ℝ) + 2 ≠ 0 := by positivity
        calc ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁, γd2d n j z₁ * 1
            = ∑ _j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁,
                1 / ((n : ℝ) + 2) ^ 2 := Finset.sum_congr rfl hterm
          _ = (((statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁).card : ℝ) *
                (1 / ((n : ℝ) + 2) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hcardR (by positivity)
          _ = 1 / ((n : ℝ) + 2) := by field_simp [hnp2]
      have hterm1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (1 : ℝ) - 1) /
          ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁, γd2d n j z₁ * 1 := by
        rw [show (2 : ℝ) ^ (1 : ℝ) - 1 = 1 by norm_num]
        calc (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
          _ = 1 / (1 / ((n : ℝ) + 2)) := by rw [one_div_one_div]
          _ ≤ 1 / ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase z₁, γd2d n j z₁ * 1 :=
              div_le_div_of_nonneg_left zero_le_one hD1_pos hD1_le
      have hsum_ge : 2 ≤ ∑ k ∈ Finset.univ \ statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η,
          ((2 : ℝ) ^ (1 : ℝ) - 1) /
            ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase k, γd2d n j k * 1 := by
        refine hterm1.trans (Finset.single_le_sum (f := fun k ↦ ((2 : ℝ) ^ (1 : ℝ) - 1) /
            ∑ j ∈ (statRelaySet 1 (fun _ ↦ 1) (aGa n) 1 η).erase k, γd2d n j k * 1)
          (fun k _ ↦ div_nonneg (by norm_num)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγd2d_pos n j k).le zero_le_one))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z₁, hz₁_not⟩))
      exact (Real.exp_le_exp.mpr (neg_le_neg hsum_ge)).trans hexp_neg2.le
  have hnot_inProb :
      ¬ Tendsto (fun n ↦ (stdComplexGaussianMeasure (Fin (K n))).real
        {η | (1 / 2 : ℝ) ≤ |condJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 η -
          detJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1|})
        atTop (𝓝 0) := by
    intro hT
    have hc_pos : 0 < (1 - p₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp₀_lt1)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hdet_tend (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hT (Iio_mem_nhds hc_pos))
    let N := max N₁ N₂
    have hsub : E N ⊆ {η | (1 / 2 : ℝ) ≤ |condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N)
        (fun _ ↦ 1) 1 η -
        detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1|} := by
      intro η hη
      have h1 := hcond_E_le N η hη
      have h2 : (3 / 4 : ℝ) <
          detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 :=
        hN₁ N (le_max_left _ _)
      rw [mem_ofPred_eq]
      calc (1 / 2 : ℝ) ≤ detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 -
            condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 η := by linarith
        _ ≤ |condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 η -
              detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1| :=
            by rw [abs_sub_comm]; exact le_abs_self _
    have hle := measureReal_mono (μ := stdComplexGaussianMeasure (Fin (K N))) hsub
    rw [hE_prob N] at hle
    have hlt := hN₂ N (le_max_right _ _)
    rw [mem_Iio] at hlt
    linarith
  have hnot_mean :
      ¬ Tendsto (fun n ↦ statJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1 -
        detJointSuccessProb 1 (fun _ ↦ 1) (aGa n) (γd2d n) (fun _ ↦ 1) 1)
        atTop (𝓝 0) := by
    intro hT
    let c : ℝ := (3 / 4 : ℝ) * (1 - p₀) ^ 2
    have hc_pos : 0 < c := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hp₀_lt1))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hdet_tend (Ioi_mem_nhds (by linarith : 1 - c / 2 < 1)))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (hT (Ioi_mem_nhds (by linarith : -c / 2 < 0)))
    let N := max N₁ N₂
    have hstat_le : statJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 ≤ 1 - c := by
      rw [statJointSuccessProb_eq_integral_condJointSuccessProb zero_le_one (fun _ ↦ zero_le_one)
        (fun j ↦ (haGa_eq N j ▸ zero_le_one)) (fun j k ↦ (hγd2d_pos N j k).le)
        (fun _ ↦ zero_le_one) 1]
      let μ := stdComplexGaussianMeasure (Fin (K N))
      let f_up : (Fin (K N) → ℂ) → ℝ := fun η ↦ 1 - (3 / 4 : ℝ) * (E N).indicator 1 η
      have hcond_int : Integrable (condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N)
          (fun _ ↦ 1) 1) μ :=
        (integrable_const (1 : ℝ)).mono'
          ((measurable_condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N)
            (fun _ ↦ 1) 1).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun η ↦ by
            have h := condJointSuccessProb_mem_Icc (ξ₀ := 1) (γ := fun _ ↦ 1) (aGa := aGa N)
              (fun j k ↦ (hγd2d_pos N j k).le) (fun _ ↦ zero_le_one) 1 η
            rw [Real.norm_of_nonneg h.1]; exact h.2)
      have hf_int : Integrable f_up μ :=
        (integrable_const (1 : ℝ)).sub
          (((integrable_const (1 : ℝ)).indicator (hE_meas N)).const_mul _)
      have hle_pt : ∀ η, condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 η ≤
          f_up η := fun η ↦ by
        dsimp [f_up]; by_cases hη : η ∈ E N
        · rw [Set.indicator_of_mem hη]; simp only [Pi.one_apply, mul_one]
          linarith [hcond_E_le N η hη]
        · rw [Set.indicator_of_notMem hη, mul_zero, sub_zero]
          exact (condJointSuccessProb_mem_Icc (ξ₀ := 1) (γ := fun _ ↦ 1) (aGa := aGa N)
            (fun j k ↦ (hγd2d_pos N j k).le) (fun _ ↦ zero_le_one) 1 η).2
      calc ∫ η, condJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 η ∂μ
          ≤ ∫ η, f_up η ∂μ := integral_mono hcond_int hf_int hle_pt
        _ = 1 - (3 / 4 : ℝ) * μ.real (E N) := by
            dsimp only [f_up]
            have hg : Integrable (fun η ↦ (3 / 4 : ℝ) * (E N).indicator 1 η) μ :=
              ((integrable_const (1 : ℝ)).indicator (hE_meas N)).const_mul _
            rw [integral_sub (f := fun _ ↦ (1 : ℝ))
                (g := fun η ↦ (3 / 4 : ℝ) * (E N).indicator 1 η) (integrable_const 1) hg,
              integral_const, integral_const_mul, integral_indicator_one (hE_meas N)]
            simp [μ, measureReal_def]
        _ = 1 - c := by rw [hE_prob N]
    have hgt1 : 1 - c / 2 < detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 :=
      hN₁ N (le_max_left _ _)
    have hgt2 : -c / 2 <
        statJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 -
          detJointSuccessProb 1 (fun _ ↦ 1) (aGa N) (γd2d N) (fun _ ↦ 1) 1 :=
      hN₂ N (le_max_right _ _)
    linarith
  refine ⟨2, Γ, K, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0, γd2d, fun _ _ ↦ 1,
    rfl, hΓ_cov, hK, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hγd2d_pos,
    fun _ _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro n k; simpa [aGa] using hD_pos n k
  · simpa [aGa] using hdet_tend
  · simpa [aGa] using hnot_inProb
  · simpa [aGa] using hnot_mean

/-- Verbatim unedited LHS of `\eqref{eq:e1_deter}`, where the denominator sum
`j ∈ Finset.univ.erase k` erroneously carries index `k` (`γ k * aGa k`) in place of `j`. -/
noncomputable def uneditedD2DSmamOutageLHS {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (x : ℝ) : ℝ :=
  x * ∑ k : Fin K, (1 - Real.exp (-x / (ξ₀ * γ k * aGa k))) /
    ∑ j ∈ Finset.univ.erase k, Real.exp (-x / (ξ₀ * γ k * aGa k)) * γd2d j k * ξ j

/-- Counterexample showing that `\eqref{eq:e1_deter}` strictly differs from
`d2dSmamOutageLHS` for non-uniform direct channel gains `γ`, causing a feasible `(ε, r)` satisfying
`detJointSuccessProb ... = 1 - ε` to violate the unedited `\eqref{eq:e1_deter}` inequality. -/
theorem exists_counterexample_e1_deter_subscript :
    ∃ (K M : ℕ) (ξ₀ ε r : ℝ) (γ aGa : Fin K → ℝ) (γd2d : Fin K → Fin K → ℝ)
      (ξ : Fin K → ℝ) (_u : Fin M ↪ Fin K),
      1 < K ∧ 0 < M ∧ 0 < ξ₀ ∧ 0 < ε ∧ ε < 1 ∧ 0 < r ∧
      (∀ k, 0 < γ k) ∧ (∀ k, 0 < aGa k) ∧ (∀ j k, 0 < γd2d j k) ∧ (∀ j, 0 < ξ j) ∧
      let x := (2 : ℝ) ^ r - 1
      d2dSmamOutageLHS ξ₀ γ aGa γd2d ξ x <
        uneditedD2DSmamOutageLHS ξ₀ γ aGa γd2d ξ x ∧
      detJointSuccessProb ξ₀ γ aGa γd2d ξ r = 1 - ε ∧
      ¬ (uneditedD2DSmamOutageLHS ξ₀ γ aGa γd2d ξ x ≤ Real.log (1 / (1 - ε))) := by
  let γ : Fin 2 → ℝ := ![1, 2]
  let aGa : Fin 2 → ℝ := fun _ ↦ 1
  let γd2d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let ξ : Fin 2 → ℝ := fun _ ↦ 1
  let u : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide : 1 ≤ 2)
  let a : ℝ := Real.exp (-1 / 2)
  have ha_pos : 0 < a := Real.exp_pos (-1 / 2)
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ha_sq : a ^ 2 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp1 : Real.exp (-1 : ℝ) = a ^ 2 := ha_sq.symm
  have hexp2 : Real.exp (-1 / 2 : ℝ) = a := rfl
  have htrue : d2dSmamOutageLHS 1 γ aGa γd2d ξ 1 = a⁻¹ ^ 2 - a := by
    rw [d2dSmamOutageLHS_def, one_mul, Fin.sum_univ_two]
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [he0, he1, Finset.sum_singleton, γ, aGa, γd2d, ξ, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    rw [show (-(1 : ℝ) / 1) = -1 by norm_num, show (-(1 : ℝ) / (1 * 2)) = -1 / 2 by norm_num,
      hexp1, hexp2]
    field_simp [ha_pos.ne']
    ring
  have huned : uneditedD2DSmamOutageLHS 1 γ aGa γd2d ξ 1 = a⁻¹ ^ 2 + a⁻¹ - 2 := by
    rw [uneditedD2DSmamOutageLHS, one_mul, Fin.sum_univ_two]
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [he0, he1, Finset.sum_singleton, γ, aGa, γd2d, ξ, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    rw [show (-(1 : ℝ) / 1) = -1 by norm_num, show (-(1 : ℝ) / (1 * 2)) = -1 / 2 by norm_num,
      hexp1, hexp2]
    field_simp [ha_pos.ne']
    ring
  have hgap : d2dSmamOutageLHS 1 γ aGa γd2d ξ 1 < uneditedD2DSmamOutageLHS 1 γ aGa γd2d ξ 1 := by
    rw [htrue, huned]
    have hdiff : (a⁻¹ ^ 2 + a⁻¹ - 2) - (a⁻¹ ^ 2 - a) = (a - 1) ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    have hpos : 0 < (a - 1) ^ 2 / a :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha_lt1.ne)) ha_pos
    linarith
  have htrue_pos : 0 < d2dSmamOutageLHS 1 γ aGa γd2d ξ 1 := by
    rw [htrue]
    have h1 : 1 < a⁻¹ ^ 2 := by
      have : 1 < a⁻¹ := one_lt_inv₀ ha_pos |>.mpr ha_lt1
      nlinarith
    linarith
  let ε : ℝ := 1 - Real.exp (-d2dSmamOutageLHS 1 γ aGa γd2d ξ 1)
  have hε0 : 0 < ε := by
    have : Real.exp (-d2dSmamOutageLHS 1 γ aGa γd2d ξ 1) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htrue_pos)
    dsimp [ε]; linarith
  have hε1 : ε < 1 := by
    have := Real.exp_pos (-d2dSmamOutageLHS 1 γ aGa γd2d ξ 1)
    dsimp [ε]; linarith
  have hlog_eq : Real.log (1 / (1 - ε)) = d2dSmamOutageLHS 1 γ aGa γd2d ξ 1 := by
    have h1m : 1 - ε = Real.exp (-d2dSmamOutageLHS 1 γ aGa γd2d ξ 1) := by dsimp [ε]; ring
    rw [h1m, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hdet_eq : detJointSuccessProb 1 γ aGa γd2d ξ 1 = 1 - ε := by
    have hpos_k : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
    have hp1_pos (k : Fin 2) : 0 < statPhaseOneProb 1 (γ k) (aGa k) 1 := by
      rw [statPhaseOneProb_def, ite_eq_right (by norm_num),
        ite_eq_right (not_le.mpr (mul_pos (mul_pos zero_lt_one (hpos_k k)) zero_lt_one))]
      exact Real.exp_pos _
    have hD_pos (k : Fin 2) : 0 < expectedRelayGain 1 γ aGa γd2d ξ 1 k := by
      rw [expectedRelayGain_def]
      fin_cases k
      · have he0 : (Finset.univ.erase (⟨0, by decide⟩ : Fin 2)) = {1} := by decide
        rw [he0, Finset.sum_singleton]
        exact mul_pos (mul_pos (hp1_pos 1) zero_lt_one) zero_lt_one
      · have he1 : (Finset.univ.erase (⟨1, by decide⟩ : Fin 2)) = {0} := by decide
        rw [he1, Finset.sum_singleton]
        exact mul_pos (mul_pos (hp1_pos 0) zero_lt_one) zero_lt_one
    rw [detJointSuccessProb_eq_exp_sum 1 γ aGa γd2d ξ zero_lt_one hD_pos]
    have hexp_sum :
        (∑ k : Fin 2, ((2 : ℝ) ^ (1 : ℝ) - 1) * (1 - statPhaseOneProb 1 (γ k) (aGa k) 1) /
          expectedRelayGain 1 γ aGa γd2d ξ 1 k) =
        d2dSmamOutageLHS 1 γ aGa γd2d ξ ((2 : ℝ) ^ (1 : ℝ) - 1) := by
      rw [d2dSmamOutageLHS_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [expectedRelayGain_def, mul_div_assoc]
      congr 2
      · rw [statPhaseOneProb_def, ite_eq_right (by norm_num),
          ite_eq_right (not_le.mpr (mul_pos (mul_pos zero_lt_one (hpos_k k)) zero_lt_one))]
        ring_nf
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [statPhaseOneProb_def, ite_eq_right (by norm_num),
          ite_eq_right (not_le.mpr (mul_pos (mul_pos zero_lt_one (hpos_k j)) zero_lt_one))]
        ring_nf
    rw [hexp_sum, show (2 : ℝ) ^ (1 : ℝ) - 1 = 1 by norm_num]
    dsimp [ε]; ring
  refine ⟨2, 1, 1, ε, 1, γ, aGa, γd2d, ξ, u, by decide, by decide, zero_lt_one, hε0, hε1,
    zero_lt_one, fun k ↦ by fin_cases k <;> norm_num [γ], fun _ ↦ zero_lt_one,
    fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, hdet_eq, ?_⟩
  · rw [show (2 : ℝ) ^ (1 : ℝ) - 1 = 1 by norm_num]; exact hgap
  · rw [hlog_eq, show (2 : ℝ) ^ (1 : ℝ) - 1 = 1 by norm_num]; exact not_le.mpr hgap

end Erratum4

/-! ### 5. Section 4.3 Asymptotic Discrepancies -/

section Erratum5

/-- Unedited lower bound expression from `\eqref{eq:r_lower}`, omitting the half-duplex `1 / 2`
factor. -/
noncomputable def uneditedD2DSmamLowerBound (ξ₀ ξ_ue : ℝ) (K M : ℕ)
    (ε Rmin Rmax α β γ_U : ℝ) : ℝ :=
  Real.logb 2 (1 + Real.sqrt
    ((ξ₀ * ξ_ue * ((K : ℝ) - 1) * (M : ℝ) * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
      (γ_U ^ 2 * (2 * Rmax) ^ β * Rmin ^ (α / 2) +
        2 ^ β * γ_U * Rmax ^ (2 * β) * ((K : ℝ) - (M : ℝ)))))

/-- Counterexample showing that two distinct UEs in the radial annulus `[Rmin, Rmax]` can lie at
mutual distance `Rmin < 2 * Rmin`, so `(2 * Rmin) ^ (-α)` does not bound `losPathloss α` from
above in `\eqref{eq:gamma_jkworst}`. -/
theorem exists_counterexample_d2d_pathloss_upper_bound :
    ∃ (Rmin Rmax α : ℝ) (p q : ℝ × ℝ),
      1 ≤ Rmin ∧ Rmin ≤ Rmax ∧ 0 < α ∧
      p.2 ∈ Icc Rmin Rmax ∧ q.2 ∈ Icc Rmin Rmax ∧ p ≠ q ∧
      (2 * Rmin) ^ (-α) < losPathloss α (planarDist p q) := by
  let p : ℝ × ℝ := (0, 1)
  let q : ℝ × ℝ := (Real.pi / 3, 1)
  have hdist : planarDist p q = 1 := by
    rw [planarDist_def, dist_eq_norm, ← Real.sqrt_one,
      ← Real.sqrt_sq (norm_nonneg (polarPoint p.1 p.2 - polarPoint q.1 q.2))]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, polarPoint_apply, p, q, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_three, Real.sin_pi_div_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq3]; norm_num
  have hlos : losPathloss 2 (planarDist p q) = 1 := by
    rw [hdist, losPathloss_def, ite_eq_right (by norm_num)]; norm_num
  refine ⟨1, 2, 2, p, q, le_rfl, by norm_num, by norm_num, ⟨le_rfl, by norm_num⟩,
    ⟨le_rfl, by norm_num⟩, fun h ↦ by
      have h1 := congrArg Prod.fst h; dsimp [p, q] at h1; linarith [Real.pi_pos], ?_⟩
  rw [hlos]
  norm_num [Real.rpow_neg]

/-- Counterexample showing that omitting the half-duplex `1 / 2` factor in `\eqref{eq:r_lower}`
causes `uneditedD2DSmamLowerBound` to strictly exceed the actual small-outage asymptotic rate
`d2dSmamApproxOutageRate` on a valid orthogonal-array distance-bounded network. -/
theorem exists_counterexample_r_lower_missing_half :
    ∃ (K M : ℕ) (_hK : 1 < K) (_hM : 0 < M) (a : Fin K → EuclideanSpace ℂ (Fin M))
      (u : Fin M ↪ Fin K) (ξ₀ ξ_ue ε Rmin Rmax α β : ℝ)
      (γ : Fin K → ℝ) (γd2d : Fin K → Fin K → ℝ),
      IsOrthArrayFamily (fun m ↦ a (u m)) ∧ (∀ k, ‖a k‖ ^ 2 = M) ∧
      0 < ξ₀ ∧ 0 < ξ_ue ∧ 0 < ε ∧ ε < 1 ∧ 1 ≤ Rmin ∧ Rmin ≤ Rmax ∧ 0 < α ∧ α ≤ β ∧
      (∀ k, γ k ∈ Icc (Rmax ^ (-β)) (Rmin ^ (-α))) ∧
      (∀ j k, j ≠ k → γd2d j k ∈ Icc ((2 * Rmax) ^ (-β)) ((2 * Rmin) ^ (-α))) ∧
      d2dSmamApproxOutageRate ξ₀ ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
        (fun _ ↦ ξ_ue) <
      uneditedD2DSmamLowerBound ξ₀ ξ_ue K M ε Rmin Rmax α β (d2dSmamNorm γ u) := by
  let θ : Fin 4 → ℝ := fun k ↦ Real.arccos (2 * ((k.val % 2 : ℕ) : ℝ) / 2 - 1)
  let a : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun k ↦ ulaArrayVector 2 (θ k)
  let u : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide : 2 ≤ 4)
  have ha_orth : IsOrthArrayFamily (fun m ↦ a (u m)) := by
    refine isOrthArrayFamily_dft fun m ↦ ?_
    have hm : (u m).val % 2 = m.val := Nat.mod_eq_of_lt m.isLt
    simpa [θ, hm] using cos_arccos_shiftedDft m
  have ha_norm (k : Fin 4) : ‖a k‖ ^ 2 = 2 := norm_sq_ulaArrayVector 2 (θ k)
  let γ : Fin 4 → ℝ := fun _ ↦ 1
  let γd2d : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1 / 16
  let ε : ℝ := 1 - Real.exp (-1)
  have hε0 : 0 < ε := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [ε]; linarith
  have hε1 : ε < 1 := by
    have := Real.exp_pos (-1)
    dsimp [ε]; linarith
  have hlog : Real.log (1 / (1 - ε)) = 1 := by
    have : 1 - ε = Real.exp (-1) := by dsimp [ε]; ring
    rw [this, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hν : d2dSmamNorm γ u = 2 := by
    rw [d2dSmamNorm_eq_sum]; simp [γ]
  have hq (k : Fin 4) : quadForm (d2dSmamCov a γ u) (a k) = 1 := by
    let I₂ : Matrix.HermFrobenius (Fin 2) :=
      Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    have hcov_eq : d2dSmamCov a γ u = (1 / 2 : ℝ) • I₂ := by
      rw [d2dSmamCov_eq_sum_weight]
      have hw (m : Fin 2) : d2dSmamWeight γ u m = 1 / 4 := by
        rw [d2dSmamWeight_apply, hν]; norm_num [γ]
      simp_rw [hw, ← Finset.smul_sum, (isOrthArrayFamily_iff _).mp ha_orth, smul_smul]
      congr 1; norm_num
    rw [hcov_eq, quadForm_smul_left, quadForm_eq_re_dotProduct,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
    have hs : (star (a k).ofLp ⬝ᵥ (a k).ofLp).re = ‖a k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hs, ha_norm k]; norm_num
  have hS : d2dSmamAsymptScale γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
      (fun _ ↦ 1) = 64 / 3 := by
    rw [d2dSmamAsymptScale_def]
    have hterm (k : Fin 4) :
        1 / (γ k * quadForm (d2dSmamCov a γ u) (a k) *
          ∑ j ∈ Finset.univ.erase k, γd2d j k * 1) = 16 / 3 := by
      have hc : (Finset.univ.erase k).card = 3 := by simp [Finset.card_erase_of_mem]
      rw [hq k]; simp [γ, γd2d, Finset.sum_const, hc]; norm_num
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; norm_num
  have happrox :
      d2dSmamApproxOutageRate 1 ε γ (fun k ↦ quadForm (d2dSmamCov a γ u) (a k)) γd2d
        (fun _ ↦ 1) =
        halfDuplexRate (Real.logb 2 (1 + Real.sqrt (3 / 64))) := by
    rw [d2dSmamApproxOutageRate_def, hS, hlog]; norm_num
  have huned :
      uneditedD2DSmamLowerBound 1 1 4 2 ε 1 1 2 4 (d2dSmamNorm γ u) =
        Real.logb 2 (1 + Real.sqrt (3 / 64)) := by
    rw [uneditedD2DSmamLowerBound, hν, hlog]; norm_num
  have hlog_pos : 0 < Real.logb 2 (1 + Real.sqrt (3 / 64)) :=
    Real.logb_pos (by norm_num) (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 64)])
  refine ⟨4, 2, by decide, by decide, a, u, 1, 1, ε, 1, 1, 2, 4, γ, γd2d, ha_orth, ha_norm,
    zero_lt_one, zero_lt_one, hε0, hε1, le_rfl, le_rfl, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num [γ], by norm_num [γ]⟩,
    fun _ _ _ ↦ ⟨by norm_num [γd2d, Real.rpow_neg], by norm_num [γd2d, Real.rpow_neg]⟩, ?_⟩
  rw [happrox, huned, halfDuplexRate_def]; linarith

/-- Counterexample showing that in the proportional-$M$ regime (`K n = c * M n`, `c = 2`), the
paper's claimed `\log_2(1 + \sqrt{K})` growth formula (with fixed $\bar{\gamma}_{\mathcal{U}}$)
diverges to `\infty`, whereas the actual asymptotic rate `d2dSmamApproxOutageRate` along a genuine
orthogonal-array distance-bounded network family remains uniformly bounded above by the constant
`ub` from `d2dSmamApproxOutageRate_pos_lower_and_upper_proportional`. -/
theorem exists_counterexample_proportional_scaling_bounded :
    ∃ (K M : ℕ → ℕ) (a : ∀ n, Fin (K n) → EuclideanSpace ℂ (Fin (M n)))
      (u : ∀ n, Fin (M n) ↪ Fin (K n)) (ξ₀ ξ_ue ε Rmin Rmax α β c γ_U ub : ℝ)
      (γ : ∀ n, Fin (K n) → ℝ) (γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ),
      0 < ξ₀ ∧ 0 < ξ_ue ∧ 0 < ε ∧ ε < 1 ∧ 1 ≤ Rmin ∧ Rmin ≤ Rmax ∧ 0 < α ∧ α ≤ β ∧
      1 < c ∧ 0 < γ_U ∧ Tendsto K atTop atTop ∧
      (∀ n, 1 < K n ∧ 0 < M n ∧ (K n : ℝ) = c * M n) ∧
      (∀ n, IsOrthArrayFamily (fun m ↦ a n (u n m))) ∧
      (∀ n k, ‖a n k‖ ^ 2 = M n) ∧
      (∀ n k, γ n k ∈ Icc (Rmax ^ (-β)) (Rmin ^ (-α))) ∧
      (∀ n j k, j ≠ k → γd2d n j k ∈ Icc ((2 * Rmax) ^ (-β)) ((2 * Rmin) ^ (-α))) ∧
      (∀ n, d2dSmamApproxOutageRate ξ₀ ε (γ n)
          (fun k ↦ quadForm (d2dSmamCov (a n) (γ n) (u n)) (a n k)) (γd2d n) (fun _ ↦ ξ_ue) ≤
        ub) ∧
      Tendsto (fun n ↦ Real.logb 2 (1 + Real.sqrt
          ((ξ₀ * ξ_ue * Real.log (1 / (1 - ε)) * Rmin ^ (α / 2)) /
            (2 ^ β * γ_U * Rmax ^ (2 * β) * (c - 1)) * (K n : ℝ))))
        atTop atTop := by
  let M : ℕ → ℕ := fun n ↦ n + 1
  let K : ℕ → ℕ := fun n ↦ 2 * (n + 1)
  let θ : ∀ n, Fin (K n) → ℝ := fun n k ↦
    Real.arccos (2 * ((k.val % M n : ℕ) : ℝ) / (M n : ℝ) - 1)
  let a : ∀ n, Fin (K n) → EuclideanSpace ℂ (Fin (M n)) := fun n k ↦ ulaArrayVector (M n) (θ n k)
  let u : ∀ n, Fin (M n) ↪ Fin (K n) := fun n ↦ Fin.castLEEmb (by dsimp [M, K]; omega)
  have ha_orth (n : ℕ) : IsOrthArrayFamily (fun m ↦ a n (u n m)) := by
    let _ : NeZero (M n) := ⟨by dsimp [M]; omega⟩
    refine isOrthArrayFamily_dft fun m ↦ ?_
    have hm : (u n m).val % M n = m.val := Nat.mod_eq_of_lt m.isLt
    simpa [θ, hm] using cos_arccos_shiftedDft m
  have ha_norm (n : ℕ) (k : Fin (K n)) : ‖a n k‖ ^ 2 = M n := norm_sq_ulaArrayVector (M n) (θ n k)
  let γ : ∀ n, Fin (K n) → ℝ := fun _ _ ↦ 1
  let γd2d : ∀ n, Fin (K n) → Fin (K n) → ℝ := fun _ _ _ ↦ (2 * 2 : ℝ) ^ (-4 : ℝ)
  let ε : ℝ := 1 - Real.exp (-1)
  have hε0 : 0 < ε := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [ε]; linarith
  have hε1 : ε < 1 := by
    have := Real.exp_pos (-1)
    dsimp [ε]; linarith
  have hlog : Real.log (1 / (1 - ε)) = 1 := by
    have : 1 - ε = Real.exp (-1) := by dsimp [ε]; ring
    rw [this, one_div, Real.log_inv, Real.log_exp, neg_neg]
  let ub : ℝ := halfDuplexRate (Real.logb 2 (1 + Real.sqrt
    (2 * 1 * 1 * Real.log (1 / (1 - ε)) / ((2 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (2 * (2 : ℝ))))))
  have hγ_mem (n : ℕ) (k : Fin (K n)) : γ n k ∈ Icc ((2 : ℝ) ^ (-4 : ℝ)) ((1 : ℝ) ^ (-2 : ℝ)) := by
    norm_num [γ, Real.rpow_neg]
  have hγd2d_mem (n : ℕ) (j k : Fin (K n)) (_ : j ≠ k) :
      γd2d n j k ∈ Icc ((2 * (2 : ℝ)) ^ (-4 : ℝ)) ((2 * (1 : ℝ)) ^ (-2 : ℝ)) := by
    norm_num [γd2d, Real.rpow_neg]
  have hbound (n : ℕ) :
      d2dSmamApproxOutageRate 1 ε (γ n)
          (fun k ↦ quadForm (d2dSmamCov (a n) (γ n) (u n)) (a n k)) (γd2d n) (fun _ ↦ 1) ≤ ub := by
    let _ : NeZero (M n) := ⟨by dsimp [M]; omega⟩
    have hKM : (K n : ℝ) ≤ 2 * (M n : ℝ) := by dsimp [M, K]; push_cast; linarith
    exact (d2dSmamApproxOutageRate_pos_lower_and_upper_proportional
      (by dsimp [K]; omega : 1 < K n) (ha_orth n) (ha_norm n) zero_lt_one zero_lt_one hε0 hε1
      (Rmin := 1) (Rmax := 2) (α := 2) (β := 4) (c := 2) zero_lt_one (by norm_num) (by norm_num)
      hKM (fun k ↦ hγ_mem n k) (fun j k hjk ↦ (hγd2d_mem n j k hjk).1)
      (fun j k hjk ↦ (hγd2d_mem n j k hjk).2)).2.2
  have hK_tend : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun n hn ↦ ?_⟩; dsimp [K]; omega
  have hdiv_tend :
      Tendsto (fun n ↦ Real.logb 2 (1 + Real.sqrt
          ((1 * 1 * Real.log (1 / (1 - ε)) * (1 : ℝ) ^ ((2 : ℝ) / 2)) /
            ((2 : ℝ) ^ (4 : ℝ) * 1 * (2 : ℝ) ^ (2 * (4 : ℝ)) * (2 - 1)) * (K n : ℝ))))
        atTop atTop := by
    let κ : ℝ := (1 * 1 * Real.log (1 / (1 - ε)) * (1 : ℝ) ^ ((2 : ℝ) / 2)) /
      ((2 : ℝ) ^ (4 : ℝ) * 1 * (2 : ℝ) ^ (2 * (4 : ℝ)) * (2 - 1))
    have hκ_pos : 0 < κ := by
      dsimp [κ]; rw [hlog]; norm_num
    have hKR : Tendsto (fun n ↦ (K n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hK_tend
    have harg : Tendsto (fun n ↦ 1 + Real.sqrt (κ * (K n : ℝ))) atTop atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_sqrt_atTop.comp (hKR.const_mul_atTop hκ_pos))
    have hf : Tendsto (fun n ↦ Real.log (1 + Real.sqrt (κ * (K n : ℝ))) / Real.log 2)
        atTop atTop :=
      (Real.tendsto_log_atTop.comp harg).atTop_div_const (Real.log_pos (by norm_num))
    convert hf using 1; ext n; simp [Real.logb, κ]
  refine ⟨K, M, a, u, 1, 1, ε, 1, 2, 2, 4, 2, 1, ub, γ, γd2d,
    zero_lt_one, zero_lt_one, hε0, hε1, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, zero_lt_one, hK_tend, fun n ↦ ⟨by dsimp [K]; omega, by dsimp [M]; omega,
      by dsimp [M, K]; push_cast; ring⟩,
    ha_orth, ha_norm, hγ_mem, hγd2d_mem, hbound, hdiv_tend⟩

end Erratum5

/-! ### 6. Topological Phase-2 Equality Discrepancy (`\eqref{eq:P_2_topol}`) -/

section Erratum6

private lemma two_sectors_disjoint :
    Disjoint (Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8))
      (Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8)) := by
  rw [Set.disjoint_left]; rintro θ ⟨_, h1⟩ ⟨h2, _⟩; linarith [Real.pi_gt_three]

private lemma polarAreaMeasure_real_sector (c : ℝ) :
    polarAreaMeasure.real (Icc (c - 1 / 8) (c + 1 / 8) ×ˢ Ioc (0 : ℝ) 20) = 50 := by
  have htheta : volume (Icc (c - 1 / 8) (c + 1 / 8)) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hrad : (volume.withDensity fun r ↦ ENNReal.ofReal (max r 0)) (Ioc (0 : ℝ) 20) =
      ENNReal.ofReal 200 := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hcongr : ∫⁻ r in Ioc (0 : ℝ) 20, ENNReal.ofReal (max r 0) ∂volume =
        ∫⁻ r in Ioc (0 : ℝ) 20, ENNReal.ofReal r ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [max_eq_left hr.1.le]
    have hint_id : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 20) volume :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn_id : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 20)] fun r : ℝ ↦ r :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hr.1.le
    have hval : ∫ r in Ioc (0 : ℝ) 20, r ∂volume = 200 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 20), integral_id]; norm_num
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_id hnn_id, hval]
  rw [measureReal_def, polarAreaMeasure_def, Measure.prod_prod, htheta, hrad,
    ← ENNReal.ofReal_mul (by norm_num), show (1 / 4 : ℝ) * 200 = 50 by norm_num,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Counterexample showing that equality in `\eqref{eq:P_2_topol}` fails strictly in both the
constant-gain sub-domain regime (`∫_U f < 1`) and the full-domain non-constant spatial pathloss
regime (`∫_U f = 1`), leaving strict inequality `topoPhaseTwoCoherentProb < topoPhaseTwoProb`. -/
theorem exists_counterexample_topoPhaseTwo_strict_lt :
    let P : Measure Unit := Measure.dirac ()
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1 / 100
    let S₁ : Set (ℝ × ℝ) :=
      Icc (7 * Real.pi / 36 - 1 / 8) (7 * Real.pi / 36 + 1 / 8) ×ˢ Ioc (0 : ℝ) 20
    let γd2d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ q ↦ if q.1 < Real.pi / 2 then 1 else 4
    (∫ p' in toyTwoSectorsSet, f p' ∂polarAreaMeasure = 1) ∧
    (∀ p q, 0 < γd2d p q) ∧
    topoPhaseTwoCoherentProb P polarAreaMeasure f 1 γd2d (fun _ ↦ toyTwoSectorsSet) (0, 0) 1 <
      topoPhaseTwoProb P polarAreaMeasure f 1 γd2d (fun _ ↦ toyTwoSectorsSet) (0, 0) 1 ∧
    topoPhaseTwoCoherentProb P polarAreaMeasure f 1 (fun _ _ ↦ 1) (fun _ ↦ S₁) (0, 0) 1 <
      topoPhaseTwoProb P polarAreaMeasure f 1 (fun _ _ ↦ 1) (fun _ ↦ S₁) (0, 0) 1 := by
  intro P f S₁ γd2d
  let S₂ : Set (ℝ × ℝ) :=
    Icc (25 * Real.pi / 36 - 1 / 8) (25 * Real.pi / 36 + 1 / 8) ×ˢ Ioc (0 : ℝ) 20
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Icc.prod measurableSet_Ioc
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Icc.prod measurableSet_Ioc
  have hS₁_area : polarAreaMeasure.real S₁ = 50 := polarAreaMeasure_real_sector (7 * Real.pi / 36)
  have hS₂_area : polarAreaMeasure.real S₂ = 50 := polarAreaMeasure_real_sector (25 * Real.pi / 36)
  have hS₁_fin : polarAreaMeasure S₁ ≠ ⊤ := by
    intro htop
    have h0 : polarAreaMeasure.real S₁ = 0 := by rw [measureReal_def, htop, ENNReal.toReal_top]
    linarith
  have hS₂_fin : polarAreaMeasure S₂ ≠ ⊤ := by
    intro htop
    have h0 : polarAreaMeasure.real S₂ = 0 := by rw [measureReal_def, htop, ENNReal.toReal_top]
    linarith
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro x hx1 hx2
    exact two_sectors_disjoint.notMem_of_mem_left hx1.1 hx2.1
  have hunion : toyTwoSectorsSet = S₁ ∪ S₂ := by
    ext p; simp only [toyTwoSectorsSet_def, S₁, S₂, mem_ofPred_eq, mem_union, mem_prod, mem_Ioc]
    tauto
  have hlt1 (q : ℝ × ℝ) (hq : q ∈ S₁) : q.1 < Real.pi / 2 := by
    have hq1 : q.1 ≤ 7 * Real.pi / 36 + 1 / 8 := hq.1.2
    linarith [Real.pi_gt_three]
  have hgt2 (q : ℝ × ℝ) (hq : q ∈ S₂) : ¬ (q.1 < Real.pi / 2) := by
    have hq1 : 25 * Real.pi / 36 - 1 / 8 ≤ q.1 := hq.1.1
    linarith [Real.pi_gt_three]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_int :
      ∫ q in toyTwoSectorsSet, f q * Real.sqrt (γd2d (0, 0) q) ∂polarAreaMeasure = 3 / 2 := by
    have h1 : IntegrableOn (fun q ↦ f q * Real.sqrt (γd2d (0, 0) q)) S₁ polarAreaMeasure := by
      refine (integrableOn_const hS₁_fin : IntegrableOn (fun _ ↦ (1 / 100 : ℝ)) S₁
        polarAreaMeasure).congr_fun (fun q hq ↦ ?_) hS₁_meas
      dsimp only [f, γd2d]; rw [ite_eq_left (hlt1 q hq), Real.sqrt_one, mul_one]
    have h2 : IntegrableOn (fun q ↦ f q * Real.sqrt (γd2d (0, 0) q)) S₂ polarAreaMeasure := by
      refine (integrableOn_const hS₂_fin : IntegrableOn (fun _ ↦ (1 / 50 : ℝ)) S₂
        polarAreaMeasure).congr_fun (fun q hq ↦ ?_) hS₂_meas
      dsimp only [f, γd2d]; rw [ite_eq_right (hgt2 q hq), hsqrt4]; norm_num
    have hi1 : ∫ q in S₁, f q * Real.sqrt (γd2d (0, 0) q) ∂polarAreaMeasure = 1 / 2 := by
      have hcongr1 : Set.EqOn (fun q ↦ f q * Real.sqrt (γd2d (0, 0) q))
          (fun _ ↦ (1 / 100 : ℝ)) S₁ := fun q hq ↦ by
        dsimp only [f, γd2d]; rw [ite_eq_left (hlt1 q hq), Real.sqrt_one, mul_one]
      rw [setIntegral_congr_fun hS₁_meas hcongr1, MeasureTheory.setIntegral_const, smul_eq_mul,
        hS₁_area]
      norm_num
    have hi2 : ∫ q in S₂, f q * Real.sqrt (γd2d (0, 0) q) ∂polarAreaMeasure = 1 := by
      have hcongr2 : Set.EqOn (fun q ↦ f q * Real.sqrt (γd2d (0, 0) q))
          (fun _ ↦ (1 / 50 : ℝ)) S₂ := fun q hq ↦ by
        dsimp only [f, γd2d]; rw [ite_eq_right (hgt2 q hq), hsqrt4]; norm_num
      rw [setIntegral_congr_fun hS₂_meas hcongr2, MeasureTheory.setIntegral_const, smul_eq_mul,
        hS₂_area]
      norm_num
    rw [hunion, setIntegral_union hdisj hS₂_meas h1 h2, hi1, hi2]; norm_num
  have hsq_int :
      ∫ q in toyTwoSectorsSet, f q * γd2d (0, 0) q ∂polarAreaMeasure = 5 / 2 := by
    have h1 : IntegrableOn (fun q ↦ f q * γd2d (0, 0) q) S₁ polarAreaMeasure := by
      refine (integrableOn_const hS₁_fin : IntegrableOn (fun _ ↦ (1 / 100 : ℝ)) S₁
        polarAreaMeasure).congr_fun (fun q hq ↦ ?_) hS₁_meas
      dsimp only [f, γd2d]; rw [ite_eq_left (hlt1 q hq), mul_one]
    have h2 : IntegrableOn (fun q ↦ f q * γd2d (0, 0) q) S₂ polarAreaMeasure := by
      refine (integrableOn_const hS₂_fin : IntegrableOn (fun _ ↦ (1 / 25 : ℝ)) S₂
        polarAreaMeasure).congr_fun (fun q hq ↦ ?_) hS₂_meas
      dsimp only [f, γd2d]; rw [ite_eq_right (hgt2 q hq)]; norm_num
    have hi1 : ∫ q in S₁, f q * γd2d (0, 0) q ∂polarAreaMeasure = 1 / 2 := by
      have hcongr1 : Set.EqOn (fun q ↦ f q * γd2d (0, 0) q) (fun _ ↦ (1 / 100 : ℝ)) S₁ :=
        fun q hq ↦ by dsimp only [f, γd2d]; rw [ite_eq_left (hlt1 q hq), mul_one]
      rw [setIntegral_congr_fun hS₁_meas hcongr1, MeasureTheory.setIntegral_const, smul_eq_mul,
        hS₁_area]
      norm_num
    have hi2 : ∫ q in S₂, f q * γd2d (0, 0) q ∂polarAreaMeasure = 2 := by
      have hcongr2 : Set.EqOn (fun q ↦ f q * γd2d (0, 0) q) (fun _ ↦ (1 / 25 : ℝ)) S₂ :=
        fun q hq ↦ by dsimp only [f, γd2d]; rw [ite_eq_right (hgt2 q hq)]; norm_num
      rw [setIntegral_congr_fun hS₂_meas hcongr2, MeasureTheory.setIntegral_const, smul_eq_mul,
        hS₂_area]
      norm_num
    rw [hunion, setIntegral_union hdisj hS₂_meas h1 h2, hi1, hi2]; norm_num
  have hS₁_sqrt : ∫ q in S₁, f q * Real.sqrt 1 ∂polarAreaMeasure = 1 / 2 := by
    simp only [f, Real.sqrt_one, mul_one, MeasureTheory.setIntegral_const, smul_eq_mul, hS₁_area]
    norm_num
  have hS₁_one : ∫ q in S₁, f q * (1 : ℝ) ∂polarAreaMeasure = 1 / 2 := by
    simp only [f, mul_one, MeasureTheory.setIntegral_const, smul_eq_mul, hS₁_area]; norm_num
  refine ⟨setIntegral_toyTwoSectorsSet_density, fun p q ↦ by dsimp [γd2d]; split_ifs <;> norm_num,
    ?_, ?_⟩
  · rw [topoPhaseTwoCoherentProb_def, topoPhaseTwoProb_def, integral_dirac, integral_dirac,
      prob_topoPhaseTwo_fixedSet polarAreaMeasure f zero_le_one γd2d toyTwoSectorsSet (0, 0) 1,
      hsqrt_int, hsq_int, statPhaseOneProb_def]
    norm_num
  · rw [topoPhaseTwoCoherentProb_def, topoPhaseTwoProb_def, integral_dirac, integral_dirac,
      prob_topoPhaseTwo_fixedSet polarAreaMeasure f zero_le_one (fun _ _ ↦ 1) S₁ (0, 0) 1,
      hS₁_sqrt, hS₁_one, statPhaseOneProb_def]
    norm_num

end Erratum6

end Papers.arxiv_2102_01624
