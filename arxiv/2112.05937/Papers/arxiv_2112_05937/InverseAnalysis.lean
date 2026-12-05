module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Runhong He,
   Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei,
   Yongjian Gu, "Black-Box Quantum State Preparation with Inverse Coefficients",
   arXiv:2112.05937, https://arxiv.org/abs/2112.05937, DOI:
   https://doi.org/10.1088/1367-2630/ac93a8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2112_05937.InverseCircuit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section II (Measurement, Error & Complexity Analysis): Inverse Coefficients and Division

Formalization of Step (5) measurement, post-selection, exact recovery (Eqs. (2) and (7)),
`2⁻ᵐ` amplitude truncation and `l₂` error bounds, amplitude amplification round complexity
`O(√d / ‖C / α‖₂)`, and Newton–Raphson multiplication-count comparison from Section II of
Wang et al., *Black-Box Quantum State Preparation with Inverse Coefficients*
(`arXiv:2112.05937`).

## Main definitions

* `postMeasureIB`: normalized state `|ψ_succ⟩` on `I ⊗ B` after measuring `|0⟩_A |0⟩_C |0⟩_flag`.
* `finalStateIB`: state on `I ⊗ B` after resetting Reg. B with `U_o⁻¹`.
* `discretizedPreparedState`: `m`-bit state prepared in Reg. I.

## Main results

* `psiUndo_success_prob`: exact measurement success probability `(1/d) ∑_i (K_i / 2^m)²`.
* `postMeasureIB_eq`, `finalStateIB_eq`: closed-form post-measurement and post-`U_o⁻¹` states.
* `amplitude_truncation_error_lt`, `discretizedPreparedState_dist_le`: `2⁻ᵐ` amplitude error
  and `l₂` state-distance bounds.
* `division_exact_recovery`, `inverse_exact_recovery`: exact Eq. (7) and Eq. (2) recovery.
* `inverse_amplitude_amplification_rounds`: `O(√d / ‖C / α‖₂)` amplitude amplification rounds.
* `newton_raphson_mult_count_gt_two`: Newton–Raphson `4 log₂ log₂(1/ε) > 2` comparison.
-/

public section

namespace Papers.arxiv_2112_05937

open Cslib.Quantum Finset

/-! ### Step (5): Measurement, Post-Selection, Error Bounds & Exact Recovery (Eqs. (2), (7)) -/

/-- Coordinate equivalence regrouping `InvReg d n m` as `(A, C, flag) × (I, B)` for projective
measurement of the ancilla registers via `Cslib.Quantum.condState` and `postMeasure`. -/
def measureSplitEquiv (d n m : ℕ) :
    InvReg d n m ≃ (Fin (2 ^ (m + n)) × Fin (2 ^ (m + n)) × Bool) × (Fin d × Fin (2 ^ n)) where
  toFun := fun ⟨i, b, a, c, f⟩ => ((a, c, f), (i, b))
  invFun := fun ⟨⟨a, c, f⟩, ⟨i, b⟩⟩ => (i, b, a, c, f)
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl

/-- The success outcome `(0_A, 0_C, 0_flag)` on the measured ancilla registers. -/
def zeroAncillaOutcome (m n : ℕ) : Fin (2 ^ (m + n)) × Fin (2 ^ (m + n)) × Bool :=
  (0, 0, false)

/-- Success probability of measuring `|0⟩_A |0⟩_C |0⟩_flag` on `|ψ_undo⟩` (Step (5)). -/
theorem psiUndo_success_prob {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) :
    measureProb (psiUndo m α β hα hβ)
      (univ.filter (fun p : InvReg d n m => p.2.2 = zeroAncillaOutcome m n)) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let S : Finset (InvReg d n m) :=
    univ.filter (fun p => p.2.2 = zeroAncillaOutcome m n)
  let emb : Fin d → InvReg d n m := fun i => (i, ⟨α i, hα i⟩, 0, 0, false)
  have hsub : univ.image emb ⊆ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [measureProb, ← sum_subset hsub]
  · rw [sum_image (fun a _ b _ h => congrArg Prod.fst h), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change ‖(psiUndo m α β hα hβ).ofLp (i, ⟨α i, hα i⟩, 0, 0, false)‖ ^ 2 = _
    rw [psiUndo_good_amplitude m α β hα_pos hα hβ_le hβ i ⟨α i, hα i⟩, ite_eq_left rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (le_of_lt hd')]
  · intro p hp hnot
    obtain ⟨i, b, a, c, f⟩ := p
    have hanc : (a, c, f) = (0, 0, false) := (mem_filter.mp hp).2
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ c = 0 ∧ f = false := by simpa using hanc
    rw [psiUndo_good_amplitude m α β hα_pos hα hβ_le hβ i b, ite_eq_right]
    · simp
    · intro hb
      exact hnot (Finset.mem_image.mpr ⟨i, mem_univ i, by simp [emb, hb]⟩)

/-- Post-measurement normalized state `|ψ_succ⟩` on `I ⊗ B` conditioned on observing
`|0⟩_A |0⟩_C |0⟩_flag` (Step (5), Eq. (7)). -/
noncomputable def postMeasureIB {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) :=
  postMeasure (zeroAncillaOutcome m n)
    (equivUnitary (measureSplitEquiv d n m) (psiUndo m α β hα hβ))

/-- Final state on `I ⊗ B` after applying `U_o⁻¹` to `|ψ_succ⟩` (Step (5)). -/
noncomputable def finalStateIB {d n : ℕ} (m : ℕ)
    (α β : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) (hβ : ∀ i, β i < 2 ^ n) :
    EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) :=
  (oracleUnitary α hα).symm (postMeasureIB m α β hα hβ)

/-- The `l₂` norm of the discretized amplitudes `γ_i = K_i / 2^m`. -/
noncomputable def discretizedL2Norm {d : ℕ} (m : ℕ) (β α : Fin d → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) ^ 2)

/-- Discretized target state prepared in Reg. I: `‖γ‖₂⁻¹ ∑_i (K_i / 2^m) |i⟩`. -/
noncomputable def discretizedPreparedState {d : ℕ} (m : ℕ) (β α : Fin d → ℕ) :
    EuclideanSpace ℂ (Fin d) :=
  (((discretizedL2Norm m β α)⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin d, (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) • ket i

theorem discretizedL2Norm_pos {d : ℕ} (hd : 0 < d) (m : ℕ) {β α : Fin d → ℕ}
    (hβ : ∀ i, 0 < β i) (hα : ∀ i, 0 < α i) : 0 < discretizedL2Norm m β α := by
  apply Real.sqrt_pos.mpr
  let i0 : Fin d := ⟨0, hd⟩
  have hK : 0 < thresholdCount m (β i0) (α i0) := thresholdCount_pos m (hβ i0) (hα i0)
  have hterm : 0 < ((thresholdCount m (β i0) (α i0) : ℝ) / (2 ^ m : ℝ)) ^ 2 :=
    sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hK) (by positivity))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (f := fun i : Fin d => ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i0))

/-- Closed-form post-measurement state `|ψ_succ⟩` on `I ⊗ B` (general `m`-bit precision). -/
theorem postMeasureIB_eq {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_pos : ∀ i, 0 < β i) (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) :
    postMeasureIB m α β hα hβ =
      (((discretizedL2Norm m β α)⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin d,
          (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
            ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let ψM := equivUnitary (measureSplitEquiv d n m) (psiUndo m α β hα hβ)
  have hcond_apply : ∀ (i : Fin d) (b : Fin (2 ^ n)),
      (condState (zeroAncillaOutcome m n) ψM).ofLp (i, b) =
        if b = ⟨α i, hα i⟩ then
          ((((Real.sqrt (d : ℝ))⁻¹ * ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ))) : ℝ) : ℂ)
        else 0 := by
    intro i b
    rw [condState_apply, equivUnitary_apply]
    exact psiUndo_good_amplitude m α β hα_pos hα hβ_le hβ i b
  have hcond_norm : ‖condState (zeroAncillaOutcome m n) ψM‖ =
      (Real.sqrt (d : ℝ))⁻¹ * discretizedL2Norm m β α := by
    have hsq : ‖condState (zeroAncillaOutcome m n) ψM‖ ^ 2 =
        ((Real.sqrt (d : ℝ))⁻¹ * discretizedL2Norm m β α) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin d,
          ∑ b : Fin (2 ^ n), ‖(condState (zeroAncillaOutcome m n) ψM).ofLp (i, b)‖ ^ 2 =
            (d : ℝ)⁻¹ * ((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) ^ 2 := by
        intro i
        rw [sum_eq_single (⟨α i, hα i⟩ : Fin (2 ^ n))]
        · rw [hcond_apply i ⟨α i, hα i⟩, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hd')]
        · intro b _ hb
          rw [hcond_apply i b, ite_eq_right hb]
          simp
        · intro h
          exact absurd (mem_univ _) h
      simp_rw [hrow, ← mul_sum, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hd'),
        discretizedL2Norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have hrhs_nonneg : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ * discretizedL2Norm m β α :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (condState (zeroAncillaOutcome m n) ψM)]
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd')
  have hL2_ne : discretizedL2Norm m β α ≠ 0 := ne_of_gt (discretizedL2Norm_pos hd m hβ_pos hα_pos)
  rw [postMeasureIB, postMeasure_def, hcond_norm]
  ext ⟨i, b⟩
  rw [PiLp.smul_apply, hcond_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, smul_eq_mul]
  rw [sum_eq_single i]
  · by_cases hb : b = ⟨α i, hα i⟩
    · subst hb
      rw [ite_eq_left rfl, PiLp.smul_apply, ket_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
      norm_cast
      field_simp
    · rw [ite_eq_right hb, PiLp.smul_apply, ket_apply, ite_eq_right]
      · simp
      · intro h
        exact hb (congrArg Prod.snd h)
  · intro i' _ hi'
    rw [PiLp.smul_apply, ket_apply, ite_eq_right]
    · simp
    · intro h
      exact hi' (congrArg Prod.fst h).symm
  · intro hi
    exact absurd (mem_univ i) hi

/-- Applying `U_o⁻¹` to `|ψ_succ⟩` resets Reg. B to `|0⟩_B` and leaves
`discretizedPreparedState m β α` in Reg. I. -/
theorem finalStateIB_eq {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_pos : ∀ i, 0 < β i) (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) :
    finalStateIB m α β hα hβ =
      prodState (discretizedPreparedState m β α) (ket (0 : Fin (2 ^ n))) := by
  rw [finalStateIB, postMeasureIB_eq m hd α β hα_pos hα hβ_pos hβ_le hβ, map_smul, map_sum]
  have hterm : ∀ i : Fin d,
      (oracleUnitary α hα).symm
        ((((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
          ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n)))) =
      (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
        ket (i, (0 : Fin (2 ^ n))) := by
    intro i
    rw [map_smul, oracleUnitary_symm_ket]
  simp_rw [hterm]
  ext ⟨i, b⟩
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, prodState_apply,
    discretizedPreparedState, ket_apply, smul_eq_mul]
  rw [sum_eq_single i]
  · by_cases hb : b = 0
    · subst hb
      simp
    · simp [hb]
  · intro i' _ hi'
    simp [hi'.symm]
  · intro hi
    exact absurd (mem_univ i) hi

/-- Precision bound (Section II, p. 3): for every index `i`, the transduced amplitude
`K_i / 2^m` approximates `β_i / α_i` with truncation error strictly less than `2⁻ᵐ`. -/
theorem amplitude_truncation_error_lt (m a b : ℕ) :
    (b : ℝ) / (a : ℝ) ≤ (thresholdCount m b a : ℝ) / (2 ^ m : ℝ) ∧
      (thresholdCount m b a : ℝ) / (2 ^ m : ℝ) < (b : ℝ) / (a : ℝ) + (2 ^ m : ℝ)⁻¹ :=
  thresholdCount_bounds m a b

/-- Exact division recovery (Section II, p. 3): when `α_i ∣ 2^m β_i` for all `i`,
`|ψ_succ⟩ = ‖β / α‖₂⁻¹ ∑_i (β_i / α_i) |i⟩|α_i⟩` and `U_o⁻¹ |ψ_succ⟩ = |target_div⟩ |0⟩_B`. -/
theorem division_exact_recovery {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_pos : ∀ i, 0 < β i) (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n)
    (hdvd : ∀ i, α i ∣ 2 ^ m * β i) :
    postMeasureIB m α β hα hβ =
      (((ratioL2Norm β α)⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin d, (((β i : ℝ) / (α i : ℝ)) : ℂ) • ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) ∧
    finalStateIB m α β hα hβ =
      prodState (divisionTargetState β α) (ket (0 : Fin (2 ^ n))) := by
  have hexact : ∀ i : Fin d,
      (thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ) = (β i : ℝ) / (α i : ℝ) :=
    fun i => thresholdCount_eq_of_dvd m (hα_pos i) (hdvd i)
  have hexactC : ∀ i : Fin d,
      (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) = (((β i : ℝ) / (α i : ℝ)) : ℂ) :=
    fun i => by exact_mod_cast hexact i
  have hnorm : discretizedL2Norm m β α = ratioL2Norm β α := by
    have hsq : discretizedL2Norm m β α ^ 2 = ratioL2Norm β α ^ 2 := by
      rw [discretizedL2Norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ratioL2Norm_sq]
      refine sum_congr rfl fun i _ => by rw [hexact i]
    have h1 : 0 ≤ discretizedL2Norm m β α := Real.sqrt_nonneg _
    have h2 : 0 ≤ ratioL2Norm β α := ratioL2Norm_nonneg β α
    nlinarith
  have hstate : discretizedPreparedState m β α = divisionTargetState β α := by
    ext i
    rw [divisionTargetState_apply]
    simp only [discretizedPreparedState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
      hnorm, hexactC i, Complex.ofReal_mul]
    push_cast
    rfl
  constructor
  · rw [postMeasureIB_eq m hd α β hα_pos hα hβ_pos hβ_le hβ, hnorm]
    congr 1
    refine sum_congr rfl fun i _ =>
      congrArg (· • ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n)))) (hexactC i)
  · rw [finalStateIB_eq m hd α β hα_pos hα hβ_pos hβ_le hβ, hstate]

/-- Exact Eq. (7) and Eq. (2) recovery for inverse coefficients (`β_i = C`): when
`α_i ∣ 2^m C` for all `i`, Step (5) yields `|ψ_succ⟩ = ‖1/α‖₂⁻¹ ∑_i (1/α_i) |i⟩|α_i⟩` and
`U_o⁻¹ |ψ_succ⟩ = |target⟩ |0⟩_B`. -/
theorem inverse_exact_recovery {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α : Fin d → ℕ) (C : ℕ) (hC_pos : 0 < C)
    (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n) (hC_le : ∀ i, C ≤ α i)
    (hdvd : ∀ i, α i ∣ 2 ^ m * C) :
    have hC_lt : ∀ _i : Fin d, C < 2 ^ n := fun i => lt_of_le_of_lt (hC_le i) (hα i)
    postMeasureIB m α (fun _ => C) hα hC_lt =
      (((inverseL2Norm α)⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin d, (((1 : ℝ) / (α i : ℝ)) : ℂ) • ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) ∧
    finalStateIB m α (fun _ => C) hα hC_lt =
      prodState (inverseTargetState α) (ket (0 : Fin (2 ^ n))) := by
  intro hC_lt
  obtain ⟨hpost, hfin⟩ :=
    division_exact_recovery m hd α (fun _ => C) hα_pos hα (fun _ => hC_pos) hC_le hC_lt hdvd
  constructor
  · rw [hpost, ratioL2Norm_const_eq C α]
    ext ⟨i, b⟩
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply, smul_eq_mul]
    rw [sum_eq_single i, sum_eq_single i]
    · by_cases hb : b = ⟨α i, hα i⟩
      · subst hb
        have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC_pos)
        simp only [↓reduceIte, mul_one]
        norm_cast
        field_simp
      · simp [hb]
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi
      exact absurd (mem_univ i) hi
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi
      exact absurd (mem_univ i) hi
  · rw [hfin, divisionTargetState_const hC_pos α]

/-- Euclidean `l₂` error bound between the `m`-bit prepared state and the ideal target state:
`‖discretizedPreparedState m β α - divisionTargetState β α‖ ≤ 2 √d / (2^m ‖β / α‖₂)`. -/
theorem discretizedPreparedState_dist_le {d : ℕ} (hd : 0 < d) (m : ℕ)
    {β α : Fin d → ℕ} (hβ_pos : ∀ i, 0 < β i) (hα_pos : ∀ i, 0 < α i) :
    ‖discretizedPreparedState m β α - divisionTargetState β α‖ ≤
      2 * Real.sqrt (d : ℝ) / ((2 ^ m : ℝ) * ratioL2Norm β α) := by
  let u : EuclideanSpace ℂ (Fin d) :=
    ∑ i : Fin d, (((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℂ) • ket i
  let v : EuclideanSpace ℂ (Fin d) :=
    ∑ i : Fin d, (((β i : ℝ) / (α i : ℝ)) : ℂ) • ket i
  have hu_apply : ∀ i : Fin d,
      u.ofLp i = ((((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ)) : ℝ) : ℂ) := by
    intro i
    simp only [u, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    push_cast
    rfl
  have hv_apply : ∀ i : Fin d, v.ofLp i = ((((β i : ℝ) / (α i : ℝ)) : ℝ) : ℂ) := by
    intro i
    simp only [v, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    push_cast
    rfl
  have hu_norm : ‖u‖ = discretizedL2Norm m β α := by
    have hsq : ‖u‖ ^ 2 = discretizedL2Norm m β α ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, discretizedL2Norm,
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine sum_congr rfl fun i _ => ?_
      rw [hu_apply i, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ discretizedL2Norm m β α := Real.sqrt_nonneg _
    nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = ratioL2Norm β α := by
    have hsq : ‖v‖ ^ 2 = ratioL2Norm β α ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ratioL2Norm_sq]
      refine sum_congr rfl fun i _ => ?_
      rw [hv_apply i, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ratioL2Norm β α := ratioL2Norm_nonneg β α
    nlinarith [norm_nonneg v]
  have huv : ‖u - v‖ ≤ Real.sqrt (d : ℝ) / (2 ^ m : ℝ) := by
    have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hsq : ‖u - v‖ ^ 2 ≤ (Real.sqrt (d : ℝ) / (2 ^ m : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(u - v).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, ((2 ^ m : ℝ)⁻¹) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have hdiff : (u - v).ofLp i =
                ((((thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ) -
                  (β i : ℝ) / (α i : ℝ)) : ℝ) : ℂ) := by
              rw [PiLp.sub_apply, hu_apply i, hv_apply i, Complex.ofReal_sub]
            rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
            obtain ⟨hlo, hhi⟩ := amplitude_truncation_error_lt m (α i) (β i)
            have habs : |(thresholdCount m (β i) (α i) : ℝ) / (2 ^ m : ℝ) -
                (β i : ℝ) / (α i : ℝ)| ≤ (2 ^ m : ℝ)⁻¹ := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            exact sq_le_sq.mpr
              (by simpa [abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpow))] using habs)
        _ = (d : ℝ) / (2 ^ m : ℝ) ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
              div_eq_mul_inv]
    have hrhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) / (2 ^ m : ℝ) := by positivity
    nlinarith [norm_nonneg (u - v)]
  have hu_pos : 0 < ‖u‖ := by rw [hu_norm]; exact discretizedL2Norm_pos hd m hβ_pos hα_pos
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact ratioL2Norm_pos hd hβ_pos hα_pos
  have hv_le_u : ‖v‖ ≤ ‖u‖ := by
    have hsq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hv_norm, hu_norm, ratioL2Norm_sq, discretizedL2Norm,
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨hlo, _⟩ := amplitude_truncation_error_lt m (α i) (β i)
      have hnn : 0 ≤ (β i : ℝ) / (α i : ℝ) := by positivity
      nlinarith
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hrew : discretizedPreparedState m β α - divisionTargetState β α =
      (((‖u‖⁻¹ : ℝ) : ℂ) • (u - v)) + ((((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ)) • v) := by
    have hdiv_eq : divisionTargetState β α = (((‖v‖⁻¹ : ℝ) : ℂ)) • v := by
      ext i
      rw [divisionTargetState_apply, PiLp.smul_apply, hv_apply i, hv_norm, smul_eq_mul,
        Complex.ofReal_mul]
    have hdisc_eq : discretizedPreparedState m β α = (((‖u‖⁻¹ : ℝ) : ℂ)) • u := by
      rw [hu_norm]
      rfl
    rw [hdisc_eq, hdiv_eq, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [hrew]
  calc ‖(((‖u‖⁻¹ : ℝ) : ℂ) • (u - v)) + ((((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ)) • v)‖
      ≤ ‖(((‖u‖⁻¹ : ℝ) : ℂ) • (u - v))‖ + ‖((((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ)) • v)‖ :=
        norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ := by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_pos)]
    _ = ‖u‖⁻¹ * ‖u - v‖ + (‖u‖ - ‖v‖) / ‖u‖ := by
        have hdiff : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = (‖u‖ - ‖v‖) / ‖u‖ := by
          have hle : ‖u‖⁻¹ ≤ ‖v‖⁻¹ := (inv_le_inv₀ hu_pos hv_pos).mpr hv_le_u
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          have hu_ne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
          have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
          field_simp
          ring
        rw [hdiff]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖u‖ := by
        gcongr
        exact norm_sub_norm_le u v
    _ = 2 * ‖u - v‖ / ‖u‖ := by ring
    _ ≤ 2 * (Real.sqrt (d : ℝ) / (2 ^ m : ℝ)) / ‖v‖ := by
        have h1 : 2 * ‖u - v‖ / ‖u‖ ≤ 2 * (Real.sqrt (d : ℝ) / (2 ^ m : ℝ)) / ‖u‖ := by
          gcongr
        have h2 : 2 * (Real.sqrt (d : ℝ) / (2 ^ m : ℝ)) / ‖u‖ ≤
            2 * (Real.sqrt (d : ℝ) / (2 ^ m : ℝ)) / ‖v‖ :=
          div_le_div_of_nonneg_left (by positivity) hv_pos hv_le_u
        exact le_trans h1 h2
    _ = 2 * Real.sqrt (d : ℝ) / ((2 ^ m : ℝ) * ratioL2Norm β α) := by
        rw [hv_norm]
        ring

/-! ### Amplitude Amplification Rounds and Newton–Raphson Comparison (Section II) -/

/-- Amplitude amplification round complexity (Section II, Step (5)): for `|ψ_undo⟩` with
success amplitude `a = ‖γ‖₂ / √d ∈ (0, 1]`, taking `k = ⌊π / (4 arcsin a)⌋₊` rounds of
`ampAmpStep` boosts the probability of observing `|0⟩_A |0⟩_C |0⟩_flag` to at least
`1 - ‖γ‖₂² / d` using at most `(π / 4) * √d / ‖γ‖₂` rounds (hence `O(√d / ‖C / α‖₂)`). -/
theorem inverse_amplitude_amplification_rounds {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α β : Fin d → ℕ) (hα_pos : ∀ i, 0 < α i) (hα : ∀ i, α i < 2 ^ n)
    (hβ_pos : ∀ i, 0 < β i) (hβ_le : ∀ i, β i ≤ α i) (hβ : ∀ i, β i < 2 ^ n) :
    let P : InvReg d n m → Prop := fun p => p.2.2 = zeroAncillaOutcome m n
    let a : ℝ := discretizedL2Norm m β α / Real.sqrt (d : ℝ)
    let φ : ℝ := Real.arcsin a
    let k : ℕ := Nat.floor (Real.pi / (4 * φ))
    ∃ hψ : ‖psiUndo m α β hα hβ‖ = 1,
      1 - a ^ 2 ≤ measureProb ((ampAmpStep (psiUndo m α β hα hβ) hψ P)^[k] (psiUndo m α β hα hβ))
        (univ.filter P) ∧
      (k : ℝ) ≤ (Real.pi / 4) * (Real.sqrt (d : ℝ) / discretizedL2Norm m β α) := by
  intro P a φ k
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hψ : ‖psiUndo m α β hα hβ‖ = 1 := norm_psiUndo m hd α β hα hβ
  refine ⟨hψ, ?_⟩
  have ha_pos : 0 < a :=
    div_pos (discretizedL2Norm_pos hd m hβ_pos hα_pos) (Real.sqrt_pos.mpr hd')
  have hprob : measureProb (psiUndo m α β hα hβ) (univ.filter P) = a ^ 2 := by
    rw [psiUndo_success_prob m hd α β hα_pos hα hβ_le hβ]
    simp only [a, div_pow, discretizedL2Norm, Real.sq_sqrt (le_of_lt hd')]
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
    ring
  have ha_le : a ≤ 1 := by
    have hle1 : a ^ 2 ≤ 1 := by
      rw [← hprob]
      calc measureProb (psiUndo m α β hα hβ) (univ.filter P)
          ≤ measureProb (psiUndo m α β hα hβ) univ := measureProb_le_measureProb_univ _ _
        _ = ‖psiUndo m α β hα hβ‖ ^ 2 := measureProb_univ _
        _ = 1 := by rw [hψ, one_pow]
    nlinarith
  obtain ⟨hsin_ge, hk_le⟩ := ampAmp_rounds_bound ha_pos ha_le
  let vGood : EuclideanSpace ℂ (InvReg d n m) :=
    WithLp.toLp 2 (fun p => if P p then (psiUndo m α β hα hβ).ofLp p else 0)
  let vBad : EuclideanSpace ℂ (InvReg d n m) :=
    WithLp.toLp 2 (fun p => if P p then 0 else (psiUndo m α β hα hβ).ofLp p)
  have hvGood_norm : ‖vGood‖ = a := by
    have hsq : ‖vGood‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← hprob, measureProb,
        ← sum_filter_add_sum_filter_not univ P]
      have h0 : ∑ x ∈ univ.filter (fun p => ¬P p), ‖vGood.ofLp x‖ ^ 2 = 0 :=
        sum_eq_zero fun x hx => by
          have : ¬P x := (mem_filter.mp hx).2
          simp [vGood, this]
      rw [h0, add_zero]
      refine sum_congr rfl fun x hx => ?_
      have : P x := (mem_filter.mp hx).2
      simp [vGood, this]
    nlinarith [norm_nonneg vGood]
  have hvBad_norm : ‖vBad‖ = Real.cos φ := by
    have hcos_nonneg : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arcsin_pos.mpr ha_pos, Real.pi_pos],
        Real.arcsin_le_pi_div_two a⟩
    have hcos_sq : Real.cos φ ^ 2 = 1 - a ^ 2 := by
      have hsin : Real.sin φ = a := Real.sin_arcsin (by linarith) ha_le
      linarith [Real.sin_sq_add_cos_sq φ, congrArg (· ^ 2) hsin]
    have hsq : ‖vBad‖ ^ 2 = Real.cos φ ^ 2 := by
      rw [hcos_sq, EuclideanSpace.norm_sq_eq, ← hprob]
      have hcompl : ∑ x : InvReg d n m, ‖vBad.ofLp x‖ ^ 2 =
          measureProb (psiUndo m α β hα hβ) (univ.filter P)ᶜ := by
        rw [measureProb, ← sum_filter_add_sum_filter_not univ P]
        have h0 : ∑ x ∈ univ.filter P, ‖vBad.ofLp x‖ ^ 2 = 0 :=
          sum_eq_zero fun x hx => by
            have : P x := (mem_filter.mp hx).2
            simp [vBad, this]
        rw [h0, zero_add]
        have hcompl_eq : univ.filter (fun p : InvReg d n m => ¬P p) = (univ.filter P)ᶜ := by
          ext x
          simp
        rw [hcompl_eq]
        refine sum_congr rfl fun x hx => ?_
        have : ¬P x := by simpa using hx
        simp [vBad, this]
      rw [hcompl, measureProb_compl, hψ, one_pow]
    nlinarith [norm_nonneg vBad]
  by_cases hBad0 : Real.cos φ = 0
  · have ha1 : a = 1 := by
      have hsin : Real.sin φ = a := Real.sin_arcsin (by linarith) ha_le
      nlinarith [Real.sin_sq_add_cos_sq φ, ha_pos]
    have hprob_ge : 1 - a ^ 2 ≤
        measureProb ((ampAmpStep (psiUndo m α β hα hβ) hψ P)^[k] (psiUndo m α β hα hβ))
          (univ.filter P) := by
      rw [ha1]
      simpa using measureProb_nonneg
        ((ampAmpStep (psiUndo m α β hα hβ) hψ P)^[k] (psiUndo m α β hα hβ)) (univ.filter P)
    refine ⟨hprob_ge, ?_⟩
    have hrew : Real.pi / (4 * a) =
        (Real.pi / 4) * (Real.sqrt (d : ℝ) / discretizedL2Norm m β α) := by
      simp only [a]
      field_simp
    rwa [hrew] at hk_le
  · have hcos_pos : 0 < Real.cos φ :=
      lt_of_le_of_ne (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.arcsin_pos.mpr ha_pos, Real.pi_pos], Real.arcsin_le_pi_div_two a⟩)
        (Ne.symm hBad0)
    let ψGood : EuclideanSpace ℂ (InvReg d n m) := (((a⁻¹ : ℝ) : ℂ)) • vGood
    let ψBad : EuclideanSpace ℂ (InvReg d n m) := ((((Real.cos φ)⁻¹ : ℝ) : ℂ)) • vBad
    have hG_norm : ‖ψGood‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
        hvGood_norm, inv_mul_cancel₀ (ne_of_gt ha_pos)]
    have hB_norm : ‖ψBad‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcos_pos),
        hvBad_norm, inv_mul_cancel₀ (ne_of_gt hcos_pos)]
    have hdecomp : psiUndo m α β hα hβ =
        (Real.sin φ : ℂ) • ψGood + (Real.cos φ : ℂ) • ψBad := by
      have hsin : Real.sin φ = a := Real.sin_arcsin (by linarith) ha_le
      rw [hsin]
      ext p
      simp only [ψGood, ψBad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vGood, vBad]
      by_cases hp : P p
      · simp only [ite_eq_left hp, mul_zero, add_zero]
        rw [← mul_assoc]
        have h1 : (a : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by
          norm_cast
          exact mul_inv_cancel₀ (ne_of_gt ha_pos)
        rw [h1, one_mul]
      · simp only [ite_eq_right hp, mul_zero, zero_add]
        rw [← mul_assoc]
        have h1 : (Real.cos φ : ℂ) * (((Real.cos φ)⁻¹ : ℝ) : ℂ) = 1 := by
          norm_cast
          exact mul_inv_cancel₀ (ne_of_gt hcos_pos)
        rw [h1, one_mul]
    have hG_supp : ∀ p, ¬P p → ψGood.ofLp p = 0 := fun p hp => by
      simp [ψGood, vGood, hp]
    have hB_supp : ∀ p, P p → ψBad.ofLp p = 0 := fun p hp => by
      simp [ψBad, vBad, hp]
    rw [measureProb_ampAmpStep_iterate φ hψ hdecomp hG_norm hB_norm hG_supp hB_supp k]
    refine ⟨hsin_ge, ?_⟩
    have hrew : Real.pi / (4 * a) =
        (Real.pi / 4) * (Real.sqrt (d : ℝ) / discretizedL2Norm m β α) := by
      simp only [a]
      field_simp
    rwa [hrew] at hk_le

/-- Complexity comparison with Newton–Raphson (Section II, p. 3): while our circuit uses a
constant `2` multiplication operations (`Mult` and `Mult†`) to achieve error `< 2⁻ᵐ ≤ ε` (with
`m = ⌈log₂(1/ε)⌉`), Newton–Raphson requires `4 log₂ log₂(1/ε)` multiplications, which strictly
exceeds `2` whenever `0 < ε < 1/4` (in fact `> 4`). -/
theorem newton_raphson_mult_count_gt_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (2 : ℝ) < 4 * Real.logb 2 (Real.logb 2 (1 / ε)) := by
  have h1 : (4 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hlog1 : (2 : ℝ) < Real.logb 2 (1 / ε) := by
    calc (2 : ℝ) = Real.logb 2 4 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.logb_pow, hlog2_2]
          norm_num
      _ < Real.logb 2 (1 / ε) :=
          Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) h1
  have hlog2 : (1 : ℝ) < Real.logb 2 (Real.logb 2 (1 / ε)) := by
    calc (1 : ℝ) = Real.logb 2 2 := hlog2_2.symm
      _ < Real.logb 2 (Real.logb 2 (1 / ε)) :=
          Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hlog1
  linarith

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Joint non-vacuity witness for exact inverse-coefficients recovery (Eqs. (2) and (7)) on the
non-power-of-2 dimension `d = 3`, `α = (2, 4, 8)`, `C = 2`, `m = 4`, `n = 4`. -/
theorem inverse_exact_nonvacuity_witness :
    let α : Fin 3 → ℕ := ![2, 4, 8]
    have hα : ∀ i, α i < 2 ^ 4 := by intro i; fin_cases i <;> decide
    finalStateIB 4 α (fun _ => 2) hα (fun _ => by decide) =
      prodState (inverseTargetState α) (ket (0 : Fin (2 ^ 4))) := by
  intro α hα
  have hα_pos : ∀ i, 0 < α i := by intro i; fin_cases i <;> decide
  have hC_le : ∀ i, 2 ≤ α i := by intro i; fin_cases i <;> decide
  have hdvd : ∀ i, α i ∣ 2 ^ 4 * 2 := by intro i; fin_cases i <;> decide
  exact (inverse_exact_recovery 4 (by norm_num) α 2 (by norm_num) hα_pos hα hC_le hdvd).2

/-- Joint non-vacuity witness for general non-exact discretization (`α = (3, 5, 6)`,
`β = (1, 2, 3)`, `d = 3`, `m = 4`, `n = 4`) verifying the `l₂` error estimate. -/
theorem division_discretized_nonvacuity_witness :
    let α : Fin 3 → ℕ := ![3, 5, 6]
    let β : Fin 3 → ℕ := ![1, 2, 3]
    ‖discretizedPreparedState 4 β α - divisionTargetState β α‖ ≤
      2 * Real.sqrt (3 : ℝ) / ((2 ^ 4 : ℝ) * ratioL2Norm β α) := by
  intro α β
  exact discretizedPreparedState_dist_le (by norm_num) 4
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)

end Papers.arxiv_2112_05937
