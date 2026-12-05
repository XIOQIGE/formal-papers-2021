module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_05342.TauOneStationary
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Uniqueness of the Stationary History Distribution for `τ = 1`

This module proves that for every integer asymmetry parameter `d : ℤ`, the closed-form
probability measure `stationaryHistoryMeasure d` is the unique invariant probability measure of
`stepHistoryKernel d 1` on `History 1` (Section "Analytical results", lines 193–216 of Kamil
Łopuszański and Jacek Miękisz, *Random walks with asymmetric time delays*, `arXiv:2104.05342`
`v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stationaryHistoryMeasure_unique`: global uniqueness of `stationaryHistoryMeasure d` among all
  invariant probability measures of `stepHistoryKernel d 1` on `History 1` for every `d : ℤ`.

## Source correspondence

* Uniqueness of the stationary distribution `π^h` on `History 1` (lines 193–216) ↦
  `stationaryHistoryMeasure_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_05342

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Tail Vanishing Outside `reducedHistorySet d 1` -/

private theorem invariant_tau1_right_tail_zero {d : ℤ} (hd : 0 ≤ d) {πh : Measure (History 1)}
    [IsFiniteMeasure πh] (hinv : (stepHistoryKernel d 1).Invariant πh) :
    (∀ x : ℤ, d + 2 < x → πh {histRight x} = 0) ∧
      (∀ x : ℤ, d + 2 ≤ x → πh {histLeft x} = 0) := by
  have hR0 : ∀ x : ℤ, d + 2 < x → πh {histRight x} = 0 := by
    intro x hx
    rw [invariant_tau1_apply_histRight hinv x]
    have hp1 : stepRightProb d (histRight (x - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp <;> omega
    have hp2 : stepRightProb d (histLeft (x - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp <;> omega
    simp [hp1, hp2]
  have hL_step : ∀ x : ℤ, d + 2 ≤ x → πh {histLeft x} = πh {histLeft (x + 1)} := by
    intro x hx
    rw [invariant_tau1_apply_histLeft hinv x, hR0 (x + 1) (by omega), zero_mul, zero_add]
    have hp : stepLeftProb d (histLeft (x + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp <;> omega
    simp [hp]
  have hL_shift :
      ∀ (k : ℕ) (x : ℤ), d + 2 ≤ x → πh {histLeft x} = πh {histLeft (x + (k : ℤ))} := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [ih x hx, hL_step (x + (k : ℤ)) (by omega)]
      exact congr_arg (fun z => πh {histLeft z}) (by omega)
  have hL0 : ∀ x : ℤ, d + 2 ≤ x → πh {histLeft x} = 0 := by
    intro x hx
    by_contra hne
    have hinj : Function.Injective fun k : ℕ => histLeft (x + (k : ℤ)) := by
      intro a b hab
      have harg := histLeft_injective hab
      omega
    have hsum : (∑' k : ℕ, πh {histLeft (x + (k : ℤ))}) ≤ πh Set.univ := by
      have hdisj :
          Pairwise (Function.onFun Disjoint fun k : ℕ =>
            ({histLeft (x + (k : ℤ))} : Set (History 1))) :=
        fun a b hab => Set.disjoint_singleton.mpr fun heq => hab (hinj heq)
      rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
      exact measure_mono (Set.subset_univ _)
    have hinf : (∑' k : ℕ, πh {histLeft (x + (k : ℤ))}) = ⊤ := by
      have hconst : ∀ k : ℕ, πh {histLeft (x + (k : ℤ))} = πh {histLeft x} :=
        fun k => (hL_shift k x hx).symm
      simp_rw [hconst]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [hinf] at hsum
    exact measure_ne_top πh Set.univ (top_unique hsum)
  exact ⟨hR0, hL0⟩

private theorem invariant_tau1_left_tail_zero {d : ℤ} (hd : 0 ≤ d) {πh : Measure (History 1)}
    [IsFiniteMeasure πh] (hinv : (stepHistoryKernel d 1).Invariant πh) :
    (∀ x : ℤ, x < -(d + 1) → πh {histLeft x} = 0) ∧
      (∀ x : ℤ, x ≤ -(d + 1) → πh {histRight x} = 0) := by
  have hL0 : ∀ x : ℤ, x < -(d + 1) → πh {histLeft x} = 0 := by
    intro x hx
    rw [invariant_tau1_apply_histLeft hinv x]
    have hp1 : stepLeftProb d (histRight (x + 1)) = 0 := by
      apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;> simp <;> omega
    have hp2 : stepLeftProb d (histLeft (x + 1)) = 0 := by
      apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;> simp <;> omega
    simp [hp1, hp2]
  have hR_step : ∀ x : ℤ, x ≤ -(d + 1) → πh {histRight x} = πh {histRight (x - 1)} := by
    intro x hx
    rw [invariant_tau1_apply_histRight hinv x, hL0 (x - 1) (by omega), zero_mul, add_zero]
    have hp : stepRightProb d (histRight (x - 1)) = 1 := by
      apply stepRightProb_eq_one <;> simp <;> omega
    simp [hp]
  have hR_shift :
      ∀ (k : ℕ) (x : ℤ), x ≤ -(d + 1) → πh {histRight x} = πh {histRight (x - (k : ℤ))} := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [ih x hx, hR_step (x - (k : ℤ)) (by omega)]
      exact congr_arg (fun z => πh {histRight z}) (by omega)
  have hR0 : ∀ x : ℤ, x ≤ -(d + 1) → πh {histRight x} = 0 := by
    intro x hx
    by_contra hne
    have hinj : Function.Injective fun k : ℕ => histRight (x - (k : ℤ)) := by
      intro a b hab
      have harg := histRight_injective hab
      omega
    have hsum : (∑' k : ℕ, πh {histRight (x - (k : ℤ))}) ≤ πh Set.univ := by
      have hdisj :
          Pairwise (Function.onFun Disjoint fun k : ℕ =>
            ({histRight (x - (k : ℤ))} : Set (History 1))) :=
        fun a b hab => Set.disjoint_singleton.mpr fun heq => hab (hinj heq)
      rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
      exact measure_mono (Set.subset_univ _)
    have hinf : (∑' k : ℕ, πh {histRight (x - (k : ℤ))}) = ⊤ := by
      have hconst : ∀ k : ℕ, πh {histRight (x - (k : ℤ))} = πh {histRight x} :=
        fun k => (hR_shift k x hx).symm
      simp_rw [hconst]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [hinf] at hsum
    exact measure_ne_top πh Set.univ (top_unique hsum)
  exact ⟨hL0, hR0⟩

/-! ### Exact Balance Ratios on `reducedHistorySet d 1` -/

private theorem invariant_tau1_ratios_of_pos {d : ℤ} (hd : 0 < d) {πh : Measure (History 1)}
    [IsFiniteMeasure πh] (hinv : (stepHistoryKernel d 1).Invariant πh) :
    let c := πh.real {histLeft (-(d + 1))}
    (∀ x : ℤ, -d ≤ x → x ≤ d → πh.real {histRight x} = c) ∧
      (∀ x : ℤ, -(d + 1) ≤ x → x ≤ d - 1 → πh.real {histLeft x} = c) ∧
      πh.real {histRight (d + 1)} = c / 2 ∧
      πh.real {histRight (d + 2)} = c / 4 ∧
      πh.real {histLeft d} = c / 2 ∧
      πh.real {histLeft (d + 1)} = c / 4 := by
  intro c
  obtain ⟨hR_gt, hL_ge⟩ := invariant_tau1_right_tail_zero (le_of_lt hd) hinv
  obtain ⟨hL_lt, hR_le⟩ := invariant_tau1_left_tail_zero (le_of_lt hd) hinv
  have hreal_eq : ∀ {a b : History 1}, πh {a} = πh {b} → πh.real {a} = πh.real {b} := by
    intro a b h; simp [Measure.real, h]
  have hhalf : ∀ (d' : ℤ) (h : History 1), h.1 0 ≤ d' → -d' ≤ h.1 (Fin.last 1) →
      stepLeftProb d' h = 1 / 2 := by
    intro d' h h0 hlast
    rw [stepLeftProb_def, stepRightProb_eq_half_of_le_ge h0 hlast]
    norm_num
  have hR_neg_d : πh.real {histRight (-d)} = c := by
    have h := invariant_tau1_apply_histRight hinv (-d)
    have hp1 : stepRightProb d (histRight (-d - 1)) = 1 := by
      apply stepRightProb_eq_one <;> simp; omega
    have hp2 : stepRightProb d (histLeft (-d - 1)) = 1 := by
      apply stepRightProb_eq_one <;> simp; omega
    rw [show -d - 1 = -(d + 1) from by ring] at hp1 hp2 h
    rw [hR_le (-(d + 1)) (le_refl _), hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one, zero_add] at h
    exact hreal_eq h
  have hL_neg_d : πh.real {histLeft (-d)} = c := by
    have h := invariant_tau1_apply_histLeft hinv (-(d + 1))
    have hp1 : stepLeftProb d (histRight (-d)) = 1 / 2 := by
      apply hhalf <;> simp; omega
    have hp2 : stepLeftProb d (histLeft (-d)) = 1 / 2 := by
      apply hhalf <;> simp; omega
    rw [show -(d + 1) + 1 = -d from by ring] at h
    rw [hp1, hp2] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    change c = πh.real {histRight (-d)} * (1 / 2) + πh.real {histLeft (-d)} * (1 / 2) at hR
    rw [hR_neg_d] at hR
    linarith
  have hband :
      ∀ (k : ℕ), -d + (k : ℤ) + 1 ≤ d - 1 →
        πh.real {histRight (-d + (k : ℤ) + 1)} = c ∧
        πh.real {histLeft (-d + (k : ℤ) + 1)} = c := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hR1 : πh.real {histRight (-d + 0 + 1)} = c := by
        have h := invariant_tau1_apply_histRight hinv (-d + 0 + 1)
        have hp1 : stepRightProb d (histRight (-d + 0 + 1 - 1)) = 1 / 2 := by
          apply stepRightProb_eq_half_of_le_ge <;> simp; omega
        have hp2 : stepRightProb d (histLeft (-d + 0 + 1 - 1)) = 1 / 2 := by
          apply stepRightProb_eq_half_of_le_ge <;> simp; omega
        rw [hp1, hp2] at h
        have hR := congr_arg ENNReal.toReal h
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
        have hid : -d + (0 : ℤ) + 1 - 1 = -d := by ring
        rw [hid] at hR
        change πh.real {histRight (-d + 0 + 1)} =
          πh.real {histRight (-d)} * (1 / 2) + πh.real {histLeft (-d)} * (1 / 2) at hR
        rw [hR_neg_d, hL_neg_d] at hR
        linarith
      have hL1 : πh.real {histLeft (-d + 0 + 1)} = c := by
        have h := invariant_tau1_apply_histLeft hinv (-d + 0)
        have hp1 : stepLeftProb d (histRight (-d + 0 + 1)) = 1 / 2 := by
          apply hhalf <;> simp; omega
        have hp2 : stepLeftProb d (histLeft (-d + 0 + 1)) = 1 / 2 := by
          apply hhalf <;> simp; omega
        rw [hp1, hp2] at h
        have hR := congr_arg ENNReal.toReal h
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
        have hid : -d + (0 : ℤ) = -d := by ring
        have hid1 : -d + (0 : ℤ) + 1 = -d + 1 := by ring
        rw [hid] at hR
        change πh.real {histLeft (-d)} =
          πh.real {histRight (-d + 1)} * (1 / 2) +
            πh.real {histLeft (-d + 1)} * (1 / 2) at hR
        rw [← hid1, hL_neg_d, hR1] at hR
        linarith
      exact ⟨hR1, hL1⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihR, ihL⟩ := ih (by omega)
      have hR1 : πh.real {histRight (-d + ((k + 1 : ℕ) : ℤ) + 1)} = c := by
        have h := invariant_tau1_apply_histRight hinv (-d + ((k + 1 : ℕ) : ℤ) + 1)
        have hp1 : stepRightProb d (histRight (-d + ((k + 1 : ℕ) : ℤ) + 1 - 1)) = 1 / 2 := by
          apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
        have hp2 : stepRightProb d (histLeft (-d + ((k + 1 : ℕ) : ℤ) + 1 - 1)) = 1 / 2 := by
          apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
        rw [hp1, hp2] at h
        have hR := congr_arg ENNReal.toReal h
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
        have hid : -d + ((k + 1 : ℕ) : ℤ) + 1 - 1 = -d + (k : ℤ) + 1 := by push_cast; ring
        rw [hid] at hR
        change πh.real {histRight (-d + ((k + 1 : ℕ) : ℤ) + 1)} =
          πh.real {histRight (-d + (k : ℤ) + 1)} * (1 / 2) +
            πh.real {histLeft (-d + (k : ℤ) + 1)} * (1 / 2) at hR
        rw [ihR, ihL] at hR
        linarith
      have hL1 : πh.real {histLeft (-d + ((k + 1 : ℕ) : ℤ) + 1)} = c := by
        have h := invariant_tau1_apply_histLeft hinv (-d + ((k + 1 : ℕ) : ℤ))
        have hp1 : stepLeftProb d (histRight (-d + ((k + 1 : ℕ) : ℤ) + 1)) = 1 / 2 := by
          apply hhalf <;> simp <;> omega
        have hp2 : stepLeftProb d (histLeft (-d + ((k + 1 : ℕ) : ℤ) + 1)) = 1 / 2 := by
          apply hhalf
          · simp only [histLeft_apply_zero, Nat.cast_add, Nat.cast_one] at hk ⊢; omega
          · simp only [histLeft_apply_last, Nat.cast_add, Nat.cast_one] at hk ⊢; omega
        rw [hp1, hp2] at h
        have hR := congr_arg ENNReal.toReal h
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
        have hid : -d + ((k + 1 : ℕ) : ℤ) = -d + (k : ℤ) + 1 := by omega
        have hid1 : -d + ((k + 1 : ℕ) : ℤ) + 1 = -d + (k : ℤ) + 1 + 1 := by omega
        rw [hid] at hR
        change πh.real {histLeft (-d + (k : ℤ) + 1)} =
          πh.real {histRight (-d + (k : ℤ) + 1 + 1)} * (1 / 2) +
            πh.real {histLeft (-d + (k : ℤ) + 1 + 1)} * (1 / 2) at hR
        rw [← hid1, ihL, hR1] at hR
        linarith
      exact ⟨hR1, hL1⟩
  have hR_lt_d : ∀ x : ℤ, -d ≤ x → x ≤ d - 1 → πh.real {histRight x} = c := by
    intro x hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hR_neg_d
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, x = -d + (k : ℤ) + 1 := ⟨(x + d - 1).toNat, by omega⟩
      subst hk
      exact (hband k (by omega)).1
  have hL_all : ∀ x : ℤ, -(d + 1) ≤ x → x ≤ d - 1 → πh.real {histLeft x} = c := by
    intro x hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · rfl
    · have hlo' : -d ≤ x := by omega
      rcases eq_or_lt_of_le hlo' with rfl | hlt'
      · exact hL_neg_d
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, x = -d + (k : ℤ) + 1 := ⟨(x + d - 1).toNat, by omega⟩
        subst hk
        exact (hband k (by omega)).2
  have hR_all : ∀ x : ℤ, -d ≤ x → x ≤ d → πh.real {histRight x} = c := by
    intro x hlo hhi
    rcases eq_or_lt_of_le hhi with hxd | hlt
    · rw [hxd]
      have h := invariant_tau1_apply_histRight hinv d
      have hp1 : stepRightProb d (histRight (d - 1)) = 1 / 2 := by
        apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
      have hp2 : stepRightProb d (histLeft (d - 1)) = 1 / 2 := by
        apply stepRightProb_eq_half_of_le_ge <;> simp; omega
      rw [hp1, hp2] at h
      have hR := congr_arg ENNReal.toReal h
      rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
      change πh.real {histRight d} =
        πh.real {histRight (d - 1)} * (1 / 2) + πh.real {histLeft (d - 1)} * (1 / 2) at hR
      rw [hR_lt_d (d - 1) (by omega) (le_refl _), hL_all (d - 1) (by omega) (le_refl _)] at hR
      linarith
    · exact hR_lt_d x hlo (by omega)
  have hRd1 : πh.real {histRight (d + 1)} = c / 2 := by
    have h := invariant_tau1_apply_histRight hinv (d + 1)
    have hp1 : stepRightProb d (histRight (d + 1 - 1)) = 1 / 2 := by
      apply stepRightProb_eq_half_of_le_ge <;> simp; omega
    have hp2 : stepRightProb d (histLeft (d + 1 - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp; omega
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    have hid : d + 1 - 1 = d := by ring
    rw [hid] at hR
    change πh.real {histRight (d + 1)} = πh.real {histRight d} * (1 / 2) at hR
    rw [hR_all d (by omega) (le_refl d)] at hR
    linarith
  have hRd2 : πh.real {histRight (d + 2)} = c / 4 := by
    have h := invariant_tau1_apply_histRight hinv (d + 2)
    have hp1 : stepRightProb d (histRight (d + 2 - 1)) = 1 / 2 := by
      apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
    have hp2 : stepRightProb d (histLeft (d + 2 - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp; omega
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    have hid : d + 2 - 1 = d + 1 := by ring
    rw [hid] at hR
    change πh.real {histRight (d + 2)} = πh.real {histRight (d + 1)} * (1 / 2) at hR
    rw [hRd1] at hR
    linarith
  have hLd1 : πh.real {histLeft (d + 1)} = c / 4 := by
    have h := invariant_tau1_apply_histLeft hinv (d + 1)
    have hp1 : stepLeftProb d (histRight (d + 1 + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp; omega
    have hp2 : stepLeftProb d (histLeft (d + 1 + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp <;> omega
    have hid : d + 1 + 1 = d + 2 := by ring
    rw [hid] at hp1 hp2 h
    rw [hL_ge (d + 2) (le_refl _), hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one, add_zero] at h
    rw [hreal_eq h, hRd2]
  have hLd : πh.real {histLeft d} = c / 2 := by
    have h := invariant_tau1_apply_histLeft hinv d
    have hp1 : stepLeftProb d (histRight (d + 1)) = 1 / 2 := by
      apply hhalf <;> simp; omega
    have hp2 : stepLeftProb d (histLeft (d + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp; omega
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
      (measure_ne_top πh _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    change πh.real {histLeft d} =
      πh.real {histRight (d + 1)} * (1 / 2) + πh.real {histLeft (d + 1)} at hR
    rw [hRd1, hLd1] at hR
    linarith
  exact ⟨hR_all, hL_all, hRd1, hRd2, hLd, hLd1⟩

private theorem invariant_tau1_ratios_zero {πh : Measure (History 1)}
    [IsFiniteMeasure πh] (hinv : (stepHistoryKernel 0 1).Invariant πh) :
    let c := πh.real {histLeft (-1)}
    πh.real {histRight 0} = c ∧
      πh.real {histRight 1} = c / 2 ∧
      πh.real {histRight 2} = c / 4 ∧
      πh.real {histLeft 0} = c / 2 ∧
      πh.real {histLeft 1} = c / 4 := by
  intro c
  obtain ⟨_, hL_ge⟩ := invariant_tau1_right_tail_zero (le_refl 0) hinv
  obtain ⟨_, hR_le⟩ := invariant_tau1_left_tail_zero (le_refl 0) hinv
  have hreal_eq : ∀ {a b : History 1}, πh {a} = πh {b} → πh.real {a} = πh.real {b} := by
    intro a b h; simp [Measure.real, h]
  have hhalf : ∀ (h : History 1), h.1 0 ≤ 0 → 0 ≤ h.1 (Fin.last 1) →
      stepLeftProb 0 h = 1 / 2 := by
    intro h h0 hlast
    rw [stepLeftProb_def, stepRightProb_eq_half_of_le_ge h0 hlast]
    norm_num
  have hR0 : πh.real {histRight 0} = c := by
    have h := invariant_tau1_apply_histRight hinv 0
    have hp1 : stepRightProb 0 (histRight (0 - 1)) = 1 := by
      apply stepRightProb_eq_one <;> simp
    have hp2 : stepRightProb 0 (histLeft (0 - 1)) = 1 := by
      apply stepRightProb_eq_one <;> simp
    rw [show (0 : ℤ) - 1 = -1 from rfl] at hp1 hp2 h
    rw [hR_le (-1) (le_refl _), hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one, zero_add] at h
    exact hreal_eq h
  have hR1 : πh.real {histRight 1} = c / 2 := by
    have h := invariant_tau1_apply_histRight hinv 1
    have hp1 : stepRightProb 0 (histRight (1 - 1)) = 1 / 2 := by
      apply stepRightProb_eq_half_of_le_ge <;> simp
    have hp2 : stepRightProb 0 (histLeft (1 - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    rw [show (1 : ℤ) - 1 = 0 from rfl] at hR
    change πh.real {histRight 1} = πh.real {histRight 0} * (1 / 2) at hR
    rw [hR0] at hR
    linarith
  have hR2 : πh.real {histRight 2} = c / 4 := by
    have h := invariant_tau1_apply_histRight hinv 2
    have hp1 : stepRightProb 0 (histRight (2 - 1)) = 1 / 2 := by
      apply stepRightProb_eq_half_of_le_ge <;> simp
    have hp2 : stepRightProb 0 (histLeft (2 - 1)) = 0 := by
      apply stepRightProb_eq_zero <;> simp
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    rw [show (2 : ℤ) - 1 = 1 from rfl] at hR
    change πh.real {histRight 2} = πh.real {histRight 1} * (1 / 2) at hR
    rw [hR1] at hR
    linarith
  have hL1 : πh.real {histLeft 1} = c / 4 := by
    have h := invariant_tau1_apply_histLeft hinv 1
    have hp1 : stepLeftProb 0 (histRight (1 + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp
    have hp2 : stepLeftProb 0 (histLeft (1 + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp
    rw [show (1 : ℤ) + 1 = 2 from rfl] at hp1 hp2 h
    rw [hL_ge 2 (le_refl _), hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one, add_zero] at h
    rw [hreal_eq h, hR2]
  have hL0 : πh.real {histLeft 0} = c / 2 := by
    have h := invariant_tau1_apply_histLeft hinv 0
    have hp1 : stepLeftProb 0 (histRight (0 + 1)) = 1 / 2 := by
      apply hhalf <;> simp
    have hp2 : stepLeftProb 0 (histLeft (0 + 1)) = 1 := by
      apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> simp
    rw [hp1, hp2] at h
    simp only [ENNReal.ofReal_one, mul_one] at h
    have hR := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top πh _) ENNReal.ofReal_ne_top)
      (measure_ne_top πh _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hR
    rw [show (0 : ℤ) + 1 = 1 from rfl] at hR
    change πh.real {histLeft 0} = πh.real {histRight 1} * (1 / 2) + πh.real {histLeft 1} at hR
    rw [hR1, hL1] at hR
    linarith
  exact ⟨hR0, hR1, hR2, hL0, hL1⟩

private theorem stationaryHistoryMeasure_unique_of_nonneg {d : ℤ} (hd : 0 ≤ d)
    {πh : Measure (History 1)} [IsProbabilityMeasure πh]
    (hinv : (stepHistoryKernel d 1).Invariant πh) :
    πh = stationaryHistoryMeasure d := by
  classical
  obtain ⟨hR_gt, hL_ge⟩ := invariant_tau1_right_tail_zero hd hinv
  obtain ⟨hL_lt, hR_le⟩ := invariant_tau1_left_tail_zero hd hinv
  have houtside : ∀ h : History 1,
      h ∉ ((Finset.Icc (-(d + 1)) (d + 2)).image histRight ∪
        (Finset.Icc (-(d + 1)) (d + 2)).image histLeft) →
      πh.real {h} = 0 := by
    intro h hmem
    rcases history_tau1_cases h with hR | hL | hS
    · set x := h.1 (Fin.last 1)
      rcases lt_or_ge x (-(d + 1)) with hlo | hge
      · rw [hR]; simp [Measure.real, hR_le x (le_of_lt hlo)]
      · rcases lt_or_ge (d + 2) x with hhi | hle
        · rw [hR]; simp [Measure.real, hR_gt x hhi]
        · exfalso
          apply hmem
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hge, hle⟩, hR.symm⟩)
    · set x := h.1 (Fin.last 1)
      rcases lt_or_ge x (-(d + 1)) with hlo | hge
      · rw [hL]; simp [Measure.real, hL_lt x hlo]
      · rcases lt_or_ge (d + 2) x with hhi | hle
        · rw [hL]; simp [Measure.real, hL_ge x (le_of_lt hhi)]
        · exfalso
          apply hmem
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hge, hle⟩, hL.symm⟩)
    · rw [hS]
      simp [Measure.real, invariant_tau1_apply_histSame_eq_zero hinv _]
  have hsum_one :
      ∑ h ∈ ((Finset.Icc (-(d + 1)) (d + 2)).image histRight ∪
        (Finset.Icc (-(d + 1)) (d + 2)).image histLeft), πh.real {h} = 1 := by
    have htsum : (∑' h : History 1, πh.real {h}) = 1 := by
      have huniv : πh Set.univ = 1 := measure_univ
      rw [← Measure.sum_smul_dirac πh] at huniv
      rw [Measure.sum_apply _ MeasurableSet.univ] at huniv
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one] at huniv
      change (∑' h : History 1, (πh {h}).toReal) = 1
      rw [← ENNReal.tsum_toReal_eq (fun h => measure_ne_top πh {h}), huniv, ENNReal.toReal_one]
    rw [← htsum, tsum_eq_sum houtside]
  have hc_eq : πh.real {histLeft (-(d + 1))} =
      (stationaryHistoryWeight d (histLeft (-(d + 1))) : ℝ) := by
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨hR0, hR1, hR2, hL0, hL1⟩ := invariant_tau1_ratios_zero hinv
      have hsum_expand :
          ∑ h ∈ ((Finset.Icc (-(0 + 1 : ℤ)) (0 + 2)).image histRight ∪
            (Finset.Icc (-(0 + 1 : ℤ)) (0 + 2)).image histLeft), πh.real {h} =
            πh.real {histRight (-1)} + πh.real {histRight 0} + πh.real {histRight 1} +
              πh.real {histRight 2} + πh.real {histLeft (-1)} + πh.real {histLeft 0} +
              πh.real {histLeft 1} + πh.real {histLeft 2} := by
        have hdisj : Disjoint ((Finset.Icc (-(0 + 1 : ℤ)) (0 + 2)).image histRight)
            ((Finset.Icc (-(0 + 1 : ℤ)) (0 + 2)).image histLeft) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, _, heq⟩
          exact histRight_ne_histLeft x y heq.symm
        have hIcc : (Finset.Icc (-(0 + 1 : ℤ)) (0 + 2)) = {-1, 0, 1, 2} := by decide
        rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => histRight_injective h),
          Finset.sum_image (fun _ _ _ _ h => histLeft_injective h), hIcc,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      have hRm1 : πh.real {histRight (-1)} = 0 := by
        simp [Measure.real, hR_le (-1) (le_refl _)]
      have hL2 : πh.real {histLeft 2} = 0 := by
        simp [Measure.real, hL_ge 2 (le_refl _)]
      rw [hsum_expand, hRm1, hR0, hR1, hR2, hL0, hL1, hL2] at hsum_one
      rw [stationaryHistoryWeight_histLeft_zero]
      norm_num
      linarith
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      obtain ⟨hR_all, hL_all, hRd1, hRd2, hLd, hLd1⟩ := invariant_tau1_ratios_of_pos hdpos hinv
      have hdisj : Disjoint ((Finset.Icc (-(d + 1)) (d + 2)).image histRight)
          ((Finset.Icc (-(d + 1)) (d + 2)).image histLeft) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, _, heq⟩
        exact histRight_ne_histLeft x y heq.symm
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => histRight_injective h),
        Finset.sum_image (fun _ _ _ _ h => histLeft_injective h)] at hsum_one
      have hsumR : ∑ x ∈ Finset.Icc (-(d + 1)) (d + 2), πh.real {histRight x} =
          (2 * (d : ℝ) + 1) * πh.real {histLeft (-(d + 1))} +
            (3 / 4) * πh.real {histLeft (-(d + 1))} := by
        have hsplit1 : Finset.Icc (-(d + 1)) (d + 2) =
            insert (-(d + 1)) (Finset.Icc (-d) (d + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc (-d) (d + 2) =
            insert (d + 2) (insert (d + 1) (Finset.Icc (-d) d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp),
          hsplit2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h0 : πh.real {histRight (-(d + 1))} = 0 := by
          rw [Measure.real, hR_le (-(d + 1)) (le_refl _), ENNReal.toReal_zero]
        have hmid : ∑ x ∈ Finset.Icc (-d) d, πh.real {histRight x} =
            (2 * (d : ℝ) + 1) * πh.real {histLeft (-(d + 1))} := by
          rw [Finset.sum_congr rfl (fun x hx => hR_all x (Finset.mem_Icc.mp hx).1
            (Finset.mem_Icc.mp hx).2), Finset.sum_const, Int.card_Icc]
          have hcard : ((d + 1 - -d).toNat : ℝ) = 2 * (d : ℝ) + 1 := by
            exact_mod_cast (by omega : ((d + 1 - -d).toNat : ℤ) = 2 * d + 1)
          rw [nsmul_eq_mul, hcard]
        rw [h0, hRd2, hRd1, hmid]
        ring
      have hsumL : ∑ x ∈ Finset.Icc (-(d + 1)) (d + 2), πh.real {histLeft x} =
          (2 * (d : ℝ) + 1) * πh.real {histLeft (-(d + 1))} +
            (3 / 4) * πh.real {histLeft (-(d + 1))} := by
        have hsplit : Finset.Icc (-(d + 1)) (d + 2) =
            insert (d + 2) (insert (d + 1) (insert d (Finset.Icc (-(d + 1)) (d - 1)))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp)]
        have hp2 : πh.real {histLeft (d + 2)} = 0 := by
          simp [Measure.real, hL_ge (d + 2) (le_refl _)]
        have hmid : ∑ x ∈ Finset.Icc (-(d + 1)) (d - 1), πh.real {histLeft x} =
            (2 * (d : ℝ) + 1) * πh.real {histLeft (-(d + 1))} := by
          rw [Finset.sum_congr rfl (fun x hx => hL_all x (Finset.mem_Icc.mp hx).1
            (Finset.mem_Icc.mp hx).2), Finset.sum_const, Int.card_Icc]
          have hcard : ((d - 1 + 1 - -(d + 1)).toNat : ℝ) = 2 * (d : ℝ) + 1 := by
            exact_mod_cast (by omega : ((d - 1 + 1 - -(d + 1)).toNat : ℤ) = 2 * d + 1)
          rw [nsmul_eq_mul, hcard]
        rw [hp2, hLd1, hLd, hmid]
        ring
      rw [hsumR, hsumL] at hsum_one
      have hdR : (16 * (d : ℝ) + 14) ≠ 0 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        linarith
      rw [stationaryHistoryWeight_histLeft_of_pos hdpos]
      simp only [le_refl, true_and, show -(d + 1) ≤ d - 1 by omega, ↓reduceIte]
      have hsolve : πh.real {histLeft (-(d + 1))} * ((16 * (d : ℝ) + 14) / 4) = 1 := by
        linarith
      field_simp [hdR] at hsolve ⊢
      linarith
  have hsingle : ∀ h : History 1, πh {h} = stationaryHistoryMeasure d {h} := by
    intro h
    rw [stationaryHistoryMeasure_apply_singleton, ← ENNReal.ofReal_toReal (measure_ne_top πh {h}),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    change πh.real {h} = (stationaryHistoryWeight d h : ℝ)
    rcases history_tau1_cases h with hR | hL | hS
    · rw [hR]
      set x := h.1 (Fin.last 1)
      by_cases hd0 : d = 0
      · subst hd0
        have hc0 : πh.real {histLeft (-1)} = (stationaryHistoryWeight 0 (histLeft (-1)) : ℝ) :=
          hc_eq
        obtain ⟨hR0, hR1, hR2, _, _⟩ := invariant_tau1_ratios_zero hinv
        rw [stationaryHistoryWeight_histRight_zero]
        by_cases hx0 : x = 0
        · rw [hx0, hR0, hc0, stationaryHistoryWeight_histLeft_zero]; simp
        · by_cases hx1 : x = 1
          · rw [hx1, hR1, hc0, stationaryHistoryWeight_histLeft_zero]; norm_num
          · by_cases hx2 : x = 2
            · rw [hx2, hR2, hc0, stationaryHistoryWeight_histLeft_zero]; norm_num
            · simp only [hx0, hx1, hx2, ↓reduceIte]
              by_cases hlo : x ≤ -1
              · simp [Measure.real, hR_le x hlo]
              · simp [Measure.real, hR_gt x (by omega)]
      · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        obtain ⟨hR_all, _, hRd1, hRd2, _, _⟩ := invariant_tau1_ratios_of_pos hdpos hinv
        rw [stationaryHistoryWeight_histRight_of_pos hdpos]
        by_cases hxmid : -d ≤ x ∧ x ≤ d
        · simp only [hxmid, and_self, ↓reduceIte, hR_all x hxmid.1 hxmid.2, hc_eq,
            stationaryHistoryWeight_histLeft_of_pos hdpos, le_refl,
            show -(d + 1) ≤ d - 1 by omega]
        · simp only [hxmid, ↓reduceIte]
          by_cases hxd1 : x = d + 1
          · rw [hxd1]
            simp only [↓reduceIte, hRd1, hc_eq, stationaryHistoryWeight_histLeft_of_pos hdpos,
              le_refl, true_and, show -(d + 1) ≤ d - 1 by omega]
            ring
          · simp only [hxd1, ↓reduceIte]
            by_cases hxd2 : x = d + 2
            · rw [hxd2]
              simp only [↓reduceIte, hRd2, hc_eq, stationaryHistoryWeight_histLeft_of_pos hdpos,
                le_refl, true_and, show -(d + 1) ≤ d - 1 by omega]
              ring
            · simp only [hxd2, ↓reduceIte]
              by_cases hlo : x ≤ -(d + 1)
              · simp [Measure.real, hR_le x hlo]
              · simp [Measure.real, hR_gt x (by omega)]
    · rw [hL]
      set x := h.1 (Fin.last 1)
      by_cases hd0 : d = 0
      · subst hd0
        have hc0 : πh.real {histLeft (-1)} = (stationaryHistoryWeight 0 (histLeft (-1)) : ℝ) :=
          hc_eq
        obtain ⟨_, _, _, hL0, hL1⟩ := invariant_tau1_ratios_zero hinv
        rw [stationaryHistoryWeight_histLeft_zero]
        by_cases hxm1 : x = -1
        · rw [hxm1, hc0, stationaryHistoryWeight_histLeft_zero]
        · by_cases hx0 : x = 0
          · rw [hx0, hL0, hc0, stationaryHistoryWeight_histLeft_zero]; norm_num
          · by_cases hx1 : x = 1
            · rw [hx1, hL1, hc0, stationaryHistoryWeight_histLeft_zero]; norm_num
            · simp only [hxm1, hx0, hx1, ↓reduceIte]
              by_cases hlo : x < -1
              · simp [Measure.real, hL_lt x hlo]
              · simp [Measure.real, hL_ge x (by omega)]
      · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        obtain ⟨_, hL_all, _, _, hLd, hLd1⟩ := invariant_tau1_ratios_of_pos hdpos hinv
        rw [stationaryHistoryWeight_histLeft_of_pos hdpos]
        by_cases hxmid : -(d + 1) ≤ x ∧ x ≤ d - 1
        · simp only [hxmid, and_self, ↓reduceIte, hL_all x hxmid.1 hxmid.2, hc_eq,
            stationaryHistoryWeight_histLeft_of_pos hdpos, le_refl,
            show -(d + 1) ≤ d - 1 by omega]
        · simp only [hxmid, ↓reduceIte]
          by_cases hxd : x = d
          · rw [hxd]
            simp only [↓reduceIte, hLd, hc_eq, stationaryHistoryWeight_histLeft_of_pos hdpos,
              le_refl, true_and, show -(d + 1) ≤ d - 1 by omega]
            ring
          · simp only [hxd, ↓reduceIte]
            by_cases hxd1 : x = d + 1
            · rw [hxd1]
              simp only [↓reduceIte, hLd1, hc_eq, stationaryHistoryWeight_histLeft_of_pos hdpos,
                le_refl, true_and, show -(d + 1) ≤ d - 1 by omega]
              ring
            · simp only [hxd1, ↓reduceIte]
              by_cases hlo : x < -(d + 1)
              · simp [Measure.real, hL_lt x hlo]
              · simp [Measure.real, hL_ge x (by omega)]
    · rw [hS, stationaryHistoryWeight_histSame]
      simp [Measure.real, invariant_tau1_apply_histSame_eq_zero hinv _]
  rw [← Measure.sum_smul_dirac πh, ← Measure.sum_smul_dirac (stationaryHistoryMeasure d)]
  congr 1
  funext h
  rw [hsingle h]

/-- Global uniqueness of the stationary distribution `π^h` for `τ = 1`: for every `d : ℤ`,
`stationaryHistoryMeasure d` is the unique invariant probability measure of `stepHistoryKernel d 1`
on `History 1`. -/
theorem stationaryHistoryMeasure_unique (d : ℤ) {πh : Measure (History 1)}
    [IsProbabilityMeasure πh] (hinv : (stepHistoryKernel d 1).Invariant πh) :
    πh = stationaryHistoryMeasure d := by
  by_cases hd : 0 ≤ d
  · exact stationaryHistoryMeasure_unique_of_nonneg hd hinv
  · have hdpos : 0 ≤ -d - 1 := by omega
    have hinv_ref : (stepHistoryKernel (-d - 1) 1).Invariant (πh.map negHistory) :=
      stepHistoryKernel_invariant_map_negHistory hinv
    have hprob_ref : IsProbabilityMeasure (πh.map negHistory) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have heq := stationaryHistoryMeasure_unique_of_nonneg hdpos hinv_ref
    have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hdpos
    have hrel : -(-d - 1) - 1 = d := by ring
    rw [hrel] at hmap
    rw [← hmap, ← heq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hid : (negHistory (τ := 1)) ∘ negHistory = id := funext negHistory_negHistory
    rw [hid, Measure.map_id]

end Papers.arxiv_2104_05342
