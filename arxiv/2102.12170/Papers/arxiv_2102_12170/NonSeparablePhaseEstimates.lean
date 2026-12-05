module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Source version: arXiv:2102.12170v1
   (https://arxiv.org/abs/2102.12170v1). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_12170.NonSeparableRigidUnitary

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Dyadic Phase Estimates and Block Drift Vectors on $K_0$

This module develops the quantitative exponential-sum estimates and dyadic $L^2([0, 1))$ drift
vectors for the rigid unitary operator $A_0 = \mathrm{rigidUnitaryOp}$ used in the non-separable
counterexample to Theorem 4.4 (`main.tex` L671–710; see `NonSeparableCounterexample.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section DyadicIntervalsAndPhase

/-- Dyadic interval $I_m = [2^{-(m+1)}, 2^{-m}) \subseteq [0, 1)$. -/
noncomputable def dyadicInterval (m : ℕ) : Set ℝ :=
  Set.Ico ((1 / 2 : ℝ) ^ (m + 1)) ((1 / 2 : ℝ) ^ m)

lemma measurableSet_dyadicInterval (m : ℕ) : MeasurableSet (dyadicInterval m) :=
  measurableSet_Ico

lemma dyadicInterval_subset_Ico (m : ℕ) : dyadicInterval m ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma dyadicInterval_pairwiseDisjoint :
    Pairwise fun a b ↦ Disjoint (dyadicInterval a) (dyadicInterval b) := by
  intro a b hab
  wlog hlt : a < b generalizing a b
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    exact (this hab.symm hba).symm
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [hxa.1, hxb.2]

private lemma exists_mem_dyadicInterval_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ m : ℕ, x ∈ dyadicInterval m := by
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ x := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx0
    refine ⟨N, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div, one_div, inv_pow]
      have hlt : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (N + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
      exact inv_anti₀ (by positivity) hlt
    exact hpow.trans hN.le
  classical
  let m := Nat.find hex
  have hm_lo : (1 / 2 : ℝ) ^ (m + 1) ≤ x := Nat.find_spec hex
  have hm_hi : x < (1 / 2 : ℝ) ^ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simpa [hm0] using hx1
    · have hnot : ¬ (1 / 2 : ℝ) ^ (m - 1 + 1) ≤ x :=
        Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one)
      rw [Nat.sub_add_cancel hmpos] at hnot
      exact lt_of_not_ge hnot
  exact ⟨m, hm_lo, hm_hi⟩

lemma k0Measure_compl_iUnion_dyadicInterval :
    k0Measure (⋃ m : ℕ, dyadicInterval m)ᶜ = 0 := by
  have hm : MeasurableSet (⋃ m : ℕ, dyadicInterval m)ᶜ :=
    (MeasurableSet.iUnion fun m ↦ measurableSet_dyadicInterval m).compl
  rw [Measure.restrict_apply hm]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))
  rcases hx with ⟨hx_compl, hx0, hx1⟩
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
  obtain ⟨m, hm'⟩ := exists_mem_dyadicInterval_of_pos_lt_one hpos hx1
  exact hx_compl (Set.mem_iUnion.mpr ⟨m, hm'⟩)

lemma k0Measure_dyadicInterval (m : ℕ) :
    k0Measure (dyadicInterval m) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
  rw [Measure.restrict_apply (measurableSet_dyadicInterval m),
    Set.inter_eq_left.mpr (dyadicInterval_subset_Ico m), dyadicInterval, Real.volume_Ico]
  congr 1
  rw [pow_succ']
  ring

private lemma dyadicBit_lt_of_mem_dyadicInterval {j m : ℕ} (hjm : j < m) {x : ℝ}
    (hx : x ∈ dyadicInterval m) : dyadicBit j x = 0 := by
  have h0 : 0 ≤ (2 : ℝ) ^ (j + 1) * x := mul_nonneg (by positivity) (le_trans (by positivity) hx.1)
  have h1 : (2 : ℝ) ^ (j + 1) * x < 1 := by
    have hmul : (2 : ℝ) ^ (j + 1) * x < (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ m :=
      mul_lt_mul_of_pos_left hx.2 (by positivity)
    have hpow : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ m ≤ 1 := by
      have hm_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ m
          ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    exact hmul.trans_le hpow
  have hflo : Int.floor ((2 : ℝ) ^ (j + 1) * x) = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  rw [dyadicBit_def, hflo]
  simp

private lemma dyadicBit_eq_of_mem_dyadicInterval {m : ℕ} {x : ℝ}
    (hx : x ∈ dyadicInterval m) : dyadicBit m x = 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * x := by
    have heq : (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := heq.symm
      _ ≤ (2 : ℝ) ^ (m + 1) * x := mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have h2 : (2 : ℝ) ^ (m + 1) * x < (2 : ℝ) := by
    have heq : (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ m = 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    calc (2 : ℝ) ^ (m + 1) * x < (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ m :=
          mul_lt_mul_of_pos_left hx.2 (by positivity)
      _ = 2 := heq
  have hflo : Int.floor ((2 : ℝ) ^ (m + 1) * x) = 1 := by
    refine le_antisymm ?_ (Int.le_floor.mpr (by simpa using h1))
    have : Int.floor ((2 : ℝ) ^ (m + 1) * x) < 2 := Int.floor_lt.mpr (by simpa using h2)
    omega
  rw [dyadicBit_def, hflo]
  simp

private lemma summable_cantorDenom_tail_ratio (s : ℕ) :
    Summable fun r : ℕ ↦ (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (cantorDenom_ratio_le s) ?_
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).comp_injective
    fun a b h ↦ by omega

private lemma tsum_cantorDenom_tail_ratio_le (s : ℕ) :
    (∑' r : ℕ, (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ)) ≤
      (1 / 2 : ℝ) ^ (s + 13) * (4 / 3 : ℝ) := by
  have hterm : ∀ r : ℕ, (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ) ≤
      (1 / 2 : ℝ) ^ (s + 13) * (1 / 4 : ℝ) ^ r := by
    intro r
    have hpos_s : (0 : ℝ) < (cantorDenom s : ℝ) := by exact_mod_cast cantorDenom_pos s
    have hpos_s1 : (0 : ℝ) < (cantorDenom (s + 1) : ℝ) := by exact_mod_cast cantorDenom_pos (s + 1)
    have h_s1 : (cantorDenom s : ℝ) / (cantorDenom (s + 1) : ℝ) = (1 / 2 : ℝ) ^ (s + 13) := by
      rw [cantorDenom_succ]; push_cast
      rw [div_mul_cancel_right₀ hpos_s.ne', one_div, inv_pow]
    rcases r with _ | r
    · simp only [add_zero, pow_zero, mul_one, h_s1, le_rfl]
    · have heq : (cantorDenom s : ℝ) / (cantorDenom (s + 1 + (r + 1)) : ℝ) =
          ((cantorDenom s : ℝ) / (cantorDenom (s + 1) : ℝ)) *
            ((cantorDenom (s + 1) : ℝ) / (cantorDenom (s + 1 + 1 + r) : ℝ)) := by
        rw [show s + 1 + (r + 1) = s + 1 + 1 + r by omega]
        field_simp [hpos_s1.ne']
      rw [heq, h_s1]
      exact mul_le_mul_of_nonneg_left (cantorDenom_ratio_le (s + 1) r) (by positivity)
  have hs_dom : Summable fun r : ℕ ↦ (1 / 2 : ℝ) ^ (s + 13) * (1 / 4 : ℝ) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' r : ℕ, (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ)
      ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (s + 13) * (1 / 4 : ℝ) ^ r :=
        (summable_cantorDenom_tail_ratio s).tsum_le_tsum hterm hs_dom
    _ = (1 / 2 : ℝ) ^ (s + 13) * ∑' r : ℕ, (1 / 4 : ℝ) ^ r := tsum_mul_left
    _ = (1 / 2 : ℝ) ^ (s + 13) * (4 / 3 : ℝ) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma cantorAngle_mem_dyadicInterval_bounds {m : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval m) :
    2 * Real.pi / (cantorDenom m : ℝ) ≤ cantorAngle x ∧
      cantorAngle x ≤ 3 * Real.pi / (cantorDenom m : ℝ) := by
  rw [cantorAngle_def]
  have hsplit := (summable_dyadicBit_div_cantorDenom x).sum_add_tsum_nat_add (m + 1)
  have hpref : (∑ j ∈ Finset.range (m + 1), dyadicBit j x / (cantorDenom j : ℝ)) =
      1 / (cantorDenom m : ℝ) := by
    rw [Finset.sum_range_succ, dyadicBit_eq_of_mem_dyadicInterval hx]
    have h0 : ∑ j ∈ Finset.range m, dyadicBit j x / (cantorDenom j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [dyadicBit_lt_of_mem_dyadicInterval (Finset.mem_range.mp hj) hx, zero_div]
    rw [h0, zero_add]
  have heq : (∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ)) =
      1 / (cantorDenom m : ℝ) +
        ∑' r : ℕ, dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ) := by
    rw [← hsplit, hpref]
  have htail_nonneg :
      0 ≤ ∑' r : ℕ, dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ) :=
    tsum_nonneg fun r ↦ div_nonneg (dyadicBit_nonneg _ x) (by positivity)
  have hpos_m : (0 : ℝ) < (cantorDenom m : ℝ) := by exact_mod_cast cantorDenom_pos m
  have htail_le :
      (∑' r : ℕ, dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ)) ≤
        (1 / 2 : ℝ) / (cantorDenom m : ℝ) := by
    have hs_z : Summable fun r : ℕ ↦
        dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ) :=
      (summable_nat_add_iff (m + 1)).mpr (summable_dyadicBit_div_cantorDenom x)
    have hs_r : Summable fun r : ℕ ↦
        ((cantorDenom m : ℝ) / (cantorDenom (m + 1 + r) : ℝ)) * (1 / (cantorDenom m : ℝ)) :=
      (summable_cantorDenom_tail_ratio m).mul_right _
    have hterm : ∀ r : ℕ, dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ) ≤
        ((cantorDenom m : ℝ) / (cantorDenom (m + 1 + r) : ℝ)) * (1 / (cantorDenom m : ℝ)) := by
      intro r
      have h1 : dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ) ≤
          1 / (cantorDenom (m + 1 + r) : ℝ) := by
        rw [add_comm r (m + 1)]
        exact div_le_div_of_nonneg_right (dyadicBit_le_one _ x) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hpos_m.ne']
    calc ∑' r : ℕ, dyadicBit (r + (m + 1)) x / (cantorDenom (r + (m + 1)) : ℝ)
        ≤ ∑' r : ℕ, ((cantorDenom m : ℝ) / (cantorDenom (m + 1 + r) : ℝ)) *
            (1 / (cantorDenom m : ℝ)) := hs_z.tsum_le_tsum hterm hs_r
      _ = (∑' r : ℕ, (cantorDenom m : ℝ) / (cantorDenom (m + 1 + r) : ℝ)) *
            (1 / (cantorDenom m : ℝ)) := tsum_mul_right
      _ ≤ ((1 / 2 : ℝ) ^ (m + 13) * (4 / 3 : ℝ)) * (1 / (cantorDenom m : ℝ)) :=
          mul_le_mul_of_nonneg_right (tsum_cantorDenom_tail_ratio_le m) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 / (cantorDenom m : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hpow : (1 / 2 : ℝ) ^ (m + 13) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          nlinarith [show (1 / 2 : ℝ) ^ 2 * (4 / 3 : ℝ) = 1 / 3 by norm_num]
      _ = (1 / 2 : ℝ) / (cantorDenom m : ℝ) := by ring
  rw [heq]
  constructor
  · have hpi := Real.pi_pos
    calc 2 * Real.pi / (cantorDenom m : ℝ) = 2 * Real.pi * (1 / (cantorDenom m : ℝ)) := by ring
      _ ≤ 2 * Real.pi * (1 / (cantorDenom m : ℝ) + _) := by nlinarith
  · have hpi := Real.pi_pos
    calc 2 * Real.pi * (1 / (cantorDenom m : ℝ) + _)
        ≤ 2 * Real.pi * (1 / (cantorDenom m : ℝ) + (1 / 2 : ℝ) / (cantorDenom m : ℝ)) := by
          nlinarith
      _ = 3 * Real.pi / (cantorDenom m : ℝ) := by ring

lemma phaseSum_re_ge_of_mem_dyadicInterval {m n : ℕ} (hn : 12 * n ≤ cantorDenom m) {x : ℝ}
    (hx : x ∈ dyadicInterval m) :
    (n : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range n, cantorPhase x ^ j‖ := by
  have hre_ge : (n : ℝ) / 2 ≤ (∑ j ∈ Finset.range n, cantorPhase x ^ j).re := by
    rw [Complex.re_sum]
    have hconst : (n : ℝ) / 2 = ∑ _ ∈ Finset.range n, (1 / 2 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hexp : cantorPhase x ^ j =
        Complex.exp ((((j : ℝ) * cantorAngle x : ℝ) : ℂ) * Complex.I) := by
      rw [cantorPhase_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
    have h0 : 0 ≤ (j : ℝ) * cantorAngle x := mul_nonneg (Nat.cast_nonneg _) (cantorAngle_nonneg x)
    have hangle := (cantorAngle_mem_dyadicInterval_bounds hx).2
    have hpos_m : (0 : ℝ) < (cantorDenom m : ℝ) := by exact_mod_cast cantorDenom_pos m
    have hle_pi3 : (j : ℝ) * cantorAngle x ≤ Real.pi / 3 := by
      have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_lt.le
      have hn_le : (12 : ℝ) * (n : ℝ) ≤ (cantorDenom m : ℝ) := by exact_mod_cast hn
      calc (j : ℝ) * cantorAngle x ≤ (n : ℝ) * (3 * Real.pi / (cantorDenom m : ℝ)) :=
            mul_le_mul hjn hangle (cantorAngle_nonneg x) (Nat.cast_nonneg _)
        _ = (3 * (n : ℝ) / (cantorDenom m : ℝ)) * Real.pi := by ring
        _ ≤ (1 / 4 : ℝ) * Real.pi := by
            refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
            rw [div_le_div_iff₀ hpos_m (by norm_num)]
            linarith
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos ((j : ℝ) * cantorAngle x) :=
          Real.cos_le_cos_of_nonneg_of_le_pi h0 hpi hle_pi3
  exact hre_ge.trans (Complex.re_le_norm _)

lemma cantorPhase_pow_cantorDenom_sub_one_norm_le (x : ℝ) (s : ℕ) :
    ‖cantorPhase x ^ cantorDenom s - 1‖ ≤ (1 / 2 : ℝ) ^ (s + 9) := by
  let K : ℕ := ∑ j ∈ Finset.range (s + 1),
    if Int.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1 then cantorDenom s / cantorDenom j else 0
  let δ : ℝ := 2 * Real.pi * (cantorDenom s : ℝ) *
    ∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ)
  have hsplit := (summable_dyadicBit_div_cantorDenom x).sum_add_tsum_nat_add (s + 1)
  have hmulK : (cantorDenom s : ℝ) *
      (∑ j ∈ Finset.range (s + 1), dyadicBit j x / (cantorDenom j : ℝ)) = (K : ℝ) := by
    rw [Finset.mul_sum]
    push_cast [K]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjdvd : cantorDenom j ∣ cantorDenom s :=
      cantorDenom_dvd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hpos_j : (0 : ℝ) < (cantorDenom j : ℝ) := by exact_mod_cast cantorDenom_pos j
    have hcast : ((cantorDenom s / cantorDenom j : ℕ) : ℝ) =
        (cantorDenom s : ℝ) / (cantorDenom j : ℝ) := by
      rw [Nat.cast_div hjdvd hpos_j.ne']
    rw [dyadicBit_def]
    split_ifs
    · rw [mul_one_div, hcast]
    · simp
  have hangle : (cantorDenom s : ℝ) * cantorAngle x = (K : ℝ) * (2 * Real.pi) + δ := by
    rw [cantorAngle_def]
    calc (cantorDenom s : ℝ) *
          (2 * Real.pi * ∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ))
        = 2 * Real.pi * ((cantorDenom s : ℝ) *
            ((∑ j ∈ Finset.range (s + 1), dyadicBit j x / (cantorDenom j : ℝ)) +
              ∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ))) := by
            rw [hsplit]; ring
      _ = 2 * Real.pi * (K : ℝ) +
            2 * Real.pi * (cantorDenom s : ℝ) *
              ∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ) := by
            rw [mul_add, hmulK]; ring
      _ = (K : ℝ) * (2 * Real.pi) + δ := by dsimp [δ]; ring
  have hexp : cantorPhase x ^ cantorDenom s = Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [cantorPhase_def, ← Complex.exp_nat_mul]
    have harg : (cantorDenom s : ℂ) * ((cantorAngle x : ℂ) * Complex.I) =
        (K : ℂ) * (2 * ↑Real.pi * Complex.I) + Complex.I * (δ : ℂ) := by
      calc (cantorDenom s : ℂ) * ((cantorAngle x : ℂ) * Complex.I)
          = (((cantorDenom s : ℝ) * cantorAngle x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (((K : ℝ) * (2 * Real.pi) + δ : ℝ) : ℂ) * Complex.I := by rw [hangle]
        _ = (K : ℂ) * (2 * ↑Real.pi * Complex.I) + Complex.I * (δ : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    refine mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) ?_
    exact tsum_nonneg fun r ↦ div_nonneg (dyadicBit_nonneg _ x) (by positivity)
  have hδ_le : δ ≤ (1 / 2 : ℝ) ^ (s + 9) := by
    have hs_z : Summable fun r : ℕ ↦
        dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ) :=
      (summable_nat_add_iff (s + 1)).mpr (summable_dyadicBit_div_cantorDenom x)
    have htail_le : (cantorDenom s : ℝ) *
        (∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ)) ≤
          (1 / 2 : ℝ) ^ (s + 13) * (4 / 3 : ℝ) := by
      have hterm : ∀ r : ℕ,
          (cantorDenom s : ℝ) *
              (dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ)) ≤
            (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ) := fun r ↦ by
        rw [add_comm r (s + 1), mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Nat.cast_nonneg _) (dyadicBit_le_one _ x)) (by positivity)
      calc (cantorDenom s : ℝ) *
              (∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ))
          = ∑' r : ℕ, (cantorDenom s : ℝ) *
              (dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ)) := tsum_mul_left.symm
        _ ≤ ∑' r : ℕ, (cantorDenom s : ℝ) / (cantorDenom (s + 1 + r) : ℝ) :=
            (hs_z.mul_left _).tsum_le_tsum hterm (summable_cantorDenom_tail_ratio s)
        _ ≤ (1 / 2 : ℝ) ^ (s + 13) * (4 / 3 : ℝ) := tsum_cantorDenom_tail_ratio_le s
    have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hpow_eq : (16 : ℝ) * (1 / 2 : ℝ) ^ (s + 13) = (1 / 2 : ℝ) ^ (s + 9) := by
      rw [show s + 13 = (s + 9) + 4 by omega, pow_add]
      have h16 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
      rw [h16]; ring
    calc δ = 2 * Real.pi * ((cantorDenom s : ℝ) *
              ∑' r : ℕ, dyadicBit (r + (s + 1)) x / (cantorDenom (r + (s + 1)) : ℝ)) := by
            dsimp [δ]; ring
      _ ≤ 8 * ((1 / 2 : ℝ) ^ (s + 13) * (4 / 3 : ℝ)) :=
          mul_le_mul hpi4 htail_le (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun r ↦
            div_nonneg (dyadicBit_nonneg _ x) (by positivity))) (by norm_num)
      _ ≤ 16 * (1 / 2 : ℝ) ^ (s + 13) := by
          have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 13) := by positivity
          linarith
      _ = (1 / 2 : ℝ) ^ (s + 9) := hpow_eq
  rw [hexp]
  calc ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ≤ ‖δ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = δ := Real.norm_of_nonneg hδ0
    _ ≤ (1 / 2 : ℝ) ^ (s + 9) := hδ_le

lemma phaseSum_norm_le_of_mem_dyadicInterval {m N s : ℕ} (hmN : m ≤ N) {x : ℝ}
    (hx : x ∈ dyadicInterval m) :
    ‖∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j‖ ≤
      (cantorDenom N : ℝ) / (2 : ℝ) ^ (s + 11) := by
  have hθ := cantorAngle_mem_dyadicInterval_bounds hx
  have hpos_m : (0 : ℝ) < (cantorDenom m : ℝ) := by exact_mod_cast cantorDenom_pos m
  have hθ_lo : 2 * Real.pi / (cantorDenom m : ℝ) ≤ cantorAngle x := hθ.1
  have hθ_hi : cantorAngle x ≤ Real.pi / 2 := by
    have h4096 : (4096 : ℝ) ≤ (cantorDenom m : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 4096 ≤ 2 ^ 12) (cantorDenom_ge_two_pow_twelve m)
    have h3 : 3 * Real.pi / (cantorDenom m : ℝ) ≤ 3 * Real.pi / 4096 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h4096
    linarith [hθ.2, Real.pi_pos]
  have hsin_le : 4 / (cantorDenom m : ℝ) ≤ ‖cantorPhase x - 1‖ := by
    have h1 : 2 / Real.pi * cantorAngle x ≤ Real.sin (cantorAngle x) :=
      Real.mul_le_sin (cantorAngle_nonneg x) hθ_hi
    have h2 : 4 / (cantorDenom m : ℝ) ≤ 2 / Real.pi * cantorAngle x := by
      have heq : 4 / (cantorDenom m : ℝ) = (2 / Real.pi) * (2 * Real.pi / (cantorDenom m : ℝ)) := by
        field_simp [Real.pi_ne_zero]; norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_left hθ_lo (by positivity)
    have him : (cantorPhase x - 1).im = Real.sin (cantorAngle x) := by
      rw [cantorPhase_def, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have habs : |Real.sin (cantorAngle x)| ≤ ‖cantorPhase x - 1‖ := by
      rw [← him]
      exact Complex.abs_im_le_norm _
    exact (h2.trans h1).trans ((le_abs_self _).trans habs)
  have hgeom : (cantorPhase x - 1) * (∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j) =
      cantorPhase x ^ cantorDenom s - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (cantorPhase x) (cantorDenom s)
  have hnorm_prod : ‖cantorPhase x - 1‖ *
      ‖∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j‖ ≤ (1 / 2 : ℝ) ^ (s + 9) := by
    rw [← norm_mul, hgeom]
    exact cantorPhase_pow_cantorDenom_sub_one_norm_le x s
  have hdiv_le : ‖∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j‖ ≤
      (1 / 2 : ℝ) ^ (s + 9) / (4 / (cantorDenom m : ℝ)) := by
    have hmul_le : (4 / (cantorDenom m : ℝ)) *
        ‖∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j‖ ≤ (1 / 2 : ℝ) ^ (s + 9) :=
      (mul_le_mul_of_nonneg_right hsin_le (norm_nonneg _)).trans hnorm_prod
    rwa [le_div_iff₀' (by positivity : (0 : ℝ) < 4 / (cantorDenom m : ℝ))]
  have hdm_dn : (cantorDenom m : ℝ) ≤ (cantorDenom N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (cantorDenom_pos N) (cantorDenom_dvd hmN)
  calc ‖∑ j ∈ Finset.range (cantorDenom s), cantorPhase x ^ j‖
      ≤ (1 / 2 : ℝ) ^ (s + 9) / (4 / (cantorDenom m : ℝ)) := hdiv_le
    _ = (cantorDenom m : ℝ) * ((1 / 2 : ℝ) ^ (s + 9) * (1 / 2 : ℝ) ^ 2) := by
        field_simp [hpos_m.ne']; norm_num
    _ = (cantorDenom m : ℝ) * (1 / 2 : ℝ) ^ (s + 11) := by rw [← pow_add]
    _ = (cantorDenom m : ℝ) / (2 : ℝ) ^ (s + 11) := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ (cantorDenom N : ℝ) / (2 : ℝ) ^ (s + 11) :=
        div_le_div_of_nonneg_right hdm_dn (by positivity)

lemma norm_rigidUnitaryOp_pow_cantorDenom_sub_self_le (h : K0Space) (s : ℕ) :
    ‖(rigidUnitaryOp ^ cantorDenom s) h - h‖ ≤ (1 / 2 : ℝ) ^ (s + 9) * ‖h‖ := by
  have hae : ((((rigidUnitaryOp ^ cantorDenom s) h - h : K0Space) : ℝ → ℂ)) =ᵐ[k0Measure]
      fun x ↦ (cantorPhase x ^ cantorDenom s - 1) * h x := by
    have h1 := rigidUnitaryOp_pow_ae (cantorDenom s) h
    have h2 := MeasureTheory.Lp.coeFn_sub ((rigidUnitaryOp ^ cantorDenom s) h) h
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1]
    ring
  have hbound : ∀ᵐ x ∂k0Measure,
      ‖(((rigidUnitaryOp ^ cantorDenom s) h - h : K0Space) : ℝ → ℂ) x‖ ≤
        (1 / 2 : ℝ) ^ (s + 9) * ‖h x‖ := by
    filter_upwards [hae] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (cantorPhase_pow_cantorDenom_sub_one_norm_le x s)
      (norm_nonneg _)
  have hsm : eLpNorm (fun x ↦ (1 / 2 : ℝ) ^ (s + 9) * ‖h x‖) 2 k0Measure =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (s + 9)) * eLpNorm (h : ℝ → ℂ) 2 k0Measure := by
    have hsm0 : eLpNorm (fun x ↦ (1 / 2 : ℝ) ^ (s + 9) * ‖h x‖) 2 k0Measure =
        ‖((1 / 2 : ℝ) ^ (s + 9) : ℝ)‖ₑ * eLpNorm (fun x ↦ ‖h x‖) 2 k0Measure := by
      simpa [Pi.smul_def, smul_eq_mul] using
        eLpNorm_const_smul ((1 / 2 : ℝ) ^ (s + 9)) (fun x ↦ ‖h x‖) 2 k0Measure
    have hnorm : eLpNorm (fun x ↦ ‖h x‖) 2 k0Measure = eLpNorm (h : ℝ → ℂ) 2 k0Measure :=
      eLpNorm_norm (h : ℝ → ℂ) (MeasureTheory.Lp.memLp h).aestronglyMeasurable
    rw [← Real.eNorm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 9)), ← hnorm, hsm0]
  have hel : eLpNorm (((rigidUnitaryOp ^ cantorDenom s) h - h : K0Space) : ℝ → ℂ) 2 k0Measure ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (s + 9)) * eLpNorm (h : ℝ → ℂ) 2 k0Measure :=
    (eLpNorm_mono_ae_real ((MeasureTheory.Lp.memLp _).aestronglyMeasurable) hbound).trans_eq hsm
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  have hfin : eLpNorm (h : ℝ → ℂ) 2 k0Measure ≠ ⊤ := (MeasureTheory.Lp.memLp h).eLpNorm_lt_top.ne
  calc (eLpNorm (((rigidUnitaryOp ^ cantorDenom s) h - h : K0Space) : ℝ → ℂ) 2 k0Measure).toReal
      ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (s + 9)) * eLpNorm (h : ℝ → ℂ) 2 k0Measure).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hel
    _ = (1 / 2 : ℝ) ^ (s + 9) * (eLpNorm (h : ℝ → ℂ) 2 k0Measure).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end DyadicIntervalsAndPhase

end Papers.arxiv_2102_12170
