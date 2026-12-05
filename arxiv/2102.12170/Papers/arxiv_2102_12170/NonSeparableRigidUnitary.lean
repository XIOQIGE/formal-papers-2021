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
public import Papers.arxiv_2102_12170.AdjointSpectrum

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Rigid Unitary Multiplication Operator with Empty Adjoint Point Spectrum

This module constructs the rigid unitary operator $A_0$ on $K_0 = L^2([0, 1), \mathrm{vol})$
used in the non-separable counterexample to Theorem 4.4 (`main.tex` L671–710; see
`NonSeparableCounterexample.lean`):

- `cantorDenom`: super-exponentially growing denominators $D_m$ with $D_m \mid D_{m'}$ for
  $m \le m'$.
- `cantorAngle`, `cantorPhase`: lacunary binary-digit angle $\theta : \mathbb{R} \to \mathbb{R}$
  and unimodular phase $z(x) = e^{i \theta(x)}$, strictly injective on $[0, 1)$.
- `K0Space`, `rigidUnitaryOp`: multiplication by $z$ on $L^2([0, 1), \mathrm{vol})$, proved
  isometric with empty adjoint point spectrum (`rigidUnitaryOp_adjointPointSpectrum_empty`).
- `dyadicInterval`, `phaseSum_norm_lt_on_head`, `phaseSum_re_ge_on_tail`: exact head-cancellation
  and tail lower bounds for $\sum_{j=0}^{n-1} z(x)^j$ on dyadic intervals $I_m = [2^{-(m+1)},
  2^{-m})$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_12170

section CantorDenomAndPhase

/-- Super-exponentially growing denominator sequence $D_0 = 2^{12}$, $D_{j+1} = 2^{j+13} D_j$. -/
def cantorDenom : ℕ → ℕ
  | 0 => 2 ^ 12
  | j + 1 => 2 ^ (j + 13) * cantorDenom j

lemma cantorDenom_zero : cantorDenom 0 = 4096 := by
  dsimp [cantorDenom]

lemma cantorDenom_pos (j : ℕ) : 0 < cantorDenom j := by
  induction j with
  | zero => rw [cantorDenom_zero]; norm_num
  | succ j ih => dsimp [cantorDenom]; positivity

lemma cantorDenom_dvd {a b : ℕ} (hab : a ≤ b) : cantorDenom a ∣ cantorDenom b := by
  induction hab with
  | refl => exact dvd_rfl
  | @step m _ ih => exact ih.trans (dvd_mul_left _ _)

lemma cantorDenom_ge_two_pow_twelve (j : ℕ) : 2 ^ 12 ≤ cantorDenom j := by
  induction j with
  | zero => dsimp [cantorDenom]; norm_num
  | succ j ih =>
    dsimp [cantorDenom]
    have h1 : 1 ≤ 2 ^ (j + 13) := Nat.one_le_two_pow
    nlinarith

lemma cantorDenom_succ (j : ℕ) : cantorDenom (j + 1) = 2 ^ (j + 13) * cantorDenom j := by
  dsimp [cantorDenom]

lemma cantorDenom_ratio_le (k r : ℕ) :
    (cantorDenom k : ℝ) / (cantorDenom (k + 1 + r) : ℝ) ≤ (1 / 4 : ℝ) ^ (r + 1) := by
  induction r with
  | zero =>
    have hpos : (0 : ℝ) < (cantorDenom k : ℝ) := by exact_mod_cast cantorDenom_pos k
    have heq : (cantorDenom (k + 1 + 0) : ℝ) = (2 : ℝ) ^ (k + 13) * (cantorDenom k : ℝ) := by
      rw [add_zero, cantorDenom_succ]; push_cast; ring
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 13) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 13) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [heq, div_mul_cancel_right₀ hpos.ne', zero_add, pow_one, one_div]
    exact inv_anti₀ (by norm_num) h4
  | succ r ih =>
    have hpos_j : (0 : ℝ) < (cantorDenom (k + 1 + r) : ℝ) := by
      exact_mod_cast cantorDenom_pos (k + 1 + r)
    have heq : (cantorDenom (k + 1 + (r + 1)) : ℝ) =
        (2 : ℝ) ^ (k + 1 + r + 13) * (cantorDenom (k + 1 + r) : ℝ) := by
      rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega, cantorDenom_succ]; push_cast; ring
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + r + 13) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 1 + r + 13) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc (cantorDenom k : ℝ) / (cantorDenom (k + 1 + (r + 1)) : ℝ)
        = ((cantorDenom k : ℝ) / (cantorDenom (k + 1 + r) : ℝ)) *
            ((2 : ℝ) ^ (k + 1 + r + 13))⁻¹ := by
          rw [heq]; field_simp [hpos_j.ne']
      _ ≤ (1 / 4 : ℝ) ^ (r + 1) * (1 / 4 : ℝ) := by
          refine mul_le_mul ih ?_ (by positivity) (by positivity)
          rw [one_div]; exact inv_anti₀ (by norm_num) h4
      _ = (1 / 4 : ℝ) ^ (r + 1 + 1) := by rw [← pow_succ]

lemma cantorDenom_ge_pow_sq (j : ℕ) :
    (2 : ℝ) ^ (j * (j + 1) / 2 + 12 * (j + 1)) ≤ (cantorDenom j : ℝ) := by
  induction j with
  | zero => dsimp [cantorDenom]; norm_num
  | succ j ih =>
    have heq : (cantorDenom (j + 1) : ℝ) = (2 : ℝ) ^ (j + 13) * (cantorDenom j : ℝ) := by
      dsimp [cantorDenom]; push_cast; ring
    have hexp : (j + 1) * (j + 2) / 2 + 12 * (j + 2) =
        (j + 13) + (j * (j + 1) / 2 + 12 * (j + 1)) := by
      have h1 : (j + 1) * (j + 2) = 2 * (j + 1) + j * (j + 1) := by ring
      omega
    rw [heq, hexp, pow_add]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

/-- Binary digit `dyadicBit j x ∈ {0, 1}` given by `⌊2^{j+1} x⌋ mod 2`. -/
noncomputable def dyadicBit (j : ℕ) (x : ℝ) : ℝ :=
  if Int.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1 then 1 else 0

lemma dyadicBit_def (j : ℕ) (x : ℝ) :
    dyadicBit j x = if Int.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1 then 1 else 0 := by
  dsimp [dyadicBit]

lemma dyadicBit_mem (j : ℕ) (x : ℝ) : dyadicBit j x = 0 ∨ dyadicBit j x = 1 := by
  dsimp [dyadicBit]; split_ifs <;> simp

lemma dyadicBit_nonneg (j : ℕ) (x : ℝ) : 0 ≤ dyadicBit j x := by
  rcases dyadicBit_mem j x with h | h <;> simp [h]

lemma dyadicBit_le_one (j : ℕ) (x : ℝ) : dyadicBit j x ≤ 1 := by
  rcases dyadicBit_mem j x with h | h <;> simp [h]

lemma measurable_dyadicBit (j : ℕ) : Measurable (dyadicBit j) := by
  have hm : Measurable (fun x : ℝ ↦ Int.floor ((2 : ℝ) ^ (j + 1) * x) % 2) :=
    (measurable_of_countable (fun n : ℤ ↦ n % 2)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact Measurable.ite (hm (MeasurableSet.singleton (1 : ℤ))) measurable_const measurable_const

private lemma floor_two_pow_succ (j : ℕ) (x : ℝ) :
    Int.floor ((2 : ℝ) ^ (j + 1) * x) =
      2 * Int.floor ((2 : ℝ) ^ j * x) +
        (if Int.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1 then 1 else 0) := by
  set n := Int.floor ((2 : ℝ) ^ j * x)
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ j * x := Int.floor_le _
  have h2 : (2 : ℝ) ^ j * x < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hpow : (2 : ℝ) ^ (j + 1) * x = 2 * ((2 : ℝ) ^ j * x) := by rw [pow_succ']; ring
  have hlo : ((2 * n : ℤ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) * x := by push_cast; linarith
  have hhi : (2 : ℝ) ^ (j + 1) * x < ((2 * n + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hflo_lo : 2 * n ≤ Int.floor ((2 : ℝ) ^ (j + 1) * x) := Int.le_floor.mpr hlo
  have hflo_lt : Int.floor ((2 : ℝ) ^ (j + 1) * x) < 2 * n + 2 := Int.floor_lt.mpr hhi
  rcases Int.emod_two_eq_zero_or_one (Int.floor ((2 : ℝ) ^ (j + 1) * x)) with hm | hm
  · have hneq : Int.floor ((2 : ℝ) ^ (j + 1) * x) ≠ 2 * n + 1 := by omega
    simp [hm]; omega
  · have hneq : Int.floor ((2 : ℝ) ^ (j + 1) * x) ≠ 2 * n := by omega
    simp [hm]; omega

private lemma dyadic_expansion_approx (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N =
      ∑ j ∈ Finset.range N, dyadicBit j x / (2 : ℝ) ^ (j + 1) := by
  induction N with
  | zero =>
    simp only [pow_zero, one_mul, div_one, Finset.range_zero, Finset.sum_empty, Int.cast_eq_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨hx0, hx1⟩
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, floor_two_pow_succ N x]
    have hbit : (if Int.floor ((2 : ℝ) ^ (N + 1) * x) % 2 = 1 then (1 : ℝ) else 0) =
        dyadicBit N x := rfl
    push_cast
    rw [hbit, pow_succ']
    have hpow : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [hpow]

/-- Lacunary binary-digit angle $\theta(x) = 2\pi \sum_{j=0}^\infty \epsilon_j(x) / D_j$. -/
noncomputable def cantorAngle (x : ℝ) : ℝ :=
  2 * Real.pi * ∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ)

lemma cantorAngle_def (x : ℝ) :
    cantorAngle x = 2 * Real.pi * ∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ) := by
  dsimp [cantorAngle]

/-- Unimodular complex phase $z(x) = \exp(i \theta(x))$ on $\mathbb{R}$. -/
noncomputable def cantorPhase (x : ℝ) : ℂ :=
  Complex.exp ((cantorAngle x : ℂ) * Complex.I)

lemma cantorPhase_def (x : ℝ) :
    cantorPhase x = Complex.exp ((cantorAngle x : ℂ) * Complex.I) := by
  dsimp [cantorPhase]

lemma norm_cantorPhase (x : ℝ) : ‖cantorPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma summable_dyadicBit_div_cantorDenom (x : ℝ) :
    Summable fun j : ℕ ↦ dyadicBit j x / (cantorDenom j : ℝ) := by
  refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (dyadicBit_nonneg j x) (by positivity))
    (fun j ↦ ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j)
  have h1 : (dyadicBit j x) / (cantorDenom j : ℝ) ≤ 1 / (cantorDenom j : ℝ) :=
    div_le_div_of_nonneg_right (dyadicBit_le_one j x) (by positivity)
  have h2 : (2 : ℝ) ^ j ≤ (cantorDenom j : ℝ) := by
    have hge := cantorDenom_ge_pow_sq j
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j * (j + 1) / 2 + 12 * (j + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hpow.trans hge
  have h3 : 1 / (cantorDenom j : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) h2
  exact h1.trans h3

lemma cantorAngle_nonneg (x : ℝ) : 0 ≤ cantorAngle x := by
  dsimp [cantorAngle]
  refine mul_nonneg (by positivity) (tsum_nonneg fun j ↦ ?_)
  exact div_nonneg (dyadicBit_nonneg j x) (by positivity)

lemma cantorAngle_le_one (x : ℝ) : cantorAngle x ≤ 1 := by
  dsimp [cantorAngle]
  have hts : (∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ)) ≤ 1 / 2048 := by
    have hs : Summable fun j : ℕ ↦ (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ j : ℕ, dyadicBit j x / (cantorDenom j : ℝ) ≤ (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ j := by
      intro j
      have h1 : dyadicBit j x / (cantorDenom j : ℝ) ≤ 1 / (cantorDenom j : ℝ) :=
        div_le_div_of_nonneg_right (dyadicBit_le_one j x) (by positivity)
      have hden : (4096 : ℝ) * (2 : ℝ) ^ j ≤ (cantorDenom j : ℝ) := by
        have hge := cantorDenom_ge_pow_sq j
        have heq : (4096 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (12 + j) := by
          rw [pow_add]; norm_num
        rw [heq]
        refine le_trans (pow_le_pow_right₀ (by norm_num) ?_) hge
        omega
      have h2 : 1 / (cantorDenom j : ℝ) ≤ (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ j := by
        have heq : (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ j = ((4096 : ℝ) * (2 : ℝ) ^ j)⁻¹ := by
          rw [one_div, one_div, inv_pow, mul_inv]
        rw [one_div, heq]
        exact inv_anti₀ (by positivity) hden
      exact h1.trans h2
    calc ∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ)
        ≤ ∑' j : ℕ, (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ j :=
          (summable_dyadicBit_div_cantorDenom x).tsum_le_tsum hle hs
      _ = (1 / 4096 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = (1 / 4096 : ℝ) * 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ = 1 / 2048 := by norm_num
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.pi_pos]

lemma measurable_cantorAngle : Measurable cantorAngle :=
  measurable_const.mul <| Measurable.tsum fun j ↦ (measurable_dyadicBit j).div_const _

lemma measurable_cantorPhase : Measurable cantorPhase :=
  Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp measurable_cantorAngle).mul measurable_const)

private lemma summable_one_div_cantorDenom_tail (k : ℕ) :
    Summable fun r : ℕ ↦ (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ) := by
  have h_dom : Summable fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + 1) * (1 / (cantorDenom k : ℝ)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h ↦ by omega) : Summable fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + 1)).mul_right _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) h_dom
  have hpos : (0 : ℝ) < (cantorDenom k : ℝ) := by exact_mod_cast cantorDenom_pos k
  have hr' : (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ) =
      ((cantorDenom k : ℝ) / (cantorDenom (k + 1 + r) : ℝ)) * (1 / (cantorDenom k : ℝ)) := by
    field_simp [hpos.ne']
  rw [hr']
  exact mul_le_mul_of_nonneg_right (cantorDenom_ratio_le k r) (by positivity)

private lemma lacunary_tail_lt {k : ℕ} :
    (∑' r : ℕ, (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ)) < 1 / (cantorDenom k : ℝ) := by
  have hgeom : ∀ r : ℕ, (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ) ≤
      (1 / 4 : ℝ) ^ (r + 1) * (1 / (cantorDenom k : ℝ)) := fun r ↦ by
    have hpos : (0 : ℝ) < (cantorDenom k : ℝ) := by exact_mod_cast cantorDenom_pos k
    have hr' : (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ) =
        ((cantorDenom k : ℝ) / (cantorDenom (k + 1 + r) : ℝ)) * (1 / (cantorDenom k : ℝ)) := by
      field_simp [hpos.ne']
    rw [hr']
    exact mul_le_mul_of_nonneg_right (cantorDenom_ratio_le k r) (by positivity)
  have hs1 := summable_one_div_cantorDenom_tail k
  have hs2 : Summable fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + 1) * (1 / (cantorDenom k : ℝ)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h ↦ by omega) : Summable fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + 1)).mul_right _
  calc (∑' r : ℕ, (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ))
      ≤ ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) * (1 / (cantorDenom k : ℝ)) :=
        hs1.tsum_le_tsum hgeom hs2
    _ = ((1 / 4 : ℝ) * ∑' r : ℕ, (1 / 4 : ℝ) ^ r) * (1 / (cantorDenom k : ℝ)) := by
        have heq : (fun r : ℕ ↦ (1 / 4 : ℝ) ^ (r + 1) * (1 / (cantorDenom k : ℝ))) =
            fun r : ℕ ↦ ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ r) * (1 / (cantorDenom k : ℝ)) := by
          ext r; rw [pow_succ']
        rw [heq, tsum_mul_right, tsum_mul_left]
    _ = (1 / 3 : ℝ) * (1 / (cantorDenom k : ℝ)) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ < 1 / (cantorDenom k : ℝ) := by
        have : (0 : ℝ) < 1 / (cantorDenom k : ℝ) := by
          have := cantorDenom_pos k; positivity
        linarith

lemma injOn_cantorAngle_Ico : Set.InjOn cantorAngle (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have heq_sum : (∑' j : ℕ, dyadicBit j x / (cantorDenom j : ℝ)) =
      ∑' j : ℕ, dyadicBit j y / (cantorDenom j : ℝ) := by
    dsimp [cantorAngle] at hxy
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hxy
  have hbits : ∀ j : ℕ, dyadicBit j x = dyadicBit j y := by
    by_contra hnot
    push Not at hnot
    let k := Nat.find hnot
    have hk_ne : dyadicBit k x ≠ dyadicBit k y := Nat.find_spec hnot
    have hk_lt : ∀ j < k, dyadicBit j x = dyadicBit j y := fun j hj ↦
      by_contra fun hne ↦ Nat.find_min hnot hj hne
    have hsplit_x := (summable_dyadicBit_div_cantorDenom x).sum_add_tsum_nat_add (k + 1)
    have hsplit_y := (summable_dyadicBit_div_cantorDenom y).sum_add_tsum_nat_add (k + 1)
    have hpref : (∑ j ∈ Finset.range k, dyadicBit j x / (cantorDenom j : ℝ)) =
        ∑ j ∈ Finset.range k, dyadicBit j y / (cantorDenom j : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hk_lt j (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, add_assoc] at hsplit_x hsplit_y
    have hdiff : dyadicBit k x / (cantorDenom k : ℝ) +
          ∑' r : ℕ, dyadicBit (r + (k + 1)) x / (cantorDenom (r + (k + 1)) : ℝ) =
        dyadicBit k y / (cantorDenom k : ℝ) +
          ∑' r : ℕ, dyadicBit (r + (k + 1)) y / (cantorDenom (r + (k + 1)) : ℝ) := by
      linarith
    have htail_bound : ∀ z : ℝ, 0 ≤ (∑' r : ℕ, dyadicBit (r + (k + 1)) z /
          (cantorDenom (r + (k + 1)) : ℝ)) ∧
        (∑' r : ℕ, dyadicBit (r + (k + 1)) z / (cantorDenom (r + (k + 1)) : ℝ)) <
          1 / (cantorDenom k : ℝ) := fun z ↦ by
      refine ⟨tsum_nonneg fun r ↦ div_nonneg (dyadicBit_nonneg _ z) (by positivity), ?_⟩
      have hs_z : Summable fun r : ℕ ↦
          dyadicBit (r + (k + 1)) z / (cantorDenom (r + (k + 1)) : ℝ) :=
        (summable_nat_add_iff (k + 1)).mpr (summable_dyadicBit_div_cantorDenom z)
      have hs_1 : Summable fun r : ℕ ↦ (1 : ℝ) / (cantorDenom (r + (k + 1)) : ℝ) := by
        simpa only [add_comm (k + 1)] using summable_one_div_cantorDenom_tail k
      have h_le : (∑' r : ℕ, dyadicBit (r + (k + 1)) z / (cantorDenom (r + (k + 1)) : ℝ)) ≤
          ∑' r : ℕ, (1 : ℝ) / (cantorDenom (r + (k + 1)) : ℝ) :=
        hs_z.tsum_le_tsum (fun r ↦ div_le_div_of_nonneg_right (dyadicBit_le_one _ z)
          (by positivity)) hs_1
      have h_eq : (∑' r : ℕ, (1 : ℝ) / (cantorDenom (r + (k + 1)) : ℝ)) =
          ∑' r : ℕ, (1 : ℝ) / (cantorDenom (k + 1 + r) : ℝ) :=
        tsum_congr fun r ↦ by rw [add_comm]
      exact h_le.trans_lt (h_eq ▸ lacunary_tail_lt)
    rcases dyadicBit_mem k x with hkx | hkx <;> rcases dyadicBit_mem k y with hky | hky
    · exact hk_ne (hkx.trans hky.symm)
    · rw [hkx, hky, zero_div, zero_add] at hdiff
      linarith [(htail_bound x).2, (htail_bound y).1]
    · rw [hkx, hky, zero_div, zero_add] at hdiff
      linarith [(htail_bound x).1, (htail_bound y).2]
    · exact hk_ne (hkx.trans hky.symm)
  have hdist : ∀ N : ℕ, |x - y| ≤ 1 / (2 : ℝ) ^ N := fun N ↦ by
    have hx_flo := dyadic_expansion_approx N hx.1 hx.2
    have hy_flo := dyadic_expansion_approx N hy.1 hy.2
    have hsum_eq : (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N =
        (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N := by
      rw [hx_flo, hy_flo]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hbits j]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hx_sub : 0 ≤ x - (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N ∧
        x - (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N < 1 / (2 : ℝ) ^ N := by
      have h1 := Int.floor_le ((2 : ℝ) ^ N * x)
      have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ N * x)
      constructor
      · rw [sub_nonneg, div_le_iff₀ hpow]; linarith
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow]; linarith
    have hy_sub : 0 ≤ y - (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N ∧
        y - (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N < 1 / (2 : ℝ) ^ N := by
      have h1 := Int.floor_le ((2 : ℝ) ^ N * y)
      have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ N * y)
      constructor
      · rw [sub_nonneg, div_le_iff₀ hpow]; linarith
      · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow]; linarith
    rw [hsum_eq] at hx_sub
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hlt : 1 / (2 : ℝ) ^ N < |x - y| := by
    have h1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : 1 / (2 : ℝ) ^ N ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
    exact h2.trans_lt hN
  linarith [hdist N]

lemma injOn_cantorPhase_Ico : Set.InjOn cantorPhase (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  dsimp [cantorPhase] at hxy
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  have hre : cantorAngle x = cantorAngle y + 2 * Real.pi * (k : ℝ) := by
    have hk' := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, Complex.add_im, Complex.intCast_im, Complex.mul_re,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at hk'
    linarith
  have hk0 : k = 0 := by
    have hx0 := cantorAngle_nonneg x
    have hx1 := cantorAngle_le_one x
    have hy0 := cantorAngle_nonneg y
    have hy1 := cantorAngle_le_one y
    have hpi := Real.pi_gt_three
    by_contra hkne
    rcases Int.lt_or_gt_of_ne hkne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith
  rw [hk0, Int.cast_zero, mul_zero, add_zero] at hre
  exact injOn_cantorAngle_Ico hx hy hre

end CantorDenomAndPhase

section RigidUnitaryK0

/-- Restricted Lebesgue measure on $[0, 1)$. -/
noncomputable abbrev k0Measure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Complex $L^2([0, 1), \mathrm{vol})$ Hilbert space for the rigid unitary component. -/
noncomputable abbrev K0Space : Type := MeasureTheory.Lp ℂ 2 k0Measure

private lemma cantorPhase_memLp_top : MemLp cantorPhase ∞ k0Measure :=
  memLp_top_of_bound measurable_cantorPhase.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_cantorPhase x).le)

private noncomputable def cantorPhaseLp : MeasureTheory.Lp ℂ ∞ k0Measure :=
  cantorPhase_memLp_top.toLp cantorPhase

private lemma cantorPhaseLp_ae : (cantorPhaseLp : ℝ → ℂ) =ᵐ[k0Measure] cantorPhase :=
  cantorPhase_memLp_top.coeFn_toLp

private lemma cantorPhaseConj_memLp_top :
    MemLp (fun x ↦ starRingEnd ℂ (cantorPhase x)) ∞ k0Measure :=
  memLp_top_of_bound (continuous_star.measurable.comp measurable_cantorPhase).aestronglyMeasurable
    1 (Eventually.of_forall fun x ↦ by rw [Complex.norm_conj, norm_cantorPhase])

private noncomputable def cantorPhaseConjLp : MeasureTheory.Lp ℂ ∞ k0Measure :=
  cantorPhaseConj_memLp_top.toLp (fun x ↦ starRingEnd ℂ (cantorPhase x))

private lemma cantorPhaseConjLp_ae :
    (cantorPhaseConjLp : ℝ → ℂ) =ᵐ[k0Measure] fun x ↦ starRingEnd ℂ (cantorPhase x) :=
  cantorPhaseConj_memLp_top.coeFn_toLp

/-- Multiplication by the unimodular phase `cantorPhase` on `K0Space`. -/
noncomputable def rigidUnitaryOp : K0Space →L[ℂ] K0Space :=
  MeasureTheory.Lp.multiplicationOperator cantorPhaseLp

lemma rigidUnitaryOp_ae (h : K0Space) :
    (rigidUnitaryOp h : ℝ → ℂ) =ᵐ[k0Measure] fun x ↦ cantorPhase x * h x := by
  have h1 := MeasureTheory.Lp.multiplicationOperator_ae (E := ℂ) cantorPhaseLp h
  filter_upwards [h1, cantorPhaseLp_ae] with x hx1 hx2
  simpa [rigidUnitaryOp, hx2, smul_eq_mul] using hx1

lemma rigidUnitaryOp_pow_ae (n : ℕ) (h : K0Space) :
    (((rigidUnitaryOp ^ n) h : K0Space) : ℝ → ℂ) =ᵐ[k0Measure]
      fun x ↦ cantorPhase x ^ n * h x := by
  induction n with
  | zero =>
    filter_upwards with x
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := rigidUnitaryOp_ae ((rigidUnitaryOp ^ k) h)
    filter_upwards [h1, ih] with x hx1 hx2
    rw [hx1, hx2, pow_succ']
    ring

lemma norm_rigidUnitaryOp (h : K0Space) : ‖rigidUnitaryOp h‖ = ‖h‖ := by
  refine MeasureTheory.Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ h
  filter_upwards [cantorPhaseLp_ae] with x hx
  rw [hx, norm_cantorPhase]

lemma norm_rigidUnitaryOp_pow (n : ℕ) (h : K0Space) : ‖(rigidUnitaryOp ^ n) h‖ = ‖h‖ := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, norm_rigidUnitaryOp, ih]

/-- `rigidUnitaryOp` has empty Banach-adjoint point spectrum (`σ_p(A₀^*) = ∅`). -/
theorem rigidUnitaryOp_adjointPointSpectrum_empty :
    adjointPointSpectrum rigidUnitaryOp = ∅ := by
  ext μ
  simp only [mem_adjointPointSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro φ hφ heig
  apply hφ
  let g : K0Space := (InnerProductSpace.toDual ℂ K0Space).symm φ
  let w : K0Space := MeasureTheory.Lp.multiplicationOperator cantorPhaseConjLp g -
    (starRingEnd ℂ μ) • g
  have hw_ae : (w : ℝ → ℂ) =ᵐ[k0Measure]
      fun x ↦ (starRingEnd ℂ (cantorPhase x) - starRingEnd ℂ μ) * g x := by
    have hsub := MeasureTheory.Lp.coeFn_sub
      (MeasureTheory.Lp.multiplicationOperator (E := ℂ) cantorPhaseConjLp g)
      ((starRingEnd ℂ μ) • g)
    have hmul := MeasureTheory.Lp.multiplicationOperator_ae (E := ℂ) cantorPhaseConjLp g
    have hsmul := MeasureTheory.Lp.coeFn_smul (starRingEnd ℂ μ) g
    filter_upwards [hsub, hmul, cantorPhaseConjLp_ae, hsmul] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hw_inner : ∀ h : K0Space, ⟪w, h⟫_ℂ = 0 := fun h ↦ by
    have hw_eq : ⟪w, h⟫_ℂ =
        ⟪MeasureTheory.Lp.multiplicationOperator (E := ℂ) cantorPhaseConjLp g, h⟫_ℂ -
          ⟪(starRingEnd ℂ μ) • g, h⟫_ℂ :=
      inner_sub_left _ _ _
    have h1 : ⟪MeasureTheory.Lp.multiplicationOperator (E := ℂ) cantorPhaseConjLp g, h⟫_ℂ =
        ⟪g, rigidUnitaryOp h⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      have hmul := MeasureTheory.Lp.multiplicationOperator_ae (E := ℂ) cantorPhaseConjLp g
      filter_upwards [hmul, cantorPhaseConjLp_ae, rigidUnitaryOp_ae h] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, map_mul]
      simp only [starRingEnd_self_apply]
      ring
    have h2 : ⟪(starRingEnd ℂ μ) • g, h⟫_ℂ = μ * ⟪g, h⟫_ℂ := by
      rw [inner_smul_left]
      simp
    have h3 : ⟪g, rigidUnitaryOp h⟫_ℂ = μ * ⟪g, h⟫_ℂ := by
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      have := DFunLike.congr_fun heig h
      simpa only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] using this
    rw [hw_eq, h1, h2, h3, sub_self]
  have hw_zero : w = 0 := inner_self_eq_zero.mp (hw_inner w)
  have hw0_ae : (w : ℝ → ℂ) =ᵐ[k0Measure] 0 := by
    rw [hw_zero]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 k0Measure
  have hsingle : ∀ᵐ x ∂k0Measure, x ∈ ({z : ℝ | z ∈ Set.Ico (0 : ℝ) 1 ∧ cantorPhase z = μ})ᶜ := by
    have hs : ({z : ℝ | z ∈ Set.Ico (0 : ℝ) 1 ∧ cantorPhase z = μ}).Subsingleton := by
      intro a ha b hb
      exact injOn_cantorPhase_Ico ha.1 hb.1 (ha.2.trans hb.2.symm)
    have hvol : k0Measure {z : ℝ | z ∈ Set.Ico (0 : ℝ) 1 ∧ cantorPhase z = μ} = 0 :=
      hs.measure_zero k0Measure
    rw [ae_iff]
    simpa [and_assoc] using hvol
  have hg_ae : (g : ℝ → ℂ) =ᵐ[k0Measure] 0 := by
    have hIco : ∀ᵐ x ∂k0Measure, x ∈ Set.Ico (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ico
    filter_upwards [hw_ae, hw0_ae, hIco, hsingle] with x hwae hw0 hIco_x hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hnot
    have hne : starRingEnd ℂ (cantorPhase x) - starRingEnd ℂ μ ≠ 0 := by
      intro h0
      have hsub := sub_eq_zero.mp h0
      have hconj := congrArg (starRingEnd ℂ) hsub
      simp only [starRingEnd_self_apply] at hconj
      exact hnot hIco_x hconj
    have hmul0 : (starRingEnd ℂ (cantorPhase x) - starRingEnd ℂ μ) * g x = 0 := by
      rw [← hwae, hw0, Pi.zero_apply]
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hg0 : g = 0 :=
    MeasureTheory.Lp.ext (hg_ae.trans (MeasureTheory.Lp.coeFn_zero ℂ 2 k0Measure).symm)
  rw [← (InnerProductSpace.toDual ℂ K0Space).apply_symm_apply φ]
  change (InnerProductSpace.toDual ℂ K0Space) g = 0
  rw [hg0, map_zero]

end RigidUnitaryK0

end Papers.arxiv_2102_12170
