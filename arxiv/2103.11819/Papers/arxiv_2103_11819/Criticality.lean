module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Criticality, Fixed-Point Instability, and Asymptotics for Decorated AKLT Lattices

This module formalizes the stability analysis, ordered fixed-point bifurcation, third-order
marginal expansion, and large-radius exponential and power-law asymptotic scaling from
Sections 2.1 and 2.2 of Nicholas Pomata, *Order, Disorder, and Transitions in Decorated AKLT
States on Bethe Lattices* (`arXiv:2103.11819v1`).

## Main declarations

- `deriv_recurMap_one`: exact slope `f'_{n,z}(1) = (z - 1) / 3^{n + 1}` (`eq:fprime`).
- `exists_ordered_fixedPoint`: existence of an antiferromagnetically ordered fixed point
  `W₀ ∈ (0, 1)` with `m_z(W₀) > 0` whenever `z > 3^{n + 1} + 1` (Section 2.1, item 3).
- `recurMap_numerator_expansion`: exact cubic expansion of the numerator of
  `f_{n,z}(1 - ε) - (1 - ε)` (`eq:numorder3`).
- `marginal_recurMap_asymptotics`: leading cubic behavior `f_{n,z}(1 - ε) - (1 - ε) =
  ((z^2 - 4) / 60) ε^3 + O(ε^4)` at criticality `z = 3^{n + 1} + 1` (`eq:marginal-leading`).
- `magnetization_linearization`: linearization `m_z(1 - ε) = (z(z + 2) / 12) ε + O(ε^2)`
  (`eq:S-order1`).
- `invCorrLength`, `disordered_invCorrLength`: inverse correlation length
  `ξ⁻¹ = (n + 1) log 3 - log(z - 1)` in the disordered regime `z < 3^{n + 1} + 1` (`eq:mzdecay`).
- `marginal_asymptotic_coeffs`, `marginal_asymptotic_coeff_four`: exact critical amplitude
  identities (`eq:mz-power-law`).

## Source correspondence

- `deriv_recurMap_one`: Section 2.1, `eq:fprime`.
- `exists_ordered_fixedPoint`: Section 2.1, item 3.
- `recurMap_numerator_expansion`: Section 2.1, `eq:numorder3`.
- `marginal_recurMap_asymptotics`: Section 2.1, `eq:marginal-leading`.
- `magnetization_linearization`: Section 2.2, `eq:S-order1`.
- `invCorrLength`, `disordered_invCorrLength`: Section 2.2, `eq:mzdecay`.
- `marginal_asymptotic_coeffs`, `marginal_asymptotic_coeff_four`: Section 2.2, `eq:mz-power-law`.

## Formalization notes

In Section 2.1 (`manuscript.tex:538`, `eq:numorder3`), the displayed LHS omits the `(1 - ε)` factor
multiplying the second sum (`recurDen n z (1 - ε)`), although the surrounding prose (`line 534`)
identifies it as the numerator of `f_{n,z}(1 - ε) - (1 - ε)`. `recurDiffNum` formalizes the
intended numerator `recurNum n z (1 - ε) - (1 - ε) * recurDen n z (1 - ε)`, and
`Papers.arxiv_2103_11819.erratum_numorder3_lhs_counterexample` refutes the printed LHS; see
`Papers/arxiv_2103_11819/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2103_11819/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2103_11819

open Asymptotics Filter Finset Topology

private lemma choose_two_cast (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linarith

private lemma choose_three_cast (k : ℕ) :
    6 * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
    have h2 := choose_two_cast k
    linarith

private lemma sum_range_id_cast (z : ℕ) :
    2 * ∑ i ∈ range z, (i : ℝ) = (z : ℝ) * ((z : ℝ) - 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_range_sq_cast (z : ℕ) :
    6 * ∑ i ∈ range z, (i : ℝ) ^ 2 = (z : ℝ) * ((z : ℝ) - 1) * (2 * (z : ℝ) - 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma sum_range_choose_two_cast (z : ℕ) :
    6 * ∑ i ∈ range z, (i.choose 2 : ℝ) = (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h2 := choose_two_cast k
    linarith

private lemma sum_range_choose_three_cast (z : ℕ) :
    24 * ∑ i ∈ range z, (i.choose 3 : ℝ) =
      (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) * ((z : ℝ) - 3) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h3 := choose_three_cast k
    linarith

private lemma sum_range_mul_choose_two_cast (z : ℕ) :
    24 * ∑ i ∈ range z, (i : ℝ) * (i.choose 2 : ℝ) =
      (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) * (3 * (z : ℝ) - 1) := by
  have hid : ∀ i : ℕ, 2 * ((i : ℝ) * (i.choose 2 : ℝ)) =
      6 * (i.choose 3 : ℝ) + 4 * (i.choose 2 : ℝ) := by
    intro i
    have h2 := choose_two_cast i
    have h3 := choose_three_cast i
    linear_combination (i : ℝ) * h2 - h3 - 2 * h2
  have hsum : 2 * ∑ i ∈ range z, (i : ℝ) * (i.choose 2 : ℝ) =
      6 * ∑ i ∈ range z, (i.choose 3 : ℝ) + 4 * ∑ i ∈ range z, (i.choose 2 : ℝ) := by
    rw [mul_sum]
    simp_rw [hid, sum_add_distrib, ← mul_sum]
  have ha := sum_range_choose_three_cast z
  have hb := sum_range_choose_two_cast z
  linear_combination 12 * hsum + 3 * ha + 8 * hb

private lemma sum_range_mul_choose_three_cast (z : ℕ) :
    120 * ∑ i ∈ range z, (i : ℝ) * (i.choose 3 : ℝ) =
      (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) * ((z : ℝ) - 3) * (4 * (z : ℝ) - 1) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h3 := choose_three_cast k
    linear_combination 20 * (k : ℝ) * h3

private lemma sum_weighted_offset (z : ℕ) :
    6 * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) =
      (z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) + 1) := by
  have hexp :
      ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) =
        2 * ∑ i ∈ range z, (i : ℝ) ^ 2 + (1 - (z : ℝ)) * ∑ i ∈ range z, (i : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  have h1 := sum_range_id_cast z
  have h2 := sum_range_sq_cast z
  linear_combination 2 * h2 + 3 * (1 - (z : ℝ)) * h1

private lemma recurDen_one (n z : ℕ) :
    recurDen n z 1 = (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1) := by
  rw [recurDen_def]
  simp only [one_pow, mul_one]
  have hrewrite :
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) =
        (z : ℝ) * ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) - 2 * ∑ i ∈ range z, (i : ℝ) := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    ring
  rw [hrewrite, sum_range_id_cast]
  ring

private lemma recurNum_one (n z : ℕ) :
    recurNum n z 1 = (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [recurNum_def]
  · have hz1 : 1 ≤ z := Nat.pos_of_ne_zero hz
    have h1 : recurMap n z 1 = 1 := recurMap_one n hz1
    have hden_ne : recurDen n z 1 ≠ 0 := ne_of_gt (recurDen_pos n hz1 zero_le_one)
    rw [recurMap_def, div_eq_one_iff_eq hden_ne] at h1
    rw [h1, recurDen_one]

private lemma hasDerivAt_poly_sum (z : ℕ) (c : ℕ → ℝ) (W : ℝ) :
    HasDerivAt (fun x ↦ ∑ i ∈ range z, c i * x ^ i)
      (∑ i ∈ range z, c i * ((i : ℝ) * W ^ (i - 1))) W := by
  have hterm : ∀ i ∈ range z,
      HasDerivAt (fun x ↦ c i * x ^ i) (c i * ((i : ℝ) * W ^ (i - 1))) W := by
    intro i _
    exact (hasDerivAt_pow i W).const_mul (c i)
  convert HasDerivAt.sum hterm using 1
  ext x
  simp

private lemma hasDerivAt_recurMap (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    HasDerivAt (recurMap n z)
      (((∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) *
          ((i : ℝ) * W ^ (i - 1))) * recurDen n z W -
        recurNum n z W *
          ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
            ((i : ℝ) * W ^ (i - 1))) /
        (recurDen n z W) ^ 2) W := by
  have hnum := hasDerivAt_poly_sum z
    (fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) W
  have hden := hasDerivAt_poly_sum z
    (fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) W
  have hden_ne : recurDen n z W ≠ 0 := ne_of_gt (recurDen_pos n hz hW)
  exact hnum.div hden hden_ne

/-- Derivative of the `n`-fold decorated recurrence map at the disordered fixed point `W = 1`:
`f'_{n,z}(1) = (z - 1) / 3^{n + 1}` (`eq:fprime`). -/
theorem deriv_recurMap_one (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    deriv (recurMap n z) 1 = ((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1) := by
  rw [(hasDerivAt_recurMap n hz zero_le_one).deriv, recurNum_one, recurDen_one]
  simp only [one_pow, mul_one]
  set D : ℝ := (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1)
  have hD_ne : D ≠ 0 := by
    have h3 : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
    have hz0 : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by linarith
    positivity
  have hdiff_sum :
      (∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) -
        ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (i : ℝ) =
      2 * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hnum_eq :
      (∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) * D -
        D * ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (i : ℝ) =
      D * (2 * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) := by
    calc
      (∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) * D -
          D * ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (i : ℝ)
        = D *
            ((∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) -
              ∑ i ∈ range z,
                ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (i : ℝ)) := by
          ring
      _ = D * (2 * ∑ i ∈ range z, ((2 : ℝ) * (i : ℝ) + 1 - (z : ℝ)) * (i : ℝ)) := by
          rw [hdiff_sum]
  rw [hnum_eq, pow_two, mul_div_mul_left _ _ hD_ne]
  have hw := sum_weighted_offset z
  have h3pow : (3 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_div_iff hD_ne h3pow]
  dsimp [D]
  rw [pow_succ]
  linear_combination ((3 : ℝ) ^ n) * hw

/-- Instability of `W = 1` implies the existence of an antiferromagnetically ordered fixed point
`W₀ ∈ (0, 1)` with strictly positive central-spin magnetization whenever `z > 3^{n + 1} + 1`
(Section 2.1, item 3). -/
theorem exists_ordered_fixedPoint (n z : ℕ) (hz : 3 ^ (n + 1) + 1 < z) :
    ∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, recurMap n z W₀ = W₀ ∧ 0 < magnetization z W₀ := by
  have hz1 : 1 ≤ z := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) hz)
  have hderiv : 1 < deriv (recurMap n z) 1 := by
    rw [deriv_recurMap_one n hz1, one_lt_div (pow_pos (by norm_num) (n + 1))]
    have hz_cast : ((3 ^ (n + 1) + 1 : ℕ) : ℝ) < (z : ℝ) := Nat.cast_lt.mpr hz
    push_cast at hz_cast
    linarith
  have hd : HasDerivAt (recurMap n z) (deriv (recurMap n z) 1) 1 :=
    (hasDerivAt_recurMap n hz1 zero_le_one).congr_deriv
      (hasDerivAt_recurMap n hz1 zero_le_one).deriv.symm
  have hsl : Tendsto (slope (recurMap n z) 1) (nhdsWithin 1 {1}ᶜ)
      (nhds (deriv (recurMap n z) 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ W in nhdsWithin 1 {1}ᶜ, 1 < slope (recurMap n z) 1 W :=
    hsl.eventually (lt_mem_nhds hderiv)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  set η : ℝ := min (δ / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (half_pos hδpos) (by norm_num)
  have hηlt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set W₁ : ℝ := 1 - η
  have hW₁_pos : 0 < W₁ := by dsimp [W₁]; linarith
  have hW₁_lt1 : W₁ < 1 := by dsimp [W₁]; linarith
  have hdist : dist W₁ 1 < δ := by
    rw [Real.dist_eq]
    have : |W₁ - 1| = η := by
      dsimp [W₁]
      rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hηpos]
    rw [this]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hsl₁ : 1 < slope (recurMap n z) 1 W₁ := hδ hdist (ne_of_lt hW₁_lt1)
  rw [slope_def_field, recurMap_one n hz1] at hsl₁
  have hW₁_sub : W₁ - 1 < 0 := sub_neg.mpr hW₁_lt1
  have hfW₁ : recurMap n z W₁ < W₁ := by
    have hmul := (lt_div_iff_of_neg hW₁_sub).mp hsl₁
    linarith
  have hf0 : 0 < recurMap n z 0 := recurMap_pos n hz1 le_rfl
  have hnum_cont : Continuous (fun W ↦ recurNum n z W) := by
    simp_rw [recurNum_def]
    fun_prop
  have hden_cont : Continuous (fun W ↦ recurDen n z W) := by
    simp_rw [recurDen_def]
    fun_prop
  set g : ℝ → ℝ := fun W ↦ W - recurMap n z W
  have hg_cont : ContinuousOn g (Set.Icc 0 W₁) := by
    refine continuousOn_id.sub (ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn ?_)
    intro W hW
    exact ne_of_gt (recurDen_pos n hz1 hW.1)
  have hg0 : g 0 ≤ 0 := by dsimp [g]; linarith
  have hg1 : 0 ≤ g W₁ := by dsimp [g]; linarith
  obtain ⟨W₀, hW₀_mem, hW₀_eq⟩ := intermediate_value_Icc (le_of_lt hW₁_pos) hg_cont ⟨hg0, hg1⟩
  have hfix : recurMap n z W₀ = W₀ := (sub_eq_zero.mp (by simpa [g] using hW₀_eq)).symm
  have hW₀_ne0 : W₀ ≠ 0 := by
    rintro rfl
    linarith
  have hW₀_pos : 0 < W₀ := lt_of_le_of_ne hW₀_mem.1 hW₀_ne0.symm
  have hW₀_lt1 : W₀ < 1 := lt_of_le_of_lt hW₀_mem.2 hW₁_lt1
  exact ⟨W₀, ⟨hW₀_pos, hW₀_lt1⟩, hfix, magnetization_pos_of_lt_one hz1 (le_of_lt hW₀_pos) hW₀_lt1⟩

/-- Numerator of `f_{n,z}(1 - ε) - (1 - ε)` (`eq:numorder3`). -/
def recurDiffNum (n z : ℕ) (ε : ℝ) : ℝ :=
  recurNum n z (1 - ε) - (1 - ε) * recurDen n z (1 - ε)

lemma recurDiffNum_def (n z : ℕ) (ε : ℝ) :
    recurDiffNum n z ε = recurNum n z (1 - ε) - (1 - ε) * recurDen n z (1 - ε) :=
  rfl

private def oneSubPowQuadRem : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, ε => (i : ℝ) + oneSubPowQuadRem i ε * (1 - ε)

private lemma one_sub_pow_second_order (i : ℕ) (ε : ℝ) :
    (1 - ε) ^ i = 1 - (i : ℝ) * ε + ε ^ 2 * oneSubPowQuadRem i ε := by
  induction i with
  | zero => simp [oneSubPowQuadRem]
  | succ i ih =>
    rw [pow_succ, ih, Nat.cast_succ, oneSubPowQuadRem]
    ring

private lemma continuous_oneSubPowQuadRem (i : ℕ) : Continuous (oneSubPowQuadRem i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    change Continuous (fun ε ↦ (i : ℝ) + oneSubPowQuadRem i ε * (1 - ε))
    fun_prop

private def oneSubPowRem : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, ε => (i.choose 3 : ℝ) + oneSubPowRem i ε * (1 - ε)

private lemma one_sub_pow_third_order (i : ℕ) (ε : ℝ) :
    (1 - ε) ^ i =
      1 - (i : ℝ) * ε + (i.choose 2 : ℝ) * ε ^ 2 - (i.choose 3 : ℝ) * ε ^ 3 +
        ε ^ 4 * oneSubPowRem i ε := by
  induction i with
  | zero => simp [oneSubPowRem]
  | succ i ih =>
    have hc2 : ((i + 1).choose 2 : ℝ) = (i.choose 2 : ℝ) + (i : ℝ) := by
      simp [Nat.choose_succ_succ, add_comm]
    have hc3 : ((i + 1).choose 3 : ℝ) = (i.choose 3 : ℝ) + (i.choose 2 : ℝ) := by
      simp [Nat.choose_succ_succ, add_comm]
    rw [pow_succ, ih, Nat.cast_succ, hc2, hc3, oneSubPowRem]
    ring

private lemma continuous_oneSubPowRem (i : ℕ) : Continuous (oneSubPowRem i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    change Continuous (fun ε ↦ (i.choose 3 : ℝ) + oneSubPowRem i ε * (1 - ε))
    fun_prop

private lemma cubic_coeff_identity (n z : ℕ) :
    ∑ i ∈ range z,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (-(i.choose 3 : ℝ)) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          (-(i.choose 3 : ℝ) - (i.choose 2 : ℝ))) =
    (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) / 60 *
      (10 * (3 : ℝ) ^ n - 3 * (z : ℝ) + 4) := by
  have hterm : ∀ i : ℕ,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (-(i.choose 3 : ℝ)) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          (-(i.choose 3 : ℝ) - (i.choose 2 : ℝ))) =
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) * (i.choose 2 : ℝ) +
        2 * ((z : ℝ) - 1) * (i.choose 3 : ℝ) -
        4 * ((i : ℝ) * (i.choose 3 : ℝ)) -
        2 * ((i : ℝ) * (i.choose 2 : ℝ)) := by
    intro i
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
  have hc2 := sum_range_choose_two_cast z
  have hc3 := sum_range_choose_three_cast z
  have hmc2 := sum_range_mul_choose_two_cast z
  have hmc3 := sum_range_mul_choose_three_cast z
  linear_combination
    (((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) / 6) * hc2 +
      (((z : ℝ) - 1) / 12) * hc3 - (1 / 30 : ℝ) * hmc3 - (1 / 12 : ℝ) * hmc2

private lemma quad_coeff_identity (n z : ℕ) :
    ∑ i ∈ range z,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i.choose 2 : ℝ) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          ((i.choose 2 : ℝ) + (i : ℝ))) =
    -((z : ℝ) * ((z : ℝ) ^ 2 - 1) / 6 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1)) := by
  have hterm : ∀ i : ℕ,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i.choose 2 : ℝ) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          ((i.choose 2 : ℝ) + (i : ℝ))) =
      4 * ((i : ℝ) * (i.choose 2 : ℝ)) - 2 * ((z : ℝ) - 1) * (i.choose 2 : ℝ) +
        2 * (i : ℝ) ^ 2 - ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) * (i : ℝ) := by
    intro i
    ring
  have hsum_eq :
      ∑ i ∈ range z,
        (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (i.choose 2 : ℝ) -
          ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
            ((i.choose 2 : ℝ) + (i : ℝ))) =
      4 * ∑ i ∈ range z, (i : ℝ) * (i.choose 2 : ℝ) -
        2 * ((z : ℝ) - 1) * ∑ i ∈ range z, (i.choose 2 : ℝ) +
        2 * ∑ i ∈ range z, (i : ℝ) ^ 2 -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) * ∑ i ∈ range z, (i : ℝ) := by
    simp only [hterm, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [hsum_eq, pow_succ]
  have h1 := sum_range_id_cast z
  have h2 := sum_range_sq_cast z
  have hc2 := sum_range_choose_two_cast z
  have hmc2 := sum_range_mul_choose_two_cast z
  linear_combination
    (1 / 6 : ℝ) * hmc2 - (((z : ℝ) - 1) / 3) * hc2 + (1 / 3 : ℝ) * h2 -
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) / 2) * h1

private lemma lin_coeff_identity (n z : ℕ) :
    ∑ i ∈ range z,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (-(i : ℝ)) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (-(i : ℝ) - 1)) =
    (z : ℝ) * ((z : ℝ) + 1) / 3 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1) := by
  have hterm : ∀ i : ℕ,
      (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (-(i : ℝ)) -
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (-(i : ℝ) - 1)) =
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) +
        (2 * (z : ℝ) - 4) * (i : ℝ) - 4 * (i : ℝ) ^ 2 := by
    intro i
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hsum1 := sum_range_id_cast z
  have hsum2 := sum_range_sq_cast z
  rw [pow_succ]
  linear_combination ((z : ℝ) - 2) * hsum1 - (2 / 3 : ℝ) * hsum2

/-- Third-order expansion of the numerator of `f_{n,z}(1 - ε) - (1 - ε)` (`eq:numorder3`):
`recurDiffNum n z ε = c₁ ε - c₂ ε² + c₃ ε³ + O(ε⁴)` with explicit coefficients. -/
theorem recurMap_numerator_expansion (n z : ℕ) :
    (fun ε ↦ recurDiffNum n z ε -
      ((z : ℝ) * ((z : ℝ) + 1) / 3 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1) * ε -
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) / 6 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1) * ε ^ 2 +
        (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) / 60 *
          (10 * (3 : ℝ) ^ n - 3 * (z : ℝ) + 4) * ε ^ 3))
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
  set a : ℕ → ℝ := fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)
  set b : ℕ → ℝ := fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)
  have hconst : ∑ i ∈ range z, (a i - b i) = 0 := by
    have h1 : ∑ i ∈ range z, a i = recurNum n z 1 := by simp [recurNum_def, a]
    have h2 : ∑ i ∈ range z, b i = recurDen n z 1 := by simp [recurDen_def, b]
    rw [sum_sub_distrib, h1, h2, recurNum_one, recurDen_one, sub_self]
  have hrem_poly : ∀ ε : ℝ,
      recurDiffNum n z ε -
        ((z : ℝ) * ((z : ℝ) + 1) / 3 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1) * ε -
          (z : ℝ) * ((z : ℝ) ^ 2 - 1) / 6 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1) * ε ^ 2 +
          (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) / 60 *
            (10 * (3 : ℝ) ^ n - 3 * (z : ℝ) + 4) * ε ^ 3) =
      ε ^ 4 * ∑ i ∈ range z,
        (a i * oneSubPowRem i ε - b i * ((1 - ε) * oneSubPowRem i ε + (i.choose 3 : ℝ))) := by
    intro ε
    have hdecomp :
        recurDiffNum n z ε =
          (∑ i ∈ range z, (a i - b i)) +
          (∑ i ∈ range z, (a i * (-(i : ℝ)) - b i * (-(i : ℝ) - 1))) * ε +
          (∑ i ∈ range z, (a i * (i.choose 2 : ℝ) - b i * ((i.choose 2 : ℝ) + (i : ℝ)))) * ε ^ 2 +
          (∑ i ∈ range z, (a i * (-(i.choose 3 : ℝ)) -
            b i * (-(i.choose 3 : ℝ) - (i.choose 2 : ℝ)))) * ε ^ 3 +
          ε ^ 4 * ∑ i ∈ range z,
            (a i * oneSubPowRem i ε - b i * ((1 - ε) * oneSubPowRem i ε + (i.choose 3 : ℝ))) := by
      unfold recurDiffNum
      rw [recurNum_def, recurDen_def]
      simp only [a, b, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [one_sub_pow_third_order i ε]
      ring
    rw [hdecomp, hconst, zero_add]
    have hl := lin_coeff_identity n z
    have hq := quad_coeff_identity n z
    have hc := cubic_coeff_identity n z
    dsimp [a, b] at hl hq hc ⊢
    rw [hl, hq, hc]
    ring
  have hcont : Continuous (fun ε ↦ ∑ i ∈ range z,
      (a i * oneSubPowRem i ε - b i * ((1 - ε) * oneSubPowRem i ε + (i.choose 3 : ℝ)))) := by
    have hR : ∀ i : ℕ, Continuous (oneSubPowRem i) := continuous_oneSubPowRem
    fun_prop
  have hbound := (hcont.continuousAt (x := 0)).isBigO_one ℝ
  have hmul := (isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (nhds 0)).mul hbound
  refine hmul.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ by ring)
  exact (hrem_poly ε).symm

/-- Leading cubic asymptotic `f_{n,z}(1 - ε) - (1 - ε) = ((z^2 - 4) / 60) ε^3 + O(ε^4)` at
the marginal threshold `z = 3^{n + 1} + 1` (`eq:marginal-leading`). -/
theorem marginal_recurMap_asymptotics (n z : ℕ) (hz : z = 3 ^ (n + 1) + 1) :
    (fun ε ↦ recurMap n z (1 - ε) - (1 - ε) - ((z : ℝ) ^ 2 - 4) / 60 * ε ^ 3)
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
  have hz_cast : (z : ℝ) = (3 : ℝ) ^ (n + 1) + 1 := by
    rw [hz]
    push_cast
    ring
  have hvanish : (3 : ℝ) ^ (n + 1) - (z : ℝ) + 1 = 0 := by linarith
  have hc3 :
      (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) / 60 * (10 * (3 : ℝ) ^ n - 3 * (z : ℝ) + 4) =
        ((3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1)) * (((z : ℝ) ^ 2 - 4) / 60) := by
    have h3pow : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := pow_succ' 3 n
    have hz_eq : (z : ℝ) = 3 * (3 : ℝ) ^ n + 1 := by linarith
    rw [hz_eq]
    ring
  have hnum := recurMap_numerator_expansion n z
  have hnum' : (fun ε ↦ recurDiffNum n z ε -
      ((3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1)) * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3)
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
    refine hnum.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    rw [hvanish, hc3]
    ring
  have hz1 : 1 ≤ z := by omega
  set D₀ : ℝ := (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1)
  have hD₀_pos : 0 < D₀ := by
    dsimp [D₀]
    have h3 : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
    have hz0 : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz1
    have hz2 : (0 : ℝ) < (z : ℝ) + 1 := by linarith
    positivity
  have hden_cont : Continuous (fun ε ↦ recurDen n z (1 - ε)) := by
    simp_rw [recurDen_def]
    fun_prop
  have hden_at0 : recurDen n z (1 - 0) = D₀ := by
    simp [recurDen_one, D₀]
  have hden_lim : Tendsto (fun ε ↦ recurDen n z (1 - ε)) (nhds 0) (nhds D₀) := by
    rw [← hden_at0]
    exact hden_cont.continuousAt
  have hden_ev : ∀ᶠ ε in nhds 0, D₀ / 2 ≤ recurDen n z (1 - ε) :=
    hden_lim.eventually (le_mem_nhds (half_lt_self hD₀_pos))
  have hden_diff : (fun ε ↦ recurDen n z (1 - ε) - D₀) =O[nhds 0] (fun ε ↦ ε) := by
    have hd1 : HasDerivAt (fun x ↦ ∑ i ∈ range z,
        ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * x ^ i)
        (∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          ((i : ℝ) * (1 : ℝ) ^ (i - 1))) (1 - id (0 : ℝ)) := by
      simpa using hasDerivAt_poly_sum z
        (fun i ↦ (3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) 1
    have hd := hd1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    have h0 : ∑ x ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (x : ℝ) - 1 + (z : ℝ)) = D₀ := by
      simpa [recurDen_def] using hden_at0
    have hd' := hd.isBigO_sub
    refine hd'.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ by simp)
    simp only [Function.comp_apply, sub_zero, one_pow, mul_one, h0]
    rfl
  have hcubic : (fun ε : ℝ ↦ (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - recurDen n z (1 - ε)))
      =O[nhds 0] (fun ε ↦ ε ^ 4) := by
    have h1 : (fun ε : ℝ ↦ (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3) =O[nhds 0] (fun ε ↦ ε ^ 3) :=
      (isBigO_refl _ _).const_mul_left _
    have h2 : (fun ε : ℝ ↦ D₀ - recurDen n z (1 - ε)) =O[nhds 0] (fun ε ↦ ε) :=
      hden_diff.neg_left.congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    refine (h1.mul h2).congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ by ring)
  have hcomb := hnum'.add hcubic
  obtain ⟨C, hC⟩ := hcomb.bound
  rw [eventually_nhds_iff] at hC hden_ev
  obtain ⟨U₁, hU₁, hU₁o, h0U₁⟩ := hC
  obtain ⟨U₂, hU₂, hU₂o, h0U₂⟩ := hden_ev
  refine IsBigO.of_bound (C / (D₀ / 2)) (eventually_nhds_iff.mpr
    ⟨U₁ ∩ U₂, fun ε hε ↦ ?_, hU₁o.inter hU₂o, ⟨h0U₁, h0U₂⟩⟩)
  have hden_ge : D₀ / 2 ≤ recurDen n z (1 - ε) := hU₂ ε hε.2
  have hden_pos : 0 < recurDen n z (1 - ε) := lt_of_lt_of_le (half_pos hD₀_pos) hden_ge
  have hden_ne : recurDen n z (1 - ε) ≠ 0 := ne_of_gt hden_pos
  have hid :
      recurMap n z (1 - ε) - (1 - ε) - ((z : ℝ) ^ 2 - 4) / 60 * ε ^ 3 =
        (recurDiffNum n z ε - D₀ * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 +
          (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - recurDen n z (1 - ε))) /
          recurDen n z (1 - ε) := by
    rw [recurMap_def, recurDiffNum]
    field_simp [hden_ne]
    ring
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |recurDiffNum n z ε - D₀ * (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 +
        (((z : ℝ) ^ 2 - 4) / 60) * ε ^ 3 * (D₀ - recurDen n z (1 - ε))| / recurDen n z (1 - ε)
      ≤ (C * ‖ε ^ 4‖) / (D₀ / 2) := by
        refine div_le_div₀ (le_trans (abs_nonneg _) (hU₁ ε hε.1))
          (hU₁ ε hε.1) (half_pos hD₀_pos) hden_ge
    _ = C / (D₀ / 2) * ‖ε ^ 4‖ := by ring

/-- First-order expansion of the central-spin magnetization around `W = 1 - ε`:
`m_z(1 - ε) = (z(z + 2) / 12) ε + O(ε^2)` (`eq:S-order1`). -/
theorem magnetization_linearization (z : ℕ) :
    (fun ε ↦ magnetization z (1 - ε) - (z : ℝ) * ((z : ℝ) + 2) / 12 * ε)
      =O[nhds 0] (fun ε ↦ ε ^ 2) := by
  set D : ℝ → ℝ := fun ε ↦ ∑ i ∈ range (z + 1), (1 - ε) ^ i
  set N : ℝ → ℝ := fun ε ↦ ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (1 - ε) ^ i
  set c : ℝ := (z : ℝ) * ((z : ℝ) + 2) / 12
  have hD0 : D 0 = (z : ℝ) + 1 := by
    simp [D, Nat.cast_add_one]
  have hN0 : N 0 = 0 := by
    have hm1 := magnetization_one z
    rw [magnetization_def] at hm1
    have hD0_ne : ∑ i ∈ range (z + 1), (1 : ℝ) ^ i ≠ 0 := by
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_one, ne_eq]
      positivity
    simpa [N] using (div_eq_zero_iff.mp hm1).resolve_right hD0_ne
  have hN1 : ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (-(i : ℝ)) = c * D 0 := by
    have hsum_i : 2 * ∑ i ∈ range (z + 1), (i : ℝ) = ((z : ℝ) + 1) * (z : ℝ) := by
      have h := sum_range_id_cast (z + 1)
      push_cast at h
      linarith
    have hsum_i2 : 6 * ∑ i ∈ range (z + 1), (i : ℝ) ^ 2 =
        ((z : ℝ) + 1) * (z : ℝ) * (2 * (z : ℝ) + 1) := by
      have h := sum_range_sq_cast (z + 1)
      push_cast at h
      linarith
    have hexp :
        ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (-(i : ℝ)) =
          (∑ i ∈ range (z + 1), (i : ℝ) ^ 2) - (z : ℝ) / 2 * ∑ i ∈ range (z + 1), (i : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, hD0]
    dsimp [c]
    linear_combination (1 / 6 : ℝ) * hsum_i2 - ((z : ℝ) / 4) * hsum_i
  have hpoly : ∀ ε : ℝ,
      N ε - c * ε * D ε =
        ε ^ 2 * ∑ i ∈ range (z + 1),
          (((z : ℝ) / 2 - (i : ℝ)) * oneSubPowQuadRem i ε -
            c * (ε * oneSubPowQuadRem i ε - (i : ℝ))) := by
    intro ε
    have hdecomp :
        N ε - c * ε * D ε =
          N 0 + (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * (-(i : ℝ)) - c * D 0) * ε +
          ε ^ 2 * ∑ i ∈ range (z + 1),
            (((z : ℝ) / 2 - (i : ℝ)) * oneSubPowQuadRem i ε -
              c * (ε * oneSubPowQuadRem i ε - (i : ℝ))) := by
      dsimp [N, D]
      simp only [sub_zero, one_pow, mul_one, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [one_sub_pow_second_order i ε]
      ring
    rw [hdecomp, hN0, hN1, sub_self, zero_mul, zero_add, zero_add]
  have hcont : Continuous (fun ε ↦ ∑ i ∈ range (z + 1),
      (((z : ℝ) / 2 - (i : ℝ)) * oneSubPowQuadRem i ε -
        c * (ε * oneSubPowQuadRem i ε - (i : ℝ)))) := by
    have hR : ∀ i : ℕ, Continuous (oneSubPowQuadRem i) := continuous_oneSubPowQuadRem
    fun_prop
  have hnum_bigO : (fun ε ↦ N ε - c * ε * D ε) =O[nhds 0] (fun ε ↦ ε ^ 2) := by
    have hbound := (hcont.continuousAt (x := 0)).isBigO_one ℝ
    refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (nhds 0)).mul hbound).congr'
      (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ by ring)
    exact (hpoly ε).symm
  have hD_pos : 0 < D 0 := by rw [hD0]; positivity
  have hD_cont : Continuous D := by dsimp [D]; fun_prop
  have hD_ev : ∀ᶠ ε in nhds 0, D 0 / 2 ≤ D ε :=
    hD_cont.continuousAt.eventually (le_mem_nhds (half_lt_self hD_pos))
  obtain ⟨C, hC⟩ := hnum_bigO.bound
  rw [eventually_nhds_iff] at hC hD_ev
  obtain ⟨U₁, hU₁, hU₁o, h0U₁⟩ := hC
  obtain ⟨U₂, hU₂, hU₂o, h0U₂⟩ := hD_ev
  refine IsBigO.of_bound (C / (D 0 / 2)) (eventually_nhds_iff.mpr
    ⟨U₁ ∩ U₂, fun ε hε ↦ ?_, hU₁o.inter hU₂o, ⟨h0U₁, h0U₂⟩⟩)
  have hD_ge : D 0 / 2 ≤ D ε := hU₂ ε hε.2
  have hD_eps_pos : 0 < D ε := lt_of_lt_of_le (half_pos hD_pos) hD_ge
  have hD_eps_ne : D ε ≠ 0 := ne_of_gt hD_eps_pos
  have hid : magnetization z (1 - ε) - c * ε = (N ε - c * ε * D ε) / D ε := by
    rw [magnetization_def]
    change N ε / D ε - c * ε = (N ε - c * ε * D ε) / D ε
    field_simp [hD_eps_ne]
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hD_eps_pos]
  calc
    |N ε - c * ε * D ε| / D ε ≤ (C * ‖ε ^ 2‖) / (D 0 / 2) :=
      div_le_div₀ (le_trans (abs_nonneg _) (hU₁ ε hε.1)) (hU₁ ε hε.1) (half_pos hD_pos) hD_ge
    _ = C / (D 0 / 2) * ‖ε ^ 2‖ := by ring

/-- Effective inverse correlation length `ξ⁻¹ = (n + 1) log 3 - log(z - 1)` in the disordered
regime `2 ≤ z < 3^{n + 1} + 1` (`eq:mzdecay`). -/
noncomputable def invCorrLength (n z : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.log 3 - Real.log ((z : ℝ) - 1)

lemma invCorrLength_def (n z : ℕ) :
    invCorrLength n z = ((n + 1 : ℕ) : ℝ) * Real.log 3 - Real.log ((z : ℝ) - 1) :=
  rfl

/-- Positivity of `ξ⁻¹` and exponential decay `exp(-M ξ⁻¹) = ((z - 1) / 3^{n + 1})^M` in the
disordered regime `2 ≤ z < 3^{n + 1} + 1` (`eq:mzdecay`). -/
theorem disordered_invCorrLength (n z M : ℕ) (hz2 : 2 ≤ z) (hz : z < 3 ^ (n + 1) + 1) :
    0 < invCorrLength n z ∧
      Real.exp (-(M : ℝ) * invCorrLength n z) =
        (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) ^ M := by
  have hz_sub_pos : (0 : ℝ) < (z : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz2
    linarith
  have hz_lt : (z : ℝ) - 1 < (3 : ℝ) ^ (n + 1) := by
    have : (z : ℝ) < ((3 ^ (n + 1) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hz
    push_cast at this
    linarith
  have hlog_eq : ((n + 1 : ℕ) : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (n + 1)) := by
    rw [Real.log_pow]
  have hpos : 0 < invCorrLength n z := by
    unfold invCorrLength
    rw [hlog_eq, sub_pos]
    exact Real.log_lt_log hz_sub_pos hz_lt
  refine ⟨hpos, ?_⟩
  unfold invCorrLength
  rw [hlog_eq, ← Real.log_div (pow_ne_zero _ (by norm_num)) (ne_of_gt hz_sub_pos)]
  have hinv : Real.log ((3 : ℝ) ^ (n + 1) / ((z : ℝ) - 1)) =
      -Real.log (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) := by
    rw [← Real.log_inv, inv_div]
  have hneg :
      -(M : ℝ) * Real.log ((3 : ℝ) ^ (n + 1) / ((z : ℝ) - 1)) =
        (M : ℝ) * Real.log (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) := by
    rw [hinv]
    ring
  rw [hneg, Real.exp_nat_mul, Real.exp_log (div_pos hz_sub_pos (pow_pos (by norm_num) (n + 1)))]

/-- Algebraic amplitude relations for the critical power-law decay
`W_M ≈ 1 - ((z^2 - 4) M / 30)^{-1/2}` and `m_z(W_M) ≈ (z / 2) sqrt((z + 2) / (z - 2) * 5 / (6 M))`
(`eq:mz-power-law`). -/
theorem marginal_asymptotic_coeffs {z M : ℕ} (hz : 3 ≤ z) (hM : 1 ≤ M) :
    let C : ℝ := ((z : ℝ) ^ 2 - 4) / 60
    1 / Real.sqrt (2 * C * (M : ℝ)) = Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) ∧
      ((z : ℝ) * ((z : ℝ) + 2) / 12) * Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) =
        ((z : ℝ) / 2) * Real.sqrt (((z : ℝ) + 2) / ((z : ℝ) - 2) * (5 / (6 * (M : ℝ)))) := by
  dsimp only
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hz_sub2 : 0 < (z : ℝ) - 2 := by linarith
  have hz_add2 : 0 < (z : ℝ) + 2 := by linarith
  have hz2_sub4 : 0 < (z : ℝ) ^ 2 - 4 := by nlinarith
  have h1 :
      1 / Real.sqrt (2 * (((z : ℝ) ^ 2 - 4) / 60) * (M : ℝ)) =
        Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  refine ⟨h1, ?_⟩
  calc
    ((z : ℝ) * ((z : ℝ) + 2) / 12) * Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
      = ((z : ℝ) / 2) *
          ((((z : ℝ) + 2) / 6) * Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))) := by
        ring
    _ = ((z : ℝ) / 2) *
          (Real.sqrt ((((z : ℝ) + 2) / 6) ^ 2) *
            Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))) := by
        rw [Real.sqrt_sq (by positivity)]
    _ = ((z : ℝ) / 2) *
          Real.sqrt ((((z : ℝ) + 2) / 6) ^ 2 * (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))) := by
        rw [← Real.sqrt_mul (by positivity)]
    _ = ((z : ℝ) / 2) * Real.sqrt (((z : ℝ) + 2) / ((z : ℝ) - 2) * (5 / (6 * (M : ℝ)))) := by
        congr 2
        have hfac : (z : ℝ) ^ 2 - 4 = ((z : ℝ) - 2) * ((z : ℝ) + 2) := by ring
        rw [hfac]
        field_simp [ne_of_gt hz_sub2, ne_of_gt hz_add2, show (M : ℝ) ≠ 0 by positivity]
        norm_num

/-- Specialization of the critical magnetization amplitude at `z = 4` (`n = 0`):
`(4 / 2) sqrt((4 + 2) / (4 - 2) * 5 / (6 M)) = sqrt(10 / M)` (Section 2.2). -/
theorem marginal_asymptotic_coeff_four (M : ℕ) :
    ((4 : ℝ) / 2) * Real.sqrt (((4 : ℝ) + 2) / ((4 : ℝ) - 2) * (5 / (6 * (M : ℝ)))) =
      Real.sqrt (10 / (M : ℝ)) := by
  have h1 : ((4 : ℝ) + 2) / ((4 : ℝ) - 2) * (5 / (6 * (M : ℝ))) = 5 / (2 * (M : ℝ)) := by ring
  have h2 : (4 : ℝ) / 2 = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h1, h2, ← Real.sqrt_mul (by norm_num)]
  congr 1
  ring

end Papers.arxiv_2103_11819
