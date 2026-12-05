module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Altın, "Loxodromes on Twisted
   Surfaces in Euclidean 3-Space", arXiv:2111.10185v1, https://arxiv.org/abs/2111.10185v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.ArithmeticGeometricMean
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.AGM.SecondKind
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Numerical Bounds for Loxodrome Examples on Twisted Surfaces

This module establishes rigorous rational interval enclosures for the closed-form endpoints,
special values, and arc lengths appearing in the three loxodrome examples of Mustafa Altın,
*Loxodromes on Twisted Surfaces in Euclidean 3-Space* (`arXiv:2111.10185v1`):

1. **First example (`φ = π / 6`, `k = 2 / √5`)**: three-step AGM enclosure of
   `legendreEc (2 / √5)` via Gauss's formula and the second-kind AGM series, together with
   degree-7 Taylor bounds on `Real.exp` after eightfold argument scaling to bound `ex1YMax`,
   `ex1YMin`, and `ex1ArcLenVal`.
2. **Second example (`φ = π / 4`, `x ∈ (-π, π)`)**: degree-9 Taylor bounds on `Real.arctan`
   combined with `Real.arctan_inv_of_pos` to bound `Real.arctan π`, `ex2YMax`, `2 * arctan (-π)`,
   and `ex2ArcLenVal`.
3. **Third example (`θ = π / 3`, `y ∈ (π / 16, 2π / 3)`)**: exact nested-radical evaluations of
   `Real.cos (π / 8)`, `Real.sin (π / 16)`, and `Real.sin (2 * π / 3)`, together with logarithmic
   interval enclosures via `Real.exp` bounds for `ex3XAtPiDiv16`, `ex3XAtTwoPiDiv3`, and
   `ex3ArcLenVal`.

## Main declarations

- `Papers.arxiv_2111_10185.ex1YMax`, `ex1YMin`, `ex1ArcLenVal`,
  `legendreEc_two_div_sqrt_five_bounds`, `ex1YMin_mem_Ioo`, `ex1YMax_mem_Ioo`,
  `ex1ArcLenVal_mem_Ioo`
- `Papers.arxiv_2111_10185.ex2YMax`, `ex2ArcLenVal`, `arctan_pi_mem_Ioo`, `ex2YMax_mem_Ioo`,
  `neg_ex2YMax_mem_Ioo`, `ex2ArcLenVal_mem_Ioo`
- `Papers.arxiv_2111_10185.ex3XAtPiDiv16`, `ex3XAtTwoPiDiv3`, `ex3ArcLenVal`,
  `cos_pi_div_eight_eq`, `sin_pi_div_sixteen_eq`, `sin_two_pi_div_three_eq`,
  `ex3XAtPiDiv16_mem_Ioo`, `ex3XAtTwoPiDiv3_mem_Ioo`, `ex3ArcLenVal_mem_Ioo`

## Source correspondence

- `LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex`:
  Example 1 (Eqs. `(2.12)`, `(2.13)`), Example 2 (Eqs. `(2.17)`, `(2.18)`), and
  Example 3 (Eqs. `(2.26)`, `(2.27)`).

## Axioms

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_10185

open Real Set
open scoped NNReal

/-! ### Private analytic approximation helpers -/

private theorem sqrt_mem_Ioo_of_sq {x a b : ℝ} (hb : 0 < b)
    (hlo : a ^ 2 < x) (hhi : x < b ^ 2) : √x ∈ Ioo a b :=
  ⟨Real.lt_sqrt_of_sq_lt hlo, (Real.sqrt_lt' hb).2 hhi⟩

private noncomputable def expPoly7 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

private theorem expPoly7_def (x : ℝ) :
    expPoly7 x =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 / 5040 := by
  rw [expPoly7]

private theorem exp_sub_poly7_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - expPoly7 x| ≤ |x| ^ 8 / 35840 := by
  have hbd := Real.exp_bound hx (by decide : 0 < 8)
  have hsum : (∑ m ∈ Finset.range 8, x ^ m / m.factorial) = expPoly7 x := by
    rw [expPoly7_def]
    simp [Finset.sum_range_succ, Nat.factorial]
  have hrem : |x| ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℕ) : ℝ)) =
      |x| ^ 8 / 35840 := by
    norm_num [Nat.factorial]
    ring
  rwa [hsum, hrem] at hbd

private theorem exp_bounds_of_abs_le_eight {x : ℝ} (hx : |x| ≤ 8)
    (hpos : 0 ≤ expPoly7 (x / 8) - |x / 8| ^ 8 / 35840) :
    (expPoly7 (x / 8) - |x / 8| ^ 8 / 35840) ^ 8 ≤ Real.exp x ∧
      Real.exp x ≤ (expPoly7 (x / 8) + |x / 8| ^ 8 / 35840) ^ 8 := by
  have hu : |x / 8| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hbd := abs_sub_le_iff.1 (exp_sub_poly7_le hu)
  have hexp : Real.exp x = (Real.exp (x / 8)) ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  refine ⟨pow_le_pow_left₀ hpos ?_ 8, pow_le_pow_left₀ (Real.exp_pos _).le ?_ 8⟩
  · linarith [hbd.2]
  · linarith [hbd.1]

private noncomputable def arctanPoly9Lo (t : ℝ) : ℝ :=
  t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7

private theorem arctanPoly9Lo_def (t : ℝ) :
    arctanPoly9Lo t = t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 := by
  rw [arctanPoly9Lo]

private theorem hasDerivAt_arctanPoly9Lo (x : ℝ) :
    HasDerivAt arctanPoly9Lo (1 - x ^ 2 + x ^ 4 - x ^ 6) x := by
  have hfn : arctanPoly9Lo = fun t : ℝ ↦ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 :=
    funext arctanPoly9Lo_def
  rw [hfn]
  have h1 := hasDerivAt_id x
  have h3 := (hasDerivAt_pow 3 x).div_const 3
  have h5 := (hasDerivAt_pow 5 x).div_const 5
  have h7 := (hasDerivAt_pow 7 x).div_const 7
  convert ((h1.sub h3).add h5).sub h7 using 1
  · ext t; simp
  · norm_num

private theorem arctan_ge_poly9 {t : ℝ} (ht : 0 ≤ t) :
    arctanPoly9Lo t ≤ Real.arctan t := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan x - arctanPoly9Lo x
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 8 / (1 + x ^ 2)) x := by
    intro x
    convert (Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanPoly9Lo x) using 1
    have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ by rw [(hderiv x).deriv]; positivity)
  have h0 := hmono ht
  dsimp only [f] at h0
  rw [Real.arctan_zero, arctanPoly9Lo_def] at h0
  linarith

private theorem arctan_le_poly9_add {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ arctanPoly9Lo t + t ^ 9 / 9 := by
  let g : ℝ → ℝ := fun x ↦ arctanPoly9Lo x + x ^ 9 / 9 - Real.arctan x
  have hderiv : ∀ x : ℝ, HasDerivAt g (x ^ 10 / (1 + x ^ 2)) x := by
    intro x
    have h9 := (hasDerivAt_pow 9 x).div_const 9
    convert ((hasDerivAt_arctanPoly9Lo x).add h9).sub (Real.hasDerivAt_arctan x) using 1
    have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ by rw [(hderiv x).deriv]; positivity)
  have h0 := hmono ht
  dsimp only [g] at h0
  rw [Real.arctan_zero, arctanPoly9Lo_def] at h0
  linarith

/-! ### Example 1: Elliptic integral and exponential bounds -/

/-- Upper endpoint value of `y(x)` on `(-2π, 2π)` for the first twisted-surface loxodrome. -/
noncomputable def ex1YMax : ℝ :=
  Real.exp (2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5))

/-- Defining formula for `ex1YMax`. -/
theorem ex1YMax_def :
    ex1YMax = Real.exp (2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5)) := by
  rw [ex1YMax]

/-- Lower endpoint value of `y(x)` on `(-2π, 2π)` for the first twisted-surface loxodrome. -/
noncomputable def ex1YMin : ℝ :=
  Real.exp (-(2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5)))

/-- Defining formula for `ex1YMin`. -/
theorem ex1YMin_def :
    ex1YMin = Real.exp (-(2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5))) := by
  rw [ex1YMin]

/-- Exact closed-form arc length of the first twisted-surface loxodrome over `(-2π, 2π)`. -/
noncomputable def ex1ArcLenVal : ℝ :=
  2 * (ex1YMax - ex1YMin)

/-- Defining formula for `ex1ArcLenVal`. -/
theorem ex1ArcLenVal_def :
    ex1ArcLenVal = 2 * (ex1YMax - ex1YMin) := by
  rw [ex1ArcLenVal]

private noncomputable def agmTerm (b : ℝ≥0) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n *
    (((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
      ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2)

private theorem agmTerm_def (b : ℝ≥0) (n : ℕ) :
    agmTerm b n =
      (2 : ℝ) ^ n *
        (((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
          ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2) := by
  rw [agmTerm]

private theorem agmTerm_nonneg (b : ℝ≥0) (n : ℕ) : 0 ≤ agmTerm b n := by
  rw [agmTerm_def]
  exact mul_nonneg (by positivity)
    (sub_nonneg.2 (NNReal.agmSequences_fst_sq_le_snd_sq 1 b n n))

private theorem agmTerm_step_le (b : ℝ≥0) (n : ℕ) :
    agmTerm b (n + 1) ≤ (1 / 2 : ℝ) * agmTerm b n := by
  rw [agmTerm_def, agmTerm_def, NNReal.agmSequences_succ_snd_sq_sub_fst_sq]
  have hle : ((NNReal.agmSequences 1 b n).1 : ℝ) ≤
      ((NNReal.agmSequences 1 b n).2 : ℝ) :=
    NNReal.coe_le_coe.2 (NNReal.agmSequences_fst_le_snd n n)
  have hnonneg : 0 ≤ ((NNReal.agmSequences 1 b n).1 : ℝ) := NNReal.coe_nonneg _
  have hsq : (((NNReal.agmSequences 1 b n).2 : ℝ) -
      ((NNReal.agmSequences 1 b n).1 : ℝ)) ^ 2 ≤
      ((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
        ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2 := by
    nlinarith
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n / 2 := by positivity
  calc
    (2 : ℝ) ^ (n + 1) *
        ((((NNReal.agmSequences 1 b n).2 : ℝ) -
          ((NNReal.agmSequences 1 b n).1 : ℝ)) ^ 2 / 4)
      = (2 : ℝ) ^ n / 2 *
          (((NNReal.agmSequences 1 b n).2 : ℝ) -
            ((NNReal.agmSequences 1 b n).1 : ℝ)) ^ 2 := by
        rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ n / 2 *
          (((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2) := by
        gcongr
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ n *
          (((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2)) := by ring

private theorem agmTerm_tsum_bounds (b : ℝ≥0) (hSum : Summable (agmTerm b)) :
    agmTerm b 0 + agmTerm b 1 ≤ ∑' n, agmTerm b n ∧
      ∑' n, agmTerm b n ≤ agmTerm b 0 + agmTerm b 1 + 2 * agmTerm b 2 := by
  have htail_le : ∀ m, agmTerm b (m + 2) ≤ (1 / 2 : ℝ) ^ m * agmTerm b 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        agmTerm b (m + 1 + 2) = agmTerm b (m + 2 + 1) := by ring_nf
        _ ≤ (1 / 2 : ℝ) * agmTerm b (m + 2) := agmTerm_step_le b (m + 2)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * agmTerm b 2) := by gcongr
        _ = (1 / 2 : ℝ) ^ (m + 1) * agmTerm b 2 := by rw [pow_succ']; ring
  have h_split : ∑' n, agmTerm b n =
      agmTerm b 0 + agmTerm b 1 + ∑' m, agmTerm b (m + 2) := by
    have hs := hSum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
    exact hs.symm
  have h_tail_nonneg : 0 ≤ ∑' m, agmTerm b (m + 2) :=
    tsum_nonneg fun m ↦ agmTerm_nonneg b (m + 2)
  have h_tail_upper : ∑' m, agmTerm b (m + 2) ≤ 2 * agmTerm b 2 := by
    have hsum_shift : Summable (fun m ↦ agmTerm b (m + 2)) :=
      (summable_nat_add_iff 2).2 hSum
    have hsum_geom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * agmTerm b 2) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (agmTerm b 2)
    calc
      ∑' m, agmTerm b (m + 2) ≤ ∑' m, (1 / 2 : ℝ) ^ m * agmTerm b 2 :=
        hsum_shift.tsum_le_tsum htail_le hsum_geom
      _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * agmTerm b 2 := tsum_mul_right
      _ = 2 * agmTerm b 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  exact ⟨by linarith, by linarith⟩

private theorem agm_sqrt_one_fifth_step_bounds (b : ℝ≥0) (hb : (b : ℝ) = √(1 / 5)) :
    (0.695901 : ℝ) < (NNReal.agm 1 b : ℝ) ∧ (NNReal.agm 1 b : ℝ) < 0.695904 ∧
      (0.0778981 : ℝ) < agmTerm b 0 + agmTerm b 1 ∧
      agmTerm b 0 + agmTerm b 1 + 2 * agmTerm b 2 < 0.0778993 := by
  have hs_bd : √(1 / 5 : ℝ) ∈ Ioo (0.447213 : ℝ) 0.447214 :=
    sqrt_mem_Ioo_of_sq (by norm_num) (by norm_num) (by norm_num)
  have hg0_eq : ((NNReal.agmSequences 1 b 0).1 : ℝ) = √(√(1 / 5 : ℝ)) := by
    rw [NNReal.agmSequences_zero, Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_one, one_mul, hb]
  have ha0_eq : ((NNReal.agmSequences 1 b 0).2 : ℝ) = (1 + √(1 / 5 : ℝ)) / 2 := by
    rw [NNReal.agmSequences_zero, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat, hb]
  have hg0_bd : ((NNReal.agmSequences 1 b 0).1 : ℝ) ∈ Ioo (0.668739 : ℝ) 0.668741 := by
    rw [hg0_eq]
    exact sqrt_mem_Ioo_of_sq (by norm_num)
      (by linarith only [hs_bd.1, show (0.668739 : ℝ) ^ 2 < 0.447213 by norm_num])
      (by linarith only [hs_bd.2, show (0.447214 : ℝ) < 0.668741 ^ 2 by norm_num])
  have ha0_bd : ((NNReal.agmSequences 1 b 0).2 : ℝ) ∈ Ioo (0.7236065 : ℝ) 0.723607 := by
    rw [ha0_eq]
    exact ⟨by linarith only [hs_bd.1], by linarith only [hs_bd.2]⟩
  have hg1_eq : ((NNReal.agmSequences 1 b 1).1 : ℝ) =
      √(((NNReal.agmSequences 1 b 0).1 : ℝ) * ((NNReal.agmSequences 1 b 0).2 : ℝ)) := by
    rw [NNReal.agmSequences_succ', Real.coe_sqrt, NNReal.coe_mul]
  have ha1_eq : ((NNReal.agmSequences 1 b 1).2 : ℝ) =
      (((NNReal.agmSequences 1 b 0).1 : ℝ) + ((NNReal.agmSequences 1 b 0).2 : ℝ)) / 2 := by
    rw [NNReal.agmSequences_succ', NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  have hg1_bd : ((NNReal.agmSequences 1 b 1).1 : ℝ) ∈ Ioo (0.695632 : ℝ) 0.695634 := by
    rw [hg1_eq]
    refine sqrt_mem_Ioo_of_sq (by norm_num) ?_ ?_
    · have hm := mul_lt_mul'' hg0_bd.1 ha0_bd.1 (by norm_num) (by norm_num)
      linarith only [hm, show (0.695632 : ℝ) ^ 2 < 0.668739 * 0.7236065 by norm_num]
    · have hm := mul_lt_mul'' hg0_bd.2 ha0_bd.2
        (by linarith only [hg0_bd.1]) (by linarith only [ha0_bd.1])
      linarith only [hm, show (0.668741 : ℝ) * 0.723607 < 0.695634 ^ 2 by norm_num]
  have ha1_bd : ((NNReal.agmSequences 1 b 1).2 : ℝ) ∈ Ioo (0.696172 : ℝ) 0.696174 := by
    rw [ha1_eq]
    exact ⟨by linarith only [hg0_bd.1, ha0_bd.1], by linarith only [hg0_bd.2, ha0_bd.2]⟩
  have hg2_eq : ((NNReal.agmSequences 1 b 2).1 : ℝ) =
      √(((NNReal.agmSequences 1 b 1).1 : ℝ) * ((NNReal.agmSequences 1 b 1).2 : ℝ)) := by
    rw [NNReal.agmSequences_succ', Real.coe_sqrt, NNReal.coe_mul]
  have ha2_eq : ((NNReal.agmSequences 1 b 2).2 : ℝ) =
      (((NNReal.agmSequences 1 b 1).1 : ℝ) + ((NNReal.agmSequences 1 b 1).2 : ℝ)) / 2 := by
    rw [NNReal.agmSequences_succ', NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  have hg2_lo : (0.695901 : ℝ) < ((NNReal.agmSequences 1 b 2).1 : ℝ) := by
    rw [hg2_eq]
    apply Real.lt_sqrt_of_sq_lt
    have hm := mul_lt_mul'' hg1_bd.1 ha1_bd.1 (by norm_num) (by norm_num)
    linarith only [hm, show (0.695901 : ℝ) ^ 2 < 0.695632 * 0.696172 by norm_num]
  have ha2_hi : ((NNReal.agmSequences 1 b 2).2 : ℝ) < 0.695904 := by
    rw [ha2_eq]
    linarith only [hg1_bd.2, ha1_bd.2]
  have hM_lo : (0.695901 : ℝ) < (NNReal.agm 1 b : ℝ) :=
    lt_of_lt_of_le hg2_lo (NNReal.coe_le_coe.2 (NNReal.agmSequences_fst_le_agm 2))
  have hM_hi : (NNReal.agm 1 b : ℝ) < 0.695904 :=
    lt_of_le_of_lt (NNReal.coe_le_coe.2 (NNReal.agm_le_agmSequences_snd 2)) ha2_hi
  have hT0_eq : agmTerm b 0 = (1 - √(1 / 5 : ℝ)) ^ 2 / 4 := by
    rw [agmTerm_def, pow_zero, one_mul, ha0_eq, hg0_eq]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    ring
  have hT1_eq : agmTerm b 1 =
      (((NNReal.agmSequences 1 b 0).2 : ℝ) -
        ((NNReal.agmSequences 1 b 0).1 : ℝ)) ^ 2 / 2 := by
    rw [agmTerm_def, pow_one, NNReal.agmSequences_succ_snd_sq_sub_fst_sq]
    ring
  have hT2_eq : agmTerm b 2 =
      (((NNReal.agmSequences 1 b 1).2 : ℝ) -
        ((NNReal.agmSequences 1 b 1).1 : ℝ)) ^ 2 := by
    rw [agmTerm_def, NNReal.agmSequences_succ_snd_sq_sub_fst_sq]
    ring
  have hT0_lo : (0.0763930 : ℝ) < agmTerm b 0 := by
    rw [hT0_eq]
    have h1 : (0.552786 : ℝ) < 1 - √(1 / 5 : ℝ) := by linarith only [hs_bd.2]
    nlinarith only [h1, show (0.0763930 : ℝ) < 0.552786 ^ 2 / 4 by norm_num]
  have hT0_hi : agmTerm b 0 < 0.0763934 := by
    rw [hT0_eq]
    have h1 : 0 < 1 - √(1 / 5 : ℝ) := by linarith only [hs_bd.2]
    have h2 : 1 - √(1 / 5 : ℝ) < 0.552787 := by linarith only [hs_bd.1]
    nlinarith only [h1, h2, show (0.552787 : ℝ) ^ 2 / 4 < 0.0763934 by norm_num]
  have hT1_lo : (0.0015051 : ℝ) < agmTerm b 1 := by
    rw [hT1_eq]
    have h1 : (0.0548655 : ℝ) <
        ((NNReal.agmSequences 1 b 0).2 : ℝ) -
          ((NNReal.agmSequences 1 b 0).1 : ℝ) := by
      linarith only [ha0_bd.1, hg0_bd.2]
    nlinarith only [h1, show (0.0015051 : ℝ) < 0.0548655 ^ 2 / 2 by norm_num]
  have hT1_hi : agmTerm b 1 < 0.0015053 := by
    rw [hT1_eq]
    have h1 : 0 < ((NNReal.agmSequences 1 b 0).2 : ℝ) -
        ((NNReal.agmSequences 1 b 0).1 : ℝ) := by
      linarith only [ha0_bd.1, hg0_bd.2]
    have h2 : ((NNReal.agmSequences 1 b 0).2 : ℝ) -
        ((NNReal.agmSequences 1 b 0).1 : ℝ) < 0.054868 := by
      linarith only [ha0_bd.2, hg0_bd.1]
    nlinarith only [h1, h2, show (0.054868 : ℝ) ^ 2 / 2 < 0.0015053 by norm_num]
  have hT2_hi : agmTerm b 2 < 0.0000003 := by
    rw [hT2_eq]
    have h1 : 0 ≤ ((NNReal.agmSequences 1 b 1).2 : ℝ) -
        ((NNReal.agmSequences 1 b 1).1 : ℝ) :=
      sub_nonneg.2 (NNReal.coe_le_coe.2 (NNReal.agmSequences_fst_le_snd 1 1))
    have h2 : ((NNReal.agmSequences 1 b 1).2 : ℝ) -
        ((NNReal.agmSequences 1 b 1).1 : ℝ) < 0.000542 := by
      linarith only [ha1_bd.2, hg1_bd.1]
    nlinarith only [h1, h2, show (0.000542 : ℝ) ^ 2 < 0.0000003 by norm_num]
  exact ⟨hM_lo, hM_hi, by linarith only [hT0_lo, hT1_lo],
    by linarith only [hT0_hi, hT1_hi, hT2_hi]⟩

private theorem legendreEc_two_div_sqrt_five_tight :
    (1.178486 : ℝ) < TauCeti.Real.legendreEc (2 / √5) ∧
      TauCeti.Real.legendreEc (2 / √5) < 1.178495 := by
  have hk_sq : (2 / √5 : ℝ) ^ 2 = 4 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hk_lt : (2 / √5 : ℝ) ^ 2 < 1 := by rw [hk_sq]; norm_num
  have h1sub : 1 - (2 / √5 : ℝ) ^ 2 = 1 / 5 := by rw [hk_sq]; norm_num
  let b : ℝ≥0 := NNReal.sqrt (Real.toNNReal (1 - (2 / √5 : ℝ) ^ 2))
  have hb_coe : (b : ℝ) = √(1 / 5) := by
    dsimp only [b]
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (by linarith only [hk_lt]), h1sub]
  have hb_eq : (√(1 - (2 / √5 : ℝ) ^ 2)).toNNReal = b := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), hb_coe, h1sub]
  obtain ⟨hM_lo, hM_hi, hS_lo0, hS_hi0⟩ := agm_sqrt_one_fifth_step_bounds b hb_coe
  have hK_eq : TauCeti.Real.legendreK (2 / √5) = π / (2 * (NNReal.agm 1 b : ℝ)) := by
    rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk_lt, hb_eq]
  have hK_lo : (3.141592 : ℝ) / (2 * 0.695904) < TauCeti.Real.legendreK (2 / √5) := by
    rw [hK_eq]
    exact div_lt_div₀ Real.pi_gt_d6 (by linarith) (by positivity) (by linarith)
  have hK_hi : TauCeti.Real.legendreK (2 / √5) < (3.141593 : ℝ) / (2 * 0.695901) := by
    rw [hK_eq]
    exact div_lt_div₀ Real.pi_lt_d6 (by linarith) (by positivity) (by linarith)
  have hfun : agmTerm b = fun n ↦ (2 : ℝ) ^ n *
      (((NNReal.agmSequences 1 b n).2 : ℝ) ^ 2 -
        ((NNReal.agmSequences 1 b n).1 : ℝ) ^ 2) :=
    funext (agmTerm_def b)
  have hSum : Summable (agmTerm b) := by
    rw [hfun]
    exact (TauCeti.Real.hasSum_legendreEc_agm hk_lt).summable
  obtain ⟨hT_lo, hT_hi⟩ := agmTerm_tsum_bounds b hSum
  have hE_eq : TauCeti.Real.legendreEc (2 / √5) =
      TauCeti.Real.legendreK (2 / √5) * (1 - (2 / √5 : ℝ) ^ 2 / 2 - ∑' n, agmTerm b n) := by
    rw [hfun]
    exact TauCeti.Real.legendreEc_eq_agm_tsum hk_lt
  have hF_lo : (0.5221007 : ℝ) < 1 - (2 / √5 : ℝ) ^ 2 / 2 - ∑' n, agmTerm b n := by
    rw [hk_sq]; linarith only [hT_hi, hS_hi0]
  have hF_hi : 1 - (2 / √5 : ℝ) ^ 2 / 2 - ∑' n, agmTerm b n < (0.5221019 : ℝ) := by
    rw [hk_sq]; linarith only [hT_lo, hS_lo0]
  have hE_lo : (3.141592 : ℝ) / (2 * 0.695904) * 0.5221007 <
      TauCeti.Real.legendreEc (2 / √5) := by
    rw [hE_eq]
    exact mul_lt_mul'' hK_lo hF_lo (by norm_num) (by norm_num)
  have hE_hi : TauCeti.Real.legendreEc (2 / √5) <
      (3.141593 : ℝ) / (2 * 0.695901) * 0.5221019 := by
    rw [hE_eq]
    exact mul_lt_mul'' hK_hi hF_hi (by linarith) (by linarith)
  exact ⟨by linarith only [hE_lo,
      show (1.178486 : ℝ) < 3.141592 / (2 * 0.695904) * 0.5221007 by norm_num],
    by linarith only [hE_hi,
      show (3.141593 : ℝ) / (2 * 0.695901) * 0.5221019 < 1.178495 by norm_num]⟩

/-- Rational enclosure of the complete elliptic integral of the second kind at modulus
`2 / √5`. -/
theorem legendreEc_two_div_sqrt_five_bounds :
    (1.17848 : ℝ) < TauCeti.Real.legendreEc (2 / √5) ∧
      TauCeti.Real.legendreEc (2 / √5) < 1.17850 := by
  obtain ⟨hlo, hhi⟩ := legendreEc_two_div_sqrt_five_tight
  exact ⟨by linarith, by linarith⟩

private theorem ex1_exponent_mem_Ioo :
    2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5) ∈ Ioo (3.04283 : ℝ) 3.04287 := by
  have hc_bd : 2 * √(5 / 3) ∈ Ioo (2.581988 : ℝ) 2.581989 := by
    have h2 : (2 : ℝ) = √4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have heq : 2 * √(5 / 3) = √(20 / 3) := by
      rw [h2, ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [heq]
    exact sqrt_mem_Ioo_of_sq (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hE_lo, hE_hi⟩ := legendreEc_two_div_sqrt_five_tight
  have hprod_lo : (2.581988 : ℝ) * 1.178486 <
      2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5) :=
    mul_lt_mul'' hc_bd.1 hE_lo (by norm_num) (by norm_num)
  have hprod_hi : 2 * √(5 / 3) * TauCeti.Real.legendreEc (2 / √5) <
      (2.581989 : ℝ) * 1.178495 :=
    mul_lt_mul'' hc_bd.2 hE_hi (by linarith [hc_bd.1]) (by linarith)
  exact ⟨by linarith [show (3.04283 : ℝ) < 2.581988 * 1.178486 by norm_num],
    by linarith [show (2.581989 : ℝ) * 1.178495 < 3.04287 by norm_num]⟩

private theorem ex1YMax_tight : ex1YMax ∈ Ioo (20.9644 : ℝ) 20.9654 := by
  obtain ⟨hu_lo, hu_hi⟩ := ex1_exponent_mem_Ioo
  have hlo := (exp_bounds_of_abs_le_eight (x := 3.04283) (by norm_num)
    (by rw [expPoly7_def]; norm_num)).1
  have hhi := (exp_bounds_of_abs_le_eight (x := 3.04287) (by norm_num)
    (by rw [expPoly7_def]; norm_num)).2
  rw [expPoly7_def] at hlo hhi
  have hexp_lo : (20.9644 : ℝ) < Real.exp 3.04283 :=
    lt_of_lt_of_le (by norm_num) hlo
  have hexp_hi : Real.exp 3.04287 < 20.9654 :=
    lt_of_le_of_lt hhi (by norm_num)
  rw [ex1YMax_def]
  exact ⟨hexp_lo.trans (Real.exp_lt_exp.2 hu_lo), (Real.exp_lt_exp.2 hu_hi).trans hexp_hi⟩

/-- Interval enclosure for the upper endpoint `ex1YMax`. -/
theorem ex1YMax_mem_Ioo : ex1YMax ∈ Ioo (20.964 : ℝ) 20.966 := by
  obtain ⟨hlo, hhi⟩ := ex1YMax_tight
  exact ⟨by linarith, by linarith⟩

/-- Interval enclosure for the lower endpoint `ex1YMin`. -/
theorem ex1YMin_mem_Ioo : ex1YMin ∈ Ioo (0.04769 : ℝ) 0.04770 := by
  have hinv : ex1YMin = ex1YMax⁻¹ := by
    rw [ex1YMin_def, ex1YMax_def, Real.exp_neg]
  obtain ⟨hlo, hhi⟩ := ex1YMax_tight
  rw [hinv]
  refine ⟨?_, ?_⟩
  · have h1 : (0.04769 : ℝ) < (20.9654 : ℝ)⁻¹ := by norm_num
    exact h1.trans (inv_strictAnti₀ (by positivity) hhi)
  · have h2 : (20.9644 : ℝ)⁻¹ < 0.04770 := by norm_num
    exact (inv_strictAnti₀ (by norm_num) hlo).trans h2

/-- Interval enclosure for the arc length `ex1ArcLenVal`. -/
theorem ex1ArcLenVal_mem_Ioo : ex1ArcLenVal ∈ Ioo (41.833 : ℝ) 41.836 := by
  obtain ⟨hmax_lo, hmax_hi⟩ := ex1YMax_tight
  obtain ⟨hmin_lo, hmin_hi⟩ := ex1YMin_mem_Ioo
  rw [ex1ArcLenVal_def]
  exact ⟨by linarith, by linarith⟩

/-! ### Example 2: Arctangent of `π` and loxodrome bounds -/

/-- Upper endpoint `2 * arctan π` of the `y`-interval for the second loxodrome. -/
noncomputable def ex2YMax : ℝ :=
  2 * Real.arctan π

/-- Defining formula for `ex2YMax`. -/
theorem ex2YMax_def : ex2YMax = 2 * Real.arctan π := by
  rw [ex2YMax]

/-- Exact closed-form arc length of the second loxodrome on `(-π, π)`. -/
noncomputable def ex2ArcLenVal : ℝ :=
  4 * √2 * Real.arctan π

/-- Defining formula for `ex2ArcLenVal`. -/
theorem ex2ArcLenVal_def : ex2ArcLenVal = 4 * √2 * Real.arctan π := by
  rw [ex2ArcLenVal]

private theorem arctan_pi_tight : Real.arctan π ∈ Ioo (1.26262 : ℝ) 1.26264 := by
  have hpi_inv : Real.arctan π = π / 2 - Real.arctan (1 / π) := by
    have h := Real.arctan_inv_of_pos Real.pi_pos
    rw [one_div, h, sub_sub_cancel]
  have ht_lo : (0.3183098 : ℝ) < 1 / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d6]
  have ht_hi : 1 / π < (0.3183100 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d6]
  have hatan_lo : (0.308165 : ℝ) < Real.arctan (1 / π) := by
    have h1 := arctan_ge_poly9 (t := 0.3183098) (by norm_num)
    rw [arctanPoly9Lo_def] at h1
    have h2 : (0.308165 : ℝ) <
        0.3183098 - 0.3183098 ^ 3 / 3 + 0.3183098 ^ 5 / 5 - 0.3183098 ^ 7 / 7 := by
      norm_num
    exact h2.trans_le (h1.trans (Real.arctan_mono ht_lo.le))
  have hatan_hi : Real.arctan (1 / π) < 0.308170 := by
    have h1 := arctan_le_poly9_add (t := 0.3183100) (by norm_num)
    rw [arctanPoly9Lo_def] at h1
    have h2 : 0.3183100 - 0.3183100 ^ 3 / 3 + 0.3183100 ^ 5 / 5 - 0.3183100 ^ 7 / 7 +
        (0.3183100 : ℝ) ^ 9 / 9 < 0.308170 := by
      norm_num
    exact ((Real.arctan_mono ht_hi.le).trans h1).trans_lt h2
  rw [hpi_inv]
  exact ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

/-- Interval enclosure for `Real.arctan π`. -/
theorem arctan_pi_mem_Ioo : Real.arctan π ∈ Ioo (1.2626 : ℝ) 1.2627 := by
  obtain ⟨hlo, hhi⟩ := arctan_pi_tight
  exact ⟨by linarith, by linarith⟩

/-- Interval enclosure for the upper endpoint `ex2YMax`. -/
theorem ex2YMax_mem_Ioo : ex2YMax ∈ Ioo (2.5252 : ℝ) 2.5254 := by
  obtain ⟨hlo, hhi⟩ := arctan_pi_mem_Ioo
  rw [ex2YMax_def]
  exact ⟨by linarith, by linarith⟩

/-- Interval enclosure for the lower endpoint `2 * Real.arctan (-π)`. -/
theorem neg_ex2YMax_mem_Ioo : 2 * Real.arctan (-π) ∈ Ioo (-2.5254 : ℝ) (-2.5252) := by
  obtain ⟨hlo, hhi⟩ := ex2YMax_mem_Ioo
  rw [ex2YMax_def] at hlo hhi
  rw [Real.arctan_neg, mul_neg]
  exact ⟨by linarith, by linarith⟩

/-- Interval enclosure for the arc length `ex2ArcLenVal`. -/
theorem ex2ArcLenVal_mem_Ioo : ex2ArcLenVal ∈ Ioo (7.142 : ℝ) 7.143 := by
  have hs2 : √2 ∈ Ioo (1.41421 : ℝ) 1.41422 :=
    sqrt_mem_Ioo_of_sq (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hat_lo, hat_hi⟩ := arctan_pi_tight
  rw [ex2ArcLenVal_def]
  have hlo : 4 * (1.41421 : ℝ) * 1.26262 < 4 * √2 * Real.arctan π := by
    have h1 : (0 : ℝ) < 4 * 1.41421 := by norm_num
    have h2 : 4 * (1.41421 : ℝ) < 4 * √2 := by linarith [hs2.1]
    exact mul_lt_mul'' h2 hat_lo h1.le (by norm_num)
  have hhi : 4 * √2 * Real.arctan π < 4 * (1.41422 : ℝ) * 1.26264 := by
    have h1 : 4 * √2 < 4 * (1.41422 : ℝ) := by linarith [hs2.2]
    exact mul_lt_mul'' h1 hat_hi (by linarith [hs2.1]) (by linarith)
  exact ⟨by linarith [show (7.142 : ℝ) < 4 * 1.41421 * 1.26262 by norm_num],
    by linarith [show 4 * (1.41422 : ℝ) * 1.26264 < 7.143 by norm_num]⟩

/-! ### Example 3: Half-angle radicals and logarithmic bounds -/

/-- Lower endpoint value `x(π / 16)` for the third loxodrome. -/
noncomputable def ex3XAtPiDiv16 : ℝ :=
  2 * √2 * Real.log (Real.sin (π / 16)) * Real.tan (π / 3)

/-- Defining formula for `ex3XAtPiDiv16`. -/
theorem ex3XAtPiDiv16_def :
    ex3XAtPiDiv16 = 2 * √2 * Real.log (Real.sin (π / 16)) * Real.tan (π / 3) := by
  rw [ex3XAtPiDiv16]

/-- Upper endpoint value `x(2π / 3)` for the third loxodrome. -/
noncomputable def ex3XAtTwoPiDiv3 : ℝ :=
  2 * √2 * Real.log (Real.sin (2 * π / 3)) * Real.tan (π / 3)

/-- Defining formula for `ex3XAtTwoPiDiv3`. -/
theorem ex3XAtTwoPiDiv3_def :
    ex3XAtTwoPiDiv3 = 2 * √2 * Real.log (Real.sin (2 * π / 3)) * Real.tan (π / 3) := by
  rw [ex3XAtTwoPiDiv3]

/-- Exact closed-form arc length of the third loxodrome on `(π / 16, 2π / 3)`. -/
noncomputable def ex3ArcLenVal : ℝ :=
  √2 * (Real.cos (π / 8) + 3 / 2)

/-- Defining formula for `ex3ArcLenVal`. -/
theorem ex3ArcLenVal_def :
    ex3ArcLenVal = √2 * (Real.cos (π / 8) + 3 / 2) := by
  rw [ex3ArcLenVal]

/-- Exact radical value of `cos (π / 8)`. -/
theorem cos_pi_div_eight_eq : Real.cos (π / 8) = √((2 + √2) / 4) := by
  have h4 : √4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.cos_pi_div_eight, Real.sqrt_div (by positivity), h4]

/-- Exact nested-radical value of `sin (π / 16)`. -/
theorem sin_pi_div_sixteen_eq : Real.sin (π / 16) = √((2 - √(2 + √2)) / 4) := by
  have h16 : π / 16 = (π / 8) / 2 := by ring
  rw [h16, Real.sin_half_eq_sqrt (by positivity) (by linarith [Real.pi_pos]),
    Real.cos_pi_div_eight]
  congr 1
  ring

/-- Exact radical value of `sin (2π / 3)`. -/
theorem sin_two_pi_div_three_eq : Real.sin (2 * π / 3) = √3 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem sqrt_two_tight : √2 ∈ Ioo (1.4142135 : ℝ) 1.4142136 :=
  sqrt_mem_Ioo_of_sq (by norm_num) (by norm_num) (by norm_num)

private theorem sqrt_three_tight : √3 ∈ Ioo (1.7320508 : ℝ) 1.7320509 :=
  sqrt_mem_Ioo_of_sq (by norm_num) (by norm_num) (by norm_num)

private theorem sqrt_two_add_sqrt_two_tight :
    √(2 + √2) ∈ Ioo (1.8477590 : ℝ) 1.8477592 :=
  sqrt_mem_Ioo_of_sq (by norm_num)
    (by linarith [sqrt_two_tight.1, show (1.8477590 : ℝ) ^ 2 < 2 + 1.4142135 by norm_num])
    (by linarith [sqrt_two_tight.2, show 2 + (1.4142136 : ℝ) < 1.8477592 ^ 2 by norm_num])

private theorem ex3_coeff_mem_Ioo :
    2 * √2 * Real.tan (π / 3) ∈
      Ioo (2 * 1.4142135 * 1.7320508 : ℝ) (2 * 1.4142136 * 1.7320509) := by
  rw [Real.tan_pi_div_three]
  refine ⟨?_, ?_⟩
  · have h1 : 2 * (1.4142135 : ℝ) < 2 * √2 := by linarith [sqrt_two_tight.1]
    exact mul_lt_mul'' h1 sqrt_three_tight.1 (by norm_num) (by norm_num)
  · have h1 : 2 * √2 < 2 * (1.4142136 : ℝ) := by linarith [sqrt_two_tight.2]
    exact mul_lt_mul'' h1 sqrt_three_tight.2
      (by linarith [sqrt_two_tight.1]) (by linarith [sqrt_three_tight.1])

private theorem ex3_prod_mem_Ioo {y a b : ℝ} (c d : ℝ)
    (hy : y ∈ Ioo a b) (hapos : 0 < a) (hc8 : |c| ≤ 8) (hd8 : |d| ≤ 8)
    (hposc : 0 ≤ expPoly7 (c / 8) - |c / 8| ^ 8 / 35840)
    (hposd : 0 ≤ expPoly7 (d / 8) - |d / 8| ^ 8 / 35840)
    (ha : (expPoly7 (c / 8) + |c / 8| ^ 8 / 35840) ^ 8 < a)
    (hb : b < (expPoly7 (d / 8) - |d / 8| ^ 8 / 35840) ^ 8)
    (hc0 : c < 0) (hd0 : d < 0) :
    2 * √2 * Real.log y * Real.tan (π / 3) ∈
      Ioo (2 * 1.4142136 * 1.7320509 * c) (2 * 1.4142135 * 1.7320508 * d) := by
  have hy_pos : 0 < y := hapos.trans hy.1
  have hexp_lo : Real.exp c < y :=
    ((exp_bounds_of_abs_le_eight hc8 hposc).2.trans_lt ha).trans hy.1
  have hexp_hi : y < Real.exp d :=
    hy.2.trans (hb.trans_le (exp_bounds_of_abs_le_eight hd8 hposd).1)
  have hlog_lo : c < Real.log y := (Real.lt_log_iff_exp_lt hy_pos).2 hexp_lo
  have hlog_hi : Real.log y < d := (Real.log_lt_iff_lt_exp hy_pos).2 hexp_hi
  have hc_bd := ex3_coeff_mem_Ioo
  have hc_pos : 0 < 2 * √2 * Real.tan (π / 3) := by linarith [hc_bd.1]
  have h_eq : 2 * √2 * Real.log y * Real.tan (π / 3) =
      (2 * √2 * Real.tan (π / 3)) * Real.log y := by ring
  rw [h_eq]
  refine ⟨?_, ?_⟩
  · exact (mul_lt_mul_of_neg_right hc_bd.2 hc0).trans (mul_lt_mul_of_pos_left hlog_lo hc_pos)
  · exact (mul_lt_mul_of_pos_left hlog_hi hc_pos).trans (mul_lt_mul_of_neg_right hc_bd.1 hd0)

/-- Interval enclosure for the lower endpoint `ex3XAtPiDiv16`. -/
theorem ex3XAtPiDiv16_mem_Ioo : ex3XAtPiDiv16 ∈ Ioo (-8.007 : ℝ) (-8.006) := by
  have hsin_bd : Real.sin (π / 16) ∈ Ioo (0.1950902 : ℝ) 0.1950904 := by
    rw [sin_pi_div_sixteen_eq]
    refine sqrt_mem_Ioo_of_sq (by norm_num) ?_ ?_
    · linarith [sqrt_two_add_sqrt_two_tight.2,
        show (0.1950902 : ℝ) ^ 2 < (2 - 1.8477592) / 4 by norm_num]
    · linarith [sqrt_two_add_sqrt_two_tight.1,
        show (2 - 1.8477590 : ℝ) / 4 < 0.1950904 ^ 2 by norm_num]
  have hmem := ex3_prod_mem_Ioo (-1.63430) (-1.63428) hsin_bd (by norm_num)
    (by norm_num) (by norm_num) (by rw [expPoly7_def]; norm_num)
    (by rw [expPoly7_def]; norm_num) (by rw [expPoly7_def]; norm_num)
    (by rw [expPoly7_def]; norm_num) (by norm_num) (by norm_num)
  rw [ex3XAtPiDiv16_def]
  exact ⟨by linarith [hmem.1,
      show (-8.007 : ℝ) < 2 * 1.4142136 * 1.7320509 * (-1.63430) by norm_num],
    by linarith [hmem.2,
      show (2 * 1.4142135 * 1.7320508 : ℝ) * (-1.63428) < -8.006 by norm_num]⟩

/-- Interval enclosure for the upper endpoint `ex3XAtTwoPiDiv3`. -/
theorem ex3XAtTwoPiDiv3_mem_Ioo : ex3XAtTwoPiDiv3 ∈ Ioo (-0.7048 : ℝ) (-0.7046) := by
  have hsin_bd : Real.sin (2 * π / 3) ∈ Ioo (1.7320508 / 2 : ℝ) (1.7320509 / 2) := by
    rw [sin_two_pi_div_three_eq]
    exact ⟨by linarith [sqrt_three_tight.1], by linarith [sqrt_three_tight.2]⟩
  have hmem := ex3_prod_mem_Ioo (-0.143842) (-0.143840) hsin_bd (by norm_num)
    (by norm_num) (by norm_num) (by rw [expPoly7_def]; norm_num)
    (by rw [expPoly7_def]; norm_num) (by rw [expPoly7_def]; norm_num)
    (by rw [expPoly7_def]; norm_num) (by norm_num) (by norm_num)
  rw [ex3XAtTwoPiDiv3_def]
  exact ⟨by linarith [hmem.1,
      show (-0.7048 : ℝ) < 2 * 1.4142136 * 1.7320509 * (-0.143842) by norm_num],
    by linarith [hmem.2,
      show (2 * 1.4142135 * 1.7320508 : ℝ) * (-0.143840) < -0.7046 by norm_num]⟩

/-- Interval enclosure for the arc length `ex3ArcLenVal`. -/
theorem ex3ArcLenVal_mem_Ioo : ex3ArcLenVal ∈ Ioo (3.4278 : ℝ) 3.4280 := by
  have hcos_bd : Real.cos (π / 8) + 3 / 2 ∈
      Ioo (1.8477590 / 2 + 3 / 2 : ℝ) (1.8477592 / 2 + 3 / 2) := by
    rw [Real.cos_pi_div_eight]
    exact ⟨by linarith [sqrt_two_add_sqrt_two_tight.1],
      by linarith [sqrt_two_add_sqrt_two_tight.2]⟩
  rw [ex3ArcLenVal_def]
  have hlo : (1.4142135 : ℝ) * (1.8477590 / 2 + 3 / 2) < √2 * (Real.cos (π / 8) + 3 / 2) :=
    mul_lt_mul'' sqrt_two_tight.1 hcos_bd.1 (by norm_num) (by norm_num)
  have hhi : √2 * (Real.cos (π / 8) + 3 / 2) < (1.4142136 : ℝ) * (1.8477592 / 2 + 3 / 2) :=
    mul_lt_mul'' sqrt_two_tight.2 hcos_bd.2
      (by linarith [sqrt_two_tight.1]) (by linarith [hcos_bd.1])
  exact ⟨by linarith [show (3.4278 : ℝ) < 1.4142135 * (1.8477590 / 2 + 3 / 2) by norm_num],
    by linarith [show (1.4142136 : ℝ) * (1.8477592 / 2 + 3 / 2) < 3.4280 by norm_num]⟩

end Papers.arxiv_2111_10185
