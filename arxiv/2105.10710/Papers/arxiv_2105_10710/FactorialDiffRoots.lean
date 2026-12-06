module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Shifted Factorial Root Difference Monotonicity (Theorem 3.4)

This file formalizes the sequences `f₁(x) = ((x + 1)!)^(1/(x + 2))` and
`f₂(x) = ((x + 2)!)^(1/(x + 2))` and proves strict monotonicity of their forward differences
`fᵢ(x + 1) - fᵢ(x)`, used in Theorem 3.4 of Addea Gupta, *Diophantus Equations and Partially Ordered
Sets* (`arXiv:2105.10710`).

## Main declarations

* `Papers.arxiv_2105_10710.factorialAddOneRoot`: the sequence `f₁(x) = ((x + 1)!)^(1/(x + 2))`.
* `Papers.arxiv_2105_10710.factorialAddTwoRoot`: the sequence `f₂(x) = ((x + 2)!)^(1/(x + 2))`.
* `Papers.arxiv_2105_10710.strictMono_diff_factorialAddOneRoot`: strict increase of forward
  differences `f₁(x + 1) - f₁(x)`.
* `Papers.arxiv_2105_10710.strictAnti_diff_factorialAddTwoRoot`: strict decrease of forward
  differences `f₂(x + 1) - f₂(x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10710

open scoped Nat Real Topology
open Set Filter

/-! ### Sequences 4 & 5: `((x + 1)!)^(1/(x + 2))` and `((x + 2)!)^(1/(x + 2))` (Theorem 3.4) -/

/-- The sequence `f₁(x) = ((x + 1)!)^(1/(x + 2))` (Theorem 3.4(i)). -/
@[nolint defsWithUnderscore]
def factorialAddOneRoot (x : ℕ) : ℝ :=
  ((x + 1)! : ℝ) ^ (1 / ((x : ℝ) + 2))

/-- Definitional equation for `factorialAddOneRoot`. -/
theorem factorialAddOneRoot_def (x : ℕ) :
    factorialAddOneRoot x = ((x + 1)! : ℝ) ^ (1 / ((x : ℝ) + 2)) := by
  rw [factorialAddOneRoot]

/-- The sequence `f₂(x) = ((x + 2)!)^(1/(x + 2))` (Theorem 3.4(ii)). -/
@[nolint defsWithUnderscore]
def factorialAddTwoRoot (x : ℕ) : ℝ :=
  ((x + 2)! : ℝ) ^ (1 / ((x : ℝ) + 2))

/-- Definitional equation for `factorialAddTwoRoot`. -/
theorem factorialAddTwoRoot_def (x : ℕ) :
    factorialAddTwoRoot x = ((x + 2)! : ℝ) ^ (1 / ((x : ℝ) + 2)) := by
  rw [factorialAddTwoRoot]

private theorem differentiableAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem differentiableAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
  (differentiableAt_real_Gamma_of_pos hx).log (Real.Gamma_pos_of_pos hx).ne'

private theorem tendsto_one_div_pow_shift (s c : ℝ) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ 1 / (c * (s + N) ^ p)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun N : ℕ ↦ 1 / (s + N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop s tendsto_natCast_atTop_atTop)
  have heq : (fun N : ℕ ↦ 1 / (c * (s + N) ^ p)) = fun N : ℕ ↦ (1 / c) * (1 / (s + N)) ^ p := by
    ext N; simp [div_eq_mul_inv, mul_comm]
  have h0 : c⁻¹ * (0 : ℝ) ^ p = 0 := by simp [hp.ne']
  rw [heq]; simpa [h0] using (ht1.pow p).const_mul (1 / c)

private theorem hasSum_telescoping_nat {h : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ h k - h (k + 1))
    (htend : Tendsto h atTop (𝓝 0)) : HasSum (fun k ↦ h k - h (k + 1)) (h 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum_eq (N : ℕ) : ∑ k ∈ Finset.range N, (h k - h (k + 1)) = h 0 - h N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [hsum_eq]; simpa using tendsto_const_nhds.sub htend

private theorem inv_add_sq_lt_polygamma_one {s : ℝ} (hs : 0 < s) :
    1 / s + 1 / (2 * s ^ 2) < Real.polygamma 1 s := by
  let h : ℕ → ℝ := fun k ↦ 1 / (s + k) + 1 / (2 * (s + k) ^ 2)
  have hsum_poly : HasSum (fun k : ℕ ↦ 1 / (s + k) ^ 2) (Real.polygamma 1 s) :=
    (Real.hasSum_polygamma_of_pos le_rfl hs).congr_fun fun k ↦ by norm_num
  have hterm_lt (k : ℕ) : h k - h (k + 1) < 1 / (s + k) ^ 2 := by
    set v : ℝ := s + k
    have hv : 0 < v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv1 : 0 < v + 1 := by linarith
    have hdiff : (1 / v + 1 / (2 * v ^ 2)) - (1 / (v + 1) + 1 / (2 * (v + 1) ^ 2)) -
        1 / v ^ 2 = -(1 / (2 * v ^ 2 * (v + 1) ^ 2)) := by field_simp [hv.ne', hv1.ne']; ring
    have hpos : 0 < 1 / (2 * v ^ 2 * (v + 1) ^ 2) := by positivity
    dsimp [h]; push_cast; rw [← add_assoc]; linarith
  have hterm_nonneg (k : ℕ) : 0 ≤ h k - h (k + 1) := by
    set v : ℝ := s + k
    have hv : 0 < v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv1 : 0 < v + 1 := by linarith
    have hdiff : (1 / v + 1 / (2 * v ^ 2)) - (1 / (v + 1) + 1 / (2 * (v + 1) ^ 2)) =
        (2 * v ^ 2 + 4 * v + 1) / (2 * v ^ 2 * (v + 1) ^ 2) := by field_simp [hv.ne', hv1.ne']; ring
    dsimp [h]; push_cast; rw [← add_assoc, hdiff]; positivity
  have htend : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / (1 * (s + N) ^ 1)) atTop (𝓝 0) :=
      tendsto_one_div_pow_shift s 1 1 zero_lt_one
    simpa [h] using h1.add (tendsto_one_div_pow_shift s 2 2 zero_lt_two)
  simpa [h] using hasSum_lt (fun k ↦ (hterm_lt k).le) (hterm_lt 0)
    (hasSum_telescoping_nat hterm_nonneg htend) hsum_poly

private theorem hasDerivAt_digamma_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt Real.digamma (Real.polygamma 1 s) s := by
  rw [← funext Real.polygamma_zero, Real.polygamma_succ 0]
  exact (Real.differentiableAt_polygamma 0 fun k ↦
    by linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt

private theorem hasDerivAt_log_Gamma_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma u)) (Real.digamma s) s := by
  have hd := (differentiableAt_log_Gamma_of_pos hs).hasDerivAt
  rwa [← Real.digamma_eq_deriv_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]] at hd

private theorem hasDerivAt_exp_logGamma_div (a : ℝ) (ha : 2 ≤ a) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (Real.log (Real.Gamma (u + a)) / (u + 2)))
      (Real.exp (Real.log (Real.Gamma (t + a)) / (t + 2)) *
        (((t + 2) * Real.digamma (t + a) - Real.log (Real.Gamma (t + a))) / (t + 2) ^ 2)) t ∧
    HasDerivAt
      (fun u : ℝ ↦ Real.exp (Real.log (Real.Gamma (u + a)) / (u + 2)) *
        (((u + 2) * Real.digamma (u + a) - Real.log (Real.Gamma (u + a))) / (u + 2) ^ 2))
      (Real.exp (Real.log (Real.Gamma (t + a)) / (t + 2)) *
        (((t + 2) - ((t + 2) * Real.digamma (t + a) - Real.log (Real.Gamma (t + a)))) ^ 2 +
          (t + 2) ^ 3 * Real.polygamma 1 (t + a) - (t + 2) ^ 2) / (t + 2) ^ 4) t := by
  have hs : 0 < t + 2 := by linarith
  have hsa : 0 < t + a := by linarith
  have hd_log :
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u + a))) (Real.digamma (t + a)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma_of_pos hsa).comp t ((hasDerivAt_id' t).add_const a)
  have hf : HasDerivAt (fun u : ℝ ↦ Real.exp (Real.log (Real.Gamma (u + a)) / (u + 2)))
      (Real.exp (Real.log (Real.Gamma (t + a)) / (t + 2)) *
        (((t + 2) * Real.digamma (t + a) - Real.log (Real.Gamma (t + a))) / (t + 2) ^ 2)) t := by
    refine ((Real.hasDerivAt_exp _).comp t
      (hd_log.div ((hasDerivAt_id' t).add_const (2 : ℝ)) hs.ne')).congr_deriv ?_
    dsimp; field_simp [hs.ne']
  refine ⟨hf, ?_⟩
  have hd_Δ :
      HasDerivAt (fun u : ℝ ↦ (u + 2) * Real.digamma (u + a) - Real.log (Real.Gamma (u + a)))
        ((t + 2) * Real.polygamma 1 (t + a)) t := by
    have h1 := ((hasDerivAt_id' t).add_const (2 : ℝ)).mul
      ((hasDerivAt_digamma_of_pos hsa).comp t ((hasDerivAt_id' t).add_const a))
    have h2 := (hasDerivAt_log_Gamma_of_pos hsa).comp t ((hasDerivAt_id' t).add_const a)
    refine (h1.sub h2).congr_deriv ?_; dsimp; ring
  have hd_sq : HasDerivAt (fun u : ℝ ↦ (u + 2) ^ 2) (2 * (t + 2)) t := by
    convert (((hasDerivAt_id' t).add_const (2 : ℝ)).pow 2) using 1; norm_num
  refine (hf.mul (hd_Δ.div hd_sq (pow_ne_zero 2 hs.ne'))).congr_deriv ?_
  dsimp only [Pi.div_apply]; field_simp [hs.ne']; ring

private theorem strictConvexOn_addOneModel :
    StrictConvexOn ℝ (Ici (0 : ℝ))
      (fun t : ℝ ↦ Real.exp (Real.log (Real.Gamma (t + 2)) / (t + 2))) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (Real.log (Real.Gamma (t + 2)) / (t + 2))
  let f' : ℝ → ℝ := fun t ↦
    f t * (((t + 2) * Real.digamma (t + 2) - Real.log (Real.Gamma (t + 2))) / (t + 2) ^ 2)
  have hf'_mono : StrictMonoOn f' (Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
      (fun t ht ↦ (hasDerivAt_exp_logGamma_div 2 le_rfl
        (by linarith [mem_Ici.mp ht])).2.differentiableAt.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hs : 0 < t + 2 := by linarith
    rw [(hasDerivAt_exp_logGamma_div 2 le_rfl (by linarith)).2.deriv]
    have hpoly_mul := mul_lt_mul_of_pos_left (inv_add_sq_lt_polygamma_one hs) (pow_pos hs 3)
    have hquad : (t + 2) ^ 2 < (t + 2) ^ 3 * (1 / (t + 2) + 1 / (2 * (t + 2) ^ 2)) := by
      have hid : (t + 2) ^ 3 * (1 / (t + 2) + 1 / (2 * (t + 2) ^ 2)) =
          (t + 2) ^ 2 + (t + 2) / 2 := by field_simp [hs.ne']
      linarith
    have hsq_nn :=
      sq_nonneg ((t + 2) - ((t + 2) * Real.digamma (t + 2) - Real.log (Real.Gamma (t + 2))))
    refine div_pos (mul_pos (Real.exp_pos _) ?_) (pow_pos hs 4)
    linarith
  exact ((hf'_mono.congr fun t ht ↦ (hasDerivAt_exp_logGamma_div 2 le_rfl
    (by linarith [mem_Ici.mp ht])).1.deriv.symm).mono interior_subset).strictConvexOn_of_deriv
      (convex_Ici (0 : ℝ)) fun t ht ↦ (hasDerivAt_exp_logGamma_div 2 le_rfl
        (by linarith [mem_Ici.mp ht])).1.differentiableAt.continuousAt.continuousWithinAt

/-- Forward differences `f₁(x + 1) - f₁(x)` of `factorialAddOneRoot` are strictly increasing. -/
theorem strictMono_diff_factorialAddOneRoot :
    StrictMono fun x : ℕ ↦ factorialAddOneRoot (x + 1) - factorialAddOneRoot x := by
  refine strictMono_nat_of_lt_succ fun x ↦ ?_
  have heval (n : ℕ) : factorialAddOneRoot n =
      Real.exp (Real.log (Real.Gamma ((n : ℝ) + 2)) / ((n : ℝ) + 2)) := by
    rw [factorialAddOneRoot_def]
    rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Real.rpow_def_of_pos (by positivity)]; ring_nf
  rw [heval x, heval (x + 1), heval (x + 2)]
  have hconv := strictConvexOn_addOneModel.2
    (mem_Ici.mpr (Nat.cast_nonneg x)) (mem_Ici.mpr (Nat.cast_nonneg (x + 2)))
    (by exact_mod_cast (by omega : x ≠ x + 2))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) * (x : ℝ) + (1 / 2 : ℝ) * ((x + 2 : ℕ) : ℝ) = ((x + 1 : ℕ) : ℝ) := by
    push_cast; ring
  simp only [smul_eq_mul, hmid] at hconv; linarith

private theorem polygamma_one_lt_euler_maclaurin {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 u < 1 / u + 1 / (2 * u ^ 2) + 1 / (3 * u ^ 3) := by
  let h : ℕ → ℝ := fun k ↦ 1 / (u + k) + 1 / (2 * (u + k) ^ 2) + 1 / (3 * (u + k) ^ 3)
  have hsum_poly : HasSum (fun k : ℕ ↦ 1 / (u + k) ^ 2) (Real.polygamma 1 u) :=
    (Real.hasSum_polygamma_of_pos le_rfl hu).congr_fun fun k ↦ by norm_num
  have hterm_lt (k : ℕ) : 1 / (u + k) ^ 2 < h k - h (k + 1) := by
    set v : ℝ := u + k
    have hv : 0 < v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv1 : 0 < v + 1 := by linarith
    have hdiff : (1 / v + 1 / (2 * v ^ 2) + 1 / (3 * v ^ 3)) -
        (1 / (v + 1) + 1 / (2 * (v + 1) ^ 2) + 1 / (3 * (v + 1) ^ 3)) - 1 / v ^ 2 =
        (3 * v ^ 2 + 3 * v + 2) / (6 * v ^ 3 * (v + 1) ^ 3) := by field_simp [hv.ne', hv1.ne']; ring
    have hpos : 0 < (3 * v ^ 2 + 3 * v + 2) / (6 * v ^ 3 * (v + 1) ^ 3) := by positivity
    dsimp [h]; push_cast; rw [← add_assoc]; linarith
  have htend : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / (1 * (u + N) ^ 1)) atTop (𝓝 0) :=
      tendsto_one_div_pow_shift u 1 1 zero_lt_one
    simpa [h] using (h1.add (tendsto_one_div_pow_shift u 2 2 zero_lt_two)).add
      (tendsto_one_div_pow_shift u 3 3 (by decide))
  simpa [h] using hasSum_lt (fun k ↦ (hterm_lt k).le) (hterm_lt 0) hsum_poly
    (hasSum_telescoping_nat (fun k ↦ (by positivity : (0 : ℝ) ≤ 1 / (u + k) ^ 2).trans
      (hterm_lt k).le) htend)

private theorem addTwoModel_gap_bounds {s : ℝ} (hs : 2 ≤ s) :
    0 < s - (s * Real.digamma (s + 1) - Real.log (Real.Gamma (s + 1))) ∧
      s - (s * Real.digamma (s + 1) - Real.log (Real.Gamma (s + 1))) <
        0.68 + (1 / 2) * Real.log s := by
  let g : ℝ → ℝ := fun u ↦ u - (u * Real.digamma (u + 1) - Real.log (Real.Gamma (u + 1)))
  have hg_hasDeriv {u : ℝ} (hu : 0 < u) : HasDerivAt g (1 - u * Real.polygamma 1 (u + 1)) u := by
    have hu1 : 0 < u + 1 := by linarith
    have h1 := (hasDerivAt_id' u).mul
      ((hasDerivAt_digamma_of_pos hu1).comp u ((hasDerivAt_id' u).add_const (1 : ℝ)))
    have h2 := (hasDerivAt_log_Gamma_of_pos hu1).comp u ((hasDerivAt_id' u).add_const (1 : ℝ))
    dsimp only [g]
    refine ((hasDerivAt_id' u).sub (h1.sub h2)).congr_deriv ?_; dsimp; ring
  have hg2_bounds : 0 < g 2 ∧ g 2 < 0.68 + (1 / 2) * Real.log 2 := by
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hdig3 : Real.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
      have h1 := Real.digamma_eq_deriv_log_Gamma (x := 3) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd3 := Real.deriv_Gamma_nat 2
      rw [h1, Function.comp_def,
        deriv.log (differentiableAt_real_Gamma_of_pos (by norm_num)) (by rw [hG3]; norm_num), hG3]
      norm_num at hd3; linarith
    have hg2_eq : g 2 = 2 * Real.eulerMascheroniConstant + Real.log 2 - 1 := by
      dsimp [g]; rw [show (2 : ℝ) + 1 = 3 by norm_num, hG3, hdig3]; ring
    rw [hg2_eq]
    have := Real.one_half_lt_eulerMascheroniConstant
    have := Real.eulerMascheroniConstant_lt_two_thirds
    have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
    constructor <;> linarith
  constructor
  · have hg_mono : StrictMonoOn g (Ici (2 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (2 : ℝ))
        (fun u hu ↦ (hg_hasDeriv (by linarith [mem_Ici.mp hu])).differentiableAt.continuousAt
          |>.continuousWithinAt) fun u hu ↦ ?_
      rw [interior_Ici] at hu
      have hu2 : 2 < u := mem_Ioi.mp hu
      have hu_pos : 0 < u := by linarith
      rw [(hg_hasDeriv hu_pos).deriv]
      have hpoly := polygamma_one_lt_euler_maclaurin (by linarith : 0 < u + 1)
      have hlt1 : 1 / (u + 1) + 1 / (2 * (u + 1) ^ 2) + 1 / (3 * (u + 1) ^ 3) < 1 / u := by
        rw [lt_div_iff₀ hu_pos, show (1 / (u + 1) + 1 / (2 * (u + 1) ^ 2) +
            1 / (3 * (u + 1) ^ 3)) * u = (6 * u ^ 3 + 15 * u ^ 2 + 11 * u) / (6 * (u + 1) ^ 3) by
          field_simp [(show u + 1 ≠ 0 by linarith)]; ring, div_lt_one (by positivity)]
        nlinarith
      have hmul_lt := mul_lt_mul_of_pos_left (hpoly.trans hlt1) hu_pos
      rw [mul_one_div_cancel hu_pos.ne'] at hmul_lt; linarith
    rcases eq_or_lt_of_le hs with rfl | hgt
    · exact hg2_bounds.1
    · exact hg2_bounds.1.trans (hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hgt)
  · let b : ℝ → ℝ := fun u ↦ 0.68 + (1 / 2) * Real.log u - g u
    have hb_mono : StrictMonoOn b (Ici (2 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (2 : ℝ))
        (fun u hu ↦ ((continuousAt_const.add
          (continuousAt_const.mul (Real.continuousAt_log (by linarith [mem_Ici.mp hu])))).sub
          (hg_hasDeriv (by linarith [mem_Ici.mp hu])).differentiableAt.continuousAt)
          |>.continuousWithinAt) fun u hu ↦ ?_
      rw [interior_Ici] at hu
      have hu2 : 2 < u := mem_Ioi.mp hu
      have hu_pos : 0 < u := by linarith
      have hd_log : HasDerivAt (fun v : ℝ ↦ 0.68 + (1 / 2) * Real.log v) (1 / (2 * u)) u := by
        refine ((hasDerivAt_const u (0.68 : ℝ)).add
          ((Real.hasDerivAt_log hu_pos.ne').const_mul (1 / 2 : ℝ))).congr_deriv ?_
        field_simp [hu_pos.ne']; ring
      have hd_b : HasDerivAt b (1 / (2 * u) - (1 - u * Real.polygamma 1 (u + 1))) u :=
        hd_log.sub (hg_hasDeriv hu_pos)
      rw [hd_b.deriv]
      have hmul := mul_lt_mul_of_pos_left
        (inv_add_sq_lt_polygamma_one (by linarith : 0 < u + 1)) hu_pos
      have hid : 1 / (2 * u) - (1 - u * (1 / (u + 1) + 1 / (2 * (u + 1) ^ 2))) =
          1 / (2 * u * (u + 1) ^ 2) := by
        field_simp [hu_pos.ne', (show u + 1 ≠ 0 by linarith)]; ring
      have hpos : 0 < 1 / (2 * u * (u + 1) ^ 2) := by positivity
      linarith
    have hb2 : 0 < b 2 := sub_pos.mpr hg2_bounds.2
    exact sub_pos.mp (by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · exact hb2
      · exact hb2.trans (hb_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hgt))

private theorem strictConcaveOn_addTwoModel :
    StrictConcaveOn ℝ (Ici (4 : ℝ))
      (fun t : ℝ ↦ Real.exp (Real.log (Real.Gamma (t + 3)) / (t + 2))) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (Real.log (Real.Gamma (t + 3)) / (t + 2))
  let f' : ℝ → ℝ := fun t ↦
    f t * (((t + 2) * Real.digamma (t + 3) - Real.log (Real.Gamma (t + 3))) / (t + 2) ^ 2)
  have ha3 : (2 : ℝ) ≤ 3 := by norm_num
  have hlog_bound {s : ℝ} (hs : 6 ≤ s) : (0.68 + (1 / 2) * Real.log s) ^ 2 < (3 / 7) * s := by
    let q : ℝ → ℝ := fun u ↦ (3 / 7) * u - (0.68 + (1 / 2) * Real.log u) ^ 2
    have hq_mono : StrictMonoOn q (Ici (6 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (6 : ℝ))
        (fun u hu ↦ ((continuousAt_const.mul (continuousAt_id' u)).sub
          ((continuousAt_const.add (continuousAt_const.mul
            (Real.continuousAt_log (by linarith [mem_Ici.mp hu])))).pow 2)).continuousWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ici] at hu
      have hu6 : 6 < u := mem_Ioi.mp hu
      have hu_pos : 0 < u := by linarith
      have hd_in : HasDerivAt (fun v : ℝ ↦ 0.68 + (1 / 2) * Real.log v) (1 / (2 * u)) u := by
        refine ((hasDerivAt_const u (0.68 : ℝ)).add
          ((Real.hasDerivAt_log hu_pos.ne').const_mul (1 / 2 : ℝ))).congr_deriv ?_
        field_simp [hu_pos.ne']; ring
      have hd_q : HasDerivAt q
          (3 / 7 * 1 - ↑(2 : ℕ) * (0.68 + (1 / 2) * Real.log u) ^ (2 - 1) * (1 / (2 * u))) u :=
        ((hasDerivAt_id' u).const_mul (3 / 7 : ℝ)).sub (hd_in.pow 2)
      rw [hd_q.deriv, show 3 / 7 * 1 -
          ↑(2 : ℕ) * (0.68 + (1 / 2) * Real.log u) ^ (2 - 1) * (1 / (2 * u)) =
        3 / 7 - (0.68 + (1 / 2) * Real.log u) / u by push_cast; field_simp [hu_pos.ne']]
      have hlogu : Real.log u < u / 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 2)
        rw [Real.log_div hu_pos.ne' two_ne_zero] at this; linarith [Real.log_two_lt_d9]
      have hpos_in : 0 < 0.68 + (1 / 2) * Real.log u := by
        have := Real.log_pos (by linarith : (1 : ℝ) < u); linarith
      rw [sub_pos, div_lt_iff₀ hu_pos]; nlinarith
    have hq6 : 0 < q 6 := by
      dsimp [q]
      have hlog6 : Real.log (6 : ℝ) < 1.8 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero three_ne_zero]
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      have hpos6 : 0 < 0.68 + (1 / 2) * Real.log 6 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 6); linarith
      nlinarith
    exact sub_pos.mp (by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · exact hq6
      · exact hq6.trans (hq_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hgt))
  have hf'_anti : StrictAntiOn f' (Ici (4 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (4 : ℝ))
      (fun t ht ↦ (hasDerivAt_exp_logGamma_div 3 ha3
        (by linarith [mem_Ici.mp ht])).2.differentiableAt.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht4 : 4 < t := mem_Ioi.mp ht
    set s : ℝ := t + 2
    have hs6 : 6 < s := by dsimp [s]; linarith
    rw [(hasDerivAt_exp_logGamma_div 3 ha3 (by linarith)).2.deriv,
      show t + 3 = s + 1 by dsimp [s]; ring]
    have hpoly := polygamma_one_lt_euler_maclaurin (by linarith : 0 < s + 1)
    have hpoly_ub : s ^ 3 * Real.polygamma 1 (s + 1) - s ^ 2 < -(3 / 7) * s := by
      have hmul := mul_lt_mul_of_pos_left hpoly (by positivity : 0 < s ^ 3)
      have hcomb : s ^ 3 * (1 / (s + 1) + 1 / (2 * (s + 1) ^ 2) + 1 / (3 * (s + 1) ^ 3)) -
          (s ^ 2 - 3 / 7 * s) = -(3 * s ^ 4 - 5 * s ^ 3 - 12 * s ^ 2 - 18 * s) /
            (42 * (s + 1) ^ 3) := by field_simp [(show s + 1 ≠ 0 by linarith)]; ring
      have hneg : -(3 * s ^ 4 - 5 * s ^ 3 - 12 * s ^ 2 - 18 * s) / (42 * (s + 1) ^ 3) < 0 := by
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        have h1 : 13 * s ^ 2 < (3 * s - 5) * s ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos (by linarith))
        have h2 : 12 * s < 2 * s ^ 2 := by nlinarith
        have h3 : 18 < s ^ 2 := by nlinarith
        have hpoly_pos : 0 < 3 * s ^ 4 - 5 * s ^ 3 - 12 * s ^ 2 - 18 * s := by nlinarith
        linarith
      linarith
    obtain ⟨hgap0, hgap1⟩ := addTwoModel_gap_bounds (by linarith : (2 : ℝ) ≤ s)
    have hsq_lt := (sq_lt_sq' (by linarith) hgap1).trans (hlog_bound hs6.le)
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  exact ((hf'_anti.congr fun t ht ↦ (hasDerivAt_exp_logGamma_div 3 ha3
    (by linarith [mem_Ici.mp ht])).1.deriv.symm).mono interior_subset).strictConcaveOn_of_deriv
      (convex_Ici (4 : ℝ)) fun t ht ↦ (hasDerivAt_exp_logGamma_div 3 ha3
        (by linarith [mem_Ici.mp ht])).1.differentiableAt.continuousAt.continuousWithinAt

private theorem rpow_bound_lt (m k : ℕ) {q : ℚ} (hk : 0 < k) (hq : 0 < q)
    (h : (m : ℝ) < (q : ℝ) ^ k) : (m : ℝ) ^ (1 / (k : ℝ)) < (q : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ k (by positivity) ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
    one_div_mul_cancel (Nat.cast_pos.mpr hk).ne', Real.rpow_one]

private theorem rpow_bound_gt (m k : ℕ) {q : ℚ} (hk : 0 < k)
    (h : (q : ℝ) ^ k < (m : ℝ)) : (q : ℝ) < (m : ℝ) ^ (1 / (k : ℝ)) := by
  refine lt_of_pow_lt_pow_left₀ k (by positivity) ?_
  rwa [← Real.rpow_natCast ((m : ℝ) ^ (1 / (k : ℝ))), ← Real.rpow_mul (Nat.cast_nonneg m),
    one_div_mul_cancel (Nat.cast_pos.mpr hk).ne', Real.rpow_one]

private theorem diff_factorialAddTwoRoot_small (x : ℕ) (hx : x ≤ 3) :
    factorialAddTwoRoot (x + 2) - factorialAddTwoRoot (x + 1) <
      factorialAddTwoRoot (x + 1) - factorialAddTwoRoot x := by
  rcases x with _ | _ | _ | _ | x <;>
    rw [factorialAddTwoRoot_def, factorialAddTwoRoot_def, factorialAddTwoRoot_def] <;>
    norm_num
  · have h4 := rpow_bound_lt 24 4 (by decide) (by norm_num : (0 : ℚ) < 2214 / 1000) (by norm_num)
    have h2 := rpow_bound_lt 2 2 (by decide) (by norm_num : (0 : ℚ) < 1415 / 1000) (by norm_num)
    have h3 := rpow_bound_gt 6 3 (by decide) (by norm_num : ((1817 / 1000 : ℚ) : ℝ) ^ 3 < 6)
    norm_num at h4 h2 h3; linarith
  · have h5 := rpow_bound_lt 120 5 (by decide) (by norm_num : (0 : ℚ) < 2606 / 1000) (by norm_num)
    have h3 := rpow_bound_lt 6 3 (by decide) (by norm_num : (0 : ℚ) < 1818 / 1000) (by norm_num)
    have h4 := rpow_bound_gt 24 4 (by decide) (by norm_num : ((2213 / 1000 : ℚ) : ℝ) ^ 4 < 24)
    norm_num at h5 h3 h4; linarith
  · have h6 := rpow_bound_lt 720 6 (by decide) (by norm_num : (0 : ℚ) < 2994 / 1000) (by norm_num)
    have h4 := rpow_bound_lt 24 4 (by decide) (by norm_num : (0 : ℚ) < 2214 / 1000) (by norm_num)
    have h5 := rpow_bound_gt 120 5 (by decide) (by norm_num : ((2605 / 1000 : ℚ) : ℝ) ^ 5 < 120)
    norm_num at h6 h4 h5; linarith
  · have h7 :=
      rpow_bound_lt 5040 7 (by decide) (by norm_num : (0 : ℚ) < 33805 / 10000) (by norm_num)
    have h5 := rpow_bound_lt 120 5 (by decide) (by norm_num : (0 : ℚ) < 2606 / 1000) (by norm_num)
    have h6 := rpow_bound_gt 720 6 (by decide) (by norm_num : ((29937 / 10000 : ℚ) : ℝ) ^ 6 < 720)
    norm_num at h7 h5 h6; linarith
  · omega

/-- Forward differences `f₂(x + 1) - f₂(x)` of `factorialAddTwoRoot` are strictly decreasing. -/
theorem strictAnti_diff_factorialAddTwoRoot :
    StrictAnti fun x : ℕ ↦ factorialAddTwoRoot (x + 1) - factorialAddTwoRoot x := by
  refine strictAnti_nat_of_succ_lt fun x ↦ ?_
  by_cases hx3 : x ≤ 3
  · exact diff_factorialAddTwoRoot_small x hx3
  · have hx4 : 4 ≤ x := by omega
    have heval (n : ℕ) : factorialAddTwoRoot n =
        Real.exp (Real.log (Real.Gamma ((n : ℝ) + 3)) / ((n : ℝ) + 2)) := by
      rw [factorialAddTwoRoot_def]
      rw [show (n : ℝ) + 3 = ((n + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, Real.rpow_def_of_pos (by positivity)]; ring_nf
    rw [heval x, heval (x + 1), heval (x + 2)]
    have hconc := strictConcaveOn_addTwoModel.2
      (mem_Ici.mpr (by exact_mod_cast hx4 : (4 : ℝ) ≤ x))
      (mem_Ici.mpr (by exact_mod_cast (by omega : 4 ≤ x + 2) : (4 : ℝ) ≤ ((x + 2 : ℕ) : ℝ)))
      (by exact_mod_cast (by omega : x ≠ x + 2))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) * (x : ℝ) + (1 / 2 : ℝ) * ((x + 2 : ℕ) : ℝ) = ((x + 1 : ℕ) : ℝ) := by
      push_cast; ring
    simp only [smul_eq_mul, hmid] at hconc; linarith

end Papers.arxiv_2105_10710
