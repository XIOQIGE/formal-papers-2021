module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goran Zuzic, "A Simple Boosting Framework
   for Transshipment", arXiv:2110.11723, https://arxiv.org/abs/2110.11723. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.SumExp

/-!
# Smooth Maximum, Vector Norms, and Simplex Helpers

This module formalizes Fact A.2 (`def:smax`, `prop:smax-max`, `prop:smax-grad-distrib`,
`prop:smax-smooth`, `prop:smax-zero`) and the supporting vector-norm and probability-simplex
identities from Goran Zuzic, *A Simple Boosting Framework for Transshipment* (`arXiv:2110.11723`).

We reuse `Cslib.GameTheory.PredictionMarket.lmsrCost`, `lmsrPrice`, and `probSimplex`
(evaluated at liquidity parameter `β⁻¹`) for the smooth maximum `smax β` and its gradient
`smaxGrad β`, together with `TauCeti.Analysis.SpecialFunctions.Log.SumExp` for the log-sum-exp
approximation bounds.

## Main definitions

* `Papers.arxiv_2110_11723.l1Norm`: the `ℓ₁` norm `∑ i, |x i|` on finite real vectors.
* `Papers.arxiv_2110_11723.vecMax`: the maximum coordinate `max_i x_i` on nonempty finite vectors.
* `Papers.arxiv_2110_11723.smax`: the smooth maximum `(1 / β) * log (∑ i, exp (β * x i))`,
  defined via `Cslib.GameTheory.PredictionMarket.lmsrCost β⁻¹`.
* `Papers.arxiv_2110_11723.smaxGrad`: the softmax gradient `∇ smax_β(x)`, defined via
  `Cslib.GameTheory.PredictionMarket.lmsrPrice β⁻¹`.

## Main results

* `Papers.arxiv_2110_11723.vecMax_le_smax` and `smax_le_vecMax_add` (Fact A.2, Property 1).
* `Papers.arxiv_2110_11723.hasFDerivAt_smax` and `smaxGrad_mem_probSimplex`
  (Fact A.2, Property 2).
* `Papers.arxiv_2110_11723.convexOn_smax`, `smax_add_le_half`, and `smax_add_le`
  (Fact A.2, Property 3: convexity and `β`-smoothness w.r.t. `‖·‖_∞`, with the sharp `β / 2` bound).
* `Papers.arxiv_2110_11723.smax_zero` (Fact A.2, Property 4).
-/

public section

open Finset Matrix Real
open Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2110_11723

section VectorNorms

variable {ι : Type*} [Fintype ι]

/-- The `ℓ₁` norm `∑ i, |x i|` of a finite real vector `x : ι → ℝ`. -/
def l1Norm (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

/-- Coordinate-sum formula for `l1Norm`. -/
theorem l1Norm_eq (x : ι → ℝ) : l1Norm x = ∑ i, |x i| := by
  rfl

/-- The `ℓ₁` norm is nonnegative. -/
theorem l1Norm_nonneg (x : ι → ℝ) : 0 ≤ l1Norm x :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ₁` norm of the zero vector is zero. -/
@[simp]
theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm]

/-- The `ℓ₁` norm is invariant under negation. -/
@[simp]
theorem l1Norm_neg (x : ι → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm, abs_neg]

/-- Positive homogeneity of the `ℓ₁` norm. -/
theorem l1Norm_smul (c : ℝ) (x : ι → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]

/-- Triangle inequality for the `ℓ₁` norm. -/
theorem l1Norm_add_le (x y : ι → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simpa only [l1Norm, Pi.add_apply, ← sum_add_distrib] using
    sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Triangle inequality for finite sums under the `ℓ₁` norm. -/
theorem l1Norm_sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    l1Norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l1Norm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l1Norm_add_le (f a) (∑ k ∈ s, f k)).trans (by linarith)

/-- `ℓ₁`–`ℓ_∞` Hölder inequality: `|x ⬝ᵥ y| ≤ l1Norm x * ‖y‖`. -/
theorem abs_dotProduct_le_l1Norm_mul_norm (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ l1Norm x * ‖y‖ := by
  calc
    |x ⬝ᵥ y| = |∑ i, x i * y i| := rfl
    _ ≤ ∑ i, |x i * y i| := abs_sum_le_sum_abs _ _
    _ = ∑ i, |x i| * |y i| := sum_congr rfl fun i _ ↦ abs_mul (x i) (y i)
    _ ≤ ∑ i, |x i| * ‖y‖ := sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i)
        (abs_nonneg _)
    _ = l1Norm x * ‖y‖ := by rw [← sum_mul]; rfl

/-- Upper bound `x ⬝ᵥ y ≤ l1Norm x * ‖y‖`. -/
theorem dotProduct_le_l1Norm_mul_norm (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ l1Norm x * ‖y‖ :=
  (le_abs_self _).trans (abs_dotProduct_le_l1Norm_mul_norm x y)

/-- `ℓ_∞`–`ℓ₁` Hölder inequality: `|x ⬝ᵥ y| ≤ ‖x‖ * l1Norm y`. -/
theorem abs_dotProduct_le_norm_mul_l1Norm (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ ‖x‖ * l1Norm y := by
  rw [dotProduct_comm, mul_comm]
  exact abs_dotProduct_le_l1Norm_mul_norm y x

/-- Each coordinate of `x` is bounded in absolute value by `‖x‖`. -/
private theorem abs_apply_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- The `ℓ_∞` norm of a real vector is at most `c ≥ 0` iff every coordinate has `|x i| ≤ c`. -/
theorem norm_le_iff_forall_abs_le {x : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖x‖ ≤ c ↔ ∀ i, |x i| ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_eq_abs]

/-- The maximum coordinate `‖x‖_max = max_i x_i` of a nonempty finite real vector. -/
def vecMax [Nonempty ι] (x : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty x

/-- Every coordinate is at most `vecMax x`. -/
theorem apply_le_vecMax [Nonempty ι] (x : ι → ℝ) (i : ι) : x i ≤ vecMax x :=
  le_sup' x (mem_univ i)

/-- `vecMax x ≤ c` iff every coordinate satisfies `x i ≤ c`. -/
theorem vecMax_le_iff [Nonempty ι] {x : ι → ℝ} {c : ℝ} :
    vecMax x ≤ c ↔ ∀ i, x i ≤ c := by
  simp only [vecMax, sup'_le_iff, mem_univ, true_implies]

/-- Positive homogeneity of `vecMax`. -/
theorem vecMax_smul_of_nonneg [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    vecMax (c • x) = c * vecMax x := by
  apply le_antisymm
  · rw [vecMax_le_iff]
    intro i
    exact mul_le_mul_of_nonneg_left (apply_le_vecMax x i) hc
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty x
    calc
      c * vecMax x = c * x i := by rw [vecMax, hi]
      _ = (c • x) i := rfl
      _ ≤ vecMax (c • x) := apply_le_vecMax (c • x) i

/-- Subadditivity of `vecMax`. -/
theorem vecMax_add_le [Nonempty ι] (x y : ι → ℝ) :
    vecMax (x + y) ≤ vecMax x + vecMax y := by
  rw [vecMax_le_iff]
  intro i
  exact add_le_add (apply_le_vecMax x i) (apply_le_vecMax y i)

/-- Any probability-simplex combination of coordinates is bounded above by `vecMax x`. -/
theorem dotProduct_le_vecMax_of_mem_probSimplex [Nonempty ι] {p : ι → ℝ}
    (hp : p ∈ probSimplex ι) (x : ι → ℝ) :
    p ⬝ᵥ x ≤ vecMax x := by
  calc
    p ⬝ᵥ x = ∑ i, p i * x i := rfl
    _ ≤ ∑ i, p i * vecMax x := sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (apply_le_vecMax x i) (hp.nonneg i)
    _ = (∑ i, p i) * vecMax x := by rw [← sum_mul]
    _ = vecMax x := by rw [hp.sum_eq_one, one_mul]

/-- `vecMax x` is at most the `ℓ_∞` norm `‖x‖`. -/
theorem vecMax_le_norm [Nonempty ι] (x : ι → ℝ) : vecMax x ≤ ‖x‖ := by
  rw [vecMax_le_iff]
  intro i
  exact (le_abs_self (x i)).trans (abs_apply_le_norm x i)

end VectorNorms

section SmoothMax

variable {ι : Type*} [Fintype ι]

/-- The smooth maximum `smax_β(x) = (1 / β) * log (∑ i, exp (β * x i))` (Fact A.2, `def:smax`),
defined directly via `Cslib.GameTheory.PredictionMarket.lmsrCost β⁻¹`. -/
noncomputable def smax (β : ℝ) (x : ι → ℝ) : ℝ :=
  lmsrCost β⁻¹ x

/-- The gradient `∇ smax_β(x)` of the smooth maximum (Fact A.2, Property 2), defined directly via
`Cslib.GameTheory.PredictionMarket.lmsrPrice β⁻¹`. -/
noncomputable def smaxGrad (β : ℝ) (x : ι → ℝ) : ι → ℝ :=
  lmsrPrice β⁻¹ x

/-- Closed-form formula for `smax β x` matching Fact A.2 (`def:smax`). -/
theorem smax_eq (β : ℝ) (x : ι → ℝ) :
    smax β x = (1 / β) * Real.log (∑ i, Real.exp (β * x i)) := by
  simp only [smax, lmsrCost_apply, div_inv_eq_mul, one_div]
  congr 1
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Closed-form coordinate formula for `smaxGrad β x` matching Fact A.2, Property 2. -/
theorem smaxGrad_apply (β : ℝ) (x : ι → ℝ) (i : ι) :
    smaxGrad β x i = Real.exp (β * x i) / ∑ j, Real.exp (β * x j) := by
  simp only [smaxGrad, lmsrPrice_apply, div_inv_eq_mul]
  congr 1
  · rw [mul_comm]
  · exact sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- Fact A.2, Property 4 (`prop:smax-zero`): `smax_β(0) = log m / β`. -/
theorem smax_zero (β : ℝ) : smax β (0 : ι → ℝ) = Real.log (Fintype.card ι) / β := by
  rw [smax, lmsrCost_zero, div_eq_inv_mul]

/-- Fact A.2, Property 1 (lower bound, `prop:smax-max`): `‖x‖_max ≤ smax_β(x)`. -/
theorem vecMax_le_smax [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    vecMax x ≤ smax β x := by
  rw [smax_eq]
  have hshift := Finset.log_sum_exp_eq_add_log_sum_exp_sub univ univ_nonempty
    (fun i ↦ β * x i) (univ.sup' univ_nonempty fun i ↦ β * x i)
  have hsup : univ.sup' univ_nonempty (fun i ↦ β * x i) = β * vecMax x :=
    vecMax_smul_of_nonneg hβ.le x
  have hone : 1 ≤ ∑ i : ι, Real.exp (β * x i - univ.sup' univ_nonempty fun j ↦ β * x j) :=
    Finset.one_le_sum_exp_sub_sup' univ univ_nonempty (fun i ↦ β * x i)
  have hlog_nonneg :
      0 ≤ Real.log (∑ i : ι, Real.exp (β * x i - univ.sup' univ_nonempty fun j ↦ β * x j)) :=
    Real.log_nonneg hone
  rw [hsup] at hlog_nonneg
  rw [hshift, hsup, one_div]
  have hmul : β⁻¹ * (β * vecMax x) = vecMax x := by field_simp [hβ.ne']
  nlinarith [inv_pos.mpr hβ]

/-- Fact A.2, Property 1 (upper bound, `prop:smax-max`): `smax_β(x) ≤ ‖x‖_max + log m / β`. -/
theorem smax_le_vecMax_add [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    smax β x ≤ vecMax x + Real.log (Fintype.card ι) / β := by
  rw [smax_eq]
  have hshift := Finset.log_sum_exp_eq_add_log_sum_exp_sub univ univ_nonempty
    (fun i ↦ β * x i) (univ.sup' univ_nonempty fun i ↦ β * x i)
  have hsup : univ.sup' univ_nonempty (fun i ↦ β * x i) = β * vecMax x :=
    vecMax_smul_of_nonneg hβ.le x
  have hle_card :
      ∑ i : ι, Real.exp (β * x i - univ.sup' univ_nonempty fun j ↦ β * x j) ≤
        (Fintype.card ι : ℝ) := by
    simpa only [card_univ] using
      Finset.sum_exp_sub_sup'_le_card univ univ_nonempty (fun i ↦ β * x i)
  have hpos :
      0 < ∑ i : ι, Real.exp (β * x i - univ.sup' univ_nonempty fun j ↦ β * x j) :=
    lt_of_lt_of_le zero_lt_one (Finset.one_le_sum_exp_sub_sup' univ univ_nonempty (fun i ↦ β * x i))
  have hlog_le :
      Real.log (∑ i : ι, Real.exp (β * x i - univ.sup' univ_nonempty fun j ↦ β * x j)) ≤
        Real.log (Fintype.card ι) :=
    Real.log_le_log hpos hle_card
  rw [hsup] at hlog_le
  rw [hshift, hsup, one_div, div_eq_inv_mul]
  have hmul : β⁻¹ * (β * vecMax x) = vecMax x := by field_simp [hβ.ne']
  nlinarith [inv_pos.mpr hβ]

/-- Fact A.2, Property 2 (Fréchet derivative, `prop:smax-grad-distrib`): the Fréchet derivative of
`smax β` at `x` is the linear functional `h ↦ h ⬝ᵥ smaxGrad β x`. -/
theorem hasFDerivAt_smax [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    HasFDerivAt (smax β) (dotCLM (smaxGrad β x)) x :=
  hasFDerivAt_lmsrCost (inv_pos.mpr hβ) x

/-- Every coordinate of `smaxGrad β x` is strictly positive. -/
theorem smaxGrad_pos [Nonempty ι] (β : ℝ) (x : ι → ℝ) (i : ι) :
    0 < smaxGrad β x i :=
  lmsrPrice_pos β⁻¹ x i

/-- The coordinates of `smaxGrad β x` sum to `1`. -/
theorem sum_smaxGrad [Nonempty ι] (β : ℝ) (x : ι → ℝ) :
    ∑ i, smaxGrad β x i = 1 :=
  sum_lmsrPrice β⁻¹ x

/-- Fact A.2, Property 2 (simplex membership, `prop:smax-grad-distrib`):
`∇ smax_β(x) ∈ Δ_m`. -/
theorem smaxGrad_mem_probSimplex [Nonempty ι] (β : ℝ) (x : ι → ℝ) :
    smaxGrad β x ∈ probSimplex ι :=
  (lmsrPrice_mem_openProbSimplex β⁻¹ x).1

/-- Fact A.2, Property 3 (convexity, `prop:smax-smooth`): `smax_β` is convex on `ℝ^m`. -/
theorem convexOn_smax [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (Set.univ : Set (ι → ℝ)) (smax β) :=
  convexOn_lmsrCost (inv_pos.mpr hβ)

/-- Along any line `t ↦ x + t • h`, the derivative of `t ↦ smax β (x + t • h)` is
`smaxGrad β (x + t • h) ⬝ᵥ h`. -/
private theorem hasDerivAt_smax_line [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ smax β (x + s • h)) (smaxGrad β (x + t • h) ⬝ᵥ h) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa only [one_smul, zero_add] using
      (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const h)
  have hcomp := (hasFDerivAt_smax hβ (x + t • h)).comp_hasDerivAt t hline
  simpa only [Function.comp_def, dotCLM_apply, dotProduct_comm] using hcomp

/-- The directional derivative of `t ↦ smaxGrad β (x + t • h) ⬝ᵥ h` equals `β` times the
variance of `h` under the distribution `p = smaxGrad β (x + t • h)`. -/
private theorem hasDerivAt_smaxGrad_dot_line [Nonempty ι] {β : ℝ} (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ smaxGrad β (x + s • h) ⬝ᵥ h)
      (β * ((∑ i, smaxGrad β (x + t • h) i * (h i) ^ 2) -
        (smaxGrad β (x + t • h) ⬝ᵥ h) ^ 2)) t := by
  let e : ℝ → ι → ℝ := fun s i ↦ Real.exp (β * (x i + s * h i))
  let Z : ℝ → ℝ := fun s ↦ ∑ i, e s i
  let N : ℝ → ℝ := fun s ↦ ∑ i, e s i * h i
  have he (i : ι) : HasDerivAt (fun s ↦ e s i) (β * h i * e t i) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ β * (x i + s * h i)) (β * h i) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x i + s * h i) (h i) t := by
        simpa only [one_mul, zero_add] using
          (hasDerivAt_const t (x i)).fun_add ((hasDerivAt_id' t).mul_const (h i))
      exact h1.const_mul β
    simpa only [e, mul_comm, mul_left_comm, mul_assoc] using harg.exp
  have hZ : HasDerivAt Z (β * N t) t := by
    have hsum : HasDerivAt Z (∑ i, β * h i * e t i) t :=
      HasDerivAt.fun_sum fun i _ ↦ he i
    convert hsum using 1
    simp only [N, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hN : HasDerivAt N (β * ∑ i, e t i * (h i) ^ 2) t := by
    have hsum : HasDerivAt N (∑ i, (β * h i * e t i) * h i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (he i).mul_const (h i)
    convert hsum using 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hZpos : 0 < Z t := sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  have hdiv := hN.fun_div hZ hZpos.ne'
  have hfun : (fun s : ℝ ↦ smaxGrad β (x + s • h) ⬝ᵥ h) = fun s ↦ N s / Z s := by
    funext s
    simp only [dotProduct, smaxGrad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, N, Z, e]
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by rw [div_mul_eq_mul_div]
  rw [hfun]
  convert hdiv using 1
  have hgrad (i : ι) : smaxGrad β (x + t • h) i = e t i / Z t := by
    simp only [smaxGrad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Z]
  have hdot : smaxGrad β (x + t • h) ⬝ᵥ h = N t / Z t := by
    rw [← congrFun hfun t]
  have hsq : ∑ i, smaxGrad β (x + t • h) i * (h i) ^ 2 = (∑ i, e t i * (h i) ^ 2) / Z t := by
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by rw [hgrad i, div_mul_eq_mul_div]
  rw [hdot, hsq]
  field_simp [hZpos.ne']

/-- Sharp `(β / 2)`-smoothness of `smax_β` with respect to `‖·‖_∞`:
`smax_β(x + h) ≤ smax_β(x) + ∇ smax_β(x) ⬝ᵥ h + (β / 2) * ‖h‖^2`. -/
theorem smax_add_le_half [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x h : ι → ℝ) :
    smax β (x + h) ≤ smax β x + smaxGrad β x ⬝ᵥ h + (β / 2) * ‖h‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ smax β (x + t • h)
  let df : ℝ → ℝ := fun t ↦ smaxGrad β (x + t • h) ⬝ᵥ h
  let g : ℝ → ℝ := fun t ↦ f t - f 0 - df 0 * t - (β / 2) * ‖h‖ ^ 2 * t ^ 2
  let dg : ℝ → ℝ := fun t ↦ df t - df 0 - β * ‖h‖ ^ 2 * t
  have hdg_deriv (t : ℝ) :
      HasDerivAt dg
        (β * ((∑ i, smaxGrad β (x + t • h) i * (h i) ^ 2) - (df t) ^ 2) - β * ‖h‖ ^ 2) t := by
    have h1 := (hasDerivAt_smaxGrad_dot_line (β := β) x h t).sub_const (df 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ β * ‖h‖ ^ 2 * s) (β * ‖h‖ ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (β * ‖h‖ ^ 2)
    exact h1.fun_sub h2
  have hdg_nonpos (t : ℝ) : deriv dg t ≤ 0 := by
    rw [(hdg_deriv t).deriv]
    have hsum_le : ∑ i, smaxGrad β (x + t • h) i * (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
      calc
        ∑ i, smaxGrad β (x + t • h) i * (h i) ^ 2
            ≤ ∑ i, smaxGrad β (x + t • h) i * ‖h‖ ^ 2 := by
              refine sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left ?_ (smaxGrad_pos β (x + t • h) i).le
              have hi : |h i| ≤ ‖h‖ := abs_apply_le_norm h i
              nlinarith [sq_abs (h i), abs_nonneg (h i), norm_nonneg h]
        _ = (∑ i, smaxGrad β (x + t • h) i) * ‖h‖ ^ 2 := by rw [← sum_mul]
        _ = ‖h‖ ^ 2 := by rw [sum_smaxGrad, one_mul]
    nlinarith [sq_nonneg (df t)]
  have hdg_anti : Antitone dg :=
    antitone_of_deriv_nonpos (fun t ↦ (hdg_deriv t).differentiableAt) hdg_nonpos
  have hg_deriv (t : ℝ) : HasDerivAt g (dg t) t := by
    have h1 := (hasDerivAt_smax_line hβ x h t).sub_const (f 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ df 0 * s) (df 0) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (df 0)
    have h3 : HasDerivAt (fun s : ℝ ↦ (β / 2) * ‖h‖ ^ 2 * s ^ 2) (β * ‖h‖ ^ 2 * t) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      convert hpow.const_mul ((β / 2) * ‖h‖ ^ 2) using 1
      ring
    exact (h1.fun_sub h2).fun_sub h3
  have hg_nonpos_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g t ≤ 0 := by
    intro t ht
    rw [(hg_deriv t).deriv]
    have h0 : dg 0 = 0 := by simp [dg]
    exact (hdg_anti ht.1).trans_eq h0
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ hg_nonpos_on t (interior_subset ht))
  have h10 : g 1 ≤ g 0 := hg_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = smax β (x + h) - smax β x - smaxGrad β x ⬝ᵥ h - (β / 2) * ‖h‖ ^ 2 := by
    simp [g, f, df]
  linarith

/-- Fact A.2, Property 3 (`prop:smax-smooth`): `β`-smoothness of `smax_β` with respect to `‖·‖_∞`:
`smax_β(x + h) ≤ smax_β(x) + ∇ smax_β(x) ⬝ᵥ h + β * ‖h‖^2`. -/
theorem smax_add_le [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x h : ι → ℝ) :
    smax β (x + h) ≤ smax β x + smaxGrad β x ⬝ᵥ h + β * ‖h‖ ^ 2 := by
  have hhalf := smax_add_le_half hβ x h
  nlinarith [sq_nonneg ‖h‖]

end SmoothMax

end Papers.arxiv_2110_11723
