module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2102_00445.Sec2Kernel

/-!
# Section 2 Kernel Roots and Bivariate Generating Functions

Diagonal $p = q$ and $x = w^2$ specialization, quadratic kernel roots $u_\pm$ (with a formal
counterexample to the misprinted denominator and sign in `arXiv:2102.00445v1`), and closed-form
bivariate generating functions $F(1; x, y, q, q)$ and $F(1; x, y, 0, 0)$ (Theorem 2.2,
`\label{thc2}`), proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid Finset PowerSeries
open scoped PowerSeries Papers.arxiv_2102_00445


/-- Coefficient homomorphism $\mathbb{Q}[p, q] \to \mathbb{Q}[p, q]$ setting $p \mapsto q$. -/
noncomputable def eqPQ : CoeffPQ →+* CoeffPQ := MvPolynomial.eval₂Hom MvPolynomial.C fun _ ↦ qVar
lemma eqPQ_def : eqPQ = MvPolynomial.eval₂Hom MvPolynomial.C fun _ ↦ qVar := by rfl
@[simp] lemma eqPQ_pVar : eqPQ pVar = qVar := by rw [eqPQ_def, pVar_def]; simp
@[simp] lemma eqPQ_qVar : eqPQ qVar = qVar := by rw [eqPQ_def, qVar_def]; simp

/-- Ring homomorphism `BivSeries →+* BivSeries` setting `p ↦ q` and `x ↦ x^2`, so that the
outer indeterminate `xSer` represents `w = √x`. -/
noncomputable def substPQQ_W2 : BivSeries →+* BivSeries where
  toFun S := expand 2 (by norm_num) (PowerSeries.map (PowerSeries.map eqPQ) S)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
lemma substPQQ_W2_apply (S : BivSeries) :
    substPQQ_W2 S = expand 2 (by norm_num) (PowerSeries.map (PowerSeries.map eqPQ) S) := by rfl
@[simp] lemma substPQQ_W2_xSer : substPQQ_W2 xSer = xSer ^ 2 := by
  rw [substPQQ_W2_apply, xSer_def, map_X, expand_X]
@[simp] lemma substPQQ_W2_ySer : substPQQ_W2 ySer = ySer := by
  rw [substPQQ_W2_apply, ySer_def, map_C, map_X, expand_C]
@[simp] lemma substPQQ_W2_pSer : substPQQ_W2 pSer = qSer := by
  rw [substPQQ_W2_apply, pSer_def, qSer_def, map_C, map_C, eqPQ_pVar, expand_C]
@[simp] lemma substPQQ_W2_qSer : substPQQ_W2 qSer = qSer := by
  rw [substPQQ_W2_apply, qSer_def, map_C, map_C, eqPQ_qVar, expand_C]

private lemma bivCoeff_substPQQ_W2 (m k : ℕ) (S : BivSeries) :
    bivCoeff m k (substPQQ_W2 S) = if 2 ∣ m then eqPQ (bivCoeff (m / 2) k S) else 0 := by
  rw [substPQQ_W2_apply, bivCoeff_def, coeff_expand]
  split_ifs <;> [rw [coeff_map, coeff_map, ← bivCoeff_def]; rw [map_zero]]

private lemma substPQQ_W2_sumFrom {H : ℕ → BivSeries} (a₀ : ℕ) :
    substPQQ_W2 (sumFrom H a₀) = sumFrom (fun s ↦ substPQQ_W2 (H s)) a₀ := by
  refine bivSeries_ext fun m k ↦ ?_; rw [bivCoeff_substPQQ_W2, sumFrom_def, bivCoeff_mk]
  split_ifs with h
  · rw [sumFrom_def, bivCoeff_mk, map_sum]; exact sum_congr rfl fun _ _ ↦ by
      rw [bivCoeff_substPQQ_W2, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · symm; rw [sumFrom_def, bivCoeff_mk]; exact sum_eq_zero fun _ _ ↦ by
      rw [bivCoeff_substPQQ_W2, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

private lemma substPQQ_W2_kernel_eq (u : BivSeries) :
    ((1 - u) ^ 2 * (1 - ySer * u) ^ 2 - sec2KernelFactor qSer u ^ 2 * xSer ^ 2) *
      evalU (fun a ↦ substPQQ_W2 (F_a a)) u =
      xSer ^ 2 * ySer * (1 - u) ^ 2 * (1 - ySer * u) + xSer ^ 2 * (1 - ySer * u) *
        (2 * ySer * u * (1 - u) + 2 * qSer * (1 - u) * (1 - ySer * u) - (1 - ySer * u)) *
          substPQQ_W2 F_series +
      xSer ^ 2 * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne (fun a ↦ substPQQ_W2 (F_a a)) := by
  have hH : ∀ s m j, j < s → bivCoeff m j (substPQQ_W2 (F_a s)) = 0 := fun s m j hjs ↦ by
    rw [bivCoeff_substPQQ_W2]; split_ifs
    · have h0 := F_a_def s ▸ bivCoeff_genSeriesOf_eq_zero_of_lt (m := m / 2) _ _ hjs
      rw [h0, map_zero]
    · rfl
  have hrec : ∀ {a : ℕ}, 1 ≤ a → substPQQ_W2 (F_a a) = xSer ^ 2 * ySer ^ a +
      ∑ s ∈ Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + qSer + qSer) * xSer ^ 2 * ySer ^ (a - s) *
          substPQQ_W2 (F_a s) + qSer * qSer * xSer ^ 2 * substPQQ_W2 (F_a a) +
      2 * ∑ s ∈ Icc 2 a,
        xSer ^ 2 * (∑ j ∈ Icc (a + 1 - s) (a - 1), ySer ^ j) * substPQQ_W2 (F_a s) +
      xSer ^ 2 * (2 * (∑ j ∈ Icc 1 (a - 1), ySer ^ j) + qSer + qSer) *
        sumFrom (fun s ↦ substPQQ_W2 (F_a s)) (a + 1) +
      xSer ^ 2 * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * substPQQ_W2 (F_a s)) (a + 2) :=
    fun ha ↦ by
      simpa only [map_add, map_mul, map_pow, map_sum, map_ofNat, map_natCast, substPQQ_W2_xSer,
        substPQQ_W2_ySer, substPQQ_W2_pSer, substPQQ_W2_qSer, substPQQ_W2_sumFrom] using
        congrArg substPQQ_W2 (F_a_rec ha)
  have hev1 : evalU (fun a ↦ substPQQ_W2 (F_a a)) 1 = substPQQ_W2 F_series := by
    rw [← sumFrom_one_eq_evalU_one, ← substPQQ_W2_sumFrom, sumFrom_one_eq_evalU_one, evalU_F_a_one]
  have hk := graded_kernel_eq hH hrec u
  rwa [hev1, ← sq (sec2KernelFactor qSer u), show qSer + qSer = 2 * qSer from (two_mul qSer).symm]
    at hk

/-- Inverse $(1 - y)^{-1}$ in `CoeffPQ⟦X⟧`. -/
noncomputable def invOneSubY : CoeffPQ⟦X⟧ := invOfUnit (1 - X) 1
private lemma one_sub_X_mul_invOneSubY : (1 - X : CoeffPQ⟦X⟧) * invOneSubY = 1 :=
  mul_invOfUnit (1 - X) 1 (by simp)

/-- Linear coefficient `((1 - w q)(y + 1) + 2 w y)` of the positive-branch kernel quadratic. -/
noncomputable def sec2QuadBPlus : BivSeries := (1 - xSer * qSer) * (ySer + 1) + 2 * xSer * ySer
lemma sec2QuadBPlus_def :
    sec2QuadBPlus = (1 - xSer * qSer) * (ySer + 1) + 2 * xSer * ySer := by rfl

/-- Constant term `1 - w(q - 1)` of the positive-branch kernel quadratic. -/
noncomputable def sec2QuadCPlus : BivSeries := 1 - xSer * (qSer - 1)
lemma sec2QuadCPlus_def : sec2QuadCPlus = 1 - xSer * (qSer - 1) := by rfl

/-- Linear coefficient `((1 + w q)(y + 1) - 2 w y)` of the negative-branch kernel quadratic. -/
noncomputable def sec2QuadBMinus : BivSeries := (1 + xSer * qSer) * (ySer + 1) - 2 * xSer * ySer
lemma sec2QuadBMinus_def :
    sec2QuadBMinus = (1 + xSer * qSer) * (ySer + 1) - 2 * xSer * ySer := by rfl

/-- Constant term `1 + w(q - 1)` of the negative-branch kernel quadratic. -/
noncomputable def sec2QuadCMinus : BivSeries := 1 + xSer * (qSer - 1)
lemma sec2QuadCMinus_def : sec2QuadCMinus = 1 + xSer * (qSer - 1) := by rfl

/-- Formal power series square root of the positive-branch discriminant normalized to `1 - y`. -/
noncomputable def sec2SqrtDiscPlus : BivSeries :=
  (1 - ySer) * posSqrt (C (invOneSubY ^ 2) * (sec2QuadBPlus ^ 2 - 4 * ySer * sec2QuadCPlus ^ 2))
lemma sec2SqrtDiscPlus_def : sec2SqrtDiscPlus = (1 - ySer) *
    posSqrt (C (invOneSubY ^ 2) * (sec2QuadBPlus ^ 2 - 4 * ySer * sec2QuadCPlus ^ 2)) := by
  unfold sec2SqrtDiscPlus; rfl

/-- Formal power series square root of the negative-branch discriminant normalized to `1 - y`. -/
noncomputable def sec2SqrtDiscMinus : BivSeries :=
  (1 - ySer) * posSqrt (C (invOneSubY ^ 2) * (sec2QuadBMinus ^ 2 - 4 * ySer * sec2QuadCMinus ^ 2))
lemma sec2SqrtDiscMinus_def : sec2SqrtDiscMinus = (1 - ySer) *
    posSqrt (C (invOneSubY ^ 2) * (sec2QuadBMinus ^ 2 - 4 * ySer * sec2QuadCMinus ^ 2)) := by
  unfold sec2SqrtDiscMinus; rfl

private lemma constantCoeff_normDisc {B C₀ : BivSeries}
    (hB : constantCoeff B = X + 1) (hC : constantCoeff C₀ = 1) :
    constantCoeff (C (invOneSubY ^ 2) * (B ^ 2 - 4 * ySer * C₀ ^ 2)) = 1 := by
  rw [map_mul, constantCoeff_C, map_sub, map_pow, map_mul, map_mul, map_ofNat, map_pow,
    ySer_def, constantCoeff_C, hB, hC]
  calc invOneSubY ^ 2 * ((X + 1) ^ 2 - 4 * X * 1 ^ 2) = ((1 - X) * invOneSubY) ^ 2 := by ring
    _ = 1 := by rw [one_sub_X_mul_invOneSubY, one_pow]

private lemma constantCoeff_quadBC :
    constantCoeff sec2QuadBPlus = X + 1 ∧ constantCoeff sec2QuadCPlus = 1 ∧
    constantCoeff sec2QuadBMinus = X + 1 ∧ constantCoeff sec2QuadCMinus = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sec2QuadBPlus_def, xSer_def, ySer_def]; simp [add_comm]
  · rw [sec2QuadCPlus_def, xSer_def]; simp
  · rw [sec2QuadBMinus_def, xSer_def, ySer_def]; simp [add_comm]
  · rw [sec2QuadCMinus_def, xSer_def]; simp

private lemma sqrtDisc_sq_aux {B C₀ : BivSeries}
    (hB : constantCoeff B = X + 1) (hC : constantCoeff C₀ = 1) :
    ((1 - ySer) * posSqrt (C (invOneSubY ^ 2) * (B ^ 2 - 4 * ySer * C₀ ^ 2))) ^ 2 =
      B ^ 2 - 4 * ySer * C₀ ^ 2 := by
  have h1 : (1 - ySer) * C invOneSubY = 1 := by
    rw [ySer_def, ← map_one C, ← map_sub, ← map_mul, one_sub_X_mul_invOneSubY]
  rw [mul_pow, posSqrt_sq (constantCoeff_normDisc hB hC), map_pow]
  calc (1 - ySer) ^ 2 * (C invOneSubY ^ 2 * (B ^ 2 - 4 * ySer * C₀ ^ 2))
      = ((1 - ySer) * C invOneSubY) ^ 2 * (B ^ 2 - 4 * ySer * C₀ ^ 2) := by ring
    _ = _ := by rw [h1, one_pow, one_mul]

/-- Squaring identity for `sec2SqrtDiscPlus`. -/
theorem sec2SqrtDiscPlus_sq :
    sec2SqrtDiscPlus ^ 2 = sec2QuadBPlus ^ 2 - 4 * ySer * sec2QuadCPlus ^ 2 :=
  sec2SqrtDiscPlus_def ▸ sqrtDisc_sq_aux constantCoeff_quadBC.1 constantCoeff_quadBC.2.1

/-- Squaring identity for `sec2SqrtDiscMinus`. -/
theorem sec2SqrtDiscMinus_sq :
    sec2SqrtDiscMinus ^ 2 = sec2QuadBMinus ^ 2 - 4 * ySer * sec2QuadCMinus ^ 2 :=
  sec2SqrtDiscMinus_def ▸ sqrtDisc_sq_aux constantCoeff_quadBC.2.2.1 constantCoeff_quadBC.2.2.2

lemma constantCoeff_sec2SqrtDiscPlus : constantCoeff sec2SqrtDiscPlus = 1 - X := by
  rw [sec2SqrtDiscPlus_def, map_mul, constantCoeff_posSqrt,
    ySer_def, map_sub, map_one, constantCoeff_C, mul_one]

lemma constantCoeff_sec2SqrtDiscMinus : constantCoeff sec2SqrtDiscMinus = 1 - X := by
  rw [sec2SqrtDiscMinus_def, map_mul, constantCoeff_posSqrt,
    ySer_def, map_sub, map_one, constantCoeff_C, mul_one]

/-- Positive-branch formal power series root $u_+$ of the specialized catalytic kernel under
$p = q$ and $x = w^2$ (`w = xSer`). -/
noncomputable def sec2RootPlus : BivSeries :=
  2 * sec2QuadCPlus * invOfUnit (sec2QuadBPlus + sec2SqrtDiscPlus) (unitOfInvertible 2)
lemma sec2RootPlus_def : sec2RootPlus =
    2 * sec2QuadCPlus * invOfUnit (sec2QuadBPlus + sec2SqrtDiscPlus) (unitOfInvertible 2) := by
  rfl

/-- Negative-branch formal power series root $u_-$ of the specialized catalytic kernel under
$p = q$ and $x = w^2$ (`w = xSer`). -/
noncomputable def sec2RootMinus : BivSeries :=
  2 * sec2QuadCMinus * invOfUnit (sec2QuadBMinus + sec2SqrtDiscMinus) (unitOfInvertible 2)
lemma sec2RootMinus_def : sec2RootMinus =
    2 * sec2QuadCMinus * invOfUnit (sec2QuadBMinus + sec2SqrtDiscMinus) (unitOfInvertible 2) := by
  rfl

private lemma root_props {B C₀ S : BivSeries}
    (hB : constantCoeff B = X + 1) (hC : constantCoeff C₀ = 1) (hS : constantCoeff S = 1 - X)
    (hSq : S ^ 2 = B ^ 2 - 4 * ySer * C₀ ^ 2) :
    let u := 2 * C₀ * invOfUnit (B + S) (unitOfInvertible 2)
    constantCoeff u = 1 ∧ 2 * ySer * C₀ * u = B - S ∧ ySer * C₀ * u ^ 2 - B * u + C₀ = 0 := by
  intro u
  have h2ne : (2 : CoeffPQ⟦X⟧) ≠ 0 := (isUnit_of_invertible (2 : CoeffPQ⟦X⟧)).ne_zero
  have h2Bne : (2 : BivSeries) ≠ 0 := fun h ↦
    h2ne (by simpa [map_ofNat] using congrArg constantCoeff h)
  have hBS : constantCoeff (B + S) = (unitOfInvertible (2 : CoeffPQ⟦X⟧) : CoeffPQ⟦X⟧) := by
    rw [val_unitOfInvertible, map_add, hB, hS]; ring
  have hmul : (B + S) * u = 2 * C₀ := by
    dsimp only [u]; rw [mul_left_comm, mul_invOfUnit _ (unitOfInvertible 2) hBS, mul_one]
  have hcu : constantCoeff u = 1 := by
    have hc : (2 : CoeffPQ⟦X⟧) * constantCoeff u = 2 := calc
      (2 : CoeffPQ⟦X⟧) * constantCoeff u = constantCoeff (B + S) * constantCoeff u := by
        rw [hBS, val_unitOfInvertible]
      _ = constantCoeff ((B + S) * u) := (map_mul _ _ _).symm
      _ = constantCoeff (2 * C₀) := by rw [hmul]
      _ = 2 := by rw [map_mul, map_ofNat, hC, mul_one]
    exact mul_left_cancel₀ h2ne (hc.trans (mul_one _).symm)
  have h2C : (2 * C₀ : BivSeries) ≠ 0 := fun h ↦ by
    have hc := congrArg constantCoeff h
    rw [map_mul, map_ofNat, hC, mul_one, map_zero] at hc
    exact h2ne hc
  have hrat : 2 * ySer * C₀ * u = B - S := sub_eq_zero.mp <| mul_left_cancel₀ h2C <| by
    have h0 : 2 * C₀ * (2 * ySer * C₀ * u - (B - S)) = 0 := by
      linear_combination u * hSq + (B - S) * hmul
    exact h0.trans (mul_zero _).symm
  have hy_ne : (ySer : BivSeries) ≠ 0 := fun h ↦ by
    have hy1 : bivCoeff 0 1 ySer = 1 := by simp [ySer_def, bivCoeff_def]
    rw [h, bivCoeff_zero] at hy1; exact one_ne_zero hy1.symm
  have h4yc : (4 * ySer * C₀ : BivSeries) ≠ 0 := by
    rw [show (4 * ySer * C₀ : BivSeries) = 2 * ySer * (2 * C₀) by ring]
    exact mul_ne_zero (mul_ne_zero h2Bne hy_ne) h2C
  have hquad : ySer * C₀ * u ^ 2 - B * u + C₀ = 0 := mul_left_cancel₀ h4yc <| by
    have h0 : 4 * ySer * C₀ * (ySer * C₀ * u ^ 2 - B * u + C₀) = 0 := by
      linear_combination hSq - (B + S - 2 * ySer * C₀ * u) * hrat
    exact h0.trans (mul_zero _).symm
  exact ⟨hcu, hrat, hquad⟩

lemma constantCoeff_sec2RootPlus : constantCoeff sec2RootPlus = 1 :=
  sec2RootPlus_def ▸ (root_props constantCoeff_quadBC.1 constantCoeff_quadBC.2.1
    constantCoeff_sec2SqrtDiscPlus sec2SqrtDiscPlus_sq).1

lemma constantCoeff_sec2RootMinus : constantCoeff sec2RootMinus = 1 :=
  sec2RootMinus_def ▸ (root_props constantCoeff_quadBC.2.2.1 constantCoeff_quadBC.2.2.2
    constantCoeff_sec2SqrtDiscMinus sec2SqrtDiscMinus_sq).1

/-- Rationalized product identity `2 * y * c_+ * u_+ = B_+ - √D_+`. -/
theorem two_mul_ySer_mul_cPlus_mul_sec2RootPlus :
    2 * ySer * sec2QuadCPlus * sec2RootPlus = sec2QuadBPlus - sec2SqrtDiscPlus :=
  sec2RootPlus_def ▸ (root_props constantCoeff_quadBC.1 constantCoeff_quadBC.2.1
    constantCoeff_sec2SqrtDiscPlus sec2SqrtDiscPlus_sq).2.1

/-- Rationalized product identity `2 * y * c_- * u_- = B_- - √D_-`. -/
theorem two_mul_ySer_mul_cMinus_mul_sec2RootMinus :
    2 * ySer * sec2QuadCMinus * sec2RootMinus = sec2QuadBMinus - sec2SqrtDiscMinus :=
  sec2RootMinus_def ▸ (root_props constantCoeff_quadBC.2.2.1 constantCoeff_quadBC.2.2.2
    constantCoeff_sec2SqrtDiscMinus sec2SqrtDiscMinus_sq).2.1

/-- Positive-branch quadratic kernel identity $(1 - u_+)(1 - y u_+) - w K_q(u_+) = 0$. -/
theorem sec2RootPlus_quad_eq :
    (1 - sec2RootPlus) * (1 - ySer * sec2RootPlus) -
      xSer * sec2KernelFactor qSer sec2RootPlus = 0 := by
  have h0 := sec2RootPlus_def ▸ (root_props constantCoeff_quadBC.1 constantCoeff_quadBC.2.1
    constantCoeff_sec2SqrtDiscPlus sec2SqrtDiscPlus_sq).2.2
  rw [sec2QuadBPlus_def, sec2QuadCPlus_def] at h0
  rw [sec2KernelFactor_def]; linear_combination h0

/-- Negative-branch quadratic kernel identity $(1 - u_-)(1 - y u_-) + w K_q(u_-) = 0$. -/
theorem sec2RootMinus_quad_eq :
    (1 - sec2RootMinus) * (1 - ySer * sec2RootMinus) +
      xSer * sec2KernelFactor qSer sec2RootMinus = 0 := by
  have h0 := sec2RootMinus_def ▸ (root_props constantCoeff_quadBC.2.2.1 constantCoeff_quadBC.2.2.2
    constantCoeff_sec2SqrtDiscMinus sec2SqrtDiscMinus_sq).2.2
  rw [sec2QuadBMinus_def, sec2QuadCMinus_def] at h0
  rw [sec2KernelFactor_def]; linear_combination h0

private lemma one_sub_ySer_mul_root_ne_zero {u : BivSeries} (hu : constantCoeff u = 1) :
    1 - ySer * u ≠ 0 := fun h ↦ by
  have hc := congrArg (fun S ↦ constantCoeff (constantCoeff S)) h; simp [ySer_def, hu] at hc

/-- Distinctness of the two formal power series kernel roots $u_+$ and $u_-$. -/
theorem sec2RootPlus_sub_sec2RootMinus_ne_zero : sec2RootPlus - sec2RootMinus ≠ 0 := by
  intro hsub; have heq : sec2RootPlus = sec2RootMinus := sub_eq_zero.mp hsub
  have hsum : 2 * ((1 - sec2RootPlus) * (1 - ySer * sec2RootPlus)) = 0 := by
    have hm := sec2RootMinus_quad_eq; rw [← heq] at hm
    linear_combination sec2RootPlus_quad_eq + hm
  have h2ne : (2 : BivSeries) ≠ 0 := fun h ↦
    (isUnit_of_invertible (2 : CoeffPQ⟦X⟧)).ne_zero
      (by simpa [map_ofNat] using congrArg constantCoeff h)
  have hprod := mul_left_cancel₀ h2ne (hsum.trans (mul_zero _).symm)
  have hup : sec2RootPlus = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (one_sub_ySer_mul_root_ne_zero constantCoeff_sec2RootPlus))).symm
  have hq1 := sec2RootPlus_quad_eq
  rw [hup, sub_self, zero_mul, zero_sub, neg_eq_zero, sec2KernelFactor_def] at hq1
  have hxy : xSer * (ySer - 1) = 0 := by
    rwa [show xSer * (qSer * ySer * 1 * (1 - 1) - ySer * 1 ^ 2 - qSer * 1 +
      2 * ySer * 1 + qSer - 1) = xSer * (ySer - 1) by ring] at hq1
  rcases mul_eq_zero.mp hxy with hx0 | hy1
  · exact xSer_ne_zero hx0
  · exact one_sub_ySer_ne_zero (by linear_combination -hy1)

/-- Positive-sign real quadratic polynomial from $K(u; x, y, q, q) = 0$. -/
noncomputable def sec2QuadEqPlusReal (x y q u : ℝ) : ℝ :=
  -1 + (q - 1) * √x + ((1 - √x * q) * (y + 1) + 2 * √x * y) * u + (-y + (q - 1) * √x * y) * u ^ 2

/-- Negative-sign real quadratic polynomial from $K(u; x, y, q, q) = 0$. -/
noncomputable def sec2QuadEqMinusReal (x y q u : ℝ) : ℝ :=
  1 + (q - 1) * √x + ((-1 - √x * q) * (y + 1) + 2 * √x * y) * u + (y + (q - 1) * √x * y) * u ^ 2

/-- Literal displayed positive-branch root expression on $\mathbb{R}$ (containing the squared
denominator factor and sign misprint $1 + \sqrt{x}(q - 1)$). -/
noncomputable def sec2PaperDisplayedRootPlus (x y q : ℝ) : ℝ :=
  (1 - √(1 - 4 * y * ((q * √x + 1) ^ 2 + √x * (2 * q - 1) * (-2 - √x)) /
      ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2)) /
    (2 * y * (1 + √x * (q - 1)) / ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2)

/-- Literal displayed negative-branch root expression on $\mathbb{R}$ (containing the squared
denominator factor). -/
noncomputable def sec2PaperDisplayedRootMinus (x y q : ℝ) : ℝ :=
  (1 - √(1 - 4 * y * ((q * √x - 1) ^ 2 + √x * (2 * q - 1) * (2 - √x)) /
      ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2)) /
    (2 * y * (1 + √x * (q - 1)) / ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2)

/-- Repaired positive-branch real root expression (unsquared denominator and
$1 - \sqrt{x}(q - 1)$). -/
noncomputable def sec2RepairedRootPlusReal (x y q : ℝ) : ℝ :=
  (1 - √(1 - 4 * y * ((q * √x + 1) ^ 2 + √x * (2 * q - 1) * (-2 - √x)) /
      ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2)) /
    (2 * y * (1 - √x * (q - 1)) / ((1 - √x * q) * (y + 1) + 2 * √x * y))

/-- Repaired negative-branch real root expression (unsquared denominator factor). -/
noncomputable def sec2RepairedRootMinusReal (x y q : ℝ) : ℝ :=
  (1 - √(1 - 4 * y * ((q * √x - 1) ^ 2 + √x * (2 * q - 1) * (2 - √x)) /
      ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2)) /
    (2 * y * (1 + √x * (q - 1)) / ((1 + √x * q) * (y + 1) - 2 * √x * y))

private lemma real_repaired_root_vanishes {a b c r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ^ 2 = 1 - 4 * a * c / b ^ 2) :
    a * ((1 - r) / (2 * a / b)) ^ 2 - b * ((1 - r) / (2 * a / b)) + c = 0 := by
  have h1 : (1 - r) / (2 * a / b) = b * (1 - r) / (2 * a) := by
    rw [div_div_eq_mul_div, mul_comm (1 - r) b]
  have h2 : a * (b * (1 - r) / (2 * a)) ^ 2 - b * (b * (1 - r) / (2 * a)) + c =
      b ^ 2 * ((r ^ 2 - (1 - 4 * a * c / b ^ 2)) / (4 * a)) := by field_simp [ha, hb]; ring
  rw [h1, h2, hr, sub_self, zero_div, mul_zero]

/-- Counterexample at $(x, y, q) = (1/16, 3/7, 0)$ disproving both literal displayed branches
`sec2PaperDisplayedRootPlus` and `sec2PaperDisplayedRootMinus`, paired with universal
verification of the repaired root formulas on $\mathbb{R}$. -/
theorem sec2_paper_root_formula_erratum :
    sec2QuadEqPlusReal (1 / 16) (3 / 7) 0 (sec2PaperDisplayedRootPlus (1 / 16) (3 / 7) 0) ≠ 0 ∧
    sec2QuadEqMinusReal (1 / 16) (3 / 7) 0 (sec2PaperDisplayedRootMinus (1 / 16) (3 / 7) 0) ≠ 0 ∧
    (∀ x y q : ℝ,
      (1 - √x * q) * (y + 1) + 2 * √x * y ≠ 0 → y * (1 - √x * (q - 1)) ≠ 0 →
      0 ≤ 1 - 4 * y * ((q * √x + 1) ^ 2 + √x * (2 * q - 1) * (-2 - √x)) /
        ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2 →
      sec2QuadEqPlusReal x y q (sec2RepairedRootPlusReal x y q) = 0) ∧
    (∀ x y q : ℝ,
      (1 + √x * q) * (y + 1) - 2 * √x * y ≠ 0 → y * (1 + √x * (q - 1)) ≠ 0 →
      0 ≤ 1 - 4 * y * ((q * √x - 1) ^ 2 + √x * (2 * q - 1) * (2 - √x)) /
        ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2 →
      sec2QuadEqMinusReal x y q (sec2RepairedRootMinusReal x y q) = 0) := by
  have hsq_x : √(1 / 16 : ℝ) = 1 / 4 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  have hsq_p : √(4 / 529 : ℝ) = 2 / 23 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  have hsq_m : √(100 / 289 : ℝ) = 10 / 17 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [sec2QuadEqPlusReal, sec2PaperDisplayedRootPlus]; rw [hsq_x]
    rw [show (1 : ℝ) - 4 * (3 / 7) *
        ((0 * (1 / 4) + 1) ^ 2 + 1 / 4 * (2 * 0 - 1) * (-2 - 1 / 4)) /
        ((1 - 1 / 4 * 0) * (3 / 7 + 1) + 2 * (1 / 4) * (3 / 7)) ^ 2 = 4 / 529 by norm_num, hsq_p]
    norm_num
  · dsimp only [sec2QuadEqMinusReal, sec2PaperDisplayedRootMinus]; rw [hsq_x]
    rw [show (1 : ℝ) - 4 * (3 / 7) *
        ((0 * (1 / 4) - 1) ^ 2 + 1 / 4 * (2 * 0 - 1) * (2 - 1 / 4)) /
        ((1 + 1 / 4 * 0) * (3 / 7 + 1) - 2 * (1 / 4) * (3 / 7)) ^ 2 = 100 / 289 by norm_num,
      hsq_m]; norm_num
  · intro x y q hB hyc hrad; dsimp only [sec2QuadEqPlusReal, sec2RepairedRootPlusReal]
    have hR2 : √(1 - 4 * y * ((q * √x + 1) ^ 2 + √x * (2 * q - 1) * (-2 - √x)) /
          ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2) ^ 2 =
        1 - 4 * (y * (1 - √x * (q - 1))) * (1 - √x * (q - 1)) /
          ((1 - √x * q) * (y + 1) + 2 * √x * y) ^ 2 := by rw [Real.sq_sqrt hrad]; ring
    have hvan := real_repaired_root_vanishes hyc hB hR2
    rw [show 2 * (y * (1 - √x * (q - 1))) = 2 * y * (1 - √x * (q - 1)) by ring] at hvan
    linear_combination -hvan
  · intro x y q hB hyc hrad; dsimp only [sec2QuadEqMinusReal, sec2RepairedRootMinusReal]
    have hR2 : √(1 - 4 * y * ((q * √x - 1) ^ 2 + √x * (2 * q - 1) * (2 - √x)) /
          ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2) ^ 2 =
        1 - 4 * (y * (1 + √x * (q - 1))) * (1 + √x * (q - 1)) /
          ((1 + √x * q) * (y + 1) - 2 * √x * y) ^ 2 := by rw [Real.sq_sqrt hrad]; ring
    have hvan := real_repaired_root_vanishes hyc hB hR2
    rw [show 2 * (y * (1 + √x * (q - 1))) = 2 * y * (1 + √x * (q - 1)) by ring] at hvan
    linear_combination hvan

/-! ### 4. Bivariate Generating Function $F(1; x, y, q, q)$ and $F(1; x, y, 0, 0)$ -/

private lemma thm2_elim_poly_id {R : Type*} [CommRing R] (w y q up um Fw dFw : R) :
    (w ^ 2 * y * (1 - up) ^ 2 * (1 - y * up) + w ^ 2 * (1 - y * up) *
        (2 * y * up * (1 - up) + 2 * q * (1 - up) * (1 - y * up) - (1 - y * up)) * Fw +
        w ^ 2 * (1 - up) * (1 - y * up) ^ 2 * dFw) * ((1 - um) * (1 - y * um) ^ 2) -
    (w ^ 2 * y * (1 - um) ^ 2 * (1 - y * um) + w ^ 2 * (1 - y * um) *
        (2 * y * um * (1 - um) + 2 * q * (1 - um) * (1 - y * um) - (1 - y * um)) * Fw +
        w ^ 2 * (1 - um) * (1 - y * um) ^ 2 * dFw) * ((1 - up) * (1 - y * up) ^ 2) =
    -(w ^ 2 * (1 - y * up) * (1 - y * um) * (up - um) *
      ((up * um * y * (y - 2) + (up + um) * y - 2 * y + 1) * Fw -
        (up - 1) * (um - 1) * y * (y - 1))) := by ring

/-- Cleared-denominator bivariate generating function identity for $F(1; w^2, y, q, q)$. -/
theorem thm2_2_F_qq_cleared :
    (sec2RootPlus * sec2RootMinus * ySer * (ySer - 2) +
        (sec2RootPlus + sec2RootMinus) * ySer - 2 * ySer + 1) * substPQQ_W2 F_series =
      (sec2RootPlus - 1) * (sec2RootMinus - 1) * ySer * (ySer - 1) := by
  have hk_p := substPQQ_W2_kernel_eq sec2RootPlus
  have hk_m := substPQQ_W2_kernel_eq sec2RootMinus
  have hker_p : (1 - sec2RootPlus) ^ 2 * (1 - ySer * sec2RootPlus) ^ 2 -
      sec2KernelFactor qSer sec2RootPlus ^ 2 * xSer ^ 2 = 0 := by
    linear_combination ((1 - sec2RootPlus) * (1 - ySer * sec2RootPlus) +
      xSer * sec2KernelFactor qSer sec2RootPlus) * sec2RootPlus_quad_eq
  have hker_m : (1 - sec2RootMinus) ^ 2 * (1 - ySer * sec2RootMinus) ^ 2 -
      sec2KernelFactor qSer sec2RootMinus ^ 2 * xSer ^ 2 = 0 := by
    linear_combination ((1 - sec2RootMinus) * (1 - ySer * sec2RootMinus) -
      xSer * sec2KernelFactor qSer sec2RootMinus) * sec2RootMinus_quad_eq
  rw [hker_p, zero_mul] at hk_p; rw [hker_m, zero_mul] at hk_m
  have helim := thm2_elim_poly_id xSer ySer qSer sec2RootPlus sec2RootMinus
    (substPQQ_W2 F_series) (derivUAtOne (fun a ↦ substPQQ_W2 (F_a a)))
  rw [← hk_p, ← hk_m, zero_mul, zero_mul, sub_zero, eq_comm, neg_eq_zero] at helim
  have hfac_ne : xSer ^ 2 * (1 - ySer * sec2RootPlus) * (1 - ySer * sec2RootMinus) *
      (sec2RootPlus - sec2RootMinus) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 xSer_ne_zero)
      (one_sub_ySer_mul_root_ne_zero constantCoeff_sec2RootPlus))
      (one_sub_ySer_mul_root_ne_zero constantCoeff_sec2RootMinus))
      sec2RootPlus_sub_sec2RootMinus_ne_zero
  exact sub_eq_zero.mp (mul_left_cancel₀ hfac_ne (helim.trans (mul_zero _).symm))

/-- Unit `(1 - y)^2` in `CoeffPQ⟦X⟧`, the `w = 0` constant term of the denominator of $F$. -/
noncomputable def sec2DenUnit : (CoeffPQ⟦X⟧)ˣ where
  val := (1 - X) ^ 2; inv := invOneSubY ^ 2
  val_inv := by rw [← mul_pow, one_sub_X_mul_invOneSubY, one_pow]
  inv_val := by rw [← mul_pow, mul_comm, one_sub_X_mul_invOneSubY, one_pow]
lemma sec2DenUnit_val : (sec2DenUnit : CoeffPQ⟦X⟧) = (1 - X) ^ 2 := by rfl

private lemma constantCoeff_den_of_one {u₁ u₂ : BivSeries}
    (h₁ : constantCoeff u₁ = 1) (h₂ : constantCoeff u₂ = 1) :
    constantCoeff (u₁ * u₂ * ySer * (ySer - 2) + (u₁ + u₂) * ySer - 2 * ySer + 1) =
      (sec2DenUnit : CoeffPQ⟦X⟧) := by
  rw [sec2DenUnit_val]
  simp only [ySer_def, map_add, map_sub, map_mul, map_one, map_ofNat, h₁, h₂, constantCoeff_C]
  ring

/-- Closed-form bivariate generating function $F(1; w^2, y, q, q)$ in `BivSeries`. -/
theorem thm2_2_F_qq :
    substPQQ_W2 F_series = (sec2RootPlus - 1) * (sec2RootMinus - 1) * ySer * (ySer - 1) *
      invOfUnit (sec2RootPlus * sec2RootMinus * ySer * (ySer - 2) +
        (sec2RootPlus + sec2RootMinus) * ySer - 2 * ySer + 1) sec2DenUnit := by
  have hinv := invOfUnit_mul _ sec2DenUnit
    (constantCoeff_den_of_one constantCoeff_sec2RootPlus constantCoeff_sec2RootMinus)
  calc substPQQ_W2 F_series
      = invOfUnit _ sec2DenUnit * ((sec2RootPlus * sec2RootMinus * ySer * (ySer - 2) +
          (sec2RootPlus + sec2RootMinus) * ySer - 2 * ySer + 1) * substPQQ_W2 F_series) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [thm2_2_F_qq_cleared, mul_comm]

/-- Specialization homomorphism `BivSeries →+* BivSeries` setting $p, q \mapsto 0$. -/
noncomputable def evalQZeroBiv : BivSeries →+* BivSeries :=
  PowerSeries.map (PowerSeries.map (MvPolynomial.C.comp (evalPQ 0 0)))
lemma evalQZeroBiv_def :
    evalQZeroBiv = PowerSeries.map (PowerSeries.map (MvPolynomial.C.comp (evalPQ 0 0))) := by rfl
@[simp] lemma evalQZeroBiv_ySer : evalQZeroBiv ySer = ySer := by
  rw [evalQZeroBiv_def, ySer_def, map_C, map_X]

/-- Positive-branch Carlitz kernel root $v_+ = u_+|_{q = 0}$ in `BivSeries`. -/
noncomputable def sec2CarlitzRootPlus : BivSeries := evalQZeroBiv sec2RootPlus
lemma sec2CarlitzRootPlus_def : sec2CarlitzRootPlus = evalQZeroBiv sec2RootPlus := by rfl

/-- Negative-branch Carlitz kernel root $v_- = u_-|_{q = 0}$ in `BivSeries`. -/
noncomputable def sec2CarlitzRootMinus : BivSeries := evalQZeroBiv sec2RootMinus
lemma sec2CarlitzRootMinus_def : sec2CarlitzRootMinus = evalQZeroBiv sec2RootMinus := by rfl

/-- Cleared-denominator bivariate generating function identity for $F(1; w^2, y, 0, 0)$. -/
theorem thm2_2_F_00_cleared :
    (sec2CarlitzRootPlus * sec2CarlitzRootMinus * ySer * (ySer - 2) +
        (sec2CarlitzRootPlus + sec2CarlitzRootMinus) * ySer - 2 * ySer + 1) *
      evalQZeroBiv (substPQQ_W2 F_series) =
      (sec2CarlitzRootPlus - 1) * (sec2CarlitzRootMinus - 1) * ySer * (ySer - 1) := by
  have hm := congrArg evalQZeroBiv thm2_2_F_qq_cleared
  simpa only [map_mul, map_add, map_sub, map_one, map_ofNat, evalQZeroBiv_ySer,
    ← sec2CarlitzRootPlus_def, ← sec2CarlitzRootMinus_def] using hm

/-- Closed-form bivariate generating function $F(1; w^2, y, 0, 0)$ of column-convex Carlitz
polyominoes in `BivSeries`. -/
theorem thm2_2_F_00 :
    evalQZeroBiv (substPQQ_W2 F_series) =
      (sec2CarlitzRootPlus - 1) * (sec2CarlitzRootMinus - 1) * ySer * (ySer - 1) *
        invOfUnit (sec2CarlitzRootPlus * sec2CarlitzRootMinus * ySer * (ySer - 2) +
          (sec2CarlitzRootPlus + sec2CarlitzRootMinus) * ySer - 2 * ySer + 1) sec2DenUnit := by
  have hc_vp : constantCoeff sec2CarlitzRootPlus = 1 := by
    rw [sec2CarlitzRootPlus_def, evalQZeroBiv_def, ← coeff_zero_eq_constantCoeff, coeff_map,
      coeff_zero_eq_constantCoeff, constantCoeff_sec2RootPlus, map_one]
  have hc_vm : constantCoeff sec2CarlitzRootMinus = 1 := by
    rw [sec2CarlitzRootMinus_def, evalQZeroBiv_def, ← coeff_zero_eq_constantCoeff, coeff_map,
      coeff_zero_eq_constantCoeff, constantCoeff_sec2RootMinus, map_one]
  have hinv := invOfUnit_mul _ sec2DenUnit (constantCoeff_den_of_one hc_vp hc_vm)
  calc evalQZeroBiv (substPQQ_W2 F_series)
      = invOfUnit _ sec2DenUnit *
          ((sec2CarlitzRootPlus * sec2CarlitzRootMinus * ySer * (ySer - 2) +
            (sec2CarlitzRootPlus + sec2CarlitzRootMinus) * ySer - 2 * ySer + 1) *
            evalQZeroBiv (substPQQ_W2 F_series)) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [thm2_2_F_00_cleared, mul_comm]


end Papers.arxiv_2102_00445
