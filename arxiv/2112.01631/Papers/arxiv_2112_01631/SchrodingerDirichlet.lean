module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.SemidiscreteUTM

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Semidiscrete Linear Schrödinger Equation with Dirichlet Boundary Conditions

Formalization of §6.1 of Cisneros–Deconinck (`arXiv:2112.01631v1`) for the centered second-order
semidiscretization of `q_t = (i / 2) q_{xx}` on `(0, L)` with Dirichlet boundary conditions,
formalized under standard Lean axioms. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### 1. Dispersion Relation and Sector Geometry -/
section Dispersion

/-- Centered semidiscrete linear Schrödinger dispersion relation `\eqref{W_LS_centered}`. -/
def lsDispersion (h : ℝ) (k : ℂ) : ℂ :=
  (I / 2) * (2 - exp (I * k * ↑h) - exp (-I * k * ↑h)) / (↑h ^ 2)
/-- Evaluation of `lsDispersion`. -/
@[simp, grind =] theorem lsDispersion_apply (h : ℝ) (k : ℂ) :
    lsDispersion h k = (I / 2) * (2 - exp (I * k * ↑h) - exp (-I * k * ↑h)) / (↑h ^ 2) := rfl
/-- Cosine form `W(k) = (i / h^2) (1 - cos (k * h))` of `lsDispersion`. -/
theorem lsDispersion_eq_cos (h : ℝ) (k : ℂ) :
    lsDispersion h k = (I / (↑h ^ 2)) * (1 - cos (k * ↑h)) := by
  rw [lsDispersion_apply, Complex.cos, mul_comm (k * ↑h) I,
    show -(k * ↑h) * I = -I * k * ↑h by ring, mul_assoc I k ↑h]; ring
/-- Even symmetry `W(-k) = W(k)` of `lsDispersion`. -/
theorem lsDispersion_neg (h : ℝ) (k : ℂ) : lsDispersion h (-k) = lsDispersion h k := by
  simp only [lsDispersion_eq_cos, neg_mul, Complex.cos_neg]
/-- Function-level `2π / h`-periodicity of `lsDispersion`. -/
theorem periodic_lsDispersion (h : ℝ) :
    Function.Periodic (lsDispersion h) (2 * (π : ℂ) / ↑h) := fun k ↦ by
  have h1 := periodic_exp_I_mul_int h 1 k; have h2 := periodic_exp_neg_I_mul_int h 1 k
  simp only [Int.cast_one, mul_one] at h1 h2; simp only [lsDispersion_apply, h1, h2]
/-- `lsDispersion` is entire in `k`. -/
@[fun_prop] theorem differentiable_lsDispersion (h : ℝ) : Differentiable ℂ (lsDispersion h) := by
  change Differentiable ℂ fun k ↦ (I / 2) * (2 - exp (I * k * ↑h) - exp (-I * k * ↑h)) / (↑h ^ 2)
  fun_prop
/-- `lsDispersion` is continuous in `k`. -/
@[fun_prop] theorem continuous_lsDispersion (h : ℝ) : Continuous (lsDispersion h) :=
  (differentiable_lsDispersion h).continuous
/-- Exact real-part identity `Re(-W(x + y * I)) = sin (x * h) * sinh (y * h) / h^2`. -/
theorem lsDispersion_re_neg_eq (h x y : ℝ) :
    (-lsDispersion h (↑x + ↑y * I)).re = Real.sin (x * h) * Real.sinh (y * h) / h ^ 2 := by
  rw [lsDispersion_eq_cos, show (↑x + ↑y * I) * (h : ℂ) = ↑(x * h) + ↑(y * h) * I by
    push_cast; ring, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos,
    ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, div_eq_mul_inv, ← ofReal_pow, ← ofReal_inv]
  simp only [neg_re, mul_re, mul_im, sub_re, sub_im, one_re, one_im, I_re, I_im, ofReal_re,
    ofReal_im]; ring
/-- On `ℝ`, `lsDispersion` is purely imaginary. -/
theorem lsDispersion_ofReal_re (h x : ℝ) : (lsDispersion h ↑x).re = 0 := neg_eq_zero.mp <| by
  simpa [neg_re] using lsDispersion_re_neg_eq h x 0
/-- Upper-half strip characterization of `Re(-W) ≤ 0` on `V^+`. -/
theorem lsDispersion_re_neg_nonpos_upper_iff {h x y : ℝ} (hh : 0 < h) (hy : 0 < y)
    (hx : x ∈ Ico (-(π / h)) (π / h)) :
    (-lsDispersion h (↑x + ↑y * I)).re ≤ 0 ↔ x ∈ Icc (-(π / h)) 0 := by
  have hsh : 0 < Real.sinh (y * h) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (neg_lt_self (mul_pos hy hh))]
  rw [lsDispersion_re_neg_eq]; refine ⟨fun hs ↦ ⟨hx.1, by_contra fun h0 ↦ ?_⟩, fun hxI ↦
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ hsh.le) (sq_nonneg h)⟩
  · linarith [div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (not_le.mp h0) hh)
      ((mul_lt_mul_of_pos_right hx.2 hh).trans_eq (div_mul_cancel₀ _ hh.ne'))) hsh)
      (sq_pos_of_pos hh)]
  · have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(x * h)) (by nlinarith [hxI.2]) (by
      linarith [show -(π / h) * h = -π by field_simp [hh.ne'],
        mul_le_mul_of_nonneg_right hxI.1 hh.le])
    rw [Real.sin_neg] at h2; linarith
/-- Lower-half strip characterization of `Re(-W) ≤ 0` on `V^-`. -/
theorem lsDispersion_re_neg_nonpos_lower_iff {h x y : ℝ} (hh : 0 < h) (hy : y < 0)
    (hx : x ∈ Ioc (-(π / h)) (π / h)) :
    (-lsDispersion h (↑x + ↑y * I)).re ≤ 0 ↔ x ∈ Icc 0 (π / h) := by
  rw [show (↑x + ↑y * I : ℂ) = -(↑(-x) + ↑(-y) * I) by push_cast; ring, lsDispersion_neg,
    lsDispersion_re_neg_nonpos_upper_iff hh (neg_pos.mpr hy)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  exact ⟨fun ⟨_, h2⟩ ↦ ⟨by linarith, hx.2⟩, fun ⟨h1, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- On the imaginary axis (`Re k = 0`), `Re(-W(i * y)) = 0` (`P_5` boundary). -/
theorem lsDispersion_re_neg_imAxis (h y : ℝ) : (-lsDispersion h (↑y * I)).re = 0 := by
  simpa using lsDispersion_re_neg_eq h 0 y
/-- Boundedness `‖exp (-W * T)‖ ≤ 1` whenever `T ≥ 0` and `Re(-W) ≤ 0`. -/
theorem norm_exp_neg_lsDispersion_le_one {h T : ℝ} {k : ℂ} (hT : 0 ≤ T)
    (hk : (-lsDispersion h k).re ≤ 0) : ‖exp (-lsDispersion h k * ↑T)‖ ≤ 1 := by
  rw [Complex.norm_exp, re_mul_ofReal]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk hT)

end Dispersion

/-! ### 2. Semidiscrete ODE, Local/Global Relations, and 2×2 System -/
section ODEAndGlobalRelation

/-- Solution predicate for `\eqref{LS_centered_D}` with boundary data `u₀` (`0`), `v₀` (`N + 1`). -/
def IsLSDirichletSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) : Prop :=
  (∀ n ∈ Finset.Icc (1 : ℤ) N, q n 0 = φ n) ∧ (∀ t ∈ Icc 0 T, q 0 t = u₀ t) ∧
  (∀ t ∈ Icc 0 T, q (↑N + 1) t = v₀ t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) N, ∀ t ∈ Icc 0 T,
    HasDerivAt (q n) ((I / 2) * (q (n + 1) t - 2 * q n t + q (n - 1) t) / (↑h ^ 2)) t)
/-- Definitional characterization of `IsLSDirichletSol`. -/
theorem isLSDirichletSol_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (T : ℝ)
    (q : ℤ → ℝ → ℂ) : IsLSDirichletSol h N φ u₀ v₀ T q ↔
      (∀ n ∈ Finset.Icc (1 : ℤ) N, q n 0 = φ n) ∧ (∀ t ∈ Icc 0 T, q 0 t = u₀ t) ∧
      (∀ t ∈ Icc 0 T, q (↑N + 1) t = v₀ t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) N, ∀ t ∈ Icc 0 T,
        HasDerivAt (q n) ((I / 2) * (q (n + 1) t - 2 * q n t + q (n - 1) t) / (↑h ^ 2)) t) :=
  Iff.rfl
/-- Uniqueness of solutions to `IsLSDirichletSol` on `[0, N + 1] × [0, T]`. -/
theorem lsDirichletSol_unique {h : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {T : ℝ}
    {p q : ℤ → ℝ → ℂ} (hp : IsLSDirichletSol h N φ u₀ v₀ T p)
    (hq : IsLSDirichletSol h N φ u₀ v₀ T q) :
    ∀ n ∈ Finset.Icc (0 : ℤ) (↑N + 1), ∀ t ∈ Icc 0 T, p n t = q n t := by
  let d := fun n t ↦ p n t - q n t; let S := Finset.Icc (1 : ℤ) N
  let A : S → S → ℂ := fun i j ↦ (I / (2 * ↑h ^ 2)) * ((if (j : ℤ) = ↑i + 1 then 1 else 0) -
    (if j = i then 2 else 0) + (if (j : ℤ) = ↑i - 1 then 1 else 0))
  have hz := eq_zero_of_hasDerivAt_linear_ode_fintype (e := fun i : S ↦ fun t ↦ d i t) (A := A)
    (T := T) (fun i ↦ sub_eq_zero.mpr (by rw [hp.1 i i.2, hq.1 i i.2])) fun i t ht ↦ by
      have hi := Finset.mem_Icc.mp i.2
      have hs (k : ℤ) (hk0 : k ∉ S → k = 0 ∨ k = ↑N + 1) :
          (∑ j : S, (if (j : ℤ) = k then (1 : ℂ) else 0) * d j t) = d k t := by
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ by simp [Subtype.ext_iff.not.mp hj])
            (by simp)]; simp
        · rw [Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_mem_of_not_mem j.2 hk] ]
          rcases hk0 hk with rfl | rfl <;>
            simp [d, hp.2.1 t ht, hq.2.1 t ht, hp.2.2.1 t ht, hq.2.2.1 t ht]
      refine ((hp.2.2.2 i i.2 t ht).sub (hq.2.2.2 i i.2 t ht)).congr_deriv ?_
      simp only [A, mul_sub, mul_add, sub_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, hs (↑i + 1) (fun hn ↦ Or.inr (by
          simp only [S, Finset.mem_Icc] at hn; omega)), hs (↑i - 1) (fun hn ↦ Or.inl (by
          simp only [S, Finset.mem_Icc] at hn; omega)),
        show (∑ j : S, (if j = i then (2 : ℂ) else 0) * d j t) = 2 * d i t by simp [ite_mul] ]
      simp only [d, div_eq_mul_inv, mul_inv]; ring
  intro n hn t ht; simp only [Finset.mem_Icc] at hn
  rcases eq_or_ne n 0 with rfl | _; · rw [hp.2.1 t ht, hq.2.1 t ht]
  rcases eq_or_ne n (↑N + 1) with rfl | _; · rw [hp.2.2.1 t ht, hq.2.2.1 t ht]
  exact sub_eq_zero.mp (hz t ht ⟨n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

/-- Discrete flux in the local relation `\eqref{LR_LS_centered}`. -/
def lsFlux (h : ℝ) (k : ℂ) (q : ℤ → ℝ → ℂ) (τ : ℝ) (n : ℤ) : ℂ := (I / (2 * ↑h ^ 2)) *
  (exp (-I * k * ↑(n - 1) * ↑h) * q n τ - exp (-I * k * ↑n * ↑h) * q (n - 1) τ)
/-- Evaluation of `lsFlux`. -/
@[simp, grind =] theorem lsFlux_apply (h : ℝ) (k : ℂ) (q : ℤ → ℝ → ℂ) (τ : ℝ) (n : ℤ) :
    lsFlux h k q τ n = (I / (2 * ↑h ^ 2)) * (exp (-I * k * ↑(n - 1) * ↑h) * q n τ -
      exp (-I * k * ↑n * ↑h) * q (n - 1) τ) := rfl
/-- Local relation `\eqref{LR_LS_centered}` for the centered linear Schrödinger stencil. -/
theorem lsLocalRelation {h : ℝ} {k : ℂ} {n : ℤ} {q : ℤ → ℝ → ℂ} {τ : ℝ} (hh : h ≠ 0)
    (hq : HasDerivAt (q n) ((I / 2) * (q (n + 1) τ - 2 * q n τ + q (n - 1) τ) / (↑h ^ 2)) τ) :
    HasDerivAt (fun t : ℝ ↦ exp (-I * k * ↑n * ↑h) * exp (lsDispersion h k * ↑t) * q n t)
      (exp (lsDispersion h k * ↑τ) * shiftOp (lsFlux h k q τ) n) τ := by
  refine hasDerivAt_exp_mul_shift hq ?_; have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  simp only [shiftOp_apply, lsFlux_apply, lsDispersion_apply, add_sub_cancel_right]
  rw [show exp (-I * k * ↑(n + 1) * ↑h) = exp (-I * k * ↑n * ↑h) * exp (-I * k * ↑h) by
      rw [← exp_add]; congr 1; push_cast; ring,
    show exp (-I * k * ↑(n - 1) * ↑h) = exp (-I * k * ↑n * ↑h) * exp (I * k * ↑h) by
      rw [← exp_add]; congr 1; push_cast; ring]; field_simp [hh']; ring

private lemma timeTransform_lsFlux {h : ℝ} (hh : (h : ℂ) ≠ 0) (k W : ℂ) {T : ℝ} {q : ℤ → ℝ → ℂ}
    {m : ℤ} (hm0 : IntervalIntegrable (q m) volume 0 T)
    (hm1 : IntervalIntegrable (q (m + 1)) volume 0 T) :
    (h : ℂ) * timeTransform (fun τ ↦ lsFlux h k q τ (m + 1)) W 0 T = (I / 2) *
      ((exp (-I * k * ↑m * ↑h) * timeTransform (q (m + 1)) W 0 T -
        exp (-I * k * ↑(m + 1) * ↑h) * timeTransform (q m) W 0 T) / ↑h) := by
  rw [show (fun τ ↦ lsFlux h k q τ (m + 1)) = (fun τ ↦ (I / (2 * ↑h ^ 2) * exp (-I * k * ↑m * ↑h))
      * q (m + 1) τ) + fun τ ↦ (-(I / (2 * ↑h ^ 2) * exp (-I * k * ↑(m + 1) * ↑h))) * q m τ from
      funext fun _ ↦ by simp [lsFlux_apply]; ring, timeTransform_add (hm1.const_mul _)
    (hm0.const_mul _), timeTransform_const_mul, timeTransform_const_mul]; field_simp [hh]; ring

/-- Global relation `\eqref{GR_LS_centered}` over `n ∈ [1, N]` with `L = (N + 1) * h`. -/
theorem lsGlobalRelation {L T : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {q : ℤ → ℝ → ℂ}
    (hL : 0 < L) (hT : 0 ≤ T) (hq : IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T) (k : ℂ) :
    let h := meshStep L N
    exp (lsDispersion h k * ↑T) * sdFourier h 1 N (fun n ↦ q n T) k - sdFourier h 1 N φ k -
      (I / 2) * ((exp (-I * k * ↑h) * leftTimeTransform 0 q (lsDispersion h k) T -
        leftTimeTransform 1 q (lsDispersion h k) T + exp (-I * k * ↑L) *
          (exp (I * k * ↑h) * rightTimeTransform N 0 q (lsDispersion h k) T -
            rightTimeTransform N (-1) q (lsDispersion h k) T)) / ↑h) = 0 := by
  intro h; have hh := meshStep_pos hL N; have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hq_int (m : ℤ) (_ : 0 ≤ m) (_ : m ≤ ↑N + 1) : IntervalIntegrable (q m) volume 0 T := by
    by_cases h0 : m = 0; · exact h0 ▸ hu₀.congr fun τ hτ ↦ (hq.2.1 τ (uIcc_of_le hT ▸
      uIoc_subset_uIcc hτ)).symm
    by_cases hN : m = ↑N + 1; · exact hN ▸ hv₀.congr fun τ hτ ↦ (hq.2.2.1 τ (uIcc_of_le hT ▸
      uIoc_subset_uIcc hτ)).symm
    exact ContinuousOn.intervalIntegrable fun τ hτ ↦ (hq.2.2.2 m (Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩) τ (uIcc_of_le hT ▸ hτ)).continuousAt.continuousWithinAt
  have hgr := globalRelation_of_localRelation (a := 1) (b := ↑N) (W := lsDispersion h k) (k := k)
    (h := h) (T := T) (q := q) (B := lsFlux h k q) (by omega) (fun n hn τ hτ ↦
      lsLocalRelation hh.ne' (hq.2.2.2 n hn τ (uIcc_of_le hT ▸ hτ))) fun n hn ↦ by
    simp only [Finset.mem_Icc] at hn; simpa only [lsFlux_apply] using (((hq_int n (by omega)
      hn.2).const_mul _).sub ((hq_int (n - 1) (by omega) (by omega)).const_mul _)).const_mul _
  rw [sdFourier_congr (fun n hn ↦ hq.1 n hn) k] at hgr
  have hL_eq : (↑N + 1 : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  have hB1 := timeTransform_lsFlux hh' k (lsDispersion h k) (hq_int 0 le_rfl (by omega))
    (hq_int 1 (by omega) (by omega))
  simp only [zero_add, Int.cast_zero, mul_zero, zero_mul, exp_zero, one_mul, Int.cast_one,
    mul_one, ← leftTimeTransform_eq_timeTransform] at hB1
  have hBN := timeTransform_lsFlux hh' k (lsDispersion h k) (hq_int ↑N (by omega) (by omega))
    (hq_int (↑N + 1) (by omega) le_rfl)
  rw [show exp (-I * k * ↑(N : ℤ) * ↑h) = exp (-I * k * ↑L) * exp (I * k * ↑h) by
      rw [← exp_add]; congr 1; push_cast; linear_combination -I * k * hL_eq,
    show exp (-I * k * ↑((N : ℤ) + 1) * ↑h) = exp (-I * k * ↑L) by
      congr 1; push_cast; linear_combination -I * k * hL_eq,
    show q (↑N + 1) = q (↑N + 1 + 0) by rw [add_zero], ← rightTimeTransform_eq_timeTransform N 0,
    show q ↑N = q (↑N + 1 + (-1)) by rw [add_neg_cancel_right],
    ← rightTimeTransform_eq_timeTransform N (-1)] at hBN
  dsimp only [h] at hgr hB1 hBN ⊢; linear_combination hgr + hBN - hB1

/-- Elimination of unknown boundary transforms from the 2×2 global-relation system (`k`, `-k`). -/
theorem lsBoundarySystem_solve {h L : ℝ} (hh : h ≠ 0)
    {k W T qT qTneg q0 q0neg f0 f1 g0 gneg1 : ℂ} (hden : exp (2 * I * k * ↑L) - 1 ≠ 0)
    (heq_pos : exp (W * T) * qT - q0 - (I / 2) * ((exp (-I * k * ↑h) * f0 - f1 +
      exp (-I * k * ↑L) * (exp (I * k * ↑h) * g0 - gneg1)) / ↑h) = 0)
    (heq_neg : exp (W * T) * qTneg - q0neg - (I / 2) * ((exp (I * k * ↑h) * f0 - f1 +
      exp (I * k * ↑L) * (exp (-I * k * ↑h) * g0 - gneg1)) / ↑h) = 0) :
    ((I / 2) * ((exp (-I * k * ↑h) * f0 - f1) / ↑h) =
      -(exp (2 * I * k * ↑L) * q0 - q0neg) / (exp (2 * I * k * ↑L) - 1) +
        exp (W * T) * (exp (2 * I * k * ↑L) * qT - qTneg) / (exp (2 * I * k * ↑L) - 1) -
        sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / (↑h * (exp (2 * I * k * ↑L) - 1))) ∧
    ((I / 2) * (exp (-I * k * ↑L) * (exp (I * k * ↑h) * g0 - gneg1) / ↑h) =
      (q0 - q0neg) / (exp (2 * I * k * ↑L) - 1) +
        exp (W * T) * (qTneg - qT) / (exp (2 * I * k * ↑L) - 1) +
        sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / (↑h * (exp (2 * I * k * ↑L) - 1))) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh; let E := exp (2 * I * k * ↑L)
  let X' := (I / 2) * ((exp (-I * k * ↑h) * f0 - f1) / ↑h)
  let Y' := (I / 2) * (exp (-I * k * ↑L) * (exp (I * k * ↑h) * g0 - gneg1) / ↑h)
  have h1 : X' + Y' = exp (W * T) * qT - q0 := by dsimp only [X', Y']; linear_combination -heq_pos
  have h2 : X' + E * Y' - sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / ↑h =
      exp (W * T) * qTneg - q0neg := by
    rw [show X' + E * Y' - sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / ↑h = (I / 2) * ((exp
        (I * k * ↑h) * f0 - f1 + exp (I * k * ↑L) * (exp (-I * k * ↑h) * g0 - gneg1)) / ↑h) by
      dsimp only [X', Y', E]; rw [Complex.sin, show -(k * ↑h) * I = -I * k * ↑h by ring,
        show k * ↑h * I = I * k * ↑h by ring, show exp (2 * I * k * ↑L) = exp (I * k * ↑L) ^ 2 by
          rw [← exp_nat_mul]; congr 1; ring, show exp (-I * k * ↑L) = (exp (I * k * ↑L))⁻¹ by
          rw [← exp_neg]; congr 1; ring]; field_simp [hh', I_ne_zero, exp_ne_zero]; ring]
    linear_combination -heq_neg
  have hY : Y' = (q0 - q0neg) / (E - 1) + exp (W * T) * (qTneg - qT) / (E - 1) +
      sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / (↑h * (E - 1)) := by
    have hY' := congrArg ((h : ℂ) * ·) (by linear_combination h2 - h1 : (E - 1) * Y' =
      (q0 - q0neg) + exp (W * T) * (qTneg - qT) + sin (k * ↑h) * (f0 - exp (I * k * ↑L) * g0) / ↑h)
    rw [mul_add, mul_add, mul_div_cancel₀ _ hh'] at hY'
    dsimp only [E] at hY' ⊢; field_simp [hh', hden]; linear_combination hY'
  refine ⟨?_, hY⟩; have hX : X' = exp (W * T) * qT - q0 - Y' := by linear_combination h1
  dsimp only [X'] at hX ⊢; rw [hX, hY]; dsimp only [E]; field_simp [hh', hden]; ring

end ODEAndGlobalRelation

/-! ### 3. Contour Deformation, Vanishing of `S(n)`, and SD-UTM Integral Formula -/
section SDUTMIntegral

private def lsLeftF (h : ℝ) (q : ℤ → ℝ → ℂ) (T : ℝ) (k : ℂ) : ℂ := exp (-lsDispersion h k * ↑T) *
  ((I / 2) * ((exp (-I * k * ↑h) * leftTimeTransform 0 q (lsDispersion h k) T -
    leftTimeTransform 1 q (lsDispersion h k) T) / ↑h))
private def lsRightF (h L : ℝ) (N : ℕ) (q : ℤ → ℝ → ℂ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (-lsDispersion h k * ↑T) * ((I / 2) * (exp (-I * k * ↑L) * (exp (I * k * ↑h) *
    rightTimeTransform N 0 q (lsDispersion h k) T - rightTimeTransform N (-1) q (lsDispersion h k)
      T) / ↑h))
private lemma differentiable_lsLeftF (h : ℝ) (q : ℤ → ℝ → ℂ) (T : ℝ) :
    Differentiable ℂ (lsLeftF h q T) := by
  have := differentiable_leftTimeTransform_comp 0 q T (differentiable_lsDispersion h)
  have := differentiable_leftTimeTransform_comp 1 q T (differentiable_lsDispersion h)
  change Differentiable ℂ fun k ↦ lsLeftF h q T k; dsimp only [lsLeftF]; fun_prop
private lemma differentiable_lsRightF (h L : ℝ) (N : ℕ) (q : ℤ → ℝ → ℂ) (T : ℝ) :
    Differentiable ℂ (lsRightF h L N q T) := by
  have := differentiable_rightTimeTransform_comp N 0 q T (differentiable_lsDispersion h)
  have := differentiable_rightTimeTransform_comp N (-1) q T (differentiable_lsDispersion h)
  change Differentiable ℂ fun k ↦ lsRightF h L N q T k; dsimp only [lsRightF]; fun_prop
private lemma exp_I_mul_per (h : ℝ) (n : ℤ) (k : ℂ) :
    exp (I * (k + 2 * ↑π / ↑h) * ↑n * ↑h) = exp (I * k * ↑n * ↑h) := periodic_exp_I_mul_int h n k
private lemma periodic_exp_int_L (L : ℝ) (N : ℕ) (c : ℤ) (k : ℂ) :
    exp (↑c * I * (k + 2 * (π : ℂ) / ↑(meshStep L N)) * ↑L) = exp (↑c * I * k * ↑L) := by
  have hp (z : ℂ) : ↑c * I * z * ↑L = I * z * ↑(c * (↑N + 1)) * ↑(meshStep L N) := by
    rw [← intCast_add_one_mul_ofReal_meshStep L N]; push_cast; ring
  rw [hp, hp]; exact periodic_exp_I_mul_int (meshStep L N) (c * (↑N + 1)) k
private lemma periodic_sdFourier_neg (h : ℝ) (a b : ℤ) (f : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b f (-(k + 2 * (π : ℂ) / ↑h)) = sdFourier h a b f (-k) := by
  rw [← periodic_sdFourier h a b f (-(k + 2 * ↑π / ↑h))]; congr 2; ring
private lemma norm_exp_two_I_mul {L : ℝ} (k : ℂ) :
    ‖exp (2 * I * k * ↑L)‖ = Real.exp (-2 * k.im * L) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]
private lemma exp_two_I_mul_sub_one_ne_zero {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : k.im ≠ 0) :
    exp (2 * I * k * ↑L) - 1 ≠ 0 := fun heq ↦ by
  have hn : ‖exp (2 * I * k * ↑L)‖ = 1 := by rw [sub_eq_zero.mp heq, norm_one]
  rw [norm_exp_two_I_mul, Real.exp_eq_one_iff] at hn
  exact (mul_eq_zero.mp hn).elim (fun h2 ↦ (mul_eq_zero.mp h2).elim (by norm_num) hk) hL.ne'
private lemma norm_exp_two_I_mul_sub_one_ge_upper {L δ : ℝ} (hL : 0 ≤ L) {k : ℂ} (hk : δ ≤ k.im) :
    1 - Real.exp (-2 * δ * L) ≤ ‖exp (2 * I * k * ↑L) - 1‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (exp (2 * I * k * ↑L))
  rw [norm_sub_rev, norm_one, norm_exp_two_I_mul] at h1
  linarith [Real.exp_le_exp.mpr (by nlinarith : -2 * k.im * L ≤ -2 * δ * L)]
private lemma norm_sdFourier_le {h x y : ℝ} {N : ℕ} (hh : 0 < h) (f : ℤ → ℂ) :
    ‖sdFourier h 1 N f (↑x + ↑y * I)‖ ≤
      Real.exp (max y 0 * ↑N * h) * (h * ∑ m ∈ Finset.Icc (1 : ℤ) N, ‖f m‖) := by
  refine (norm_sdFourier_add_mul_I_le h 1 N f x y).trans ?_; rw [abs_of_pos hh, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hh.le; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    have hm' := Finset.mem_Icc.mp hm
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_max_left y 0, le_max_right y 0,
      (by exact_mod_cast hm'.1 : (1 : ℝ) ≤ m), (by exact_mod_cast hm'.2 : (m : ℝ) ≤ N)])
      hh.le)) (norm_nonneg _)

/-- Unshifted SD-UTM integral formula `\eqref{soln1_LS_centered_FI}` before contour deformation. -/
theorem soln1_LS_centered_FI {L T : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {q : ℤ → ℝ → ℂ}
    (hL : 0 < L) (hT : 0 ≤ T) (hq : IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ ↑N) : let h := meshStep L N
    q n T = sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) * sdFourier h 1 N φ k) +
      sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) * ((I / 2) * ((exp (-I * k * ↑h) *
        leftTimeTransform 0 q (lsDispersion h k) T -
          leftTimeTransform 1 q (lsDispersion h k) T) / ↑h))) +
      sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) * ((I / 2) * (exp (-I * k * ↑L) *
        (exp (I * k * ↑h) * rightTimeTransform N 0 q (lsDispersion h k) T -
          rightTimeTransform N (-1) q (lsDispersion h k) T) / ↑h))) := by
  intro h; have hh := meshStep_pos hL N
  let F₁ : ℂ → ℂ := fun k ↦ exp (-lsDispersion h k * ↑T) * sdFourier h 1 N φ k
  have hc1 : Continuous F₁ := (by dsimp only [F₁]; fun_prop : Differentiable ℂ F₁).continuous
  have hi (F : ℂ → ℂ) (hF : Continuous F) : IntervalIntegrable
      (fun k : ℝ ↦ exp (I * ↑k * ↑n * ↑h) * F ↑k) volume (-(π / h)) (π / h) :=
    ((by fun_prop : Continuous fun k : ℝ ↦ exp (I * ↑k * ↑n * ↑h)).mul
      (hF.comp continuous_ofReal)).intervalIntegrable _ _
  have hsum : sdFourier h 1 N (fun m ↦ q m T) = F₁ + lsLeftF h q T + lsRightF h L N q T :=
    funext fun k ↦ by
      have hm := congrArg (exp (-lsDispersion h k * ↑T) * ·) (lsGlobalRelation hL hT hq hu₀ hv₀ k)
      have hinv : exp (-lsDispersion h k * ↑T) * exp (lsDispersion h k * ↑T) = 1 := by
        rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
      simp only [mul_zero, Pi.add_apply] at hm ⊢; dsimp only [F₁, lsLeftF, lsRightF, h] at hm ⊢
      linear_combination hm - sdFourier (meshStep L N) 1 N (fun m ↦ q m T) k * hinv
  have hinv := sdInvFourier_sdFourier hh (a := 1) (b := ↑N) (fun m ↦ q m T) hn1 hnN
  rw [hsum, sdInvFourier_add (hi _ (hc1.add (differentiable_lsLeftF h q T).continuous))
    (hi _ (differentiable_lsRightF h L N q T).continuous),
    sdInvFourier_add (hi F₁ hc1) (hi _ (differentiable_lsLeftF h q T).continuous)] at hinv
  exact hinv.symm

/-- Contour deformation `\eqref{soln2_LS_centered_FI}` shifting `f` to `Im k = +δ` and `g` to
`Im k = -δ`. -/
theorem soln2_LS_centered_FI {L T δ : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {q : ℤ → ℝ → ℂ}
    (hL : 0 < L) (hT : 0 ≤ T) (hq : IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ ↑N) : let h := meshStep L N
    q n T = sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) * sdFourier h 1 N φ k) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h),
        exp (I * (↑x + ↑δ * I) * ↑n * ↑h) * exp (-lsDispersion h (↑x + ↑δ * I) * ↑T) * ((I / 2) *
          ((exp (-I * (↑x + ↑δ * I) * ↑h) * leftTimeTransform 0 q (lsDispersion h (↑x + ↑δ * I)) T
            - leftTimeTransform 1 q (lsDispersion h (↑x + ↑δ * I)) T) / ↑h))) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h),
        exp (I * (↑x - ↑δ * I) * ↑n * ↑h) * exp (-lsDispersion h (↑x - ↑δ * I) * ↑T) * ((I / 2) *
          (exp (-I * (↑x - ↑δ * I) * ↑L) * (exp (I * (↑x - ↑δ * I) * ↑h) *
            rightTimeTransform N 0 q (lsDispersion h (↑x - ↑δ * I)) T -
            rightTimeTransform N (-1) q (lsDispersion h (↑x - ↑δ * I)) T) / ↑h))) := by
  intro h; have hh := meshStep_pos hL N
  have h1 := soln1_LS_centered_FI hL hT hq hu₀ hv₀ hn1 hnN; dsimp only at h1
  let F₂ : ℂ → ℂ := fun k ↦ exp (I * k * ↑n * ↑h) * lsLeftF h q T k
  let F₃ : ℂ → ℂ := fun k ↦ exp (I * k * ↑n * ↑h) * lsRightF h L N q T k
  have hs2 := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
      have h1' := periodic_exp_neg_I_mul_int h 1 k; simp only [Int.cast_one, mul_one] at h1'
      dsimp only [F₂, lsLeftF]; rw [periodic_lsDispersion, exp_I_mul_per h n k, h1'])
    (show Differentiable ℂ F₂ from (by fun_prop : Differentiable ℂ fun k ↦
      exp (I * k * ↑n * ↑h)).mul (differentiable_lsLeftF h q T)) 0 δ
  have hs3 := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
      have h1' := exp_I_mul_per h 1 k; have hL' := periodic_exp_int_L L N (-1) k
      simp only [Int.cast_one, mul_one, Int.cast_neg, neg_mul, one_mul] at h1' hL'
      dsimp only [F₃, lsRightF]; simp only [neg_mul] at hL' ⊢
      rw [periodic_lsDispersion, exp_I_mul_per h n k, h1', hL'])
    (show Differentiable ℂ F₃ from (by fun_prop : Differentiable ℂ fun k ↦
      exp (I * k * ↑n * ↑h)).mul (differentiable_lsRightF h L N q T)) 0 (-δ)
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg, neg_mul, ← sub_eq_add_neg] at hs2 hs3
  change _ = _ + (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h), F₂ ↑x) +
    (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h), F₃ ↑x) at h1
  rw [h1, hs2, hs3]; dsimp only [F₂, F₃, lsLeftF, lsRightF, h]; simp only [mul_assoc]

/-- Vanishing of the upper `S(n)` term on `Im k = +δ` (`atTop`). -/
theorem ls_Sn_upper_eq_zero {L δ : ℝ} {N : ℕ} (hL : 0 < L) (hδ : 0 < δ) (qT : ℤ → ℂ)
    {n : ℤ} (hn1 : 1 ≤ n) : let h := meshStep L N
    ∫ x : ℝ in (-(π / h))..(π / h), exp (I * (↑x + ↑δ * I) * ↑n * ↑h) *
      ((exp (2 * I * (↑x + ↑δ * I) * ↑L) * sdFourier h 1 N qT (↑x + ↑δ * I) -
        sdFourier h 1 N qT (-(↑x + ↑δ * I))) / (exp (2 * I * (↑x + ↑δ * I) * ↑L) - 1)) = 0 := by
  intro h; have hh := meshStep_pos hL N; have hL_eq := natCast_add_one_mul_meshStep L N
  have hden1 : 0 < 1 - Real.exp (-2 * δ * L) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  let M : ℝ := h * ∑ m ∈ Finset.Icc (1 : ℤ) N, ‖qT m‖
  let S : ℂ → ℂ := fun k ↦ exp (I * k * ↑n * ↑h) * ((exp (2 * I * k * ↑L) *
    sdFourier h 1 N qT k - sdFourier h 1 N qT (-k)) / (exp (2 * I * k * ↑L) - 1))
  have hper : Function.Periodic S (2 * (π : ℂ) / ↑h) := fun k ↦ by
    have hL2 := periodic_exp_int_L L N 2 k; simp only [Int.cast_ofNat] at hL2; dsimp only [S]
    rw [exp_I_mul_per _ n k, hL2, periodic_sdFourier _ 1 N qT k, periodic_sdFourier_neg]
  have hd : DifferentiableOn ℂ S {k : ℂ | k.im ≠ 0} := fun k hk ↦
    (((by fun_prop : Differentiable ℂ fun ζ ↦ exp (I * ζ * ↑n * ↑h)) k).mul
      ((((by fun_prop : Differentiable ℂ fun ζ ↦ exp (2 * I * ζ * ↑L) * sdFourier h 1 N qT ζ -
        sdFourier h 1 N qT (-ζ)) k).div ((by fun_prop : Differentiable ℂ fun ζ ↦ exp
        (2 * I * ζ * ↑L) - 1) k) (exp_two_I_mul_sub_one_ne_zero hL hk)))).differentiableWithinAt
  refine intervalIntegral_eq_zero_of_periodic_tendsto_atTop hh hper
    (hd.mono fun _ hk ↦ (lt_of_lt_of_le hδ (mem_reProdIm.mp hk).2).ne').continuousOn
    (hd.mono fun _ hk ↦ (lt_trans hδ (mem_reProdIm.mp hk).2).ne') (by
      filter_upwards [eventually_ge_atTop δ] with R hR x _; have hR0 := hδ.trans_le hR
      have hnR : ‖exp (I * (↑x + ↑R * I) * ↑n * ↑h)‖ ≤ Real.exp (-R * h) := by
        rw [norm_exp_I_mul_add_mul_I]; exact Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
            (mul_pos hR0 hh).le])
      have hq1 : ‖exp (2 * I * (↑x + ↑R * I) * ↑L) * sdFourier h 1 N qT (↑x + ↑R * I)‖ ≤ M := by
        rw [norm_mul, norm_exp_two_I_mul, show (↑x + ↑R * I : ℂ).im = R by simp]
        refine (mul_le_mul_of_nonneg_left ((norm_sdFourier_le (x := x) (y := R) hh qT).trans_eq
          (by rw [max_eq_left hR0.le])) (Real.exp_pos _).le).trans ?_
        rw [← mul_assoc, ← Real.exp_add]
        exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [hL_eq]))
      have hq2 : ‖sdFourier h 1 N qT (-(↑x + ↑R * I))‖ ≤ M := by
        rw [show -(↑x + ↑R * I) = ↑(-x) + ↑(-R) * I by push_cast; ring]
        refine (norm_sdFourier_le (x := -x) (y := -R) hh qT).trans_eq ?_
        rw [max_eq_right (neg_nonpos.mpr hR0.le), zero_mul, zero_mul, Real.exp_zero, one_mul]
      dsimp only [S]; rw [norm_mul, norm_div]
      exact mul_le_mul hnR (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add hq1
        hq2)) hden1 (norm_exp_two_I_mul_sub_one_ge_upper hL.le (k := ↑x + ↑R * I)
          (by simp [hR]))) (by positivity) (Real.exp_pos _).le)
    (by
      simpa only [zero_mul, Function.comp_apply, id_eq, neg_mul] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hh tendsto_id))).mul_const
          ((M + M) / (1 - Real.exp (-2 * δ * L))))

/-- Vanishing of the lower `S(n)` term on `Im k = -δ` (`atBot`). -/
theorem ls_Sn_lower_eq_zero {L δ : ℝ} {N : ℕ} (hL : 0 < L) (hδ : 0 < δ) (qT : ℤ → ℂ)
    {n : ℤ} (hnN : n ≤ ↑N) : let h := meshStep L N
    ∫ x : ℝ in (-(π / h))..(π / h), exp (I * (↑x - ↑δ * I) * ↑n * ↑h) *
      ((sdFourier h 1 N qT (-(↑x - ↑δ * I)) - sdFourier h 1 N qT (↑x - ↑δ * I)) /
        (exp (2 * I * (↑x - ↑δ * I) * ↑L) - 1)) = 0 := by
  intro h; have hL_eq : (↑N + 1 : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  let qT' : ℤ → ℂ := fun m ↦ qT (↑N + 1 - m)
  have hup := ls_Sn_upper_eq_zero hL hδ (N := N) qT' (n := ↑N + 1 - n) (by omega)
  have hcomp := intervalIntegral.integral_comp_neg (a := -(π / h)) (b := π / h) fun x : ℝ ↦
    exp (I * (↑x - ↑δ * I) * ↑n * ↑h) * ((sdFourier h 1 N qT (-(↑x - ↑δ * I)) -
      sdFourier h 1 N qT (↑x - ↑δ * I)) / (exp (2 * I * (↑x - ↑δ * I) * ↑L) - 1))
  rw [neg_neg] at hcomp; rw [← hup, ← hcomp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  set ζ : ℂ := ↑x + ↑δ * I
  have hF (s : ℂ) : sdFourier h 1 N qT' s = exp (-I * s * ↑L) * sdFourier h 1 N qT (-s) := by
    simp only [sdFourier_apply, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ ↑N + 1 - m) (fun m hm ↦ by simp at hm ⊢; omega)
      (fun _ _ _ _ _ ↦ by omega) (fun r hr ↦ ⟨↑N + 1 - r, by simp at hr ⊢; omega, by omega⟩)
      fun m _ ↦ by
        dsimp only [qT']; rw [show exp (-I * s * ↑m * ↑h) = exp (-I * s * ↑L) * exp
          (-I * (-s) * ↑(↑N + 1 - m) * ↑h) by
            rw [← exp_add]; congr 1; push_cast; linear_combination -I * s * hL_eq]; ring
  have hpow : exp (2 * I * ζ * ↑L) = exp (I * ζ * ↑L) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
  have hden2 : exp (I * ζ * ↑L) ^ 2 - 1 ≠ 0 :=
    hpow ▸ exp_two_I_mul_sub_one_ne_zero hL (k := ζ) (by simp [ζ, hδ.ne'])
  have hden3 : 1 - exp (I * ζ * ↑L) ^ 2 ≠ 0 := fun e ↦ hden2 (by linear_combination -e)
  rw [show (↑(-x) - ↑δ * I : ℂ) = -ζ by dsimp only [ζ]; push_cast; ring, neg_neg, hF ζ, hF (-ζ),
    show I * ζ * ↑(↑N + 1 - n) * ↑h = I * ζ * ↑L + -(I * ζ * ↑n * ↑h) by
      push_cast; linear_combination I * ζ * hL_eq, exp_add, show I * (-ζ) * ↑n * ↑h =
      -(I * ζ * ↑n * ↑h) by ring, show -I * -ζ * ↑L = I * ζ * ↑L by ring, show exp
      (2 * I * (-ζ) * ↑L) = (exp (2 * I * ζ * ↑L))⁻¹ by rw [← exp_neg]; congr 1; ring, hpow,
    show exp (-I * ζ * ↑L) = (exp (I * ζ * ↑L))⁻¹ by rw [← exp_neg]; congr 1; ring, exp_neg]
  field_simp [hden2, hden3, exp_ne_zero]; ring

private lemma integrable_div_exp_sub_one {L y : ℝ} (hL : 0 < L) (hy : y ≠ 0) (h : ℝ) (n : ℤ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) : IntervalIntegrable (fun x : ℝ ↦
      exp (I * (↑x + ↑y * I) * ↑n * ↑h) * (f (↑x + ↑y * I) / (exp (2 * I * (↑x + ↑y * I) * ↑L)
        - 1))) volume (-(π / h)) (π / h) :=
  (((by fun_prop : Differentiable ℂ fun k ↦ exp (I * k * ↑n * ↑h)).continuous.comp
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + ↑y * I)).mul ((hf.continuous.comp
    (by fun_prop)).div ((by fun_prop : Differentiable ℂ fun k ↦ exp (2 * I * k * ↑L) -
    1).continuous.comp (by fun_prop)) fun _ ↦ exp_two_I_mul_sub_one_ne_zero hL
    (by simp [hy]))).intervalIntegrable _ _
private def lsBdryKernel (h L T : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ)
    (α : ℂ → ℂ) (k : ℂ) : ℂ := exp (I * k * ↑n * ↑h) * exp (-lsDispersion h k * ↑T) *
  ((α k * sdFourier h 1 N φ k - sdFourier h 1 N φ (-k)) / (exp (2 * I * k * ↑L) - 1) +
    sin (k * ↑h) * (timeTransform u₀ (lsDispersion h k) 0 T - exp (I * k * ↑L) *
      timeTransform v₀ (lsDispersion h k) 0 T) / (↑h * (exp (2 * I * k * ↑L) - 1)))
private lemma integrable_lsBdryKernel {L T y : ℝ} {N : ℕ} (hL : 0 < L) (hy : y ≠ 0) (n : ℤ)
    (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) {α : ℂ → ℂ} (hα : Differentiable ℂ α) : let h := meshStep L N
    IntervalIntegrable (fun x : ℝ ↦ lsBdryKernel h L T N φ u₀ v₀ n α (↑x + ↑y * I))
      volume (-(π / h)) (π / h) := by
  intro h; have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_pos hL N).ne'
  let f : ℂ → ℂ := fun k ↦ exp (-lsDispersion h k * ↑T) * (α k * sdFourier h 1 N φ k -
    sdFourier h 1 N φ (-k) + sin (k * ↑h) / ↑h * (timeTransform u₀ (lsDispersion h k) 0 T -
      exp (I * k * ↑L) * timeTransform v₀ (lsDispersion h k) 0 T))
  rw [show (fun x : ℝ ↦ lsBdryKernel h L T N φ u₀ v₀ n α (↑x + ↑y * I)) = fun x : ℝ ↦
      exp (I * (↑x + ↑y * I) * ↑n * ↑h) * (f (↑x + ↑y * I) / (exp (2 * I * (↑x + ↑y * I) * ↑L)
        - 1)) from funext fun x ↦ by
    dsimp only [lsBdryKernel, f]
    have hE := exp_two_I_mul_sub_one_ne_zero hL (k := (↑x : ℂ) + ↑y * I) (by simp [hy])
    field_simp [hh', hE] ]
  exact integrable_div_exp_sub_one hL hy h n (by dsimp only [f]; fun_prop)

/-- SD-UTM integral representation `\eqref{soln_LS_centered_FI}` on `Im k = ±δ`. -/
theorem soln_LS_centered_FI {L T δ : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {q : ℤ → ℝ → ℂ}
    (hL : 0 < L) (hT : 0 ≤ T) (hδ : 0 < δ) (hq : IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ ↑N) : let h := meshStep L N
    q n T = sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) * sdFourier h 1 N φ k) -
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h),
        exp (I * (↑x + ↑δ * I) * ↑n * ↑h) * exp (-lsDispersion h (↑x + ↑δ * I) * ↑T) *
          ((exp (2 * I * (↑x + ↑δ * I) * ↑L) * sdFourier h 1 N φ (↑x + ↑δ * I) -
            sdFourier h 1 N φ (-(↑x + ↑δ * I))) / (exp (2 * I * (↑x + ↑δ * I) * ↑L) - 1) +
           sin ((↑x + ↑δ * I) * ↑h) * (timeTransform u₀ (lsDispersion h (↑x + ↑δ * I)) 0 T -
             exp (I * (↑x + ↑δ * I) * ↑L) * timeTransform v₀ (lsDispersion h (↑x + ↑δ * I)) 0 T) /
             (↑h * (exp (2 * I * (↑x + ↑δ * I) * ↑L) - 1)))) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in (-(π / h))..(π / h),
        exp (I * (↑x - ↑δ * I) * ↑n * ↑h) * exp (-lsDispersion h (↑x - ↑δ * I) * ↑T) *
          ((sdFourier h 1 N φ (↑x - ↑δ * I) - sdFourier h 1 N φ (-(↑x - ↑δ * I))) /
            (exp (2 * I * (↑x - ↑δ * I) * ↑L) - 1) +
           sin ((↑x - ↑δ * I) * ↑h) * (timeTransform u₀ (lsDispersion h (↑x - ↑δ * I)) 0 T -
             exp (I * (↑x - ↑δ * I) * ↑L) * timeTransform v₀ (lsDispersion h (↑x - ↑δ * I)) 0 T) /
             (↑h * (exp (2 * I * (↑x - ↑δ * I) * ↑L) - 1)))) := by
  intro h; have hh := meshStep_pos hL N
  have h2 := soln2_LS_centered_FI (δ := δ) hL hT hq hu₀ hv₀ hn1 hnN; dsimp only at h2
  have hf0 (W : ℂ) : leftTimeTransform 0 q W T = timeTransform u₀ W 0 T :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hq.2.1 t (uIcc_of_le hT ▸ ht)]
  have hg0 (W : ℂ) : rightTimeTransform N 0 q W T = timeTransform v₀ W 0 T :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [add_zero, hq.2.2.1 t (uIcc_of_le hT ▸ ht)]
  let α₁ : ℂ → ℂ := fun k ↦ exp (2 * I * k * ↑L)
  let F_up : ℝ → ℂ := fun x ↦ lsBdryKernel h L T N φ u₀ v₀ n α₁ (↑x + ↑δ * I)
  let F_dn : ℝ → ℂ := fun x ↦ lsBdryKernel h L T N φ u₀ v₀ n (fun _ ↦ 1) (↑x - ↑δ * I)
  have hexp_inv (k : ℂ) : exp (-lsDispersion h k * ↑T) * exp (lsDispersion h k * ↑T) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hsolve (k : ℂ) (hk : k.im ≠ 0) := lsBoundarySystem_solve hh.ne'
    (exp_two_I_mul_sub_one_ne_zero hL hk) (lsGlobalRelation hL hT hq hu₀ hv₀ k) (by
      have hgn := lsGlobalRelation hL hT hq hu₀ hv₀ (-k); dsimp only at hgn
      rwa [lsDispersion_neg, show -I * -k = I * k by ring, show I * -k = -I * k by ring] at hgn)
  have hint_up : (∫ x : ℝ in (-(π / h))..(π / h), exp (I * (↑x + ↑δ * I) * ↑n * ↑h) *
      lsLeftF h q T (↑x + ↑δ * I)) = -(∫ x : ℝ in (-(π / h))..(π / h), F_up x) := by
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans (by
      rw [intervalIntegral.integral_add ((integrable_lsBdryKernel (T := T) (N := N) hL hδ.ne' n φ
          u₀ v₀ (by dsimp only [α₁]; fun_prop : Differentiable ℂ α₁)).neg)
        (integrable_div_exp_sub_one hL hδ.ne' h n (f := fun k ↦ α₁ k * sdFourier h 1 N
          (fun m ↦ q m T) k - sdFourier h 1 N (fun m ↦ q m T) (-k))
          (by dsimp only [α₁]; fun_prop))]
      dsimp only [α₁]; rw [ls_Sn_upper_eq_zero hL hδ _ hn1, add_zero]
      exact intervalIntegral.integral_neg)
    set k : ℂ := ↑x + ↑δ * I; dsimp only [Pi.neg_apply, lsLeftF, F_up, lsBdryKernel, α₁, h]
    rw [(hsolve k (by simp [k, hδ.ne'])).1, hf0, hg0]
    linear_combination exp (I * k * ↑n * ↑h) * ((exp (2 * I * k * ↑L) * sdFourier h 1 N
      (fun m ↦ q m T) k - sdFourier h 1 N (fun m ↦ q m T) (-k)) / (exp (2 * I * k * ↑L) - 1)) *
      hexp_inv k
  have hint_dn : (∫ x : ℝ in (-(π / h))..(π / h), exp (I * (↑x - ↑δ * I) * ↑n * ↑h) *
      lsRightF h L N q T (↑x - ↑δ * I)) = ∫ x : ℝ in (-(π / h))..(π / h), F_dn x := by
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans (by
      have hi_F : IntervalIntegrable F_dn volume (-(π / h)) (π / h) := by
        simpa only [F_dn, ofReal_neg, neg_mul, ← sub_eq_add_neg] using integrable_lsBdryKernel hL
          (neg_ne_zero.mpr hδ.ne') n φ u₀ v₀ (differentiable_const 1)
      have hi_S := integrable_div_exp_sub_one hL (neg_ne_zero.mpr hδ.ne') h n (f := fun k ↦
        sdFourier h 1 N (fun m ↦ q m T) (-k) - sdFourier h 1 N (fun m ↦ q m T) k) (by fun_prop)
      simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at hi_S
      rw [intervalIntegral.integral_add hi_F hi_S, ls_Sn_lower_eq_zero hL hδ _ hnN, add_zero])
    set k : ℂ := ↑x - ↑δ * I; dsimp only [lsRightF, F_dn, lsBdryKernel]
    rw [(hsolve k (by simp [k, hδ.ne'])).2, hf0, hg0]
    linear_combination exp (I * k * ↑n * ↑h) * ((sdFourier h 1 N (fun m ↦ q m T) (-k) -
      sdFourier h 1 N (fun m ↦ q m T) k) / (exp (2 * I * k * ↑L) - 1)) * hexp_inv k
  dsimp only [lsLeftF, lsRightF] at hint_up hint_dn; simp only [← mul_assoc] at hint_up hint_dn h2
  rw [h2, hint_up, hint_dn]; dsimp only [F_up, F_dn, lsBdryKernel, α₁]; simp only [one_mul]; ring

end SDUTMIntegral

/-! ### 4. Classical Discrete Sine Series Representation and Direct Verification -/
section SeriesRepresentation

/-- Discrete Fourier sine coefficient `b_ℓ = (2h / L) ∑_{m=0}^{N+1} sin(π ℓ m h / L) φ_m`. -/
def lsFourierSineCoeff (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℕ) : ℂ :=
  (2 * ↑(meshStep L N) / ↑L) * ∑ m ∈ Finset.Icc 0 (N + 1),
    sin (↑π * ↑ℓ * ↑m * ↑(meshStep L N) / ↑L) * φ ↑m
/-- Evaluation of `lsFourierSineCoeff`. -/
@[simp, grind =] theorem lsFourierSineCoeff_apply (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℕ) :
    lsFourierSineCoeff L N φ ℓ = (2 * ↑(meshStep L N) / ↑L) *
      ∑ m ∈ Finset.Icc 0 (N + 1), sin (↑π * ↑ℓ * ↑m * ↑(meshStep L N) / ↑L) * φ ↑m := rfl
/-- `lsFourierSineCoeff` restricts to `Finset.Icc 1 N` since endpoint sines vanish. -/
theorem lsFourierSineCoeff_eq_sum_Icc_one {L : ℝ} (hL : L ≠ 0) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℕ) :
    lsFourierSineCoeff L N φ ℓ = (2 * ↑(meshStep L N) / ↑L) *
      ∑ m ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m * ↑(meshStep L N) / ↑L) * φ ↑m := by
  rw [lsFourierSineCoeff_apply]; congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le 1) (Nat.le_succ N)) ?_).symm
  intro m hm hnot; simp only [Finset.mem_Icc] at hm hnot
  rcases eq_or_ne m 0 with rfl | _; · simp
  have hML : (↑(N + 1) : ℂ) * ↑(meshStep L N) = ↑L := by
    exact_mod_cast natCast_add_one_mul_meshStep L N
  rw [show m = N + 1 by omega, show (π : ℂ) * ↑ℓ * ↑(N + 1) * ↑(meshStep L N) / ↑L =
      ↑ℓ * ↑π * ((↑(N + 1) * ↑(meshStep L N)) / ↑L) by ring, hML,
    div_self (ofReal_ne_zero.mpr hL), mul_one, Complex.sin_nat_mul_pi, zero_mul]

/-- Classical discrete sine series `\eqref{class_soln_LS_centered_FI}` at interior nodes. -/
def lsSeriesSol (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
  let h := meshStep L N
  ∑ ℓ ∈ Finset.Icc 1 N, exp (-lsDispersion h (↑π * ↑ℓ / ↑L) * ↑T) * sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) *
    (lsFourierSineCoeff L N φ ℓ + (I / (↑L * ↑h)) * sin (↑π * ↑ℓ * ↑h / ↑L) *
      (timeTransform u₀ (lsDispersion h (↑π * ↑ℓ / ↑L)) 0 T +
        (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₀ (lsDispersion h (↑π * ↑ℓ / ↑L)) 0 T))
/-- Definitional formula for `lsSeriesSol`. -/
theorem lsSeriesSol_def (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) :
    lsSeriesSol L N φ u₀ v₀ n T = let h := meshStep L N
      ∑ ℓ ∈ Finset.Icc 1 N, exp (-lsDispersion h (↑π * ↑ℓ / ↑L) * ↑T) *
        sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) * (lsFourierSineCoeff L N φ ℓ +
          (I / (↑L * ↑h)) * sin (↑π * ↑ℓ * ↑h / ↑L) *
            (timeTransform u₀ (lsDispersion h (↑π * ↑ℓ / ↑L)) 0 T +
              (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₀ (lsDispersion h (↑π * ↑ℓ / ↑L)) 0 T)) := rfl
/-- Boundary-extended discrete sine series solving `IsLSDirichletSol` on `[0, N + 1]`. -/
def lsExtendedSeriesSol (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then u₀ t else if n = ↑N + 1 then v₀ t else lsSeriesSol L N φ u₀ v₀ n t
/-- Evaluation of `lsExtendedSeriesSol`. -/
@[simp, grind =] theorem lsExtendedSeriesSol_apply (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (t : ℝ) : lsExtendedSeriesSol L N φ u₀ v₀ n t =
      if n = 0 then u₀ t else if n = ↑N + 1 then v₀ t else lsSeriesSol L N φ u₀ v₀ n t := rfl

private def lsMode (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (ℓ : ℕ) (t : ℝ) : ℂ :=
  let h := meshStep L N; let k := (π : ℂ) * ↑ℓ / ↑L
  exp (-lsDispersion h k * ↑t) * (lsFourierSineCoeff L N φ ℓ + (I / (↑L * ↑h)) * sin (k * ↑h) *
    (timeTransform u₀ (lsDispersion h k) 0 t + (-1 : ℂ) ^ (ℓ + 1) *
      timeTransform v₀ (lsDispersion h k) 0 t))
private lemma lsSeriesSol_eq_sum_lsMode (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (t : ℝ) : lsSeriesSol L N φ u₀ v₀ n t = ∑ ℓ ∈ Finset.Icc 1 N,
      lsMode L N φ u₀ v₀ ℓ t * sin (↑π * ↑ℓ * ↑n * ↑(meshStep L N) / ↑L) :=
  Finset.sum_congr rfl fun ℓ _ ↦ by
    dsimp only [lsMode]
    rw [show (π : ℂ) * ↑ℓ / ↑L * ↑(meshStep L N) = ↑π * ↑ℓ * ↑(meshStep L N) / ↑L by ring]; ring
private lemma sum_Icc_neg_to_pos (N : ℕ) (F : ℤ → ℂ) (hF0 : F 0 = 0) :
    ∑ ℓ ∈ Finset.Icc (-(N : ℤ)) N, F ℓ = ∑ ℓ ∈ Finset.Icc 1 N, (F ↑ℓ + F (-↑ℓ)) := by
  induction N with
  | zero => simp [hF0]
  | succ N ih =>
    rw [show Finset.Icc (-↑(N + 1)) ↑(N + 1) = insert (-↑(N + 1)) (insert ↑(N + 1)
        (Finset.Icc (-(N : ℤ)) N)) by ext; simp; omega, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]; ring
private lemma exp_I_sub_exp_neg_I (z : ℂ) : exp (I * z) - exp (-I * z) = 2 * I * sin z := by
  rw [Complex.sin, mul_comm z I]; field_simp [I_ne_zero]; rw [I_sq]; ring

/-- Equivalence between the SD-UTM integral representation `\eqref{soln_LS_centered_FI}` and the
classical discrete sine series `\eqref{class_soln_LS_centered_FI}` via residue evaluation. -/
theorem lsDirichletSol_eq_lsSeriesSol {L T : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ}
    {q : ℤ → ℝ → ℂ} (hL : 0 < L) (hT : 0 ≤ T) (hq : IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ ↑N) : q n T = lsSeriesSol L N φ u₀ v₀ n T := by
  let h := meshStep L N; have hh := meshStep_pos hL N
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hML : (↑(N + 1) : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  have h2L (k : ℂ) : 2 * I * k * ↑(N + 1) * ↑h = 2 * I * k * ↑L := by rw [← hML]; ring
  have hsol := soln_LS_centered_FI (δ := 1) hL hT zero_lt_one hq hu₀ hv₀ hn1 hnN
  dsimp only at hsol; simp only [ofReal_one, one_mul] at hsol
  let G : ℂ → ℂ := fun k ↦ exp (I * k * ↑n * ↑h) * exp (-lsDispersion h k * ↑T) *
    (sdFourier h 1 N φ k - sdFourier h 1 N φ (-k) + sin (k * ↑h) / ↑h *
      (timeTransform u₀ (lsDispersion h k) 0 T - exp (I * k * ↑L) *
        timeTransform v₀ (lsDispersion h k) 0 T))
  let F₀ : ℂ → ℂ := fun k ↦ exp (I * k * ↑n * ↑h) *
    (exp (-lsDispersion h k * ↑T) * sdFourier h 1 N φ k)
  let R₀ : ℂ → ℂ := fun k ↦ G k / (exp (2 * I * k * ↑(N + 1) * ↑h) - 1)
  have hG_bdry (s : ℤ) : G (↑s * ↑π / ↑h) = 0 := by
    dsimp only [G]; rw [sdFourier_sub_sdFourier_neg, show sin (↑s * ↑π / ↑h * ↑h) = 0 by
        rw [div_mul_cancel₀ _ hh']; exact Complex.sin_int_mul_pi s,
      Finset.sum_eq_zero fun m _ ↦ by
        rw [show (↑s * (π : ℂ) / ↑h) * ↑m * ↑h = ↑(s * m) * ↑π by push_cast; field_simp [hh'],
          Complex.sin_int_mul_pi, zero_mul] ]; simp
  have hrect := rect_div_exp_two_I_mul_sub_one_eq (G := G) hh zero_lt_one (Nat.succ_pos N)
    (by dsimp only [G]; fun_prop)
    (by simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div] using hG_bdry (-1))
    (by simpa only [Int.cast_one, one_mul] using hG_bdry 1) fun k ↦ by
      have hL1 := periodic_exp_int_L L N 1 k; have hL2 := periodic_exp_int_L L N 2 k
      simp only [Int.cast_one, one_mul, Int.cast_ofNat] at hL1 hL2; dsimp only [G]
      rw [periodic_lsDispersion, exp_I_mul_per h n k, periodic_sdFourier h 1 N φ k,
        periodic_sdFourier_neg, show sin ((k + 2 * ↑π / ↑h) * ↑h) = sin (k * ↑h) by
          rw [add_mul, div_mul_cancel₀ _ hh', Complex.sin_add_two_pi], hL1, h2L, h2L, hL2]
  have hshift := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
      dsimp only [F₀]
      rw [exp_I_mul_per h n k, periodic_lsDispersion, periodic_sdFourier h 1 N φ k])
    (by dsimp only [F₀]; fun_prop : Differentiable ℂ F₀) 0 1
  simp only [Nat.succ_eq_add_one, ofReal_zero, zero_mul, add_zero, ofReal_one,
    one_mul] at hrect hshift
  have hdn : (∫ x : ℝ in (-(π / h))..(π / h),
      lsBdryKernel h L T N φ u₀ v₀ n (fun _ ↦ 1) (↑x - I)) =
      ∫ x : ℝ in (-(π / h))..(π / h), R₀ (↑x - I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [R₀, G, lsBdryKernel]; rw [h2L, one_mul]
      field_simp [hh', exp_two_I_mul_sub_one_ne_zero hL (k := (↑x : ℂ) - I) (by simp)]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ F₀ (↑x + I)) volume (-(π / h)) (π / h) :=
    ((by dsimp only [F₀]; fun_prop : Differentiable ℂ F₀).continuous.comp
      (by fun_prop)).intervalIntegrable _ _
  have hi2 := integrable_lsBdryKernel (T := T) (N := N) hL one_ne_zero n φ u₀ v₀
    (by fun_prop : Differentiable ℂ fun k : ℂ ↦ exp (2 * I * k * ↑L))
  simp only [ofReal_one, one_mul] at hi2
  have hup : (∫ x : ℝ in (-(π / h))..(π / h), F₀ (↑x + I)) -
      (∫ x : ℝ in (-(π / h))..(π / h),
        lsBdryKernel h L T N φ u₀ v₀ n (fun k ↦ exp (2 * I * k * ↑L)) (↑x + I)) =
      -(∫ x : ℝ in (-(π / h))..(π / h), R₀ (↑x + I)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [R₀, F₀, G, lsBdryKernel, h]
    rw [h2L]; have hE := exp_two_I_mul_sub_one_ne_zero hL (k := (↑x : ℂ) + I) (by simp)
    set E := exp (2 * I * (↑x + I) * ↑L); field_simp [hh', hE]; ring
  have hcomb : q n T = (2 * (π : ℂ))⁻¹ *
      ((∫ x : ℝ in (-(π / h))..(π / h), R₀ (↑x - I)) -
        ∫ x : ℝ in (-(π / h))..(π / h), R₀ (↑x + I)) := by
    rw [hsol, sdInvFourier_apply]; dsimp only [F₀] at hshift hup; rw [hshift]
    simp only [lsBdryKernel, one_mul] at hup hdn
    dsimp only [h] at hup hdn ⊢; rw [hdn]; linear_combination (2 * (π : ℂ))⁻¹ * hup
  dsimp only [R₀, h] at hcomb
  rw [hcomb, hrect, show -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) by omega,
    show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega, sum_Icc_neg_to_pos N _ (by dsimp only [G]; simp),
    ← mul_assoc, show (2 * (π : ℂ))⁻¹ * (↑π / (↑(N + 1) * ↑(meshStep L N))) = (2 * ↑L)⁻¹ by
      change (2 * (π : ℂ))⁻¹ * (↑π / (↑(N + 1) * ↑h)) = _; rw [hML]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, hL'], Finset.mul_sum,
    lsSeriesSol_eq_sum_lsMode]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [hML]; let kℓ : ℂ := ↑π * ↑ℓ / ↑L
  have hexp_L : exp (I * kℓ * ↑L) = (-1 : ℂ) ^ ℓ := by
    rw [show I * kℓ * ↑L = ↑ℓ * (↑π * I) by dsimp only [kℓ]; field_simp [hL'],
      exp_nat_mul, exp_pi_mul_I]
  have hsum : sdFourier h 1 N φ kℓ - sdFourier h 1 N φ (-kℓ) =
      -I * ↑L * lsFourierSineCoeff L N φ ℓ := by
    rw [sdFourier_Icc_one_natCast, sdFourier_Icc_one_natCast,
      lsFourierSineCoeff_eq_sum_Icc_one hL.ne', ← mul_sub, ← Finset.sum_sub_distrib]
    have htm (m : ℕ) : exp (-I * kℓ * ↑m * ↑h) * φ ↑m - exp (-I * -kℓ * ↑m * ↑h) * φ ↑m =
        (-2 * I) * (sin (↑π * ↑ℓ * ↑m * ↑h / ↑L) * φ ↑m) := by
      rw [← sub_mul, show -I * -kℓ * ↑m * ↑h = I * (↑π * ↑ℓ * ↑m * ↑h / ↑L) by
          dsimp only [kℓ]; ring, show -I * kℓ * ↑m * ↑h = -I * (↑π * ↑ℓ * ↑m * ↑h / ↑L) by
          dsimp only [kℓ]; ring, ← neg_sub (exp (I * _)), exp_I_sub_exp_neg_I]; ring
    simp_rw [htm, ← Finset.mul_sum]; dsimp only [h]; field_simp [hL']
  let Cℓ : ℂ := exp (-lsDispersion h kℓ * ↑T) * (-I * ↑L * lsFourierSineCoeff L N φ ℓ +
    sin (kℓ * ↑h) / ↑h * (timeTransform u₀ (lsDispersion h kℓ) 0 T -
      (-1 : ℂ) ^ ℓ * timeTransform v₀ (lsDispersion h kℓ) 0 T))
  have hGn : G (-kℓ) = -exp (-I * kℓ * ↑n * ↑h) * Cℓ := by
    dsimp only [G, Cℓ]; rw [lsDispersion_neg, show sdFourier h 1 N φ (-kℓ) - sdFourier h 1 N φ
        (-(-kℓ)) = -(sdFourier h 1 N φ kℓ - sdFourier h 1 N φ (-kℓ)) by rw [neg_neg]; ring,
      hsum, show exp (I * -kℓ * ↑L) = (-1 : ℂ) ^ ℓ by
        rw [show I * -kℓ * ↑L = -(I * kℓ * ↑L) by ring, exp_neg, hexp_L, ← inv_pow, inv_neg,
          inv_one], show (-kℓ) * ↑h = -(kℓ * ↑h) by ring, Complex.sin_neg,
      show I * (-kℓ) * ↑n * ↑h = -I * kℓ * ↑n * ↑h by ring]; ring
  rw [show (π : ℂ) * ↑(ℓ : ℤ) / ↑L = kℓ by push_cast; rfl,
    show (π : ℂ) * ↑(-(ℓ : ℤ)) / ↑L = -kℓ by push_cast; ring,
    show G kℓ = exp (I * kℓ * ↑n * ↑h) * Cℓ by dsimp only [G, Cℓ]; rw [hsum, hexp_L, mul_assoc],
    hGn, show exp (I * kℓ * ↑n * ↑h) * Cℓ + -exp (-I * kℓ * ↑n * ↑h) * Cℓ =
      (exp (I * (↑π * ↑ℓ * ↑n * ↑h / ↑L)) - exp (-I * (↑π * ↑ℓ * ↑n * ↑h / ↑L))) * Cℓ by
        dsimp only [kℓ]; ring_nf, exp_I_sub_exp_neg_I]
  dsimp only [Cℓ, lsMode, kℓ, h]; rw [pow_succ]; field_simp [hL', hh']; ring_nf; rw [I_sq]; ring

private lemma cos_nat_mul_pi_c (n : ℕ) : cos (↑n * ↑π) = (-1 : ℂ) ^ n := by
  rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
private lemma geom_sum_exp_I_pi_div {M : ℕ} (hM : 0 < M) {r : ℤ}
    (hr1 : -(2 * ↑M) < r) (hr2 : r < 2 * ↑M) :
    ∑ ℓ ∈ Finset.range (2 * M), exp (I * ↑π * ↑ℓ * ↑r / ↑M) =
      if r = 0 then (2 * (M : ℂ)) else 0 := by
  let ζ := exp (I * ↑π * ↑r / ↑M); have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp_rw [show ∀ ℓ : ℕ, exp (I * ↑π * ↑ℓ * ↑r / ↑M) = ζ ^ ℓ from fun ℓ ↦ by
    dsimp only [ζ]; rw [← exp_nat_mul]; congr 1; ring]
  rcases eq_or_ne r 0 with rfl | hr0; · simp [ζ]
  have hζ : ζ ≠ 1 := fun heq ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
    have hkℤ : r = 2 * k * ↑M := Int.cast_injective (α := ℂ) (by
      have hm := congrArg (· * ↑M / (I * ↑π)) hk; push_cast
      field_simp [hM', I_ne_zero, ofReal_ne_zero.mpr Real.pi_ne_zero] at hm ⊢
      linear_combination hm)
    rcases lt_trichotomy k 0 with _ | rfl | _
    · exact absurd hkℤ (by nlinarith [show (1 : ℤ) ≤ M by omega, show k ≤ -1 by omega])
    · exact hr0 (by simpa using hkℤ)
    · exact absurd hkℤ (by nlinarith [show (1 : ℤ) ≤ M by omega, show 1 ≤ k by omega])
  rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim, geom_sum_eq hζ, show ζ ^ (2 * M) = 1 by
    dsimp only [ζ]; rw [← exp_nat_mul, show (↑(2 * M) : ℂ) * (I * ↑π * ↑r / ↑M) =
      ↑r * (2 * ↑π * I) by push_cast; field_simp [hM'] ]; simp, sub_self, zero_div]
private lemma sum_range_cos_pi_div {M : ℕ} (hM : 0 < M) {r : ℤ}
    (hr1 : -(2 * ↑M) < r) (hr2 : r < 2 * ↑M) :
    ∑ ℓ ∈ Finset.range (2 * M), cos (↑π * ↑ℓ * ↑r / ↑M) =
      if r = 0 then (2 * (M : ℂ)) else 0 := by
  simp_rw [show ∀ ℓ : ℕ, cos (↑π * ↑ℓ * ↑r / ↑M) = (1 / 2 : ℂ) *
      (exp (I * ↑π * ↑ℓ * ↑r / ↑M) + exp (I * ↑π * ↑ℓ * ↑(-r) / ↑M)) from fun ℓ ↦ by
    rw [Complex.cos, show -(↑π * ↑ℓ * ↑r / ↑M) * I = I * ↑π * ↑ℓ * ↑(-r) / ↑M by push_cast; ring,
      show (π : ℂ) * ↑ℓ * ↑r / ↑M * I = I * ↑π * ↑ℓ * ↑r / ↑M by ring]; ring,
    ← Finset.mul_sum, Finset.sum_add_distrib, geom_sum_exp_I_pi_div hM hr1 hr2,
    geom_sum_exp_I_pi_div hM (by omega : -(2 * ↑M) < -r) (by omega : -r < 2 * ↑M)]
  by_cases hr : r = 0 <;> simp [hr]; ring
private lemma sum_Icc_sin_mul_sin_L {L : ℝ} (hL : 0 < L) {N m n : ℕ}
    (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) : let h := meshStep L N
    ∑ ℓ ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m * ↑h / ↑L) * sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) =
      if m = n then ((N : ℂ) + 1) / 2 else 0 := by
  intro h; have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_pos hL N).ne'
  have hML : (↑N + 1 : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  let M : ℕ := N + 1; have hM : 0 < M := Nat.succ_pos N
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let f : ℕ → ℂ := fun ℓ ↦ sin (↑π * ↑ℓ * ↑m / ↑M) * sin (↑π * ↑ℓ * ↑n / ↑M)
  simp_rw [show ∀ ℓ r : ℕ, sin (↑π * ↑ℓ * ↑r * ↑h / ↑L) = sin (↑π * ↑ℓ * ↑r / ↑M) from fun ℓ r ↦ by
    congr 1; rw [← hML]; push_cast [M]; field_simp [hh', hM0] ]
  have hsymm : ∀ ℓ ∈ Finset.Icc 1 N, f (2 * M - ℓ) = f ℓ := fun ℓ hℓ ↦ by
    have hsin (r : ℕ) : sin (↑π * ↑(2 * M - ℓ) * ↑r / ↑M) = -sin (↑π * ↑ℓ * ↑r / ↑M) := by
      rw [Nat.cast_sub (by simp at hℓ; omega : ℓ ≤ 2 * M), show (π : ℂ) * (↑(2 * M) - ↑ℓ) * ↑r
        / ↑M = ↑(2 * r) * ↑π - ↑π * ↑ℓ * ↑r / ↑M by push_cast; field_simp [hM0],
        Complex.sin_sub, Complex.sin_nat_mul_pi, cos_nat_mul_pi_c, pow_mul, neg_one_sq,
        one_pow]; ring
    dsimp only [f]; rw [hsin m, hsin n]; ring
  have hdouble : ∑ ℓ ∈ Finset.range (2 * M), f ℓ = 2 * ∑ ℓ ∈ Finset.Icc 1 N, f ℓ := by
    have htail : ∑ ℓ ∈ Finset.Ico (M + 1) (2 * M), f ℓ = ∑ ℓ ∈ Finset.Icc 1 N, f ℓ :=
      Finset.sum_bij (fun ℓ _ ↦ 2 * M - ℓ) (fun _ hℓ ↦ by simp at hℓ ⊢; omega)
        (fun _ h₁ _ h₂ _ ↦ by simp at h₁ h₂; omega)
        (fun b hb ↦ ⟨2 * M - b, by simp at hb ⊢; omega, by simp at hb; omega⟩)
        fun ℓ hℓ ↦ by have := hsymm (2 * M - ℓ) (by simp at hℓ ⊢; omega); rwa [Nat.sub_sub_self
          (by simp at hℓ; omega : ℓ ≤ 2 * M)] at this
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive f (Nat.zero_le M) (by omega : M ≤
        2 * M), Finset.sum_eq_sum_Ico_succ_bot hM, Finset.sum_eq_sum_Ico_succ_bot (by omega : M <
        2 * M), show f 0 = 0 by simp [f], show f M = 0 by dsimp only [f]; rw [show (π : ℂ) * ↑M *
          ↑m / ↑M = ↑m * ↑π by field_simp [hM0], Complex.sin_nat_mul_pi, zero_mul],
      show Finset.Ico 1 M = Finset.Icc 1 N by ext; simp; omega, htail]; ring
  have heval : ∑ ℓ ∈ Finset.range (2 * M), f ℓ = if m = n then (M : ℂ) else 0 := by
    simp only [Finset.mem_Icc] at hm hn
    simp_rw [show ∀ ℓ : ℕ, f ℓ = (1 / 2 : ℂ) * (cos (↑π * ↑ℓ * ↑((m : ℤ) - n) / ↑M) -
        cos (↑π * ↑ℓ * ↑((m : ℤ) + n) / ↑M)) from fun ℓ ↦ by
      dsimp only [f]; rw [show sin (↑π * ↑ℓ * ↑m / ↑M) * sin (↑π * ↑ℓ * ↑n / ↑M) = (1 / 2 : ℂ)
        * (cos (↑π * ↑ℓ * ↑m / ↑M - ↑π * ↑ℓ * ↑n / ↑M) - cos (↑π * ↑ℓ * ↑m / ↑M +
          ↑π * ↑ℓ * ↑n / ↑M)) by rw [Complex.cos_sub, Complex.cos_add]; ring]
      congr 3 <;> push_cast <;> ring, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_range_cos_pi_div hM (by omega : -(2 * ↑M) < (m : ℤ) - n) (by omega),
      sum_range_cos_pi_div hM (by omega : -(2 * ↑M) < (m : ℤ) + n) (by omega)]
    by_cases hmn : m = n
    · simp [hmn, show n ≠ 0 by omega]
    · simp [hmn, show (m : ℤ) + n ≠ 0 by omega, show (m : ℤ) - n ≠ 0 by omega]
  rw [hdouble] at heval; dsimp only [f] at heval
  by_cases hmn : m = n <;>
    simp only [hmn, ↓reduceIte, M, Nat.cast_add, Nat.cast_one] at heval ⊢ <;>
    linear_combination heval / 2

private lemma lsExtendedSeriesSol_zero {L : ℝ} (hL : 0 < L) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) :
    ∀ n ∈ Finset.Icc (1 : ℤ) N, lsExtendedSeriesSol L N φ u₀ v₀ n 0 = φ n := by
  intro n hn; simp only [Finset.mem_Icc] at hn; let h := meshStep L N
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_pos hL N).ne'
  have hML : (↑N + 1 : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  have hnc : (n : ℂ) = ↑n.toNat := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  rw [lsExtendedSeriesSol_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    lsSeriesSol_eq_sum_lsMode]
  simp only [lsMode, ofReal_zero, mul_zero, exp_zero, one_mul, timeTransform_apply,
    intervalIntegral.integral_same, add_zero, lsFourierSineCoeff_eq_sum_Icc_one hL.ne',
    show (2 * ↑(meshStep L N) / ↑L : ℂ) = 2 / ((N : ℂ) + 1) by
      change (2 * ↑h / ↑L : ℂ) = _; rw [← hML]; field_simp [hh'] ]
  simp_rw [mul_assoc (2 / ((N : ℂ) + 1)), Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ m ∈ Finset.Icc 1 N, ∑ ℓ ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m * ↑h / ↑L) *
      (φ ↑m * sin (↑π * ↑ℓ * ↑n * ↑h / ↑L)) = ((N : ℂ) + 1) / 2 * φ n := by
    simp_rw [hnc, mul_left_comm _ (φ _), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [sum_Icc_sin_mul_sin_L hL hm
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)], Finset.sum_eq_single n.toNat
      (fun m _ hm ↦ by simp [hm]) fun hm ↦ (hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim]
    simp [Int.toNat_of_nonneg (by omega : 0 ≤ n)]; ring
  dsimp only [h] at h2 ⊢
  have h3 : (∑ m ∈ Finset.Icc 1 N, ∑ ℓ ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m * ↑(meshStep L N) /
      ↑L) * φ ↑m * sin (↑π * ↑ℓ * ↑n * ↑(meshStep L N) / ↑L)) = ∑ m ∈ Finset.Icc 1 N, ∑ ℓ ∈
      Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m * ↑(meshStep L N) / ↑L) * (φ ↑m * sin (↑π * ↑ℓ * ↑n *
      ↑(meshStep L N) / ↑L)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [h3, h2]
  field_simp [show (N : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero N]

private lemma hasDerivAt_lsMode (L : ℝ) (N : ℕ) (φ : ℤ → ℂ) {u₀ v₀ : ℝ → ℂ}
    (hu₀ : Continuous u₀) (hv₀ : Continuous v₀) (ℓ : ℕ) (t : ℝ) :
    let h := meshStep L N; let k := (π : ℂ) * ↑ℓ / ↑L
    HasDerivAt (lsMode L N φ u₀ v₀ ℓ) (-lsDispersion h k * lsMode L N φ u₀ v₀ ℓ t +
      (I / (↑L * ↑h)) * sin (k * ↑h) * (u₀ t + (-1 : ℂ) ^ (ℓ + 1) * v₀ t)) t := by
  intro h k; let W := lsDispersion h k
  have hexp := (Complex.hasDerivAt_exp _).comp t (by
    simpa only [zero_mul, zero_add, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (hasDerivAt_const t (-W)).fun_mul (Complex.ofRealCLM.hasDerivAt (x := t)))
  refine ((hexp.const_mul (lsFourierSineCoeff L N φ ℓ)).add
    (((hasDerivAt_exp_neg_mul_timeTransform (W := W) (T := t) hu₀).add
      ((hasDerivAt_exp_neg_mul_timeTransform (W := W) (T := t) hv₀).const_mul
        ((-1 : ℂ) ^ (ℓ + 1)))).const_mul ((I / (↑L * ↑h)) * sin (k * ↑h))))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Function.comp_apply, Pi.add_apply, lsMode, k, h, W]; ring)
    |>.congr_deriv (by dsimp only [lsMode, k, h, W]; ring)

/-- Direct verification that `lsExtendedSeriesSol` satisfies `IsLSDirichletSol`. -/
theorem lsExtendedSeriesSol_isLSDirichletSol {L : ℝ} (hL : 0 < L) (N : ℕ) (φ : ℤ → ℂ)
    {u₀ v₀ : ℝ → ℂ} (hu₀ : Continuous u₀) (hv₀ : Continuous v₀) (T : ℝ) :
    IsLSDirichletSol (meshStep L N) N φ u₀ v₀ T (lsExtendedSeriesSol L N φ u₀ v₀) := by
  let h := meshStep L N; have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_pos hL N).ne'
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hML : (↑N + 1 : ℂ) * ↑h = ↑L := by exact_mod_cast natCast_add_one_mul_meshStep L N
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  refine ⟨lsExtendedSeriesSol_zero hL N φ u₀ v₀, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp [show (N : ℤ) + 1 ≠ 0 by omega], fun n hn t _ ↦ ?_⟩
  simp only [Finset.mem_Icc] at hn; let U := fun m : ℤ ↦ lsSeriesSol L N φ u₀ v₀ m t
  refine ((HasDerivAt.fun_sum fun ℓ _ ↦
    (hasDerivAt_lsMode L N φ hu₀ hv₀ ℓ t).mul_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by rw [lsExtendedSeriesSol_apply, ite_eq_right_iff.mpr
        (by omega), ite_eq_right_iff.mpr (by omega), lsSeriesSol_eq_sum_lsMode])).congr_deriv ?_
  have hnc : (n : ℂ) = ↑n.toNat := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  have hsinN (ℓ : ℕ) :
      sin (↑π * ↑ℓ * ↑N * ↑h / ↑L) = (-1 : ℂ) ^ (ℓ + 1) * sin (↑π * ↑ℓ * ↑h / ↑L) := by
    rw [show (π : ℂ) * ↑ℓ * ↑N * ↑h / ↑L = ↑ℓ * ↑π - ↑π * ↑ℓ * ↑h / ↑L by
        rw [← hML]; field_simp [hL', hN1]; ring, Complex.sin_sub, Complex.sin_nat_mul_pi,
      cos_nat_mul_pi_c, pow_succ]; ring
  have hbc_site (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Icc 1 N) (c : ℂ) :
      (I / (↑L * ↑h)) * (∑ ℓ ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑m₀ * ↑h / ↑L) *
        sin (↑π * ↑ℓ * ↑n.toNat * ↑h / ↑L)) * c = (I / 2) * (if n = ↑m₀ then c else 0) / (↑h ^ 2)
      := by
    rw [sum_Icc_sin_mul_sin_L hL hm₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    by_cases hnm : n = ↑m₀
    · rw [(by omega : n.toNat = m₀), hnm]; simp only [↓reduceIte]; rw [← hML]; field_simp [hh']
    · simp [hnm, show m₀ ≠ n.toNat by omega]
  have hp1 : lsExtendedSeriesSol L N φ u₀ v₀ (n + 1) t = U (n + 1) + (if n = ↑N then v₀ t else 0)
      := by
    rw [lsExtendedSeriesSol_apply, ite_eq_right_iff.mpr (by omega)]
    by_cases hnN' : n = ↑N
    · subst hnN'; simp only [ite_true]; dsimp only [U]
      rw [lsSeriesSol_eq_sum_lsMode, Finset.sum_eq_zero fun ℓ _ ↦ by
          rw [show (π : ℂ) * ↑ℓ * ↑((N : ℤ) + 1) * ↑h / ↑L = ↑ℓ * ↑π by
            rw [← hML]; push_cast; field_simp [hL', hN1], Complex.sin_nat_mul_pi, mul_zero],
        zero_add]
    · simp [show n + 1 ≠ ↑N + 1 by omega, hnN', U]
  have hm1 : lsExtendedSeriesSol L N φ u₀ v₀ (n - 1) t = U (n - 1) + (if n = 1 then u₀ t else 0)
      := by
    rw [lsExtendedSeriesSol_apply]; by_cases hn1' : n = 1
    · subst hn1'; simp [U, lsSeriesSol_eq_sum_lsMode]
    · simp [show n - 1 ≠ 0 by omega, show n - 1 ≠ ↑N + 1 by omega, hn1', U]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hlap : (∑ ℓ ∈ Finset.Icc 1 N, -lsDispersion h (↑π * ↑ℓ / ↑L) * lsMode L N φ u₀ v₀ ℓ t *
      sin (↑π * ↑ℓ * ↑n * ↑h / ↑L)) = (I / 2) * (U (n + 1) - 2 * U n + U (n - 1)) / (↑h ^ 2) := by
    simp only [U, lsSeriesSol_eq_sum_lsMode, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [lsDispersion_eq_cos, show (π : ℂ) * ↑ℓ * ↑(n + 1) * ↑h / ↑L =
        ↑π * ↑ℓ * ↑n * ↑h / ↑L + ↑π * ↑ℓ * ↑h / ↑L by push_cast; ring,
      show (π : ℂ) * ↑ℓ * ↑(n - 1) * ↑h / ↑L = ↑π * ↑ℓ * ↑n * ↑h / ↑L - ↑π * ↑ℓ * ↑h / ↑L by
        push_cast; ring, Complex.sin_add, Complex.sin_sub,
      show (π : ℂ) * ↑ℓ / ↑L * ↑h = ↑π * ↑ℓ * ↑h / ↑L by ring]; ring
  have hbc : (∑ ℓ ∈ Finset.Icc 1 N, (I / (↑L * ↑h)) * sin (↑π * ↑ℓ / ↑L * ↑h) *
      (u₀ t + (-1 : ℂ) ^ (ℓ + 1) * v₀ t) * sin (↑π * ↑ℓ * ↑n * ↑h / ↑L)) =
      (I / 2) * (if n = 1 then u₀ t else 0) / (↑h ^ 2) +
      (I / 2) * (if n = ↑N then v₀ t else 0) / (↑h ^ 2) := by
    have hs1 := hbc_site 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (u₀ t)
    have hsN := hbc_site N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (v₀ t)
    simp only [Nat.cast_one, mul_one] at hs1; rw [← hs1, ← hsN]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [hnc, show (π : ℂ) * ↑ℓ / ↑L * ↑h = ↑π * ↑ℓ * ↑h / ↑L by ring, hsinN ℓ]; ring
  rw [show lsExtendedSeriesSol L N φ u₀ v₀ n t = U n by
      rw [lsExtendedSeriesSol_apply, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)], hp1, hm1, hlap, hbc]; dsimp only [h]; ring

end SeriesRepresentation

/-! ### 5. Continuum Limit, `P_6^+` Vanishing, and Modified Dispersive PDE -/
section ContinuumLimit

/-- Continuous linear Schrödinger dispersion relation `W̃(k) = (i / 2) k^2`. -/
def contLSDispersion (k : ℂ) : ℂ := (I / 2) * k ^ 2
/-- Evaluation of `contLSDispersion`. -/
@[simp, grind =] theorem contLSDispersion_apply (k : ℂ) :
    contLSDispersion k = (I / 2) * k ^ 2 := rfl
/-- Sector identity `Re(-W̃(a + b * I)) = a * b`. -/
theorem contLSDispersion_re_neg_eq (a b : ℝ) : (-contLSDispersion (↑a + ↑b * I)).re = a * b := by
  rw [contLSDispersion_apply]; simp [mul_re, sq]; ring

private lemma tendsto_sin_div_nhdsNE : Tendsto (fun z : ℂ ↦ sin z / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  simpa only [zero_add, smul_eq_mul, Complex.sin_zero, sub_zero, Complex.cos_zero,
    div_eq_inv_mul] using (Complex.hasDerivAt_sin 0).tendsto_slope_zero
private lemma tendsto_ofReal_mul_nhdsNE {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun h : ℝ ↦ a * ↑h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun h : ℝ ↦ a * ↑h).tendsto 0).mono_left
    nhdsWithin_le_nhds |>.trans_eq (by simp),
    eventually_nhdsWithin_of_forall fun _ hh ↦ mul_ne_zero ha (ofReal_ne_zero.mpr hh)⟩

/-- Continuum limit `lim_{h → 0} W(k) = W̃(k) = (i / 2) k^2`. -/
theorem tendsto_lsDispersion (k : ℂ) :
    Tendsto (fun h : ℝ ↦ lsDispersion h k) (𝓝[≠] (0 : ℝ)) (𝓝 (contLSDispersion k)) := by
  by_cases hk : k = 0; · subst hk; exact tendsto_const_nhds.congr fun _ ↦ by simp; ring
  have hl := ((tendsto_sin_div_nhdsNE.comp (tendsto_ofReal_mul_nhdsNE
    (div_ne_zero hk two_ne_zero))).pow 2).const_mul ((I / 2) * k ^ 2)
  rw [one_pow, mul_one, ← contLSDispersion_apply] at hl
  refine hl.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have h1c : 1 - cos (k * ↑h) = 2 * sin ((k / 2) * ↑h) ^ 2 := by
    rw [show k * ↑h = 2 * ((k / 2) * ↑h) by ring, Complex.cos_two_mul]
    linear_combination -2 * Complex.sin_sq_add_cos_sq ((k / 2) * ↑h)
  simp only [lsDispersion_eq_cos, h1c, Function.comp_apply, contLSDispersion_apply]
  field_simp [ofReal_ne_zero.mpr hh, hk]

/-- Continuum limit `sin (k * h) / (h * (exp (2 * I * k * L) - 1)) → k / (exp (2 * I * k * L) - 1)`.
-/
theorem tendsto_sin_mul_div_mul_exp {L : ℝ} {k : ℂ} (hden : exp (2 * I * k * ↑L) - 1 ≠ 0) :
    Tendsto (fun h : ℝ ↦ sin (k * ↑h) / (↑h * (exp (2 * I * k * ↑L) - 1)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (k / (exp (2 * I * k * ↑L) - 1))) := by
  by_cases hk : k = 0; · subst hk; simp
  have hl := (tendsto_sin_div_nhdsNE.comp (tendsto_ofReal_mul_nhdsNE hk)).const_mul
    (k / (exp (2 * I * k * ↑L) - 1))
  rw [mul_one] at hl; exact hl.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ by
    dsimp only [Function.comp_apply]; field_simp [ofReal_ne_zero.mpr hh, hden])

/-- Pointwise kernel bound along the continuous `P_6^+` ray
`k(t) = -(1 - t) R + i ((1 - t) δ + t R)` in `{Re k ≤ 0, Im k ≥ δ}` (`\eqref{P6plus_limit}`). -/
theorem p6Plus_kernel_bound {L x δ T y R : ℝ} (hL : 0 < L) (hx : 0 < x) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hy0 : 0 ≤ y) (hyL : y ≤ L) (hR : δ ≤ R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let k : ℂ := ↑(-(1 - t) * R) + ↑((1 - t) * δ + t * R) * I
    ‖exp (I * k * ↑x) * exp (-contLSDispersion k * ↑T) *
        ((exp (2 * I * k * ↑L - I * k * ↑y) - exp (I * k * ↑y)) / (exp (2 * I * k * ↑L) - 1))‖ ≤
      (2 / (1 - Real.exp (-2 * δ * L))) * Real.exp (-(1 / 2) * R * min x (δ * T)) := by
  intro k; have ha : k.re = -(1 - t) * R := by simp [k]
  have hb : k.im = (1 - t) * δ + t * R := by simp [k]
  have ha_np : k.re ≤ 0 := by rw [ha]; nlinarith [ht.2, hδ.le.trans hR]
  have hb_ge : δ ≤ k.im := by rw [hb]; nlinarith [ht.1, ht.2, hR]
  have hre_mul (c : ℝ) : (I * k * ↑c).re = -k.im * c := by simp [mul_re, mul_im]
  have hnorm2 : ‖exp (2 * I * k * ↑L - I * k * ↑y) - exp (I * k * ↑y)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [Complex.norm_exp, Complex.norm_exp, show 2 * I * k * ↑L - I * k * ↑y =
        I * k * ↑(2 * L - y) by push_cast; ring, hre_mul, hre_mul]
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -k.im * (2 * L - y) ≤ 0),
        Real.exp_le_one_iff.mpr (by nlinarith : -k.im * y ≤ 0)])
  have hdec : -k.im * x + k.re * k.im * T ≤ -(1 / 2) * R * min x (δ * T) := by
    have hR0 : 0 ≤ (1 / 2 : ℝ) * R := by nlinarith [hδ.le.trans hR]
    rcases le_or_gt (1 / 2 : ℝ) t with ht2 | ht2
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left x (δ * T)) hR0,
        show (1 / 2) * R ≤ k.im by rw [hb]; nlinarith [ht.2, hδ],
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg ha_np (hδ.le.trans hb_ge)) hT]
    · have h1 : (1 / 2) * R * (δ * T) ≤ (-k.re) * k.im * T := by
        rw [mul_assoc (-k.re)]; exact mul_le_mul (by rw [ha]; nlinarith [hδ.le.trans hR])
          (mul_le_mul_of_nonneg_right hb_ge hT) (mul_nonneg hδ.le hT) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right x (δ * T)) hR0,
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hδ.le.trans hb_ge)) hx.le]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, hre_mul x,
    re_mul_ofReal, show (-contLSDispersion k).re = k.re * k.im by
      simpa only [re_add_im k] using contLSDispersion_re_neg_eq k.re k.im,
    mul_comm (2 / (1 - Real.exp (-2 * δ * L))) _]
  exact mul_le_mul (Real.exp_le_exp.mpr hdec) (div_le_div₀ zero_le_two hnorm2
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    (norm_exp_two_I_mul_sub_one_ge_upper hL.le hb_ge)) (by positivity) (Real.exp_pos _).le

/-- Vanishing of the continuous `P_6^+` initial-data integral `\eqref{P6plus_limit}` along the
ray from `-R + i * δ` to `i * R` as `R → +∞`. -/
theorem tendsto_p6Plus_init_integral_zero {L x δ T : ℝ} (hL : 0 < L) (hx : 0 < x) (hδ : 0 < δ)
    (hT : 0 < T) {φ : ℝ → ℂ} (hφ : IntervalIntegrable φ volume 0 L) :
    let kSeg (R t : ℝ) : ℂ := ↑(-(1 - t) * R) + ↑((1 - t) * δ + t * R) * I
    let qhat (k : ℂ) : ℂ := ∫ y in (0 : ℝ)..L, exp (-I * k * ↑y) * φ y
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, (kSeg R 1 - kSeg R 0) *
      (exp (I * kSeg R t * ↑x) * exp (-contLSDispersion (kSeg R t) * ↑T) *
        ((exp (2 * I * kSeg R t * ↑L) * qhat (kSeg R t) - qhat (-kSeg R t)) /
          (exp (2 * I * kSeg R t * ↑L) - 1)))) atTop (𝓝 0) := by
  intro kSeg qhat; let c : ℝ := (1 / 2) * min x (δ * T); let Mφ : ℝ := ∫ y in (0 : ℝ)..L, ‖φ y‖
  have hc : 0 < c := mul_pos one_half_pos (lt_min hx (mul_pos hδ hT))
  refine squeeze_zero_norm' ?_ (by
    simpa [Function.comp_apply, hc.ne', neg_mul, ← mul_assoc] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Tendsto.const_mul_atTop hc
        tendsto_id)).const_mul c⁻¹).const_mul (4 * Mφ / (1 - Real.exp (-2 * δ * L))))
  filter_upwards [eventually_ge_atTop (max δ 0)] with R hR
  have hRδ : δ ≤ R := (le_max_left _ _).trans hR; have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have hseg : ‖kSeg R 1 - kSeg R 0‖ ≤ 2 * R := by
    rw [show kSeg R 1 - kSeg R 0 = ↑R + ↑(R - δ) * I by simp [kSeg]; ring]
    refine (norm_add_le _ _).trans ?_
    simp [-ofReal_sub, Complex.norm_real, abs_of_nonneg hR0, abs_of_nonneg (sub_nonneg.mpr hRδ)]
    linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 4 * Mφ / (1 - Real.exp (-2 * δ * L)) * (R * Real.exp (-c * R)))
    fun t ht ↦ ?_).trans_eq (by simp [mul_assoc])
  rw [uIoc_of_le zero_le_one] at ht
  have hint (s : ℂ) : IntervalIntegrable (fun y : ℝ ↦ exp (s * ↑y) * φ y) volume 0 L :=
    hφ.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ exp (s * ↑y)).continuousOn
  let K (y : ℝ) : ℂ := exp (I * kSeg R t * ↑x) * exp (-contLSDispersion (kSeg R t) * ↑T) *
    ((exp (2 * I * kSeg R t * ↑L - I * kSeg R t * ↑y) - exp (I * kSeg R t * ↑y)) /
      (exp (2 * I * kSeg R t * ↑L) - 1))
  have hq_rew : exp (I * kSeg R t * ↑x) * exp (-contLSDispersion (kSeg R t) * ↑T) *
      ((exp (2 * I * kSeg R t * ↑L) * qhat (kSeg R t) - qhat (-kSeg R t)) /
        (exp (2 * I * kSeg R t * ↑L) - 1)) = ∫ y in (0 : ℝ)..L, K y * φ y := by
    rw [show qhat (-kSeg R t) = ∫ y in (0 : ℝ)..L, exp (I * kSeg R t * ↑y) * φ y by
      simp only [qhat, mul_neg, neg_mul, neg_neg] ]
    dsimp only [qhat]; rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hint _).const_mul _) (hint _), ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [K]; rw [show exp (2 * I * kSeg R t * ↑L - I * kSeg R t * ↑y) =
        exp (2 * I * kSeg R t * ↑L) * exp (-I * kSeg R t * ↑y) by rw [← exp_add]; congr 1; ring]
      ring
  have hq_norm : ‖∫ y in (0 : ℝ)..L, K y * φ y‖ ≤
      ((2 / (1 - Real.exp (-2 * δ * L))) * Real.exp (-c * R)) * Mφ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hL.le (Eventually.of_forall fun y hy ↦ ?_)
      (hφ.norm.const_mul _)).trans_eq (intervalIntegral.integral_const_mul _ _)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((p6Plus_kernel_bound hL hx hδ hT.le hy.1.le
      hy.2 hRδ ⟨ht.1.le, ht.2⟩).trans_eq (by dsimp only [c, kSeg]; congr 2; ring)) (norm_nonneg _)
  rw [norm_mul, hq_rew]
  exact (mul_le_mul hseg hq_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Centered spatial finite-difference stencil `(i / 2) (p (x + h) - 2 p x + p (x - h)) / h^2`. -/
def lsStencil (h : ℝ) (p : ℝ → ℂ) (x : ℝ) : ℂ :=
  (I / 2) * (p (x + h) - 2 * p x + p (x - h)) / (↑h ^ 2)
/-- Evaluation of `lsStencil`. -/
@[simp, grind =] theorem lsStencil_apply (h : ℝ) (p : ℝ → ℂ) (x : ℝ) :
    lsStencil h p x = (I / 2) * (p (x + h) - 2 * p x + p (x - h)) / (↑h ^ 2) := rfl

/-- Modified dispersive PDE expansion `p_t = (i/2) p_{xx} + (i h^2 / 24) p_{4x} + O(h^4)` for
`p ∈ C^6(ℝ; ℂ)`. -/
theorem lsStencil_isBigO (p : ℝ → ℂ) (hp : ContDiff ℝ 6 p) (x : ℝ) :
    (fun h : ℝ ↦ lsStencil h p x -
      ((I / 2) * iteratedDeriv 2 p x + (I * ↑h ^ 2 / 24) * iteratedDeriv 4 p x)) =O[𝓝[≠] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 4) := by
  have ht := (taylor_isLittleO_univ (f := p) (x₀ := x) (n := 6) hp).isBigO
  have hs (c : ℝ) (hc : c ^ 6 = 1) : (fun h : ℝ ↦ p (x + c * h) -
      taylorWithinEval p 6 univ x (x + c * h)) =O[𝓝 0] (· ^ 6) :=
    (ht.comp_tendsto (by simpa using ((by fun_prop : Continuous fun h : ℝ ↦ x + c * h).tendsto
      0))).congr_right fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [add_sub_cancel_left, mul_pow, hc, one_mul]
  have hcomb := ((hs 1 (by norm_num)).add (hs (-1) (by norm_num))).add (Asymptotics.IsBigO.of_bound
    (‖(2 : ℝ) / 720‖ * ‖iteratedDeriv 6 p x‖) (Eventually.of_forall fun _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_of_eq (by ring)) : (fun h : ℝ ↦ ((2 : ℝ) / 720 * h ^ 6) • iteratedDeriv 6 p x)
        =O[𝓝 (0 : ℝ)] (· ^ 6))
  have hfac : (fun h : ℝ ↦ (I / 2) / (↑h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ (h ^ 2)⁻¹) :=
    Asymptotics.IsBigO.of_bound ‖I / 2‖ (Eventually.of_forall fun _ ↦ by
      rw [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_inv, abs_pow])
  refine (hfac.mul (hcomb.mono nhdsWithin_le_nhds)).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ by
      simp only [lsStencil_apply, one_mul, neg_mul, ← sub_eq_add_neg, taylor_within_apply,
        iteratedDerivWithin_univ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, add_sub_cancel_left, iteratedDeriv_zero, Nat.factorial, real_smul]
      push_cast; field_simp [ofReal_ne_zero.mpr hh]; ring)
    (eventually_nhdsWithin_of_forall fun h hh ↦ by field_simp [hh])

end ContinuumLimit
end
end Papers.arxiv_2112_01631
end
