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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward Semidiscretization of the First-Order Advection Equation

Formalization of `main.tex` §4.1 (`arXiv:2112.01631v1`, `q_t = c q_x`
on `(0, L)`, `c > 0`, initial data `phi`, right boundary `v₀`) in `Papers.arxiv_2112_01631` under
standard Lean axioms: `advec1Dispersion`, `IsAdvec1ForwardSol`, local/global relations, `f₀`
elimination, exact series/log-Gamma solutions, existence/uniqueness, continuum limits, and `O(h^2)`
error.
-/

@[expose] public section
namespace Papers.arxiv_2112_01631
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Interval Nat Real

/-! ### 1. Dispersion Relation and Upper Half-Plane Bound -/
/-- Forward-advection semidiscrete dispersion relation `W(k) = c (1 - exp (I * k * h)) / h`. -/
def advec1Dispersion (c h : ℝ) (k : ℂ) : ℂ := (c : ℂ) * (1 - exp (I * k * (h : ℂ))) / (h : ℂ)
/-- Definitional formula for `advec1Dispersion`. -/
theorem advec1Dispersion_def (c h : ℝ) : advec1Dispersion c h = fun k : ℂ ↦ (c : ℂ) * (1 - exp (I *
  k * (h : ℂ))) / (h : ℂ) := rfl
/-- Evaluation of `advec1Dispersion` at spectral parameter `k`. -/
@[simp, grind =] theorem advec1Dispersion_apply (c h : ℝ) (k : ℂ) : advec1Dispersion c h k = (c : ℂ)
  * (1 - exp (I * k * (h : ℂ))) / (h : ℂ) := rfl
/-- Periodicity of `advec1Dispersion` in `k` with period `2π / h`. -/
theorem periodic_advec1Dispersion (c h : ℝ) : Function.Periodic (advec1Dispersion c h) (2 * (Real.pi
  : ℂ) / (h : ℂ)) := fun k ↦ by
  have hp := periodic_exp_I_mul_int h 1 k; simp only [Int.cast_one, mul_one] at hp; simp [hp]
/-- `advec1Dispersion` is entire in `k`. -/
@[fun_prop] theorem differentiable_advec1Dispersion (c h : ℝ) :
    Differentiable ℂ (advec1Dispersion c h) := by rw [advec1Dispersion_def]; fun_prop
/-- `advec1Dispersion` is continuous in `k`. -/
@[fun_prop] theorem continuous_advec1Dispersion (c h : ℝ) : Continuous (advec1Dispersion c h) :=
  (differentiable_advec1Dispersion c h).continuous
/-- For `c ≠ 0` and `h ≠ 0`, `advec1Dispersion` has only the trivial symmetry up to `2π / h`. -/
theorem advec1Dispersion_eq_iff {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (ν k : ℂ) : advec1Dispersion c h
  ν = advec1Dispersion c h k ↔ ∃ m : ℤ, ν = k + (m : ℂ) * (2 * (Real.pi : ℂ) / (h : ℂ)) := by
  have hc' := ofReal_ne_zero.mpr hc; have hh' := ofReal_ne_zero.mpr hh; refine ⟨fun heq ↦ ?_,
    fun ⟨m, hm⟩ ↦ hm ▸ (periodic_advec1Dispersion c h).int_mul m k⟩
  simp only [advec1Dispersion_apply] at heq; obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp
    (show exp (I * ν * (h : ℂ)) = exp (I * k * (h : ℂ)) by
      linear_combination -(mul_left_cancel₀ hc' ((div_left_inj₀ hh').mp heq)))
  exact ⟨m, mul_left_cancel₀ (mul_ne_zero I_ne_zero hh')
    (by rw [mul_right_comm I (h : ℂ) ν, hm]; field_simp [hh'])⟩
/-- Real part of `advec1Dispersion c h (x + y * I)` for real `x, y`. -/
theorem advec1Dispersion_re_eq (c h x y : ℝ) : (advec1Dispersion c h ((x : ℂ) + (y : ℂ) * I)).re =
  (c / h) * (1 - Real.exp (-y * h) * Real.cos (x * h)) := by
  rw [advec1Dispersion_apply, mul_div_right_comm, show I * ((x : ℂ) + (y : ℂ) * I) * (h : ℂ) =
    ((-y * h : ℝ) : ℂ) + ((x * h : ℝ) : ℂ) * I by push_cast; linear_combination (y : ℂ) * (h : ℂ)
      * I_sq, show (c : ℂ) / (h : ℂ) = ((c / h : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, sub_re,
    one_re, exp_re]; simp [add_re, add_im]
/-- Exact characterization of `{k | Re(-W(k)) ≤ 0}` for `0 < c` and `0 < h`. -/
theorem advec1Dispersion_re_nonneg_iff {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (x y : ℝ) : 0 ≤
    (advec1Dispersion c h ((x : ℂ) + (y : ℂ) * I)).re ↔ Real.exp (-y * h) * Real.cos (x * h) ≤ 1 :=
  by rw [advec1Dispersion_re_eq, mul_nonneg_iff_of_pos_left (div_pos hc hh), sub_nonneg]
/-- Upper half-plane bound: `0 ≤ (advec1Dispersion c h k).re` when `0 ≤ c`, `0 < h`, `0 ≤ k.im`. -/
theorem advec1Dispersion_re_nonneg {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) {k : ℂ} (hk : 0 ≤ k.im) : 0 ≤
  (advec1Dispersion c h k).re := by
  rw [← re_add_im k, advec1Dispersion_re_eq]; exact mul_nonneg (div_nonneg hc hh.le) (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le).trans ((mul_one _).trans_le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hh.le)))))
/-- Boundedness `‖exp (-W(k) * τ)‖ ≤ 1` on `{Im k ≥ 0}` for `0 ≤ c`, `0 < h`, `0 ≤ τ`. -/
theorem norm_exp_neg_advec1Dispersion_mul_le {c h τ : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hτ : 0 ≤ τ) {k :
  ℂ} (hk : 0 ≤ k.im) : ‖exp (-advec1Dispersion c h k * (τ : ℂ))‖ ≤ 1 := by
  rw [norm_exp, re_mul_ofReal, neg_re]; exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (advec1Dispersion_re_nonneg hc hh hk)) hτ)

/-! ### 2. Semidiscrete ODE System, Local Relation, and Global Relation -/
/-- Forward semidiscretization solution predicate for `q_t = c q_x` on `[0, N] × [0, T]`. -/
def IsAdvec1ForwardSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) :
  Prop := (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ) * (q (n
  + 1) t - q n t) / (h : ℂ)) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n 0 = phi n) ∧ (∀ t ∈ uIcc (0
  : ℝ) T, q ((N : ℤ) + 1) t = v₀ t)
/-- Definitional equivalence for `IsAdvec1ForwardSol`. -/
theorem isAdvec1ForwardSol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ)
  : IsAdvec1ForwardSol c h N phi v₀ T q ↔ (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ uIcc (0 : ℝ) T,
  HasDerivAt (q n) ((c : ℂ) * (q (n + 1) t - q n t) / (h : ℂ)) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ) (N :
  ℤ), q n 0 = phi n) ∧ (∀ t ∈ uIcc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) := Iff.rfl
/-- Any node `q n` (`n ∈ [0, N]`) of an `IsAdvec1ForwardSol` is continuous on `uIcc 0 T`. -/
theorem IsAdvec1ForwardSol.continuousOn_node {c h : ℝ} {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {T : ℝ} {q
  : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c h N phi v₀ T q) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N :
  ℤ)) : ContinuousOn (q n) (uIcc (0 : ℝ) T) := fun t ht ↦ (hq.1 n hn t
  ht).continuousAt.continuousWithinAt
/-- Local divergence relation `∂_t (e^{-iknh} e^{Wt} q_n) = (c/h) Δ(e^{-ik(n-1)h} e^{Wt} q_n)`. -/
theorem localRelation_advec1Forward {c h : ℝ} (hh : h ≠ 0) (k : ℂ) {n : ℤ} {q : ℤ → ℝ → ℂ} {τ : ℝ}
  (hq : HasDerivAt (q n) ((c : ℂ) * (q (n + 1) τ - q n τ) / (h : ℂ)) τ) : HasDerivAt (fun t : ℝ ↦
  exp (-I * k * (n : ℂ) * (h : ℂ)) * exp (advec1Dispersion c h k * (t : ℂ)) * q n t) (exp
  (advec1Dispersion c h k * (τ : ℂ)) * shiftOp (fun m ↦ ((c : ℂ) / (h : ℂ)) * exp (-I * k * ((m - 1
  : ℤ) : ℂ) * (h : ℂ)) * q m τ) n) τ := by
  refine hasDerivAt_exp_mul_shift hq ?_; have hh' := ofReal_ne_zero.mpr hh; rw [shiftOp_apply,
    show ((n + 1 - 1 : ℤ) : ℂ) = (n : ℂ) by norm_num, show -I * k * ((n - 1 : ℤ) : ℂ) * (h : ℂ) =
    -I * k * (n : ℂ) * (h : ℂ) + I * k * (h : ℂ) by push_cast; ring, exp_add,
    advec1Dispersion_apply]; field_simp [hh']; ring
/-- Global relation for forward advection on `[0, L]` with `h = meshStep L N`. -/
theorem globalRelation_advec1Forward {c L : ℝ} (hL : L ≠ 0) {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {T :
  ℝ} {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c (meshStep L N) N phi v₀ T q) (hv₀ :
  IntervalIntegrable v₀ volume 0 T) (k : ℂ) : exp (advec1Dispersion c (meshStep L N) k * (T : ℂ)) *
  sdFourier (meshStep L N) 0 (N : ℤ) (fun n ↦ q n T) k - sdFourier (meshStep L N) 0 (N : ℤ) phi k -
  (c : ℂ) * (-exp (I * k * (meshStep L N : ℂ)) * leftTimeTransform 0 q (advec1Dispersion c (meshStep
  L N) k) T + exp (-I * k * ((L : ℂ) - (meshStep L N : ℂ))) * timeTransform v₀ (advec1Dispersion c
  (meshStep L N) k) 0 T) = 0 := by
  let h := meshStep L N; let W := advec1Dispersion c h k
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_ne_zero hL N)
  let B (τ : ℝ) (m : ℤ) := ((c : ℂ) / (h : ℂ)) * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) *
    q m τ
  have hgr := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 0) (b := N)
    (by omega) (fun n hn τ hτ ↦ localRelation_advec1Forward (meshStep_ne_zero hL N) k (hq.1 n hn τ
    hτ)) (fun n hn ↦ IntervalIntegrable.const_mul (let hn' := Finset.mem_Icc.mp hn; (le_or_gt n
    N).elim (fun hN ↦ (hq.continuousOn_node (Finset.mem_Icc.mpr ⟨hn'.1, hN⟩)).intervalIntegrable)
    fun _ ↦ (show n = N + 1 by omega) ▸ hv₀.congr fun t ht ↦ (hq.2.2 t (uIoc_subset_uIcc
    ht)).symm) _)
  have hN1 : (h : ℂ) * timeTransform (fun τ ↦ B τ ((N : ℤ) + 1)) W 0 T = (c : ℂ) * exp (-I * k *
      ((L : ℂ) - (h : ℂ))) * timeTransform v₀ W 0 T := by
    have h1 := intCast_add_one_mul_ofReal_meshStep L N; push_cast at h1; simp only [B,
      timeTransform_apply, ← intervalIntegral.integral_const_mul, add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [hq.2.2 τ hτ, show -I * k * ((N : ℤ)
      : ℂ) * (h : ℂ) = -I * k * ((L : ℂ) - (h : ℂ)) by linear_combination -I * k * h1]
    field_simp [hh']
  have h0 : (h : ℂ) * timeTransform (fun τ ↦ B τ 0) W 0 T = (c : ℂ) * exp (I * k * (h : ℂ)) *
      leftTimeTransform 0 q W T := by
    simp only [B, timeTransform_apply, leftTimeTransform_apply, ←
      intervalIntegral.integral_const_mul, zero_sub, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    exact intervalIntegral.integral_congr fun τ _ ↦ by field_simp [hh']
  rw [sdFourier_congr (fun n hn ↦ hq.2.1 n hn) k, mul_sub, hN1, h0] at hgr; linear_combination hgr

/-! ### 3. Elimination of `f₀` and SD-UTM Integral Solution -/
private lemma integral_exp_mul_timeTransform_swap (c h : ℝ) (m : ℤ) (T : ℝ) {v : ℝ → ℂ}
    (hv : IntervalIntegrable v volume 0 T) : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I *
    (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * timeTransform v
    (advec1Dispersion c h (k : ℂ)) 0 T = ∫ t in (0 : ℝ)..T, (∫ k : ℝ in (-(Real.pi / h))..(Real.pi /
    h), exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * ((T - t : ℝ) :
    ℂ))) * v t := by
  let a := -(Real.pi / h); let b := Real.pi / h; let W := advec1Dispersion c h
  let g (k t : ℝ) := exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * ((T - t : ℝ) : ℂ))
  have hg : Continuous (Function.uncurry g) := by dsimp [Function.uncurry, g, W]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod isCompact_uIcc).bddAbove_image hg.norm.continuousOn
  let μ₁ := volume.restrict (uIoc a b); have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have hint : IntegrableOn (Function.uncurry fun k t ↦ g k t * v t) (uIoc a b ×ˢ uIoc 0 T) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; refine Integrable.bdd_mul
      (c := M) (hv.def'.comp_snd μ₁) hg.aestronglyMeasurable (by rw [Measure.prod_restrict]; exact
      (ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)).mono fun p hp ↦ hM ⟨p,
      prod_mono uIoc_subset_uIcc uIoc_subset_uIcc hp, rfl⟩)
  trans ∫ k : ℝ in a..b, ∫ t in (0 : ℝ)..T, g k t * v t
  · refine intervalIntegral.integral_congr fun k _ ↦ ?_; rw [timeTransform_apply, ←
      intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g, W]; linear_combination exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * v t *
      (by rw [← exp_add]; congr 1; push_cast; ring : exp (-W (k : ℂ) * (T : ℂ)) * exp (W (k : ℂ) *
      (t : ℂ)) = exp (-W (k : ℂ) * ((T - t : ℝ) : ℂ)))
  rw [intervalIntegral_intervalIntegral_swap hint]
  exact intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_mul_const (v t) _
/-- Pre-elimination integral representation of `q_n(T)` with `f₀` and `g₀` separated. -/
theorem sdInvFourier_eq_soln1_advec1Forward {c L : ℝ} (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ →
  ℂ} {T : ℝ} {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c (meshStep L N) N phi v₀ T q) (hv₀ :
  IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ (N : ℤ)) : q n T = (2 *
  (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / meshStep L N))..(Real.pi / meshStep L N), exp (I * (k
  : ℂ) * (n : ℂ) * (meshStep L N : ℂ)) * exp (-advec1Dispersion c (meshStep L N) (k : ℂ) * (T : ℂ))
  * sdFourier (meshStep L N) 0 (N : ℤ) phi (k : ℂ)) - ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in
  (-(Real.pi / meshStep L N))..(Real.pi / meshStep L N), exp (I * (k : ℂ) * ((n + 1 : ℤ) : ℂ) *
  (meshStep L N : ℂ)) * exp (-advec1Dispersion c (meshStep L N) (k : ℂ) * (T : ℂ)) *
  leftTimeTransform 0 q (advec1Dispersion c (meshStep L N) (k : ℂ)) T) + ((c : ℂ) / (2 * (Real.pi :
  ℂ))) * (∫ k : ℝ in (-(Real.pi / meshStep L N))..(Real.pi / meshStep L N), exp (I * (k : ℂ) * ((n :
  ℂ) * (meshStep L N : ℂ) - (L : ℂ) + (meshStep L N : ℂ))) * exp (-advec1Dispersion c (meshStep L N)
  (k : ℂ) * (T : ℂ)) * timeTransform v₀ (advec1Dispersion c (meshStep L N) (k : ℂ)) 0 T) := by
  let h := meshStep L N; let W := advec1Dispersion c h
  rw [(sdInvFourier_sdFourier (meshStep_pos hL N) (fun m ↦ q m T) hn0 hnN).symm, sdInvFourier_apply]
  have hW := differentiable_advec1Dispersion c h
  have hsf := (continuous_sdFourier h 0 (N : ℤ) phi).comp continuous_ofReal
  have hlt := (differentiable_leftTimeTransform_comp 0 q T hW).continuous.comp continuous_ofReal
  have htt := (differentiable_timeTransform_comp (v := v₀) (t₀ := 0) (T := T) hW).continuous.comp
    continuous_ofReal
  let E (k : ℝ) := exp (-W (k : ℂ) * (T : ℂ)); let ph (m : ℤ) (k : ℝ) := exp (I * (k : ℂ) *
    (m : ℂ) * (h : ℂ)); let f1 (k : ℝ) := ph n k * E k * sdFourier h 0 (N : ℤ) phi (k : ℂ)
  let fL (k : ℝ) := (c : ℂ) * (ph (n + 1) k * E k * leftTimeTransform 0 q (W (k : ℂ)) T)
  let fR (k : ℝ) := (c : ℂ) * (exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * E k *
    timeTransform v₀ (W (k : ℂ)) 0 T)
  have hint (k : ℝ) : ph n k * sdFourier h 0 (N : ℤ) (fun m ↦ q m T) (k : ℂ) = f1 k - fL k +
      fR k := by
    have h1 : E k * exp (W (k : ℂ) * (T : ℂ)) = 1 := by dsimp [E]; rw [← exp_add]; simp
    have hex1 : ph (n + 1) k = ph n k * exp (I * (k : ℂ) * (h : ℂ)) := by
      dsimp [ph]; rw [← exp_add]; congr 1; push_cast; ring
    have hex2 : exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) = ph n k * exp (-I *
        (k : ℂ) * ((L : ℂ) - (h : ℂ))) := by dsimp [ph]; rw [← exp_add]; congr 1; ring
    dsimp only [f1, fL, fR]; rw [hex1, hex2]; dsimp only [W, h] at h1 ⊢
    linear_combination -(ph n k * sdFourier h 0 (N : ℤ) (fun m ↦ q m T) (k : ℂ)) * h1 +
      (ph n k * E k) * (globalRelation_advec1Forward hL.ne' hq hv₀ k)
  have ⟨hf1, hfL, hfR⟩ : Continuous f1 ∧ Continuous fL ∧ Continuous fR := by
    dsimp only [f1, fL, fR, ph, E]; exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
  have h12 : IntervalIntegrable (fun k ↦ f1 k - fL k) volume (-(Real.pi / h)) (Real.pi / h) :=
    (hf1.sub hfL).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun k _ ↦ hint k, intervalIntegral.integral_add h12
    (hfR.intervalIntegrable _ _), intervalIntegral.integral_sub (hf1.intervalIntegrable _ _)
    (hfL.intervalIntegrable _ _)]
  simp only [fL, fR, intervalIntegral.integral_const_mul]; dsimp only [f1, ph, E, W]; ring
/-- Auxiliary boundary kernel `A(n, τ)` isolating the `k`-integral in the `f₀` boundary term. -/
def advec1ForwardKernelA (c h : ℝ) (n : ℤ) (τ : ℝ) : ℂ := ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ k : ℝ
  in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * exp
  (-advec1Dispersion c h (k : ℂ) * (τ : ℂ))
/-- Evaluation of `advec1ForwardKernelA`. -/
@[simp, grind =] theorem advec1ForwardKernelA_apply (c h : ℝ) (n : ℤ) (τ : ℝ) : advec1ForwardKernelA
  c h n τ = ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I *
  (k : ℂ) * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (τ : ℂ)) := rfl
private lemma integral_exp_advec1_uhp_eq_zero {h : ℝ} (hh : 0 < h) {n : ℤ} (hn : 0 ≤ n)
    {G : ℂ → ℂ} (hG_hol : Differentiable ℂ G) (hG_per : Function.Periodic G (2 * (Real.pi : ℂ) /
    (h : ℂ))) {C : ℝ} (hG_bd : ∀ k : ℂ, 0 ≤ k.im → ‖G k‖ ≤ C) : ∫ k : ℝ in (-(Real.pi / h))..
    (Real.pi / h), exp (I * (k : ℂ) * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * G (k : ℂ) = 0 := by
  let F (k : ℂ) := exp (I * k * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * G k; let α := ((n + 1 : ℤ) : ℝ) * h
  have hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)) := fun k ↦ by
    have h1 := periodic_exp_I_mul_int h (n + 1) k; dsimp only [F] at h1 ⊢; rw [h1, hG_per k]
  have hbd : ∀ᶠ R : ℝ in atTop, ∀ x ∈ Icc (-(Real.pi / h)) (Real.pi / h), ‖F ((x : ℂ) + (R : ℂ) *
      I)‖ ≤ C * Real.exp (-α * R) := (eventually_ge_atTop 0).mono fun R hR x _ ↦ by
    dsimp only [F]; rw [norm_mul, norm_exp_I_mul_add_mul_I]
    exact (mul_le_mul_of_nonneg_left (hG_bd _ (by simp [hR])) (Real.exp_pos _).le).trans_eq
      (by rw [mul_comm]; congr 2; dsimp [α]; ring)
  simpa only [F, ofReal_zero, zero_mul, add_zero] using
    intervalIntegral_eq_zero_of_periodic_differentiable_tendsto_atTop hh hper (by fun_prop) hbd
      (by simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos (by exact_mod_cast (by omega :
          0 < n + 1)) hh)))).const_mul C) 0
/-- `advec1ForwardKernelA c h n τ` vanishes for `0 ≤ c`, `0 < h`, `0 ≤ n`, `0 ≤ τ`. -/
theorem advec1ForwardKernelA_eq_zero {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) {n : ℤ} (hn : 0 ≤ n) {τ :
  ℝ} (hτ : 0 ≤ τ) : advec1ForwardKernelA c h n τ = 0 := by
  rw [advec1ForwardKernelA_apply, integral_exp_advec1_uhp_eq_zero hh hn (G := fun k ↦ exp
    (-advec1Dispersion c h k * (τ : ℂ))) (by fun_prop) (fun k ↦ by
    dsimp only; rw [periodic_advec1Dispersion c h k]) (fun k hk ↦
    norm_exp_neg_advec1Dispersion_mul_le hc hh hτ hk), mul_zero]
/-- Fubini factorization of the `f₀` boundary integral in terms of `advec1ForwardKernelA`. -/
theorem integral_exp_advec1_leftTimeTransform_eq_kernelA {c h : ℝ} {n : ℤ} {T : ℝ} {q : ℤ → ℝ → ℂ}
  (hq0 : IntervalIntegrable (q 0) volume 0 T) : ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in
  (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * exp
  (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * leftTimeTransform 0 q (advec1Dispersion c h (k : ℂ))
  T) = ∫ t in (0 : ℝ)..T, advec1ForwardKernelA c h n (T - t) * q 0 t := by
  simp only [leftTimeTransform_eq_timeTransform]
  rw [integral_exp_mul_timeTransform_swap c h (n + 1) T hq0, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [advec1ForwardKernelA_apply, mul_assoc]
/-- Direct Cauchy-deformation vanishing of the `f₀(W, T)` integral for `0 ≤ c, n, T`, `0 < h`. -/
theorem integral_exp_advec1_leftTimeTransform_eq_zero {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) {n : ℤ}
  (hn : 0 ≤ n) {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq0 : ContinuousOn (q 0) (Icc 0 T)) : ∫ k : ℝ
  in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * ((n + 1 : ℤ) : ℂ) * (h : ℂ)) * exp
  (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * leftTimeTransform 0 q (advec1Dispersion c h (k : ℂ)) T
  = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hq0.norm
  simpa only [mul_assoc] using integral_exp_advec1_uhp_eq_zero hh hn (G := fun k ↦ exp
    (-advec1Dispersion c h k * (T : ℂ)) * leftTimeTransform 0 q (advec1Dispersion c h k) T)
    (by simp only [leftTimeTransform_eq_timeTransform]; fun_prop) (fun k ↦ by
      dsimp only; rw [periodic_advec1Dispersion c h k]) fun k hk ↦ by
    simpa only [← leftTimeTransform_eq_timeTransform] using
      norm_exp_neg_mul_timeTransform_le_of_re_nonneg hT (advec1Dispersion_re_nonneg hc hh hk)
        fun t ht ↦ hM ⟨t, ht, rfl⟩
/-- SD-UTM integral solution for forward advection on `[0, L]` with `h = meshStep L N`. -/
def advec1ForwardSDUTM (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
  let h : ℝ := meshStep L N; (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
  exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) *
  sdFourier h 0 (N : ℤ) phi (k : ℂ)) + ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi /
  h))..(Real.pi / h), exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp
  (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * timeTransform v₀ (advec1Dispersion c h (k : ℂ)) 0 T)
/-- Evaluation of `advec1ForwardSDUTM`. -/
@[simp, grind =] theorem advec1ForwardSDUTM_apply (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n
  : ℤ) (T : ℝ) : advec1ForwardSDUTM c L N phi v₀ n T = let h : ℝ := meshStep L N
  (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n : ℂ) *
  (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
  ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) *
  ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) *
  timeTransform v₀ (advec1Dispersion c h (k : ℂ)) 0 T) := rfl
/-- Any `IsAdvec1ForwardSol` equals the SD-UTM integral representation `advec1ForwardSDUTM`. -/
theorem eq_advec1ForwardSDUTM {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ}
  {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c (meshStep L N) N phi v₀ T q) (hv₀
  : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : q n T =
  advec1ForwardSDUTM c L N phi v₀ n T := by
  have hn' := Finset.mem_Icc.mp hn; rw [sdInvFourier_eq_soln1_advec1Forward hL hq hv₀ hn'.1 hn'.2,
    integral_exp_advec1_leftTimeTransform_eq_zero hc (meshStep_pos hL N) hn'.1 hT (uIcc_of_le hT ▸
    hq.continuousOn_node (Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg N⟩)), mul_zero, sub_zero,
    advec1ForwardSDUTM_apply]

/-! ### 4. Exact Series Representation, Log-Gamma Formula, and ODE Verification -/
/-- Exact Fourier-exponential residue integral on `[-π / h, π / h]`. -/
theorem integral_exp_int_mul_mul_exp_exp {h : ℝ} (hh : 0 < h) (m : ℤ) (a : ℂ) : ∫ k : ℝ in
  (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (a * exp (I * (k : ℂ)
  * (h : ℂ))) = if m ≤ 0 then (2 * (Real.pi : ℂ) / (h : ℂ)) * (a ^ (-m).toNat / ((-m).toNat ! : ℂ))
  else 0 := by
  let F (ℓ : ℕ) (k : ℝ) := (a ^ ℓ / (ℓ ! : ℂ)) * exp (I * (k : ℂ) * ((m + (ℓ : ℤ) : ℤ) : ℂ) *
    (h : ℂ))
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) (μ := volume)
    (a := -(Real.pi / h)) (b := Real.pi / h) (f := fun k : ℝ ↦ exp (I * (k : ℂ) * (m : ℂ) *
    (h : ℂ)) * exp (a * exp (I * (k : ℂ) * (h : ℂ)))) (fun ℓ _ ↦ ‖a‖ ^ ℓ / (ℓ ! : ℝ))
    (fun ℓ ↦ (by fun_prop : Continuous (F ℓ)).aestronglyMeasurable) (fun ℓ ↦ ae_of_all _ fun k _ ↦
      by have h0 := norm_exp_I_mul_add_mul_I k 0 h (m + ℓ); simp_all [F])
    (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial ‖a‖) intervalIntegrable_const
    (ae_of_all _ fun k _ ↦ by
      have hs := NormedSpace.expSeries_div_hasSum_exp (a * exp (I * (k : ℂ) * (h : ℂ)))
      rw [← exp_eq_exp_ℂ] at hs; refine (hs.mul_left _).congr_fun fun ℓ ↦ ?_; dsimp only [F]
      rw [mul_pow, ← exp_nat_mul, mul_div_assoc', mul_left_comm (exp _), ← exp_add, show I *
        (k : ℂ) * (m : ℂ) * (h : ℂ) + (ℓ : ℂ) * (I * (k : ℂ) * (h : ℂ)) = I * (k : ℂ) *
        ((m + (ℓ : ℤ) : ℤ) : ℂ) * (h : ℂ) by push_cast; ring]; ring)
  have hev (ℓ : ℕ) : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), F ℓ k = if m + (ℓ : ℤ) = 0
      then (2 * (Real.pi : ℂ) / (h : ℂ)) * (a ^ ℓ / (ℓ ! : ℂ)) else 0 := by
    simp only [F, intervalIntegral.integral_const_mul, integral_exp_int_mul_eq hh]
    split_ifs <;> ring
  split_ifs with hm
  · rw [hsum.unique (hasSum_single (-m).toNat fun ℓ _ ↦ by rw [hev]; split_ifs <;> [omega; rfl]),
      hev]; split_ifs <;> [rfl; omega]
  · exact hsum.unique (hasSum_zero.congr_fun fun ℓ ↦ by rw [hev]; split_ifs <;> [omega; rfl])
/-- Termwise initial-condition integral evaluation over `[-π / h, π / h]`. -/
theorem integral_exp_sub_mul_exp_neg_advec1Dispersion {c h : ℝ} (hh : 0 < h) (n m : ℤ) (T : ℝ) : ((h
  : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * ((n
  - m : ℤ) : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ))) = if n ≤ m then exp (-(c
  : ℂ) * (T : ℂ) / (h : ℂ)) * (((c : ℂ) * (T : ℂ) / (h : ℂ)) ^ (m - n).toNat / ((m - n).toNat ! :
  ℂ)) else 0 := by
  let a : ℂ := (c : ℂ) * (T : ℂ) / (h : ℂ); have hh' := ofReal_ne_zero.mpr hh.ne'
  have hhex (k : ℝ) : exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) = exp (-a) * exp (a * exp
      (I * (k : ℂ) * (h : ℂ))) := by
    rw [advec1Dispersion_apply, ← exp_add]; congr 1; dsimp [a]; field_simp [hh']; ring
  simp_rw [hhex, mul_left_comm _ (exp (-a)), intervalIntegral.integral_const_mul,
    integral_exp_int_mul_mul_exp_exp hh (n - m) a]; split_ifs <;> try omega
  · rw [show (-(n - m)).toNat = (m - n).toNat by omega]; dsimp [a]
    field_simp [hh', ofReal_ne_zero.mpr Real.pi_ne_zero]
  · simp
/-- Initial-condition SD-UTM integral collapsed to the truncated Taylor/Poisson sum. -/
theorem advec1ForwardSDUTM_ic_eq_sum {c h : ℝ} (hh : 0 < h) {N : ℕ} (phi : ℤ → ℂ) {n : ℤ} (hn0 : 0 ≤
  n) (hnN : n ≤ (N : ℤ)) (T : ℝ) : (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi /
  h), exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) *
  sdFourier h 0 (N : ℤ) phi (k : ℂ)) = exp (-(c : ℂ) * (T : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N
  : ℤ) - n).toNat + 1), (((c : ℂ) * (T : ℂ) / (h : ℂ)) ^ m / (m ! : ℂ)) * phi (n + (m : ℤ)) := by
  let G (m : ℤ) (k : ℝ) := exp (I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) *
    exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) * phi m
  have hint_eq (k : ℝ) : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ)
      * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ) = (h : ℂ) * ∑ m ∈ Finset.Icc (0 : ℤ) (N : ℤ),
      G m k := by
    rw [sdFourier_apply]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [G]; linear_combination (h : ℂ) * exp (-advec1Dispersion c h (k : ℂ) * (T : ℂ)) *
      phi m * (by rw [← exp_add]; congr 1; push_cast; ring : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ))
      * exp (-I * (k : ℂ) * (m : ℂ) * (h : ℂ)) = exp (I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)))
  rw [intervalIntegral.integral_congr fun k _ ↦ hint_eq k, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ ↦ Continuous.intervalIntegrable
    (by dsimp [G]; fun_prop) _ _), ← mul_assoc, ← div_eq_inv_mul, Finset.mul_sum]
  simp_rw [G, intervalIntegral.integral_mul_const, ← mul_assoc,
    integral_exp_sub_mul_exp_neg_advec1Dispersion hh n _ T, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ (m - n).toNat) ?_ ?_ (fun j hj ↦ ⟨n + j, ?_, ?_⟩)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hm; rw [show n +
      ((m - n).toNat : ℤ) = m by omega]; ring) <;>
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at * <;> omega
/-- Right-boundary SD-UTM integral collapsed via Fubini to the convolution integral. -/
theorem advec1ForwardSDUTM_bc_eq_integral {c L : ℝ} (hL : 0 < L) {N : ℕ} {v₀ : ℝ → ℂ} {T : ℝ} (hv₀ :
  IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hnN : n ≤ (N : ℤ)) : ((c : ℂ) / (2 * (Real.pi : ℂ))) *
  (∫ k : ℝ in (-(Real.pi / meshStep L N))..(Real.pi / meshStep L N), exp (I * (k : ℂ) * ((n : ℂ) *
  (meshStep L N : ℂ) - (L : ℂ) + (meshStep L N : ℂ))) * exp (-advec1Dispersion c (meshStep L N) (k :
  ℂ) * (T : ℂ)) * timeTransform v₀ (advec1Dispersion c (meshStep L N) (k : ℂ)) 0 T) = ((c : ℂ) /
  (meshStep L N : ℂ)) * (∫ t in (0 : ℝ)..T, exp (-(c : ℂ) * ((T - t : ℝ) : ℂ) / (meshStep L N : ℂ))
  * (((c : ℂ) * ((T - t : ℝ) : ℂ) / (meshStep L N : ℂ)) ^ ((N : ℤ) - n).toNat / (((N : ℤ) - n).toNat
  ! : ℂ)) * v₀ t) := by
  let h := meshStep L N; have hh := meshStep_pos hL N; have hh' : (h : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hh.ne'; have h1 := intCast_add_one_mul_ofReal_meshStep L N; push_cast at h1
  rw [show meshStep L N = h from rfl]; simp_rw [show ∀ k : ℝ, I * (k : ℂ) * ((n : ℂ) * (h : ℂ) -
    (L : ℂ) + (h : ℂ)) = I * (k : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ) from fun k ↦ by
      push_cast; linear_combination I * (k : ℂ) * h1]
  rw [integral_exp_mul_timeTransform_swap c h (n - (N : ℤ)) T hv₀, ←
    intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [show (c : ℂ) / (2 * (Real.pi : ℂ)) = ((c : ℂ) / (h : ℂ)) * ((h : ℂ) / (2 * (Real.pi : ℂ)))
      by (field_simp [hh']), mul_assoc, ← mul_assoc ((h : ℂ) / _),
      integral_exp_sub_mul_exp_neg_advec1Dispersion (c := c) hh n (N : ℤ) (T - t),
      ite_eq_left_iff.mpr fun h' ↦ absurd hnN h']
/-- Closed-form series-and-convolution representation for forward advection. -/
def advec1ForwardSeries (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ := exp (-(c
  : ℂ) * (T : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1), (((c : ℂ) * (T : ℂ) / (h
  : ℂ)) ^ m / (m ! : ℂ)) * phi (n + (m : ℤ)) + ((c : ℂ) / (h : ℂ)) * (∫ t in (0 : ℝ)..T, exp (-(c :
  ℂ) * ((T - t : ℝ) : ℂ) / (h : ℂ)) * (((c : ℂ) * ((T - t : ℝ) : ℂ) / (h : ℂ)) ^ ((N : ℤ) - n).toNat
  / (((N : ℤ) - n).toNat ! : ℂ)) * v₀ t)
/-- Evaluation of `advec1ForwardSeries`. -/
@[simp, grind =] theorem advec1ForwardSeries_apply (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n :
  ℤ) (T : ℝ) : advec1ForwardSeries c h N phi v₀ n T = exp (-(c : ℂ) * (T : ℂ) / (h : ℂ)) * ∑ m ∈
  Finset.range (((N : ℤ) - n).toNat + 1), (((c : ℂ) * (T : ℂ) / (h : ℂ)) ^ m / (m ! : ℂ)) * phi (n +
  (m : ℤ)) + ((c : ℂ) / (h : ℂ)) * (∫ t in (0 : ℝ)..T, exp (-(c : ℂ) * ((T - t : ℝ) : ℂ) / (h : ℂ))
  * (((c : ℂ) * ((T - t : ℝ) : ℂ) / (h : ℂ)) ^ ((N : ℤ) - n).toNat / (((N : ℤ) - n).toNat ! : ℂ)) *
  v₀ t) := rfl
/-- Log-Gamma stabilized representation of the exact forward-advection series solution. -/
def advec1ForwardLogGamma (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ := ∑ m ∈
  Finset.range (((N : ℤ) - n).toNat + 1), (Real.exp ((m : ℝ) * Real.log (c * T / h) - Real.log
  (Real.Gamma ((m : ℝ) + 1)) - c * T / h) : ℂ) * phi (n + (m : ℤ)) + (c : ℂ) * (∫ t in (0 : ℝ)..T,
  (Real.exp ((((N : ℤ) - n).toNat : ℝ) * Real.log (c * (T - t) / h) - Real.log (Real.Gamma ((((N :
  ℤ) - n).toNat : ℝ) + 1)) - c * (T - t) / h - Real.log h) : ℂ) * v₀ t)
/-- Evaluation of `advec1ForwardLogGamma`. -/
@[simp, grind =] theorem advec1ForwardLogGamma_apply (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n
  : ℤ) (T : ℝ) : advec1ForwardLogGamma c h N phi v₀ n T = ∑ m ∈ Finset.range (((N : ℤ) - n).toNat +
  1), (Real.exp ((m : ℝ) * Real.log (c * T / h) - Real.log (Real.Gamma ((m : ℝ) + 1)) - c * T / h) :
  ℂ) * phi (n + (m : ℤ)) + (c : ℂ) * (∫ t in (0 : ℝ)..T, (Real.exp ((((N : ℤ) - n).toNat : ℝ) *
  Real.log (c * (T - t) / h) - Real.log (Real.Gamma ((((N : ℤ) - n).toNat : ℝ) + 1)) - c * (T - t) /
  h - Real.log h) : ℂ) * v₀ t) := rfl
/-- Equivalence between `advec1ForwardSDUTM` and `advec1ForwardSeries` for `0 < L`, `n ∈ [0, N]`. -/
theorem advec1ForwardSDUTM_eq_series {c L : ℝ} (hL : 0 < L) {N : ℕ} (phi : ℤ → ℂ) {v₀ : ℝ → ℂ} {T :
  ℝ} (hv₀ : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
  advec1ForwardSDUTM c L N phi v₀ n T = advec1ForwardSeries c (meshStep L N) N phi v₀ n T := by
  have hn' := Finset.mem_Icc.mp hn; rw [advec1ForwardSDUTM_apply]; dsimp only
  rw [advec1ForwardSDUTM_ic_eq_sum (c := c) (meshStep_pos hL N) phi hn'.1 hn'.2 T,
    advec1ForwardSDUTM_bc_eq_integral (c := c) hL hv₀ hn'.2, advec1ForwardSeries_apply]
private lemma real_exp_log_gamma_eq (m : ℕ) {x : ℝ} (hx : 0 < x) : Real.exp ((m : ℝ) * Real.log x -
  Real.log (Real.Gamma ((m : ℝ) + 1)) - x) = Real.exp (-x) * (x ^ m / (m ! : ℝ)) := by
  rw [(by simpa only [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m :
    Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ)), sub_sub, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log hx, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < m !), Real.exp_neg]
  ring
/-- Equivalence between `advec1ForwardSeries` and `advec1ForwardLogGamma` for `0 < c, h, T`. -/
theorem advec1ForwardSeries_eq_logGamma {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (N : ℕ) (phi : ℤ → ℂ)
  (v₀ : ℝ → ℂ) (n : ℤ) {T : ℝ} (hT : 0 < T) : advec1ForwardSeries c h N phi v₀ n T =
  advec1ForwardLogGamma c h N phi v₀ n T := by
  rw [advec1ForwardSeries_apply, advec1ForwardLogGamma_apply, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [real_exp_log_gamma_eq m (div_pos (mul_pos hc hT)
      hh)]; push_cast; simp only [neg_div, neg_mul]; ring
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hae : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
    refine intervalIntegral.integral_congr_ae ?_; filter_upwards [hae] with t htne htmem
    rw [uIoc_of_le hT.le] at htmem; rw [Real.exp_sub, real_exp_log_gamma_eq _ (div_pos (mul_pos
      hc (sub_pos.mpr (lt_of_le_of_ne htmem.2 htne))) hh), Real.exp_log hh]
    push_cast; simp only [neg_div, neg_mul]; ring
/-- Any `IsAdvec1ForwardSol` evaluates to `advec1ForwardSeries`. -/
theorem eq_advec1ForwardSeries {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ →
  ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c (meshStep L N) N phi v₀ T q)
  (hv₀ : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : q n T =
  advec1ForwardSeries c (meshStep L N) N phi v₀ n T := (eq_advec1ForwardSDUTM hc hL hT hq hv₀
  hn).trans (advec1ForwardSDUTM_eq_series hL phi hv₀ hn)
/-- Any `IsAdvec1ForwardSol` evaluates to `advec1ForwardLogGamma` for `0 < c`, `0 < L`, `0 < T`. -/
theorem eq_advec1ForwardLogGamma {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ →
  ℂ} {T : ℝ} (hT : 0 < T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c (meshStep L N) N phi v₀ T q)
  (hv₀ : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : q n T =
  advec1ForwardLogGamma c (meshStep L N) N phi v₀ n T := (eq_advec1ForwardSeries hc.le hL hT.le hq
  hv₀ hn).trans (advec1ForwardSeries_eq_logGamma hc (meshStep_pos hL N) N phi v₀ n hT)
/-- Piecewise global extension of `advec1ForwardSeries` encoding the right boundary value `v₀`. -/
def advec1ForwardSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ := if n ≤ (N :
  ℤ) then advec1ForwardSeries c h N phi v₀ n t else v₀ t
/-- Evaluation of `advec1ForwardSol`. -/
@[simp, grind =] theorem advec1ForwardSol_apply (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ)
  (t : ℝ) : advec1ForwardSol c h N phi v₀ n t = if n ≤ (N : ℤ) then advec1ForwardSeries c h N phi v₀
  n t else v₀ t := rfl
private def advec1Poly (α : ℂ) (N : ℕ) (phi : ℤ → ℂ) (n : ℤ) (s : ℝ) : ℂ := ∑ m ∈ Finset.range (((N
  : ℤ) - n).toNat + 1), ((α * (s : ℂ)) ^ m / (m ! : ℂ)) * phi (n + (m : ℤ))
private def advec1KernelJ (α : ℂ) (v₀ : ℝ → ℂ) (k : ℕ) (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..s, exp (α * (t
  : ℂ)) * ((s - t : ℝ) : ℂ) ^ k * v₀ t
private lemma hasDerivAt_advec1Forward_poly (α : ℂ) (N : ℕ) (phi : ℤ → ℂ) {n : ℤ} (hn : n ≤ (N : ℤ))
    (τ : ℝ) : HasDerivAt (advec1Poly α N phi n) (if n = (N : ℤ) then 0 else α * advec1Poly α N phi
    (n + 1) τ) τ := by
  have hg : ∀ m : ℕ, HasDerivAt (fun t : ℝ ↦ ((α * (t : ℂ)) ^ m / (m ! : ℂ)) * phi (n + (m : ℤ)))
      (if m = 0 then 0 else α * (((α * (τ : ℂ)) ^ (m - 1) / ((m - 1)! : ℂ)) * phi (n + 1 +
      ((m - 1 : ℕ) : ℤ)))) τ
    | 0 => by simpa using hasDerivAt_const τ (phi n)
    | j + 1 => by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; refine (((((hasDerivAt_pow (j +
        1) (α * (τ : ℂ))).comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_mul α)).div_const ((j + 1)! :
        ℂ)).mul_const (phi (n + ((j + 1 : ℕ) : ℤ)))).comp_ofReal).congr_deriv ?_
      simp only [Nat.add_sub_cancel, mul_one]; rw [Nat.factorial_succ, Nat.cast_mul, show n +
        ((j + 1 : ℕ) : ℤ) = n + 1 + (j : ℤ) by omega]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)]
  dsimp only [advec1Poly]; refine (HasDerivAt.fun_sum fun m _ ↦ hg m).congr_deriv ?_
  if hlt : n = (N : ℤ) then simp [hlt] else
    rw [show ((N : ℤ) - n).toNat = ((N : ℤ) - (n + 1)).toNat + 1 by omega, Finset.sum_range_succ']
    simp only [hlt, ↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.mul_sum]
private lemma hasDerivAt_advec1Forward_kernelJ (α : ℂ) {v₀ : ℝ → ℂ} (hv₀ : Continuous v₀) (k : ℕ)
    (τ : ℝ) : HasDerivAt (advec1KernelJ α v₀ k) (if k = 0 then exp (α * (τ : ℂ)) * v₀ τ else
    (k : ℂ) * advec1KernelJ α v₀ (k - 1) τ) τ := by
  let J₀ (r : ℕ) (s : ℝ) := ∫ t in (0 : ℝ)..s, exp (α * (t : ℂ)) * (-(t : ℂ)) ^ r * v₀ t
  have hJ (m : ℕ) : HasDerivAt (J₀ m) (exp (α * (τ : ℂ)) * (-(τ : ℂ)) ^ m * v₀ τ) τ :=
    let hc : Continuous fun t : ℝ ↦ exp (α * (t : ℂ)) * (-(t : ℂ)) ^ m * v₀ t := by fun_prop
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hbin (m : ℕ) (s : ℝ) : advec1KernelJ α v₀ m s = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ)
      * (s : ℂ) ^ j * J₀ (m - j) s := by
    rw [advec1KernelJ, Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _
      _).symm, ← intervalIntegral.integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable
      (by fun_prop) 0 s]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [ofReal_sub, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [funext (hbin k)]; refine (HasDerivAt.fun_sum fun j _ ↦ (((hasDerivAt_pow j (τ :
    ℂ)).comp_ofReal.const_mul (k.choose j : ℂ)).fun_mul (hJ (k - j)))).congr_deriv ?_
  have hsum0 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (τ : ℂ) ^ j * (exp (α * (τ : ℂ)) *
      (-(τ : ℂ)) ^ (k - j) * v₀ τ) = (exp (α * (τ : ℂ)) * v₀ τ) * ((τ : ℂ) + (-(τ : ℂ))) ^ k := by
    rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_add_distrib, hsum0, add_neg_cancel]; rcases k with _ | k'
  · simp [Finset.range_one]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero k'),
      mul_zero, add_zero]; rw [Finset.sum_range_succ', hbin k' τ, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hch : ((k' + 1).choose (j + 1) : ℂ) *
      ((j + 1 : ℕ) : ℂ) = ((k' + 1 : ℕ) : ℂ) * (k'.choose j : ℂ) := mod_cast
      (Nat.add_one_mul_choose_eq k' j).symm
    linear_combination (J₀ (k' - j) τ * (τ : ℂ) ^ j) * hch
private lemma advec1ForwardSeries_eq_exp_mul (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ)
    (n : ℤ) (s : ℝ) : let α : ℂ := (c : ℂ) / (h : ℂ); let k : ℕ := ((N : ℤ) - n).toNat
    advec1ForwardSeries c h N phi v₀ n s = exp (-α * (s : ℂ)) *
      (advec1Poly α N phi n s + (α ^ (k + 1) / (k ! : ℂ)) * advec1KernelJ α v₀ k s) := by
  intro α k; rw [advec1ForwardSeries_apply, mul_add, advec1Poly, advec1KernelJ]; congr 1
  · dsimp only [α]; congr 1 <;> [ring_nf; exact Finset.sum_congr rfl fun m _ ↦ by ring_nf]
  · simp only [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr
      fun t _ ↦ ?_; dsimp only [α]; rw [show (c : ℂ) * ((s - t : ℝ) : ℂ) / (h : ℂ) = ((c : ℂ) /
      (h : ℂ)) * ((s - t : ℝ) : ℂ) by ring, mul_pow, show -(c : ℂ) * ((s - t : ℝ) : ℂ) / (h : ℂ)
      = -((c : ℂ) / (h : ℂ)) * (s : ℂ) + ((c : ℂ) / (h : ℂ)) * (t : ℂ) by push_cast; ring,
      exp_add]; ring
/-- Direct verification that `advec1ForwardSol` solves `IsAdvec1ForwardSol` when `Continuous v₀`. -/
theorem isAdvec1ForwardSol_advec1ForwardSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) {v₀ : ℝ → ℂ} (hv₀ :
  Continuous v₀) (T : ℝ) : IsAdvec1ForwardSol c h N phi v₀ T (advec1ForwardSol c h N phi v₀) := by
  let q := advec1ForwardSol c h N phi v₀
  have hle {m : ℤ} (hm : m ≤ (N : ℤ)) (s : ℝ) : q m s = advec1ForwardSeries c h N phi v₀ m s := by
    simp only [q, advec1ForwardSol_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hm h']
  refine ⟨fun n hn τ _ ↦ ?_, fun n hn ↦ ?_, fun t _ ↦ by simp⟩
  · have hn' := Finset.mem_Icc.mp hn; let α := (c : ℂ) / (h : ℂ); let k := ((N : ℤ) - n).toNat
    have hcan : exp (-α * (τ : ℂ)) * exp (α * (τ : ℂ)) = 1 := by rw [← exp_add]; simp
    have hPQ : HasDerivAt (fun t : ℝ ↦ advec1Poly α N phi n t + (α ^ (k + 1) / (k ! : ℂ)) *
        advec1KernelJ α v₀ k t) (α * exp (α * (τ : ℂ)) * q (n + 1) τ) τ := by
      refine ((hasDerivAt_advec1Forward_poly α N phi hn'.2 τ).fun_add
        ((hasDerivAt_advec1Forward_kernelJ α hv₀ k τ).const_mul _)).congr_deriv ?_
      rcases eq_or_lt_of_le hn'.2 with rfl | hlt
      · simp [q, show k = 0 by dsimp only [k]; omega]; ring
      · let m := ((N : ℤ) - (n + 1)).toNat; have hkm : k = m + 1 := by dsimp [k, m]; omega
        simp only [hlt.ne, ↓reduceIte]; rw [hkm, Nat.add_sub_cancel, hle (by omega) τ,
          advec1ForwardSeries_eq_exp_mul c h N phi v₀ (n + 1) τ]; simp only [Nat.succ_ne_zero,
          ↓reduceIte]; dsimp only [α] at hcan ⊢; rw [← mul_assoc _ (exp (-((c : ℂ) / (h : ℂ)) *
          (τ : ℂ))), mul_assoc ((c : ℂ) / (h : ℂ)) (exp _), mul_comm (exp (((c : ℂ) / (h : ℂ)) *
          (τ : ℂ))), hcan, mul_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]; dsimp only [m]
    have hexp : HasDerivAt (fun t : ℝ ↦ exp (-α * (t : ℂ))) (exp (-α * (τ : ℂ)) * (-α)) τ :=
      by simpa using (((hasDerivAt_id (τ : ℂ)).const_mul (-α)).cexp).comp_ofReal
    change HasDerivAt (q n) ((c : ℂ) * (q (n + 1) τ - q n τ) / (h : ℂ)) τ
    rw [show q n = fun t : ℝ ↦ exp (-α * (t : ℂ)) * (advec1Poly α N phi n t + (α ^ (k + 1) /
      (k ! : ℂ)) * advec1KernelJ α v₀ k t) from funext fun s ↦ (hle hn'.2 s).trans
      (advec1ForwardSeries_eq_exp_mul ..)]
    exact (hexp.fun_mul hPQ).congr_deriv (by linear_combination (α * q (n + 1) τ) * hcan)
  · change q n 0 = phi n; rw [hle (Finset.mem_Icc.mp hn).2 0, advec1ForwardSeries_apply]
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, ofReal_zero, zero_div,
      exp_zero, one_mul]; exact (Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr
      (Nat.succ_pos _)) fun m _ hm0 ↦ by simp [zero_pow hm0]).trans (by simp)
/-- Uniqueness of `IsAdvec1ForwardSol` on `[0, T]` via `eq_of_hasDerivAt_linear_ode`. -/
theorem eq_of_isAdvec1ForwardSol {c h : ℝ} {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
  {q₁ q₂ : ℤ → ℝ → ℂ} (hq₁ : IsAdvec1ForwardSol c h N phi v₀ T q₁) (hq₂ : IsAdvec1ForwardSol c h N
  phi v₀ T q₂) : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, q₁ n t = q₂ n t := by
  let α := (c : ℂ) / (h : ℂ); let A (i j : Fin (N + 1)) := (if (j : ℕ) = (i : ℕ) + 1 then α else
    0) - (if j = i then α else 0)
  let b (i : Fin (N + 1)) (t : ℝ) := if (i : ℕ) = N then α * v₀ t else 0
  have hmem (i : Fin (N + 1)) : (i : ℤ) ∈ Finset.Icc (0 : ℤ) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp i.isLt⟩
  have heq (q : ℤ → ℝ → ℂ) (hq : IsAdvec1ForwardSol c h N phi v₀ T q) (i : Fin (N + 1)) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) T) : HasDerivAt (fun τ ↦ q (i : ℤ) τ) ((∑ j : Fin (N + 1), A i j *
      q (j : ℤ) t) + b i t) t := by
    convert hq.1 (i : ℤ) (hmem i) t (uIcc_of_le hT ▸ ht) using 1; simp only [A, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hiN : (i : ℕ) = N
    · rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr (by omega)), zero_sub]
      simp [b, hiN, (hq.2.2 t (uIcc_of_le hT ▸ ht)).symm, show (N : ℤ) + 1 = (i : ℤ) + 1 by omega,
        α]; ring
    · rw [Finset.sum_eq_single_of_mem ⟨(i : ℕ) + 1, by omega⟩ (Finset.mem_univ _) fun j _ hj ↦
        ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hj]; simp [b, hiN, α]; ring
  have huniq := eq_of_hasDerivAt_linear_ode (fun i ↦ by rw [hq₁.2.1 _ (hmem i), hq₂.2.1 _ (hmem i)])
    (heq q₁ hq₁) (heq q₂ hq₂); intro n hn t ht; have hn' := Finset.mem_Icc.mp hn
  simpa only [Int.toNat_of_nonneg hn'.1] using huniq t ht ⟨n.toNat, by omega⟩
/-- Every `IsAdvec1ForwardSol` equals `advec1ForwardSeries` on `[0, N] × [0, T]` if
`Continuous v₀`. -/
theorem eq_advec1ForwardSeries_of_isAdvec1ForwardSol {c h : ℝ} {N : ℕ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ}
  (hv₀ : Continuous v₀) {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1ForwardSol c h N phi v₀ T
  q) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : q n t =
  advec1ForwardSeries c h N phi v₀ n t := by
  have heq := eq_of_isAdvec1ForwardSol hT hq (isAdvec1ForwardSol_advec1ForwardSol c h N phi hv₀ T) n
    hn t ht; simpa only [advec1ForwardSol_apply, (Finset.mem_Icc.mp hn).2, ↓reduceIte] using heq

/-! ### 5. Continuum Limits, Classical Traveling Wave, and Modified PDE -/
/-- Continuous advection dispersion relation `W̃(k) = -I * c * k`. -/
def advec1ContDispersion (c : ℝ) (k : ℂ) : ℂ := -I * (c : ℂ) * k
/-- Evaluation of `advec1ContDispersion`. -/
@[simp, grind =] theorem advec1ContDispersion_apply (c : ℝ) (k : ℂ) : advec1ContDispersion c k = -I
  * (c : ℂ) * k := rfl
/-- Pointwise continuum limit `advec1Dispersion c h k → -I * c * k` as `h → 0` (`𝓝[≠] 0`). -/
theorem tendsto_advec1Dispersion_nhdsNE (c : ℝ) (k : ℂ) : Tendsto (fun h : ℝ ↦ advec1Dispersion c h
  k) (𝓝[≠] (0 : ℝ)) (𝓝 (advec1ContDispersion c k)) := by
  have hex : HasDerivAt (fun h : ℝ ↦ exp (I * k * (h : ℂ))) (I * k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (I * k)).cexp).comp_ofReal
  rw [show advec1ContDispersion c k = -(c : ℂ) * (I * k) by rw [advec1ContDispersion_apply]; ring]
  exact (hex.tendsto_slope_zero.const_mul (-(c : ℂ))).congr' (Eventually.mono self_mem_nhdsWithin
    fun h _ ↦ by simp [advec1Dispersion_apply, real_smul]; ring)
/-- Integration endpoints `±(π / h)` diverge to `±∞` as `h → 0⁺`. -/
theorem tendsto_pi_div_nhdsGT : Tendsto (fun h : ℝ ↦ Real.pi / h) (𝓝[>] (0 : ℝ)) atTop ∧
    Tendsto (fun h : ℝ ↦ -(Real.pi / h)) (𝓝[>] (0 : ℝ)) atBot :=
  ⟨by simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos,
   (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos)).congr
     fun _ ↦ by dsimp only [Function.comp_apply]; ring⟩
/-- Spatial phase limit `exp (I * k * (n(r) * h(r) - L + h(r))) → exp (I * k * (x - L))`. -/
theorem tendsto_exp_grid_shift {ι : Type*} {l : Filter ι} {n : ι → ℤ} {h : ι → ℝ} {L x : ℝ} (k : ℂ)
  (hn : Tendsto (fun r ↦ (n r : ℝ) * h r) l (𝓝 x)) (hh : Tendsto h l (𝓝 0)) : Tendsto (fun r ↦ exp
  (I * k * (((n r : ℝ) * h r - L + h r : ℝ) : ℂ))) l (𝓝 (exp (I * k * ((x - L : ℝ) : ℂ)))) :=
  continuous_exp.continuousAt.tendsto.comp ((continuous_ofReal.continuousAt.tendsto.comp
  (by simpa only [add_zero] using (hn.sub_const L).add hh)).const_mul (I * k))
/-- Continuum limit of the shifted boundary time transform as `h → 0` (`𝓝[≠] 0`). -/
theorem tendsto_timeTransform_shift_nhdsNE {q : ℝ → ℝ → ℂ} (hq : Continuous (Function.uncurry q)) (j
  : ℤ) (c L T : ℝ) (k : ℂ) : Tendsto (fun h : ℝ ↦ timeTransform (fun t ↦ q (L + (j : ℝ) * h) t)
  (advec1Dispersion c h k) 0 T) (𝓝[≠] (0 : ℝ)) (𝓝 (timeTransform (fun t ↦ q L t)
  (advec1ContDispersion c k) 0 T)) := by
  let l := 𝓝[≠] (0 : ℝ); let W₀ := advec1ContDispersion c k; let W := advec1Dispersion c
  have hlimW := tendsto_advec1Dispersion_nhdsNE c k
  obtain ⟨Mq, hMq⟩ := ((isCompact_Icc (a := L - 1) (b := L + 1)).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := T))).bddAbove_image hq.norm.continuousOn
  let Cw := Real.exp ((‖W₀‖ + 1) * |T|)
  let F (h t : ℝ) := exp (W h k * (t : ℂ)) * q (L + (j : ℝ) * h) t
  have hFb : ∀ᶠ h : ℝ in l, ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ‖F h t‖ ≤ Cw * Mq := by
    filter_upwards [hlimW.norm (Iic_mem_nhds (lt_add_one ‖W₀‖)), ((by fun_prop : Continuous fun h :
      ℝ ↦ |(j : ℝ) * h|).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      (Iic_mem_nhds one_pos)] with h hWb hjbd
    obtain ⟨_, _⟩ := abs_le.mp (mem_Iic.mp hjbd); refine ae_of_all _ fun t ht ↦ ?_
    have hcc := uIoc_subset_uIcc ht
    have hta : |t| ≤ |T| := abs_le.mpr (by
      rcases mem_uIcc.mp hcc with _ | _ <;> constructor <;> linarith [neg_abs_le T, le_abs_self T])
    simpa only [F, norm_mul, norm_exp, Function.uncurry_apply_pair] using mul_le_mul
      (Real.exp_le_exp.mpr ((re_le_norm _).trans (by
        simpa only [norm_mul, norm_real, Real.norm_eq_abs] using
          mul_le_mul (mem_Iic.mp hWb) hta (abs_nonneg _) (by positivity))))
      (hMq ⟨(L + (j : ℝ) * h, t), ⟨⟨by linarith, by linarith⟩, hcc⟩, rfl⟩)
      (norm_nonneg _) (Real.exp_pos _).le
  have hFl : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → Tendsto (fun h : ℝ ↦ F h t) l (𝓝 (exp (W₀ * (t : ℂ)) *
      q L t)) := ae_of_all _ fun t _ ↦ (continuous_exp.continuousAt.tendsto.comp
    (hlimW.mul_const (t : ℂ))).mul (by simpa [Function.comp_def] using ((hq.comp (by fun_prop :
      Continuous fun h : ℝ ↦ (L + (j : ℝ) * h, t))).tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa only [F, W, timeTransform_apply] using
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ ↦ Cw * Mq)
    (Eventually.of_forall fun h ↦ (Continuous.mul (by fun_prop) (hq.comp (continuous_const.prodMk
    continuous_id))).aestronglyMeasurable) hFb intervalIntegrable_const hFl
/-- Mesh-refinement limit `g_j(W(h), T) → G₀(W̃, T)` as `N → ∞` with `h = meshStep L N`. -/
theorem tendsto_rightTimeTransform_meshStep {q : ℝ → ℝ → ℂ} (hq : Continuous (Function.uncurry q))
  (j : ℤ) (c : ℝ) {L : ℝ} (hL : L ≠ 0) (T : ℝ) (k : ℂ) : Tendsto (fun N : ℕ ↦ rightTimeTransform N j
  (fun n t ↦ q ((n : ℝ) * meshStep L N) t) (advec1Dispersion c (meshStep L N) k) T) atTop (𝓝
  (timeTransform (fun t ↦ q L t) (advec1ContDispersion c k) 0 T)) := by
  have hh_lim : Tendsto (fun N : ℕ ↦ meshStep L N) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [Function.comp_apply, meshStep_apply, div_eq_mul_inv,
      mul_zero] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).const_mul L,
      Eventually.of_forall fun N ↦ meshStep_ne_zero hL N⟩
  refine ((tendsto_timeTransform_shift_nhdsNE hq j c L T k).comp hh_lim).congr fun N ↦ ?_
  simp only [Function.comp_apply, rightTimeTransform_eq_timeTransform, timeTransform_apply]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [show (((N : ℤ) + 1 + j : ℤ) : ℝ) * meshStep L N = L + (j : ℝ) * meshStep L N by
      push_cast; linear_combination natCast_add_one_mul_meshStep L N]
/-- Classical continuous traveling-wave solution for `q_t = c q_x` on `(0, L)`. -/
def advec1ContWave (c L : ℝ) (phi v₀ : ℝ → ℂ) (x T : ℝ) : ℂ := if x < L - c * T then phi (x + c * T)
  else v₀ ((x - L) / c + T)
/-- Evaluation of `advec1ContWave`. -/
@[simp, grind =] theorem advec1ContWave_apply (c L : ℝ) (phi v₀ : ℝ → ℂ) (x T : ℝ) : advec1ContWave
  c L phi v₀ x T = if x < L - c * T then phi (x + c * T) else v₀ ((x - L) / c + T) := rfl
/-- Initial condition `q(x, 0) = phi(x)` for `x < L`. -/
theorem advec1ContWave_initial (c L : ℝ) (phi v₀ : ℝ → ℂ) {x : ℝ} (hx : x < L) : advec1ContWave c L
  phi v₀ x 0 = phi x := by
  simp only [advec1ContWave_apply, mul_zero, sub_zero, hx, ↓reduceIte, add_zero]
/-- Right boundary condition `q(L, T) = v₀(T)` whenever `0 ≤ c * T`. -/
theorem advec1ContWave_rightBC {c L T : ℝ} (hcT : 0 ≤ c * T) (phi v₀ : ℝ → ℂ) : advec1ContWave c L
  phi v₀ L T = v₀ T := by
  rw [advec1ContWave_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith]; simp
/-- PDE `q_t = c q_x` on the initial-data sector `x < L - c * t`. -/
theorem advec1ContWave_pde_left {c L : ℝ} {phi v₀ : ℝ → ℂ} {x t : ℝ} {phi' : ℂ} (hx : x < L - c * t)
  (hphi : HasDerivAt phi phi' (x + c * t)) : HasDerivAt (fun ξ : ℝ ↦ advec1ContWave c L phi v₀ ξ t)
  phi' x ∧ HasDerivAt (fun τ : ℝ ↦ advec1ContWave c L phi v₀ x τ) ((c : ℂ) * phi') t := by
  have h1 := hphi.scomp x (by simpa only [id_eq] using (hasDerivAt_id x).add_const (c * t))
  have h2 := hphi.scomp t (by simpa only [id_eq, mul_one] using
    ((hasDerivAt_id t).const_mul c).const_add x)
  simp only [Function.comp_def, one_smul, real_smul] at h1 h2
  exact ⟨h1.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx) fun ξ hξ ↦ by
    simp [advec1ContWave_apply, mem_Iio.mp hξ]), h2.congr_of_eventuallyEq (eventually_of_mem
    ((isOpen_lt (g := fun τ : ℝ ↦ L - c * τ) continuous_const (by fun_prop)).mem_nhds hx) fun τ
    (hτ : x < L - c * τ) ↦ by simp [advec1ContWave_apply, hτ])⟩
/-- PDE `q_t = c q_x` on the boundary-data sector `L - c * t < x`. -/
theorem advec1ContWave_pde_right {c L : ℝ} {phi v₀ : ℝ → ℂ} {x t : ℝ} {v' : ℂ} (hx : L - c * t < x)
  (hv₀ : HasDerivAt v₀ v' ((x - L) / c + t)) : HasDerivAt (fun ξ : ℝ ↦ advec1ContWave c L phi v₀ ξ
  t) (v' / (c : ℂ)) x ∧ HasDerivAt (fun τ : ℝ ↦ advec1ContWave c L phi v₀ x τ) v' t := by
  have h1 := hv₀.scomp x (by simpa only [id_eq, div_eq_mul_inv, one_mul] using
    (((hasDerivAt_id x).sub_const L).div_const c).add_const t)
  have h2 := hv₀.scomp t (by simpa only [id_eq] using (hasDerivAt_id t).const_add ((x - L) / c))
  simp only [Function.comp_def, real_smul, ofReal_inv, ← div_eq_inv_mul, one_smul] at h1 h2
  exact ⟨h1.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) fun ξ hξ ↦ by
    simp [advec1ContWave_apply, (mem_Ioi.mp hξ).not_gt, div_eq_mul_inv]),
    h2.congr_of_eventuallyEq (eventually_of_mem ((isOpen_lt (f := fun τ : ℝ ↦ L - c * τ)
    (by fun_prop) continuous_const).mem_nhds hx) fun τ (hτ : L - c * τ < x) ↦ by
    simp [advec1ContWave_apply, hτ.not_gt])⟩
/-- Second-order `O(h^2)` modified PDE truncation error relative to `c p_x + (c h / 2) p_{xx}`. -/
theorem advec1Forward_modifiedPDE_error {c x h M : ℝ} (hh : 0 < h) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p)
  (hM : ∀ y ∈ Icc x (x + h), ‖iteratedDeriv 3 p y‖ ≤ M) : ‖(c : ℂ) * (p (x + h) - p x) / (h : ℂ) -
  ((c : ℂ) * deriv p x + ((c * h / 2 : ℝ) : ℂ) * deriv (deriv p) x)‖ ≤ |c| * M / 2 * h ^ 2 := by
  have hu := uniqueDiffOn_Icc (show x < x + h by linarith)
  have hrem := taylor_mean_remainder_bound (n := 2) (a := x) (b := x + h) (x := x + h)
    hp.contDiffOn (right_mem_Icc.mpr (by linarith)) fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hp.contDiffAt.of_le le_rfl) hy]; exact hM y hy
  have hx_eq (m : ℕ) (hm : m ≤ 3) := iteratedDerivWithin_eq_iteratedDeriv hu
    (hp.contDiffAt.of_le (by exact_mod_cast hm)) (left_mem_Icc.mpr (by linarith))
  have htay : taylorWithinEval p 2 (Icc x (x + h)) x (x + h) =
      p x + (h : ℂ) * deriv p x + (2 : ℂ)⁻¹ * (h : ℂ) ^ 2 * deriv (deriv p) x := by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      add_sub_cancel_left, hx_eq 0 (by omega), hx_eq 1 (by omega), hx_eq 2 (by omega),
      iteratedDeriv_zero, iteratedDeriv_succ, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_two, mul_one,
      real_smul, ofReal_mul, ofReal_inv, ofReal_pow, ofReal_ofNat]
    push_cast; ring
  rw [htay] at hrem
  simp only [add_sub_cancel_left, Nat.factorial_two, Nat.cast_ofNat,
    show (2 : ℕ) + 1 = 3 from rfl] at hrem
  rw [show (c : ℂ) * (p (x + h) - p x) / (h : ℂ) - ((c : ℂ) * deriv p x + ((c * h / 2 : ℝ) : ℂ) *
    deriv (deriv p) x) = ((c : ℂ) / (h : ℂ)) * (p (x + h) - (p x + (h : ℂ) * deriv p x + (2 : ℂ)⁻¹
    * (h : ℂ) ^ 2 * deriv (deriv p) x)) by push_cast; field_simp [ofReal_ne_zero.mpr hh.ne']; ring]
  simp only [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hrem (div_nonneg (abs_nonneg c) hh.le)).trans_eq (by
    field_simp [hh.ne'])
end
end Papers.arxiv_2112_01631
end
