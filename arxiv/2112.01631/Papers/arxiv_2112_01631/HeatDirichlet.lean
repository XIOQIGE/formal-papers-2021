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
# Centered Semidiscrete Heat Equation with Dirichlet Boundary Conditions

Formalization of §5.1 of Cisneros–Deconinck (`arXiv:2112.01631v1`): centered semidiscrete heat
equation `q̇_n = (q_{n+1} - 2 q_n + q_{n-1}) / h^2` on `1 ≤ n ≤ N` with Dirichlet BCs
`q_0(t) = u₀(t)`, `q_{N+1}(t) = v₀(t)`, dispersion `heatDispersion`, local/global relations,
SD-UTM representation `soln_heat_centered_FI`, classical sine series `heatDirichletSeries`,
orthogonality & uniqueness, continuum sector `neg_sq_re_nonpos_iff`, modified PDE, and
`heatBenchmarkSol`. Formalized under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2112_01631
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma intCast_add_one_mul_ofReal_eq {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) :
    (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) :=
  mod_cast (by push_cast; exact hL_eq : (((N : ℤ) + 1 : ℤ) : ℝ) * h = L)
private lemma hasDerivAt_ofReal_mul (W : ℂ) (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ W * ↑τ) W t := by
  simpa using (hasDerivAt_const t W).fun_mul (ofRealCLM.hasDerivAt (x := t))
private lemma exp_neg_mul_exp (a : ℂ) : exp (-a) * exp a = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, exp_zero]

/-! ### 1. Dispersion Relation and Stability Sectors -/
section Dispersion
/-- Centered semidiscrete heat dispersion relation `W(k) = (2 - e^{ikh} - e^{-ikh}) / h^2`. -/
def heatDispersion (h : ℝ) (k : ℂ) : ℂ :=
  (2 - exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) / (h : ℂ) ^ 2
/-- Definitional formula for `heatDispersion`. -/
theorem heatDispersion_def (h : ℝ) : heatDispersion h = fun k ↦
    (2 - exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) / (h : ℂ) ^ 2 := rfl
/-- Evaluation of `heatDispersion`. -/
@[simp, grind =] theorem heatDispersion_apply (h : ℝ) (k : ℂ) : heatDispersion h k =
    (2 - exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) / (h : ℂ) ^ 2 := rfl
/-- Trigonometric form `W(k) = 2 * (1 - cos(k * h)) / h^2` (`\eqref{W_heat_centered}`). -/
theorem heatDispersion_eq_two_mul_one_sub_cos (h : ℝ) (k : ℂ) : heatDispersion h k =
    2 * (1 - cos (k * (h : ℂ))) / (h : ℂ) ^ 2 := by
  rw [heatDispersion_apply, Complex.cos, show -(k * ↑h) * I = -I * k * ↑h by ring,
    show k * ↑h * I = I * k * ↑h by ring]; ring
/-- Symmetry `W(-k) = W(k)` of the centered heat dispersion relation. -/
theorem heatDispersion_neg (h : ℝ) (k : ℂ) : heatDispersion h (-k) = heatDispersion h k := by
  simp only [heatDispersion_apply, mul_neg, neg_mul, neg_neg]; ring
/-- Periodicity of `heatDispersion h` with period `2π / h`. -/
theorem heatDispersion_periodic (h : ℝ) : Function.Periodic (heatDispersion h)
    (2 * (π : ℂ) / (h : ℂ)) := fun k ↦ by
  have h1 := periodic_exp_I_mul_int h 1 k; have h2 := periodic_exp_neg_I_mul_int h 1 k
  simp only [Int.cast_one, mul_one] at h1 h2; simp only [heatDispersion_apply, h1, h2]
/-- The centered heat dispersion relation `heatDispersion h` is entire. -/
@[fun_prop] theorem differentiable_heatDispersion (h : ℝ) :
    Differentiable ℂ (heatDispersion h) := by rw [heatDispersion_def]; fun_prop
/-- Continuity of `heatDispersion h`. -/
@[fun_prop] theorem continuous_heatDispersion (h : ℝ) : Continuous (heatDispersion h) :=
  (differentiable_heatDispersion h).continuous
/-- Real-argument formula `W(x) = 2 * (1 - cos(x * h)) / h^2` for `x : ℝ`. -/
theorem heatDispersion_ofReal_eq (h x : ℝ) : heatDispersion h (x : ℂ) =
    ((2 * (1 - Real.cos (x * h)) / h ^ 2 : ℝ) : ℂ) := by
  rw [heatDispersion_eq_two_mul_one_sub_cos, ← ofReal_mul, ← ofReal_cos]; push_cast; rfl
/-- Nonnegativity of `Re(W(x))` for real `x`. -/
theorem heatDispersion_ofReal_re_nonneg (h x : ℝ) : 0 ≤ (heatDispersion h (x : ℂ)).re := by
  rw [heatDispersion_ofReal_eq, ofReal_re]
  exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg h)
/-- Exact real part `Re(-W(x + y * I)) = 2 * (cos(x * h) * cosh(y * h) - 1) / h^2`. -/
theorem neg_heatDispersion_add_mul_I_re (h x y : ℝ) : (-heatDispersion h ((x : ℂ) + (y : ℂ) *
    I)).re = 2 * (Real.cos (x * h) * Real.cosh (y * h) - 1) / h ^ 2 := by
  have hre (s : ℝ) : (exp ((s : ℂ) * I * ((x : ℂ) + ↑y * I) * ↑h)).re = Real.exp (-s * y * h) *
      Real.cos (s * (x * h)) := by rw [show (s : ℂ) * I * ((x : ℂ) + ↑y * I) * ↑h =
      ((-s * y * h : ℝ) : ℂ) + ((s * (x * h) : ℝ) : ℂ) * I by
      push_cast; linear_combination s * y * h * I_sq, exp_re]; simp
  rw [heatDispersion_apply, neg_re, (by push_cast; rfl : (h : ℂ) ^ 2 = ((h ^ 2 : ℝ) : ℂ)),
    div_ofReal_re]; have h1 := hre 1; have h2 := hre (-1)
  simp only [ofReal_one, one_mul, neg_one_mul, ofReal_neg, Real.cos_neg, neg_neg, sub_re,
    re_ofNat] at h1 h2 ⊢; rw [h1, h2, ← neg_div, Real.cosh_eq, neg_mul]; ring
/-- Exact decay-sector characterization `Re(-W(x + y * I)) ≤ 0 ↔ cos(x * h) * cosh(y * h) ≤ 1`. -/
theorem neg_heatDispersion_re_nonpos_iff {h : ℝ} (hh : h ≠ 0) (x y : ℝ) : (-heatDispersion h
    ((x : ℂ) + (y : ℂ) * I)).re ≤ 0 ↔ Real.cos (x * h) * Real.cosh (y * h) ≤ 1 := by
  rw [neg_heatDispersion_add_mul_I_re, div_le_iff₀ (sq_pos_of_ne_zero hh), zero_mul]
  constructor <;> intro <;> linarith
/-- Any strip point with `|x| ∈ [π / (2h), π / h]` lies in `V±` for all `y : ℝ`. -/
theorem neg_heatDispersion_re_nonpos_of_abs_le {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx₁ : π / (2 * h) ≤ |x|) (hx₂ : |x| ≤ π / h) (y : ℝ) :
    (-heatDispersion h ((x : ℂ) + (y : ℂ) * I)).re ≤ 0 := by
  rw [neg_heatDispersion_re_nonpos_iff hh.ne', ← Real.cos_abs, abs_mul, abs_of_pos hh]
  have hhi := (mul_le_mul_of_nonneg_right hx₂ hh.le).trans_eq (div_mul_cancel₀ _ hh.ne')
  exact (mul_nonpos_of_nonpos_of_nonneg (Real.cos_nonpos_of_pi_div_two_le_of_le
    ((by field_simp [hh.ne'] : π / (2 * h) * h = π / 2) ▸ mul_le_mul_of_nonneg_right hx₁ hh.le)
    (by linarith [Real.pi_pos])) (Real.cosh_pos _).le).trans zero_le_one
/-- Every real wavenumber `x : ℝ` satisfies `Re(-W(x)) ≤ 0`. -/
theorem neg_heatDispersion_ofReal_re_nonpos (h x : ℝ) : (-heatDispersion h (x : ℂ)).re ≤ 0 := by
  rw [neg_re, neg_nonpos]; exact heatDispersion_ofReal_re_nonneg h x
end Dispersion

/-! ### 2. Semidiscrete Problem, Local/Global Relations, and `2 × 2` System -/
section GlobalRelation
/-- Semidiscrete centered Dirichlet heat problem on `1 ≤ n ≤ N` over `[0, T]`
(`\eqref{heat_centered}`). -/
def IsHeatDirichletSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) :
    Prop := (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((q (n + 1)
      t - 2 * q n t + q (n - 1) t) / (h : ℂ) ^ 2) t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    q n 0 = φ n) ∧ (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) T,
    q ((N : ℤ) + 1) t = v₀ t)
/-- Definitional equivalence for `IsHeatDirichletSol`. -/
theorem isHeatDirichletSol_iff (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (T : ℝ)
    (q : ℤ → ℝ → ℂ) : IsHeatDirichletSol h N φ u₀ v₀ T q ↔ (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((q (n + 1) t - 2 * q n t + q (n - 1) t) /
        (h : ℂ) ^ 2) t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
    (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) :=
  Iff.rfl
/-- Local divergence relation `\eqref{LR_heat_centered}` for the centered heat equation. -/
theorem localRelation_heatDirichlet {h : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {T : ℝ}
    {q : ℤ → ℝ → ℂ} (hq : IsHeatDirichletSol h N φ u₀ v₀ T q) (k : ℂ) {n : ℤ}
    (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : HasDerivAt (fun τ :
      ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) * exp (heatDispersion h k * ↑τ) * q n τ)
    (exp (heatDispersion h k * ↑t) * shiftOp (fun m ↦ (exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))
      * q m t - exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) t) / (h : ℂ) ^ 2) n) t := by
  refine hasDerivAt_exp_mul_shift (hq.1 n hn t ht) ?_
  have he (s : ℤ) : exp (-I * k * ↑(n + s) * ↑h) = exp (-I * k * ↑n * ↑h) * exp (-I * k * ↑s * ↑h)
      := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [shiftOp_apply, add_sub_cancel_right, heatDispersion_apply, he 1, show n - 1 = n + (-1) by
    ring, he (-1)]; simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul, neg_neg]; ring
/-- Global relation `\eqref{GR_heat_centered}` for the centered Dirichlet heat equation. -/
theorem globalRelation_heatDirichlet {h L : ℝ} {N : ℕ} (hh : h ≠ 0)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsHeatDirichletSol h N φ u₀ v₀ T q) (hu₀ : IntervalIntegrable u₀ volume
    0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T) (k : ℂ) : exp (heatDispersion h k * ↑T) *
      sdFourier h 1 (N : ℤ) (fun n ↦ q n T) k - sdFourier h 1 (N : ℤ) φ k = (exp (-I * k *
      (h : ℂ)) * timeTransform u₀ (heatDispersion h k) 0 T - leftTimeTransform 1 q (heatDispersion h
      k) T + exp (-I * k * (L : ℂ)) * (exp (I * k * (h : ℂ)) * timeTransform v₀ (heatDispersion h k)
      0 T - rightTimeTransform N (-1) q (heatDispersion h k) T)) / (h : ℂ) := by
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩; let W := heatDispersion h k
  let E (m : ℤ) := exp (-I * k * ↑m * ↑h) / (h : ℂ) ^ 2
  let B τ (m : ℤ) := (exp (-I * k * ↑(m - 1) * ↑h) * q m τ - exp (-I * k * ↑m * ↑h) *
    q (m - 1) τ) / (h : ℂ) ^ 2
  have hq_int (m : ℤ) (h0 : 0 ≤ m) (hN : m ≤ ↑N + 1) : IntervalIntegrable (q m) volume 0 T := by
    have hI {τ} (hτ : τ ∈ Ι 0 T) := Ioc_subset_Icc_self (uIoc_of_le hT ▸ hτ)
    rcases eq_or_lt_of_le h0 with rfl | _; · exact hu₀.congr fun τ hτ ↦ (hq3 τ (hI hτ)).symm
    rcases eq_or_lt_of_le hN with rfl | _; · exact hv₀.congr fun τ hτ ↦ (hq4 τ (hI hτ)).symm
    exact ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦ (hq1 m (Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩) τ hτ).continuousAt.continuousWithinAt
  have hB_eq (m : ℤ) : (fun τ ↦ B τ m) = (fun τ ↦ E (m - 1) * q m τ) +
      fun τ ↦ (-E m) * q (m - 1) τ := funext fun _ ↦ by simp only [Pi.add_apply, B, E]; ring
  have hglob := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 1)
    (b := ↑N) (q := q) (B := B) (by omega) (fun n hn τ hτ ↦ localRelation_heatDirichlet
      ⟨hq1, hq2, hq3, hq4⟩ k hn (uIcc_of_le hT ▸ hτ)) fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm; rw [hB_eq m]
    exact ((hq_int m (by omega) hm.2).const_mul _).add
      ((hq_int (m - 1) (by omega) (by omega)).const_mul _)
  have hB_tt {m : ℤ} (h1 : 1 ≤ m) (hN : m ≤ ↑N + 1) := by
    have := timeTransform_add ((hq_int m (by omega) hN).const_mul (E (m - 1)))
      ((hq_int (m - 1) (by omega) (by omega)).const_mul (-E m)) (W := W)
    rw [← hB_eq m, timeTransform_const_mul, timeTransform_const_mul] at this; exact this
  have hq_tt {m : ℤ} {v : ℝ → ℂ} (hm : ∀ τ ∈ Icc 0 T, q m τ = v τ) :
      timeTransform (q m) W 0 T = timeTransform v W 0 T :=
    intervalIntegral.integral_congr fun τ hτ ↦ by rw [hm τ (uIcc_of_le hT ▸ hτ)]
  have hB1 := hB_tt (m := 1) le_rfl (by omega); have hBN := hB_tt (m := ↑N + 1) (by omega) le_rfl
  have hL_c := intCast_add_one_mul_ofReal_eq hL_eq
  have hrt : timeTransform (q ↑N) W 0 T = rightTimeTransform N (-1) q W T := by
    rw [rightTimeTransform_eq_timeTransform, add_neg_cancel_right]
  simp only [E, sub_self, Int.cast_zero, mul_zero, zero_mul, exp_zero, Int.cast_one, mul_one,
    add_sub_cancel_right, ← leftTimeTransform_eq_timeTransform, hq_tt hq3, hq_tt hq4,
    hrt] at hB1 hBN
  rw [show -I * k * ↑((N : ℤ) + 1) * ↑h = -I * k * ↑L by rw [mul_assoc (-I * k), hL_c],
    show -I * k * ↑(N : ℤ) * ↑h = -I * k * ↑L + I * k * ↑h by rw [← hL_c]; push_cast; ring,
    Complex.exp_add] at hBN
  rw [sdFourier_congr hq2 k] at hglob; rw [hglob, hB1, hBN]
  field_simp [ofReal_ne_zero.mpr hh]; ring
/-- Algebraic solution `\eqref{heat_centered_system_solved}` of the `2 × 2` global-relation system
`\eqref{heat_centered_system}`. -/
theorem heatDirichlet_system_solve {h L : ℝ} {k W f₀ f₁ g₀ g₁ qT qTn q0 q0n : ℂ} (hh : (h : ℂ) ≠ 0)
    (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) (heq₁ : exp W * qT - q0 - (exp (-I * k * (h : ℂ)) *
      f₀ - f₁ + exp (-I * k * (L : ℂ)) * (-g₁ + exp (I * k * (h : ℂ)) * g₀)) / (h : ℂ) = 0)
    (heq₂ : exp W * qTn - q0n - (exp (I * k * (h : ℂ)) * f₀ - f₁ + exp (I * k * (L : ℂ)) *
      (-g₁ + exp (-I * k * (h : ℂ)) * g₀)) / (h : ℂ) = 0) : (exp (-I * k * (h : ℂ)) * f₀ - f₁) /
      (h : ℂ) = ((h : ℂ) * (q0n - exp (2 * I * k * (L : ℂ)) * q0 + exp (2 * I * k * (L : ℂ)) *
      exp W * qT - exp W * qTn) + 2 * I * sin (k * (h : ℂ)) * (f₀ - exp (I * k * (L : ℂ)) * g₀)) /
      ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1)) ∧ exp (-I * k * (L : ℂ)) * (-g₁ + exp (I * k *
      (h : ℂ)) * g₀) / (h : ℂ) = ((h : ℂ) * (q0 - q0n + exp W * qTn - exp W * qT) - 2 * I * sin
      (k * (h : ℂ)) * (f₀ - exp (I * k * (L : ℂ)) * g₀)) / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) -
      1)) := by
  let E := exp (2 * I * k * ↑L)
  have hmul {a b : ℂ} (heq : a - b / ↑h = 0) : b = ↑h * a := by
    field_simp [hh] at heq; linear_combination -heq
  have h1 := hmul heq₁; have h2 := hmul heq₂
  have hE : E * exp (-I * k * ↑L) = exp (I * k * ↑L) := by
    dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
  have hs : 2 * I * sin (k * ↑h) = exp (I * k * ↑h) - exp (-I * k * ↑h) := by
    rw [Complex.sin]; ring_nf; rw [I_sq]; ring
  constructor <;> apply eq_div_of_mul_eq (mul_ne_zero hh hden) <;>
    rw [← mul_assoc, div_mul_cancel₀ _ hh]
  · linear_combination (E - 1) * h1 - h2 + h1 - (-g₁ + exp (I * k * ↑h) * g₀) * hE -
      (f₀ - exp (I * k * ↑L) * g₀) * hs
  · linear_combination h2 - h1 + (-g₁ + exp (I * k * ↑h) * g₀) * hE +
      (f₀ - exp (I * k * ↑L) * g₀) * hs
/-- Off the real axis, `exp (2 * I * k * L) - 1 ≠ 0` whenever `L > 0`. -/
theorem exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : k.im ≠ 0) :
    exp (2 * I * k * (L : ℂ)) - 1 ≠ 0 := fun heq ↦ by
  have hn : ‖exp (2 * I * k * ↑L)‖ = 1 := by rw [sub_eq_zero.mp heq, norm_one]
  rw [norm_exp, show (2 * I * k * ↑L).re = -2 * k.im * L by simp [mul_re],
    Real.exp_eq_one_iff] at hn; exact (mul_eq_zero.mp (by linarith : k.im * L = 0)).elim hk hL.ne'
end GlobalRelation

/-! ### 3. Contour Deformation, Vanishing of `S(n)`, and SD-UTM Solution -/
section ContourAndUTM
private lemma exp_int_L_periodic {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) (c : ℤ) :
    Function.Periodic (fun k : ℂ ↦ exp ((c : ℂ) * I * k * ↑L)) (2 * (π : ℂ) / ↑h) := fun k ↦ by
  have hrew (ζ : ℂ) : (c : ℂ) * I * ζ * ↑L = I * ζ * ↑(c * ((N : ℤ) + 1)) * ↑h := by
    rw [← intCast_add_one_mul_ofReal_eq hL_eq]; push_cast; ring
  simpa only [hrew] using periodic_exp_I_mul_int h (c * ((N : ℤ) + 1)) k
/-- Uniform boundedness of `e^{-WT} * timeTransform v W 0 T` on `V±` (`{k | Re(-W(k)) ≤ 0}`). -/
theorem norm_exp_neg_heatDispersion_mul_timeTransform_le {h T M : ℝ} {v : ℝ → ℂ} {k : ℂ}
    (hT : 0 ≤ T) (hk : (-heatDispersion h k).re ≤ 0) (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) :
    ‖exp (-heatDispersion h k * (T : ℂ)) * timeTransform v (heatDispersion h k) 0 T‖ ≤ M * T :=
  norm_exp_neg_mul_timeTransform_le_of_re_nonneg hT (by rwa [neg_re, neg_nonpos] at hk) hv
private lemma continuous_div_exp_sub_one {L y : ℝ} (hL : 0 < L) (hy : y ≠ 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) : Continuous fun x : ℝ ↦
      G ((x : ℂ) + ↑y * I) / (exp (2 * I * ((x : ℂ) + ↑y * I) * ↑L) - 1) :=
  (hG.continuous.comp (by fun_prop)).div (by fun_prop) fun _ ↦
    exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by simpa using hy)
private def expModeDiv (h L : ℝ) (r : ℤ) (k : ℂ) : ℂ :=
  exp (I * k * ↑r * ↑h) / (exp (2 * I * k * ↑L) - 1)
private lemma integral_exp_pos_div_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : 1 ≤ r) :
    ∫ x : ℝ in -(π / h)..π / h, expModeDiv h L r ((x : ℂ) + ↑δ * I) = 0 := by
  have hhol : DifferentiableOn ℂ (expModeDiv h L r) {z : ℂ | δ ≤ z.im} :=
    (Differentiable.differentiableOn (by fun_prop)).div (Differentiable.differentiableOn
      (by fun_prop)) fun z hz ↦
      exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by linarith [show δ ≤ z.im from hz])
  refine intervalIntegral_eq_zero_of_periodic_tendsto_atTop hh (fun k ↦ by
    have h2 := exp_int_L_periodic hL_eq 2 k; simp only [Int.cast_ofNat] at h2
    simp only [expModeDiv, periodic_exp_I_mul_int h r k, h2]) (hhol.mono fun _ hz ↦
    (mem_reProdIm.mp hz).2).continuousOn (hhol.mono fun _ hz ↦ (mem_reProdIm.mp hz).2.le) ?_
    (by
      simpa [neg_mul] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hh)).const_mul 2)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).and ((Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_mul_const
      hL)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))] with R ⟨hR1, hRe⟩ x _
  have hden : (1 / 2 : ℝ) ≤ ‖exp (2 * I * ((x : ℂ) + ↑R * I) * ↑L) - 1‖ := by
    have hle := norm_sub_norm_le 1 (exp (2 * I * ((x : ℂ) + ↑R * I) * ↑L))
    rw [norm_one, norm_sub_rev, norm_exp, (by simp [mul_re] :
      (2 * I * ((x : ℂ) + ↑R * I) * ↑L).re = -2 * R * L)] at hle; dsimp at hRe; linarith
  have hnum : ‖exp (I * ((x : ℂ) + ↑R * I) * ↑r * ↑h)‖ ≤ Real.exp (-R * h) := by
    rw [norm_exp_I_mul_add_mul_I]; exact Real.exp_le_exp.mpr
      (by nlinarith [mul_pos (by linarith : (0 : ℝ) < R) hh, (by exact_mod_cast hr : (1 : ℝ) ≤ r)])
  rw [expModeDiv, norm_div]
  exact (div_le_div₀ (Real.exp_pos _).le hnum (by norm_num) hden).trans_eq (by rw [neg_mul]; ring)
private lemma integral_exp_neg_div_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : r ≤ 2 * ↑N + 1) :
    ∫ x : ℝ in -(π / h)..π / h, expModeDiv h L r ((x : ℂ) - ↑δ * I) = 0 := by
  have hrew (x : ℝ) : expModeDiv h L r ((x : ℂ) - ↑δ * I) =
      -expModeDiv h L (2 * ↑N + 2 - r) (((-x : ℝ) : ℂ) + ↑δ * I) := by
    let w : ℂ := ((-x : ℝ) : ℂ) + ↑δ * I
    rw [expModeDiv, expModeDiv, show (x : ℂ) - ↑δ * I = -w by dsimp only [w]; push_cast; ring,
      ← mul_div_mul_right _ _ (exp_ne_zero (2 * I * w * ↑L)), ← Complex.exp_add,
      show I * (-w) * ↑r * ↑h + 2 * I * w * ↑L = I * w * ↑(2 * (N : ℤ) + 2 - r) * ↑h by
        rw [← intCast_add_one_mul_ofReal_eq hL_eq]; push_cast; ring, sub_mul, one_mul,
      ← Complex.exp_add, show 2 * I * (-w) * ↑L + 2 * I * w * ↑L = 0 by ring, exp_zero,
      show (1 : ℂ) - exp (2 * I * w * ↑L) = -(exp (2 * I * w * ↑L) - 1) by ring, div_neg]
  have hcomp := intervalIntegral.integral_comp_neg (a := -(π / h)) (b := π / h)
    (fun y : ℝ ↦ expModeDiv h L (2 * ↑N + 2 - r) ((y : ℂ) + ↑δ * I))
  rw [neg_neg] at hcomp; rw [intervalIntegral.integral_congr (fun x _ ↦ hrew x),
    intervalIntegral.integral_neg, hcomp,
    integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by omega), neg_zero]
private lemma integral_heatRemainder_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ ↑N)
    (qT : ℤ → ℂ) : (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) + ↑δ * I) * ↑n * ↑h) *
      (exp (2 * I * ((x : ℂ) + ↑δ * I) * ↑L) * sdFourier h 1 ↑N qT ((x : ℂ) + ↑δ * I) -
        sdFourier h 1 ↑N qT (-((x : ℂ) + ↑δ * I))) / (exp (2 * I * ((x : ℂ) + ↑δ * I) * ↑L) - 1))
      = 0 ∧ (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) - ↑δ * I) * ↑n * ↑h) *
      (sdFourier h 1 ↑N qT (-((x : ℂ) - ↑δ * I)) - sdFourier h 1 ↑N qT ((x : ℂ) - ↑δ * I)) /
        (exp (2 * I * ((x : ℂ) - ↑δ * I) * ↑L) - 1)) = 0 := by
  have hsd_neg (k : ℂ) : sdFourier h 1 ↑N qT (-k) = ↑h * ∑ m ∈ Finset.Icc 1 N,
      exp (I * k * ↑m * ↑h) * qT m := by
    simpa [mul_neg, neg_mul, neg_neg] using sdFourier_Icc_one_natCast h N qT (-k)
  have hexp_mul (k : ℂ) (a b : ℤ) : exp (I * k * ↑a * ↑h) * exp (I * k * ↑b * ↑h) =
      exp (I * k * ↑(a + b) * ↑h) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_zero {y : ℝ} (hy : y ≠ 0) (a b : ℕ → ℤ) (ha : ∀ m ∈ Finset.Icc 1 N, ∫ x in -(π / h)..π
      / h, expModeDiv h L (a m) ((x : ℂ) + ↑y * I) = 0) (hb : ∀ m ∈ Finset.Icc 1 N, ∫ x in
      -(π / h)..π / h, expModeDiv h L (b m) ((x : ℂ) + ↑y * I) = 0) {lhs : ℝ → ℂ} (hlhs : ∀ x : ℝ,
      lhs x = ∑ m ∈ Finset.Icc 1 N, (h : ℂ) * qT ↑m * (expModeDiv h L (a m) ((x : ℂ) + ↑y * I) -
      expModeDiv h L (b m) ((x : ℂ) + ↑y * I))) : ∫ x in -(π / h)..π / h, lhs x = 0 := by
    have hc (r : ℤ) : IntervalIntegrable (fun x : ℝ ↦ expModeDiv h L r ((x : ℂ) + ↑y * I)) volume
        (-(π / h)) (π / h) := (continuous_div_exp_sub_one hL hy
      (G := fun ζ ↦ exp (I * ζ * (r : ℂ) * (h : ℂ))) (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun x _ ↦ hlhs x), intervalIntegral.integral_finsetSum
      (f := fun (m : ℕ) (x : ℝ) ↦ (h : ℂ) * qT ↑m * (expModeDiv h L (a m) ((x : ℂ) + ↑y * I) -
        expModeDiv h L (b m) ((x : ℂ) + ↑y * I))) fun m _ ↦ ((hc (a m)).sub (hc (b m))).const_mul _]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc (a m)) (hc (b m)), ha m hm, hb m hm]
  refine ⟨hsum_zero hδ.ne' (fun m ↦ n - ↑m + 2 * ↑N + 2) (fun m ↦ n + ↑m)
      (fun m hm ↦ integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega)) fun x ↦ ?_,
    hsum_zero (neg_ne_zero.mpr hδ.ne') (fun m ↦ n + ↑m) (fun m ↦ n - ↑m)
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        integral_exp_neg_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        integral_exp_neg_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega)) fun x ↦ ?_⟩
  · set k : ℂ := (x : ℂ) + ↑δ * I; rw [hsd_neg, sdFourier_Icc_one_natCast]
    simp only [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
      expModeDiv]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 : exp (I * k * ↑n * ↑h) * exp (2 * I * k * ↑L) * exp (-I * k * ↑m * ↑h) =
        exp (I * k * ↑(n - (m : ℤ) + 2 * ↑N + 2) * ↑h) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← intCast_add_one_mul_ofReal_eq hL_eq]
      congr 1; push_cast; ring
    have hexp2 := hexp_mul k n m; simp only [Int.cast_natCast] at hexp2; rw [← hexp1, ← hexp2]; ring
  · set k : ℂ := (x : ℂ) - ↑δ * I
    rw [show (x : ℂ) + ((-δ : ℝ) : ℂ) * I = k by dsimp only [k]; push_cast; ring, hsd_neg,
      sdFourier_Icc_one_natCast]
    simp only [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
      expModeDiv]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 := hexp_mul k n m
    have hexp2 : exp (I * k * ↑n * ↑h) * exp (-I * k * ↑m * ↑h) =
        exp (I * k * ↑(n - (m : ℤ)) * ↑h) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [Int.cast_natCast] at hexp1; rw [← hexp1, ← hexp2]; ring
/-- Upper-contour integrand in `\eqref{soln_heat_centered_FI}`. -/
def heatUpperIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ)
    (k : ℂ) : ℂ := exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heatDispersion h k * (T : ℂ)) *
  ((sdFourier h 1 (N : ℤ) φ (-k) - exp (2 * I * k * (L : ℂ)) * sdFourier h 1 (N : ℤ) φ k) /
      (exp (2 * I * k * (L : ℂ)) - 1) + 2 * I * sin (k * (h : ℂ)) * (timeTransform u₀
      (heatDispersion h k) 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ (heatDispersion h k) 0
      T) / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1)))
/-- Evaluation of `heatUpperIntegrand`. -/
@[simp, grind =] theorem heatUpperIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : heatUpperIntegrand h L N φ u₀ v₀ n T k = exp (I * k * (n : ℂ) *
    (h : ℂ)) * exp (-heatDispersion h k * (T : ℂ)) * ((sdFourier h 1 (N : ℤ) φ (-k) - exp (2 * I *
    k * (L : ℂ)) * sdFourier h 1 (N : ℤ) φ k) / (exp (2 * I * k * (L : ℂ)) - 1) + 2 * I * sin (k *
    (h : ℂ)) * (timeTransform u₀ (heatDispersion h k) 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀
    (heatDispersion h k) 0 T) / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1))) := rfl
/-- Lower-contour integrand in `\eqref{soln_heat_centered_FI}` (oriented left-to-right). -/
def heatLowerIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ)
    (k : ℂ) : ℂ := exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heatDispersion h k * (T : ℂ)) *
  ((sdFourier h 1 (N : ℤ) φ k - sdFourier h 1 (N : ℤ) φ (-k)) / (exp (2 * I * k * (L : ℂ)) - 1) -
    2 * I * sin (k * (h : ℂ)) * (timeTransform u₀ (heatDispersion h k) 0 T - exp (I * k * (L : ℂ)) *
      timeTransform v₀ (heatDispersion h k) 0 T) / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1)))
/-- Evaluation of `heatLowerIntegrand`. -/
@[simp, grind =] theorem heatLowerIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : heatLowerIntegrand h L N φ u₀ v₀ n T k = exp (I * k * (n : ℂ) *
    (h : ℂ)) * exp (-heatDispersion h k * (T : ℂ)) * ((sdFourier h 1 (N : ℤ) φ k - sdFourier h 1
    (N : ℤ) φ (-k)) / (exp (2 * I * k * (L : ℂ)) - 1) - 2 * I * sin (k * (h : ℂ)) * (timeTransform
    u₀ (heatDispersion h k) 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ (heatDispersion h k) 0 T)
    / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1))) := rfl
private def heatE0 (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * ↑n * ↑h) * exp (-heatDispersion h k * ↑T)
private lemma periodic_heatE0 (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) :
    heatE0 h n T (k + 2 * (π : ℂ) / ↑h) = heatE0 h n T k := by
  simp only [heatE0, periodic_exp_I_mul_int h n k, heatDispersion_periodic h k]
/-- Shifted-contour SD-UTM integral representation `\eqref{soln_heat_centered_FI}` for every
`δ > 0` (`Im k = ±δ`), after eliminating `S(n)`. -/
theorem soln_heat_centered_FI {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L) (hδ : 0 < δ)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsHeatDirichletSol h N φ u₀ v₀ T q) (hu₀ : IntervalIntegrable u₀ volume
    0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (N : ℤ)) :
    q n T = (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h, exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) *
        exp (-heatDispersion h (x : ℂ) * (T : ℂ)) * sdFourier h 1 (N : ℤ) φ (x : ℂ)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h, heatUpperIntegrand h L N φ u₀ v₀ n T
        ((x : ℂ) + (δ : ℂ) * I)) + (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heatLowerIntegrand h L N φ u₀ v₀ n T ((x : ℂ) - (δ : ℂ) * I)) := by
  have hh_c : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  let qT (m : ℤ) := q m T; let E0 := heatE0 h n T; let f0 k := E0 k * sdFourier h 1 ↑N φ k
  let Ff k := E0 k * ((exp (-I * k * ↑h) * timeTransform u₀ (heatDispersion h k) 0 T -
    timeTransform (q 1) (heatDispersion h k) 0 T) / ↑h)
  let Fg k := E0 k * (exp (-I * k * ↑L) * (exp (I * k * ↑h) * timeTransform v₀ (heatDispersion h k)
    0 T - timeTransform (q ↑N) (heatDispersion h k) 0 T) / ↑h)
  have hf0_diff : Differentiable ℂ f0 := by dsimp only [f0, E0, heatE0]; fun_prop
  have hFf_diff : Differentiable ℂ Ff := by dsimp only [Ff, E0, heatE0]; fun_prop
  have hFg_diff : Differentiable ℂ Fg := by dsimp only [Fg, E0, heatE0]; fun_prop
  have hshift_f := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have hp1 : exp (-I * (k + 2 * ↑π / ↑h) * ↑h) = exp (-I * k * ↑h) := by
      simpa using periodic_exp_neg_I_mul_int h 1 k
    dsimp only [Ff, E0]; rw [periodic_heatE0, heatDispersion_periodic h k, hp1]) hFf_diff 0 δ
  have hshift_g := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have hpL : exp (-I * (k + 2 * ↑π / ↑h) * ↑L) = exp (-I * k * ↑L) := by
      simpa using exp_int_L_periodic hL_eq (-1) k
    have hp1 : exp (I * (k + 2 * ↑π / ↑h) * ↑h) = exp (I * k * ↑h) := by
      simpa using periodic_exp_I_mul_int h 1 k
    dsimp only [Fg, E0]; rw [periodic_heatE0, heatDispersion_periodic h k, hpL, hp1])
    hFg_diff 0 (-δ)
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg, neg_mul, ← sub_eq_add_neg]
    at hshift_f hshift_g
  let N₁ k := exp (I * k * ↑n * ↑h) * (exp (2 * I * k * ↑L) * sdFourier h 1 ↑N qT k -
    sdFourier h 1 ↑N qT (-k))
  let N₂ k := exp (I * k * ↑n * ↑h) * (sdFourier h 1 ↑N qT (-k) - sdFourier h 1 ↑N qT k)
  let R₁ k := N₁ k / (exp (2 * I * k * ↑L) - 1); let R₂ k := N₂ k / (exp (2 * I * k * ↑L) - 1)
  have hrt (k : ℂ) : rightTimeTransform N (-1) q (heatDispersion h k) T =
      timeTransform (q ↑N) (heatDispersion h k) 0 T := by
    rw [rightTimeTransform_eq_timeTransform, add_neg_cancel_right]
  have hsolve {k : ℂ} (hk : k.im ≠ 0) : Ff k = heatUpperIntegrand h L N φ u₀ v₀ n T k + R₁ k ∧
      Fg k = heatLowerIntegrand h L N φ u₀ v₀ n T k + R₂ k := by
    have hden := exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL hk
    have h1 := globalRelation_heatDirichlet hh.ne' hL_eq hT hq hu₀ hv₀ k
    have h2 := globalRelation_heatDirichlet hh.ne' hL_eq hT hq hu₀ hv₀ (-k)
    rw [← neg_add_eq_sub (rightTimeTransform N (-1) q (heatDispersion h k) T)] at h1
    rw [heatDispersion_neg, show -I * (-k) * ↑h = I * k * ↑h by ring, show -I * (-k) * ↑L =
      I * k * ↑L by ring, show I * (-k) * ↑h = -I * k * ↑h by ring, ← neg_add_eq_sub
      (rightTimeTransform N (-1) q (heatDispersion h k) T)] at h2
    have hsol := heatDirichlet_system_solve hh_c hden (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
    have hR (z : ℂ) : z = exp (-heatDispersion h k * ↑T) * exp (heatDispersion h k * ↑T) * z := by
      rw [neg_mul, exp_neg_mul_exp, one_mul]
    constructor
    · rw [hR (R₁ k)]; dsimp only [Ff, E0, heatE0, R₁, N₁, qT]
      rw [← leftTimeTransform_eq_timeTransform, heatUpperIntegrand_apply, hsol.1]
      generalize exp (2 * I * k * ↑L) = E at hden ⊢; field_simp [hh_c, hden]; ring
    · rw [hR (R₂ k)]; dsimp only [Fg, E0, heatE0, R₂, N₂, qT]
      rw [← hrt k, heatLowerIntegrand_apply,
        ← neg_add_eq_sub (rightTimeTransform N (-1) q (heatDispersion h k) T), hsol.2]
      generalize exp (2 * I * k * ↑L) = E at hden ⊢; field_simp [hh_c, hden]; ring
  let kp (x : ℝ) : ℂ := ↑x + ↑δ * I; let km (x : ℝ) : ℂ := ↑x - ↑δ * I
  have hsys_pos (x : ℝ) := (hsolve (k := kp x) (by simp [kp, hδ.ne'])).1
  have hsys_neg (x : ℝ) := (hsolve (k := km x) (by simp [km, hδ.ne'])).2
  have hc_R1 := continuous_div_exp_sub_one hL hδ.ne' (G := N₁) (by dsimp only [N₁, qT]; fun_prop)
  have hc_R2 : Continuous fun x : ℝ ↦ R₂ (km x) :=
    (continuous_div_exp_sub_one hL (neg_ne_zero.mpr hδ.ne') (G := N₂) (by
      have := (differentiable_sdFourier h 1 ↑N qT).comp differentiable_neg
      dsimp only [N₂, qT]; fun_prop)).congr fun x ↦ by
        simp only [R₂, km, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hc_P1 := ((hFf_diff.continuous.comp (by dsimp only [kp]; fun_prop)).sub hc_R1).congr fun x ↦
    sub_eq_iff_eq_add.mpr (hsys_pos x)
  have hc_P2 := ((hFg_diff.continuous.comp (by dsimp only [km]; fun_prop)).sub hc_R2).congr fun x ↦
    sub_eq_iff_eq_add.mpr (hsys_neg x)
  have hsplit (x : ℝ) : exp (I * ↑x * ↑n * ↑h) * sdFourier h 1 ↑N qT ↑x =
      f0 ↑x + Ff ↑x + Fg ↑x := by
    have hmul := congrArg (E0 ↑x * ·) (globalRelation_heatDirichlet hh.ne' hL_eq hT hq hu₀ hv₀ ↑x)
    dsimp only [f0, Ff, Fg, E0, heatE0, qT] at hmul ⊢
    rw [leftTimeTransform_eq_timeTransform, hrt ↑x] at hmul
    rw [neg_mul] at hmul ⊢
    linear_combination hmul - exp (I * ↑x * ↑n * ↑h) * sdFourier h 1 ↑N qT ↑x *
      exp_neg_mul_exp (heatDispersion h ↑x * ↑T)
  have hi {F : ℂ → ℂ} (hF : Differentiable ℂ F) : IntervalIntegrable (fun x : ℝ ↦ F ↑x) volume
      (-(π / h)) (π / h) := (hF.continuous.comp continuous_ofReal).intervalIntegrable _ _
  obtain ⟨hS1, hS2⟩ := integral_heatRemainder_eq_zero hh hL hδ hL_eq hn₁ hn₂ qT
  change qT n = _
  rw [(sdInvFourier_sdFourier hh qT hn₁ hn₂).symm, sdInvFourier_apply,
    intervalIntegral.integral_congr (fun x _ ↦ hsplit x),
    intervalIntegral.integral_add ((hi hf0_diff).add (hi hFf_diff)) (hi hFg_diff),
    intervalIntegral.integral_add (hi hf0_diff) (hi hFf_diff), mul_add, mul_add, hshift_f, hshift_g,
    intervalIntegral.integral_congr (fun x _ ↦ hsys_pos x),
    intervalIntegral.integral_congr (fun x _ ↦ hsys_neg x),
    intervalIntegral.integral_add (hc_P1.intervalIntegrable _ _) (hc_R1.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc_P2.intervalIntegrable _ _) (hc_R2.intervalIntegrable _ _)]
  simp only [f0, E0, heatE0, R₂, N₁, N₂, qT, kp, km, hS1, hS2, add_zero]
end ContourAndUTM

/-! ### 4. Classical Discrete Sine Series Representation, Orthogonality, and Uniqueness -/
section SeriesAndUniqueness
/-- Discrete Fourier sine coefficient `b_ℓ = (2h / L) ∑_{m=1}^N sin(π ℓ m h / L) φ_m`. -/
def heatSineCoeff (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℤ) : ℂ := (2 * (h : ℂ) / (L : ℂ)) *
  ∑ m ∈ Finset.Icc 1 N, (Real.sin (π * (ℓ : ℝ) * (m : ℝ) * h / L) : ℂ) * φ (m : ℤ)
/-- Evaluation of `heatSineCoeff`. -/
@[simp, grind =] theorem heatSineCoeff_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (ℓ : ℤ) :
    heatSineCoeff h L N φ ℓ = (2 * (h : ℂ) / (L : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
      (Real.sin (π * (ℓ : ℝ) * (m : ℝ) * h / L) : ℂ) * φ (m : ℤ) := rfl
/-- Boundary temporal transform combination `H_ℓ(T) = f₀(W_ℓ, T) + (-1)^{ℓ+1} g₀(W_ℓ, T)`. -/
def heatBoundaryCombo (u₀ v₀ : ℝ → ℂ) (W : ℂ) (T : ℝ) (ℓ : ℕ) : ℂ :=
  timeTransform u₀ W 0 T + (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₀ W 0 T
/-- Evaluation of `heatBoundaryCombo`. -/
@[simp, grind =] theorem heatBoundaryCombo_apply (u₀ v₀ : ℝ → ℂ) (W : ℂ) (T : ℝ) (ℓ : ℕ) :
    heatBoundaryCombo u₀ v₀ W T ℓ =
      timeTransform u₀ W 0 T + (-1 : ℂ) ^ (ℓ + 1) * timeTransform v₀ W 0 T := rfl
/-- Classical discrete sine series `\eqref{class_soln_heat_centered_FI}` for interior nodes
`1 ≤ n ≤ N` with `L = (N + 1) * h`. -/
def heatDirichletSeries (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
  let L : ℝ := ((N : ℝ) + 1) * h
  ∑ ℓ ∈ Finset.Icc 1 N, exp (-heatDispersion h (π * (ℓ : ℝ) / L : ℝ) * (T : ℂ)) * (Real.sin (π *
    (ℓ : ℝ) * (n : ℝ) * h / L) : ℂ) * (heatSineCoeff h L N φ (ℓ : ℤ) + (2 / ((L : ℂ) * (h : ℂ))) *
      (Real.sin (π * (ℓ : ℝ) * h / L) : ℂ) * heatBoundaryCombo u₀ v₀ (heatDispersion h (π * (ℓ : ℝ)
      / L : ℝ)) T ℓ)
/-- Evaluation of `heatDirichletSeries`. -/
@[simp, grind =] theorem heatDirichletSeries_apply (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : heatDirichletSeries h N φ u₀ v₀ n T = let L : ℝ := ((N : ℝ) + 1) * h
    ∑ ℓ ∈ Finset.Icc 1 N, exp (-heatDispersion h (π * (ℓ : ℝ) / L : ℝ) * (T : ℂ)) * (Real.sin
      (π * (ℓ : ℝ) * (n : ℝ) * h / L) : ℂ) * (heatSineCoeff h L N φ (ℓ : ℤ) + (2 / ((L : ℂ) *
      (h : ℂ))) * (Real.sin (π * (ℓ : ℝ) * h / L) : ℂ) * heatBoundaryCombo u₀ v₀ (heatDispersion h
      (π * (ℓ : ℝ) / L : ℝ)) T ℓ) := rfl
/-- Full grid extension of `heatDirichletSeries` taking prescribed values `u₀`, `v₀` at `n = 0`
and `n = N + 1`. -/
def heatDirichletSeriesSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then u₀ t else if n = (N : ℤ) + 1 then v₀ t else heatDirichletSeries h N φ u₀ v₀ n t
/-- Evaluation of `heatDirichletSeriesSol`. -/
@[simp, grind =] theorem heatDirichletSeriesSol_apply (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ)
    (n : ℤ) (t : ℝ) : heatDirichletSeriesSol h N φ u₀ v₀ n t = if n = 0 then u₀ t else
      if n = (N : ℤ) + 1 then v₀ t else heatDirichletSeries h N φ u₀ v₀ n t := rfl
private lemma sum_Icc_neg_to_pos (N : ℕ) (f : ℤ → ℂ) (hf0 : f 0 = 0) :
    ∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ℓ = ∑ ℓ ∈ Finset.Icc 1 N, (f ↑ℓ + f (-↑ℓ)) := by
  induction N with
  | zero => simp [hf0]
  | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) = insert ((N + 1 : ℕ) : ℤ) (insert
      (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) by ext; simp; omega, Finset.sum_insert
      (by simp; omega), Finset.sum_insert (by simp), ih, show Finset.Icc 1 (N + 1) = insert (N + 1)
      (Finset.Icc 1 N) by ext; simp; omega, Finset.sum_insert (by simp)]; ring
/-- Residue evaluation converting `\eqref{soln_heat_centered_FI}` into
`\eqref{class_soln_heat_centered_FI}`. -/
theorem contour_heat_centered_FI_eq_series {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) (φ : ℤ → ℂ) (u₀ v₀ : ℝ → ℂ) (T : ℝ) (n : ℤ) :
    (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h, exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) *
        exp (-heatDispersion h (x : ℂ) * (T : ℂ)) * sdFourier h 1 (N : ℤ) φ (x : ℂ)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h, heatUpperIntegrand h L N φ u₀ v₀ n T
        ((x : ℂ) + (δ : ℂ) * I)) + (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heatLowerIntegrand h L N φ u₀ v₀ n T ((x : ℂ) - (δ : ℂ) * I)) =
      heatDirichletSeries h N φ u₀ v₀ n T := by
  let M : ℕ := N + 1; have hM : 0 < M := Nat.succ_pos N
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hMh : (M : ℂ) * (h : ℂ) = (L : ℂ) := by simpa [M] using intCast_add_one_mul_ofReal_eq hL_eq
  let E0 := heatE0 h n T; let sF := sdFourier h 1 (N : ℤ) φ; let G₀ k := E0 k * sF k
  let G k := E0 k * ((sF k - sF (-k)) - (2 * I / ↑h) * sin (k * ↑h) * (timeTransform u₀
    (heatDispersion h k) 0 T - exp (I * k * ↑L) * timeTransform v₀ (heatDispersion h k) 0 T))
  have hshift₀ := intervalIntegral_shift_im_eq_of_differentiable hh (F := G₀) (fun k ↦ by
    have h1 : sF (k + 2 * ↑π / ↑h) = sF k := periodic_sdFourier h 1 ↑N φ k
    dsimp only [G₀, E0]; rw [periodic_heatE0, h1])
    (by dsimp only [G₀, E0, heatE0, sF]; fun_prop) 0 δ
  simp only [ofReal_zero, zero_mul, add_zero] at hshift₀
  have hG_diff : Differentiable ℂ G := by
    have := (differentiable_sdFourier h 1 ↑N φ).comp differentiable_neg
    dsimp only [G, E0, heatE0, sF]; fun_prop
  have hsin_pi (s m : ℤ) : sin (((s : ℂ) * ↑π / ↑h) * ↑m * ↑h) = 0 := by
    rw [show ((s : ℂ) * ↑π / ↑h) * ↑m * ↑h = ↑(s * m) * ↑π by push_cast; field_simp [hh'],
      sin_int_mul_pi]
  have hG_bd (s : ℤ) : G ((s : ℂ) * ↑π / ↑h) = 0 := by
    dsimp only [G, sF]
    rw [sdFourier_sub_sdFourier_neg, Finset.sum_eq_zero (fun m _ ↦ by rw [hsin_pi s m, zero_mul]),
      show sin (((s : ℂ) * ↑π / ↑h) * ↑h) = 0 by simpa using hsin_pi s 1]; ring
  have hres := rect_div_exp_two_I_mul_sub_one_eq hh hδ hM hG_diff (by simpa using hG_bd (-1))
    (by simpa using hG_bd 1) fun k ↦ by
    have h1 : sF (k + 2 * ↑π / ↑h) = sF k := periodic_sdFourier h 1 ↑N φ k
    have h3 : sF (-(k + 2 * ↑π / ↑h)) = sF (-k) := by
      rw [show -(k + 2 * (π : ℂ) / ↑h) = -k - 2 * ↑π / ↑h by ring]
      simpa only [sub_add_cancel] using (periodic_sdFourier h 1 ↑N φ (-k - 2 * ↑π / ↑h)).symm
    have hLper := exp_int_L_periodic hL_eq 1 k; simp only [Int.cast_one, one_mul] at hLper
    have hs : sin ((k + 2 * ↑π / ↑h) * ↑h) = sin (k * ↑h) := by
      rw [show (k + 2 * (π : ℂ) / ↑h) * ↑h = k * ↑h + 2 * ↑π by field_simp [hh'], sin_add_two_pi]
    have hdp : exp (2 * I * (k + 2 * ↑π / ↑h) * ↑M * ↑h) = exp (2 * I * k * ↑M * ↑h) := by
      simpa only [Int.cast_natCast] using periodic_exp_two_I_mul_int h (M : ℤ) k
    dsimp only [G, E0]; rw [periodic_heatE0, h1, h3, heatDispersion_periodic h k, hs, hLper, hdp]
  have hMh' (z : ℂ) : 2 * I * z * ↑M * ↑h = 2 * I * z * ↑L := by rw [mul_assoc _ (M : ℂ), hMh]
  simp only [hMh', hMh, (by ext; simp [M] : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) =
    Finset.Icc (-(N : ℤ)) ↑N)] at hres
  let kp (x : ℝ) : ℂ := ↑x + ↑δ * I; let km (x : ℝ) : ℂ := ↑x - ↑δ * I
  have hpt_pos (x : ℝ) : G₀ (kp x) + heatUpperIntegrand h L N φ u₀ v₀ n T (kp x) =
      -(G (kp x) / (exp (2 * I * kp x * ↑L) - 1)) := by
    have hden := exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (k := kp x) (by simp [kp, hδ.ne'])
    rw [heatUpperIntegrand_apply]; dsimp only [G₀, G, E0, heatE0, sF]
    generalize exp (2 * I * kp x * ↑L) = E at hden ⊢; field_simp [hh', hden]; ring
  have hpt_neg (x : ℝ) : heatLowerIntegrand h L N φ u₀ v₀ n T (km x) =
      G (km x) / (exp (2 * I * km x * ↑L) - 1) := by
    have hden := exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (k := km x) (by simp [km, hδ.ne'])
    rw [heatLowerIntegrand_apply]; dsimp only [G, E0, heatE0, sF]
    generalize exp (2 * I * km x * ↑L) = E at hden ⊢; field_simp [hh', hden]
  have hc_G₀ : Continuous fun x : ℝ ↦ G₀ (kp x) := (by dsimp only [G₀, E0, heatE0, sF]; fun_prop :
    Differentiable ℂ G₀).continuous.comp (by dsimp only [kp]; fun_prop)
  have hc_P₁ := ((continuous_div_exp_sub_one hL hδ.ne' hG_diff).neg.sub hc_G₀).congr fun x ↦
    (eq_sub_of_add_eq' (hpt_pos x)).symm
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  change (2 * (π : ℂ))⁻¹ * (∫ x in -(π / h)..π / h, G₀ ↑x) + (2 * (π : ℂ))⁻¹ *
      (∫ x in -(π / h)..π / h, heatUpperIntegrand h L N φ u₀ v₀ n T (kp x)) + (2 * (π : ℂ))⁻¹ *
      (∫ x in -(π / h)..π / h, heatLowerIntegrand h L N φ u₀ v₀ n T (km x)) = _
  rw [hshift₀, ← mul_add, ← intervalIntegral.integral_add (hc_G₀.intervalIntegrable _ _)
    (hc_P₁.intervalIntegrable _ _), intervalIntegral.integral_congr (fun x _ ↦ hpt_pos x),
    intervalIntegral.integral_neg, intervalIntegral.integral_congr (fun x _ ↦ hpt_neg x),
    ← mul_add, neg_add_eq_sub, hres, sum_Icc_neg_to_pos N _ (by simp [G]),
    ← mul_assoc (2 * (π : ℂ))⁻¹, Finset.mul_sum, heatDirichletSeries_apply, hL_eq]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let kℓ : ℂ := ((π * ↑ℓ / L : ℝ) : ℂ); let s_n : ℂ := (Real.sin (π * ↑ℓ * ↑n * h / L) : ℂ)
  let s_h : ℂ := (Real.sin (π * ↑ℓ * h / L) : ℂ); let W := heatDispersion h kℓ
  have hexp_sin (r : ℝ) : exp (I * kℓ * ↑r * ↑h) - exp (-I * kℓ * ↑r * ↑h) =
      2 * I * (Real.sin (π * ↑ℓ * r * h / L) : ℂ) := by
    rw [ofReal_sin, Complex.sin, show ((π * ↑ℓ * r * h / L : ℝ) : ℂ) * I = I * kℓ * ↑r * ↑h by
        dsimp only [kℓ]; push_cast; ring, show -((π * ↑ℓ * r * h / L : ℝ) : ℂ) * I =
        -I * kℓ * ↑r * ↑h by dsimp only [kℓ]; push_cast; ring]; ring_nf; rw [I_sq]; ring
  have hdiff_s : sF kℓ - sF (-kℓ) = -I * ↑L * heatSineCoeff h L N φ ↑ℓ := by
    have hterm (m : ℕ) : exp (-I * kℓ * ↑m * ↑h) * φ ↑m - exp (-I * (-kℓ) * ↑m * ↑h) * φ ↑m =
        (-2 * I) * ((Real.sin (π * ↑ℓ * ↑m * h / L) : ℂ) * φ ↑m) := by
      have hm := hexp_sin m; rw [ofReal_natCast] at hm
      rw [show -I * (-kℓ) * ↑m * ↑h = I * kℓ * ↑m * ↑h by ring]; linear_combination -(φ ↑m * hm)
    dsimp only [sF]; rw [sdFourier_Icc_one_natCast, sdFourier_Icc_one_natCast, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum,
      heatSineCoeff_apply, Int.cast_natCast]
    set S := ∑ m ∈ Finset.Icc 1 N, (Real.sin (π * (ℓ : ℝ) * (m : ℝ) * h / L) : ℂ) * φ ↑m
    field_simp [hL']
  have hsin_n : exp (I * (-kℓ) * ↑n * ↑h) = exp (I * kℓ * ↑n * ↑h) - 2 * I * s_n := by
    have hn := hexp_sin n; rw [ofReal_intCast] at hn; dsimp only [s_n]
    rw [show I * (-kℓ) * ↑n * ↑h = -I * kℓ * ↑n * ↑h by ring]; linear_combination -hn
  have hexp_p : exp (I * kℓ * ↑L) = (-1 : ℂ) ^ ℓ := by
    rw [show I * kℓ * ↑L = ↑ℓ * (↑π * I) by dsimp only [kℓ]; push_cast; field_simp [hL'],
      exp_nat_mul, exp_pi_mul_I]
  have hexp_m : exp (I * (-kℓ) * ↑L) = (-1 : ℂ) ^ ℓ := by
    rw [show I * (-kℓ) * ↑L = -(I * kℓ * ↑L) by ring, exp_neg, hexp_p]
    rcases neg_one_pow_eq_or ℂ ℓ with h | h <;> rw [h] <;> norm_num
  have hsin_h : sin (kℓ * ↑h) = s_h := by
    dsimp only [s_h, kℓ]; rw [ofReal_sin]; congr 1; push_cast; ring
  have hsin_neg : sin (-kℓ * ↑h) = -s_h := by rw [neg_mul, Complex.sin_neg, hsin_h]
  have hbc : timeTransform u₀ W 0 T - (-1 : ℂ) ^ ℓ * timeTransform v₀ W 0 T =
      heatBoundaryCombo u₀ v₀ W T ℓ := by rw [heatBoundaryCombo_apply, pow_succ]; ring
  rw [show (π : ℂ) * ((ℓ : ℤ) : ℂ) / ↑L = kℓ by dsimp only [kℓ]; push_cast; rfl,
    show (π : ℂ) * ↑(-(ℓ : ℤ)) / ↑L = -kℓ by dsimp only [kℓ]; push_cast; ring]
  dsimp only [G, E0, heatE0]; rw [heatDispersion_neg, neg_neg, hsin_neg, hsin_h, hexp_p, hexp_m,
    show sF (-kℓ) - sF kℓ = -(sF kℓ - sF (-kℓ)) by ring, hdiff_s, hsin_n, hbc]
  change _ = exp (-W * ↑T) * s_n * (heatSineCoeff h L N φ ↑ℓ + 2 / (↑L * ↑h) * s_h *
    heatBoundaryCombo u₀ v₀ W T ℓ)
  dsimp only [W]; field_simp [hL', hh', hpi']; ring_nf; simp only [I_sq]; ring
/-- Series representation `\eqref{class_soln_heat_centered_FI}` derived via
`soln_heat_centered_FI`. -/
theorem soln_heat_centered_FI_eq_series {h L : ℝ} {N : ℕ} (hh : 0 < h)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ v₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsHeatDirichletSol h N φ u₀ v₀ T q) (hu₀ : IntervalIntegrable u₀ volume
    0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T) {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (N : ℤ)) :
    q n T = heatDirichletSeries h N φ u₀ v₀ n T := by
  have hL : 0 < L := by rw [← hL_eq]; positivity
  rw [soln_heat_centered_FI hh hL zero_lt_one hL_eq hT hq hu₀ hv₀ hn₁ hn₂]
  exact contour_heat_centered_FI_eq_series hh hL zero_lt_one hL_eq φ u₀ v₀ T n
private lemma sum_Icc_cos_pi_mul_div (N : ℕ) {k : ℤ} (hk0 : k ≠ 0)
    (hk1 : -2 * ((N : ℤ) + 1) < k) (hk2 : k < 2 * ((N : ℤ) + 1)) : ∑ ℓ ∈ Finset.Icc 1 N,
      Real.cos (π * ↑ℓ * ↑k / ((N : ℝ) + 1)) = -(1 + (-1 : ℝ) ^ k) / 2 := by
  let M := N + 1; have hM_r : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  let ζ := exp (I * ↑π * ↑k / ↑M); let f := fun ℓ : ℕ ↦ Real.cos (π * ↑ℓ * ↑k / ↑M)
  have hζ_pow : ζ ^ (2 * M) = 1 := by
    dsimp only [ζ]; rw [← exp_nat_mul, show ((2 * M : ℕ) : ℂ) * (I * ↑π * ↑k / ↑M) =
      ↑k * (2 * ↑π * I) by push_cast; field_simp [hM_c], exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨j, hj⟩ := exp_eq_one_iff.mp h1
    have hk_int : k = 2 * ↑M * j := Int.cast_injective (α := ℂ) (by
      have hm := congrArg (· * ↑M / (↑π * I)) hj; push_cast
      field_simp [hM_c, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero] at hm ⊢
      linear_combination hm)
    exact hk0 (by rw [hk_int, (by nlinarith [show (M : ℤ) = ↑N + 1 from rfl] : j = 0), mul_zero])
  have hsum_re : ∑ ℓ ∈ Finset.range (2 * M), f ℓ = 0 := by
    have h0 := congrArg Complex.re ((mul_eq_zero.mp (by rw [geom_sum_mul ζ (2 * M), hζ_pow,
      sub_self])).resolve_right (sub_ne_zero.mpr hζ_ne))
    rw [re_sum, zero_re] at h0; rw [← h0]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only [ζ, f]; rw [← exp_nat_mul, show ↑ℓ * (I * ↑π * ↑k / ↑M) =
        ((π * ↑ℓ * ↑k / ↑M : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  rw [(by omega : 2 * M = M + M), Finset.sum_range_add] at hsum_re
  have hIcc : ∑ ℓ ∈ Finset.Icc 1 N, f ℓ = ∑ ℓ ∈ Finset.range N, f (ℓ + 1) := by
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [add_comm 1 ℓ]
  have hsplit1 : ∑ ℓ ∈ Finset.range M, f ℓ = 1 + ∑ ℓ ∈ Finset.Icc 1 N, f ℓ := by
    change ∑ ℓ ∈ Finset.range (N + 1), f ℓ = _
    rw [Finset.sum_range_succ', hIcc]; simp [f, add_comm]
  have hsplit2 : ∑ ℓ ∈ Finset.range M, f (M + ℓ) = (-1 : ℝ) ^ k + ∑ ℓ ∈ Finset.Icc 1 N, f ℓ := by
    change ∑ ℓ ∈ Finset.range (N + 1), f (M + ℓ) = _; rw [Finset.sum_range_succ']
    rw [show f (M + 0) = (-1 : ℝ) ^ k by rw [Nat.add_zero]; dsimp only [f]; rw [show π * (M : ℝ) *
        ↑k / ↑M = ↑k * π by field_simp [hM_r], Real.cos_int_mul_pi], add_comm, hIcc,
      ← Finset.sum_range_reflect (fun j ↦ f (j + 1)) N]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj; dsimp only [f]
    rw [show π * ↑(M + (j + 1)) * ↑k / ↑M = -(π * ↑(N - 1 - j + 1) * ↑k / ↑M) + ↑k * (2 * π) by
      rw [show M + (j + 1) = 2 * M - (N - 1 - j + 1) by dsimp only [M]; omega,
        Nat.cast_sub (by dsimp only [M]; omega)]; push_cast; field_simp [hM_r]; ring]
    simpa only [zsmul_eq_mul, Real.cos_neg] using (Real.cos_periodic.int_mul k)
      (-(π * ↑(N - 1 - j + 1) * ↑k / ↑M))
  rw [hsplit1, hsplit2] at hsum_re; dsimp only [f, M] at hsum_re; push_cast at hsum_re; linarith
/-- Exact discrete sine orthogonality on `Finset.Icc 1 N`. -/
theorem sum_Icc_sin_mul_sin (N : ℕ) {m n : ℕ} (hm : m ∈ Finset.Icc 1 N)
    (hn : n ∈ Finset.Icc 1 N) : ∑ ℓ ∈ Finset.Icc 1 N, Real.sin (π * (ℓ : ℝ) * (m : ℝ) /
      ((N : ℝ) + 1)) * Real.sin (π * (ℓ : ℝ) * (n : ℝ) / ((N : ℝ) + 1)) =
      if m = n then ((N : ℝ) + 1) / 2 else 0 := by
  simp only [Finset.mem_Icc] at hm hn; let M : ℝ := (N : ℝ) + 1
  have hsum2 : 2 * ∑ ℓ ∈ Finset.Icc 1 N, Real.sin (π * ↑ℓ * ↑m / M) * Real.sin (π * ↑ℓ * ↑n / M) =
      ∑ ℓ ∈ Finset.Icc 1 N, Real.cos (π * ↑ℓ * ↑((m : ℤ) - ↑n) / M) -
      ∑ ℓ ∈ Finset.Icc 1 N, Real.cos (π * ↑ℓ * ↑((m : ℤ) + ↑n) / M) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show π * ↑ℓ * ↑((m : ℤ) - ↑n) / M = π * ↑ℓ * ↑m / M - π * ↑ℓ * ↑n / M by push_cast; ring,
      show π * ↑ℓ * ↑((m : ℤ) + ↑n) / M = π * ↑ℓ * ↑m / M + π * ↑ℓ * ↑n / M by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring
  have hplus := sum_Icc_cos_pi_mul_div N (k := (m : ℤ) + ↑n) (by omega) (by omega) (by omega)
  have hpow2 (z : ℕ) : (-1 : ℝ) ^ (2 * (z : ℤ)) = 1 := by
    rw [show 2 * (z : ℤ) = ↑(2 * z) by omega, zpow_natCast, pow_mul]; norm_num
  by_cases hmn : m = n
  · subst hmn; simp only [ite_true, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hsum2 ⊢
    rw [hplus, show (m : ℤ) + ↑m = 2 * ↑m by ring, hpow2 m,
      (by rw [Nat.add_sub_cancel] : ((N + 1 - 1 : ℕ) : ℝ) = ↑N)] at hsum2; linarith
  · simp only [hmn, ite_false]
    have hminus := sum_Icc_cos_pi_mul_div N (k := (m : ℤ) - ↑n) (by omega) (by omega) (by omega)
    have hpar : (-1 : ℝ) ^ ((m : ℤ) + ↑n) = (-1 : ℝ) ^ ((m : ℤ) - ↑n) := by
      rw [show (m : ℤ) + ↑n = ((m : ℤ) - ↑n) + 2 * ↑n by ring, zpow_add₀ (by norm_num), hpow2 n,
        mul_one]
    rw [hminus, hplus, hpar] at hsum2; linarith
private lemma sin_eigen_heatDispersion (h : ℝ) (N ℓ : ℕ) (n : ℤ) : let L := ((N : ℝ) + 1) * h
    ((Real.sin (π * ↑ℓ * ↑(n + 1) * h / L) : ℂ) - 2 * (Real.sin (π * ↑ℓ * ↑n * h / L) : ℂ) +
      (Real.sin (π * ↑ℓ * ↑(n - 1) * h / L) : ℂ)) / ↑h ^ 2 = -heatDispersion h (π * ↑ℓ / L : ℝ) *
      (Real.sin (π * ↑ℓ * ↑n * h / L) : ℂ) := by
  intro L; let θ : ℝ := π * ↑ℓ * h / L
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) (show Real.sin (↑n * θ + θ) - 2 * Real.sin (↑n * θ)
    + Real.sin (↑n * θ - θ) = -(2 * (1 - Real.cos θ)) * Real.sin (↑n * θ) by
    rw [Real.sin_add, Real.sin_sub]; ring)
  simp only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_neg] at hcast
  rw [show π * ↑ℓ * ↑(n + 1) * h / L = ↑n * θ + θ by dsimp only [θ]; push_cast; ring,
    show π * ↑ℓ * ↑n * h / L = ↑n * θ by dsimp only [θ]; ring, show π * ↑ℓ * ↑(n - 1) * h / L =
    ↑n * θ - θ by dsimp only [θ]; push_cast; ring, heatDispersion_ofReal_eq,
    show π * ↑ℓ / L * h = θ by dsimp only [θ]; ring, hcast]; push_cast; ring
/-- Direct PDE/IC/BC verification that `heatDirichletSeriesSol` solves `IsHeatDirichletSol`. -/
theorem isHeatDirichletSol_heatDirichletSeriesSol {h : ℝ} (hh : 0 < h) (N : ℕ) (φ : ℤ → ℂ)
    {u₀ v₀ : ℝ → ℂ} (hu₀ : Continuous u₀) (hv₀ : Continuous v₀) (T : ℝ) :
    IsHeatDirichletSol h N φ u₀ v₀ T (heatDirichletSeriesSol h N φ u₀ v₀) := by
  let L : ℝ := ((N : ℝ) + 1) * h; have hL_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  let s : ℕ → ℤ → ℂ := fun ℓ m ↦ (Real.sin (π * ↑ℓ * ↑m * h / L) : ℂ)
  have hsin_orth {m n : ℕ} (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) :
      ∑ ℓ ∈ Finset.Icc 1 N, s ℓ ↑m * s ℓ ↑n = if m = n then ((L : ℂ) / (2 * (h : ℂ))) else 0 := by
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_Icc_sin_mul_sin N hm hn)
    have hterm (ℓ : ℕ) : s ℓ ↑m * s ℓ ↑n = ((Real.sin (π * ↑ℓ * ↑m / (↑N + 1)) *
        Real.sin (π * ↑ℓ * ↑n / (↑N + 1)) : ℝ) : ℂ) := by
      dsimp only [s, L]; rw [ofReal_mul]; congr 1 <;> [congr 1; congr 1] <;>
        (push_cast; field_simp [hh.ne'])
    simp_rw [hterm, ← ofReal_sum, hcast]; split_ifs with hmn
    · dsimp only [L]; push_cast; field_simp [hh_ne]
    · simp
  have hic (n : ℤ) (hn : n ∈ Finset.Icc (1 : ℤ) ↑N) :
      heatDirichletSeriesSol h N φ u₀ v₀ n 0 = φ n := by
    simp only [Finset.mem_Icc] at hn
    have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [heatDirichletSeriesSol_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun hN ↦ absurd hN (by omega)), heatDirichletSeries_apply]
    simp only [ofReal_zero, mul_zero, exp_zero, one_mul, heatBoundaryCombo_apply,
      timeTransform_apply, intervalIntegral.integral_same, add_zero]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ (by
        rw [heatSineCoeff_apply, mul_left_comm, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [s, L]; push_cast; ring :
      _ = (2 * ↑h / ↑L) * ∑ m ∈ Finset.Icc 1 N, (s ℓ ↑m * s ℓ n) * φ ↑m), ← Finset.mul_sum,
      Finset.sum_comm, Finset.sum_congr rfl fun m hm ↦ by
        rw [← Finset.sum_mul, ← hn_eq, hsin_orth hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)],
      Finset.sum_eq_single_of_mem n.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun m _ hm ↦ by simp [hm])]; simp [hn_eq]; field_simp [hL_ne, hh_ne]
  refine ⟨?_, hic, fun t _ ↦ by simp, fun t _ ↦ by simp [show (N : ℤ) + 1 ≠ 0 by omega]⟩
  intro n hn t _; simp only [Finset.mem_Icc] at hn
  have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  rw [(funext fun τ ↦ by simp [heatDirichletSeriesSol_apply, show n ≠ 0 by omega,
    show n ≠ ↑N + 1 by omega] : heatDirichletSeriesSol h N φ u₀ v₀ n =
    heatDirichletSeries h N φ u₀ v₀ n)]
  let Wℓ : ℕ → ℂ := fun ℓ ↦ heatDispersion h (π * ↑ℓ / L : ℝ)
  have hs1 (ℓ : ℕ) : s ℓ 1 = (Real.sin (π * ↑ℓ * h / L) : ℂ) := by dsimp only [s]; simp
  let B : ℂ := 2 / ((L : ℂ) * (h : ℂ))
  let A (ℓ : ℕ) (τ : ℝ) := heatSineCoeff h L N φ ↑ℓ + B * s ℓ 1 * heatBoundaryCombo u₀ v₀ (Wℓ ℓ) τ ℓ
  have hderiv_each : ∀ ℓ ∈ Finset.Icc 1 N, HasDerivAt (fun τ : ℝ ↦ exp (-Wℓ ℓ * ↑τ) * s ℓ n * A ℓ τ)
      (-Wℓ ℓ * (exp (-Wℓ ℓ * ↑t) * s ℓ n * A ℓ t) + (B * s ℓ 1 * s ℓ n * u₀ t + B * s ℓ 1 * s ℓ n *
        ((-1 : ℂ) ^ (ℓ + 1) * v₀ t))) t :=
    fun ℓ _ ↦ (((((hasDerivAt_exp _).comp t (hasDerivAt_ofReal_mul (-Wℓ ℓ) t)).mul_const
      (heatSineCoeff h L N φ ↑ℓ)).add (((hasDerivAt_exp_neg_mul_timeTransform (W := Wℓ ℓ)
      (T := t) hu₀).add ((hasDerivAt_exp_neg_mul_timeTransform (W := Wℓ ℓ) (T := t) hv₀).const_mul
      ((-1 : ℂ) ^ (ℓ + 1)))).const_mul (B * s ℓ 1))).const_mul (s ℓ n)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [Function.comp_apply, A, B, heatBoundaryCombo_apply, Pi.add_apply]; ring))
      |>.congr_deriv (by simp only [A, B, heatBoundaryCombo_apply]; ring)
  refine ((HasDerivAt.fun_sum hderiv_each).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    dsimp only [heatDirichletSeries, A, B, s, Wℓ, L]; simp)).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsol_decomp (m : ℤ) : heatDirichletSeriesSol h N φ u₀ v₀ m t = (if m = 0 then u₀ t else 0) +
      (if m = ↑N + 1 then v₀ t else 0) + heatDirichletSeries h N φ u₀ v₀ m t := by
    rw [heatDirichletSeriesSol_apply]; split_ifs with hm0 hmN hmN' <;> try omega
    · simp [hm0, heatDirichletSeries_apply]
    · rw [hmN', heatDirichletSeries_apply, Finset.sum_eq_zero fun ℓ _ ↦ by
        rw [show π * (ℓ : ℝ) * (((N : ℤ) + 1 : ℤ) : ℝ) * h / (((N : ℝ) + 1) * h) = (ℓ : ℝ) * π
          by push_cast; field_simp [hh.ne'], Real.sin_nat_mul_pi]; simp]; ring
    · ring
  have hbulk : ∑ ℓ ∈ Finset.Icc 1 N, -Wℓ ℓ * (exp (-Wℓ ℓ * ↑t) * s ℓ n * A ℓ t) =
      (heatDirichletSeries h N φ u₀ v₀ (n + 1) t - 2 * heatDirichletSeries h N φ u₀ v₀ n t +
        heatDirichletSeries h N φ u₀ v₀ (n - 1) t) / ↑h ^ 2 := by
    simp only [heatDirichletSeries_apply]; have hs1' := fun ℓ ↦ (hs1 ℓ).symm
    dsimp only [L] at hs1'; simp_rw [hs1']
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; have heig := sin_eigen_heatDispersion h N ℓ n
    dsimp only [A, B]; change _ = (exp (-Wℓ ℓ * ↑t) * s ℓ (n + 1) * _ - 2 *
      (exp (-Wℓ ℓ * ↑t) * s ℓ n * _) + exp (-Wℓ ℓ * ↑t) * s ℓ (n - 1) * _) / _
    linear_combination exp (-Wℓ ℓ * ↑t) * (heatSineCoeff h L N φ ↑ℓ +
      2 / (↑L * ↑h) * s ℓ 1 * heatBoundaryCombo u₀ v₀ (Wℓ ℓ) t ℓ) * heig.symm
  have hbd_sum (m : ℕ) (hm : m ∈ Finset.Icc 1 N) (c : ℂ) : ∑ ℓ ∈ Finset.Icc 1 N,
      B * s ℓ ↑m * s ℓ n * c = (if n = ↑m then c else 0) / ↑h ^ 2 := by
    have hsum : ∑ ℓ ∈ Finset.Icc 1 N, B * s ℓ ↑m * s ℓ n * c = B * (∑ ℓ ∈ Finset.Icc 1 N,
        s ℓ ↑m * s ℓ n) * c := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ← hn_eq, hsin_orth hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    by_cases hmn : m = n.toNat
    · subst hmn; simp only [ite_true, hn_eq, B]; field_simp [hL_ne, hh_ne]
    · simp only [hmn, ite_false, mul_zero, zero_mul, hn_eq, show n ≠ ↑m by omega, zero_div]
  have hbd_u : ∑ ℓ ∈ Finset.Icc 1 N, B * s ℓ 1 * s ℓ n * u₀ t =
      (if n - 1 = 0 then u₀ t else 0) / ↑h ^ 2 := by
    have hu := hbd_sum 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (u₀ t)
    simp only [Nat.cast_one, ← sub_eq_zero (b := (1 : ℤ))] at hu; exact hu
  have hbd_v : ∑ ℓ ∈ Finset.Icc 1 N, B * s ℓ 1 * s ℓ n * ((-1 : ℂ) ^ (ℓ + 1) * v₀ t) =
      (if n + 1 = ↑N + 1 then v₀ t else 0) / ↑h ^ 2 := by
    have hsinN (ℓ : ℕ) : (-1 : ℂ) ^ (ℓ + 1) * s ℓ 1 = s ℓ ↑N := by
      rw [hs1 ℓ]; dsimp only [s, L]; exact_mod_cast (by
        rw [show π * ↑ℓ * ↑N * h / ((↑N + 1) * h) = ↑ℓ * π - π * ↑ℓ * h / ((↑N + 1) * h) by
          field_simp [hh.ne']; ring, Real.sin_nat_mul_pi_sub]; ring :
        (-1 : ℝ) ^ (ℓ + 1) * Real.sin (π * ↑ℓ * h / ((↑N + 1) * h)) =
          Real.sin (π * ↑ℓ * ↑N * h / ((↑N + 1) * h)))
    rw [Finset.sum_congr rfl fun ℓ _ ↦ show B * s ℓ 1 * s ℓ n * ((-1 : ℂ) ^ (ℓ + 1) * v₀ t) =
        B * s ℓ ↑N * s ℓ n * v₀ t by rw [← hsinN ℓ]; ring,
      hbd_sum N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (v₀ t)]; simp only [add_left_inj]
  rw [hbulk, hbd_u, hbd_v, hsol_decomp (n + 1), hsol_decomp (n - 1)]
  simp [show n + 1 ≠ 0 by omega, show n - 1 ≠ (N : ℤ) + 1 by omega]; ring
/-- Uniqueness on `[1, N] × [0, T]` via `eq_of_hasDerivAt_linear_ode`. -/
theorem eq_heatDirichletSeries_of_isHeatDirichletSol {h : ℝ} (hh : 0 < h) (N : ℕ) (φ : ℤ → ℂ)
    {u₀ v₀ : ℝ → ℂ} (hu₀ : Continuous u₀) (hv₀ : Continuous v₀) (T : ℝ) {q : ℤ → ℝ → ℂ}
    (hq : IsHeatDirichletSol h N φ u₀ v₀ T q) : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    ∀ t ∈ Icc (0 : ℝ) T, q n t = heatDirichletSeries h N φ u₀ v₀ n t := by
  let q_ser := heatDirichletSeriesSol h N φ u₀ v₀
  have hser := isHeatDirichletSol_heatDirichletSeriesSol hh N φ hu₀ hv₀ T
  let e m t := q m t - q_ser m t; let ι := Finset.Icc (1 : ℤ) ↑N
  let A (i j : ι) := ((if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) - 2 * (if j = i then 1 else 0)
    + (if (j : ℤ) = (i : ℤ) - 1 then 1 else 0)) / ↑h ^ 2
  have hderiv (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun τ ↦ e ↑i τ) (∑ j : ι, A i j * e ↑j t) t := by
    refine ((hq.1 i i.2 t ht).sub (hser.1 i i.2 t ht)).congr_deriv ?_
    have hi := Finset.mem_Icc.mp i.2
    have hbd_pick (c : ℤ) (hc_lo : 0 ≤ c) (hc_hi : c ≤ ↑N + 1) (h0 : c = 0 → e c t = 0)
        (hN : c = ↑N + 1 → e c t = 0) :
        ∑ j : ι, (if (j : ℤ) = c then (1 : ℂ) else 0) * e ↑j t = e c t := by
      by_cases h1 : 1 ≤ c ∧ c ≤ N
      · rw [Finset.sum_eq_single ⟨c, Finset.mem_Icc.mpr h1⟩ (fun j _ hj ↦ by
          simp [Subtype.ext_iff] at hj; simp [hj]) (by simp)]; simp
      · rw [Finset.sum_eq_zero fun j _ ↦ by
          have hj := Finset.mem_Icc.mp j.2; simp [show (j : ℤ) ≠ c by omega] ]
        rcases (by omega : c = 0 ∨ c = ↑N + 1) with h | h <;> [exact (h0 h).symm; exact (hN h).symm]
    have hs1 := hbd_pick ((i : ℤ) + 1) (by omega) (by omega) (fun h ↦ by omega) fun h ↦ by
      dsimp only [e, q_ser]; rw [h, hq.2.2.2 t ht, hser.2.2.2 t ht, sub_self]
    have hs2 := hbd_pick ((i : ℤ) - 1) (by omega) (by omega) (fun h ↦ by
      dsimp only [e, q_ser]; rw [h, hq.2.2.1 t ht, hser.2.2.1 t ht, sub_self]) (fun h ↦ by omega)
    rw [show ∑ j : ι, A i j * e ↑j t = (∑ j : ι, (if (j : ℤ) = ↑i + 1 then (1 : ℂ) else 0) *
        e ↑j t - 2 * ∑ j : ι, (if j = i then (1 : ℂ) else 0) * e ↑j t +
        ∑ j : ι, (if (j : ℤ) = ↑i - 1 then (1 : ℂ) else 0) * e ↑j t) / ↑h ^ 2 by
      simp only [A, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hs1, hs2]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [e, q_ser]; ring
  have he0 := eq_zero_of_hasDerivAt_linear_ode_fintype (e := fun i : ι ↦ fun t ↦ e ↑i t)
    (fun i ↦ sub_eq_zero.mpr (by dsimp only [q_ser]; rw [hq.2.1 i i.2, hser.2.1 i i.2])) hderiv
  intro n hn t ht; have hni := sub_eq_zero.mp (he0 t ht ⟨n, hn⟩); simp only [Finset.mem_Icc] at hn
  rwa [(by simp [q_ser, show n ≠ 0 by omega, show n ≠ ↑N + 1 by omega] :
    q_ser n t = heatDirichletSeries h N φ u₀ v₀ n t)] at hni
end SeriesAndUniqueness

/-! ### 5. Continuum Limit, Modified PDE, and Exact Benchmark -/
section ContinuumAndBenchmark
/-- Continuous heat dispersion sector `Ω± = {k ∈ ℂ± | Re(-k^2) ≤ 0}` (`|Im k| ≤ |Re k|`). -/
theorem neg_sq_re_nonpos_iff (k : ℂ) : (-(k ^ 2)).re ≤ 0 ↔ k.im ^ 2 ≤ k.re ^ 2 := by
  rw [neg_re, sq, mul_re]; constructor <;> intro h <;> nlinarith
private lemma taylor_shift_isLittleO {k : ℕ} {p : ℝ → ℂ} (hp : ContDiff ℝ k p) (x s : ℝ) :
    (fun h : ℝ ↦ p (x + s * h) - taylorWithinEval p k univ x (x + s * h)) =o[𝓝 0]
      fun h : ℝ ↦ h ^ k :=
  ((taylor_isLittleO_univ (x₀ := x) (n := k) hp).comp_tendsto (by simpa only [mul_zero, add_zero]
    using (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ ↦ x + s * h) 0))).trans_isBigO
    (Asymptotics.isBigO_iff.mpr ⟨|s| ^ k, Eventually.of_forall fun h ↦ by
      simp only [Function.comp_apply, add_sub_cancel_left, norm_pow, Real.norm_eq_abs, abs_mul,
        abs_pow, mul_pow]; rfl⟩)
private lemma taylorWithinEval_fourth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ → E) (x h : ℝ) : taylorWithinEval p 4 univ x (x + h) + taylorWithinEval p 4 univ x
      (x - h) - (2 : ℝ) • p x = (h ^ 2) • iteratedDeriv 2 p x +
      (h ^ 4 / 12) • iteratedDeriv 4 p x := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_univ, add_sub_cancel_left, sub_sub_cancel_left, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, inv_one, mul_one, iteratedDeriv_zero]
  rw [show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 3 = -(h ^ 3) by ring,
    show (-h) ^ 4 = h ^ 4 by ring]; module
private lemma div_sq_norm_le {F : ℝ → ℂ} {k : ℕ} {c h : ℝ} (hh : h ≠ 0)
    (hle : ‖F h‖ ≤ c * ‖h ^ (k + 2)‖) : ‖F h / ↑h ^ 2‖ ≤ c * ‖h ^ k‖ := by
  simp only [norm_div, norm_pow, norm_real, Real.norm_eq_abs] at hle ⊢
  rw [div_le_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hh))]; exact hle.trans_eq (by ring)
private lemma div_sq_isLittleO {F : ℝ → ℂ} {k : ℕ} (hF : F =o[𝓝 0] fun h : ℝ ↦ h ^ (k + 2)) :
    (fun h : ℝ ↦ F h / ↑h ^ 2) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ k :=
  Asymptotics.isLittleO_iff.mpr fun c hc ↦ by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hF hc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hle hh; exact div_sq_norm_le hh hle
private lemma div_sq_isBigO {F : ℝ → ℂ} {k : ℕ} (hF : F =O[𝓝 0] fun h : ℝ ↦ h ^ (k + 2)) :
    (fun h : ℝ ↦ F h / ↑h ^ 2) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ k :=
  let ⟨c, hc⟩ := hF.bound; Asymptotics.isBigO_iff.mpr ⟨c, by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hle hh
    exact div_sq_norm_le hh hle⟩
private def heatModRem (p : ℝ → ℂ) (x h : ℝ) : ℂ := p (x + h) - 2 * p x + p (x - h) -
  (↑h ^ 2 * iteratedDeriv 2 p x + (↑h ^ 4 / 12) * iteratedDeriv 4 p x)
/-- Modified PDE expansion `\eqref{heat_centered_modified_eqn}` for `C^4` profiles `p`. -/
theorem heat_centered_modified_eqn_C4 {p : ℝ → ℂ} (hp : ContDiff ℝ 4 p) (x : ℝ) :
    (fun h : ℝ ↦ (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 -
        (iteratedDeriv 2 p x + ((h : ℂ) ^ 2 / 12) * iteratedDeriv 4 p x)) =o[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 :=
  (div_sq_isLittleO (F := heatModRem p x) (((taylor_shift_isLittleO hp x 1).add
    (taylor_shift_isLittleO hp x (-1))).congr_left fun h ↦ by
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, heatModRem]
      have ht := taylorWithinEval_fourth_sub p x h
      simp only [real_smul, ofReal_ofNat] at ht; push_cast at ht; linear_combination -ht)).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ by
      dsimp only [heatModRem]; field_simp [ofReal_ne_zero.mpr hh]) EventuallyEq.rfl
/-- Continuum dispersion limit `lim_{h → 0} W(k) = k^2` (`\eqref{soln_heat_cont_FI}`). -/
theorem tendsto_heatDispersion (k : ℂ) :
    Tendsto (fun h : ℝ ↦ heatDispersion h k) (𝓝[≠] 0) (𝓝 (k ^ 2)) := by
  let p : ℝ → ℂ := fun t ↦ exp (I * k * ↑t)
  have hp1 (t : ℝ) : HasDerivAt p (I * k * p t) t :=
    ((hasDerivAt_exp _).comp t (hasDerivAt_ofReal_mul (I * k) t)).congr_deriv (mul_comm _ _)
  have hd2 : iteratedDeriv 2 p 0 = -(k ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv p = fun t ↦ I * k * p t from
      funext fun t ↦ (hp1 t).deriv, ((hp1 0).const_mul (I * k)).deriv]
    simp [p]; linear_combination k ^ 2 * I_sq
  have hp : ContDiff ℝ 4 p :=
    (((contDiff_const (c := I * k)).mul ofRealCLM.contDiff).cexp).of_le (by norm_cast)
  have hmod := (heat_centered_modified_eqn_C4 hp 0).isBigO.trans_tendsto
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hsub : Tendsto (fun h : ℝ ↦ (h : ℂ) ^ 2 / 12 * iteratedDeriv 4 p 0) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun h : ℝ ↦ (h : ℂ) ^ 2 / 12 * iteratedDeriv 4 p
      0).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (((hmod.add hsub).add_const (-(k ^ 2))).neg.congr' (eventually_nhdsWithin_of_forall fun h
    hh ↦ ?_)).trans (by simp)
  simp only [hd2, p, zero_sub, zero_add, ofReal_zero, mul_zero, exp_zero, ofReal_neg, mul_neg,
    heatDispersion_apply]; field_simp [ofReal_ne_zero.mpr hh]; ring
/-- Continuum boundary-kernel limit `2 i sin(kh) / (h (e^{2ikL} - 1)) → 2 i k / (e^{2ikL} - 1)`. -/
theorem tendsto_boundaryKernel {L : ℝ} {k : ℂ} (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) :
    Tendsto (fun h : ℝ ↦ 2 * I * sin (k * (h : ℂ)) / ((h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1)))
      (𝓝[≠] 0) (𝓝 (2 * I * k / (exp (2 * I * k * (L : ℂ)) - 1))) := by
  have hd : HasDerivAt (fun h : ℝ ↦ sin (k * ↑h)) k 0 := by
    simpa only [Function.comp_def, ofReal_zero, mul_zero, cos_zero, one_mul] using
      (hasDerivAt_sin _).comp (0 : ℝ) (hasDerivAt_ofReal_mul k 0)
  have hslope := hd.tendsto_slope_zero
  simp only [zero_add, sub_zero, ofReal_zero, mul_zero, sin_zero, real_smul, ofReal_inv] at hslope
  exact ((hslope.const_mul (2 * I)).div tendsto_const_nhds hden).congr fun h ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv]; ring
/-- Continuum limit `timeTransform v (W(h, k)) t₀ T → timeTransform v (k^2) t₀ T`. -/
theorem tendsto_timeTransform_heatDispersion (v : ℝ → ℂ) (k : ℂ) (t₀ T : ℝ) :
    Tendsto (fun h : ℝ ↦ timeTransform v (heatDispersion h k) t₀ T)
      (𝓝[≠] 0) (𝓝 (timeTransform v (k ^ 2) t₀ T)) :=
  ((differentiable_timeTransform v t₀ T).continuous.tendsto (k ^ 2)).comp (tendsto_heatDispersion k)
/-- Fourth-order accuracy `\eqref{heat_centered_modified_eqn}` relative to
`p_{xx} + (h^2 / 12) p_{4x}` for `C^6` profiles `p`. -/
theorem heat_centered_modified_eqn_C6 {p : ℝ → ℂ} (hp : ContDiff ℝ 6 p) (x : ℝ) :
    (fun h : ℝ ↦ (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 -
        (iteratedDeriv 2 p x + ((h : ℂ) ^ 2 / 12) * iteratedDeriv 4 p x)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 4 := by
  have hpow6 : (fun h : ℝ ↦ ((Nat.factorial 6 : ℝ)⁻¹ * h ^ 6) • iteratedDeriv 6 p x) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 6 := Asymptotics.isBigO_iff.mpr ⟨|(Nat.factorial 6 : ℝ)⁻¹| *
    ‖iteratedDeriv 6 p x‖, Eventually.of_forall fun h ↦ by
      simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_mul, abs_pow]; exact le_of_eq (by ring)⟩
  have h5_sub (s : ℝ) (hs : s = 1 ∨ s = -1) : (fun h : ℝ ↦ p (x + s * h) -
      taylorWithinEval p 5 univ x (x + s * h)) =O[𝓝 0] fun h : ℝ ↦ h ^ 6 := by
    refine ((taylor_shift_isLittleO hp x s).isBigO.add hpow6).congr_left fun h ↦ ?_
    rw [taylorWithinEval_succ, add_sub_cancel_left, iteratedDerivWithin_univ,
      show (((5 : ℕ) : ℝ) + 1) * (Nat.factorial 5 : ℝ) = (Nat.factorial 6 : ℝ) by norm_num
        [Nat.factorial], show (s * h) ^ (5 + 1) = h ^ 6 by rcases hs with rfl | rfl <;> ring]; abel
  refine (div_sq_isBigO (F := heatModRem p x) (((h5_sub 1 (Or.inl rfl)).add
    (h5_sub (-1) (Or.inr rfl))).congr_left fun h ↦ by
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, heatModRem]
      have h5 : taylorWithinEval p 5 univ x (x + h) + taylorWithinEval p 5 univ x (x - h) -
          (2 : ℝ) • p x = (h ^ 2) • iteratedDeriv 2 p x + (h ^ 4 / 12) • iteratedDeriv 4 p x := by
        rw [taylorWithinEval_succ (n := 4), taylorWithinEval_succ (n := 4), add_sub_cancel_left,
          sub_sub_cancel_left, iteratedDerivWithin_univ, show (-h) ^ (4 + 1) = -(h ^ (4 + 1))
          by ring, ← taylorWithinEval_fourth_sub p x h]; module
      simp only [real_smul, ofReal_ofNat] at h5; push_cast at h5; linear_combination -h5)).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ by
      dsimp only [heatModRem]; field_simp [ofReal_ne_zero.mpr hh]) EventuallyEq.rfl
/-- Exact continuous benchmark solution `\eqref{heat_numerical2_HL}`:
`q(x, t) = 2x + sin(5π x) exp(-25π² t)`. -/
def heatBenchmarkSol (x t : ℝ) : ℝ := 2 * x + Real.sin (5 * π * x) * Real.exp (-25 * π ^ 2 * t)
/-- Evaluation of `heatBenchmarkSol`. -/
@[simp, grind =] theorem heatBenchmarkSol_apply (x t : ℝ) :
    heatBenchmarkSol x t = 2 * x + Real.sin (5 * π * x) * Real.exp (-25 * π ^ 2 * t) := rfl
/-- Exact heat PDE `q_t = q_{xx}` for `heatBenchmarkSol` (`\eqref{heat_numerical2_HL}`). -/
theorem heatBenchmarkSol_pde (x t : ℝ) :
    deriv (fun τ ↦ heatBenchmarkSol x τ) t = deriv (deriv (fun ξ ↦ heatBenchmarkSol ξ t)) x := by
  let E := Real.exp (-25 * π ^ 2 * t)
  have hdt : HasDerivAt (fun τ ↦ heatBenchmarkSol x τ)
      (-25 * π ^ 2 * Real.sin (5 * π * x) * E) t :=
    ((((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul (-25 * π ^ 2))).const_mul
      (Real.sin (5 * π * x))).const_add (2 * x)).congr_deriv (by ring)
  have hdx (ξ : ℝ) : deriv (fun y ↦ heatBenchmarkSol y t) ξ =
      2 + 5 * π * Real.cos (5 * π * ξ) * E :=
    ((((hasDerivAt_id' ξ).const_mul 2).add (((Real.hasDerivAt_sin _).comp ξ
      ((hasDerivAt_id' ξ).const_mul (5 * π))).mul_const E)).congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt (fun ξ ↦ 2 + 5 * π * Real.cos (5 * π * ξ) * E)
      (-25 * π ^ 2 * Real.sin (5 * π * x) * E) x :=
    ((((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id' x).const_mul (5 * π))).const_mul
      (5 * π)).mul_const E).const_add 2 |>.congr_deriv (by ring)
  rw [hdt.deriv, funext hdx, hd2.deriv]
/-- Initial condition, Dirichlet boundary conditions, and equilibrium `q(x, t) → 2x`
for `heatBenchmarkSol` (`\eqref{heat_numerical2_HL}`). -/
theorem heatBenchmarkSol_ic_bc_limit (x t : ℝ) : heatBenchmarkSol x 0 = 2 * x + Real.sin
    (5 * π * x) ∧ heatBenchmarkSol 0 t = 0 ∧ heatBenchmarkSol 1 t = 2 ∧
    Tendsto (fun τ ↦ heatBenchmarkSol x τ) atTop (𝓝 (2 * x)) := by
  refine ⟨by simp, by simp, by simp [heatBenchmarkSol_apply, show (5 : ℝ) * π =
      ((5 : ℕ) : ℝ) * π by norm_num, Real.sin_nat_mul_pi], ?_⟩
  simpa only [heatBenchmarkSol_apply, Function.comp_def, id_eq, mul_zero, add_zero] using
    tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by nlinarith [Real.pi_pos]))).const_mul (Real.sin (5 * π * x)))
end ContinuumAndBenchmark
end
end Papers.arxiv_2112_01631
