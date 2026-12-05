module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2106_03935.Defs
public import Papers.arxiv_2106_03935.EulerContinuation

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2106_03935.DiffIsoRefutation

/-!
# Generalizations: Parabolic Tetration at $\eta = e^{1/e}$ and Matrix Fractional Powers

This module formalizes Section 6 of James David Nixon, *A Family of Bounded and Analytic
Hyper-Operators* (`arXiv:2106.03935v1`) under standard Lean axioms.

## Main declarations

* `expEta`, `expEtaReal`, `expEta_fixedPt_parabolic`, `expEta_conjugation_eq`: the exponential
  base-$\eta$ map $\xi \mapsto \eta^\xi$, its neutral (parabolic) fixed point $e$ with multiplier
  $1$, and its conjugation $\xi \mapsto \xi / e - 1$ to $w \mapsto e^w - 1$.
* `expEtaReal_iterate_strictMono_lt_exp_and_tendsto`, `differentiable_thetaSeries_expEta`,
  `expEta_interpolant_not_inE`: monotone convergence of the real iterates $\exp_\eta^{[k]}(1)
  \uparrow e$, entire analyticity of $\vartheta(\cdot, 1)$, and clarification of `main.tex:682`
  (no interpolant of $\exp_\eta^{[k+1]}(1)$ or $\exp_\eta^{[k]}(1)$ lies in `LiteralInE θ` for
  $\theta \ge 0$ or `ParenInE θ` for $\theta > 0$).
* `matrixDiagPow`, `matrix_exp_smul_eq`, `matrix_exp_smul_apply_eq_tsum`,
  `matrix_exp_integrableOn_ray`, `matrix_rayDifferintegral_eq_diagPow`,
  `matrix_rayIntegralContinuation_eq_diagPow`, `matrix_rayDifferintegral_sector_eq_diagPow`:
  fractional powers $A^z$ of diagonalizable complex matrices via ray differintegrals and their
  entire analytic continuation via `rayIntegralContinuation`.

## Source correspondence

* `arXiv:2106.03935v1`, Section 6 (`main.tex` lines 671–707, `\label{sec6}`).
-/

public section

open Filter Set Topology MeasureTheory
open scoped Real

namespace Papers.arxiv_2106_03935

/-! ### 1. Parabolic fixed point and conjugation at `η = e^(1/e)` -/

/-- Complex exponential base-$\eta$ map $\xi \mapsto \eta^\xi = \exp(\xi \ln \eta)$ for
$\eta = e^{1/e}$. -/
noncomputable def expEta (ξ : ℂ) : ℂ :=
  Complex.exp (ξ * (Real.log etaThreshold : ℂ))

/-- Function-level unfolding of `expEta`. -/
theorem expEta_def :
    expEta = fun ξ : ℂ ↦ Complex.exp (ξ * (Real.log etaThreshold : ℂ)) := by
  rfl

/-- Pointwise evaluation of `expEta`. -/
@[simp, grind =]
theorem expEta_apply (ξ : ℂ) :
    expEta ξ = Complex.exp (ξ * (Real.log etaThreshold : ℂ)) := by
  rfl

/-- Real exponential base-$\eta$ map $x \mapsto \eta^x = \exp(x e^{-1})$ for $\eta = e^{1/e}$. -/
noncomputable def expEtaReal (x : ℝ) : ℝ :=
  Real.exp (x * Real.exp (-1))

/-- Function-level unfolding of `expEtaReal`. -/
theorem expEtaReal_def :
    expEtaReal = fun x : ℝ ↦ Real.exp (x * Real.exp (-1)) := by
  rfl

/-- Pointwise evaluation of `expEtaReal`. -/
@[simp, grind =]
theorem expEtaReal_apply (x : ℝ) :
    expEtaReal x = Real.exp (x * Real.exp (-1)) := by
  rfl

private lemma log_etaThreshold_eq : Real.log etaThreshold = Real.exp (-1) := by
  rw [etaThreshold_def, Real.log_exp]

/-- Restriction of `expEta` to real inputs equals `expEtaReal`. -/
theorem expEta_ofReal (x : ℝ) : expEta (x : ℂ) = (expEtaReal x : ℂ) := by
  rw [expEta_apply, expEtaReal_apply, log_etaThreshold_eq, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]

private lemma expEta_iterate_ofReal (k : ℕ) (x : ℝ) :
    expEta^[k] (x : ℂ) = (expEtaReal^[k] x : ℂ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, expEta_ofReal, ih]

/-- `expEta` is entire on `ℂ`. -/
theorem differentiable_expEta : Differentiable ℂ expEta := by
  rw [expEta_def]; fun_prop

/-- Exact derivative of `expEta` at every `ξ : ℂ`. -/
theorem hasDerivAt_expEta (ξ : ℂ) :
    HasDerivAt expEta (expEta ξ * (Real.log etaThreshold : ℂ)) ξ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ z * (Real.log etaThreshold : ℂ))
      (Real.log etaThreshold : ℂ) ξ := by
    simpa using (hasDerivAt_id ξ).mul_const (Real.log etaThreshold : ℂ)
  rw [expEta_def]
  simpa only [expEta_apply] using hlin.cexp

/-- `Real.exp 1` is a fixed point of `expEtaReal`. -/
theorem expEtaReal_fixedPt : expEtaReal (Real.exp 1) = Real.exp 1 := by
  rw [expEtaReal_apply, ← Real.exp_add]; norm_num

/-- `Real.exp 1` is a neutral (parabolic) fixed point of `expEta` with multiplier `1`. -/
theorem expEta_fixedPt_parabolic :
    expEta (Real.exp 1 : ℂ) = (Real.exp 1 : ℂ) ∧ deriv expEta (Real.exp 1 : ℂ) = 1 := by
  have hfix : expEta (Real.exp 1 : ℂ) = (Real.exp 1 : ℂ) := by
    rw [expEta_ofReal, expEtaReal_fixedPt]
  refine ⟨hfix, ?_⟩
  rw [(hasDerivAt_expEta (Real.exp 1 : ℂ)).deriv, hfix, log_etaThreshold_eq,
    ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num

/-- Conjugation identity $\exp_\eta(\xi)/e - 1 = \exp(\xi/e - 1) - 1$ on `ℂ`. -/
theorem expEta_conjugation_eq (ξ : ℂ) :
    expEta ξ / (Real.exp 1 : ℂ) - 1 = Complex.exp (ξ / (Real.exp 1 : ℂ) - 1) - 1 := by
  have hexp1 : (Real.exp 1 : ℂ) = Complex.exp 1 := by rw [Complex.ofReal_exp, Complex.ofReal_one]
  have hmul : ξ * (Real.log etaThreshold : ℂ) = ξ / (Real.exp 1 : ℂ) := by
    rw [log_etaThreshold_eq, Real.exp_neg, Complex.ofReal_inv, div_eq_mul_inv]
  rw [expEta_apply, hmul]; nth_rw 2 [hexp1]; rw [← Complex.exp_sub]

/-- Real conjugation identity $\exp_\eta(x)/e - 1 = \exp(x/e - 1) - 1$ on `ℝ`. -/
theorem expEtaReal_conjugation_eq (x : ℝ) :
    expEtaReal x / Real.exp 1 - 1 = Real.exp (x / Real.exp 1 - 1) - 1 := by
  rw [expEtaReal_apply, Real.exp_neg, ← div_eq_mul_inv]; nth_rw 1 [← Real.exp_sub]

private lemma lt_expEtaReal_of_lt_exp_one {x : ℝ} (hx : x < Real.exp 1) :
    x < expEtaReal x ∧ expEtaReal x < Real.exp 1 := by
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_mul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hlt1 : x * Real.exp (-1) < 1 := by
    calc x * Real.exp (-1) < Real.exp 1 * Real.exp (-1) :=
          mul_lt_mul_of_pos_right hx (Real.exp_pos (-1))
      _ = 1 := by rw [mul_comm, he_mul]
  have hstep := Real.add_one_lt_exp (sub_ne_zero.mpr hlt1.ne)
  rw [sub_add_cancel] at hstep
  have h1 : x < expEtaReal x := by
    have hmul := mul_lt_mul_of_pos_right hstep he1_pos
    rwa [mul_assoc, he_mul, mul_one, ← Real.exp_add, sub_add_cancel, ← expEtaReal_apply] at hmul
  exact ⟨h1, by rw [expEtaReal_apply, Real.exp_lt_exp]; exact hlt1⟩

/-- Real iterates $\exp_\eta^{[k]}(1)$ are strictly increasing, remain in $[1, e)$, and converge
to the parabolic fixed point $e$. -/
theorem expEtaReal_iterate_strictMono_lt_exp_and_tendsto :
    StrictMono (fun k : ℕ ↦ expEtaReal^[k] 1) ∧
      (∀ k : ℕ, 1 ≤ expEtaReal^[k] 1 ∧ expEtaReal^[k] 1 < Real.exp 1) ∧
      Tendsto (fun k : ℕ ↦ expEtaReal^[k] 1) atTop (𝓝 (Real.exp 1)) := by
  have hbound : ∀ k : ℕ, 1 ≤ expEtaReal^[k] 1 ∧ expEtaReal^[k] 1 < Real.exp 1 := fun k ↦ by
    induction k with
    | zero => simp [Real.one_lt_exp_iff.mpr zero_lt_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt := lt_expEtaReal_of_lt_exp_one ih.2
      exact ⟨ih.1.trans hlt.1.le, hlt.2⟩
  have hstrict : StrictMono (fun k : ℕ ↦ expEtaReal^[k] 1) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [Function.iterate_succ_apply']; exact (lt_expEtaReal_of_lt_exp_one (hbound k).2).1
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ expEtaReal^[k] 1)) :=
    ⟨Real.exp 1, by rintro _ ⟨k, rfl⟩; exact (hbound k).2.le⟩
  have htend_sup := tendsto_atTop_ciSup hstrict.monotone hbdd
  set L : ℝ := ⨆ k : ℕ, expEtaReal^[k] 1
  have hL_le : L ≤ Real.exp 1 :=
    le_of_tendsto htend_sup (Filter.Eventually.of_forall fun k ↦ (hbound k).2.le)
  have hcont : Continuous expEtaReal := by rw [expEtaReal_def]; fun_prop
  have htend_map :
      Tendsto (fun k : ℕ ↦ expEtaReal (expEtaReal^[k] 1)) atTop (𝓝 (expEtaReal L)) :=
    (hcont.tendsto L).comp htend_sup
  have hfix : expEtaReal L = L := by
    refine tendsto_nhds_unique htend_map ?_
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend_sup
  have hL_eq : L = Real.exp 1 := by
    by_contra hne
    exact (lt_expEtaReal_of_lt_exp_one (lt_of_le_of_ne hL_le hne)).1.ne' hfix
  refine ⟨hstrict, hbound, ?_⟩
  rwa [← hL_eq]

/-- The exponential generating series `thetaSeries expEta 1` is entire on `ℂ`. -/
theorem differentiable_thetaSeries_expEta : Differentiable ℂ (thetaSeries expEta 1) := by
  have hbd := expEtaReal_iterate_strictMono_lt_exp_and_tendsto.2.1
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  let F : ℕ → ℂ → ℂ := fun n w ↦ expEta^[n + 1] 1 * w ^ n / (n.factorial : ℂ)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) R) := fun n ↦ by
    dsimp only [F]; fun_prop
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖F n w‖ ≤ Real.exp 1 * (R ^ n / (n.factorial : ℝ)) := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_div_assoc]
    have hcoeff : ‖expEta^[n + 1] 1‖ ≤ Real.exp 1 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, expEta_iterate_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(hbd (n + 1)).1])]
      exact (hbd (n + 1)).2.le
    exact mul_le_mul hcoeff (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (Nat.cast_nonneg _))
      (by positivity) (Real.exp_pos 1).le
  have hdiff_on := Complex.differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial R).mul_left (Real.exp 1)) hF_diff Metric.isOpen_ball hF_le
  have hEq : (fun w : ℂ ↦ thetaSeries expEta 1 w) = fun w ↦ ∑' n : ℕ, F n w := by
    ext w; exact thetaSeries_def expEta 1 w
  change DifferentiableAt ℂ (fun w : ℂ ↦ thetaSeries expEta 1 w) w₀
  rw [hEq]
  exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))

/-- Any function `F : ℂ → ℂ` interpolating `expEta^[k + 1] 1` at `k : ℕ` cannot belong to
`LiteralInE θ` for any `θ ≥ 0` nor to `ParenInE θ` for any `θ > 0`. -/
theorem expEta_interpolant_not_inE {F : ℂ → ℂ}
    (hF : ∀ k : ℕ, F (k : ℂ) = expEta^[k + 1] 1) :
    (∀ θ : ℝ, 0 ≤ θ → ¬ LiteralInE θ F) ∧ (∀ θ : ℝ, 0 < θ → ¬ ParenInE θ F) := by
  have hbd := expEtaReal_iterate_strictMono_lt_exp_and_tendsto.2.1
  have hF0 : F 0 ≠ 0 := by
    have h0 := hF 0
    rw [Nat.cast_zero, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, expEta_iterate_ofReal] at h0
    rw [h0]; exact Complex.ofReal_ne_zero.mpr (by linarith [(hbd 1).1])
  exact ⟨fun _ hθ hE ↦ hF0 (by simpa using literalInE_forces_nat_zero hθ hE 0),
    fun _ hθ hE ↦ hF0 (by simpa using parenInE_forces_nat_zero hθ hE 0)⟩

/-- Variant of `expEta_interpolant_not_inE` for `F (k : ℂ) = expEta^[k] 1`. -/
theorem expEta_iter_interpolant_not_inE {F : ℂ → ℂ}
    (hF : ∀ k : ℕ, F (k : ℂ) = expEta^[k] 1) :
    (∀ θ : ℝ, 0 ≤ θ → ¬ LiteralInE θ F) ∧ (∀ θ : ℝ, 0 < θ → ¬ ParenInE θ F) := by
  have hF0 : F 0 ≠ 0 := by
    have h0 := hF 0; simp only [Nat.cast_zero, Function.iterate_zero, id_eq] at h0
    rw [h0]; exact one_ne_zero
  exact ⟨fun _ hθ hE ↦ hF0 (by simpa using literalInE_forces_nat_zero hθ hE 0),
    fun _ hθ hE ↦ hF0 (by simpa using parenInE_forces_nat_zero hθ hE 0)⟩

/-! ### 2. Diagonalizable matrix fractional powers via ray differintegrals -/

/-- Complex fractional power $P \mathrm{diag}(\mu_j^z) P^{-1}$ of a diagonalizable
matrix $A = P \mathrm{diag}(\mu) P^{-1}$. -/
noncomputable def matrixDiagPow {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (μ : n → ℂ) (z : ℂ) : Matrix n n ℂ :=
  P * Matrix.diagonal (fun j ↦ μ j ^ z) * P⁻¹

/-- Definitional unfolding of `matrixDiagPow`. -/
theorem matrixDiagPow_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (μ : n → ℂ) (z : ℂ) :
    matrixDiagPow P μ z = P * Matrix.diagonal (fun j ↦ μ j ^ z) * P⁻¹ := by
  rfl

/-- Entrywise evaluation of `matrixDiagPow`. -/
@[simp, grind =]
theorem matrixDiagPow_apply {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (μ : n → ℂ) (z : ℂ) (i j : n) :
    matrixDiagPow P μ z i j = ∑ k : n, P i k * μ k ^ z * P⁻¹ k j := by
  rw [matrixDiagPow_def, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]

/-- At `z = 0`, `matrixDiagPow P μ 0 = 1` whenever `IsUnit P`. -/
theorem matrixDiagPow_zero {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsUnit P) (μ : n → ℂ) : matrixDiagPow P μ 0 = 1 := by
  rw [matrixDiagPow_def]; simp only [Complex.cpow_zero, Matrix.diagonal_one, mul_one]
  exact Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)

/-- At `z = 1`, `matrixDiagPow P μ 1 = P * Matrix.diagonal μ * P⁻¹`. -/
theorem matrixDiagPow_one {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (μ : n → ℂ) : matrixDiagPow P μ 1 = P * Matrix.diagonal μ * P⁻¹ := by
  simp [matrixDiagPow_def]

/-- Multiplicative semigroup law `matrixDiagPow P μ (z₁ + z₂) = matrixDiagPow P μ z₁ *
matrixDiagPow P μ z₂` when `IsUnit P` and all eigenvalues `μ j` are nonzero. -/
theorem matrixDiagPow_add {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P) (hμ : ∀ j, μ j ≠ 0) (z₁ z₂ : ℂ) :
    matrixDiagPow P μ (z₁ + z₂) = matrixDiagPow P μ z₁ * matrixDiagPow P μ z₂ := by
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  rw [matrixDiagPow_def, matrixDiagPow_def, matrixDiagPow_def]
  calc P * Matrix.diagonal (fun j ↦ μ j ^ (z₁ + z₂)) * P⁻¹
      = P * (Matrix.diagonal (fun j ↦ μ j ^ z₁) * Matrix.diagonal (fun j ↦ μ j ^ z₂)) * P⁻¹ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1
        ext j; exact Complex.cpow_add z₁ z₂ (hμ j)
    _ = (P * Matrix.diagonal (fun j ↦ μ j ^ z₁)) * (P⁻¹ * P) *
          (Matrix.diagonal (fun j ↦ μ j ^ z₂) * P⁻¹) := by
        rw [hP'P, mul_one]; simp only [Matrix.mul_assoc]
    _ = (P * Matrix.diagonal (fun j ↦ μ j ^ z₁) * P⁻¹) *
          (P * Matrix.diagonal (fun j ↦ μ j ^ z₂) * P⁻¹) := by simp only [Matrix.mul_assoc]

private lemma matrix_conj_diagonal_pow {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsUnit P) (μ : n → ℂ) (k : ℕ) :
    (P * Matrix.diagonal μ * P⁻¹) ^ k = P * Matrix.diagonal (fun j ↦ μ j ^ k) * P⁻¹ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  induction k with
  | zero => simpa [Matrix.diagonal_one] using hPP.symm
  | succ k ih =>
    rw [pow_succ, ih]
    calc (P * Matrix.diagonal (fun j ↦ μ j ^ k) * P⁻¹) * (P * Matrix.diagonal μ * P⁻¹)
        = P * (Matrix.diagonal (fun j ↦ μ j ^ k) * (P⁻¹ * P) * Matrix.diagonal μ) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun j ↦ μ j ^ k) * Matrix.diagonal μ) * P⁻¹ := by
          rw [hP'P, mul_one]
      _ = P * Matrix.diagonal (fun j ↦ μ j ^ (k + 1)) * P⁻¹ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; simp_rw [pow_succ]

/-- At a nonnegative integer `k : ℕ`, `matrixDiagPow P μ k` equals `A ^ k`. -/
theorem matrixDiagPow_natCast {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsUnit P) (μ : n → ℂ) (k : ℕ) :
    matrixDiagPow P μ (k : ℂ) = (P * Matrix.diagonal μ * P⁻¹) ^ k := by
  rw [matrixDiagPow_def, matrix_conj_diagonal_pow hP μ k]; simp_rw [Complex.cpow_natCast]

/-- At a negative integer `-(k : ℂ)`, `matrixDiagPow P μ (-(k : ℂ))` equals `(A ^ k)⁻¹` when
`IsUnit P` and all eigenvalues `μ j` are nonzero. -/
theorem matrixDiagPow_neg_natCast {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P) (hμ : ∀ j, μ j ≠ 0) (k : ℕ) :
    matrixDiagPow P μ (-(k : ℂ)) = ((P * Matrix.diagonal μ * P⁻¹) ^ k)⁻¹ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [matrixDiagPow_def, matrix_conj_diagonal_pow hP μ k]
  calc (P * Matrix.diagonal (fun j ↦ μ j ^ (-(k : ℂ))) * P⁻¹) *
        (P * Matrix.diagonal (fun j ↦ μ j ^ k) * P⁻¹)
      = P * (Matrix.diagonal (fun j ↦ μ j ^ (-(k : ℂ))) * (P⁻¹ * P) *
          Matrix.diagonal (fun j ↦ μ j ^ k)) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal (fun j ↦ μ j ^ (-(k : ℂ))) *
          Matrix.diagonal (fun j ↦ μ j ^ k)) * P⁻¹ := by rw [hP'P, mul_one]
    _ = P * 1 * P⁻¹ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
        rw [Complex.cpow_neg, Complex.cpow_natCast, inv_mul_cancel₀ (pow_ne_zero k (hμ j))]
    _ = 1 := by rw [mul_one, hPP]

/-- Matrix exponential of `w • A` for diagonalizable `A = P * diagonal μ * P⁻¹`. -/
theorem matrix_exp_smul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) (w : ℂ) :
    NormedSpace.exp (w • A) = P * Matrix.diagonal (fun j ↦ Complex.exp (w * μ j)) * P⁻¹ := by
  have hsmul : w • A = P * Matrix.diagonal (fun j ↦ w * μ j) * P⁻¹ := by
    rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  rw [hsmul, Matrix.exp_conj P (Matrix.diagonal (fun j ↦ w * μ j)) hP, Matrix.exp_diagonal]
  have hexp : NormedSpace.exp (fun j ↦ w * μ j) = fun j ↦ Complex.exp (w * μ j) :=
    funext fun j ↦ by rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hexp]

private lemma norm_matrix_pow_apply_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i j : n, ‖(A ^ k) i j‖ ≤ C ^ k := by
  let S : ℝ := ∑ a : n, ∑ b : n, ‖A a b‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 + S, by linarith, fun k ↦ ?_⟩
  induction k with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    calc ‖∑ r : n, (A ^ k) i r * A r j‖
        ≤ ∑ r : n, ‖(A ^ k) i r * A r j‖ := norm_sum_le _ _
      _ = ∑ r : n, ‖(A ^ k) i r‖ * ‖A r j‖ := Finset.sum_congr rfl fun r _ ↦ norm_mul _ _
      _ ≤ ∑ r : n, (1 + S) ^ k * ‖A r j‖ :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (ih i r) (norm_nonneg _)
      _ = (1 + S) ^ k * ∑ r : n, ‖A r j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + S) ^ k * S := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
          Finset.single_le_sum (f := fun b ↦ ‖A r b‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ j)) (by positivity)
      _ ≤ (1 + S) ^ k * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Entrywise power series expansion of `NormedSpace.exp (w • A)`. -/
theorem matrix_exp_smul_apply_eq_tsum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : ℂ) (i j : n) :
    NormedSpace.exp (w • A) i j = ∑' k : ℕ, (A ^ k) i j * w ^ k / (k.factorial : ℂ) := by
  rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix n n ℂ)]; dsimp only
  obtain ⟨C, hC0, hC⟩ := norm_matrix_pow_apply_le A
  have hsumm_entry : ∀ a b : n,
      Summable (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • (w • A) ^ k) a b) := fun a b ↦ by
    refine (Real.summable_pow_div_factorial (C * ‖w‖)).of_norm_bounded fun k ↦ ?_
    rw [Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul,
      norm_mul, norm_inv, Complex.norm_natCast, norm_pow, mul_pow, div_eq_mul_inv]
    have hmul : ‖w‖ ^ k * ‖(A ^ k) a b‖ ≤ (C * ‖w‖) ^ k := by
      rw [mul_pow, mul_comm (C ^ k)]; exact mul_le_mul_of_nonneg_left (hC k a b) (by positivity)
    calc (k.factorial : ℝ)⁻¹ * (‖w‖ ^ k * ‖(A ^ k) a b‖)
        ≤ (k.factorial : ℝ)⁻¹ * (C * ‖w‖) ^ k := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = C ^ k * ‖w‖ ^ k * (k.factorial : ℝ)⁻¹ := by rw [mul_pow, mul_comm]
  have hsumm : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • (w • A) ^ k) :=
    Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ hsumm_entry a b
  let ev : Matrix n n ℂ →+ ℂ :=
    { toFun := fun M ↦ M i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (hsumm.hasSum.map ev (continuous_apply_apply i j)).tsum_eq.symm.trans
    (tsum_congr fun k ↦ ?_)
  change ((k.factorial⁻¹ : ℂ) • (w • A) ^ k) i j = _
  rw [Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- Every entry `w ↦ NormedSpace.exp (w • A) i j` is entire on `ℂ`. -/
theorem differentiable_matrix_exp_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) :
    Differentiable ℂ (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) := by
  obtain ⟨C, hC0, hC⟩ := norm_matrix_pow_apply_le A
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  let F : ℕ → ℂ → ℂ := fun k w ↦ (A ^ k) i j * w ^ k / (k.factorial : ℂ)
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball (0 : ℂ) R) := fun k ↦ by
    dsimp only [F]; fun_prop
  have hF_le : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖F k w‖ ≤ (C * R) ^ k / (k.factorial : ℝ) := fun k w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw; dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hC k i j) (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (by positivity)
        (by positivity)) (Nat.cast_nonneg _)
  have hdiff_on := Complex.differentiableOn_tsum_of_summable_norm
    (Real.summable_pow_div_factorial (C * R)) hF_diff Metric.isOpen_ball hF_le
  have hEq : (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) = fun w ↦ ∑' k : ℕ, F k w := by
    ext w; exact matrix_exp_smul_apply_eq_tsum A w i j
  rw [hEq]
  exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))

private lemma cpow_ofReal_mul {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    ((t : ℂ) * c) ^ w = (t : ℂ) ^ w * c ^ w := by
  have htc : (t : ℂ) * c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hc
  have htp := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero htc, Complex.cpow_def_of_ne_zero htp,
    Complex.cpow_def_of_ne_zero hc, Complex.log_ofReal_mul ht hc,
    ← Complex.ofReal_log ht.le, add_mul, Complex.exp_add]

private lemma cpow_eq_mul_cpow_sub_one {w : ℂ} (hw : w ≠ 0) (q : ℂ) :
    w ^ q = w * w ^ (q - 1) := by
  conv_lhs => rw [show q = 1 + (q - 1) by ring]
  rw [Complex.cpow_add 1 (q - 1) hw, Complex.cpow_one]

private lemma cpow_neg_mul_cpow_eq_of_re_pos {c μ z : ℂ} (hc : 0 < c.re) (hμc : 0 < (μ * c).re) :
    c ^ (-z) * (μ * c) ^ z = μ ^ z := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hμc0 : μ * c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hμc; exact lt_irrefl _ hμc
  have hμ0 : μ ≠ 0 := left_ne_zero_of_mul hμc0
  have hc_arg : |c.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  have hμc_arg : |(μ * c).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hμc)
  have him1 : -Real.pi < (Complex.log (μ * c) - Complex.log c).im := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [(abs_lt.mp hc_arg).2, (abs_lt.mp hμc_arg).1]
  have him2 : (Complex.log (μ * c) - Complex.log c).im ≤ Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [(abs_lt.mp hc_arg).1, (abs_lt.mp hμc_arg).2]
  have hlog : Complex.log μ = Complex.log (μ * c) - Complex.log c := by
    have hexp : Complex.exp (Complex.log (μ * c) - Complex.log c) = μ := by
      rw [Complex.exp_sub, Complex.exp_log hμc0, Complex.exp_log hc0, mul_div_cancel_right₀ _ hc0]
    nth_rw 1 [← hexp]; rw [Complex.log_exp him1 him2]
  rw [Complex.cpow_def_of_ne_zero hc0, Complex.cpow_def_of_ne_zero hμc0,
    Complex.cpow_def_of_ne_zero hμ0, ← Complex.exp_add, hlog]
  congr 1; ring

private lemma eqOn_exp_neg_mul_rpow_scaled {a q : ℝ} (ha : 0 < a) :
    Set.EqOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (q - 1))
      (fun t : ℝ ↦ a ^ (1 - q) * (Real.exp (-(a * t)) * (a * t) ^ (q - 1))) (Set.Ioi 0) :=
  fun t ht ↦ by
    dsimp only; rw [Real.mul_rpow ha.le (ht : 0 < t).le, neg_mul]
    have hpow : a ^ (1 - q) * a ^ (q - 1) = 1 := by
      rw [← Real.rpow_add ha, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    linear_combination -(Real.exp (-(a * t)) * t ^ (q - 1)) * hpow

private lemma integrableOn_exp_neg_mul_rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (q - 1)) (Set.Ioi 0) := by
  have hbase : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (q - 1)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) 0 ha, mul_zero]
    exact Real.GammaIntegral_convergent hq
  exact MeasureTheory.IntegrableOn.congr_fun (hbase.const_mul (a ^ (1 - q)))
    (eqOn_exp_neg_mul_rpow_scaled ha).symm measurableSet_Ioi

private lemma integrableOn_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    (continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn.mul fun t ht ↦ by
      have hslit : (t : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left; simpa using (ht : 0 < t)
      exact ((continuousAt_cpow_const hslit).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine (integrableOn_exp_neg_mul_rpow hw hq).mono'
    (hcont.aestronglyMeasurable (μ := MeasureTheory.volume) measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [Complex.mul_re]

private lemma integrableOn_mul_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
  refine (integrableOn_cexp_neg_mul_cpow hw (by simp; linarith : 0 < (q + 1).re)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only; rw [show (q + 1) - 1 = q by ring,
    cpow_eq_mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr (ht : 0 < t).ne') q]; ring

private lemma integral_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) =
      w ^ (-q) * Complex.Gamma q := by
  let I : ℂ → ℂ := fun u ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1)
  have hI_diff : DifferentiableOn ℂ I rightHalfPlane := fun u hu ↦ by
    rw [mem_rightHalfPlane_iff] at hu
    let F : ℂ → ℝ → ℂ := fun v t ↦ Complex.exp (-v * (t : ℂ)) * (t : ℂ) ^ (q - 1)
    let F' : ℂ → ℝ → ℂ := fun v t ↦ -(t : ℂ) * Complex.exp (-v * (t : ℂ)) * (t : ℂ) ^ (q - 1)
    let bound : ℝ → ℝ := fun t ↦ Real.exp (-(u.re / 2) * t) * t ^ ((q.re + 1) - 1)
    have hball_mem : Metric.ball u (u.re / 2) ∈ 𝓝 u := Metric.ball_mem_nhds u (half_pos hu)
    have hball_re : ∀ {v : ℂ}, v ∈ Metric.ball u (u.re / 2) → u.re / 2 < v.re := fun {v} hv ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have h1 := (Complex.abs_re_le_norm (v - u)).trans_lt hv
      rw [Complex.sub_re] at h1; linarith [(abs_lt.mp h1).1]
    have hF_meas : ∀ᶠ v in 𝓝 u,
        MeasureTheory.AEStronglyMeasurable (F v) (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      Eventually.mono hball_mem fun v hv ↦
        (integrableOn_cexp_neg_mul_cpow (by linarith [hball_re hv]) hq).aestronglyMeasurable
    have hF'_meas :
        MeasureTheory.AEStronglyMeasurable (F' u) (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (integrableOn_mul_cexp_neg_mul_cpow hu hq).neg.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp [F']; ring)
    have hbound_le : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
        ∀ v ∈ Metric.ball u (u.re / 2), ‖F' v t‖ ≤ bound t := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have htp : 0 < t := ht; dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg htp.le,
        Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos htp,
        show (-v * (t : ℂ)).re = -v.re * t by simp [Complex.mul_re],
        Complex.sub_re, Complex.one_re, mul_comm t, mul_assoc,
        show t * t ^ (q.re - 1) = t ^ ((q.re + 1) - 1) by
          rw [show (q.re + 1) - 1 = 1 + (q.re - 1) by ring, Real.rpow_add htp, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hball_re hv])) (Real.rpow_nonneg htp.le _)
    have hderiv_pt : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
        ∀ v ∈ Metric.ball u (u.re / 2), HasDerivAt (fun x ↦ F x t) (F' v t) v :=
      Filter.Eventually.of_forall fun t v _ ↦ by
        have h1 : HasDerivAt (fun x : ℂ ↦ -x * (t : ℂ)) (-(t : ℂ)) v := by
          simpa using ((hasDerivAt_id v).neg).mul_const (t : ℂ)
        convert (h1.cexp).mul_const ((t : ℂ) ^ (q - 1)) using 1; dsimp only [F']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas
      (integrableOn_cexp_neg_mul_cpow hu hq) hF'_meas hbound_le
      (integrableOn_exp_neg_mul_rpow (half_pos hu) (by linarith : 0 < q.re + 1))
      hderiv_pt).2.differentiableAt.differentiableWithinAt
  let J : ℂ → ℂ := fun u ↦ u ^ (-q) * Complex.Gamma q
  have hJ_diff : DifferentiableOn ℂ J rightHalfPlane := fun u hu ↦
    ((hasDerivAt_id u).cpow_const (Or.inl (mem_rightHalfPlane_iff.mp hu))
      (c := -q)).differentiableAt.mul_const _ |>.differentiableWithinAt
  have h_real : ∀ r : ℝ, 0 < r → I (r : ℂ) = J (r : ℂ) := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hI_eq : I (r : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (q - 1) * Complex.exp (-(r * t)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_comm, neg_mul]
    have hpow : (1 / (r : ℂ)) ^ q = (r : ℂ) ^ (-q) := by
      rw [one_div, Complex.cpow_def_of_ne_zero (inv_ne_zero hr0), Complex.cpow_def_of_ne_zero hr0,
        show Complex.log ((r : ℂ)⁻¹) = -Complex.log (r : ℂ) by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr hr).le, Real.log_inv,
            ← Complex.ofReal_log hr.le, Complex.ofReal_neg]]
      congr 1; ring
    rw [hI_eq, Complex.integral_cpow_mul_exp_neg_mul_Ioi hq hr, hpow]
  let zSeq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hz_tend : Tendsto zSeq atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n h1 ↦ ?_⟩
    · have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          Filter.tendsto_atTop_add_const_right atTop 1 hnat
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h1)
      have hcomp := (Complex.continuous_ofReal.tendsto 1).comp ht0
      rw [Complex.ofReal_one] at hcomp; exact hcomp
    · have hre := congrArg Complex.re h1
      dsimp only [zSeq] at hre; rw [Complex.ofReal_re, Complex.one_re] at hre
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hfreq : ∃ᶠ u in 𝓝[≠] (1 : ℂ), I u = J u := hz_tend.frequently
    (Filter.Eventually.of_forall fun n : ℕ ↦
      h_real (1 + ((n : ℝ) + 1)⁻¹) (by positivity)).frequently
  exact ((hI_diff.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
    (hJ_diff.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
    (by simp [mem_rightHalfPlane_iff]) hfreq) (mem_rightHalfPlane_iff.mpr hw)

/-- Along any ray `t ↦ t * c` satisfying `0 < c.re` and `0 < (μ k * c).re` for all eigenvalues,
every matrix entry `t ↦ NormedSpace.exp ((0 - t * c) • A) i j` is integrable on `(0, ∞)`. -/
theorem matrix_exp_integrableOn_ray {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {c : ℂ} (_hc : 0 < c.re)
    (hμc : ∀ k : n, 0 < (μ k * c).re) (i j : n) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ NormedSpace.exp ((0 - (t : ℂ) * c) • A) i j) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ NormedSpace.exp ((0 - (t : ℂ) * c) • A) i j) =
      fun t : ℝ ↦ ∑ k : n, P i k * Complex.exp (-(μ k * c) * (t : ℂ)) * P⁻¹ k j := by
    ext t
    rw [matrix_exp_smul_eq hP hA, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (0 - (t : ℂ) * c) * μ k = -(μ k * c) * (t : ℂ) by ring]
  rw [heq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hterm : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(μ k * c) * (t : ℂ))) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-(μ k * c) * (t : ℂ))) := by fun_prop
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hμc k)) 0).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards with t; rw [Complex.norm_exp]; simp [Complex.mul_re]; linarith
  exact (hterm.const_mul (P i k)).mul_const (P⁻¹ k j)

private lemma matrix_exp_ray_integrand_eqOn {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {c : ℂ} (hc0 : c ≠ 0) (i j : n) (q : ℂ) :
    Set.EqOn
      (fun t : ℝ ↦ NormedSpace.exp ((0 - (t : ℂ) * c) • A) i j * ((t : ℂ) * c) ^ (q - 1) * c)
      (fun t : ℝ ↦ ∑ k : n, (P i k * P⁻¹ k j * c ^ q) *
        (Complex.exp (-(μ k * c) * (t : ℂ)) * (t : ℂ) ^ (q - 1))) (Set.Ioi 0) := by
  intro t (ht : 0 < t); dsimp only
  rw [matrix_exp_smul_eq hP hA, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cpow_ofReal_mul ht hc0 (q - 1), mul_assoc (P i k * Complex.exp _ * P⁻¹ k j),
    mul_assoc ((t : ℂ) ^ (q - 1)), mul_comm (c ^ (q - 1)) c, ← cpow_eq_mul_cpow_sub_one hc0 q,
    show (0 - (t : ℂ) * c) * μ k = -(μ k * c) * (t : ℂ) by ring]; ring

private lemma matrix_exp_ray_integrand_integrableOn {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {c : ℂ} (hc : 0 < c.re)
    (hμc : ∀ k : n, 0 < (μ k * c).re) (i j : n) {q : ℂ} (hq : 0 < q.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ NormedSpace.exp ((0 - (t : ℂ) * c) • A) i j *
        ((t : ℂ) * c) ^ (q - 1) * c) (Set.Ioi 0) := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl _ hc
  refine MeasureTheory.IntegrableOn.congr_fun ?_
    (matrix_exp_ray_integrand_eqOn hP hA hc0 i j q).symm measurableSet_Ioi
  exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
    (integrableOn_cexp_neg_mul_cpow (hμc k) hq).const_mul (P i k * P⁻¹ k j * c ^ q)

/-- Ray differintegral representation of `matrixDiagPow P μ z` for `z.re < 0`. -/
theorem matrix_rayDifferintegral_eq_diagPow {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {c : ℂ} (hc : 0 < c.re)
    (hμc : ∀ k : n, 0 < (μ k * c).re) (i j : n) {z : ℂ} (hz : z.re < 0) :
    rayDifferintegral c z (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) 0 =
      matrixDiagPow P μ z i j := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hq : 0 < (-z).re := by simp [hz]
  have hint_k : ∀ k ∈ (Finset.univ : Finset n), MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (P i k * P⁻¹ k j * c ^ (-z)) *
        (Complex.exp (-(μ k * c) * (t : ℂ)) * (t : ℂ) ^ ((-z) - 1))) (Set.Ioi 0) := fun k _ ↦
    (integrableOn_cexp_neg_mul_cpow (hμc k) hq).const_mul (P i k * P⁻¹ k j * c ^ (-z))
  rw [rayDifferintegral_def, rayIntegral_def,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (matrix_exp_ray_integrand_eqOn hP hA hc0 i j (-z)),
    MeasureTheory.integral_finsetSum Finset.univ hint_k, Finset.mul_sum, matrixDiagPow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_cexp_neg_mul_cpow (hμc k) hq, neg_neg]
  have hmul : (Complex.Gamma (-z))⁻¹ *
      (P i k * P⁻¹ k j * c ^ (-z) * ((μ k * c) ^ z * Complex.Gamma (-z))) =
      P i k * (c ^ (-z) * (μ k * c) ^ z) * P⁻¹ k j := by
    rw [show (Complex.Gamma (-z))⁻¹ *
        (P i k * P⁻¹ k j * c ^ (-z) * ((μ k * c) ^ z * Complex.Gamma (-z))) =
      ((Complex.Gamma (-z))⁻¹ * Complex.Gamma (-z)) *
        (P i k * (c ^ (-z) * (μ k * c) ^ z) * P⁻¹ k j) by ring,
      inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hq), one_mul]
  rw [hmul, cpow_neg_mul_cpow_eq_of_re_pos hc (hμc k)]

/-- Analytic continuation of `matrix_rayDifferintegral_eq_diagPow` to all `z : ℂ` via
`rayIntegralContinuation`. -/
theorem matrix_rayIntegralContinuation_eq_diagPow {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {c : ℂ} (hc : 0 < c.re)
    (hμc : ∀ k : n, 0 < (μ k * c).re) (i j : n) (z : ℂ) :
    rayIntegralContinuation c (-z) (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) 0 =
      matrixDiagPow P μ z i j := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl _ hc
  let f : ℂ → ℂ := fun w ↦ NormedSpace.exp (w • A) i j
  have hf : Differentiable ℂ f := differentiable_matrix_exp_smul_apply A i j
  have hInt : MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (0 - (t : ℂ) * c)) (Set.Ioi 0) :=
    matrix_exp_integrableOn_ray hP hA hc hμc i j
  have h_neg : ∀ w : ℂ, w.re < 0 →
      rayIntegralContinuation c (-w) f 0 = matrixDiagPow P μ w i j := by
    intro w hw
    have hq : 0 < (-w).re := by simp [hw]
    have hne : ∀ k : ℕ, -w ≠ -(k : ℂ) := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint_all := matrix_exp_ray_integrand_integrableOn hP hA hc hμc i j hq
    rw [rayIntegralContinuation_apply_of_ne_neg_nat hne, ← eul_split_integral_eq hf hc0 hq 0,
      rayIntegralTail_def, ← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one,
      ← rayIntegral_def (f := f), ← rayDifferintegral_def]
    exact matrix_rayDifferintegral_eq_diagPow hP hA hc hμc i j hw
  by_cases hz : z.re < 0
  · exact h_neg z hz
  · have hz_gt : -1 < z.re := by linarith
    let U : Set ℂ := {w : ℂ | -1 < w.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_pre : IsPreconnected U :=
      Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
        dsimp only [U, Set.mem_ofPred_eq] at hx hy ⊢
        rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hy
        · nlinarith [mul_pos ha_pos (show 0 < x.re + 1 by linarith),
            mul_nonneg hb (show 0 ≤ y.re + 1 by linarith)]
    let g₁ : ℂ → ℂ := fun w ↦ rayIntegralContinuation c (-w) f 0
    let g₂ : ℂ → ℂ := fun w ↦ matrixDiagPow P μ w i j
    have hg₁_diff : DifferentiableOn ℂ g₁ U := fun w hw ↦ by
      have hw_neg : (-w).re < 1 := by
        dsimp only [U, Set.mem_ofPred_eq] at hw; rw [Complex.neg_re]; linarith
      have hmem : {u : ℂ | u.re < 1} ∈ 𝓝 (-w) :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw_neg
      have hcont :=
        (eul_analyticContinuation_differentiableOn hf hc0 0 hInt).differentiableAt hmem
      exact (hcont.comp w differentiableAt_id.neg).differentiableWithinAt
    have hμ0 : ∀ k : n, μ k ≠ 0 := fun k hk ↦ by
      have hre := hμc k; rw [hk, zero_mul, Complex.zero_re] at hre; exact lt_irrefl _ hre
    have hg₂_diff : Differentiable ℂ g₂ := by
      have hg₂_eq : g₂ = fun w : ℂ ↦ ∑ k : n, P i k * μ k ^ w * P⁻¹ k j := by
        ext w; exact matrixDiagPow_apply P μ w i j
      rw [hg₂_eq]
      exact Differentiable.fun_sum fun k _ ↦
        ((differentiable_id.const_cpow (Or.inl (hμ0 k))).const_mul (P i k)).mul_const (P⁻¹ k j)
    have hev : g₁ =ᶠ[𝓝 (-1 / 2 : ℂ)] g₂ := by
      have hstrip : {w : ℂ | -1 < w.re ∧ w.re < 0} ∈ 𝓝 (-1 / 2 : ℂ) :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by simp; norm_num)
      filter_upwards [hstrip] with w ⟨_, hw1⟩; exact h_neg w hw1
    exact ((hg₁_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hg₂_diff.differentiableOn.analyticOnNhd hU_open) hU_pre
      (by simp [U]; norm_num) hev) hz_gt

/-- Sectorial exponential decay `exp(-(μ * t * rayPoint φ 1)) → 0` as `t → ∞` holds if and
only if `0 < (μ * rayPoint φ 1).re`. -/
theorem tendsto_cexp_neg_mul_rayPoint_iff_re_pos (μ : ℂ) (φ : ℝ) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(μ * ((t : ℂ) * rayPoint φ 1)))) atTop (𝓝 0) ↔
      0 < (μ * rayPoint φ 1).re := by
  let a : ℝ := (μ * rayPoint φ 1).re
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(μ * ((t : ℂ) * rayPoint φ 1)))‖ = Real.exp (-a * t) :=
    fun t ↦ by
      rw [Complex.norm_exp, show -(μ * ((t : ℂ) * rayPoint φ 1)) =
        -(μ * rayPoint φ 1) * (t : ℂ) by ring]
      simp [a, Complex.mul_re]; ring
  constructor
  · intro htend
    have hnorm_tend : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp htend).congr fun t ↦ hnorm t
    by_contra ha; push Not at ha
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hnorm_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hge : 1 ≤ Real.exp (-a * max 0 T) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr ha) (le_max_left 0 T))
    have hlt : Real.exp (-a * max 0 T) < 1 / 2 := hT (max 0 T) (le_max_right 0 T)
    linarith
  · intro ha
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma re_rayPoint_one_pos {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    0 < (rayPoint φ 1).re := by
  rw [rayPoint_apply, Complex.ofReal_one, one_mul, Complex.exp_mul_I]
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)

/-- Sectorial ray differintegral formula for `A ^ z` along `rayPoint φ 1` (`|φ| < π / 2`)
when `exp(-(μ k * t * rayPoint φ 1)) → 0` for all eigenvalues `μ k` and `z.re < 0`. -/
theorem matrix_rayDifferintegral_sector_eq_diagPow {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (hdec : ∀ k : n,
      Tendsto (fun t : ℝ ↦ Complex.exp (-(μ k * ((t : ℂ) * rayPoint φ 1)))) atTop (𝓝 0))
    (i j : n) {z : ℂ} (hz : z.re < 0) :
    rayDifferintegral (rayPoint φ 1) z (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) 0 =
      matrixDiagPow P μ z i j :=
  matrix_rayDifferintegral_eq_diagPow hP hA (re_rayPoint_one_pos hφ)
    (fun k ↦ (tendsto_cexp_neg_mul_rayPoint_iff_re_pos (μ k) φ).mp (hdec k)) i j hz

/-- Sectorial analytic continuation formula for `A ^ z` along `rayPoint φ 1` (`|φ| < π / 2`)
for all `z : ℂ`. -/
theorem matrix_rayIntegralContinuation_sector_eq_diagPow {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {μ : n → ℂ} (hP : IsUnit P)
    (hA : A = P * Matrix.diagonal μ * P⁻¹) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (hdec : ∀ k : n,
      Tendsto (fun t : ℝ ↦ Complex.exp (-(μ k * ((t : ℂ) * rayPoint φ 1)))) atTop (𝓝 0))
    (i j : n) (z : ℂ) :
    rayIntegralContinuation (rayPoint φ 1) (-z) (fun w : ℂ ↦ NormedSpace.exp (w • A) i j) 0 =
      matrixDiagPow P μ z i j :=
  matrix_rayIntegralContinuation_eq_diagPow hP hA (re_rayPoint_one_pos hφ)
    (fun k ↦ (tendsto_cexp_neg_mul_rayPoint_iff_re_pos (μ k) φ).mp (hdec k)) i j z

end Papers.arxiv_2106_03935
