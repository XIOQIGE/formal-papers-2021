module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_10432.ExponentialProducts
public import Papers.arxiv_2105_10432.IntegralRepresentations
public import Papers.arxiv_2105_10432.RationalAndExpSums

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Spectral Witnesses and Statement Discrepancy Counterexamples for Operator Approximations

Concrete spectral evaluation lemmas, joint non-vacuity witnesses, and counterexamples on the
two-dimensional non-scalar self-adjoint positive definite operator
`ContinuousLinearMap.diagFinTwo 1 4 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`
for `arXiv:2105.10432v1`.

## Main declarations

- Spectral helper API on `diagFinTwo 1 4`:
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_isSelfAdjoint`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_spectrum`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_minEigenvalue`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_maxEigenvalue`,
  `Papers.arxiv_2105_10432.cfc_diagFinTwo_one_four`,
  `Papers.arxiv_2105_10432.ringInverse_add_diagFinTwo_one_four`,
  `Papers.arxiv_2105_10432.exp_smul_diagFinTwo_one_four`.
- Joint non-vacuity witnesses for the main approximation error estimates on `diagFinTwo 1 4`:
  `Papers.arxiv_2105_10432.witness_rationalApprox_diagFinTwo`,
  `Papers.arxiv_2105_10432.witness_expSum_diagFinTwo`,
  `Papers.arxiv_2105_10432.witness_ep_quadrature_diagFinTwo`.
- Counterexamples on `diagFinTwo 1 4` documenting statement discrepancies in `arXiv:2105.10432v1`:
  `Papers.arxiv_2105_10432.counterexample_eq61_not_integrable`,
  `Papers.arxiv_2105_10432.counterexample_eq62_diverges`,
  `Papers.arxiv_2105_10432.counterexample_eq63_diverges`,
  `Papers.arxiv_2105_10432.counterexample_eq70_fails_on_eq68`,
  `Papers.arxiv_2105_10432.counterexample_eq70_wrong_limit`,
  `Papers.arxiv_2105_10432.counterexample_eq35_quadrature_violates_printed`,
  `Papers.arxiv_2105_10432.counterexample_eq35_printed_allows_nonpositive`,
  `Papers.arxiv_2105_10432.counterexample_eq73_theta_vs_t`.

## Source correspondence

`apprOper.tex` (`arXiv:2105.10432v1`):
- ``, ``: `Papers.arxiv_2105_10432.diagFinTwo_one_four_isSelfAdjoint`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_spectrum`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_minEigenvalue`,
  `Papers.arxiv_2105_10432.diagFinTwo_one_four_maxEigenvalue`.
- `` and ``: `Papers.arxiv_2105_10432.witness_rationalApprox_diagFinTwo`.
- `` and ``: `Papers.arxiv_2105_10432.witness_expSum_diagFinTwo`.
- ``, ``, ``, and Section 4.3 (lines 630–635):
  `Papers.arxiv_2105_10432.witness_ep_quadrature_diagFinTwo`,
  `Papers.arxiv_2105_10432.counterexample_eq35_quadrature_violates_printed`,
  `Papers.arxiv_2105_10432.counterexample_eq35_printed_allows_nonpositive`.
- ``–`` (lines 664–701):
  `Papers.arxiv_2105_10432.counterexample_eq61_not_integrable`,
  `Papers.arxiv_2105_10432.counterexample_eq62_diverges`,
  `Papers.arxiv_2105_10432.counterexample_eq63_diverges`.
- ``–`` (lines 760–780):
  `Papers.arxiv_2105_10432.counterexample_eq70_fails_on_eq68`,
  `Papers.arxiv_2105_10432.counterexample_eq70_wrong_limit`.
- ``–`` (lines 784–796):
  `Papers.arxiv_2105_10432.counterexample_eq73_theta_vs_t`.

## Formalization Notes

Four statement discrepancies in `arXiv:2105.10432v1` are documented by explicit counterexamples on
`A = diagFinTwo 1 4` (satisfying $A = A^*$ and $A \ge \delta I$ with $\delta = 1 > 0$):
1. ``–`` (lines 664–701): replacing $t \to t^{1+\alpha}$ instead of removing
   $\theta^{-\alpha}$ via $\theta = \eta^{1/(1-\alpha)}$ produces the integrand
   $(\theta^{1/(1+\alpha)} I + A)^{-1}$, which is not integrable on $(0, \infty)$ for any
   $0 < \alpha < 1$; the resulting Cauchy problem `` and rectangle scheme ``
   diverge in norm as $t \to \infty$ (respectively $m \to \infty$).
2. `` (line 772): differentiating `` omits the chain-rule factor $\alpha^{-1}$
   before $t^{(1-\alpha)/\alpha} A \frac{dv}{dt}$; `` does not satisfy printed
   ``, and solving printed ``–`` for $\alpha = 1/2$ converges to
   $\sqrt{2} A^{-1/2} \varphi \ne A^{-1/2} \varphi$.
3. `` (lines 394–396 vs. lines 630–635): `` prints minus signs
   $a_i - \delta b_i \ge 0$ and $c_i - \delta d_i > 0$, which are violated by the midpoint EP
   quadrature coefficients of Section 4.3 even though $a_i I + b_i A \ge 0$ and
   $c_i I + d_i A > 0$, while signed coefficients satisfying printed `` fail operator
   positivity.
4. `` (line 791): `` retains the dummy integration variable $\theta$ in
   $(\theta (A - \delta I) + \delta I) \frac{dv}{dt} + \alpha (A - \delta I) v = 0$ instead of
   evaluating at the differentiation variable $t$.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section SpectralHelpers

private def basisVecZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private def basisVecOne : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma basisVecZero_ne_zero : basisVecZero ≠ 0 := by
  intro h
  have h0 : basisVecZero 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [basisVecZero] at h0

private lemma basisVecOne_ne_zero : basisVecOne ≠ 0 := by
  intro h
  have h1 : basisVecOne 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp [basisVecOne] at h1

private lemma norm_basisVecZero : ‖basisVecZero‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [basisVecZero]

private lemma eq_smul_basisVec (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • basisVecZero + x 1 • basisVecOne := by
  ext i
  fin_cases i <;> simp [basisVecZero, basisVecOne]

/-- The diagonal operator `diagFinTwo 1 4` on `EuclideanSpace ℝ (Fin 2)` is self-adjoint. -/
theorem diagFinTwo_one_four_isSelfAdjoint :
    IsSelfAdjoint (diagFinTwo 1 4) :=
  witness_diagOneFour_finTwo.1.isSelfAdjoint

/-- The real spectrum of `diagFinTwo 1 4` is `{1, 4}`. -/
theorem diagFinTwo_one_four_spectrum :
    spectrum ℝ (diagFinTwo 1 4) = {1, 4} := by
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    by_contra hne
    push Not at hne
    rcases hne with ⟨h1, h4⟩
    have hsub1 : μ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsub4 : μ - 4 ≠ 0 := sub_ne_zero.mpr h4
    let invOp := diagFinTwo (μ - 1)⁻¹ (μ - 4)⁻¹
    have hmul1 : (μ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        diagFinTwo 1 4) * invOp = 1 := by
      ext x i
      fin_cases i <;> simp [invOp, mul_apply_eq_comp] <;> field_simp [hsub1, hsub4]
    have hmul2 : invOp * (μ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        diagFinTwo 1 4) = 1 := by
      ext x i
      fin_cases i <;> simp [invOp, mul_apply_eq_comp] <;> field_simp [hsub1, hsub4]
    exact hμ ⟨⟨_, invOp, hmul1, hmul2⟩, rfl⟩
  · rintro (rfl | rfl)
    · refine mem_spectrum_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,
          basisVecZero_ne_zero⟩)
      ext i
      fin_cases i <;> simp [basisVecZero]
    · refine mem_spectrum_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,
          basisVecOne_ne_zero⟩)
      ext i
      fin_cases i <;> simp [basisVecOne]

/-- The minimum eigenvalue of `diagFinTwo 1 4` equals `1`. -/
theorem diagFinTwo_one_four_minEigenvalue :
    minEigenvalue (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint = 1 := by
  refine le_antisymm ?_ ?_
  · have hmem : (1 : ℝ) ∈ spectrum ℝ (diagFinTwo 1 4) := by
      rw [diagFinTwo_one_four_spectrum]; simp
    exact (spectrum_subset_Icc_min_max (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint hmem).1
  · exact le_minEigenvalue_of_smul_one_le diagFinTwo_one_four_isSelfAdjoint
      witness_diagOneFour_finTwo.2.1

/-- The maximum eigenvalue of `diagFinTwo 1 4` equals `4`. -/
theorem diagFinTwo_one_four_maxEigenvalue :
    maxEigenvalue (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint = 4 := by
  refine le_antisymm ?_ ?_
  · have hmem := maxEigenvalue_mem_spectrum (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint
    rw [diagFinTwo_one_four_spectrum] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h4 <;> linarith
  · have hmem : (4 : ℝ) ∈ spectrum ℝ (diagFinTwo 1 4) := by
      rw [diagFinTwo_one_four_spectrum]; simp
    exact (spectrum_subset_Icc_min_max (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint hmem).2

/-- Spectral functional calculus on `diagFinTwo 1 4`: for any `f : ℝ → ℝ`,
`cfc f (diagFinTwo 1 4) = diagFinTwo (f 1) (f 4)`. -/
theorem cfc_diagFinTwo_one_four (f : ℝ → ℝ) :
    cfc f (diagFinTwo 1 4) = diagFinTwo (f 1) (f 4) := by
  have he0 : diagFinTwo 1 4 basisVecZero = (1 : ℝ) • basisVecZero := by
    ext i; fin_cases i <;> simp [basisVecZero]
  have he1 : diagFinTwo 1 4 basisVecOne = (4 : ℝ) • basisVecOne := by
    ext i; fin_cases i <;> simp [basisVecOne]
  have hc0 : cfc f (diagFinTwo 1 4) basisVecZero = f 1 • basisVecZero :=
    cfc_apply_of_apply_eq_smul f he0 diagFinTwo_one_four_isSelfAdjoint
  have hc1 : cfc f (diagFinTwo 1 4) basisVecOne = f 4 • basisVecOne :=
    cfc_apply_of_apply_eq_smul f he1 diagFinTwo_one_four_isSelfAdjoint
  ext x i
  conv_lhs => rw [eq_smul_basisVec x, map_add, map_smul, map_smul, hc0, hc1]
  fin_cases i <;> simp [basisVecZero, basisVecOne, mul_comm]

/-- Explicit `Ring.inverse` of `c • 1 + diagFinTwo 1 4` whenever `c + 1 ≠ 0` and `c + 4 ≠ 0`. -/
theorem ringInverse_add_diagFinTwo_one_four {c : ℝ} (hc₁ : c + 1 ≠ 0) (hc₄ : c + 4 ≠ 0) :
    Ring.inverse (c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
        diagFinTwo 1 4) =
      diagFinTwo (c + 1)⁻¹ (c + 4)⁻¹ := by
  rw [ringInverse_smul_one_add_of_spectrum diagFinTwo_one_four_isSelfAdjoint,
    cfc_diagFinTwo_one_four]
  intro μ hμ
  rw [diagFinTwo_one_four_spectrum] at hμ
  rcases hμ with rfl | rfl
  · exact hc₁
  · exact hc₄

/-- Explicit operator exponential `NormedSpace.exp (t • diagFinTwo 1 4)` for all `t : ℝ`. -/
theorem exp_smul_diagFinTwo_one_four (t : ℝ) :
    NormedSpace.exp (t • diagFinTwo 1 4) =
      diagFinTwo (Real.exp t) (Real.exp (4 * t)) := by
  rw [exp_smul_eq_cfc diagFinTwo_one_four_isSelfAdjoint t, cfc_diagFinTwo_one_four, mul_one,
    mul_comm t 4]

private lemma rpow_diagFinTwo_one_four (p : ℝ) :
    (diagFinTwo 1 4) ^ p = diagFinTwo 1 ((4 : ℝ) ^ p) := by
  have hmin : 0 < minEigenvalue (diagFinTwo 1 4) diagFinTwo_one_four_isSelfAdjoint := by
    rw [diagFinTwo_one_four_minEigenvalue]; norm_num
  change CFC.rpow (diagFinTwo 1 4) p = diagFinTwo 1 ((4 : ℝ) ^ p)
  rw [rpow_eq_cfc_of_minEigenvalue_pos diagFinTwo_one_four_isSelfAdjoint hmin p,
    cfc_diagFinTwo_one_four, Real.one_rpow]

private lemma diagFinTwo_eq_cfc (d₀ d₁ : ℝ) :
    diagFinTwo d₀ d₁ = cfc (fun μ : ℝ ↦ ((4 - μ) * d₀ + (μ - 1) * d₁) / 3) (diagFinTwo 1 4) := by
  rw [cfc_diagFinTwo_one_four]
  congr 1 <;> ring

private lemma exp_diagFinTwo (d₀ d₁ : ℝ) :
    NormedSpace.exp (diagFinTwo d₀ d₁) = diagFinTwo (Real.exp d₀) (Real.exp d₁) := by
  rw [diagFinTwo_eq_cfc d₀ d₁,
    ← cfc_exp_eq_normedSpace_exp diagFinTwo_one_four_isSelfAdjoint,
    cfc_diagFinTwo_one_four]
  congr 1 <;> congr 1 <;> ring

private lemma ringInverse_diagFinTwo {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    Ring.inverse (diagFinTwo d₀ d₁) = diagFinTwo d₀⁻¹ d₁⁻¹ := by
  let u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
    { val := diagFinTwo d₀ d₁
      inv := diagFinTwo d₀⁻¹ d₁⁻¹
      val_inv := by ext x i; fin_cases i <;> simp [mul_apply_eq_comp, hd₀, hd₁]
      inv_val := by ext x i; fin_cases i <;> simp [mul_apply_eq_comp, hd₀, hd₁] }
  simpa [u] using Ring.inverse_unit u

end SpectralHelpers

section NonVacuityWitnesses

private lemma four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma norm_one_one_vec :
    ‖(WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Joint intended-domain non-vacuity witness on `A = diagFinTwo 1 4` for the rational
approximation total error bound `norm_approx_rational_sub_sol_le` (`f μ = μ ^ (1 / 2)`,
`φ = ![1, 1]`, `u = ![1, 1 / 2]`, `m = 1`, `a = ![1]`, `b = ![1]`, `ε = 4 / 5`, `ε₀ = 1 / 10`,
and distinct exact/perturbed subproblem solutions `w ≠ wTilde`). -/
theorem witness_rationalApprox_diagFinTwo :
    let A := diagFinTwo 1 4
    let hA := diagFinTwo_one_four_isSelfAdjoint
    let f : ℝ → ℝ := fun μ ↦ μ ^ (1 / 2 : ℝ)
    let a : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![1]
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 5]
    let wTilde : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![11 / 20, 1 / 5]
    let ε : ℝ := 4 / 5
    let ε₀ : ℝ := 1 / 10
    0 < minEigenvalue A hA ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ μ ∈ spectrum ℝ A, f μ ≠ 0) ∧
      (∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
        |rationalApproxFun a b μ - (f μ)⁻¹| ≤ ε) ∧
      cfc f A u = φ ∧
      (∀ i, (b i • 1 + A) (w i) = φ) ∧
      wTilde 0 ≠ w 0 ∧
      (∀ i, ‖wTilde i - w i‖ ≤ (ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖) ∧
      ‖(∑ i, a i • wTilde i) - u‖ ≤
        (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  intro A hA f a b φ u w wTilde ε ε₀
  have hmin_eq : minEigenvalue A hA = 1 := diagFinTwo_one_four_minEigenvalue
  have hmax_eq : maxEigenvalue A hA = 4 := diagFinTwo_one_four_maxEigenvalue
  have hmin : 0 < minEigenvalue A hA := by rw [hmin_eq]; norm_num
  have ha : ∀ i : Fin 1, 0 < a i := fun i ↦ by fin_cases i; norm_num [a]
  have hb : ∀ i : Fin 1, 0 < b i := fun i ↦ by fin_cases i; norm_num [b]
  have hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 := by
    intro μ hμ
    rw [diagFinTwo_one_four_spectrum] at hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl
    · dsimp only [f]; norm_num
    · dsimp only [f]; rw [four_rpow_half]; norm_num
  have hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |rationalApproxFun a b μ - (f μ)⁻¹| ≤ ε := by
    rw [hmin_eq, hmax_eq]
    intro μ hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hrat : rationalApproxFun a b μ = (1 + μ)⁻¹ := by
      simp [rationalApproxFun_def, a, b]
    have hrlo : (1 / 5 : ℝ) ≤ (1 + μ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) (by linarith [hμ.2])
    have hrhi : (1 + μ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [hμ.1])
    have hf1 : (1 : ℝ) ≤ f μ := by
      simpa [f] using Real.rpow_le_rpow zero_le_one hμ.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hf2 : f μ ≤ 2 := by
      calc f μ = μ ^ (1 / 2 : ℝ) := rfl
        _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hμ0.le hμ.2 (by norm_num)
        _ = 2 := four_rpow_half
    have hfinv_lo : (1 / 2 : ℝ) ≤ (f μ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) hf2
    have hfinv_hi : (f μ)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ zero_lt_one hf1
    rw [hrat, abs_le]
    exact ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have hu : cfc f A u = φ := by
    have hcfc : cfc f A = diagFinTwo 1 2 := by
      rw [cfc_diagFinTwo_one_four]
      dsimp only [f]
      rw [Real.one_rpow, four_rpow_half]
    rw [hcfc]
    ext i; fin_cases i <;> simp [u, φ]
  have hw : ∀ i : Fin 1, (b i • 1 + A) (w i) = φ := by
    intro i; fin_cases i
    ext j; fin_cases j <;> simp [A, b, w, φ] <;> norm_num
  have hw_ne : wTilde 0 ≠ w 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [wTilde, w] at h0
    norm_num at h0
  have hwTilde : ∀ i : Fin 1,
      ‖wTilde i - w i‖ ≤ (ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖ := by
    intro i; fin_cases i
    have hdiff : ‖wTilde 0 - w 0‖ = 1 / 20 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [wTilde, w]
      norm_num
    have hb0 : b 0 = 1 := rfl
    change ‖wTilde 0 - w 0‖ ≤ (ε₀ / (b 0 + minEigenvalue A hA)) * ‖φ‖
    rw [hdiff, hb0, hmin_eq, norm_one_one_vec]
    dsimp [ε₀]
    nlinarith [one_le_sqrt_two]
  exact ⟨hmin, ha, hb, hf, hε, hu, hw, hw_ne, hwTilde,
    norm_approx_rational_sub_sol_le hA hmin ha hb hf hε hu hw hwTilde⟩

/-- Joint intended-domain non-vacuity witness on `A = diagFinTwo 1 4` for the exponential-sum
total error bound `norm_approx_expSum_sub_sol_le` (`f μ = μ ^ (1 / 2)`, `φ = ![1, 1]`,
`u = ![1, 1 / 2]`, `m = 1`, `a = ![1]`, `b = ![1]`, `ε = 1`, `ε₀ = 1 / 10`). -/
theorem witness_expSum_diagFinTwo :
    let A := diagFinTwo 1 4
    let hA := diagFinTwo_one_four_isSelfAdjoint
    let f : ℝ → ℝ := fun μ ↦ μ ^ (1 / 2 : ℝ)
    let a : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![1]
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ NormedSpace.exp (-(t • (A - (minEigenvalue A hA) • 1))) φ
    let wTilde : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ w t + WithLp.toLp 2 ![1 / 10, 0]
    let ε : ℝ := 1
    let ε₀ : ℝ := 1 / 10
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ μ ∈ spectrum ℝ A, f μ ≠ 0) ∧
      (∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
        |expSumFun a b μ - (f μ)⁻¹| ≤ ε) ∧
      cfc f A u = φ ∧
      ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)) ∧
      w 0 = φ ∧
      (∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
        HasDerivAt w (-((A - (minEigenvalue A hA) • 1) (w t))) t) ∧
      wTilde (b 0) ≠ w (b 0) ∧
      (∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
        ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖) ∧
      ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) - u‖ ≤
        (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  intro A hA f a b φ u w wTilde ε ε₀
  have hmin_eq : minEigenvalue A hA = 1 := diagFinTwo_one_four_minEigenvalue
  have hmax_eq : maxEigenvalue A hA = 4 := diagFinTwo_one_four_maxEigenvalue
  have ha : ∀ i : Fin 1, 0 < a i := fun i ↦ by fin_cases i; norm_num [a]
  have hb : ∀ i : Fin 1, 0 < b i := fun i ↦ by fin_cases i; norm_num [b]
  have hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 := by
    intro μ hμ
    rw [diagFinTwo_one_four_spectrum] at hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl
    · dsimp only [f]; norm_num
    · dsimp only [f]; rw [four_rpow_half]; norm_num
  have hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |expSumFun a b μ - (f μ)⁻¹| ≤ ε := by
    rw [hmin_eq, hmax_eq]
    intro μ hμ
    have hexp_val : expSumFun a b μ = Real.exp (-μ) := by simp [expSumFun_def, a, b]
    have hexp_pos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
    have hexp_le : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hμ.1])
    have hf1 : (1 : ℝ) ≤ f μ := by
      simpa [f] using Real.rpow_le_rpow zero_le_one hμ.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hfinv_nonneg : 0 ≤ (f μ)⁻¹ := inv_nonneg.mpr (by linarith)
    have hfinv_le : (f μ)⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hf1
    rw [hexp_val, abs_le]
    exact ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have hu : cfc f A u = φ := by
    have hcfc : cfc f A = diagFinTwo 1 2 := by
      rw [cfc_diagFinTwo_one_four]
      dsimp only [f]
      rw [Real.one_rpow, four_rpow_half]
    rw [hcfc]
    ext i; fin_cases i <;> simp [u, φ]
  have hw_deriv_all : ∀ t : ℝ,
      HasDerivAt w (-((A - (minEigenvalue A hA) • 1) (w t))) t :=
    fun t ↦ hasDerivAt_exp_neg_smul_sub_smul_one_apply A (minEigenvalue A hA) φ t
  have hw_cont : ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)) :=
    (Differentiable.continuous fun t ↦ (hw_deriv_all t).differentiableAt).continuousOn
  have hw_zero : w 0 = φ := by
    simp [w, zero_smul]
  have hw_deriv : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      HasDerivAt w (-((A - (minEigenvalue A hA) • 1) (w t))) t :=
    fun t _ ↦ hw_deriv_all t
  have hw_ne : wTilde (b 0) ≠ w (b 0) := by
    intro heq
    have h0 : (wTilde (b 0) - w (b 0)) 0 = 0 := by rw [heq, sub_self]; simp
    simp [wTilde] at h0
  have hwTilde : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖ := by
    intro t _
    have hdiff : ‖wTilde t - w t‖ = 1 / 10 := by
      rw [show wTilde t - w t = WithLp.toLp 2 ![1 / 10, 0] by simp [wTilde],
        ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [hdiff, norm_one_one_vec]
    dsimp [ε₀]
    nlinarith [one_le_sqrt_two]
  exact ⟨ha, hb, hf, hε, hu, hw_cont, hw_zero, hw_deriv, hw_ne, hwTilde,
    norm_approx_expSum_sub_sol_le hA ha hb hf hε hu hw_cont hw_zero hw_deriv hwTilde⟩

/-- Joint intended-domain non-vacuity witness on `A = diagFinTwo 1 4` for the Exponential Products
positivity and error bound `ep_positivity_and_norm_approx_sub_exact_le`, instantiated at the
Section 4.3 midpoint quadrature (`α = 1 / 2`, `δ = 1`, `m = 1`, `w₀ = 1`, `θ₀ = 1 / 2`,
`a₀ = 0`, `a = ![-1 / 2]`, `b = ![1 / 2]`, `c = ![1 / 2]`, `d = ![1 / 2]`, sharp log-error
`ε₁ = Real.log 2 - 3 / 5`, and solver perturbation `ε₀ = 1 / 10`). -/
theorem witness_ep_quadrature_diagFinTwo :
    let A := diagFinTwo 1 4
    let hA := diagFinTwo_one_four_isSelfAdjoint
    let δ : ℝ := 1
    let f : ℝ → ℝ := fun μ ↦ μ ^ (1 / 2 : ℝ)
    let a₀ : ℝ := 0
    let a : Fin 1 → ℝ := ![-1 / 2]
    let b : Fin 1 → ℝ := ![1 / 2]
    let c : Fin 1 → ℝ := ![1 / 2]
    let d : Fin 1 → ℝ := ![1 / 2]
    let ε₀ : ℝ := 1 / 10
    let ε₁ : ℝ := Real.log 2 - 3 / 5
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := epPiecewiseSolution a₀ a b c d A φ
    let wTilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ w t + WithLp.toLp 2 ![1 / 10, 0]
    0 < δ ∧ δ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ A ∧
      a₀ = (1 / 2 : ℝ) * Real.log δ ∧
      epLogApproxOp a₀ a b c d A =
        ((1 / 2 : ℝ) * Real.log δ) • 1 +
          (1 / 2 : ℝ) • ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i •
            ((A - δ • 1) * Ring.inverse ((![1 / 2] : Fin 1 → ℝ) i • (A - δ • 1) + δ • 1)) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ d i) ∧
      (∀ i, 0 ≤ a i + δ * b i) ∧ (∀ i, 0 < c i + δ * d i) ∧
      (∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
        |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) ∧
      IsStrictlyPositive A ∧
      (∀ i : Fin 1,
        0 ≤ a i • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + b i • A ∧
        IsStrictlyPositive
          (c i • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + d i • A)) ∧
      ‖wTilde (1 : ℕ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
        ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  intro A hA δ f a₀ a b c d ε₀ ε₁ φ w wTilde
  have hδ : 0 < δ := by norm_num [δ]
  have hδA : δ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ A :=
    witness_diagOneFour_finTwo.2.1
  have ha₀ : a₀ = (1 / 2 : ℝ) * Real.log δ := by simp [a₀, δ]
  have hquad : epLogApproxOp a₀ a b c d A =
      ((1 / 2 : ℝ) * Real.log δ) • 1 +
        (1 / 2 : ℝ) • ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i •
          ((A - δ • 1) * Ring.inverse ((![1 / 2] : Fin 1 → ℝ) i • (A - δ • 1) + δ • 1)) := by
    rw [log_rpow_quadrature_eq A (1 / 2) δ ![1] ![1 / 2], epLogApproxOp_def, ha₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i
    norm_num [a, b, c, d, δ]
  have hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ := by
    intro μ hμ
    rw [diagFinTwo_one_four_spectrum] at hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl
    · dsimp only [f]; norm_num
    · dsimp only [f]; rw [four_rpow_half]; norm_num
  have hb : ∀ i : Fin 1, 0 ≤ b i := fun i ↦ by fin_cases i; norm_num [b]
  have hd : ∀ i : Fin 1, 0 ≤ d i := fun i ↦ by fin_cases i; norm_num [d]
  have hab : ∀ i : Fin 1, 0 ≤ a i + δ * b i := fun i ↦ by fin_cases i; norm_num [a, b, δ]
  have hcd : ∀ i : Fin 1, 0 < c i + δ * d i := fun i ↦ by fin_cases i; norm_num [c, d, δ]
  have hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁ := by
    rw [diagFinTwo_one_four_minEigenvalue, diagFinTwo_one_four_maxEigenvalue]
    let g : ℝ → ℝ := fun μ ↦ (1 / 2 : ℝ) * Real.log μ - (μ - 1) / (μ + 1)
    have hg_deriv : ∀ μ ∈ Set.Icc (1 : ℝ) 4,
        HasDerivAt g ((μ - 1) ^ 2 / (2 * μ * (μ + 1) ^ 2)) μ := by
      intro μ hμ
      have hμ0 : 0 < μ := by linarith [hμ.1]
      have hμ1 : 0 < μ + 1 := by linarith [hμ.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x) ((1 / 2 : ℝ) * μ⁻¹) μ :=
        (Real.hasDerivAt_log hμ0.ne').const_mul (1 / 2)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (x - 1) / (x + 1)) (2 / (μ + 1) ^ 2) μ := by
        have hq := ((hasDerivAt_id' μ).sub_const 1).div ((hasDerivAt_id' μ).add_const 1) hμ1.ne'
        refine hq.congr_deriv ?_
        ring
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [hμ0.ne', hμ1.ne']
      ring
    have hg_cont : ContinuousOn g (Set.Icc 1 4) :=
      fun μ hμ ↦ (hg_deriv μ hμ).continuousAt.continuousWithinAt
    have hg_mono : MonotoneOn g (Set.Icc 1 4) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 4) hg_cont ?_ ?_
      · intro μ hμ
        exact (hg_deriv μ (interior_subset hμ)).differentiableAt.differentiableWithinAt
      · intro μ hμ
        rw [(hg_deriv μ (interior_subset hμ)).deriv]
        have hμ_mem := interior_subset hμ
        have hμ0 : 0 < μ := by linarith [hμ_mem.1]
        positivity
    have hg1 : g 1 = 0 := by simp [g]
    have hg4 : g 4 = ε₁ := by
      dsimp [g, ε₁]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      ring
    intro μ hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hμ1 : 0 < μ + 1 := by linarith [hμ.1]
    have hs : epLogApproxFun a₀ a b c d μ = (μ - 1) / (μ + 1) := by
      simp only [epLogApproxFun_def, a₀, a, b, c, d, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, zero_add]
      field_simp [hμ1.ne']
      ring
    have hlogf : Real.log (f μ) = (1 / 2 : ℝ) * Real.log μ := by
      dsimp only [f]
      rw [Real.log_rpow hμ0]
    have hlo : 0 ≤ g μ := hg1 ▸ hg_mono ⟨le_rfl, by norm_num⟩ hμ hμ.1
    have hhi : g μ ≤ ε₁ := hg4 ▸ hg_mono hμ ⟨by norm_num, le_rfl⟩ hμ.2
    rw [hs, hlogf, abs_le]
    dsimp [g] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hc_unit : ∀ j : Fin 1,
      IsUnit (c j • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + d j • A) :=
    fun j ↦ (isStrictlyPositive_smul_one_add_smul_of_bounds hA hδA (hd j) (hcd j)).isUnit
  have hw_cont : ContinuousOn w (Set.Icc 0 ((1 : ℕ) : ℝ)) :=
    continuousOn_epPiecewiseSolution a₀ hc_unit φ
  have hw_init : w 0 = Real.exp (-a₀) • φ := epPiecewiseSolution_zero a₀ a b c d A φ
  have hw_ode : ∀ (i : Fin 1), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff 1 c t • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
          piecewiseCoeff 1 d t • A) w' +
        (piecewiseCoeff 1 a t • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
          piecewiseCoeff 1 b t • A) (w t) = 0 :=
    fun i t ht ↦ hasDerivAt_epPiecewiseSolution a₀ hc_unit φ i ht
  have hε₀ : ‖wTilde ((1 : ℕ) : ℝ) - w ((1 : ℕ) : ℝ)‖ ≤ ε₀ * ‖φ‖ := by
    have hdiff : ‖wTilde ((1 : ℕ) : ℝ) - w ((1 : ℕ) : ℝ)‖ = 1 / 10 := by
      rw [show wTilde ((1 : ℕ) : ℝ) - w ((1 : ℕ) : ℝ) = WithLp.toLp 2 ![1 / 10, 0] by
        simp [wTilde],
        ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [hdiff, norm_one_one_vec]
    dsimp [ε₀]
    nlinarith [one_le_sqrt_two]
  have hmain := ep_positivity_and_norm_approx_sub_exact_le hA hδ hδA hf hb hd hab hcd hε₁
    hw_cont hw_init hw_ode hε₀
  exact ⟨hδ, hδA, ha₀, hquad, hb, hd, hab, hcd, hε₁, hmain.1, hmain.2.1, hmain.2.2⟩

end NonVacuityWitnesses

section Erratum1BalakrishnanSubstitution

/-- Statement discrepancy in ``: for `A = diagFinTwo 1 4` and every `0 < α < 1`,
the printed integrand `θ ↦ Ring.inverse ((θ ^ (1 / (1 + α))) • 1 + A)` is not Bochner integrable
on `(0, ∞)`; consequently its totalized Lebesgue integral vanishes whereas `A ^ (-α) ≠ 0`. -/
theorem counterexample_eq61_not_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IntegrableOn (fun θ : ℝ ↦
        Ring.inverse ((θ ^ (1 / (1 + α))) •
          (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
          diagFinTwo 1 4)) (Set.Ioi 0) ∧
      (Real.sin (α * Real.pi) / Real.pi) •
          (∫ θ in Set.Ioi (0 : ℝ),
            Ring.inverse ((θ ^ (1 / (1 + α))) •
              (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
              diagFinTwo 1 4)) = 0 ∧
      (diagFinTwo 1 4) ^ (-α) ≠ 0 := by
  set F : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun θ ↦
    Ring.inverse ((θ ^ (1 / (1 + α))) •
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + diagFinTwo 1 4)
  have hnot_int : ¬ IntegrableOn F (Set.Ioi 0) := by
    intro hint
    have hint1 : IntegrableOn F (Set.Ioi 1) := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    let eval00 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) basisVecZero)
    have hcomp_int : IntegrableOn (fun θ : ℝ ↦ eval00 (F θ)) (Set.Ioi 1) :=
      eval00.integrable_comp hint1
    have hval : ∀ θ ∈ Set.Ioi (1 : ℝ), eval00 (F θ) = (θ ^ (1 / (1 + α)) + 1)⁻¹ := by
      intro θ hθ
      have hθ0 : 0 < θ := zero_lt_one.trans hθ
      have hrp : 0 < θ ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hθ0 _
      dsimp only [F, eval00]
      rw [comp_apply, apply_apply,
        ringInverse_add_diagFinTwo_one_four (by linarith) (by linarith)]
      simp [basisVecZero]
    have hscalar_int : IntegrableOn (fun θ : ℝ ↦ (θ ^ (1 / (1 + α)) + 1)⁻¹) (Set.Ioi 1) :=
      hcomp_int.congr_fun hval measurableSet_Ioi
    have hexp_le : 1 / (1 + α) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hdom : ∀ θ ∈ Set.Ioi (1 : ℝ), (2 * θ)⁻¹ ≤ (θ ^ (1 / (1 + α)) + 1)⁻¹ := by
      intro θ hθ
      have hθ1 : 1 ≤ θ := le_of_lt hθ
      have hθ0 : 0 < θ := zero_lt_one.trans hθ
      have hrp_pos : 0 < θ ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hθ0 _
      have hrp_le : θ ^ (1 / (1 + α)) ≤ θ := by
        calc θ ^ (1 / (1 + α)) ≤ θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hθ1 hexp_le
          _ = θ := Real.rpow_one θ
      exact inv_anti₀ (by linarith) (by linarith)
    have hcont_inv : ContinuousOn (fun θ : ℝ ↦ (2 * θ)⁻¹) (Set.Ioi 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun θ (hθ : 1 < θ) ↦ ?_
      linarith
    have hmeas_inv : AEStronglyMeasurable (fun θ : ℝ ↦ (2 * θ)⁻¹) (volume.restrict (Set.Ioi 1)) :=
      hcont_inv.aestronglyMeasurable measurableSet_Ioi
    have hhalf_int : IntegrableOn (fun θ : ℝ ↦ (2 * θ)⁻¹) (Set.Ioi 1) := by
      refine hscalar_int.mono' hmeas_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ (hθ : 1 < θ)
      have hθ0 : 0 < θ := zero_lt_one.trans hθ
      rw [Real.norm_of_nonneg (by positivity)]
      exact hdom θ hθ
    have hinv_int : IntegrableOn (fun θ : ℝ ↦ θ⁻¹) (Set.Ioi 1) := by
      have hmul : IntegrableOn (fun θ : ℝ ↦ 2 * (2 * θ)⁻¹) (Set.Ioi 1) := hhalf_int.const_mul 2
      refine hmul.congr_fun (fun θ (hθ : 1 < θ) ↦ ?_) measurableSet_Ioi
      have hθ0 : θ ≠ 0 := (zero_lt_one.trans hθ).ne'
      field_simp [hθ0]
    set M := ∫ θ in Set.Ioi (1 : ℝ), θ⁻¹
    let T : ℝ := max 2 (Real.exp (M + 1))
    have h1T : 1 ≤ T := by dsimp [T]; linarith [le_max_left 2 (Real.exp (M + 1))]
    have hlogT : ∫ θ in (1 : ℝ)..T, θ⁻¹ = Real.log T := by
      have hd : ∀ θ ∈ Set.uIcc 1 T, HasDerivAt Real.log θ⁻¹ θ := by
        intro θ hθ
        rw [Set.uIcc_of_le h1T] at hθ
        exact Real.hasDerivAt_log (by linarith [hθ.1])
      have hint_iv : IntervalIntegrable (fun θ : ℝ ↦ θ⁻¹) volume 1 T := by
        refine (ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le h1T] at hθ
        linarith [hθ.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_iv, Real.log_one, sub_zero]
    have hle_M : Real.log T ≤ M := by
      rw [← hlogT, intervalIntegral.integral_of_le h1T]
      refine setIntegral_mono_set hinv_int ?_
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ (hθ : 1 < θ)
      positivity
    have hgt_M : M + 1 ≤ Real.log T := by
      have hexp_le : Real.exp (M + 1) ≤ T := le_max_right 2 (Real.exp (M + 1))
      calc M + 1 = Real.log (Real.exp (M + 1)) := (Real.log_exp (M + 1)).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hexp_le
    linarith [hα1]
  have hzero : (Real.sin (α * Real.pi) / Real.pi) • (∫ θ in Set.Ioi (0 : ℝ), F θ) = 0 := by
    rw [integral_undef hnot_int]
    simp
  have hrpow_ne : (diagFinTwo 1 4) ^ (-α) ≠ 0 := by
    intro h0
    have happ := DFunLike.congr_fun h0 basisVecZero
    rw [rpow_diagFinTwo_one_four, zero_apply] at happ
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) happ
    simp [basisVecZero] at h00
  exact ⟨hnot_int, hzero, hrpow_ne⟩

/-- Statement discrepancy in ``: on `A = diagFinTwo 1 4` with `α = 1 / 2` and
`φ = ![1, 0]`, the integral function
`v t = (sin(π/2)/π) • ∫ θ in 0..t, (θ^(1/(1+1/2)) • 1 + A)⁻¹ φ` satisfies `v 0 = 0`, solves
`` (`(t^(1/(1+1/2)) • 1 + A) (derivWithin v (Ici 0) t) = (sin(π/2)/π) • φ` for all
`t ≥ 0` and with `deriv v t` for `t > 0`), yet `‖v t‖ → ∞` as `t → ∞` instead of converging to
`(A ^ (-1/2)) φ`. -/
theorem counterexample_eq62_diverges :
    let A := diagFinTwo 1 4
    let α : ℝ := 1 / 2
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (Real.sin (α * Real.pi) / Real.pi) •
        ∫ θ in (0 : ℝ)..t,
          Ring.inverse ((θ ^ (1 / (1 + α))) • 1 + A) φ
    v 0 = 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        ((t ^ (1 / (1 + α))) • 1 + A)
          (derivWithin v (Set.Ici 0) t) = (Real.sin (α * Real.pi) / Real.pi) • φ) ∧
      (∀ t : ℝ, 0 < t →
        ((t ^ (1 / (1 + α))) • 1 + A)
          (deriv v t) = (Real.sin (α * Real.pi) / Real.pi) • φ) ∧
      Tendsto (fun t ↦ ‖v t‖) atTop atTop ∧
      ¬ Tendsto v atTop (𝓝 (((A ^ (-α)) φ))) := by
  intro A α φ v
  have hexp_eq : 1 / (1 + α) = 2 / 3 := by norm_num [α]
  have hsin_eq : Real.sin (α * Real.pi) = 1 := by
    rw [show α * Real.pi = Real.pi / 2 by dsimp [α]; ring, Real.sin_pi_div_two]
  let g : ℝ → ℝ := fun θ ↦ ((max θ 0) ^ (2 / 3 : ℝ) + 1)⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ ?_ fun θ ↦ ?_
    · exact ((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr (by norm_num)).add continuous_const
    · have h0 : 0 ≤ (max θ 0) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (le_max_right θ 0) _
      linarith
  have hintegrand_eq : ∀ θ ≥ (0 : ℝ),
      Ring.inverse ((θ ^ (1 / (1 + α))) • 1 + A) φ = g θ • φ := by
    intro θ hθ
    have hrp0 : 0 ≤ θ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hθ _
    rw [hexp_eq, ringInverse_add_diagFinTwo_one_four (by linarith) (by linarith)]
    ext i
    fin_cases i <;> simp [g, max_eq_left hθ, φ]
  let vAux : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (Real.sin (α * Real.pi) / Real.pi) • ∫ θ in (0 : ℝ)..t, g θ • φ
  have hv_eq_on : Set.EqOn v vAux (Set.Ici 0) := by
    intro t (ht : 0 ≤ t)
    dsimp only [v, vAux]
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le ht] at hθ
    exact hintegrand_eq θ hθ.1
  have hvAux_deriv : ∀ t : ℝ,
      HasDerivAt vAux ((Real.sin (α * Real.pi) / Real.pi) • (g t • φ)) t := by
    intro t
    have hcont : Continuous (fun θ : ℝ ↦ g θ • φ) := hg_cont.smul continuous_const
    have hd : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, g θ • φ) (g t • φ) t :=
      (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    exact hd.const_smul (Real.sin (α * Real.pi) / Real.pi)
  have hv0 : v 0 = 0 := by simp [v]
  have hode_within : ∀ t ∈ Set.Ici (0 : ℝ),
      ((t ^ (1 / (1 + α))) • 1 + A)
        (derivWithin v (Set.Ici 0) t) = (Real.sin (α * Real.pi) / Real.pi) • φ := by
    intro t (ht : 0 ≤ t)
    have hdw : HasDerivWithinAt v ((Real.sin (α * Real.pi) / Real.pi) • (g t • φ))
        (Set.Ici 0) t :=
      (hvAux_deriv t).hasDerivWithinAt.congr hv_eq_on (hv_eq_on ht)
    rw [hdw.derivWithin (uniqueDiffOn_Ici 0 t ht), map_smul, ← hintegrand_eq t ht]
    have ht0 : 0 ≤ t ^ (1 / (1 + α)) := Real.rpow_nonneg ht _
    have hunit : IsUnit ((t ^ (1 / (1 + α))) • 1 + A) :=
      isUnit_smul_one_add diagFinTwo_one_four_isSelfAdjoint (δ := 1) (by linarith)
        witness_diagOneFour_finTwo.2.1
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have hode_pos : ∀ t : ℝ, 0 < t →
      ((t ^ (1 / (1 + α))) • 1 + A)
        (deriv v t) = (Real.sin (α * Real.pi) / Real.pi) • φ := by
    intro t ht
    have hd : HasDerivAt v ((Real.sin (α * Real.pi) / Real.pi) • (g t • φ)) t :=
      (hvAux_deriv t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ici_mem_nhds ht) fun s hs ↦ hv_eq_on hs)
    rw [hd.deriv, map_smul, ← hintegrand_eq t ht.le]
    have ht0 : 0 ≤ t ^ (1 / (1 + α)) := Real.rpow_nonneg ht.le _
    have hunit : IsUnit ((t ^ (1 / (1 + α))) • 1 + A) :=
      isUnit_smul_one_add diagFinTwo_one_four_isSelfAdjoint (δ := 1) (by linarith)
        witness_diagOneFour_finTwo.2.1
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have hdiv : Tendsto (fun t ↦ ‖v t‖) atTop atTop := by
    have hφ_norm : ‖φ‖ = 1 := norm_basisVecZero
    have hlow : ∀ᶠ t : ℝ in atTop, (2 * Real.pi)⁻¹ * t ^ (1 / 3 : ℝ) ≤ ‖v t‖ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := by linarith
      have ht_pos : 0 < t := by linarith
      rw [hv_eq_on ht0]
      dsimp only [vAux]
      rw [hsin_eq, intervalIntegral.integral_smul_const, smul_smul, norm_smul, hφ_norm, mul_one,
        show (1 : ℝ) / Real.pi = Real.pi⁻¹ from one_div _]
      have hint_g : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
      have hconst_le : ∫ _ in (0 : ℝ)..t, (2 * t ^ (2 / 3 : ℝ))⁻¹ ≤ ∫ θ in (0 : ℝ)..t, g θ := by
        refine intervalIntegral.integral_mono_on ht0 intervalIntegrable_const hint_g fun θ hθ ↦ ?_
        have hrp_le : θ ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hθ.1 hθ.2 (by norm_num)
        have h1_le : 1 ≤ t ^ (2 / 3 : ℝ) := by
          simpa using Real.rpow_le_rpow zero_le_one ht (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have hrp_nonneg : 0 ≤ θ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hθ.1 _
        dsimp only [g]
        rw [max_eq_left hθ.1]
        exact inv_anti₀ (by linarith) (by linarith)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst_le
      have hpos_int : 0 ≤ ∫ θ in (0 : ℝ)..t, g θ := by
        refine le_trans ?_ hconst_le
        have : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
        positivity
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hpos_int)]
      have ht_simp : t * (2 * t ^ (2 / 3 : ℝ))⁻¹ = 2⁻¹ * t ^ (1 / 3 : ℝ) := by
        have hpow : t = t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add ht_pos]
          norm_num
        have hrp_ne : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
        conv_lhs => arg 1; rw [hpow]
        field_simp [hrp_ne]
      calc (2 * Real.pi)⁻¹ * t ^ (1 / 3 : ℝ)
          = Real.pi⁻¹ * (t * (2 * t ^ (2 / 3 : ℝ))⁻¹) := by rw [ht_simp]; ring
        _ ≤ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..t, g θ :=
          mul_le_mul_of_nonneg_left hconst_le (inv_nonneg.mpr Real.pi_pos.le)
    have hc_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
    exact tendsto_atTop_mono' atTop hlow
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hc_pos)
  have hnot_lim : ¬ Tendsto v atTop (𝓝 (((A ^ (-α)) φ))) :=
    fun hlim ↦ not_tendsto_nhds_of_tendsto_atTop hdiv _ hlim.norm
  exact ⟨hv0, hode_within, hode_pos, hdiv, hnot_lim⟩

/-- Statement discrepancy in ``: on the uniform grid `t_n = n` with `A = diagFinTwo 1 4`,
`α = 1 / 2`, and `φ = ![1, 0]`, the two-level sequence `vSeq` solving `` from `vSeq 0 = 0`
equals the rectangle-quadrature partial sum and diverges in norm to `+∞` as `m → ∞`. -/
theorem counterexample_eq63_diverges :
    let A := diagFinTwo 1 4
    let α : ℝ := 1 / 2
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let vSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦
      ∑ i : Fin m, ((Real.sin (α * Real.pi) / Real.pi) * 1) •
        Ring.inverse ((((i.1 : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A) φ
    vSeq 0 = 0 ∧
      (∀ n : ℕ,
        ((((n : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A)
          (vSeq (n + 1) - vSeq n) = (Real.sin (α * Real.pi) / Real.pi) • φ) ∧
      Tendsto (fun m : ℕ ↦ ‖vSeq m‖) atTop atTop := by
  intro A α φ vSeq
  have hexp_eq : 1 / (1 + α) = 2 / 3 := by norm_num [α]
  have hsin_eq : Real.sin (α * Real.pi) = 1 := by
    rw [show α * Real.pi = Real.pi / 2 by dsimp [α]; ring, Real.sin_pi_div_two]
  have hv0 : vSeq 0 = 0 := by simp [vSeq]
  have hstep : ∀ n : ℕ,
      ((((n : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A)
        (vSeq (n + 1) - vSeq n) = (Real.sin (α * Real.pi) / Real.pi) • φ := by
    intro n
    have hdiff : vSeq (n + 1) - vSeq n =
        ((Real.sin (α * Real.pi) / Real.pi) * 1) •
          Ring.inverse ((((n : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A) φ := by
      dsimp only [vSeq]
      rw [Fin.sum_univ_castSucc]
      simp
    have hpos : 0 ≤ ((n : ℝ) + 1 / 2) ^ (1 / (1 + α)) := Real.rpow_nonneg (by positivity) _
    have hunit : IsUnit ((((n : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A) :=
      isUnit_smul_one_add diagFinTwo_one_four_isSelfAdjoint (δ := 1) (by linarith)
        witness_diagOneFour_finTwo.2.1
    rw [hdiff, mul_one, map_smul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit,
      one_apply_eq_self]
  have hdiv : Tendsto (fun m : ℕ ↦ ‖vSeq m‖) atTop atTop := by
    have hφ_norm : ‖φ‖ = 1 := norm_basisVecZero
    have hlow : ∀ᶠ m : ℕ in atTop, (2 * Real.pi)⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) ≤ ‖vSeq m‖ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hterm : ∀ i : Fin m,
          ((Real.sin (α * Real.pi) / Real.pi) * 1) •
            Ring.inverse ((((i.1 : ℝ) + 1 / 2) ^ (1 / (1 + α))) • 1 + A) φ =
            (Real.pi⁻¹ * (((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + 1)⁻¹) • φ := by
        intro i
        have hrp0 : 0 ≤ ((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg (by positivity) _
        rw [hexp_eq, hsin_eq, mul_one, one_div,
          ringInverse_add_diagFinTwo_one_four (by linarith) (by linarith)]
        ext j
        fin_cases j <;> simp [φ]
      have hv_eq : vSeq m =
          (∑ i : Fin m, Real.pi⁻¹ * (((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + 1)⁻¹) • φ := by
        dsimp only [vSeq]
        simp_rw [hterm, ← Finset.sum_smul]
      have hterm_lo : ∀ i : Fin m,
          Real.pi⁻¹ * (2 * (m : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤
            Real.pi⁻¹ * (((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + 1)⁻¹ := by
        intro i
        have hi_le : (i.1 : ℝ) + 1 / 2 ≤ (m : ℝ) := by
          have hi1 : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
          linarith
        have hrp_le : ((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hi_le (by norm_num)
        have h1_le : 1 ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by
          simpa using Real.rpow_le_rpow zero_le_one hm1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have hrp_nonneg : 0 ≤ ((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg (by positivity) _
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by linarith) (by linarith)) (inv_nonneg.mpr Real.pi_pos.le)
      have hsum_lo : (m : ℝ) * (Real.pi⁻¹ * (2 * (m : ℝ) ^ (2 / 3 : ℝ))⁻¹) ≤
          ∑ i : Fin m, Real.pi⁻¹ * (((i.1 : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) + 1)⁻¹ := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_lo i
      have hlhs_pos : 0 ≤ (m : ℝ) * (Real.pi⁻¹ * (2 * (m : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by
        have : 0 < (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
        positivity
      rw [hv_eq, norm_smul, hφ_norm, mul_one, Real.norm_of_nonneg (hlhs_pos.trans hsum_lo)]
      have hm_simp : (m : ℝ) * (Real.pi⁻¹ * (2 * (m : ℝ) ^ (2 / 3 : ℝ))⁻¹) =
          (2 * Real.pi)⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ) := by
        have hpow : (m : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hm_pos]
          norm_num
        have hrp_ne : (m : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        conv_lhs => arg 1; rw [hpow]
        field_simp [hrp_ne, Real.pi_ne_zero]
      rwa [hm_simp] at hsum_lo
    have hc_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
    have hrpow_top : Tendsto (fun m : ℕ ↦ (2 * Real.pi)⁻¹ * (m : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
    exact tendsto_atTop_mono' atTop hlow hrpow_top
  exact ⟨hv0, hstep, hdiv⟩

end Erratum1BalakrishnanSubstitution

section Erratum2SecondOrderODE

/-- Statement discrepancy in ``: on `A = diagFinTwo 1 4`, `α = 1 / 2`, and
`φ = ![1, 0]`, the function `v` defined by `` has first derivative `v'` (``)
for `t > 0`, and at `t = 1` satisfies `HasDerivAt v' (-(2 • A (v' 1))) 1` so that
`deriv v' 1 + ((1 : ℝ) ^ ((1 - α) / α)) • A (v' 1) ≠ 0` (the missing chain-rule factor
`α⁻¹ = 2` is required for equality with `0`). -/
theorem counterexample_eq70_fails_on_eq68 :
    let A := diagFinTwo 1 4
    let α : ℝ := 1 / 2
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (α * Real.Gamma α)⁻¹ • ∫ θ in (0 : ℝ)..t, NormedSpace.exp (-((θ ^ (1 / α)) • A)) φ
    let v' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((t ^ (1 / α)) • A)) φ
    (∀ t > 0, HasDerivAt v (v' t) t) ∧
      HasDerivAt v' (-(2 • A (v' 1))) 1 ∧
      deriv v' 1 + ((1 : ℝ) ^ ((1 - α) / α)) • A (v' 1) ≠ 0 ∧
      deriv (deriv v) 1 + ((1 : ℝ) ^ ((1 - α) / α)) • A (deriv v 1) ≠ 0 ∧
      deriv (deriv v) 1 + (α⁻¹ * (1 : ℝ) ^ ((1 - α) / α)) • A (deriv v 1) = 0 := by
  intro A α φ v v'
  have h1α : 1 / α = 2 := by norm_num [α]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    NormedSpace.exp (-((t ^ 2) • A)) φ
  have hg_eq : ∀ t ≥ (0 : ℝ), NormedSpace.exp (-((t ^ (1 / α)) • A)) φ = g t := by
    intro t _
    rw [h1α, Real.rpow_two]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-((2 * t) • A (g t))) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) φ)
        (A (NormedSpace.exp ((-(t ^ 2)) • A) φ)) (-(t ^ 2)) := by
      have h := (hasDerivAt_exp_smul_const' A (-(t ^ 2))).clm_apply (hasDerivAt_const _ φ)
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using h
    have hcomp := hexp.scomp t hsq
    have hfun : ((fun u : ℝ ↦ NormedSpace.exp (u • A) φ) ∘ fun s : ℝ ↦ -(s ^ 2)) = g := by
      funext s
      simp only [Function.comp_def, g, neg_smul]
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [g, neg_smul]
  have hg_cont : Continuous g :=
    Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt
  have hv_deriv : ∀ t > 0, HasDerivAt v (v' t) t := by
    intro t ht
    have hv_nhds : v =ᶠ[𝓝 t] fun u ↦ (α * Real.Gamma α)⁻¹ • ∫ θ in (0 : ℝ)..u, g θ := by
      filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
      dsimp only [v]
      congr 1
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hu.le] at hθ
      exact hg_eq θ hθ.1
    have hd_aux : HasDerivAt (fun u ↦ (α * Real.Gamma α)⁻¹ • ∫ θ in (0 : ℝ)..u, g θ)
        ((α * Real.Gamma α)⁻¹ • g t) t :=
      ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_smul (α * Real.Gamma α)⁻¹
    have hd := hd_aux.congr_of_eventuallyEq hv_nhds
    simpa only [v', hg_eq t ht.le] using hd
  have hv'_nhds : v' =ᶠ[𝓝 (1 : ℝ)] fun t ↦ (α * Real.Gamma α)⁻¹ • g t := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
    simp only [v', hg_eq t ht.le]
  have hv'1_deriv : HasDerivAt v' (-(2 • A (v' 1))) 1 := by
    have hd_smul : HasDerivAt (fun t ↦ (α * Real.Gamma α)⁻¹ • g t)
        ((α * Real.Gamma α)⁻¹ • -(((2 : ℝ) * 1) • A (g 1))) 1 :=
      (hg_deriv 1).const_smul (α * Real.Gamma α)⁻¹
    have hd := hd_smul.congr_of_eventuallyEq hv'_nhds
    refine hd.congr_deriv ?_
    have hv'1 : v' 1 = (α * Real.Gamma α)⁻¹ • g 1 := by
      dsimp only [v']
      rw [hg_eq 1 zero_le_one]
    rw [hv'1, mul_one, map_smul, smul_neg, two_smul ℝ, two_smul ℕ, smul_add]
  have hdv_nhds : deriv v =ᶠ[𝓝 (1 : ℝ)] v' := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact (hv_deriv t ht).deriv
  have hddv1 : deriv (deriv v) 1 = deriv v' 1 := hdv_nhds.deriv_eq
  have hdv1 : deriv v 1 = v' 1 := (hv_deriv 1 zero_lt_one).deriv
  have hne : deriv v' 1 + ((1 : ℝ) ^ ((1 - α) / α)) • A (v' 1) ≠ 0 := by
    rw [hv'1_deriv.deriv, Real.one_rpow, one_smul]
    intro h0
    have hAv : A (v' 1) = 0 := by
      have h1 : -(2 • A (v' 1)) + A (v' 1) = -(A (v' 1)) := by
        rw [two_smul]
        abel
      rw [h1, neg_eq_zero] at h0
      exact h0
    have hc_ne : (α * Real.Gamma α)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_pos (by norm_num [α]) (Real.Gamma_pos_of_pos (by norm_num [α]))).ne'
    have hexp1 : NormedSpace.exp (-(((1 : ℝ) ^ (1 / α)) • A)) =
        diagFinTwo (Real.exp (-1)) (Real.exp (-4)) := by
      rw [Real.one_rpow, one_smul, show -A = (-1 : ℝ) • diagFinTwo 1 4 by
        dsimp only [A]; rw [neg_smul, one_smul], exp_smul_diagFinTwo_one_four]
      norm_num
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hAv
    simp only [v', hexp1, A, map_smul, diagFinTwo_apply, φ, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, mul_one, one_mul, WithLp.ofLp_zero, Pi.zero_apply] at h00
    exact mul_ne_zero hc_ne (Real.exp_ne_zero (-1)) h00
  have hne_ddv : deriv (deriv v) 1 + ((1 : ℝ) ^ ((1 - α) / α)) • A (deriv v 1) ≠ 0 := by
    rwa [hddv1, hdv1]
  have hrepaired : deriv (deriv v) 1 + (α⁻¹ * (1 : ℝ) ^ ((1 - α) / α)) • A (deriv v 1) = 0 := by
    rw [hddv1, hdv1, hv'1_deriv.deriv, Real.one_rpow, mul_one,
      show α⁻¹ = (2 : ℝ) by norm_num [α], two_smul ℝ, ← two_smul ℕ, neg_add_cancel]
  exact ⟨hv_deriv, hv'1_deriv, hne, hne_ddv, hrepaired⟩

/-- Statement discrepancy in ``–``: on `A = diagFinTwo 1 4`, `α = 1 / 2`, and
`φ = ![1, 0]`, there exists a smooth solution `vBad` to printed ``–`` (`vBad 0 =
0`, `deriv vBad 0 = (α * Real.Gamma α)⁻¹ • φ`, and `HasDerivAt (deriv vBad) (-(t ^ ((1 - α) / α) •
A (deriv vBad t))) t` for all `t > 0`), yet `vBad t` converges as `t → ∞` to
`(2 : ℝ) ^ (1 / 2 : ℝ) • ((A ^ (-α)) φ) = Real.sqrt 2 • ((A ^ (-α)) φ) ≠ (A ^ (-α)) φ`. -/
theorem counterexample_eq70_wrong_limit :
    let A := diagFinTwo 1 4
    let α : ℝ := 1 / 2
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ vBad : ℝ → EuclideanSpace ℝ (Fin 2),
      vBad 0 = 0 ∧
      deriv vBad 0 = (α * Real.Gamma α)⁻¹ • φ ∧
      (∀ t > 0, HasDerivAt (deriv vBad) (-((t ^ ((1 - α) / α)) • A (deriv vBad t))) t) ∧
      Tendsto vBad atTop (𝓝 ((2 : ℝ) ^ (1 / 2 : ℝ) • ((A ^ (-α)) φ))) ∧
      Real.sqrt 2 • ((A ^ (-α)) φ) ≠ (A ^ (-α)) φ ∧
      ¬ Tendsto vBad atTop (𝓝 ((A ^ (-α)) φ)) := by
  intro A α φ
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((α * s ^ 2) • A)) φ
  let vBad : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(t • A (g t))) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ -(α * s ^ 2)) (-t) t := by
      have hd := ((hasDerivAt_pow 2 t).const_mul α).fun_neg
      refine hd.congr_deriv ?_
      dsimp [α]
      ring
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) φ)
        (A (NormedSpace.exp ((-(α * t ^ 2)) • A) φ)) (-(α * t ^ 2)) := by
      have h := (hasDerivAt_exp_smul_const' A (-(α * t ^ 2))).clm_apply (hasDerivAt_const _ φ)
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using h
    have hcomp_base := (hexp.scomp t hsq).const_smul (α * Real.Gamma α)⁻¹
    have hfun : ((α * Real.Gamma α)⁻¹ •
        ((fun u : ℝ ↦ NormedSpace.exp (u • A) φ) ∘ fun s : ℝ ↦ -(α * s ^ 2))) = g := by
      funext s
      simp only [Pi.smul_apply, Function.comp_def, g, neg_smul]
    have hcomp : HasDerivAt g
        ((α * Real.Gamma α)⁻¹ • ((-t) • A (NormedSpace.exp ((-(α * t ^ 2)) • A) φ))) t := by
      rwa [hfun] at hcomp_base
    refine hcomp.congr_deriv ?_
    simp only [g, neg_smul, map_smul, smul_neg, smul_comm (α * Real.Gamma α)⁻¹ t]
  have hg_cont : Continuous g :=
    Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt
  have hv_deriv_eq : deriv vBad = g := by
    funext t
    exact (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.deriv
  have hv0 : vBad 0 = 0 := by simp [vBad]
  have hdv0 : deriv vBad 0 = (α * Real.Gamma α)⁻¹ • φ := by
    rw [hv_deriv_eq]
    dsimp only [g]
    rw [zero_pow two_ne_zero, mul_zero, zero_smul, neg_zero, NormedSpace.exp_zero,
      one_apply_eq_self]
  have hode : ∀ t > 0,
      HasDerivAt (deriv vBad) (-((t ^ ((1 - α) / α)) • A (deriv vBad t))) t := by
    intro t _
    rw [hv_deriv_eq, show (1 - α) / α = 1 by norm_num [α], Real.rpow_one]
    exact hg_deriv t
  have hg_eval : ∀ s : ℝ, g s = ((α * Real.Gamma α)⁻¹ * Real.exp (-(α * s ^ 2))) • φ := by
    intro s
    dsimp only [g]
    have harg : -((α * s ^ 2) • A) = (-(α * s ^ 2)) • diagFinTwo 1 4 := by
      dsimp only [A]; rw [neg_smul]
    rw [harg, exp_smul_diagFinTwo_one_four]
    ext i
    fin_cases i <;> simp [φ]
  have hgauss_val : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s ^ 2)) =
      (α * Real.Gamma α) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := α)
      two_pos (by norm_num) (by norm_num [α])
    have hcongr : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s ^ 2)) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ (0 : ℝ) * Real.exp (-α * s ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [Real.rpow_zero, one_mul, Real.rpow_two, neg_mul]
    rw [hcongr, hgam]
    have h2 : α ^ (-(0 + 1) / (2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show -(0 + 1) / (2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        show α = (2 : ℝ)⁻¹ by norm_num [α], Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    rw [h2]
    dsimp [α]
    ring_nf
  have hgauss_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(α * s ^ 2))) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hgauss_val]
    have hgam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num [α])
    have h2_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
    have hα_pos : 0 < α := by norm_num [α]
    positivity
  have hrpow_φ : (A ^ (-α)) φ = φ := by
    rw [rpow_diagFinTwo_one_four]
    ext i
    fin_cases i <;> simp [φ]
  have htendsto : Tendsto vBad atTop (𝓝 ((2 : ℝ) ^ (1 / 2 : ℝ) • ((A ^ (-α)) φ))) := by
    have hv_eq : vBad = fun t : ℝ ↦
        ((α * Real.Gamma α)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(α * s ^ 2))) • φ := by
      funext t
      dsimp only [vBad]
      simp_rw [hg_eval]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
    rw [hv_eq]
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(α * s ^ 2)))
        atTop (𝓝 ((α * Real.Gamma α) * (2 : ℝ) ^ (1 / 2 : ℝ))) := by
      rw [← hgauss_val]
      exact intervalIntegral_tendsto_integral_Ioi 0 hgauss_int tendsto_id
    have hc_ne : α * Real.Gamma α ≠ 0 :=
      (mul_pos (by norm_num [α]) (Real.Gamma_pos_of_pos (by norm_num [α]))).ne'
    have hlim_sc : Tendsto
        (fun t : ℝ ↦ (α * Real.Gamma α)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(α * s ^ 2)))
        atTop (𝓝 ((2 : ℝ) ^ (1 / 2 : ℝ))) := by
      have h := hlim_int.const_mul (α * Real.Gamma α)⁻¹
      rwa [inv_mul_cancel_left₀ hc_ne] at h
    rw [hrpow_φ]
    exact hlim_sc.smul_const φ
  have hsqrt_ne : Real.sqrt 2 • ((A ^ (-α)) φ) ≠ (A ^ (-α)) φ := by
    rw [hrpow_φ]
    intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    simp [φ] at h0
  have hnot_lim : ¬ Tendsto vBad atTop (𝓝 ((A ^ (-α)) φ)) := by
    intro hlim
    have heq := tendsto_nhds_unique htendsto hlim
    rw [← Real.sqrt_eq_rpow] at heq
    exact hsqrt_ne heq
  exact ⟨vBad, hv0, hdv0, hode, htendsto, hsqrt_ne, hnot_lim⟩

end Erratum2SecondOrderODE

section Erratum3EPPositivitySigns

/-- Statement discrepancy in `` (necessity failure against Section 4.3): on
`A = diagFinTwo 1 4` with `δ = minEigenvalue A hA = 1`, `α = 1 / 2`, and the Section 4.3 midpoint
quadrature `w = 1, θ = 1 / 2` (`a = -1 / 2`, `b = 1 / 2`, `c = 1 / 2`, `d = 1 / 2`), printed
`` fails (`a - δ * b < 0` and `¬ (0 < c - δ * d)`), yet `0 ≤ a • 1 + b • A` and
`IsStrictlyPositive (c • 1 + d • A)`. -/
theorem counterexample_eq35_quadrature_violates_printed :
    let A := diagFinTwo 1 4
    let hA := diagFinTwo_one_four_isSelfAdjoint
    let δ := minEigenvalue A hA
    let α : ℝ := 1 / 2
    let w : ℝ := 1
    let θ : ℝ := 1 / 2
    let a : ℝ := -(α * w * δ)
    let b : ℝ := α * w
    let c : ℝ := δ * (1 - θ)
    let d : ℝ := θ
    a - δ * b < 0 ∧ ¬ (0 < c - δ * d) ∧
      0 ≤ a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + b • A ∧
      IsStrictlyPositive
        (c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + d • A) := by
  intro A hA δ α w θ a b c d
  have hδ : δ = 1 := diagFinTwo_one_four_minEigenvalue
  have hδA : δ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ A :=
    minEigenvalue_smul_one_le A hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [a, b, α, w, hδ]
  · norm_num [c, d, θ, hδ]
  · exact smul_one_add_smul_nonneg_of_bounds hA hδA
      (by norm_num [b, α, w]) (by norm_num [a, b, α, w, hδ])
  · exact isStrictlyPositive_smul_one_add_smul_of_bounds hA hδA
      (by norm_num [d, θ]) (by norm_num [c, d, θ, hδ])

/-- Statement discrepancy in `` (sufficiency failure for signed coefficients): on
`A = diagFinTwo 1 4` with `δ = minEigenvalue A hA = 1` and `a = 2, b = -1, c = 0, d = -1`,
printed `` holds (`0 ≤ a - δ * b` and `0 < c - δ * d`), yet neither
`0 ≤ a • 1 + b • A` nor `IsStrictlyPositive (c • 1 + d • A)` holds. -/
theorem counterexample_eq35_printed_allows_nonpositive :
    let A := diagFinTwo 1 4
    let hA := diagFinTwo_one_four_isSelfAdjoint
    let δ := minEigenvalue A hA
    let a : ℝ := 2
    let b : ℝ := -1
    let c : ℝ := 0
    let d : ℝ := -1
    0 ≤ a - δ * b ∧ 0 < c - δ * d ∧
      ¬ (0 ≤ a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + b • A) ∧
      ¬ IsStrictlyPositive
          (c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + d • A) := by
  intro A hA δ a b c d
  have hδ : δ = 1 := diagFinTwo_one_four_minEigenvalue
  refine ⟨by norm_num [a, b, hδ], by norm_num [c, d, hδ], ?_, ?_⟩
  · intro hnn
    have hpos := (nonneg_iff_isPositive.mp hnn).re_inner_nonneg_left basisVecOne
    simp only [RCLike.re_to_real, add_apply, smul_apply, one_apply_eq_self, A, a, b,
      diagFinTwo_apply, basisVecOne, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    linarith
  · intro hsp
    have hpos := (nonneg_iff_isPositive.mp hsp.nonneg).re_inner_nonneg_left basisVecZero
    simp only [RCLike.re_to_real, add_apply, smul_apply, one_apply_eq_self, A, c, d,
      diagFinTwo_apply, basisVecZero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    linarith

end Erratum3EPPositivitySigns

section Erratum4DummyVariableTheta

/-- Statement discrepancy in ``: on `A = diagFinTwo 1 4` with `δ = 1`, `α = 1 / 2`, and
`φ = ![0, 1]`, for `v` defined by ``, at `t = 1 / 2` the printed residual
`(θ • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t)` vanishes if and only if `θ = t`
(in particular it is nonzero at `θ = 0`, while replacing `θ` by `t` gives `0`), and `v` satisfies
`v 0 = (δ ^ (-α)) • φ` (``) and `v 1 = (A ^ (-α)) φ`. -/
theorem counterexample_eq73_theta_vs_t :
    let A := diagFinTwo 1 4
    let δ : ℝ := 1
    let α : ℝ := 1 / 2
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      NormedSpace.exp (-((α * Real.log δ) • 1 +
        α • ∫ u in (0 : ℝ)..s, (A - δ • 1) * Ring.inverse (u • (A - δ • 1) + δ • 1))) φ
    let t : ℝ := 1 / 2
    let θ₀ : ℝ := 0
    v 0 = (δ ^ (-α)) • φ ∧
      v 1 = (A ^ (-α)) φ ∧
      (θ₀ • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t) ≠ 0 ∧
      (t • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t) = 0 ∧
      ∀ θ : ℝ, ((θ • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t) = 0 ↔ θ = t) := by
  intro A δ α φ v t θ₀
  have hv_explicit : ∀ s > (-1 / 4 : ℝ), v s = ((3 * s + 1) ^ (-α)) • φ := by
    intro s hs
    have h3s : 0 < 3 * s + 1 := by linarith
    have hint_eq : ∫ u in (0 : ℝ)..s,
        (A - δ • 1) * Ring.inverse (u • (A - δ • 1) + δ • 1) =
        (∫ u in (0 : ℝ)..s, 3 / (3 * u + 1)) • diagFinTwo 0 1 := by
      have hcongr : ∫ u in (0 : ℝ)..s,
          (A - δ • 1) * Ring.inverse (u • (A - δ • 1) + δ • 1) =
          ∫ u in (0 : ℝ)..s, (3 / (3 * u + 1)) • diagFinTwo 0 1 := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu_lo : -1 / 4 ≤ u := by
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIcc_of_le h0s] at hu; linarith [hu.1]
          · rw [Set.uIcc_of_ge hs0] at hu; linarith [hu.1]
        have h3u : 3 * u + 1 ≠ 0 := by linarith
        have hsub : A - δ • 1 = diagFinTwo 0 3 := by
          ext x i; fin_cases i <;> simp [A, δ]; ring
        have hpen : u • (A - δ • 1) + δ • 1 = diagFinTwo 1 (3 * u + 1) := by
          ext x i; fin_cases i <;> simp [A, δ]; ring
        rw [hpen, hsub, ringInverse_diagFinTwo one_ne_zero h3u]
        ext x i
        fin_cases i <;> simp [mul_apply_eq_comp, div_eq_mul_inv]; ring
      rw [hcongr, intervalIntegral.integral_smul_const]
    have hlog_int : ∫ u in (0 : ℝ)..s, 3 / (3 * u + 1) = Real.log (3 * s + 1) := by
      have hd : ∀ u ∈ Set.uIcc 0 s,
          HasDerivAt (fun x : ℝ ↦ Real.log (3 * x + 1)) (3 / (3 * u + 1)) u := by
        intro u hu
        have hu_pos : 0 < 3 * u + 1 := by
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIcc_of_le h0s] at hu; linarith [hu.1]
          · rw [Set.uIcc_of_ge hs0] at hu; linarith [hu.1]
        have hlin : HasDerivAt (fun x : ℝ ↦ 3 * x + 1) 3 u := by
          simpa using ((hasDerivAt_id' u).const_mul 3).add_const 1
        simpa [div_eq_inv_mul, mul_comm] using hlin.log hu_pos.ne'
      have hint_iv : IntervalIntegrable (fun u : ℝ ↦ 3 / (3 * u + 1)) volume 0 s := by
        refine (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_).intervalIntegrable
        rcases le_total 0 s with h0s | hs0
        · rw [Set.uIcc_of_le h0s] at hu; linarith [hu.1]
        · rw [Set.uIcc_of_ge hs0] at hu; linarith [hu.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_iv]
      simp
    dsimp only [v]
    have hlog1 : Real.log δ = 0 := by simp [δ]
    rw [hlog1, mul_zero,
      zero_smul ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      zero_add, hint_eq, hlog_int, smul_smul]
    have hexp_op : -((α * Real.log (3 * s + 1)) • diagFinTwo 0 1) =
        diagFinTwo 0 (-(α * Real.log (3 * s + 1))) := by
      ext x i; fin_cases i <;> simp
    rw [hexp_op, exp_diagFinTwo,
      show -(α * Real.log (3 * s + 1)) = Real.log (3 * s + 1) * (-α) by ring,
      ← Real.rpow_def_of_pos h3s]
    ext i
    fin_cases i <;> simp [φ]
  have hv0 : v 0 = (δ ^ (-α)) • φ := by
    rw [hv_explicit 0 (by norm_num)]
    simp [δ]
  have hv1 : v 1 = (A ^ (-α)) φ := by
    rw [hv_explicit 1 (by norm_num), rpow_diagFinTwo_one_four]
    ext i
    fin_cases i <;> simp [φ]; norm_num
  have hderiv_t : HasDerivAt v ((-(3 / 5 : ℝ) * (5 / 2 : ℝ) ^ (-α)) • φ) t := by
    have heq_nhds : v =ᶠ[𝓝 t] fun s ↦ ((3 * s + 1) ^ (-α)) • φ := by
      filter_upwards [Ioi_mem_nhds (by norm_num [t] : (-1 / 4 : ℝ) < t)] with s hs
      exact hv_explicit s hs
    have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s + 1) 3 t := by
      simpa using ((hasDerivAt_id' t).const_mul 3).add_const 1
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ (-α))
        ((-α) * (3 * t + 1) ^ (-α - 1)) (3 * t + 1) :=
      Real.hasDerivAt_rpow_const (Or.inl (by norm_num [t]))
    have hsc := (hrp.comp t hlin).smul_const φ
    refine (hsc.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
    congr 1
    have h3t : 3 * t + 1 = 5 / 2 := by norm_num [t]
    have hsub1 : (5 / 2 : ℝ) ^ (-α - 1) = (5 / 2 : ℝ) ^ (-α) * (2 / 5 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 2), Real.rpow_neg_one]
      norm_num
    rw [h3t, hsub1]
    dsimp [α]
    ring
  have hv_t : v t = ((5 / 2 : ℝ) ^ (-α)) • φ := by
    rw [hv_explicit t (by norm_num [t]), show 3 * t + 1 = 5 / 2 by norm_num [t]]
  have hres : ∀ θ : ℝ,
      (θ • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t) =
        ((9 / 10 : ℝ) * (5 / 2 : ℝ) ^ (-α) * (1 - 2 * θ)) • φ := by
    intro θ
    have hAφ : (A - δ • 1) φ = (3 : ℝ) • φ := by
      ext i; fin_cases i <;> simp [A, δ, φ]; norm_num
    have hPφ : (θ • (A - δ • 1) + δ • 1) φ = (3 * θ + 1) • φ := by
      ext i; fin_cases i <;> simp [A, δ, φ]; ring
    rw [hderiv_t.deriv, hv_t, map_smul, map_smul, hAφ, hPφ, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    congr 1
    dsimp [α]
    ring
  have hφ_ne : φ ≠ 0 := basisVecOne_ne_zero
  have hiff : ∀ θ : ℝ,
      ((θ • (A - δ • 1) + δ • 1) (deriv v t) + α • (A - δ • 1) (v t) = 0 ↔ θ = t) := by
    intro θ
    rw [hres θ, smul_eq_zero, or_iff_left hφ_ne]
    have hc_pos : 0 < (9 / 10 : ℝ) * (5 / 2 : ℝ) ^ (-α) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    rw [mul_eq_zero, or_iff_right hc_pos.ne']
    dsimp [t]
    constructor <;> intro h <;> linarith
  exact ⟨hv0, hv1, (hiff θ₀).not.mpr (by norm_num [θ₀, t]), (hiff t).mpr rfl, hiff⟩

end Erratum4DummyVariableTheta

end Papers.arxiv_2105_10432
