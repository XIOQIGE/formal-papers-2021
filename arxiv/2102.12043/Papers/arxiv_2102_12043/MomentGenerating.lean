module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Sketches
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Moment Generating Function and Exact Finite-`n` Moments

This module establishes Sections 4.1–4.3 and the finite-`n` moment expansion of Section 4.9 of
`arXiv:2102.12043`:

- `expected_mgf_eq_double_sum_of_symmetric`: cancellation of `z''` under sign-symmetric couplings
  (Section 4.2, Eq. 25–26, line 300).
- `sketchExpG`, `sketchExpF`, `sketchExpC`, `sketchMGF`: the sketch form of the moment-generating
  function `𝔼_J[⟨e^{iλ H / n}⟩]` (Section 4.2, Eq. `eq:momentGeneratingFinalForm`, line 358).
- `expected_mgf_eq_sketchMGF_of_hasLaw` and `expected_mgf_eq_sketchMGF`: exact Gaussian MGF
  identity for both arbitrary probability spaces (`iIndepFun` + `HasLaw`) and the canonical
  `couplingMeasure`.
- `expected_moment_eq_iteratedDeriv_mgf_of_hasLaw` and `expected_moment_eq_iteratedDeriv_mgf`:
  Leibniz differentiation under the expectation `𝔼_J[⟨(H/n)^m⟩] = (-i ∂_λ)^m M(λ)|_{λ=0}`
  (Section 4.1, Eq. `eq:momentDefn`, line 276).
- `iteratedDeriv_exp_quadratic_zero`, `expected_moment_eq_sketch_sum`, `expected_first_moment_eq`,
  and `expected_second_moment_eq`: exact finite-`n` formulas for the first moment (line 366),
  second moment (line 371), and all higher `m`-th moments (Section 4.9).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex MeasureTheory ProbabilityTheory

/-! ### Sketch-form MGF definitions -/

/-- Constant-in-`λ` exponent `-∑_{q=1}^d γ^2 g_q(n_*) σ_q^2 / (2 n^{q-1})` in
Eq. `eq:momentGeneratingFinalForm`. -/
noncomputable def sketchExpG (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ) (n : ℕ) (m : Sketch) : ℂ :=
  -∑ q ∈ Finset.Icc 1 d,
    (((γ ^ 2 * gSketch q m * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q - 1))) : ℝ) : ℂ))

/-- Expansion of `sketchExpG`. -/
theorem sketchExpG_eq_neg_sum (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ) (n : ℕ) (m : Sketch) :
    sketchExpG d σ γ n m =
      -∑ q ∈ Finset.Icc 1 d,
        (((γ ^ 2 * gSketch q m * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q - 1))) : ℝ) : ℂ)) := by rfl

/-- Linear-in-`λ` coefficient `-∑_{q=1}^d γ f_q(n_*) σ_q^2 / n^q` in
Eq. `eq:momentGeneratingFinalForm`. -/
noncomputable def sketchExpF (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ) (n : ℕ) (m : Sketch) : ℂ :=
  -∑ q ∈ Finset.Icc 1 d,
    (((γ * fSketch q m * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ))

/-- Expansion of `sketchExpF`. -/
theorem sketchExpF_eq_neg_sum (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ) (n : ℕ) (m : Sketch) :
    sketchExpF d σ γ n m =
      -∑ q ∈ Finset.Icc 1 d,
        (((γ * fSketch q m * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ)) := by rfl

/-- Quadratic-in-`λ` coefficient `-∑_{q=1}^d C(n, q) σ_q^2 / (2 n^{q+1})` in
Eq. `eq:momentGeneratingFinalForm`. -/
noncomputable def sketchExpC (d : ℕ) (σ : ℕ → ℝ) (n : ℕ) : ℂ :=
  -∑ q ∈ Finset.Icc 1 d,
    ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) : ℝ) : ℂ)

/-- Expansion of `sketchExpC`. -/
theorem sketchExpC_eq_neg_sum (d : ℕ) (σ : ℕ → ℝ) (n : ℕ) :
    sketchExpC d σ n =
      -∑ q ∈ Finset.Icc 1 d,
        ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) : ℝ) : ℂ) := by rfl

/-- Exact sketch representation of the moment-generating function `𝔼_J[⟨e^{iλ H / n}⟩]`
(Section 4.2, Eq. `eq:momentGeneratingFinalForm`, line 358). -/
noncomputable def sketchMGF (d : ℕ) (σ : ℕ → ℝ) (β γ lam : ℝ) (n : ℕ) : ℂ :=
  ∑ m ∈ validSketches n,
    ((Nat.multinomial Finset.univ m : ℕ) : ℂ) *
      Complex.exp (sketchExpG d σ γ n m + (lam : ℂ) * sketchExpF d σ γ n m +
        (lam : ℂ) ^ 2 * sketchExpC d σ n) *
      ∏ p : SketchLabel, qWeight β p ^ m p

/-- Expansion of `sketchMGF`. -/
theorem sketchMGF_eq_sum (d : ℕ) (σ : ℕ → ℝ) (β γ lam : ℝ) (n : ℕ) :
    sketchMGF d σ β γ lam n =
      ∑ m ∈ validSketches n,
        ((Nat.multinomial Finset.univ m : ℕ) : ℂ) *
          Complex.exp (sketchExpG d σ γ n m + (lam : ℂ) * sketchExpF d σ γ n m +
            (lam : ℂ) ^ 2 * sketchExpC d σ n) *
          ∏ p : SketchLabel, qWeight β p ^ m p := by rfl

/-! ### Gaussian characteristic function and symmetric-coupling reduction -/

/-- Characteristic function identity for centered real Gaussians (Section 4.2, line 312):
`𝔼_{J ~ N(0, v)}[e^{i c J}] = e^{-v c^2 / 2}`. -/
theorem integral_exp_I_mul_gaussianReal (v : NNReal) (c : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) ∂(gaussianReal 0 v) =
      Complex.exp (-((((v : ℝ) * c ^ 2 / 2 : ℝ) : ℂ))) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v) c
  rw [MeasureTheory.charFun_apply_real] at hcf
  have harg : (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) =
      (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I)) := by
    ext x; ring_nf
  rw [harg, hcf]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  push_cast; ring

/-- Characteristic function identity for any random variable with law `gaussianReal 0 v`. -/
theorem integral_exp_I_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (c : ℂ) * (X ω : ℂ)) ∂P =
      Complex.exp (-((((v : ℝ) * c ^ 2 / 2 : ℝ) : ℂ))) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint := MeasureTheory.integral_map hX.aemeasurable hcont.aestronglyMeasurable
  rw [hX.map_eq] at hint
  exact hint.symm.trans (integral_exp_I_mul_gaussianReal v c)

/-- Under sign-flip symmetric coupling laws (where `(z''_S J_S)_S` has the same distribution as
`(J_S)_S` for every `z''`), `z''` drops out of the expected MGF (Section 4.2, line 300). -/
theorem expected_mgf_eq_double_sum_of_symmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {J : SpinSubset n d → Ω → ℝ}
    (hmeas : ∀ S, Measurable (J S))
    (hsym : ∀ z'' : SpinConfig n,
      IdentDistrib (fun ω (S : SpinSubset n d) ↦ spinProd S.1 z'' * J S ω)
        (fun ω (S : SpinSubset n d) ↦ J S ω) P P)
    (β γ lam : ℝ) :
    ∫ ω, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) •
          scaledHamiltonian n d (fun S ↦ J S ω))) ∂P =
      ∑ z : SpinConfig n, ∑ z' : SpinConfig n,
        (∫ ω, Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S ω *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) ∂P) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z') := by
  simp_rw [qaoaExpect_exp_eq_sum_triple]
  rw [integral_const_mul]
  have hint_exp : ∀ (z z' z'' : SpinConfig n),
      Integrable (fun ω ↦
        Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z')) P := by
    intro z z' z''
    refine Integrable.of_bound ?_
        ‖NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z'‖ ?_
    · have hcont : Continuous (fun (J' : SpinSubset n d → ℝ) ↦
          Complex.exp (Complex.I * ∑ S : SpinSubset n d,
            (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J' S) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
          (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z')) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun S _ ↦ Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_const.mul (continuous_apply S))).mul
              continuous_const)))).mul continuous_const
      exact (hcont.measurable.comp (Measurable.of_eval hmeas)).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      rw [norm_mul]
      have harg : Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ) =
          (((∑ S : SpinSubset n d,
            (n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sum, mul_comm]
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_finsetSum _ fun z _ ↦
    integrable_finsetSum _ fun z' _ ↦ integrable_finsetSum _ fun z'' _ ↦ hint_exp z z' z'']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_finsetSum _ fun z' _ ↦ integrable_finsetSum _ fun z'' _ ↦ hint_exp z z' z'']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [integral_finsetSum _ fun z'' _ ↦ hint_exp z z' z'']
  have hconst : ∀ z'' : SpinConfig n,
      ∫ ω, Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z') ∂P =
      (∫ ω, Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S ω *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) ∂P) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z') := by
    intro z''
    rw [integral_mul_const]
    congr 1
    let g : (SpinSubset n d → ℝ) → ℂ := fun J' ↦
      Complex.exp (Complex.I * ∑ S : SpinSubset n d,
        (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J' S *
          (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ))
    have hg : Continuous g :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun S _ ↦ Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_apply S)).mul continuous_const)))
    exact ((hsym z'').comp hg.measurable).integral_eq
  rw [Finset.sum_congr rfl fun z'' _ ↦ hconst z'', Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  have hcancel : (((2 : ℝ) ^ n)⁻¹ : ℂ) * ((2 ^ n : ℕ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  rw [hcancel, one_mul]

/-! ### Exact Gaussian MGF identity (Section 4.2, Eq. `eq:momentGeneratingFinalForm`) -/

private lemma rpow_one_sub_div_two_sq {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q) :
    ((n : ℝ) ^ ((1 - (q : ℝ)) / 2)) ^ 2 = ((n : ℝ) ^ (q - 1))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 - (q : ℝ)) / 2)) 2, ← Real.rpow_mul hn_pos.le]
  have hexp : (1 - (q : ℝ)) / 2 * (2 : ℕ) = -((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq]; push_cast; ring
  rw [hexp, Real.rpow_neg hn_pos.le, Real.rpow_natCast]

/-- Exact Gaussian MGF identity (Section 4.2, Eq. `eq:momentGeneratingFinalForm`, line 358)
for any probability space carrying independent centered Gaussian couplings
`J_S ~ N(0, σ_{|S|}^2)`. -/
theorem expected_mgf_eq_sketchMGF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) (σ : ℕ → ℝ)
    {J : SpinSubset n d → Ω → ℝ}
    (hIndep : iIndepFun J P)
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (β γ lam : ℝ) :
    ∫ ω, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) •
          scaledHamiltonian n d (fun S ↦ J S ω))) ∂P =
      sketchMGF d σ β γ lam n := by
  simp_rw [qaoaExpect_exp_eq_sum_triple]
  rw [integral_const_mul]
  let cCoeff (z z' z'' : SpinConfig n) (S : SpinSubset n d) : ℝ :=
    (n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * spinProd S.1 z'' *
      (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ))
  have hint_triple : ∀ z z' z'' : SpinConfig n,
      Integrable (fun ω ↦
        Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z')) P := by
    intro z z' z''
    refine Integrable.of_bound ?_
      ‖NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z'‖ ?_
    · have hmeas_pi : AEMeasurable (fun ω (S : SpinSubset n d) ↦ J S ω) P :=
        AEMeasurable.of_eval fun S ↦ (hLaw S).aemeasurable
      have hcont : Continuous (fun (J' : SpinSubset n d → ℝ) ↦
          Complex.exp (Complex.I * ∑ S : SpinSubset n d,
            (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J' S) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
          (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z')) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun S _ ↦ Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_const.mul (continuous_apply S))).mul
              continuous_const)))).mul continuous_const
      exact hcont.measurable.comp_aemeasurable hmeas_pi |>.aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      rw [norm_mul]
      have harg : Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ) =
          (((∑ S : SpinSubset n d,
            (n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sum, mul_comm]
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_finsetSum _ fun z _ ↦
    integrable_finsetSum _ fun z' _ ↦ integrable_finsetSum _ fun z'' _ ↦ hint_triple z z' z'']
  -- Evaluate each `(z, z', z'')` integral via independence + Gaussian characteristic function
  have heval : ∀ z z' z'' : SpinConfig n,
      ∫ ω, Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) ∂P =
        Complex.exp (sketchExpG d σ γ n (pairSketch z z') +
          (lam : ℂ) * sketchExpF d σ γ n (pairSketch z z') +
          (lam : ℂ) ^ 2 * sketchExpC d σ n) := by
    intro z z' z''
    have hprod : (fun ω ↦ Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ))) =
        (fun ω ↦ ∏ S : SpinSubset n d,
          Complex.exp (Complex.I * (cCoeff z z' z'' S : ℂ) * (J S ω : ℂ))) := by
      ext ω
      rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      congr 1
      dsimp only [cCoeff]
      push_cast; ring
    rw [hprod]
    let gS : SpinSubset n d → ℝ → ℂ := fun S x ↦
      Complex.exp (Complex.I * (cCoeff z z' z'' S : ℂ) * (x : ℂ))
    have hgS_meas : ∀ S : SpinSubset n d, AEStronglyMeasurable (gS S) (P.map (J S)) := fun S ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    change ∫ ω, ∏ S : SpinSubset n d, gS S (J S ω) ∂P = _
    rw [hIndep.integral_fun_prod_comp (fun S ↦ (hLaw S).aemeasurable) hgS_meas]
    dsimp only [gS]
    have hfac : ∀ S : SpinSubset n d,
        ∫ ω, Complex.exp (Complex.I * (cCoeff z z' z'' S : ℂ) * (J S ω : ℂ)) ∂P =
          Complex.exp (-((((σ S.1.card) ^ 2 *
            (((n : ℝ) ^ (S.1.card - 1))⁻¹ *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) ^ 2) / 2 : ℝ) : ℂ))) := by
      intro S
      rw [integral_exp_I_mul_of_hasLaw (hLaw S)]
      congr 2
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      have hc2 : (cCoeff z z' z'' S) ^ 2 =
          ((n : ℝ) ^ (S.1.card - 1))⁻¹ *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) ^ 2 := by
        dsimp only [cCoeff]
        have hspin2 : (spinProd S.1 z'') ^ 2 = 1 := by rw [sq]; exact spinProd_mul_self S.1 z''
        rw [mul_pow, mul_pow, rpow_one_sub_div_two_sq hn S.2.1, hspin2, mul_one]
      rw [hc2]
    rw [Finset.prod_congr rfl fun S _ ↦ hfac S, ← Complex.exp_sum]
    congr 1
    -- Split `∑ S : SpinSubset n d` by cardinality `q ∈ Finset.Icc 1 d`
    rw [Finset.sum_neg_distrib, sketchExpG_eq_neg_sum, sketchExpF_eq_neg_sum,
      sketchExpC_eq_neg_sum]
    have hrhs : -∑ q ∈ Finset.Icc 1 d,
          (((γ ^ 2 * gSketch q (pairSketch z z') * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q -
            1))) : ℝ) : ℂ)) +
        (lam : ℂ) * (-∑ q ∈ Finset.Icc 1 d,
          (((γ * fSketch q (pairSketch z z') * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ))) +
        (lam : ℂ) ^ 2 * (-∑ q ∈ Finset.Icc 1 d,
          ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) : ℝ) : ℂ)) =
        -∑ q ∈ Finset.Icc 1 d,
          (((γ ^ 2 * gSketch q (pairSketch z z') * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q - 1))) +
            lam * (γ * fSketch q (pairSketch z z') * ((σ q) ^ 2 / (n : ℝ) ^ q)) +
            lam ^ 2 * ((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q +
              1))) : ℝ) : ℂ)) := by
      simp only [mul_neg, Finset.mul_sum, ← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      push_cast; ring
    rw [hrhs]
    congr 1
    -- Fiberwise sum over `S.1.card ∈ Finset.Icc 1 d`
    have hmaps : ∀ S ∈ (Finset.univ : Finset (SpinSubset n d)),
        S.1.card ∈ Finset.Icc 1 d := fun S _ ↦ Finset.mem_Icc.mpr S.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqd : q ≤ d := (Finset.mem_Icc.mp hq).2
    -- Biject fiber `{S : SpinSubset n d | S.1.card = q}` with `powersetCard q univ`
    have hfib : ∑ S ∈ (Finset.univ : Finset (SpinSubset n d)).filter (fun S ↦ S.1.card = q),
        ((((σ S.1.card) ^ 2 *
          (((n : ℝ) ^ (S.1.card - 1))⁻¹ *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) ^ 2) / 2 : ℝ) : ℂ)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
          ((((σ q) ^ 2 *
            (((n : ℝ) ^ (q - 1))⁻¹ *
              (γ * (spinProd S z - spinProd S z') + lam / (n : ℝ)) ^ 2) / 2 : ℝ) : ℂ)) := by
      refine Finset.sum_bij (fun S _ ↦ S.1)
        (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
        (fun S hS ↦ by
          have hcard := (Finset.mem_powersetCard.mp hS).2
          exact ⟨⟨S, hcard ▸ hq1, hcard ▸ hqd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, rfl⟩)
        (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2])
    rw [hfib, ← Complex.ofReal_sum]
    congr 1
    have hexpand : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        (σ q) ^ 2 * (((n : ℝ) ^ (q - 1))⁻¹ *
          (γ * (spinProd S z - spinProd S z') + lam / (n : ℝ)) ^ 2) / 2 =
        ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q - 1))) *
          (γ ^ 2 * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
            (spinProd S z - spinProd S z') ^ 2) +
          (2 * γ * lam / (n : ℝ)) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
            (spinProd S z - spinProd S z')) +
          (lam ^ 2 / (n : ℝ) ^ 2) * (∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
            (1 : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      ring
    rw [hexpand, sum_sq_sub_spinProd_eq_gSketch, sum_sub_spinProd_eq_fSketch,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hpow1 : (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hq1]
    have hpow2 : (n : ℝ) ^ (q + 1) = (n : ℝ) ^ (q - 1) * (n : ℝ) ^ 2 := by
      rw [← pow_add, show q - 1 + 2 = q + 1 by omega]
    rw [hpow1, hpow2]
    field_simp [hn0]
  -- Finish summing over `z, z', z''` and pass to `validSketches n`
  have hinner : ∀ z : SpinConfig n,
      ∫ ω, ∑ z' : SpinConfig n, ∑ z'' : SpinConfig n,
        Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S ω) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z') ∂P =
      ((2 ^ n : ℕ) : ℂ) * ∑ z' : SpinConfig n,
        Complex.exp (sketchExpG d σ γ n (pairSketch z z') +
          (lam : ℂ) * sketchExpF d σ γ n (pairSketch z z') +
          (lam : ℂ) ^ 2 * sketchExpC d σ n) *
        ∏ p : SketchLabel, qWeight β p ^ pairSketch z z' p := by
    intro z
    rw [integral_finsetSum _ fun z' _ ↦ integrable_finsetSum _ fun z'' _ ↦ hint_triple z z' z'']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [integral_finsetSum _ fun z'' _ ↦ hint_triple z z' z'']
    simp_rw [integral_mul_const, heval, mixer_weight_prod_eq, prod_qWeight_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun z _ ↦ hinner z, ← Finset.mul_sum, ← mul_assoc]
  have hcancel : (((2 : ℝ) ^ n)⁻¹ : ℂ) * ((2 ^ n : ℕ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  rw [hcancel, one_mul]
  rw [sum_pairSketch_eq (F := fun m ↦
    Complex.exp (sketchExpG d σ γ n m + (lam : ℂ) * sketchExpF d σ γ n m +
      (lam : ℂ) ^ 2 * sketchExpC d σ n) *
    ∏ p : SketchLabel, qWeight β p ^ m p)]
  rw [sketchMGF_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nsmul_eq_mul, mul_assoc]

/-- Exact Gaussian MGF identity for the canonical `couplingMeasure n d σ` (Section 4.2,
Eq. `eq:momentGeneratingFinalForm`, line 358). -/
theorem expected_mgf_eq_sketchMGF {n d : ℕ} (hn : 0 < n) (σ : ℕ → ℝ) (β γ lam : ℝ) :
    ∫ J, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J))
      ∂(couplingMeasure n d σ) = sketchMGF d σ β γ lam n := by
  have hIndep : iIndepFun (fun S (J : SpinSubset n d → ℝ) ↦ J S) (couplingMeasure n d σ) := by
    rw [couplingMeasure_eq_pi]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hLaw : ∀ S : SpinSubset n d,
      HasLaw (fun J : SpinSubset n d → ℝ ↦ J S)
        (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (couplingMeasure n d σ) := by
    intro S
    rw [couplingMeasure_eq_pi]
    exact (MeasureTheory.measurePreserving_eval
      (fun S : SpinSubset n d ↦ gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) S).hasLaw
  exact expected_mgf_eq_sketchMGF_of_hasLaw hn σ hIndep hLaw β γ lam

/-- Evaluating `sketchMGF` at `λ = 0` yields `1` for all `n ≥ 1`. -/
theorem sketchMGF_zero {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    sketchMGF d σ β γ 0 n = 1 := by
  rw [← expected_mgf_eq_sketchMGF hn σ β γ 0]
  have h1 : ∀ J : SpinSubset n d → ℝ,
      qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • scaledHamiltonian n d J)) = 1 := by
    intro J
    rw [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
      show (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) = Matrix.diagonal (fun _ ↦ 1) from
        Matrix.diagonal_one.symm,
      qaoaExpect_diagonal]
    simp only [mul_one, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
      norm_qaoaState n (mixedSpinHamiltonian_isHermitian n d J) β γ, one_pow, Complex.ofReal_one]
  simp_rw [h1, integral_const, probReal_univ, one_smul]

/-! ### Moment integrability and differentiation under the expectation (Eq. `eq:momentDefn`) -/

/-- Under Gaussian couplings, `mixedSpinEnergy / n` belongs to `L^p` for every finite `p : ℝ≥0`. -/
theorem memLp_mixedSpinEnergy_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (σ : ℕ → ℝ) {J : SpinSubset n d → Ω → ℝ}
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (z : SpinConfig n) (p : NNReal) :
    MemLp (fun ω ↦ mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ)) p P := by
  have hS : ∀ S : SpinSubset n d, MemLp (J S) p P := by
    intro S
    have hmem : MemLp id p (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) :=
      ProbabilityTheory.memLp_id_gaussianReal p
    rw [← (hLaw S).map_eq] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable (hLaw S).aemeasurable).mp hmem
  have hsum : MemLp (fun ω ↦ mixedSpinEnergy n d (fun S ↦ J S ω) z) p P := by
    have heq : (fun ω ↦ mixedSpinEnergy n d (fun S ↦ J S ω) z) =
        ∑ S : SpinSubset n d,
          fun ω ↦ ((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * spinProd S.1 z) * J S ω := by
      ext ω
      rw [mixedSpinEnergy_eq_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [heq]
    exact memLp_finsetSum' _ fun S _ ↦ (hS S).const_mul _
  simpa only [div_eq_inv_mul] using hsum.const_mul ((n : ℝ)⁻¹)

private lemma aemeasurable_qaoaState_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {J : SpinSubset n d → Ω → ℝ} (hmeas : ∀ S, AEMeasurable (J S) P)
    (β γ : ℝ) (z : SpinConfig n) :
    AEMeasurable (fun ω ↦ ‖(qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ).ofLp z‖ ^ 2)
      P := by
  have hcont_J : Continuous (fun (J' : SpinSubset n d → ℝ) ↦
      ‖(qaoaState n (mixedSpinHamiltonian n d J') β γ).ofLp z‖ ^ 2) := by
    have hcoord : ∀ J' : SpinSubset n d → ℝ,
        (qaoaState n (mixedSpinHamiltonian n d J') β γ).ofLp z =
          ∑ w : SpinConfig n,
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) z w *
              Complex.exp (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J' w : ℂ)) *
              ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
      intro J'
      rw [qaoaState_ofLp, qaoaUnitary_eq_mul, exp_smul_mixedSpinHamiltonian]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        uniformState_ofLp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcoord]
    refine (Continuous.norm ?_).pow 2
    refine continuous_finsetSum _ fun w _ ↦ ?_
    refine (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ?_)))).mul continuous_const
    simp_rw [mixedSpinEnergy_eq_sum]
    exact continuous_finsetSum _ fun S _ ↦
      (continuous_const.mul (continuous_apply S)).mul continuous_const
  exact hcont_J.measurable.comp_aemeasurable (AEMeasurable.of_eval hmeas)

/-- For Gaussian couplings, `ω ↦ ⟨(H(ω)/n)^m⟩` is in `L^p` for every finite `p : ℝ≥0`
(and in particular integrable and in `L^2`). -/
theorem memLp_qaoaRealExpect_pow_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (σ : ℕ → ℝ) {J : SpinSubset n d → Ω → ℝ}
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (β γ : ℝ) (m : ℕ) (p : NNReal) :
    MemLp (fun ω ↦ qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
      ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ m)) p P := by
  have hdiag : ∀ ω,
      qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ m) =
      ∑ z : SpinConfig n,
        ‖(qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ).ofLp z‖ ^ 2 *
          (mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ)) ^ m := fun ω ↦ by
    rw [scaledHamiltonian_pow_eq_diagonal, qaoaRealExpect_diagonal]
  simp_rw [hdiag]
  refine memLp_finsetSum _ fun z _ ↦ ?_
  have hprob_le : ∀ ω, ‖(qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ).ofLp z‖ ^ 2 ≤
    1 := by
    intro ω
    have h1 := norm_qaoaState n (mixedSpinHamiltonian_isHermitian n d (fun S ↦ J S ω)) β γ
    have hsum : ∑ w : SpinConfig n,
        ‖(qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ).ofLp w‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
    exact (Finset.single_le_sum
      (f := fun w ↦ ‖(qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ).ofLp w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ z)).trans hsum.le
  have hpow_mem : MemLp (fun ω ↦ (mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ)) ^ m) p P := by
    by_cases hm0 : m = 0
    · subst hm0; simpa using memLp_const (1 : ℝ)
    · have hbase := memLp_mixedSpinEnergy_of_hasLaw σ hLaw z (p * m)
      have hnorm : MemLp (fun ω ↦ ‖mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ)‖ ^ (m : ℝ))
          p P := by
        have h1 := hbase.norm_rpow_div (m : ENNReal)
        have hdiv : (((p * m : NNReal) : ENNReal) / (m : ENNReal)) = (p : ENNReal) := by
          rw [ENNReal.coe_mul, ENNReal.coe_natCast,
            ENNReal.mul_div_cancel_right (by positivity) (ENNReal.natCast_ne_top m)]
        simpa only [hdiv, ENNReal.toReal_natCast] using h1
      refine MemLp.mono' hnorm (hbase.aemeasurable.pow_const m).aestronglyMeasurable ?_
      refine ae_of_all _ fun ω ↦ ?_
      rw [norm_pow, Real.rpow_natCast]
  refine MemLp.mono hpow_mem ?_ ?_
  · exact ((aemeasurable_qaoaState_norm_sq (fun S ↦ (hLaw S).aemeasurable) β γ z).mul
      (hpow_mem.aemeasurable)).aestronglyMeasurable
  · refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hprob_le ω)

/-- Leibniz differentiation under the expectation (Section 4.1, Eq. `eq:momentDefn`, line 276):
`(-i)^m ∂_λ^m 𝔼_J[⟨e^{iλ H / n}⟩]|_{λ=0} = 𝔼_J[⟨(H / n)^m⟩]`. -/
theorem expected_moment_eq_iteratedDeriv_mgf_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (σ : ℕ → ℝ)
    {J : SpinSubset n d → Ω → ℝ}
    (hLaw : ∀ S : SpinSubset n d,
      HasLaw (J S) (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) P)
    (β γ : ℝ) (m : ℕ) :
    ((-Complex.I) ^ m) * iteratedDeriv m (fun lam : ℝ ↦
        ∫ ω, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
          (NormedSpace.exp ((Complex.I * (lam : ℂ)) •
            scaledHamiltonian n d (fun S ↦ J S ω))) ∂P) 0 =
      ((∫ ω, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ)
        ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ m) ∂P : ℝ) : ℂ) := by
  let ψ (ω : Ω) := qaoaState n (mixedSpinHamiltonian n d (fun S ↦ J S ω)) β γ
  let E (ω : Ω) (z : SpinConfig n) : ℝ := mixedSpinEnergy n d (fun S ↦ J S ω) z / (n : ℝ)
  let G (k : ℕ) (lam : ℝ) (ω : Ω) : ℂ :=
    ∑ z : SpinConfig n, ((‖(ψ ω).ofLp z‖ ^ 2 : ℝ) : ℂ) *
      (Complex.I * (E ω z : ℂ)) ^ k * Complex.exp (Complex.I * (lam : ℂ) * (E ω z : ℂ))
  have hG_bound : ∀ k : ℕ, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ lam ω, ‖G k lam ω‖ ≤ bound ω := by
    intro k
    refine ⟨fun ω ↦ ∑ z : SpinConfig n, |E ω z| ^ k, ?_, fun lam ω ↦ ?_⟩
    · refine integrable_finsetSum _ fun z _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hmem := memLp_mixedSpinEnergy_of_hasLaw σ hLaw z (k : NNReal)
        have hint := hmem.integrable_norm_rpow'
        simpa only [E, Real.norm_eq_abs, ENNReal.coe_natCast, ENNReal.toReal_natCast,
          Real.rpow_natCast] using hint
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      have hprob_le : ‖(ψ ω).ofLp z‖ ^ 2 ≤ 1 := by
        have h1 := norm_qaoaState n (mixedSpinHamiltonian_isHermitian n d (fun S ↦ J S ω)) β γ
        have hsum : ∑ w : SpinConfig n, ‖(ψ ω).ofLp w‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
        exact (Finset.single_le_sum (f := fun w ↦ ‖(ψ ω).ofLp w‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ z)).trans hsum.le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (Complex.I * (lam : ℂ) * (E ω z : ℂ))‖ = 1 := by
        have harg : Complex.I * (lam : ℂ) * (E ω z : ℂ) =
          (((lam * E ω z : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) k) hprob_le
  have hG_meas : ∀ k lam, AEStronglyMeasurable (G k lam) P := by
    intro k lam
    have heq : G k lam = ∑ z : SpinConfig n, fun ω ↦
        ((‖(ψ ω).ofLp z‖ ^ 2 : ℝ) : ℂ) *
          (Complex.I * (E ω z : ℂ)) ^ k * Complex.exp (Complex.I * (lam : ℂ) * (E ω z : ℂ)) := by
      ext ω; simp [G]
    rw [heq]
    refine Finset.aestronglyMeasurable_sum _ fun z _ ↦ ?_
    have h1 := Complex.continuous_ofReal.measurable.comp_aemeasurable
      (aemeasurable_qaoaState_norm_sq (fun S ↦ (hLaw S).aemeasurable) β γ z)
    have hE := (memLp_mixedSpinEnergy_of_hasLaw σ hLaw z 1).aemeasurable
    have h2 : AEMeasurable (fun ω ↦ (Complex.I * (E ω z : ℂ)) ^ k) P :=
      ((aemeasurable_const.mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable hE)).pow_const k)
    have h3 : AEMeasurable (fun ω ↦ Complex.exp (Complex.I * (lam : ℂ) * (E ω z : ℂ))) P :=
      Complex.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable hE))
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have hG_int : ∀ k lam, Integrable (G k lam) P := by
    intro k lam
    rcases hG_bound k with ⟨bound, hbint, hble⟩
    exact hbint.mono' (hG_meas k lam) (ae_of_all _ (hble lam))
  have hG_deriv : ∀ k lam ω, HasDerivAt (fun t : ℝ ↦ G k t ω) (G (k + 1) lam ω) lam := by
    intro k lam ω
    refine HasDerivAt.fun_sum fun z _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (E ω z : ℂ))
        (Complex.I * (E ω z : ℂ)) lam := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 lam := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul Complex.I).mul_const (E ω z : ℂ)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (E ω z : ℂ)))
        (Complex.exp (Complex.I * (lam : ℂ) * (E ω z : ℂ)) * (Complex.I * (E ω z : ℂ))) lam :=
      hlin.cexp
    have hmul := hexp.const_mul (((‖(ψ ω).ofLp z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * (E ω z : ℂ)) ^ k)
    convert hmul using 1
    rw [pow_succ]; ring
  have hiter : ∀ k : ℕ, iteratedDeriv k (fun lam : ℝ ↦ ∫ ω, G 0 lam ω ∂P) =
      fun lam ↦ ∫ ω, G k lam ω ∂P := by
    intro k
    induction k with
    | zero => simp [iteratedDeriv_zero]
    | succ r ih =>
      rw [iteratedDeriv_succ, ih]
      ext lam
      rcases hG_bound (r + 1) with ⟨bound, hbint, hble⟩
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Set.univ) Filter.univ_mem
        (Filter.Eventually.of_forall fun t ↦ hG_meas r t)
        (hG_int r lam)
        (hG_meas (r + 1) lam)
        (ae_of_all _ fun ω t _ ↦ hble t ω)
        hbint
        (ae_of_all _ fun ω t _ ↦ hG_deriv r t ω)
      exact hdom.2.deriv
  have hG0 : (fun lam : ℝ ↦ ∫ ω, qaoaExpect (ψ ω)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) •
          scaledHamiltonian n d (fun S ↦ J S ω))) ∂P) =
      (fun lam : ℝ ↦ ∫ ω, G 0 lam ω ∂P) := by
    ext lam
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [exp_I_mul_scaledHamiltonian, qaoaExpect_diagonal]
    refine Finset.sum_congr rfl fun z _ ↦ by simp [E]
  rw [hG0, hiter m]
  rw [← integral_const_mul]
  have hreal : ∀ ω, (-Complex.I) ^ m * G m 0 ω =
      ((qaoaRealExpect (ψ ω) ((scaledHamiltonian n d (fun S ↦ J S ω)) ^ m) : ℝ) : ℂ) := by
    intro ω
    rw [scaledHamiltonian_pow_eq_diagonal, qaoaRealExpect_diagonal, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [G, E]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    have hI : (-Complex.I) ^ m * Complex.I ^ m = 1 := by
      rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
    linear_combination (((‖(ψ ω).ofLp z‖ : ℂ) ^ 2) *
      ((mixedSpinEnergy n d (fun S ↦ J S ω) z : ℂ) / ((n : ℝ) : ℂ)) ^ m) * hI
  simp_rw [hreal]
  exact integral_ofReal

/-- Leibniz differentiation under `couplingMeasure n d σ` (Section 4.1, Eq. `eq:momentDefn`,
line 276). -/
theorem expected_moment_eq_iteratedDeriv_mgf {n d : ℕ} (σ : ℕ → ℝ) (β γ : ℝ) (m : ℕ) :
    ((-Complex.I) ^ m) * iteratedDeriv m (fun lam : ℝ ↦
        ∫ J, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
          (NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J))
          ∂(couplingMeasure n d σ)) 0 =
      ((∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        ((scaledHamiltonian n d J) ^ m) ∂(couplingMeasure n d σ) : ℝ) : ℂ) := by
  have hLaw : ∀ S : SpinSubset n d,
      HasLaw (fun J : SpinSubset n d → ℝ ↦ J S)
        (gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) (couplingMeasure n d σ) := by
    intro S
    rw [couplingMeasure_eq_pi]
    exact (MeasureTheory.measurePreserving_eval
      (fun S : SpinSubset n d ↦ gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))) S).hasLaw
  exact expected_moment_eq_iteratedDeriv_mgf_of_hasLaw σ hLaw β γ m

/-! ### Exact `m`-th derivative of `exp(G + t F + t^2 C)` and finite-`n` moment formulas -/

private lemma iteratedDeriv_exp_linear_zero (F : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp ((t : ℂ) * F)) 0 = F ^ k := by
  have hfun : ∀ k : ℕ,
      iteratedDeriv k (fun t : ℝ ↦ Complex.exp ((t : ℂ) * F)) =
        fun t : ℝ ↦ F ^ k * Complex.exp ((t : ℂ) * F) := by
    intro k
    induction k with
    | zero => ext t; simp [iteratedDeriv_zero]
    | succ r ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * F) F t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const F
      have hd := (hlin.cexp).const_mul (F ^ r)
      rw [hd.deriv, pow_succ]
      ring
  rw [hfun k]
  simp

private lemma iteratedDeriv_exp_sq_zero (C : ℂ) :
    ∀ j : ℕ, iteratedDeriv j (fun t : ℝ ↦ Complex.exp ((t : ℂ) ^ 2 * C)) 0 =
      if Even j then
        ((Nat.factorial j : ℂ) / (Nat.factorial (j / 2) : ℂ)) * C ^ (j / 2)
      else 0 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) ^ 2 * C)
  have hg_smooth : ContDiff ℝ ⊤ g :=
    Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff).pow 2).mul contDiff_const)
  have hg_deriv : deriv g = fun t : ℝ ↦ (2 * C) * ((t : ℂ) * g t) := by
    ext t
    have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 * C) (2 * (t : ℂ) * C) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.pow 2).mul_const C
    have hd := hsq.cexp
    rw [hd.deriv]
    dsimp only [g]; ring
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [iteratedDeriv_zero]
    | 1 =>
      rw [iteratedDeriv_one, hg_deriv]
      simp
    | k + 2 =>
      rw [iteratedDeriv_succ', hg_deriv, iteratedDeriv_const_mul_field]
      have hmul := iteratedDeriv_mul (n := k + 1) (x := (0 : ℝ))
        ((Complex.ofRealCLM.contDiff.of_le le_top).contDiffAt)
        ((hg_smooth.of_le le_top).contDiffAt)
      change (2 * C) * iteratedDeriv (k + 1) ((⇑Complex.ofRealCLM) * g) 0 = _
      rw [hmul]
      -- Only `i = 1` survives in `∑ i ∈ range (k + 2), C(k+1, i) * (iteratedDeriv i ofReal 0) *
      -- ...`
      have hderiv_id : ∀ i : ℕ, iteratedDeriv i (⇑Complex.ofRealCLM) 0 =
          if i = 1 then 1 else 0 := by
        intro i
        match i with
        | 0 => simp [iteratedDeriv_zero]
        | 1 =>
          rw [iteratedDeriv_one]
          exact (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).deriv
        | r + 2 =>
          rw [iteratedDeriv_succ']
          have hd1 : deriv (⇑Complex.ofRealCLM) = fun _ ↦ (1 : ℂ) := by
            ext t; exact (Complex.ofRealCLM.hasDerivAt (x := t)).deriv
          rw [hd1, iteratedDeriv_const]
          simp
      simp_rw [hderiv_id]
      rw [Finset.sum_eq_single 1]
      · simp only [↓reduceIte, mul_one, Nat.choose_one_right, Nat.add_sub_cancel]
        rw [ih k (by omega)]
        by_cases hev : Even k
        · have hev2 : Even (k + 2) := by
            rcases hev with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
          simp only [hev, hev2, ↓reduceIte]
          rcases hev with ⟨r, rfl⟩
          have hdiv1 : (r + r) / 2 = r := by omega
          have hdiv2 : (r + r + 2) / 2 = r + 1 := by omega
          rw [hdiv1, hdiv2, pow_succ]
          have hfac1 : Nat.factorial (r + r + 2) =
            (r + r + 2) * (r + r + 1) * Nat.factorial (r + r) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; ring
          have hfac2 : Nat.factorial (r + 1) = (r + 1) * Nat.factorial r := Nat.factorial_succ r
          have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          have hrf : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          rw [hfac1, hfac2]
          push_cast
          field_simp [hr1, hrf]
          ring
        · have hev2 : ¬ Even (k + 2) := by
            intro ⟨r, hr⟩
            apply hev
            exact ⟨r - 1, by omega⟩
          simp [hev, hev2]
      · intro i _ hi1
        simp [hi1]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Exact `m`-th derivative of `t ↦ exp(G + t F + t^2 C)` at `t = 0`. -/
theorem iteratedDeriv_exp_quadratic_zero (G F C : ℂ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Complex.exp (G + (t : ℂ) * F + (t : ℂ) ^ 2 * C)) 0 =
      Complex.exp G * ∑ r ∈ Finset.range (m / 2 + 1),
        ((Nat.factorial m : ℂ) / ((Nat.factorial (m - 2 * r) : ℂ) * (Nat.factorial r : ℂ))) *
          F ^ (m - 2 * r) * C ^ r := by
  have hfun : (fun t : ℝ ↦ Complex.exp (G + (t : ℂ) * F + (t : ℂ) ^ 2 * C)) =
      fun t : ℝ ↦ Complex.exp G * (Complex.exp ((t : ℂ) * F) * Complex.exp ((t : ℂ) ^ 2 * C)) := by
    ext t; rw [Complex.exp_add, Complex.exp_add, mul_assoc]
  rw [hfun, iteratedDeriv_const_mul_field]
  congr 1
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * F)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp ((t : ℂ) ^ 2 * C)) :=
    Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff).pow 2).mul contDiff_const)
  change iteratedDeriv m ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * F)) *
    (fun t : ℝ ↦ Complex.exp ((t : ℂ) ^ 2 * C))) 0 = _
  rw [iteratedDeriv_mul (n := m) (x := (0 : ℝ))
    (h1.of_le le_top).contDiffAt (h2.of_le le_top).contDiffAt]
  simp_rw [iteratedDeriv_exp_linear_zero, iteratedDeriv_exp_sq_zero]
  -- Reindex even `j = m - i` via `r = j / 2`
  rw [← Finset.sum_flip]
  have hrew : ∀ j ∈ Finset.range (m + 1),
      (Nat.choose m (m - j) : ℂ) * F ^ (m - j) *
        (if Even (m - (m - j)) then
          ((Nat.factorial (m - (m - j)) : ℂ) / (Nat.factorial ((m - (m - j)) / 2) : ℂ)) *
            C ^ ((m - (m - j)) / 2) else 0) =
      if Even j then
        ((Nat.factorial m : ℂ) / ((Nat.factorial (m - j) : ℂ) * (Nat.factorial (j / 2) : ℂ))) *
          F ^ (m - j) * C ^ (j / 2) else 0 := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_sub_self hjm]
    by_cases hev : Even j
    · simp only [hev, ↓reduceIte]
      have hspec := Nat.choose_mul_factorial_mul_factorial hjm
      rw [Nat.choose_symm hjm]
      have hspecC : (Nat.choose m j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (m - j) : ℂ) =
          (Nat.factorial m : ℂ) := by exact_mod_cast hspec
      have h1 : (Nat.factorial (m - j) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (Nat.factorial (j / 2) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]
      linear_combination F ^ (m - j) * C ^ (j / 2) * hspecC
    · simp [hev]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_
  · intro r hr
    have hrm : r ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨r, by omega⟩⟩
  · intro r₁ _ r₂ _ hEq; omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨r, rfl⟩⟩
    rw [Finset.mem_range] at hjr
    exact ⟨r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    have hdiv : (2 * r) / 2 = r := by omega
    rw [hdiv]

/-- Exact finite-`n` formula for the `m`-th moment `𝔼_J[⟨(H/n)^m⟩]` for every `m : ℕ` and
`n ≥ 1` (Section 4.3 & 4.9). -/
theorem expected_moment_eq_sketch_sum {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ)
    (m : ℕ) :
    ((∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        ((scaledHamiltonian n d J) ^ m) ∂(couplingMeasure n d σ) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (m / 2 + 1),
        ((-Complex.I) ^ m *
          ((Nat.factorial m : ℂ) / ((Nat.factorial (m - 2 * r) : ℂ) * (Nat.factorial r : ℂ))) *
          (sketchExpC d σ n) ^ r) *
        ∑ ms ∈ validSketches n,
          ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
            Complex.exp (sketchExpG d σ γ n ms) *
            (sketchExpF d σ γ n ms) ^ (m - 2 * r) *
            ∏ p : SketchLabel, qWeight β p ^ ms p := by
  rw [← expected_moment_eq_iteratedDeriv_mgf σ β γ m]
  have hfun : (fun lam : ℝ ↦
      ∫ J, qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J))
        ∂(couplingMeasure n d σ)) =
      fun lam : ℝ ↦ sketchMGF d σ β γ lam n := by
    ext lam; exact expected_mgf_eq_sketchMGF hn σ β γ lam
  rw [hfun]
  have hsum_fn : (fun lam : ℝ ↦ sketchMGF d σ β γ lam n) =
      ∑ ms ∈ validSketches n, fun lam : ℝ ↦
        (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) * ∏ p : SketchLabel, qWeight β p ^ ms p) *
          Complex.exp (sketchExpG d σ γ n ms + (lam : ℂ) * sketchExpF d σ γ n ms +
            (lam : ℂ) ^ 2 * sketchExpC d σ n) := by
    ext lam
    rw [sketchMGF_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ms _ ↦ by ring
  rw [hsum_fn]
  have hsmooth : ∀ ms ∈ validSketches n,
      ContDiffAt ℝ m (fun lam : ℝ ↦
        (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) * ∏ p : SketchLabel, qWeight β p ^ ms p) *
          Complex.exp (sketchExpG d σ γ n ms + (lam : ℂ) * sketchExpF d σ γ n ms +
            (lam : ℂ) ^ 2 * sketchExpC d σ n)) 0 := by
    intro ms _
    refine (contDiff_const.mul (Complex.contDiff_exp.comp
      ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).add
        (((Complex.ofRealCLM.contDiff).pow 2).mul contDiff_const)))).contDiffAt
  rw [iteratedDeriv_sum hsmooth]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_quadratic_zero]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun ms _ ↦ by ring

/-- Exact finite-`n` first moment formula (Section 4.3, line 366). -/
theorem expected_first_moment_eq {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    ((∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (scaledHamiltonian n d J) ∂(couplingMeasure n d σ) : ℝ) : ℂ) =
      Complex.I * (γ : ℂ) * ∑ q ∈ Finset.Icc 1 d,
        (((σ q) ^ 2 / (n : ℝ) ^ q : ℝ) : ℂ) *
          ∑ ms ∈ validSketches n,
            ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
              Complex.exp (sketchExpG d σ γ n ms) *
              (fSketch q ms : ℂ) *
              ∏ p : SketchLabel, qWeight β p ^ ms p := by
  have h := expected_moment_eq_sketch_sum hn d σ β γ 1
  simp only [pow_one, Nat.reduceDiv, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.mul_zero, Nat.sub_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, pow_zero] at h
  have hterm : ∀ ms ∈ validSketches n,
      (-Complex.I) * (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
          Complex.exp (sketchExpG d σ γ n ms) *
          sketchExpF d σ γ n ms * ∏ p : SketchLabel, qWeight β p ^ ms p) =
        ∑ q ∈ Finset.Icc 1 d, Complex.I * (γ : ℂ) * (((σ q) ^ 2 / (n : ℝ) ^ q : ℝ) : ℂ) *
          (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
            Complex.exp (sketchExpG d σ γ n ms) *
            (fSketch q ms : ℂ) * ∏ p : SketchLabel, qWeight β p ^ ms p) := by
    intro ms _
    rw [sketchExpF_eq_neg_sum]
    have hneg : (-Complex.I) * (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
        Complex.exp (sketchExpG d σ γ n ms) *
        (-(∑ q ∈ Finset.Icc 1 d, (((γ * fSketch q ms * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ)))) *
        ∏ p : SketchLabel, qWeight β p ^ ms p) =
      (Complex.I * ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
        Complex.exp (sketchExpG d σ γ n ms) * ∏ p : SketchLabel, qWeight β p ^ ms p) *
        ∑ q ∈ Finset.Icc 1 d, (((γ * fSketch q ms * ((σ q) ^ 2 / (n : ℝ) ^ q) : ℝ) : ℂ)) := by
      ring
    rw [hneg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast
    ring
  rw [h, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ms _ ↦ by ring

/-- Exact finite-`n` second moment formula (Section 4.3, line 371). -/
theorem expected_second_moment_eq {n : ℕ} (hn : 0 < n) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    ((∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        ((scaledHamiltonian n d J) ^ 2) ∂(couplingMeasure n d σ) : ℝ) : ℂ) =
      (∑ q ∈ Finset.Icc 1 d,
        ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (n : ℝ) ^ (q + 1)) : ℝ) : ℂ)) -
      ((γ : ℂ) ^ 2) * ∑ q ∈ Finset.Icc 1 d, ∑ q' ∈ Finset.Icc 1 d,
        ((((σ q) ^ 2 * (σ q') ^ 2 / (n : ℝ) ^ (q + q') : ℝ) : ℂ)) *
          ∑ ms ∈ validSketches n,
            ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
              Complex.exp (sketchExpG d σ γ n ms) *
              (fSketch q ms : ℂ) * (fSketch q' ms : ℂ) *
              ∏ p : SketchLabel, qWeight β p ^ ms p := by
  have h := expected_moment_eq_sketch_sum hn d σ β γ 2
  have hrange : Finset.range (2 / 2 + 1) = {0, 1} := by decide
  rw [hrange, Finset.sum_pair (by decide)] at h
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Nat.factorial_two, Nat.factorial_zero, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one,
    div_one] at h
  have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hM0 : ∑ ms ∈ validSketches n,
      ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
        Complex.exp (sketchExpG d σ γ n ms) *
        ∏ p : SketchLabel, qWeight β p ^ ms p = 1 := by
    have h0 := sketchMGF_zero hn d σ β γ
    rw [sketchMGF_eq_sum] at h0
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] using h0
  rw [h, hI2, div_self (by norm_num : (2 : ℂ) ≠ 0), hM0, mul_one, mul_one]
  -- Simplify the `r = 1` term `-2 * sketchExpC`
  have hr1 : (-1 : ℂ) * (2 : ℂ) * sketchExpC d σ n =
      ∑ q ∈ Finset.Icc 1 d,
        ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (n : ℝ) ^ (q + 1)) : ℝ) : ℂ) := by
    rw [sketchExpC_eq_neg_sum]
    have hneg : (-1 : ℂ) * 2 * -(∑ q ∈ Finset.Icc 1 d,
        ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) : ℝ) : ℂ)) =
      ∑ q ∈ Finset.Icc 1 d, 2 *
        ((((Nat.choose n q : ℕ) : ℝ) * ((σ q) ^ 2 / (2 * (n : ℝ) ^ (q + 1))) : ℝ) : ℂ) := by
      rw [← Finset.mul_sum]; ring
    rw [hneg]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast; ring
  -- Simplify the `r = 0` term `-∑ ms, ... * (sketchExpF)^2`
  have hr0 : (-1 : ℂ) * ∑ ms ∈ validSketches n,
        ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
          Complex.exp (sketchExpG d σ γ n ms) *
          (sketchExpF d σ γ n ms) ^ 2 *
          ∏ p : SketchLabel, qWeight β p ^ ms p =
      -((γ : ℂ) ^ 2 * ∑ q ∈ Finset.Icc 1 d, ∑ q' ∈ Finset.Icc 1 d,
        ((((σ q) ^ 2 * (σ q') ^ 2 / (n : ℝ) ^ (q + q') : ℝ) : ℂ)) *
          ∑ ms ∈ validSketches n,
            ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
              Complex.exp (sketchExpG d σ γ n ms) *
              (fSketch q ms : ℂ) * (fSketch q' ms : ℂ) *
              ∏ p : SketchLabel, qWeight β p ^ ms p) := by
    rw [neg_one_mul]
    congr 1
    have hterm : ∀ ms ∈ validSketches n,
        ((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
            Complex.exp (sketchExpG d σ γ n ms) *
            (sketchExpF d σ γ n ms) ^ 2 *
            ∏ p : SketchLabel, qWeight β p ^ ms p =
          ∑ q ∈ Finset.Icc 1 d, ∑ q' ∈ Finset.Icc 1 d,
            (γ : ℂ) ^ 2 * ((((σ q) ^ 2 * (σ q') ^ 2 / (n : ℝ) ^ (q + q') : ℝ) : ℂ)) *
              (((Nat.multinomial Finset.univ ms : ℕ) : ℂ) *
                Complex.exp (sketchExpG d σ γ n ms) *
                (fSketch q ms : ℂ) * (fSketch q' ms : ℂ) *
                ∏ p : SketchLabel, qWeight β p ^ ms p) := by
      intro ms _
      rw [sketchExpF_eq_neg_sum, neg_sq, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [pow_add]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ms _ ↦ by ring
  rw [hr1, hr0]
  ring

end Papers.arxiv_2102_12043
