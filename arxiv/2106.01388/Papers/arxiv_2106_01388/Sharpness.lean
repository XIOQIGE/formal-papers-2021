module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hubregtsen, Frederik Wilde, Shozab
   Qasim, Jens Eisert, "Single-component gradient rules for variational quantum algorithms",
   arXiv:2106.01388, https://arxiv.org/abs/2106.01388, DOI:
   https://doi.org/10.1088/2058-9565/ac6824. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01388.GeneralizedPSR
public import Papers.arxiv_2106_01388.NoGo

/-!
# Non-Vacuity Witnesses and Compiled-Source Formalization Notes

This module provides:

1. **Canonical `ℱ_r` witnesses and joint non-vacuity**: explicit realizations of
   `θ ↦ cos(2rθ)`, `θ ↦ sin(2rθ)`, and `θ ↦ 1` in `rGateExpectationValues q r` for every `q ≥ 1`
   and `r ≠ 0`, plus a concrete 2-qubit entangled Bell-state witness (`nonvacuity_two_qubit_bell`).
2. **Compiling counterexamples for `README.md` `## Formalization Notes`**: standard-Lean-axioms
   counterexample theorems documenting the compiled-source formula discrepancies in
   `main.tex` (`arXiv:2106.01388`):
   - `counterexample_remark_phase_shift` (`main.tex:114`): `(e₀ - e₁) / 2` vs. `(e₀ + e₁) / 2`.
   - `counterexample_corollary1_second_deriv_factor` (`main.tex:205`): factor `2` vs. `2r`.
   - `counterexample_corollary1_higher_deriv_coeff` (`main.tex:212`): `-1 / (4r²)` vs. `-4r²`.
   - `counterexample_corollary1_higher_deriv_zero` (`main.tex:212`): failure at `n = 0`.
   - `counterexample_corollary3_bfd_prefactor_and_bias` (`main.tex:263, 271`): missing factor `r`.
   - `counterexample_corollary3_bfd_variance` (`main.tex:274`): denominator `4h²` vs. `h²`.
   - `counterexample_corollary3_ffd_bias_sign` (`main.tex:277`): opposite sign on `f''` for fFD.
   - `counterexample_discussion_two_param_hessian` (`main.tex:383-393`): two-parameter identity.
-/

public section

open scoped Matrix InnerProductSpace ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2106_01388

/-! ### 1. Canonical Trigonometric Realizations in `ℱ_r` and Non-Vacuity Witnesses -/

private lemma pauliZ_trace : Cslib.Quantum.pauliZ.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Cslib.Quantum.pauliZ_apply]

private lemma norm_superposition_ket {q : ℕ} {u v : Fin q → Bool} (huv : u ≠ v) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.ket u + Cslib.Quantum.ket v)‖ = 1 := by
  have horth : ⟪Cslib.Quantum.ket u, Cslib.Quantum.ket v⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Cslib.Quantum.ket_apply, huv]
  have hsum_sq : ‖Cslib.Quantum.ket u + Cslib.Quantum.ket v‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), Cslib.Quantum.norm_ket, Cslib.Quantum.norm_ket, horth]
    simp
    norm_num
  have hsum : ‖Cslib.Quantum.ket u + Cslib.Quantum.ket v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    hsum, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

private noncomputable def plusFirstQubit {q : ℕ} (hq : 1 ≤ q) : Cslib.Quantum.Qubits q :=
  let x₀ : Fin q → Bool := fun _ ↦ false
  let x₁ : Fin q → Bool := Function.update x₀ ⟨0, hq⟩ true
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.ket x₀ + Cslib.Quantum.ket x₁)

private lemma norm_plusFirstQubit {q : ℕ} (hq : 1 ≤ q) :
    ‖plusFirstQubit hq‖ = 1 := by
  let x₀ : Fin q → Bool := fun _ ↦ false
  let x₁ : Fin q → Bool := Function.update x₀ ⟨0, hq⟩ true
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have h0 := congrFun h ⟨0, hq⟩
    simp [x₀, x₁] at h0
  exact norm_superposition_ket hx01

private lemma complexExpectation_plusFirstQubit_lift {q : ℕ} (hq : 1 ≤ q)
    (M : Matrix Bool Bool ℂ) :
    complexExpectation (plusFirstQubit hq) (liftFirstQubit hq M) =
      (2⁻¹ : ℂ) * (M false false + M false true + M true false + M true true) := by
  let x₀ : Fin q → Bool := fun _ ↦ false
  let x₁ : Fin q → Bool := Function.update x₀ ⟨0, hq⟩ true
  have hrest01 : ∀ i : Fin q, i.1 ≠ 0 → x₀ i = x₁ i := by
    intro i hi
    have hi0 : i ≠ ⟨0, hq⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [x₁, hi0]
  have hrest10 : ∀ i : Fin q, i.1 ≠ 0 → x₁ i = x₀ i := fun i hi ↦ (hrest01 i hi).symm
  rw [plusFirstQubit, complexExpectation_superposition_ket]
  have h00 : liftFirstQubit hq M x₀ x₀ = M false false := by
    rw [liftFirstQubit_apply_of_eq hq M (fun _ _ ↦ rfl)]
  have h01 : liftFirstQubit hq M x₀ x₁ = M false true := by
    rw [liftFirstQubit_apply_of_eq hq M hrest01]
    simp [x₀, x₁]
  have h10 : liftFirstQubit hq M x₁ x₀ = M true false := by
    rw [liftFirstQubit_apply_of_eq hq M hrest10]
    simp [x₀, x₁]
  have h11 : liftFirstQubit hq M x₁ x₁ = M true true := by
    rw [liftFirstQubit_apply_of_eq hq M (fun _ _ ↦ rfl)]
    simp [x₁]
  rw [h00, h01, h10, h11]

/-- Lifting `r • pauliZ` to the first qubit yields an `r`-gate generator for any `q ≥ 1` and
`r ≠ 0`. -/
theorem isRGate_pauliZ_lift {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≠ 0) :
    IsRGate (liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ)) r := by
  refine isRGate_liftFirstQubit hq ?_ ?_ hr ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Cslib.Quantum.pauliZ_isHermitian.eq]
    simp
  · rw [Matrix.trace_smul, pauliZ_trace, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Cslib.Quantum.pauliZ_mul_self]
    push_cast
    ring_nf

private lemma pauliZ_lift_sq {q : ℕ} (hq : 1 ≤ q) (r : ℝ) :
    liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ) *
      liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ) =
      ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
  rw [← liftFirstQubit_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Cslib.Quantum.pauliZ_mul_self, liftFirstQubit_smul, liftFirstQubit_one]
  push_cast
  ring_nf

private lemma pauliZ_mul_pauliX_mul_pauliZ (r : ℝ) :
    ((r : ℂ) • Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliX *
      ((r : ℂ) • Cslib.Quantum.pauliZ) =
      (-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Cslib.Quantum.pauliZ_mul_pauliX, neg_mul, Matrix.mul_assoc,
    Cslib.Quantum.pauliZ_mul_self, Matrix.mul_one, smul_neg]
  push_cast
  rw [neg_smul]
  ring_nf

/-- For every `q ≥ 1` and `r ≠ 0`, `θ ↦ cos(2rθ)` is realized in `rGateExpectationValues q r`
by the `r`-gate generator `r Z₀`, observable `X₀`, and state `|+⟩ ⊗ |0⟩^{⊗(q-1)}`. -/
theorem cos_two_mul_mem_rGateExpectationValues {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≠ 0) :
    (fun θ ↦ Real.cos (2 * r * θ)) ∈ rGateExpectationValues q r := by
  let G : QubitOp q := liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ)
  let A : QubitOp q := liftFirstQubit hq Cslib.Quantum.pauliX
  have hG : IsRGate G r := isRGate_pauliZ_lift hq hr
  have hA : A.IsHermitian := isHermitian_liftFirstQubit hq Cslib.Quantum.pauliX_isHermitian
  refine mem_rGateExpectationValues_iff.mpr
    ⟨plusFirstQubit hq, G, A, norm_plusFirstQubit hq, hG, hA, fun θ ↦ ?_⟩
  rw [expectationValue_eq_trig (plusFirstQubit hq) hG.isHermitian hr (pauliZ_lift_sq hq r) θ]
  have hEA : (complexExpectation (plusFirstQubit hq) A).re = 1 := by
    rw [complexExpectation_plusFirstQubit_lift hq Cslib.Quantum.pauliX]
    simp [Cslib.Quantum.pauliX_apply]
    norm_num
  have hGAG : G * A * G = liftFirstQubit hq ((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) := by
    dsimp only [G, A]
    rw [← liftFirstQubit_mul, ← liftFirstQubit_mul, pauliZ_mul_pauliX_mul_pauliZ]
  have hEGAG : (complexExpectation (plusFirstQubit hq) (G * A * G)).re = -(r ^ 2) := by
    rw [hGAG, complexExpectation_plusFirstQubit_lift]
    have hval : (2⁻¹ : ℂ) *
        ((((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) false false) +
         (((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) false true) +
         (((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) true false) +
         (((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) true true)) = ((-(r ^ 2) : ℝ) : ℂ) := by
      simp [Cslib.Quantum.pauliX_apply]
      ring
    rw [hval, Complex.ofReal_re]
  have hcomm : Complex.I • (G * A - A * G) =
      liftFirstQubit hq (Complex.I • (((r : ℂ) • Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliX -
        Cslib.Quantum.pauliX * ((r : ℂ) • Cslib.Quantum.pauliZ))) := by
    dsimp only [G, A]
    rw [← liftFirstQubit_mul, ← liftFirstQubit_mul, ← liftFirstQubit_sub, ← liftFirstQubit_smul]
  have hEcomm : (complexExpectation (plusFirstQubit hq) (Complex.I • (G * A - A * G))).re = 0 := by
    rw [hcomm, complexExpectation_plusFirstQubit_lift]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, smul_eq_mul]
    norm_num
  rw [hEA, hEGAG, hEcomm]
  field_simp [hr]
  ring

/-- For every `q ≥ 1` and `r ≠ 0`, `θ ↦ sin(2rθ)` is realized in `rGateExpectationValues q r`
by the `r`-gate generator `r Z₀`, observable `Y₀`, and state `|+⟩ ⊗ |0⟩^{⊗(q-1)}`. -/
theorem sin_two_mul_mem_rGateExpectationValues {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≠ 0) :
    (fun θ ↦ Real.sin (2 * r * θ)) ∈ rGateExpectationValues q r := by
  let G : QubitOp q := liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ)
  let A : QubitOp q := liftFirstQubit hq Cslib.Quantum.pauliY
  have hG : IsRGate G r := isRGate_pauliZ_lift hq hr
  have hA : A.IsHermitian := isHermitian_liftFirstQubit hq Cslib.Quantum.pauliY_isHermitian
  refine mem_rGateExpectationValues_iff.mpr
    ⟨plusFirstQubit hq, G, A, norm_plusFirstQubit hq, hG, hA, fun θ ↦ ?_⟩
  rw [expectationValue_eq_trig (plusFirstQubit hq) hG.isHermitian hr (pauliZ_lift_sq hq r) θ]
  have hEA : (complexExpectation (plusFirstQubit hq) A).re = 0 := by
    rw [complexExpectation_plusFirstQubit_lift hq Cslib.Quantum.pauliY]
    simp [Cslib.Quantum.pauliY_apply]
  have hGAG : G * A * G = liftFirstQubit hq ((-(r ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliY) := by
    dsimp only [G, A]
    rw [← liftFirstQubit_mul, ← liftFirstQubit_mul]
    congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Cslib.Quantum.pauliZ_mul_pauliY, neg_mul, Matrix.mul_assoc,
      Cslib.Quantum.pauliZ_mul_self, Matrix.mul_one, smul_neg]
    push_cast
    rw [neg_smul]
    ring_nf
  have hEGAG : (complexExpectation (plusFirstQubit hq) (G * A * G)).re = 0 := by
    rw [hGAG, complexExpectation_plusFirstQubit_lift]
    simp [Cslib.Quantum.pauliY_apply]
  have hZY : Complex.I • (((r : ℂ) • Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliY -
      Cslib.Quantum.pauliY * ((r : ℂ) • Cslib.Quantum.pauliZ)) =
      ((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext a b
    cases a <;> cases b <;>
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool,
        Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply,
        smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
        ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
    · ring
    · linear_combination -(2 * (r : ℂ)) * hI2
    · linear_combination -(2 * (r : ℂ)) * hI2
    · ring
  have hcomm : Complex.I • (G * A - A * G) =
      liftFirstQubit hq (((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX) := by
    dsimp only [G, A]
    rw [← liftFirstQubit_mul, ← liftFirstQubit_mul, ← liftFirstQubit_sub, ← liftFirstQubit_smul,
      hZY]
  have hEcomm : (complexExpectation (plusFirstQubit hq) (Complex.I • (G * A - A * G))).re =
      2 * r := by
    rw [hcomm, complexExpectation_plusFirstQubit_lift]
    have hval : (2⁻¹ : ℂ) *
        ((((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX) false false +
         (((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX) false true +
         (((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX) true false +
         (((2 * r : ℝ) : ℂ) • Cslib.Quantum.pauliX) true true) = ((2 * r : ℝ) : ℂ) := by
      simp [Cslib.Quantum.pauliX_apply]
      ring
    rw [hval, Complex.ofReal_re]
  rw [hEA, hEGAG, hEcomm]
  field_simp [hr]
  ring

/-- For every `q ≥ 1` and `r ≠ 0`, the constant expectation value `θ ↦ 1` belongs to
`rGateExpectationValues q r` (via the identity observable `A = 1`). -/
theorem const_one_mem_rGateExpectationValues {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≠ 0) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ rGateExpectationValues q r := by
  let x₀ : Fin q → Bool := fun _ ↦ false
  let G : QubitOp q := liftFirstQubit hq ((r : ℂ) • Cslib.Quantum.pauliZ)
  have hG : IsRGate G r := isRGate_pauliZ_lift hq hr
  refine mem_rGateExpectationValues_iff.mpr
    ⟨Cslib.Quantum.ket x₀, G, 1, Cslib.Quantum.norm_ket x₀, hG, Matrix.isHermitian_one,
      fun θ ↦ ?_⟩
  exact (expectationValue_one (Cslib.Quantum.norm_ket x₀) hG.isHermitian θ).symm

/-- Unconditional joint non-vacuity witness on arbitrary `q`-qubit registers (`q ≥ 1`, `r ≠ 0`):
there exists a non-constant `f ∈ ℱ_r` with nonzero first derivative, nonzero second derivative,
and nonzero `generalizedPSR` value. -/
theorem nonvacuity_rGateExpectationValues {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≠ 0) :
    ∃ f ∈ rGateExpectationValues q r,
      deriv f 0 ≠ 0 ∧ iteratedDeriv 2 f (Real.pi / (4 * r)) ≠ 0 ∧
        generalizedPSR r f 0 (Real.pi / (4 * r)) (Real.pi / (4 * r)) ≠ 0 := by
  refine ⟨fun θ ↦ Real.sin (2 * r * θ), sin_two_mul_mem_rGateExpectationValues hq hr, ?_, ?_, ?_⟩
  · have hd : deriv (fun θ ↦ Real.sin (2 * r * θ)) 0 = 2 * r := by
      have h := deriv_trig 0 0 1 r 0
      simpa using h
    rw [hd]
    exact mul_ne_zero two_ne_zero hr
  · have hd2 :
        iteratedDeriv 2 (fun θ ↦ Real.sin (2 * r * θ)) (Real.pi / (4 * r)) = -(4 * r ^ 2) := by
      have h := iteratedDeriv_two_trig 0 0 1 r (Real.pi / (4 * r))
      have harg : 2 * r * (Real.pi / (4 * r)) = Real.pi / 2 := by
        field_simp [hr]
        ring
      simp only [zero_add, zero_mul, one_mul, mul_zero, neg_zero, zero_sub] at h
      rw [h, harg, Real.sin_pi_div_two]
      ring
    rw [hd2]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
  · rw [generalizedPSR_eq_mul_sub]
    have harg1 : 2 * r * (0 + Real.pi / (4 * r)) = Real.pi / 2 := by
      field_simp [hr]
      ring
    have harg2 : 2 * r * (0 - Real.pi / (4 * r)) = -(Real.pi / 2) := by
      field_simp [hr]
      ring
    rw [harg1, harg2, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    have h2r : r * (1 - -1) = 2 * r := by ring
    rw [h2r]
    exact mul_ne_zero two_ne_zero hr

/-- Concrete 2-qubit entangled Bell-state witness (`q = 2`, `r = 1/2`): on
`(|00⟩ + |11⟩) / √2` with generator `(1/2) Z₀` and observable `X₀ ⊗ X₁`, the expectation value
is `θ ↦ cos θ ∈ ℱ_{1/2}`, showing non-vacuity on genuinely entangled multi-qubit circuits. -/
theorem nonvacuity_two_qubit_bell :
    let x00 : Fin 2 → Bool := fun _ ↦ false
    let x11 : Fin 2 → Bool := fun _ ↦ true
    let bell : Cslib.Quantum.Qubits 2 :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.ket x00 + Cslib.Quantum.ket x11)
    let G : QubitOp 2 := liftFirstQubit (by decide : 1 ≤ 2) ((1 / 2 : ℂ) • Cslib.Quantum.pauliZ)
    let XX : QubitOp 2 := Matrix.of fun y x ↦
      Cslib.Quantum.pauliX (y 0) (x 0) * Cslib.Quantum.pauliX (y 1) (x 1)
    ‖bell‖ = 1 ∧ IsRGate G (1 / 2) ∧ XX.IsHermitian ∧
      ∀ θ : ℝ, expectationValue bell G XX θ = Real.cos θ := by
  intro x00 x11 bell G XX
  have hx01 : x00 ≠ x11 := by
    intro h
    have h0 := congrFun h 0
    simp [x00, x11] at h0
  have hbell_norm : ‖bell‖ = 1 := norm_superposition_ket hx01
  have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
  have hG : IsRGate G (1 / 2) := by
    dsimp only [G]
    rw [hhalf]
    exact isRGate_pauliZ_lift (q := 2) (by decide) (r := 1 / 2) (by norm_num)
  have hXX_herm : XX.IsHermitian := by
    ext y x
    simp only [XX, Matrix.conjTranspose_apply, Matrix.of_apply, Cslib.Quantum.pauliX_apply]
    cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp
  have hG_sq : G * G = (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : QubitOp 2) := by
    dsimp only [G]
    rw [hhalf]
    exact pauliZ_lift_sq (q := 2) (by decide) (1 / 2)
  refine ⟨hbell_norm, hG, hXX_herm, fun θ ↦ ?_⟩
  rw [expectationValue_eq_trig bell hG.isHermitian (by norm_num : (1 / 2 : ℝ) ≠ 0) hG_sq θ]
  have hG_diag : ∀ u v : Fin 2 → Bool,
      G u v = if u = v then (if u 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) else 0 := by
    intro u v
    dsimp only [G]
    by_cases huv : u = v
    · subst huv
      rw [liftFirstQubit_apply_of_eq (by decide : 1 ≤ 2) _ (fun _ _ ↦ rfl)]
      simp [Matrix.smul_apply, Cslib.Quantum.pauliZ_apply]
    · simp only [huv, ↓reduceIte]
      by_cases h1 : ∀ i : Fin 2, i.1 ≠ 0 → u i = v i
      · rw [liftFirstQubit_apply_of_eq (by decide : 1 ≤ 2) _ h1]
        have h0 : u 0 ≠ v 0 := by
          intro h0eq
          apply huv
          funext i
          fin_cases i
          · exact h0eq
          · exact h1 1 (by decide)
        simp [Matrix.smul_apply, Cslib.Quantum.pauliZ_apply, h0]
      · exact liftFirstQubit_apply_of_ne (by decide : 1 ≤ 2) _ h1
  have hEA : (complexExpectation bell XX).re = 1 := by
    rw [complexExpectation_superposition_ket]
    simp [XX, x00, x11, Cslib.Quantum.pauliX_apply]
    norm_num
  have hEGAG : (complexExpectation bell (G * XX * G)).re = -(1 / 4) := by
    rw [complexExpectation_superposition_ket]
    have hmul : ∀ u v : Fin 2 → Bool,
        (G * XX * G) u v =
          (if u 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) * XX u v *
            (if v 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) := by
      intro u v
      simp only [Matrix.mul_apply, hG_diag, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [hmul, hmul, hmul, hmul]
    simp [XX, x00, x11, Cslib.Quantum.pauliX_apply]
    norm_num
  have hEcomm : (complexExpectation bell (Complex.I • (G * XX - XX * G))).re = 0 := by
    rw [complexExpectation_superposition_ket]
    have hGX : ∀ u v : Fin 2 → Bool,
        (G * XX) u v = (if u 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) * XX u v := by
      intro u v
      simp only [Matrix.mul_apply, hG_diag, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hXG : ∀ u v : Fin 2 → Bool,
        (XX * G) u v = XX u v * (if v 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) := by
      intro u v
      simp only [Matrix.mul_apply, hG_diag, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.smul_apply, Matrix.sub_apply, hGX, hXG, smul_eq_mul]
    simp [XX, x00, x11, Cslib.Quantum.pauliX_apply]
  rw [hEA, hEGAG, hEcomm]
  have h2r : 2 * (1 / 2 : ℝ) * θ = θ := by ring
  rw [h2r]
  norm_num

/-! ### 2. Compiled-Source Discrepancy Counterexamples (`README.md` `## Formalization Notes`) -/

/-- Counterexample for Remark 1.1 (`main.tex:114`): for the `1`-gate generator
`G = diag(3, 1)` (`e₀ = 3`, `e₁ = 1`, `e₀ - e₁ = 2`), subtracting `((e₀ - e₁) / 2) • 1 = 1`
gives spectrum `{2, 0} ≠ {1, -1}`, whereas subtracting `((e₀ + e₁) / 2) • 1 = 2 • 1` gives
the symmetric spectrum `{1, -1}`. -/
theorem counterexample_remark_phase_shift :
    let G : QubitOp 1 := Matrix.diagonal fun x : Fin 1 → Bool ↦ if x 0 then (1 : ℂ) else (3 : ℂ)
    IsRGate G 1 ∧
      spectrum ℝ (G - (((3 - 1) / 2 : ℝ) : ℂ) • (1 : QubitOp 1)) ≠ {1, -1} ∧
      spectrum ℝ (G - (((3 + 1) / 2 : ℝ) : ℂ) • (1 : QubitOp 1)) = {1, -1} := by
  intro G
  have hG_herm : G.IsHermitian := by
    ext y x
    by_cases h : y = x
    · subst h; cases hy : y 0 <;> simp [G, hy]
    · simp [G, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hG_spec : spectrum ℝ G = {3, 1} := by
    ext s
    rw [spectrum.mem_iff]
    have hdiag : algebraMap ℝ (QubitOp 1) s - G =
        Matrix.diagonal fun x : Fin 1 → Bool ↦ (s : ℂ) - if x 0 then (1 : ℂ) else (3 : ℂ) := by
      ext y x
      by_cases h : y = x
      · subst h; simp [G, Algebra.algebraMap_eq_smul_one]
      · simp [G, h, Algebra.algebraMap_eq_smul_one]
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simp only [isUnit_iff_ne_zero, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx⟩
      cases hx0 : x 0
      · left
        rw [hx0] at hx
        simp only [Bool.false_eq_true, ↓reduceIte, sub_eq_zero] at hx
        exact_mod_cast hx
      · right
        rw [hx0] at hx
        simp only [↓reduceIte, sub_eq_zero] at hx
        exact_mod_cast hx
    · rintro (rfl | rfl)
      · refine ⟨fun _ ↦ false, ?_⟩
        simp
      · refine ⟨fun _ ↦ true, ?_⟩
        simp
  have hG_rGate : IsRGate G 1 := ⟨hG_herm, 3, 1, by norm_num, by norm_num, hG_spec⟩
  have hspec_shift : ∀ c x : ℝ, x ∈ spectrum ℝ (G - (c : ℂ) • (1 : QubitOp 1)) ↔
      x + c = 3 ∨ x + c = 1 := by
    intro c x
    rw [spectrum.mem_iff]
    have hEq : algebraMap ℝ (QubitOp 1) x - (G - (c : ℂ) • (1 : QubitOp 1)) =
        algebraMap ℝ (QubitOp 1) (x + c) - G := by
      ext y z
      by_cases h : y = z <;> simp [h, Algebra.algebraMap_eq_smul_one]
      ring
    rw [hEq, ← spectrum.mem_iff, hG_spec]
    simp
  refine ⟨hG_rGate, ?_, ?_⟩
  · intro heq
    have hmem : (2 : ℝ) ∈ spectrum ℝ (G - (((3 - 1) / 2 : ℝ) : ℂ) • (1 : QubitOp 1)) := by
      rw [hspec_shift]
      left
      norm_num
    rw [heq] at hmem
    simp at hmem
    norm_num at hmem
  · ext x
    rw [hspec_shift]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;> linarith
    · rintro (h | h) <;> [left; right] <;> linarith

/-- Counterexample for Corollary 1.1 (`main.tex:205`): for `f(θ) = cos θ ∈ ℱ_{1/2}`,
`f''(0) = -1 ≠ -2 = 2 g_gPSR(0, π / (2r), 0)`, whereas `2r g_gPSR(0, π / (2r), 0) = -1`. -/
theorem counterexample_corollary1_second_deriv_factor :
    let f : ℝ → ℝ := fun θ ↦ Real.cos (2 * (1 / 2 : ℝ) * θ)
    f ∈ rGateExpectationValues 1 (1 / 2) ∧
      iteratedDeriv 2 f 0 ≠ 2 * generalizedPSR (1 / 2) f 0 (Real.pi / (2 * (1 / 2))) 0 := by
  intro f
  refine ⟨cos_two_mul_mem_rGateExpectationValues (q := 1) le_rfl (by norm_num), ?_⟩
  have hd2 : iteratedDeriv 2 f 0 = -1 := by
    have hfun : f = fun θ ↦ 0 + 1 * Real.cos (2 * (1 / 2 : ℝ) * θ) +
        0 * Real.sin (2 * (1 / 2 : ℝ) * θ) := by
      funext θ
      simp [f]
    rw [hfun, iteratedDeriv_two_trig]
    norm_num
  have hgpsr : generalizedPSR (1 / 2) f 0 (Real.pi / (2 * (1 / 2))) 0 = -1 := by
    rw [generalizedPSR_eq_mul_sub]
    simp only [f, zero_add, sub_zero, mul_zero, Real.cos_zero]
    have harg : 2 * (1 / 2 : ℝ) * (Real.pi / (2 * (1 / 2 : ℝ))) = Real.pi := by ring
    rw [harg, Real.cos_pi]
    norm_num
  rw [hd2, hgpsr]
  norm_num

/-- Counterexample for Corollary 1.1 (`main.tex:212`, coefficient `-1/(4r²)` vs. `-4r²`): for
`f(θ) = sin(2θ) ∈ ℱ_1`, `f^{(3)}(0) = -8 ≠ -1/2 = -(1 / (4 · 1²)) f^{(1)}(0)`. -/
theorem counterexample_corollary1_higher_deriv_coeff :
    let f : ℝ → ℝ := fun θ ↦ Real.sin (2 * (1 : ℝ) * θ)
    f ∈ rGateExpectationValues 1 1 ∧
      iteratedDeriv 3 f 0 ≠ -(1 / (4 * (1 : ℝ) ^ 2)) * iteratedDeriv 1 f 0 := by
  intro f
  have hf : f ∈ rGateExpectationValues 1 1 :=
    sin_two_mul_mem_rGateExpectationValues (q := 1) le_rfl one_ne_zero
  refine ⟨hf, ?_⟩
  have hd1 : iteratedDeriv 1 f 0 = 2 := by
    rw [iteratedDeriv_one]
    have h := deriv_trig 0 0 1 1 0
    simpa [f] using h
  have hd3 : iteratedDeriv 3 f 0 = -8 := by
    rw [iteratedDeriv_add_two_eq_neg_four_r_sq_mul hf le_rfl 0, hd1]
    norm_num
  rw [hd3, hd1]
  norm_num

/-- Counterexample for Corollary 1.1 (`main.tex:212`, `n = 0`): for the constant expectation value
`f(θ) = 1 ∈ ℱ_{1/2}`, `f^{(2)}(0) = 0`, contradicting both `-(4r²) f^{(0)}(0)` and
`-(1 / (4r²)) f^{(0)}(0)`. -/
theorem counterexample_corollary1_higher_deriv_zero :
    let f : ℝ → ℝ := fun _ ↦ 1
    f ∈ rGateExpectationValues 1 (1 / 2) ∧
      iteratedDeriv 2 f 0 ≠ -(4 * (1 / 2 : ℝ) ^ 2) * iteratedDeriv 0 f 0 ∧
      iteratedDeriv 2 f 0 ≠ -(1 / (4 * (1 / 2 : ℝ) ^ 2)) * iteratedDeriv 0 f 0 := by
  intro f
  have hd2 : iteratedDeriv 2 f 0 = 0 := by
    have hfun : f = fun θ ↦ 1 + 0 * Real.cos (2 * (1 / 2 : ℝ) * θ) +
        0 * Real.sin (2 * (1 / 2 : ℝ) * θ) := by
      funext θ
      simp [f]
    rw [hfun, iteratedDeriv_two_trig]
    norm_num
  have hd0 : iteratedDeriv 0 f 0 = 1 := by simp [f]
  refine ⟨const_one_mem_rGateExpectationValues (q := 1) le_rfl (by norm_num), ?_, ?_⟩
  · rw [hd2, hd0]; norm_num
  · rw [hd2, hd0]; norm_num

/-- Counterexample for Corollary 1.3 (`main.tex:263, 271`): for `f(θ) = sin θ ∈ ℱ_{1/2}` at
`θ = 0`, `h = π / 2`, both `g_gPSR(0, 0, h) = h g_bFD(0, h)` and the unscaled backward-FD bias
formula fail (missing a factor of `r = 1/2`). -/
theorem counterexample_corollary3_bfd_prefactor_and_bias :
    let f : ℝ → ℝ := fun θ ↦ Real.sin (2 * (1 / 2 : ℝ) * θ)
    let r : ℝ := 1 / 2
    let h : ℝ := Real.pi / 2
    f ∈ rGateExpectationValues 1 r ∧
      generalizedPSR r f 0 0 h ≠ h * backwardFiniteDiff f 0 h ∧
      backwardFiniteDiff f 0 h - deriv f 0 ≠
        (Real.sin (2 * r * h) / (2 * h) - 1) * deriv f 0 +
          (Real.cos (2 * r * h) - 1) / (4 * r * h) * iteratedDeriv 2 f 0 := by
  intro f r h
  refine ⟨sin_two_mul_mem_rGateExpectationValues (q := 1) le_rfl (by norm_num), ?_, ?_⟩
  · rw [generalizedPSR_eq_mul_sub, backwardFiniteDiff_eq_div]
    simp only [f, r, h, add_zero, zero_sub, mul_zero, Real.sin_zero]
    have harg : 2 * (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    have hpi : Real.pi / 2 ≠ 0 := by positivity
    field_simp [hpi]
    norm_num
  · have hd1 : deriv f 0 = 1 := by
      have h1 := deriv_trig 0 0 1 (1 / 2) 0
      simpa [f] using h1
    have hd2 : iteratedDeriv 2 f 0 = 0 := by
      have h2 := iteratedDeriv_two_trig 0 0 1 (1 / 2) 0
      simpa [f] using h2
    have hbfd : backwardFiniteDiff f 0 h = 2 / Real.pi := by
      rw [backwardFiniteDiff_eq_div]
      simp only [f, h, zero_sub, mul_zero, Real.sin_zero]
      have harg : 2 * (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 2) := by ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rw [hbfd, hd1, hd2]
    have harg : 2 * r * h = Real.pi / 2 := by dsimp only [r, h]; ring
    rw [harg, Real.sin_pi_div_two]
    dsimp only [h]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    intro heq
    have hsimp : (1 / (2 * (Real.pi / 2)) - 1) * 1 +
        (Real.cos (Real.pi / 2) - 1) / (4 * r * (Real.pi / 2)) * 0 = 1 / Real.pi - 1 := by
      ring
    rw [hsimp] at heq
    have hEq : 2 / Real.pi = 1 / Real.pi := by linarith
    have h21 : (2 : ℝ) = 1 := by
      have := congrArg (· * Real.pi) hEq
      field_simp [hpi] at this
      exact this
    norm_num at h21

/-- Counterexample for Corollary 1.3 (`main.tex:274`): for two independent Born-rule one-shot
measurements of `A = X` in state `|0⟩` evolved under `G = (1/2) Z` at `θ = 0`, `h = 1`, each
one-shot variance is `σ₁² = 1`, so
`Var(ĝ_bFD(0, 1)) = 2 ≠ 1/2 = (σ₁²(0) + σ₁²(-1)) / (4 · 1²)`. -/
theorem counterexample_corollary3_bfd_variance :
    let ψ : Cslib.Quantum.Qubits 1 := Cslib.Quantum.ket (fun _ ↦ false)
    let G : QubitOp 1 := liftFirstQubit le_rfl (((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pauliZ)
    let A : QubitOp 1 := liftFirstQubit le_rfl Cslib.Quantum.pauliX
    let hψ : ‖ψ‖ = 1 := Cslib.Quantum.norm_ket _
    let hG : IsRGate G (1 / 2) := isRGate_pauliZ_lift (q := 1) le_rfl (by norm_num)
    let hA : A.IsHermitian := isHermitian_liftFirstQubit le_rfl Cslib.Quantum.pauliX_isHermitian
    let μ := (oneShotMeasure ψ hψ hG.isHermitian hA 0).prod
      (oneShotMeasure ψ hψ hG.isHermitian hA (0 - 1))
    let gHat : (Fin 1 → Bool) × (Fin 1 → Bool) → ℝ :=
      fun p ↦ (hA.eigenvalues p.1 - hA.eigenvalues p.2) / 1
    Var[gHat; μ] = 2 ∧
      Var[gHat; μ] ≠
        (oneShotVariance ψ hψ hG.isHermitian hA 0 +
          oneShotVariance ψ hψ hG.isHermitian hA (0 - 1)) / (4 * (1 : ℝ) ^ 2) := by
  intro ψ G A hψ hG hA μ gHat
  have hG_sq : G * G = (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : QubitOp 1) :=
    pauliZ_lift_sq (q := 1) le_rfl (1 / 2)
  have hA_sq : A * A = 1 := by
    dsimp only [A]
    rw [← liftFirstQubit_mul, Cslib.Quantum.pauliX_mul_self, liftFirstQubit_one]
  have hket_exp : ∀ M : Matrix Bool Bool ℂ,
      complexExpectation ψ (liftFirstQubit le_rfl M) = M false false := by
    intro M
    rw [complexExpectation_ket, liftFirstQubit_apply_of_eq le_rfl M (fun _ _ ↦ rfl)]
  have hexp_zero : ∀ θ : ℝ, expectationValue ψ G A θ = 0 := by
    intro θ
    rw [expectationValue_eq_trig ψ hG.isHermitian (by norm_num : (1 / 2 : ℝ) ≠ 0) hG_sq θ]
    have hEA : (complexExpectation ψ A).re = 0 := by
      rw [hket_exp Cslib.Quantum.pauliX]
      simp [Cslib.Quantum.pauliX_apply]
    have hGAG : G * A * G =
        liftFirstQubit le_rfl ((-((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX) := by
      dsimp only [G, A]
      rw [← liftFirstQubit_mul, ← liftFirstQubit_mul, pauliZ_mul_pauliX_mul_pauliZ]
    have hEGAG : (complexExpectation ψ (G * A * G)).re = 0 := by
      rw [hGAG, hket_exp]
      simp [Cslib.Quantum.pauliX_apply]
    have hcomm : Complex.I • (G * A - A * G) =
        liftFirstQubit le_rfl (Complex.I • ((((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pauliZ) *
          Cslib.Quantum.pauliX -
            Cslib.Quantum.pauliX * (((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pauliZ))) := by
      dsimp only [G, A]
      rw [← liftFirstQubit_mul, ← liftFirstQubit_mul, ← liftFirstQubit_sub, ← liftFirstQubit_smul]
    have hEcomm : (complexExpectation ψ (Complex.I • (G * A - A * G))).re = 0 := by
      rw [hcomm, hket_exp]
      simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]
    rw [hEA, hEGAG, hEcomm]
    norm_num
  have hvar1 : ∀ θ : ℝ, oneShotVariance ψ hψ hG.isHermitian hA θ = 1 := by
    intro θ
    rw [oneShotVariance_eq_expectation_sq_sub, hA_sq, hexp_zero,
      expectationValue_one hψ hG.isHermitian θ]
    norm_num
  have hcor := (backwardFiniteDiff_oneShot_bias_and_variance ψ hψ hG hA 0 1 one_ne_zero).2
  change Var[gHat; μ] =
      (oneShotVariance ψ hψ hG.isHermitian hA 0 +
        oneShotVariance ψ hψ hG.isHermitian hA (0 - 1)) / (1 : ℝ) ^ 2 at hcor
  rw [hvar1 0, hvar1 (0 - 1)] at hcor ⊢
  constructor
  · linarith
  · linarith

/-- Counterexample for Corollary 1.3 (`main.tex:277`, forward-FD bias sign): for
`f(θ) = cos θ ∈ ℱ_{1/2}` at `θ = 0`, `h = π / 2`, `f'(0) = 0` and `f''(0) = -1`, so the forward
finite-difference bias is `-2 / π` whereas the backward finite-difference bias is `+2 / π`. -/
theorem counterexample_corollary3_ffd_bias_sign :
    let f : ℝ → ℝ := fun θ ↦ Real.cos (2 * (1 / 2 : ℝ) * θ)
    let r : ℝ := 1 / 2
    let h : ℝ := Real.pi / 2
    f ∈ rGateExpectationValues 1 r ∧
      forwardFiniteDiff f 0 h - deriv f 0 ≠ backwardFiniteDiff f 0 h - deriv f 0 := by
  intro f r h
  have hf : f ∈ rGateExpectationValues 1 r :=
    cos_two_mul_mem_rGateExpectationValues (q := 1) le_rfl (by norm_num)
  refine ⟨hf, ?_⟩
  rw [forwardFiniteDiff_bias hf 0 h (by positivity),
    backwardFiniteDiff_bias hf 0 h (by positivity)]
  have hd2 : iteratedDeriv 2 f 0 = -1 := by
    have hfun : f = fun θ ↦ 0 + 1 * Real.cos (2 * (1 / 2 : ℝ) * θ) +
        0 * Real.sin (2 * (1 / 2 : ℝ) * θ) := by
      funext θ
      simp [f]
    rw [hfun, iteratedDeriv_two_trig]
    norm_num
  rw [hd2]
  have harg : 2 * r * h = Real.pi / 2 := by dsimp only [r, h]; ring
  rw [harg, Real.cos_pi_div_two]
  dsimp only [r, h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  intro heq
  have hzero : (0 - 1) / (4 * (1 / 2 : ℝ) ^ 2 * (Real.pi / 2)) * (-1) = 0 := by linarith
  have hval : (0 - 1) / (4 * (1 / 2 : ℝ) ^ 2 * (Real.pi / 2)) * (-1) = 2 / Real.pi := by
    field_simp [hpi]
    ring
  rw [hval] at hzero
  exact div_ne_zero two_ne_zero hpi hzero

/-- Counterexample for the two-parameter Hessian display in Section 3 (`main.tex:383-393`):
for `f(θ₁, θ₂) = cos(2rθ₁) cos(2rθ₂)` (realized by two commuting `r`-gates and a traceless Pauli
observable) at `θ₁ = θ₂ = 0` and `γ₁ = γ₂ = 0`, the LHS evaluates to `2` while the RHS evaluates
to `-4r² ≤ 0`. -/
theorem counterexample_discussion_two_param_hessian (r : ℝ) :
    let f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ Real.cos (2 * r * θ₁) * Real.cos (2 * r * θ₂)
    let lhs := f (0 + 0) (0 + 0) + f (0 - 0) (0 - 0) -
      2 * Real.sin (r * 0) ^ 2 * Real.sin (r * 0) ^ 2 * f (0 + Real.pi / 2) (0 + Real.pi / 2)
    let d12 := deriv (fun θ₁ ↦ deriv (fun θ₂ ↦ f θ₁ θ₂) 0) 0
    let d11 := iteratedDeriv 2 (fun θ₁ ↦ f θ₁ 0) 0
    let d22 := iteratedDeriv 2 (fun θ₂ ↦ f 0 θ₂) 0
    let rhs := 2 * Real.sin (2 * r * 0) * Real.sin (2 * r * 0) * d12 +
      (1 / 4) * Real.cos (r * 0) ^ 2 * (5 - 3 * Real.cos (2 * r * 0)) * d11 +
      (1 / 4) * Real.cos (r * 0) ^ 2 * (5 - 3 * Real.cos (2 * r * 0)) * d22
    lhs = 2 ∧ rhs = -(4 * r ^ 2) ∧ lhs ≠ rhs := by
  intro f lhs d12 d11 d22 rhs
  have hlhs : lhs = 2 := by
    simp [lhs, f]
    norm_num
  have hd11 : d11 = -(4 * r ^ 2) := by
    have h1 : (fun θ₁ ↦ f θ₁ 0) =
        fun θ₁ ↦ 0 + 1 * Real.cos (2 * r * θ₁) + 0 * Real.sin (2 * r * θ₁) := by
      funext θ₁
      simp [f]
    dsimp only [d11]
    rw [h1, iteratedDeriv_two_trig]
    simp
  have hd22 : d22 = -(4 * r ^ 2) := by
    have h2 : (fun θ₂ ↦ f 0 θ₂) =
        fun θ₂ ↦ 0 + 1 * Real.cos (2 * r * θ₂) + 0 * Real.sin (2 * r * θ₂) := by
      funext θ₂
      simp [f]
    dsimp only [d22]
    rw [h2, iteratedDeriv_two_trig]
    simp
  have hrhs : rhs = -(4 * r ^ 2) := by
    dsimp only [rhs]
    rw [hd11, hd22]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, one_pow]
    ring
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  nlinarith [sq_nonneg r]

end Papers.arxiv_2106_01388
