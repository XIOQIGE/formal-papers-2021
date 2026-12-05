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

public import Papers.arxiv_2106_01388.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Reduction, Euler Identity, and Trigonometric Structure of `r`-Gate Expectation Values

This module formalizes Remark 1.1 (`main.tex:112-120`) and the trigonometric representation of
expectation values in `ℱ_r` used in Theorems 1 and 2 (`main.tex:150-189, 291-337`):

- `exists_symmetric_generator_of_isRGate`: shifting any `r`-gate generator `G` with eigenvalues
  `e₀, e₁` (`e₀ - e₁ = 2r`) by `c = (e₀ + e₁) / 2` yields a Hermitian generator `G₀ = G - c • 1`
  with symmetric spectrum `{r, -r}`, `G₀ * G₀ = r² • 1`, and identical expectation values
  (Remark 1.1, `main.tex:112-120`; see `README.md` `## Formalization Notes` for the sign note
  `(e₀ + e₁) / 2` vs. `(e₀ - e₁) / 2` at `main.tex:114`).
- `paramGate_eq_cos_sub_I_sin`: Euler's formula
  `e^{-i θ G₀} = cos(r θ) • 1 - i (sin(r θ) / r) • G₀` (`eq:euler`, `main.tex:117`).
- `expectationValue_eq_trig` and `exists_trig_coeffs_of_mem_rGateExpectationValues`: every
  `f ∈ ℱ_r` has the exact first-harmonic trigonometric form
  `f(θ) = c₀ + c₁ cos(2rθ) + c₂ sin(2rθ)`.
- `deriv_expectationValue_eq_commutator` (`main.tex:177, 331-332`),
  `expectationValue_add_pi_div_two_r` (`main.tex:176`),
  `iteratedDeriv_two_expectationValue`, `periodic_pi_div_r`, and
  `contDiff_of_mem_rGateExpectationValues`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2106_01388

/-! ### 1. Spectral Reduction (Remark 1.1) and Euler Identity -/

private lemma spectrum_sub_smul_one {q : ℕ} (G : QubitOp q) (c : ℝ) (x : ℝ) :
    x ∈ spectrum ℝ (G - (c : ℂ) • (1 : QubitOp q)) ↔ x + c ∈ spectrum ℝ G := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hEq : algebraMap ℝ (QubitOp q) x - (G - (c : ℂ) • (1 : QubitOp q)) =
      algebraMap ℝ (QubitOp q) (x + c) - G := by
    ext i j
    by_cases h : i = j
    · simp [h, Algebra.algebraMap_eq_smul_one]
      ring
    · simp [h, Algebra.algebraMap_eq_smul_one]
  rw [hEq]

private lemma mul_self_eq_sq_smul_one_of_spectrum_pm {q : ℕ} {G₀ : QubitOp q}
    (hG₀ : G₀.IsHermitian) {r : ℝ} (hspec : spectrum ℝ G₀ = {r, -r}) :
    G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
  have heig : ∀ i, (hG₀.eigenvalues i : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by
    intro i
    have hmem : hG₀.eigenvalues i ∈ spectrum ℝ G₀ := hG₀.eigenvalues_mem_spectrum_real i
    rw [hspec] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> rw [h] <;> push_cast <;> ring
  let U : QubitOp q := hG₀.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₀.eigenvectorUnitary.prop
  have hU_hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₀.eigenvectorUnitary.prop
  have hdiag : G₀ = U * Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hG₀.spectral_theorem
  calc
    G₀ * G₀
        = U * Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) * Uᴴ := by
          conv_lhs => rw [hdiag]
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) *
            Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues)) * Uᴴ := by
          rw [hU_hmul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun _ ↦ ((r ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          simpa [Function.comp, sq] using heig i
    _ = U * (((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q)) * Uᴴ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [h]
    _ = ((r ^ 2 : ℝ) : ℂ) • (U * Uᴴ) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
          rw [hU_mul]

/-- Remark 1.1 (`main.tex:112-120`): any `r`-gate generator `G` can be shifted by a real scalar
`c = (e₀ + e₁) / 2` to a Hermitian generator `G₀ = G - c • 1` with symmetric spectrum `{r, -r}`,
satisfying `G₀² = r² • 1`, differing in gate evolution only by a global phase `e^{-i θ c}`, and
inducing the exact same expectation value function `expectationValue ψ G A`. -/
theorem exists_symmetric_generator_of_isRGate {q : ℕ} {G : QubitOp q} {r : ℝ}
    (hG : IsRGate G r) :
    ∃ (c : ℝ) (G₀ : QubitOp q),
      G₀ = G - (c : ℂ) • (1 : QubitOp q) ∧
      G₀.IsHermitian ∧
      spectrum ℝ G₀ = {r, -r} ∧
      G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) ∧
      (∀ θ : ℝ, paramGate G θ =
        Complex.exp (-(Complex.I * (θ : ℂ) * (c : ℂ))) • paramGate G₀ θ) ∧
      (∀ (ψ : Cslib.Quantum.Qubits q) (A : QubitOp q) (θ : ℝ),
        expectationValue ψ G A θ = expectationValue ψ G₀ A θ) := by
  rcases hG.exists_eigenvalues with ⟨e₀, e₁, _, hdiff, hspec⟩
  let c : ℝ := (e₀ + e₁) / 2
  let G₀ : QubitOp q := G - (c : ℂ) • (1 : QubitOp q)
  have hG₀_herm : G₀.IsHermitian := by
    have hc : ((c : ℂ) • (1 : QubitOp q)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    exact hG.isHermitian.sub hc
  have hG₀_spec : spectrum ℝ G₀ = {r, -r} := by
    ext x
    rw [spectrum_sub_smul_one G c x, hspec]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    dsimp only [c]
    constructor
    · rintro (h | h) <;> [left; right] <;> linarith
    · rintro (h | h) <;> [left; right] <;> linarith
  have hG₀_sq : G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) :=
    mul_self_eq_sq_smul_one_of_spectrum_pm hG₀_herm hG₀_spec
  refine ⟨c, G₀, rfl, hG₀_herm, hG₀_spec, hG₀_sq,
    fun θ ↦ paramGate_eq_phase_smul_sub G c θ,
    fun ψ A θ ↦ expectationValue_sub_smul_one ψ G A c θ⟩

/-- Euler's formula (`eq:euler`, `main.tex:117`): for a Hermitian generator `G₀` satisfying
`G₀² = r² • 1` (`r ≠ 0`),
`e^{-i θ G₀} = cos(r θ) • 1 - i (sin(r θ) / r) • G₀`. -/
theorem paramGate_eq_cos_sub_I_sin {q : ℕ} {G₀ : QubitOp q} (hG₀ : G₀.IsHermitian) {r : ℝ}
    (hr : r ≠ 0) (hsq : G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q)) (θ : ℝ) :
    paramGate G₀ θ =
      (Real.cos (r * θ) : ℂ) • (1 : QubitOp q) -
        (Complex.I * ((Real.sin (r * θ) / r : ℝ) : ℂ)) • G₀ := by
  have heig : ∀ i, hG₀.eigenvalues i = r ∨ hG₀.eigenvalues i = -r := by
    intro i
    have hv := hG₀.mulVec_eigenvectorBasis i
    have hv2 : (G₀ * G₀) *ᵥ (hG₀.eigenvectorBasis i).ofLp =
        ((hG₀.eigenvalues i : ℂ) ^ 2) • (hG₀.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
      ext x
      simp [Complex.real_smul]
    rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    have hv_ne : (hG₀.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖hG₀.eigenvectorBasis i‖ = 1 := hG₀.eigenvectorBasis.orthonormal.1 i
      have hvec0 : hG₀.eigenvectorBasis i = 0 := by
        ext x
        exact congrFun h0 x
      rw [hvec0, norm_zero] at hnorm
      norm_num at hnorm
    have hcoeff : ((r ^ 2 : ℝ) : ℂ) = (hG₀.eigenvalues i : ℂ) ^ 2 :=
      smul_left_injective ℂ hv_ne hv2
    have hreal : hG₀.eigenvalues i ^ 2 = r ^ 2 := by
      exact_mod_cast hcoeff.symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hreal
  let U : QubitOp q := hG₀.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₀.eigenvectorUnitary.prop
  have hU_hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₀.eigenvectorUnitary.prop
  have hdiag : G₀ = U * Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hG₀.spectral_theorem
  conv_lhs => rw [hdiag]
  rw [paramGate_conj_diagonal U hU_mul hU_hmul hG₀.eigenvalues θ]
  have hentry :
      (fun i ↦ Complex.exp (-(Complex.I * (θ : ℂ)) * (hG₀.eigenvalues i : ℂ))) =
        fun i ↦ (Real.cos (r * θ) : ℂ) -
          Complex.I * ((Real.sin (r * θ) / r : ℝ) : ℂ) * (hG₀.eigenvalues i : ℂ) := by
    funext i
    have hcexp : Complex.exp (-(Complex.I * (θ : ℂ)) * (hG₀.eigenvalues i : ℂ)) =
        Complex.exp (((-(θ * hG₀.eigenvalues i) : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [hcexp, Complex.exp_mul_I]
    rcases heig i with h | h <;> rw [h]
    · have h1 : (-(θ * r) : ℝ) = -(r * θ) := by ring
      rw [h1]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      field_simp [hrC]
      ring
    · have h1 : (-(θ * -r) : ℝ) = r * θ := by ring
      rw [h1]
      simp only [Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_div]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      field_simp [hrC]
      ring
  rw [hentry]
  have hdiag_split :
      Matrix.diagonal (fun i ↦ (Real.cos (r * θ) : ℂ) -
        Complex.I * ((Real.sin (r * θ) / r : ℝ) : ℂ) * (hG₀.eigenvalues i : ℂ)) =
      (Real.cos (r * θ) : ℂ) • (1 : QubitOp q) -
        (Complex.I * ((Real.sin (r * θ) / r : ℝ) : ℂ)) •
          Matrix.diagonal (Complex.ofReal ∘ hG₀.eigenvalues) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hU_mul, Matrix.mul_smul, Matrix.smul_mul, ← hdiag]

/-! ### 2. First-Harmonic Trigonometric Representation -/

/-- Expansion of `expectationValue ψ G₀ A θ` into the first-harmonic trigonometric polynomial
`c₀ + c₁ cos(2rθ) + c₂ sin(2rθ)` for a symmetric `r`-gate generator `G₀` (`G₀² = r² • 1`). -/
theorem expectationValue_eq_trig {q : ℕ} (ψ : Cslib.Quantum.Qubits q) {G₀ A : QubitOp q}
    (hG₀ : G₀.IsHermitian) {r : ℝ} (hr : r ≠ 0)
    (hsq : G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q)) (θ : ℝ) :
    expectationValue ψ G₀ A θ =
      ((complexExpectation ψ A).re + (complexExpectation ψ (G₀ * A * G₀)).re / r ^ 2) / 2 +
      ((complexExpectation ψ A).re - (complexExpectation ψ (G₀ * A * G₀)).re / r ^ 2) / 2 *
        Real.cos (2 * r * θ) +
      (complexExpectation ψ (Complex.I • (G₀ * A - A * G₀))).re / (2 * r) *
        Real.sin (2 * r * θ) := by
  let c : ℝ := Real.cos (r * θ)
  let s : ℝ := Real.sin (r * θ) / r
  have hU : paramGate G₀ θ = (c : ℂ) • (1 : QubitOp q) - (Complex.I * (s : ℂ)) • G₀ := by
    simpa [c, s] using paramGate_eq_cos_sub_I_sin hG₀ hr hsq θ
  have hUh : (paramGate G₀ θ)ᴴ = (c : ℂ) • (1 : QubitOp q) + (Complex.I * (s : ℂ)) • G₀ := by
    rw [hU, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hG₀.eq]
    simp [Complex.conj_I, sub_neg_eq_add]
  have hconj : (paramGate G₀ θ)ᴴ * A * paramGate G₀ θ =
      ((c ^ 2 : ℝ) : ℂ) • A + ((s ^ 2 : ℝ) : ℂ) • (G₀ * A * G₀) +
        ((c * s : ℝ) : ℂ) • (Complex.I • (G₀ * A - A * G₀)) := by
    rw [hUh, hU]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
    have hIs : Complex.I * (s : ℂ) * (Complex.I * (s : ℂ)) = -((s ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * (s : ℂ) * (Complex.I * (s : ℂ))
            = (Complex.I * Complex.I) * ((s : ℂ) ^ 2) := by ring
        _ = -((s : ℂ) ^ 2) := by rw [hI2]; ring
    have hc2 : (c : ℂ) * (c : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hcs1 : (c : ℂ) * (Complex.I * (s : ℂ)) = ((c * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcs2 : Complex.I * (s : ℂ) * (c : ℂ) = ((c * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hIs, hc2, hcs1, hcs2, neg_smul, Matrix.mul_assoc]
    abel
  rw [expectationValue_eq_re_conj, hconj, complexExpectation_add, complexExpectation_add,
    Complex.add_re, Complex.add_re, complexExpectation_real_smul_re,
    complexExpectation_real_smul_re, complexExpectation_real_smul_re]
  have hcos : Real.cos (2 * r * θ) = 2 * Real.cos (r * θ) ^ 2 - 1 := by
    rw [show 2 * r * θ = 2 * (r * θ) by ring, Real.cos_two_mul]
  have hsin : Real.sin (2 * r * θ) = 2 * Real.sin (r * θ) * Real.cos (r * θ) := by
    rw [show 2 * r * θ = 2 * (r * θ) by ring, Real.sin_two_mul]
  have hcsq : Real.cos (r * θ) ^ 2 + Real.sin (r * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (r * θ)
  dsimp only [c, s]
  rw [hcos, hsin]
  have hsin2 : Real.sin (r * θ) ^ 2 = 1 - Real.cos (r * θ) ^ 2 := by linarith
  field_simp [hr]
  rw [hsin2]
  ring

/-- Every `f ∈ ℱ_r` is a first-harmonic trigonometric polynomial
`f(θ) = c₀ + c₁ cos(2rθ) + c₂ sin(2rθ)`. -/
theorem exists_trig_coeffs_of_mem_rGateExpectationValues {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ θ : ℝ,
      f θ = c₀ + c₁ * Real.cos (2 * r * θ) + c₂ * Real.sin (2 * r * θ) := by
  rcases mem_rGateExpectationValues_iff.mp hf with ⟨ψ, G, A, _, hG, _, hfeq⟩
  have hr : r ≠ 0 := hG.r_ne_zero
  rcases exists_symmetric_generator_of_isRGate hG with
    ⟨_, G₀, _, hG₀_herm, _, hG₀_sq, _, hexp_eq⟩
  refine ⟨((complexExpectation ψ A).re + (complexExpectation ψ (G₀ * A * G₀)).re / r ^ 2) / 2,
    ((complexExpectation ψ A).re - (complexExpectation ψ (G₀ * A * G₀)).re / r ^ 2) / 2,
    (complexExpectation ψ (Complex.I • (G₀ * A - A * G₀))).re / (2 * r), fun θ ↦ ?_⟩
  rw [hfeq θ, hexp_eq ψ A θ, expectationValue_eq_trig ψ hG₀_herm hr hG₀_sq θ]

/-! ### 3. Derivatives, Periodicity, and Smoothness of Trigonometric Forms -/

/-- First derivative of a first-harmonic trigonometric polynomial. -/
theorem hasDerivAt_trig (c₀ c₁ c₂ r θ : ℝ) :
    HasDerivAt (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x))
      (-(2 * r * c₁) * Real.sin (2 * r * θ) + 2 * r * c₂ * Real.cos (2 * r * θ)) θ := by
  have hmul : HasDerivAt (fun x : ℝ ↦ 2 * r * x) (2 * r) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * r)
  have hcos : HasDerivAt (fun x ↦ c₁ * Real.cos (2 * r * x))
      (c₁ * (-Real.sin (2 * r * θ) * (2 * r))) θ :=
    (hmul.cos).const_mul c₁
  have hsin : HasDerivAt (fun x ↦ c₂ * Real.sin (2 * r * x))
      (c₂ * (Real.cos (2 * r * θ) * (2 * r))) θ :=
    (hmul.sin).const_mul c₂
  have hsum := ((hasDerivAt_const θ c₀).add hcos).add hsin
  convert hsum using 1
  ring

/-- Second derivative of a first-harmonic trigonometric polynomial. -/
theorem hasDerivAt_deriv_trig (c₁ c₂ r θ : ℝ) :
    HasDerivAt
      (fun x ↦ -(2 * r * c₁) * Real.sin (2 * r * x) + 2 * r * c₂ * Real.cos (2 * r * x))
      (-(4 * r ^ 2 * c₁) * Real.cos (2 * r * θ) - 4 * r ^ 2 * c₂ * Real.sin (2 * r * θ)) θ := by
  have hmul : HasDerivAt (fun x : ℝ ↦ 2 * r * x) (2 * r) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * r)
  have hsin : HasDerivAt (fun x ↦ -(2 * r * c₁) * Real.sin (2 * r * x))
      (-(2 * r * c₁) * (Real.cos (2 * r * θ) * (2 * r))) θ :=
    (hmul.sin).const_mul (-(2 * r * c₁))
  have hcos : HasDerivAt (fun x ↦ 2 * r * c₂ * Real.cos (2 * r * x))
      (2 * r * c₂ * (-Real.sin (2 * r * θ) * (2 * r))) θ :=
    (hmul.cos).const_mul (2 * r * c₂)
  have hsum := hsin.add hcos
  convert hsum using 1
  ring

/-- Formula for `deriv` of a first-harmonic trigonometric polynomial. -/
theorem deriv_trig (c₀ c₁ c₂ r θ : ℝ) :
    deriv (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) θ =
      -(2 * r * c₁) * Real.sin (2 * r * θ) + 2 * r * c₂ * Real.cos (2 * r * θ) :=
  (hasDerivAt_trig c₀ c₁ c₂ r θ).deriv

/-- Formula for `iteratedDeriv 2` of a first-harmonic trigonometric polynomial. -/
theorem iteratedDeriv_two_trig (c₀ c₁ c₂ r θ : ℝ) :
    iteratedDeriv 2 (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) θ =
      -(4 * r ^ 2 * c₁) * Real.cos (2 * r * θ) - 4 * r ^ 2 * c₂ * Real.sin (2 * r * θ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) =
      fun x ↦ -(2 * r * c₁) * Real.sin (2 * r * x) + 2 * r * c₂ * Real.cos (2 * r * x) := by
    funext x
    exact deriv_trig c₀ c₁ c₂ r x
  rw [hfun]
  exact (hasDerivAt_deriv_trig c₁ c₂ r θ).deriv

/-- Smoothness (`C^∞`) of every first-harmonic trigonometric polynomial. -/
theorem contDiff_trig (c₀ c₁ c₂ r : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) := by
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 * r * x) := contDiff_const.mul contDiff_id
  exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hlin))).add
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

/-- Smoothness (`C^∞`) of every `f ∈ ℱ_r`. -/
theorem contDiff_of_mem_rGateExpectationValues {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) : ContDiff ℝ ⊤ f := by
  rcases exists_trig_coeffs_of_mem_rGateExpectationValues hf with ⟨c₀, c₁, c₂, hfeq⟩
  have hfun : f = fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x) :=
    funext hfeq
  rw [hfun]
  exact contDiff_trig c₀ c₁ c₂ r

/-- Higher-order derivative recurrence for first-harmonic trigonometric polynomials:
for every `n ≥ 1`, `f^{(n + 2)}(θ) = -4 r² f^{(n)}(θ)`. -/
theorem iteratedDeriv_add_two_trig (c₀ c₁ c₂ r : ℝ) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    iteratedDeriv (n + 2)
        (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) θ =
      -(4 * r ^ 2) *
        iteratedDeriv n
          (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hshift : ∀ k : ℕ,
      iteratedDeriv (k + 1)
          (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) θ =
        c₁ * (2 * r) ^ (k + 1) * iteratedDeriv (k + 1) Real.cos (2 * r * θ) +
          c₂ * (2 * r) ^ (k + 1) * iteratedDeriv (k + 1) Real.sin (2 * r * θ) := by
    intro k
    have hcd_cos : ContDiff ℝ (k + 1 : ℕ) (fun x : ℝ ↦ Real.cos (2 * r * x)) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
    have hcd_sin : ContDiff ℝ (k + 1 : ℕ) (fun x : ℝ ↦ Real.sin (2 * r * x)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
    have hcd1 : ContDiffAt ℝ (k + 1) (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x)) θ :=
      (contDiff_const.add (contDiff_const.mul hcd_cos)).contDiffAt
    have hcd2 : ContDiffAt ℝ (k + 1) (fun x ↦ c₂ * Real.sin (2 * r * x)) θ :=
      (contDiff_const.mul hcd_sin).contDiffAt
    have hadd :
        (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x)) =
          (fun x ↦ c₀ + c₁ * Real.cos (2 * r * x)) + (fun x ↦ c₂ * Real.sin (2 * r * x)) := rfl
    rw [hadd, iteratedDeriv_add hcd1 hcd2]
    dsimp only
    have hk : 0 < k + 1 := Nat.succ_pos k
    rw [iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    have hcomp_cos := congrFun
      (iteratedDeriv_comp_const_mul (n := k + 1) (Real.contDiff_cos.of_le le_top) (2 * r)) θ
    have hcomp_sin := congrFun
      (iteratedDeriv_comp_const_mul (n := k + 1) (Real.contDiff_sin.of_le le_top) (2 * r)) θ
    rw [hcomp_cos, hcomp_sin]
    ring
  have hcos2 : iteratedDeriv (m + 1 + 2) Real.cos (2 * r * θ) =
      -iteratedDeriv (m + 1) Real.cos (2 * r * θ) := by
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, show m + 2 = (m + 1) + 1 by omega, Real.iteratedDeriv_add_one_sin]
  have hsin2 : iteratedDeriv (m + 1 + 2) Real.sin (2 * r * θ) =
      -iteratedDeriv (m + 1) Real.sin (2 * r * θ) := by
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Real.iteratedDeriv_add_one_sin,
      show m + 2 = (m + 1) + 1 by omega, Real.iteratedDeriv_add_one_cos, Pi.neg_apply]
  have hL := hshift (m + 2)
  have hR := hshift m
  rw [show m + 2 + 1 = m + 1 + 2 by omega] at hL
  rw [hL, hR, hcos2, hsin2]
  ring

/-- Periodicity of `f ∈ ℱ_r`: `f(θ + π / r) = f(θ)`. -/
theorem periodic_pi_div_r {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ : ℝ) :
    f (θ + Real.pi / r) = f θ := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  rcases exists_trig_coeffs_of_mem_rGateExpectationValues hf with ⟨c₀, c₁, c₂, hfeq⟩
  rw [hfeq, hfeq]
  have harg : 2 * r * (θ + Real.pi / r) = 2 * r * θ + 2 * Real.pi := by
    field_simp [hr]
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `2π / r`-periodicity of `f ∈ ℱ_r` (matching the domain `[0, 2π / r)` in Definition 2,
`main.tex:104`). -/
theorem periodic_two_pi_div_r {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ : ℝ) :
    f (θ + 2 * Real.pi / r) = f θ := by
  have hsplit : θ + 2 * Real.pi / r = (θ + Real.pi / r) + Real.pi / r := by ring
  rw [hsplit, periodic_pi_div_r hf, periodic_pi_div_r hf]

/-! ### 4. Commutator Formula for `f'` and Quarter-Period Formula for `f''` -/

/-- Exact commutator formula for the derivative of any `r`-gate expectation value:
`f'(θ) = ⟨φ(θ)| [iG, A] |φ(θ)⟩` (`main.tex:177, 331-332`). -/
theorem deriv_expectationValue_eq_commutator {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    {G A : QubitOp q} {r : ℝ} (hG : IsRGate G r) (θ : ℝ) :
    deriv (expectationValue ψ G A) θ =
      (complexExpectation (evolvedState ψ G θ) (Complex.I • (G * A - A * G))).re := by
  have hr : r ≠ 0 := hG.r_ne_zero
  rcases exists_symmetric_generator_of_isRGate hG with
    ⟨c, G₀, hG₀_eq, hG₀_herm, _, hG₀_sq, _, hexp_eq⟩
  have hshift : deriv (expectationValue ψ G A) θ =
      deriv (expectationValue (evolvedState ψ G θ) G₀ A) 0 := by
    have hfun : (fun γ ↦ expectationValue ψ G A (θ + γ)) =
        expectationValue (evolvedState ψ G θ) G₀ A := by
      funext γ
      rw [expectationValue_add, hexp_eq]
    have hderiv := congrArg (fun g : ℝ → ℝ ↦ deriv g 0) hfun
    have hcomp : deriv (fun γ ↦ expectationValue ψ G A (θ + γ)) 0 =
        deriv (expectationValue ψ G A) θ := by
      simpa using deriv_comp_const_add (expectationValue ψ G A) θ 0
    rw [hcomp] at hderiv
    exact hderiv
  rw [hshift]
  have htrig : expectationValue (evolvedState ψ G θ) G₀ A =
      fun γ ↦
        ((complexExpectation (evolvedState ψ G θ) A).re +
          (complexExpectation (evolvedState ψ G θ) (G₀ * A * G₀)).re / r ^ 2) / 2 +
        ((complexExpectation (evolvedState ψ G θ) A).re -
          (complexExpectation (evolvedState ψ G θ) (G₀ * A * G₀)).re / r ^ 2) / 2 *
          Real.cos (2 * r * γ) +
        (complexExpectation (evolvedState ψ G θ)
          (Complex.I • (G₀ * A - A * G₀))).re / (2 * r) * Real.sin (2 * r * γ) := by
    funext γ
    exact expectationValue_eq_trig (evolvedState ψ G θ) hG₀_herm hr hG₀_sq γ
  rw [htrig, deriv_trig]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one]
  have hcomm : G₀ * A - A * G₀ = G * A - A * G := by
    rw [hG₀_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hcomm]
  field_simp [hr]

/-- Quarter-period evaluation (`main.tex:176`): for a symmetric `r`-gate generator `G₀`,
`f(θ + π / (2r)) = ⟨φ(θ)| G₀ A G₀ |φ(θ)⟩ / r²`. -/
theorem expectationValue_add_pi_div_two_r {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    {G₀ A : QubitOp q} (hG₀ : G₀.IsHermitian) {r : ℝ} (hr : r ≠ 0)
    (hsq : G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q)) (θ : ℝ) :
    expectationValue ψ G₀ A (θ + Real.pi / (2 * r)) =
      (complexExpectation (evolvedState ψ G₀ θ) (G₀ * A * G₀)).re / r ^ 2 := by
  rw [expectationValue_add, expectationValue_eq_trig (evolvedState ψ G₀ θ) hG₀ hr hsq]
  have harg : 2 * r * (Real.pi / (2 * r)) = Real.pi := by
    field_simp [hr]
  rw [harg, Real.cos_pi, Real.sin_pi]
  ring

/-- Second-derivative formula for a symmetric `r`-gate generator `G₀`:
`f''(θ) = 2 ⟨φ(θ)| G₀ A G₀ |φ(θ)⟩ - 2 r² f(θ)`. -/
theorem iteratedDeriv_two_expectationValue {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    {G₀ A : QubitOp q} (hG₀ : G₀.IsHermitian) {r : ℝ} (hr : r ≠ 0)
    (hsq : G₀ * G₀ = ((r ^ 2 : ℝ) : ℂ) • (1 : QubitOp q)) (θ : ℝ) :
    iteratedDeriv 2 (expectationValue ψ G₀ A) θ =
      2 * (complexExpectation (evolvedState ψ G₀ θ) (G₀ * A * G₀)).re -
        2 * r ^ 2 * expectationValue ψ G₀ A θ := by
  have hshift : iteratedDeriv 2 (expectationValue ψ G₀ A) θ =
      iteratedDeriv 2 (expectationValue (evolvedState ψ G₀ θ) G₀ A) 0 := by
    have hfun : (fun γ ↦ expectationValue ψ G₀ A (θ + γ)) =
        expectationValue (evolvedState ψ G₀ θ) G₀ A := by
      funext γ
      exact expectationValue_add ψ G₀ A θ γ
    have hderiv := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 2 g 0) hfun
    have hcomp : iteratedDeriv 2 (fun γ ↦ expectationValue ψ G₀ A (θ + γ)) 0 =
        iteratedDeriv 2 (expectationValue ψ G₀ A) θ := by
      simpa using congrFun (iteratedDeriv_comp_const_add 2 (expectationValue ψ G₀ A) θ) 0
    rw [hcomp] at hderiv
    exact hderiv
  rw [hshift]
  have htrig : expectationValue (evolvedState ψ G₀ θ) G₀ A =
      fun γ ↦
        ((complexExpectation (evolvedState ψ G₀ θ) A).re +
          (complexExpectation (evolvedState ψ G₀ θ) (G₀ * A * G₀)).re / r ^ 2) / 2 +
        ((complexExpectation (evolvedState ψ G₀ θ) A).re -
          (complexExpectation (evolvedState ψ G₀ θ) (G₀ * A * G₀)).re / r ^ 2) / 2 *
          Real.cos (2 * r * γ) +
        (complexExpectation (evolvedState ψ G₀ θ)
          (Complex.I • (G₀ * A - A * G₀))).re / (2 * r) * Real.sin (2 * r * γ) := by
    funext γ
    exact expectationValue_eq_trig (evolvedState ψ G₀ θ) hG₀ hr hsq γ
  rw [htrig, iteratedDeriv_two_trig, expectationValue_eq_evolvedState]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
  field_simp [hr]
  ring

end Papers.arxiv_2106_01388
