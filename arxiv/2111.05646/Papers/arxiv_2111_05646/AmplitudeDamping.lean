module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2111_05646.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulated Amplitude Damping (`sim`-AD) Circuit and Kraus Operators

Formalizes Section 3.2.3 (Fig. 2, Eqs. 5–6), Appendix A (Eq. 11), and the generalized angle
identity of Appendix B (Eq. 14) of Romeiro and Brito (`arXiv:2111.05646`):

* `rotY_eq_exp_pauliY`: `R_y(θ) = exp(-i (θ / 2) σ_y)` and unitarity of `R_y(θ)`, `CR_y(θ)`,
  and the 2-qubit `sim`-AD circuit `U_AD(θ) = CNOT · CR_y(θ)` (Fig. 2).
* `kraus_completeness`, `simADGate_partialTraceLeft_eq_krausChannel`,
  `isDensityMatrix_krausChannel`: partial-trace equivalence between `U_AD(θ)` and the amplitude
  damping Kraus channel `ρ ↦ E₀ ρ E₀† + E₁ ρ E₁†` (Eq. 5).
* `simADGate_apply_zero_env`, `simADGate_condState_zero`, `simADGate_postMeasure_zero`:
  post-measurement pure-state update conditioned on environment outcome `|0⟩`.
* `cos_half_adAngle`, `cos_half_genADAngle`: exact half-angle identities for Eq. 6 and Eq. 14.
* `tensorKrausE0_eq_dampingOp`, `tensorKrausE0_eq_genDampingOp`,
  `simADChainUnitary_mem_unitaryGroup`, `simADChainUnitary_condState_zero`: exact binary evaluation
  of `G₀ = ⨂_k E₀^k` (Appendix A Eq. 11) and the `l`-qubit parallel `sim`-AD unitary chain.
-/

public section

namespace Papers.arxiv_2111_05646

open scoped Kronecker Matrix
open Matrix NormedSpace

section SingleQubitSimAD

/-- `pauliY` is Hermitian (`σ_y† = σ_y`). -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

/-- `pauliY` is involutory (`σ_y² = I`). -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY_apply]

/-- **Fig. 2 caption:** `R_y(θ) = exp(-i (θ / 2) σ_y)` for all `θ : ℝ`. -/
theorem rotY_eq_exp_pauliY (θ : ℝ) :
    rotY θ = exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY) := by
  let P : Matrix Bool Bool ℂ := Matrix.of fun a b ↦
    match a, b with
    | false, false => 1
    | false, true => 1
    | true, false => Complex.I
    | true, true => -Complex.I
  let Q : Matrix Bool Bool ℂ := Matrix.of fun a b ↦
    match a, b with
    | false, false => (1 / 2 : ℂ)
    | false, true => -(Complex.I / 2)
    | true, false => (1 / 2 : ℂ)
    | true, true => (Complex.I / 2)
  have hPQ : P * Q = 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [P, Q, Matrix.mul_apply] <;> ring_nf; simp [Complex.I_sq]
  have hQP : Q * P = 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [P, Q, Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  let uP : (Matrix Bool Bool ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  let d : Bool → ℂ := fun b ↦
    if b then Complex.I * ((θ / 2 : ℝ) : ℂ) else -Complex.I * ((θ / 2 : ℝ) : ℂ)
  have hdiag : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY =
      (uP : Matrix Bool Bool ℂ) * Matrix.diagonal d * (↑uP⁻¹ : Matrix Bool Bool ℂ) := by
    ext a b
    cases a <;> cases b <;>
      simp [uP, P, Q, d, pauliY_apply, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      ring_nf
  have hexp_d : exp (Matrix.diagonal d) = Matrix.diagonal (fun b ↦ Complex.exp (d b)) := by
    rw [Matrix.exp_diagonal]
    ext a b
    by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
  rw [hdiag, Matrix.exp_units_conj, hexp_d]
  have hneg : -Complex.I * ((θ / 2 : ℝ) : ℂ) = -(((θ / 2 : ℝ) : ℂ) * Complex.I) := by ring
  have hpos : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
  ext a b
  cases a <;> cases b
  · simp only [rotY_apply, uP, Units.val_mk, Units.inv_mk, P, Q, d, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_bool, Matrix.diagonal_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, Complex.ofReal_cos, Complex.cos, hneg, hpos]
    ring_nf
  · simp only [rotY_apply, uP, Units.val_mk, Units.inv_mk, P, Q, d, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_bool, Matrix.diagonal_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, Complex.ofReal_sin, Complex.sin, hneg, hpos]
    ring_nf
  · simp only [rotY_apply, uP, Units.val_mk, Units.inv_mk, P, Q, d, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_bool, Matrix.diagonal_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, Complex.ofReal_sin, Complex.sin, hneg, hpos]
    ring_nf
  · simp only [rotY_apply, uP, Units.val_mk, Units.inv_mk, P, Q, d, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_bool, Matrix.diagonal_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, Complex.ofReal_cos, Complex.cos, hneg, hpos]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- `rotY θ` is unitary for every `θ : ℝ`. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rotY_apply, Matrix.one_apply,
      Fintype.sum_bool, map_neg, Complex.star_def, Complex.conj_ofReal, Bool.false_eq_true,
      ↓reduceIte, Bool.true_eq_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- `ctrlRotY θ` is unitary for every `θ : ℝ`. -/
theorem ctrlRotY_mem_unitaryGroup (θ : ℝ) : ctrlRotY θ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hrot : (rotY θ)ᴴ * rotY θ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (rotY_mem_unitaryGroup θ))
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlRotY_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases a₂ <;> cases b₂
  · cases a₁ <;> cases b₁ <;> simp
  · cases a₁ <;> cases b₁ <;> simp
  · cases a₁ <;> cases b₁ <;> simp
  · have h := congrFun (congrFun hrot a₁) b₁
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_bool] at h
    cases a₁ <;> cases b₁ <;> simpa using h

/-- The 2-qubit `sim`-AD circuit `U_AD(θ) = CNOT · CR_y(θ)` is unitary (Section 3.2.3, Fig. 2). -/
theorem simADGate_mem_unitaryGroup (θ : ℝ) :
    simADGate θ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [simADGate_eq]
  exact Submonoid.mul_mem _ Cslib.Quantum.Gate.cnotMatrix_mem_unitaryGroup
    (ctrlRotY_mem_unitaryGroup θ)

/-- Explicit entries of `simADGate θ` when the environment input qubit is `|0⟩` (`false`). -/
theorem simADGate_apply_input_false (θ : ℝ) (e s s' : Bool) :
    simADGate θ (e, s) (false, s') =
      if e then krausE1 θ s s' else krausE0 θ s s' := by
  rw [simADGate_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases e <;> cases s <;> cases s' <;>
    simp [Cslib.Quantum.Gate.cnotMatrix_apply, ctrlRotY_apply, rotY_apply,
      krausE0_apply, krausE1_apply]

/-- **Kraus completeness (Section 3.2.3, Eq. 5):** `E₀(θ)† E₀(θ) + E₁(θ)† E₁(θ) = I`. -/
theorem kraus_completeness (θ : ℝ) :
    (krausE0 θ)ᴴ * krausE0 θ + (krausE1 θ)ᴴ * krausE1 θ = 1 := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, krausE0_apply,
      krausE1_apply, Matrix.one_apply, Fintype.sum_bool, Complex.star_def, Complex.conj_ofReal,
      map_zero, map_one, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
  · ring
  · ring
  · ring
  · linear_combination hcs

/-- Action of `simADGate θ` on `|0⟩_env ⊗ |ψ⟩_sys` decomposes into
`|0⟩_env ⊗ (E₀(θ) |ψ⟩) + |1⟩_env ⊗ (E₁(θ) |ψ⟩)` (Section 3.2.3). -/
theorem simADGate_apply_zero_env (θ : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate θ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ) +
        Cslib.Quantum.prodState (Cslib.Quantum.ket true)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE1 θ) ψ) := by
  apply PiLp.ext
  rintro ⟨e, s⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    WithLp.ofLp_add, Pi.add_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Fintype.sum_bool]
  cases e <;> simp [simADGate_apply_input_false]

/-- Conditioning the output of `simADGate θ` on environment measurement outcome `0` yields
`E₀(θ) |ψ⟩` (Section 3.2.3). -/
theorem simADGate_condState_zero (θ : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    Cslib.Quantum.condState false
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate θ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ := by
  rw [simADGate_apply_zero_env, map_add, Cslib.Quantum.condState_prodState,
    Cslib.Quantum.condState_prodState]
  simp [Cslib.Quantum.ket_apply]

/-- Post-measurement normalized pure state conditioned on environment outcome `0`
(Section 3.2.3, line 239): `E₀(θ) |ψ⟩ / ‖E₀(θ) |ψ⟩‖`. -/
theorem simADGate_postMeasure_zero (θ : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    Cslib.Quantum.postMeasure false
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate θ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ)) =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ‖⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ := by
  rw [Cslib.Quantum.postMeasure_def, simADGate_condState_zero]

/-- Probability of measuring `0` on the environment qubit equals `⟨ψ | E₀(θ)† E₀(θ) | ψ⟩`
(Section 3.2.3, line 239). -/
theorem simADGate_prob_zero_eq_inner (θ : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    ‖Cslib.Quantum.condState false
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate θ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ))‖ ^ 2 =
      Complex.re (inner ℂ ψ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ((krausE0 θ)ᴴ * krausE0 θ) ψ)) := by
  rw [simADGate_condState_zero, map_mul]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ‖ ^ 2 =
    Complex.re (inner ℂ ψ
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ)ᴴ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ)))
  have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ)ᴴ :=
    (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) (krausE0 θ)).symm
  rw [← hadj, ContinuousLinearMap.adjoint_inner_right]
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (Matrix.toEuclideanCLM (𝕜 := ℂ) (krausE0 θ) ψ)
  simpa [RCLike.re_to_complex] using h.symm

/-- **Operator-sum theorem (Section 3.2.3, Fig. 2, Eq. 5):** tracing out the environment qubit of
`U_AD(θ) (|0⟩⟨0| ⊗ ρ) U_AD(θ)†` gives the amplitude damping Kraus channel
`E₀(θ) ρ E₀(θ)† + E₁(θ) ρ E₁(θ)†`. -/
theorem simADGate_partialTraceLeft_eq_krausChannel (θ : ℝ) (ρ : Matrix Bool Bool ℂ) :
    Cslib.Quantum.partialTraceLeft
        (simADGate θ *
          (Cslib.Quantum.pureState (Cslib.Quantum.ket false) ⊗ₖ ρ) *
          (simADGate θ)ᴴ) =
      krausE0 θ * ρ * (krausE0 θ)ᴴ + krausE1 θ * ρ * (krausE1 θ)ᴴ := by
  ext s₁ s₂
  rw [Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_bool]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply,
    Fintype.sum_prod_type]
  have hsingle : ∀ e : Bool,
      ∑ p : Bool, ∑ q : Bool,
        (∑ r : Bool, ∑ t : Bool, simADGate θ (e, s₁) (r, t) *
          (((if r = false then (1 : ℂ) else 0) *
            star (if p = false then (1 : ℂ) else 0)) * ρ t q)) *
        star (simADGate θ (e, s₂) (p, q)) =
      ∑ q : Bool, (∑ t : Bool, simADGate θ (e, s₁) (false, t) * ρ t q) *
        star (simADGate θ (e, s₂) (false, q)) := by
    intro e
    rw [Fintype.sum_bool]
    have htrue : ∑ q : Bool,
        (∑ r : Bool, ∑ t : Bool, simADGate θ (e, s₁) (r, t) *
          (((if r = false then (1 : ℂ) else 0) *
            star (if true = false then (1 : ℂ) else 0)) * ρ t q)) *
        star (simADGate θ (e, s₂) (true, q)) = 0 := by
      simp
    rw [htrue, zero_add]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    rw [Fintype.sum_bool]
    simp
  rw [hsingle false, hsingle true, add_comm]
  simp only [simADGate_apply_input_false, Bool.false_eq_true, ↓reduceIte]

/-- The amplitude damping Kraus channel preserves density matrices (`IsDensityMatrix`). -/
theorem isDensityMatrix_krausChannel (θ : ℝ) {ρ : Matrix Bool Bool ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix
      (krausE0 θ * ρ * (krausE0 θ)ᴴ + krausE1 θ * ρ * (krausE1 θ)ᴴ) := by
  rw [← simADGate_partialTraceLeft_eq_krausChannel θ ρ]
  have hket0 : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pureState (Cslib.Quantum.ket (false : Bool))) :=
    Cslib.Quantum.isDensityMatrix_pureState (Cslib.Quantum.norm_ket false)
  have hprod : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pureState (Cslib.Quantum.ket (false : Bool)) ⊗ₖ ρ) :=
    ⟨hket0.posSemidef.kronecker hρ.posSemidef, by
      rw [Matrix.trace_kronecker, hket0.trace_eq_one, hρ.trace_eq_one, mul_one]⟩
  have hconj := hprod.conj_unitary (simADGate_mem_unitaryGroup θ)
  exact ⟨Cslib.Quantum.posSemidef_partialTraceLeft hconj.posSemidef, by
    rw [Cslib.Quantum.trace_partialTraceLeft, hconj.trace_eq_one]⟩

end SingleQubitSimAD

section DesignAnglesAndChain

/-- Helper: for any `y ∈ [0, 1]`, `cos(arccos(2 y² - 1) / 2) = y`. -/
private theorem cos_half_arccos_two_sq_sub_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.cos (Real.arccos (2 * y ^ 2 - 1) / 2) = y := by
  have hy_lo : -1 ≤ 2 * y ^ 2 - 1 := by nlinarith
  have hy_hi : 2 * y ^ 2 - 1 ≤ 1 := by nlinarith
  have hcos_nonneg : 0 ≤ Real.cos (Real.arccos (2 * y ^ 2 - 1) / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h0 := Real.arccos_nonneg (2 * y ^ 2 - 1)
    have hpi := Real.arccos_le_pi (2 * y ^ 2 - 1)
    constructor <;> linarith
  have hsq : Real.cos (Real.arccos (2 * y ^ 2 - 1) / 2) ^ 2 = y ^ 2 := by
    have hdouble : Real.cos (Real.arccos (2 * y ^ 2 - 1)) =
        2 * Real.cos (Real.arccos (2 * y ^ 2 - 1) / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.arccos (2 * y ^ 2 - 1) / 2)
      ring_nf at this ⊢
      exact this
    rw [Real.cos_arccos hy_lo hy_hi] at hdouble
    linarith
  nlinarith

/-- **Eq. 6 (`eq:thetas`, Section 3.2.3):** the design angle `θ_k = adAngle aNorm t l k` satisfies
`cos(θ_k / 2) = exp(-‖A‖₂ 2^k t / 2^l)` whenever `0 ≤ ‖A‖₂` and `0 ≤ t`. -/
theorem cos_half_adAngle {aNorm t : ℝ} (ha : 0 ≤ aNorm) (ht : 0 ≤ t) (l k : ℕ) :
    Real.cos (adAngle aNorm t l k / 2) =
      Real.exp (-aNorm * (2 : ℝ) ^ k * t / ((2 ^ l : ℕ) : ℝ)) := by
  set y : ℝ := Real.exp (-aNorm * (2 : ℝ) ^ k * t / ((2 ^ l : ℕ) : ℝ))
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hnum_nonpos : -aNorm * (2 : ℝ) ^ k * t ≤ 0 := by
    have hpos : 0 ≤ aNorm * (2 : ℝ) ^ k * t := by positivity
    linarith
  have hy1 : y ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (by positivity)
  have hysq : y ^ 2 = Real.exp (-aNorm * (2 : ℝ) ^ (k + 1) * t / ((2 ^ l : ℕ) : ℝ)) := by
    simp only [y, ← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  rw [adAngle_eq, ← hysq]
  exact cos_half_arccos_two_sq_sub_one hy0 hy1

/-- **Eq. 14 (`eq:thetasGen`, Appendix B):** the generalized design angle `θ_k^{gen}` satisfies
`cos(θ_k^{gen} / 2) = exp(-2 ‖A‖₂ 2^k t / (2^l - 1))` whenever `0 ≤ ‖A‖₂`, `0 ≤ t`, and `1 ≤ l`. -/
theorem cos_half_genADAngle {aNorm t : ℝ} (ha : 0 ≤ aNorm) (ht : 0 ≤ t) {l : ℕ} (hl : 1 ≤ l)
    (k : ℕ) :
    Real.cos (genADAngle aNorm t l k / 2) =
      Real.exp (-2 * aNorm * (2 : ℝ) ^ k * t / (((2 ^ l : ℕ) : ℝ) - 1)) := by
  have hden_pos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) - 1 := by
    have h2 : (2 : ℕ) ≤ 2 ^ l :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hl)
    have h2r : (2 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  set y : ℝ := Real.exp (-2 * aNorm * (2 : ℝ) ^ k * t / (((2 ^ l : ℕ) : ℝ) - 1))
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hnum_nonpos : -2 * aNorm * (2 : ℝ) ^ k * t ≤ 0 := by
    have hpos : 0 ≤ 2 * aNorm * (2 : ℝ) ^ k * t := by positivity
    linarith
  have hy1 : y ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_pos.le
  have hysq : y ^ 2 = Real.exp (-aNorm * (2 : ℝ) ^ (k + 2) * t / (((2 ^ l : ℕ) : ℝ) - 1)) := by
    simp only [y, ← Real.exp_nat_mul]
    congr 1
    rw [pow_succ, pow_succ]
    ring
  rw [genADAngle_eq, ← hysq]
  exact cos_half_arccos_two_sq_sub_one hy0 hy1

/-- General evaluation of `tensorKrausE0` when `cos(θ_k / 2) = exp(-c * 2^k)` for all `k`. -/
theorem tensorKrausE0_of_exp_pow {l : ℕ} (θ : Fin l → ℝ) (c : ℝ)
    (hθ : ∀ k : Fin l, Real.cos (θ k / 2) = Real.exp (-c * (2 : ℝ) ^ k.val))
    (x y : Fin l → Bool) :
    tensorKrausE0 θ x y =
      if x = y then (Real.exp (-c * (bitsToNat x : ℝ)) : ℂ) else 0 := by
  rw [tensorKrausE0_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ k : Fin l,
        krausE0 (θ k) (x k) (x k) =
          (Real.exp (-c * ((if x k then 2 ^ k.val else 0 : ℕ) : ℝ)) : ℂ) := by
      intro k
      cases hxk : x k
      · simp [krausE0_apply]
      · simp [krausE0_apply, hθ k]
    simp_rw [hterm]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [bitsToNat_eq, Nat.cast_sum, Finset.mul_sum]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin l, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨k₀, hk₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    cases hx : x k₀ <;> cases hy : y k₀ <;> simp_all [krausE0_apply]

/-- **Appendix A Eq. 11 (`eq:apG0`):** `⨂_{k=0}^{l-1} E₀(θ_k) = ∑_{j=0}^{L-1} exp(-‖A‖₂ j t / L)
|j⟩⟨j|` under the little-endian binary encoding `bitsEquivZMod l`. -/
theorem tensorKrausE0_eq_dampingOp {aNorm t : ℝ} (ha : 0 ≤ aNorm) (ht : 0 ≤ t) (l : ℕ)
    (x y : Fin l → Bool) :
    tensorKrausE0 (fun k : Fin l ↦ adAngle aNorm t l k.val) x y =
      dampingOp aNorm t l (bitsEquivZMod l x) (bitsEquivZMod l y) := by
  have hcos : ∀ k : Fin l,
      Real.cos (adAngle aNorm t l k.val / 2) =
        Real.exp (-(aNorm * t / ((2 ^ l : ℕ) : ℝ)) * (2 : ℝ) ^ k.val) := by
    intro k
    rw [cos_half_adAngle ha ht l k.val]
    congr 1
    ring
  rw [tensorKrausE0_of_exp_pow _ (aNorm * t / ((2 ^ l : ℕ) : ℝ)) hcos, dampingOp_eq_diagonal,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, val_bitsEquivZMod]
    congr 2
    ring
  · have hne : bitsEquivZMod l x ≠ bitsEquivZMod l y := fun h ↦ hxy ((bitsEquivZMod l).injective h)
    simp [hxy, hne]

/-- **Appendix B (`APB`):** `⨂_{k=0}^{l-1} E₀(θ_k^{gen}) = ∑_{j=0}^{L-1} exp(-2‖A‖₂ j t / (L-1))
|j⟩⟨j|` under `bitsEquivZMod l`. -/
theorem tensorKrausE0_eq_genDampingOp {aNorm t : ℝ} (ha : 0 ≤ aNorm) (ht : 0 ≤ t)
    {l : ℕ} (hl : 1 ≤ l) (x y : Fin l → Bool) :
    tensorKrausE0 (fun k : Fin l ↦ genADAngle aNorm t l k.val) x y =
      genDampingOp aNorm t l (bitsEquivZMod l x) (bitsEquivZMod l y) := by
  have hcos : ∀ k : Fin l,
      Real.cos (genADAngle aNorm t l k.val / 2) =
        Real.exp (-(2 * aNorm * t / (((2 ^ l : ℕ) : ℝ) - 1)) * (2 : ℝ) ^ k.val) := by
    intro k
    rw [cos_half_genADAngle ha ht hl k.val]
    congr 1
    ring
  rw [tensorKrausE0_of_exp_pow _ (2 * aNorm * t / (((2 ^ l : ℕ) : ℝ) - 1)) hcos,
    genDampingOp_eq_diagonal, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, val_bitsEquivZMod]
    congr 2
    ring
  · have hne : bitsEquivZMod l x ≠ bitsEquivZMod l y := fun h ↦ hxy ((bitsEquivZMod l).injective h)
    simp [hxy, hne]

/-- Helper for summing products over product-of-Booleans functions. -/
private theorem sum_prod_bool_eq_prod_sum {l : ℕ} (f : Fin l → Bool → Bool → ℂ) :
    ∑ p : (Fin l → Bool) × (Fin l → Bool), (∏ k : Fin l, f k (p.1 k) (p.2 k)) =
      ∏ k : Fin l, ∑ a : Bool × Bool, f k a.1 a.2 := by
  let e : ((Fin l → Bool) × (Fin l → Bool)) ≃ (Fin l → Bool × Bool) :=
    { toFun := fun p k ↦ (p.1 k, p.2 k)
      invFun := fun g ↦ (fun k ↦ (g k).1, fun k ↦ (g k).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simpa [e] using (Fintype.prod_sum (fun k (a : Bool × Bool) ↦ f k a.1 a.2)).symm

/-- The `l`-qubit parallel `sim`-AD chain unitary is unitary (Section 3.2.3, Fig. 1). -/
theorem simADChainUnitary_mem_unitaryGroup {l : ℕ} (θ : Fin l → ℝ) :
    simADChainUnitary θ ∈
      Matrix.unitaryGroup ((Fin l → Bool) × (Fin l → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ r : (Fin l → Bool) × (Fin l → Bool),
      (simADChainUnitary θ)ᴴ p r * simADChainUnitary θ r q =
        ∏ k : Fin l,
          star (simADGate (θ k) (r.1 k, r.2 k) (p.1 k, p.2 k)) *
            simADGate (θ k) (r.1 k, r.2 k) (q.1 k, q.2 k) := by
    intro r
    rw [Matrix.conjTranspose_apply, simADChainUnitary_apply, simADChainUnitary_apply,
      star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [sum_prod_bool_eq_prod_sum (fun k a b ↦
    star (simADGate (θ k) (a, b) (p.1 k, p.2 k)) *
      simADGate (θ k) (a, b) (q.1 k, q.2 k))]
  have hunit : ∀ k : Fin l,
      ∑ a : Bool × Bool,
        star (simADGate (θ k) (a.1, a.2) (p.1 k, p.2 k)) *
          simADGate (θ k) (a.1, a.2) (q.1 k, q.2 k) =
      if (p.1 k, p.2 k) = (q.1 k, q.2 k) then 1 else 0 := by
    intro k
    have hunit_k : (simADGate (θ k))ᴴ * simADGate (θ k) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (simADGate_mem_unitaryGroup (θ k))
    have hk := congrFun (congrFun hunit_k (p.1 k, p.2 k)) (q.1 k, q.2 k)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hk
  simp_rw [hunit]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    have hex : ∃ k : Fin l, (p.1 k, p.2 k) ≠ (q.1 k, q.2 k) := by
      by_contra h
      push Not at h
      apply hpq
      ext k
      · exact congrArg Prod.fst (h k)
      · exact congrArg Prod.snd (h k)
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- **Chain conditioning theorem (Section 3.2.3, Appendix A):**
applying the `l`-qubit `sim`-AD chain unitary to `|0⟩^{⊗ l}_env ⊗ |φ⟩_phase` and conditioning
on all `l` environment measurements outputting `0` yields `(⨂_{k=0}^{l-1} E₀(θ_k)) |φ⟩`. -/
theorem simADChainUnitary_condState_zero {l : ℕ} (θ : Fin l → ℝ)
    (φ : EuclideanSpace ℂ (Fin l → Bool)) :
    Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADChainUnitary θ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false)) φ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorKrausE0 θ) φ := by
  apply PiLp.ext
  intro x
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, simADChainUnitary_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, tensorKrausE0_apply]
  rw [Finset.sum_eq_single (fun _ : Fin l ↦ false)]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simpa using simADGate_apply_input_false (θ k) false (x k) (y k)
  · intro e _ he
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [he]
  · intro h; exact absurd (Finset.mem_univ _) h

end DesignAnglesAndChain

end Papers.arxiv_2111_05646

end
