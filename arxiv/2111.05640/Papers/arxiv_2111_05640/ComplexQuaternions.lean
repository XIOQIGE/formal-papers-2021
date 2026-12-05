module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Complexified Quaternions, Pauli Biquaternion Basis, and $M_2(\mathbb{C})$ Representation

This module formalizes Section 2.2 (lines 160–182) of Lidia Obojska, *"A Quaternionic Map Causing
Bipartite Entanglement"* (`arXiv:2111.05640v1`), under standard Lean axioms:

1. **Tensor-product model $\mathbb{B} = \mathbb{C} \otimes_{\mathbb{R}} \mathbb{H}$ and Eqs.
   (15)–(16) (lines 161–174)**: bridge to `Quaternion.baseChangeRealComplex`, unique decomposition
   $p = q_1 + i q_2$ ($q_1, q_2 \in \mathbb{H}[\mathbb{R}]$), expansion in
   $\{1, i\mathbf{i}, i\mathbf{j}, i\mathbf{k}\}$, and
   $p = \alpha \mathbf{1} + i \underline{\beta}$.
2. **Pauli biquaternion basis $\{1, i\mathbf{i}, i\mathbf{j}, i\mathbf{k}\}$ (lines 166–178)**:
   `pauliQuatX`, `pauliQuatY`, `pauliQuatZ`, their product table, `pauliQuatLinearEquiv`, and
   `pauliQuatBasis : Module.Basis (Fin 4) ℂ ℍ[ℂ]`.
3. **Canonical Pauli matrix representation and `TauCeti.pauli` bridge (line 178)**: `ℂ`-algebra
   isomorphism `biquatToPauliMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` mapping
   `pauliQuatX`, `pauliQuatY`, `pauliQuatZ` to `QuantumInformation.pauliXMat.map Complex.ofReal`,
   `QuantumInformation.pauliYMat`, and `QuantumInformation.pauliZMat.map Complex.ofReal`, with
   determinant (`normSq`), trace (`2 * re`), and `TauCeti.pauli` bridges.
4. **Algebraic structure of $\mathbb{B}$ (line 181)**: `finrank_complex_biquat` ($4$),
   `finrank_real_biquat` ($8$), `exists_mul_ne_mul_biquat` (non-commutativity), and
   `exists_ne_zero_not_isUnit_biquat` / `exists_ne_zero_mul_eq_zero_biquat` (non-division).

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 2.2,
  lines 160–182 of `arXiv:2111.05640v1`):
  - Tensor product & Eqs. (15)–(16) (lines 161–174): `baseChangeRealComplex_eq_add_mul_I`,
    `eq_toComplex_add_I_mul_toComplex_iff`, `eq_coe_re_add_pauliQuat`, `eq_pauliQuat_comb_iff`,
    `isPure_neg_I_smul_im`, `eq_coe_re_add_I_smul_neg_I_smul_im`, `eq_coe_add_I_smul_pure_iff`,
    `eq_coe_add_I_mul_pure_coords_iff`.
  - Pauli basis & $M_2(\mathbb{C})$ representation (line 178): `pauliQuatX`, `pauliQuatY`,
    `pauliQuatZ`, `pauliQuatLinearEquiv`, `pauliQuatBasis`, `biquatToPauliMatrix`,
    `biquatToPauliMatrix_eq_pauliSigma_comb`, `det_biquatToPauliMatrix`,
    `trace_biquatToPauliMatrix`, `biquatToPauliMatrix_I_smul_ofVec_coords`,
    `biquatToPauliMatrix_eq_add_tauCeti_pauli`.
  - Algebraic structure (line 181): `finrank_complex_biquat`, `finrank_real_biquat`,
    `exists_mul_ne_mul_biquat`, `exists_ne_zero_not_isUnit_biquat`,
    `exists_ne_zero_mul_eq_zero_biquat`.

## Formalization Notes

None for Section 2.2 lines 160–182.
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion QuantumInformation
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. Tensor product bridge and scalar–pure decompositions -/

section TensorAndDecompositions

/-- Action of `Quaternion.baseChangeRealComplex : ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] ℍ[ℂ]` on the canonical
sum of pure tensors `1 ⊗ₜ[ℝ] q₁ + Complex.I ⊗ₜ[ℝ] q₂`, yielding `q₁ + i q₂`. -/
theorem baseChangeRealComplex_eq_add_mul_I (q₁ q₂ : ℍ[ℝ]) :
    baseChangeRealComplex (1 ⊗ₜ[ℝ] q₁ + Complex.I ⊗ₜ[ℝ] q₂) =
      toComplex q₁ + (Complex.I : ℍ[ℂ]) * toComplex q₂ := by
  rw [map_add, baseChangeRealComplex_tmul, baseChangeRealComplex_tmul, one_smul,
    coe_mul_eq_smul]

/-- Every biquaternion `p : ℍ[ℂ]` is the image under `Quaternion.baseChangeRealComplex` of
`1 ⊗ₜ[ℝ] p.realPart + Complex.I ⊗ₜ[ℝ] p.imagPart`. -/
theorem eq_baseChangeRealComplex_realPart_imagPart (p : ℍ[ℂ]) :
    p = baseChangeRealComplex (1 ⊗ₜ[ℝ] p.realPart + Complex.I ⊗ₜ[ℝ] p.imagPart) := by
  rw [← baseChangeRealComplex_symm_apply p, baseChangeRealComplex.apply_symm_apply]

/-- Real/imaginary decomposition `p = toComplex p.realPart + (Complex.I : ℍ[ℂ]) * toComplex
p.imagPart` of any biquaternion `p : ℍ[ℂ]`. -/
theorem eq_toComplex_add_I_mul_toComplex (p : ℍ[ℂ]) :
    p = toComplex p.realPart + (Complex.I : ℍ[ℂ]) * toComplex p.imagPart := by
  rw [coe_mul_eq_smul]
  exact eq_toComplex_realPart_add_I_smul_toComplex_imagPart p

/-- Uniqueness of the decomposition `p = toComplex q₁ + (Complex.I : ℍ[ℂ]) * toComplex q₂` with
`q₁, q₂ : ℍ[ℝ]`. -/
theorem eq_toComplex_add_I_mul_toComplex_iff (p : ℍ[ℂ]) (q₁ q₂ : ℍ[ℝ]) :
    p = toComplex q₁ + (Complex.I : ℍ[ℂ]) * toComplex q₂ ↔
      q₁ = p.realPart ∧ q₂ = p.imagPart := by
  constructor
  · intro h
    rw [coe_mul_eq_smul] at h
    have hpair := congrArg complexEquivProdReal h
    simp only [complexEquivProdReal_apply, map_add, realPart_toComplex, imagPart_toComplex,
      realPart_I_smul, imagPart_I_smul, neg_zero, Prod.mk_add_mk, add_zero, zero_add] at hpair
    simpa [Prod.ext_iff, eq_comm] using hpair
  · rintro ⟨rfl, rfl⟩
    exact eq_toComplex_add_I_mul_toComplex p

/-- For any biquaternion `p : ℍ[ℂ]`, the rescaled imaginary part `-Complex.I • p.im` is pure. -/
theorem isPure_neg_I_smul_im (p : ℍ[ℂ]) : (-Complex.I • p.im).IsPure :=
  (isPure_im p).smul (-Complex.I)

/-- Scalar-plus-`i` times pure decomposition of a biquaternion `p : ℍ[ℂ]` into its complex scalar
part `p.re` and `Complex.I` times the pure biquaternion `-Complex.I • p.im`. -/
theorem eq_coe_re_add_I_smul_neg_I_smul_im (p : ℍ[ℂ]) :
    p = (p.re : ℍ[ℂ]) + Complex.I • (-Complex.I • p.im) := by
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, re_add_im]

/-- Uniqueness of the decomposition `p = (α : ℍ[ℂ]) + Complex.I • β` of `p : ℍ[ℂ]` into a
complex scalar `α : ℂ` and `Complex.I` times a pure biquaternion `β : ℍ[ℂ]`. -/
theorem eq_coe_add_I_smul_pure_iff (p : ℍ[ℂ]) (α : ℂ) {β : ℍ[ℂ]} (hβ : β.IsPure) :
    p = (α : ℍ[ℂ]) + Complex.I • β ↔ α = p.re ∧ β = -Complex.I • p.im := by
  constructor
  · intro h
    have hα : α = p.re := by rw [h, hβ.re_coe_add_smul]
    have him : p.im = Complex.I • β := by rw [h, hβ.im_coe_add_smul]
    refine ⟨hα, ?_⟩
    rw [him, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  · rintro ⟨rfl, rfl⟩
    exact eq_coe_re_add_I_smul_neg_I_smul_im p

/-- Uniqueness of the coordinate decomposition `p = (α : ℍ[ℂ]) + (Complex.I : ℍ[ℂ]) * ⟨0, β 0,
β 1, β 2⟩` for `α : ℂ` and `β : Fin 3 → ℂ`. -/
theorem eq_coe_add_I_mul_pure_coords_iff (p : ℍ[ℂ]) (α : ℂ) (β : Fin 3 → ℂ) :
    p = (α : ℍ[ℂ]) + (Complex.I : ℍ[ℂ]) * ⟨0, β 0, β 1, β 2⟩ ↔
      α = p.re ∧ β = ![-Complex.I * p.imI, -Complex.I * p.imJ, -Complex.I * p.imK] := by
  have hpure : Quaternion.IsPure (⟨0, β 0, β 1, β 2⟩ : ℍ[ℂ]) := isPure_iff.mpr rfl
  rw [coe_mul_eq_smul, eq_coe_add_I_smul_pure_iff p α hpure]
  refine and_congr_right fun _ ↦ ?_
  simp only [QuaternionAlgebra.ext_iff, re_smul, re_im, smul_eq_mul, mul_zero, imI_smul, imI_im,
    neg_mul, imJ_smul, imJ_im, imK_smul, imK_im, true_and]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext k; fin_cases k <;> simp [h0, h1, h2]
  · exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩

end TensorAndDecompositions

/-! ### 2. Pauli biquaternion basis $\{1, i\mathbf{i}, i\mathbf{j}, i\mathbf{k}\}$ -/

section PauliBiquatBasis

/-- The Pauli-scaled biquaternion generator `i * basisI ℂ` in `ℍ[ℂ]`. -/
noncomputable def pauliQuatX : ℍ[ℂ] := Complex.I • basisI ℂ

/-- The Pauli-scaled biquaternion generator `i * basisJ ℂ` in `ℍ[ℂ]`. -/
noncomputable def pauliQuatY : ℍ[ℂ] := Complex.I • basisJ ℂ

/-- The Pauli-scaled biquaternion generator `i * basisK ℂ` in `ℍ[ℂ]`. -/
noncomputable def pauliQuatZ : ℍ[ℂ] := Complex.I • basisK ℂ

/-- Defining formula for `pauliQuatX`. -/
theorem pauliQuatX_def : pauliQuatX = Complex.I • basisI ℂ := by rfl

/-- Defining formula for `pauliQuatY`. -/
theorem pauliQuatY_def : pauliQuatY = Complex.I • basisJ ℂ := by rfl

/-- Defining formula for `pauliQuatZ`. -/
theorem pauliQuatZ_def : pauliQuatZ = Complex.I • basisK ℂ := by rfl

/-- Under `Quaternion.baseChangeRealComplex`, `Complex.I ⊗ₜ[ℝ] basisI ℝ` maps to `pauliQuatX`. -/
theorem baseChangeRealComplex_I_tmul_basisI :
    baseChangeRealComplex (Complex.I ⊗ₜ[ℝ] basisI ℝ) = pauliQuatX := by
  rw [baseChangeRealComplex_tmul, toComplex_basisI, pauliQuatX_def]

/-- Under `Quaternion.baseChangeRealComplex`, `Complex.I ⊗ₜ[ℝ] basisJ ℝ` maps to `pauliQuatY`. -/
theorem baseChangeRealComplex_I_tmul_basisJ :
    baseChangeRealComplex (Complex.I ⊗ₜ[ℝ] basisJ ℝ) = pauliQuatY := by
  rw [baseChangeRealComplex_tmul, toComplex_basisJ, pauliQuatY_def]

/-- Under `Quaternion.baseChangeRealComplex`, `Complex.I ⊗ₜ[ℝ] basisK ℝ` maps to `pauliQuatZ`. -/
theorem baseChangeRealComplex_I_tmul_basisK :
    baseChangeRealComplex (Complex.I ⊗ₜ[ℝ] basisK ℝ) = pauliQuatZ := by
  rw [baseChangeRealComplex_tmul, toComplex_basisK, pauliQuatZ_def]

@[simp, grind =] theorem re_pauliQuatX : pauliQuatX.re = 0 := by simp [pauliQuatX_def]
@[simp, grind =] theorem imI_pauliQuatX : pauliQuatX.imI = Complex.I := by simp [pauliQuatX_def]
@[simp, grind =] theorem imJ_pauliQuatX : pauliQuatX.imJ = 0 := by simp [pauliQuatX_def]
@[simp, grind =] theorem imK_pauliQuatX : pauliQuatX.imK = 0 := by simp [pauliQuatX_def]
@[simp, grind =] theorem re_pauliQuatY : pauliQuatY.re = 0 := by simp [pauliQuatY_def]
@[simp, grind =] theorem imI_pauliQuatY : pauliQuatY.imI = 0 := by simp [pauliQuatY_def]
@[simp, grind =] theorem imJ_pauliQuatY : pauliQuatY.imJ = Complex.I := by simp [pauliQuatY_def]
@[simp, grind =] theorem imK_pauliQuatY : pauliQuatY.imK = 0 := by simp [pauliQuatY_def]
@[simp, grind =] theorem re_pauliQuatZ : pauliQuatZ.re = 0 := by simp [pauliQuatZ_def]
@[simp, grind =] theorem imI_pauliQuatZ : pauliQuatZ.imI = 0 := by simp [pauliQuatZ_def]
@[simp, grind =] theorem imJ_pauliQuatZ : pauliQuatZ.imJ = 0 := by simp [pauliQuatZ_def]
@[simp, grind =] theorem imK_pauliQuatZ : pauliQuatZ.imK = Complex.I := by simp [pauliQuatZ_def]

/-- The Pauli biquaternion generator `pauliQuatX` is pure. -/
theorem isPure_pauliQuatX : pauliQuatX.IsPure := isPure_iff.mpr re_pauliQuatX
/-- The Pauli biquaternion generator `pauliQuatY` is pure. -/
theorem isPure_pauliQuatY : pauliQuatY.IsPure := isPure_iff.mpr re_pauliQuatY
/-- The Pauli biquaternion generator `pauliQuatZ` is pure. -/
theorem isPure_pauliQuatZ : pauliQuatZ.IsPure := isPure_iff.mpr re_pauliQuatZ

/-- The Pauli biquaternion generator `pauliQuatX` squares to `1`. -/
@[simp, grind =] theorem pauliQuatX_sq : pauliQuatX ^ 2 = 1 := by ext <;> simp [sq]
/-- The Pauli biquaternion generator `pauliQuatY` squares to `1`. -/
@[simp, grind =] theorem pauliQuatY_sq : pauliQuatY ^ 2 = 1 := by ext <;> simp [sq]
/-- The Pauli biquaternion generator `pauliQuatZ` squares to `1`. -/
@[simp, grind =] theorem pauliQuatZ_sq : pauliQuatZ ^ 2 = 1 := by ext <;> simp [sq]

/-- Product identity `pauliQuatX * pauliQuatY = Complex.I • pauliQuatZ` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatX_mul_pauliQuatY :
    pauliQuatX * pauliQuatY = Complex.I • pauliQuatZ := by ext <;> simp

/-- Product identity `pauliQuatY * pauliQuatZ = Complex.I • pauliQuatX` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatY_mul_pauliQuatZ :
    pauliQuatY * pauliQuatZ = Complex.I • pauliQuatX := by ext <;> simp

/-- Product identity `pauliQuatZ * pauliQuatX = Complex.I • pauliQuatY` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatZ_mul_pauliQuatX :
    pauliQuatZ * pauliQuatX = Complex.I • pauliQuatY := by ext <;> simp

/-- Product identity `pauliQuatY * pauliQuatX = -(Complex.I • pauliQuatZ)` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatY_mul_pauliQuatX :
    pauliQuatY * pauliQuatX = -(Complex.I • pauliQuatZ) := by ext <;> simp

/-- Product identity `pauliQuatZ * pauliQuatY = -(Complex.I • pauliQuatX)` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatZ_mul_pauliQuatY :
    pauliQuatZ * pauliQuatY = -(Complex.I • pauliQuatX) := by ext <;> simp

/-- Product identity `pauliQuatX * pauliQuatZ = -(Complex.I • pauliQuatY)` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatX_mul_pauliQuatZ :
    pauliQuatX * pauliQuatZ = -(Complex.I • pauliQuatY) := by ext <;> simp

/-- Every biquaternion `p : ℍ[ℂ]` decomposes in `{1, pauliQuatX, pauliQuatY, pauliQuatZ}` with
coefficients `(p.re, -Complex.I * p.imI, -Complex.I * p.imJ, -Complex.I * p.imK)`. -/
theorem eq_coe_re_add_pauliQuat (p : ℍ[ℂ]) :
    p = (p.re : ℍ[ℂ]) + (-Complex.I * p.imI) • pauliQuatX +
      (-Complex.I * p.imJ) • pauliQuatY + (-Complex.I * p.imK) • pauliQuatZ := by
  ext <;> simp
  all_goals ring_nf; simp

/-- Uniqueness of the expansion of `p : ℍ[ℂ]` in `{1, pauliQuatX, pauliQuatY, pauliQuatZ}`. -/
theorem eq_pauliQuat_comb_iff (p : ℍ[ℂ]) (c₀ c₁ c₂ c₃ : ℂ) :
    p = (c₀ : ℍ[ℂ]) + c₁ • pauliQuatX + c₂ • pauliQuatY + c₃ • pauliQuatZ ↔
      c₀ = p.re ∧ c₁ = -Complex.I * p.imI ∧ c₂ = -Complex.I * p.imJ ∧
        c₃ = -Complex.I * p.imK := by
  constructor
  · intro h
    have h1 : p.imI = c₁ * Complex.I := by simpa using congrArg QuaternionAlgebra.imI h
    have h2 : p.imJ = c₂ * Complex.I := by simpa using congrArg QuaternionAlgebra.imJ h
    have h3 : p.imK = c₃ * Complex.I := by simpa using congrArg QuaternionAlgebra.imK h
    refine ⟨by simpa using (congrArg QuaternionAlgebra.re h).symm, ?_, ?_, ?_⟩
    · simpa [mul_left_comm] using congrArg (-Complex.I * ·) h1.symm
    · simpa [mul_left_comm] using congrArg (-Complex.I * ·) h2.symm
    · simpa [mul_left_comm] using congrArg (-Complex.I * ·) h3.symm
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact eq_coe_re_add_pauliQuat p

/-- Coordinate `ℂ`-linear equivalence `ℍ[ℂ] ≃ₗ[ℂ] (Fin 4 → ℂ)` for `pauliQuatBasis`. -/
noncomputable def pauliQuatLinearEquiv : ℍ[ℂ] ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun p := ![p.re, -Complex.I * p.imI, -Complex.I * p.imJ, -Complex.I * p.imK]
  map_add' p q := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' z p := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun c := ⟨c 0, Complex.I * c 1, Complex.I * c 2, Complex.I * c 3⟩
  left_inv p := by ext <;> simp [← mul_assoc]
  right_inv c := by ext i; fin_cases i <;> simp [← mul_assoc]

/-- Evaluation of `pauliQuatLinearEquiv` on `p : ℍ[ℂ]`. -/
@[simp, grind =] theorem pauliQuatLinearEquiv_apply (p : ℍ[ℂ]) :
    pauliQuatLinearEquiv p =
      ![p.re, -Complex.I * p.imI, -Complex.I * p.imJ, -Complex.I * p.imK] := by rfl

/-- Evaluation of `pauliQuatLinearEquiv.symm` on a 4-tuple of complex coordinates. -/
@[simp, grind =] theorem pauliQuatLinearEquiv_symm_apply (c : Fin 4 → ℂ) :
    pauliQuatLinearEquiv.symm c =
      ⟨c 0, Complex.I * c 1, Complex.I * c 2, Complex.I * c 3⟩ := by rfl

/-- The ordered `ℂ`-basis `(1, pauliQuatX, pauliQuatY, pauliQuatZ)` of `ℍ[ℂ]`. -/
noncomputable def pauliQuatBasis : Module.Basis (Fin 4) ℂ ℍ[ℂ] :=
  Module.Basis.ofEquivFun pauliQuatLinearEquiv

/-- Explicit definition of `pauliQuatBasis` via `Module.Basis.ofEquivFun`. -/
theorem pauliQuatBasis_def :
    pauliQuatBasis = Module.Basis.ofEquivFun pauliQuatLinearEquiv := by rfl

/-- Coordinate representation of `p : ℍ[ℂ]` in `pauliQuatBasis`. -/
@[simp, grind =] theorem pauliQuatBasis_repr_apply (p : ℍ[ℂ]) :
    pauliQuatBasis.repr p =
      ![p.re, -Complex.I * p.imI, -Complex.I * p.imJ, -Complex.I * p.imK] := by rfl

@[simp, grind =] theorem pauliQuatBasis_zero :
    pauliQuatBasis 0 = 1 := by ext <;> simp [pauliQuatBasis_def]
@[simp, grind =] theorem pauliQuatBasis_one :
    pauliQuatBasis 1 = pauliQuatX := by ext <;> simp [pauliQuatBasis_def]
@[simp, grind =] theorem pauliQuatBasis_two :
    pauliQuatBasis 2 = pauliQuatY := by ext <;> simp [pauliQuatBasis_def]
@[simp, grind =] theorem pauliQuatBasis_three :
    pauliQuatBasis 3 = pauliQuatZ := by ext <;> simp [pauliQuatBasis_def]

/-- The underlying tuple of `pauliQuatBasis` is `![1, pauliQuatX, pauliQuatY, pauliQuatZ]`. -/
theorem coe_pauliQuatBasis :
    (pauliQuatBasis : Fin 4 → ℍ[ℂ]) = ![1, pauliQuatX, pauliQuatY, pauliQuatZ] := by
  funext i; fin_cases i <;> simp

end PauliBiquatBasis

/-! ### 3. Canonical Pauli matrix representation and `TauCeti.pauli` bridge -/

section PauliMatrixRepresentation

private noncomputable def pauliMatrixQuatBasis :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℂ) (-1 : ℂ) 0 (-1) where
  i := -Complex.I • pauliXMat.map Complex.ofReal
  j := -Complex.I • pauliYMat
  k := -Complex.I • pauliZMat.map Complex.ofReal
  i_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  i_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliMatrixQuatBasis_liftHom_apply (q : ℍ[ℂ]) :
    pauliMatrixQuatBasis.liftHom q =
      Matrix.of ![![q.re - Complex.I * q.imK, -Complex.I * q.imI - q.imJ],
        ![-Complex.I * q.imI + q.imJ, q.re + Complex.I * q.imK]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [pauliMatrixQuatBasis, QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one] <;> ring

private noncomputable def pauliMatrixInverse (M : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℂ] :=
  ⟨(2⁻¹ : ℂ) * (M 0 0 + M 1 1), (2⁻¹ : ℂ) * Complex.I * (M 0 1 + M 1 0),
    (2⁻¹ : ℂ) * (M 1 0 - M 0 1), (2⁻¹ : ℂ) * Complex.I * (M 0 0 - M 1 1)⟩

private theorem pauliMatrixInverse_leftInverse :
    Function.LeftInverse pauliMatrixInverse pauliMatrixQuatBasis.liftHom := by
  intro q; rw [pauliMatrixQuatBasis_liftHom_apply]
  ext <;> simp [pauliMatrixInverse] <;> ring_nf <;> simp

private theorem pauliMatrixInverse_rightInverse :
    Function.RightInverse pauliMatrixInverse pauliMatrixQuatBasis.liftHom := by
  intro M; rw [pauliMatrixQuatBasis_liftHom_apply]
  ext a b; fin_cases a <;> fin_cases b <;> { simp [pauliMatrixInverse]; ring_nf; simp; ring }

/-- The `ℂ`-algebra isomorphism `ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` identifying the Pauli
biquaternions `pauliQuatX`, `pauliQuatY`, `pauliQuatZ` with the canonical Pauli matrices
`QuantumInformation.pauliXMat.map Complex.ofReal`, `QuantumInformation.pauliYMat`, and
`QuantumInformation.pauliZMat.map Complex.ofReal`. -/
noncomputable def biquatToPauliMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  { pauliMatrixQuatBasis.liftHom with
    invFun := pauliMatrixInverse
    left_inv := pauliMatrixInverse_leftInverse
    right_inv := pauliMatrixInverse_rightInverse }

/-- Explicit matrix entries of `biquatToPauliMatrix q`. -/
theorem biquatToPauliMatrix_apply (q : ℍ[ℂ]) :
    biquatToPauliMatrix q =
      Matrix.of ![![q.re - Complex.I * q.imK, -Complex.I * q.imI - q.imJ],
        ![-Complex.I * q.imI + q.imJ, q.re + Complex.I * q.imK]] :=
  pauliMatrixQuatBasis_liftHom_apply q

/-- Expansion of `biquatToPauliMatrix q` in the canonical Pauli matrix basis
`{1, pauliXMat.map Complex.ofReal, pauliYMat, pauliZMat.map Complex.ofReal}`. -/
theorem biquatToPauliMatrix_eq_pauliSigma_comb (q : ℍ[ℂ]) :
    biquatToPauliMatrix q =
      q.re • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (-Complex.I * q.imI) • pauliXMat.map Complex.ofReal +
        (-Complex.I * q.imJ) • pauliYMat +
        (-Complex.I * q.imK) • pauliZMat.map Complex.ofReal := by
  rw [biquatToPauliMatrix_apply]
  ext a b; fin_cases a <;> fin_cases b <;> simp
  all_goals ring_nf
  all_goals simp
  ring

/-- Explicit coordinate formula for `biquatToPauliMatrix.symm`. -/
@[simp, grind =] theorem biquatToPauliMatrix_symm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    biquatToPauliMatrix.symm M =
      ⟨(2⁻¹ : ℂ) * (M 0 0 + M 1 1), (2⁻¹ : ℂ) * Complex.I * (M 0 1 + M 1 0),
        (2⁻¹ : ℂ) * (M 1 0 - M 0 1), (2⁻¹ : ℂ) * Complex.I * (M 0 0 - M 1 1)⟩ := by rfl

/-- Under `biquatToPauliMatrix`, `pauliQuatX` maps to `pauliXMat.map Complex.ofReal`. -/
@[simp, grind =] theorem biquatToPauliMatrix_pauliQuatX :
    biquatToPauliMatrix pauliQuatX = pauliXMat.map Complex.ofReal := by
  rw [biquatToPauliMatrix_apply]; ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Under `biquatToPauliMatrix`, `pauliQuatY` maps to `pauliYMat`. -/
@[simp, grind =] theorem biquatToPauliMatrix_pauliQuatY :
    biquatToPauliMatrix pauliQuatY = pauliYMat := by
  rw [biquatToPauliMatrix_apply]; ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Under `biquatToPauliMatrix`, `pauliQuatZ` maps to `pauliZMat.map Complex.ofReal`. -/
@[simp, grind =] theorem biquatToPauliMatrix_pauliQuatZ :
    biquatToPauliMatrix pauliQuatZ = pauliZMat.map Complex.ofReal := by
  rw [biquatToPauliMatrix_apply]; ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Under `biquatToPauliMatrix.symm`, `pauliXMat.map Complex.ofReal` maps to `pauliQuatX`. -/
@[grind =] theorem biquatToPauliMatrix_symm_pauliXMat :
    biquatToPauliMatrix.symm (pauliXMat.map Complex.ofReal) = pauliQuatX :=
  biquatToPauliMatrix.symm_apply_eq.mpr biquatToPauliMatrix_pauliQuatX.symm

/-- Under `biquatToPauliMatrix.symm`, `pauliYMat` maps to `pauliQuatY`. -/
@[grind =] theorem biquatToPauliMatrix_symm_pauliYMat :
    biquatToPauliMatrix.symm pauliYMat = pauliQuatY :=
  biquatToPauliMatrix.symm_apply_eq.mpr biquatToPauliMatrix_pauliQuatY.symm

/-- Under `biquatToPauliMatrix.symm`, `pauliZMat.map Complex.ofReal` maps to `pauliQuatZ`. -/
@[grind =] theorem biquatToPauliMatrix_symm_pauliZMat :
    biquatToPauliMatrix.symm (pauliZMat.map Complex.ofReal) = pauliQuatZ :=
  biquatToPauliMatrix.symm_apply_eq.mpr biquatToPauliMatrix_pauliQuatZ.symm

/-- The determinant of `biquatToPauliMatrix q` is the complex reduced norm `q.normSq`. -/
theorem det_biquatToPauliMatrix (q : ℍ[ℂ]) : (biquatToPauliMatrix q).det = q.normSq := by
  rw [biquatToPauliMatrix_apply, Matrix.det_fin_two_of, normSq_def']; ring_nf; simp [sq]

/-- The matrix trace of `biquatToPauliMatrix q` is `2 * q.re`. -/
theorem trace_biquatToPauliMatrix (q : ℍ[ℂ]) : (biquatToPauliMatrix q).trace = 2 * q.re := by
  rw [biquatToPauliMatrix_apply, Matrix.trace_fin_two_of]; ring

/-- Bridge to `TauCeti.pauli`: for any real vector `v : Fin 3 → ℝ`, `biquatToPauliMatrix` sends
`Complex.I • toComplex ⟨0, v 0, v 1, v 2⟩` to `TauCeti.pauli v`. -/
theorem biquatToPauliMatrix_I_smul_ofVec_coords (v : Fin 3 → ℝ) :
    biquatToPauliMatrix (Complex.I • toComplex ⟨0, v 0, v 1, v 2⟩) = TauCeti.pauli v := by
  rw [biquatToPauliMatrix_apply, TauCeti.pauli_apply]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp

/-- Bridge to `TauCeti.pauli`: for `α : ℂ` and `v : Fin 3 → ℝ`, `biquatToPauliMatrix` sends
`(α : ℍ[ℂ]) + Complex.I • toComplex ⟨0, v 0, v 1, v 2⟩` to
`α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v`. -/
theorem biquatToPauliMatrix_eq_add_tauCeti_pauli (α : ℂ) (v : Fin 3 → ℝ) :
    biquatToPauliMatrix ((α : ℍ[ℂ]) + Complex.I • toComplex ⟨0, v 0, v 1, v 2⟩) =
      α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v := by
  rw [map_add, ← algebraMap_def, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
    biquatToPauliMatrix_I_smul_ofVec_coords]

end PauliMatrixRepresentation

/-! ### 4. Algebraic structure of $\mathbb{B}$: dimensions, non-commutativity, and non-division -/

section AlgebraicStructure

/-- The biquaternion algebra `ℍ[ℂ]` has dimension `4` as a vector space over `ℂ`. -/
theorem finrank_complex_biquat : Module.finrank ℂ ℍ[ℂ] = 4 := by
  rw [Module.finrank_eq_card_basis pauliQuatBasis, Fintype.card_fin]

/-- The biquaternion algebra `ℍ[ℂ]` has dimension `8` as a vector space over `ℝ`. -/
theorem finrank_real_biquat : Module.finrank ℝ ℍ[ℂ] = 8 := by
  have hC : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have h := Module.finrank_mul_finrank ℝ ℂ ℍ[ℂ]
  rw [hC, finrank_complex_biquat] at h
  exact h.symm

/-- The biquaternion algebra `ℍ[ℂ]` is non-commutative. -/
theorem exists_mul_ne_mul_biquat : ∃ p q : ℍ[ℂ], p * q ≠ q * p := by
  refine ⟨pauliQuatX, pauliQuatY, fun h ↦ ?_⟩
  have hK := congrArg QuaternionAlgebra.imK h
  simp only [imK_mul, re_pauliQuatX, imI_pauliQuatX, imJ_pauliQuatX, imK_pauliQuatX,
    re_pauliQuatY, imI_pauliQuatY, imJ_pauliQuatY, imK_pauliQuatY] at hK
  norm_num [Complex.ext_iff] at hK

/-- The biquaternion algebra `ℍ[ℂ]` is not a division algebra: there exist nonzero elements that
are not invertible. -/
theorem exists_ne_zero_not_isUnit_biquat : ∃ p : ℍ[ℂ], p ≠ 0 ∧ ¬ IsUnit p := by
  obtain ⟨p, hp0, hnorm⟩ := exists_ne_zero_normSq_complex_eq_zero
  exact ⟨p, hp0, by rw [isUnit_iff_normSq_ne_zero, not_not]; exact hnorm⟩

/-- The biquaternion algebra `ℍ[ℂ]` has nonzero zero divisors. -/
theorem exists_ne_zero_mul_eq_zero_biquat :
    ∃ p q : ℍ[ℂ], p ≠ 0 ∧ q ≠ 0 ∧ p * q = 0 := by
  refine ⟨1 + pauliQuatZ, 1 - pauliQuatZ, ?_, ?_, by ext <;> simp⟩ <;>
    exact fun h ↦ by have h0 := congrArg QuaternionAlgebra.re h; simp at h0

end AlgebraicStructure

end Papers.arxiv_2111_05640
