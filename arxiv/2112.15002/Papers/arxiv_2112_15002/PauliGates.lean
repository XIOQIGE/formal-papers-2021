module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu,
   Dacheng Tao, "Toward Trainability of Deep Quantum Neural Networks", arXiv:2112.15002,
   https://arxiv.org/abs/2112.15002. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.Instances.Matrix

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli Tensor Products, Matrix-Exponential Rotation Gates, and Controlled-Z Layers

Foundational quantum operators for `arXiv:2112.15002` ("Toward Trainability of Deep Quantum
Neural Networks" by Kaining Zhang, Min-Hsiu Hsieh, Liu Liu, and Dacheng Tao), built on the
canonical `N`-qubit register `Fin N → Bool` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`,
`Cslib.Quantum.place`, `Cslib.Quantum.blockEmb`, `Cslib.Quantum.IsDensityMatrix`, and
`Cslib.Quantum.{pauliX, pauliY, pauliZ}`) from `CslibFrontier` and Mathlib's matrix exponential
`NormedSpace.exp`.

## Main definitions

* `Papers.arxiv_2112_15002.pauliMatrix`: the single-qubit Pauli family
  `{σ₀, σ₁, σ₂, σ₃} = {I, X, Y, Z}` on `Matrix Bool Bool ℂ`.
* `Papers.arxiv_2112_15002.tensorProd`: the `N`-qubit tensor product `⨂_q M_q` on
  `Matrix (Fin N → Bool) (Fin N → Bool) ℂ`.
* `Papers.arxiv_2112_15002.singleQubitOp`: lifts a single-qubit matrix to qubit `q : Fin N`.
* `Papers.arxiv_2112_15002.pauliTensor`: `N`-qubit Pauli tensor product `σ_i`.
* `Papers.arxiv_2112_15002.zLocalIdx`, `Papers.arxiv_2112_15002.IsSLocalPauliIdx`:
  `S`-local Pauli index predicate (`main.tex`, Eq. `tqnn_observable`) and the all-`Z` target
  index `3|i = (3, …, 3, 0, …, 0)`.
* `Papers.arxiv_2112_15002.rotGate`: matrix-exponential rotation gate `exp(-i θ G)`.
* `Papers.arxiv_2112_15002.czGate2`, `Papers.arxiv_2112_15002.czLayer`: two-qubit controlled-Z
  gate and arbitrary CZ operator layer `CZ_ℓ`.
* `Papers.arxiv_2112_15002.tailBlock`: embeds a unitary on the last `N - S` qubits as
  `I^{⊗ S} ⊗ W'`.

## Main results

* `Papers.arxiv_2112_15002.rotGate_eq_cos_sub_I_sin`: Euler's formula
  `exp(-i θ G) = cos θ • 1 - (i sin θ) • G` for any involution `G * G = 1`.
* `Papers.arxiv_2112_15002.rotGate_mem_unitaryGroup`: `exp(-i θ G)` is unitary when `G` is
  Hermitian unitary.
* `Papers.arxiv_2112_15002.tailBlock_conj_pauliTensor`: `I^{⊗ S} ⊗ W'` commutes with any
  `S`-local Pauli observable (`main.tex`, Eq. `tqnn_appendix_lemma_cost_w_trival`).
* `Papers.arxiv_2112_15002.czLayer_conj_zLocal`: any CZ layer leaves `σ_{3|i}` invariant.
-/

public section

namespace Papers.arxiv_2112_15002

open Matrix Finset Cslib.Quantum

/-! ### Hermitian trace reality -/

/-- The trace of a product of two Hermitian matrices has zero imaginary part. -/
theorem trace_mul_im_eq_zero {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.trace (A * B)).im = 0 := by
  have hconj : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
  exact hconj

/-- The trace of a product of two Hermitian matrices equals its real part cast to `ℂ`. -/
theorem trace_mul_eq_ofReal_re {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (A * B) = ((Matrix.trace (A * B)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using trace_mul_im_eq_zero hA hB

/-- Conjugating a Hermitian matrix `A` by any matrix `U` via `U * A * Uᴴ` stays Hermitian. -/
theorem isHermitian_mul_mul_conjTranspose {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (U : Matrix ι ι ℂ) : (U * A * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Conjugating a Hermitian matrix `A` by `Uᴴ * A * U` stays Hermitian. -/
theorem isHermitian_conjTranspose_mul_mul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (U : Matrix ι ι ℂ) : (Uᴴ * A * U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- For Hermitian `O` and `ρ`, the expectation `Tr[O U ρ Uᴴ]` is purely real. -/
theorem trace_conj_eq_ofReal_re {ι : Type*} [Fintype ι] {O ρ : Matrix ι ι ℂ}
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) (U : Matrix ι ι ℂ) :
    Matrix.trace (O * U * ρ * Uᴴ) = ((Matrix.trace (O * U * ρ * Uᴴ)).re : ℂ) := by
  have h1 : O * U * ρ * Uᴴ = O * (U * ρ * Uᴴ) := by simp [Matrix.mul_assoc]
  rw [h1]
  exact trace_mul_eq_ofReal_re hO (isHermitian_mul_mul_conjTranspose hρ U)

/-! ### Single-qubit Pauli matrices -/

/-- The single-qubit Pauli family `{σ₀, σ₁, σ₂, σ₃} = {I, X, Y, Z}` indexed by `Fin 4`,
reusing `Cslib.Quantum.{pauliX, pauliY, pauliZ}`. -/
noncomputable def pauliMatrix : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Cslib.Quantum.pauliX
  | ⟨2, _⟩ => Cslib.Quantum.pauliY
  | ⟨3, _⟩ => Cslib.Quantum.pauliZ

@[simp] theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by rfl
@[simp] theorem pauliMatrix_one : pauliMatrix 1 = Cslib.Quantum.pauliX := by rfl
@[simp] theorem pauliMatrix_two : pauliMatrix 2 = Cslib.Quantum.pauliY := by rfl
@[simp] theorem pauliMatrix_three : pauliMatrix 3 = Cslib.Quantum.pauliZ := by rfl

/-- Every Pauli matrix `σ_k` is Hermitian. -/
theorem pauliMatrix_isHermitian (k : Fin 4) : (pauliMatrix k).IsHermitian := by
  fin_cases k
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every Pauli matrix squares to the identity. -/
@[simp] theorem pauliMatrix_mul_self (k : Fin 4) : pauliMatrix k * pauliMatrix k = 1 := by
  fin_cases k
  · simp
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (k : Fin 4) : pauliMatrix k ∈ unitaryGroup Bool ℂ :=
  (pauliMatrix_isHermitian k).mem_unitaryGroup_of_mul_self (pauliMatrix_mul_self k)

/-- Pauli product `Y * X = -i Z`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Pauli product `X * Y = i Z`. -/
theorem pauliX_mul_pauliY_eq : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Pauli identity `i (Y * X) = Z`. -/
theorem I_smul_pauliY_mul_pauliX : Complex.I • (pauliY * pauliX) = pauliZ := by
  rw [pauliY_mul_pauliX, smul_smul]
  simp

/-- Pauli identity `i (X * Y) = -Z`. -/
theorem I_smul_pauliX_mul_pauliY : Complex.I • (pauliX * pauliY) = -pauliZ := by
  rw [pauliX_mul_pauliY_eq, smul_smul]
  simp

/-! ### `N`-qubit tensor products and Pauli strings -/

/-- The `N`-qubit tensor product `⨂_{q : Fin N} M q` acting on computational basis strings
`Fin N → Bool`. -/
noncomputable def tensorProd {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ q : Fin N, M q (y q) (x q)

@[simp] theorem tensorProd_apply {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (y x : Fin N → Bool) :
    tensorProd M y x = ∏ q : Fin N, M q (y q) (x q) := by rfl

/-- Tensor product of identities is the identity matrix. -/
@[simp] theorem tensorProd_one {N : ℕ} :
    tensorProd (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y x
  simp only [tensorProd_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ x q := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Tensor products multiply componentwise: `(⨂ A_q) * (⨂ B_q) = ⨂ (A_q * B_q)`. -/
theorem tensorProd_mul {N : ℕ} (A B : Fin N → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun q ↦ A q * B q) := by
  ext y x
  simp only [Matrix.mul_apply, tensorProd_apply]
  trans ∑ z : Fin N → Bool, ∏ q : Fin N, A q (y q) (z q) * B q (z q) (x q)
  · exact Finset.sum_congr rfl fun z _ ↦ (Finset.prod_mul_distrib).symm
  · rw [← Fintype.prod_sum (fun q b ↦ A q (y q) b * B q b (x q))]

/-- Conjugate transpose distributes componentwise across a tensor product. -/
theorem conjTranspose_tensorProd {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) :
    (tensorProd M)ᴴ = tensorProd (fun q ↦ (M q)ᴴ) := by
  ext y x
  simp [Matrix.conjTranspose_apply, tensorProd_apply]

/-- A tensor product of Hermitian single-qubit matrices is Hermitian. -/
theorem isHermitian_tensorProd {N : ℕ} {M : Fin N → Matrix Bool Bool ℂ}
    (hM : ∀ q, (M q).IsHermitian) : (tensorProd M).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_tensorProd]
  have heq : (fun q ↦ (M q)ᴴ) = M := funext fun q ↦ (hM q).eq
  rw [heq]

/-- A tensor product of unitary single-qubit matrices is unitary. -/
theorem tensorProd_mem_unitaryGroup {N : ℕ} {M : Fin N → Matrix Bool Bool ℂ}
    (hM : ∀ q, M q ∈ unitaryGroup Bool ℂ) :
    tensorProd M ∈ unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    conjTranspose_tensorProd, tensorProd_mul]
  have h1 : (fun q ↦ M q * (M q)ᴴ) = fun _ ↦ 1 := by
    ext q i j
    have hq := Matrix.mem_unitaryGroup_iff.mp (hM q)
    rw [Matrix.star_eq_conjTranspose] at hq
    exact congrFun (congrFun hq i) j
  rw [h1, tensorProd_one]

/-- Scaling one factor of a tensor product scales the entire tensor product. -/
theorem tensorProd_update_smul {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (q₀ : Fin N) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    tensorProd (Function.update M q₀ (c • A)) = c • tensorProd (Function.update M q₀ A) := by
  ext y x
  simp only [tensorProd_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
  simp [Function.update_of_ne hne]

/-- Negating one factor of a tensor product negates the entire tensor product. -/
theorem tensorProd_update_neg {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (q₀ : Fin N) (A : Matrix Bool Bool ℂ) :
    tensorProd (Function.update M q₀ (-A)) = -tensorProd (Function.update M q₀ A) := by
  have h := tensorProd_update_smul M q₀ (-1 : ℂ) A
  simpa using h

/-- Lifting a single-qubit operator `A` to act on qubit `q : Fin N` and as identity elsewhere. -/
noncomputable def singleQubitOp {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd (Function.update (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) q A)

/-- Single-qubit operators on the same qubit multiply inside the single-qubit slot. -/
theorem singleQubitOp_mul_same {N : ℕ} (q : Fin N) (A B : Matrix Bool Bool ℂ) :
    singleQubitOp q A * singleQubitOp q B = singleQubitOp q (A * B) := by
  unfold singleQubitOp
  rw [tensorProd_mul]
  congr 1
  ext r
  by_cases hr : r = q
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-- Single-qubit operators on distinct qubits commute. -/
theorem singleQubitOp_commute {N : ℕ} {q₁ q₂ : Fin N} (hne : q₁ ≠ q₂)
    (A B : Matrix Bool Bool ℂ) :
    Commute (singleQubitOp q₁ A) (singleQubitOp q₂ B) := by
  change singleQubitOp q₁ A * singleQubitOp q₂ B = singleQubitOp q₂ B * singleQubitOp q₁ A
  unfold singleQubitOp
  rw [tensorProd_mul, tensorProd_mul]
  congr 1
  ext r
  by_cases h1 : r = q₁
  · subst h1
    simp [Function.update_of_ne hne]
  · by_cases h2 : r = q₂
    · subst h2
      simp [Function.update_of_ne hne.symm]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-- Single-qubit lifting of the identity is the identity. -/
@[simp] theorem singleQubitOp_one {N : ℕ} (q : Fin N) :
    singleQubitOp q (1 : Matrix Bool Bool ℂ) = 1 := by
  unfold singleQubitOp
  have h : Function.update (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) q 1 = fun _ ↦ 1 := by
    ext r; by_cases hr : r = q <;> simp [hr]
  rw [h, tensorProd_one]

/-- Conjugate transpose commutes with `singleQubitOp`. -/
theorem conjTranspose_singleQubitOp {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    (singleQubitOp q A)ᴴ = singleQubitOp q Aᴴ := by
  unfold singleQubitOp
  rw [conjTranspose_tensorProd]
  congr 1
  funext r
  by_cases hr : r = q
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-- `singleQubitOp` preserves Hermiticity. -/
theorem isHermitian_singleQubitOp {N : ℕ} (q : Fin N) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (singleQubitOp q A).IsHermitian :=
  isHermitian_tensorProd fun r ↦ by
    by_cases hr : r = q
    · subst hr; simpa using hA
    · simp [Function.update_of_ne hr, Matrix.isHermitian_one]

/-- `singleQubitOp` preserves unitarity. -/
theorem singleQubitOp_mem_unitaryGroup {N : ℕ} (q : Fin N) {A : Matrix Bool Bool ℂ}
    (hA : A ∈ unitaryGroup Bool ℂ) : singleQubitOp q A ∈ unitaryGroup (Fin N → Bool) ℂ :=
  tensorProd_mem_unitaryGroup fun r ↦ by
    by_cases hr : r = q
    · subst hr; simpa using hA
    · simp [Function.update_of_ne hr]

/-- Multiplying a tensor product on the right by a single-qubit operator updates slot `q`. -/
theorem tensorProd_mul_singleQubitOp {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (q : Fin N) (A : Matrix Bool Bool ℂ) :
    tensorProd M * singleQubitOp q A = tensorProd (Function.update M q (M q * A)) := by
  unfold singleQubitOp
  rw [tensorProd_mul]
  congr 1
  ext r
  by_cases hr : r = q
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-- Multiplying a tensor product on the left by a single-qubit operator updates slot `q`. -/
theorem singleQubitOp_mul_tensorProd {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ)
    (q : Fin N) (A : Matrix Bool Bool ℂ) :
    singleQubitOp q A * tensorProd M = tensorProd (Function.update M q (A * M q)) := by
  unfold singleQubitOp
  rw [tensorProd_mul]
  congr 1
  ext r
  by_cases hr : r = q
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-- `N`-qubit Pauli tensor product `σ_i = σ_{i_1} ⊗ ⋯ ⊗ σ_{i_N}`. -/
noncomputable def pauliTensor {N : ℕ} (idx : Fin N → Fin 4) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd (fun q ↦ pauliMatrix (idx q))

/-- Every `N`-qubit Pauli tensor product is Hermitian. -/
theorem pauliTensor_isHermitian {N : ℕ} (idx : Fin N → Fin 4) :
    (pauliTensor idx).IsHermitian :=
  isHermitian_tensorProd fun q ↦ pauliMatrix_isHermitian (idx q)

/-- Every `N`-qubit Pauli tensor product squares to the identity. -/
@[simp] theorem pauliTensor_mul_self {N : ℕ} (idx : Fin N → Fin 4) :
    pauliTensor idx * pauliTensor idx = 1 := by
  unfold pauliTensor
  rw [tensorProd_mul]
  simp

/-- Every `N`-qubit Pauli tensor product is unitary. -/
theorem pauliTensor_mem_unitaryGroup {N : ℕ} (idx : Fin N → Fin 4) :
    pauliTensor idx ∈ unitaryGroup (Fin N → Bool) ℂ :=
  (pauliTensor_isHermitian idx).mem_unitaryGroup_of_mul_self (pauliTensor_mul_self idx)

/-- If `σ_{idx q₀}` commutes with `A`, then `pauliTensor idx` commutes with `singleQubitOp q₀ A`. -/
theorem pauliTensor_mul_singleQubitOp_of_comm {N : ℕ} (idx : Fin N → Fin 4)
    (q₀ : Fin N) {A : Matrix Bool Bool ℂ}
    (hcomm : pauliMatrix (idx q₀) * A = A * pauliMatrix (idx q₀)) :
    pauliTensor idx * singleQubitOp q₀ A = singleQubitOp q₀ A * pauliTensor idx := by
  unfold pauliTensor
  rw [tensorProd_mul_singleQubitOp, singleQubitOp_mul_tensorProd, hcomm]

/-- If `σ_{idx q₀}` anticommutes with `A`, then `pauliTensor idx` anticommutes with
`singleQubitOp q₀ A`. -/
theorem pauliTensor_mul_singleQubitOp_of_anticomm {N : ℕ} (idx : Fin N → Fin 4)
    (q₀ : Fin N) {A : Matrix Bool Bool ℂ}
    (hanti : pauliMatrix (idx q₀) * A = -(A * pauliMatrix (idx q₀))) :
    pauliTensor idx * singleQubitOp q₀ A = -(singleQubitOp q₀ A * pauliTensor idx) := by
  unfold pauliTensor
  rw [tensorProd_mul_singleQubitOp, singleQubitOp_mul_tensorProd, hanti, tensorProd_update_neg]

/-- If `i (σ_{idx q₀} * A) = σ_b`, then `i (pauliTensor idx * singleQubitOp q₀ A)` equals
`pauliTensor (Function.update idx q₀ b)`. -/
theorem I_smul_pauliTensor_mul_singleQubitOp_eq {N : ℕ} (idx : Fin N → Fin 4)
    (q₀ : Fin N) {A : Matrix Bool Bool ℂ} {b : Fin 4}
    (h : Complex.I • (pauliMatrix (idx q₀) * A) = pauliMatrix b) :
    Complex.I • (pauliTensor idx * singleQubitOp q₀ A) =
      pauliTensor (Function.update idx q₀ b) := by
  unfold pauliTensor
  rw [tensorProd_mul_singleQubitOp, ← tensorProd_update_smul, h]
  congr 1
  ext q
  by_cases hq : q = q₀
  · subst hq; simp
  · simp [Function.update_of_ne hq]

/-- If `i (σ_{idx q₀} * A) = -σ_b`, then `i (pauliTensor idx * singleQubitOp q₀ A)` equals
`-pauliTensor (Function.update idx q₀ b)`. -/
theorem I_smul_pauliTensor_mul_singleQubitOp_neg {N : ℕ} (idx : Fin N → Fin 4)
    (q₀ : Fin N) {A : Matrix Bool Bool ℂ} {b : Fin 4}
    (h : Complex.I • (pauliMatrix (idx q₀) * A) = -pauliMatrix b) :
    Complex.I • (pauliTensor idx * singleQubitOp q₀ A) =
      -pauliTensor (Function.update idx q₀ b) := by
  unfold pauliTensor
  rw [tensorProd_mul_singleQubitOp, ← tensorProd_update_smul, h, tensorProd_update_neg]
  congr 1
  congr 1
  ext q
  by_cases hq : q = q₀
  · subst hq; simp
  · simp [Function.update_of_ne hq]

/-- Predicate asserting that `idx : Fin N → Fin 4` defines an `S`-local Pauli observable
supported on the first `S` qubits (`main.tex`, Eq. `tqnn_observable`): `i_q ≠ 0` for `q < S`
and `i_q = 0` for `q ≥ S`. -/
structure IsSLocalPauliIdx {N : ℕ} (S : ℕ) (idx : Fin N → Fin 4) : Prop where
  /-- Non-identity Pauli factor on each of the first `S` qubits. -/
  ne_zero_of_lt : ∀ q : Fin N, q.1 < S → idx q ≠ 0
  /-- Identity Pauli factor on each of the remaining `N - S` qubits. -/
  eq_zero_of_ge : ∀ q : Fin N, S ≤ q.1 → idx q = 0

/-- The target Pauli index `3|i = (3, …, 3, 0, …, 0)` having `Z = σ₃` on the first `S` qubits
and `I = σ₀` on the remaining `N - S` qubits. -/
def zLocalIdx (N S : ℕ) : Fin N → Fin 4 :=
  fun q ↦ if q.1 < S then 3 else 0

@[simp] theorem zLocalIdx_apply (N S : ℕ) (q : Fin N) :
    zLocalIdx N S q = if q.1 < S then 3 else 0 := by rfl

/-- `zLocalIdx N S` is an `S`-local Pauli index. -/
theorem isSLocalPauliIdx_zLocalIdx (N S : ℕ) : IsSLocalPauliIdx S (zLocalIdx N S) where
  ne_zero_of_lt q hq := by simp [zLocalIdx, hq]
  eq_zero_of_ge q hq := by simp [zLocalIdx, Nat.not_lt.mpr hq]

/-- Any Pauli tensor product with entries in `{0, 3}` (only `I` and `Z`) is diagonal. -/
theorem pauliTensor_eq_diagonal_of_zero_or_three {N : ℕ} {idx : Fin N → Fin 4}
    (hidx : ∀ q, idx q = 0 ∨ idx q = 3) :
    pauliTensor idx =
      Matrix.diagonal fun x : Fin N → Bool ↦
        ∏ q : Fin N, if idx q = 3 ∧ x q then (-1 : ℂ) else 1 := by
  ext y x
  simp only [pauliTensor, tensorProd_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rcases hidx q with h0 | h3
    · simp [h0]
    · simp [h3]
  · simp only [hyx, ite_false]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ x q := Function.ne_iff.mp hyx
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    rcases hidx q with h0 | h3
    · simp [h0, hq]
    · simp [h3, hq]

/-- `σ_{3|i}` is a diagonal matrix with entries `∏_{q < S} (-1)^{x_q}`. -/
theorem pauliTensor_zLocalIdx_eq_diagonal (N S : ℕ) :
    pauliTensor (zLocalIdx N S) =
      Matrix.diagonal fun x : Fin N → Bool ↦
        ∏ q : Fin N, if q.1 < S ∧ x q then (-1 : ℂ) else 1 := by
  rw [pauliTensor_eq_diagonal_of_zero_or_three]
  · congr 1
    ext x
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 < S <;> simp [zLocalIdx, hq]
  · intro q
    by_cases hq : q.1 < S <;> simp [zLocalIdx, hq]

/-! ### Matrix-exponential rotation gates -/

/-- The parameterized rotation gate `W(θ) = exp(-i θ G)` defined via the genuine matrix
exponential `NormedSpace.exp` (`main.tex`, Section 2 and Appendix A). -/
noncomputable def rotGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • G)

/-- Euler's formula for matrix-exponential rotation gates: if `G * G = 1`, then
`exp(-i θ G) = cos θ • 1 - (i sin θ) • G`. -/
theorem rotGate_eq_cos_sub_I_sin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G * G = 1) (θ : ℝ) :
    rotGate G θ = (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) -
      (Complex.I * (Real.sin θ : ℂ)) • G := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let A : Matrix ι ι ℂ := (-Complex.I) • G
  let g : ℝ → Matrix ι ι ℂ := fun t ↦
    (Real.cos t : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin t : ℂ)) • G
  let f : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp (t • A) * g t
  have hre : ∀ t : ℝ, NormedSpace.exp (t • A) = rotGate G t := by
    intro t
    unfold rotGate
    congr 1
    ext i j
    simp only [A, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
        (NormedSpace.exp (t • A) * A) t :=
      hasDerivAt_exp_smul_const A t
    have hcos_c : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hsin_c : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ)) (Real.cos t : ℂ) t := by
      simpa using (Real.hasDerivAt_sin t).ofReal_comp
    have hg1 : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ) • (1 : Matrix ι ι ℂ))
        ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ)) t :=
      hcos_c.smul_const (1 : Matrix ι ι ℂ)
    have hg2 : HasDerivAt (fun u : ℝ ↦ (Complex.I * (Real.sin u : ℂ)) • G)
        ((Complex.I * (Real.cos t : ℂ)) • G) t :=
      (hsin_c.const_mul Complex.I).smul_const G
    have hg : HasDerivAt g
        ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.cos t : ℂ)) • G) t :=
      hg1.add hg2
    have hprod := hexp.mul hg
    have hzero :
        NormedSpace.exp (t • A) * A * g t +
          NormedSpace.exp (t • A) *
            ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
              (Complex.I * (Real.cos t : ℂ)) • G) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
      have hinner :
          A * g t + ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
            (Complex.I * (Real.cos t : ℂ)) • G) = 0 := by
        simp only [A, g, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hG]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(Real.sin t : ℂ) * (1 : Matrix ι ι ℂ) i j * hI2
      rw [hinner, Matrix.mul_zero]
    rwa [hzero] at hprod
  have hf_const : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) θ 0
  have hf0 : f 0 = 1 := by
    simp [f, g]
  have hmul : rotGate G θ * g θ = 1 := by
    rw [← hre θ]
    exact hf_const.trans hf0
  let h : Matrix ι ι ℂ := (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) -
    (Complex.I * (Real.sin θ : ℂ)) • G
  have hgh : g θ * h = 1 := by
    simp only [g, h, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hG]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (1 : Matrix ι ι ℂ) i j * hsc -
      (Real.sin θ : ℂ) ^ 2 * (1 : Matrix ι ι ℂ) i j * hI2
  calc
    rotGate G θ = rotGate G θ * (g θ * h) := by rw [hgh, Matrix.mul_one]
    _ = (rotGate G θ * g θ) * h := by rw [Matrix.mul_assoc]
    _ = h := by rw [hmul, Matrix.one_mul]

/-- Conjugate transpose of `rotGate G θ` for Hermitian unitary `G`. -/
theorem conjTranspose_rotGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1) (θ : ℝ) :
    (rotGate G θ)ᴴ = (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) +
      (Complex.I * (Real.sin θ : ℂ)) • G := by
  rw [rotGate_eq_cos_sub_I_sin hG_sq θ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hG_herm.eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- For Hermitian unitary `G`, `(rotGate G θ)ᴴ = rotGate G (-θ)`. -/
theorem conjTranspose_rotGate_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1) (θ : ℝ) :
    (rotGate G θ)ᴴ = rotGate G (-θ) := by
  rw [conjTranspose_rotGate hG_herm hG_sq θ, rotGate_eq_cos_sub_I_sin hG_sq (-θ)]
  simp [Real.cos_neg, Real.sin_neg, sub_neg_eq_add]

/-- For Hermitian unitary `G`, `rotGate G θ` is unitary. -/
theorem rotGate_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1) (θ : ℝ) :
    rotGate G θ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    conjTranspose_rotGate hG_herm hG_sq θ, rotGate_eq_cos_sub_I_sin hG_sq θ]
  simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, hG_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 : Matrix ι ι ℂ) i j * hsc -
    (Real.sin θ : ℂ) ^ 2 * (1 : Matrix ι ι ℂ) i j * hI2

/-- Commuting involutions generate commuting rotation gates. -/
theorem rotGate_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G₁ G₂ : Matrix ι ι ℂ} (h₁ : G₁ * G₁ = 1) (h₂ : G₂ * G₂ = 1)
    (hcomm : Commute G₁ G₂) (θ₁ θ₂ : ℝ) :
    Commute (rotGate G₁ θ₁) (rotGate G₂ θ₂) := by
  change rotGate G₁ θ₁ * rotGate G₂ θ₂ = rotGate G₂ θ₂ * rotGate G₁ θ₁
  rw [rotGate_eq_cos_sub_I_sin h₁ θ₁, rotGate_eq_cos_sub_I_sin h₂ θ₂]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, hcomm.eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every entry of `rotGate G θ` (for `G * G = 1`) is smooth (`C^∞`) in `θ`. -/
theorem contDiff_rotGate_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G * G = 1) (y x : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ rotGate G θ y x) := by
  have heq : (fun θ : ℝ ↦ rotGate G θ y x) =
      fun θ ↦ (Real.cos θ : ℂ) * (1 : Matrix ι ι ℂ) y x -
        (Complex.I * (Real.sin θ : ℂ)) * G y x := by
    ext θ
    simp [rotGate_eq_cos_sub_I_sin hG θ]
  rw [heq]
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ (Real.cos θ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ (Real.sin θ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  exact (hcos.mul contDiff_const).sub ((contDiff_const.mul hsin).mul contDiff_const)

/-- For a single-qubit involution `A`,
`rotGate (singleQubitOp q A) θ = singleQubitOp q (rotGate A θ)`. -/
theorem rotGate_singleQubitOp {N : ℕ} (q : Fin N) {A : Matrix Bool Bool ℂ}
    (hA : A * A = 1) (θ : ℝ) :
    rotGate (singleQubitOp q A) θ = singleQubitOp q (rotGate A θ) := by
  have hsq : singleQubitOp q A * singleQubitOp q A = 1 := by
    rw [singleQubitOp_mul_same, hA, singleQubitOp_one]
  rw [rotGate_eq_cos_sub_I_sin hsq θ, rotGate_eq_cos_sub_I_sin hA θ]
  ext y x
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, singleQubitOp, tensorProd_apply,
    Matrix.one_apply]
  by_cases hrest : ∀ r : Fin N, r ≠ q → y r = x r
  · have hprod_rest : ∀ M : Matrix Bool Bool ℂ,
        (∏ r : Fin N, Function.update (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) q M r (y r) (x r))
          = M (y q) (x q) := by
      intro M
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
      have herase : ∏ r ∈ Finset.univ.erase q,
          Function.update (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) q M r (y r) (x r) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        have hne : r ≠ q := (Finset.mem_erase.mp hr).1
        simp [Function.update_of_ne hne, hrest r hne]
      simp [herase]
    rw [hprod_rest, hprod_rest]
    have hyx : (y = x) ↔ (y q = x q) := by
      constructor
      · intro h; rw [h]
      · intro hq; ext r; by_cases hr : r = q
        · subst hr; exact hq
        · exact hrest r hr
    by_cases hq : y q = x q
    · simp [hyx.mpr hq]
    · simp [mt hyx.mp hq, hq]
  · push Not at hrest
    obtain ⟨r₀, hr₀_ne, hr₀_diff⟩ := hrest
    have hyx : y ≠ x := fun h ↦ hr₀_diff (congrFun h r₀)
    have hprod_zero : ∀ M : Matrix Bool Bool ℂ,
        (∏ r : Fin N, Function.update (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) q M r (y r) (x r))
          = 0 := by
      intro M
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp [Function.update_of_ne hr₀_ne, hr₀_diff]
    simp [hyx, hprod_zero]

/-! ### Controlled-Z gates, CZ layers, and tail-qubit unitaries -/

/-- The canonical 2-qubit controlled-Z gate `CZ = diag(1, 1, 1, -1)` as a `Cslib.Quantum.Gate 2`. -/
noncomputable def czGate2 : Cslib.Quantum.Gate 2 :=
  ⟨Matrix.diagonal fun b : Fin 2 → Bool ↦ if b 0 && b 1 then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext b
    cases h0 : b 0 <;> cases h1 : b 1 <;> simp [h0, h1]⟩

/-- Placing `czGate2` on two distinct qubits `e : Fin 2 ↪ Fin N` produces a diagonal matrix
with `-1` where both qubits are `true` and `1` otherwise. -/
theorem place_czGate2_eq_diagonal {N : ℕ} (e : Fin 2 ↪ Fin N) :
    (Cslib.Quantum.place e czGate2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      Matrix.diagonal fun x : Fin N → Bool ↦ if x (e 0) && x (e 1) then (-1 : ℂ) else 1 := by
  ext y x
  rw [Cslib.Quantum.place_apply, Matrix.diagonal_apply]
  change (if ∀ j, (¬∃ i, e i = j) → y j = x j then
      Matrix.diagonal (fun b : Fin 2 → Bool ↦ if b 0 && b 1 then (-1 : ℂ) else 1) (y ∘ e) (x ∘ e)
    else 0) = if y = x then (if y (e 0) && y (e 1) then -1 else 1) else 0
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ite_false]
    split_ifs with hoff
    · rw [Matrix.diagonal_apply_ne]
      intro heq
      apply hyx
      ext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun heq i
      · exact hoff j hj
    · rfl

/-- A controlled-Z layer `CZ_ℓ` applying `CZ` gates on an arbitrary list of distinct qubit pairs
`pairs : List (Fin 2 ↪ Fin N)`. -/
noncomputable def czLayer {N : ℕ} (pairs : List (Fin 2 ↪ Fin N)) : Cslib.Quantum.Gate N :=
  pairs.foldl (fun acc e ↦ Cslib.Quantum.place e czGate2 * acc) 1

/-- Every CZ layer is a diagonal matrix with `±1` entries. -/
theorem czLayer_isDiagonal {N : ℕ} (pairs : List (Fin 2 ↪ Fin N)) :
    ∃ d : (Fin N → Bool) → ℂ, (∀ x, d x = 1 ∨ d x = -1) ∧
      (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = Matrix.diagonal d := by
  suffices ∀ (l : List (Fin 2 ↪ Fin N)) (acc : Cslib.Quantum.Gate N)
      (d₀ : (Fin N → Bool) → ℂ), (∀ x, d₀ x = 1 ∨ d₀ x = -1) →
      (acc : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = Matrix.diagonal d₀ →
      ∃ d : (Fin N → Bool) → ℂ, (∀ x, d x = 1 ∨ d x = -1) ∧
        ((l.foldl (fun (a : Cslib.Quantum.Gate N) e ↦ Cslib.Quantum.place e czGate2 * a) acc :
          Cslib.Quantum.Gate N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = Matrix.diagonal d by
    exact this pairs 1 (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (by simp)
  intro l
  induction l with
  | nil =>
    intro acc d₀ hd₀ hacc
    exact ⟨d₀, hd₀, hacc⟩
  | cons e rest ih =>
    intro acc d₀ hd₀ hacc
    refine ih (Cslib.Quantum.place e czGate2 * acc)
      (fun x ↦ (if x (e 0) && x (e 1) then (-1 : ℂ) else 1) * d₀ x) ?_ ?_
    · intro x
      rcases hd₀ x with h1 | h1 <;> cases x (e 0) <;> cases x (e 1) <;> simp [h1]
    · have hmul : (↑(Cslib.Quantum.place e czGate2 * acc) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
          (Cslib.Quantum.place e czGate2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (acc : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := rfl
      rw [hmul, place_czGate2_eq_diagonal, hacc, Matrix.diagonal_mul_diagonal]

/-- Conjugating any `Z`/`I`-only Pauli tensor product (in particular `σ_{3|i}`) by any CZ layer
leaves it invariant (`main.tex`, Eq. `tqnn_appendix_lemma_cost_2_8`). -/
theorem czLayer_conj_zLocal {N S : ℕ} (pairs : List (Fin 2 ↪ Fin N)) :
    (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * pauliTensor (zLocalIdx N S) *
      (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = pauliTensor (zLocalIdx N S) := by
  obtain ⟨d, hd, hcz⟩ := czLayer_isDiagonal pairs
  rw [hcz, pauliTensor_zLocalIdx_eq_diagonal]
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  rcases hd x with h1 | h1 <;> simp [h1]

/-- Embedding a unitary `W' ∈ U(2^{N - S})` on the remaining `N - S` qubits as
`I^{⊗ S} ⊗ W' ∈ U(2^N)`, reusing `Cslib.Quantum.place` and `Cslib.Quantum.blockEmb`. -/
noncomputable def tailBlock {N S : ℕ} (hSN : S ≤ N) (U : Cslib.Quantum.Gate (N - S)) :
    Cslib.Quantum.Gate N :=
  Cslib.Quantum.place (Cslib.Quantum.blockEmb S (by omega : S + (N - S) ≤ N)) U

/-- Any unitary `I^{⊗ S} ⊗ W'` acting on the remaining `N - S` qubits commutes with every
`S`-local Pauli observable `σ_i`. -/
theorem commute_pauliTensor_tailBlock {N S : ℕ} (hSN : S ≤ N) {idx : Fin N → Fin 4}
    (hidx : IsSLocalPauliIdx S idx) (U : Cslib.Quantum.Gate (N - S)) :
    pauliTensor idx * (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * pauliTensor idx := by
  let emb : Fin (N - S) ↪ Fin N := Cslib.Quantum.blockEmb S (by omega)
  have hnot_mem : ∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) ↔ j.1 < S := by
    intro j
    constructor
    · intro h
      by_contra hlt
      have hge : S ≤ j.1 := Nat.le_of_not_lt hlt
      apply h
      refine ⟨⟨j.1 - S, by omega⟩, ?_⟩
      ext
      simp [emb, Cslib.Quantum.blockEmb_apply_val]
      omega
    · intro hlt ⟨i, hi⟩
      have hval := congrArg Fin.val hi
      simp [emb, Cslib.Quantum.blockEmb_apply_val] at hval
      omega
  have hP_entry : ∀ y x : Fin N → Bool,
      pauliTensor idx y x =
        if ∀ j : Fin N, S ≤ j.1 → y j = x j then
          ∏ q : Fin S, pauliMatrix (idx ⟨q.1, by omega⟩) (y ⟨q.1, by omega⟩) (x ⟨q.1, by omega⟩)
        else 0 := by
    intro y x
    rw [pauliTensor, tensorProd_apply]
    by_cases htail : ∀ j : Fin N, S ≤ j.1 → y j = x j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htail h]
      have hsplit :
          (∏ q : Fin N, pauliMatrix (idx q) (y q) (x q)) =
            (∏ q ∈ Finset.univ.filter (fun q : Fin N ↦ q.1 < S),
              pauliMatrix (idx q) (y q) (x q)) *
            (∏ q ∈ Finset.univ.filter (fun q : Fin N ↦ ¬q.1 < S),
              pauliMatrix (idx q) (y q) (x q)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin N ↦ q.1 < S) _).symm
      rw [hsplit]
      have htail_one :
          ∏ q ∈ Finset.univ.filter (fun q : Fin N ↦ ¬q.1 < S),
            pauliMatrix (idx q) (y q) (x q) = 1 := by
        refine Finset.prod_eq_one fun q hq ↦ ?_
        have hge : S ≤ q.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hq).2
        simp [hidx.eq_zero_of_ge q hge, htail q hge]
      rw [htail_one, mul_one]
      refine (Finset.prod_bij (fun (q : Fin S) _ ↦ (⟨q.1, by omega⟩ : Fin N))
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htail]
      push Not at htail
      obtain ⟨j, hj_ge, hj_ne⟩ := htail
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hidx.eq_zero_of_ge j hj_ge, pauliMatrix_zero]
      exact Matrix.one_apply_ne hj_ne
  ext y x
  simp only [Matrix.mul_apply, tailBlock, Cslib.Quantum.place_apply]
  have hU_cond : ∀ a b : Fin N → Bool,
      (∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) → a j = b j) ↔
        (∀ j : Fin N, j.1 < S → a j = b j) := by
    intro a b
    exact forall_congr' fun j ↦ imp_congr_left (hnot_mem j)
  let zL : Fin N → Bool := fun j ↦ if j.1 < S then x j else y j
  let zR : Fin N → Bool := fun j ↦ if j.1 < S then y j else x j
  have hLHS :
      (∑ z : Fin N → Bool,
        pauliTensor idx y z *
          (if ∀ j, (¬∃ i, emb i = j) → z j = x j then
            (U : Matrix _ _ ℂ) (z ∘ emb) (x ∘ emb) else 0)) =
      (∏ q : Fin S, pauliMatrix (idx ⟨q.1, by omega⟩) (y ⟨q.1, by omega⟩) (x ⟨q.1, by omega⟩)) *
        (U : Matrix _ _ ℂ) (y ∘ emb) (x ∘ emb) := by
    rw [Finset.sum_eq_single zL]
    · have h1L : ∀ j : Fin N, S ≤ j.1 → y j = zL j := fun j hj ↦ by
        simp [zL, Nat.not_lt.mpr hj]
      have h2L : ∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) → zL j = x j := by
        rw [hU_cond]; intro j hj; simp [zL, hj]
      have h3L : zL ∘ emb = y ∘ emb := by
        ext i; simp [zL, emb, Cslib.Quantum.blockEmb_apply_val]
      rw [hP_entry y zL, ite_eq_left_iff.mpr (fun h ↦ absurd h1L h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2L h), h3L]
      congr 1
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      simp [zL, q.2]
    · intro z _ hz
      by_cases h1 : ∀ j : Fin N, S ≤ j.1 → y j = z j
      · by_cases h2 : ∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) → z j = x j
        · exfalso
          apply hz
          ext j
          by_cases hj : j.1 < S
          · simp [zL, hj, (hU_cond z x).mp h2 j hj]
          · simp [zL, hj, (h1 j (Nat.le_of_not_lt hj)).symm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
      · rw [hP_entry y z, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ zL) h
  have hRHS :
      (∑ z : Fin N → Bool,
        (if ∀ j, (¬∃ i, emb i = j) → y j = z j then
          (U : Matrix _ _ ℂ) (y ∘ emb) (z ∘ emb) else 0) * pauliTensor idx z x) =
      (U : Matrix _ _ ℂ) (y ∘ emb) (x ∘ emb) *
        (∏ q : Fin S,
          pauliMatrix (idx ⟨q.1, by omega⟩) (y ⟨q.1, by omega⟩) (x ⟨q.1, by omega⟩)) := by
    rw [Finset.sum_eq_single zR]
    · have h1R : ∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) → y j = zR j := by
        rw [hU_cond]; intro j hj; simp [zR, hj]
      have h2R : ∀ j : Fin N, S ≤ j.1 → zR j = x j := fun j hj ↦ by
        simp [zR, Nat.not_lt.mpr hj]
      have h3R : zR ∘ emb = x ∘ emb := by
        ext i; simp [zR, emb, Cslib.Quantum.blockEmb_apply_val]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1R h),
        hP_entry zR x, ite_eq_left_iff.mpr (fun h ↦ absurd h2R h), h3R]
      congr 1
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      simp [zR, q.2]
    · intro z _ hz
      by_cases h1 : ∀ j : Fin N, (¬∃ i : Fin (N - S), emb i = j) → y j = z j
      · by_cases h2 : ∀ j : Fin N, S ≤ j.1 → z j = x j
        · exfalso
          apply hz
          ext j
          by_cases hj : j.1 < S
          · simp [zR, hj, ((hU_cond y z).mp h1 j hj).symm]
          · simp [zR, hj, h2 j (Nat.le_of_not_lt hj)]
        · rw [hP_entry z x, ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ zR) h
  rw [hLHS, hRHS, mul_comm]

/-- Conjugating an `S`-local Pauli observable `σ_i` by `I^{⊗ S} ⊗ W'` leaves `σ_i` unchanged
(`main.tex`, Eq. `tqnn_appendix_lemma_cost_w_trival`). -/
theorem tailBlock_conj_pauliTensor {N S : ℕ} (hSN : S ≤ N) {idx : Fin N → Fin 4}
    (hidx : IsSLocalPauliIdx S idx) (U : Cslib.Quantum.Gate (N - S)) :
    (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * pauliTensor idx *
      (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = pauliTensor idx := by
  rw [Matrix.mul_assoc, commute_pauliTensor_tailBlock hSN hidx U, ← Matrix.mul_assoc]
  have hunit : (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (tailBlock hSN U).2
  rw [hunit, Matrix.one_mul]

/-- Entrywise `ContDiff ℝ n` of `tailBlock hSN (U t)` from entrywise `ContDiff ℝ n` of `U t`. -/
theorem contDiff_tailBlock_entry {N S : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (hSN : S ≤ N) (U : α → Cslib.Quantum.Gate (N - S)) {n : WithTop ℕ∞}
    (hU : ∀ y x, ContDiff ℝ n (fun t ↦
      (U t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (y x : Fin N → Bool) :
    ContDiff ℝ n (fun t ↦ (tailBlock hSN (U t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x) := by
  let emb : Fin (N - S) ↪ Fin N := Cslib.Quantum.blockEmb S (by omega)
  have heq : (fun t ↦ (tailBlock hSN (U t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x) =
      if ∀ j, (¬∃ i, emb i = j) → y j = x j then
        fun t ↦ (U t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) (y ∘ emb) (x ∘ emb)
      else fun _ ↦ 0 := by
    ext t
    simp only [tailBlock, Cslib.Quantum.place_apply, emb]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact hU (y ∘ emb) (x ∘ emb)
  · exact contDiff_const

/-- Entrywise measurability of `tailBlock hSN (U t)` from entrywise measurability of `U t`. -/
theorem measurable_tailBlock_entry {N S : ℕ} {α : Type*} [MeasurableSpace α]
    (hSN : S ≤ N) (U : α → Cslib.Quantum.Gate (N - S))
    (hU : ∀ y x, Measurable (fun t ↦
      (U t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (y x : Fin N → Bool) :
    Measurable (fun t ↦ (tailBlock hSN (U t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x) := by
  let emb : Fin (N - S) ↪ Fin N := Cslib.Quantum.blockEmb S (by omega)
  have heq : (fun t ↦ (tailBlock hSN (U t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x) =
      if ∀ j, (¬∃ i, emb i = j) → y j = x j then
        fun t ↦ (U t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) (y ∘ emb) (x ∘ emb)
      else fun _ ↦ 0 := by
    ext t
    simp only [tailBlock, Cslib.Quantum.place_apply, emb]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact hU (y ∘ emb) (x ∘ emb)
  · exact measurable_const

end Papers.arxiv_2112_15002
