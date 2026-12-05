module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard A. Blair, H Shelton Jacinto, Paul M.
   Alsing, "Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction",
   arXiv:2106.15576 (v1), https://arxiv.org/abs/2106.15576. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15576.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Single- and Two-Qubit Gates, Ordered Bases, Tensor Product Operators, and Example 2.1

This module formalizes the concrete single-qubit and two-qubit Hilbert spaces, ordered
orthonormal bases, quantum gates, observables, tensor product operators, and Bell-state
separability/entanglement results of Blair, Jacinto, and Alsing (`arXiv:2106.15576v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_15576.Qubit`, `Papers.arxiv_2106_15576.TwoQubit`: canonical complex
  Euclidean carriers $\mathbb{C}^2$ and $\mathbb{C}^4$.
* `Papers.arxiv_2106_15576.B0`, `Papers.arxiv_2106_15576.ket0`,
  `Papers.arxiv_2106_15576.ket1`, `Papers.arxiv_2106_15576.ketPlus`,
  `Papers.arxiv_2106_15576.ketMinus`, `Papers.arxiv_2106_15576.fin2ProdLexOrderIso`: standard
  qubit basis $\bm{B}_0$, states $|0\rangle, |1\rangle, |+\rangle, |-\rangle$, and lexicographic
  order isomorphism $(\mathrm{Fin}\,2 \times_{\mathrm{lex}} \mathrm{Fin}\,2) \simeq_o
  \mathrm{Fin}\,4$.
* `Papers.arxiv_2106_15576.pauliX`, `Papers.arxiv_2106_15576.pauliZ`,
  `Papers.arxiv_2106_15576.hadamardGate`, `Papers.arxiv_2106_15576.proj0`,
  `Papers.arxiv_2106_15576.proj1`, `Papers.arxiv_2106_15576.singleQubitK`,
  `Papers.arxiv_2106_15576.cxGate`, `Papers.arxiv_2106_15576.czGate`,
  `Papers.arxiv_2106_15576.observableS`: single- and two-qubit gates and observables.
* `Papers.arxiv_2106_15576.B1`, `Papers.arxiv_2106_15576.B2`, `Papers.arxiv_2106_15576.B3`,
  `Papers.arxiv_2106_15576.t1`, `Papers.arxiv_2106_15576.t2`, `Papers.arxiv_2106_15576.t3`,
  `Papers.arxiv_2106_15576.bell00`, `Papers.arxiv_2106_15576.bell01`,
  `Papers.arxiv_2106_15576.bell10`, `Papers.arxiv_2106_15576.bell11`: ordered bases,
  Hilbert-space tensor product operators $\otimes_1, \otimes_2, \otimes_3$, Bell states, and
  Example 2.1 cross-separability and self-entanglement theorems.

## Source correspondence

* `MultipleTensorProductOps.tex`, Section 2.2, Example 2.1 (``,
  ``, ``, ``, ``,
  lines 223–330): `B0`, `B1`, `B2`, `cxGate`, `t1`, `t2`, `bell00`, and Example 2.1 theorems.
* `MultipleTensorProductOps.tex`, Section 4 (lines 456–458) and Section 4.1 (lines 789–872):
  `czGate`, `pauliZ`, `proj0`, `proj1`, `matrixS`, `observableS`, `singleQubitK`.
* `MultipleTensorProductOps.tex`, Section 4.2 (``, lines 1237–1300): `B3`, `t3`,
  and `toMatrix_B3_B1_id`.
-/

public section

namespace Papers.arxiv_2106_15576

open scoped InnerProductSpace TensorProduct

/-! ### 1. Qubit and Two-Qubit Carriers, Computational Bases, and Basic States -/

/-- Canonical single-qubit state space $\mathbb{C}^2$. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)
/-- Canonical two-qubit state space $\mathbb{C}^4$. -/
abbrev TwoQubit : Type := EuclideanSpace ℂ (Fin 4)

private lemma inv_sqrt_two_ne_zero : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

private lemma inv_sqrt_two_mul_self_real :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 1 / 2 := by rw [h2]

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, inv_sqrt_two_mul_self_real]; norm_num

private lemma inv_sqrt_two_mul_two :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + 1)) = 1 := by
  linear_combination 2 * inv_sqrt_two_mul_self

/-- Standard ordered orthonormal basis $\bm{B}_0 = \{|0\rangle, |1\rangle\}$ of `Qubit`. -/
noncomputable def B0 : OrthonormalBasis (Fin 2) ℂ Qubit := EuclideanSpace.basisFun (Fin 2) ℂ
lemma B0_def : B0 = EuclideanSpace.basisFun (Fin 2) ℂ := by rfl

/-- Computational basis state $|0\rangle = (1, 0) \in \mathbb{C}^2$. -/
noncomputable def ket0 : Qubit := B0 0
/-- Computational basis state $|1\rangle = (0, 1) \in \mathbb{C}^2$. -/
noncomputable def ket1 : Qubit := B0 1
lemma ket0_def : ket0 = B0 0 := by rfl
lemma ket1_def : ket1 = B0 1 := by rfl

/-- Hadamard/diagonal basis state $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$. -/
noncomputable def ketPlus : Qubit := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 + ket1)
/-- Hadamard/diagonal basis state $|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$. -/
noncomputable def ketMinus : Qubit := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 - ket1)
lemma ketPlus_def : ketPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 + ket1) := by rfl
lemma ketMinus_def : ketMinus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 - ket1) := by rfl

@[simp] lemma ket0_ofLp_zero : ket0.ofLp 0 = 1 := by simp [ket0_def, B0_def]
@[simp] lemma ket0_ofLp_one : ket0.ofLp 1 = 0 := by simp [ket0_def, B0_def]
@[simp] lemma ket1_ofLp_zero : ket1.ofLp 0 = 0 := by simp [ket1_def, B0_def]
@[simp] lemma ket1_ofLp_one : ket1.ofLp 1 = 1 := by simp [ket1_def, B0_def]

@[simp] theorem norm_ket0 : ‖ket0‖ = 1 := by rw [ket0_def]; exact B0.orthonormal.1 0
@[simp] theorem norm_ket1 : ‖ket1‖ = 1 := by rw [ket1_def]; exact B0.orthonormal.1 1
theorem inner_ket0_self : ⟪ket0, ket0⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K]
theorem inner_ket1_self : ⟪ket1, ket1⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K]
@[simp] theorem inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  rw [ket0_def, ket1_def]; exact B0.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
@[simp] theorem inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  rw [ket0_def, ket1_def]; exact B0.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)

theorem inner_ketPlus_self : ⟪ketPlus, ketPlus⟫_ℂ = 1 := by
  rw [ketPlus_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
    inner_add_right, inner_add_right]
  simp only [inner_ket0_self, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_self, add_zero,
    zero_add]; exact inv_sqrt_two_mul_two

theorem inner_ketMinus_self : ⟪ketMinus, ketMinus⟫_ℂ = 1 := by
  rw [ketMinus_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
    inner_sub_right, inner_sub_right]
  simp only [inner_ket0_self, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_self, sub_zero,
    zero_sub, sub_neg_eq_add]; exact inv_sqrt_two_mul_two

@[simp] theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ketPlus_self]; simp
@[simp] theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ketMinus_self]; simp
@[simp] theorem inner_ketPlus_ketMinus : ⟪ketPlus, ketMinus⟫_ℂ = 0 := by
  rw [ketPlus_def, ketMinus_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_add_left, inner_sub_right, inner_sub_right]; simp
@[simp] theorem inner_ketMinus_ketPlus : ⟪ketMinus, ketPlus⟫_ℂ = 0 := by
  rw [ketPlus_def, ketMinus_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_sub_left, inner_add_right, inner_add_right]; simp
@[simp] lemma inner_ket0_ketPlus : ⟪ket0, ketPlus⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ketPlus_def, inner_smul_right, inner_add_right]; simp
@[simp] lemma inner_ket1_ketPlus : ⟪ket1, ketPlus⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ketPlus_def, inner_smul_right, inner_add_right]; simp
@[simp] lemma inner_ket0_ketMinus : ⟪ket0, ketMinus⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ketMinus_def, inner_smul_right, inner_sub_right]; simp
@[simp] lemma inner_ket1_ketMinus : ⟪ket1, ketMinus⟫_ℂ = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ketMinus_def, inner_smul_right, inner_sub_right]; simp

private lemma qubit_eq_ket0_ket1 (ψ : Qubit) : ψ = ψ.ofLp 0 • ket0 + ψ.ofLp 1 • ket1 := by
  ext i; fin_cases i <;> simp

/-- Two linear maps out of `Qubit` are equal whenever they agree on `ket0` and `ket1`. -/
theorem qubit_linearMap_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {L₁ L₂ : Qubit →ₗ[ℂ] V} (h0 : L₁ ket0 = L₂ ket0) (h1 : L₁ ket1 = L₂ ket1) : L₁ = L₂ := by
  ext ψ; rw [qubit_eq_ket0_ket1 ψ]; simp only [map_add, map_smul, h0, h1]

/-- Standard ordered orthonormal basis $\bm{B}_1$ of `TwoQubit`. -/
noncomputable def B1 : OrthonormalBasis (Fin 4) ℂ TwoQubit := EuclideanSpace.basisFun (Fin 4) ℂ
lemma B1_def : B1 = EuclideanSpace.basisFun (Fin 4) ℂ := by rfl

@[simp] lemma B1_ofLp (i j : Fin 4) : (B1 i).ofLp j = if j = i then 1 else 0 := by
  simp [B1_def, EuclideanSpace.basisFun_apply]

private lemma twoQubit_eq_B1 (v : TwoQubit) :
    v = v.ofLp 0 • B1 0 + v.ofLp 1 • B1 1 + v.ofLp 2 • B1 2 + v.ofLp 3 • B1 3 := by
  ext i; fin_cases i <;> simp

/-- Two linear maps out of `TwoQubit` coincide whenever they agree on `B1 0, B1 1, B1 2, B1 3`. -/
theorem twoQubit_linearMap_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {L₁ L₂ : TwoQubit →ₗ[ℂ] V}
    (h0 : L₁ (B1 0) = L₂ (B1 0)) (h1 : L₁ (B1 1) = L₂ (B1 1))
    (h2 : L₁ (B1 2) = L₂ (B1 2)) (h3 : L₁ (B1 3) = L₂ (B1 3)) : L₁ = L₂ := by
  ext v; rw [twoQubit_eq_B1 v]; simp only [map_add, map_smul, h0, h1, h2, h3]

/-- Lexicographic order isomorphism $(\mathrm{Fin}\,2 \times_{\mathrm{lex}} \mathrm{Fin}\,2)
\simeq_o \mathrm{Fin}\,4$ sending $(i, j) \mapsto 2 i + j$. -/
def fin2ProdLexOrderIso : (Fin 2 ×ₗ Fin 2) ≃o Fin 4 where
  toFun p := ⟨2 * (ofLex p).1.val + (ofLex p).2.val, by omega⟩
  invFun k := toLex (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by apply ofLex.injective; ext <;> simp <;> omega
  right_inv k := by ext; simp; omega
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, Fin.le_iff_val_le_val, Fin.lt_def, Prod.Lex.le_iff, Fin.ext_iff]
    omega

@[simp] lemma fin2ProdLexOrderIso_zero_zero : fin2ProdLexOrderIso (toLex (0, 0)) = 0 := by rfl
@[simp] lemma fin2ProdLexOrderIso_zero_one : fin2ProdLexOrderIso (toLex (0, 1)) = 1 := by rfl
@[simp] lemma fin2ProdLexOrderIso_one_zero : fin2ProdLexOrderIso (toLex (1, 0)) = 2 := by rfl
@[simp] lemma fin2ProdLexOrderIso_one_one : fin2ProdLexOrderIso (toLex (1, 1)) = 3 := by rfl
@[simp] lemma fin2ProdLexOrderIso_symm_zero : fin2ProdLexOrderIso.symm 0 = toLex (0, 0) := by rfl
@[simp] lemma fin2ProdLexOrderIso_symm_one : fin2ProdLexOrderIso.symm 1 = toLex (0, 1) := by rfl
@[simp] lemma fin2ProdLexOrderIso_symm_two : fin2ProdLexOrderIso.symm 2 = toLex (1, 0) := by rfl
@[simp] lemma fin2ProdLexOrderIso_symm_three : fin2ProdLexOrderIso.symm 3 = toLex (1, 1) := by rfl

/-! ### 2. Single-Qubit and Two-Qubit Gates and Observables -/

private lemma toEuclideanLin_B0_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    Matrix.toEuclideanLin M (B0 j) = M 0 j • ket0 + M 1 j • ket1 := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, B0_def]
  change Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis M
      ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j) = M 0 j • ket0 + M 1 j • ket1
  rw [Matrix.toLin_self, Fin.sum_univ_two]; rfl
private lemma toEuclideanLin_ket0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.toEuclideanLin M ket0 = M 0 0 • ket0 + M 1 0 • ket1 := by
  nth_rw 1 [ket0_def]; exact toEuclideanLin_B0_apply M 0
private lemma toEuclideanLin_ket1 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.toEuclideanLin M ket1 = M 0 1 • ket0 + M 1 1 • ket1 := by
  nth_rw 1 [ket1_def]; exact toEuclideanLin_B0_apply M 1
private lemma toEuclideanLin_B1_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    Matrix.toEuclideanLin M (B1 j) =
      M 0 j • B1 0 + M 1 j • B1 1 + M 2 j • B1 2 + M 3 j • B1 3 := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, B1_def]
  change Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis M
      ((EuclideanSpace.basisFun (Fin 4) ℂ).toBasis j) =
    M 0 j • B1 0 + M 1 j • B1 1 + M 2 j • B1 2 + M 3 j • B1 3
  rw [Matrix.toLin_self, Fin.sum_univ_four]; rfl
private lemma adjoint_toEuclideanLin_of_conjTranspose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.conjTranspose = M) :
    LinearMap.adjoint (Matrix.toEuclideanLin M) = Matrix.toEuclideanLin M := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM]
private lemma mem_unitary_of_selfAdjoint_involution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E}
    (h_adj : LinearMap.adjoint A = A) (h_inv : A ∘ₗ A = LinearMap.id) :
    A ∈ unitary (E →ₗ[ℂ] E) := by
  rw [Unitary.mem_iff, LinearMap.star_eq_adjoint, h_adj]; exact ⟨h_inv, h_inv⟩
private lemma trace_toEuclideanLin_fin4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.trace ℂ TwoQubit (Matrix.toEuclideanLin M) = M 0 0 + M 1 1 + M 2 2 + M 3 3 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ B1.toBasis, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← B1_def, LinearMap.toMatrix_toLin, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply]

/-- Single-qubit Pauli-$X$ gate on `Qubit`, reusing `QuantumInformation.pauliXMat`. -/
noncomputable def pauliX : Qubit →ₗ[ℂ] Qubit :=
  Matrix.toEuclideanLin (QuantumInformation.pauliXMat.map Complex.ofReal)
/-- Single-qubit Pauli-$Z$ gate/observable on `Qubit`, reusing `QuantumInformation.pauliZMat`. -/
noncomputable def pauliZ : Qubit →ₗ[ℂ] Qubit :=
  Matrix.toEuclideanLin (QuantumInformation.pauliZMat.map Complex.ofReal)
lemma pauliX_def :
    pauliX = Matrix.toEuclideanLin (QuantumInformation.pauliXMat.map Complex.ofReal) := by rfl
lemma pauliZ_def :
    pauliZ = Matrix.toEuclideanLin (QuantumInformation.pauliZMat.map Complex.ofReal) := by rfl

/-- Single-qubit $2 \times 2$ Hadamard matrix. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1
/-- Single-qubit Hadamard gate $H$ on `Qubit`. -/
noncomputable def hadamardGate : Qubit →ₗ[ℂ] Qubit := Matrix.toEuclideanLin hadamardMat
lemma hadamardMat_def : hadamardMat =
    Matrix.of fun i j ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := by rfl
@[simp] lemma hadamardMat_apply (i j : Fin 2) :
    hadamardMat i j = ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := by rfl
lemma hadamardGate_def : hadamardGate = Matrix.toEuclideanLin hadamardMat := by rfl

/-- Rank-1 computational-basis projector $|0\rangle\langle 0|$ on `Qubit`. -/
noncomputable def proj0 : Qubit →ₗ[ℂ] Qubit :=
  Matrix.toEuclideanLin (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0)
/-- Rank-1 computational-basis projector $|1\rangle\langle 1|$ on `Qubit`. -/
noncomputable def proj1 : Qubit →ₗ[ℂ] Qubit :=
  Matrix.toEuclideanLin (Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0)

/-- Single-qubit Hermitian unitary operator $|-\rangle\langle 0| - |+\rangle\langle 1|$. -/
noncomputable def singleQubitK : Qubit →ₗ[ℂ] Qubit where
  toFun ψ := ⟪ket0, ψ⟫_ℂ • ketMinus - ⟪ket1, ψ⟫_ℂ • ketPlus
  map_add' x y := by simp only [inner_add_right, add_smul]; abel
  map_smul' c x := by simp only [inner_smul_right, mul_smul, RingHom.id_apply, smul_sub]
lemma singleQubitK_apply (ψ : Qubit) :
    singleQubitK ψ = ⟪ket0, ψ⟫_ℂ • ketMinus - ⟪ket1, ψ⟫_ℂ • ketPlus := by rfl

@[simp] theorem pauliX_ket0 : pauliX ket0 = ket1 := by rw [pauliX_def, toEuclideanLin_ket0]; simp
@[simp] theorem pauliX_ket1 : pauliX ket1 = ket0 := by rw [pauliX_def, toEuclideanLin_ket1]; simp
@[simp] theorem pauliX_comp_pauliX : pauliX ∘ₗ pauliX = LinearMap.id :=
  qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem adjoint_pauliX : LinearMap.adjoint pauliX = pauliX := by
  rw [pauliX_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliX_mem_unitary : pauliX ∈ unitary (Qubit →ₗ[ℂ] Qubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_pauliX pauliX_comp_pauliX

@[simp] theorem pauliZ_ket0 : pauliZ ket0 = ket0 := by rw [pauliZ_def, toEuclideanLin_ket0]; simp
@[simp] theorem pauliZ_ket1 : pauliZ ket1 = -ket1 := by rw [pauliZ_def, toEuclideanLin_ket1]; simp
@[simp] theorem pauliZ_comp_pauliZ : pauliZ ∘ₗ pauliZ = LinearMap.id :=
  qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem adjoint_pauliZ : LinearMap.adjoint pauliZ = pauliZ := by
  rw [pauliZ_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mem_unitary : pauliZ ∈ unitary (Qubit →ₗ[ℂ] Qubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_pauliZ pauliZ_comp_pauliZ

@[simp] theorem proj0_ket0 : proj0 ket0 = ket0 := by rw [proj0, toEuclideanLin_ket0]; simp
@[simp] theorem proj0_ket1 : proj0 ket1 = 0 := by rw [proj0, toEuclideanLin_ket1]; simp
@[simp] theorem proj1_ket0 : proj1 ket0 = 0 := by rw [proj1, toEuclideanLin_ket0]; simp
@[simp] theorem proj1_ket1 : proj1 ket1 = ket1 := by rw [proj1, toEuclideanLin_ket1]; simp
@[simp] theorem proj0_comp_proj0 : proj0 ∘ₗ proj0 = proj0 := qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem proj1_comp_proj1 : proj1 ∘ₗ proj1 = proj1 := qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem proj0_comp_proj1 : proj0 ∘ₗ proj1 = 0 := qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem proj1_comp_proj0 : proj1 ∘ₗ proj0 = 0 := qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem adjoint_proj0 : LinearMap.adjoint proj0 = proj0 := by
  rw [proj0]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem adjoint_proj1 : LinearMap.adjoint proj1 = proj1 := by
  rw [proj1]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spectral decomposition $Z = |0\rangle\langle 0| - |1\rangle\langle 1|$ on `Qubit`. -/
theorem pauliZ_eq_proj0_sub_proj1 : pauliZ = proj0 - proj1 :=
  qubit_linearMap_ext (by simp) (by simp)
/-- Completeness relation $|0\rangle\langle 0| + |1\rangle\langle 1| = I$ on `Qubit`. -/
@[simp] theorem proj0_add_proj1 : proj0 + proj1 = LinearMap.id :=
  qubit_linearMap_ext (by simp) (by simp)

@[simp] theorem hadamardGate_ket0 : hadamardGate ket0 = ketPlus := by
  rw [hadamardGate_def, toEuclideanLin_ket0, ketPlus_def, smul_add]; simp
@[simp] theorem hadamardGate_ket1 : hadamardGate ket1 = ketMinus := by
  rw [hadamardGate_def, toEuclideanLin_ket1, ketMinus_def, smul_sub]; simp [sub_eq_add_neg]
@[simp] theorem hadamardGate_ketPlus : hadamardGate ketPlus = ket0 := by
  rw [ketPlus_def, map_smul, map_add, hadamardGate_ket0, hadamardGate_ket1, ketPlus_def,
    ketMinus_def, ← smul_add, smul_smul, inv_sqrt_two_mul_self]
  ext i; fin_cases i <;> simp; norm_num
@[simp] theorem hadamardGate_ketMinus : hadamardGate ketMinus = ket1 := by
  rw [ketMinus_def, map_smul, map_sub, hadamardGate_ket0, hadamardGate_ket1, ketPlus_def,
    ketMinus_def, ← smul_sub, smul_smul, inv_sqrt_two_mul_self]
  ext i; fin_cases i <;> simp; ring
@[simp] theorem hadamardGate_comp_hadamardGate : hadamardGate ∘ₗ hadamardGate = LinearMap.id :=
  qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem adjoint_hadamardGate : LinearMap.adjoint hadamardGate = hadamardGate := by
  rw [hadamardGate_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem hadamardGate_mem_unitary : hadamardGate ∈ unitary (Qubit →ₗ[ℂ] Qubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_hadamardGate hadamardGate_comp_hadamardGate

@[simp] theorem singleQubitK_ket0 : singleQubitK ket0 = ketMinus := by simp [singleQubitK_apply]
@[simp] theorem singleQubitK_ket1 : singleQubitK ket1 = -ketPlus := by simp [singleQubitK_apply]
@[simp] theorem singleQubitK_ketMinus : singleQubitK ketMinus = ket0 := by
  rw [singleQubitK_apply, inner_ket0_ketMinus, inner_ket1_ketMinus, ketMinus_def, ketPlus_def,
    neg_smul, sub_neg_eq_add, smul_smul, smul_smul, inv_sqrt_two_mul_self, ← smul_add]
  ext i; fin_cases i <;> simp; norm_num
@[simp] theorem singleQubitK_ketPlus : singleQubitK ketPlus = -ket1 := by
  rw [singleQubitK_apply, inner_ket0_ketPlus, inner_ket1_ketPlus, ketMinus_def, ketPlus_def,
    smul_smul, smul_smul, inv_sqrt_two_mul_self, ← smul_sub]
  ext i; fin_cases i <;> simp; ring
@[simp] theorem singleQubitK_comp_singleQubitK : singleQubitK ∘ₗ singleQubitK = LinearMap.id :=
  qubit_linearMap_ext (by simp) (by simp)
@[simp] theorem adjoint_singleQubitK : LinearMap.adjoint singleQubitK = singleQubitK := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; intro x y
  rw [qubit_eq_ket0_ket1 x, qubit_eq_ket0_ket1 y]
  simp only [map_add, map_smul, singleQubitK_ket0, singleQubitK_ket1, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
    ketMinus_def, ketPlus_def, inner_sub_left, inner_sub_right]
  simp only [inner_ket0_self, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_self,
    Complex.conj_ofReal]; ring
theorem singleQubitK_mem_unitary : singleQubitK ∈ unitary (Qubit →ₗ[ℂ] Qubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_singleQubitK singleQubitK_comp_singleQubitK

/-- Computational-basis index permutation swapping `2` and `3` (`|10⟩ ↔ |11⟩`) for `CX`. -/
def cxPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3
lemma cxPerm_def : cxPerm = Equiv.swap 2 3 := by rfl
@[simp] lemma cxPerm_zero : cxPerm 0 = 0 := by decide
@[simp] lemma cxPerm_one : cxPerm 1 = 1 := by decide
@[simp] lemma cxPerm_two : cxPerm 2 = 3 := by decide
@[simp] lemma cxPerm_three : cxPerm 3 = 2 := by decide
@[simp] lemma cxPerm_symm : cxPerm.symm = cxPerm := by ext i; fin_cases i <;> decide
@[simp] lemma cxPerm_cxPerm (i : Fin 4) : cxPerm (cxPerm i) = i := by fin_cases i <;> decide

/-- Controlled-NOT $4 \times 4$ permutation matrix relative to $\bm{B}_1$. -/
def cxMatrix : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if cxPerm j = i then 1 else 0
lemma cxMatrix_def : cxMatrix = Matrix.of fun i j ↦ if cxPerm j = i then 1 else 0 := by rfl
@[simp] lemma cxMatrix_apply (i j : Fin 4) : cxMatrix i j = if cxPerm j = i then 1 else 0 := by rfl
/-- Controlled-NOT operator $CX$ on `TwoQubit`. -/
noncomputable def cxGate : TwoQubit →ₗ[ℂ] TwoQubit := Matrix.toEuclideanLin cxMatrix
lemma cxGate_def : cxGate = Matrix.toEuclideanLin cxMatrix := by rfl

/-- Controlled-$Z$ $4 \times 4$ matrix relative to $\bm{B}_1$. -/
def czMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 3 then -1 else 1) else 0
lemma czMatrix_def :
    czMatrix = Matrix.of fun i j ↦ if i = j then (if i = 3 then -1 else 1) else 0 := by rfl
@[simp] lemma czMatrix_apply (i j : Fin 4) :
    czMatrix i j = if i = j then (if i = 3 then -1 else 1) else 0 := by rfl
/-- Controlled-$Z$ operator $CZ$ on `TwoQubit`. -/
noncomputable def czGate : TwoQubit →ₗ[ℂ] TwoQubit := Matrix.toEuclideanLin czMatrix
lemma czGate_def : czGate = Matrix.toEuclideanLin czMatrix := by rfl

private def matrixSEntry (i j : Fin 4) : ℂ :=
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then -1
  else 0

/-- The $4 \times 4$ Hermitian unitary signed-Bell matrix $S$. -/
noncomputable def matrixS : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of matrixSEntry
lemma matrixS_apply (i j : Fin 4) :
    matrixS i j = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
       else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
           (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then -1
       else 0) := by rfl

/-- Two-qubit Hermitian unitary observable and change-of-basis operator $S$ on `TwoQubit`. -/
noncomputable def observableS : TwoQubit →ₗ[ℂ] TwoQubit := Matrix.toEuclideanLin matrixS
lemma observableS_def : observableS = Matrix.toEuclideanLin matrixS := by rfl

theorem cxGate_B1 (i : Fin 4) : cxGate (B1 i) = B1 (cxPerm i) := by
  fin_cases i <;> (rw [cxGate_def, toEuclideanLin_B1_apply]; simp)
@[simp] theorem cxGate_B1_zero : cxGate (B1 0) = B1 0 := by simp [cxGate_B1]
@[simp] theorem cxGate_B1_one : cxGate (B1 1) = B1 1 := by simp [cxGate_B1]
@[simp] theorem cxGate_B1_two : cxGate (B1 2) = B1 3 := by simp [cxGate_B1]
@[simp] theorem cxGate_B1_three : cxGate (B1 3) = B1 2 := by simp [cxGate_B1]
@[simp] theorem adjoint_cxGate : LinearMap.adjoint cxGate = cxGate := by
  rw [cxGate_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem cxGate_comp_cxGate : cxGate ∘ₗ cxGate = LinearMap.id :=
  twoQubit_linearMap_ext (by simp) (by simp) (by simp) (by simp)
@[simp] lemma cxGate_cxGate (v : TwoQubit) : cxGate (cxGate v) = v :=
  LinearMap.congr_fun cxGate_comp_cxGate v
theorem cxGate_mem_unitary : cxGate ∈ unitary (TwoQubit →ₗ[ℂ] TwoQubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_cxGate cxGate_comp_cxGate
@[simp] theorem trace_cxGate : LinearMap.trace ℂ TwoQubit cxGate = 2 := by
  rw [cxGate_def, trace_toEuclideanLin_fin4]; norm_num

theorem czGate_B1 (i : Fin 4) : czGate (B1 i) = (if i = 3 then (-1 : ℂ) else 1) • B1 i := by
  fin_cases i <;> (rw [czGate_def, toEuclideanLin_B1_apply]; simp)
@[simp] theorem czGate_B1_zero : czGate (B1 0) = B1 0 := by simp [czGate_B1]
@[simp] theorem czGate_B1_one : czGate (B1 1) = B1 1 := by simp [czGate_B1]
@[simp] theorem czGate_B1_two : czGate (B1 2) = B1 2 := by simp [czGate_B1]
@[simp] theorem czGate_B1_three : czGate (B1 3) = -B1 3 := by simp [czGate_B1]
@[simp] theorem adjoint_czGate : LinearMap.adjoint czGate = czGate := by
  rw [czGate_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem czGate_comp_czGate : czGate ∘ₗ czGate = LinearMap.id :=
  twoQubit_linearMap_ext (by simp) (by simp) (by simp) (by simp)
@[simp] lemma czGate_czGate (v : TwoQubit) : czGate (czGate v) = v :=
  LinearMap.congr_fun czGate_comp_czGate v
theorem czGate_mem_unitary : czGate ∈ unitary (TwoQubit →ₗ[ℂ] TwoQubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_czGate czGate_comp_czGate
@[simp] theorem trace_czGate : LinearMap.trace ℂ TwoQubit czGate = 2 := by
  rw [czGate_def, trace_toEuclideanLin_fin4]; norm_num

theorem observableS_B1_zero :
    observableS (B1 0) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (B1 0 - B1 3) := by
  rw [observableS_def, toEuclideanLin_B1_apply, smul_sub]; simp [matrixS_apply, sub_eq_add_neg]
theorem observableS_B1_one :
    observableS (B1 1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (B1 1 - B1 2) := by
  rw [observableS_def, toEuclideanLin_B1_apply, smul_sub]; simp [matrixS_apply, sub_eq_add_neg]
theorem observableS_B1_two :
    observableS (B1 2) = -(((1 / Real.sqrt 2 : ℝ) : ℂ) • (B1 1 + B1 2)) := by
  rw [observableS_def, toEuclideanLin_B1_apply, smul_add, neg_add]; simp [matrixS_apply]
theorem observableS_B1_three :
    observableS (B1 3) = -(((1 / Real.sqrt 2 : ℝ) : ℂ) • (B1 0 + B1 3)) := by
  rw [observableS_def, toEuclideanLin_B1_apply, smul_add, neg_add]; simp [matrixS_apply]

@[simp] theorem adjoint_observableS : LinearMap.adjoint observableS = observableS := by
  rw [observableS_def]; apply adjoint_toEuclideanLin_of_conjTranspose_eq
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixS_apply]

@[simp] theorem observableS_comp_observableS : observableS ∘ₗ observableS = LinearMap.id := by
  refine twoQubit_linearMap_ext ?_ ?_ ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.id_apply, observableS_B1_zero, map_smul, map_sub,
      observableS_B1_zero, observableS_B1_three, sub_neg_eq_add, ← smul_add, smul_smul,
      inv_sqrt_two_mul_self]; ext i; fin_cases i <;> simp; norm_num
  · rw [LinearMap.comp_apply, LinearMap.id_apply, observableS_B1_one, map_smul, map_sub,
      observableS_B1_one, observableS_B1_two, sub_neg_eq_add, ← smul_add, smul_smul,
      inv_sqrt_two_mul_self]; ext i; fin_cases i <;> simp; norm_num
  · rw [LinearMap.comp_apply, LinearMap.id_apply, observableS_B1_two, map_neg, map_smul, map_add,
      observableS_B1_one, observableS_B1_two, smul_add, smul_smul, smul_neg, smul_smul,
      inv_sqrt_two_mul_self]; ext i; fin_cases i <;> simp; ring
  · rw [LinearMap.comp_apply, LinearMap.id_apply, observableS_B1_three, map_neg, map_smul,
      map_add, observableS_B1_zero, observableS_B1_three, smul_add, smul_smul, smul_neg,
      smul_smul, inv_sqrt_two_mul_self]; ext i; fin_cases i <;> simp; ring

@[simp] lemma observableS_observableS (v : TwoQubit) : observableS (observableS v) = v :=
  LinearMap.congr_fun observableS_comp_observableS v
theorem observableS_mem_unitary : observableS ∈ unitary (TwoQubit →ₗ[ℂ] TwoQubit) :=
  mem_unitary_of_selfAdjoint_involution adjoint_observableS observableS_comp_observableS
@[simp] theorem trace_observableS : LinearMap.trace ℂ TwoQubit observableS = 0 := by
  rw [observableS_def, trace_toEuclideanLin_fin4]; simp [matrixS_apply]

/-! ### 3. Ordered Bases `B2`, `B3`, Tensor Product Operators `t1`, `t2`, `t3`, and Example 2.1 -/

/-- Reordered orthonormal basis $\bm{B}_2$ of `TwoQubit` obtained from $\bm{B}_1$ via $CX$
(``, lines 249–278). -/
noncomputable def B2 : OrthonormalBasis (Fin 4) ℂ TwoQubit := B1.reindex cxPerm
lemma B2_def : B2 = B1.reindex cxPerm := by rfl
@[simp] theorem B2_zero : B2 0 = B1 0 := by simp [B2_def, OrthonormalBasis.reindex_apply]
@[simp] theorem B2_one : B2 1 = B1 1 := by simp [B2_def, OrthonormalBasis.reindex_apply]
@[simp] theorem B2_two : B2 2 = B1 3 := by simp [B2_def, OrthonormalBasis.reindex_apply]
@[simp] theorem B2_three : B2 3 = B1 2 := by simp [B2_def, OrthonormalBasis.reindex_apply]
theorem B2_eq_cxGate_B1 (i : Fin 4) : B2 i = cxGate (B1 i) := by fin_cases i <;> simp

/-- Matrix representation of $CX$ relative to $\bm{B}_1$ (``, line 281). -/
theorem toMatrix_B1_cxGate : LinearMap.toMatrix B1.toBasis B1.toBasis cxGate = cxMatrix := by
  rw [cxGate_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← B1_def, LinearMap.toMatrix_toLin]

/-- Matrix representation of $CX$ relative to $\bm{B}_2$ (``, line 288). -/
theorem toMatrix_B2_cxGate : LinearMap.toMatrix B2.toBasis B2.toBasis cxGate = cxMatrix := by
  ext i j
  rw [LinearMap.toMatrix_apply, B2_def, OrthonormalBasis.reindex_toBasis,
    Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, cxPerm_symm]
  have hB : (B1.toBasis : Fin 4 → TwoQubit) = B1 := rfl
  rw [hB, cxGate_B1, cxPerm_cxPerm, ← hB, Module.Basis.repr_self, Finsupp.single_apply,
    cxMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Standard Hilbert-space tensor product operator $\otimes_1 : \mathbb{C}^2 \times \mathbb{C}^2
\to \mathbb{C}^4$ sending $(\bm{B}_0(i), \bm{B}_0(j))$ to $\bm{B}_1(2 i + j)$ (Example 2.1). -/
noncomputable def t1 : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit :=
  B0.toBasis.constr ℂ fun i ↦ B0.toBasis.constr ℂ fun j ↦ B1 (fin2ProdLexOrderIso (toLex (i, j)))

theorem t1_B0 (i j : Fin 2) :
    t1 (B0 i) (B0 j) = B1 (fin2ProdLexOrderIso (toLex (i, j))) := by
  have hi : B0 i = B0.toBasis i := rfl; have hj : B0 j = B0.toBasis j := rfl
  rw [hi, hj]; simp [t1]

@[simp] theorem t1_ket0_ket0 : t1 ket0 ket0 = B1 0 := by simpa [ket0_def] using t1_B0 0 0
@[simp] theorem t1_ket0_ket1 : t1 ket0 ket1 = B1 1 := by simpa [ket0_def, ket1_def] using t1_B0 0 1
@[simp] theorem t1_ket1_ket0 : t1 ket1 ket0 = B1 2 := by simpa [ket0_def, ket1_def] using t1_B0 1 0
@[simp] theorem t1_ket1_ket1 : t1 ket1 ket1 = B1 3 := by simpa [ket1_def] using t1_B0 1 1

private lemma t1_apply_eq_B1_sum (x y : Qubit) :
    t1 x y = (x.ofLp 0 * y.ofLp 0) • B1 0 + (x.ofLp 0 * y.ofLp 1) • B1 1 +
      (x.ofLp 1 * y.ofLp 0) • B1 2 + (x.ofLp 1 * y.ofLp 1) • B1 3 := by
  conv_lhs => rw [qubit_eq_ket0_ket1 x, qubit_eq_ket0_ket1 y]
  ext k; fin_cases k <;> simp [mul_comm]

@[simp] lemma t1_ofLp_zero (x y : Qubit) : (t1 x y).ofLp 0 = x.ofLp 0 * y.ofLp 0 := by
  rw [t1_apply_eq_B1_sum]; simp
@[simp] lemma t1_ofLp_one (x y : Qubit) : (t1 x y).ofLp 1 = x.ofLp 0 * y.ofLp 1 := by
  rw [t1_apply_eq_B1_sum]; simp
@[simp] lemma t1_ofLp_two (x y : Qubit) : (t1 x y).ofLp 2 = x.ofLp 1 * y.ofLp 0 := by
  rw [t1_apply_eq_B1_sum]; simp
@[simp] lemma t1_ofLp_three (x y : Qubit) : (t1 x y).ofLp 3 = x.ofLp 1 * y.ofLp 1 := by
  rw [t1_apply_eq_B1_sum]; simp

/-- `t1` is a Hilbert-space tensor product operator of type `Qubit × Qubit → TwoQubit`. -/
theorem isHilbertTensorProductOp_t1 : IsHilbertTensorProductOp t1 := by
  let bTP : OrthonormalBasis (Fin 4) ℂ (Qubit ⊗[ℂ] Qubit) :=
    (B0.tensorProduct B0).reindex (toLex.trans fin2ProdLexOrderIso.toEquiv)
  let e : (Qubit ⊗[ℂ] Qubit) ≃ₗᵢ[ℂ] TwoQubit := bTP.equiv B1 (Equiv.refl (Fin 4))
  have hb (i j : Fin 2) : B0 i ⊗ₜ[ℂ] B0 j = bTP (fin2ProdLexOrderIso (toLex (i, j))) := by
    simp [bTP, OrthonormalBasis.reindex_apply]
  refine isHilbertTensorProductOp_iff_exists_linearIsometryEquiv.mpr ⟨e, ?_⟩
  have h_eq : t1 = (TensorProduct.mk ℂ Qubit Qubit).compr₂ e.toLinearEquiv.toLinearMap := by
    refine qubit_linearMap_ext (qubit_linearMap_ext ?_ ?_) (qubit_linearMap_ext ?_ ?_)
    all_goals simp [ket0_def, ket1_def, hb, t1_B0, e]
  intro x y; simpa using LinearMap.congr_fun (LinearMap.congr_fun h_eq x) y

/-- Second Hilbert-space tensor product operator $\otimes_2 = CX \circ \otimes_1$ (Example 2.1). -/
noncomputable def t2 : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit := t1.compr₂ cxGate
lemma t2_def : t2 = t1.compr₂ cxGate := by rfl
theorem t2_apply (x y : Qubit) : t2 x y = cxGate (t1 x y) := by rfl
theorem t1_eq_cxGate_t2 (x y : Qubit) : t1 x y = cxGate (t2 x y) := by rw [t2_apply, cxGate_cxGate]
theorem t2_B0 (i j : Fin 2) :
    t2 (B0 i) (B0 j) = B2 (fin2ProdLexOrderIso (toLex (i, j))) := by
  rw [t2_apply, t1_B0, B2_eq_cxGate_B1]
@[simp] theorem t2_ket0_ket0 : t2 ket0 ket0 = B1 0 := by simp [t2_apply]
@[simp] theorem t2_ket0_ket1 : t2 ket0 ket1 = B1 1 := by simp [t2_apply]
@[simp] theorem t2_ket1_ket0 : t2 ket1 ket0 = B1 3 := by simp [t2_apply]
@[simp] theorem t2_ket1_ket1 : t2 ket1 ket1 = B1 2 := by simp [t2_apply]

/-- `t2` is a Hilbert-space tensor product operator of type `Qubit × Qubit → TwoQubit`. -/
theorem isHilbertTensorProductOp_t2 : IsHilbertTensorProductOp t2 := by
  have h : (isometryEquivOfUnitary ⟨cxGate, cxGate_mem_unitary⟩).toLinearEquiv.toLinearMap =
      cxGate := toLinearMap_isometryEquivOfUnitary ⟨cxGate, cxGate_mem_unitary⟩
  simpa [t2_def, h] using isHilbertTensorProductOp_t1.comp_linearIsometryEquiv
    (isometryEquivOfUnitary ⟨cxGate, cxGate_mem_unitary⟩)

/-- Bell state $|\beta_{00}\rangle_t = \frac{1}{\sqrt{2}}(|0\rangle \otimes_t |0\rangle +
|1\rangle \otimes_t |1\rangle)$. -/
noncomputable def bell00 (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) : TwoQubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket0 + t ket1 ket1)
/-- Bell state $|\beta_{01}\rangle_t = \frac{1}{\sqrt{2}}(|0\rangle \otimes_t |1\rangle +
|1\rangle \otimes_t |0\rangle)$. -/
noncomputable def bell01 (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) : TwoQubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket1 + t ket1 ket0)
/-- Bell state $|\beta_{10}\rangle_t = \frac{1}{\sqrt{2}}(|0\rangle \otimes_t |0\rangle -
|1\rangle \otimes_t |1\rangle)$. -/
noncomputable def bell10 (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) : TwoQubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket0 - t ket1 ket1)
/-- Bell state $|\beta_{11}\rangle_t = \frac{1}{\sqrt{2}}(|0\rangle \otimes_t |1\rangle -
|1\rangle \otimes_t |0\rangle)$. -/
noncomputable def bell11 (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) : TwoQubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket1 - t ket1 ket0)
lemma bell00_apply (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) :
    bell00 t = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket0 + t ket1 ket1) := by rfl
lemma bell01_apply (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) :
    bell01 t = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket1 + t ket1 ket0) := by rfl
lemma bell10_apply (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) :
    bell10 t = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket0 - t ket1 ket1) := by rfl
lemma bell11_apply (t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit) :
    bell11 t = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t ket0 ket1 - t ket1 ket0) := by rfl

theorem norm_bell00 {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit} (ht : IsHilbertTensorProductOp t) :
    ‖bell00 t‖ = 1 := by
  have h_inner : ⟪bell00 t, bell00 t⟫_ℂ = 1 := by
    rw [bell00_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
      inner_add_right, inner_add_right]
    simp only [ht.inner_tmul, inner_ket0_self, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_self,
      mul_one, mul_zero, add_zero, zero_add]; exact inv_sqrt_two_mul_two
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner]; simp

theorem bell00_ne_zero {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit} (ht : IsHilbertTensorProductOp t) :
    bell00 t ≠ 0 := by
  intro h0; have hn := norm_bell00 ht; rw [h0, norm_zero] at hn; norm_num at hn

/-- Third Hilbert-space tensor product operator $\otimes_3 = S \circ \otimes_1$ (Section 4.2). -/
noncomputable def t3 : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit := t1.compr₂ observableS
lemma t3_def : t3 = t1.compr₂ observableS := by rfl
theorem t3_apply (x y : Qubit) : t3 x y = observableS (t1 x y) := by rfl
theorem t1_eq_observableS_t3 (x y : Qubit) : t1 x y = observableS (t3 x y) := by
  rw [t3_apply, observableS_observableS]
/-- `t3` is a Hilbert-space tensor product operator of type `Qubit × Qubit → TwoQubit`. -/
theorem isHilbertTensorProductOp_t3 : IsHilbertTensorProductOp t3 := by
  have h : (isometryEquivOfUnitary ⟨observableS, observableS_mem_unitary⟩).toLinearEquiv.toLinearMap
      = observableS := toLinearMap_isometryEquivOfUnitary ⟨observableS, observableS_mem_unitary⟩
  simpa [t3_def, h] using isHilbertTensorProductOp_t1.comp_linearIsometryEquiv
    (isometryEquivOfUnitary ⟨observableS, observableS_mem_unitary⟩)

/-- Signed Bell orthonormal basis $\bm{B}_3$ of `TwoQubit` (Section 4.2, lines 1237–1300). -/
noncomputable def B3 : OrthonormalBasis (Fin 4) ℂ TwoQubit :=
  B1.map (isometryEquivOfUnitary ⟨observableS, observableS_mem_unitary⟩)
theorem B3_apply_eq_observableS_B1 (k : Fin 4) : B3 k = observableS (B1 k) := by simp [B3]
theorem t3_B0 (i j : Fin 2) :
    t3 (B0 i) (B0 j) = B3 (fin2ProdLexOrderIso (toLex (i, j))) := by
  rw [t3_apply, t1_B0, B3_apply_eq_observableS_B1]
@[simp] theorem t3_ket0_ket0 : t3 ket0 ket0 = B3 0 := by simpa [ket0_def] using t3_B0 0 0
@[simp] theorem t3_ket0_ket1 : t3 ket0 ket1 = B3 1 := by simpa [ket0_def, ket1_def] using t3_B0 0 1
@[simp] theorem t3_ket1_ket0 : t3 ket1 ket0 = B3 2 := by simpa [ket0_def, ket1_def] using t3_B0 1 0
@[simp] theorem t3_ket1_ket1 : t3 ket1 ket1 = B3 3 := by simpa [ket1_def] using t3_B0 1 1
theorem B3_zero_eq_bell10_t1 : B3 0 = bell10 t1 := by
  rw [B3_apply_eq_observableS_B1, observableS_B1_zero, bell10_apply, t1_ket0_ket0, t1_ket1_ket1]
theorem B3_one_eq_bell11_t1 : B3 1 = bell11 t1 := by
  rw [B3_apply_eq_observableS_B1, observableS_B1_one, bell11_apply, t1_ket0_ket1, t1_ket1_ket0]
theorem B3_two_eq_neg_bell01_t1 : B3 2 = -bell01 t1 := by
  rw [B3_apply_eq_observableS_B1, observableS_B1_two, bell01_apply, t1_ket0_ket1, t1_ket1_ket0]
theorem B3_three_eq_neg_bell00_t1 : B3 3 = -bell00 t1 := by
  rw [B3_apply_eq_observableS_B1, observableS_B1_three, bell00_apply, t1_ket0_ket0, t1_ket1_ket1]

/-- Section 4.2 (``, line 1271): `matrixS` is the change-of-basis matrix
representing the identity on `TwoQubit` from input basis $\bm{B}_3$ to output basis $\bm{B}_1$. -/
theorem toMatrix_B3_B1_id : LinearMap.toMatrix B3.toBasis B1.toBasis LinearMap.id = matrixS := by
  have h_eq : LinearMap.toMatrix B3.toBasis B1.toBasis LinearMap.id =
      LinearMap.toMatrix B1.toBasis B1.toBasis observableS := by
    ext i j; rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.id_apply]
    change B1.toBasis.repr (B3 j) i = B1.toBasis.repr (observableS (B1 j)) i
    rw [B3_apply_eq_observableS_B1]
  rw [h_eq, observableS_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← B1_def,
    LinearMap.toMatrix_toLin]

/-! ### 4. Example 2.1: Tensor Product Operator-Dependent Entanglement (``) -/

/-- Example 2.1 (line 224): $|\beta_{00}\rangle_{\otimes_1} \neq |\beta_{00}\rangle_{\otimes_2}$. -/
theorem bell00_t1_ne_bell00_t2 : bell00 t1 ≠ bell00 t2 := by
  intro h; have h2 := congr_arg (fun v : TwoQubit ↦ v.ofLp 2) h
  simp only [bell00_apply, t1_ket0_ket0, t1_ket1_ket1, t2_ket0_ket0, t2_ket1_ket1,
    PiLp.smul_apply, PiLp.add_apply, B1_ofLp] at h2
  have h2' : (0 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simpa using h2
  exact inv_sqrt_two_ne_zero h2'.symm

/-- Example 2.1 (``, line 307):
$|\beta_{00}\rangle_{\otimes_1} = CX(|\beta_{00}\rangle_{\otimes_2})$. -/
theorem bell00_t1_eq_cxGate_bell00_t2 : bell00 t1 = cxGate (bell00 t2) := by simp [bell00_apply]
/-- Example 2.1 (``, line 307):
$|\beta_{00}\rangle_{\otimes_1} = |+\rangle \otimes_2 |0\rangle$. -/
theorem bell00_t1_eq_t2_ketPlus_ket0 : bell00 t1 = t2 ketPlus ket0 := by
  simp [bell00_apply, ketPlus_def]
/-- Example 2.1 (``, line 309):
$|\beta_{00}\rangle_{\otimes_2} = CX(|\beta_{00}\rangle_{\otimes_1})$. -/
theorem bell00_t2_eq_cxGate_bell00_t1 : bell00 t2 = cxGate (bell00 t1) := by simp [bell00_apply]
/-- Example 2.1 (``, line 309):
$|\beta_{00}\rangle_{\otimes_2} = |+\rangle \otimes_1 |0\rangle$. -/
theorem bell00_t2_eq_t1_ketPlus_ket0 : bell00 t2 = t1 ketPlus ket0 := by
  simp [bell00_apply, ketPlus_def]
/-- Example 2.1 (lines 315–317): $|\beta_{00}\rangle_{\otimes_1}$ is $\otimes_2$-separable. -/
theorem isSeparableState_t2_bell00_t1 : IsSeparableState t2 (bell00 t1) := by
  rw [bell00_t1_eq_t2_ketPlus_ket0]; exact isSeparableState_tmul t2 ketPlus ket0
/-- Example 2.1 (lines 315–317): $|\beta_{00}\rangle_{\otimes_2}$ is $\otimes_1$-separable. -/
theorem isSeparableState_t1_bell00_t2 : IsSeparableState t1 (bell00 t2) := by
  rw [bell00_t2_eq_t1_ketPlus_ket0]; exact isSeparableState_tmul t1 ketPlus ket0

/-- Example 2.1: $|\beta_{00}\rangle_{\otimes_1}$ is entangled with respect to $\otimes_1$. -/
theorem isEntangledState_t1_bell00_t1 : IsEntangledState t1 (bell00 t1) := by
  rw [isEntangledState_iff]; refine ⟨bell00_ne_zero isHilbertTensorProductOp_t1, ?_⟩
  rw [isSeparableState_iff]; rintro ⟨x, y, hxy⟩
  have h0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) = x.ofLp 0 * y.ofLp 0 := by
    simpa [bell00_apply] using congr_arg (fun v : TwoQubit ↦ v.ofLp 0) hxy
  have h1 : (0 : ℂ) = x.ofLp 0 * y.ofLp 1 := by
    simpa [bell00_apply] using congr_arg (fun v : TwoQubit ↦ v.ofLp 1) hxy
  have h2 : (0 : ℂ) = x.ofLp 1 * y.ofLp 0 := by
    simpa [bell00_apply] using congr_arg (fun v : TwoQubit ↦ v.ofLp 2) hxy
  have h3 : ((1 / Real.sqrt 2 : ℝ) : ℂ) = x.ofLp 1 * y.ofLp 1 := by
    simpa [bell00_apply] using congr_arg (fun v : TwoQubit ↦ v.ofLp 3) hxy
  have hmul : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 :=
    (congrArg₂ (· * ·) h0 h3).trans <| by
      calc (x.ofLp 0 * y.ofLp 0) * (x.ofLp 1 * y.ofLp 1)
          = (x.ofLp 0 * y.ofLp 1) * (x.ofLp 1 * y.ofLp 0) := by ring
        _ = 0 := by rw [← h1, ← h2, mul_zero]
  exact mul_ne_zero inv_sqrt_two_ne_zero inv_sqrt_two_ne_zero hmul

/-- Example 2.1: $|\beta_{00}\rangle_{\otimes_2}$ is entangled with respect to $\otimes_2$. -/
theorem isEntangledState_t2_bell00_t2 : IsEntangledState t2 (bell00 t2) := by
  rw [isEntangledState_iff]; refine ⟨bell00_ne_zero isHilbertTensorProductOp_t2, ?_⟩
  rw [isSeparableState_iff]; rintro ⟨x, y, hxy⟩
  have h1 : IsSeparableState t1 (bell00 t1) := by
    rw [isSeparableState_iff]; refine ⟨x, y, ?_⟩
    rw [bell00_t1_eq_cxGate_bell00_t2, hxy, t2_apply, cxGate_cxGate]
  exact (isEntangledState_iff.mp isEntangledState_t1_bell00_t1).2 h1

end Papers.arxiv_2106_15576
