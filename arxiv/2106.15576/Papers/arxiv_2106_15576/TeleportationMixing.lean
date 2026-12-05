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

public import Papers.arxiv_2106_15576.QubitGates
public import Papers.arxiv_2106_15576.UnitaryEquivalence
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

/-!
# Mixed-Tensor Quantum Teleportation Circuit and Auxiliary Tensor Product Operators

This module formalizes Section 4.2 of Blair, Jacinto, and Alsing (`arXiv:2106.15576v1`) under
standard Lean axioms. It constructs the three-qubit state space $\mathcal{H} = \mathbb{C}^8$
parameterized over any fixed ordered orthonormal basis $\bm{B} = \{|b_{ijk}\rangle\}$ (with
canonical specialization `B_C8`), defines the three auxiliary Hilbert-space tensor product
operators $\otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)}$,
$\otimes_{\mathsf{A}_2(\mathsf{A}_1\mathsf{B})}$, and
$\otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}$ joining $\otimes_3, \otimes_2, \otimes_1$ into
$\mathcal{H}$, coordinates $(CX)_{\bm{B}_3}$ and Alice's Pauli-$Z$ observables, derives all state
expansions for $|\varphi_1\rangle, |\varphi_2\rangle, |\varphi_3\rangle$, proves that Alice's joint
eigenprojectors form a projective measurement with uniform Born probability $1/4$, derives all four
normalized post-measurement states, and proves exact state recovery on Bob's qubit via $Z^i X^j$.

## Main declarations

* `Papers.arxiv_2106_15576.ThreeQubit`, `Papers.arxiv_2106_15576.B_C8`,
  `Papers.arxiv_2106_15576.ketB`: three-qubit state space $\mathbb{C}^8$, canonical basis, and
  binary-indexed basis vectors $|b_{ijk}\rangle$.
* `Papers.arxiv_2106_15576.tAux_B_A1A2`, `Papers.arxiv_2106_15576.tAux_A2_A1B`,
  `Papers.arxiv_2106_15576.tAux_A1_A2B`: auxiliary tensor product operators of common type
  $\mathbb{C}^4 \times \mathbb{C}^2 \to \mathbb{C}^8$, proved to satisfy `IsHilbertTensorProductOp`.
* `Papers.arxiv_2106_15576.cxGate_B3`: controlled-NOT gate coordinated to $\bm{B}_3$, its matrix
  representation, unitarity, non-localizability on `TwoQubit`, and localizability without locality
  of $(CX)_{\bm{B}_3} \otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)} I_{\mathsf{B}}$ relative to
  $\otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}$.
* `Papers.arxiv_2106_15576.phi1`, `Papers.arxiv_2106_15576.phi2`,
  `Papers.arxiv_2106_15576.phi3`: successive three-qubit teleportation circuit states and all
  nine basis/subsystem expansions.
* `Papers.arxiv_2106_15576.obsAlice1`, `Papers.arxiv_2106_15576.obsAlice2`,
  `Papers.arxiv_2106_15576.aliceJointProj`, `Papers.arxiv_2106_15576.aliceJointMeasurement`:
  Alice's coordinated Pauli-$Z$ observables, spectral decompositions, commutativity, and joint
  four-outcome projective measurement.
* `Papers.arxiv_2106_15576.teleportPostMeasurementState`, `Papers.arxiv_2106_15576.bobRecovery`,
  `Papers.arxiv_2106_15576.bobRecovery_teleportPostMeasurementState`: uniform $1/4$ Born
  probabilities, all four normalized post-measurement states, Bob's Pauli correction $Z^i X^j$,
  and concrete non-vacuity specialization on `B_C8` and `ketPlus`.

## Source correspondence

* `MultipleTensorProductOps.tex`, Section 4.2 (``, ``,
  ``, ``, lines 1117–1330): `ThreeQubit`, `B_C8`, `ketB`,
  `tAux_B_A1A2`, `tAux_A2_A1B`, `tAux_A1_A2B`, `isHilbertTensorProductOp_tAux_B_A1A2`,
  `isHilbertTensorProductOp_tAux_A2_A1B`, `isHilbertTensorProductOp_tAux_A1_A2B`, `cxGate_B3`,
  `toMatrix_B3_cxGate_B3`, `isLocalizableOp_tAux_A1_A2B_cnot3`, `not_isLocalOp_tAux_A1_A2B_cnot3`.
* `MultipleTensorProductOps.tex`, Section 4.2 (``, ``, ``,
  lines 1331–1445): `phi1`, `phi1_eq_tAux_A1_A2B`, `phi1_eq_ketB`, `phi1_eq_tAux_B_A1A2`, `phi2`,
  `phi2_eq_tAux_B_A1A2`, `phi2_eq_ketB`, `phi2_eq_tAux_A1_A2B`, `phi3`, `phi3_eq_tAux_A1_A2B`,
  `phi3_eq_ketB`, `phi3_eq_tAux_A2_A1B`.
* `MultipleTensorProductOps.tex`, Section 4.2 (``, ``, ``,
  lines 1174–1179 and 1447–1491): `obsAlice1`, `obsAlice2`, `obsAlice1_eq_opTensor_proj`,
  `obsAlice2_eq_opTensor_proj`, `aliceJointProj`, `aliceJointMeasurement`,
  `isProjectiveMeasurement_aliceJointMeasurement`, `inner_phi3_aliceJointProj`,
  `teleportPostMeasurementState`, `teleportPostMeasurementState_zero_zero`,
  `teleportPostMeasurementState_zero_one`, `teleportPostMeasurementState_one_zero`,
  `teleportPostMeasurementState_one_one`, `bobRecovery`,
  `bobRecovery_teleportPostMeasurementState`, `teleportation_ketPlus_B_C8`.
-/

public section

namespace Papers.arxiv_2106_15576

open scoped InnerProductSpace TensorProduct

/-! ### 1. Three-Qubit State Space, Ordered Basis Indexing, and Auxiliary Tensor Operators -/

/-- Canonical three-qubit state space $\mathbb{C}^8$. -/
abbrev ThreeQubit : Type := EuclideanSpace ℂ (Fin 8)

/-- Standard computational ordered orthonormal basis of `ThreeQubit`. -/
noncomputable def B_C8 : OrthonormalBasis (Fin 8) ℂ ThreeQubit :=
  EuclideanSpace.basisFun (Fin 8) ℂ
lemma B_C8_def : B_C8 = EuclideanSpace.basisFun (Fin 8) ℂ := by rfl

/-- Basis vector $|b_{ijk}\rangle$ of an ordered orthonormal basis `b` of `ThreeQubit`, indexed in
binary lexicographic order $4 i + 2 j + k$ for $i, j, k \in \{0, 1\}$. -/
noncomputable def ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) : ThreeQubit :=
  b ⟨4 * i.val + 2 * j.val + k.val, by omega⟩
lemma ketB_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    ketB b i j k = b ⟨4 * i.val + 2 * j.val + k.val, by omega⟩ := by rfl

@[simp] theorem norm_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    ‖ketB b i j k‖ = 1 := by rw [ketB_def]; exact b.orthonormal.1 _

theorem inner_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i₁ j₁ k₁ i₂ j₂ k₂ : Fin 2) :
    ⟪ketB b i₁ j₁ k₁, ketB b i₂ j₂ k₂⟫_ℂ =
      if i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ then 1 else 0 := by
  rw [ketB_def, ketB_def, orthonormal_iff_ite.mp b.orthonormal]
  have h_idx : (⟨4 * i₁.val + 2 * j₁.val + k₁.val, by omega⟩ : Fin 8) =
      ⟨4 * i₂.val + 2 * j₂.val + k₂.val, by omega⟩ ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
    simp only [Fin.ext_iff]; omega
  simp [h_idx]

/-- Two linear maps out of `ThreeQubit` coincide if they agree on `ketB b i j k` for all
`i, j, k : Fin 2`. -/
theorem threeQubit_linearMap_ext (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {V : Type*} [AddCommMonoid V] [Module ℂ V] {L₁ L₂ : ThreeQubit →ₗ[ℂ] V}
    (h : ∀ i j k : Fin 2, L₁ (ketB b i j k) = L₂ (ketB b i j k)) : L₁ = L₂ := by
  refine b.toBasis.ext fun m ↦ ?_
  let i : Fin 2 := ⟨m.val / 4, by omega⟩
  let j : Fin 2 := ⟨(m.val / 2) % 2, by omega⟩
  let k : Fin 2 := ⟨m.val % 2, by omega⟩
  have hm : (⟨4 * i.val + 2 * j.val + k.val, by omega⟩ : Fin 8) = m := by
    ext; simp only [i, j, k]; omega
  simpa [OrthonormalBasis.coe_toBasis, ketB_def, hm] using h i j k

private def fin4Fin2LexOrderIso : (Fin 4 ×ₗ Fin 2) ≃o Fin 8 where
  toFun p := ⟨2 * (ofLex p).1.val + (ofLex p).2.val, by omega⟩
  invFun m := toLex (⟨m.val / 2, by omega⟩, ⟨m.val % 2, by omega⟩)
  left_inv p := by apply ofLex.injective; ext <;> simp <;> omega
  right_inv m := by ext; simp; omega
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, Fin.le_iff_val_le_val, Fin.lt_def, Prod.Lex.le_iff, Fin.ext_iff]
    omega

private theorem isHilbertTensorProductOp_of_basis_equiv
    (b₁ : OrthonormalBasis (Fin 4) ℂ TwoQubit) (b₂ : OrthonormalBasis (Fin 2) ℂ Qubit)
    (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (σ : Fin 4 × Fin 2 ≃ Fin 8)
    {t : TwoQubit →ₗ[ℂ] Qubit →ₗ[ℂ] ThreeQubit}
    (ht : ∀ (m : Fin 4) (n : Fin 2), t (b₁ m) (b₂ n) = b (σ (m, n))) :
    IsHilbertTensorProductOp t := by
  let e : Fin 8 ≃ Fin 8 := σ.symm.trans (toLex.trans fin4Fin2LexOrderIso.toEquiv)
  have h_eq : t = basisTensorProductOp b₁ b₂ (b.reindex e) fin4Fin2LexOrderIso := by
    refine eq_basisTensorProductOp_of_basis b₁ b₂ (b.reindex e) fin4Fin2LexOrderIso fun m n ↦ ?_
    rw [ht m n, OrthonormalBasis.reindex_apply]; congr 1; simp [e]
  rw [h_eq]
  exact isHilbertTensorProductOp_basisTensorProductOp b₁ b₂ (b.reindex e) fin4Fin2LexOrderIso

/-- Auxiliary tensor product operator $\otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)}$ sending
$(|i\rangle_{\mathsf{A}_1} \otimes_3 |j\rangle_{\mathsf{A}_2}, |k\rangle_{\mathsf{B}})$ to
$|b_{ijk}\rangle$. -/
noncomputable def tAux_B_A1A2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    TwoQubit →ₗ[ℂ] Qubit →ₗ[ℂ] ThreeQubit :=
  B3.toBasis.constr ℂ fun m ↦ B0.toBasis.constr ℂ fun k ↦
    ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 k

/-- Auxiliary tensor product operator $\otimes_{\mathsf{A}_2(\mathsf{A}_1\mathsf{B})}$ sending
$(|i\rangle_{\mathsf{A}_1} \otimes_2 |k\rangle_{\mathsf{B}}, |j\rangle_{\mathsf{A}_2})$ to
$|b_{ijk}\rangle$. -/
noncomputable def tAux_A2_A1B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    TwoQubit →ₗ[ℂ] Qubit →ₗ[ℂ] ThreeQubit :=
  B2.toBasis.constr ℂ fun m ↦ B0.toBasis.constr ℂ fun j ↦
    ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 j (ofLex (fin2ProdLexOrderIso.symm m)).2

/-- Auxiliary tensor product operator $\otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}$ sending
$(|j\rangle_{\mathsf{A}_2} \otimes_1 |k\rangle_{\mathsf{B}}, |i\rangle_{\mathsf{A}_1})$ to
$|b_{ijk}\rangle$. -/
noncomputable def tAux_A1_A2B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    TwoQubit →ₗ[ℂ] Qubit →ₗ[ℂ] ThreeQubit :=
  B1.toBasis.constr ℂ fun m ↦ B0.toBasis.constr ℂ fun i ↦
    ketB b i (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2

private lemma tAux_B_A1A2_B3_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (m : Fin 4) (k : Fin 2) : tAux_B_A1A2 b (B3 m) (B0 k) =
      ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 k := by
  have hm : B3 m = B3.toBasis m := rfl; have hk : B0 k = B0.toBasis k := rfl
  rw [tAux_B_A1A2, hm, hk, Module.Basis.constr_basis, Module.Basis.constr_basis]
private lemma tAux_A2_A1B_B2_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (m : Fin 4) (j : Fin 2) : tAux_A2_A1B b (B2 m) (B0 j) =
      ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 j (ofLex (fin2ProdLexOrderIso.symm m)).2 := by
  have hm : B2 m = B2.toBasis m := rfl; have hj : B0 j = B0.toBasis j := rfl
  rw [tAux_A2_A1B, hm, hj, Module.Basis.constr_basis, Module.Basis.constr_basis]
private lemma tAux_A1_A2B_B1_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (m : Fin 4) (i : Fin 2) : tAux_A1_A2B b (B1 m) (B0 i) =
      ketB b i (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 := by
  have hm : B1 m = B1.toBasis m := rfl; have hi : B0 i = B0.toBasis i := rfl
  rw [tAux_A1_A2B, hm, hi, Module.Basis.constr_basis, Module.Basis.constr_basis]
private lemma B1_eq_B2_cxPerm (m : Fin 4) : B1 m = B2 (cxPerm m) := by fin_cases m <;> simp

@[simp] theorem tAux_B_A1A2_t3_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    tAux_B_A1A2 b (t3 (B0 i) (B0 j)) (B0 k) = ketB b i j k := by
  rw [t3_B0, tAux_B_A1A2_B3_B0, OrderIso.symm_apply_apply]; rfl
@[simp] theorem tAux_A2_A1B_t2_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    tAux_A2_A1B b (t2 (B0 i) (B0 k)) (B0 j) = ketB b i j k := by
  rw [t2_B0, tAux_A2_A1B_B2_B0, OrderIso.symm_apply_apply]; rfl
@[simp] theorem tAux_A1_A2B_t1_B0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    tAux_A1_A2B b (t1 (B0 j) (B0 k)) (B0 i) = ketB b i j k := by
  rw [t1_B0, tAux_A1_A2B_B1_B0, OrderIso.symm_apply_apply]; rfl
@[simp] theorem tAux_B_A1A2_B3_ket0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_B_A1A2 b (B3 m) ket0 =
      ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 0 := by
  rw [ket0_def, tAux_B_A1A2_B3_B0]
@[simp] theorem tAux_B_A1A2_B3_ket1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_B_A1A2 b (B3 m) ket1 =
      ketB b (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 1 := by
  rw [ket1_def, tAux_B_A1A2_B3_B0]
@[simp] theorem tAux_A2_A1B_B1_ket0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_A2_A1B b (B1 m) ket0 = ketB b (ofLex (fin2ProdLexOrderIso.symm (cxPerm m))).1 0
      (ofLex (fin2ProdLexOrderIso.symm (cxPerm m))).2 := by
  rw [B1_eq_B2_cxPerm, ket0_def, tAux_A2_A1B_B2_B0]
@[simp] theorem tAux_A2_A1B_B1_ket1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_A2_A1B b (B1 m) ket1 = ketB b (ofLex (fin2ProdLexOrderIso.symm (cxPerm m))).1 1
      (ofLex (fin2ProdLexOrderIso.symm (cxPerm m))).2 := by
  rw [B1_eq_B2_cxPerm, ket1_def, tAux_A2_A1B_B2_B0]
@[simp] theorem tAux_A1_A2B_B1_ket0 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_A1_A2B b (B1 m) ket0 =
      ketB b 0 (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 := by
  rw [ket0_def, tAux_A1_A2B_B1_B0]
@[simp] theorem tAux_A1_A2B_B1_ket1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (m : Fin 4) :
    tAux_A1_A2B b (B1 m) ket1 =
      ketB b 1 (ofLex (fin2ProdLexOrderIso.symm m)).1 (ofLex (fin2ProdLexOrderIso.symm m)).2 := by
  rw [ket1_def, tAux_A1_A2B_B1_B0]

/-- `tAux_B_A1A2 b` is a Hilbert-space tensor product operator. -/
theorem isHilbertTensorProductOp_tAux_B_A1A2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    IsHilbertTensorProductOp (tAux_B_A1A2 b) := by
  let σ : Fin 4 × Fin 2 ≃ Fin 8 :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun r ↦ (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
      left_inv := fun p ↦ by ext <;> simp <;> omega
      right_inv := fun r ↦ by ext; simp; omega }
  refine isHilbertTensorProductOp_of_basis_equiv B3 B0 b σ fun m k ↦ ?_
  rw [tAux_B_A1A2_B3_B0, ketB_def]; congr 1; fin_cases m <;> fin_cases k <;> simp [σ]

/-- `tAux_A2_A1B b` is a Hilbert-space tensor product operator. -/
theorem isHilbertTensorProductOp_tAux_A2_A1B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    IsHilbertTensorProductOp (tAux_A2_A1B b) := by
  let σ : Fin 4 × Fin 2 ≃ Fin 8 :=
    { toFun := fun p ↦ ⟨4 * (p.1.val / 2) + 2 * p.2.val + p.1.val % 2, by omega⟩
      invFun := fun r ↦ (⟨2 * (r.val / 4) + r.val % 2, by omega⟩, ⟨(r.val / 2) % 2, by omega⟩)
      left_inv := fun p ↦ by ext <;> simp <;> omega
      right_inv := fun r ↦ by ext; simp; omega }
  refine isHilbertTensorProductOp_of_basis_equiv B2 B0 b σ fun m j ↦ ?_
  rw [tAux_A2_A1B_B2_B0, ketB_def]; congr 1; fin_cases m <;> fin_cases j <;> simp [σ]

/-- `tAux_A1_A2B b` is a Hilbert-space tensor product operator. -/
theorem isHilbertTensorProductOp_tAux_A1_A2B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    IsHilbertTensorProductOp (tAux_A1_A2B b) := by
  let σ : Fin 4 × Fin 2 ≃ Fin 8 :=
    { toFun := fun p ↦ ⟨4 * p.2.val + p.1.val, by omega⟩
      invFun := fun r ↦ (⟨r.val % 4, by omega⟩, ⟨r.val / 4, by omega⟩)
      left_inv := fun p ↦ by ext <;> simp; omega
      right_inv := fun r ↦ by ext; simp; omega }
  refine isHilbertTensorProductOp_of_basis_equiv B1 B0 b σ fun m i ↦ ?_
  rw [tAux_A1_A2B_B1_B0, ketB_def]; congr 1; fin_cases m <;> fin_cases i <;> simp [σ]

/-! ### 2. Coordinated Controlled-NOT and Teleportation States `phi1`, `phi2`, `phi3` -/

/-- Controlled-NOT gate $(CX)_{\bm{B}_3} = S \circ CX \circ S$ coordinated to the ordered basis
$\bm{B}_3$ and tensor product operator $\otimes_3$. -/
noncomputable def cxGate_B3 : TwoQubit →ₗ[ℂ] TwoQubit := observableS ∘ₗ cxGate ∘ₗ observableS
lemma cxGate_B3_def : cxGate_B3 = observableS ∘ₗ cxGate ∘ₗ observableS := by rfl

theorem cxGate_B3_B3 (m : Fin 4) : cxGate_B3 (B3 m) = B3 (cxPerm m) := by
  rw [cxGate_B3_def, B3_apply_eq_observableS_B1, LinearMap.comp_apply, LinearMap.comp_apply,
    observableS_observableS, cxGate_B1, ← B3_apply_eq_observableS_B1]
@[simp] theorem cxGate_B3_B3_zero : cxGate_B3 (B3 0) = B3 0 := by simp [cxGate_B3_B3]
@[simp] theorem cxGate_B3_B3_one : cxGate_B3 (B3 1) = B3 1 := by simp [cxGate_B3_B3]
@[simp] theorem cxGate_B3_B3_two : cxGate_B3 (B3 2) = B3 3 := by simp [cxGate_B3_B3]
@[simp] theorem cxGate_B3_B3_three : cxGate_B3 (B3 3) = B3 2 := by simp [cxGate_B3_B3]
theorem cxGate_B3_t3_ket0_ket0 : cxGate_B3 (t3 ket0 ket0) = t3 ket0 ket0 := by simp
theorem cxGate_B3_t3_ket0_ket1 : cxGate_B3 (t3 ket0 ket1) = t3 ket0 ket1 := by simp
theorem cxGate_B3_t3_ket1_ket0 : cxGate_B3 (t3 ket1 ket0) = t3 ket1 ket1 := by simp
theorem cxGate_B3_t3_ket1_ket1 : cxGate_B3 (t3 ket1 ket1) = t3 ket1 ket0 := by simp

/-- Matrix representation of `cxGate_B3` relative to $\bm{B}_3$ equals `cxMatrix`. -/
theorem toMatrix_B3_cxGate_B3 : LinearMap.toMatrix B3.toBasis B3.toBasis cxGate_B3 = cxMatrix := by
  ext i j; rw [LinearMap.toMatrix_apply]
  have hB3 : (B3.toBasis : Fin 4 → TwoQubit) = B3 := rfl
  rw [hB3, cxGate_B3_B3, ← hB3, Module.Basis.repr_self, Finsupp.single_apply, cxMatrix_apply]

@[simp] theorem adjoint_cxGate_B3 : LinearMap.adjoint cxGate_B3 = cxGate_B3 := by
  rw [cxGate_B3_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_observableS,
    adjoint_cxGate, LinearMap.comp_assoc]
@[simp] theorem cxGate_B3_comp_cxGate_B3 : cxGate_B3 ∘ₗ cxGate_B3 = LinearMap.id := by
  ext v; simp [cxGate_B3_def]
@[simp] theorem cxGate_B3_cxGate_B3 (v : TwoQubit) : cxGate_B3 (cxGate_B3 v) = v :=
  LinearMap.congr_fun cxGate_B3_comp_cxGate_B3 v

/-- `cxGate_B3` is a unitary operator on `TwoQubit`. -/
theorem cxGate_B3_mem_unitary : cxGate_B3 ∈ unitary (TwoQubit →ₗ[ℂ] TwoQubit) := by
  rw [Unitary.mem_iff, LinearMap.star_eq_adjoint, adjoint_cxGate_B3]
  exact ⟨cxGate_B3_comp_cxGate_B3, cxGate_B3_comp_cxGate_B3⟩

@[simp] theorem trace_cxGate_B3 : LinearMap.trace ℂ TwoQubit cxGate_B3 = 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ B3.toBasis cxGate_B3, toMatrix_B3_cxGate_B3, Matrix.trace,
    Fin.sum_univ_four]; norm_num

/-- `cxGate_B3` is not localizable on `TwoQubit` with respect to `t3`. -/
theorem not_isLocalizableOp_t3_cxGate_B3 : ¬ IsLocalizableOp t3 cxGate_B3 := by
  have hdim : Module.finrank ℂ Qubit = 2 := by
    rw [Module.finrank_eq_card_basis B0.toBasis, Fintype.card_fin]
  exact not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two hdim hdim isHilbertTensorProductOp_t3
    cxGate_B3_comp_cxGate_B3 trace_cxGate_B3

/-- On `ThreeQubit`, `opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id` is localizable with respect
to `tAux_A1_A2B b` because `tAux_B_A1A2 b` and `tAux_A1_A2B b` have the same type. -/
theorem isLocalizableOp_tAux_A1_A2B_cnot3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    IsLocalizableOp (tAux_A1_A2B b) (opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id) :=
  (isLocalizableOp_iff_exists_hilbertTensorProductOp (isHilbertTensorProductOp_tAux_A1_A2B b) _).mpr
    ⟨tAux_B_A1A2 b, isHilbertTensorProductOp_tAux_B_A1A2 b,
      isLocalOp_iff.mpr ⟨cxGate_B3, LinearMap.id, rfl⟩⟩

/-- On `ThreeQubit`, `opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id` is non-local with respect to
`tAux_A1_A2B b`, providing a localizable non-local operator across the auxiliary tensor operators.
-/
theorem not_isLocalOp_tAux_A1_A2B_cnot3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    ¬ IsLocalOp (tAux_A1_A2B b) (opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id) := by
  rw [isLocalOp_iff]; rintro ⟨L₁, L₂, hEq⟩
  have htB := isHilbertTensorProductOp_tAux_B_A1A2 b
  have htA1 := isHilbertTensorProductOp_tAux_A1_A2B b
  have h000 : tAux_A1_A2B b (B1 0) ket0 = tAux_A1_A2B b (L₁ (B1 0)) (L₂ ket0) := by
    have h := LinearMap.congr_fun hEq (ketB b 0 0 0)
    have hkB : ketB b 0 0 0 = tAux_B_A1A2 b (B3 0) ket0 := by simp
    have hkA : ketB b 0 0 0 = tAux_A1_A2B b (B1 0) ket0 := by simp
    have hL : opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id (ketB b 0 0 0) =
        tAux_A1_A2B b (B1 0) ket0 := by rw [hkB, opTensor_tmul htB.vectorOp]; simp
    have hR : opTensor (tAux_A1_A2B b) L₁ L₂ (ketB b 0 0 0) =
        tAux_A1_A2B b (L₁ (B1 0)) (L₂ ket0) := by rw [hkA, opTensor_tmul htA1.vectorOp]
    exact hL.symm.trans (h.trans hR)
  have h100 : tAux_A1_A2B b (B1 2) ket1 = tAux_A1_A2B b (L₁ (B1 0)) (L₂ ket1) := by
    have h := LinearMap.congr_fun hEq (ketB b 1 0 0)
    have hkB : ketB b 1 0 0 = tAux_B_A1A2 b (B3 2) ket0 := by simp
    have hkA : ketB b 1 0 0 = tAux_A1_A2B b (B1 0) ket1 := by simp
    have hL : opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id (ketB b 1 0 0) =
        tAux_A1_A2B b (B1 2) ket1 := by rw [hkB, opTensor_tmul htB.vectorOp]; simp
    have hR : opTensor (tAux_A1_A2B b) L₁ L₂ (ketB b 1 0 0) =
        tAux_A1_A2B b (L₁ (B1 0)) (L₂ ket1) := by rw [hkA, opTensor_tmul htA1.vectorOp]
    exact hL.symm.trans (h.trans hR)
  have hL₂0_ne : L₂ ket0 ≠ 0 := by
    intro h0; rw [h0, LinearMap.map_zero] at h000
    have hn := congr_arg norm h000
    rw [tAux_A1_A2B_B1_ket0, fin2ProdLexOrderIso_symm_zero, norm_ketB, norm_zero] at hn
    exact one_ne_zero hn
  have h20 : ⟪B1 2, B1 0⟫_ℂ = 0 := B1.orthonormal.2 (by decide)
  have h_orth : ⟪B1 2, L₁ (B1 0)⟫_ℂ = 0 := by
    have hin := congr_arg (fun w ↦ ⟪tAux_A1_A2B b (B1 2) (L₂ ket0), w⟫_ℂ) h000
    rw [htA1.inner_tmul, htA1.inner_tmul, h20, zero_mul] at hin
    exact (mul_eq_zero.mp hin.symm).resolve_right (inner_self_ne_zero.mpr hL₂0_ne)
  have hin1 := congr_arg (fun w ↦ ⟪tAux_A1_A2B b (B1 2) ket1, w⟫_ℂ) h100
  have hB1_2 : ⟪B1 2, B1 2⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, B1.orthonormal.1 2]
  rw [htA1.inner_tmul, htA1.inner_tmul, hB1_2, inner_ket1_self, h_orth, zero_mul, mul_one] at hin1
  exact one_ne_zero hin1

private lemma mul_ofReal_inv_sqrt_two (z : ℂ) :
    z * ((1 / Real.sqrt 2 : ℝ) : ℂ) = z / (Real.sqrt 2 : ℂ) := by push_cast; ring
private lemma div_sqrt_two_mul_inv_sqrt_two (z : ℂ) :
    (z / (Real.sqrt 2 : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = z / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  calc (z / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
      = z / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
    _ = z / 2 := by rw [h2]

/-- Initial three-qubit state $|\varphi_1\rangle = \otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}
(|\beta_{00}\rangle_{\otimes_1}, \alpha|0\rangle + \beta|1\rangle)$ of the teleportation circuit. -/
noncomputable def phi1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) : ThreeQubit :=
  tAux_A1_A2B b (bell00 t1) (α • ket0 + β • ket1)
lemma phi1_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi1 b α β = tAux_A1_A2B b (bell00 t1) (α • ket0 + β • ket1) := by rfl

/-- Expansion of `phi1` in terms of `tAux_A1_A2B` and `t1`. -/
theorem phi1_eq_tAux_A1_A2B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi1 b α β = (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket0) ket0 +
      (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket1) ket0 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket0) ket1 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket1) ket1 := by
  rw [phi1_def, bell00_apply, map_smul, map_add]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_add, map_smul, smul_add, smul_smul,
    mul_ofReal_inv_sqrt_two]; abel
/-- Expansion of `phi1` in the three-qubit basis `ketB b`. -/
theorem phi1_eq_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi1 b α β = (α / (Real.sqrt 2 : ℂ)) • ketB b 0 0 0 + (α / (Real.sqrt 2 : ℂ)) • ketB b 0 1 1 +
      (β / (Real.sqrt 2 : ℂ)) • ketB b 1 0 0 + (β / (Real.sqrt 2 : ℂ)) • ketB b 1 1 1 := by
  rw [phi1_eq_tAux_A1_A2B]; simp
/-- Expansion of `phi1` in terms of `tAux_B_A1A2` and `t3`. -/
theorem phi1_eq_tAux_B_A1A2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi1 b α β = (α / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket0 ket0) ket0 +
      (α / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket0 ket1) ket1 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket1 ket0) ket0 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket1 ket1) ket1 := by
  rw [phi1_eq_ketB]; simp

/-- Second three-qubit state $|\varphi_2\rangle = ((CX)_{\bm{B}_3} \otimes_{\mathsf{B}(\mathsf{A}_1
\mathsf{A}_2)} I_{\mathsf{B}})|\varphi_1\rangle$ after the coordinated controlled-NOT gate. -/
noncomputable def phi2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) : ThreeQubit :=
  opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id (phi1 b α β)
lemma phi2_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi2 b α β = opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id (phi1 b α β) := by rfl

/-- Expansion of `phi2` in terms of `tAux_B_A1A2` and `t3`. -/
theorem phi2_eq_tAux_B_A1A2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi2 b α β = (α / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket0 ket0) ket0 +
      (α / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket0 ket1) ket1 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket1 ket1) ket0 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_B_A1A2 b (t3 ket1 ket0) ket1 := by
  have ht := (isHilbertTensorProductOp_tAux_B_A1A2 b).vectorOp
  rw [phi2_def, phi1_eq_tAux_B_A1A2]
  simp only [map_add, map_smul, opTensor_tmul ht, LinearMap.id_apply, cxGate_B3_t3_ket0_ket0,
    cxGate_B3_t3_ket0_ket1, cxGate_B3_t3_ket1_ket0, cxGate_B3_t3_ket1_ket1]
/-- Expansion of `phi2` in the three-qubit basis `ketB b`. -/
theorem phi2_eq_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi2 b α β = (α / (Real.sqrt 2 : ℂ)) • ketB b 0 0 0 + (α / (Real.sqrt 2 : ℂ)) • ketB b 0 1 1 +
      (β / (Real.sqrt 2 : ℂ)) • ketB b 1 1 0 + (β / (Real.sqrt 2 : ℂ)) • ketB b 1 0 1 := by
  rw [phi2_eq_tAux_B_A1A2]; simp
/-- Expansion of `phi2` in terms of `tAux_A1_A2B` and `t1`. -/
theorem phi2_eq_tAux_A1_A2B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi2 b α β = (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket0) ket0 +
      (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket1) ket0 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket0) ket1 +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket1) ket1 := by
  rw [phi2_eq_ketB]; simp

/-- Third three-qubit state $|\varphi_3\rangle = \otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}
(I_{\mathsf{A}_2\mathsf{B}}, H_{\mathsf{A}_1})|\varphi_2\rangle$ after the Hadamard gate on
$\mathsf{A}_1$. -/
noncomputable def phi3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) : ThreeQubit :=
  opTensor (tAux_A1_A2B b) LinearMap.id hadamardGate (phi2 b α β)
lemma phi3_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi3 b α β = opTensor (tAux_A1_A2B b) LinearMap.id hadamardGate (phi2 b α β) := by rfl

/-- Expansion of `phi3` in terms of `tAux_A1_A2B`, `t1`, `ketPlus`, and `ketMinus`. -/
theorem phi3_eq_tAux_A1_A2B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi3 b α β = (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket0) ketPlus +
      (α / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket1) ketPlus +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket1 ket0) ketMinus +
      (β / (Real.sqrt 2 : ℂ)) • tAux_A1_A2B b (t1 ket0 ket1) ketMinus := by
  have ht := (isHilbertTensorProductOp_tAux_A1_A2B b).vectorOp
  rw [phi3_def, phi2_eq_tAux_A1_A2B]
  simp only [map_add, map_smul, opTensor_tmul ht, LinearMap.id_apply, hadamardGate_ket0,
    hadamardGate_ket1]
/-- Expansion of `phi3` in the three-qubit basis `ketB b`. -/
theorem phi3_eq_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi3 b α β = (α / 2) • ketB b 0 0 0 + (α / 2) • ketB b 1 0 0 +
      (α / 2) • ketB b 0 1 1 + (α / 2) • ketB b 1 1 1 +
      (β / 2) • ketB b 0 1 0 - (β / 2) • ketB b 1 1 0 +
      (β / 2) • ketB b 0 0 1 - (β / 2) • ketB b 1 0 1 := by
  rw [phi3_eq_tAux_A1_A2B, ketPlus_def, ketMinus_def]
  simp only [map_smul, map_add, map_sub, t1_ket0_ket0, t1_ket1_ket1, t1_ket1_ket0, t1_ket0_ket1,
    tAux_A1_A2B_B1_ket0, tAux_A1_A2B_B1_ket1, fin2ProdLexOrderIso_symm_zero,
    fin2ProdLexOrderIso_symm_one, fin2ProdLexOrderIso_symm_two, fin2ProdLexOrderIso_symm_three,
    ofLex_toLex, smul_add, smul_sub, smul_smul, div_sqrt_two_mul_inv_sqrt_two]; abel
/-- Expansion of `phi3` in terms of `tAux_A2_A1B` and `t2`. -/
theorem phi3_eq_tAux_A2_A1B (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) :
    phi3 b α β =
      (α / 2) • tAux_A2_A1B b (t2 ket0 ket0) ket0 + (α / 2) • tAux_A2_A1B b (t2 ket1 ket0) ket0 +
      (α / 2) • tAux_A2_A1B b (t2 ket0 ket1) ket1 + (α / 2) • tAux_A2_A1B b (t2 ket1 ket1) ket1 +
      (β / 2) • tAux_A2_A1B b (t2 ket0 ket0) ket1 - (β / 2) • tAux_A2_A1B b (t2 ket1 ket0) ket1 +
      (β / 2) • tAux_A2_A1B b (t2 ket0 ket1) ket0 - (β / 2) • tAux_A2_A1B b (t2 ket1 ket1) ket0 :=
  by rw [phi3_eq_ketB]; simp

theorem norm_phi1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) : ‖phi1 b α β‖ = 1 := by
  rw [phi1_def, (isHilbertTensorProductOp_tAux_A1_A2B b).norm_tmul,
    norm_bell00 isHilbertTensorProductOp_t1, h_norm, mul_one]

theorem norm_phi2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) : ‖phi2 b α β‖ = 1 := by
  have ht := isHilbertTensorProductOp_tAux_B_A1A2 b
  have h_adj : LinearMap.adjoint (opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id) ∘ₗ
      opTensor (tAux_B_A1A2 b) cxGate_B3 LinearMap.id = LinearMap.id := by
    rw [opTensor_adjoint ht, adjoint_cxGate_B3, LinearMap.adjoint_id, opTensor_comp ht.vectorOp,
      cxGate_B3_comp_cxGate_B3, LinearMap.id_comp, opTensor_id ht.vectorOp]
  have h_in : ⟪phi2 b α β, phi2 b α β⟫_ℂ = ⟪phi1 b α β, phi1 b α β⟫_ℂ := by
    rw [phi2_def, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h_adj, LinearMap.id_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_in, ← norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_phi1 b h_norm]

theorem norm_phi3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) : ‖phi3 b α β‖ = 1 := by
  have ht := isHilbertTensorProductOp_tAux_A1_A2B b
  have h_adj : LinearMap.adjoint (opTensor (tAux_A1_A2B b) LinearMap.id hadamardGate) ∘ₗ
      opTensor (tAux_A1_A2B b) LinearMap.id hadamardGate = LinearMap.id := by
    rw [opTensor_adjoint ht, LinearMap.adjoint_id, adjoint_hadamardGate, opTensor_comp ht.vectorOp,
      LinearMap.id_comp, hadamardGate_comp_hadamardGate, opTensor_id ht.vectorOp]
  have h_in : ⟪phi3 b α β, phi3 b α β⟫_ℂ = ⟪phi2 b α β, phi2 b α β⟫_ℂ := by
    rw [phi3_def, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h_adj, LinearMap.id_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_in, ← norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_phi2 b h_norm]

/-! ### 3. Alice's Observables, Joint Projective Measurement, Post-Measurement States, Recovery -/

/-- Alice's Pauli-$Z$ observable on qubit $\mathsf{A}_1$, coordinated via `tAux_A1_A2B b`. -/
noncomputable def obsAlice1 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    ThreeQubit →ₗ[ℂ] ThreeQubit := opTensor (tAux_A1_A2B b) LinearMap.id pauliZ

/-- Alice's Pauli-$Z$ observable on qubit $\mathsf{A}_2$, coordinated via `tAux_A2_A1B b`. -/
noncomputable def obsAlice2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    ThreeQubit →ₗ[ℂ] ThreeQubit := opTensor (tAux_A2_A1B b) LinearMap.id pauliZ

lemma obsAlice1_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    obsAlice1 b = opTensor (tAux_A1_A2B b) LinearMap.id pauliZ := by rfl
lemma obsAlice2_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    obsAlice2 b = opTensor (tAux_A2_A1B b) LinearMap.id pauliZ := by rfl

private lemma pauliZ_B0 (i : Fin 2) : pauliZ (B0 i) = (-1 : ℂ) ^ i.val • B0 i := by
  fin_cases i
  · simp [← ket0_def]
  · simp [← ket1_def]

@[simp] theorem obsAlice1_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    obsAlice1 b (ketB b i j k) = (-1 : ℂ) ^ i.val • ketB b i j k := by
  have ht := (isHilbertTensorProductOp_tAux_A1_A2B b).vectorOp
  rw [obsAlice1_def, ← tAux_A1_A2B_t1_B0 b i j k, opTensor_tmul ht, LinearMap.id_apply, pauliZ_B0,
    map_smul, tAux_A1_A2B_t1_B0]
@[simp] theorem obsAlice2_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j k : Fin 2) :
    obsAlice2 b (ketB b i j k) = (-1 : ℂ) ^ j.val • ketB b i j k := by
  have ht := (isHilbertTensorProductOp_tAux_A2_A1B b).vectorOp
  rw [obsAlice2_def, ← tAux_A2_A1B_t2_B0 b i j k, opTensor_tmul ht, LinearMap.id_apply, pauliZ_B0,
    map_smul, tAux_A2_A1B_t2_B0]

/-- Alice's observables `obsAlice1 b` and `obsAlice2 b` commute. -/
theorem obsAlice1_comp_obsAlice2 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    obsAlice1 b ∘ₗ obsAlice2 b = obsAlice2 b ∘ₗ obsAlice1 b :=
  threeQubit_linearMap_ext b fun _ _ _ ↦ by simp [smul_smul, mul_comm]

/-- Spectral decomposition of `obsAlice1 b` via `proj0 - proj1`. -/
theorem obsAlice1_eq_opTensor_proj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    obsAlice1 b = opTensor (tAux_A1_A2B b) LinearMap.id (proj0 - proj1) := by
  rw [obsAlice1_def, pauliZ_eq_proj0_sub_proj1]

/-- Spectral decomposition of `obsAlice2 b` via `proj0 - proj1`. -/
theorem obsAlice2_eq_opTensor_proj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    obsAlice2 b = opTensor (tAux_A2_A1B b) LinearMap.id (proj0 - proj1) := by
  rw [obsAlice2_def, pauliZ_eq_proj0_sub_proj1]

/-- Eigenprojector of `obsAlice1 b` onto outcome `i : Fin 2` (eigenvalue `(-1)^i`). -/
noncomputable def obsAlice1Proj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i : Fin 2) :
    ThreeQubit →ₗ[ℂ] ThreeQubit :=
  opTensor (tAux_A1_A2B b) LinearMap.id (if i = 0 then proj0 else proj1)

/-- Eigenprojector of `obsAlice2 b` onto outcome `j : Fin 2` (eigenvalue `(-1)^j`). -/
noncomputable def obsAlice2Proj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (j : Fin 2) :
    ThreeQubit →ₗ[ℂ] ThreeQubit :=
  opTensor (tAux_A2_A1B b) LinearMap.id (if j = 0 then proj0 else proj1)

/-- Joint orthogonal eigenprojector of Alice's two measurements for outcome `(i, j)`. -/
noncomputable def aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    ThreeQubit →ₗ[ℂ] ThreeQubit := obsAlice1Proj b i ∘ₗ obsAlice2Proj b j
lemma aliceJointProj_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    aliceJointProj b i j = obsAlice1Proj b i ∘ₗ obsAlice2Proj b j := by rfl

private lemma qubitProj_B0 (m n : Fin 2) :
    (if m = 0 then proj0 else proj1) (B0 n) = if n = m then B0 n else 0 := by
  fin_cases m <;> fin_cases n
  · simp [← ket0_def]
  · simp [← ket1_def]
  · simp [← ket0_def]
  · simp [← ket1_def]

@[simp] theorem obsAlice1Proj_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i i' j' k : Fin 2) :
    obsAlice1Proj b i (ketB b i' j' k) = if i' = i then ketB b i' j' k else 0 := by
  have ht := (isHilbertTensorProductOp_tAux_A1_A2B b).vectorOp
  rw [obsAlice1Proj, ← tAux_A1_A2B_t1_B0 b i' j' k, opTensor_tmul ht, LinearMap.id_apply,
    qubitProj_B0]; split_ifs <;> simp
@[simp] theorem obsAlice2Proj_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (j i' j' k : Fin 2) :
    obsAlice2Proj b j (ketB b i' j' k) = if j' = j then ketB b i' j' k else 0 := by
  have ht := (isHilbertTensorProductOp_tAux_A2_A1B b).vectorOp
  rw [obsAlice2Proj, ← tAux_A2_A1B_t2_B0 b i' j' k, opTensor_tmul ht, LinearMap.id_apply,
    qubitProj_B0]; split_ifs <;> simp
@[simp] theorem aliceJointProj_ketB (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (i j i' j' k : Fin 2) :
    aliceJointProj b i j (ketB b i' j' k) = if i' = i ∧ j' = j then ketB b i' j' k else 0 := by
  rw [aliceJointProj_def, LinearMap.comp_apply, obsAlice2Proj_ketB]
  by_cases hj : j' = j <;> simp [hj]

@[simp] theorem adjoint_aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    LinearMap.adjoint (aliceJointProj b i j) = aliceJointProj b i j := by
  have ht1 := isHilbertTensorProductOp_tAux_A1_A2B b
  have ht2 := isHilbertTensorProductOp_tAux_A2_A1B b
  have hadj1 : LinearMap.adjoint (obsAlice1Proj b i) = obsAlice1Proj b i := by
    rw [obsAlice1Proj, opTensor_adjoint ht1, LinearMap.adjoint_id]; fin_cases i <;> simp
  have hadj2 : LinearMap.adjoint (obsAlice2Proj b j) = obsAlice2Proj b j := by
    rw [obsAlice2Proj, opTensor_adjoint ht2, LinearMap.adjoint_id]; fin_cases j <;> simp
  rw [aliceJointProj_def, LinearMap.adjoint_comp, hadj1, hadj2]
  refine threeQubit_linearMap_ext b fun i' j' k ↦ ?_
  simp only [LinearMap.comp_apply, obsAlice1Proj_ketB, obsAlice2Proj_ketB]; split_ifs <;> simp_all

theorem isStarProjection_aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    IsStarProjection (aliceJointProj b i j) := by
  rw [isStarProjection_iff]; refine ⟨?_, ?_⟩
  · change aliceJointProj b i j ∘ₗ aliceJointProj b i j = aliceJointProj b i j
    refine threeQubit_linearMap_ext b fun i' j' k ↦ ?_
    simp only [LinearMap.comp_apply, aliceJointProj_ketB]; split_ifs <;> simp_all
  · rw [IsSelfAdjoint, LinearMap.star_eq_adjoint, adjoint_aliceJointProj]

/-- Alice's joint measurement packaged as a finitely supported family of operators over
`Fin 2 × Fin 2`. -/
noncomputable def aliceJointMeasurement (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    (Fin 2 × Fin 2) →₀ (ThreeQubit →ₗ[ℂ] ThreeQubit) :=
  Finsupp.equivFunOnFinite.symm fun p ↦ aliceJointProj b p.1 p.2
@[simp] theorem aliceJointMeasurement_apply (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (p : Fin 2 × Fin 2) : aliceJointMeasurement b p = aliceJointProj b p.1 p.2 := by rfl

/-- Alice's four joint eigenprojectors form a projective measurement on `ThreeQubit`. -/
theorem isProjectiveMeasurement_aliceJointMeasurement (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) :
    QuantumInformation.IsProjectiveMeasurement (aliceJointMeasurement b) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun p ↦ isStarProjection_aliceJointProj b p.1 p.2, fun p q hpq ↦ ?_, ?_⟩
  · change aliceJointProj b p.1 p.2 ∘ₗ aliceJointProj b q.1 q.2 = 0
    refine threeQubit_linearMap_ext b fun i' j' k ↦ ?_
    by_cases hq : i' = q.1 ∧ j' = q.2
    · have hnotp : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h ↦ hpq (Prod.ext h.1.symm h.2.symm)
      simp [aliceJointProj_ketB, hq, hnotp]
    · simp [aliceJointProj_ketB, hq]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Module.End.one_eq_id]
    refine threeQubit_linearMap_ext b fun i' j' k ↦ ?_
    rw [LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, aliceJointMeasurement_apply, aliceJointProj_ketB,
      LinearMap.id_apply]
    fin_cases i' <;> fin_cases j' <;> simp

private lemma inv_two_mul_eq_div (z : ℂ) : (2 : ℂ)⁻¹ * z = z / 2 := by ring

/-- Action of `aliceJointProj b i j` on `phi3 b α β` across all four outcomes `(i, j)`. -/
theorem aliceJointProj_phi3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (α β : ℂ) (i j : Fin 2) :
    aliceJointProj b i j (phi3 b α β) = (1 / 2 : ℂ) • tAux_B_A1A2 b (t3 (B0 i) (B0 j))
      (((pauliX ^ j.val) ∘ₗ (pauliZ ^ i.val)) (α • ket0 + β • ket1)) := by
  rw [phi3_eq_ketB]; fin_cases i <;> fin_cases j
  · simp [← ket0_def, Module.End.one_eq_id, smul_add, smul_smul, inv_two_mul_eq_div]
  · simp [← ket0_def, ← ket1_def, Module.End.one_eq_id, smul_add, smul_smul, inv_two_mul_eq_div]
  · simp [← ket0_def, ← ket1_def, Module.End.one_eq_id, smul_add, smul_smul, inv_two_mul_eq_div,
      sub_eq_add_neg]
  · simp [← ket1_def, smul_add, smul_smul, inv_two_mul_eq_div, sub_eq_add_neg]

private lemma norm_pauliXZ_pow (i j : Fin 2) (ψ : Qubit) :
    ‖((pauliX ^ j.val) ∘ₗ (pauliZ ^ i.val)) ψ‖ = ‖ψ‖ := by
  have hX (φ : Qubit) : ‖pauliX φ‖ = ‖φ‖ := by
    simpa using (isometryEquivOfUnitary ⟨pauliX, pauliX_mem_unitary⟩).norm_map φ
  have hZ (φ : Qubit) : ‖pauliZ φ‖ = ‖φ‖ := by
    simpa using (isometryEquivOfUnitary ⟨pauliZ, pauliZ_mem_unitary⟩).norm_map φ
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [Module.End.one_eq_id, hX, hZ]

theorem norm_aliceJointProj_phi3 (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    ‖aliceJointProj b i j (phi3 b α β)‖ = 1 / 2 := by
  rw [aliceJointProj_phi3, norm_smul, (isHilbertTensorProductOp_tAux_B_A1A2 b).norm_tmul,
    isHilbertTensorProductOp_t3.norm_tmul, B0.orthonormal.1 i, B0.orthonormal.1 j,
    norm_pauliXZ_pow, h_norm]; norm_num

/-- Uniform Born expectation value $\langle \varphi_3, P_{ij} \varphi_3 \rangle = 1/4$ for every
normalized single-qubit input state and outcome `(i, j)`. -/
theorem inner_phi3_aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    ⟪phi3 b α β, aliceJointProj b i j (phi3 b α β)⟫_ℂ = (1 / 4 : ℂ) := by
  have h := (isProjectiveMeasurement_aliceJointMeasurement b).inner_apply_eq_norm_sq (i, j)
    (phi3 b α β)
  rw [aliceJointMeasurement_apply, norm_aliceJointProj_phi3 b h_norm i j] at h
  rw [h]; push_cast; norm_num

theorem re_inner_phi3_aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    (⟪phi3 b α β, aliceJointProj b i j (phi3 b α β)⟫_ℂ).re = 1 / 4 := by
  rw [inner_phi3_aliceJointProj b h_norm i j]; norm_num
theorem sqrt_re_inner_phi3_aliceJointProj (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    Real.sqrt (⟪phi3 b α β, aliceJointProj b i j (phi3 b α β)⟫_ℂ).re = 1 / 2 := by
  have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [re_inner_phi3_aliceJointProj b h_norm i j, h4, Real.sqrt_sq (by norm_num)]

/-- Normalized Born probability mass function of $|\varphi_3\rangle$ under Alice's joint projective
measurement assigns probability $1/4$ to each outcome `(i, j)`. -/
theorem bornPMF_phi3_aliceJointMeasurement (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    (QuantumInformation.isDensityOperator_rankOne (norm_phi3 b h_norm)).bornPMF
        (isProjectiveMeasurement_aliceJointMeasurement b) (i, j) = ENNReal.ofReal (1 / 4) := by
  rw [QuantumInformation.bornPMF_apply, QuantumInformation.bornFinsupp_apply,
    aliceJointMeasurement_apply, LinearMap.trace_mul_comm ℂ _ _,
    QuantumInformation.trace_mul_rankOne_self, re_inner_phi3_aliceJointProj b h_norm i j]

/-- Normalized post-measurement three-qubit state after Alice obtains outcome `(i, j)` on
`phi3 b α β`. -/
noncomputable def teleportPostMeasurementState (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (α β : ℂ) (i j : Fin 2) : ThreeQubit :=
  ((1 / Real.sqrt (⟪phi3 b α β, aliceJointProj b i j (phi3 b α β)⟫_ℂ).re : ℝ) : ℂ) •
    aliceJointProj b i j (phi3 b α β)
lemma teleportPostMeasurementState_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    (α β : ℂ) (i j : Fin 2) : teleportPostMeasurementState b α β i j =
      ((1 / Real.sqrt (⟪phi3 b α β, aliceJointProj b i j (phi3 b α β)⟫_ℂ).re : ℝ) : ℂ) •
        aliceJointProj b i j (phi3 b α β) := by rfl

/-- Uniform expression for the normalized post-measurement state across all four outcomes `(i, j)`.
-/
theorem teleportPostMeasurementState_eq (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    teleportPostMeasurementState b α β i j = tAux_B_A1A2 b (t3 (B0 i) (B0 j))
      (((pauliX ^ j.val) ∘ₗ (pauliZ ^ i.val)) (α • ket0 + β • ket1)) := by
  rw [teleportPostMeasurementState_def, sqrt_re_inner_phi3_aliceJointProj b h_norm i j,
    aliceJointProj_phi3, smul_smul]
  have htwo : ((1 / (1 / 2) : ℝ) : ℂ) * (1 / 2 : ℂ) = 1 := by push_cast; norm_num
  rw [htwo, one_smul]

theorem norm_teleportPostMeasurementState (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) {α β : ℂ}
    (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    ‖teleportPostMeasurementState b α β i j‖ = 1 := by
  rw [teleportPostMeasurementState_eq b h_norm i j,
    (isHilbertTensorProductOp_tAux_B_A1A2 b).norm_tmul,
    isHilbertTensorProductOp_t3.norm_tmul, B0.orthonormal.1 i, B0.orthonormal.1 j,
    norm_pauliXZ_pow, h_norm, mul_one, mul_one]

/-- Normalized post-measurement state for outcome `(0, 0)`. -/
theorem teleportPostMeasurementState_zero_zero (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {α β : ℂ} (h_norm : ‖α • ket0 + β • ket1‖ = 1) :
    teleportPostMeasurementState b α β 0 0 =
      tAux_B_A1A2 b (t3 ket0 ket0) (α • ket0 + β • ket1) := by
  simpa [← ket0_def, Module.End.one_eq_id] using teleportPostMeasurementState_eq b h_norm 0 0
/-- Normalized post-measurement state for outcome `(0, 1)`. -/
theorem teleportPostMeasurementState_zero_one (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {α β : ℂ} (h_norm : ‖α • ket0 + β • ket1‖ = 1) :
    teleportPostMeasurementState b α β 0 1 =
      tAux_B_A1A2 b (t3 ket0 ket1) (α • ket1 + β • ket0) := by
  simpa [← ket0_def, ← ket1_def, Module.End.one_eq_id] using
    teleportPostMeasurementState_eq b h_norm 0 1
/-- Normalized post-measurement state for outcome `(1, 0)`. -/
theorem teleportPostMeasurementState_one_zero (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {α β : ℂ} (h_norm : ‖α • ket0 + β • ket1‖ = 1) :
    teleportPostMeasurementState b α β 1 0 =
      tAux_B_A1A2 b (t3 ket1 ket0) (α • ket0 - β • ket1) := by
  simpa [← ket0_def, ← ket1_def, Module.End.one_eq_id, sub_eq_add_neg] using
    teleportPostMeasurementState_eq b h_norm 1 0
/-- Normalized post-measurement state for outcome `(1, 1)`. -/
theorem teleportPostMeasurementState_one_one (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {α β : ℂ} (h_norm : ‖α • ket0 + β • ket1‖ = 1) :
    teleportPostMeasurementState b α β 1 1 =
      tAux_B_A1A2 b (t3 ket1 ket1) (α • ket1 - β • ket0) := by
  simpa [← ket0_def, ← ket1_def, sub_eq_add_neg] using
    teleportPostMeasurementState_eq b h_norm 1 1

/-- Bob's conditional Pauli recovery operator $\otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)}
(I_{\mathsf{A}_1\mathsf{A}_2}, Z^i X^j)$ applying $X^j$ followed by $Z^i$ to Bob's qubit. -/
noncomputable def bobRecovery (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    ThreeQubit →ₗ[ℂ] ThreeQubit :=
  opTensor (tAux_B_A1A2 b) LinearMap.id ((pauliZ ^ i.val) ∘ₗ (pauliX ^ j.val))
lemma bobRecovery_def (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    bobRecovery b i j =
      opTensor (tAux_B_A1A2 b) LinearMap.id ((pauliZ ^ i.val) ∘ₗ (pauliX ^ j.val)) := by rfl

private lemma pauliZX_comp_pauliXZ (i j : Fin 2) :
    ((pauliZ ^ i.val) ∘ₗ (pauliX ^ j.val)) ∘ₗ ((pauliX ^ j.val) ∘ₗ (pauliZ ^ i.val)) =
      LinearMap.id := by
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    exact qubit_linearMap_ext (by simp [Module.End.one_eq_id]) (by simp [Module.End.one_eq_id])
private lemma pauliXZ_comp_pauliZX (i j : Fin 2) :
    ((pauliX ^ j.val) ∘ₗ (pauliZ ^ i.val)) ∘ₗ ((pauliZ ^ i.val) ∘ₗ (pauliX ^ j.val)) =
      LinearMap.id := by
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    exact qubit_linearMap_ext (by simp [Module.End.one_eq_id]) (by simp [Module.End.one_eq_id])

/-- Bob's recovery operator `bobRecovery b i j` is unitary on `ThreeQubit`. -/
theorem bobRecovery_mem_unitary (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit) (i j : Fin 2) :
    bobRecovery b i j ∈ unitary (ThreeQubit →ₗ[ℂ] ThreeQubit) := by
  have ht := isHilbertTensorProductOp_tAux_B_A1A2 b
  have hadjZ : LinearMap.adjoint (pauliZ ^ i.val) = pauliZ ^ i.val := by
    fin_cases i <;> dsimp only <;> simp [Module.End.one_eq_id]
  have hadjX : LinearMap.adjoint (pauliX ^ j.val) = pauliX ^ j.val := by
    fin_cases j <;> dsimp only <;> simp [Module.End.one_eq_id]
  rw [Unitary.mem_iff, LinearMap.star_eq_adjoint, bobRecovery_def, opTensor_adjoint ht,
    LinearMap.adjoint_id, LinearMap.adjoint_comp, hadjZ, hadjX]
  exact ⟨by rw [Module.End.mul_eq_comp, opTensor_comp ht.vectorOp, LinearMap.id_comp,
      pauliXZ_comp_pauliZX, opTensor_id ht.vectorOp, Module.End.one_eq_id],
    by rw [Module.End.mul_eq_comp, opTensor_comp ht.vectorOp, LinearMap.id_comp,
      pauliZX_comp_pauliXZ, opTensor_id ht.vectorOp, Module.End.one_eq_id]⟩

/-- Exact mixed-tensor quantum teleportation recovery: for every normalized single-qubit state
$\alpha|0\rangle + \beta|1\rangle$ and every measurement outcome `(i, j)`, applying
`bobRecovery b i j` to the normalized `(i, j)` post-measurement state produces
$(|i\rangle \otimes_3 |j\rangle) \otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)}
(\alpha|0\rangle + \beta|1\rangle)$, recovering Alice's input state on Bob's qubit. -/
theorem bobRecovery_teleportPostMeasurementState (b : OrthonormalBasis (Fin 8) ℂ ThreeQubit)
    {α β : ℂ} (h_norm : ‖α • ket0 + β • ket1‖ = 1) (i j : Fin 2) :
    bobRecovery b i j (teleportPostMeasurementState b α β i j) =
      tAux_B_A1A2 b (t3 (B0 i) (B0 j)) (α • ket0 + β • ket1) := by
  have ht := (isHilbertTensorProductOp_tAux_B_A1A2 b).vectorOp
  have hZX := LinearMap.congr_fun (pauliZX_comp_pauliXZ i j) (α • ket0 + β • ket1)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hZX
  rw [bobRecovery_def, teleportPostMeasurementState_eq b h_norm i j, opTensor_tmul ht,
    LinearMap.id_apply, hZX]

/-- Concrete non-vacuity specialization of the mixed-tensor teleportation protocol on the canonical
basis `B_C8` and the non-computational superposition input state `ketPlus`
($\alpha = \beta = 1/\sqrt{2}$). -/
theorem teleportation_ketPlus_B_C8 (i j : Fin 2) :
    let α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    ‖α • ket0 + α • ket1‖ = 1 ∧
      ⟪phi3 B_C8 α α, aliceJointProj B_C8 i j (phi3 B_C8 α α)⟫_ℂ = (1 / 4 : ℂ) ∧
      bobRecovery B_C8 i j (teleportPostMeasurementState B_C8 α α i j) =
        tAux_B_A1A2 B_C8 (t3 (B0 i) (B0 j)) ketPlus := by
  intro α
  have h_ketPlus : α • ket0 + α • ket1 = ketPlus := by rw [ketPlus_def, smul_add]
  have h_norm : ‖α • ket0 + α • ket1‖ = 1 := by rw [h_ketPlus, norm_ketPlus]
  refine ⟨h_norm, inner_phi3_aliceJointProj B_C8 h_norm i j, ?_⟩
  rw [bobRecovery_teleportPostMeasurementState B_C8 h_norm i j, h_ketPlus]

end Papers.arxiv_2106_15576
