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

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2106_15576.QubitGates
public import Papers.arxiv_2106_15576.UnitaryEquivalence
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordination of Quantum Gates, Projective Measurements, and Tensor Product Operators

This module formalizes Section 4 and Section 4.1 of Blair, Jacinto, and Alsing
(`arXiv:2106.15576v1`) under standard Lean axioms:

1. **Ordered-basis bridges and non-localizability of `CX` and `CZ`**: identifying `t1`, `t2`, `t3`
   with `basisTensorProductOp` on `B1`, `B2`, `B3`, and proving that `cxGate` and `czGate` are
   self-adjoint observables that are neither localizable nor local relative to any Hilbert-space
   tensor product operator `Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit`.
2. **Circuits `ct0a` and `ct0b`**: proving `CX (H ⊗₁ I) (|0⟩ ⊗₁ |0⟩) = |β₀₀⟩_{⊗₁}`, replacing `⊗₁`
   by `⊗₂` in `ct0a` gives `|β₀₀⟩_{⊗₂} = |+⟩ ⊗₁ |0⟩`, and eliminating `CX` under `⊗₂` in `ct0b`
   yields `(H ⊗₂ I) (|0⟩ ⊗₂ |0⟩) = |+⟩ ⊗₂ |0⟩ = |β₀₀⟩_{⊗₁}`.
3. **Coordinated projective measurements on `Q₂`**: defining `obsQ2_t1 = I ⊗₁ Z` and `obsQ2_t2 =
   I ⊗₂ Z = CX (I ⊗₁ Z) CX = Z ⊗₁ Z`, verifying their spectral projectors `projP_pos`, `projP_neg`
   and `projQ_pos`, `projQ_neg` as `QuantumInformation.IsProjectiveMeasurement` families onto the
   `±1` eigenspaces, computing the Born probabilities and post-measurement states on `bell00 t1`,
   and proving `errata_obsTn1_bell11_counterexample`.
4. **Localization of observable `S`**: defining `observableSPrime = CX ∘ S ∘ CX`, proving
   `observableSPrime = singleQubitK ⊗₁ I` and `errata_eq870_t3_counterexample`, deducing
   `observableS = singleQubitK ⊗₂ I` so `observableS` is `t2`-local and `t1`-localizable yet not
   `t1`-local, and proving `1` and `-1` are the exact eigenvalues of `observableS` and
   `observableSPrime`, each of multiplicity `2`.
5. **Four-qubit mid-circuit swap (`ct0c`)**: defining `FourQubit`, `B_C16`, `tReg`, `swapQ1Q1Prime`,
   and `swapQ2Q2Prime`, proving `(swapQ2Q2Prime ∘ₗ swapQ1Q1Prime) (tReg u v) = tReg v u`, and
   proving `ct0c_evolution` transferring `bell00 t1` into `t2 ketPlus ket0` on `(Q'₁, Q'₂)` while
   resetting `(Q₁, Q₂)` to `t1 ket0 ket0`.

## Source correspondence & errata

* `MultipleTensorProductOps.tex`, Section 4 (``, lines 455–458) and Section 4.1
  (``, ``, ``, ``, ``, lines
  460–1073).
* See `README.md#formalization-notes` for the two Section 4.1 typographic discrepancies verified
  by `errata_obsTn1_bell11_counterexample` and `errata_eq870_t3_counterexample`.
-/

public section

namespace Papers.arxiv_2106_15576

open scoped InnerProductSpace TensorProduct

/-! ### 1. Basis-Correspondence Bridges and Non-Localizability of `cxGate` and `czGate` -/

/-- `t1` equals `basisTensorProductOp B0 B0 B1 fin2ProdLexOrderIso`. -/
theorem t1_eq_basisTensorProductOp : t1 = basisTensorProductOp B0 B0 B1 fin2ProdLexOrderIso :=
  eq_basisTensorProductOp_of_basis B0 B0 B1 fin2ProdLexOrderIso t1_B0
/-- `t2` equals `basisTensorProductOp B0 B0 B2 fin2ProdLexOrderIso`. -/
theorem t2_eq_basisTensorProductOp : t2 = basisTensorProductOp B0 B0 B2 fin2ProdLexOrderIso :=
  eq_basisTensorProductOp_of_basis B0 B0 B2 fin2ProdLexOrderIso t2_B0
/-- `t3` equals `basisTensorProductOp B0 B0 B3 fin2ProdLexOrderIso`. -/
theorem t3_eq_basisTensorProductOp : t3 = basisTensorProductOp B0 B0 B3 fin2ProdLexOrderIso :=
  eq_basisTensorProductOp_of_basis B0 B0 B3 fin2ProdLexOrderIso t3_B0

private lemma finrank_qubit : Module.finrank ℂ Qubit = 2 := finrank_euclideanSpace_fin
private lemma finrank_twoQubit : Module.finrank ℂ TwoQubit = 4 := finrank_euclideanSpace_fin

/-- Self-adjointness of `cxGate` in the star algebra of endomorphisms. -/
theorem isSelfAdjoint_cxGate : IsSelfAdjoint cxGate := by
  rw [IsSelfAdjoint, LinearMap.star_eq_adjoint, adjoint_cxGate]
/-- Self-adjointness of `czGate` in the star algebra of endomorphisms. -/
theorem isSelfAdjoint_czGate : IsSelfAdjoint czGate := by
  rw [IsSelfAdjoint, LinearMap.star_eq_adjoint, adjoint_czGate]

/-- `cxGate` is not localizable relative to any Hilbert-space tensor product operator `t`. -/
theorem not_isLocalizableOp_cxGate {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) : ¬ IsLocalizableOp t cxGate :=
  not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two finrank_qubit finrank_qubit ht
    cxGate_comp_cxGate trace_cxGate
/-- `cxGate` is not local relative to any Hilbert-space tensor product operator `t`. -/
theorem not_isLocalOp_cxGate {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) : ¬ IsLocalOp t cxGate :=
  fun h ↦ not_isLocalizableOp_cxGate ht h.isLocalizableOp

/-- `czGate` is not localizable relative to any Hilbert-space tensor product operator `t`. -/
theorem not_isLocalizableOp_czGate {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) : ¬ IsLocalizableOp t czGate :=
  not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two finrank_qubit finrank_qubit ht
    czGate_comp_czGate trace_czGate
/-- `czGate` is not local relative to any Hilbert-space tensor product operator `t`. -/
theorem not_isLocalOp_czGate {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) : ¬ IsLocalOp t czGate :=
  fun h ↦ not_isLocalizableOp_czGate ht h.isLocalizableOp

/-- `cxGate` is non-localizable relative to any ordered orthonormal basis `b` of `TwoQubit`. -/
theorem not_isLocalizableOp_basisTensorProductOp_cxGate (b : OrthonormalBasis (Fin 4) ℂ TwoQubit) :
    ¬ IsLocalizableOp (basisTensorProductOp B0 B0 b fin2ProdLexOrderIso) cxGate :=
  not_isLocalizableOp_cxGate
    (isHilbertTensorProductOp_basisTensorProductOp B0 B0 b fin2ProdLexOrderIso)
/-- `czGate` is non-localizable relative to any ordered orthonormal basis `b` of `TwoQubit`. -/
theorem not_isLocalizableOp_basisTensorProductOp_czGate (b : OrthonormalBasis (Fin 4) ℂ TwoQubit) :
    ¬ IsLocalizableOp (basisTensorProductOp B0 B0 b fin2ProdLexOrderIso) czGate :=
  not_isLocalizableOp_czGate
    (isHilbertTensorProductOp_basisTensorProductOp B0 B0 b fin2ProdLexOrderIso)

/-! ### 2. Bell-Preparation Circuits `ct0a` and `ct0b` -/

/-- State of circuit `ct0a` under `t1` immediately after the Hadamard gate on `Q₁`. -/
theorem ct0a_after_hadamard_t1 :
    opTensor t1 hadamardGate LinearMap.id (t1 ket0 ket0) = t1 ketPlus ket0 := by
  rw [opTensor_tmul isHilbertTensorProductOp_t1.vectorOp, hadamardGate_ket0, LinearMap.id_apply]

/-- Output state of circuit `ct0a` under `t1`: `CX (H ⊗₁ I) (|0⟩ ⊗₁ |0⟩) = bell00 t1`. -/
theorem ct0a_output_t1 :
    cxGate (opTensor t1 hadamardGate LinearMap.id (t1 ket0 ket0)) = bell00 t1 := by
  rw [ct0a_after_hadamard_t1, ← bell00_t2_eq_t1_ketPlus_ket0, bell00_t1_eq_cxGate_bell00_t2]

/-- Output state of circuit `ct0a` when `t1` is replaced by `t2`: `bell00 t2` is formed. -/
theorem ct0a_output_t2 :
    cxGate (opTensor t2 hadamardGate LinearMap.id (t2 ket0 ket0)) = bell00 t2 := by
  rw [opTensor_tmul isHilbertTensorProductOp_t2.vectorOp, hadamardGate_ket0, LinearMap.id_apply,
    ← bell00_t1_eq_t2_ketPlus_ket0, bell00_t2_eq_cxGate_bell00_t1]
/-- Replacing `t1` by `t2` in circuit `ct0a` produces the `t1`-separable state `t1 ketPlus ket0`. -/
theorem ct0a_output_t2_eq_t1_ketPlus_ket0 :
    cxGate (opTensor t2 hadamardGate LinearMap.id (t2 ket0 ket0)) = t1 ketPlus ket0 := by
  rw [ct0a_output_t2, bell00_t2_eq_t1_ketPlus_ket0]

/-- In circuit `ct0b` (`CX` eliminated under `t2`), `(H ⊗₂ I) (|0⟩ ⊗₂ |0⟩) = |+⟩ ⊗₂ |0⟩`. -/
theorem ct0b_output_eq_t2_ketPlus_ket0 :
    opTensor t2 hadamardGate LinearMap.id (t2 ket0 ket0) = t2 ketPlus ket0 := by
  rw [opTensor_tmul isHilbertTensorProductOp_t2.vectorOp, hadamardGate_ket0, LinearMap.id_apply]
/-- Output state of circuit `ct0b`: eliminating `CX` while using `t2` produces `bell00 t1`. -/
theorem ct0b_output : opTensor t2 hadamardGate LinearMap.id (t2 ket0 ket0) = bell00 t1 := by
  rw [ct0b_output_eq_t2_ketPlus_ket0, bell00_t1_eq_t2_ketPlus_ket0]
/-- Basis reordering identity `|1⟩ ⊗₂ |0⟩ = |1⟩ ⊗₁ |1⟩` relating `ct0a` and `ct0b`. -/
theorem t2_ket1_ket0_eq_t1_ket1_ket1 : t2 ket1 ket0 = t1 ket1 ket1 := by
  rw [t2_ket1_ket0, t1_ket1_ket1]

/-! ### 3. Projective Measurements on `Q₂` and Discrepancy #1 Counterexample + Repair -/

/-- Two-qubit observable `I ⊗₁ Z` measuring `Q₂` in its computational basis under `t1`. -/
noncomputable def obsQ2_t1 : TwoQubit →ₗ[ℂ] TwoQubit := opTensor t1 LinearMap.id pauliZ
lemma obsQ2_t1_def : obsQ2_t1 = opTensor t1 LinearMap.id pauliZ := by rfl
/-- Projector-difference form `I ⊗₁ (|0⟩⟨0| - |1⟩⟨1|)` of `obsQ2_t1`. -/
theorem obsQ2_t1_eq_proj_diff : obsQ2_t1 = opTensor t1 LinearMap.id (proj0 - proj1) := by
  rw [obsQ2_t1_def, pauliZ_eq_proj0_sub_proj1]

/-- Two-qubit observable `I ⊗₂ Z` measuring `Q₂` in its computational basis under `t2`. -/
noncomputable def obsQ2_t2 : TwoQubit →ₗ[ℂ] TwoQubit := opTensor t2 LinearMap.id pauliZ
lemma obsQ2_t2_def : obsQ2_t2 = opTensor t2 LinearMap.id pauliZ := by rfl

/-- Unitary conjugation identity `I ⊗₂ Z = CX ∘ (I ⊗₁ Z) ∘ CX`. -/
theorem obsQ2_t2_eq_cxGate_conj : obsQ2_t2 = cxGate ∘ₗ obsQ2_t1 ∘ₗ cxGate := by
  have h := lem1_opTensor_unitary_conj isHilbertTensorProductOp_t1 isHilbertTensorProductOp_t2
    (W := ⟨cxGate, cxGate_mem_unitary⟩) t2_apply LinearMap.id pauliZ
  simpa [obsQ2_t2_def, obsQ2_t1_def, adjoint_cxGate] using h

/-- Factorization `I ⊗₂ Z = Z ⊗₁ Z` relative to `t1`. -/
theorem obsQ2_t2_eq_opTensor_t1_pauliZ : obsQ2_t2 = opTensor t1 pauliZ pauliZ := by
  have ht1 := isHilbertTensorProductOp_t1.vectorOp
  refine twoQubit_linearMap_ext ?_ ?_ ?_ ?_
  · rw [obsQ2_t2_eq_cxGate_conj, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_zero,
      ← t1_ket0_ket0, obsQ2_t1_def, opTensor_tmul ht1, opTensor_tmul ht1, LinearMap.id_apply,
      pauliZ_ket0, t1_ket0_ket0, cxGate_B1_zero]
  · rw [obsQ2_t2_eq_cxGate_conj, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_one,
      ← t1_ket0_ket1, obsQ2_t1_def, opTensor_tmul ht1, opTensor_tmul ht1, LinearMap.id_apply,
      pauliZ_ket0, pauliZ_ket1, map_neg, t1_ket0_ket1, map_neg, cxGate_B1_one]
  · nth_rw 2 [← t1_ket1_ket0]
    rw [obsQ2_t2_eq_cxGate_conj, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_two,
      ← t1_ket1_ket1, obsQ2_t1_def, opTensor_tmul ht1, opTensor_tmul ht1, LinearMap.id_apply,
      pauliZ_ket1, pauliZ_ket0, map_neg, t1_ket1_ket1, map_neg, cxGate_B1_three, t1.map_neg,
      LinearMap.neg_apply, t1_ket1_ket0]
  · nth_rw 2 [← t1_ket1_ket1]
    rw [obsQ2_t2_eq_cxGate_conj, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_three,
      ← t1_ket1_ket0, obsQ2_t1_def, opTensor_tmul ht1, opTensor_tmul ht1, LinearMap.id_apply,
      pauliZ_ket0, pauliZ_ket1, t1_ket1_ket0, cxGate_B1_two, t1.map_neg, LinearMap.neg_apply,
      map_neg, neg_neg, t1_ket1_ket1]

/-- Projector-difference form `(|0⟩⟨0| - |1⟩⟨1|) ⊗₁ (|0⟩⟨0| - |1⟩⟨1|)` of `obsQ2_t2`. -/
theorem obsQ2_t2_eq_opTensor_t1_proj_diff :
    obsQ2_t2 = opTensor t1 (proj0 - proj1) (proj0 - proj1) := by
  rw [obsQ2_t2_eq_opTensor_t1_pauliZ, pauliZ_eq_proj0_sub_proj1]

/-- Orthogonal spectral projector `P₁ = I ⊗₁ |0⟩⟨0|` onto the `+1` eigenspace of `obsQ2_t1`. -/
noncomputable def projP_pos : TwoQubit →ₗ[ℂ] TwoQubit := opTensor t1 LinearMap.id proj0
/-- Orthogonal spectral projector `P₋₁ = I ⊗₁ |1⟩⟨1|` onto the `-1` eigenspace of `obsQ2_t1`. -/
noncomputable def projP_neg : TwoQubit →ₗ[ℂ] TwoQubit := opTensor t1 LinearMap.id proj1
lemma projP_pos_def : projP_pos = opTensor t1 LinearMap.id proj0 := by rfl
lemma projP_neg_def : projP_neg = opTensor t1 LinearMap.id proj1 := by rfl

/-- Orthogonal spectral projector `Q₁ = (I + (I ⊗₂ Z)) / 2` onto the `+1` eigenspace of
`obsQ2_t2`. -/
noncomputable def projQ_pos : TwoQubit →ₗ[ℂ] TwoQubit := (1 / 2 : ℂ) • (LinearMap.id + obsQ2_t2)
/-- Orthogonal spectral projector `Q₋₁ = (I - (I ⊗₂ Z)) / 2` onto the `-1` eigenspace of
`obsQ2_t2`. -/
noncomputable def projQ_neg : TwoQubit →ₗ[ℂ] TwoQubit := (1 / 2 : ℂ) • (LinearMap.id - obsQ2_t2)
lemma projQ_pos_def : projQ_pos = (1 / 2 : ℂ) • (LinearMap.id + obsQ2_t2) := by rfl
lemma projQ_neg_def : projQ_neg = (1 / 2 : ℂ) • (LinearMap.id - obsQ2_t2) := by rfl

private lemma opTensor_id_add {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) (A B : Qubit →ₗ[ℂ] Qubit) :
    opTensor t LinearMap.id (A + B) = opTensor t LinearMap.id A + opTensor t LinearMap.id B :=
  ht.vectorOp.ext fun x y ↦ by simp [opTensor_tmul ht.vectorOp]
private lemma opTensor_id_sub {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) (A B : Qubit →ₗ[ℂ] Qubit) :
    opTensor t LinearMap.id (A - B) = opTensor t LinearMap.id A - opTensor t LinearMap.id B :=
  ht.vectorOp.ext fun x y ↦ by simp [opTensor_tmul ht.vectorOp]
private lemma opTensor_id_zero {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) : opTensor t LinearMap.id (0 : Qubit →ₗ[ℂ] Qubit) = 0 :=
  ht.vectorOp.ext fun x y ↦ by simp [opTensor_tmul ht.vectorOp]

/-- `projQ_pos` equals `I ⊗₂ |0⟩⟨0|`. -/
theorem projQ_pos_eq_opTensor_t2 : projQ_pos = opTensor t2 LinearMap.id proj0 := by
  have hid : (LinearMap.id : TwoQubit →ₗ[ℂ] TwoQubit) =
      opTensor t2 LinearMap.id proj0 + opTensor t2 LinearMap.id proj1 := by
    rw [← opTensor_id_add isHilbertTensorProductOp_t2, proj0_add_proj1,
      opTensor_id isHilbertTensorProductOp_t2.vectorOp]
  rw [projQ_pos_def, hid, obsQ2_t2_def, pauliZ_eq_proj0_sub_proj1,
    opTensor_id_sub isHilbertTensorProductOp_t2]
  ext v i; simp [smul_eq_mul]; ring
/-- `projQ_neg` equals `I ⊗₂ |1⟩⟨1|`. -/
theorem projQ_neg_eq_opTensor_t2 : projQ_neg = opTensor t2 LinearMap.id proj1 := by
  have hid : (LinearMap.id : TwoQubit →ₗ[ℂ] TwoQubit) =
      opTensor t2 LinearMap.id proj0 + opTensor t2 LinearMap.id proj1 := by
    rw [← opTensor_id_add isHilbertTensorProductOp_t2, proj0_add_proj1,
      opTensor_id isHilbertTensorProductOp_t2.vectorOp]
  rw [projQ_neg_def, hid, obsQ2_t2_def, pauliZ_eq_proj0_sub_proj1,
    opTensor_id_sub isHilbertTensorProductOp_t2]
  ext v i; simp [smul_eq_mul]; ring

/-- Spectral decomposition `obsQ2_t1 = projP_pos - projP_neg`. -/
theorem obsQ2_t1_eq_projP_sub : obsQ2_t1 = projP_pos - projP_neg := by
  rw [obsQ2_t1_eq_proj_diff, opTensor_id_sub isHilbertTensorProductOp_t1, projP_pos_def,
    projP_neg_def]
/-- Completeness relation `projP_pos + projP_neg = LinearMap.id`. -/
@[simp] theorem projP_pos_add_projP_neg : projP_pos + projP_neg = LinearMap.id := by
  rw [projP_pos_def, projP_neg_def, ← opTensor_id_add isHilbertTensorProductOp_t1,
    proj0_add_proj1, opTensor_id isHilbertTensorProductOp_t1.vectorOp]
/-- Spectral decomposition `obsQ2_t2 = projQ_pos - projQ_neg`. -/
theorem obsQ2_t2_eq_projQ_sub : obsQ2_t2 = projQ_pos - projQ_neg := by
  rw [projQ_pos_def, projQ_neg_def]; ext v i; simp [smul_eq_mul]; ring
/-- Completeness relation `projQ_pos + projQ_neg = LinearMap.id`. -/
@[simp] theorem projQ_pos_add_projQ_neg : projQ_pos + projQ_neg = LinearMap.id := by
  rw [projQ_pos_def, projQ_neg_def]; ext v i; simp [smul_eq_mul]; ring

private lemma isStarProjection_opTensor_id {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit}
    (ht : IsHilbertTensorProductOp t) {p : Qubit →ₗ[ℂ] Qubit}
    (hp_idem : p ∘ₗ p = p) (hp_adj : LinearMap.adjoint p = p) :
    IsStarProjection (opTensor t LinearMap.id p) :=
  ⟨by change (opTensor t LinearMap.id p) ∘ₗ (opTensor t LinearMap.id p) = opTensor t LinearMap.id p
      rw [opTensor_comp ht.vectorOp, LinearMap.id_comp, hp_idem],
   by rw [IsSelfAdjoint, LinearMap.star_eq_adjoint, opTensor_adjoint ht, LinearMap.adjoint_id,
        hp_adj]⟩

theorem isStarProjection_projP_pos : IsStarProjection projP_pos :=
  projP_pos_def ▸ isStarProjection_opTensor_id isHilbertTensorProductOp_t1
    proj0_comp_proj0 adjoint_proj0
theorem isStarProjection_projP_neg : IsStarProjection projP_neg :=
  projP_neg_def ▸ isStarProjection_opTensor_id isHilbertTensorProductOp_t1
    proj1_comp_proj1 adjoint_proj1
theorem isStarProjection_projQ_pos : IsStarProjection projQ_pos :=
  projQ_pos_eq_opTensor_t2 ▸ isStarProjection_opTensor_id isHilbertTensorProductOp_t2
    proj0_comp_proj0 adjoint_proj0
theorem isStarProjection_projQ_neg : IsStarProjection projQ_neg :=
  projQ_neg_eq_opTensor_t2 ▸ isStarProjection_opTensor_id isHilbertTensorProductOp_t2
    proj1_comp_proj1 adjoint_proj1

@[simp] theorem projP_pos_mul_projP_neg : projP_pos * projP_neg = 0 := by
  change projP_pos ∘ₗ projP_neg = 0
  rw [projP_pos_def, projP_neg_def, opTensor_comp isHilbertTensorProductOp_t1.vectorOp,
    LinearMap.id_comp, proj0_comp_proj1, opTensor_id_zero isHilbertTensorProductOp_t1]
@[simp] theorem projP_neg_mul_projP_pos : projP_neg * projP_pos = 0 := by
  change projP_neg ∘ₗ projP_pos = 0
  rw [projP_pos_def, projP_neg_def, opTensor_comp isHilbertTensorProductOp_t1.vectorOp,
    LinearMap.id_comp, proj1_comp_proj0, opTensor_id_zero isHilbertTensorProductOp_t1]
@[simp] theorem projQ_pos_mul_projQ_neg : projQ_pos * projQ_neg = 0 := by
  change projQ_pos ∘ₗ projQ_neg = 0
  rw [projQ_pos_eq_opTensor_t2, projQ_neg_eq_opTensor_t2,
    opTensor_comp isHilbertTensorProductOp_t2.vectorOp, LinearMap.id_comp, proj0_comp_proj1,
    opTensor_id_zero isHilbertTensorProductOp_t2]
@[simp] theorem projQ_neg_mul_projQ_pos : projQ_neg * projQ_pos = 0 := by
  change projQ_neg ∘ₗ projQ_pos = 0
  rw [projQ_pos_eq_opTensor_t2, projQ_neg_eq_opTensor_t2,
    opTensor_comp isHilbertTensorProductOp_t2.vectorOp, LinearMap.id_comp, proj1_comp_proj0,
    opTensor_id_zero isHilbertTensorProductOp_t2]

private lemma range_spectral_projectors {A Ppos Pneg : TwoQubit →ₗ[ℂ] TwoQubit}
    (hsum : Ppos + Pneg = LinearMap.id) (hsub : A = Ppos - Pneg)
    (hpos : IsStarProjection Ppos) (hneg : IsStarProjection Pneg)
    (horth₁ : Ppos * Pneg = 0) (horth₂ : Pneg * Ppos = 0) :
    LinearMap.range Ppos = Module.End.eigenspace A 1 ∧
      LinearMap.range Pneg = Module.End.eigenspace A (-1) := by
  have hidem₁ : ∀ x, Ppos (Ppos x) = Ppos x := LinearMap.congr_fun hpos.isIdempotentElem
  have hidem₂ : ∀ x, Pneg (Pneg x) = Pneg x := LinearMap.congr_fun hneg.isIdempotentElem
  have hz₁ : ∀ x, Ppos (Pneg x) = 0 := LinearMap.congr_fun horth₁
  have hz₂ : ∀ x, Pneg (Ppos x) = 0 := LinearMap.congr_fun horth₂
  have hsum_v : ∀ x, Ppos x + Pneg x = x := LinearMap.congr_fun hsum
  constructor
  · ext v; rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, one_smul]
    refine ⟨by rintro ⟨w, rfl⟩; rw [hsub, LinearMap.sub_apply, hidem₁, hz₂, sub_zero], fun hv ↦ ?_⟩
    refine ⟨v, ?_⟩
    have hsub_v : Ppos v - Pneg v = v := by rw [← LinearMap.sub_apply, ← hsub, hv]
    ext i; have h1 := congr_arg (fun w : TwoQubit ↦ w.ofLp i) (hsum_v v)
    have h2 := congr_arg (fun w : TwoQubit ↦ w.ofLp i) hsub_v
    simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2; linear_combination (h1 + h2) / 2
  · ext v; rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, neg_one_smul]
    refine ⟨by rintro ⟨w, rfl⟩; rw [hsub, LinearMap.sub_apply, hz₁, hidem₂, zero_sub], fun hv ↦ ?_⟩
    refine ⟨v, ?_⟩
    have hsub_v : Ppos v - Pneg v = -v := by rw [← LinearMap.sub_apply, ← hsub, hv]
    ext i; have h1 := congr_arg (fun w : TwoQubit ↦ w.ofLp i) (hsum_v v)
    have h2 := congr_arg (fun w : TwoQubit ↦ w.ofLp i) hsub_v
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at h1 h2
    linear_combination (h1 - h2) / 2

/-- `projP_pos` projects onto the `+1` eigenspace of `obsQ2_t1`. -/
theorem range_projP_pos_eq_eigenspace :
    LinearMap.range projP_pos = Module.End.eigenspace obsQ2_t1 1 :=
  (range_spectral_projectors projP_pos_add_projP_neg obsQ2_t1_eq_projP_sub
    isStarProjection_projP_pos isStarProjection_projP_neg
    projP_pos_mul_projP_neg projP_neg_mul_projP_pos).1
/-- `projP_neg` projects onto the `-1` eigenspace of `obsQ2_t1`. -/
theorem range_projP_neg_eq_eigenspace :
    LinearMap.range projP_neg = Module.End.eigenspace obsQ2_t1 (-1) :=
  (range_spectral_projectors projP_pos_add_projP_neg obsQ2_t1_eq_projP_sub
    isStarProjection_projP_pos isStarProjection_projP_neg
    projP_pos_mul_projP_neg projP_neg_mul_projP_pos).2
/-- `projQ_pos` projects onto the `+1` eigenspace of `obsQ2_t2`. -/
theorem range_projQ_pos_eq_eigenspace :
    LinearMap.range projQ_pos = Module.End.eigenspace obsQ2_t2 1 :=
  (range_spectral_projectors projQ_pos_add_projQ_neg obsQ2_t2_eq_projQ_sub
    isStarProjection_projQ_pos isStarProjection_projQ_neg
    projQ_pos_mul_projQ_neg projQ_neg_mul_projQ_pos).1
/-- `projQ_neg` projects onto the `-1` eigenspace of `obsQ2_t2`. -/
theorem range_projQ_neg_eq_eigenspace :
    LinearMap.range projQ_neg = Module.End.eigenspace obsQ2_t2 (-1) :=
  (range_spectral_projectors projQ_pos_add_projQ_neg obsQ2_t2_eq_projQ_sub
    isStarProjection_projQ_pos isStarProjection_projQ_neg
    projQ_pos_mul_projQ_neg projQ_neg_mul_projQ_pos).2

/-- Two-outcome projective measurement `{P₁, P₋₁}` for `obsQ2_t1`, indexed by `Bool`. -/
noncomputable def projMeasurementP : Bool →₀ (TwoQubit →ₗ[ℂ] TwoQubit) :=
  Finsupp.equivFunOnFinite.symm fun b ↦ if b then projP_pos else projP_neg
lemma projMeasurementP_def :
    projMeasurementP = Finsupp.equivFunOnFinite.symm fun b ↦ if b then projP_pos else projP_neg :=
  by rfl
@[simp] lemma projMeasurementP_apply (b : Bool) :
    projMeasurementP b = if b then projP_pos else projP_neg := by simp [projMeasurementP_def]

/-- Two-outcome projective measurement `{Q₁, Q₋₁}` for `obsQ2_t2`, indexed by `Bool`. -/
noncomputable def projMeasurementQ : Bool →₀ (TwoQubit →ₗ[ℂ] TwoQubit) :=
  Finsupp.equivFunOnFinite.symm fun b ↦ if b then projQ_pos else projQ_neg
lemma projMeasurementQ_def :
    projMeasurementQ = Finsupp.equivFunOnFinite.symm fun b ↦ if b then projQ_pos else projQ_neg :=
  by rfl
@[simp] lemma projMeasurementQ_apply (b : Bool) :
    projMeasurementQ b = if b then projQ_pos else projQ_neg := by simp [projMeasurementQ_def]

private lemma isProjectiveMeasurement_bool_pair {Ppos Pneg : TwoQubit →ₗ[ℂ] TwoQubit}
    (hpos : IsStarProjection Ppos) (hneg : IsStarProjection Pneg)
    (h₁ : Ppos * Pneg = 0) (h₂ : Pneg * Ppos = 0) (hsum : Ppos + Pneg = LinearMap.id) :
    QuantumInformation.IsProjectiveMeasurement
      (Finsupp.equivFunOnFinite.symm fun b : Bool ↦ if b then Ppos else Pneg) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun b ↦ by cases b <;> simp [hpos, hneg], fun u v huv ↦ ?_, ?_⟩
  · cases u <;> cases v
    · exact absurd rfl huv
    · simpa using h₂
    · simpa using h₁
    · exact absurd rfl huv
  · rw [Finsupp.equivFunOnFinite_symm_sum, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, hsum]; rfl

/-- `projMeasurementP` is a valid `QuantumInformation.IsProjectiveMeasurement` on `TwoQubit`. -/
theorem isProjectiveMeasurement_projMeasurementP :
    QuantumInformation.IsProjectiveMeasurement projMeasurementP :=
  projMeasurementP_def ▸ isProjectiveMeasurement_bool_pair isStarProjection_projP_pos
    isStarProjection_projP_neg projP_pos_mul_projP_neg projP_neg_mul_projP_pos
    projP_pos_add_projP_neg
/-- `projMeasurementQ` is a valid `QuantumInformation.IsProjectiveMeasurement` on `TwoQubit`. -/
theorem isProjectiveMeasurement_projMeasurementQ :
    QuantumInformation.IsProjectiveMeasurement projMeasurementQ :=
  projMeasurementQ_def ▸ isProjectiveMeasurement_bool_pair isStarProjection_projQ_pos
    isStarProjection_projQ_neg projQ_pos_mul_projQ_neg projQ_neg_mul_projQ_pos
    projQ_pos_add_projQ_neg

/-- Normalized Lüders post-measurement state `(P ψ) / √(Re ⟪ψ, P ψ⟫)` when `0 < (⟪ψ, P ψ⟫_ℂ).re`. -/
noncomputable def postMeasurementState (P : TwoQubit →ₗ[ℂ] TwoQubit) (ψ : TwoQubit) : TwoQubit :=
  ((1 / Real.sqrt (⟪ψ, P ψ⟫_ℂ).re : ℝ) : ℂ) • P ψ
lemma postMeasurementState_def (P : TwoQubit →ₗ[ℂ] TwoQubit) (ψ : TwoQubit) :
    postMeasurementState P ψ = ((1 / Real.sqrt (⟪ψ, P ψ⟫_ℂ).re : ℝ) : ℂ) • P ψ := by rfl

/-- When `P` is an orthogonal projection and `0 < (⟪ψ, P ψ⟫_ℂ).re`, `postMeasurementState P ψ` has
unit norm. -/
theorem norm_postMeasurementState {P : TwoQubit →ₗ[ℂ] TwoQubit} {ψ : TwoQubit}
    (hP : IsStarProjection P) (hpos : 0 < (⟪ψ, P ψ⟫_ℂ).re) :
    ‖postMeasurementState P ψ‖ = 1 := by
  have hadj : LinearMap.adjoint P = P := by rw [← LinearMap.star_eq_adjoint]; exact hP.isSelfAdjoint
  have hidem : P (P ψ) = P ψ := LinearMap.congr_fun hP.isIdempotentElem ψ
  have hinner : ⟪ψ, P ψ⟫_ℂ = ((‖P ψ‖ : ℝ) : ℂ) ^ 2 := by
    calc ⟪ψ, P ψ⟫_ℂ = ⟪ψ, LinearMap.adjoint P (P ψ)⟫_ℂ := by rw [hadj, hidem]
      _ = ⟪P ψ, P ψ⟫_ℂ := LinearMap.adjoint_inner_right P ψ (P ψ)
      _ = ((‖P ψ‖ : ℝ) : ℂ) ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
  have hre : (⟪ψ, P ψ⟫_ℂ).re = ‖P ψ‖ ^ 2 := by rw [hinner, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_pos : 0 < ‖P ψ‖ := by
    by_contra hle; have hzero : ‖P ψ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [hre, hzero] at hpos; norm_num at hpos
  rw [postMeasurementState_def, norm_smul, Complex.norm_real, hre,
    Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact one_div_mul_cancel (ne_of_gt hnorm_pos)

private lemma inv_sqrt_two_sq_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  rw [hr]; norm_num

private lemma sqrt_half_eq_inv_sqrt_two : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Action of `projP_pos` on `bell00 t1`. -/
theorem projP_pos_bell00_t1 :
    projP_pos (bell00 t1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • t1 ket0 ket0 := by
  rw [projP_pos_def, bell00_apply, map_smul, map_add,
    opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
    opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
    LinearMap.id_apply, LinearMap.id_apply, proj0_ket0, proj0_ket1, map_zero, add_zero]
/-- Action of `projP_neg` on `bell00 t1`. -/
theorem projP_neg_bell00_t1 :
    projP_neg (bell00 t1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • t1 ket1 ket1 := by
  rw [projP_neg_def, bell00_apply, map_smul, map_add,
    opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
    opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
    LinearMap.id_apply, LinearMap.id_apply, proj1_ket0, proj1_ket1, map_zero, zero_add]

/-- Born probability `⟪bell00 t1, projP_pos (bell00 t1)⟫ = 1 / 2` in circuit `ct0a`. -/
theorem inner_bell00_t1_projP_pos : ⟪bell00 t1, projP_pos (bell00 t1)⟫_ℂ = (1 / 2 : ℂ) := by
  rw [projP_pos_bell00_t1, bell00_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_add_left, isHilbertTensorProductOp_t1.inner_tmul,
    isHilbertTensorProductOp_t1.inner_tmul, inner_ket0_self, inner_ket1_ket0]
  linear_combination inv_sqrt_two_sq_complex
/-- Born probability `⟪bell00 t1, projP_neg (bell00 t1)⟫ = 1 / 2` in circuit `ct0a`. -/
theorem inner_bell00_t1_projP_neg : ⟪bell00 t1, projP_neg (bell00 t1)⟫_ℂ = (1 / 2 : ℂ) := by
  rw [projP_neg_bell00_t1, bell00_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_add_left, isHilbertTensorProductOp_t1.inner_tmul,
    isHilbertTensorProductOp_t1.inner_tmul, inner_ket0_ket1, inner_ket1_self]
  linear_combination inv_sqrt_two_sq_complex

/-- Strict positivity guard `0 < (⟪bell00 t1, projP_pos (bell00 t1)⟫_ℂ).re`. -/
theorem re_inner_bell00_t1_projP_pos_pos : 0 < (⟪bell00 t1, projP_pos (bell00 t1)⟫_ℂ).re := by
  rw [inner_bell00_t1_projP_pos]; norm_num
/-- Strict positivity guard `0 < (⟪bell00 t1, projP_neg (bell00 t1)⟫_ℂ).re`. -/
theorem re_inner_bell00_t1_projP_neg_pos : 0 < (⟪bell00 t1, projP_neg (bell00 t1)⟫_ℂ).re := by
  rw [inner_bell00_t1_projP_neg]; norm_num

/-- Normalization denominator `√(Re ⟪bell00 t1, projP_pos (bell00 t1)⟫) = 1 / √2` in `ct0a`. -/
theorem sqrt_re_inner_bell00_t1_projP_pos :
    Real.sqrt ((⟪bell00 t1, projP_pos (bell00 t1)⟫_ℂ).re) = 1 / Real.sqrt 2 := by
  have hre : (⟪bell00 t1, projP_pos (bell00 t1)⟫_ℂ).re = 1 / 2 := by
    rw [inner_bell00_t1_projP_pos]; norm_num
  rw [hre, sqrt_half_eq_inv_sqrt_two]
/-- Normalization denominator `√(Re ⟪bell00 t1, projP_neg (bell00 t1)⟫) = 1 / √2` in `ct0a`. -/
theorem sqrt_re_inner_bell00_t1_projP_neg :
    Real.sqrt ((⟪bell00 t1, projP_neg (bell00 t1)⟫_ℂ).re) = 1 / Real.sqrt 2 := by
  have hre : (⟪bell00 t1, projP_neg (bell00 t1)⟫_ℂ).re = 1 / 2 := by
    rw [inner_bell00_t1_projP_neg]; norm_num
  rw [hre, sqrt_half_eq_inv_sqrt_two]

/-- `+1`-outcome post-measurement state `|0⟩ ⊗₁ |0⟩` for `obsQ2_t1` on `bell00 t1` in `ct0a`. -/
theorem postMeasurementState_projP_pos_bell00_t1 :
    postMeasurementState projP_pos (bell00 t1) = t1 ket0 ket0 := by
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hcancel : (1 / (1 / Real.sqrt 2) : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 := by field_simp [hne]
  rw [postMeasurementState_def, sqrt_re_inner_bell00_t1_projP_pos, projP_pos_bell00_t1, smul_smul,
    ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_smul]
/-- `-1`-outcome post-measurement state `|1⟩ ⊗₁ |1⟩` for `obsQ2_t1` on `bell00 t1` in `ct0a`. -/
theorem postMeasurementState_projP_neg_bell00_t1 :
    postMeasurementState projP_neg (bell00 t1) = t1 ket1 ket1 := by
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hcancel : (1 / (1 / Real.sqrt 2) : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 := by field_simp [hne]
  rw [postMeasurementState_def, sqrt_re_inner_bell00_t1_projP_neg, projP_neg_bell00_t1, smul_smul,
    ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_smul]

/-- `bell00 t1` is fixed by `projQ_pos` in circuit `ct0b`. -/
@[simp] theorem projQ_pos_bell00_t1 : projQ_pos (bell00 t1) = bell00 t1 := by
  rw [projQ_pos_eq_opTensor_t2, bell00_t1_eq_t2_ketPlus_ket0,
    opTensor_tmul isHilbertTensorProductOp_t2.vectorOp, LinearMap.id_apply, proj0_ket0]
/-- Unit Born probability `⟪bell00 t1, projQ_pos (bell00 t1)⟫ = 1` in circuit `ct0b`. -/
theorem inner_bell00_t1_projQ_pos : ⟪bell00 t1, projQ_pos (bell00 t1)⟫_ℂ = 1 := by
  rw [projQ_pos_bell00_t1, inner_self_eq_norm_sq_to_K, norm_bell00 isHilbertTensorProductOp_t1]
  simp
/-- Strict positivity guard `0 < (⟪bell00 t1, projQ_pos (bell00 t1)⟫_ℂ).re` in `ct0b`. -/
theorem re_inner_bell00_t1_projQ_pos_pos : 0 < (⟪bell00 t1, projQ_pos (bell00 t1)⟫_ℂ).re := by
  rw [inner_bell00_t1_projQ_pos]; norm_num
/-- `+1`-outcome post-measurement state on `bell00 t1` in `ct0b` equals `bell00 t1`. -/
theorem postMeasurementState_projQ_pos_bell00_t1 :
    postMeasurementState projQ_pos (bell00 t1) = bell00 t1 := by
  rw [postMeasurementState_def, inner_bell00_t1_projQ_pos, projQ_pos_bell00_t1]; simp

/-- The `-1` spectral projector `projQ_neg` annihilates `bell00 t1` in circuit `ct0b`. -/
@[simp] theorem projQ_neg_bell00_t1 : projQ_neg (bell00 t1) = 0 := by
  rw [projQ_neg_eq_opTensor_t2, bell00_t1_eq_t2_ketPlus_ket0,
    opTensor_tmul isHilbertTensorProductOp_t2.vectorOp, LinearMap.id_apply, proj1_ket0, map_zero]
/-- Zero Born probability `⟪bell00 t1, projQ_neg (bell00 t1)⟫ = 0` on `bell00 t1` in `ct0b`. -/
theorem inner_bell00_t1_projQ_neg : ⟪bell00 t1, projQ_neg (bell00 t1)⟫_ℂ = 0 := by
  rw [projQ_neg_bell00_t1, inner_zero_right]

/-- Counterexample for `README.md#formalization-notes` Item 1: evaluated literally on `bell11 t1`,
`projQ_neg` fixes
`bell11 t1` with Born probability `1` and normalization denominator `1 ≠ 0` rather than
vanishing. -/
theorem errata_obsTn1_bell11_counterexample :
    projQ_neg (bell11 t1) = bell11 t1 ∧
      ⟪bell11 t1, projQ_neg (bell11 t1)⟫_ℂ = 1 ∧
      Real.sqrt ((⟪bell11 t1, projQ_neg (bell11 t1)⟫_ℂ).re) = 1 := by
  have hobs : obsQ2_t2 (bell11 t1) = -bell11 t1 := by
    rw [obsQ2_t2_eq_opTensor_t1_pauliZ, bell11_apply, map_smul, map_sub,
      opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
      opTensor_tmul isHilbertTensorProductOp_t1.vectorOp,
      pauliZ_ket0, pauliZ_ket1, map_neg, t1.map_neg, LinearMap.neg_apply]
    ext i; fin_cases i <;> simp [smul_eq_mul]
  have hproj : projQ_neg (bell11 t1) = bell11 t1 := by
    rw [projQ_neg_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hobs]
    ext i; simp [smul_eq_mul]; ring
  have hinner : ⟪bell11 t1, projQ_neg (bell11 t1)⟫_ℂ = 1 := by
    rw [hproj, ← B3_one_eq_bell11_t1, inner_self_eq_norm_sq_to_K, B3.orthonormal.1 1]; simp
  refine ⟨hproj, hinner, ?_⟩
  rw [hinner]; simp

/-! ### 4. Localization of Observable `S` and Discrepancy #2 Counterexample + Repair -/

/-- Conjugated two-qubit observable `S' = CX ∘ S ∘ CX`. -/
noncomputable def observableSPrime : TwoQubit →ₗ[ℂ] TwoQubit := cxGate ∘ₗ observableS ∘ₗ cxGate
lemma observableSPrime_def : observableSPrime = cxGate ∘ₗ observableS ∘ₗ cxGate := by rfl

/-- Repaired factorization `S' = (|-⟩⟨0| - |+⟩⟨1|) ⊗₁ I` relative to `t1`. -/
theorem observableSPrime_eq_opTensor_t1 :
    observableSPrime = opTensor t1 singleQubitK LinearMap.id := by
  have ht1 := isHilbertTensorProductOp_t1.vectorOp
  refine twoQubit_linearMap_ext ?_ ?_ ?_ ?_
  · rw [observableSPrime_def, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_zero,
      observableS_B1_zero, map_smul, map_sub, cxGate_B1_zero, cxGate_B1_three, ← t1_ket0_ket0,
      opTensor_tmul ht1, singleQubitK_ket0, LinearMap.id_apply, ketMinus_def]
    simp
  · rw [observableSPrime_def, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_one,
      observableS_B1_one, map_smul, map_sub, cxGate_B1_one, cxGate_B1_two, ← t1_ket0_ket1,
      opTensor_tmul ht1, singleQubitK_ket0, LinearMap.id_apply, ketMinus_def]
    simp
  · rw [observableSPrime_def, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_two,
      observableS_B1_three, map_neg, map_smul, map_add, cxGate_B1_zero, cxGate_B1_three,
      ← t1_ket1_ket0, opTensor_tmul ht1, singleQubitK_ket1, LinearMap.id_apply, ketPlus_def]
    simp
  · rw [observableSPrime_def, LinearMap.comp_apply, LinearMap.comp_apply, cxGate_B1_three,
      observableS_B1_two, map_neg, map_smul, map_add, cxGate_B1_one, cxGate_B1_two,
      ← t1_ket1_ket1, opTensor_tmul ht1, singleQubitK_ket1, LinearMap.id_apply, ketPlus_def]
    simp

@[simp] theorem observableSPrime_comp_observableSPrime :
    observableSPrime ∘ₗ observableSPrime = LinearMap.id := by
  rw [observableSPrime_eq_opTensor_t1, opTensor_comp isHilbertTensorProductOp_t1.vectorOp,
    singleQubitK_comp_singleQubitK, LinearMap.id_comp,
    opTensor_id isHilbertTensorProductOp_t1.vectorOp]
@[simp] theorem adjoint_observableSPrime : LinearMap.adjoint observableSPrime = observableSPrime :=
  by rw [observableSPrime_eq_opTensor_t1, opTensor_adjoint isHilbertTensorProductOp_t1,
       adjoint_singleQubitK, LinearMap.adjoint_id]

/-- Factorization `S = (|-⟩⟨0| - |+⟩⟨1|) ⊗₂ I` relative to `t2`. -/
theorem observableS_eq_opTensor_t2 : observableS = opTensor t2 singleQubitK LinearMap.id := by
  refine (cor_lem1_local_iff isHilbertTensorProductOp_t1 isHilbertTensorProductOp_t2
    (W := ⟨cxGate, cxGate_mem_unitary⟩) t2_apply observableS singleQubitK LinearMap.id).mp ?_
  simpa [observableSPrime_def, adjoint_cxGate] using observableSPrime_eq_opTensor_t1

/-- `observableS` is local with respect to `t2`. -/
theorem isLocalOp_t2_observableS : IsLocalOp t2 observableS :=
  isLocalOp_iff.mpr ⟨singleQubitK, LinearMap.id, observableS_eq_opTensor_t2⟩
/-- `observableS` is localizable with respect to `t1`. -/
theorem isLocalizableOp_t1_observableS : IsLocalizableOp t1 observableS :=
  (isLocalizableOp_iff_of_hilbertTensorProductOp isHilbertTensorProductOp_t1
    isHilbertTensorProductOp_t2 observableS).mpr isLocalOp_t2_observableS.isLocalizableOp

/-- `observableS` is not local with respect to `t1`, providing an explicit localizable non-local
two-qubit gate/observable. -/
theorem not_isLocalOp_t1_observableS : ¬ IsLocalOp t1 observableS := by
  rw [isLocalOp_iff]; rintro ⟨L₁, L₂, hS⟩
  have hv := LinearMap.congr_fun hS (B1 0)
  rw [← t1_ket0_ket0, opTensor_tmul isHilbertTensorProductOp_t1.vectorOp, t1_ket0_ket0,
    observableS_B1_zero] at hv
  have h0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) = (L₁ ket0).ofLp 0 * (L₂ ket0).ofLp 0 := by
    simpa using congr_arg (fun w : TwoQubit ↦ w.ofLp 0) hv
  have h1 : (0 : ℂ) = (L₁ ket0).ofLp 0 * (L₂ ket0).ofLp 1 := by
    simpa using congr_arg (fun w : TwoQubit ↦ w.ofLp 1) hv
  have h2 : (0 : ℂ) = (L₁ ket0).ofLp 1 * (L₂ ket0).ofLp 0 := by
    simpa using congr_arg (fun w : TwoQubit ↦ w.ofLp 2) hv
  have h3 : -((1 / Real.sqrt 2 : ℝ) : ℂ) = (L₁ ket0).ofLp 1 * (L₂ ket0).ofLp 1 := by
    simpa using congr_arg (fun w : TwoQubit ↦ w.ofLp 3) hv
  have hprod : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 :=
    (congrArg₂ (· * ·) h0 h3).trans <| by
      calc ((L₁ ket0).ofLp 0 * (L₂ ket0).ofLp 0) * ((L₁ ket0).ofLp 1 * (L₂ ket0).ofLp 1) =
          ((L₁ ket0).ofLp 0 * (L₂ ket0).ofLp 1) * ((L₁ ket0).ofLp 1 * (L₂ ket0).ofLp 0) := by ring
        _ = 0 := by rw [← h1, ← h2, mul_zero]
  have hhalf : -(1 / 2 : ℂ) = 0 := by linear_combination hprod + inv_sqrt_two_sq_complex
  norm_num at hhalf

/-- Counterexample for `README.md#formalization-notes` Item 2: `observableSPrime` does not equal
`opTensor t3 singleQubitK LinearMap.id` (evaluated on `B1 0`). -/
theorem errata_eq870_t3_counterexample :
    observableSPrime ≠ opTensor t3 singleQubitK LinearMap.id := by
  intro h
  have hv := congr_arg (fun w : TwoQubit ↦ w.ofLp 0) (LinearMap.congr_fun h (B1 0))
  have hb10 : B1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (t3 ket0 ket0 - t3 ket1 ket1) := by
    rw [t3_ket0_ket0, t3_ket1_ket1, B3_apply_eq_observableS_B1, B3_apply_eq_observableS_B1,
      ← map_sub, ← map_smul, ← observableS_B1_zero, observableS_observableS]
  have hlhs : (observableSPrime (B1 0)).ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [observableSPrime_eq_opTensor_t1, ← t1_ket0_ket0,
      opTensor_tmul isHilbertTensorProductOp_t1.vectorOp, singleQubitK_ket0, LinearMap.id_apply,
      ketMinus_def]
    simp
  have hrhs : (opTensor t3 singleQubitK LinearMap.id (B1 0)).ofLp 0 = 0 := by
    rw [hb10, map_smul, map_sub, opTensor_tmul isHilbertTensorProductOp_t3.vectorOp,
      opTensor_tmul isHilbertTensorProductOp_t3.vectorOp, singleQubitK_ket0, singleQubitK_ket1,
      LinearMap.id_apply, LinearMap.id_apply, ketMinus_def, ketPlus_def]
    simp [B3_apply_eq_observableS_B1, observableS_B1_zero, observableS_B1_one,
      observableS_B1_two, observableS_B1_three, B1_ofLp, smul_eq_mul]
  rw [hlhs, hrhs] at hv
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  exact hne hv

private lemma finrank_eigenspaces_opTensor_singleQubitK
    {t : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit} (ht : IsHilbertTensorProductOp t) :
    Module.finrank ℂ (Module.End.eigenspace (opTensor t singleQubitK LinearMap.id) 1) = 2 ∧
      Module.finrank ℂ (Module.End.eigenspace (opTensor t singleQubitK LinearMap.id) (-1)) = 2 := by
  let A : TwoQubit →ₗ[ℂ] TwoQubit := opTensor t singleQubitK LinearMap.id
  have h_two_le (μ : ℂ) (u : Qubit) (hu : u ≠ 0) (heig : singleQubitK u = μ • u) :
      2 ≤ Module.finrank ℂ (Module.End.eigenspace A μ) := by
    let f : Qubit →ₗ[ℂ] Module.End.eigenspace A μ :=
      (t u).codRestrict (Module.End.eigenspace A μ) fun y ↦ by
        rw [Module.End.mem_eigenspace_iff]; simp [A, opTensor_tmul ht.vectorOp, heig]
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
      have hty : t u y = 0 := by simpa [f] using congr_arg Subtype.val (LinearMap.mem_ker.mp hy)
      have hnorm := congr_arg norm hty
      rw [ht.norm_tmul, norm_zero] at hnorm
      exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left (norm_ne_zero_iff.mpr hu))
    simpa [finrank_qubit] using LinearMap.finrank_le_finrank_of_injective hf_inj
  have hle_pos : 2 ≤ Module.finrank ℂ (Module.End.eigenspace A 1) := by
    refine h_two_le 1 (ket0 + ketMinus) (fun h0 ↦ ?_) (by simp [add_comm])
    have h := congr_arg (fun w : Qubit ↦ (w.ofLp 0).re) h0; simp [ketMinus_def] at h
    have hpos : 0 < (1 : ℝ) + Real.sqrt 2 / 2 := by positivity
    linarith
  have hle_neg : 2 ≤ Module.finrank ℂ (Module.End.eigenspace A (-1)) := by
    refine h_two_le (-1) (ket0 - ketMinus) (fun h0 ↦ ?_) (by simp [sub_eq_add_neg, add_comm])
    have h := congr_arg (fun w : Qubit ↦ (w.ofLp 1).re) h0; simp [ketMinus_def] at h
  have hinf : Module.End.eigenspace A 1 ⊓ Module.End.eigenspace A (-1) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hv1, hv2⟩
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hv2
    have hv12 : v = -v := hv1.symm.trans hv2
    have htwo : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 2 [hv12]; exact add_neg_cancel v
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hsum_eq := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace A 1) (Module.End.eigenspace A (-1))
  rw [hinf, finrank_bot, add_zero] at hsum_eq
  have hsup_le : Module.finrank ℂ
      ↑(Module.End.eigenspace A 1 ⊔ Module.End.eigenspace A (-1)) ≤ 4 := by
    simpa [finrank_twoQubit] using Submodule.finrank_le
      (Module.End.eigenspace A 1 ⊔ Module.End.eigenspace A (-1))
  change Module.finrank ℂ (Module.End.eigenspace A 1) = 2 ∧
    Module.finrank ℂ (Module.End.eigenspace A (-1)) = 2
  omega

/-- The `+1` eigenspace of `observableS` has dimension `2`. -/
theorem finrank_eigenspace_observableS_one :
    Module.finrank ℂ (Module.End.eigenspace observableS 1) = 2 :=
  observableS_eq_opTensor_t2 ▸
    (finrank_eigenspaces_opTensor_singleQubitK isHilbertTensorProductOp_t2).1
/-- The `-1` eigenspace of `observableS` has dimension `2`. -/
theorem finrank_eigenspace_observableS_neg_one :
    Module.finrank ℂ (Module.End.eigenspace observableS (-1)) = 2 :=
  observableS_eq_opTensor_t2 ▸
    (finrank_eigenspaces_opTensor_singleQubitK isHilbertTensorProductOp_t2).2
/-- The `+1` eigenspace of `observableSPrime` has dimension `2`. -/
theorem finrank_eigenspace_observableSPrime_one :
    Module.finrank ℂ (Module.End.eigenspace observableSPrime 1) = 2 :=
  observableSPrime_eq_opTensor_t1 ▸
    (finrank_eigenspaces_opTensor_singleQubitK isHilbertTensorProductOp_t1).1
/-- The `-1` eigenspace of `observableSPrime` has dimension `2`. -/
theorem finrank_eigenspace_observableSPrime_neg_one :
    Module.finrank ℂ (Module.End.eigenspace observableSPrime (-1)) = 2 :=
  observableSPrime_eq_opTensor_t1 ▸
    (finrank_eigenspaces_opTensor_singleQubitK isHilbertTensorProductOp_t1).2

private lemma hasEigenvalue_iff_of_involution {A : TwoQubit →ₗ[ℂ] TwoQubit}
    (hinv : A ∘ₗ A = LinearMap.id)
    (h1 : Module.finrank ℂ (Module.End.eigenspace A 1) = 2)
    (hneg1 : Module.finrank ℂ (Module.End.eigenspace A (-1)) = 2) (μ : ℂ) :
    Module.End.HasEigenvalue A μ ↔ μ = 1 ∨ μ = -1 := by
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    have hex : ∃ v ∈ Module.End.eigenspace A μ, v ≠ 0 := by
      by_contra! hall; exact hne (Submodule.eq_bot_iff _ |>.mpr hall)
    obtain ⟨v, hv_mem, hv_ne⟩ := hex
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hsq : (μ ^ 2 - 1) • v = 0 := by
      rw [sub_smul, one_smul, sq, mul_smul, ← hv_mem, ← map_smul, ← hv_mem,
        ← LinearMap.comp_apply, hinv, LinearMap.id_apply, sub_self]
    have hmul : (μ - 1) * (μ + 1) = 0 := by
      linear_combination (smul_eq_zero.mp hsq).resolve_right hv_ne
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> intro hbot
    · rw [hbot, finrank_bot] at h1; norm_num at h1
    · rw [hbot, finrank_bot] at hneg1; norm_num at hneg1

/-- The eigenvalues of `observableS` are precisely `1` and `-1`. -/
theorem hasEigenvalue_observableS_iff (μ : ℂ) :
    Module.End.HasEigenvalue observableS μ ↔ μ = 1 ∨ μ = -1 :=
  hasEigenvalue_iff_of_involution observableS_comp_observableS
    finrank_eigenspace_observableS_one finrank_eigenspace_observableS_neg_one μ
/-- The eigenvalues of `observableSPrime` are precisely `1` and `-1`. -/
theorem hasEigenvalue_observableSPrime_iff (μ : ℂ) :
    Module.End.HasEigenvalue observableSPrime μ ↔ μ = 1 ∨ μ = -1 :=
  hasEigenvalue_iff_of_involution observableSPrime_comp_observableSPrime
    finrank_eigenspace_observableSPrime_one finrank_eigenspace_observableSPrime_neg_one μ

/-- Recovery of eigenstates of `observableS` from eigenstates of `observableSPrime` via `cxGate`. -/
theorem mem_eigenspace_observableS_iff (μ : ℂ) (v : TwoQubit) :
    v ∈ Module.End.eigenspace observableS μ ↔
      cxGate v ∈ Module.End.eigenspace observableSPrime μ := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, observableSPrime_def,
    LinearMap.comp_apply, LinearMap.comp_apply, cxGate_cxGate]
  refine ⟨fun hv ↦ by rw [hv, map_smul], fun hv ↦ ?_⟩
  calc observableS v = cxGate (cxGate (observableS v)) := (cxGate_cxGate _).symm
    _ = cxGate (μ • cxGate v) := by rw [hv]
    _ = μ • v := by rw [map_smul, cxGate_cxGate]

/-! ### 5. Four-Qubit Mid-Circuit Swap (`ct0c`) -/

/-- Canonical four-qubit state space $\mathbb{C}^{16}$. -/
abbrev FourQubit : Type := EuclideanSpace ℂ (Fin 16)
/-- Standard ordered orthonormal basis of `FourQubit`. -/
noncomputable def B_C16 : OrthonormalBasis (Fin 16) ℂ FourQubit :=
  EuclideanSpace.basisFun (Fin 16) ℂ
lemma B_C16_def : B_C16 = EuclideanSpace.basisFun (Fin 16) ℂ := by rfl

/-- Lexicographic order isomorphism `(Fin 4 ×ₗ Fin 4) ≃o Fin 16` sending `(a, b) ↦ 4 a + b`. -/
def fin4ProdLexOrderIso : (Fin 4 ×ₗ Fin 4) ≃o Fin 16 where
  toFun p := ⟨4 * (ofLex p).1.val + (ofLex p).2.val, by omega⟩
  invFun k := toLex (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)
  left_inv p := by apply ofLex.injective; ext <;> simp; omega
  right_inv k := by ext; simp; omega
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, Fin.le_iff_val_le_val, Fin.lt_def, Prod.Lex.le_iff, Fin.ext_iff]
    omega

/-- Inter-register Hilbert-space tensor product operator combining `(Q₁, Q₂)` and `(Q'₁, Q'₂)`. -/
noncomputable def tReg : TwoQubit →ₗ[ℂ] TwoQubit →ₗ[ℂ] FourQubit :=
  basisTensorProductOp B1 B1 B_C16 fin4ProdLexOrderIso
lemma tReg_def : tReg = basisTensorProductOp B1 B1 B_C16 fin4ProdLexOrderIso := by rfl
@[simp] theorem tReg_B1 (a b : Fin 4) :
    tReg (B1 a) (B1 b) = B_C16 ⟨4 * a.val + b.val, by omega⟩ := by
  rw [tReg_def, basisTensorProductOp_apply_basis]; rfl
/-- `tReg` is a Hilbert-space tensor product operator of type `TwoQubit × TwoQubit → FourQubit`. -/
theorem isHilbertTensorProductOp_tReg : IsHilbertTensorProductOp tReg := by
  rw [tReg_def]; exact isHilbertTensorProductOp_basisTensorProductOp B1 B1 B_C16 fin4ProdLexOrderIso

/-- Binary four-qubit basis index `8 i₁ + 4 i₂ + 2 j₁ + j₂` for `(i₁, i₂, j₁, j₂) ∈ (Fin 2)⁴`. -/
def fourQubitIndex (i₁ i₂ j₁ j₂ : Fin 2) : Fin 16 :=
  ⟨8 * i₁.val + 4 * i₂.val + 2 * j₁.val + j₂.val, by omega⟩
@[simp] lemma val_fourQubitIndex (i₁ i₂ j₁ j₂ : Fin 2) :
    (fourQubitIndex i₁ i₂ j₁ j₂).val = 8 * i₁.val + 4 * i₂.val + 2 * j₁.val + j₂.val := by rfl

/-- Computational-basis index permutation swapping `i₁ ↔ j₁` in `8 i₁ + 4 i₂ + 2 j₁ + j₂`. -/
def swapQ1Q1PrimePerm : Equiv.Perm (Fin 16) where
  toFun k := ⟨8 * ((k.val / 2) % 2) + 4 * ((k.val / 4) % 2) + 2 * (k.val / 8) + k.val % 2,
    by omega⟩
  invFun k := ⟨8 * ((k.val / 2) % 2) + 4 * ((k.val / 4) % 2) + 2 * (k.val / 8) + k.val % 2,
    by omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv k := by fin_cases k <;> decide
/-- Computational-basis index permutation swapping `i₂ ↔ j₂` in `8 i₁ + 4 i₂ + 2 j₁ + j₂`. -/
def swapQ2Q2PrimePerm : Equiv.Perm (Fin 16) where
  toFun k := ⟨8 * (k.val / 8) + 4 * (k.val % 2) + 2 * ((k.val / 2) % 2) + (k.val / 4) % 2,
    by omega⟩
  invFun k := ⟨8 * (k.val / 8) + 4 * (k.val % 2) + 2 * ((k.val / 2) % 2) + (k.val / 4) % 2,
    by omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv k := by fin_cases k <;> decide

@[simp] lemma swapQ1Q1PrimePerm_symm : swapQ1Q1PrimePerm.symm = swapQ1Q1PrimePerm := by rfl
@[simp] lemma swapQ2Q2PrimePerm_symm : swapQ2Q2PrimePerm.symm = swapQ2Q2PrimePerm := by rfl

/-- Cross-register single-qubit swap gate exchanging `Q₁` and `Q'₁`. -/
noncomputable def swapQ1Q1Prime : FourQubit →ₗ[ℂ] FourQubit :=
  (B_C16.equiv B_C16 swapQ1Q1PrimePerm).toLinearMap
/-- Cross-register single-qubit swap gate exchanging `Q₂` and `Q'₂`. -/
noncomputable def swapQ2Q2Prime : FourQubit →ₗ[ℂ] FourQubit :=
  (B_C16.equiv B_C16 swapQ2Q2PrimePerm).toLinearMap
lemma swapQ1Q1Prime_def : swapQ1Q1Prime = (B_C16.equiv B_C16 swapQ1Q1PrimePerm).toLinearMap := by
  rfl
lemma swapQ2Q2Prime_def : swapQ2Q2Prime = (B_C16.equiv B_C16 swapQ2Q2PrimePerm).toLinearMap := by
  rfl

@[simp] theorem swapQ1Q1Prime_B_C16 (k : Fin 16) :
    swapQ1Q1Prime (B_C16 k) = B_C16 (swapQ1Q1PrimePerm k) := by
  rw [swapQ1Q1Prime_def]; exact B_C16.equiv_apply_basis B_C16 swapQ1Q1PrimePerm k
@[simp] theorem swapQ2Q2Prime_B_C16 (k : Fin 16) :
    swapQ2Q2Prime (B_C16 k) = B_C16 (swapQ2Q2PrimePerm k) := by
  rw [swapQ2Q2Prime_def]; exact B_C16.equiv_apply_basis B_C16 swapQ2Q2PrimePerm k

/-- Action of `swapQ1Q1Prime` on four-qubit basis indices `8 i₁ + 4 i₂ + 2 j₁ + j₂`. -/
theorem swapQ1Q1Prime_fourQubitIndex (i₁ i₂ j₁ j₂ : Fin 2) :
    swapQ1Q1Prime (B_C16 (fourQubitIndex i₁ i₂ j₁ j₂)) =
      B_C16 (fourQubitIndex j₁ i₂ i₁ j₂) := by
  rw [swapQ1Q1Prime_B_C16]; congr 1
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
/-- Action of `swapQ2Q2Prime` on four-qubit basis indices `8 i₁ + 4 i₂ + 2 j₁ + j₂`. -/
theorem swapQ2Q2Prime_fourQubitIndex (i₁ i₂ j₁ j₂ : Fin 2) :
    swapQ2Q2Prime (B_C16 (fourQubitIndex i₁ i₂ j₁ j₂)) =
      B_C16 (fourQubitIndex i₁ j₂ j₁ i₂) := by
  rw [swapQ2Q2Prime_B_C16]; congr 1
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- `swapQ1Q1Prime` is unitary on `FourQubit`. -/
theorem swapQ1Q1Prime_mem_unitary : swapQ1Q1Prime ∈ unitary (FourQubit →ₗ[ℂ] FourQubit) := by
  rw [swapQ1Q1Prime_def, ← coe_unitaryOfIsometryEquiv]; exact (unitaryOfIsometryEquiv _).2
/-- `swapQ2Q2Prime` is unitary on `FourQubit`. -/
theorem swapQ2Q2Prime_mem_unitary : swapQ2Q2Prime ∈ unitary (FourQubit →ₗ[ℂ] FourQubit) := by
  rw [swapQ2Q2Prime_def, ← coe_unitaryOfIsometryEquiv]; exact (unitaryOfIsometryEquiv _).2

/-- `swapQ1Q1Prime` is self-adjoint. -/
@[simp] theorem adjoint_swapQ1Q1Prime : LinearMap.adjoint swapQ1Q1Prime = swapQ1Q1Prime := by
  rw [swapQ1Q1Prime_def, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    OrthonormalBasis.equiv_symm, swapQ1Q1PrimePerm_symm]
/-- `swapQ2Q2Prime` is self-adjoint. -/
@[simp] theorem adjoint_swapQ2Q2Prime : LinearMap.adjoint swapQ2Q2Prime = swapQ2Q2Prime := by
  rw [swapQ2Q2Prime_def, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    OrthonormalBasis.equiv_symm, swapQ2Q2PrimePerm_symm]

/-- Applying `swapQ1Q1Prime` followed by `swapQ2Q2Prime` swaps the two two-qubit registers on every
product state `tReg u v`. -/
theorem swapQ2Q2Prime_comp_swapQ1Q1Prime_tReg (u v : TwoQubit) :
    (swapQ2Q2Prime ∘ₗ swapQ1Q1Prime) (tReg u v) = tReg v u := by
  have hbilin : tReg.compr₂ (swapQ2Q2Prime ∘ₗ swapQ1Q1Prime) = tReg.flip := by
    refine B1.toBasis.ext fun a ↦ B1.toBasis.ext fun b ↦ ?_
    have ha : B1.toBasis a = B1 a := rfl
    have hb : B1.toBasis b = B1 b := rfl
    rw [ha, hb, LinearMap.compr₂_apply, LinearMap.flip_apply, tReg_B1, tReg_B1,
      LinearMap.comp_apply, swapQ1Q1Prime_B_C16, swapQ2Q2Prime_B_C16]
    congr 1; fin_cases a <;> fin_cases b <;> decide
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin u) v
@[simp] theorem swapQ2Q2Prime_swapQ1Q1Prime_tReg (u v : TwoQubit) :
    swapQ2Q2Prime (swapQ1Q1Prime (tReg u v)) = tReg v u :=
  swapQ2Q2Prime_comp_swapQ1Q1Prime_tReg u v

/-- Ordered four-gate list of the mid-circuit swap circuit `ct0c`. -/
noncomputable def ct0cGates : List (FourQubit →ₗ[ℂ] FourQubit) :=
  [opTensor tReg (opTensor t1 hadamardGate LinearMap.id) LinearMap.id,
   opTensor tReg cxGate LinearMap.id, swapQ1Q1Prime, swapQ2Q2Prime]
lemma ct0cGates_def :
    ct0cGates =
      [opTensor tReg (opTensor t1 hadamardGate LinearMap.id) LinearMap.id,
       opTensor tReg cxGate LinearMap.id, swapQ1Q1Prime, swapQ2Q2Prime] := by rfl

/-- Full evolution of circuit `ct0c`: starting from `tReg (t1 ket0 ket0) (t2 ket0 ket0)`, applying
`H` then `CX` on the top register produces `tReg (bell00 t1) (t2 ket0 ket0)`, and applying
`swapQ1Q1Prime` followed by `swapQ2Q2Prime` yields `tReg (t1 ket0 ket0) (t2 ketPlus ket0)`. -/
theorem ct0c_evolution :
    opTensor tReg cxGate LinearMap.id
        (opTensor tReg (opTensor t1 hadamardGate LinearMap.id) LinearMap.id
          (tReg (t1 ket0 ket0) (t2 ket0 ket0))) =
      tReg (bell00 t1) (t2 ket0 ket0) ∧
    evolveCircuit ct0cGates (tReg (t1 ket0 ket0) (t2 ket0 ket0)) =
      tReg (t1 ket0 ket0) (t2 ketPlus ket0) := by
  have hprep :
      opTensor tReg cxGate LinearMap.id
          (opTensor tReg (opTensor t1 hadamardGate LinearMap.id) LinearMap.id
            (tReg (t1 ket0 ket0) (t2 ket0 ket0))) =
        tReg (bell00 t1) (t2 ket0 ket0) := by
    rw [opTensor_tmul isHilbertTensorProductOp_tReg.vectorOp,
      opTensor_tmul isHilbertTensorProductOp_tReg.vectorOp, LinearMap.id_apply,
      LinearMap.id_apply, ct0a_output_t1]
  refine ⟨hprep, ?_⟩
  rw [ct0cGates_def, evolveCircuit_cons, evolveCircuit_cons, evolveCircuit_cons,
    evolveCircuit_cons, evolveCircuit_nil, hprep, swapQ2Q2Prime_swapQ1Q1Prime_tReg,
    t2_ket0_ket0, ← t1_ket0_ket0, bell00_t1_eq_t2_ketPlus_ket0]

end Papers.arxiv_2106_15576
