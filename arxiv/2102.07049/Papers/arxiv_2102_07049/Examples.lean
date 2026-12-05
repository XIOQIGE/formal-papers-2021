module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luther Rinehart, "Eigenstates of C*-Algebras", arXiv:2102.07049,
https://arxiv.org/abs/2102.07049. Original paper copyright (c) 2021 Luther Rinehart, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Papers.arxiv_2102_07049.FunctionalCalculus
public import Papers.arxiv_2102_07049.Projections

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples (`arXiv:2102.07049`)

This module instantiates the definitions and main theorems of `Papers.arxiv_2102_07049` on
the concrete noncommutative unital $C^*$-algebra `B2 := EuclideanSpace ℂ (Fin 2) →L[ℂ]
EuclideanSpace ℂ (Fin 2)` of bounded operators on `ℂ²`:

* **Joint non-vacuity witness (`Papers.arxiv_2102_07049.joint_nonvacuity_witness_B2`)**:
  constructs a nontrivial star projection `projE0 : B2` (`projE0 ≠ 0`, `projE0 ≠ 1`), eigenstates
  `stateE0`, `stateE1` with eigenvalues `1` and `0`, establishes their linear independence,
  orthogonality, and functional-calculus eigenvalue behavior, and exhibits a non-eigenstate
  `stateEPlus` (`stateEPlus projE0 = 1 / 2`) whose Lüders projection `projState projE0
  stateEPlus` is a genuine state and eigenstate of `projE0` with eigenvalue `1`.
* **Source discrepancy counterexamples**:
  * `Papers.arxiv_2102_07049.erratum_thm8_projState_not_state`: demonstrates on `B2` with
    `projE0` and `stateE1` that `E p = 0` occurs for nontrivial projections and pure states, so
    `projState p E` fails to be a state without the repaired hypothesis `E p ≠ 0`.
  * `Papers.arxiv_2102_07049.erratum_thm5_proof_one_notMem_spectrum`: demonstrates on `B2` with
    `x = y = projE0` that `0 ∈ spectrum ℂ y` need not imply `1 ∈ spectrum ℂ (y - 1)` (the sharp
    repaired claim is `-1 ∈ spectrum ℂ (y - 1)`).

## Main declarations

* `Papers.arxiv_2102_07049.H2`, `Papers.arxiv_2102_07049.B2`,
  `Papers.arxiv_2102_07049.projE0`
* `Papers.arxiv_2102_07049.stateE0`, `Papers.arxiv_2102_07049.stateE1`,
  `Papers.arxiv_2102_07049.stateEPlus`
* `Papers.arxiv_2102_07049.joint_nonvacuity_witness_B2`
* `Papers.arxiv_2102_07049.erratum_thm8_projState_not_state`
* `Papers.arxiv_2102_07049.erratum_thm5_proof_one_notMem_spectrum`

## Source correspondence

All references are to `main.tex` (`arXiv:2102.07049`):
* Theorem 5 (``, line 65):
  `Papers.arxiv_2102_07049.erratum_thm5_proof_one_notMem_spectrum`.
* Theorem 8 (lines 93–103): `Papers.arxiv_2102_07049.erratum_thm8_projState_not_state`.

## Formalization Notes

Documents and disproves the two compiled-source discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_07049

open scoped ComplexOrder CStarAlgebra InnerProductSpace

section IntendedDomainWitness

/-- Two-dimensional complex Hilbert space `ℂ²`. -/
abbrev H2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Noncommutative unital $C^*$-algebra `ℬ(ℂ²)` of bounded operators on `ℂ²`. -/
abbrev B2 : Type := H2 →L[ℂ] H2

/-- First standard basis vector of `H2`. -/
noncomputable def e0 : H2 := EuclideanSpace.basisFun (Fin 2) ℂ 0

/-- Second standard basis vector of `H2`. -/
noncomputable def e1 : H2 := EuclideanSpace.basisFun (Fin 2) ℂ 1

/-- Superposition unit vector `(1 / √2) • (e0 + e1)` in `H2`. -/
noncomputable def ePlus : H2 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (e0 + e1)

/-- Norm of `e0` equals `1`. -/
theorem norm_e0 : ‖e0‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0

/-- Norm of `e1` equals `1`. -/
theorem norm_e1 : ‖e1‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 1

private lemma inner_e0_e0 : ⟪e0, e0⟫_ℂ = 1 := by
  simp [e0]

private lemma inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simpa [e0, e1, h01] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal) 0 1

private lemma inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa [e0, e1, h10] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal) 1 0

private lemma inner_e1_e1 : ⟪e1, e1⟫_ℂ = 1 := by
  simp [e1]

/-- Norm of `ePlus` equals `1`. -/
theorem norm_ePlus : ‖ePlus‖ = 1 := by
  have hsq_c : ⟪ePlus, ePlus⟫_ℂ = 1 := by
    simp only [ePlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_e0_e0, inner_e0_e1, inner_e1_e0, inner_e1_e1, Complex.conj_ofReal]
    have hr : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + 0) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (0 + 1)) =
        (((1 / Real.sqrt 2) ^ 2 * 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hr, one_div, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num),
      Complex.ofReal_one]
  rw [inner_self_eq_norm_sq_to_K] at hsq_c
  norm_cast at hsq_c
  have hsq : ‖ePlus‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp hsq_c
  nlinarith [norm_nonneg ePlus]

/-- Rank-one orthogonal projection onto `ℂ • e0` in `B2`. -/
noncomputable def projE0 : B2 :=
  ContinuousLinearMap.smulRight (innerSL ℂ e0) e0

/-- Evaluation formula for `Papers.arxiv_2102_07049.projE0`. -/
@[simp, grind =]
theorem projE0_apply (x : H2) : projE0 x = ⟪e0, x⟫_ℂ • e0 := by
  rfl

/-- `projE0` fixes `e0`. -/
theorem projE0_e0 : projE0 e0 = e0 := by
  rw [projE0_apply, inner_e0_e0, one_smul]

/-- `projE0` annihilates `e1`. -/
theorem projE0_e1 : projE0 e1 = 0 := by
  rw [projE0_apply, inner_e0_e1, zero_smul]

/-- `projE0` is a star projection in `B2`. -/
theorem isStarProjection_projE0 : IsStarProjection projE0 := by
  refine (isStarProjection_iff projE0).mpr ⟨?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, projE0_apply, projE0_apply, inner_smul_right, inner_e0_e0, mul_one]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff projE0 projE0).mpr fun x y ↦ ?_).symm
    rw [projE0_apply, projE0_apply, inner_smul_left, inner_smul_right,
      ← inner_conj_symm x e0, mul_comm]

/-- `projE0` is nonzero. -/
theorem projE0_ne_zero : projE0 ≠ 0 := by
  intro h0
  have he : projE0 e0 = 0 := by rw [h0, zero_apply]
  rw [projE0_e0] at he
  have hnorm := norm_e0
  rw [he, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `projE0` is not the identity operator on `H2`. -/
theorem projE0_ne_one : projE0 ≠ 1 := by
  intro h1
  have he : projE0 e1 = e1 := by rw [h1, one_apply_eq_self]
  rw [projE0_e1] at he
  have hnorm := norm_e1
  rw [← he, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Vector state associated with `e0` and the identity representation on `B2`. -/
noncomputable def stateE0 : WeakDual ℂ B2 :=
  vectorState (StarAlgHom.id ℂ B2) e0

/-- Vector state associated with `e1` and the identity representation on `B2`. -/
noncomputable def stateE1 : WeakDual ℂ B2 :=
  vectorState (StarAlgHom.id ℂ B2) e1

/-- Vector state associated with `ePlus` and the identity representation on `B2`. -/
noncomputable def stateEPlus : WeakDual ℂ B2 :=
  vectorState (StarAlgHom.id ℂ B2) ePlus

/-- `stateE0` is an eigenstate of `projE0` with eigenvalue `1`. -/
theorem isEigenstate_stateE0 : IsEigenstate stateE0 projE0 1 := by
  rw [stateE0, isEigenstate_vectorState_iff _ norm_e0]
  simp only [StarAlgHom.coe_id, id_eq, one_smul, projE0_e0]

/-- `stateE1` is an eigenstate of `projE0` with eigenvalue `0`. -/
theorem isEigenstate_stateE1 : IsEigenstate stateE1 projE0 0 := by
  rw [stateE1, isEigenstate_vectorState_iff _ norm_e1]
  simp only [StarAlgHom.coe_id, id_eq, zero_smul, projE0_e1]

/-- Evaluating `stateEPlus` at `projE0` gives `1 / 2`. -/
theorem stateEPlus_apply_projE0 : stateEPlus projE0 = (1 / 2 : ℂ) := by
  rw [stateEPlus, vectorState_apply, StarAlgHom.coe_id, id_eq, projE0_apply]
  simp only [ePlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_e0_e0, inner_e0_e1, inner_e1_e0, Complex.conj_ofReal]
  have hr : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + 0) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + 0)) =
      (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hr, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

/-- Joint non-vacuity witness on the genuine noncommutative unital $C^*$-algebra `B2`:
verifies nontrivial projection properties, simultaneous eigenstates with distinct eigenvalues
`1` and `0`, spectral membership, linear independence, orthogonality, functional calculus
eigenvector action, and nontrivial projection-state collapse (`stateEPlus` with `E p = 1 / 2 ≠ 0`
projects to an eigenstate `projState projE0 stateEPlus ≠ stateEPlus`). -/
theorem joint_nonvacuity_witness_B2 :
    IsStarProjection projE0 ∧ projE0 ≠ 0 ∧ projE0 ≠ 1 ∧
      IsEigenstate stateE0 projE0 1 ∧ (1 : ℂ) ∈ spectrum ℂ projE0 ∧
      IsEigenstate stateE1 projE0 0 ∧ (0 : ℂ) ∈ spectrum ℂ projE0 ∧
      LinearIndependent ℂ ![stateE0, stateE1] ∧
      IsOrthogonalFunctional
        (stateToPositiveContinuousLinearMap stateE0 isEigenstate_stateE0.mem_stateSpace)
        (stateToPositiveContinuousLinearMap stateE1 isEigenstate_stateE1.mem_stateSpace) ∧
      stateEPlus ∈ TauCeti.stateSpace B2 ∧ stateEPlus projE0 = (1 / 2 : ℂ) ∧
      stateEPlus projE0 ≠ 0 ∧
      projState projE0 stateEPlus ∈ TauCeti.stateSpace B2 ∧
      IsEigenstate (projState projE0 stateEPlus) projE0 1 ∧
      projState projE0 stateEPlus ≠ stateEPlus ∧
      projState projE0 stateE0 = stateE0 := by
  have hE0 := isEigenstate_stateE0
  have hE1 := isEigenstate_stateE1
  have hEPlus := vectorState_mem_stateSpace (StarAlgHom.id ℂ B2) norm_ePlus
  have hEp_val : stateEPlus projE0 = (1 / 2 : ℂ) := stateEPlus_apply_projE0
  have hEp_ne : stateEPlus projE0 ≠ 0 := by
    rw [hEp_val]
    norm_num
  have hμ_inj : Function.Injective ![(1 : ℂ), 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hEig_fin : ∀ i : Fin 2, IsEigenstate (![stateE0, stateE1] i) projE0 (![(1 : ℂ), 0] i) := by
    intro i
    fin_cases i
    · exact hE0
    · exact hE1
  have hli := linearIndependent_of_isEigenstate hEig_fin hμ_inj
  have horth := isOrthogonalFunctional_of_isEigenstate isStarProjection_projE0.isSelfAdjoint
    hE0 hE1 one_ne_zero
  have hproj_state := projState_mem_stateSpace isStarProjection_projE0 hEPlus hEp_ne
  have hproj_eig := projState_isEigenstate_one isStarProjection_projE0 hEPlus hEp_ne
  have hproj_ne : projState projE0 stateEPlus ≠ stateEPlus := by
    intro heq
    have h1 : stateEPlus projE0 = 1 :=
      (projState_eq_self_iff_apply_eq_one isStarProjection_projE0 hEPlus).mp heq
    rw [hEp_val] at h1
    norm_num at h1
  have hproj_E0 : projState projE0 stateE0 = stateE0 :=
    (projState_eq_self_iff_isEigenstate isStarProjection_projE0 hE0.mem_stateSpace).mpr hE0
  exact ⟨isStarProjection_projE0, projE0_ne_zero, projE0_ne_one, hE0, hE0.mem_spectrum,
    hE1, hE1.mem_spectrum, hli, horth, hEPlus, hEp_val, hEp_ne, hproj_state, hproj_eig,
    hproj_ne, hproj_E0⟩

/-- Functional calculus instantiation on `B2`: for every continuous function
`f : C(spectrum ℂ projE0, ℂ)`, `stateE0` is an eigenstate of
`cfcHom isStarProjection_projE0.isSelfAdjoint.isStarNormal f` with eigenvalue
`f ⟨1, isEigenstate_stateE0.mem_spectrum⟩`. -/
theorem isEigenstate_stateE0_cfcHom (f : C(spectrum ℂ projE0, ℂ)) :
    IsEigenstate stateE0 (cfcHom isStarProjection_projE0.isSelfAdjoint.isStarNormal f)
      (f ⟨1, isEigenstate_stateE0.mem_spectrum⟩) :=
  isEigenstate_cfcHom isStarProjection_projE0.isSelfAdjoint isEigenstate_stateE0 f

end IntendedDomainWitness

section ErrataCounterexamples

/-- Witness on `B2` showing that `E p ≠ 0` is necessary for the projected functional
`projState p E` to be a state: for the nontrivial star projection `projE0` and pure state
`stateE1`, we have `stateE1 projE0 = 0`, and `projState projE0 stateE1` vanishes identically and
therefore does not belong to `TauCeti.stateSpace B2`. -/
theorem erratum_thm8_projState_not_state :
    ∃ (p : B2) (E : WeakDual ℂ B2),
      IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
        E ∈ TauCeti.stateSpace B2 ∧ E p = 0 ∧ projState p E ∉ TauCeti.stateSpace B2 := by
  refine ⟨projE0, stateE1, isStarProjection_projE0, projE0_ne_zero, projE0_ne_one,
    isEigenstate_stateE1.mem_stateSpace, isEigenstate_stateE1.apply_self, fun hmem ↦ ?_⟩
  have h1 := TauCeti.map_one_of_mem_stateSpace hmem
  rw [projState_apply, isEigenstate_stateE1.apply_self, div_zero] at h1
  exact zero_ne_one h1

/-- Witness on `B2` showing that `0 ∈ spectrum ℂ y` for `y ∈ leftIdealGen (x - 0)` need not
imply `1 ∈ spectrum ℂ (y - 1)`: taking `x = y = projE0`, we have `IsSelfAdjoint x`,
`0 ∈ spectrum ℂ x`, `y ∈ leftIdealGen (x - algebraMap ℂ B2 0)`, and `0 ∈ spectrum ℂ y`, yet
`1 ∉ spectrum ℂ (y - 1)` while `-1 ∈ spectrum ℂ (y - 1)`. -/
theorem erratum_thm5_proof_one_notMem_spectrum :
    ∃ (x y : B2),
      IsSelfAdjoint x ∧ (0 : ℂ) ∈ spectrum ℂ x ∧
        y ∈ leftIdealGen (x - algebraMap ℂ B2 0) ∧
        (0 : ℂ) ∈ spectrum ℂ y ∧
        (1 : ℂ) ∉ spectrum ℂ (y - 1) ∧
        (-1 : ℂ) ∈ spectrum ℂ (y - 1) := by
  refine ⟨projE0, projE0, isStarProjection_projE0.isSelfAdjoint,
    isEigenstate_stateE1.mem_spectrum, mem_leftIdealGen_iff.mpr ⟨1, by simp⟩,
    isEigenstate_stateE1.mem_spectrum, ?_,
    neg_one_mem_spectrum_sub_one_of_zero_mem isEigenstate_stateE1.mem_spectrum⟩
  rw [spectrum.mem_iff, not_not]
  let w : B2 := (1 / 2 : ℂ) • (1 : B2) + (1 / 2 : ℂ) • projE0
  have hidem : projE0 * projE0 = projE0 := isStarProjection_projE0.isIdempotentElem.eq
  have htwo : (1 : B2) - (projE0 - 1) = (2 : ℂ) • (1 : B2) - projE0 := by
    rw [show (2 : ℂ) • (1 : B2) = (1 : B2) + (1 : B2) by rw [← two_smul ℂ (1 : B2)]]
    abel
  have hleft : w * (algebraMap ℂ B2 1 - (projE0 - 1)) = 1 := by
    rw [map_one, htwo]
    dsimp [w]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hidem]
    module
  have hright : (algebraMap ℂ B2 1 - (projE0 - 1)) * w = 1 := by
    rw [map_one, htwo]
    dsimp [w]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hidem]
    module
  exact ⟨⟨algebraMap ℂ B2 1 - (projE0 - 1), w, hright, hleft⟩, rfl⟩

end ErrataCounterexamples

end Papers.arxiv_2102_07049
