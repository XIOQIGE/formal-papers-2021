module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mnacho Echenim, Mehdi Mhalla, "Quantum
   projective measurements and the CHSH inequality in Isabelle/HOL", arXiv:2103.08535,
   https://arxiv.org/abs/2103.08535. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2103_08535.LinearAlgebra

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Projective measurements and spectral decomposition (`arXiv:2103.08535`, Section 3)

This module formalizes projective measurements, measurement outcome probabilities, post-measurement
state collapse, and the construction of projective measurements from Hermitian observables from
Section 3 of Mnacho Echenim and Mehdi Mhalla, "Quantum projective measurements and the CHSH
inequality in Isabelle/HOL" (`arXiv:2103.08535`).

## Main definitions

* `Papers.arxiv_2103_08535.MeasureOutcome`: a pair `(val, proj)` of a real measurement outcome
  value and a complex matrix (`measure-outcome` in `main.tex:410`).
* `Papers.arxiv_2103_08535.IsProjMeasurement`: pairwise distinct outcome values with pairwise
  orthogonal projectors summing to the identity (`proj-measurement` in `main.tex:417-422`).
* `Papers.arxiv_2103_08535.measOutcomeProb`: outcome probability `Tr(ρ * P)`
  (`meas-outcome-prob` in `main.tex:427-430`).
* `Papers.arxiv_2103_08535.densityCollapse`: post-measurement collapsed density matrix
  (`density-collapse` in `main.tex:453-456`).
* `Papers.arxiv_2103_08535.realSpectrum`, `distElCard`, `diagIdxToEl`, `diagElemIndices`,
  `projectVecs`, `mkMeasOutcome`, `makePm`, `spectralProj`: spectral projective measurement
  associated to a Hermitian observable (`main.tex:461-479`).

## Main results

* `measOutcomeProb_real`, `measOutcomeProb_nonneg`, `measOutcomeProb_sum`: outcome probabilities
  are real, nonnegative, and sum to `1` (`main.tex:434-446`).
* `measOutcomeProb_sum_from_one_counterexample`: counterexample to the literal lower summation
  index `j = 1` printed in `main.tex:445`.
* `isDensityOperator_densityCollapse`, `measOutcomeProb_densityCollapse_self`,
  `measOutcomeProb_densityCollapse_of_ne`: state collapse yields a density operator and repeats
  the obtained outcome with probability `1`.
* `diagElemIndices_disjoint`, `diagElemIndices_biUnion`: eigenvalue index partition
  (`main.tex:471`).
* `makePm_isProjMeasurement`, `makePm_sum`: `makePm A` yields a projective measurement recovering
  any Hermitian matrix `A` (`main.tex:482-490`).
* `spectralProj_eq_of_isProjMeasurement`: canonical uniqueness of spectral projectors.
-/

public section

namespace Papers.arxiv_2103_08535

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Projective measurements (`main.tex:380-457`) -/

/-- A measurement outcome pairs a real numerical value (`val`) with an associated complex matrix
(`proj`) (`measure-outcome` in `main.tex:407-411`). -/
@[ext]
structure MeasureOutcome (ι : Type*) where
  /-- The real value associated to the measurement outcome (`M_i^v`). -/
  val : ℝ
  /-- The projector matrix associated to the measurement outcome (`M_i^p`). -/
  proj : Matrix ι ι ℂ

/-- A finite family of measurement outcomes `M : α → MeasureOutcome ι` forms a **projective
measurement** (PVM) if its outcome values are pairwise distinct and its projectors are pairwise
orthogonal projectors summing to the identity (`proj-measurement` in `main.tex:417-422`). -/
def IsProjMeasurement {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : α → MeasureOutcome ι) : Prop :=
  Function.Injective (fun i => (M i).val) ∧
  (∀ i, IsOrthogonalProjector (M i).proj) ∧
  (∀ i j, i ≠ j → (M i).proj * (M j).proj = 0) ∧
  ∑ i, (M i).proj = 1

/-- Every projective measurement satisfies the general measurement completeness equation
`∑ i, P_iᴴ * P_i = 1` (`main.tex:389-390`). -/
theorem IsProjMeasurement.isMeasurementOps {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M) :
    IsMeasurementOps (fun i => (M i).proj) := by
  rw [isMeasurementOps_iff]
  have hterm : ∀ i ∈ (Finset.univ : Finset α), (M i).projᴴ * (M i).proj = (M i).proj := fun i _ =>
    by rw [(hM.2.1 i).isHermitian.eq, (hM.2.1 i).mul_self]
  rw [Finset.sum_congr rfl hterm, hM.2.2.2]

/-- Every projective measurement induces a `Cslib.Quantum.POVM` whose effects are the outcome
projectors. -/
def IsProjMeasurement.toPOVM {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M) : Cslib.Quantum.POVM α ι where
  effect i := (M i).proj
  posSemidef i := (hM.2.1 i).posSemidef
  sum_effect := hM.2.2.2

/-- The probability `Tr(ρ * P_i)` of obtaining outcome `i` when measuring density operator `ρ` with
measurement `M` (`meas-outcome-prob` in `main.tex:427-430`). -/
def measOutcomeProb {α ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (M : α → MeasureOutcome ι)
    (i : α) : ℂ :=
  (ρ * (M i).proj).trace

/-- Equivalence of the projective outcome probability `Tr(ρ * P_i)` with the general measurement
probability `Tr(P_iᴴ * P_i * ρ)` (`main.tex:391-392`). -/
theorem measOutcomeProb_eq_measurementOpProb {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M) (i : α) :
    measurementOpProb ρ (fun j => (M j).proj) i = measOutcomeProb ρ M i := by
  rw [measurementOpProb_eq, measOutcomeProb, (hM.2.1 i).isHermitian.eq, (hM.2.1 i).mul_self,
    Matrix.trace_mul_comm]

/-- Agreement of `measOutcomeProb` with `Cslib.Quantum.POVM.densityProb` for density operators. -/
theorem measOutcomeProb_eq_densityProb {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → MeasureOutcome ι}
    (hM : IsProjMeasurement M) (i : α) :
    measOutcomeProb ρ M i = ((hM.toPOVM.densityProb ρ i : ℝ) : ℂ) := by
  have hnn : (0 : ℂ) ≤ measOutcomeProb ρ M i :=
    hρ.posSemidef.trace_mul_nonneg (hM.2.1 i).posSemidef
  have him : (measOutcomeProb ρ M i).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
  have hre : (measOutcomeProb ρ M i).re = hM.toPOVM.densityProb ρ i := by
    rw [measOutcomeProb, POVM.densityProb, IsProjMeasurement.toPOVM, Matrix.trace_mul_comm]
  exact Complex.ext hre him

/-- Lemma `meas-outcome-prob-real` (`main.tex:434-437`): outcome probabilities of a projective
measurement on a density operator are real (`im = 0`). -/
theorem measOutcomeProb_real {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → MeasureOutcome ι}
    (hM : IsProjMeasurement M) (i : α) :
    (measOutcomeProb ρ M i).im = 0 :=
  (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg (hM.2.1 i).posSemidef)).2.symm

/-- Lemma `meas-outcome-prob-pos` (`main.tex:438-441`): outcome probabilities of a projective
measurement on a density operator are nonnegative in `ℂ` (both real and `re ≥ 0`). -/
theorem measOutcomeProb_nonneg {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → MeasureOutcome ι}
    (hM : IsProjMeasurement M) (i : α) :
    0 ≤ measOutcomeProb ρ M i :=
  hρ.posSemidef.trace_mul_nonneg (hM.2.1 i).posSemidef

/-- Real-part nonnegativity of `measOutcomeProb`. -/
theorem measOutcomeProb_re_nonneg {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → MeasureOutcome ι}
    (hM : IsProjMeasurement M) (i : α) :
    0 ≤ (measOutcomeProb ρ M i).re :=
  (Complex.nonneg_iff.mp (measOutcomeProb_nonneg hρ hM i)).1

/-- Lemma `meas-outcome-prob-sum` (`main.tex:442-446`, with corrected full index range `0` through
`n - 1`): the outcome probabilities of a projective measurement on a density operator sum to `1`. -/
theorem measOutcomeProb_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → MeasureOutcome ι}
    (hM : IsProjMeasurement M) :
    ∑ i, measOutcomeProb ρ M i = 1 := by
  simp only [measOutcomeProb, ← Matrix.trace_sum, ← Finset.mul_sum, hM.2.2.2, Matrix.mul_one,
    hρ.trace_eq_one]

/-- Counterexample showing that the literal lower summation bound `j = 1` printed in
`meas-outcome-prob-sum` (`main.tex:445`) fails for a two-outcome projective measurement on
`ℂ^Bool` in the pure state `|0⟩⟨0|`. -/
theorem measOutcomeProb_sum_from_one_counterexample :
    ∃ (ρ : Matrix Bool Bool ℂ) (M : Fin 2 → MeasureOutcome Bool),
      IsDensityOperator ρ ∧ IsProjMeasurement M ∧
      ∑ j : Fin 2 with 1 ≤ j.val, measOutcomeProb ρ M j ≠ 1 := by
  let ρ : Matrix Bool Bool ℂ := pureState (ket false)
  let M : Fin 2 → MeasureOutcome Bool := fun i =>
    if i.val = 0 then ⟨0, pureState (ket false)⟩ else ⟨1, pureState (ket true)⟩
  refine ⟨ρ, M, isDensityMatrix_pureState (norm_ket false), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
    · intro i
      fin_cases i
      · exact rankOneProj_isOrthogonalProjector (norm_ket false)
      · exact rankOneProj_isOrthogonalProjector (norm_ket true)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · apply rankOneProj_mul_eq_zero_of_inner_eq_zero
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      · apply rankOneProj_mul_eq_zero_of_inner_eq_zero
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      · exact absurd rfl hij
    · ext b c
      cases b <;> cases c <;>
        simp [M, Fin.sum_univ_two, pureState_apply, ket_apply]
  · have hsum : ∑ j : Fin 2 with 1 ≤ j.val, measOutcomeProb ρ M j = 0 := by
      have hfilt : (Finset.univ.filter fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
      rw [hfilt, Finset.sum_singleton]
      simp only [measOutcomeProb, ρ, M, Fin.val_one, one_ne_zero, ↓reduceIte]
      have hzero : pureState (ket false) * pureState (ket true) = 0 := by
        apply rankOneProj_mul_eq_zero_of_inner_eq_zero
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      rw [hzero, Matrix.trace_zero]
    rw [hsum]
    exact zero_ne_one

/-- Post-measurement collapsed state (`density-collapse` in `main.tex:453-456`): if `Tr(ρ * P) = 0`,
returns the maximally mixed state `maxMixDensity ι`; otherwise returns `P * ρ * P / Tr(ρ * P)`. -/
noncomputable def densityCollapse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if (ρ * P).trace = 0 then maxMixDensity ι
  else ((ρ * P).trace)⁻¹ • (P * ρ * P)

/-- When `P` is an orthogonal projector with nonzero outcome probability, `densityCollapse ρ P`
agrees with the general `measurementCollapse ρ P` (`main.tex:393-394`). -/
theorem densityCollapse_eq_measurementCollapse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) (hpos : (ρ * P).trace ≠ 0) :
    densityCollapse ρ P = measurementCollapse ρ P := by
  rw [densityCollapse, ite_eq_right hpos, measurementCollapse_eq, hP.isHermitian.eq, hP.mul_self,
    Matrix.trace_mul_comm]

/-- Collapsing a density operator by any orthogonal projector yields a density operator
(`main.tex:448-457`). -/
theorem isDensityOperator_densityCollapse {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ P : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) (hP : IsOrthogonalProjector P) :
    IsDensityOperator (densityCollapse ρ P) := by
  by_cases h0 : (ρ * P).trace = 0
  · rw [densityCollapse, ite_eq_left h0]
    exact isDensityOperator_maxMixDensity ι
  · rw [densityCollapse_eq_measurementCollapse hP h0]
    apply isDensityOperator_measurementCollapse hρ
    rwa [hP.isHermitian.eq, hP.mul_self, Matrix.trace_mul_comm]

/-- Wave-function collapse repeatability (`main.tex:148`): after obtaining outcome `i` with nonzero
probability, immediately repeating the same projective measurement produces outcome `i` with
probability `1`. -/
theorem measOutcomeProb_densityCollapse_self {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M) {i : α}
    (hpos : measOutcomeProb ρ M i ≠ 0) :
    measOutcomeProb (densityCollapse ρ (M i).proj) M i = 1 := by
  have hP := hM.2.1 i
  have htr : (ρ * (M i).proj).trace ≠ 0 := hpos
  have hcyc : ((M i).proj * ρ * (M i).proj).trace = (ρ * (M i).proj).trace := by
    rw [Matrix.trace_mul_cycle, hP.mul_self, Matrix.trace_mul_comm]
  rw [measOutcomeProb, densityCollapse, ite_eq_right htr, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc, hP.mul_self, hcyc]
  exact inv_mul_cancel₀ htr

/-- After obtaining outcome `i` with nonzero probability, any distinct outcome `j ≠ i` occurs with
probability `0` upon immediate re-measurement. -/
theorem measOutcomeProb_densityCollapse_of_ne {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M) {i j : α}
    (hpos : measOutcomeProb ρ M i ≠ 0) (hij : j ≠ i) :
    measOutcomeProb (densityCollapse ρ (M i).proj) M j = 0 := by
  have htr : (ρ * (M i).proj).trace ≠ 0 := hpos
  rw [measOutcomeProb, densityCollapse, ite_eq_right htr, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc, hM.2.2.1 i j hij.symm, Matrix.mul_zero, Matrix.trace_zero,
    mul_zero]

/-! ### Projective measurements for Hermitian observables (`main.tex:459-490`) -/

/-- The finite set of real eigenvalues of a complex square matrix `A` (`diag-elems` / `spct(A)` in
`main.tex:471`). -/
noncomputable def realSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Finset ℝ :=
  A.finite_real_spectrum.toFinset

/-- Membership in `realSpectrum A` coincides with membership in `spectrum ℝ A`. -/
theorem mem_realSpectrum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {a : ℝ} : a ∈ realSpectrum A ↔ a ∈ spectrum ℝ A :=
  Set.Finite.mem_toFinset A.finite_real_spectrum

/-- For a Hermitian matrix `A`, `realSpectrum A` is the finset image of `hA.eigenvalues`. -/
theorem realSpectrum_eq_image_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    realSpectrum A = Finset.univ.image hA.eigenvalues := by
  ext a
  rw [mem_realSpectrum_iff, hA.spectrum_real_eq_range_eigenvalues, Set.mem_range,
    Finset.mem_image]
  simp

/-- Number of distinct real eigenvalues of `A` (`dist-el-card` in `main.tex:471`). -/
noncomputable def distElCard {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℕ :=
  (realSpectrum A).card

/-- Canonical order-preserving bijection from `Fin (distElCard A)` onto `realSpectrum A`
(`diag-idx-to-el` in `main.tex:471`). -/
noncomputable def diagIdxToEl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Fin (distElCard A) ↪o ℝ :=
  (realSpectrum A).orderEmbOfFin rfl

/-- The range of `diagIdxToEl A` is `realSpectrum A`. -/
theorem range_diagIdxToEl {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Set.range (diagIdxToEl A) = (realSpectrum A : Set ℝ) :=
  Finset.range_orderEmbOfFin (realSpectrum A) rfl

/-- Every value of `diagIdxToEl A` belongs to `realSpectrum A`. -/
theorem diagIdxToEl_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (i : Fin (distElCard A)) : diagIdxToEl A i ∈ realSpectrum A :=
  Finset.orderEmbOfFin_mem (realSpectrum A) rfl i

/-- The set of eigenvector basis indices corresponding to eigenvalue `a` (`diag-elem-indices` in
`main.tex:471`). -/
noncomputable def diagElemIndices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ℝ) : Finset ι :=
  Finset.univ.filter fun j => hA.eigenvalues j = a

/-- Lemma `diag-elem-indices-disjoint` (`main.tex:471`): index sets for distinct eigenvalues are
disjoint. -/
theorem diagElemIndices_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ} (hab : a ≠ b) :
    Disjoint (diagElemIndices hA a) (diagElemIndices hA b) := by
  rw [Finset.disjoint_left]
  intro j hja hjb
  simp only [diagElemIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
  exact hab (hja.symm.trans hjb)

/-- Lemma `diag-elem-indices-union` (`main.tex:471`): the disjoint union of eigenvalue index sets
over `realSpectrum A` covers all basis indices. -/
theorem diagElemIndices_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (realSpectrum A).biUnion (diagElemIndices hA) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, diagElemIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  refine ⟨hA.eigenvalues j, ?_, rfl⟩
  rw [realSpectrum_eq_image_eigenvalues hA]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Sum of rank-1 projectors onto the vectors indexed by `S` (`project-vecs` in
`main.tex:472`). -/
noncomputable def projectVecs {ι : Type*} (u : ι → EuclideanSpace ℂ ι) (S : Finset ι) :
    Matrix ι ι ℂ :=
  ∑ j ∈ S, rankOneProj (u j)

/-- For an orthonormal family `u`, `projectVecs u S` is an orthogonal projector. -/
theorem projectVecs_isOrthogonalProjector {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace ℂ ι} (hu : Orthonormal ℂ u) (S : Finset ι) :
    IsOrthogonalProjector (projectVecs u S) := by
  apply isOrthogonalProjector_sum
  · intro j _
    exact rankOneProj_isOrthogonalProjector (hu.1 j)
  · intro i _ j _ hij
    exact rankOneProj_mul_eq_zero_of_inner_eq_zero (hu.2 hij)

/-- For an orthonormal family `u`, disjoint index sets produce orthogonal projectors. -/
theorem projectVecs_mul_eq_zero_of_disjoint {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace ℂ ι} (hu : Orthonormal ℂ u) {S T : Finset ι} (hST : Disjoint S T) :
    projectVecs u S * projectVecs u T = 0 := by
  rw [projectVecs, projectVecs, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hST hi (h ▸ hj)
  exact rankOneProj_mul_eq_zero_of_inner_eq_zero (hu.2 hij)

/-- The sum of rank-1 projectors over a full orthonormal basis equals the identity matrix. -/
theorem projectVecs_univ_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    projectVecs b Finset.univ = 1 := by
  let U : Matrix ι ι ℂ := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [← hUU]
  ext x y
  simp only [projectVecs, Matrix.sum_apply, pureState_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, U]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∀ z, (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis z j = (b j).ofLp z :=
    fun z => by
      simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hcol x, hcol y]

/-- The spectral projector `P_a` onto the `a`-eigenspace of a Hermitian matrix `A` (and `0` if `A`
is not Hermitian). -/
noncomputable def spectralProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (a : ℝ) : Matrix ι ι ℂ :=
  if hA : A.IsHermitian then
    projectVecs hA.eigenvectorBasis (diagElemIndices hA a)
  else 0

/-- For Hermitian `A`, `spectralProj A a` is an orthogonal projector. -/
theorem spectralProj_isOrthogonalProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ℝ) :
    IsOrthogonalProjector (spectralProj A a) := by
  rw [spectralProj, dite_eq_left hA]
  exact projectVecs_isOrthogonalProjector hA.eigenvectorBasis.orthonormal _

/-- Spectral projectors for distinct real numbers are orthogonal (`P_a * P_b = 0`). -/
theorem spectralProj_mul_eq_zero_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ} (hab : a ≠ b) :
    spectralProj A a * spectralProj A b = 0 := by
  rw [spectralProj, dite_eq_left hA, spectralProj, dite_eq_left hA]
  exact projectVecs_mul_eq_zero_of_disjoint hA.eigenvectorBasis.orthonormal
    (diagElemIndices_disjoint hA hab)

/-- If `a ∉ realSpectrum A`, then `spectralProj A a = 0`. -/
theorem spectralProj_eq_zero_of_notMem_realSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {a : ℝ} (ha : a ∉ realSpectrum A) :
    spectralProj A a = 0 := by
  by_cases hA : A.IsHermitian
  · rw [spectralProj, dite_eq_left hA, projectVecs]
    have hempty : diagElemIndices hA a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [diagElemIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      apply ha
      rw [realSpectrum_eq_image_eigenvalues hA, Finset.mem_image]
      exact ⟨j, Finset.mem_univ j, hj⟩
    rw [hempty, Finset.sum_empty]
  · rw [spectralProj, dite_eq_right hA]

/-- The spectral projectors of a Hermitian matrix `A` sum to the identity over `realSpectrum A`. -/
theorem spectralProj_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ a ∈ realSpectrum A, spectralProj A a = 1 := by
  have hdisj : Set.PairwiseDisjoint (realSpectrum A : Set ℝ) (diagElemIndices hA) :=
    fun _ _ _ _ hab => diagElemIndices_disjoint hA hab
  calc
    ∑ a ∈ realSpectrum A, spectralProj A a
      = ∑ a ∈ realSpectrum A, ∑ j ∈ diagElemIndices hA a, rankOneProj (hA.eigenvectorBasis j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [spectralProj, dite_eq_left hA, projectVecs]
    _ = ∑ j ∈ (realSpectrum A).biUnion (diagElemIndices hA),
          rankOneProj (hA.eigenvectorBasis j) := (Finset.sum_biUnion hdisj).symm
    _ = projectVecs hA.eigenvectorBasis Finset.univ := by
          rw [diagElemIndices_biUnion hA, projectVecs]
    _ = 1 := projectVecs_univ_eq_one hA.eigenvectorBasis

/-- Spectral decomposition of a Hermitian matrix: `∑_{a ∈ realSpectrum A} a • P_a = A`. -/
theorem spectralProj_sum_smul_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ a ∈ realSpectrum A, (a : ℂ) • spectralProj A a = A := by
  have hdisj : Set.PairwiseDisjoint (realSpectrum A : Set ℝ) (diagElemIndices hA) :=
    fun _ _ _ _ hab => diagElemIndices_disjoint hA hab
  have hsum :
      ∑ a ∈ realSpectrum A, (a : ℂ) • spectralProj A a =
        ∑ j : ι, (hA.eigenvalues j : ℂ) • rankOneProj (hA.eigenvectorBasis j) := by
    calc
      ∑ a ∈ realSpectrum A, (a : ℂ) • spectralProj A a
        = ∑ a ∈ realSpectrum A,
            ∑ j ∈ diagElemIndices hA a,
              (hA.eigenvalues j : ℂ) • rankOneProj (hA.eigenvectorBasis j) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [spectralProj, dite_eq_left hA, projectVecs, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [diagElemIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [hj]
      _ = ∑ j ∈ (realSpectrum A).biUnion (diagElemIndices hA),
            (hA.eigenvalues j : ℂ) • rankOneProj (hA.eigenvectorBasis j) :=
          (Finset.sum_biUnion hdisj).symm
      _ = ∑ j : ι, (hA.eigenvalues j : ℂ) • rankOneProj (hA.eigenvectorBasis j) := by
          rw [diagElemIndices_biUnion hA]
  rw [hsum]
  conv_rhs => rw [hA.spectral_theorem]
  ext x y
  simp only [Unitary.conjStarAlgAut_apply, Matrix.sum_apply, Matrix.smul_apply,
    pureState_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, smul_eq_mul,
    Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_left_comm]
  rfl

/-- The `i`-th measurement outcome associated to matrix `A` (`mk-meas-outcome` in
`main.tex:473`). -/
noncomputable def mkMeasOutcome {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i : Fin (distElCard A)) : MeasureOutcome ι :=
  ⟨diagIdxToEl A i, spectralProj A (diagIdxToEl A i)⟩

/-- Construction of the projective measurement associated to a matrix `A` (`make-pm` in
`main.tex:474-479`). -/
@[expose]
noncomputable def makePm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Σ n : ℕ, Fin n → MeasureOutcome ι :=
  ⟨distElCard A, mkMeasOutcome A⟩

/-- For any Hermitian matrix `A`, `mkMeasOutcome A` is a projective measurement. -/
theorem mkMeasOutcome_isProjMeasurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsProjMeasurement (mkMeasOutcome A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (diagIdxToEl A).injective hij
  · intro i
    exact spectralProj_isOrthogonalProjector hA (diagIdxToEl A i)
  · intro i j hij
    exact spectralProj_mul_eq_zero_of_ne hA ((diagIdxToEl A).injective.ne hij)
  · have hbij : ∑ i : Fin (distElCard A), spectralProj A (diagIdxToEl A i) =
        ∑ a ∈ realSpectrum A, spectralProj A a := by
      refine Finset.sum_nbij (fun i => diagIdxToEl A i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _
        exact diagIdxToEl_mem A i
      · intro i _ j _ hij
        exact (diagIdxToEl A).injective hij
      · intro a ha
        have hmem : a ∈ Set.range (diagIdxToEl A) := by
          rw [range_diagIdxToEl]
          exact ha
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, Finset.mem_univ i, hi⟩
    simpa only [mkMeasOutcome] using hbij.trans (spectralProj_sum_eq_one hA)

/-- Lemma `make-pm-proj-measurement` (`main.tex:482-485`): for any Hermitian matrix `A`, `makePm A`
is a projective measurement. -/
theorem makePm_isProjMeasurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsProjMeasurement (makePm A).2 :=
  mkMeasOutcome_isProjMeasurement hA

/-- For any Hermitian matrix `A`, summing `(mkMeasOutcome A i).val • (mkMeasOutcome A i).proj`
recovers `A`. -/
theorem mkMeasOutcome_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, ((mkMeasOutcome A i).val : ℂ) • (mkMeasOutcome A i).proj = A := by
  have hbij : ∑ i : Fin (distElCard A),
        ((diagIdxToEl A i : ℝ) : ℂ) • spectralProj A (diagIdxToEl A i) =
      ∑ a ∈ realSpectrum A, (a : ℂ) • spectralProj A a := by
    refine Finset.sum_nbij (fun i => diagIdxToEl A i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      exact diagIdxToEl_mem A i
    · intro i _ j _ hij
      exact (diagIdxToEl A).injective hij
    · intro a ha
      have hmem : a ∈ Set.range (diagIdxToEl A) := by
        rw [range_diagIdxToEl]
        exact ha
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, hi⟩
  simpa only [mkMeasOutcome] using hbij.trans (spectralProj_sum_smul_eq_self hA)

/-- Lemma `make-pm-sum` (`main.tex:486-490`): a Hermitian matrix `A` is recovered by summing the
projectors of `makePm A` scaled by their outcome values. -/
theorem makePm_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, (((makePm A).2 i).val : ℂ) • ((makePm A).2 i).proj = A :=
  mkMeasOutcome_sum hA

/-! ### Canonical uniqueness, involutions, and Kronecker compatibility of `spectralProj` -/

/-- Action of `spectralProj A a` on the eigenvector basis `hA.eigenvectorBasis`. -/
theorem spectralProj_mulVec_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ℝ) (k : ι) :
    spectralProj A a *ᵥ (hA.eigenvectorBasis k).ofLp =
      if hA.eigenvalues k = a then (hA.eigenvectorBasis k).ofLp else 0 := by
  rw [spectralProj, dite_eq_left hA, projectVecs, Matrix.sum_mulVec]
  have hterm : ∀ j : ι,
      rankOneProj (hA.eigenvectorBasis j) *ᵥ (hA.eigenvectorBasis k).ofLp =
        if j = k then (hA.eigenvectorBasis k).ofLp else 0 := fun j => by
    ext x
    simp only [Matrix.mulVec, dotProduct, pureState_apply]
    have hsum :
        ∑ y, (hA.eigenvectorBasis j).ofLp x * star ((hA.eigenvectorBasis j).ofLp y) *
          (hA.eigenvectorBasis k).ofLp y =
        (hA.eigenvectorBasis j).ofLp x *
          inner ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Pi.star_apply]
      ring
    rw [hsum]
    by_cases hjk : j = k
    · subst hjk
      simp [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 j]
    · simp [hjk, hA.eigenvectorBasis.orthonormal.2 hjk]
  simp_rw [hterm]
  by_cases hk : hA.eigenvalues k = a
  · have hmem : k ∈ diagElemIndices hA a := by
      simp [diagElemIndices, hk]
    rw [Finset.sum_ite_eq', ite_eq_left hmem, ite_eq_left hk]
  · have hnmem : k ∉ diagElemIndices hA a := by
      simp [diagElemIndices, hk]
    rw [Finset.sum_ite_eq', ite_eq_right hnmem, ite_eq_right hk]

/-- Canonical uniqueness of spectral projectors: for any projective measurement `M` whose weighted
sum recovers `A`, every projector `(M i).proj` equals `spectralProj A (M i).val` (independent of
the choice of eigenvector basis). -/
theorem spectralProj_eq_of_isProjMeasurement {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {M : α → MeasureOutcome ι} (hM : IsProjMeasurement M)
    (hsum : ∑ i, ((M i).val : ℂ) • (M i).proj = A) (i : α) :
    spectralProj A (M i).val = (M i).proj := by
  have hA : A.IsHermitian := by
    rw [← hsum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hM.2.1 k).isHermitian.eq]
  have hPM : ∀ k, (M k).proj * A = ((M k).val : ℂ) • (M k).proj := fun k => by
    rw [← hsum, Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, (hM.2.1 k).mul_self]
    · intro l _ hlk
      rw [Matrix.mul_smul, hM.2.2.1 k l hlk.symm, smul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hvec : ∀ k : ι,
      spectralProj A (M i).val *ᵥ (hA.eigenvectorBasis k).ofLp =
        (M i).proj *ᵥ (hA.eigenvectorBasis k).ofLp := fun k => by
    rw [spectralProj_mulVec_eigenvectorBasis hA (M i).val k]
    have hkill : ∀ l : α, (M l).val ≠ hA.eigenvalues k →
        (M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp = 0 := fun l hne => by
      have h1 : ((M l).val : ℂ) • ((M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp) =
          (hA.eigenvalues k : ℂ) • ((M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp) := by
        calc
          ((M l).val : ℂ) • ((M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp)
            = (((M l).val : ℂ) • (M l).proj) *ᵥ (hA.eigenvectorBasis k).ofLp := by
                rw [Matrix.smul_mulVec]
          _ = ((M l).proj * A) *ᵥ (hA.eigenvectorBasis k).ofLp := by rw [hPM l]
          _ = (M l).proj *ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = (M l).proj *ᵥ ((hA.eigenvalues k : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
                rw [hA.mulVec_eigenvectorBasis k]
                rfl
          _ = (hA.eigenvalues k : ℂ) • ((M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp) := by
                rw [Matrix.mulVec_smul]
      have hsub : (((M l).val - hA.eigenvalues k : ℝ) : ℂ) •
          ((M l).proj *ᵥ (hA.eigenvectorBasis k).ofLp) = 0 := by
        rw [Complex.ofReal_sub, sub_smul, h1, sub_self]
      have hneC : (((M l).val - hA.eigenvalues k : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hne
      exact (smul_eq_zero.mp hsub).resolve_left hneC
    by_cases heq : hA.eigenvalues k = (M i).val
    · rw [ite_eq_left heq]
      have htot : (∑ l, (M l).proj) *ᵥ (hA.eigenvectorBasis k).ofLp =
          (hA.eigenvectorBasis k).ofLp := by
        rw [hM.2.2.2, Matrix.one_mulVec]
      rw [Matrix.sum_mulVec, Finset.sum_eq_single i] at htot
      · exact htot.symm
      · intro l _ hli
        exact hkill l fun h => hli (hM.1 (h.trans heq))
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right heq]
      exact (hkill i (Ne.symm heq)).symm
  apply Matrix.toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro k
  apply PiLp.ext
  intro x
  exact congrFun (hvec k) x

/-- Every real eigenvalue of a Hermitian involution (`A * A = 1`) is either `-1` or `1`. -/
theorem realSpectrum_subset_neg_one_one_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1) {a : ℝ} (ha : a ∈ realSpectrum A) :
    a = -1 ∨ a = 1 := by
  rw [realSpectrum_eq_image_eigenvalues hA, Finset.mem_image] at ha
  obtain ⟨k, _, rfl⟩ := ha
  have hv_ne : (hA.eigenvectorBasis k).ofLp ≠ 0 := by
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hzero : hA.eigenvectorBasis k = 0 := PiLp.ext fun x => congrFun h0 x
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hsq : ((hA.eigenvalues k : ℂ) * (hA.eigenvalues k : ℂ)) • (hA.eigenvectorBasis k).ofLp =
      (1 : ℂ) • (hA.eigenvectorBasis k).ofLp := by
    calc
      ((hA.eigenvalues k : ℂ) * (hA.eigenvalues k : ℂ)) • (hA.eigenvectorBasis k).ofLp
        = (hA.eigenvalues k : ℂ) • ((hA.eigenvalues k : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
            rw [mul_smul]
      _ = (hA.eigenvalues k : ℂ) • (A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
            rw [hA.mulVec_eigenvectorBasis k]; rfl
      _ = A *ᵥ ((hA.eigenvalues k : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
            rw [Matrix.mulVec_smul]
      _ = A *ᵥ (A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
            rw [hA.mulVec_eigenvectorBasis k]; rfl
      _ = (A * A) *ᵥ (hA.eigenvectorBasis k).ofLp := by rw [Matrix.mulVec_mulVec]
      _ = (1 : ℂ) • (hA.eigenvectorBasis k).ofLp := by rw [hA2, Matrix.one_mulVec, one_smul]
  have hsub : ((hA.eigenvalues k : ℂ) * (hA.eigenvalues k : ℂ) - 1) •
      (hA.eigenvectorBasis k).ofLp = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hC : (hA.eigenvalues k : ℂ) * (hA.eigenvalues k : ℂ) = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hR : hA.eigenvalues k * hA.eigenvalues k = 1 := by
    exact_mod_cast hC
  rcases sq_eq_one_iff.mp (by simpa [sq] using hR) with h1 | hneg1
  · exact Or.inr h1
  · exact Or.inl hneg1

/-- For a Hermitian matrix `A` on `ι` and nonempty `κ`, `A ⊗ 1` has the same real spectrum as
`A`. -/
theorem realSpectrum_kronecker_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    realSpectrum (A ⊗ₖ (1 : Matrix κ κ ℂ)) = realSpectrum A := by
  ext a
  rw [mem_realSpectrum_iff, mem_realSpectrum_iff]
  have hAK : (A ⊗ₖ (1 : Matrix κ κ ℂ)).IsHermitian := tensor_mat_hermitian hA isHermitian_one
  rw [hAK.spectrum_real_eq_range_eigenvalues, hA.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨p, hp⟩
    have hv_ne : (hAK.eigenvectorBasis p).ofLp ≠ 0 := by
      intro h0
      have hnorm := hAK.eigenvectorBasis.orthonormal.1 p
      have hzero : hAK.eigenvectorBasis p = 0 := PiLp.ext fun x => congrFun h0 x
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨⟨i₀, k₀⟩, hne⟩ := Function.ne_iff.mp hv_ne
    let w : ι → ℂ := fun i => (hAK.eigenvectorBasis p).ofLp (i, k₀)
    have hw_ne : w ≠ 0 := fun hw0 => hne (congrFun hw0 i₀)
    have heig : A *ᵥ w = (a : ℂ) • w := by
      ext i
      have hrow := congrFun (hAK.mulVec_eigenvectorBasis p) (i, k₀)
      rw [hp] at hrow
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_eq_mul] at hrow
      exact hrow
    have hmemC : (a : ℂ) ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hker : (algebraMap ℂ (Matrix ι ι ℂ) (a : ℂ) - A) *ᵥ w = 0 := by
        rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, heig, sub_self]
      have hw0 : w = 0 := by
        calc
          w = (1 : Matrix ι ι ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
          _ = ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) *ᵥ
              (((u : Matrix ι ι ℂ)) *ᵥ w) := by
                rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
          _ = 0 := by rw [hu', hker, Matrix.mulVec_zero]
      exact hw_ne hw0
    rw [hA.spectrum_eq_image_range] at hmemC
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmemC
    exact ⟨j, Complex.ofReal_injective hj⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    let v : ι × κ → ℂ := fun p => if p.2 = k₀ then (hA.eigenvectorBasis j).ofLp p.1 else 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm := hA.eigenvectorBasis.orthonormal.1 j
      have hzero : hA.eigenvectorBasis j = 0 := PiLp.ext fun i => by
        simpa [v] using congrFun hv0 (i, k₀)
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have heig : (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v = (hA.eigenvalues j : ℂ) • v := by
      ext ⟨i, k⟩
      by_cases hk : k = k₀
      · subst hk
        have hrow := congrFun (hA.mulVec_eigenvectorBasis j) i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at hrow
        simp only [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        exact hrow
      · simp [v, hk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply]
    have hmemC : (hA.eigenvalues j : ℂ) ∈ spectrum ℂ (A ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      rw [spectrum.mem_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hker :
          (algebraMap ℂ (Matrix (ι × κ) (ι × κ) ℂ) (hA.eigenvalues j : ℂ) -
            (A ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ v = 0 := by
        rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, heig, sub_self]
      have hv0 : v = 0 := by
        calc
          v = (1 : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = ((u⁻¹ : (Matrix (ι × κ) (ι × κ) ℂ)ˣ) : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ
              (((u : Matrix (ι × κ) (ι × κ) ℂ)) *ᵥ v) := by
                rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
          _ = 0 := by rw [hu', hker, Matrix.mulVec_zero]
      exact hv_ne hv0
    rw [hAK.spectrum_eq_image_range] at hmemC
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hmemC
    exact ⟨p, Complex.ofReal_injective hp⟩

/-- Spectral projectors of `A ⊗ 1` factor as `spectralProj A a ⊗ 1`. -/
theorem spectralProj_kronecker_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ℝ) :
    spectralProj (A ⊗ₖ (1 : Matrix κ κ ℂ)) a = spectralProj A a ⊗ₖ (1 : Matrix κ κ ℂ) := by
  by_cases ha : a ∈ realSpectrum A
  · let M : Fin (distElCard A) → MeasureOutcome (ι × κ) := fun i =>
      ⟨(mkMeasOutcome A i).val, (mkMeasOutcome A i).proj ⊗ₖ (1 : Matrix κ κ ℂ)⟩
    have hMA := mkMeasOutcome_isProjMeasurement hA
    have hM : IsProjMeasurement M := by
      refine ⟨hMA.1, fun i => (hMA.2.1 i).kronecker isOrthogonalProjector_one, ?_, ?_⟩
      · intro i j hij
        simp only [M]
        rw [← Matrix.mul_kronecker_mul, hMA.2.2.1 i j hij, Matrix.zero_kronecker]
      · have hsumK : ∑ i, (M i).proj =
            (∑ i, (mkMeasOutcome A i).proj) ⊗ₖ (1 : Matrix κ κ ℂ) := by
          ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
          simp [M, Matrix.sum_apply, Finset.sum_mul]
        rw [hsumK, hMA.2.2.2, Matrix.one_kronecker_one]
    have hsum : ∑ i, ((M i).val : ℂ) • (M i).proj = A ⊗ₖ (1 : Matrix κ κ ℂ) := by
      have hstep : ∑ i, ((M i).val : ℂ) • (M i).proj =
          (∑ i, ((mkMeasOutcome A i).val : ℂ) • (mkMeasOutcome A i).proj) ⊗ₖ
            (1 : Matrix κ κ ℂ) := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        simp only [M, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hstep, mkMeasOutcome_sum hA]
    have hmem : a ∈ Set.range (diagIdxToEl A) := by
      rw [range_diagIdxToEl]
      exact ha
    obtain ⟨i, hi⟩ := hmem
    have hsp := spectralProj_eq_of_isProjMeasurement hM hsum i
    simpa only [M, mkMeasOutcome, hi] using hsp
  · have haK : a ∉ realSpectrum (A ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      rwa [realSpectrum_kronecker_one hA]
    rw [spectralProj_eq_zero_of_notMem_realSpectrum haK,
      spectralProj_eq_zero_of_notMem_realSpectrum ha, Matrix.zero_kronecker]

/-- For a Hermitian matrix `B` on `κ` and nonempty `ι`, `1 ⊗ B` has the same real spectrum as
`B`. -/
theorem realSpectrum_one_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) :
    realSpectrum ((1 : Matrix ι ι ℂ) ⊗ₖ B) = realSpectrum B := by
  let e : ι × κ ≃ κ × ι := Equiv.prodComm ι κ
  have hsub : ((1 : Matrix ι ι ℂ) ⊗ₖ B) =
      Matrix.reindexAlgEquiv ℝ ℂ e.symm (B ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [e, Matrix.coe_reindexAlgEquiv, mul_comm]
  have hspec : spectrum ℝ ((1 : Matrix ι ι ℂ) ⊗ₖ B) = spectrum ℝ (B ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [hsub]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℂ e.symm) (B ⊗ₖ (1 : Matrix ι ι ℂ))
  ext a
  rw [mem_realSpectrum_iff, hspec, ← mem_realSpectrum_iff, realSpectrum_kronecker_one hB]

/-- Spectral projectors of `1 ⊗ B` factor as `1 ⊗ spectralProj B b`. -/
theorem spectralProj_one_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) (b : ℝ) :
    spectralProj ((1 : Matrix ι ι ℂ) ⊗ₖ B) b = (1 : Matrix ι ι ℂ) ⊗ₖ spectralProj B b := by
  by_cases hb : b ∈ realSpectrum B
  · let M : Fin (distElCard B) → MeasureOutcome (ι × κ) := fun i =>
      ⟨(mkMeasOutcome B i).val, (1 : Matrix ι ι ℂ) ⊗ₖ (mkMeasOutcome B i).proj⟩
    have hMB := mkMeasOutcome_isProjMeasurement hB
    have hM : IsProjMeasurement M := by
      refine ⟨hMB.1, fun i => isOrthogonalProjector_one.kronecker (hMB.2.1 i), ?_, ?_⟩
      · intro i j hij
        simp only [M]
        rw [← Matrix.mul_kronecker_mul, hMB.2.2.1 i j hij, Matrix.kronecker_zero]
      · have hsumK : ∑ i, (M i).proj =
            (1 : Matrix ι ι ℂ) ⊗ₖ (∑ i, (mkMeasOutcome B i).proj) := by
          ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
          simp [M, Matrix.sum_apply, Finset.mul_sum]
        rw [hsumK, hMB.2.2.2, Matrix.one_kronecker_one]
    have hsum : ∑ i, ((M i).val : ℂ) • (M i).proj = (1 : Matrix ι ι ℂ) ⊗ₖ B := by
      have hstep : ∑ i, ((M i).val : ℂ) • (M i).proj =
          (1 : Matrix ι ι ℂ) ⊗ₖ
            (∑ i, ((mkMeasOutcome B i).val : ℂ) • (mkMeasOutcome B i).proj) := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        simp only [M, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hstep, mkMeasOutcome_sum hB]
    have hmem : b ∈ Set.range (diagIdxToEl B) := by
      rw [range_diagIdxToEl]
      exact hb
    obtain ⟨i, hi⟩ := hmem
    have hsp := spectralProj_eq_of_isProjMeasurement hM hsum i
    simpa only [M, mkMeasOutcome, hi] using hsp
  · have hbK : b ∉ realSpectrum ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
      rwa [realSpectrum_one_kronecker hB]
    rw [spectralProj_eq_zero_of_notMem_realSpectrum hbK,
      spectralProj_eq_zero_of_notMem_realSpectrum hb, Matrix.kronecker_zero]

end Papers.arxiv_2103_08535
