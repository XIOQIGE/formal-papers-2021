module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Devon Troester, "A Multilevel
   Approach to Stochastic Trace Estimation", arXiv:2103.10516, https://arxiv.org/abs/2103.10516.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hutchinson Spectral Trace Estimation, SPSD Concentration, and Triangle Control Variates

Formalization of Sections 1, 2.1, and 5.4 of Hallman and Troester, *A Multilevel Approach to
Stochastic Trace Estimation* (`arXiv:2103.10516v1`):

1. **Spectral functional-calculus trace formula (Section 1)**: symmetry of `cfc f A` and the
   eigenvalue-sum trace identity `(cfc f A).trace = ∑ i, f (λ_i)` for real symmetric matrices.
2. **Isotropic and Rademacher Hutchinson unbiasedness (Section 2.1)**: quadratic-form bridge
   `z ω ⬝ᵥ (M *ᵥ z ω) = hutchinsonEst M (fun i ω' ↦ z ω' i) ω`, unconditional isotropic
   unbiasedness `∫ ω, z ω ⬝ᵥ (M *ᵥ z ω) ∂P = M.trace` from `𝔼[z zᵀ] = I` with zero auxiliary
   integrability or probability-measure hypotheses, spectral `cfc f A` specializations, and
   multi-sample Rademacher unbiasedness.
3. **Positive semidefinite Rademacher concentration and erratum repair (Section 2.1)**:
   off-diagonal Frobenius and operator-norm bounds bounded by `A.trace` for positive semidefinite
   matrices, an unconditional all-`ε > 0` sub-gamma sample-complexity bound at
   `m ≥ (4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) * log (2 / δ)`, the sharp repaired `ε ≤ 1 / 2` bound at
   `m ≥ 6 * ε⁻¹ ^ 2 * log (2 / δ)`, and an explicit `Fin 8` monochromatic Rademacher
   counterexample refuting the unrestricted `ε > 0` statement when `ε = 13 / 2`.
4. **Graph triangle counting and control variates (Section 2.1 & Section 5.4)**: reusing
   `Matrix.nnz` from `PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces`, adjacency
   sparsity identities `(G.adjMatrix R).nnz = Fintype.card G.Dart = 2 * #G.edgeFinset`, squared
   trace identity `((G.adjMatrix ℝ) ^ 2).trace = (G.adjMatrix ℝ).nnz`, triangle trace formula
   `(1 / 6) * ((G.adjMatrix ℝ) ^ 3).trace = #(G.cliqueFinset 3)`, two-matvec symmetry identity
   `z ⬝ᵥ (A ^ 3 *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ (A *ᵥ z))`, control-variate trace, general isotropic
   expectation, and Rademacher expectation identities, and a concrete `K₄` (`completeGraph (Fin 4)`)
   strict variance-reduction witness.

All declarations live in `namespace Papers.arxiv_2103_10516` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_10516`:

* `isSymm_cfc`, `trace_cfc_eq_sum_eigenvalues`.
* `dotProduct_mulVec_eq_hutchinsonEst`, `integral_dotProduct_mulVec_eq_trace`,
  `integral_dotProduct_cfc_mulVec_eq_trace`,
  `integral_dotProduct_cfc_mulVec_eq_sum_eigenvalues`,
  `integral_hutchinsonSampleEst_eq_trace_rademacher`.
* `sum_sq_offDiagPart_le_trace_sq_of_posSemidef`,
  `l2_opNorm_offDiagPart_le_trace_of_posSemidef`,
  `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef_all_eps`,
  `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef`,
  `one_sub_delta_le_measureReal_abs_hutchinsonSampleEst_sub_trace_le_rademacher_posSemidef`,
  `exists_posSemidef_rademacher_hutchinson_counterexample_of_gt_half`.
* `dotProduct_pow_three_mulVec_of_isSymm`, `trace_cube_eq_trace_controlVariate`,
  `nnz_adjMatrix_eq_card_dart`, `nnz_adjMatrix_eq_two_mul_card_edgeFinset`,
  `trace_adjMatrix_sq_eq_nnz`,
  `one_sixth_mul_trace_adjMatrix_cube_eq_card_cliqueFinset_three`,
  `trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz_of_isotropic`,
  `trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz`,
  `exists_completeGraph_fin_four_controlVariate_variance_lt`.

## Source correspondence

* `main.tex` (`arXiv:2103.10516v1`, all in
  `Papers.arxiv_2103_10516`):
  - `\label{def:trace}` (lines 22–25, 63): `isSymm_cfc`, `trace_cfc_eq_sum_eigenvalues`.
  - Section 2.1 unnumbered Hutchinson unbiasedness theorem & `\label{def:mcEstimate}` (lines
    70–76): `dotProduct_mulVec_eq_hutchinsonEst`, `integral_dotProduct_mulVec_eq_trace`,
    `integral_dotProduct_cfc_mulVec_eq_trace`,
    `integral_dotProduct_cfc_mulVec_eq_sum_eigenvalues`,
    `integral_hutchinsonSampleEst_eq_trace_rademacher`.
  - `\label{thm:hutch}` (lines 84–88): `sum_sq_offDiagPart_le_trace_sq_of_posSemidef`,
    `l2_opNorm_offDiagPart_le_trace_of_posSemidef`,
    `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef_all_eps`,
    `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef`,
    `one_sub_delta_le_measureReal_abs_hutchinsonSampleEst_sub_trace_le_rademacher_posSemidef`,
    `exists_posSemidef_rademacher_hutchinson_counterexample_of_gt_half`.
  - Section 2.1 triangle example (lines 79–81) & `\label{sec:triangle}` (lines 442–450):
    `dotProduct_pow_three_mulVec_of_isSymm`, `trace_cube_eq_trace_controlVariate`,
    `nnz_adjMatrix_eq_card_dart`, `nnz_adjMatrix_eq_two_mul_card_edgeFinset`,
    `trace_adjMatrix_sq_eq_nnz`,
    `one_sixth_mul_trace_adjMatrix_cube_eq_card_cliqueFinset_three`,
    `trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz_of_isotropic`,
    `trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz`,
    `exists_completeGraph_fin_four_controlVariate_variance_lt`.

## Formalization Notes

In `main.tex` (`arXiv:2103.10516v1`, `\label{thm:hutch}`, lines
84–88), the Rademacher Hutchinson sample-complexity bound `m ≥ 6 * ε⁻¹ ^ 2 * log (2 / δ)` is
stated for all `ε > 0` without restricting `ε` to the sub-Gaussian small-deviation regime. Because
centered Rademacher quadratic forms are sub-gamma (having a sub-exponential large-deviation tail),
the unrestricted bound is false for large `ε`:
`Papers.arxiv_2103_10516.exists_posSemidef_rademacher_hutchinson_counterexample_of_gt_half`
refutes it on `Fin 8` with `A = Matrix.of 1`, `m = 1`, `ε = 13 / 2`, and `δ = 2 * exp (-7)`. Adding
the regime hypothesis `ε ≤ 1 / 2` restores the exact `6 * ε⁻¹ ^ 2 * log (2 / δ)` bound
(`measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef`), derived from
the unconditional all-`ε > 0` sub-gamma bound `(4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) * log (2 / δ)`.
-/

public section

namespace Papers.arxiv_2103_10516

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Matrix NNReal

/-! ### 1. Spectral functional-calculus symmetry and trace formula -/

section SpectralTrace

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For a real symmetric matrix `A : Matrix d d ℝ` and any scalar function `f : ℝ → ℝ`, the
continuous functional calculus matrix `cfc f A` is symmetric. -/
theorem isSymm_cfc {A : Matrix d d ℝ} (hA : A.IsSymm) (f : ℝ → ℝ) :
    (cfc f A).IsSymm := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  refine Matrix.isHermitian_iff_isSymm.mp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hD : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues : d → ℝ))ᴴ =
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues : d → ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hD]

/-- For a real symmetric matrix `A : Matrix d d ℝ` and any function `f : ℝ → ℝ`, the trace of
`cfc f A` equals the sum of `f` at the eigenvalues of `A`, counted with multiplicity. -/
theorem trace_cfc_eq_sum_eigenvalues {A : Matrix d d ℝ} (hA : A.IsSymm) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : d, f ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) := by
  simpa using (Matrix.isHermitian_iff_isSymm.mpr hA).trace_cfc f

end SpectralTrace

/-! ### 2. Isotropic and Rademacher Hutchinson unbiasedness -/

section Unbiasedness

variable {Ω d : Type*}

/-- Pointwise identity bridging the matrix-vector dot-product quadratic form `z ω ⬝ᵥ (M *ᵥ z ω)`
to `ProbabilityTheory.hutchinsonEst`. -/
theorem dotProduct_mulVec_eq_hutchinsonEst [Fintype d] (M : Matrix d d ℝ) (z : Ω → d → ℝ)
    (ω : Ω) :
    z ω ⬝ᵥ (M *ᵥ z ω) = hutchinsonEst M (fun i ω' ↦ z ω' i) ω := by
  rw [hutchinsonEst_def, quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Isotropic Hutchinson unbiasedness**: for any square real matrix `M : Matrix d d ℝ` and any
`P`-almost-everywhere measurable random vector `z : Ω → d → ℝ` whose entrywise second-moment
matrix `𝔼[z zᵀ]` is the identity matrix, `∫ ω, z ω ⬝ᵥ (M *ᵥ z ω) ∂P = M.trace` holds with no
additional integrability or probability-measure assumptions. -/
theorem integral_dotProduct_mulVec_eq_trace [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    {P : Measure Ω} (M : Matrix d d ℝ) {z : Ω → d → ℝ} (hz : AEMeasurable z P)
    (hcov : Matrix.matrixExpectation P (fun ω ↦ Matrix.vecMulVec (z ω) (z ω)) = 1) :
    ∫ ω, z ω ⬝ᵥ (M *ᵥ z ω) ∂P = M.trace := by
  have hcoord (i : d) : AEMeasurable (fun ω ↦ z ω i) P :=
    (measurable_pi_apply i).comp_aemeasurable hz
  have hii_int (i : d) : Integrable (fun ω ↦ z ω i * z ω i) P := by
    refine Integrable.of_integral_ne_zero ?_
    have hdiag := congr_fun (congr_fun hcov i) i
    simp only [Matrix.matrixExpectation_apply, Matrix.vecMulVec_apply, Matrix.one_apply_eq] at hdiag
    rw [hdiag]
    exact one_ne_zero
  have hij_int (i j : d) : Integrable (fun ω ↦ z ω i * z ω j) P := by
    refine Integrable.mono' (((hii_int i).add (hii_int j)).const_mul (1 / 2 : ℝ))
      ((hcoord i).mul (hcoord j)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (z ω i + z ω j)]
    · nlinarith [sq_nonneg (z ω i - z ω j)]
  have hterm (i j : d) : Integrable (fun ω ↦ M i j * (z ω i * z ω j)) P :=
    (hij_int i j).const_mul (M i j)
  have hpt : (fun ω ↦ z ω ⬝ᵥ (M *ᵥ z ω)) =
      fun ω ↦ ∑ i : d, ∑ j : d, M i j * (z ω i * z ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
  have heval (j : d) : ∫ ω, M i j * (z ω i * z ω j) ∂P = if i = j then M i j else 0 := by
    rw [integral_const_mul]
    have hentry := congr_fun (congr_fun hcov i) j
    simp only [Matrix.matrixExpectation_apply, Matrix.vecMulVec_apply, Matrix.one_apply] at hentry
    rw [hentry]
    by_cases hij : i = j <;> simp [hij]
  simp [heval]

/-- Isotropic Hutchinson unbiasedness specialized to the functional calculus matrix `cfc f A`:
`∫ ω, z ω ⬝ᵥ (cfc f A *ᵥ z ω) ∂P = (cfc f A).trace`. -/
theorem integral_dotProduct_cfc_mulVec_eq_trace [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    {P : Measure Ω} (A : Matrix d d ℝ) (f : ℝ → ℝ) {z : Ω → d → ℝ} (hz : AEMeasurable z P)
    (hcov : Matrix.matrixExpectation P (fun ω ↦ Matrix.vecMulVec (z ω) (z ω)) = 1) :
    ∫ ω, z ω ⬝ᵥ (cfc f A *ᵥ z ω) ∂P = (cfc f A).trace :=
  integral_dotProduct_mulVec_eq_trace (cfc f A) hz hcov

/-- For a real symmetric matrix `A`, a function `f : ℝ → ℝ`, and an isotropic random vector `z`
with `𝔼[z zᵀ] = I`, the quadratic form `z ω ⬝ᵥ (cfc f A *ᵥ z ω)` has expectation `(cfc f A).trace`,
which equals the sum of `f` over the eigenvalues of `A`. -/
theorem integral_dotProduct_cfc_mulVec_eq_sum_eigenvalues [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {A : Matrix d d ℝ} (hA : A.IsSymm) (f : ℝ → ℝ)
    {z : Ω → d → ℝ} (hz : AEMeasurable z P)
    (hcov : Matrix.matrixExpectation P (fun ω ↦ Matrix.vecMulVec (z ω) (z ω)) = 1) :
    (∫ ω, z ω ⬝ᵥ (cfc f A *ᵥ z ω) ∂P = (cfc f A).trace) ∧
      (cfc f A).trace = ∑ i : d, f ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) :=
  ⟨integral_dotProduct_cfc_mulVec_eq_trace A f hz hcov, trace_cfc_eq_sum_eigenvalues hA f⟩

/-- Multi-sample Rademacher Hutchinson unbiasedness: for `0 < m` and mutually independent
Rademacher probing entries `z : Fin m → d → Ω → ℝ`, the `m`-sample average `hutchinsonSampleEst`
has expectation `M.trace`. -/
theorem integral_hutchinsonSampleEst_eq_trace_rademacher [MeasurableSpace Ω] [Fintype d]
    {P : Measure Ω} (M : Matrix d d ℝ) {m : ℕ} (hm : 0 < m) {z : Fin m → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × d ↦ z p.1 p.2) P)
    (hz : ∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, hutchinsonSampleEst M m z ω ∂P = M.trace := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hint_single (q : Fin m) : Integrable (fun ω ↦ hutchinsonEst M (z q) ω) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hae_i :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz q i).map_eq
    have hae_j :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz q j).map_eq
    refine Integrable.of_bound
      ((((hz q i).aemeasurable.const_mul (M i j)).mul (hz q j).aemeasurable).aestronglyMeasurable)
      |M i j| ((hae_i.and hae_j).mono fun ω ⟨hi, hj⟩ ↦ ?_)
    have habs_i : |z q i ω| = 1 := by rcases hi with h | h <;> simp [h]
    have habs_j : |z q j ω| = 1 := by rcases hj with h | h <;> simp [h]
    simp [Real.norm_eq_abs, habs_i, habs_j]
  simp_rw [hutchinsonSampleEst_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_single q]
  have hmean (q : Fin m) : ∫ ω, hutchinsonEst M (z q) ω ∂P = M.trace :=
    integral_hutchinsonEst_eq_trace_rademacher M
      (hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hz q)
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

end Unbiasedness

/-! ### 3. Positive semidefinite Rademacher concentration and erratum counterexample -/

section PosSemidefOffDiag

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For a real positive semidefinite matrix `A`, the squared Frobenius sum of its off-diagonal
part is at most `A.trace ^ 2`. -/
theorem sum_sq_offDiagPart_le_trace_sq_of_posSemidef {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    ∑ i : d, ∑ j : d, A.offDiagPart i j ^ 2 ≤ A.trace ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hfrob_sq : ∑ i : d, ∑ j : d, A i j ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  open scoped Matrix.Norms.Frobenius in
  have hle : ‖A‖ ^ 2 ≤ A.trace ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg A) hA.frobenius_norm_le_trace 2
  exact (Matrix.sum_sq_offDiagPart_le A).trans (hfrob_sq.trans_le hle)

/-- For a real positive semidefinite matrix `A`, the Euclidean operator norm of its off-diagonal
part is at most `A.trace`. -/
theorem l2_opNorm_offDiagPart_le_trace_of_posSemidef {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖) ≤ A.trace := by
  open scoped Matrix.Norms.Frobenius in
  have hfrob_off : ‖A.offDiagPart‖ ^ 2 = ∑ i : d, ∑ j : d, A.offDiagPart i j ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  open scoped Matrix.Norms.Frobenius in
  have hfrob_le : ‖A.offDiagPart‖ ≤ A.trace :=
    le_of_sq_le_sq (hfrob_off ▸ sum_sq_offDiagPart_le_trace_sq_of_posSemidef hA) hA.trace_nonneg
  exact (Matrix.l2_opNorm_le_frobenius A.offDiagPart).trans hfrob_le

end PosSemidefOffDiag

section PosSemidefRademacher

variable {Ω d : Type*} [MeasurableSpace Ω]

private lemma iIndepFun_sample_rows [Finite d] {P : Measure Ω} {m : ℕ} {z : Fin m → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin m × d ↦ z p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (z q i) P) :
    iIndepFun (fun q ω i ↦ z q i ω) P := by
  cases nonempty_fintype d
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
  let e : (Fin m × d → ℝ) ≃ᵐ (Fin m → d → ℝ) :=
    ⟨Equiv.curry (Fin m) d ℝ,
      measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (q, i),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun q : Fin m ↦ Measure.pi fun i : d ↦ P.map (z q i)).map e.symm =
      Measure.pi fun p : Fin m × d ↦ P.map (z p.1 p.2) := by
    have (q : Fin m) (i : d) : IsProbabilityMeasure (P.map (z q i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ, Set.preimage_univ, measure_univ]⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun q : Fin m ↦ Set.univ.pi fun i : d ↦ s (q, i) by
        ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × d ↦ P.map (z p.1 p.2) (s p)).symm
  rw [show P.map (fun ω q i ↦ z q i ω) =
        (P.map (fun (ω : Ω) (p : Fin m × d) ↦ z p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : Fin m × d) ↦ z p.1 p.2 ω) =
        Measure.pi fun p ↦ P.map (z p.1 p.2)
      from hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
  exact ((hindep.precomp (g := fun i ↦ (q, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm

private lemma aemeasurable_hutchinsonSampleEst_of_hasLaw [Fintype d] {P : Measure Ω}
    (A : Matrix d d ℝ) {m : ℕ} {z : Fin m → d → Ω → ℝ}
    (hz : ∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P) :
    AEMeasurable (fun ω ↦ hutchinsonSampleEst A m z ω) P := by
  simp_rw [hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun q _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hz q i).aemeasurable.const_mul (A i j)).mul (hz q j).aemeasurable).const_mul _

/-- **All-`ε > 0` positive semidefinite Rademacher Hutchinson sample-complexity bound**:
for any positive semidefinite matrix `A : Matrix d d ℝ`, mutually independent Rademacher probing
entries `z : Fin m → d → Ω → ℝ`, `ε > 0`, `δ > 0`, and
`(4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) * log (2 / δ) ≤ m`, the relative error exceeds `ε * A.trace` with
probability at most `δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef_all_eps
    [Fintype d] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {m : ℕ} {z : Fin m → d → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × d ↦ z p.1 p.2) P)
    (hz : ∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : (4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) * Real.log (2 / δ) ≤ (m : ℝ)) :
    P.real {ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|} ≤ δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (probReal_univ.trans_le hδ1)
  push Not at hδ1
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ]; linarith)
  have hcoeff_pos : 0 < 4 * ε⁻¹ ^ 2 + 4 * ε⁻¹ := by positivity
  have hm_pos_real : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos hcoeff_pos hlog) hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  rcases hA.trace_nonneg.eq_or_lt with htr0 | htr_pos
  · have hA0 : A = 0 := by
      open scoped Matrix.Norms.Frobenius in
      exact norm_eq_zero.mp (le_antisymm (htr0 ▸ hA.frobenius_norm_le_trace) (norm_nonneg A))
    subst hA0
    have hemp : {ω : Ω | ε * (0 : Matrix d d ℝ).trace <
        |hutchinsonSampleEst (0 : Matrix d d ℝ) m z ω - (0 : Matrix d d ℝ).trace|} = ∅ := by
      ext ω; simp
    rw [hemp, measureReal_empty]
    exact hδ.le
  · set v_tr : ℝ≥0 := 2 * Real.toNNReal (A.trace ^ 2)
    set c_tr : ℝ≥0 := 2 * Real.toNNReal A.trace
    have hsingle (q : Fin m) :
        HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (z q) ω - A.trace) v_tr c_tr P := by
      have hind_q := hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      have hsg := hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp hind_q (hz q) A
      simp_rw [← hutchinsonEst_def] at hsg
      refine hsg.mono ?_ ?_
      · dsimp [v_tr]
        gcongr
        exact sum_sq_offDiagPart_le_trace_sq_of_posSemidef hA
      · open scoped Matrix.Norms.L2Operator in
        dsimp [c_tr]
        gcongr
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hA.trace_nonneg]
        exact l2_opNorm_offDiagPart_le_trace_of_posSemidef hA
    have hind_est : iIndepFun (fun q ω ↦ hutchinsonEst A (z q) ω - A.trace) P := by
      simp_rw [hutchinsonEst_def, quadForm_def]
      exact (iIndepFun_sample_rows hindep fun q i ↦ (hz q i).aemeasurable).comp
        (fun _ x ↦ (∑ i : d, ∑ j : d, A i j * x i * x j) - A.trace) (fun _ ↦ by fun_prop)
    have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_est
      (v := fun _ ↦ v_tr) (c := fun _ ↦ c_tr) (s := Finset.univ)
      (fun q _ ↦ hsingle q)).const_mul ((m : ℝ)⁻¹)
    have hmr : (m : ℝ) ≠ 0 := hm_pos_real.ne'
    have hinv : ‖(m : ℝ)⁻¹‖ = (m : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos_real)]
    rw [show (fun ω ↦ (m : ℝ)⁻¹ * ∑ q : Fin m, (hutchinsonEst A (z q) ω - A.trace)) =
        fun ω ↦ hutchinsonSampleEst A m z ω - A.trace from
      funext fun ω ↦ (hutchinsonSampleEst_sub_trace A hm_pos z ω).symm] at hscaled
    have hsg_avg : HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonSampleEst A m z ω - A.trace)
        (v_tr / (m : ℝ≥0)) (c_tr / (m : ℝ≥0)) P := by
      refine hscaled.mono ?_ ?_
      · change ((‖(m : ℝ)⁻¹‖₊ ^ 2 * ∑ _q : Fin m, v_tr : ℝ≥0) : ℝ) ≤
          ((v_tr / (m : ℝ≥0) : ℝ≥0) : ℝ)
        push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by field_simp [hmr])
      · change ((‖(m : ℝ)⁻¹‖₊ * Finset.univ.sup (fun _ : Fin m ↦ c_tr) : ℝ≥0) : ℝ) ≤
          ((c_tr / (m : ℝ≥0) : ℝ≥0) : ℝ)
        rw [Finset.sup_const ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
        exact le_of_eq (by field_simp [hmr])
    set t : ℝ := ε * A.trace
    have ht_pos : 0 < t := mul_pos hε htr_pos
    have hsub : {ω | t < |hutchinsonSampleEst A m z ω - A.trace|} ⊆
        {ω | t ≤ |hutchinsonSampleEst A m z ω - A.trace|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact hω.le
    refine (measureReal_mono hsub).trans ((hsg_avg.measureReal_abs_ge_le ht_pos.le).trans ?_)
    have hexp_eq : -t ^ 2 / (2 * (((v_tr / (m : ℝ≥0) : ℝ≥0) : ℝ) +
        ((c_tr / (m : ℝ≥0) : ℝ≥0) : ℝ) * t)) =
        -(m : ℝ) / (4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) := by
      push_cast [v_tr, c_tr]
      rw [Real.coe_toNNReal _ (sq_nonneg A.trace), Real.coe_toNNReal _ hA.trace_nonneg]
      dsimp [t]
      have htr_ne : A.trace ≠ 0 := htr_pos.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      have hden1 : 4 + 4 * ε ≠ 0 := by positivity
      field_simp [hmr, htr_ne, hε_ne, hden1]
      ring
    rw [hexp_eq]
    have hlog_le : Real.log (2 / δ) ≤ (m : ℝ) / (4 * ε⁻¹ ^ 2 + 4 * ε⁻¹) :=
      (le_div_iff₀' hcoeff_pos).mpr hm
    have hexp_le : Real.exp (-(m : ℝ) / (4 * ε⁻¹ ^ 2 + 4 * ε⁻¹)) ≤ δ / 2 := by
      rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
      exact inv_anti₀ (div_pos two_pos hδ)
        ((Real.exp_log (div_pos two_pos hδ)).symm.trans_le (Real.exp_le_exp.mpr hlog_le))
    linarith

/-- **Repaired positive semidefinite Rademacher Hutchinson tail bound**: for any positive
semidefinite matrix `A`, mutually independent Rademacher probing entries `z : Fin m → d → Ω → ℝ`,
`0 < ε ≤ 1 / 2`, `0 < δ`, and `6 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`, the relative error exceeds
`ε * A.trace` with probability at most `δ`. -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef
    [Fintype d] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {m : ℕ} {z : Fin m → d → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × d ↦ z p.1 p.2) P)
    (hz : ∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P)
    {ε δ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hm : 6 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    P.real {ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|} ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (probReal_univ.trans_le hδ1)
  push Not at hδ1
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  have hcoeff_le : 4 * ε⁻¹ ^ 2 + 4 * ε⁻¹ ≤ 6 * ε⁻¹ ^ 2 := by
    have hmul : (4 * ε⁻¹ ^ 2) * ε ≤ (4 * ε⁻¹ ^ 2) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    have hcancel : (4 * ε⁻¹ ^ 2) * ε = 4 * ε⁻¹ := by
      have hε_ne : ε ≠ 0 := hε.ne'
      field_simp [hε_ne]
    linarith
  exact measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef_all_eps
    hA hindep hz hε hδ ((mul_le_mul_of_nonneg_right hcoeff_le hlog_nonneg).trans hm)

/-- **Repaired positive semidefinite Rademacher Hutchinson success-probability bound**: under
`0 < ε ≤ 1 / 2`, `0 < δ`, and `6 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`, the relative-error bound
`|hutchinsonSampleEst A m z ω - A.trace| ≤ ε * A.trace` holds with probability at least `1 - δ`. -/
theorem one_sub_delta_le_measureReal_abs_hutchinsonSampleEst_sub_trace_le_rademacher_posSemidef
    [Fintype d] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {m : ℕ} {z : Fin m → d → Ω → ℝ} (hindep : iIndepFun (fun p : Fin m × d ↦ z p.1 p.2) P)
    (hz : ∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P)
    {ε δ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hm : 6 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A m z ω - A.trace| ≤ ε * A.trace} := by
  have hnull :
      NullMeasurableSet {ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|} P :=
    nullMeasurableSet_lt aemeasurable_const
      ((aemeasurable_hutchinsonSampleEst_of_hasLaw A hz).sub_const A.trace).norm
  have hcompl : {ω | |hutchinsonSampleEst A m z ω - A.trace| ≤ ε * A.trace} =
      {ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith [measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef
    hA hindep hz hε hε_le hδ hm]

/-- **Counterexample to the unrestricted `ε > 0` Rademacher Hutchinson bound**: on `Fin 8`, the
all-ones positive semidefinite matrix `A = Matrix.of 1` with `m = 1`, `ε = 13 / 2`, and
`δ = 2 * exp (-7)` satisfies `6 * ε⁻¹ ^ 2 * log (2 / δ) = 168 / 169 ≤ 1 = m`, yet the failure
event `{ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|}` contains both monochromatic
vectors `±1` of total probability `1 / 128 > δ`. -/
theorem exists_posSemidef_rademacher_hutchinson_counterexample_of_gt_half :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : Matrix (Fin 8) (Fin 8) ℝ) (m : ℕ) (z : Fin m → Fin 8 → Ω → ℝ) (ε δ : ℝ),
      A.PosSemidef ∧
      iIndepFun (fun p : Fin m × Fin 8 ↦ z p.1 p.2) P ∧
      (∀ q i, HasLaw (z q i) TauCeti.Probability.rademacherMeasure P) ∧
      0 < ε ∧ 0 < δ ∧
      6 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ) ∧
      δ < P.real {ω | ε * A.trace < |hutchinsonSampleEst A m z ω - A.trace|} := by
  let Ω := Fin 1 × Fin 8 → ℝ
  let P : Measure Ω := Measure.pi fun _ : Fin 1 × Fin 8 ↦ TauCeti.Probability.rademacherMeasure
  let u : Fin 8 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.vecMulVec u u
  let z : Fin 1 → Fin 8 → Ω → ℝ := fun q i ω ↦ ω (q, i)
  let ε : ℝ := 13 / 2
  let δ : ℝ := 2 * Real.exp (-7)
  have hA_psd : A.PosSemidef := by
    simpa only [A, star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hindep : iIndepFun (fun p : Fin 1 × Fin 8 ↦ z p.1 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz (q : Fin 1) (i : Fin 8) : HasLaw (z q i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply (q, i)).aemeasurable, (measurePreserving_eval _ (q, i)).map_eq⟩
  have hε_pos : 0 < ε := by norm_num [ε]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hdiv : 2 / δ = Real.exp 7 := by
    calc 2 / δ = (Real.exp (-7))⁻¹ := by dsimp [δ]; field_simp
      _ = Real.exp 7 := by rw [← Real.exp_neg, neg_neg]
  have hlog : Real.log (2 / δ) = 7 := by rw [hdiv, Real.log_exp]
  have hm_le : 6 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ ((1 : ℕ) : ℝ) := by
    rw [hlog]; dsimp [ε]; norm_num
  have htr : A.trace = 8 := by
    simp [A, u, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
  let ωPos : Ω := fun _ ↦ 1
  let ωNeg : Ω := fun _ ↦ -1
  have hne : ωPos ≠ ωNeg := by
    intro h
    have h00 := congr_fun h (0, 0)
    norm_num [ωPos, ωNeg] at h00
  have hestPos : hutchinsonSampleEst A 1 z ωPos = 64 := by
    rw [hutchinsonSampleEst_one, hutchinsonEst_def, quadForm_def]
    simp [A, u, z, ωPos, Matrix.vecMulVec_apply]
    norm_num
  have hestNeg : hutchinsonSampleEst A 1 z ωNeg = 64 := by
    rw [hutchinsonSampleEst_one, hutchinsonEst_def, quadForm_def]
    simp [A, u, z, ωNeg, Matrix.vecMulVec_apply]
    norm_num
  have hsub : ({ωPos, ωNeg} : Set Ω) ⊆
      {ω | ε * A.trace < |hutchinsonSampleEst A 1 z ω - A.trace|} := by
    intro ω hω
    rcases hω with rfl | rfl
    · rw [Set.mem_ofPred_eq, htr, hestPos]; dsimp [ε]; norm_num
    · rw [Set.mem_ofPred_eq, htr, hestNeg]; dsimp [ε]; norm_num
  have hatom (c : ℝ) (hc : c = -1 ∨ c = 1) :
      P.real {fun _ : Fin 1 × Fin 8 ↦ c} = 1 / 256 := by
    have hpi : ({fun _ : Fin 1 × Fin 8 ↦ c} : Set Ω) =
        Set.univ.pi fun _ : Fin 1 × Fin 8 ↦ {c} := by
      ext f
      exact ⟨fun hf p _ ↦ congr_fun hf p, fun hf ↦ funext fun p ↦ hf p (Set.mem_univ p)⟩
    rw [measureReal_def, hpi, Measure.pi_pi]
    simp only [TauCeti.Probability.rademacherMeasure_singleton, hc, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hpair_real : P.real ({ωPos, ωNeg} : Set Ω) = 1 / 128 := by
    rw [Set.insert_eq,
      measureReal_union (Set.disjoint_singleton.mpr hne) (MeasurableSet.singleton ωNeg),
      hatom 1 (Or.inr rfl), hatom (-1) (Or.inl rfl)]
    norm_num
  have he7 : (256 : ℝ) < Real.exp 7 := by
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (5 / 2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hδ_lt : δ < 1 / 128 := by
    dsimp [δ]
    rw [Real.exp_neg]
    have hinv : (Real.exp 7)⁻¹ < (256 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he7
    linarith
  refine ⟨Ω, inferInstance, P, inferInstance, A, 1, z, ε, δ, hA_psd, hindep, hz, hε_pos, hδ_pos,
    hm_le, hδ_lt.trans_le ?_⟩
  rw [← hpair_real]
  exact measureReal_mono hsub

end PosSemidefRademacher

/-! ### 4. Graph triangle counting and control variates -/

section CubeControlVariate

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Two-matvec symmetry identity for cubic quadratic forms: when `A` is symmetric,
`z ⬝ᵥ ((A ^ 3) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ (A *ᵥ z))`, requiring only two matrix-vector products
`v = A *ᵥ z` and `A *ᵥ v`. -/
theorem dotProduct_pow_three_mulVec_of_isSymm {A : Matrix d d ℝ} (hA : A.IsSymm) (z : d → ℝ) :
    z ⬝ᵥ ((A ^ 3) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ (A *ᵥ z)) := by
  have hpow : (A ^ 3) *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
    rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hpow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

/-- Algebraic control-variate decomposition of the cubic trace `(A ^ 3).trace` for any real
scalars `a₁, a₂ : ℝ`. -/
theorem trace_cube_eq_trace_controlVariate (A : Matrix d d ℝ) (a₁ a₂ : ℝ) :
    (A ^ 3).trace =
      (A ^ 3 - a₂ • A ^ 2 - a₁ • A).trace + a₁ * A.trace + a₂ * (A ^ 2).trace := by
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

end CubeControlVariate

section TriangleControlVariates

variable {V : Type*}

/-- The number of nonzero entries `(G.adjMatrix R).nnz` of a finite simple graph's adjacency matrix
over any nontrivial `(0, 1)`-carrier equals `Fintype.card G.Dart`. -/
theorem nnz_adjMatrix_eq_card_dart [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    (G.adjMatrix R).nnz = Fintype.card G.Dart := by
  rw [Matrix.nnz_def, Set.ncard_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.1, by
        have hp : G.adjMatrix R p.1.1 p.1.2 ≠ 0 := p.2
        simpa [SimpleGraph.adjMatrix_apply, NeZero.ne (1 : R)] using hp⟩
      invFun := fun d ↦ ⟨d.toProd, by
        change G.adjMatrix R d.toProd.1 d.toProd.2 ≠ 0
        simp [SimpleGraph.adjMatrix_apply, d.adj, NeZero.ne (1 : R)]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- The number of nonzero entries `(G.adjMatrix R).nnz` of a finite simple graph's adjacency matrix
equals twice the number of undirected edges `2 * #G.edgeFinset`. -/
theorem nnz_adjMatrix_eq_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    (G.adjMatrix R).nnz = 2 * #G.edgeFinset := by
  rw [nnz_adjMatrix_eq_card_dart G R, G.dart_card_eq_twice_card_edges]

/-- For a finite simple graph `G`, the trace of `(G.adjMatrix ℝ) ^ 2` equals the number of nonzero
entries `(G.adjMatrix ℝ).nnz`. -/
theorem trace_adjMatrix_sq_eq_nnz [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 2).trace = ((G.adjMatrix ℝ).nnz : ℝ) := by
  rw [sq, Matrix.trace]
  simp only [Matrix.diag_apply, G.adjMatrix_mul_self_apply_self]
  norm_cast
  rw [← G.dart_card_eq_sum_degrees, nnz_adjMatrix_eq_card_dart G ℝ]

/-- One sixth of the cubic adjacency trace `((G.adjMatrix ℝ) ^ 3).trace` equals the number of
triangles `#(G.cliqueFinset 3)` in `G`. -/
theorem one_sixth_mul_trace_adjMatrix_cube_eq_card_cliqueFinset_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 / 6 : ℝ) * ((G.adjMatrix ℝ) ^ 3).trace = (#(G.cliqueFinset 3) : ℝ) := by
  rw [G.trace_adjMatrix_cube_eq_six_mul_cycleCount, G.cycleCount_three_eq_card_cliqueFinset_three]
  ring

/-- **Control-variate isotropic expectation identity for graph triangle counting**: for a finite
simple graph `G`, any `P`-almost-everywhere measurable isotropic random vector `z : Ω → V → ℝ`
with `𝔼[z zᵀ] = I`, and any real control-variate weights `a₁, a₂ : ℝ`, the cubic trace satisfies
`((G.adjMatrix ℝ) ^ 3).trace = ∫ z ω ⬝ᵥ ((A ^ 3 - a₂ • A ^ 2 - a₁ • A) *ᵥ z ω) ∂P + a₂ * A.nnz`
because `A.trace = 0` and `(A ^ 2).trace = A.nnz`. -/
theorem trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz_of_isotropic {Ω : Type*}
    [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {P : Measure Ω} (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : Ω → V → ℝ} (hz : AEMeasurable z P)
    (hcov : Matrix.matrixExpectation P (fun ω ↦ Matrix.vecMulVec (z ω) (z ω)) = 1) (a₁ a₂ : ℝ) :
    ((G.adjMatrix ℝ) ^ 3).trace =
      (∫ ω, z ω ⬝ᵥ
        (((G.adjMatrix ℝ) ^ 3 - a₂ • (G.adjMatrix ℝ) ^ 2 - a₁ • G.adjMatrix ℝ) *ᵥ z ω) ∂P) +
        a₂ * ((G.adjMatrix ℝ).nnz : ℝ) := by
  rw [trace_cube_eq_trace_controlVariate (G.adjMatrix ℝ) a₁ a₂,
    ← integral_dotProduct_mulVec_eq_trace _ hz hcov, G.trace_adjMatrix ℝ,
    trace_adjMatrix_sq_eq_nnz G]
  ring

/-- **Control-variate Rademacher expectation identity for graph triangle counting**: for a finite
simple graph `G`, mutually independent Rademacher probing entries `z : V → Ω → ℝ`, and any real
control-variate weights `a₁, a₂ : ℝ`, the cubic trace satisfies
`((G.adjMatrix ℝ) ^ 3).trace = ∫ hutchinsonEst (A ^ 3 - a₂ • A ^ 2 - a₁ • A) z ∂P + a₂ * A.nnz`
because `A.trace = 0` and `(A ^ 2).trace = A.nnz`. -/
theorem trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz {Ω : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {P : Measure Ω} (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ v, HasLaw (z v) TauCeti.Probability.rademacherMeasure P) (a₁ a₂ : ℝ) :
    ((G.adjMatrix ℝ) ^ 3).trace =
      (∫ ω, hutchinsonEst
        ((G.adjMatrix ℝ) ^ 3 - a₂ • (G.adjMatrix ℝ) ^ 2 - a₁ • G.adjMatrix ℝ) z ω ∂P) +
        a₂ * ((G.adjMatrix ℝ).nnz : ℝ) := by
  rw [trace_cube_eq_trace_controlVariate (G.adjMatrix ℝ) a₁ a₂,
    ← ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher _ hindep hz,
    G.trace_adjMatrix ℝ, trace_adjMatrix_sq_eq_nnz G]
  ring

/-- **Intended-domain non-vacuity and strict variance-reduction witness on `K₄`**: on
`completeGraph (Fin 4)` (which has `4` triangles and `nnz = 12`), under independent Rademacher
probing on `Fin 4 → ℝ`, choosing `a₂ = 2` and `a₁ = 3` reduces the variance of the cubic trace
estimator from `1176` to `0` (`0 < variance (hutchinsonEst (A ^ 3) z) P`) while preserving exact
unbiasedness `(A ^ 3).trace = ∫ hutchinsonEst (A ^ 3 - 2 • A ^ 2 - 3 • A) z ∂P + 2 * A.nnz`. -/
theorem exists_completeGraph_fin_four_controlVariate_variance_lt :
    let G := SimpleGraph.completeGraph (Fin 4)
    let A := G.adjMatrix ℝ
    #(G.cliqueFinset 3) = 4 ∧
      A.nnz = 12 ∧
      (1 / 6 : ℝ) * (A ^ 3).trace = 4 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (z : Fin 4 → Ω → ℝ) (a₁ a₂ : ℝ),
        iIndepFun z P ∧
        (∀ v, HasLaw (z v) TauCeti.Probability.rademacherMeasure P) ∧
        a₂ = 2 ∧
        (A ^ 3).trace =
          (∫ ω, hutchinsonEst (A ^ 3 - a₂ • A ^ 2 - a₁ • A) z ω ∂P) + a₂ * (A.nnz : ℝ) ∧
        variance (hutchinsonEst (A ^ 3 - a₂ • A ^ 2 - a₁ • A) z) P = 0 ∧
        0 < variance (hutchinsonEst (A ^ 3) z) P := by
  dsimp only
  set G := SimpleGraph.completeGraph (Fin 4)
  set A := G.adjMatrix ℝ
  have hcl : #(G.cliqueFinset 3) = 4 := by decide
  have hnnz : A.nnz = 12 := by
    rw [nnz_adjMatrix_eq_card_dart G ℝ]
    decide
  have htr : (1 / 6 : ℝ) * (A ^ 3).trace = 4 := by
    rw [one_sixth_mul_trace_adjMatrix_cube_eq_card_cliqueFinset_three G, hcl]
    norm_num
  refine ⟨hcl, hnnz, htr, Fin 4 → ℝ, inferInstance,
    Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure, inferInstance,
    fun v ω ↦ ω v, 3, 2, ?_⟩
  let P : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure
  let z : Fin 4 → (Fin 4 → ℝ) → ℝ := fun v ω ↦ ω v
  have hindep : iIndepFun z P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz (v : Fin 4) : HasLaw (z v) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply v).aemeasurable, (measurePreserving_eval _ v).map_eq⟩
  have hcv_zero : A ^ 3 - (2 : ℝ) • A ^ 2 - (3 : ℝ) • A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, pow_succ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hA3_symm : (A ^ 3).IsSymm := (G.isSymm_adjMatrix).pow 3
  have hA3_01 : (A ^ 3).offDiagPart 0 1 = 7 := by
    rw [Matrix.offDiagPart_apply_of_ne _ (by decide)]
    simp [A, G, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hvar_pos : 0 < variance (hutchinsonEst (A ^ 3) z) P := by
    rw [variance_hutchinsonEst_rademacher hA3_symm hindep hz]
    have h01 : (49 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, (A ^ 3).offDiagPart i j ^ 2 := by
      calc (49 : ℝ) = (A ^ 3).offDiagPart 0 1 ^ 2 := by rw [hA3_01]; norm_num
        _ ≤ ∑ j : Fin 4, (A ^ 3).offDiagPart 0 j ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 1)
        _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (A ^ 3).offDiagPart i j ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ 0)
    linarith
  refine ⟨hindep, hz, rfl,
    trace_adjMatrix_cube_eq_integral_controlVariate_add_nnz G hindep hz 3 2, ?_, hvar_pos⟩
  rw [hcv_zero]
  have hzero_fn : hutchinsonEst (0 : Matrix (Fin 4) (Fin 4) ℝ) z = 0 := by
    funext ω; exact hutchinsonEst_zero_matrix z ω
  rw [hzero_fn, variance_zero]

end TriangleControlVariates

end Papers.arxiv_2103_10516
