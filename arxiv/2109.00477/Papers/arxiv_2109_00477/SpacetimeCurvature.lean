module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.EinsteinTensor
public import PaperLib.Geometry.RobertsonWalker.EinsteinTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import all PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles

/-!
# Coordinate 4-Metrics, Intrinsic Curvature Bridge, Einstein Tensor, and Energy Conditions

Coordinate-to-manifold infrastructure for 4-dimensional Lorentzian spacetimes on open coordinate
domains `U : Opens (Fin 4 → ℝ)` (`I := 𝓘(ℝ, Fin 4 → ℝ)`), connecting explicit metric matrices
and stress-energy tensors to TauCeti's intrinsic `ContMDiffNondegenerateMetric`,
`IsLorentzianMetric 3`, `leviCivitaConnection`, `ricciTensor`, `scalarCurvature`, `ricciOp`, and
`divBilin` via canonical `PaperLib` carriers and theorems:

* **4D bilinear forms and coordinate metrics** (`matrixBilin4`, `coordBilin4`, `coordMetric`,
  `coordDiagMetric`): delegates `coordMetric` to
  `TopologicalSpace.Opens.contMDiffNondegenerateMetricOfMatrix`
  (`PaperLib.Geometry.PseudoRiemannian.EinsteinTensor`), retaining `matrixBilin4`,
  `coordBilin4`, `coordDiagMetric`, and `isLorentzianMetric_coordDiagMetric`.
* **Coordinate jet bridge**: delegates `ricciTensor_coordMetric_eq` and
  `scalarCurvature_coordMetric_eq` to the matrix-metric bridges in
  `PaperLib.Geometry.PseudoRiemannian.EinsteinTensor`, together with `christoffelSymbol`,
  `einsteinMixedOfJet`, and `coordDivOfJet` bridges (`christoffelSymbol_coordMetric_eq`,
  `einsteinOp_coordMetric_eq`, `einsteinTensor_coordMetric_eq`, `divBilin_coordMetric_eq`).
* **Intrinsic Einstein tensor and mixed Einstein operator** (`einsteinTensor`, `einsteinOp`,
  `einsteinMixedOfJet`): delegates `einsteinTensor` to
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.einsteinTensor`
  (`PaperLib.Geometry.LorentzianSpacetime.EinsteinBlackHoles`) and `einsteinOp` to
  `RobertsonWalker.einsteinOp` (`PaperLib.Geometry.RobertsonWalker.EinsteinTensor`).
* **Weak energy condition** (`WeakEnergyCondition`): delegates to
  `LorentzianSpacetime.WeakEnergyCondition`
  (`PaperLib.Geometry.LorentzianSpacetime.EinsteinBlackHoles`), together with the Type I
  diagonal equivalence (`weakEnergyCondition_diag_iff`).

## Main declarations

* `Papers.arxiv_2109_00477.matrixBilin4`,
  `Papers.arxiv_2109_00477.coordMetric`,
  `Papers.arxiv_2109_00477.coordDiagMetric`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_coordDiagMetric`
* `Papers.arxiv_2109_00477.christoffelSymbol_coordMetric_eq`,
  `Papers.arxiv_2109_00477.ricciTensor_coordMetric_eq`,
  `Papers.arxiv_2109_00477.scalarCurvature_coordMetric_eq`,
  `Papers.arxiv_2109_00477.divBilin_coordMetric_eq`
* `Papers.arxiv_2109_00477.einsteinTensor`,
  `Papers.arxiv_2109_00477.einsteinOp`,
  `Papers.arxiv_2109_00477.einsteinMixedOfJet`,
  `Papers.arxiv_2109_00477.einsteinTensor_coordMetric_eq`
* `Papers.arxiv_2109_00477.WeakEnergyCondition`,
  `Papers.arxiv_2109_00477.weakEnergyCondition_diag_iff`

## Source correspondence

Supports the intrinsic tensor calculus across Sections 4–8 of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`),
in particular the Einstein equations, covariant conservation laws `` and
``, and the Type I weak energy condition analysis (L276–298, L400).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle CovariantDerivative Filter LinearMap Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold Matrix NNReal Real Topology

noncomputable section

/-! ### 1. Matrix Bilinear Forms and Coordinate 4-Metrics on `Opens (Fin 4 → ℝ)` -/

section CoordMetrics

/-- Coordinate projection `Fin 4 → ℝ` to coordinate `i` as a continuous linear form. -/
def proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-- Continuous symmetric/general bilinear form on `Fin 4 → ℝ` associated to a `4 × 4` real
matrix `M`. -/
def matrixBilin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, M i j • ((proj4 i).smulRight (proj4 j))

/-- Unfolding lemma for `matrixBilin4`. -/
theorem matrixBilin4_def (M : Matrix (Fin 4) (Fin 4) ℝ) :
    matrixBilin4 M = ∑ i : Fin 4, ∑ j : Fin 4, M i j • ((proj4 i).smulRight (proj4 j)) := by
  rfl

/-- Pointwise evaluation of `matrixBilin4`. -/
@[simp, grind =]
theorem matrixBilin4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    matrixBilin4 M u v = ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j := by
  simp only [matrixBilin4_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, proj4, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The matrix of `matrixBilin4 M` in the standard basis `Pi.basisFun ℝ (Fin 4)` is `M`. -/
@[simp]
theorem toMatrix₂_matrixBilin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (matrixBilin4 M).toBilinForm = M := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, Pi.basisFun_apply,
    Pi.single_apply]

/-- Symmetry of `matrixBilin4 M` from symmetry of `M`. -/
theorem isSymm_matrixBilin4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    (matrixBilin4 M).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilin4_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := congrFun (congrFun hM j) i
  rw [hij]
  ring

/-- Nondegeneracy of `matrixBilin4 M` when `M.det ≠ 0`. -/
theorem nondegenerate_matrixBilin4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0) :
    (matrixBilin4 M).toBilinForm.Nondegenerate :=
  LinearMap.nondegenerate_of_det_ne_zero (Pi.basisFun ℝ (Fin 4))
    (by simpa only [toMatrix₂_matrixBilin4] using hdet)

/-- Smoothness of `fun x ↦ matrixBilin4 (M x)` on `U` from smoothness of the entries. -/
theorem contDiffOn_matrixBilin4 {s : Set (Fin 4 → ℝ)}
    {M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ matrixBilin4 (M x)) s := by
  have hsum : ContDiffOn ℝ ∞ (fun x ↦
      ∑ i : Fin 4, ∑ j : Fin 4, M x i j • ((proj4 i).smulRight (proj4 j))) s :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM i j).smul contDiffOn_const
  simpa only [matrixBilin4_def] using hsum

/-- Smooth symmetric field of bilinear forms on `U : Opens (Fin 4 → ℝ)` induced by a matrix field
`M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ`. -/
def coordBilin4 (U : Opens (Fin 4 → ℝ)) (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  let amb (y : Fin 4 → ℝ) :
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ :=
    let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (matrixBilin4 (M y))
  { toFun := fun x ↦ TauCeti.Manifold.restrictOpenTangentSpaceBilinear amb U x
    contMDiff_toFun := fun x₀ ↦ by
      have hcont : ContDiffOn ℝ ∞ (fun y ↦ matrixBilin4 (M y)) U := contDiffOn_matrixBilin4 hM
      have hcdAt : ContDiffAt ℝ ∞ (fun y ↦ matrixBilin4 (M y)) x₀.1 :=
        hcont.contDiffAt (U.isOpen.mem_nhds x₀.2)
      have hsec : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
          (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
          (fun y : Fin 4 → ℝ ↦
            TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) y (amb y))
          x₀.1 := by
        rw [contMDiffAt_section_iff]
        refine hcdAt.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        ext v w
        dsimp only [amb]
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
          Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
          TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
          OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
          Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
          inf_of_le_left, mem_univ, Trivialization.coe_linearMapAt_of_mem,
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
        rfl
      exact TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear hsec }

/-- Pointwise evaluation of `coordBilin4`. -/
@[simp, grind =]
theorem coordBilin4_apply (U : Opens (Fin 4 → ℝ)) (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    coordBilin4 U M hM x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u : Fin 4 → ℝ) i *
          M x.1 i j *
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v : Fin 4 → ℝ) j := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (fun y ↦
    let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (matrixBilin4 (M y)))
    U x u v = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  change matrixBilin4 (M x.1)
    (NormedSpace.fromTangentSpace (x : Fin 4 → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u))
    (NormedSpace.fromTangentSpace (x : Fin 4 → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v)) = _
  rw [matrixBilin4_apply]
  rfl

/-- Canonical 4D smooth nondegenerate metric on `U : Opens (Fin 4 → ℝ)` built from a smooth
pointwise symmetric invertible matrix field `M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ`. -/
abbrev coordMetric (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  U.contMDiffNondegenerateMetricOfMatrix M hM hsymm hdet

/-- Pointwise evaluation of `coordMetric`. -/
@[grind =]
theorem coordMetric_apply (U : Opens (Fin 4 → ℝ)) (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    coordMetric U M hM hsymm hdet x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u : Fin 4 → ℝ) i *
          M x.1 i j *
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v : Fin 4 → ℝ) j := by
  rw [coordMetric, TopologicalSpace.Opens.contMDiffNondegenerateMetricOfMatrix_apply]
  simp only [NormedSpace.fromTangentSpace_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma contDiffOn_diag_matrix (U : Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ Matrix.diagonal (d x) i j) U := by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.diagonal_apply_eq] using hd i
  · simpa [Matrix.diagonal_apply_ne _ hij] using contDiffOn_const (c := (0 : ℝ))

lemma det_diag_ne_zero (d : Fin 4 → ℝ) (hd : ∀ i : Fin 4, d i ≠ 0) :
    (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- Diagonal 4D smooth nondegenerate metric on `U : Opens (Fin 4 → ℝ)` with metric coefficients
`d x : Fin 4 → ℝ` satisfying `d x i ≠ 0` on `U`. -/
def coordDiagMetric (U : Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hne : ∀ x ∈ U, ∀ i : Fin 4, d x i ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  coordMetric U (fun x ↦ Matrix.diagonal (d x)) (contDiffOn_diag_matrix U d hd)
    (fun _ _ ↦ Matrix.isSymm_diagonal _) (fun x hx ↦ det_diag_ne_zero (d x) (hne x hx))

/-- Unfolding lemma for `coordDiagMetric`. -/
theorem coordDiagMetric_def (U : Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hne : ∀ x ∈ U, ∀ i : Fin 4, d x i ≠ 0) :
    coordDiagMetric U d hd hne =
      coordMetric U (fun x ↦ Matrix.diagonal (d x)) (contDiffOn_diag_matrix U d hd)
        (fun _ _ ↦ Matrix.isSymm_diagonal _) (fun x hx ↦ det_diag_ne_zero (d x) (hne x hx)) := by
  rfl

/-- Pointwise evaluation of `coordDiagMetric` expanded over `Fin 4`. -/
@[simp, grind =]
theorem coordDiagMetric_apply (U : Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hne : ∀ x ∈ U, ∀ i : Fin 4, d x i ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    coordDiagMetric U d hd hne x u v =
      let u' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u
      let v' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v
      d x.1 0 * u' 0 * v' 0 + d x.1 1 * u' 1 * v' 1 +
        d x.1 2 * u' 2 * v' 2 + d x.1 3 * u' 3 * v' 3 := by
  rw [coordDiagMetric_def, coordMetric_apply]
  simp [Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

/-- Any `coordDiagMetric` with `d x 0 < 0` and `0 < d x 1, d x 2, d x 3` everywhere on `U` is
a genuine 4-dimensional Lorentzian metric of signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_coordDiagMetric (U : Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (h0 : ∀ x ∈ U, d x 0 < 0)
    (h1 : ∀ x ∈ U, 0 < d x 1) (h2 : ∀ x ∈ U, 0 < d x 2) (h3 : ∀ x ∈ U, 0 < d x 3) :
    let hne : ∀ x ∈ U, ∀ i : Fin 4, d x i ≠ 0 := fun x hx i ↦ by
      fin_cases i
      · exact (h0 x hx).ne
      · exact (h1 x hx).ne'
      · exact (h2 x hx).ne'
      · exact (h3 x hx).ne'
    TauCeti.Manifold.IsLorentzianMetric 3 (coordDiagMetric U d hd hne) := by
  intro hne
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  let g := coordDiagMetric U d hd hne
  let Q : QuadraticForm ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
    (g x).toBilinForm.toQuadraticMap
  let e : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun i ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm (Pi.single i 1)
  have he_eval (i j : Fin 4) : g x (e i) (e j) = if i = j then d x.1 i else 0 := by
    have he' (k : Fin 4) : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
        (e k) = Pi.single k 1 :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).apply_symm_apply _
    rw [show g = coordDiagMetric U d hd hne from rfl, coordDiagMetric_apply]
    dsimp only; rw [he' i, he' j]
    fin_cases i <;> fin_cases j <;> simp
  have hQ_pos : 3 ≤ _root_.sigPos Q := by
    let v : Fin 3 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun i ↦ e i.succ
    have hv_orth : Q.polarBilin.IsOrthoᵢ v := by
      intro i j hij
      have hne' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      have heij := he_eval i.succ j.succ
      have heji := he_eval j.succ i.succ
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h)] at heij
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h.symm)] at heji
      change Q.polarBilin (e i.succ) (e j.succ) = 0
      dsimp only [Q]
      rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
      change (g x) (e i.succ) (e j.succ) + (g x) (e j.succ) (e i.succ) = 0
      rw [heij, heji, add_zero]
    have hv_pos : ∀ i : Fin 3, 0 < Q (v i) := by
      intro i
      change 0 < g x (e i.succ) (e i.succ)
      rw [he_eval]
      simp only [↓reduceIte]
      fin_cases i
      · exact h1 x.1 x.2
      · exact h2 x.1 x.2
      · exact h3 x.1 x.2
    simpa only [Fintype.card_fin] using QuadraticForm.card_le_sigPos_of_isOrthoᵢ hv_orth hv_pos
  have hQ_neg : 1 ≤ _root_.sigNeg Q := by
    let w : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun _ ↦ e 0
    have hw_orth : Q.polarBilin.IsOrthoᵢ w := fun i j hij ↦ by
      fin_cases i; fin_cases j; exact False.elim (hij rfl)
    have hw_neg : ∀ i : Fin 1, Q (w i) < 0 := fun _ ↦ by
      change g x (e 0) (e 0) < 0
      rw [he_eval]
      simpa only [↓reduceIte] using h0 x.1 x.2
    simpa only [Fintype.card_fin] using QuadraticForm.card_le_sigNeg_of_isOrthoᵢ hw_orth hw_neg
  have hndQ : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
  rw [hrank] at hsum
  rw [Prod.ext_iff, TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst g x,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd g x]
  dsimp only [Q] at hQ_pos hQ_neg hsum
  exact ⟨by omega, by omega⟩

end CoordMetrics

/-! ### 2. Coordinate Jet Bridge for Connection, Curvature, Einstein Tensor, and Divergence -/

section CurvatureJetBridge

/-- Standard coordinate vector `∂_i` in `T_x U` corresponding to `Pi.single i 1 : Fin 4 → ℝ`. -/
def coordFrameVec (U : Opens (Fin 4 → ℝ)) (x : U) (i : Fin 4) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm (Pi.single i 1)

/-- Unfolding lemma for `coordFrameVec`. -/
theorem coordFrameVec_def (U : Opens (Fin 4 → ℝ)) (x : U) (i : Fin 4) :
    coordFrameVec U x i =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm (Pi.single i 1) := by
  rfl

/-- Applying `tangentSpaceOpenEquiv` to `coordFrameVec U x i` recovers `Pi.single i 1`. -/
theorem tangentSpaceOpenEquiv_coordFrameVec (U : Opens (Fin 4 → ℝ)) (x : U) (i : Fin 4) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x (coordFrameVec U x i) =
      Pi.single i 1 :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).apply_symm_apply _

/-- Standard coordinate basis `(∂_0, ∂_1, ∂_2, ∂_3)` of `T_x U`. -/
def coordBasis (U : Opens (Fin 4 → ℝ)) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (Pi.basisFun ℝ (Fin 4)).map
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin 4 → ℝ)).symm.toLinearEquiv.trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm.toLinearEquiv)

@[simp]
theorem coordBasis_apply (U : Opens (Fin 4 → ℝ)) (x : U) (i : Fin 4) :
    coordBasis U x i = coordFrameVec U x i := by
  simp only [coordBasis, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, coordFrameVec]
  rfl

/-- Coordinates of `coordFrameVec U x j` in `coordBasis U x` are Kronecker delta. -/
@[simp]
theorem coordBasis_repr_coordFrameVec (U : Opens (Fin 4 → ℝ)) (x : U) (j i : Fin 4) :
    (coordBasis U x).repr (coordFrameVec U x j) i = if i = j then 1 else 0 := by
  rw [← coordBasis_apply U x j, (coordBasis U x).repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- Value of `coordBilin4` on coordinate basis vectors `(∂_a, ∂_c)` is `M x₀ a c`. -/
theorem coordBilin4_coordFrameVec (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (x₀ : U) (a c : Fin 4) :
    coordBilin4 U M hM x₀ (coordFrameVec U x₀ a) (coordFrameVec U x₀ c) = M x₀.1 a c := by
  rw [coordBilin4_apply, tangentSpaceOpenEquiv_coordFrameVec, tangentSpaceOpenEquiv_coordFrameVec]
  simp [Pi.single_apply]

private lemma coordFrameVec_eq_localFrame (U : Opens (Fin 4 → ℝ)) (x₀ : U) (a : Fin 4) :
    coordFrameVec U x₀ a =
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀).localFrame
        (Pi.basisFun ℝ (Fin 4)) a x₀ := by
  rw [TauCeti.Manifold.localFrame_trivializationAt_self, coordFrameVec, Pi.basisFun_apply]
  exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply x₀ (Pi.single a 1)

/-- Value of `coordMetric` on coordinate basis vectors `(∂_a, ∂_c)` is `M x₀ a c`. -/
theorem coordMetric_coordFrameVec (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (x₀ : U) (a c : Fin 4) :
    coordMetric U M hM hsymm hdet x₀ (coordFrameVec U x₀ a) (coordFrameVec U x₀ c) =
      M x₀.1 a c := by
  rw [coordFrameVec_eq_localFrame, coordFrameVec_eq_localFrame]
  exact U.contMDiffNondegenerateMetricOfMatrix_localFrame M hM hsymm hdet x₀ a c

/-- First partial derivative tensor `∂_k M_{ij}` at `z : Fin 4 → ℝ`. -/
def matJetD1 (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ)
    (k i j : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ M y i j) z (Pi.single k 1)

/-- Pointwise evaluation of `matJetD1`. -/
@[simp, grind =]
theorem matJetD1_apply (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ)
    (k i j : Fin 4) :
    matJetD1 M z k i j = fderiv ℝ (fun y ↦ M y i j) z (Pi.single k 1) := by
  rfl

/-- Second partial derivative tensor `∂_m ∂_k M_{ij}` at `z : Fin 4 → ℝ`. -/
def matJetD2 (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ)
    (m k i j : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ M y' i j) y (Pi.single k 1)) z (Pi.single m 1)

/-- Pointwise evaluation of `matJetD2`. -/
@[simp, grind =]
theorem matJetD2_apply (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ)
    (m k i j : Fin 4) :
    matJetD2 M z m k i j =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ M y' i j) y (Pi.single k 1)) z (Pi.single m 1) := by
  rfl

/-- Mixed Einstein tensor `G^i_j` of a second-order coordinate jet `(G, dG, ddG)`. -/
def einsteinMixedOfJet (G : Matrix (Fin 4) (Fin 4) ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddG : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, G⁻¹ i k * (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet G dG ddG l k j l) -
    (1 / 2 : ℝ) * TauCeti.Manifold.scalarCurvatureOfJet G dG ddG * if i = j then 1 else 0

/-- Pointwise evaluation of `einsteinMixedOfJet`. -/
@[simp, grind =]
theorem einsteinMixedOfJet_apply (G : Matrix (Fin 4) (Fin 4) ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddG : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    einsteinMixedOfJet G dG ddG i j =
      ∑ k : Fin 4, G⁻¹ i k * (∑ l : Fin 4, TauCeti.Manifold.riemannOfJet G dG ddG l k j l) -
        (1 / 2 : ℝ) * TauCeti.Manifold.scalarCurvatureOfJet G dG ddG *
          if i = j then 1 else 0 := by
  rfl

/-- Coordinate divergence `(div_g T)_k = ∑_{i,l} g^{il} (∂_l T_{ik} - Γ^m_{li} T_{mk} -
Γ^m_{lk} T_{im})` of a `(0, 2)` tensor field jet `(T, dT)` against `(G, dG)`. -/
def coordDivOfJet (G : Matrix (Fin 4) (Fin 4) ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ∑ i : Fin 4, ∑ l : Fin 4, G⁻¹ i l *
    (dT l i k -
      ∑ m : Fin 4, TauCeti.Manifold.christoffelOfJet G dG l i m * T m k -
      ∑ m : Fin 4, TauCeti.Manifold.christoffelOfJet G dG l k m * T i m)

/-- Pointwise evaluation of `coordDivOfJet`. -/
@[simp, grind =]
theorem coordDivOfJet_apply (G : Matrix (Fin 4) (Fin 4) ℝ) (dG : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4) :
    coordDivOfJet G dG T dT k =
      ∑ i : Fin 4, ∑ l : Fin 4, G⁻¹ i l *
        (dT l i k -
          ∑ m : Fin 4, TauCeti.Manifold.christoffelOfJet G dG l i m * T m k -
          ∑ m : Fin 4, TauCeti.Manifold.christoffelOfJet G dG l k m * T i m) := by
  rfl

/-- Intrinsic **Einstein `(0, 2)` tensor** `G_{μν} = R_{μν} - ½ R g_{μν}` of a smooth
nondegenerate metric `g`. -/
abbrev einsteinTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x

/-- Unfolding lemma for `einsteinTensor`. -/
theorem einsteinTensor_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    einsteinTensor g x =
      @CovariantDerivative.ricciTensor _ _ _ _ _ _ I M _ _ _ _ g.leviCivitaConnection
          (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x -
        ((1 / 2 : ℝ) *
          @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature _ _ _ _ _ _ I M _ _ _ _
            g g.leviCivitaConnection
            (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl)
            x) • (g x).toBilinForm := by
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  change PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x = _
  conv_lhs =>
    rw [PaperLib.PseudoRiemannian.einsteinTensor_def, div_eq_mul_inv, mul_comm, ← one_div]

/-- Intrinsic **mixed Einstein operator** `G^μ_ν = R^μ_ν - ½ R δ^μ_ν` of `g`. -/
abbrev einsteinOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  RobertsonWalker.einsteinOp g g.leviCivitaConnection x

/-- Unfolding lemma for `einsteinOp`. -/
theorem einsteinOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    einsteinOp g x =
      @TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciOp _ _ _ _ _ _ I M _ _ _ _
          g g.leviCivitaConnection
          (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x -
        ((1 / 2 : ℝ) *
          @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature _ _ _ _ _ _ I M _ _ _ _
            g g.leviCivitaConnection
            (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl)
            x) • LinearMap.id := by
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  change RobertsonWalker.einsteinOp g g.leviCivitaConnection x = _
  conv_lhs => rw [RobertsonWalker.einsteinOp_def, div_eq_mul_inv, mul_comm, ← one_div]

/-- Lowering the upper index of `einsteinOp g x` recovers `einsteinTensor g x`. -/
theorem apply_einsteinOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    g x (einsteinOp g x u) v = einsteinTensor g x u v := by
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  rw [RobertsonWalker.apply_einsteinOp_eq_einsteinTensor, RobertsonWalker.einsteinTensor_def,
    ← PaperLib.PseudoRiemannian.einsteinTensor_def]

private lemma chartMetric_coordMetric_derivs (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ : U) :
    let g := coordMetric U M hM hsymm hdet
    let b := Pi.basisFun ℝ (Fin 4)
    LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x₀)).toBilinForm =
      M x₀.1 ∧
    (fun k i j ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j))
        (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x₀) (b k)) = matJetD1 M x₀.1 ∧
    (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (b i) (b j)) z
        (b k)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x₀) (b m)) = matJetD2 M x₀.1 := by
  intro g b
  have hex : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x₀ = x₀.1 := by
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, TopologicalSpace.Opens.chartAt_eq]
    rfl
  have hg_bij (i j : Fin 4) : (fun z ↦ g.chartMetric x₀ z (b i) (b j)) =ᶠ[𝓝 x₀.1]
      fun z ↦ M z i j := by
    filter_upwards [U.isOpen.mem_nhds x₀.2] with z hz
    have hmat :=
      U.toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix M hM hsymm hdet x₀ hz
    simpa [b, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply] using
      congrFun (congrFun hmat i) j
  have hd1 (i j k : Fin 4) : (fun y ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) y
      (b k)) =ᶠ[𝓝 x₀.1] fun y ↦ fderiv ℝ (fun z ↦ M z i j) y (b k) := by
    filter_upwards [(hg_bij i j).eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hex]
    exact U.toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix M hM hsymm hdet x₀ x₀.2
  · ext k i j
    rw [hex, (hg_bij i j).fderiv_eq]
    simp [matJetD1, b, Pi.basisFun_apply]
  · ext m k i j
    rw [hex, (hd1 i j k).fderiv_eq]
    simp [matJetD2, b, Pi.basisFun_apply]

/-- **Christoffel symbols of `coordMetric`** equal `christoffelOfJet` of the coordinate matrix jet
`(M, matJetD1 M)`. -/
theorem christoffelSymbol_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (x₀ : U) (i j k : Fin 4) :
    let g := coordMetric U M hM hsymm hdet
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, Fin 4 → ℝ) (Pi.basisFun ℝ (Fin 4))
        (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀)
        g.leviCivitaConnection i j k x₀ =
      TauCeti.Manifold.christoffelOfJet (M x₀.1) (matJetD1 M x₀.1) i j k := by
  intro g
  have hy : x₀ ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).source := mem_extChartAt_source x₀
  have hint : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x₀ ∈ interior (Set.range (𝓘(ℝ, Fin 4 → ℝ))) := by
    rw [modelWithCornersSelf_coe, Set.range_id, interior_univ]; trivial
  have hJ := chartMetric_coordMetric_derivs U M hM hsymm hdet x₀
  rw [g.isLeviCivitaConnection_leviCivitaConnection.christoffelSymbol_eq_christoffelOfJet
    (Pi.basisFun ℝ (Fin 4)) hy hint i j k, hJ.1, hJ.2.1]

/-- **Ricci tensor of `coordMetric`** on coordinate vectors `(∂_j, ∂_k)` equals the contraction
`∑ i, riemannOfJet (M x₀) (matJetD1 M x₀) (matJetD2 M x₀) i j k i`. -/
theorem ricciTensor_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (x₀ : U) (j k : Fin 4) :
    let g := coordMetric U M hM hsymm hdet
    @CovariantDerivative.ricciTensor _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) U _ _ _ _
        g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl)
        x₀ (coordFrameVec U x₀ j) (coordFrameVec U x₀ k) =
      ∑ i : Fin 4, TauCeti.Manifold.riemannOfJet (M x₀.1) (matJetD1 M x₀.1)
        (matJetD2 M x₀.1) i j k i := by
  intro g
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  rw [coordFrameVec_eq_localFrame, coordFrameVec_eq_localFrame,
    TopologicalSpace.Opens.ricciTensor_contMDiffNondegenerateMetricOfMatrix
      g.isLeviCivitaConnection_leviCivitaConnection x₀ j k,
    PseudoRiemannian.ricciOfJet_def]
  rfl

/-- **Scalar curvature of `coordMetric`** equals `TauCeti.Manifold.scalarCurvatureOfJet`. -/
theorem scalarCurvature_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ : U) :
    let g := coordMetric U M hM hsymm hdet
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) U _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x₀ =
      TauCeti.Manifold.scalarCurvatureOfJet (M x₀.1) (matJetD1 M x₀.1) (matJetD2 M x₀.1) := by
  intro g
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  exact TopologicalSpace.Opens.scalarCurvature_contMDiffNondegenerateMetricOfMatrix
    g.isLeviCivitaConnection_leviCivitaConnection x₀

/-- **Mixed Einstein tensor components** `(G^i_j)` of `coordMetric` on coordinate vectors equal
`einsteinMixedOfJet`. -/
theorem einsteinOp_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ : U) (i j : Fin 4) :
    let g := coordMetric U M hM hsymm hdet
    (coordBasis U x₀).repr (einsteinOp g x₀ (coordFrameVec U x₀ j)) i =
      einsteinMixedOfJet (M x₀.1) (matJetD1 M x₀.1) (matJetD2 M x₀.1) i j := by
  intro g
  have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let B := coordBasis U x₀
  have hRic_repr : B.repr (g.ricciOp g.leviCivitaConnection x₀ (coordFrameVec U x₀ j)) i =
      ∑ k : Fin 4, (M x₀.1)⁻¹ i k *
        ∑ l : Fin 4, TauCeti.Manifold.riemannOfJet (M x₀.1) (matJetD1 M x₀.1)
          (matJetD2 M x₀.1) l k j l := by
    let w := g.ricciOp g.leviCivitaConnection x₀ (coordFrameVec U x₀ j)
    have hw : w = ∑ a : Fin 4, B.repr w a • B a := (B.sum_repr w).symm
    have hpair (k : Fin 4) : g x₀ w (B k) = ∑ a : Fin 4, B.repr w a * M x₀.1 a k := by
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, B,
        coordBasis_apply, g, coordMetric_coordFrameVec]
    have hinv_mul : (M x₀.1 * (M x₀.1)⁻¹) = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x₀.1 x₀.2))
    have hsum : ∑ k : Fin 4, (M x₀.1)⁻¹ i k * g x₀ w (B k) = B.repr w i := by
      simp_rw [hpair, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ a : Fin 4, ∑ k : Fin 4, (M x₀.1)⁻¹ i k * (B.repr w a * M x₀.1 a k)
          = ∑ a : Fin 4, B.repr w a * ∑ k : Fin 4, M x₀.1 a k * (M x₀.1)⁻¹ k i := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hinv_symm : ((M x₀.1)⁻¹)ᵀ = (M x₀.1)⁻¹ :=
              (Matrix.transpose_nonsing_inv (M x₀.1)).trans
                (congrArg (·⁻¹) (hsymm x₀.1 x₀.2))
            have hk : (M x₀.1)⁻¹ i k = (M x₀.1)⁻¹ k i := congrFun (congrFun hinv_symm k) i
            rw [hk]; ring
        _ = ∑ a : Fin 4, B.repr w a * if a = i then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have h1 := congrFun (congrFun hinv_mul a) i
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (B.repr w a * ·) h1
        _ = B.repr w i := by simp
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show B k = coordFrameVec U x₀ k by simp only [B, coordBasis_apply]]
    have hgw : g x₀ w (coordFrameVec U x₀ k) =
        g.leviCivitaConnection.ricciTensor x₀ (coordFrameVec U x₀ j) (coordFrameVec U x₀ k) := by
      dsimp only [w]
      exact g.apply_ricciOp_apply g.leviCivitaConnection x₀ _ _
    rw [hgw, g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x₀,
      ricciTensor_coordMetric_eq]
  simp only [einsteinOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, einsteinMixedOfJet]
  rw [hRic_repr, scalarCurvature_coordMetric_eq]
  have hid : B.repr (coordFrameVec U x₀ j) i = if i = j then 1 else 0 := by
    rw [← coordBasis_apply U x₀ j, B.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  rw [hid]

/-- Lowered **Einstein `(0, 2)` tensor components** `einsteinTensor g x₀ (∂_i, ∂_j)` equal
`∑ a, M x₀ i a * einsteinMixedOfJet (M x₀) dM ddM a j`. -/
theorem einsteinTensor_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ : U) (i j : Fin 4) :
    let g := coordMetric U M hM hsymm hdet
    einsteinTensor g x₀ (coordFrameVec U x₀ i) (coordFrameVec U x₀ j) =
      ∑ a : Fin 4, M x₀.1 i a *
        einsteinMixedOfJet (M x₀.1) (matJetD1 M x₀.1) (matJetD2 M x₀.1) a j := by
  intro g
  let B := coordBasis U x₀
  have h1 : einsteinTensor g x₀ (coordFrameVec U x₀ i) (coordFrameVec U x₀ j) =
      g x₀ (coordFrameVec U x₀ i) (einsteinOp g x₀ (coordFrameVec U x₀ j)) := by
    have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    have heq : einsteinTensor g x₀ (coordFrameVec U x₀ i) (coordFrameVec U x₀ j) =
        einsteinTensor g x₀ (coordFrameVec U x₀ j) (coordFrameVec U x₀ i) :=
      (PaperLib.PseudoRiemannian.IsLeviCivitaConnection.isSymm_einsteinTensor
        g.isLeviCivitaConnection_leviCivitaConnection x₀).eq _ _
    rw [heq, ← apply_einsteinOp_apply, g.apply_comm x₀]
  rw [h1]
  conv_lhs => rhs; rw [← B.sum_repr (einsteinOp g x₀ (coordFrameVec U x₀ j))]
  simp only [map_sum, map_smul, smul_eq_mul, B, coordBasis_apply, g, coordMetric_coordFrameVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [einsteinOp_coordMetric_eq, mul_comm]

/-- **Covariant divergence `g.divBilin`** of a smooth `(0, 2)` tensor field `coordBilin4 U T`
against `coordMetric U M` equals `coordDivOfJet`. -/
theorem divBilin_coordMetric_eq (U : Opens (Fin 4 → ℝ))
    (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsymm : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hT : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ T x i j) U) (x₀ : U) (k : Fin 4) :
    let g := coordMetric U M hM hsymm hdet
    g.divBilin g.leviCivitaConnection (coordBilin4 U T hT) x₀ (coordFrameVec U x₀ k) =
      coordDivOfJet (M x₀.1) (matJetD1 M x₀.1) (T x₀.1) (matJetD1 T x₀.1) k := by
  intro g
  let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : U → Type _) x₀
  let b := Pi.basisFun ℝ (Fin 4)
  have hbase : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let B := e.basisAt b hbase
  have hB (a : Fin 4) : B a = coordFrameVec U x₀ a := by
    rw [(e.localFrame_apply_of_mem_baseSet b hbase).symm,
      ← TauCeti.Manifold.symmL_basis_eq_localFrame b hbase a,
      TauCeti.Manifold.symmL_trivializationAt_self]
    simp only [coordFrameVec, b, Pi.basisFun_apply]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply x₀ (Pi.single a 1)).symm
  let d : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ := fun i ↦
    ∑ l : Fin 4, (M x₀.1)⁻¹ i l • B l
  have hd : ∀ i j : Fin 4, g x₀ (B i) (d j) = if i = j then 1 else 0 := by
    intro i j
    have hmul : (M x₀.1 * (M x₀.1)⁻¹) i j = if i = j then 1 else 0 := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x₀.1 x₀.2))]
      simp [Matrix.one_apply]
    simp only [d, map_sum, map_smul, smul_eq_mul, hB, g, coordMetric_coordFrameVec]
    have hinv_symm : ((M x₀.1)⁻¹)ᵀ = (M x₀.1)⁻¹ :=
      (Matrix.transpose_nonsing_inv (M x₀.1)).trans (congrArg (·⁻¹) (hsymm x₀.1 x₀.2))
    calc ∑ l : Fin 4, (M x₀.1)⁻¹ j l * M x₀.1 i l
        = ∑ l : Fin 4, M x₀.1 i l * (M x₀.1)⁻¹ l j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hl : (M x₀.1)⁻¹ j l = (M x₀.1)⁻¹ l j := congrFun (congrFun hinv_symm l) j
          rw [hl, mul_comm]
      _ = if i = j then 1 else 0 := by simpa [Matrix.mul_apply] using hmul
  have hd_dual : (g x₀).toBilinForm.dualBasis (g.nondegenerate x₀) B = d :=
    (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate x₀) B d).2 fun i j ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm, hd j i, eq_comm]
  rw [g.divBilin_eq_sum_dualBasis g.leviCivitaConnection (coordBilin4 U T hT) x₀ B, hd_dual,
    coordDivOfJet]
  have hTdiff : ∀ ⦃σ τ : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y⦄,
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% σ) x₀ →
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% τ) x₀ →
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ)
        (fun y ↦ coordBilin4 U T hT y (σ y) (τ y)) x₀ := fun σ τ hσ hτ ↦ by
    have h := ((coordBilin4 U T hT).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (x := x₀) |>.clm_bundle_apply₂ hσ hτ
    simpa [mdifferentiableAt_section] using h
  have hframe (a : Fin 4) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
        (T% (e.localFrame b a)) x₀ :=
    ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, Fin 4 → ℝ)) ∞ b a).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hderiv_pair (i l : Fin 4) :
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
          (fun y ↦ coordBilin4 U T hT y (e.localFrame b i y) (e.localFrame b k y)) x₀
          (e.localFrame b l x₀) =
        matJetD1 T x₀.1 l i k := by
    have hloc : (fun y : U ↦ coordBilin4 U T hT y (e.localFrame b i y) (e.localFrame b k y)) =ᶠ[
        𝓝 x₀] (fun z : Fin 4 → ℝ ↦ T z i k) ∘ Subtype.val := by
      filter_upwards [e.open_baseSet.mem_nhds hbase,
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀] with y hyb hyz
      have hyi := hyz (b i)
      have hyk := hyz (b k)
      rw [TangentBundle.symmL_model_space] at hyi hyk
      rw [TauCeti.Manifold.symmL_basis_eq_localFrame b hyb i] at hyi
      rw [TauCeti.Manifold.symmL_basis_eq_localFrame b hyb k] at hyk
      rw [coordBilin4_apply, hyi, hyk]
      simp only [b, Pi.basisFun_apply]
      change ∑ x : Fin 4, ∑ x_1 : Fin 4,
          (Pi.single i (1 : ℝ) : Fin 4 → ℝ) x * T y.1 x x_1 *
            (Pi.single k (1 : ℝ) : Fin 4 → ℝ) x_1 = T y.1 i k
      simp [Pi.single_apply]
    have hfd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ T z i k)
        (fderiv ℝ (fun z ↦ T z i k) x₀.1) x₀.1 :=
      ((hT i k).contDiffAt (U.isOpen.mem_nhds x₀.2)).differentiableAt (by simp) |>.hasFDerivAt
    have hmd : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ((fun z ↦ T z i k) ∘ Subtype.val) x₀
        ((fderiv ℝ (fun z ↦ T z i k) x₀.1).comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ))
            x₀).toContinuousLinearMap) := by
      have h1 := hfd.hasMFDerivAt.comp x₀
        ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := U)).mdifferentiableAt one_ne_zero
          |>.hasMFDerivAt)
      rwa [TauCeti.Manifold.mfderiv_subtype_val] at h1
    have hloc_x₀ : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀
        (e.localFrame b l x₀) = Pi.single l 1 := by
      rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b hbase l,
        TauCeti.Manifold.symmL_trivializationAt_self]
      simp only [b, Pi.basisFun_apply]
      exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply x₀ _
    rw [Filter.EventuallyEq.mvfderiv_eq hloc, mvfderiv, hmd.mfderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (T x₀.1 i k))
      ((fderiv ℝ (fun z ↦ T z i k) x₀.1)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀
          (e.localFrame b l x₀))) = _
    rw [hloc_x₀]
    rfl
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [d, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hBi : B i = e.localFrame b i x₀ := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  have hBk : B k = e.localFrame b k x₀ := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  have hBl : B l = e.localFrame b l x₀ := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [← hB k, hBi, hBk, hBl,
    g.leviCivitaConnection.derivBilinearTensor_apply hTdiff (hframe i) (hframe k),
    hderiv_pair i l]
  have hcov_fn (a : Fin 4) : g.leviCivitaConnection (e.localFrame b a) x₀ (e.localFrame b l x₀) =
      ∑ m : Fin 4, TauCeti.Manifold.christoffelOfJet (M x₀.1) (matJetD1 M x₀.1) l a m •
        coordFrameVec U x₀ m := by
    rw [TauCeti.Manifold.covariantDerivative_localFrame_eq_sum_christoffelSymbol b l a]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [christoffelSymbol_coordMetric_eq U M hM hsymm hdet x₀ l a m,
      ← (e.localFrame_apply_of_mem_baseSet b hbase).symm, hB m]
  rw [hcov_fn i, hcov_fn k, ← hBi, ← hBk, hB i, hB k]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, map_sum, map_smul]
  have hBT (a c : Fin 4) :
      coordBilin4 U T hT x₀ (coordFrameVec U x₀ a) (coordFrameVec U x₀ c) = T x₀.1 a c := by
    have he (m : Fin 4) : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀
        (coordFrameVec U x₀ m) = Pi.single m 1 :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).apply_symm_apply _
    rw [coordBilin4_apply, he, he]
    simp [Pi.single_apply]
  simp_rw [hBT]

end CurvatureJetBridge

/-! ### 3. Weak Energy Condition and Type I Diagonal Equivalence -/

section EnergyConditions

/-- **Weak energy condition (WEC)** for a stress-energy bilinear form field `T` on `(X, g)`:
`T x v v ≥ 0` for every timelike tangent vector `v` (`g x v v < 0`) at every point `x : X`. -/
abbrev WeakEnergyCondition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X))
    (T : (x : X) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  PaperLib.LorentzianSpacetime.WeakEnergyCondition g (fun x ↦ (T x).toBilinForm)

/-- Unfolding lemma for `WeakEnergyCondition`. -/
theorem weakEnergyCondition_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X))
    (T : (x : X) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    WeakEnergyCondition g T ↔ ∀ (x : X) (v : TangentSpace I x), g x v v < 0 → 0 ≤ T x v v := by
  simp only [WeakEnergyCondition, PaperLib.LorentzianSpacetime.WeakEnergyCondition,
    PaperLib.LorentzianSpacetime.WeakEnergyConditionAt, TauCeti.Manifold.isTimelikeVector_iff,
    ContinuousLinearMap.toBilinForm_apply]

/-- Pointwise algebraic equivalence for the weak energy condition of a Hawking--Ellis Type I
diagonal stress-energy tensor `T^μ_ν = diag(-T₀, T₁, T₂, T₃)` (`T_{μν} = g_{μα} T^α_ν`)
with diagonal metric `diag(-a₀, a₁, a₂, a₃)`, `a_i > 0`:
`(∀ v, g(v, v) < 0 → T(v, v) ≥ 0) ↔ 0 ≤ T₀ ∧ 0 ≤ T₀ + T₁ ∧ 0 ≤ T₀ + T₂ ∧ 0 ≤ T₀ + T₃`. -/
theorem weakEnergyCondition_diag_iff {a₀ a₁ a₂ a₃ T₀ T₁ T₂ T₃ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    (∀ v : Fin 4 → ℝ,
      -a₀ * (v 0) ^ 2 + a₁ * (v 1) ^ 2 + a₂ * (v 2) ^ 2 + a₃ * (v 3) ^ 2 < 0 →
      0 ≤ a₀ * T₀ * (v 0) ^ 2 + a₁ * T₁ * (v 1) ^ 2 +
        a₂ * T₂ * (v 2) ^ 2 + a₃ * T₃ * (v 3) ^ 2) ↔
    0 ≤ T₀ ∧ 0 ≤ T₀ + T₁ ∧ 0 ≤ T₀ + T₂ ∧ 0 ≤ T₀ + T₃ := by
  constructor
  · intro hwec
    have hT0 : 0 ≤ T₀ := by
      have hv := hwec ![1, 0, 0, 0] (by norm_num [ha₀])
      norm_num at hv
      exact nonneg_of_mul_nonneg_right hv ha₀
    have hstep (ai Ti : ℝ) (hai : 0 < ai)
        (hpair : ∀ x y : ℝ, -a₀ * x ^ 2 + ai * y ^ 2 < 0 →
          0 ≤ a₀ * T₀ * x ^ 2 + ai * Ti * y ^ 2) : 0 ≤ T₀ + Ti := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := -(T₀ + Ti) / (2 * (|T₀| + 1))
      have hden_pos : 0 < 2 * (|T₀| + 1) := by positivity
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hlt) hden_pos
      have hx_nonneg : 0 ≤ (1 + δ) / a₀ := div_nonneg (by linarith) ha₀.le
      have hy_nonneg : 0 ≤ (1 : ℝ) / ai := div_nonneg zero_le_one hai.le
      set x : ℝ := Real.sqrt ((1 + δ) / a₀)
      set y : ℝ := Real.sqrt ((1 : ℝ) / ai)
      have hx2 : x ^ 2 = (1 + δ) / a₀ := Real.sq_sqrt hx_nonneg
      have hy2 : y ^ 2 = (1 : ℝ) / ai := Real.sq_sqrt hy_nonneg
      have htl : -a₀ * x ^ 2 + ai * y ^ 2 < 0 := by
        rw [hx2, hy2]
        field_simp [ha₀.ne', hai.ne']
        linarith
      have hres := hpair x y htl
      rw [hx2, hy2] at hres
      have hlin : a₀ * T₀ * ((1 + δ) / a₀) + ai * Ti * (1 / ai) = T₀ + Ti + T₀ * δ := by
        field_simp [ha₀.ne', hai.ne']
        ring
      rw [hlin] at hres
      have hbound : T₀ * δ ≤ |T₀| * δ :=
        mul_le_mul_of_nonneg_right (le_abs_self T₀) hδ_pos.le
      have hmul : |T₀| * δ < -(T₀ + Ti) / 2 := by
        have hlt1 : |T₀| / (|T₀| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc |T₀| * δ
            = (-(T₀ + Ti) / 2) * (|T₀| / (|T₀| + 1)) := by
              simp only [δ]; field_simp [hden_pos.ne']
          _ < (-(T₀ + Ti) / 2) * 1 :=
              mul_lt_mul_of_pos_left hlt1 (div_pos (neg_pos.mpr hlt) zero_lt_two)
          _ = -(T₀ + Ti) / 2 := mul_one _
      linarith
    refine ⟨hT0, ?_, ?_, ?_⟩
    · exact hstep a₁ T₁ ha₁ fun x y hxy ↦ by
        simpa using hwec ![x, y, 0, 0] (by simpa using hxy)
    · exact hstep a₂ T₂ ha₂ fun x y hxy ↦ by
        simpa using hwec ![x, 0, y, 0] (by simpa using hxy)
    · exact hstep a₃ T₃ ha₃ fun x y hxy ↦ by
        simpa using hwec ![x, 0, 0, y] (by simpa using hxy)
  · rintro ⟨hT0, h01, h02, h03⟩ v htl
    have ha0_gt : a₁ * v 1 ^ 2 + a₂ * v 2 ^ 2 + a₃ * v 3 ^ 2 < a₀ * v 0 ^ 2 := by linarith
    have hmul : T₀ * (a₁ * v 1 ^ 2 + a₂ * v 2 ^ 2 + a₃ * v 3 ^ 2) ≤ T₀ * (a₀ * v 0 ^ 2) :=
      mul_le_mul_of_nonneg_left ha0_gt.le hT0
    have hsum : 0 ≤ a₁ * (T₀ + T₁) * v 1 ^ 2 + a₂ * (T₀ + T₂) * v 2 ^ 2 +
        a₃ * (T₀ + T₃) * v 3 ^ 2 := by
      positivity
    linarith

end EnergyConditions

end

end Papers.arxiv_2109_00477
