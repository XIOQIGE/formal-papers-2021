module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_09396.SurfaceRBF

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# RBF-Based Meshless Spherical Quadrature (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the chordal squared-norm dot-product identity,
rotational constancy of the spherical radial integral `Lφ(ξ) = ∫_{S²} φ(‖u - ξ‖) dσ(u)`, the
`φ(r) = r` RBF spherical quadrature saddle-point system, unconditional invertibility on distinct
node sets, orthogonal invariance, regular octahedron closed-form witness, and continuous chordal
surface integral from Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson,
*Immersed boundary simulations of cell-cell interactions in whole blood* (`arXiv:2108.09396`,
`rbf-quadrature.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

* `norm_sub_sq_sphere`, `integral_radial_toSphere_eq`, `rbfQuadMatrix`, `isSymm_rbfQuadMatrix`,
  `isPolyUnisolventOn_zero_of_nonempty`, `isUnit_rbfQuadMatrix`,
  `isUnit_rbfQuadMatrix_bauerPoint`, `rbfQuadSolution`, `rbfQuadSolution_spec`,
  `rbfQuadSolution_eq`, `existsUnique_rbfQuadSolution`, `rbfQuadMatrix_comp_linearIsometry`,
  `rbfQuadSolution_comp_linearIsometry`, `octahedronNodes`, `octahedronNodes_mem_sphere`,
  `octahedronNodes_injective`, `isUnit_rbfQuadMatrix_octahedron`, `rbfQuadSolution_octahedron`,
  `integral_chordalDist_sphere`, `integral_chordalDist_sphere_param`.

## Source correspondence

* `rbf-quadrature.tex`:
  `norm_sub_sq_sphere`, `integral_radial_toSphere_eq`; `rbfQuadMatrix`,
  `isSymm_rbfQuadMatrix`, `isUnit_rbfQuadMatrix`, `existsUnique_rbfQuadSolution`,
  `rbfQuadSolution_comp_linearIsometry`, `rbfQuadSolution_octahedron`,
  `integral_chordalDist_sphere`, `integral_chordalDist_sphere_param`.

## Formalization Notes

None.
-/

public section

open Function Matrix MeasureTheory
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2108_09396

/-! ### 4. RBF-Based Spherical Quadrature (`ϕ(r) = r`) -/

section RBFQuadrature

/-- Chordal squared-norm dot-product identity on the unit sphere $S^2$:
`‖u.1 - ξ.1‖ ^ 2 = 2 - 2 * ⟪u.1, ξ.1⟫_ℝ`. -/
theorem norm_sub_sq_sphere (u ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖u.1 - ξ.1‖ ^ 2 = 2 - 2 * ⟪u.1, ξ.1⟫_ℝ :=
  norm_sub_sq_of_mem_unitSphere u.2 ξ.2

/-- **Rotational constancy of `Lφ` on $S^2$**: the surface integral
`∫_{S²} φ(‖u - ξ‖) dσ(u)` with respect to `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`
is independent of the center point `ξ ∈ S²`. -/
theorem integral_radial_toSphere_eq (φ : ℝ → ℝ)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖u.1 - ξ.1‖
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖u.1 - η.1‖
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (ξ.1 - η.1))ᗮ.reflection
  have hnorm_eq : ‖ξ.1‖ = ‖η.1‖ := by
    rw [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere η]
  have hRξ : R ξ.1 = η.1 := Submodule.reflection_sub hnorm_eq
  have hmem : ∀ (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        f x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro f x hx; simpa using hx
  let hHomeo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := Subtype.map R (hmem R)
      invFun := Subtype.map R.symm (hmem R.symm)
      left_inv := fun u ↦ Subtype.ext (R.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (R.apply_symm_apply u.1)
      continuous_toFun := R.continuous.subtype_map (hmem R)
      continuous_invFun := R.symm.continuous.subtype_map (hmem R.symm) }
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hHomeo.toMeasurableEquiv
  have he_coe : (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = Subtype.map R (hmem R) := rfl
  have he_map :
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map e =
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [he_coe, R.map_toSphere, R.measurePreserving.map_eq]
  calc
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖u.1 - ξ.1‖
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖(e u).1 - η.1‖
          ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        have heu : (e u).1 = R u.1 := rfl
        rw [heu, ← hRξ, ← map_sub, R.norm_map]
    _ = ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖v.1 - η.1‖
          ∂((MeasureTheory.volume :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map e :=
        (MeasureTheory.integral_map_equiv e
          (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ φ ‖v.1 - η.1‖)).symm
    _ = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ‖u.1 - η.1‖
          ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
        rw [he_map]

/-- Symmetric block saddle-point matrix for RBF spherical quadrature with $\phi(r) = r$. -/
noncomputable def rbfQuadMatrix {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 3)) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.of fun i j ↦ ‖x i - x j‖) (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ 1) 0

/-- Definitional formula for `rbfQuadMatrix`. -/
theorem rbfQuadMatrix_def {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 3)) :
    rbfQuadMatrix x =
      Matrix.fromBlocks (Matrix.of fun i j ↦ ‖x i - x j‖) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) 0 := by rfl

@[simp, grind =]
theorem rbfQuadMatrix_apply {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 3))
    (a b : ι ⊕ Unit) :
    rbfQuadMatrix x a b =
      Matrix.fromBlocks (Matrix.of fun i j ↦ ‖x i - x j‖) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) 0 a b := by rfl

/-- Symmetry of `rbfQuadMatrix x`. -/
theorem isSymm_rbfQuadMatrix {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 3)) :
    (rbfQuadMatrix x).IsSymm := by
  rw [rbfQuadMatrix_def]
  refine Matrix.IsSymm.fromBlocks ?_ (by ext; rfl) Matrix.isSymm_zero
  ext i j; exact norm_sub_rev (x j) (x i)

private def principalLatticeZeroEquivUnit (d : ℕ) : MvPolynomial.PrincipalLattice d 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by simp⟩
  left_inv α := Subtype.ext <| funext fun j ↦ by
    have hle := α.apply_le j
    change (0 : ℕ) = α.1 j
    omega
  right_inv _ := rfl

/-- Any nonempty node family in `EuclideanSpace ℝ (Fin d)` is unisolvent for constant
polynomials `RadialBasis.euclideanPolySubspace d 0`. -/
theorem isPolyUnisolventOn_zero_of_nonempty {d : ℕ} {ι : Type*} [Nonempty ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    RadialBasis.IsPolyUnisolventOn d 0 x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconst : ∀ q ∈ RadialBasis.euclideanPolySubspace d 0,
      ∀ z : EuclideanSpace ℝ (Fin d), q z = q (x i₀) := by
    intro q hq
    rw [RadialBasis.euclideanPolySubspace_def] at hq
    induction hq using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, rfl⟩ := hu
      have hα0 : α.1 = 0 :=
        congrArg Subtype.val ((principalLatticeZeroEquivUnit d).left_inv α).symm
      simp [hα0]
    | zero => simp
    | add u v _ _ hu hv => intro z; simp [hu z, hv z]
    | smul c u _ hu => intro z; simp [hu z]
  intro p hp hvan; ext z; rw [hconst p hp z, hvan i₀, Pi.zero_apply]

private lemma rbfQuadMatrix_eq_reindex_phsSaddleMatrix {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 3)) :
    let e : ι ⊕ Unit ≃ ι ⊕ MvPolynomial.PrincipalLattice 3 0 :=
      Equiv.sumCongr (Equiv.refl ι) (principalLatticeZeroEquivUnit 3).symm
    rbfQuadMatrix x = Matrix.reindex e.symm e.symm (RadialBasis.phsSaddleMatrix 3 1 0 x) := by
  intro e
  have he_inl : ∀ i, e (Sum.inl i) = Sum.inl i := fun _ ↦ rfl
  have he_inr : ∀ u, e (Sum.inr u) = Sum.inr ((principalLatticeZeroEquivUnit 3).symm u) :=
    fun _ ↦ rfl
  ext a b
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, rbfQuadMatrix_def,
    RadialBasis.phsSaddleMatrix_def]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      rw [he_inl, he_inl, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁,
        Matrix.of_apply, RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def,
        RadialBasis.polyharmonicProfile_of_odd odd_one, pow_one]
    | inr u =>
      rw [he_inl, he_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, RadialBasis.polyEvalMatrix_apply]
      have h0 : ((principalLatticeZeroEquivUnit 3).symm u).1 = 0 := rfl
      rw [h0, RadialBasis.euclideanMonomial_zero_index]
  | inr u =>
    cases b with
    | inl j =>
      rw [he_inr, he_inl, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.transpose_apply, RadialBasis.polyEvalMatrix_apply]
      have h0 : ((principalLatticeZeroEquivUnit 3).symm u).1 = 0 := rfl
      rw [h0, RadialBasis.euclideanMonomial_zero_index]
    | inr v =>
      change (0 : Matrix Unit Unit ℝ) u v =
        (0 : Matrix (MvPolynomial.PrincipalLattice 3 0) (MvPolynomial.PrincipalLattice 3 0) ℝ)
          ((principalLatticeZeroEquivUnit 3).symm u) ((principalLatticeZeroEquivUnit 3).symm v)
      rfl

/-- **Unconditional invertibility of `rbfQuadMatrix`**: for every nonempty finite type `ι` and
every injective `x : ι → EuclideanSpace ℝ (Fin 3)`, `IsUnit (rbfQuadMatrix x)`. -/
theorem isUnit_rbfQuadMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x) :
    IsUnit (rbfQuadMatrix x) := by
  have hphs : IsUnit (RadialBasis.phsSaddleMatrix 3 1 0 x) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn zero_lt_one (by decide) hx).mpr
      (isPolyUnisolventOn_zero_of_nonempty x)
  let e : ι ⊕ Unit ≃ ι ⊕ MvPolynomial.PrincipalLattice 3 0 :=
    Equiv.sumCongr (Equiv.refl ι) (principalLatticeZeroEquivUnit 3).symm
  rw [rbfQuadMatrix_eq_reindex_phsSaddleMatrix x]
  exact hphs.map (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toMonoidHom

/-- Specialization of `isUnit_rbfQuadMatrix` to `bauerPoint n` for every `n ≥ 1`. -/
theorem isUnit_rbfQuadMatrix_bauerPoint {n : ℕ} (hn : 0 < n) :
    IsUnit (rbfQuadMatrix (bauerPoint n)) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact isUnit_rbfQuadMatrix (injective_bauerPoint n)

/-- Canonical solution `(ω, I_φ)` to the RBF spherical quadrature saddle-point system. -/
noncomputable def rbfQuadSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 3)) : (ι → ℝ) × ℝ :=
  let v := (rbfQuadMatrix x)⁻¹ *ᵥ Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi)
  (fun j ↦ v (Sum.inl j), v (Sum.inr ()))

/-- Definitional formula for `rbfQuadSolution`. -/
theorem rbfQuadSolution_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    rbfQuadSolution (ι := ι) = fun x ↦
      let v := (rbfQuadMatrix x)⁻¹ *ᵥ Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi)
      (fun j ↦ v (Sum.inl j), v (Sum.inr ())) := by rfl

@[simp, grind =]
theorem rbfQuadSolution_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 3)) :
    rbfQuadSolution x =
      let v := (rbfQuadMatrix x)⁻¹ *ᵥ Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi)
      (fun j ↦ v (Sum.inl j), v (Sum.inr ())) := by rfl

private lemma rbfQuadMatrix_mulVec_iff {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 3)} {ω : ι → ℝ} {Iφ : ℝ} :
    rbfQuadMatrix x *ᵥ Sum.elim ω (fun _ ↦ Iφ) =
        Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) ↔
      (∀ i, ∑ j, ‖x i - x j‖ * ω j = -Iφ) ∧ ∑ j, ω j = 4 * Real.pi := by
  rw [rbfQuadMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hL : (Sum.elim ω (fun _ : Unit ↦ Iφ)) ∘ Sum.inl = ω := rfl
  have hR : (Sum.elim ω (fun _ : Unit ↦ Iφ)) ∘ Sum.inr = fun _ ↦ Iφ := rfl
  rw [hL, hR]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := congrFun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_unique, one_mul, Pi.zero_apply] at hi
      linarith
    · have hu := congrFun h (Sum.inr ())
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul] at hu
      exact hu
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_unique, one_mul, Pi.zero_apply]
      linarith [h1 i]
    | inr u =>
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
      exact h2

/-- Specification lemma: when `[Nonempty ι]` and `Function.Injective x`, `rbfQuadSolution x`
solves the RBF spherical quadrature system. -/
theorem rbfQuadSolution_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x) :
    rbfQuadMatrix x *ᵥ
        Sum.elim (rbfQuadSolution x).1 (fun _ ↦ (rbfQuadSolution x).2) =
      Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) ∧
      ∑ j, (rbfQuadSolution x).1 j = 4 * Real.pi ∧
      ∀ i, ∑ j, ‖x i - x j‖ * (rbfQuadSolution x).1 j = -(rbfQuadSolution x).2 := by
  have hunit := isUnit_rbfQuadMatrix hx
  have helim :
      Sum.elim (rbfQuadSolution x).1 (fun _ : Unit ↦ (rbfQuadSolution x).2) =
        (rbfQuadMatrix x)⁻¹ *ᵥ Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) := by
    ext k; cases k <;> rfl
  have hsys : rbfQuadMatrix x *ᵥ
      Sum.elim (rbfQuadSolution x).1 (fun _ ↦ (rbfQuadSolution x).2) =
      Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) := by
    rw [helim, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  exact ⟨hsys, (rbfQuadMatrix_mulVec_iff.mp hsys).2, (rbfQuadMatrix_mulVec_iff.mp hsys).1⟩

/-- Uniqueness characterization: any solution `(ω, I_φ)` equals `rbfQuadSolution x`. -/
theorem rbfQuadSolution_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x) {sol : (ι → ℝ) × ℝ}
    (hsol : rbfQuadMatrix x *ᵥ Sum.elim sol.1 (fun _ ↦ sol.2) =
      Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi)) :
    sol = rbfQuadSolution x := by
  have hunit := isUnit_rbfQuadMatrix hx
  have hvec : Sum.elim sol.1 (fun _ : Unit ↦ sol.2) =
      (rbfQuadMatrix x)⁻¹ *ᵥ Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit <| by
      rw [hsol, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  ext j
  · exact congrFun hvec (Sum.inl j)
  · exact congrFun hvec (Sum.inr ())

/-- **Existence and uniqueness of RBF spherical quadrature weights**: for every nonempty finite
type `ι` and injective `x : ι → EuclideanSpace ℝ (Fin 3)`, there exists a unique `(ω, I_φ)`
solving `rbfQuadMatrix x *ᵥ Sum.elim ω (fun _ ↦ I_φ) = Sum.elim 0 (fun _ ↦ 4π)`, with
`∑ j, ω j = 4π` and `∀ i, ∑ j, ‖x i - x j‖ * ω j = -I_φ`. -/
theorem existsUnique_rbfQuadSolution {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x) :
    ∃! sol : (ι → ℝ) × ℝ,
      rbfQuadMatrix x *ᵥ Sum.elim sol.1 (fun _ ↦ sol.2) =
        Sum.elim (0 : ι → ℝ) (fun _ ↦ 4 * Real.pi) ∧
      ∑ j, sol.1 j = 4 * Real.pi ∧
      ∀ i, ∑ j, ‖x i - x j‖ * sol.1 j = -sol.2 := by
  classical
  exact ⟨rbfQuadSolution x, rbfQuadSolution_spec hx, fun _ hsol ↦ rbfQuadSolution_eq hx hsol.1⟩

/-- Orthogonal transformation invariance of `rbfQuadMatrix`. -/
theorem rbfQuadMatrix_comp_linearIsometry {ι : Type*}
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : ι → EuclideanSpace ℝ (Fin 3)) :
    rbfQuadMatrix (Q ∘ x) = rbfQuadMatrix x := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [rbfQuadMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Function.comp_apply, ← map_sub, Q.norm_map]
    | inr u => simp [rbfQuadMatrix_apply]
  | inr u =>
    cases b with
    | inl j => simp [rbfQuadMatrix_apply]
    | inr v => simp [rbfQuadMatrix_apply]

/-- **Orthogonal invariance of the RBF spherical quadrature solution**: the unique solution
`(ω, I_φ)` is invariant under every linear isometry `Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _`. -/
theorem rbfQuadSolution_comp_linearIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : ι → EuclideanSpace ℝ (Fin 3)) :
    rbfQuadSolution (Q ∘ x) = rbfQuadSolution x := by
  simp only [rbfQuadSolution_apply, rbfQuadMatrix_comp_linearIsometry]

/-- The six axial vertices of the regular octahedron `±e₀, ±e₁, ±e₂` on $S^2$. -/
noncomputable def octahedronNodes (k : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single ⟨k.1 / 2, by omega⟩ (if k.1 % 2 = 0 then 1 else -1)

/-- Definitional formula for `octahedronNodes`. -/
theorem octahedronNodes_def :
    octahedronNodes = fun k : Fin 6 ↦
      EuclideanSpace.single ⟨k.1 / 2, by omega⟩ (if k.1 % 2 = 0 then 1 else -1) := by rfl

@[simp, grind =]
theorem octahedronNodes_apply (k : Fin 6) :
    octahedronNodes k =
      EuclideanSpace.single ⟨k.1 / 2, by omega⟩ (if k.1 % 2 = 0 then 1 else -1) := by rfl

/-- Every regular octahedron node lies on the unit sphere $S^2$. -/
theorem octahedronNodes_mem_sphere (k : Fin 6) :
    octahedronNodes k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, octahedronNodes_apply, PiLp.norm_single]
  split_ifs <;> norm_num

/-- The six regular octahedron nodes `octahedronNodes` are pairwise distinct. -/
theorem octahedronNodes_injective : Function.Injective octahedronNodes := by
  intro i j hij
  have hax := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v ⟨i.1 / 2, by omega⟩) hij
  simp only [octahedronNodes_apply, PiLp.single_apply] at hax
  fin_cases i <;> fin_cases j <;> simp at hax <;> norm_num at hax <;> rfl

/-- Invertibility of `rbfQuadMatrix octahedronNodes`. -/
theorem isUnit_rbfQuadMatrix_octahedron : IsUnit (rbfQuadMatrix octahedronNodes) :=
  isUnit_rbfQuadMatrix octahedronNodes_injective

private lemma norm_single_sub_single {a b : Fin 3} {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) :
    ‖EuclideanSpace.single a s₁ - EuclideanSpace.single b s₂‖ =
      if a = b then (if s₁ = s₂ then 0 else 2) else Real.sqrt 2 := by
  have hn1 : ‖EuclideanSpace.single a s₁‖ ^ 2 = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, hs₁]
  have hn2 : ‖EuclideanSpace.single b s₂‖ ^ 2 = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, hs₂]
  have hsq : ‖EuclideanSpace.single a s₁ - EuclideanSpace.single b s₂‖ ^ 2 =
      2 - 2 * if a = b then s₁ * s₂ else 0 := by
    rw [norm_sub_sq_real, hn1, hn2, EuclideanSpace.inner_single_left, PiLp.single_apply]
    split_ifs with hab
    · subst hab; simp; ring
    · simp; ring
  split_ifs with hab hs
  · subst hab hs; simp
  · subst hab
    have hs_neg : s₁ * s₂ = -1 := by
      rcases mul_eq_zero.mp (by linarith : (s₁ - s₂) * (s₁ + s₂) = 0) with h | h
      · exact (hs (sub_eq_zero.mp h)).elim
      · have : s₂ = -s₁ := by linarith
        rw [this]; nlinarith
    simp only [↓reduceIte, hs_neg] at hsq
    nlinarith [norm_nonneg (EuclideanSpace.single a s₁ - EuclideanSpace.single a s₂)]
  · simp only [hab, ↓reduceIte] at hsq
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    congr 1; ring

private lemma sum_octahedronNodes_norm_sub (i : Fin 6) :
    ∑ j : Fin 6, ‖octahedronNodes i - octahedronNodes j‖ = 2 + 4 * Real.sqrt 2 := by
  have hnorm : ∀ a b : Fin 6, ‖octahedronNodes a - octahedronNodes b‖ =
      if (⟨a.1 / 2, by omega⟩ : Fin 3) = ⟨b.1 / 2, by omega⟩ then
        (if (if a.1 % 2 = 0 then (1 : ℝ) else -1) = (if b.1 % 2 = 0 then 1 else -1) then 0 else 2)
      else Real.sqrt 2 := fun a b ↦ by
    rw [octahedronNodes_apply, octahedronNodes_apply]
    refine norm_single_sub_single ?_ ?_ <;> split_ifs <;> norm_num
  fin_cases i <;>
  · rw [Fin.sum_univ_six]; simp only [hnorm]; norm_num [Fin.ext_iff]; ring

/-- **Regular octahedron ($n = 6$) closed-form RBF quadrature witness**: the unique solution on
`octahedronNodes` has uniform weights `ω_j = 2π / 3` and multiplier
`I_φ = -(4π / 3) (1 + 2 √2)`. -/
theorem rbfQuadSolution_octahedron :
    rbfQuadSolution octahedronNodes =
      (fun _ : Fin 6 ↦ 2 * Real.pi / 3, -(4 * Real.pi / 3) * (1 + 2 * Real.sqrt 2)) := by
  symm
  refine rbfQuadSolution_eq octahedronNodes_injective ?_
  rw [rbfQuadMatrix_mulVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [← Finset.sum_mul, sum_octahedronNodes_norm_sub i]; ring
  · simp [Finset.sum_const]; ring

/-- **Exact continuous chordal integral on $S^2$**:
$2\pi \int_{-1}^1 \sqrt{2 - 2t}\,dt = \frac{16\pi}{3}$. -/
theorem integral_chordalDist_sphere :
    2 * Real.pi * ∫ t in (-1 : ℝ)..1, Real.sqrt (2 - 2 * t) = 16 * Real.pi / 3 := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 3 : ℝ) * (2 - 2 * t) * Real.sqrt (2 - 2 * t)
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) :=
    (by unfold F; fun_prop : Continuous F).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (Real.sqrt (2 - 2 * t)) t := by
    intro t ht
    have hu : 0 < 2 - 2 * t := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) t :=
      ((hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)).congr_deriv
        (by norm_num)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 - 2 * s))
        ((1 / (2 * Real.sqrt (2 - 2 * t))) * (-2)) t :=
      (Real.hasDerivAt_sqrt hu.ne').comp t hlin
    refine (hlin.const_mul (-(1 / 3 : ℝ))).mul hsqrt |>.congr_deriv ?_
    have hsq_pos : 0 < Real.sqrt (2 - 2 * t) := Real.sqrt_pos.mpr hu
    have hsq_sq : Real.sqrt (2 - 2 * t) * Real.sqrt (2 - 2 * t) = 2 - 2 * t :=
      Real.mul_self_sqrt hu.le
    apply mul_right_cancel₀ hsq_pos.ne'
    calc
      (-(1 / 3 : ℝ) * -2 * Real.sqrt (2 - 2 * t) +
          -(1 / 3 : ℝ) * (2 - 2 * t) * (1 / (2 * Real.sqrt (2 - 2 * t)) * -2)) *
          Real.sqrt (2 - 2 * t)
        = (2 / 3 : ℝ) * (Real.sqrt (2 - 2 * t) * Real.sqrt (2 - 2 * t)) +
            (1 / 3 : ℝ) * (2 - 2 * t) * (Real.sqrt (2 - 2 * t) / Real.sqrt (2 - 2 * t)) := by
          ring
      _ = (2 / 3 : ℝ) * (2 - 2 * t) + (1 / 3 : ℝ) * (2 - 2 * t) * 1 := by
          rw [hsq_sq, div_self hsq_pos.ne']
      _ = Real.sqrt (2 - 2 * t) * Real.sqrt (2 - 2 * t) := by rw [hsq_sq]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) volume (-1) 1 :=
    (Continuous.sqrt (by fun_prop)).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv hint
  have hF1 : F 1 = 0 := by simp [F]
  have hFm1 : F (-1) = -(8 / 3 : ℝ) := by
    dsimp [F]
    rw [show (2 - 2 * (-1 : ℝ)) = 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hftc, hF1, hFm1]
  ring

/-- Spherical-coordinate form of `integral_chordalDist_sphere`: integrating the chordal distance
to the north pole `(0, 0, 1)` against `cos φ` over `(-π, π) × (-π/2, π/2)` yields `16π / 3`. -/
theorem integral_chordalDist_sphere_param :
    2 * Real.pi *
        ∫ φ in -(Real.pi / 2)..(Real.pi / 2),
          ‖sphereParam 0 φ - EuclideanSpace.single 2 1‖ * Real.cos φ =
      16 * Real.pi / 3 := by
  have hnorm : ∀ φ : ℝ,
      ‖sphereParam 0 φ - EuclideanSpace.single 2 1‖ = Real.sqrt (2 - 2 * Real.sin φ) := by
    intro φ
    have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = sphereParam 0 (Real.pi / 2) := by
      ext k; fin_cases k <;> simp [sphereParam_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [he2, norm_sphereParam_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    congr 1; ring
  simp_rw [hnorm]
  have hg_cont : Continuous (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) := Continuous.sqrt (by fun_prop)
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := Real.sin) (f' := Real.cos) (g := fun t : ℝ ↦ Real.sqrt (2 - 2 * t))
    (fun x _ ↦ Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn hg_cont.continuousOn
  dsimp only [Function.comp_def] at hcov
  rw [Real.sin_neg, Real.sin_pi_div_two] at hcov
  rw [hcov, integral_chordalDist_sphere]

end RBFQuadrature

end Papers.arxiv_2108_09396
