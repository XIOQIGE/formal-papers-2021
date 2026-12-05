module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Toric.SimplicialCone
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Papers.arxiv_2102_02686.AmplyEquivalentFans
public import Papers.arxiv_2102_02686.ToricAmpleCone
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme

import PaperLib.AlgebraicGeometry.Toric.CoxRing
import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
import PaperLib.AlgebraicGeometry.Toric.WeakFano
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.Geometry.Convex.PolyhedralFan.Basic
import PaperLib.Geometry.Toric.PlanarFan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# Primitive Collections and the Cox Almost Geometric Quotient

This module formalizes under standard Lean axioms the primitive-collection primary decomposition
and the Cox quotient scheme morphism and universal property from Section 4.3 of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`). Closed-point Cox orbits,
the 1D torus sharpness counterexample, and primitive relations are formalized in
`PrimitiveRelations.lean`, and the ample-divisor bad locus (Proposition 4.8) in
`ToricRStability.lean`.

## Main declarations

- **Primitive collections and primary / irreducible decomposition (§4.3)**:
  `isPrimitiveCollection_iff_minimal_isCoxTransversal`, `exists_isPrimitiveCollection_subset`,
  `not_subset_of_isPrimitiveCollection_of_ne`, `coxIrrelevantIdeal_eq_iInf_primitiveCollection`,
  `coxIrrelevantLocus`, `primitiveCollectionLocus`,
  `coxIrrelevantLocus_eq_iUnion_primitiveCollection`,
  `isClosed_affineZariski_primitiveCollectionLocus`,
  `isIrreducible_affineZariski_primitiveCollectionLocus`,
  `not_subset_primitiveCollectionLocus_of_ne`,
  `affineZariskiIrreducibleComponents_coxIrrelevantLocus`.
- **Cox quotient construction and categorical descent (§4.3)**:
  `coxAffineSpace`, `coxOpenComplementOpen`, `coxOpenComplement`, `coxChartScheme`,
  `coxChartToAffine`, `coxChartι`, `coxChartTransition`, `coxOpenCover`,
  `affineToCoxChartAlgHom`, `coxChartQuotientMap`, `coxChartQuotientIso`, `coxQuotientMap`,
  `coxChartι_comp_coxQuotientMap`, `coxOpenAction`, `coxOpenAction_comp_coxQuotientMap`,
  `coxQuotientMap_surjective`, `coxQuotientDesc`, `coxQuotientMap_hom_ext`,
  `coxQuotientMap_existsUnique_desc`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 4.3: Definition 4.5 (`\label{primitive_collection_def}`, reused via canonical
  `TauCeti.Toric.Fan.IsPrimitiveCollection`), Proposition 4.6 (`\label{proposition5.1.6}`),
  Theorem 4.7 (`\label{thm5.1.11}`).
- See `Papers/arxiv-2102.02686/README.md` (`## Formalization Notes`) for the `HasSpanningRays`
  hypothesis in Theorem 4.7 and the Batyrev sign in Definition 4.9.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Multiplicative TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Primitive Collections and Primary Decomposition of `B(Φ)` and `Z(Φ)` -/

section PrimitiveCollections

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- `C : Finset Φ.Ray` is a primitive collection (`Φ.IsPrimitiveCollection C`) iff `(C : Set Φ.Ray)`
is a minimal Cox transversal with respect to inclusion. -/
theorem isPrimitiveCollection_iff_minimal_isCoxTransversal (Φ : Fan i) (C : Finset Φ.Ray) :
    Φ.IsPrimitiveCollection C ↔
      Minimal (fun D : Finset Φ.Ray ↦ Φ.IsCoxTransversal (D : Set Φ.Ray)) C := by
  have htrans (D : Finset Φ.Ray) :
      Φ.IsCoxTransversal (D : Set Φ.Ray) ↔ ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ D, ρ.toCone.1 ≤ σ := by
    rw [Φ.isCoxTransversal_iff]
    refine ⟨fun h ⟨σ, hσ, hall⟩ ↦ ?_, fun h σ ↦ ?_⟩
    · obtain ⟨ρ, hρD, hnot⟩ := h ⟨σ, hσ⟩
      exact hnot (Subtype.coe_le_coe.mp (hall ρ hρD))
    · by_contra! hall
      exact h ⟨σ.1, σ.2, fun ρ hρ ↦ Subtype.coe_le_coe.mpr (hall ρ hρ)⟩
  rw [Φ.isPrimitiveCollection_def, Minimal]
  simp only [htrans]
  refine and_congr_right fun _ ↦ ⟨fun hmin D hD hDC ↦ ?_, fun hmin Q hQC ↦ ?_⟩
  · by_contra hnot
    have hss : D ⊂ C := lt_of_le_of_ne hDC fun heq ↦ hnot (heq ▸ le_rfl)
    exact hD (hmin D hss)
  · by_contra hno
    exact hQC.not_ge (hmin hno hQC.le)

/-- Every finite ray subset not contained in any cone of `Φ` contains a primitive collection. -/
theorem exists_isPrimitiveCollection_subset {Φ : Fan i} {S : Finset Φ.Ray}
    (hS : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ S, ρ.toCone.1 ≤ σ) :
    ∃ C ⊆ S, Φ.IsPrimitiveCollection C := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hprop : ∀ Q : Finset Φ.Ray, Q ⊂ S → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ σ
    · exact ⟨S, Finset.Subset.rfl, (Φ.isPrimitiveCollection_def S).2 ⟨hS, hprop⟩⟩
    · push Not at hprop
      obtain ⟨Q, hQS, hQ⟩ := hprop
      have hQ' : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ σ := by
        rintro ⟨σ, hσ, hall⟩; obtain ⟨ρ, hρ, hnot⟩ := hQ σ hσ; exact hnot (hall ρ hρ)
      obtain ⟨C, hCQ, hC⟩ := ih Q.card (hn ▸ Finset.card_lt_card hQS) hQ' rfl
      exact ⟨C, hCQ.trans hQS.subset, hC⟩

/-- Distinct primitive collections of `Φ` are incomparable under inclusion. -/
theorem not_subset_of_isPrimitiveCollection_of_ne {Φ : Fan i} {C₁ C₂ : Finset Φ.Ray}
    (h₁ : Φ.IsPrimitiveCollection C₁) (h₂ : Φ.IsPrimitiveCollection C₂) (hne : C₁ ≠ C₂) :
    ¬ C₁ ⊆ C₂ := fun hsub ↦ by
  have hss : C₁ ⊂ C₂ := lt_of_le_of_ne hsub hne
  exact ((Φ.isPrimitiveCollection_def C₁).mp h₁).1
    (((Φ.isPrimitiveCollection_def C₂).mp h₂).2 C₁ hss)

/-- Primary decomposition of the Cox irrelevant ideal `Φ.coxIrrelevantIdeal R` as the intersection
of monomial prime ideals over all primitive collections `C` of `Φ` (Proposition 4.6). -/
theorem coxIrrelevantIdeal_eq_iInf_primitiveCollection (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.coxIrrelevantIdeal R =
      ⨅ (C : Finset Φ.Ray) (_ : Φ.IsPrimitiveCollection C),
        Ideal.span (MvPolynomial.X '' (C : Set Φ.Ray) : Set (MvPolynomial Φ.Ray R)) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  rw [Φ.coxIrrelevantIdeal_eq_iInf_span_X R]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf₂ fun T hT ↦ ?_)
  · exact iInf₂_le (C : Set Φ.Ray)
      ((isPrimitiveCollection_iff_minimal_isCoxTransversal Φ C).mp hC).prop
  · let Tfin : Finset Φ.Ray := Finset.univ.filter (· ∈ T)
    have hnot : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ Tfin, ρ.toCone.1 ≤ σ := by
      rintro ⟨σ, hσ, hall⟩
      obtain ⟨ρ, hρT, hnot⟩ := (Φ.isCoxTransversal_iff.mp hT) ⟨σ, hσ⟩
      exact hnot (Subtype.coe_le_coe.mp (hall ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρT⟩)))
    obtain ⟨C, hCT, hCprim⟩ := exists_isPrimitiveCollection_subset hnot
    refine iInf₂_le_of_le C hCprim (Ideal.span_mono (Set.image_mono fun ρ hρ ↦ ?_))
    exact (Finset.mem_filter.mp (hCT hρ)).2

/-- The classical Cox irrelevant locus `Z(Φ) = V(B(Φ)) ⊆ ℂ^{Φ(1)}`. -/
noncomputable def coxIrrelevantLocus (Φ : Fan i) : Set (Φ.Ray → ℂ) :=
  MvPolynomial.zeroLocus ℂ (Φ.coxIrrelevantIdeal ℂ)

/-- Definitional unfolding of `coxIrrelevantLocus Φ`. -/
theorem coxIrrelevantLocus_def (Φ : Fan i) :
    coxIrrelevantLocus Φ = MvPolynomial.zeroLocus ℂ (Φ.coxIrrelevantIdeal ℂ) := (rfl)

/-- Coordinate subspace `V(x_ρ : ρ ∈ C) ⊆ ℂ^{Φ(1)}` attached to a ray finset `C`. -/
noncomputable def primitiveCollectionLocus (Φ : Fan i) (C : Finset Φ.Ray) : Set (Φ.Ray → ℂ) :=
  MvPolynomial.zeroLocus ℂ
    (Ideal.span (MvPolynomial.X '' (C : Set Φ.Ray) : Set (MvPolynomial Φ.Ray ℂ)))

/-- Definitional unfolding of `primitiveCollectionLocus Φ C`. -/
theorem primitiveCollectionLocus_def (Φ : Fan i) (C : Finset Φ.Ray) :
    primitiveCollectionLocus Φ C =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span (MvPolynomial.X '' (C : Set Φ.Ray) : Set (MvPolynomial Φ.Ray ℂ))) := (rfl)

/-- Explicit coordinate characterization of `primitiveCollectionLocus Φ C`. -/
@[simp, grind =]
theorem mem_primitiveCollectionLocus_iff (Φ : Fan i) (C : Finset Φ.Ray) (x : Φ.Ray → ℂ) :
    x ∈ primitiveCollectionLocus Φ C ↔ ∀ ρ ∈ C, x ρ = 0 := by
  rw [primitiveCollectionLocus_def, MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun h ρ hρ ↦ ?_, fun h f hf ↦ ?_⟩
  · simpa using h (MvPolynomial.X ρ) (Ideal.subset_span ⟨ρ, hρ, rfl⟩)
  · refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
    rintro _ ⟨ρ, hρ, rfl⟩
    simp [h ρ hρ]

/-- A complex coordinate tuple `x : Φ.Ray → ℂ` lies outside `coxIrrelevantLocus Φ` iff for some
cone `σ : Φ.cones`, `x ρ ≠ 0` for all `ρ` outside `σ(1)`. -/
theorem notMem_coxIrrelevantLocus_iff (Φ : Fan i) (x : Φ.Ray → ℂ) :
    x ∉ coxIrrelevantLocus Φ ↔ ∃ σ : Φ.cones, ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0 := by
  rw [coxIrrelevantLocus_def, Φ.coxIrrelevantIdeal_def, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hnot
    by_contra! hall
    apply hnot
    intro f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
    rintro _ ⟨σ, rfl⟩
    obtain ⟨ρ, hρσ, hx0⟩ := hall σ
    rw [Φ.coxConeMonomial_def, map_prod]
    exact Finset.prod_eq_zero ((Φ.mem_complRayFinset σ ρ).mpr hρσ) (by simp [hx0])
  · rintro ⟨σ, hσ⟩ hall
    have hval := hall (Φ.coxConeMonomial ℂ σ) (Ideal.subset_span ⟨σ, rfl⟩)
    rw [Φ.coxConeMonomial_def, map_prod, Finset.prod_eq_zero_iff] at hval
    obtain ⟨ρ, hρ, hx0⟩ := hval
    exact hσ ρ ((Φ.mem_complRayFinset σ ρ).mp hρ) (by simpa using hx0)

/-- Decomposition of `coxIrrelevantLocus Φ` as the union of coordinate subspaces over all
primitive collections `C` of `Φ` (Proposition 4.6). -/
theorem coxIrrelevantLocus_eq_iUnion_primitiveCollection (Φ : Fan i) :
    coxIrrelevantLocus Φ =
      ⋃ (C : Finset Φ.Ray) (_ : Φ.IsPrimitiveCollection C), primitiveCollectionLocus Φ C := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  ext x
  simp only [Set.mem_iUnion, mem_primitiveCollectionLocus_iff]
  rw [← not_iff_not, notMem_coxIrrelevantLocus_iff]
  push Not
  constructor
  · rintro ⟨σ, hσ⟩ C hC
    have hnot := ((Φ.isPrimitiveCollection_def C).mp hC).1
    by_contra! hall
    exact hnot ⟨σ.1, σ.2, fun ρ hρC ↦ Subtype.coe_le_coe.mpr
      (by_contra fun hρσ ↦ hσ ρ hρσ (hall ρ hρC))⟩
  · intro hall
    by_contra! hno
    let T : Finset Φ.Ray := Finset.univ.filter fun ρ ↦ x ρ = 0
    have hT : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ T, ρ.toCone.1 ≤ σ := by
      rintro ⟨σ, hσ, hle⟩
      obtain ⟨ρ, hρσ, hx0⟩ := hno ⟨σ, hσ⟩
      exact hρσ (Subtype.coe_le_coe.mp (hle ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hx0⟩)))
    obtain ⟨C, hCT, hCprim⟩ := exists_isPrimitiveCollection_subset hT
    obtain ⟨ρ, hρC, hx_ne⟩ := hall C hCprim
    exact hx_ne (Finset.mem_filter.mp (hCT hρC)).2

/-- Each `primitiveCollectionLocus Φ C` is closed in the classical affine Zariski topology. -/
theorem isClosed_affineZariski_primitiveCollectionLocus (Φ : Fan i) (C : Finset Φ.Ray) :
    @IsClosed (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (primitiveCollectionLocus Φ C) :=
  AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

private def primitiveCollectionSubmodule (Φ : Fan i) (C : Finset Φ.Ray) :
    Submodule ℂ (Φ.Ray → ℂ) where
  carrier := {x : Φ.Ray → ℂ | ∀ ρ ∈ C, x ρ = 0}
  add_mem' ha hb ρ hρ := by simp [ha ρ hρ, hb ρ hρ]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx ρ hρ := by simp [hx ρ hρ]

/-- Each primitive-collection subspace `primitiveCollectionLocus Φ C` is irreducible in the
classical affine Zariski topology on `Φ.Ray → ℂ`. -/
theorem isIrreducible_affineZariski_primitiveCollectionLocus (Φ : Fan i) (C : Finset Φ.Ray) :
    @IsIrreducible (Φ.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray)
      (primitiveCollectionLocus Φ C) := by
  have heq : primitiveCollectionLocus Φ C = (primitiveCollectionSubmodule Φ C : Set _) := by
    ext x; simp [primitiveCollectionSubmodule]
  rw [heq]
  exact AlgebraicGeometry.isIrreducible_affineZariski_submodule (primitiveCollectionSubmodule Φ C)

/-- Irredundancy of the primitive-collection components: for distinct primitive collections
`C₁ ≠ C₂`, neither coordinate subspace contains the other. -/
theorem not_subset_primitiveCollectionLocus_of_ne {Φ : Fan i} {C₁ C₂ : Finset Φ.Ray}
    (h₁ : Φ.IsPrimitiveCollection C₁) (h₂ : Φ.IsPrimitiveCollection C₂) (hne : C₁ ≠ C₂) :
    ¬ primitiveCollectionLocus Φ C₁ ⊆ primitiveCollectionLocus Φ C₂ := fun hsub ↦ by
  classical
  apply not_subset_of_isPrimitiveCollection_of_ne h₂ h₁ hne.symm
  intro ρ hρ₂
  by_contra hρ₁
  let x : Φ.Ray → ℂ := fun ν ↦ if ν ∈ C₁ then 0 else 1
  have hx₁ : x ∈ primitiveCollectionLocus Φ C₁ := by
    rw [mem_primitiveCollectionLocus_iff]; intro ν hν; simp [x, hν]
  have hx₂ := (mem_primitiveCollectionLocus_iff Φ C₂ x).mp (hsub hx₁) ρ hρ₂
  simp [x, hρ₁] at hx₂

/-- The affine Zariski irreducible components of `coxIrrelevantLocus Φ` are precisely the
coordinate subspaces `primitiveCollectionLocus Φ C` indexed by primitive collections `C` of `Φ`. -/
theorem affineZariskiIrreducibleComponents_coxIrrelevantLocus (Φ : Fan i) :
    AlgebraicGeometry.affineZariskiIrreducibleComponents (coxIrrelevantLocus Φ) =
      {S | ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ S = primitiveCollectionLocus Φ C} := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  let ι := {C : Finset Φ.Ray // Φ.IsPrimitiveCollection C}
  have hcov : coxIrrelevantLocus Φ = ⋃ c : ι, primitiveCollectionLocus Φ c.1 := by
    rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection]
    ext x; simp [ι]
  rw [AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_range_of_cover
    (fun c : ι ↦ primitiveCollectionLocus Φ c.1)
    (fun c ↦ isClosed_affineZariski_primitiveCollectionLocus Φ c.1)
    (fun c ↦ isIrreducible_affineZariski_primitiveCollectionLocus Φ c.1)
    hcov
    (fun c₁ c₂ hsub ↦ Subtype.ext <| by_contra fun hne ↦
      not_subset_primitiveCollectionLocus_of_ne c₁.2 c₂.2 hne hsub)]
  ext S
  simp [ι, eq_comm]

end PrimitiveCollections

/-! ### 2. The Cox Quotient Construction and 1D Torus Sharpness Counterexample -/

section CoxQuotient

universe u

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The Cox affine space `Spec ℂ[x_ρ : ρ ∈ Φ.Ray]`. -/
noncomputable abbrev coxAffineSpace (Φ : Fan i) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial Φ.Ray ℂ))

/-- The quasi-affine open `⋃_{σ ∈ Φ} D(x̂_σ) = Spec ℂ[x_ρ] \ V(B(Φ))` inside `coxAffineSpace Φ`. -/
noncomputable abbrev coxOpenComplementOpen (Φ : Fan i) : (coxAffineSpace Φ).Opens :=
  ⨆ σ : Φ.cones, PrimeSpectrum.basicOpen (Φ.coxConeMonomial ℂ σ)

/-- Set-level identification of `coxOpenComplementOpen Φ` with `(V(B(Φ)))ᶜ`. -/
theorem coe_coxOpenComplementOpen (Φ : Fan i) :
    (coxOpenComplementOpen Φ : Set (coxAffineSpace Φ)) =
      (PrimeSpectrum.zeroLocus (Φ.coxIrrelevantIdeal ℂ : Set (MvPolynomial Φ.Ray ℂ)))ᶜ := by
  rw [Φ.coxIrrelevantIdeal_def, PrimeSpectrum.zeroLocus_span]
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hp' : p ∈ coxOpenComplementOpen Φ := hp
    obtain ⟨σ, hσ⟩ := TopologicalSpace.Opens.mem_iSup.mp hp'
    intro hzero
    exact (PrimeSpectrum.mem_basicOpen (Φ.coxConeMonomial ℂ σ) p).mp hσ
      ((PrimeSpectrum.mem_zeroLocus _ _).mp hzero ⟨σ, rfl⟩)
  · have hnot :
        ¬ (Set.range (Φ.coxConeMonomial ℂ) ⊆ (p : PrimeSpectrum (MvPolynomial Φ.Ray ℂ)).asIdeal) :=
      fun hsub ↦ hp ((PrimeSpectrum.mem_zeroLocus p _).mpr hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := hnot
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨σ, (PrimeSpectrum.mem_basicOpen (Φ.coxConeMonomial ℂ σ) p).mpr hσ⟩

/-- The open subscheme `coxOpenComplement Φ` (`ℂ^{Φ(1)} \ Z(Φ)`) of `coxAffineSpace Φ`. -/
noncomputable abbrev coxOpenComplement (Φ : Fan i) : Scheme.{u} :=
  (coxOpenComplementOpen Φ).toScheme

/-- Affine Cox chart `Spec ℂ[coxChartSubmonoid Φ σ]` (`D(x̂_σ)`) attached to `σ : Φ.cones`. -/
noncomputable abbrev coxChartScheme (Φ : Fan i) (σ : Φ.cones) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)))

/-- Localization morphism `coxChartScheme Φ σ ⟶ coxAffineSpace Φ`. -/
noncomputable def coxChartToAffine (Φ : Fan i) (σ : Φ.cones) :
    coxChartScheme Φ σ ⟶ coxAffineSpace Φ :=
  Spec.map (CommRingCat.ofHom (Φ.toCoxChartAlgHom ℂ σ).toRingHom)

theorem coxChartToAffine_def (Φ : Fan i) (σ : Φ.cones) :
    coxChartToAffine Φ σ = Spec.map (CommRingCat.ofHom (Φ.toCoxChartAlgHom ℂ σ).toRingHom) :=
  (rfl)

scoped instance isOpenImmersion_coxChartToAffine (Φ : Fan i) (σ : Φ.cones) :
    IsOpenImmersion (coxChartToAffine Φ σ) := by
  let _ : Algebra (MvPolynomial Φ.Ray ℂ) (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) :=
    (Φ.toCoxChartAlgHom ℂ σ).toRingHom.toAlgebra
  have _ : IsLocalization.Away (Φ.coxConeMonomial ℂ σ)
      (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) := Φ.isLocalization_away_coxChart ℂ σ
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (Φ.coxConeMonomial ℂ σ)

/-- The image of `coxChartToAffine Φ σ` is the basic open `D(coxConeMonomial ℂ σ)`. -/
theorem range_coxChartToAffine (Φ : Fan i) (σ : Φ.cones) :
    Set.range (coxChartToAffine Φ σ).base =
      (PrimeSpectrum.basicOpen (Φ.coxConeMonomial ℂ σ) :
        Set (PrimeSpectrum (MvPolynomial Φ.Ray ℂ))) := by
  let _ : Algebra (MvPolynomial Φ.Ray ℂ) (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) :=
    (Φ.toCoxChartAlgHom ℂ σ).toRingHom.toAlgebra
  have _ : IsLocalization.Away (Φ.coxConeMonomial ℂ σ)
      (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) := Φ.isLocalization_away_coxChart ℂ σ
  exact PrimeSpectrum.localization_away_comap_range
    (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (Φ.coxConeMonomial ℂ σ)

/-- Open immersion of `coxChartScheme Φ σ` into `coxOpenComplement Φ`. -/
noncomputable def coxChartι (Φ : Fan i) (σ : Φ.cones) :
    coxChartScheme Φ σ ⟶ coxOpenComplement Φ :=
  IsOpenImmersion.lift (coxOpenComplementOpen Φ).ι (coxChartToAffine Φ σ) <| by
    rw [Scheme.Opens.range_ι, range_coxChartToAffine]
    exact SetLike.coe_subset_coe.mpr (le_iSup (fun τ ↦ PrimeSpectrum.basicOpen _) σ)

@[reassoc (attr := simp)]
theorem coxChartι_ι (Φ : Fan i) (σ : Φ.cones) :
    coxChartι Φ σ ≫ (coxOpenComplementOpen Φ).ι = coxChartToAffine Φ σ :=
  IsOpenImmersion.lift_fac _ _ _

scoped instance isOpenImmersion_coxChartι (Φ : Fan i) (σ : Φ.cones) :
    IsOpenImmersion (coxChartι Φ σ) := by
  have : IsOpenImmersion (coxChartι Φ σ ≫ (coxOpenComplementOpen Φ).ι) := by
    rw [coxChartι_ι]; infer_instance
  exact IsOpenImmersion.of_comp (coxChartι Φ σ) (coxOpenComplementOpen Φ).ι

/-- Every point of `coxOpenComplement Φ` lies in the image of `coxChartι Φ σ` for some cone `σ`. -/
theorem exists_coxChartι_apply_eq (Φ : Fan i) (x : coxOpenComplement Φ) :
    ∃ (σ : Φ.cones) (y : coxChartScheme Φ σ), coxChartι Φ σ y = x := by
  obtain ⟨σ, hσ⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
  have hmem : x.1 ∈ Set.range (coxChartToAffine Φ σ).base := by
    rw [range_coxChartToAffine]; exact hσ
  obtain ⟨y, hy⟩ := hmem
  refine ⟨σ, y, (coxOpenComplementOpen Φ).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, coxChartι_ι]; exact hy

/-- Inclusion of Cox chart submonoids for `τ ≤ σ` in `Φ.cones`. -/
def coxChartSubmonoidInclusion (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    Φ.coxChartSubmonoid σ →+ Φ.coxChartSubmonoid τ where
  toFun u := ⟨u.1, (Φ.mem_coxChartSubmonoid_iff τ).mpr fun ρ hρ ↦
    ((Φ.mem_coxChartSubmonoid_iff σ).mp u.2) ρ (hρ.trans h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_coxChartSubmonoidInclusion (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ)
    (u : Φ.coxChartSubmonoid σ) :
    (coxChartSubmonoidInclusion Φ h u : Φ.Ray →₀ ℤ) = u.1 := (rfl)

/-- Transition morphism `coxChartScheme Φ τ ⟶ coxChartScheme Φ σ` for `τ ≤ σ`. -/
noncomputable def coxChartTransition (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    coxChartScheme Φ τ ⟶ coxChartScheme Φ σ :=
  Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ h)).toRingHom)

theorem coxChartTransition_def (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    coxChartTransition Φ h = Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ h)).toRingHom) := (rfl)

@[reassoc (attr := simp)]
theorem coxChartTransition_coxChartι (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    coxChartTransition Φ h ≫ coxChartι Φ σ = coxChartι Φ τ := by
  rw [← cancel_mono (coxOpenComplementOpen Φ).ι, Category.assoc, coxChartι_ι, coxChartι_ι,
    coxChartTransition_def, coxChartToAffine, coxChartToAffine, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun p ↦ ?_
  change ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ h)).comp
    (Φ.toCoxChartAlgHom ℂ σ)) p = Φ.toCoxChartAlgHom ℂ τ p
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun ρ ↦ ?_) p
  simp only [AlgHom.comp_apply, Φ.toCoxChartAlgHom_X, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  congr 1
  exact Subtype.ext (by simp)

scoped instance isOpenImmersion_coxChartTransition (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    IsOpenImmersion (coxChartTransition Φ h) := by
  have : IsOpenImmersion (coxChartTransition Φ h ≫ coxChartι Φ σ) := by
    rw [coxChartTransition_coxChartι]; infer_instance
  exact IsOpenImmersion.of_comp (coxChartTransition Φ h) (coxChartι Φ σ)

private theorem coxChartι_eq_coxChartι_iff (Φ : Fan i) {σ τ : Φ.cones}
    (x : coxChartScheme Φ σ) (y : coxChartScheme Φ τ) :
    coxChartι Φ σ x = coxChartι Φ τ y ↔
      ∃ z : coxChartScheme Φ (σ ⊓ τ),
        coxChartTransition Φ inf_le_left z = x ∧ coxChartTransition Φ inf_le_right z = y := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hzx, hzy⟩ ↦ by
    rw [← hzx, ← hzy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      coxChartTransition_coxChartι, coxChartTransition_coxChartι]⟩
  have h_aff : coxChartToAffine Φ σ x = coxChartToAffine Φ τ y := by
    rw [← coxChartι_ι, ← coxChartι_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  let p : PrimeSpectrum (MvPolynomial Φ.Ray ℂ) := (coxChartToAffine Φ σ).base x
  have hp_σ : p ∈ PrimeSpectrum.basicOpen (Φ.coxConeMonomial ℂ σ) := by
    have hmem : (coxChartToAffine Φ σ).base x ∈ Set.range (coxChartToAffine Φ σ).base := ⟨x, rfl⟩
    rw [range_coxChartToAffine] at hmem; exact hmem
  have hp_τ : p ∈ PrimeSpectrum.basicOpen (Φ.coxConeMonomial ℂ τ) := by
    have hmem : (coxChartToAffine Φ σ).base x ∈ Set.range (coxChartToAffine Φ τ).base :=
      ⟨y, h_aff.symm⟩
    rw [range_coxChartToAffine] at hmem; exact hmem
  have hp_inf : p ∈ PrimeSpectrum.basicOpen (Φ.coxConeMonomial ℂ (σ ⊓ τ)) := by
    rw [PrimeSpectrum.mem_basicOpen, Φ.coxConeMonomial_def] at hp_σ hp_τ ⊢
    intro hmem
    obtain ⟨ρ, hρ, hρp⟩ := p.isPrime.prod_mem_iff.mp hmem
    rw [Φ.mem_complRayFinset] at hρ
    have hnot : ¬ ρ.toCone ≤ σ ∨ ¬ ρ.toCone ≤ τ := by
      by_contra! hboth; exact hρ (le_inf hboth.1 hboth.2)
    rcases hnot with h1 | h2
    · exact hp_σ (by
        rw [← Finset.mul_prod_erase _ _ ((Φ.mem_complRayFinset σ ρ).mpr h1)]
        exact Ideal.mul_mem_right _ _ hρp)
    · exact hp_τ (by
        rw [← Finset.mul_prod_erase _ _ ((Φ.mem_complRayFinset τ ρ).mpr h2)]
        exact Ideal.mul_mem_right _ _ hρp)
  have hmem_range : (coxChartToAffine Φ σ).base x ∈
      Set.range (coxChartToAffine Φ (σ ⊓ τ)).base := by
    rw [range_coxChartToAffine]; exact hp_inf
  obtain ⟨z, hz⟩ := hmem_range
  refine ⟨z, ?_, ?_⟩
  · apply (coxChartToAffine Φ σ).isOpenEmbedding.injective
    rw [← coxChartι_ι, ← coxChartTransition_coxChartι Φ (inf_le_left : σ ⊓ τ ≤ σ),
      Category.assoc, coxChartι_ι] at hz
    simpa using hz
  · apply (coxChartToAffine Φ τ).isOpenEmbedding.injective
    have hz' : (coxChartToAffine Φ (σ ⊓ τ)).base z = (coxChartToAffine Φ τ).base y :=
      hz.trans h_aff
    rw [← coxChartι_ι, ← coxChartTransition_coxChartι Φ (inf_le_right : σ ⊓ τ ≤ τ),
      Category.assoc, coxChartι_ι] at hz'
    simpa using hz'

/-- Canonical cone-indexed open cover of `coxOpenComplement Φ`. -/
noncomputable abbrev coxOpenCover (Φ : Fan i) : (coxOpenComplement Φ).OpenCover :=
  Scheme.Cover.mkOfCovers Φ.cones (coxChartScheme Φ) (coxChartι Φ) (exists_coxChartι_apply_eq Φ)

/-- Category instance on the index type of `coxOpenCover Φ`, inherited from `Φ.cones`. -/
scoped instance instCategoryCoxOpenCoverI₀ (Φ : Fan i) : Category (coxOpenCover Φ).I₀ :=
  inferInstanceAs (Category Φ.cones)

/-- Locally directed structure on `coxOpenCover Φ` induced by face transitions. -/
noncomputable scoped instance instLocallyDirectedCoxOpenCover (Φ : Fan i) :
    (coxOpenCover Φ).LocallyDirected where
  trans f := coxChartTransition Φ (leOfHom f)
  trans_id (σ : Φ.cones) := by
    change coxChartTransition Φ le_rfl = 𝟙 (coxChartScheme Φ σ)
    rw [coxChartTransition_def, ← Spec.map_id]
    congr 1; apply CommRingCat.Hom.ext; refine RingHom.ext fun x ↦ ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single u c =>
      change AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ le_rfl)
        (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single u c
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
  trans_comp {σ₁ σ₂ σ₃ : Φ.cones} f g := by
    change coxChartTransition Φ (leOfHom (f ≫ g)) =
      coxChartTransition Φ (leOfHom f) ≫ coxChartTransition Φ (leOfHom g)
    rw [coxChartTransition_def, coxChartTransition_def, coxChartTransition_def, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2; refine RingHom.ext fun x ↦ ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single u c =>
      change AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ _)
        (AddMonoidAlgebra.single u c) =
        AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ _)
          (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (coxChartSubmonoidInclusion Φ _)
            (AddMonoidAlgebra.single u c))
      simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
  w {τ σ : Φ.cones} f := coxChartTransition_coxChartι Φ (leOfHom f)
  directed {σ τ : Φ.cones} x := by
    obtain ⟨z, hzσ, -⟩ := (coxChartι_eq_coxChartι_iff Φ
      (pullback.fst (coxChartι Φ σ) (coxChartι Φ τ) x)
      (pullback.snd (coxChartι Φ σ) (coxChartι Φ τ) x)).mp
      congr($(pullback.condition (f := coxChartι Φ σ) (g := coxChartι Φ τ)) x)
    refine ⟨(σ ⊓ τ : Φ.cones), (homOfLE inf_le_left : (σ ⊓ τ : Φ.cones) ⟶ σ),
      (homOfLE inf_le_right : (σ ⊓ τ : Φ.cones) ⟶ τ), z, ?_⟩
    apply (pullback.fst (coxChartι Φ σ) (coxChartι Φ τ)).isOpenEmbedding.injective
    refine Eq.trans ?_ hzσ
    exact congr($(pullback.lift_fst
      (coxChartTransition Φ (inf_le_left : σ ⊓ τ ≤ σ))
      (coxChartTransition Φ (inf_le_right : σ ⊓ τ ≤ τ))
      ((coxChartTransition_coxChartι Φ _).trans (coxChartTransition_coxChartι Φ _).symm)) z)
  property_trans {τ σ : Φ.cones} f := isOpenImmersion_coxChartTransition Φ (leOfHom f)

/-- `ℂ`-algebra homomorphism from `affineCoordinateRing Φ.lattice σ.1` into `CoxChartRing Φ σ`. -/
noncomputable def affineToCoxChartAlgHom (Φ : Fan i) (σ : Φ.cones) :
    affineCoordinateRing Φ.lattice σ.1 →ₐ[ℂ] AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) :=
  ((Φ.coxChartDegreeZeroSubalgebra ℂ σ).val.comp (Φ.dualSemigroupToCoxChartAlgHom ℂ σ)).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.1)).symm.toAlgHom

@[simp]
theorem affineToCoxChartAlgHom_single (Φ : Fan i) (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.1) (c : ℂ) :
    affineToCoxChartAlgHom Φ σ (MonoidAlgebra.single (Multiplicative.ofAdd m) c) =
      AddMonoidAlgebra.single (Φ.dualSemigroupToCoxChartHom σ m) c := by
  have hsymm : (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.1)).symm
      (MonoidAlgebra.single (Multiplicative.ofAdd m) c) = AddMonoidAlgebra.single m c := by
    apply (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.1)).injective
    rw [AlgEquiv.apply_symm_apply, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]
  simp [affineToCoxChartAlgHom, hsymm]

/-- Chart-level Cox quotient morphism `coxChartScheme Φ σ ⟶ Φ.affineToricChart σ`. -/
noncomputable def coxChartQuotientMap (Φ : Fan i) (σ : Φ.cones) :
    coxChartScheme Φ σ ⟶ Φ.affineToricChart σ :=
  Spec.map (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom)

theorem coxChartQuotientMap_def (Φ : Fan i) (σ : Φ.cones) :
    coxChartQuotientMap Φ σ =
      Spec.map (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom) := (rfl)

/-- Compatibility of `coxChartTransition` and `faceAffineToricSchemeMap` with
`coxChartQuotientMap`. -/
@[reassoc]
theorem coxChartTransition_coxChartQuotientMap (Φ : Fan i) {τ σ : Φ.cones} (h : τ ≤ σ) :
    coxChartTransition Φ h ≫ coxChartQuotientMap Φ σ =
      coxChartQuotientMap Φ τ ≫
        faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h) := by
  rw [coxChartTransition, coxChartQuotientMap, coxChartQuotientMap,
    faceAffineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  have halg : (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (coxChartSubmonoidInclusion Φ h)).comp (affineToCoxChartAlgHom Φ σ) =
      (affineToCoxChartAlgHom Φ τ).comp
        (faceAffineCoordinateRingMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 h)) := by
    refine AlgHom.ext fun p ↦ ?_
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m c =>
      obtain ⟨m', rfl⟩ := Multiplicative.ofAdd.surjective m
      simp only [AlgHom.comp_apply, affineToCoxChartAlgHom_single,
        AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
        faceAffineCoordinateRingMap_single]
      congr 1
      exact Subtype.ext (by simp)
  exact congrArg AlgHom.toRingHom halg

private noncomputable def coxChartQuotientRingEquiv {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) :
    affineCoordinateRing Φ.lattice σ.1 ≃+*
      FixedPoints.subring (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
    (dualSemigroup Φ.lattice σ.1)).symm.toRingEquiv.trans <|
    (Fan.dualSemigroupCoxChartAlgEquiv hspan ℂ σ).toRingEquiv.trans
      { toFun := fun x ↦ ⟨x.1, by
          have h := SetLike.ext_iff.mp (fixedPoints_coxChart_eq_degreeZero Φ σ) x.1
          exact FixedPoints.mem_subalgebra.mp (h.mpr x.2)⟩
        invFun := fun x ↦ ⟨x.1, by
          have h := SetLike.ext_iff.mp (fixedPoints_coxChart_eq_degreeZero Φ σ) x.1
          exact h.mp (FixedPoints.mem_subalgebra.mpr x.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }

/-- When `Φ.HasSpanningRays`, `Φ.affineToricChart σ` is canonically isomorphic to the affine
invariant quotient `Spec (CoxChartRing Φ σ)^G` of `coxChartScheme Φ σ` by `CoxGroupPoints Φ`. -/
noncomputable def coxChartQuotientIso {Φ : Fan i} (hspan : Φ.HasSpanningRays) (σ : Φ.cones) :
    Φ.affineToricChart σ ≅
      AffineInvariantQuotient.quotient
        (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) :=
  Scheme.Spec.mapIso (coxChartQuotientRingEquiv hspan σ).toCommRingCatIso.symm.op

/-- Compatibility of `coxChartQuotientIso hspan σ` with `AffineInvariantQuotient.projection`. -/
@[reassoc]
theorem coxChartQuotientMap_coxChartQuotientIso_hom {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) :
    coxChartQuotientMap Φ σ ≫ (coxChartQuotientIso hspan σ).hom =
      AffineInvariantQuotient.projection
        (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) := by
  have hhom : (coxChartQuotientIso hspan σ).hom =
      Spec.map (CommRingCat.ofHom (coxChartQuotientRingEquiv hspan σ).symm.toRingHom) := rfl
  rw [coxChartQuotientMap, hhom, AffineInvariantQuotient.projection_def, Spec.algebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun x ↦ ?_
  change affineToCoxChartAlgHom Φ σ ((coxChartQuotientRingEquiv hspan σ).symm x) = x.1
  let e1 := AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.1)
  let e2 := Fan.dualSemigroupCoxChartAlgEquiv hspan ℂ σ
  let y : Φ.coxChartDegreeZeroSubalgebra ℂ σ :=
    ⟨x.1, (SetLike.ext_iff.mp (fixedPoints_coxChart_eq_degreeZero Φ σ) x.1).mp
      (FixedPoints.mem_subalgebra.mpr x.2)⟩
  change (Φ.dualSemigroupToCoxChartAlgHom ℂ σ (e1.symm (e1 (e2.symm y)))).1 = y.1
  rw [e1.symm_apply_apply]
  have hfwd : ∀ z : AddMonoidAlgebra ℂ (dualSemigroup Φ.lattice σ.1),
      (Φ.dualSemigroupToCoxChartAlgHom ℂ σ z).1 = (e2 z).1 := fun z ↦ by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single m r => simp [e2]
  rw [hfwd, e2.apply_symm_apply]

private theorem coxQuotientMap_compat (Φ : Fan i) :
    ∀ {τ σ : (coxOpenCover Φ).I₀} (f : τ ⟶ σ),
      (coxOpenCover Φ).trans f ≫ coxChartQuotientMap Φ σ ≫ Φ.affineToricChartι σ =
        coxChartQuotientMap Φ τ ≫ Φ.affineToricChartι τ := by
  intro (τ : Φ.cones) (σ : Φ.cones) f
  change coxChartTransition Φ (leOfHom f) ≫ coxChartQuotientMap Φ σ ≫ Φ.affineToricChartι σ =
    coxChartQuotientMap Φ τ ≫ Φ.affineToricChartι τ
  rw [← Category.assoc, coxChartTransition_coxChartQuotientMap, Category.assoc,
    Fan.faceAffineToricSchemeMap_comp_affineToricChartι]

/-- Global Cox quotient morphism `coxOpenComplement Φ ⟶ Φ.algebraicRealization`. -/
noncomputable def coxQuotientMap (Φ : Fan i) :
    coxOpenComplement Φ ⟶ Φ.algebraicRealization :=
  (coxOpenCover Φ).glueMorphismsOfLocallyDirected
    (fun σ ↦ coxChartQuotientMap Φ σ ≫ Φ.affineToricChartι σ) (coxQuotientMap_compat Φ)

/-- Restriction of `coxQuotientMap Φ` to each Cox chart `coxChartScheme Φ σ`. -/
@[reassoc (attr := simp)]
theorem coxChartι_comp_coxQuotientMap (Φ : Fan i) (σ : Φ.cones) :
    coxChartι Φ σ ≫ coxQuotientMap Φ = coxChartQuotientMap Φ σ ≫ Φ.affineToricChartι σ :=
  (coxOpenCover Φ).map_glueMorphismsOfLocallyDirected
    (fun τ ↦ coxChartQuotientMap Φ τ ≫ Φ.affineToricChartι τ) (coxQuotientMap_compat Φ) σ

/-- Action of `g : CoxGroupPoints Φ` on `coxOpenComplement Φ`. -/
noncomputable def coxOpenAction (Φ : Fan i) (g : CoxGroupPoints Φ) :
    coxOpenComplement Φ ⟶ coxOpenComplement Φ :=
  IsOpenImmersion.lift (coxOpenComplementOpen Φ).ι
    ((coxOpenComplementOpen Φ).ι ≫
      Spec.map (CommRingCat.ofHom (coxRingActionAlgHom Φ g).toRingHom)) <| by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      obtain ⟨σ, hσ⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
      change PrimeSpectrum.comap (coxRingActionAlgHom Φ g).toRingHom x.1 ∈
        (coxOpenComplementOpen Φ : TopologicalSpace.Opens (PrimeSpectrum _))
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨σ, ?_⟩
      have hσ_mem : Φ.coxConeMonomial ℂ σ ∉ x.1.asIdeal :=
        (PrimeSpectrum.mem_basicOpen (Φ.coxConeMonomial ℂ σ) x.1).mp hσ
      refine (PrimeSpectrum.mem_basicOpen (Φ.coxConeMonomial ℂ σ) _).mpr ?_
      change coxRingActionAlgHom Φ g (Φ.coxConeMonomial ℂ σ) ∉ x.1.asIdeal
      have hsmul : coxRingActionAlgHom Φ g (Φ.coxConeMonomial ℂ σ) =
          MvPolynomial.C (g.evalClass (Φ.coxDegreeHom (Φ.complRayExponent σ)) : ℂ) *
            Φ.coxConeMonomial ℂ σ := by
        change g • Φ.coxConeMonomial ℂ σ = _
        rw [Φ.coxConeMonomial_eq_monomial ℂ σ, coxRing_smul_monomial, mul_one,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hsmul]
      intro hmem
      rcases x.1.isPrime.mem_or_mem hmem with hc | hmon
      · exact x.1.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _ hc <|
          (Units.isUnit _).map MvPolynomial.C
      · exact hσ_mem hmon

@[reassoc (attr := simp)]
theorem coxOpenAction_ι (Φ : Fan i) (g : CoxGroupPoints Φ) :
    coxOpenAction Φ g ≫ (coxOpenComplementOpen Φ).ι =
      (coxOpenComplementOpen Φ).ι ≫
        Spec.map (CommRingCat.ofHom (coxRingActionAlgHom Φ g).toRingHom) :=
  IsOpenImmersion.lift_fac _ _ _

private theorem coxChartι_coxOpenAction (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ) :
    coxChartι Φ σ ≫ coxOpenAction Φ g =
      AffineInvariantQuotient.specComap
        (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) g ≫ coxChartι Φ σ := by
  rw [← cancel_mono (coxOpenComplementOpen Φ).ι, Category.assoc, coxOpenAction_ι,
    ← Category.assoc, coxChartι_ι, Category.assoc, coxChartι_ι,
    AffineInvariantQuotient.specComap_def, coxChartToAffine, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; refine RingHom.ext fun f ↦ ?_
  change Φ.toCoxChartAlgHom ℂ σ (g • f) = g • Φ.toCoxChartAlgHom ℂ σ f
  exact toCoxChartAlgHom_smul Φ σ g f

/-- `CoxGroupPoints Φ`-invariance of `coxQuotientMap Φ`. -/
@[reassoc (attr := simp)]
theorem coxOpenAction_comp_coxQuotientMap (Φ : Fan i) (g : CoxGroupPoints Φ) :
    coxOpenAction Φ g ≫ coxQuotientMap Φ = coxQuotientMap Φ := by
  refine (coxOpenCover Φ).hom_ext _ _ fun (σ : Φ.cones) ↦ ?_
  change coxChartι Φ σ ≫ coxOpenAction Φ g ≫ coxQuotientMap Φ = coxChartι Φ σ ≫ coxQuotientMap Φ
  rw [← Category.assoc, coxChartι_coxOpenAction, Category.assoc, coxChartι_comp_coxQuotientMap,
    ← Category.assoc]
  congr 1
  rw [AffineInvariantQuotient.specComap_def, coxChartQuotientMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2; refine RingHom.ext fun p ↦ ?_
  change g • affineToCoxChartAlgHom Φ σ p = affineToCoxChartAlgHom Φ σ p
  have hmem : affineToCoxChartAlgHom Φ σ p ∈
      FixedPoints.subalgebra ℂ (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) := by
    rw [fixedPoints_coxChart_eq_degreeZero]
    exact ((Φ.dualSemigroupToCoxChartAlgHom ℂ σ) _).2
  exact hmem g

private noncomputable def coxChartRetraction (Φ : Fan i) (σ : Φ.cones) :
    AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) →+ affineCoordinateRing Φ.lattice σ.1 := by
  classical
  exact AddMonoidAlgebra.liftNC
    ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.1)).toAlgHom.comp
      (Algebra.ofId ℂ _)).toAddMonoidHom
    fun (u : Multiplicative (Φ.coxChartSubmonoid σ)) ↦
      if h : ∃ m, Φ.principalDivisorHom m = (Multiplicative.toAdd u).1 then
        MonoidAlgebra.single (Multiplicative.ofAdd (⟨h.choose,
          (Φ.mem_dualSemigroup_iff_rayGenerator σ _).2 fun ρ hρ ↦ by
            have hρ' := (Φ.mem_coxChartSubmonoid_iff σ).mp (Multiplicative.toAdd u).2 ρ hρ
            rwa [← h.choose_spec, Φ.principalDivisorHom_apply] at hρ'⟩ :
            dualSemigroup Φ.lattice σ.1)) (1 : ℂ)
      else 0

private theorem coxChartRetraction_single_of_mem {Φ : Fan i} {σ : Φ.cones}
    {u : Φ.coxChartSubmonoid σ} (h : ∃ m, Φ.principalDivisorHom m = u.1) (c : ℂ) :
    coxChartRetraction Φ σ (AddMonoidAlgebra.single u c) =
      MonoidAlgebra.single (Multiplicative.ofAdd (⟨h.choose,
        (Φ.mem_dualSemigroup_iff_rayGenerator σ _).2 fun ρ hρ ↦ by
          have hρ' := (Φ.mem_coxChartSubmonoid_iff σ).mp u.2 ρ hρ
          rwa [← h.choose_spec, Φ.principalDivisorHom_apply] at hρ'⟩ :
        dualSemigroup Φ.lattice σ.1)) c := by
  classical
  rw [coxChartRetraction, AddMonoidAlgebra.liftNC_single]
  split_ifs with h'
  · change AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _ (AddMonoidAlgebra.single 0 c) * _ = _
    rw [AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, ofAdd_zero,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
  · exact absurd h h'

private theorem coxChartRetraction_single_of_notMem {Φ : Fan i} {σ : Φ.cones}
    {u : Φ.coxChartSubmonoid σ} (h : ¬ ∃ m, Φ.principalDivisorHom m = u.1) (c : ℂ) :
    coxChartRetraction Φ σ (AddMonoidAlgebra.single u c) = 0 := by
  classical
  rw [coxChartRetraction, AddMonoidAlgebra.liftNC_single]
  split_ifs with h'
  · exact absurd h' h
  · rw [mul_zero]

private theorem coxChartRetraction_comp_affineToCoxChart {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) (a : affineCoordinateRing Φ.lattice σ.1) :
    coxChartRetraction Φ σ (affineToCoxChartAlgHom Φ σ a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => rw [map_add, map_add, ha₁, ha₂]
  | single m c =>
    obtain ⟨m', rfl⟩ := Multiplicative.ofAdd.surjective m
    have hmem : ∃ n, Φ.principalDivisorHom n = (Φ.dualSemigroupToCoxChartHom σ m').1 :=
      ⟨m'.1, (Φ.coe_dualSemigroupToCoxChartHom σ m').symm⟩
    rw [affineToCoxChartAlgHom_single, coxChartRetraction_single_of_mem hmem]
    congr 1; apply Multiplicative.ofAdd.injective; apply Subtype.ext
    exact ((Φ.principalDivisorHom_injective_iff).2 hspan)
      (hmem.choose_spec.trans (Φ.coe_dualSemigroupToCoxChartHom σ m'))

private theorem affineToCoxChartAlgHom_injective {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) : Function.Injective (affineToCoxChartAlgHom Φ σ).toRingHom := fun _ _ h ↦ by
  simpa [coxChartRetraction_comp_affineToCoxChart hspan σ] using congrArg (coxChartRetraction Φ σ) h

private theorem coxChartRetraction_mul_left {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) (a : affineCoordinateRing Φ.lattice σ.1)
    (b : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) :
    coxChartRetraction Φ σ (affineToCoxChartAlgHom Φ σ a * b) =
      a * coxChartRetraction Φ σ b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => rw [map_add, add_mul, map_add, add_mul, ha₁, ha₂]
  | single m c =>
    obtain ⟨m', rfl⟩ := Multiplicative.ofAdd.surjective m
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, mul_add, hb₁, hb₂]
    | single u d =>
      rw [affineToCoxChartAlgHom_single, AddMonoidAlgebra.single_mul_single]
      by_cases hu : ∃ n, Φ.principalDivisorHom n = u.1
      · have hmu : ∃ n, Φ.principalDivisorHom n = (Φ.dualSemigroupToCoxChartHom σ m' + u).1 :=
          ⟨m'.1 + hu.choose, by simp [map_add, hu.choose_spec]⟩
        rw [coxChartRetraction_single_of_mem hu, coxChartRetraction_single_of_mem hmu,
          MonoidAlgebra.single_mul_single]
        congr 1; rw [← ofAdd_add]; congr 1; apply Subtype.ext
        refine ((Φ.principalDivisorHom_injective_iff).2 hspan) ?_
        change Φ.principalDivisorHom hmu.choose = Φ.principalDivisorHom (m'.1 + hu.choose)
        rw [hmu.choose_spec, map_add, hu.choose_spec, AddSubmonoid.coe_add,
          Φ.coe_dualSemigroupToCoxChartHom]
      · have hmu : ¬ ∃ n, Φ.principalDivisorHom n = (Φ.dualSemigroupToCoxChartHom σ m' + u).1 :=
          fun ⟨n, hn⟩ ↦ hu ⟨n - m'.1, by
            have hn' : Φ.principalDivisorHom n = Φ.principalDivisorHom m'.1 + u.1 := by
              simpa [AddSubmonoid.coe_add, Φ.coe_dualSemigroupToCoxChartHom] using hn
            rw [map_sub, hn']; abel⟩
        rw [coxChartRetraction_single_of_notMem hu, coxChartRetraction_single_of_notMem hmu,
          mul_zero]

private theorem ideal_smul_complex_mem {Φ : Fan i} {σ : Φ.cones}
    {I : Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))}
    (c : ℂ) {x : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)} (hx : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ hx

private theorem mem_ideal_of_sum_eigenvectors {Φ : Fan i} {σ : Φ.cones}
    {I : Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))}
    (hI : ∀ (g : CoxGroupPoints Φ) x, x ∈ I → g • x ∈ I) :
    ∀ (S : Finset Φ.ToricClassGroup)
      (x : Φ.ToricClassGroup → AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)),
      (∀ d ∈ S, ∀ g : CoxGroupPoints Φ, g • x d = (g.evalClass d : ℂ) • x d) →
      (∑ d ∈ S, x d) ∈ I → ∀ d ∈ S, x d ∈ I := by
  classical
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro x hx hsum d hd
    by_cases hsub : S.erase d = ∅
    · have hS : S = {d} := Finset.ext fun e ↦
        ⟨fun he ↦ Finset.mem_singleton.mpr (by_contra fun hed ↦
            Finset.notMem_empty e (hsub ▸ Finset.mem_erase.mpr ⟨hed, he⟩)),
          fun he ↦ Finset.mem_singleton.mp he ▸ hd⟩
      rwa [hS, Finset.sum_singleton] at hsum
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hsub
      have ⟨hbd, hbS⟩ := Finset.mem_erase.mp hb
      obtain ⟨g, hg⟩ := exists_coxGroupPoints_evalClass_ne_one (sub_ne_zero.mpr hbd.symm)
      have hne : (g.evalClass d : ℂ) - (g.evalClass b : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hg <| Units.ext <| by
          have hsub' : g.evalClass (d - b) = g.evalClass d * (g.evalClass b)⁻¹ := by
            rw [sub_eq_add_neg, CoxGroupPoints.evalClass_add, ← neg_one_zsmul,
              CoxGroupPoints.evalClass_zsmul, zpow_neg_one]
          rw [hsub', Units.val_mul, heq, Units.mul_inv, Units.val_one]
      let y (e : Φ.ToricClassGroup) := ((g.evalClass e : ℂ) - (g.evalClass b : ℂ)) • x e
      have hy_eig : ∀ e ∈ S.erase b, ∀ g' : CoxGroupPoints Φ,
          g' • y e = (g'.evalClass e : ℂ) • y e := fun e he g' ↦ by
        simp only [y, smul_comm g', hx e (Finset.mem_of_mem_erase he)]; exact smul_comm _ _ (x e)
      have hy_sum : (∑ e ∈ S.erase b, y e) ∈ I := by
        have h1 := I.sub_mem (hI g _ hsum) (ideal_smul_complex_mem (g.evalClass b : ℂ) hsum)
        have h2 : g • (∑ e ∈ S, x e) - (g.evalClass b : ℂ) • (∑ e ∈ S, x e) =
            ∑ e ∈ S.erase b, y e := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase S _ hbS, hx b hbS, sub_self, zero_add]
          exact Finset.sum_congr rfl fun e he ↦ by
            simp only [y, hx e (Finset.mem_of_mem_erase he), sub_smul]
        rwa [← h2]
      have hyd := ih (S.erase b).card (hn ▸ Finset.card_erase_lt_of_mem hbS) (S.erase b)
        rfl y hy_eig hy_sum d (Finset.mem_erase.mpr ⟨hbd.symm, hd⟩)
      exact (show ((g.evalClass d : ℂ) - (g.evalClass b : ℂ))⁻¹ • y d = x d by
        dsimp only [y]; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]) ▸
        ideal_smul_complex_mem _ hyd

private theorem coxChart_sub_retraction_mem_of_inv {Φ : Fan i} {σ : Φ.cones}
    {I : Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))}
    (hI : ∀ (g : CoxGroupPoints Φ) x, x ∈ I → g • x ∈ I)
    {b : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)}
    (hb : ∀ g : CoxGroupPoints Φ, g • b - b ∈ I) :
    b - affineToCoxChartAlgHom Φ σ (coxChartRetraction Φ σ b) ∈ I := by
  classical
  let S : Finset Φ.ToricClassGroup := insert 0 (b.coeff.support.image (Φ.coxChartDegreeHom σ))
  let comp (d : Φ.ToricClassGroup) : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) :=
    ∑ u ∈ b.coeff.support with Φ.coxChartDegreeHom σ u = d, AddMonoidAlgebra.single u (b.coeff u)
  have hsum : ∑ d ∈ S, comp d = b := by
    rw [Finset.sum_fiberwise_of_maps_to
      (fun u hu ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))]
    exact b.sum_coeff_single
  have hcomp_eig : ∀ d ∈ S, ∀ g : CoxGroupPoints Φ, g • comp d = (g.evalClass d : ℂ) • comp d :=
    fun d _ g ↦ by
      simp only [comp, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [coxChart_smul_single, (Finset.mem_filter.mp hu).2, AddMonoidAlgebra.smul_single']
  have h0_eq : affineToCoxChartAlgHom Φ σ (coxChartRetraction Φ σ b) = comp 0 := by
    conv_lhs => rw [← b.sum_coeff_single]
    rw [Finsupp.sum, map_sum, map_sum]; dsimp only [comp]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdeg : Φ.coxChartDegreeHom σ u = 0 ↔ ∃ m, Φ.principalDivisorHom m = u.1 := by
      rw [Φ.coxChartDegreeHom_apply, Φ.toToricClassGroup_eq_zero_iff, AddMonoidHom.mem_range]
    split_ifs with h
    · rw [coxChartRetraction_single_of_mem (hdeg.mp h), affineToCoxChartAlgHom_single]
      congr 1; exact Subtype.ext ((Φ.coe_dualSemigroupToCoxChartHom σ _).trans
        (hdeg.mp h).choose_spec)
    · rw [coxChartRetraction_single_of_notMem (mt hdeg.mpr h), map_zero]
  rw [h0_eq, ← hsum, ← Finset.add_sum_erase S comp (Finset.mem_insert_self 0 _),
    add_sub_cancel_left]
  refine I.sum_mem fun d hd ↦ ?_
  obtain ⟨g, hg⟩ := exists_coxGroupPoints_evalClass_ne_one (Finset.ne_of_mem_erase hd)
  let y (e : Φ.ToricClassGroup) := ((g.evalClass e : ℂ) - 1) • comp e
  have hy_sum : ∑ e ∈ S, y e = g • b - b := by
    conv_rhs => rw [← hsum]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he ↦ by simp only [y, hcomp_eig e he g, sub_smul, one_smul]
  have hy_eig : ∀ e ∈ S, ∀ g' : CoxGroupPoints Φ, g' • y e = (g'.evalClass e : ℂ) • y e :=
    fun e he g' ↦ by
      simp only [y, smul_comm g', hcomp_eig e he g']; exact smul_comm _ _ (comp e)
  have hyd := mem_ideal_of_sum_eigenvectors hI S y hy_eig (hy_sum.symm ▸ hb g) d
    (Finset.mem_of_mem_erase hd)
  have hne : (g.evalClass d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hg (Units.ext h1)
  exact (show ((g.evalClass d : ℂ) - 1)⁻¹ • y d = comp d by
    dsimp only [y]; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]) ▸ ideal_smul_complex_mem _ hyd

private theorem affineToCoxChart_coxChartRetraction_mem {Φ : Fan i} {σ : Φ.cones}
    {I : Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))}
    (hI : ∀ (g : CoxGroupPoints Φ) x, x ∈ I → g • x ∈ I)
    {b : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)} (hb : b ∈ I) :
    affineToCoxChartAlgHom Φ σ (coxChartRetraction Φ σ b) ∈ I := by
  simpa using I.sub_mem hb (coxChart_sub_retraction_mem_of_inv hI fun g ↦ I.sub_mem (hI g b hb) hb)

private def coxChartRetractionIdeal {Φ : Fan i} (σ : Φ.cones)
    (p : PrimeSpectrum (affineCoordinateRing Φ.lattice σ.1)) :
    Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) where
  carrier := {w | ∀ b, coxChartRetraction Φ σ (b * w) ∈ p.asIdeal}
  zero_mem' _ := by simp
  add_mem' ha hb b := by rw [mul_add, map_add]; exact p.asIdeal.add_mem (ha b) (hb b)
  smul_mem' c _ ha b := by rw [smul_eq_mul, ← mul_assoc]; exact ha (b * c)

private theorem exists_prime_over_of_invariant_ideal {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) {I : Ideal (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))}
    (hI : ∀ (g : CoxGroupPoints Φ) x, x ∈ I → g • x ∈ I)
    (p : PrimeSpectrum (affineCoordinateRing Φ.lattice σ.1))
    (hIp : Ideal.comap (affineToCoxChartAlgHom Φ σ).toRingHom I ≤ p.asIdeal) :
    ∃ q : PrimeSpectrum (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)),
      I ≤ q.asIdeal ∧ (coxChartQuotientMap Φ σ).base q = p := by
  classical
  let A := affineCoordinateRing Φ.lattice σ.1; let B := AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)
  let φ : A →+* B := (affineToCoxChartAlgHom Φ σ).toRingHom
  let J : Ideal B := Ideal.map φ p.asIdeal ⊔ I
  have hret_mem_p : ∀ x ∈ J, coxChartRetraction Φ σ x ∈ p.asIdeal := by
    intro x hx; obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
    refine p.asIdeal.add_mem ?_ (hIp (affineToCoxChart_coxChartRetraction_mem hI hz))
    have hle : Ideal.map φ p.asIdeal ≤ coxChartRetractionIdeal σ p :=
      Ideal.map_le_iff_le_comap.2 fun a ha b ↦ by
        change coxChartRetraction Φ σ (b * affineToCoxChartAlgHom Φ σ a) ∈ p.asIdeal
        rw [mul_comm, coxChartRetraction_mul_left hspan σ]; exact p.asIdeal.mul_mem_right _ ha
    simpa using (hle hy) 1
  have hcomap_le : Ideal.comap φ J ≤ p.asIdeal := fun a ha ↦ by
    simpa [φ, coxChartRetraction_comp_affineToCoxChart hspan σ] using hret_mem_p (φ a) ha
  have _ : p.asIdeal.IsPrime := p.isPrime; let _ : Algebra A B := φ.toAlgebra
  have hdisj : Disjoint (J : Set B) (Submonoid.map φ p.asIdeal.primeCompl : Set B) :=
    Ideal.disjoint_map_primeCompl_iff_comap_le.mpr hcomap_le
  let S : Submonoid B := Submonoid.map φ p.asIdeal.primeCompl
  have hne_top : Ideal.map (algebraMap B (Localization S)) J ≠ ⊤ := fun htop ↦ by
    rw [Ideal.eq_top_iff_one, ← map_one (algebraMap B (Localization S)),
      ← IsLocalization.mk'_one (M := S) (Localization S) 1] at htop
    obtain ⟨s, hs⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff S (Localization S) _ _ _).mp htop
    exact Set.disjoint_left.mp hdisj (mul_one (s : B) ▸ hs.2) hs.1
  obtain ⟨m, hm_max, hm_ge⟩ := Ideal.exists_le_maximal _ hne_top
  have hqB := (IsLocalization.isPrime_iff_isPrime_disjoint S (Localization S) m).mp hm_max.isPrime
  refine ⟨⟨Ideal.under B m, hqB.1⟩,
    fun x hx ↦ hm_ge (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right hx)),
    PrimeSpectrum.ext (le_antisymm (fun a ha ↦ by_contra fun hnot ↦
      Set.disjoint_left.mp hqB.2 ⟨a, hnot, rfl⟩ ha)
      (fun a ha ↦ hm_ge (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))))⟩

private theorem surjective_coxChartQuotientMap {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) : Function.Surjective (coxChartQuotientMap Φ σ).base := fun p ↦ by
  obtain ⟨q, -, hq⟩ := exists_prime_over_of_invariant_ideal hspan σ
    (I := ⊥) (fun _ _ hx ↦ by simp [Ideal.mem_bot.mp hx]) p (fun a ha ↦ by
      rw [Ideal.mem_comap, Ideal.mem_bot] at ha
      rw [affineToCoxChartAlgHom_injective hspan σ (ha.trans (map_zero _).symm)]
      exact p.asIdeal.zero_mem)
  exact ⟨q, hq⟩

/-- When `Φ.HasSpanningRays`, `coxQuotientMap Φ` is surjective on underlying topological spaces. -/
theorem coxQuotientMap_surjective {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    Function.Surjective (coxQuotientMap Φ).base := fun x ↦ by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineToricChartι_apply_eq x
  obtain ⟨z, hz⟩ := surjective_coxChartQuotientMap hspan σ y
  refine ⟨(coxChartι Φ σ).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, coxChartι_comp_coxQuotientMap, Scheme.Hom.comp_apply, hz]

/-- Chartwise `CoxGroupPoints Φ`-invariance deduced from global invariance on
`coxOpenComplement Φ`. -/
theorem coxQuotient_chart_inv {Φ : Fan i} {Y : Scheme.{u}} (f : coxOpenComplement Φ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) (σ : Φ.cones)
    (g : CoxGroupPoints Φ) :
    AffineInvariantQuotient.specComap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
        (CoxGroupPoints Φ) g ≫ (coxChartι Φ σ ≫ f) = coxChartι Φ σ ≫ f := by
  rw [← Category.assoc, ← coxChartι_coxOpenAction, Category.assoc, hf g]

private theorem awayMap_injective {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (r : R) :
    Function.Injective (Localization.awayMap φ r) := by
  rw [Localization.awayMap_injective_iff]
  exact fun a ha ↦ ⟨0, by simp [hφ (ha.trans (map_zero _).symm)]⟩

private noncomputable abbrev specAwayι {R : CommRingCat.{u}} (r : R) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

private noncomputable abbrev specAwayMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    Spec (CommRingCat.of (Localization.Away (φ.hom r))) ⟶
      Spec (CommRingCat.of (Localization.Away r)) :=
  Spec.map (CommRingCat.ofHom (Localization.awayMap φ.hom r))

private theorem awayMap_specMap_comm {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    specAwayMap φ r ≫ specAwayι r = specAwayι (φ.hom r) ≫ Spec.map φ := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x ↦ ?_; simp [IsLocalization.Away.map]

private noncomputable def ringHomLiftOfInjective {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] (f : R →+* T) (g : S →+* T) (hg : Function.Injective g)
    (h : ∀ r, ∃ s, g s = f r) : R →+* S where
  toFun r := (h r).choose
  map_one' := hg (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' x y := hg (by
    rw [(h _).choose_spec, map_mul, map_mul, (h x).choose_spec, (h y).choose_spec])
  map_zero' := hg (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' x y := hg (by
    rw [(h _).choose_spec, map_add, map_add, (h x).choose_spec, (h y).choose_spec])

private theorem eq_of_specMap_comp_eq_of_injective_of_surjective {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (hφ_inj : Function.Injective φ)
    (hφ_surj : Function.Surjective (Spec.map φ).base) {Y : Scheme.{u}} {k₁ k₂ : Spec R ⟶ Y}
    (H : Spec.map φ ≫ k₁ = Spec.map φ ≫ k₂) : k₁ = k₂ := by
  have hbase : ∀ x : Spec R, k₁.base x = k₂.base x := fun x ↦ by
    obtain ⟨y, rfl⟩ := hφ_surj x; simpa only [Scheme.Hom.comp_apply] using congr($H y)
  have hpre (U : Y.Opens) : k₁ ⁻¹ᵁ U = k₂ ⁻¹ᵁ U := TopologicalSpace.Opens.ext (Set.ext fun x ↦ by
    change k₁.base x ∈ (U : Set Y) ↔ k₂.base x ∈ (U : Set Y); rw [hbase x])
  let idx := { p : Y.affineOpens × R //
    (PrimeSpectrum.basicOpen p.2 : Set (PrimeSpectrum R)) ⊆ (k₁ ⁻¹ᵁ p.1.1 : Set (Spec R)) }
  let 𝒰 : (Spec R).OpenCover := Scheme.Cover.mkOfCovers idx
    (fun p ↦ Spec (CommRingCat.of (Localization.Away p.1.2))) (fun p ↦ specAwayι p.1.2)
    (fun x ↦ by
      have hxY : k₁.base x ∈ (⊤ : Y.Opens) := trivial
      rw [← iSup_affineOpens_eq_top Y, TopologicalSpace.Opens.mem_iSup] at hxY
      obtain ⟨U, hxU⟩ := hxY
      obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrU⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU (k₁ ⁻¹ᵁ U.1).isOpen
      obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) :=
        (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm ▸ hxr
      exact ⟨⟨(U, r), hrU⟩, y, hy⟩)
  refine 𝒰.hom_ext k₁ k₂ fun p ↦ ?_
  let r : R := p.1.2
  change specAwayι r ≫ k₁ = specAwayι r ≫ k₂
  have hrange : ∀ x, (specAwayι r).base x ∈ (k₁ ⁻¹ᵁ p.1.1.1 : Set (Spec R)) := fun x ↦
    p.2 ((PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm ▸ ⟨x, rfl⟩)
  refine eq_of_SpecMap_comp_eq_of_isAffineOpen
    (CommRingCat.ofHom (Localization.awayMap φ.hom r)) (awayMap_injective hφ_inj r) p.1.1.1 p.1.1.2
    (by rw [Scheme.Hom.comp_preimage, eq_top_iff]; exact fun x _ ↦ hrange x)
    (by rw [Scheme.Hom.comp_preimage, ← hpre, eq_top_iff]; exact fun x _ ↦ hrange x)
    (by rw [← Category.assoc, ← Category.assoc, awayMap_specMap_comm, Category.assoc,
      Category.assoc, H])

private abbrev SpecAwayIdx {R S : CommRingCat.{u}} (φ : R ⟶ S) {Y : Scheme.{u}} (f : Spec S ⟶ Y) :=
  { p : Y.affineOpens × R // Set.range (specAwayι (φ.hom p.2)).base ⊆ (f ⁻¹ᵁ p.1.1 : Set (Spec S)) }

private noncomputable def specAwayLift {R S : CommRingCat.{u}} {φ : R ⟶ S} {Y : Scheme.{u}}
    {f : Spec S ⟶ Y} (p : SpecAwayIdx φ f) :
    Spec (CommRingCat.of (Localization.Away (φ.hom p.1.2))) ⟶ Spec Γ(Y, p.1.1.1) := by
  have _ : IsOpenImmersion p.1.1.2.fromSpec := p.1.1.2.isOpenImmersion_fromSpec
  exact IsOpenImmersion.lift p.1.1.2.fromSpec (specAwayι (φ.hom p.1.2) ≫ f) <| by
    rw [p.1.1.2.range_fromSpec]; rintro _ ⟨x, rfl⟩; exact p.2 ⟨x, rfl⟩

private theorem specAwayLift_preimage_inv {R S : CommRingCat.{u}} {φ : R ⟶ S} {Y : Scheme.{u}}
    {f : Spec S ⟶ Y} (p : SpecAwayIdx φ f) (e : S ⟶ S) (hef : Spec.map e ≫ f = f)
    (her : e.hom (φ.hom p.1.2) = φ.hom p.1.2) (s : Γ(Y, p.1.1.1)) :
    IsLocalization.Away.lift (φ.hom p.1.2)
      (g := (algebraMap S (Localization.Away (φ.hom p.1.2))).comp e.hom)
      (by rw [RingHom.comp_apply, her]; exact IsLocalization.Away.algebraMap_isUnit _)
      ((Spec.preimage (specAwayLift p)).hom s) = (Spec.preimage (specAwayLift p)).hom s := by
  have _ : IsOpenImmersion p.1.1.2.fromSpec := p.1.1.2.isOpenImmersion_fromSpec
  have hunit : IsUnit (((algebraMap S (Localization.Away (φ.hom p.1.2))).comp e.hom)
      (φ.hom p.1.2)) := by
    rw [RingHom.comp_apply, her]; exact IsLocalization.Away.algebraMap_isUnit _
  let l : Localization.Away (φ.hom p.1.2) →+* Localization.Away (φ.hom p.1.2) :=
    IsLocalization.Away.lift (φ.hom p.1.2) hunit
  have hcomm : Spec.map (CommRingCat.ofHom l) ≫ specAwayι (φ.hom p.1.2) =
      specAwayι (φ.hom p.1.2) ≫ Spec.map e := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ IsLocalization.Away.lift_eq
      (S := Localization.Away (φ.hom p.1.2)) (φ.hom p.1.2) hunit x
  have hinv : Spec.map (CommRingCat.ofHom l) ≫ specAwayLift p = specAwayLift p := by
    rw [← cancel_mono p.1.1.2.fromSpec, Category.assoc, specAwayLift, IsOpenImmersion.lift_fac,
      ← Category.assoc, hcomm, Category.assoc, hef]
  have hring : Spec.preimage (specAwayLift p) ≫ CommRingCat.ofHom l =
      Spec.preimage (specAwayLift p) := by
    have hpre := congrArg Spec.preimage hinv; rwa [Spec.preimage_comp, Spec.preimage_map] at hpre
  exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hring)) s

private noncomputable def specAwayDesc {R S : CommRingCat.{u}} {φ : R ⟶ S}
    (hφ_inj : Function.Injective φ) {Y : Scheme.{u}} {f : Spec S ⟶ Y}
    (hdesc : ∀ (p : SpecAwayIdx φ f) (s : Γ(Y, p.1.1.1)),
      ∃ t, Localization.awayMap φ.hom p.1.2 t = (Spec.preimage (specAwayLift p)).hom s)
    (p : SpecAwayIdx φ f) : Spec (CommRingCat.of (Localization.Away p.1.2)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (ringHomLiftOfInjective (Spec.preimage (specAwayLift p)).hom
    (Localization.awayMap φ.hom p.1.2) (awayMap_injective hφ_inj p.1.2) (hdesc p))) ≫
    p.1.1.2.fromSpec

private theorem specAwayDesc_spec {R S : CommRingCat.{u}} {φ : R ⟶ S}
    (hφ_inj : Function.Injective φ) {Y : Scheme.{u}} {f : Spec S ⟶ Y}
    (hdesc : ∀ (p : SpecAwayIdx φ f) (s : Γ(Y, p.1.1.1)),
      ∃ t, Localization.awayMap φ.hom p.1.2 t = (Spec.preimage (specAwayLift p)).hom s)
    (p : SpecAwayIdx φ f) :
    specAwayMap φ p.1.2 ≫ specAwayDesc hφ_inj hdesc p = specAwayι (φ.hom p.1.2) ≫ f := by
  have _ : IsOpenImmersion p.1.1.2.fromSpec := p.1.1.2.isOpenImmersion_fromSpec
  rw [specAwayDesc, ← Category.assoc, ← Spec.map_comp]
  have hcomp : CommRingCat.ofHom (ringHomLiftOfInjective (Spec.preimage (specAwayLift p)).hom
      (Localization.awayMap φ.hom p.1.2) (awayMap_injective hφ_inj p.1.2) (hdesc p)) ≫
      CommRingCat.ofHom (Localization.awayMap φ.hom p.1.2) = Spec.preimage (specAwayLift p) :=
    CommRingCat.hom_ext <| RingHom.ext fun s ↦ (hdesc p s).choose_spec
  rw [hcomp, Spec.map_preimage, specAwayLift, IsOpenImmersion.lift_fac]

private theorem specAwayDesc_overlap {R S : CommRingCat.{u}} {φ : R ⟶ S}
    (hφ_inj : Function.Injective φ) (hφ_surj : Function.Surjective (Spec.map φ).base)
    {Y : Scheme.{u}} {f : Spec S ⟶ Y}
    (hdesc : ∀ (p : SpecAwayIdx φ f) (s : Γ(Y, p.1.1.1)),
      ∃ t, Localization.awayMap φ.hom p.1.2 t = (Spec.preimage (specAwayLift p)).hom s)
    (p₁ p₂ : SpecAwayIdx φ f) :
    pullback.fst (specAwayι p₁.1.2) (specAwayι p₂.1.2) ≫ specAwayDesc hφ_inj hdesc p₁ =
    pullback.snd (specAwayι p₁.1.2) (specAwayι p₂.1.2) ≫ specAwayDesc hφ_inj hdesc p₂ := by
  let r₁ := p₁.1.2; let r₂ := p₂.1.2
  let ι₁ := specAwayι r₁; let ι₂ := specAwayι r₂; let ι₁₂ := specAwayι (r₁ * r₂)
  have _ : IsOpenImmersion ι₁ := IsOpenImmersion.of_isLocalization r₁
  have _ : IsOpenImmersion ι₂ := IsOpenImmersion.of_isLocalization r₂
  have _ : IsOpenImmersion ι₁₂ := IsOpenImmersion.of_isLocalization (r₁ * r₂)
  have _ : IsOpenImmersion (pullback.fst ι₁ ι₂) :=
    MorphismProperty.pullback_fst ι₁ ι₂ (inferInstance : IsOpenImmersion ι₂)
  have _ : IsOpenImmersion (pullback.fst ι₁ ι₂ ≫ ι₁) := IsOpenImmersion.comp _ _
  have hrange_pb : Set.range (pullback.fst ι₁ ι₂ ≫ ι₁).base = Set.range ι₁₂.base := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Pullback.range_fst,
      Set.image_preimage_eq_inter_range, Set.inter_comm]
    change (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r₁)))) ∩
      (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r₂)))) =
      Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r₁ * r₂))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r₁) r₁,
      PrimeSpectrum.localization_away_comap_range (Localization.Away r₂) r₂,
      PrimeSpectrum.localization_away_comap_range (Localization.Away (r₁ * r₂)) (r₁ * r₂),
      PrimeSpectrum.basicOpen_mul]; rfl
  let e := IsOpenImmersion.isoOfRangeEq (pullback.fst ι₁ ι₂ ≫ ι₁) ι₁₂ hrange_pb
  let locR₁ : Localization.Away r₁ →+* Localization.Away (r₁ * r₂) := IsLocalization.Away.lift r₁
    (isUnit_of_mul_isUnit_left (y := algebraMap R _ r₂)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r₁ * r₂)))
  let locR₂ : Localization.Away r₂ →+* Localization.Away (r₁ * r₂) := IsLocalization.Away.lift r₂
    (isUnit_of_mul_isUnit_right (x := algebraMap R _ r₁)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r₁ * r₂)))
  have he₁ : e.inv ≫ pullback.fst ι₁ ι₂ = Spec.map (CommRingCat.ofHom locR₁) := by
    rw [← cancel_mono ι₁, Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]
    dsimp only [ι₁, ι₁₂, specAwayι]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact (IsLocalization.Away.lift_comp r₁ _).symm
  have he₂ : e.inv ≫ pullback.snd ι₁ ι₂ = Spec.map (CommRingCat.ofHom locR₂) := by
    rw [← cancel_mono ι₂, Category.assoc, ← pullback.condition,
      IsOpenImmersion.isoOfRangeEq_inv_fac]
    dsimp only [ι₂, ι₁₂, specAwayι]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact (IsLocalization.Away.lift_comp r₂ _).symm
  rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc, he₁, he₂]
  have hφ₁₂_surj : Function.Surjective (specAwayMap φ (r₁ * r₂)).base := fun x ↦ by
    have hp_mem : r₁ * r₂ ∉ (ι₁₂.base x).asIdeal := by
      have hmem : (ι₁₂.base x : PrimeSpectrum R) ∈
          Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r₁ * r₂)))) := ⟨x, rfl⟩
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (r₁ * r₂))
        (r₁ * r₂)] at hmem
      exact (PrimeSpectrum.mem_basicOpen (r₁ * r₂) _).mp hmem
    obtain ⟨q, hqp⟩ := hφ_surj (ι₁₂.base x)
    have hq_range : q ∈ Set.range (specAwayι (φ.hom (r₁ * r₂))).base := by
      change q ∈ Set.range
        (PrimeSpectrum.comap (algebraMap S (Localization.Away (φ.hom (r₁ * r₂)))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (φ.hom (r₁ * r₂)))
        (φ.hom (r₁ * r₂))]
      exact (PrimeSpectrum.mem_basicOpen (φ.hom (r₁ * r₂)) q).mpr fun h ↦ hp_mem (hqp ▸ h)
    obtain ⟨y, hy⟩ := hq_range
    refine ⟨y, ι₁₂.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, awayMap_specMap_comm φ (r₁ * r₂), Scheme.Hom.comp_apply, hy, hqp]
  refine eq_of_specMap_comp_eq_of_injective_of_surjective
    (CommRingCat.ofHom (Localization.awayMap φ.hom (r₁ * r₂)))
    (awayMap_injective hφ_inj (r₁ * r₂)) hφ₁₂_surj ?_
  have hstep (p' : SpecAwayIdx φ f)
      (locR' : Localization.Away p'.1.2 →+* Localization.Away (r₁ * r₂))
      (hlocR' : ∀ a, locR' (algebraMap R _ a) = algebraMap R _ a) (hdvd : p'.1.2 ∣ r₁ * r₂) :
      specAwayMap φ (r₁ * r₂) ≫ Spec.map (CommRingCat.ofHom locR') ≫ specAwayDesc hφ_inj hdesc p' =
      specAwayι (φ.hom (r₁ * r₂)) ≫ f := by
    obtain ⟨c, hc⟩ := hdvd
    let locS' : Localization.Away (φ.hom p'.1.2) →+* Localization.Away (φ.hom (r₁ * r₂)) :=
      IsLocalization.Away.lift (φ.hom p'.1.2) (isUnit_of_mul_isUnit_left
        (y := algebraMap S _ (φ.hom c)) (by rw [← map_mul, ← map_mul, ← hc]
                                            exact IsLocalization.Away.algebraMap_isUnit _))
    have hsq_loc : specAwayMap φ (r₁ * r₂) ≫ Spec.map (CommRingCat.ofHom locR') =
        Spec.map (CommRingCat.ofHom locS') ≫ specAwayMap φ p'.1.2 := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; refine IsLocalization.ringHom_ext (Submonoid.powers p'.1.2) (RingHom.ext fun a ↦ ?_)
      simp only [RingHom.comp_apply, hlocR' a, locS', Localization.awayMap, IsLocalization.Away.map,
        IsLocalization.map_eq, IsLocalization.Away.lift_eq]
    have hS_eq : Spec.map (CommRingCat.ofHom locS') ≫ specAwayι (φ.hom p'.1.2) =
        specAwayι (φ.hom (r₁ * r₂)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact IsLocalization.Away.lift_comp _ _
    rw [← Category.assoc, hsq_loc, Category.assoc, specAwayDesc_spec, ← Category.assoc, hS_eq]
  exact (hstep p₁ locR₁ (fun a ↦ IsLocalization.Away.lift_eq r₁ _ a) ⟨r₂, rfl⟩).trans
    (hstep p₂ locR₂ (fun a ↦ IsLocalization.Away.lift_eq r₂ _ a) ⟨r₁, mul_comm r₁ r₂⟩).symm

private noncomputable def specAwayCover {R S : CommRingCat.{u}} (φ : R ⟶ S) {Y : Scheme.{u}}
    (f : Spec S ⟶ Y)
    (hcov : ∀ x : PrimeSpectrum R, ∃ p : SpecAwayIdx φ f, x ∈ PrimeSpectrum.basicOpen p.1.2) :
    (Spec R).OpenCover :=
  Scheme.Cover.mkOfCovers (SpecAwayIdx φ f)
    (fun p ↦ Spec (CommRingCat.of (Localization.Away p.1.2))) (fun p ↦ specAwayι p.1.2) fun x ↦
    let ⟨p, hxp⟩ := hcov x
    let ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away p.1.2))) :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away p.1.2) p.1.2).symm ▸ hxp
    ⟨p, y, hy⟩

private noncomputable def specQuotientDesc {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ_inj : Function.Injective φ) (hφ_surj : Function.Surjective (Spec.map φ).base)
    {Y : Scheme.{u}} (f : Spec S ⟶ Y)
    (hcov : ∀ x : PrimeSpectrum R, ∃ p : SpecAwayIdx φ f, x ∈ PrimeSpectrum.basicOpen p.1.2)
    (hdesc : ∀ (p : SpecAwayIdx φ f) (s : Γ(Y, p.1.1.1)),
      ∃ t, Localization.awayMap φ.hom p.1.2 t = (Spec.preimage (specAwayLift p)).hom s) :
    Spec R ⟶ Y :=
  (specAwayCover φ f hcov).glueMorphisms (specAwayDesc hφ_inj hdesc)
    (specAwayDesc_overlap hφ_inj hφ_surj hdesc)

private theorem specMap_comp_specQuotientDesc {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ_inj : Function.Injective φ) (hφ_surj : Function.Surjective (Spec.map φ).base)
    {Y : Scheme.{u}} (f : Spec S ⟶ Y)
    (hcov : ∀ x : PrimeSpectrum R, ∃ p : SpecAwayIdx φ f, x ∈ PrimeSpectrum.basicOpen p.1.2)
    (hdesc : ∀ (p : SpecAwayIdx φ f) (s : Γ(Y, p.1.1.1)),
      ∃ t, Localization.awayMap φ.hom p.1.2 t = (Spec.preimage (specAwayLift p)).hom s) :
    Spec.map φ ≫ specQuotientDesc φ hφ_inj hφ_surj f hcov hdesc = f := by
  let 𝒰S : (Spec S).OpenCover := Scheme.Cover.mkOfCovers (SpecAwayIdx φ f)
    (fun p ↦ Spec (CommRingCat.of (Localization.Away (φ.hom p.1.2))))
    (fun p ↦ specAwayι (φ.hom p.1.2)) fun y ↦ by
      obtain ⟨p, hxp⟩ := hcov ((Spec.map φ).base y)
      let r := φ.hom p.1.2
      obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r))) :=
        (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm ▸
          (PrimeSpectrum.mem_basicOpen r y).mpr ((PrimeSpectrum.mem_basicOpen p.1.2 _).mp hxp)
      exact ⟨p, z, hz⟩
  refine 𝒰S.hom_ext _ _ fun p ↦ ?_
  change specAwayι (φ.hom p.1.2) ≫ Spec.map φ ≫ specQuotientDesc φ hφ_inj hφ_surj f hcov hdesc = _
  rw [← Category.assoc, ← awayMap_specMap_comm φ p.1.2, Category.assoc]
  exact (congrArg (specAwayMap φ p.1.2 ≫ ·) ((specAwayCover φ f hcov).ι_glueMorphisms
    (specAwayDesc hφ_inj hdesc) (specAwayDesc_overlap hφ_inj hφ_surj hdesc) p)).trans
    (specAwayDesc_spec hφ_inj hdesc p)

private theorem coxChartQuotientMap_hom_ext {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) {Y : Scheme.{u}} {h₁ h₂ : Φ.affineToricChart σ ⟶ Y}
    (hh : coxChartQuotientMap Φ σ ≫ h₁ = coxChartQuotientMap Φ σ ≫ h₂) : h₁ = h₂ :=
  eq_of_specMap_comp_eq_of_injective_of_surjective
    (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom)
    (affineToCoxChartAlgHom_injective hspan σ) (surjective_coxChartQuotientMap hspan σ) hh

private theorem coxChartAction_affineToCoxChart (Φ : Fan i) (σ : Φ.cones)
    (r : affineCoordinateRing Φ.lattice σ.1) (g : CoxGroupPoints Φ) :
    coxChartActionAlgHom Φ σ g ((affineToCoxChartAlgHom Φ σ).toRingHom r) =
      (affineToCoxChartAlgHom Φ σ).toRingHom r := by
  have hmem : affineToCoxChartAlgHom Φ σ r ∈
      FixedPoints.subalgebra ℂ (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) := by
    rw [fixedPoints_coxChart_eq_degreeZero]; exact ((Φ.dualSemigroupToCoxChartAlgHom ℂ σ) _).2
  exact hmem g

private noncomputable abbrev coxChartAwayLift {Φ : Fan i} (σ : Φ.cones)
    (r : affineCoordinateRing Φ.lattice σ.1) (g : CoxGroupPoints Φ) :
    Localization.Away ((affineToCoxChartAlgHom Φ σ).toRingHom r) →+*
      Localization.Away ((affineToCoxChartAlgHom Φ σ).toRingHom r) :=
  IsLocalization.Away.lift ((affineToCoxChartAlgHom Φ σ).toRingHom r)
    (g := (algebraMap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
      (Localization.Away ((affineToCoxChartAlgHom Φ σ).toRingHom r))).comp
      (coxChartActionAlgHom Φ σ g).toRingHom)
    (by rw [RingHom.comp_apply]
        change IsUnit (algebraMap _ _ (coxChartActionAlgHom Φ σ g
          ((affineToCoxChartAlgHom Φ σ).toRingHom r)))
        rw [coxChartAction_affineToCoxChart]; exact IsLocalization.Away.algebraMap_isUnit _)

private theorem coxChartAway_mem_range_awayMap {Φ : Fan i} (σ : Φ.cones)
    (r : affineCoordinateRing Φ.lattice σ.1)
    {z : Localization.Away ((affineToCoxChartAlgHom Φ σ).toRingHom r)}
    (hz : ∀ g : CoxGroupPoints Φ, coxChartAwayLift σ r g z = z) :
    ∃ t, Localization.awayMap (affineToCoxChartAlgHom Φ σ).toRingHom r t = z := by
  let B := AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)
  let r' := (affineToCoxChartAlgHom Φ σ).toRingHom r
  have hl_eq (g : CoxGroupPoints Φ) (x : B) :
      coxChartAwayLift σ r g (algebraMap B (Localization.Away r') x) = algebraMap _ _ (g • x) :=
    IsLocalization.Away.lift_eq r' _ x
  obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.mk'_surjective (Submonoid.powers r') z
  dsimp only at hzs; subst hzs; obtain ⟨k, hk⟩ := s.2
  have hinv_ker : ∀ (g : CoxGroupPoints Φ) x,
      x ∈ RingHom.ker (algebraMap B (Localization.Away r')) →
      g • x ∈ RingHom.ker (algebraMap B (Localization.Away r')) := fun g x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢
    have h1 := congrArg (coxChartAwayLift σ r g) hx; rwa [map_zero, hl_eq] at h1
  have hinv_b : ∀ g : CoxGroupPoints Φ,
      g • b - b ∈ RingHom.ker (algebraMap B (Localization.Away r')) := fun g ↦ by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    have hspec := IsLocalization.mk'_spec' (Localization.Away r') b s
    have h1 := congrArg (coxChartAwayLift σ r g) hspec
    rw [map_mul, hz g, hl_eq, hl_eq] at h1
    have hs_fix : g • s.1 = s.1 := by
      change coxChartActionAlgHom Φ σ g s.1 = s.1
      rw [← hk, map_pow, coxChartAction_affineToCoxChart]
    rw [hs_fix, hspec] at h1; exact h1.symm
  have hbalg : algebraMap B (Localization.Away r')
      ((affineToCoxChartAlgHom Φ σ).toRingHom (coxChartRetraction Φ σ b)) = algebraMap _ _ b :=
    (sub_eq_zero.mp (by
      rw [← map_sub]; exact coxChart_sub_retraction_mem_of_inv hinv_ker hinv_b)).symm
  let rk : Submonoid.powers r := ⟨r ^ k, ⟨k, rfl⟩⟩
  refine ⟨IsLocalization.mk' (Localization.Away r) (coxChartRetraction Φ σ b) rk, ?_⟩
  have hspecA := congrArg (Localization.awayMap (affineToCoxChartAlgHom Φ σ).toRingHom r)
    (IsLocalization.mk'_spec' (Localization.Away r) (coxChartRetraction Φ σ b) rk)
  rw [map_mul, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    IsLocalization.map_eq] at hspecA
  have hrk : (affineToCoxChartAlgHom Φ σ).toRingHom rk.1 = s.1 := by
    simp only [rk, map_pow, ← hk]; rfl
  rw [hrk, hbalg, ← IsLocalization.mk'_spec' (Localization.Away r') b s] at hspecA
  exact (IsLocalization.map_units (Localization.Away r') s).mul_left_cancel hspecA

private theorem coxChart_openCover_affine_opens {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) {Y : Scheme.{u}} (f : coxChartScheme Φ σ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ,
      AffineInvariantQuotient.specComap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
        (CoxGroupPoints Φ) g ≫ f = f)
    (p : PrimeSpectrum (affineCoordinateRing Φ.lattice σ.1)) :
    ∃ q : SpecAwayIdx (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom) f,
      p ∈ PrimeSpectrum.basicOpen q.1.2 := by
  classical
  let B := AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)
  let φ := (affineToCoxChartAlgHom Φ σ).toRingHom
  let ℐ : Set (Ideal B) :=
    {I : Ideal B | (∀ (g : CoxGroupPoints Φ) x, x ∈ I → g • x ∈ I) ∧ Ideal.comap φ I ≤ p.asIdeal}
  let I_p : Ideal B := sSup ℐ
  have hI_p_inv : ∀ (g : CoxGroupPoints Φ) x, x ∈ I_p → g • x ∈ I_p := fun g x hx ↦ by
    rw [Submodule.mem_sSup] at hx ⊢; intro N hN
    exact hx (Ideal.comap (coxChartActionAlgHom Φ σ g).toRingHom N)
      fun I hI y hy ↦ hN I hI (hI.1 g y hy)
  have hI_p_comap : Ideal.comap φ I_p ≤ p.asIdeal := by
    have hle_M : I_p ≤ coxChartRetractionIdeal σ p := sSup_le fun I hI x hx b ↦
      hI.2 (affineToCoxChart_coxChartRetraction_mem hI.1 (I.mul_mem_left b hx))
    intro a ha; simpa [φ, coxChartRetraction_comp_affineToCoxChart hspan σ] using hle_M ha 1
  obtain ⟨q, hIq, -⟩ := exists_prime_over_of_invariant_ideal hspan σ hI_p_inv p hI_p_comap
  have hfq : f.base q ∈ (⊤ : Y.Opens) := trivial
  rw [← iSup_affineOpens_eq_top Y, TopologicalSpace.Opens.mem_iSup] at hfq
  obtain ⟨U, hqU⟩ := hfq
  let Z_U : Set (PrimeSpectrum B) := {y : PrimeSpectrum B | f.base y ∉ U.1}
  let I_U : Ideal B := PrimeSpectrum.vanishingIdeal Z_U
  have hZ_closed : IsClosed Z_U := (f ⁻¹ᵁ U.1).isOpen.isClosed_compl
  have hI_U_inv : ∀ (g : CoxGroupPoints Φ) x, x ∈ I_U → g • x ∈ I_U := fun g x hx ↦ by
    rw [PrimeSpectrum.mem_vanishingIdeal] at hx ⊢; intro y hy
    refine hx (PrimeSpectrum.comap (coxChartActionAlgHom Φ σ g).toRingHom y) fun hmem ↦ hy ?_
    let y' : coxChartScheme Φ σ := y; have hfg := congr($(hf g) y')
    change f y' ∈ U.1; rw [← hfg, Scheme.Hom.comp_apply, AffineInvariantQuotient.specComap_def]
    exact hmem
  have hIU_not_le_q : ¬ I_U ≤ q.asIdeal := fun hle ↦ by
    have hq_zero : q ∈ PrimeSpectrum.zeroLocus (I_U : Set B) :=
      (PrimeSpectrum.mem_zeroLocus q _).mpr hle
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ_closed.closure_eq] at hq_zero
    exact hq_zero hqU
  have hnot_comap : ¬ Ideal.comap φ I_U ≤ p.asIdeal := fun hle ↦
    hIU_not_le_q ((le_sSup (⟨hI_U_inv, hle⟩ : I_U ∈ ℐ)).trans hIq)
  rw [IsConcreteLE.not_le_iff_exists] at hnot_comap; obtain ⟨r, hrI, hrp⟩ := hnot_comap
  refine ⟨⟨(U, r), ?_⟩, (PrimeSpectrum.mem_basicOpen r p).mpr hrp⟩
  rintro y ⟨x, rfl⟩
  have hy : (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ r))))).base x ∈
      (PrimeSpectrum.basicOpen (φ r) : Set (PrimeSpectrum B)) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away (φ r)) (φ r)) ▸ ⟨x, rfl⟩
  exact by_contra fun hyU ↦ (PrimeSpectrum.mem_basicOpen (φ r) _).mp hy
    ((PrimeSpectrum.mem_vanishingIdeal Z_U _).mp hrI _ hyU)

private theorem coxChartDescLift {Φ : Fan i} (σ : Φ.cones) {Y : Scheme.{u}}
    (f : coxChartScheme Φ σ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ,
      AffineInvariantQuotient.specComap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
        (CoxGroupPoints Φ) g ≫ f = f)
    (p : SpecAwayIdx (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom) f)
    (s : Γ(Y, p.1.1.1)) :
    ∃ t, Localization.awayMap (affineToCoxChartAlgHom Φ σ).toRingHom p.1.2 t =
      (Spec.preimage (specAwayLift p)).hom s :=
  coxChartAway_mem_range_awayMap σ p.1.2 fun g ↦
    specAwayLift_preimage_inv p (CommRingCat.ofHom (coxChartActionAlgHom Φ σ g).toRingHom)
      (by have hfg := hf g; rw [AffineInvariantQuotient.specComap_def] at hfg; exact hfg)
      (coxChartAction_affineToCoxChart Φ σ p.1.2 g) s

/-- Chart-level categorical quotient descent for arbitrary target schemes `Y`: every
`CoxGroupPoints Φ`-invariant morphism `coxChartScheme Φ σ ⟶ Y` descends along
`coxChartQuotientMap Φ σ` when `Φ.HasSpanningRays`. -/
noncomputable def coxChartQuotientDesc {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) {Y : Scheme.{u}} (f : coxChartScheme Φ σ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ,
      AffineInvariantQuotient.specComap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
        (CoxGroupPoints Φ) g ≫ f = f) :
    Φ.affineToricChart σ ⟶ Y :=
  specQuotientDesc (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom)
    (affineToCoxChartAlgHom_injective hspan σ) (surjective_coxChartQuotientMap hspan σ) f
    (coxChart_openCover_affine_opens hspan σ f hf) (coxChartDescLift σ f hf)

/-- `coxChartQuotientDesc hspan σ f hf` factors `f` through `coxChartQuotientMap Φ σ`. -/
@[reassoc (attr := simp)]
theorem coxChartQuotientMap_comp_coxChartQuotientDesc {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) {Y : Scheme.{u}} (f : coxChartScheme Φ σ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ,
      AffineInvariantQuotient.specComap (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ))
        (CoxGroupPoints Φ) g ≫ f = f) :
    coxChartQuotientMap Φ σ ≫ coxChartQuotientDesc hspan σ f hf = f :=
  specMap_comp_specQuotientDesc (CommRingCat.ofHom (affineToCoxChartAlgHom Φ σ).toRingHom)
    (affineToCoxChartAlgHom_injective hspan σ) (surjective_coxChartQuotientMap hspan σ) f
    (coxChart_openCover_affine_opens hspan σ f hf) (coxChartDescLift σ f hf)

private theorem coxQuotientDesc_compat {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {Y : Scheme.{u}} (f : coxOpenComplement Φ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) {τ σ : Φ.cones} (hle : τ ≤ σ) :
    faceAffineToricSchemeMap Φ.lattice (Φ.isFaceOf_of_le σ.2 τ.2 hle) ≫
        coxChartQuotientDesc hspan σ (coxChartι Φ σ ≫ f) (coxQuotient_chart_inv f hf σ) =
      coxChartQuotientDesc hspan τ (coxChartι Φ τ ≫ f) (coxQuotient_chart_inv f hf τ) := by
  apply coxChartQuotientMap_hom_ext hspan τ
  rw [← Category.assoc, ← coxChartTransition_coxChartQuotientMap Φ hle, Category.assoc,
    coxChartQuotientMap_comp_coxChartQuotientDesc, coxChartQuotientMap_comp_coxChartQuotientDesc,
    ← Category.assoc, coxChartTransition_coxChartι]

/-- Categorical quotient descent: every `CoxGroupPoints Φ`-invariant morphism from
`coxOpenComplement Φ` to an arbitrary scheme `Y` descends uniquely along `coxQuotientMap Φ`
when `Φ.HasSpanningRays`. -/
noncomputable def coxQuotientDesc {Φ : Fan i} (hspan : Φ.HasSpanningRays) {Y : Scheme.{u}}
    (f : coxOpenComplement Φ ⟶ Y) (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) :
    Φ.algebraicRealization ⟶ Y :=
  Φ.affineToricOpenCover.glueMorphismsOfLocallyDirected
    (fun σ ↦ coxChartQuotientDesc hspan σ (coxChartι Φ σ ≫ f) (coxQuotient_chart_inv f hf σ))
    (fun {τ σ} hτσ ↦ coxQuotientDesc_compat hspan f hf (leOfHom (hτσ : (τ : Φ.cones) ⟶ σ)))

/-- Restriction of `coxQuotientDesc` to each affine toric chart. -/
@[reassoc (attr := simp)]
theorem affineToricChartι_comp_coxQuotientDesc {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {Y : Scheme.{u}} (f : coxOpenComplement Φ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) (σ : Φ.cones) :
    Φ.affineToricChartι σ ≫ coxQuotientDesc hspan f hf =
      coxChartQuotientDesc hspan σ (coxChartι Φ σ ≫ f) (coxQuotient_chart_inv f hf σ) :=
  Φ.affineToricOpenCover.map_glueMorphismsOfLocallyDirected _
    (fun {τ σ} hτσ ↦ coxQuotientDesc_compat hspan f hf (leOfHom (hτσ : (τ : Φ.cones) ⟶ σ))) σ

/-- `coxQuotientDesc hspan f hf` factors `f` through `coxQuotientMap Φ`. -/
@[reassoc (attr := simp)]
theorem coxQuotientMap_comp_coxQuotientDesc {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {Y : Scheme.{u}} (f : coxOpenComplement Φ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) :
    coxQuotientMap Φ ≫ coxQuotientDesc hspan f hf = f := by
  refine (coxOpenCover Φ).hom_ext _ _ fun (σ : Φ.cones) ↦ ?_
  change coxChartι Φ σ ≫ coxQuotientMap Φ ≫ coxQuotientDesc hspan f hf = coxChartι Φ σ ≫ f
  rw [← Category.assoc, coxChartι_comp_coxQuotientMap, Category.assoc,
    affineToricChartι_comp_coxQuotientDesc, coxChartQuotientMap_comp_coxChartQuotientDesc]

/-- Universal uniqueness of morphisms factoring through `coxQuotientMap Φ` for general `Y`. -/
theorem coxQuotientMap_hom_ext {Φ : Fan i} (hspan : Φ.HasSpanningRays) {Y : Scheme.{u}}
    {h₁ h₂ : Φ.algebraicRealization ⟶ Y} (hh : coxQuotientMap Φ ≫ h₁ = coxQuotientMap Φ ≫ h₂) :
    h₁ = h₂ := by
  refine Φ.algebraicRealization_hom_ext fun σ ↦ ?_
  apply coxChartQuotientMap_hom_ext hspan σ
  rw [← Category.assoc, ← Category.assoc, ← coxChartι_comp_coxQuotientMap, Category.assoc,
    Category.assoc, hh]

/-- Universal property of `coxQuotientMap Φ` as a categorical quotient for arbitrary target schemes
(`Φ.HasSpanningRays`): every `CoxGroupPoints Φ`-invariant morphism to an arbitrary scheme `Y`
factors uniquely through `coxQuotientMap Φ`. -/
theorem coxQuotientMap_existsUnique_desc {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {Y : Scheme.{u}} (f : coxOpenComplement Φ ⟶ Y)
    (hf : ∀ g : CoxGroupPoints Φ, coxOpenAction Φ g ≫ f = f) :
    ∃! h : Φ.algebraicRealization ⟶ Y, coxQuotientMap Φ ≫ h = f :=
  ⟨coxQuotientDesc hspan f hf, coxQuotientMap_comp_coxQuotientDesc hspan f hf,
    fun _ hh ↦ coxQuotientMap_hom_ext hspan (hh.trans
      (coxQuotientMap_comp_coxQuotientDesc hspan f hf).symm)⟩

end CoxQuotient

end Papers.arxiv_2102_02686
