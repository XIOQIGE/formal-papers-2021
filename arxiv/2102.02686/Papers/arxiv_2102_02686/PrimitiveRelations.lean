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

public import PaperLib.Geometry.Toric.PlanarFan
public import PaperLib.Geometry.Toric.SimplicialCone
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2102_02686.ToricAmpleAndCox

import PaperLib.AlgebraicGeometry.Toric.CoxRing
import PaperLib.Geometry.Convex.PolyhedralFan.Basic
import PaperLib.Geometry.Toric.WeilDivisor
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# Closed-Point Cox Orbits, 1D Torus Counterexample, and Primitive Relations

This module formalizes under standard Lean axioms the closed-point Cox orbit characterizations
(Theorem 4.7), the 1D torus sharpness counterexample showing that `Φ.HasSpanningRays` cannot be
omitted for surjectivity of the Cox quotient map, and the theory of primitive relations for
complete simplicial fans (Definition 4.9, including the sign erratum counterexample on
`Bl₁(ℙ²)`) from Section 4.3 of Chi-yu Cheng, *Variation of Stratifications From Toric GIT*
(`arXiv:2102.02686v1`).

## Main declarations

- **Closed-point Cox orbits & 1D torus counterexample (§4.3)**:
  `coxOpenPoint`, `coxOpenAction_coxOpenPoint`, `coxQuotientMap_mem_range_chart_iff`,
  `coxQuotientMap_coxOpenPoint_eq_iff_orbit_of_forall_ne_zero`,
  `coxQuotientMap_coxOpenPoint_eq_iff_orbit`, `oneDimTorusFan`,
  `not_hasSpanningRays_oneDimTorusFan`, `not_surjective_coxQuotientMap_oneDimTorusFan`.
- **Primitive relations & `Bl₁(ℙ²)` erratum counterexample (§4.3)**:
  `sumRayGenerators`, `leastConeOfPoint`, `mem_leastConeOfPoint`, `leastConeOfPoint_le_iff`,
  `mem_intrinsicInterior_leastConeOfPoint`, `eq_leastConeOfPoint_of_mem_intrinsicInterior`,
  `simplicialConeRatCoeff`, `simplicialConeRatCoeff_sum_tmul`, `simplicialConeRatCoeff_unique`,
  `primitiveRelation`, `primitiveRelation_sum_eq_zero`, `primitiveRelationDenom`,
  `primitiveRelationOneParam`, `oneParamToRayDivisor_primitiveRelationOneParam`,
  `printedUnnegatedPrimitiveRelation`, `hirzebruchOne_unnegatedPrimitiveRelation_sum_ne_zero`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 4.3: Theorem 4.7 (`\label{thm5.1.11}`, closed-point orbit fibers and 1D torus
  sharpness counterexample), Definition 4.9 (`\label{primitive_relation}`, primitive relations
  and sign erratum witness on `Bl₁(ℙ²)`).
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Closed-Point Cox Orbits and 1D Torus Counterexample -/

section CoxClosedPoints

universe u

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem baer_additive_complexUnits_local : Module.Baer ℤ (Additive ℂˣ) := by
  let instDiv : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun a n ↦
        if n = 0 then 0
        else Additive.ofMul (Units.mk0
          (Complex.exp (Complex.log ((Additive.toMul a : ℂˣ) : ℂ) / (n : ℂ)))
          (Complex.exp_ne_zero _))
      div_zero := fun _ ↦ rfl
      div_cancel := fun {n} a hn ↦ by
        simp only [hn, ↓reduceIte]
        apply Additive.toMul.injective; ext
        simp only [toMul_zsmul, Units.val_zpow_eq_zpow_val, toMul_ofMul, Units.val_mk0,
          ← Complex.exp_int_mul]
        rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn),
          Complex.exp_log (Additive.toMul a).ne_zero] }
  exact @Module.Baer.of_divisible (Additive ℂˣ) _ instDiv

private theorem algHom_ker_eq_iff {A : Type*} [CommRing A] [Algebra ℂ A] (φ₁ φ₂ : A →ₐ[ℂ] ℂ) :
    RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom ↔ φ₁ = φ₂ := by
  refine ⟨fun hker ↦ AlgHom.ext fun a ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : a - algebraMap ℂ A (φ₁ a) ∈ RingHom.ker φ₁.toRingHom := by
    change φ₁ (a - algebraMap ℂ A (φ₁ a)) = 0; simp
  rw [hker] at hmem
  change φ₂ (a - algebraMap ℂ A (φ₁ a)) = 0 at hmem
  exact (sub_eq_zero.mp (by simpa using hmem)).symm

/-- The closed point of `coxOpenComplement Φ` corresponding to a complex coordinate tuple
`x : Φ.Ray → ℂ` outside `coxIrrelevantLocus Φ`. -/
noncomputable def coxOpenPoint (Φ : Fan i) {x : Φ.Ray → ℂ} (hx : x ∉ coxIrrelevantLocus Φ) :
    coxOpenComplement Φ :=
  ⟨⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩, by
    obtain ⟨σ, hσ⟩ := (notMem_coxIrrelevantLocus_iff Φ x).mp hx
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨σ, ?_⟩
    change MvPolynomial.eval x (Φ.coxConeMonomial ℂ σ) ≠ 0
    rw [Φ.coxConeMonomial_def, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ by
      simpa using hσ ρ ((Φ.mem_complRayFinset σ ρ).mp hρ)⟩

@[simp]
theorem coxOpenPoint_val_asIdeal (Φ : Fan i) {x : Φ.Ray → ℂ} (hx : x ∉ coxIrrelevantLocus Φ) :
    (coxOpenPoint Φ hx).1.asIdeal = RingHom.ker (MvPolynomial.eval x) := (rfl)

/-- The Cox irrelevant complement is invariant under the action of `CoxGroupPoints Φ`. -/
theorem smul_notMem_coxIrrelevantLocus (Φ : Fan i) (g : CoxGroupPoints Φ) {x : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) : g • x ∉ coxIrrelevantLocus Φ := by
  rw [notMem_coxIrrelevantLocus_iff] at hx ⊢
  obtain ⟨σ, hσ⟩ := hx
  exact ⟨σ, fun ρ hρ ↦ mul_ne_zero (coxGroupToTorus Φ g ρ).ne_zero (hσ ρ hρ)⟩

/-- Action of `g : CoxGroupPoints Φ` on a closed point `coxOpenPoint Φ hx` multiplies each ray
coordinate `x ρ` by `g.evalClass (Φ.coxRayWeight ρ)`. -/
theorem coxOpenAction_coxOpenPoint (Φ : Fan i) (g : CoxGroupPoints Φ) {x : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) :
    (coxOpenAction Φ g).base (coxOpenPoint Φ hx) =
      coxOpenPoint Φ (smul_notMem_coxIrrelevantLocus Φ g hx) := by
  apply (coxOpenComplementOpen Φ).ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, coxOpenAction_ι, Scheme.Hom.comp_apply]
  apply PrimeSpectrum.ext; ext f
  have hev := eval_coxRing_smul Φ g x f
  change MvPolynomial.eval x (coxRingActionAlgHom Φ g f) = MvPolynomial.eval (g • x) f at hev
  change MvPolynomial.eval x (coxRingActionAlgHom Φ g f) = 0 ↔ MvPolynomial.eval (g • x) f = 0
  rw [hev]

private theorem coxQuotientMap_coxOpenPoint_eq_of_orbit (Φ : Fan i) {x y : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) (hy : y ∉ coxIrrelevantLocus Φ)
    (horb : ∃ g : CoxGroupPoints Φ,
      ∀ ρ : Φ.Ray, (g.evalClass (Φ.coxRayWeight ρ) : ℂ) * x ρ = y ρ) :
    (coxQuotientMap Φ).base (coxOpenPoint Φ hx) = (coxQuotientMap Φ).base (coxOpenPoint Φ hy) := by
  obtain ⟨g, hg⟩ := horb
  have hgx : g • x = y := funext fun ρ ↦ by
    simpa [coxGroupPoints_smul_apply, coxGroupToTorus_apply] using hg ρ
  have hpt : coxOpenPoint Φ hy = (coxOpenAction Φ g).base (coxOpenPoint Φ hx) := by
    rw [coxOpenAction_coxOpenPoint]; congr 1; exact hgx.symm
  rw [hpt, ← Scheme.Hom.comp_apply, coxOpenAction_comp_coxQuotientMap]

private noncomputable def coxChartEval (Φ : Fan i) (σ : Φ.cones) (x : Φ.Ray → ℂ)
    (hx : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) :
    AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) →ₐ[ℂ] ℂ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  exact AddMonoidAlgebra.lift ℂ ℂ (Φ.coxChartSubmonoid σ)
    { toFun := fun u ↦ ∏ ρ : Φ.Ray,
        if ρ.toCone ≤ σ then x ρ ^ ((Multiplicative.toAdd u).1 ρ).toNat
        else x ρ ^ ((Multiplicative.toAdd u).1 ρ)
      map_one' := by simp
      map_mul' := fun u v ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ρ _ ↦ ?_
        by_cases hρ : ρ.toCone ≤ σ
        · simp only [hρ, ↓reduceIte, toAdd_mul, AddSubmonoid.coe_add, Finsupp.coe_add,
            Pi.add_apply]
          rw [Int.toNat_add ((Φ.mem_coxChartSubmonoid_iff σ).mp (Multiplicative.toAdd u).2 ρ hρ)
            ((Φ.mem_coxChartSubmonoid_iff σ).mp (Multiplicative.toAdd v).2 ρ hρ), pow_add]
        · simp only [hρ, ↓reduceIte, toAdd_mul, AddSubmonoid.coe_add, Finsupp.coe_add,
            Pi.add_apply]
          exact zpow_add₀ (hx ρ hρ) _ _ }

private theorem coxChartEval_single (Φ : Fan i) [Fintype Φ.Ray] (σ : Φ.cones) (x : Φ.Ray → ℂ)
    (hx : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) (u : Φ.coxChartSubmonoid σ) (c : ℂ) :
    let _ := Classical.decPred fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ
    coxChartEval Φ σ x hx (AddMonoidAlgebra.single u c) =
      c * ∏ ρ : Φ.Ray, if ρ.toCone ≤ σ then x ρ ^ (u.1 ρ).toNat else x ρ ^ (u.1 ρ) := by
  classical
  have hsub : (Fintype.ofFinite Φ.Ray) = ‹Fintype Φ.Ray› := Subsingleton.elim _ _
  subst hsub; simp [coxChartEval]

private theorem coxChartEval_comp_toCoxChart (Φ : Fan i) (σ : Φ.cones) (x : Φ.Ray → ℂ)
    (hx : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) :
    (coxChartEval Φ σ x hx).comp (Φ.toCoxChartAlgHom ℂ σ) = MvPolynomial.aeval x := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  refine MvPolynomial.algHom_ext fun ν ↦ ?_
  rw [AlgHom.comp_apply, Φ.toCoxChartAlgHom_X, coxChartEval_single, MvPolynomial.aeval_X, one_mul,
    Finset.prod_eq_single ν]
  · simp only [Φ.coe_toCoxChartSubmonoid, Fan.coxDivisorHom_apply, Finsupp.single_eq_same]
    split_ifs <;> simp
  · intro ρ _ hρν
    simp only [Φ.coe_toCoxChartSubmonoid, Fan.coxDivisorHom_apply]
    rw [Finsupp.single_eq_of_ne hρν]; split_ifs <;> simp
  · intro hν; exact absurd (Finset.mem_univ ν) hν

private noncomputable def coxChartPoint (Φ : Fan i) (σ : Φ.cones) (x : Φ.Ray → ℂ)
    (hx : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) : coxChartScheme Φ σ :=
  ⟨RingHom.ker (coxChartEval Φ σ x hx).toRingHom, RingHom.ker_isPrime _⟩

private theorem range_faceAffineToricSchemeMap_of_eq (Φ : Fan i) {σ υ₁ υ₂ : PointedCone ℝ V}
    (h₁ : υ₁.IsFaceOf σ) (h₂ : υ₂.IsFaceOf σ) (heq : υ₁ = υ₂) :
    Set.range (faceAffineToricSchemeMap Φ.lattice h₁).base =
      Set.range (faceAffineToricSchemeMap Φ.lattice h₂).base := by
  subst heq; rfl

private theorem coxChartι_coxChartPoint (Φ : Fan i) (σ : Φ.cones) {x : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) (hxσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) :
    (coxChartι Φ σ).base (coxChartPoint Φ σ x hxσ) = coxOpenPoint Φ hx := by
  apply (coxOpenComplementOpen Φ).ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, coxChartι_ι, coxChartToAffine_def]
  apply PrimeSpectrum.ext; ext f
  change coxChartEval Φ σ x hxσ (Φ.toCoxChartAlgHom ℂ σ f) = 0 ↔ MvPolynomial.eval x f = 0
  simpa using congrArg (· = 0) (DFunLike.congr_fun (coxChartEval_comp_toCoxChart Φ σ x hxσ) f)

private theorem coxChartQuotientMap_coxChartPoint_eq_of_eq (Φ : Fan i) (σ : Φ.cones)
    {x y : Φ.Ray → ℂ} (hx : x ∉ coxIrrelevantLocus Φ) (hy : y ∉ coxIrrelevantLocus Φ)
    (hxσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0)
    (hyσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → y ρ ≠ 0)
    (hπ : (coxQuotientMap Φ).base (coxOpenPoint Φ hx) =
      (coxQuotientMap Φ).base (coxOpenPoint Φ hy)) :
    (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ x hxσ) =
      (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ y hyσ) := by
  apply (Φ.affineToricChartι σ).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, ← coxChartι_comp_coxQuotientMap, Scheme.Hom.comp_apply,
    coxChartι_coxChartPoint Φ σ hx hxσ, ← Scheme.Hom.comp_apply,
    ← coxChartι_comp_coxQuotientMap, Scheme.Hom.comp_apply,
    coxChartι_coxChartPoint Φ σ hy hyσ, hπ]

private theorem coxChartQuotientMap_coxChartPoint_eq_iff (Φ : Fan i) [Fintype Φ.Ray]
    (σ : Φ.cones) {x y : Φ.Ray → ℂ} (hxσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0)
    (hyσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → y ρ ≠ 0) :
    let _ := Classical.decPred fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ
    (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ x hxσ) =
        (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ y hyσ) ↔
      ∀ m : dualSemigroup Φ.lattice σ.1,
        (∏ ρ : Φ.Ray, if ρ.toCone ≤ σ then x ρ ^ (m.1 (Φ.rayGenerator ρ)).toNat
          else x ρ ^ m.1 (Φ.rayGenerator ρ)) =
        (∏ ρ : Φ.Ray, if ρ.toCone ≤ σ then y ρ ^ (m.1 (Φ.rayGenerator ρ)).toNat
          else y ρ ^ m.1 (Φ.rayGenerator ρ)) := by
  classical
  let φx := (coxChartEval Φ σ x hxσ).comp (affineToCoxChartAlgHom Φ σ)
  let φy := (coxChartEval Φ σ y hyσ).comp (affineToCoxChartAlgHom Φ σ)
  have hker :
      (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ x hxσ) =
        (coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ y hyσ) ↔
      RingHom.ker φx.toRingHom = RingHom.ker φy.toRingHom := by
    rw [coxChartQuotientMap_def]
    exact ⟨fun h ↦ congrArg PrimeSpectrum.asIdeal h, fun h ↦ PrimeSpectrum.ext h⟩
  rw [hker, algHom_ker_eq_iff]
  refine ⟨fun h m ↦ ?_, fun hall ↦ AlgHom.ext fun p ↦ ?_⟩
  · simpa [φx, φy, coxChartEval_single, Φ.coe_dualSemigroupToCoxChartHom,
      Φ.principalDivisorHom_apply] using
      DFunLike.congr_fun h (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))
  · induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m c =>
      obtain ⟨m', rfl⟩ := Multiplicative.ofAdd.surjective m
      simp only [φx, φy, AlgHom.comp_apply, affineToCoxChartAlgHom_single, coxChartEval_single,
        Φ.coe_dualSemigroupToCoxChartHom, Φ.principalDivisorHom_apply]
      rw [hall m']

/-- Chart-membership characterization for closed points under `coxQuotientMap Φ`:
`x` lies in the Cox chart `D(x̂_σ)` iff `coxQuotientMap Φ (coxOpenPoint Φ hx)` lies in the
affine toric chart `Φ.affineToricChartι σ`. -/
theorem coxQuotientMap_mem_range_chart_iff (Φ : Fan i) {x : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) (σ : Φ.cones) :
    (∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) ↔
      (coxQuotientMap Φ).base (coxOpenPoint Φ hx) ∈ Set.range (Φ.affineToricChartι σ).base := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  constructor
  · intro hxσ
    refine ⟨(coxChartQuotientMap Φ σ).base (coxChartPoint Φ σ x hxσ), ?_⟩
    rw [← coxChartι_coxChartPoint Φ σ hx hxσ, ← Scheme.Hom.comp_apply,
      ← coxChartι_comp_coxQuotientMap, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz⟩
    obtain ⟨τ, hxτ⟩ := (notMem_coxIrrelevantLocus_iff Φ x).mp hx
    have hπ : (Φ.affineToricChartι τ).base ((coxChartQuotientMap Φ τ).base
        (coxChartPoint Φ τ x hxτ)) = (Φ.affineToricChartι σ).base z := by
      rw [← Scheme.Hom.comp_apply, ← coxChartι_comp_coxQuotientMap, Scheme.Hom.comp_apply,
        coxChartι_coxChartPoint Φ τ hx hxτ, hz]
    obtain ⟨w, hw, -⟩ := (Φ.affineToricChartι_eq_affineToricChartι_iff _ _).mp hπ
    obtain ⟨m, hm, hface⟩ := (Φ.isToricCone τ.2).rational.exists_mem_dualSemigroup_inf_ker_eq
      Φ.lattice (Φ.inf_isFaceOf_left τ.2 σ.2)
    have hmem_range : (coxChartQuotientMap Φ τ).base (coxChartPoint Φ τ x hxτ) ∈
        Set.range (faceAffineToricSchemeMap Φ.lattice
          (PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice m).1 hm))).base := by
      rw [range_faceAffineToricSchemeMap_of_eq Φ _ (Φ.inf_isFaceOf_left τ.2 σ.2) hface,
        ← Φ.affineToricOverlapLeft_def τ σ]
      exact ⟨w, hw⟩
    rw [range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone τ.2).fg ⟨m, hm⟩,
      coxChartQuotientMap_def] at hmem_range
    change coxChartEval Φ τ x hxτ (affineToCoxChartAlgHom Φ τ
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (⟨m, hm⟩ : dualSemigroup Φ.lattice τ.1)) (1 : ℂ))) ≠ 0 at hmem_range
    have hprod_ne : (∏ ρ : Φ.Ray,
        if ρ.toCone ≤ τ then x ρ ^ (m (Φ.rayGenerator ρ)).toNat
        else x ρ ^ m (Φ.rayGenerator ρ)) ≠ 0 := by
      simpa [affineToCoxChartAlgHom_single, coxChartEval_single,
        Φ.coe_dualSemigroupToCoxChartHom, Φ.principalDivisorHom_apply] using hmem_range
    intro ρ hρσ
    by_cases hρτ : ρ.toCone ≤ τ
    · have hfac_ne := (Finset.prod_ne_zero_iff.mp hprod_ne) ρ (Finset.mem_univ ρ)
      simp only [hρτ, ↓reduceIte] at hfac_ne
      have hm_nonneg : 0 ≤ m (Φ.rayGenerator ρ) :=
        (Φ.mem_dualSemigroup_iff_rayGenerator τ m).mp hm ρ hρτ
      have hm_ne : m (Φ.rayGenerator ρ) ≠ 0 := fun hm0 ↦ hρσ <| by
        have hker : i (Φ.rayGenerator ρ) ∈
            PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter m)) := by
          change Φ.lattice.realCharacter m (i (Φ.rayGenerator ρ)) = 0
          rw [Φ.lattice.realCharacter_apply, hm0, Int.cast_zero]
        have hmem_inf : i (Φ.rayGenerator ρ) ∈ τ.1 ⊓ σ.1 :=
          hface ▸ ⟨Φ.rayGenerator_mem_of_le hρτ, hker⟩
        change ρ.toCone.1 ≤ σ.1
        rw [Φ.toCone_eq_hull_rayGenerator ρ]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem_inf.2)
      have hpos : 0 < (m (Φ.rayGenerator ρ)).toNat := by omega
      intro hx0; rw [hx0, zero_pow hpos.ne'] at hfac_ne; exact hfac_ne rfl
    · exact hxτ ρ hρτ

/-- Closed-point Cox orbit characterization on the dense torus `x, y ∈ (ℂˣ)^{Φ(1)}`. -/
theorem coxQuotientMap_coxOpenPoint_eq_iff_orbit_of_forall_ne_zero (Φ : Fan i) {x y : Φ.Ray → ℂ}
    (hx : x ∉ coxIrrelevantLocus Φ) (hy : y ∉ coxIrrelevantLocus Φ)
    (hx0 : ∀ ρ : Φ.Ray, x ρ ≠ 0) (hy0 : ∀ ρ : Φ.Ray, y ρ ≠ 0) :
    (coxQuotientMap Φ).base (coxOpenPoint Φ hx) = (coxQuotientMap Φ).base (coxOpenPoint Φ hy) ↔
      ∃ g : CoxGroupPoints Φ,
        ∀ ρ : Φ.Ray, (g.evalClass (Φ.coxRayWeight ρ) : ℂ) * x ρ = y ρ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  refine ⟨fun hπ ↦ ?_, coxQuotientMap_coxOpenPoint_eq_of_orbit Φ hx hy⟩
  obtain ⟨σ₁, -⟩ := (notMem_coxIrrelevantLocus_iff Φ x).mp hx
  let σ₀ : Φ.cones := ⟨⊥, Φ.bot_mem σ₁.2⟩
  have hxσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ₀ → x ρ ≠ 0 := fun ρ _ ↦ hx0 ρ
  have hyσ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ₀ → y ρ ≠ 0 := fun ρ _ ↦ hy0 ρ
  have hall := (coxChartQuotientMap_coxChartPoint_eq_iff Φ σ₀ hxσ hyσ).mp
    (coxChartQuotientMap_coxChartPoint_eq_of_eq Φ σ₀ hx hy hxσ hyσ hπ)
  let t : Φ.Ray → ℂˣ := fun ρ ↦ Units.mk0 (y ρ / x ρ) (div_ne_zero (hy0 ρ) (hx0 ρ))
  have ht_mem : t ∈ Set.range (coxGroupToTorus Φ) := by
    rw [mem_range_coxGroupToTorus_iff]
    intro m
    have hnotle : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ₀ := fun ρ hρ ↦
      Fan.Ray.toCone_ne_bot Φ ρ (le_bot_iff.mp (Subtype.coe_le_coe.mpr hρ))
    have hmeq := hall ⟨m, (Φ.mem_dualSemigroup_iff_rayGenerator σ₀ m).mpr fun ρ hρ ↦
      (hnotle ρ hρ).elim⟩
    simp only [hnotle, ↓reduceIte] at hmeq
    ext; push_cast
    have hprodx : (∏ ρ : Φ.Ray, x ρ ^ m (Φ.rayGenerator ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ _ ↦ zpow_ne_zero _ (hx0 ρ)
    calc (∏ ρ : Φ.Ray, (t ρ : ℂ) ^ m (Φ.rayGenerator ρ))
      _ = (∏ ρ : Φ.Ray, y ρ ^ m (Φ.rayGenerator ρ)) /
            (∏ ρ : Φ.Ray, x ρ ^ m (Φ.rayGenerator ρ)) := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun ρ _ ↦ div_zpow _ _ _
      _ = 1 := by rw [← hmeq, div_self hprodx]
  obtain ⟨g, hg⟩ := ht_mem
  refine ⟨g, fun ρ ↦ ?_⟩
  have hρ : (g.evalClass (Φ.coxRayWeight ρ) : ℂ) = y ρ / x ρ := by
    simpa [coxGroupToTorus_apply, t] using congrArg (fun f : Φ.Ray → ℂˣ ↦ (f ρ : ℂ)) hg
  rw [hρ, div_mul_cancel₀ _ (hx0 ρ)]

/-- For a simplicial fan `Φ`, two closed points of `coxOpenComplement Φ` have the same image under
`coxQuotientMap Φ` iff they lie in the same `CoxGroupPoints Φ`-orbit (geometric quotient property
for simplicial fans). -/
theorem coxQuotientMap_coxOpenPoint_eq_iff_orbit {Φ : Fan i} (hsim : Φ.IsSimplicial)
    {x y : Φ.Ray → ℂ} (hx : x ∉ coxIrrelevantLocus Φ) (hy : y ∉ coxIrrelevantLocus Φ) :
    (coxQuotientMap Φ).base (coxOpenPoint Φ hx) = (coxQuotientMap Φ).base (coxOpenPoint Φ hy) ↔
      ∃ g : CoxGroupPoints Φ,
        ∀ ρ : Φ.Ray, (g.evalClass (Φ.coxRayWeight ρ) : ℂ) * x ρ = y ρ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  refine ⟨fun hπ ↦ ?_, coxQuotientMap_coxOpenPoint_eq_of_orbit Φ hx hy⟩
  have hchart_iff (σ : Φ.cones) :
      (∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → x ρ ≠ 0) ↔ (∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → y ρ ≠ 0) := by
    rw [coxQuotientMap_mem_range_chart_iff Φ hx σ, hπ, ← coxQuotientMap_mem_range_chart_iff Φ hy σ]
  obtain ⟨σ, hxσ⟩ := (notMem_coxIrrelevantLocus_iff Φ x).mp hx
  obtain ⟨τ, -, hτ_rays⟩ := Φ.exists_cone_rays_eq
    (Fan.isSimplicial_iff.mp hsim σ.1 σ.2).isSimplicial
    (S := {ρ : Φ.Ray | x ρ = 0}) fun ρ hρ ↦ by_contra fun hnot ↦ hxσ ρ hnot hρ
  have hxτ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ τ → x ρ ≠ 0 := fun ρ hρ hx0 ↦ hρ ((hτ_rays ρ).mpr hx0)
  have hyτ : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ τ → y ρ ≠ 0 := (hchart_iff τ).mp hxτ
  obtain ⟨τ', -, hτ'_rays⟩ := Φ.exists_cone_rays_eq
    (Fan.isSimplicial_iff.mp hsim τ.1 τ.2).isSimplicial
    (S := {ρ : Φ.Ray | y ρ = 0}) fun ρ hρ ↦ by_contra fun hnot ↦ hyτ ρ hnot hρ
  have hxτ' : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ τ' → x ρ ≠ 0 :=
    (hchart_iff τ').mpr fun ρ hρ hy0 ↦ hρ ((hτ'_rays ρ).mpr hy0)
  have hzero_y : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → y ρ = 0 := fun ρ hρ ↦
    (hτ'_rays ρ).mp (by_contra fun hnot ↦ hxτ' ρ hnot ((hτ_rays ρ).mp hρ))
  have hall := (coxChartQuotientMap_coxChartPoint_eq_iff Φ τ hxτ hyτ).mp
    (coxChartQuotientMap_coxChartPoint_eq_of_eq Φ τ hx hy hxτ hyτ hπ)
  let I := {ρ : Φ.Ray // ρ.toCone ≤ τ}
  let J := {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ}
  let t₀ : J → ℂˣ := fun ρ ↦ Units.mk0 (y ρ.1 / x ρ.1) (div_ne_zero (hyτ ρ.1 ρ.2) (hxτ ρ.1 ρ.2))
  let ψ : (N →+ ℤ) →+ (I → ℤ) :=
    { toFun := fun m ρ ↦ m (Φ.rayGenerator ρ.1)
      map_zero' := by ext ρ; simp
      map_add' := fun _ _ ↦ by ext ρ; simp }
  let φ : (N →+ ℤ) →+ Additive ℂˣ :=
    { toFun := fun m ↦ Additive.ofMul (∏ ρ : J, t₀ ρ ^ m (Φ.rayGenerator ρ.1))⁻¹
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        rw [← ofMul_mul, ← mul_inv, ← Finset.prod_mul_distrib]
        congr 2; exact Finset.prod_congr rfl fun ρ _ ↦ by rw [AddMonoidHom.add_apply, zpow_add] }
  have hker_le : ψ.ker ≤ φ.ker := fun m hm ↦ by
    have hm_zero : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → m (Φ.rayGenerator ρ) = 0 := fun ρ hρ ↦
      congrFun hm ⟨ρ, hρ⟩
    have hmeq := hall ⟨m, (Φ.mem_dualSemigroup_iff_rayGenerator τ m).mpr fun ρ hρ ↦ by
      rw [hm_zero ρ hρ]⟩
    have hsplit (z : Φ.Ray → ℂ) :
        (∏ ρ : Φ.Ray, if ρ.toCone ≤ τ then z ρ ^ (m (Φ.rayGenerator ρ)).toNat
          else z ρ ^ m (Φ.rayGenerator ρ)) = ∏ ρ : J, z ρ.1 ^ m (Φ.rayGenerator ρ.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ)]
      have h1 : (∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ),
          if ρ.toCone ≤ τ then z ρ ^ (m (Φ.rayGenerator ρ)).toNat
          else z ρ ^ m (Φ.rayGenerator ρ)) = 1 :=
        Finset.prod_eq_one fun ρ hρ ↦ by
          have hle := (Finset.mem_filter.mp hρ).2; simp [hle, hm_zero ρ hle]
      rw [h1, one_mul, Finset.prod_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ τ))
        (p := fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ τ) (fun ρ ↦ by simp)]
      exact Finset.prod_congr rfl fun ρ _ ↦ by simp [ρ.2]
    rw [hsplit x, hsplit y] at hmeq
    have hprodx : (∏ ρ : J, x ρ.1 ^ m (Φ.rayGenerator ρ.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ _ ↦ zpow_ne_zero _ (hxτ ρ.1 ρ.2)
    have hprod_one : (∏ ρ : J, t₀ ρ ^ m (Φ.rayGenerator ρ.1)) = 1 := by
      ext; push_cast
      calc (∏ ρ : J, (t₀ ρ : ℂ) ^ m (Φ.rayGenerator ρ.1))
        _ = (∏ ρ : J, y ρ.1 ^ m (Φ.rayGenerator ρ.1)) /
              (∏ ρ : J, x ρ.1 ^ m (Φ.rayGenerator ρ.1)) := by
            rw [← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun ρ _ ↦ div_zpow _ _ _
        _ = 1 := by rw [← hmeq, div_self hprodx]
    change Additive.ofMul (∏ ρ : J, t₀ ρ ^ m (Φ.rayGenerator ρ.1))⁻¹ = 0
    rw [hprod_one, inv_one, ofMul_one]
  let φBar : ψ.range →+ Additive ℂˣ :=
    { toFun := fun v ↦ φ v.2.choose
      map_zero' := hker_le (0 : ψ.range).2.choose_spec
      map_add' := fun v₁ v₂ ↦ by
        have hsub : (v₁ + v₂).2.choose - (v₁.2.choose + v₂.2.choose) ∈ ψ.ker := by
          change ψ _ = 0
          rw [map_sub, map_add, v₁.2.choose_spec, v₂.2.choose_spec, (v₁ + v₂).2.choose_spec,
            AddSubgroup.coe_add, sub_self]
        have hφ0 : φ ((v₁ + v₂).2.choose - (v₁.2.choose + v₂.2.choose)) = 0 := hker_le hsub
        rwa [map_sub, map_add, sub_eq_zero] at hφ0 }
  obtain ⟨H, hH⟩ := baer_additive_complexUnits_local.extension_property_addMonoidHom
    ψ.range.subtype Subtype.val_injective φBar
  let s : I → ℂˣ := fun ρ ↦ Additive.toMul (H (Pi.single ρ (1 : ℤ)))
  let t : Φ.Ray → ℂˣ := fun ρ ↦ if h : ρ.toCone ≤ τ then s ⟨ρ, h⟩ else t₀ ⟨ρ, h⟩
  have ht_mem : t ∈ Set.range (coxGroupToTorus Φ) := by
    rw [mem_range_coxGroupToTorus_iff]
    intro m
    have hψ_sum : ψ m = ∑ ρ : I, m (Φ.rayGenerator ρ.1) • Pi.single ρ (1 : ℤ) := by
      ext ρ; simp [ψ, Finset.sum_apply, Pi.single_apply]
    have hH_ψ : H (ψ m) = φ m := by
      have h1 := DFunLike.congr_fun hH ⟨ψ m, ⟨m, rfl⟩⟩
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at h1; rw [h1]
      have h0 : φ ((⟨ψ m, ⟨m, rfl⟩⟩ : ψ.range).2.choose - m) = 0 := hker_le (by
        change ψ _ = 0; rw [map_sub, (⟨ψ m, ⟨m, rfl⟩⟩ : ψ.range).2.choose_spec, sub_self])
      rwa [map_sub, sub_eq_zero] at h0
    have hH_prod : H (ψ m) = Additive.ofMul (∏ ρ : I, s ρ ^ m (Φ.rayGenerator ρ.1)) := by
      rw [hψ_sum, map_sum, ofMul_prod]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul]; simp [s]
    have hinv : (∏ ρ : I, s ρ ^ m (Φ.rayGenerator ρ.1)) =
        (∏ ρ : J, t₀ ρ ^ m (Φ.rayGenerator ρ.1))⁻¹ :=
      Additive.ofMul.injective (hH_prod.symm.trans hH_ψ)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ)]
    have hL : (∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ),
        t ρ ^ m (Φ.rayGenerator ρ)) = ∏ ρ : I, s ρ ^ m (Φ.rayGenerator ρ.1) := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ))
        (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ) (fun ρ ↦ by simp)]
      exact Finset.prod_congr rfl fun ρ _ ↦ by simp [t, ρ.2]
    have hR : (∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ τ),
        t ρ ^ m (Φ.rayGenerator ρ)) = ∏ ρ : J, t₀ ρ ^ m (Φ.rayGenerator ρ.1) := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ τ))
        (p := fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ τ) (fun ρ ↦ by simp)]
      exact Finset.prod_congr rfl fun ρ _ ↦ by simp [t, ρ.2]
    rw [hL, hR, hinv, inv_mul_cancel]
  obtain ⟨g, hg⟩ := ht_mem
  refine ⟨g, fun ρ ↦ ?_⟩
  have hρ : (g.evalClass (Φ.coxRayWeight ρ) : ℂ) = (t ρ : ℂ) := by
    simpa [coxGroupToTorus_apply] using congrArg (fun f : Φ.Ray → ℂˣ ↦ (f ρ : ℂ)) hg
  rw [hρ]
  by_cases hle : ρ.toCone ≤ τ
  · rw [(hτ_rays ρ).mp hle, hzero_y ρ hle, mul_zero]
  · simp only [t, hle, ↓reduceDIte, t₀, Units.val_mk0]; exact div_mul_cancel₀ _ (hxτ ρ hle)

/-- The 1D torus fan `{⊥}` in `ℝ¹`, showing that `Φ.HasSpanningRays` cannot be omitted for
surjectivity of the Cox quotient map. -/
noncomputable def oneDimTorusFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 1)) :=
  Fan.ofCone (isIntegralLattice_intCast 1) (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1)))

theorem oneDimTorusFan_def :
    oneDimTorusFan = Fan.ofCone (isIntegralLattice_intCast 1)
      (isToricCone_bot ((Int.castAddHom ℝ).compLeft (Fin 1))) := (rfl)

private theorem isEmpty_oneDimTorusFan_ray : IsEmpty oneDimTorusFan.Ray :=
  ⟨fun ρ ↦ Fan.Ray.toCone_ne_bot oneDimTorusFan ρ
    (le_bot_iff.mp ((Fan.mem_ofCone_cones _ _).mp ρ.toCone.2).le)⟩

/-- `oneDimTorusFan` fails `HasSpanningRays`. -/
theorem not_hasSpanningRays_oneDimTorusFan : ¬ oneDimTorusFan.HasSpanningRays := by
  intro hspan; rw [Fan.hasSpanningRays_def] at hspan
  have hempty : Set.range (((Int.castAddHom ℝ).compLeft (Fin 1)) ∘ oneDimTorusFan.rayGenerator) =
      ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨ρ, _⟩ ↦ isEmpty_oneDimTorusFan_ray.false ρ
  rw [hempty, Submodule.span_empty] at hspan
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) := by rw [hspan]; trivial
  have h0 : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by simpa using h1
  have h0' := congrFun h0 0
  norm_num at h0'

/-- Sharpness counterexample for Cox quotient surjectivity: without `Φ.HasSpanningRays`,
`coxQuotientMap` need not be surjective (`coxOpenComplement oneDimTorusFan` has a single point
whereas `oneDimTorusFan.algebraicRealization ≅ ℂˣ` has infinitely many closed points). -/
theorem not_surjective_coxQuotientMap_oneDimTorusFan :
    ¬ Function.Surjective (coxQuotientMap oneDimTorusFan).base := by
  have _ : IsEmpty oneDimTorusFan.Ray := isEmpty_oneDimTorusFan_ray
  have hsub : Subsingleton (coxOpenComplement oneDimTorusFan) := by
    let e := MvPolynomial.isEmptyAlgEquiv ℂ oneDimTorusFan.Ray
    have haff : Subsingleton (coxAffineSpace oneDimTorusFan) :=
      ⟨fun p q ↦ PrimeSpectrum.ext (Ideal.ext fun f ↦ by
        have hiff (r : PrimeSpectrum (MvPolynomial oneDimTorusFan.Ray ℂ)) :
            f ∈ r.asIdeal ↔ e f = 0 := by
          have hmap : Ideal.map e.toRingHom r.asIdeal = ⊥ :=
            (Ideal.eq_bot_or_top _).resolve_right (Ideal.map_isPrime_of_equiv e.toRingEquiv).ne_top
          rw [← Ideal.mem_bot (R := ℂ), ← hmap]
          refine ⟨fun h ↦ Ideal.mem_map_of_mem _ h, fun h ↦ ?_⟩
          have h' := Ideal.mem_map_of_mem (f := e.symm.toRingHom) h
          rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
            RingHom.ext e.symm_apply_apply, Ideal.map_id] at h'
          simpa using h'
        rw [hiff p, hiff q])⟩
    exact ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  let σ₀ : oneDimTorusFan.cones :=
    ⟨⊥, (Fan.mem_ofCone_cones _ _).mpr (PointedCone.IsFaceOf.refl _)⟩
  let mkChar (c : ℂˣ) : affineCoordinateRing oneDimTorusFan.lattice σ₀.1 →ₐ[ℂ] ℂ :=
    MonoidAlgebra.lift ℂ ℂ (Multiplicative (dualSemigroup oneDimTorusFan.lattice σ₀.1))
      { toFun := fun m ↦ (c : ℂ) ^ ((Multiplicative.toAdd m).1 (fun _ ↦ 1))
        map_one' := by simp
        map_mul' := fun m₁ m₂ ↦ by
          simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply]
          exact zpow_add₀ c.ne_zero _ _ }
  let φ₁ := mkChar 1
  let φ₂ := mkChar (Units.mk0 (2 : ℂ) two_ne_zero)
  have hne_char : φ₁ ≠ φ₂ := fun heq ↦ by
    let m₀ : (Fin 1 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 1)).toAddMonoidHom
    have hm₀ : m₀ ∈ dualSemigroup oneDimTorusFan.lattice σ₀.1 :=
      (mem_dualSemigroup _ _).mpr fun v hv ↦ by
        have hv0 : v = 0 := by simpa [σ₀] using hv
        rw [hv0]; simp
    have h := DFunLike.congr_fun heq
      (MonoidAlgebra.single (Multiplicative.ofAdd (⟨m₀, hm₀⟩ :
        dualSemigroup oneDimTorusFan.lattice σ₀.1)) (1 : ℂ))
    simp [φ₁, φ₂, mkChar, m₀] at h
  let p₁ : oneDimTorusFan.affineToricChart σ₀ := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  let p₂ : oneDimTorusFan.affineToricChart σ₀ := ⟨RingHom.ker φ₂.toRingHom, RingHom.ker_isPrime _⟩
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj ((oneDimTorusFan.affineToricChartι σ₀).base p₁)
  obtain ⟨b, hb⟩ := hsurj ((oneDimTorusFan.affineToricChartι σ₀).base p₂)
  rw [Subsingleton.elim a b] at ha
  exact hne_char ((algHom_ker_eq_iff φ₁ φ₂).mp (congrArg PrimeSpectrum.asIdeal
    ((oneDimTorusFan.affineToricChartι σ₀).isOpenEmbedding.injective (ha.symm.trans hb))))

end CoxClosedPoints

/-! ### 2. Primitive Relations for Complete Simplicial Fans -/

section PrimitiveRelations

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Sum of primitive ray generators over a finite ray collection `C : Finset Φ.Ray`. -/
noncomputable def sumRayGenerators (Φ : Fan i) (C : Finset Φ.Ray) : N :=
  ∑ ρ ∈ C, Φ.rayGenerator ρ

theorem sumRayGenerators_def (Φ : Fan i) (C : Finset Φ.Ray) :
    sumRayGenerators Φ C = ∑ ρ ∈ C, Φ.rayGenerator ρ := (rfl)

/-- The unique least cone in a complete fan `Φ` containing a vector `v : V`. -/
noncomputable def leastConeOfPoint (Φ : Fan i) (hΦ : Φ.IsComplete) (v : V) : Φ.cones := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let S : Finset Φ.cones := Finset.univ.filter fun σ : Φ.cones ↦ v ∈ σ.1
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ, hv⟩ := Φ.isComplete_iff.mp hΦ v
    exact ⟨⟨σ, hσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  exact S.inf' hne id

/-- Every point `v` lies in its `leastConeOfPoint`. -/
theorem mem_leastConeOfPoint (Φ : Fan i) (hΦ : Φ.IsComplete) (v : V) :
    v ∈ (leastConeOfPoint Φ hΦ v).1 := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  let S : Finset Φ.cones := Finset.univ.filter fun σ : Φ.cones ↦ v ∈ σ.1
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ, hv⟩ := Φ.isComplete_iff.mp hΦ v
    exact ⟨⟨σ, hσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  change v ∈ (S.inf' hne id).1
  refine Finset.inf'_induction (p := fun σ : Φ.cones ↦ v ∈ σ.1) hne (f := id)
    (fun _ hσ _ hτ ↦ by rw [Φ.coe_inf]; exact ⟨hσ, hτ⟩)
    (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)

/-- Minimality of `leastConeOfPoint`: `leastConeOfPoint Φ hΦ v ≤ σ ↔ v ∈ σ.1`. -/
theorem leastConeOfPoint_le_iff (Φ : Fan i) (hΦ : Φ.IsComplete) (v : V) (σ : Φ.cones) :
    leastConeOfPoint Φ hΦ v ≤ σ ↔ v ∈ σ.1 := by
  classical
  let _ := Fintype.ofFinite Φ.cones
  refine ⟨fun hle ↦ hle (mem_leastConeOfPoint Φ hΦ v), fun hv ↦ ?_⟩
  exact Finset.inf'_le (s := Finset.univ.filter fun τ : Φ.cones ↦ v ∈ τ.1) (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

/-- `leastConeOfPoint Φ hΦ v` is the unique least element of `{σ : Φ.cones | v ∈ σ.1}`. -/
theorem isLeast_leastConeOfPoint (Φ : Fan i) (hΦ : Φ.IsComplete) (v : V) :
    IsLeast {σ : Φ.cones | v ∈ σ.1} (leastConeOfPoint Φ hΦ v) :=
  ⟨mem_leastConeOfPoint Φ hΦ v, fun σ hv ↦ (leastConeOfPoint_le_iff Φ hΦ v σ).mpr hv⟩

private def toPolyhedralFan (Φ : Fan i) : Convex.PolyhedralFan V where
  cones := Φ.cones
  finite_cones := Φ.finite_cones
  isFG _ hσ := (Φ.isToricCone hσ).fg
  salient _ hσ := (Φ.isToricCone hσ).salient
  mem_of_isFaceOf := Φ.mem_of_isFaceOf
  inf_isFaceOf_left := Φ.inf_isFaceOf_left

/-- On a normed ambient space, `v` belongs to the relative interior of `leastConeOfPoint Φ hΦ v`. -/
theorem mem_intrinsicInterior_leastConeOfPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {iE : N →+ E} (Φ : Fan iE) (hΦ : Φ.IsComplete) (v : E) :
    v ∈ intrinsicInterior ℝ ((leastConeOfPoint Φ hΦ v).1 : Set E) := by
  have _ : FiniteDimensional ℝ E := Φ.lattice.finiteDimensional
  let Δ := toPolyhedralFan Φ
  have hv_supp : v ∈ Δ.support := by
    obtain ⟨σ, hσ, hv⟩ := Φ.isComplete_iff.mp hΦ v; exact Δ.mem_support.mpr ⟨σ, hσ, hv⟩
  have hcar_eq : Δ.carrier v = (leastConeOfPoint Φ hΦ v).1 := le_antisymm
    ((Δ.carrier_le_iff hv_supp (leastConeOfPoint Φ hΦ v).2).mpr (mem_leastConeOfPoint Φ hΦ v))
    ((leastConeOfPoint_le_iff Φ hΦ v
      ⟨Δ.carrier v, Δ.carrier_mem_cones_of_mem_support hv_supp⟩).mpr (Δ.mem_carrier hv_supp))
  rw [← hcar_eq]; exact Δ.mem_intrinsicInterior_carrier hv_supp

/-- Uniqueness of the cone containing `v` in its relative interior: if `v ∈ intrinsicInterior σ`,
then `σ = leastConeOfPoint Φ hΦ v`. -/
theorem eq_leastConeOfPoint_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {iE : N →+ E} (Φ : Fan iE) (hΦ : Φ.IsComplete) {v : E} {σ : Φ.cones}
    (hv : v ∈ intrinsicInterior ℝ (σ.1 : Set E)) : σ = leastConeOfPoint Φ hΦ v := by
  have _ : FiniteDimensional ℝ E := Φ.lattice.finiteDimensional
  exact Subtype.ext ((toPolyhedralFan Φ).eq_of_mem_intrinsicInterior σ.2
    (leastConeOfPoint Φ hΦ v).2 hv (mem_intrinsicInterior_leastConeOfPoint Φ hΦ v))

private noncomputable def simplicialConeMult (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) : ℕ :=
  coneMultiplicity Φ.lattice
    (Fan.isSimplicial_iff.mp hsim _ (leastConeOfPoint Φ hΦ (i u)).2).toIsToricCone

private noncomputable def simplicialConeIntCoeff (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) (ρ : Φ.Ray) : ℤ := by
  classical
  let σ := leastConeOfPoint Φ hΦ (i u)
  let hσ : IsSimplicialCone i σ.1 := Fan.isSimplicial_iff.mp hsim σ.1 σ.2
  have hu_mem : u ∈ coneSublattice i σ.1 :=
    mem_coneSublattice.mpr (Submodule.subset_span (mem_leastConeOfPoint Φ hΦ (i u)))
  have hmu := hσ.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice u hu_mem
  exact if hρ : ρ.toCone ≤ σ then
    (hσ.rayBasis Φ.lattice).repr ⟨coneMultiplicity Φ.lattice hσ.toIsToricCone • u, hmu⟩
      (Φ.rayEquiv σ ⟨ρ, hρ⟩)
  else 0

/-- In a complete simplicial fan `Φ`, the unique nonnegative rational coefficient tuple
`b : Φ.Ray → ℚ` supported on the rays of `σ := leastConeOfPoint Φ hΦ (i u)` representing `u`. -/
noncomputable def simplicialConeRatCoeff (Φ : Fan i) (hΦ : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (u : N) (ρ : Φ.Ray) : ℚ :=
  (simplicialConeIntCoeff Φ hΦ hsim u ρ : ℚ) / (simplicialConeMult Φ hΦ hsim u : ℚ)

theorem simplicialConeRatCoeff_eq_zero_of_not_le (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) {ρ : Φ.Ray}
    (hρ : ¬ ρ.toCone ≤ leastConeOfPoint Φ hΦ (i u)) :
    simplicialConeRatCoeff Φ hΦ hsim u ρ = 0 := by
  classical
  simp [simplicialConeRatCoeff, simplicialConeIntCoeff, hρ]

private theorem sum_toricRay_eq_sum_ray (Φ : Fan i) [Fintype Φ.Ray] {σ : Φ.cones}
    [Fintype (ToricRay σ.1)] {M : Type*} [AddCommMonoid M] (f : Φ.Ray → M)
    (hf : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → f ρ = 0) :
    ∑ r : ToricRay σ.1, f (Fan.Ray.ofToricRay Φ σ r) = ∑ ρ : Φ.Ray, f ρ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
  have h2 : (∑ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ σ), f ρ) = 0 :=
    Finset.sum_eq_zero fun ρ hρ ↦ hf ρ (Finset.mem_filter.mp hρ).2
  rw [h2, add_zero, Finset.sum_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ))
    (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ) (fun ρ ↦ by simp)]
  refine Fintype.sum_equiv (Φ.rayEquiv σ).symm _ _ fun r ↦ ?_
  simp [Φ.rayEquiv_symm_apply]

private theorem simplicialConeIntCoeff_sum (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) :
    simplicialConeMult Φ hΦ hsim u • u =
      ∑ ρ : Φ.Ray, simplicialConeIntCoeff Φ hΦ hsim u ρ • Φ.rayGenerator ρ := by
  classical
  let σ := leastConeOfPoint Φ hΦ (i u)
  let hσ : IsSimplicialCone i σ.1 := Fan.isSimplicial_iff.mp hsim σ.1 σ.2
  have _ : Finite (ToricRay σ.1) := ToricRay.finite_of_fg hσ.toIsToricCone.fg
  let _ : Fintype (ToricRay σ.1) := Fintype.ofFinite _
  have hu_mem : u ∈ coneSublattice i σ.1 :=
    mem_coneSublattice.mpr (Submodule.subset_span (mem_leastConeOfPoint Φ hΦ (i u)))
  have hmu := hσ.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice u hu_mem
  have hcoe : simplicialConeMult Φ hΦ hsim u • u = ∑ r : ToricRay σ.1,
      (hσ.rayBasis Φ.lattice).repr ⟨simplicialConeMult Φ hΦ hsim u • u, hmu⟩ r •
        (hσ.rayBasis Φ.lattice r : N) := by
    have h := congrArg (raySublattice Φ.lattice hσ.toIsToricCone).subtype
      ((hσ.rayBasis Φ.lattice).sum_repr ⟨simplicialConeMult Φ hΦ hsim u • u, hmu⟩).symm
    simpa only [AddSubgroup.coe_subtype, map_sum, map_zsmul] using h
  refine hcoe.trans (Eq.trans ?_ (sum_toricRay_eq_sum_ray Φ (σ := σ)
    (fun ρ ↦ simplicialConeIntCoeff Φ hΦ hsim u ρ • Φ.rayGenerator ρ)
    fun ρ hρ ↦ by simp [simplicialConeIntCoeff, σ, hρ]))
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_le : (Fan.Ray.ofToricRay Φ σ r).toCone ≤ σ := Fan.Ray.toCone_ofToricRay_le Φ σ r
  have hr_eq : Φ.rayEquiv σ ⟨Fan.Ray.ofToricRay Φ σ r, hr_le⟩ = r := by
    rw [← Φ.rayEquiv_symm_apply σ r]; exact (Φ.rayEquiv σ).apply_symm_apply r
  rw [hσ.coe_rayBasis_apply, ← Φ.rayGenerator_ofToricRay σ r]
  simp only [simplicialConeIntCoeff, σ, hr_le, ↓reduceDIte, hr_eq]; rfl

/-- Rational linear combination identity `(1 : ℚ) ⊗ₜ u = ∑_ρ b_ρ • ((1 : ℚ) ⊗ₜ u_ρ)` for
`simplicialConeRatCoeff`. -/
theorem simplicialConeRatCoeff_sum_tmul (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) :
    (1 : ℚ) ⊗ₜ[ℤ] u =
      ∑ ρ : Φ.Ray, simplicialConeRatCoeff Φ hΦ hsim u ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) := by
  have hm_ne : (simplicialConeMult Φ hΦ hsim u : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      ((Fan.isSimplicial_iff.mp hsim _ (leastConeOfPoint Φ hΦ (i u)).2).coneMultiplicity_pos
        Φ.lattice).ne'
  have htmul := congrArg (fun n : N ↦ (1 : ℚ) ⊗ₜ[ℤ] n) (simplicialConeIntCoeff_sum Φ hΦ hsim u)
  rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
    Int.cast_natCast, TensorProduct.tmul_sum] at htmul
  refine smul_right_injective (ℚ ⊗[ℤ] N) hm_ne (htmul.trans ?_)
  dsimp only
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, simplicialConeRatCoeff,
    mul_div_cancel₀ _ hm_ne]

/-- Real linear combination identity `i u = ∑_ρ (b_ρ : ℝ) • i (u_ρ)` in `V`. -/
theorem simplicialConeRatCoeff_sum_real (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) :
    i u = ∑ ρ : Φ.Ray, (simplicialConeRatCoeff Φ hΦ hsim u ρ : ℝ) • i (Φ.rayGenerator ρ) := by
  have hm_ne : (simplicialConeMult Φ hΦ hsim u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      ((Fan.isSimplicial_iff.mp hsim _ (leastConeOfPoint Φ hΦ (i u)).2).coneMultiplicity_pos
        Φ.lattice).ne'
  have hV := congrArg i (simplicialConeIntCoeff_sum Φ hΦ hsim u)
  rw [map_nsmul, map_sum, ← Nat.cast_smul_eq_nsmul ℝ] at hV
  refine smul_right_injective V hm_ne (hV.trans ?_)
  dsimp only
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, simplicialConeRatCoeff, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast, mul_div_cancel₀ _ hm_ne]

/-- Every coordinate of `simplicialConeRatCoeff` is nonnegative. -/
theorem simplicialConeRatCoeff_nonneg (Φ : Fan i) (hΦ : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (u : N) (ρ : Φ.Ray) : 0 ≤ simplicialConeRatCoeff Φ hΦ hsim u ρ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  let σ := leastConeOfPoint Φ hΦ (i u)
  let hσ : IsSimplicialCone i σ.1 := Fan.isSimplicial_iff.mp hsim σ.1 σ.2
  have _ : Finite (ToricRay σ.1) := ToricRay.finite_of_fg hσ.toIsToricCone.fg
  let _ : Fintype (ToricRay σ.1) := Fintype.ofFinite _
  by_cases hρ : ρ.toCone ≤ σ
  · have hu_hull : i u ∈ PointedCone.hull ℝ
        (Set.range (fun r : ToricRay σ.1 ↦
          i (primitiveGenerator Φ.lattice hσ.toIsToricCone r))) := by
      rw [show Set.range (fun r : ToricRay σ.1 ↦
          i (primitiveGenerator Φ.lattice hσ.toIsToricCone r)) =
          i '' Set.range (primitiveGenerator Φ.lattice hσ.toIsToricCone) by ext v; simp,
        hσ.toIsToricCone.hull_primitiveGenerator Φ.lattice]
      exact mem_leastConeOfPoint Φ hΦ (i u)
    rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] at hu_hull
    obtain ⟨c, hc⟩ := hu_hull
    have hsum_b : ∑ r : ToricRay σ.1,
        (simplicialConeRatCoeff Φ hΦ hsim u (Fan.Ray.ofToricRay Φ σ r) : ℝ) •
          i (primitiveGenerator Φ.lattice hσ.toIsToricCone r) = i u := by
      rw [simplicialConeRatCoeff_sum_real Φ hΦ hsim u,
        ← sum_toricRay_eq_sum_ray Φ (σ := σ)
          (fun ν ↦ (simplicialConeRatCoeff Φ hΦ hsim u ν : ℝ) • i (Φ.rayGenerator ν))
          fun ν hν ↦ by rw [simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim u hν]; simp]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Φ.rayGenerator_ofToricRay σ r]
    have hdiff : ∑ r : ToricRay σ.1,
        ((simplicialConeRatCoeff Φ hΦ hsim u (Fan.Ray.ofToricRay Φ σ r) : ℝ) - (c r : ℝ)) •
          i (primitiveGenerator Φ.lattice hσ.toIsToricCone r) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum_b, show ∑ r : ToricRay σ.1,
        (c r : ℝ) • i (primitiveGenerator Φ.lattice hσ.toIsToricCone r) = i u from by
        simpa using hc, sub_self]
    let r₀ := Φ.rayEquiv σ ⟨ρ, hρ⟩
    have hr₀ : Fan.Ray.ofToricRay Φ σ r₀ = ρ := by
      have h := congrArg Subtype.val ((Φ.rayEquiv σ).symm_apply_apply ⟨ρ, hρ⟩)
      rwa [Φ.rayEquiv_symm_apply] at h
    have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (hσ.linearIndependent_primitiveGenerator Φ.lattice) _ hdiff r₀)
    exact Rat.cast_nonneg.mp (by rw [← hr₀, h0]; exact (c r₀).2)
  · rw [simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim u hρ]

/-- Uniqueness of `simplicialConeRatCoeff`: any rational tuple supported on the rays of
`leastConeOfPoint Φ hΦ (i u)` whose weighted sum of ray generators equals `1 ⊗ₜ u` is equal to
`simplicialConeRatCoeff Φ hΦ hsim u`. -/
theorem simplicialConeRatCoeff_unique (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (u : N) {b : Φ.Ray → ℚ}
    (hsupp : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ leastConeOfPoint Φ hΦ (i u) → b ρ = 0)
    (hsum : (1 : ℚ) ⊗ₜ[ℤ] u = ∑ ρ : Φ.Ray, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ)) :
    b = simplicialConeRatCoeff Φ hΦ hsim u := by
  classical
  let σ := leastConeOfPoint Φ hΦ (i u)
  let hσ : IsSimplicialCone i σ.1 := Fan.isSimplicial_iff.mp hsim σ.1 σ.2
  have _ : Finite (ToricRay σ.1) := ToricRay.finite_of_fg hσ.toIsToricCone.fg
  let _ : Fintype (ToricRay σ.1) := Fintype.ofFinite _
  let evalV : ℚ ⊗[ℤ] N →ₗ[ℤ] V :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (q : ℚ) (n : N) ↦ (q : ℝ) • i n)
      (fun _ _ _ ↦ by simp [add_smul])
      (fun _ _ _ ↦ by
        simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_smul, Int.cast_smul_eq_zsmul])
      (fun _ _ _ ↦ by rw [map_add, smul_add]) (fun _ _ _ ↦ by rw [map_zsmul, smul_comm]))
  have heval (q : ℚ) (n : N) : evalV (q ⊗ₜ[ℤ] n) = (q : ℝ) • i n := TensorProduct.lift.tmul q n
  have hsum_V : i u = ∑ ρ : Φ.Ray, (b ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    have h := congrArg evalV hsum
    rw [map_sum, heval, Rat.cast_one, one_smul] at h
    exact h.trans (Finset.sum_congr rfl fun ρ _ ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, heval])
  have hcol (f : Φ.Ray → ℚ) (hf : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → f ρ = 0) :
      ∑ r : ToricRay σ.1, (f (Fan.Ray.ofToricRay Φ σ r) : ℝ) •
        i (primitiveGenerator Φ.lattice hσ.toIsToricCone r) =
      ∑ ρ : Φ.Ray, (f ρ : ℝ) • i (Φ.rayGenerator ρ) := by
    rw [← sum_toricRay_eq_sum_ray Φ (σ := σ) (fun ρ ↦ (f ρ : ℝ) • i (Φ.rayGenerator ρ))
      fun ρ hρ ↦ by rw [hf ρ hρ]; simp]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Φ.rayGenerator_ofToricRay σ r]
  have hdiff : ∑ r : ToricRay σ.1,
      ((b (Fan.Ray.ofToricRay Φ σ r) : ℝ) -
        (simplicialConeRatCoeff Φ hΦ hsim u (Fan.Ray.ofToricRay Φ σ r) : ℝ)) •
        i (primitiveGenerator Φ.lattice hσ.toIsToricCone r) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hcol b hsupp,
      hcol (simplicialConeRatCoeff Φ hΦ hsim u)
        (fun ρ hρ ↦ simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim u hρ),
      ← hsum_V, ← simplicialConeRatCoeff_sum_real Φ hΦ hsim u, sub_self]
  ext ρ
  by_cases hρ : ρ.toCone ≤ σ
  · let r₀ := Φ.rayEquiv σ ⟨ρ, hρ⟩
    have hr₀ : Fan.Ray.ofToricRay Φ σ r₀ = ρ := by
      have h := congrArg Subtype.val ((Φ.rayEquiv σ).symm_apply_apply ⟨ρ, hρ⟩)
      rwa [Φ.rayEquiv_symm_apply] at h
    have h0 := Fintype.linearIndependent_iff.mp
      (hσ.linearIndependent_primitiveGenerator Φ.lattice) _ hdiff r₀
    rw [hr₀, sub_eq_zero] at h0; exact Rat.cast_injective h0
  · rw [hsupp ρ hρ, simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim u hρ]

/-- The primitive relation `a ∈ ℚ^{Φ(1)}` associated to a ray collection `C : Finset Φ.Ray`
in a complete simplicial fan `Φ` (with `-b_ρ` on `σ(1) \ C`). -/
noncomputable def primitiveRelation (Φ : Fan i) (hΦ : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (C : Finset Φ.Ray) (ρ : Φ.Ray) : ℚ := by
  classical
  let σ := leastConeOfPoint Φ hΦ (i (sumRayGenerators Φ C))
  let b := simplicialConeRatCoeff Φ hΦ hsim (sumRayGenerators Φ C)
  exact if ρ ∈ C then if ρ.toCone ≤ σ then 1 - b ρ else 1
    else if ρ.toCone ≤ σ then -b ρ else 0

/-- Simplification of `primitiveRelation` as indicator minus `simplicialConeRatCoeff`. -/
theorem primitiveRelation_eq_indicator_sub (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) (ρ : Φ.Ray) :
    primitiveRelation Φ hΦ hsim C ρ =
      (if ρ ∈ C then (1 : ℚ) else 0) -
        simplicialConeRatCoeff Φ hΦ hsim (sumRayGenerators Φ C) ρ := by
  classical
  simp only [primitiveRelation]
  by_cases hC : ρ ∈ C <;>
    by_cases hσ : ρ.toCone ≤ leastConeOfPoint Φ hΦ (i (sumRayGenerators Φ C))
  · simp [hC, hσ]
  · simp [hC, hσ, simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim _ hσ]
  · simp [hC, hσ]
  · simp [hC, hσ, simplicialConeRatCoeff_eq_zero_of_not_le Φ hΦ hsim _ hσ]

/-- The primitive relation satisfies `∑_ρ a_ρ • ((1 : ℚ) ⊗ₜ u_ρ) = 0`. -/
theorem primitiveRelation_sum_eq_zero (Φ : Fan i) [Fintype Φ.Ray] (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) :
    ∑ ρ : Φ.Ray, primitiveRelation Φ hΦ hsim C ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) = 0 := by
  classical
  simp_rw [primitiveRelation_eq_indicator_sub, sub_smul, Finset.sum_sub_distrib,
    ← simplicialConeRatCoeff_sum_tmul Φ hΦ hsim (sumRayGenerators Φ C)]
  have h1 : (∑ ρ : Φ.Ray,
      (if ρ ∈ C then (1 : ℚ) else 0) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ)) =
      (1 : ℚ) ⊗ₜ[ℤ] sumRayGenerators Φ C := by
    rw [sumRayGenerators_def, TensorProduct.tmul_sum]
    have hite (ρ : Φ.Ray) :
        (if ρ ∈ C then (1 : ℚ) else 0) • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) =
          if ρ ∈ C then ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) else 0 := by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ ∈ C) = C by ext ρ; simp]
  rw [h1, sub_self]

/-- Positive integer denominator `K` clearing all denominators of `primitiveRelation Φ hΦ hsim C`,
namely the cone multiplicity of `leastConeOfPoint Φ hΦ (i (sumRayGenerators Φ C))`. -/
noncomputable def primitiveRelationDenom (Φ : Fan i) (hΦ : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (C : Finset Φ.Ray) : ℕ :=
  simplicialConeMult Φ hΦ hsim (sumRayGenerators Φ C)

theorem primitiveRelationDenom_pos (Φ : Fan i) (hΦ : Φ.IsComplete) (hsim : Φ.IsSimplicial)
    (C : Finset Φ.Ray) : 0 < primitiveRelationDenom Φ hΦ hsim C :=
  (Fan.isSimplicial_iff.mp hsim _
    (leastConeOfPoint Φ hΦ (i (sumRayGenerators Φ C))).2).coneMultiplicity_pos Φ.lattice

private noncomputable def primitiveRelationIntTuple (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) : Φ.Ray →₀ ℤ := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun ρ : Φ.Ray ↦
    (if ρ ∈ C then (primitiveRelationDenom Φ hΦ hsim C : ℤ) else 0) -
      simplicialConeIntCoeff Φ hΦ hsim (sumRayGenerators Φ C) ρ

private theorem rayRelationMap_primitiveRelationIntTuple (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) :
    rayRelationMap Φ (primitiveRelationIntTuple Φ hΦ hsim C) = 0 := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  rw [rayRelationMap_apply_fintype]
  have happly (ρ : Φ.Ray) : primitiveRelationIntTuple Φ hΦ hsim C ρ =
      (if ρ ∈ C then (primitiveRelationDenom Φ hΦ hsim C : ℤ) else 0) -
        simplicialConeIntCoeff Φ hΦ hsim (sumRayGenerators Φ C) ρ := by
    simp [primitiveRelationIntTuple]
  simp_rw [happly, sub_smul, Finset.sum_sub_distrib,
    ← simplicialConeIntCoeff_sum Φ hΦ hsim (sumRayGenerators Φ C)]
  refine sub_eq_zero.mpr ?_
  rw [sumRayGenerators_def, Finset.smul_sum]
  have hite (ρ : Φ.Ray) :
      (if ρ ∈ C then (primitiveRelationDenom Φ hΦ hsim C : ℤ) else 0) • Φ.rayGenerator ρ =
        if ρ ∈ C then primitiveRelationDenom Φ hΦ hsim C • Φ.rayGenerator ρ else 0 := by
    split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ ∈ C) = C by ext ρ; simp]; rfl

/-- The one-parameter subgroup of `CoxGroupPoints Φ` obtained by clearing denominators of
`primitiveRelation Φ hΦ hsim C` by `K := primitiveRelationDenom Φ hΦ hsim C`. -/
noncomputable def primitiveRelationOneParam (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) : OneParamSubgroup Φ :=
  (oneParamEquivRayRelations Φ).symm
    ⟨primitiveRelationIntTuple Φ hΦ hsim C,
      rayRelationMap_primitiveRelationIntTuple Φ hΦ hsim C⟩

/-- The ray-divisor coordinates of `primitiveRelationOneParam Φ hΦ hsim C` equal
`primitiveRelationDenom Φ hΦ hsim C * primitiveRelation Φ hΦ hsim C ρ`. -/
theorem oneParamToRayDivisor_primitiveRelationOneParam (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) (ρ : Φ.Ray) :
    ((oneParamToRayDivisor Φ (primitiveRelationOneParam Φ hΦ hsim C) ρ : ℤ) : ℚ) =
      (primitiveRelationDenom Φ hΦ hsim C : ℚ) * primitiveRelation Φ hΦ hsim C ρ := by
  classical
  have hval : oneParamToRayDivisor Φ (primitiveRelationOneParam Φ hΦ hsim C) =
      primitiveRelationIntTuple Φ hΦ hsim C :=
    congrArg Subtype.val ((oneParamEquivRayRelations Φ).apply_symm_apply
      ⟨primitiveRelationIntTuple Φ hΦ hsim C,
        rayRelationMap_primitiveRelationIntTuple Φ hΦ hsim C⟩)
  have happly : primitiveRelationIntTuple Φ hΦ hsim C ρ =
      (if ρ ∈ C then (primitiveRelationDenom Φ hΦ hsim C : ℤ) else 0) -
        simplicialConeIntCoeff Φ hΦ hsim (sumRayGenerators Φ C) ρ := by
    simp [primitiveRelationIntTuple]
  rw [hval, primitiveRelation_eq_indicator_sub, happly, Int.cast_sub, mul_sub]
  have hm_ne : (primitiveRelationDenom Φ hΦ hsim C : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primitiveRelationDenom_pos Φ hΦ hsim C).ne'
  congr 1
  · split_ifs <;> simp
  · dsimp only [primitiveRelationDenom] at hm_ne ⊢
    rw [simplicialConeRatCoeff, mul_div_cancel₀ _ hm_ne]

/-- The unnegated tuple printed in the source paper, which places `+b_ρ` instead of `-b_ρ` on
`σ(1) \ C`. -/
noncomputable def printedUnnegatedPrimitiveRelation (Φ : Fan i) (hΦ : Φ.IsComplete)
    (hsim : Φ.IsSimplicial) (C : Finset Φ.Ray) (ρ : Φ.Ray) : ℚ := by
  classical
  let σ := leastConeOfPoint Φ hΦ (i (sumRayGenerators Φ C))
  let b := simplicialConeRatCoeff Φ hΦ hsim (sumRayGenerators Φ C)
  exact if ρ ∈ C then if ρ.toCone ≤ σ then 1 - b ρ else 1
    else if ρ.toCone ≤ σ then b ρ else 0

/-- Source erratum witness on `Bl₁(ℙ²)` (`hirzebruchOne`): for the genuine primitive collection
`C = {ρ₁, ρ₃}` with `u₁ + u₃ = (-1, 0) = u₂`, the unnegated formula sums to `(-2, 0) ≠ 0` in
`ℚ ⊗[ℤ] (Fin 2 → ℤ)`. -/
theorem hirzebruchOne_unnegatedPrimitiveRelation_sum_ne_zero :
    let Φ := planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne
    let hΦ := isComplete_planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne
    let hsim := isSimplicial_planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne
    let ρ : Fin 4 → Φ.Ray := planarCyclicFanRay isCyclicPlanarFanRays_hirzebruchOne
    let C : Finset Φ.Ray := {ρ 1, ρ 3}
    let _ := Fintype.ofFinite Φ.Ray
    Φ.IsPrimitiveCollection C ∧
      ∑ ν : Φ.Ray, printedUnnegatedPrimitiveRelation Φ hΦ hsim C ν •
        ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ν) ≠ 0 := by
  classical
  intro Φ hΦ hsim ρ C _
  have _ : Nonempty Φ.Ray := ⟨ρ 0⟩
  have hgen (k : Fin 4) : Φ.rayGenerator (ρ k) = hirzebruchOneRays k :=
    rayGenerator_planarCyclicFanRay isCyclicPlanarFanRays_hirzebruchOne k
  have hρ_inj : Function.Injective ρ := fun a b hab ↦
    isCyclicPlanarFanRays_hirzebruchOne.injective (by rw [← hgen a, ← hgen b, hab])
  have h13 : ρ 1 ≠ ρ 3 := fun h ↦ absurd (hρ_inj h) (by decide)
  have h02 : ρ 0 ≠ ρ 2 := fun h ↦ absurd (hρ_inj h) (by decide)
  have h12 : ρ 1 ≠ ρ 2 := fun h ↦ absurd (hρ_inj h) (by decide)
  have h32 : ρ 3 ≠ ρ 2 := fun h ↦ absurd (hρ_inj h) (by decide)
  have h01 : ρ 0 ≠ ρ 1 := fun h ↦ absurd (hρ_inj h) (by decide)
  have h03 : ρ 0 ≠ ρ 3 := fun h ↦ absurd (hρ_inj h) (by decide)
  have hprim : Φ.IsPrimitiveCollection C := by
    rw [Φ.isPrimitiveCollection_def]
    refine ⟨?_, fun Q hQC ↦ ?_⟩
    · rintro ⟨τ, hτ, hall⟩
      obtain ⟨j, hj⟩ := (mem_planarCyclicFan_cones isCyclicPlanarFanRays_hirzebruchOne).mp hτ
      have hmem (k : Fin 4) (hk : ρ k ∈ C) :
          intCastVec (hirzebruchOneRays k) ∈ planarCyclicMaxCone hirzebruchOneRays j :=
        ((hall (ρ k) hk).trans hj.le)
          (by rw [toCone_planarCyclicFanRay]; exact PointedCone.subset_hull (by simp))
      fin_cases j
      · exact isCyclicPlanarFanRays_hirzebruchOne.notMem_cone_of_ne (i := 0) (k := 3)
          (by decide) (by decide) (hmem 3 (by simp [C]))
      · exact isCyclicPlanarFanRays_hirzebruchOne.notMem_cone_of_ne (i := 1) (k := 3)
          (by decide) (by decide) (hmem 3 (by simp [C]))
      · exact isCyclicPlanarFanRays_hirzebruchOne.notMem_cone_of_ne (i := 2) (k := 1)
          (by decide) (by decide) (hmem 1 (by simp [C]))
      · exact isCyclicPlanarFanRays_hirzebruchOne.notMem_cone_of_ne (i := 3) (k := 1)
          (by decide) (by decide) (hmem 1 (by simp [C]))
    · have hcard : Q.card ≤ 1 := by
        have := Finset.card_lt_card hQC; rw [Finset.card_pair h13] at this; omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨ν, hQν⟩
      exact ⟨ν.toCone.1, ν.toCone.2, fun ω hω ↦ by rw [Finset.mem_singleton.mp (hQν hω)]⟩
  refine ⟨hprim, ?_⟩
  have hsum_u : sumRayGenerators Φ C = Φ.rayGenerator (ρ 2) := by
    rw [sumRayGenerators_def, Finset.sum_pair h13, hgen 1, hgen 3, hgen 2]
    ext k; fin_cases k <;> decide
  have hleast : leastConeOfPoint Φ hΦ (intCastVec (sumRayGenerators Φ C)) = (ρ 2).toCone := by
    rw [hsum_u]
    have hle := (leastConeOfPoint_le_iff Φ hΦ (intCastVec (Φ.rayGenerator (ρ 2)))
      (ρ 2).toCone).mpr (Φ.rayGenerator_mem_of_le le_rfl)
    refine le_antisymm hle ?_
    have hne_bot : (leastConeOfPoint Φ hΦ (intCastVec (Φ.rayGenerator (ρ 2)))).1 ≠ ⊥ :=
      fun hbot ↦ by
      have hmem := mem_leastConeOfPoint Φ hΦ (intCastVec (Φ.rayGenerator (ρ 2)))
      rw [hbot] at hmem
      have h0' := congrFun (by simp at hmem : intCastVec (Φ.rayGenerator (ρ 2)) = 0) 0
      rw [hgen 2] at h0'; simp [intCastVec_apply] at h0'
    obtain ⟨ν, hν⟩ := Φ.exists_ray_le_of_ne_bot _ hne_bot
    have hν_eq : ν = ρ 2 := by
      have hmem_c := (Φ.mem_coneRayFinset _ _).mpr (hν.trans hle)
      rw [Φ.coneRayFinset_toCone] at hmem_c; exact Finset.mem_singleton.mp hmem_c
    exact hν_eq ▸ hν
  have hb_eq : simplicialConeRatCoeff Φ hΦ hsim (sumRayGenerators Φ C) =
      fun ν ↦ if ν = ρ 2 then 1 else 0 := by
    refine (simplicialConeRatCoeff_unique Φ hΦ hsim (sumRayGenerators Φ C)
      (fun ν hν ↦ by rw [hleast] at hν; simp [show ν ≠ ρ 2 from fun h ↦ hν (h ▸ le_rfl)]) ?_).symm
    rw [hsum_u, Finset.sum_eq_single (ρ 2)]
    · simp
    · intro ν _ hν; simp [hν]
    · intro h; exact absurd (Finset.mem_univ _) h
  let evalX0 : ℚ ⊗[ℤ] (Fin 2 → ℤ) →ₗ[ℚ] ℚ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q : ℚ ↦
          { toFun := fun v : Fin 2 → ℤ ↦ q * (v 0 : ℚ)
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ by ext v; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext v; simp [mul_assoc] }
  intro hzero
  have hval := congrArg evalX0 hzero
  rw [map_zero, map_sum, (Fintype.sum_equiv (planarCyclicFanRayEquiv
    isCyclicPlanarFanRays_hirzebruchOne) _ _ fun _ ↦ rfl).symm, Fin.sum_univ_four] at hval
  have hle_iff (ν : Φ.Ray) : ν.toCone ≤ (ρ 2).toCone ↔ ν = ρ 2 := by
    rw [← Φ.mem_coneRayFinset, Φ.coneRayFinset_toCone, Finset.mem_singleton]
  have h0 : printedUnnegatedPrimitiveRelation Φ hΦ hsim C (ρ 0) = 0 := by
    simp [printedUnnegatedPrimitiveRelation, hleast, hle_iff, C, h01, h02, h03]
  have h1 : printedUnnegatedPrimitiveRelation Φ hΦ hsim C (ρ 1) = 1 := by
    simp [printedUnnegatedPrimitiveRelation, hleast, hle_iff, C, h12]
  have h2 : printedUnnegatedPrimitiveRelation Φ hΦ hsim C (ρ 2) = 1 := by
    simp [printedUnnegatedPrimitiveRelation, hleast, hb_eq, C, h12.symm, h32.symm]
  have h3 : printedUnnegatedPrimitiveRelation Φ hΦ hsim C (ρ 3) = 1 := by
    simp [printedUnnegatedPrimitiveRelation, hleast, hle_iff, C, h32]
  have heqv (k : Fin 4) :
      planarCyclicFanRayEquiv isCyclicPlanarFanRays_hirzebruchOne k = ρ k := rfl
  simp_rw [heqv] at hval
  rw [h0, h1, h2, h3] at hval
  simp only [zero_smul, one_smul, map_zero, zero_add] at hval
  have hev (k : Fin 4) : evalX0 ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator (ρ k)) =
      (hirzebruchOneRays k 0 : ℚ) := by
    change (1 : ℚ) * ((Φ.rayGenerator (ρ k)) 0 : ℚ) = _; rw [one_mul, hgen k]
  rw [hev 1, hev 2, hev 3] at hval
  norm_num [hirzebruchOneRays_one, hirzebruchOneRays_two, hirzebruchOneRays_three] at hval

end PrimitiveRelations

end Papers.arxiv_2102_02686
