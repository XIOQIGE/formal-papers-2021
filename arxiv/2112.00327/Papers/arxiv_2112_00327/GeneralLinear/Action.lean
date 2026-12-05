module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Papers.arxiv_2112_00327.Bruhat.Decomposition
public import Papers.arxiv_2112_00327.FlagFunctor.Sheaf
public import Papers.arxiv_2112_00327.GeneralLinear.Basic

/-!
# The General Linear Action, Upper-Triangular Subgroup Functor, and Standard Flag Orbit

Formalizes Subsection 7.3 (`AG_Paper.tex`, lines 1845--1892) of Nathaniel Gallup, *Well-Ordered
Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), under standard Lean axioms:
- **Left $\mathrm{GL}$ actions** (lines 1847--1848): `AlgebraicGeometry.glAffineDirectSumAction`,
  `AlgebraicGeometry.glGrassmannianAction`, `AlgebraicGeometry.glFlagAction`.
- **Upper-triangular matrices & $B_J$** (lines 1855--1866): `ColFiniteMatrix.IsUpperTriangular`,
  `ColFiniteMatrix.IsUpperTriangular.isUnit_diag`, `ColFiniteMatrix.IsUpperTriangular.units_inv`,
  `upperTriangularSubgroup`, `Order.exists_orderTop_successorOrderIso`,
  `ColFiniteMatrix.orderIsoRingEquiv`, `ColFiniteMatrix.unitsOrderIsoMulEquiv`,
  `AlgebraicGeometry.upperTriangularSubfunctor`,
  `AlgebraicGeometry.isClosedSubfunctor_upperTriangularSubfunctor`,
  `AlgebraicGeometry.upperTriangularGroupFunctor`, `AlgebraicGeometry.upperTriangularRightAction`.
- **Standard $I$-flag, stabilizer, naive orbit & fppf-orbit $\mathcal{F}_I$** (lines
  1849--1891): `standardIFlag`, `map_domLCongr_standardIFlag_withTop_nat`,
  `toLinearEquiv_smul_standardIFlag_eq_iff`, `exists_toLinearEquiv_smul_standardIFlag_eq_iff`,
  `AlgebraicGeometry.stabilizerSubgroup_standardFlagBasePoint`,
  `AlgebraicGeometry.stabilizerSubfunctor_standardFlagBasePoint`,
  `AlgebraicGeometry.stabilizerGroupFunctorIsoUpperTriangular`,
  `AlgebraicGeometry.range_orbitMap_standardFlagBasePoint`,
  `AlgebraicGeometry.fppfStandardFlagOrbit`, `AlgebraicGeometry.mem_fppfStandardFlagOrbit_iff`,
  `AlgebraicGeometry.isFppfQuotient_fppfStandardFlagOrbit`,
  `AlgebraicGeometry.isFppfQuotient_upperTriangularRightAction_fppfStandardFlagOrbit`,
  `AlgebraicGeometry.fppfStandardFlagOrbitIsoQuotient`.
- **Source discrepancies**: existence of $E$ in $k^{\oplus I_s}$ (line 1849, `arXiv:2112.00327v1`)
  requires `[OrderTop I]` (`Module.IFlag.exists_greatest_eq_top`, `Module.IFlag.isEmpty_nat`).
-/

@[expose] public section
namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

/-! ### 1. Scalar Extension Compatibility for Column-Finite Matrix Linear Maps -/
section MatrixPushforward
namespace Submodule
open _root_.Submodule
variable {R S I J : Type*} [CommRing R] [CommRing S]
/-- `Submodule.finsuppMap` sends the $R$-span of $s \subseteq R^{\oplus I}$ to the $S$-span of
$\varphi^I(s)$. -/
theorem finsuppMap_span (φ : R →+* S) (s : Set (I →₀ R)) :
    finsuppMap φ (_root_.Submodule.span R s) =
      _root_.Submodule.span S (_root_.Finsupp.mapRange φ (map_zero φ) '' s) := by
  rw [finsuppMap_eq_span_image]
  refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨v, hv, rfl⟩
  refine span_induction (fun u hu ↦ subset_span ⟨u, hu, rfl⟩) (by simp)
    (fun u w _ _ hu hw ↦ (show _root_.Finsupp.mapRange φ (map_zero φ) (u + w) =
      _root_.Finsupp.mapRange φ (map_zero φ) u + _root_.Finsupp.mapRange φ (map_zero φ) w
      by ext; simp) ▸ add_mem hu hw)
    (fun r u _ hu ↦ (show _root_.Finsupp.mapRange φ (map_zero φ) (r • u) =
      φ r • _root_.Finsupp.mapRange φ (map_zero φ) u by ext; simp) ▸ smul_mem _ (φ r) hu) hv
/-- Scalar extension `Submodule.finsuppMap` commutes with mapping along `toLinearMapEquiv`. -/
theorem finsuppMap_map_toLinearMapEquiv (φ : R →+* S) (x : ColFiniteMatrix I J R)
    (N : _root_.Submodule R (J →₀ R)) :
    finsuppMap φ (N.map (ColFiniteMatrix.toLinearMapEquiv x)) =
      (finsuppMap φ N).map (ColFiniteMatrix.toLinearMapEquiv (x.map φ φ.map_zero)) := by
  have hcoe : ((N.map (ColFiniteMatrix.toLinearMapEquiv x)) : Set (I →₀ R)) =
      (ColFiniteMatrix.toLinearMapEquiv x) '' (N : Set (J →₀ R)) := rfl
  rw [finsuppMap_eq_span_image, finsuppMap_eq_span_image, _root_.Submodule.map_span, hcoe,
    ← Set.image_comp, ← Set.image_comp]
  exact congrArg (_root_.Submodule.span S) <| congrArg (· '' (N : Set (J →₀ R))) <|
    funext fun v ↦ ColFiniteMatrix.mapRange_toLinearMapEquiv φ x v
/-- Scalar extension `Submodule.finsuppMap` commutes with mapping along `toLinearEquiv`. -/
theorem finsuppMap_map_toLinearEquiv (φ : R →+* S) (g : (ColFiniteMatrix I I R)ˣ)
    (N : _root_.Submodule R (I →₀ R)) :
    finsuppMap φ (N.map (ColFiniteMatrix.toLinearEquiv g).toLinearMap) =
      (finsuppMap φ N).map (ColFiniteMatrix.toLinearEquiv
        (Units.map (ColFiniteMatrix.mapRingHom I φ).toMonoidHom g)).toLinearMap :=
  finsuppMap_map_toLinearMapEquiv φ g.val N
end Submodule
namespace Module.IFlag
/-- Scalar extension of well-ordered $I$-flags commutes with the action of invertible matrices. -/
theorem baseChange_smul_toLinearEquiv {R S J I : Type*} [CommRing R] [CommRing S]
    [LinearOrder I] [WellFoundedLT I] (φ : R →+* S) (g : (ColFiniteMatrix J J R)ˣ)
    (F : IFlag R (J →₀ R) I) :
    (ColFiniteMatrix.toLinearEquiv g • F).baseChange φ =
      ColFiniteMatrix.toLinearEquiv (Units.map (ColFiniteMatrix.mapRingHom J φ).toMonoidHom g) •
        F.baseChange φ :=
  ext fun i ↦ Submodule.finsuppMap_map_toLinearEquiv φ g (F i)
end Module.IFlag
end MatrixPushforward

/-! ### 2. Left $k$-Group Functor Actions of $\mathrm{GL}$ (Subsection 7.3) -/
namespace AlgebraicGeometry
universe u
section GeneralLinearActions
variable (k : Type u) [CommRing k]
/-- Left action of $\mathrm{GL}_I$ on direct-sum affine space $\mathbb{A}_k^I$. -/
noncomputable def glAffineDirectSumAction (I : Type u) :
    KGroupAction (generalLinearGroupFunctor k I) (affineDirectSumSpace k I) where
  action R :=
    { smul := fun (g : (ColFiniteMatrix I I R)ˣ) (v : I →₀ R) ↦ ColFiniteMatrix.toLinearEquiv g v
      one_smul := fun (v : I →₀ R) ↦ by
        change ColFiniteMatrix.toLinearEquiv (1 : (ColFiniteMatrix I I R)ˣ) v = v; simp
      mul_smul := fun (g₁ g₂ : (ColFiniteMatrix I I R)ˣ) (v : I →₀ R) ↦ by
        change ColFiniteMatrix.toLinearEquiv (g₁ * g₂) v =
          ColFiniteMatrix.toLinearEquiv g₁ (ColFiniteMatrix.toLinearEquiv g₂ v); simp }
  map_smul φ (g : (ColFiniteMatrix I I _)ˣ) (v : I →₀ _) :=
    ColFiniteMatrix.mapRange_toLinearMapEquiv φ.hom.toRingHom g.val v
theorem glAffineDirectSumAction_smul {I : Type u} {R : CommAlgCat.{u} k}
    (g : (ColFiniteMatrix I I R)ˣ) (v : I →₀ R) :
    (glAffineDirectSumAction k I).smul g v = ColFiniteMatrix.toLinearEquiv g v := rfl
/-- Left action of $\mathrm{GL}_I$ on the Grassmannian $k$-functor $\mathrm{Gr}_I$. -/
noncomputable def glGrassmannianAction (I : Type u) :
    KGroupAction (generalLinearGroupFunctor k I) (grassmannianFunctor k I) where
  action R :=
    { smul := fun (g : (ColFiniteMatrix I I R)ˣ)
          (N : { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N }) ↦
        ⟨N.1.map (ColFiniteMatrix.toLinearEquiv g).toLinearMap,
          let ⟨N', hN'⟩ := N.2; ⟨N'.map (ColFiniteMatrix.toLinearEquiv g).toLinearMap,
            map_linearEquiv_isCompl hN' (ColFiniteMatrix.toLinearEquiv g)⟩⟩
      one_smul := fun (N : { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N }) ↦
        Subtype.ext <| by
          change N.1.map (ColFiniteMatrix.toLinearEquiv (1 : (ColFiniteMatrix I I R)ˣ)).toLinearMap
            = N.1
          rw [map_one]; exact _root_.Submodule.map_id N.1
      mul_smul := fun (g₁ g₂ : (ColFiniteMatrix I I R)ˣ)
          (N : { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N }) ↦
        Subtype.ext <| by
          change N.1.map (ColFiniteMatrix.toLinearEquiv (g₁ * g₂)).toLinearMap =
            (N.1.map (ColFiniteMatrix.toLinearEquiv g₂).toLinearMap).map
              (ColFiniteMatrix.toLinearEquiv g₁).toLinearMap
          rw [map_mul]; exact _root_.Submodule.map_comp _ _ N.1 }
  map_smul φ (g : (ColFiniteMatrix I I _)ˣ)
      (N : { N : _root_.Submodule _ (I →₀ _) // Submodule.IsSummand N }) :=
    Subtype.ext (Submodule.finsuppMap_map_toLinearEquiv φ.hom.toRingHom g N.1)
theorem glGrassmannianAction_smul_coe {I : Type u} {R : CommAlgCat.{u} k}
    (g : (ColFiniteMatrix I I R)ˣ) (N : (grassmannianFunctor k I).obj R) :
    ((glGrassmannianAction k I).smul g N).1 =
      N.1.map (ColFiniteMatrix.toLinearEquiv g).toLinearMap := rfl
/-- Left action of $\mathrm{GL}_{I_s}$ on the flag $k$-functor $\mathrm{Fl}_I$. -/
noncomputable def glFlagAction (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    KGroupAction (generalLinearGroupFunctor k (Order.SuccessorSubtype I)) (flagFunctor k I) where
  action R :=
    { smul := fun (g : (ColFiniteMatrix (Order.SuccessorSubtype I)
          (Order.SuccessorSubtype I) R)ˣ)
          (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) ↦
        ColFiniteMatrix.toLinearEquiv g • F
      one_smul := fun (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) ↦ by
        change ColFiniteMatrix.toLinearEquiv
          (1 : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ) • F = F
        rw [map_one, one_smul]
      mul_smul := fun (g₁ g₂ : (ColFiniteMatrix (Order.SuccessorSubtype I)
          (Order.SuccessorSubtype I) R)ˣ)
          (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) ↦ by
        change ColFiniteMatrix.toLinearEquiv (g₁ * g₂) • F =
          ColFiniteMatrix.toLinearEquiv g₁ • (ColFiniteMatrix.toLinearEquiv g₂ • F)
        rw [map_mul, mul_smul] }
  map_smul φ (g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) _)ˣ)
      (F : Module.IFlag _ (Order.SuccessorSubtype I →₀ _) I) :=
    F.baseChange_smul_toLinearEquiv φ.hom.toRingHom g
theorem glFlagAction_smul {I : Type u} [LinearOrder I] [WellFoundedLT I] {R : CommAlgCat.{u} k}
    (g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ)
    (F : (flagFunctor k I).obj R) :
    (glFlagAction k I).smul g F =
      (ColFiniteMatrix.toLinearEquiv g •
        (show Module.IFlag R (Order.SuccessorSubtype I →₀ R) I from F) :
        Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) := rfl
theorem glFlagAction_smul_apply {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {R : CommAlgCat.{u} k}
    (g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ)
    (F : (flagFunctor k I).obj R) (i : I) :
    ((glFlagAction k I).smul g F) i =
      (F i).map (ColFiniteMatrix.toLinearEquiv g).toLinearMap :=
  Module.IFlag.smul_apply (ColFiniteMatrix.toLinearEquiv g)
    (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) i
end GeneralLinearActions
end AlgebraicGeometry

/-! ### 3. Upper-Triangular Column-Finite Matrices and the Subgroup Functor $B_J$ -/
namespace ColFiniteMatrix
section UpperTriangular
variable {J R S M : Type*}
/-- A square column-finite matrix $x \in \mathrm{End}_J(R)$ is upper triangular if $x_{i, j} = 0$
whenever $j < i$. -/
def IsUpperTriangular [Preorder J] [Zero R] (x : ColFiniteMatrix J J R) : Prop :=
  ∀ i j : J, j < i → x i j = 0
theorem isUpperTriangular_def [Preorder J] [Zero R] (x : ColFiniteMatrix J J R) :
    x.IsUpperTriangular = ∀ i j : J, j < i → x i j = 0 := rfl
@[simp, grind =] theorem isUpperTriangular_iff [Preorder J] [Zero R] {x : ColFiniteMatrix J J R} :
    x.IsUpperTriangular ↔ ∀ i j : J, j < i → x i j = 0 := Iff.rfl
theorem IsUpperTriangular.zero [Preorder J] [Zero R] :
    (0 : ColFiniteMatrix J J R).IsUpperTriangular := fun _ _ _ ↦ rfl
theorem IsUpperTriangular.one [Preorder J] [Zero R] [One R] :
    (1 : ColFiniteMatrix J J R).IsUpperTriangular := fun _ _ hji ↦ one_apply_ne hji.ne'
theorem IsUpperTriangular.add [Preorder J] [AddZeroClass R] {x y : ColFiniteMatrix J J R}
    (hx : x.IsUpperTriangular) (hy : y.IsUpperTriangular) : (x + y).IsUpperTriangular :=
  fun i j hji ↦ by rw [add_apply, hx i j hji, hy i j hji, add_zero]
theorem IsUpperTriangular.neg [Preorder J] [SubtractionMonoid R] {x : ColFiniteMatrix J J R}
    (hx : x.IsUpperTriangular) : (-x).IsUpperTriangular :=
  fun i j hji ↦ by rw [neg_apply, hx i j hji, neg_zero]
theorem IsUpperTriangular.sub [Preorder J] [SubtractionMonoid R] {x y : ColFiniteMatrix J J R}
    (hx : x.IsUpperTriangular) (hy : y.IsUpperTriangular) : (x - y).IsUpperTriangular :=
  fun i j hji ↦ by rw [sub_apply, hx i j hji, hy i j hji, sub_zero]
theorem IsUpperTriangular.smul [Preorder J] [Zero R] [SMulZeroClass M R] (c : M)
    {x : ColFiniteMatrix J J R} (hx : x.IsUpperTriangular) : (c • x).IsUpperTriangular :=
  fun i j hji ↦ by rw [smul_apply, hx i j hji, smul_zero]
theorem IsUpperTriangular.map [Preorder J] [Zero R] [Zero S] {x : ColFiniteMatrix J J R}
    (hx : x.IsUpperTriangular) (φ : R → S) (h0 : φ 0 = 0) : (x.map φ h0).IsUpperTriangular :=
  fun i j hji ↦ by rw [map_apply, hx i j hji, h0]
theorem IsUpperTriangular.mapRingHom [Preorder J] [Semiring R] [Semiring S] (φ : R →+* S)
    {x : ColFiniteMatrix J J R} (hx : x.IsUpperTriangular) :
    (ColFiniteMatrix.mapRingHom J φ x).IsUpperTriangular := hx.map φ φ.map_zero
/-- Over a linearly ordered index set $J$, upper-triangular matrices are closed under `*`. -/
theorem IsUpperTriangular.mul [LinearOrder J] [NonUnitalNonAssocSemiring R]
    {x y : ColFiniteMatrix J J R} (hx : x.IsUpperTriangular) (hy : y.IsUpperTriangular) :
    (x * y).IsUpperTriangular := fun i j hji ↦ by
  rw [mul_eq_mul, mul_apply]; refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rcases lt_or_ge n i with hni | hin
  · rw [hx i n hni, zero_mul]
  · rw [hy n j (lt_of_lt_of_le hji hin), mul_zero]
/-- Diagonal entries of upper-triangular matrices multiply entrywise. -/
theorem IsUpperTriangular.mul_apply_diag [LinearOrder J] [NonUnitalNonAssocSemiring R]
    {x y : ColFiniteMatrix J J R} (hx : x.IsUpperTriangular) (hy : y.IsUpperTriangular) (b : J) :
    (x * y) b b = x b b * y b b := by
  rw [mul_eq_mul, mul_apply]; refine finsum_eq_single _ b fun n hnb ↦ ?_
  rcases lt_or_gt_of_ne hnb with hnb' | hbn
  · rw [hx b n hnb', zero_mul]
  · rw [hy n b hbn, mul_zero]
private theorem units_inv_and_diag_aux [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} (hg : g.val.IsUpperTriangular) (b : J) :
    (∀ d : J, b < d → g.inv d b = 0) ∧ g.val b b * g.inv b b = 1 := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have hrow (d : J) (hbd : b ≤ d) : g.inv d b * g.val b b = (1 : ColFiniteMatrix J J R) d b := by
      have h1 : (g.inv * g.val) d b = (1 : ColFiniteMatrix J J R) d b :=
        congrArg (fun m : ColFiniteMatrix J J R ↦ m d b) g.inv_val
      rw [mul_eq_mul, mul_apply] at h1; rw [← h1, finsum_eq_single _ b]; intro n hnb
      rcases lt_or_gt_of_ne hnb with hnb' | hbn
      · rw [(ih n hnb').1 d (lt_of_lt_of_le hnb' hbd), zero_mul]
      · rw [hg n b hbn, mul_zero]
    have hdiag : g.val b b * g.inv b b = 1 := by rw [mul_comm, hrow b le_rfl, one_apply_same]
    refine ⟨fun d hbd ↦ ?_, hdiag⟩
    have h0 : g.inv d b * g.val b b = 0 := (hrow d hbd.le).trans (one_apply_ne hbd.ne')
    calc g.inv d b = g.inv d b * (g.val b b * g.inv b b) := by rw [hdiag, mul_one]
      _ = (g.inv d b * g.val b b) * g.inv b b := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
theorem IsUpperTriangular.val_mul_inv_diag [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} (hg : g.val.IsUpperTriangular) (b : J) :
    g.val b b * g.inv b b = 1 := (units_inv_and_diag_aux hg b).2
theorem IsUpperTriangular.inv_mul_val_diag [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} (hg : g.val.IsUpperTriangular) (b : J) :
    g.inv b b * g.val b b = 1 := by rw [mul_comm]; exact hg.val_mul_inv_diag b
/-- Every diagonal entry $g_{b, b}$ of an invertible upper-triangular matrix over well-ordered $J$
is a unit in $R$. -/
theorem IsUpperTriangular.isUnit_diag [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} (hg : g.val.IsUpperTriangular) (b : J) : IsUnit (g.val b b) :=
  ⟨⟨g.val b b, g.inv b b, hg.val_mul_inv_diag b, hg.inv_mul_val_diag b⟩, rfl⟩
/-- If $g \in \mathrm{GL}_J(R)$ is upper triangular over well-ordered $J$, so is $g^{-1}$. -/
theorem IsUpperTriangular.units_inv [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} (hg : g.val.IsUpperTriangular) :
    g.inv.IsUpperTriangular := fun i j hji ↦ (units_inv_and_diag_aux hg j).1 i hji
theorem isUpperTriangular_inv_iff [LinearOrder J] [WellFoundedLT J] [CommRing R]
    {g : (ColFiniteMatrix J J R)ˣ} : g.inv.IsUpperTriangular ↔ g.val.IsUpperTriangular :=
  ⟨fun h ↦ IsUpperTriangular.units_inv (g := g⁻¹) h, IsUpperTriangular.units_inv⟩
end UpperTriangular
end ColFiniteMatrix

/-- Upper-triangular subgroup $B_J(R) \subseteq \mathrm{GL}_J(R)$ for well-ordered $J$. -/
noncomputable def upperTriangularSubgroup (J R : Type*) [LinearOrder J] [WellFoundedLT J]
    [CommRing R] : Subgroup (ColFiniteMatrix J J R)ˣ where
  carrier := { g | g.val.IsUpperTriangular }
  mul_mem' ha hb := ha.mul hb
  one_mem' := ColFiniteMatrix.IsUpperTriangular.one
  inv_mem' ha := ha.units_inv
@[simp, grind =] theorem mem_upperTriangularSubgroup_iff {J R : Type*} [LinearOrder J]
    [WellFoundedLT J] [CommRing R] {g : (ColFiniteMatrix J J R)ˣ} :
    g ∈ upperTriangularSubgroup J R ↔ g.val.IsUpperTriangular := Iff.rfl

namespace Order
open _root_.Order
/-- Every well-ordered set $I$ admits a well-ordered set $I'$ in the same universe with a top
element (`OrderTop I'`) whose successor subtype is order-isomorphic to $I_s$: either $I$ itself
already has a greatest element, or $I' = \mathrm{WithTop}\,I$ has $\top \notin (I')_s$ and
$I_s \simeq_o (\mathrm{WithTop}\,I)_s$. -/
theorem exists_orderTop_successorOrderIso.{u} (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    ∃ (I' : Type u) (_ : LinearOrder I') (_ : WellFoundedLT I') (_ : OrderTop I'),
      Nonempty (SuccessorSubtype I ≃o SuccessorSubtype I') := by
  by_cases htop : ∃ t : I, ∀ x : I, x ≤ t
  · obtain ⟨t, ht⟩ := htop
    let o : OrderTop I := { top := t, le_top := ht }
    exact ⟨I, inferInstance, inferInstance, o, ⟨OrderIso.refl _⟩⟩
  · have hnoMax : ∀ x : I, ∃ y : I, x < y := fun x ↦ by
      by_contra! h; exact htop ⟨x, h⟩
    have hnotTop : ¬ IsSuccessorElem (⊤ : WithTop I) := by
      rintro ⟨z, hz⟩
      cases z with
      | top => exact hz.lt.false
      | coe x =>
        obtain ⟨y, hxy⟩ := hnoMax x
        exact hz.2 (WithTop.coe_lt_coe.mpr hxy) (WithTop.coe_lt_top y)
    have hcoe {x : I} : IsSuccessorElem (x : WithTop I) ↔ IsSuccessorElem x := by
      refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨(p : WithTop I), WithTop.coe_covBy_coe.mpr hp⟩⟩
      cases z with
      | top => exact (not_top_lt hz.lt).elim
      | coe p => exact ⟨p, WithTop.coe_covBy_coe.mp hz⟩
    refine ⟨WithTop I, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
    exact
      { toFun := fun q ↦ ⟨(q.1 : WithTop I), hcoe.mpr q.2⟩
        invFun := fun q' ↦
          let hne : q'.1 ≠ ⊤ := fun h ↦ hnotTop (h ▸ q'.2)
          ⟨WithTop.untop q'.1 hne, hcoe.mp (by simpa [WithTop.coe_untop] using q'.2)⟩
        left_inv := fun q ↦ Subtype.ext (WithTop.untop_coe q.1)
        right_inv := fun q' ↦ Subtype.ext (WithTop.coe_untop q'.1 _)
        map_rel_iff' := WithTop.coe_le_coe }
end Order

section OrderIsoMatrixTransport
/-- Ring isomorphism $\mathrm{End}_{J_1}(R) \simeq_{+\ast} \mathrm{End}_{J_2}(R)$ induced by an
order isomorphism $e : J_1 \simeq_o J_2$. -/
noncomputable def ColFiniteMatrix.orderIsoRingEquiv {J₁ J₂ R : Type*} [LE J₁] [LE J₂] [Semiring R]
    (e : J₁ ≃o J₂) : ColFiniteMatrix J₁ J₁ R ≃+* ColFiniteMatrix J₂ J₂ R where
  toFun x := ⟨fun i j ↦ x (e.symm i) (e.symm j), fun j ↦
    ((x.finite_col_support (e.symm j)).image e).subset fun i hi ↦
      ⟨e.symm i, hi, e.apply_symm_apply i⟩⟩
  invFun y := ⟨fun i j ↦ y (e i) (e j), fun j ↦
    ((y.finite_col_support (e j)).image e.symm).subset fun i hi ↦
      ⟨e i, hi, e.symm_apply_apply i⟩⟩
  left_inv _ := ColFiniteMatrix.ext fun _ _ ↦ by simp
  right_inv _ := ColFiniteMatrix.ext fun _ _ ↦ by simp
  map_add' _ _ := ColFiniteMatrix.ext fun _ _ ↦ rfl
  map_mul' x y := ColFiniteMatrix.ext fun i j ↦ by
    classical
    rw [ColFiniteMatrix.mk_apply, ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.mul_eq_mul,
      ColFiniteMatrix.mul_apply_col_support,
      ColFiniteMatrix.mul_apply_eq_sum _ _ i j
        (s := ((y.col (e.symm j)).support).map e.toEmbedding) fun n hn ↦
          Finset.mem_map.mpr ⟨e.symm n,
            (ColFiniteMatrix.mem_col_support_iff y (e.symm j) (e.symm n)).mpr hn,
            e.apply_symm_apply n⟩,
      Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Multiplicative isomorphism $\mathrm{GL}_{J_1}(R) \simeq_\ast \mathrm{GL}_{J_2}(R)$ induced by an
order isomorphism $e : J_1 \simeq_o J_2$. -/
noncomputable def ColFiniteMatrix.unitsOrderIsoMulEquiv {J₁ J₂ : Type*} [LE J₁] [LE J₂]
    (R : Type*) [Semiring R] (e : J₁ ≃o J₂) :
    (ColFiniteMatrix J₁ J₁ R)ˣ ≃* (ColFiniteMatrix J₂ J₂ R)ˣ :=
  Units.mapEquiv (ColFiniteMatrix.orderIsoRingEquiv (R := R) e).toMulEquiv

theorem ColFiniteMatrix.mem_upperTriangularSubgroup_unitsOrderIsoMulEquiv_iff
    {J₁ J₂ R : Type*} [LinearOrder J₁] [WellFoundedLT J₁] [LinearOrder J₂] [WellFoundedLT J₂]
    [CommRing R] (e : J₁ ≃o J₂) {g : (ColFiniteMatrix J₁ J₁ R)ˣ} :
    ColFiniteMatrix.unitsOrderIsoMulEquiv R e g ∈ upperTriangularSubgroup J₂ R ↔
      g ∈ upperTriangularSubgroup J₁ R :=
  ⟨fun h i j hji ↦ by
      have hij := h (e i) (e j) (e.strictMono hji)
      simpa [ColFiniteMatrix.unitsOrderIsoMulEquiv, ColFiniteMatrix.orderIsoRingEquiv] using hij,
   fun h i j hji ↦ h (e.symm i) (e.symm j) (e.symm.strictMono hji)⟩

@[simp] theorem ColFiniteMatrix.unitsOrderIsoMulEquiv_permMatrix {J₁ J₂ R : Type*} [LE J₁] [LE J₂]
    [Semiring R] (e : J₁ ≃o J₂) (σ : Equiv.Perm J₁) :
    ColFiniteMatrix.unitsOrderIsoMulEquiv R e (ColFiniteMatrix.permMatrix σ) =
      ColFiniteMatrix.permMatrix (Equiv.permCongr e.toEquiv σ) := by
  classical
  refine Units.ext (ColFiniteMatrix.ext fun i j ↦ ?_)
  change (ColFiniteMatrix.permMatrix (R := R) σ).val (e.symm i) (e.symm j) =
    (ColFiniteMatrix.permMatrix (R := R) (Equiv.permCongr e.toEquiv σ)).val i j
  by_cases h : i = e (σ (e.symm j)) <;>
    simp [ColFiniteMatrix.permMatrix_val_apply, Equiv.permCongr_apply, e.symm_apply_eq, h]

/-- Reindexing along an order isomorphism $e : J_1 \simeq_o J_2$ transports double cosets
$B_{J_1}(R) \sigma B_{J_1}(R)$ bijectively onto $B_{J_2}(R) (e \sigma e^{-1}) B_{J_2}(R)$. -/
theorem ColFiniteMatrix.exists_upperTriangular_mul_permMatrix_mul_iff_of_orderIso
    {J₁ J₂ R : Type*} [LinearOrder J₁] [WellFoundedLT J₁] [LinearOrder J₂] [WellFoundedLT J₂]
    [CommRing R] (e : J₁ ≃o J₂) (σ : Equiv.Perm J₁) (g : (ColFiniteMatrix J₁ J₁ R)ˣ) :
    (∃ b c : upperTriangularSubgroup J₁ R, g = b.1 * ColFiniteMatrix.permMatrix σ * c.1) ↔
      ∃ b c : upperTriangularSubgroup J₂ R,
        ColFiniteMatrix.unitsOrderIsoMulEquiv R e g =
          b.1 * ColFiniteMatrix.permMatrix (Equiv.permCongr e.toEquiv σ) * c.1 := by
  let eu := ColFiniteMatrix.unitsOrderIsoMulEquiv R e
  refine ⟨fun ⟨b, c, hg⟩ ↦
    ⟨⟨eu b.1, (ColFiniteMatrix.mem_upperTriangularSubgroup_unitsOrderIsoMulEquiv_iff e).mpr b.2⟩,
     ⟨eu c.1, (ColFiniteMatrix.mem_upperTriangularSubgroup_unitsOrderIsoMulEquiv_iff e).mpr c.2⟩,
     by rw [hg, map_mul, map_mul, ColFiniteMatrix.unitsOrderIsoMulEquiv_permMatrix]⟩, ?_⟩
  rintro ⟨b, c, hg⟩
  have hb : eu.symm b.1 ∈ upperTriangularSubgroup J₁ R := by
    rw [← ColFiniteMatrix.mem_upperTriangularSubgroup_unitsOrderIsoMulEquiv_iff e]; simp [eu]
  have hc : eu.symm c.1 ∈ upperTriangularSubgroup J₁ R := by
    rw [← ColFiniteMatrix.mem_upperTriangularSubgroup_unitsOrderIsoMulEquiv_iff e]; simp [eu]
  refine ⟨⟨eu.symm b.1, hb⟩, ⟨eu.symm c.1, hc⟩, eu.injective ?_⟩
  simpa [eu, map_mul, ColFiniteMatrix.unitsOrderIsoMulEquiv_permMatrix] using hg
end OrderIsoMatrixTransport

namespace AlgebraicGeometry
universe u
section UpperTriangularFunctor
variable (k : Type u) [CommRing k] (J : Type u) [LinearOrder J] [WellFoundedLT J]
/-- Upper-triangular subfunctor $B_J \subseteq \mathrm{GL}_J$. -/
noncomputable def upperTriangularSubfunctor :
    Subfunctor (generalLinearGroupFunctor k J).toKFunctor where
  obj R := (upperTriangularSubgroup J R : Set (ColFiniteMatrix J J R)ˣ)
  map {_ _} φ _ hg := hg.mapRingHom φ.hom.toRingHom
@[simp, grind =] theorem mem_upperTriangularSubfunctor_iff {R : CommAlgCat.{u} k}
    {g : (ColFiniteMatrix J J R)ˣ} :
    g ∈ (upperTriangularSubfunctor k J).obj R ↔ g ∈ upperTriangularSubgroup J R := Iff.rfl
/-- $B_J \subseteq \mathrm{GL}_J$ is a closed subfunctor cut out by vanishing of $(i, j)$ entries
with $j < i$. -/
theorem isClosedSubfunctor_upperTriangularSubfunctor :
    IsClosedSubfunctor (upperTriangularSubfunctor k J) := by
  let η : { p : J × J // p.2 < p.1 } →
      ((generalLinearGroupFunctor k J).toKFunctor ⟶ affineLine k) :=
    fun p ↦ { app R := ↾fun (g : (ColFiniteMatrix J J R)ˣ) ↦ (g.val p.1.1 p.1.2 : R) }
  have heq : vanishingSubfunctor η = upperTriangularSubfunctor k J :=
    Subfunctor.ext <| funext fun R ↦ Set.ext fun g ↦ by
      rw [mem_vanishingSubfunctor_iff]
      change (∀ p : { p : J × J // p.2 < p.1 }, (g : (ColFiniteMatrix J J R)ˣ).val p.1.1 p.1.2 = 0)
        ↔ (g : (ColFiniteMatrix J J R)ˣ).val.IsUpperTriangular
      rw [ColFiniteMatrix.isUpperTriangular_iff]
      exact ⟨fun h i j hji ↦ h ⟨(i, j), hji⟩, fun h p ↦ h p.1.1 p.1.2 p.2⟩
  exact heq ▸ isClosedSubfunctor_vanishingSubfunctor η
theorem isFppfSheaf_upperTriangularSubfunctor :
    IsFppfSheaf (upperTriangularSubfunctor k J).toFunctor :=
  (isClosedSubfunctor_upperTriangularSubfunctor k J).isFppfSheaf
    (isFppfSheaf_generalLinearGroupFunctor k J)
/-- Upper-triangular $k$-group functor $B_J : R \mapsto B_J(R)$. -/
noncomputable def upperTriangularGroupFunctor : KGroupFunctor k where
  obj R := GrpCat.of (upperTriangularSubgroup J R)
  map {R S} φ := GrpCat.ofHom <|
    (((generalLinearGroupFunctor k J).map φ).hom.comp
      (upperTriangularSubgroup J R).subtype).codRestrict
      (upperTriangularSubgroup J S) fun g ↦ (upperTriangularSubfunctor k J).map φ g.2
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Subtype.ext <|
    congrArg (fun ψ : (generalLinearGroupFunctor k J).obj R ⟶ _ ↦ ψ.hom g.1)
      ((generalLinearGroupFunctor k J).map_id R)
  map_comp {R _ T} φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Subtype.ext <|
    congrArg (fun χ : (generalLinearGroupFunctor k J).obj R ⟶
      (generalLinearGroupFunctor k J).obj T ↦ χ.hom g.1)
      ((generalLinearGroupFunctor k J).map_comp φ ψ)
theorem upperTriangularGroupFunctor_map_coe {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (b : upperTriangularSubgroup J R) :
    (((upperTriangularGroupFunctor k J).map φ).hom b : upperTriangularSubgroup J S).1 =
      ((generalLinearGroupFunctor k J).map φ).hom b.1 := rfl
/-- Natural isomorphism `(upperTriangularGroupFunctor k J).toKFunctor ≅
(upperTriangularSubfunctor k J).toFunctor`. -/
noncomputable def upperTriangularGroupFunctorIsoSubfunctor :
    (upperTriangularGroupFunctor k J).toKFunctor ≅ (upperTriangularSubfunctor k J).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
theorem isFppfSheaf_upperTriangularGroupFunctor :
    IsFppfSheaf (upperTriangularGroupFunctor k J).toKFunctor :=
  (isFppfSheaf_upperTriangularSubfunctor k J).of_iso
    (upperTriangularGroupFunctorIsoSubfunctor k J).symm
theorem satisfiesFP1_upperTriangularGroupFunctor :
    SatisfiesFP1 (upperTriangularGroupFunctor k J).toKFunctor :=
  (isFppfSheaf_upperTriangularGroupFunctor k J).satisfiesFP1
/-- Free right-multiplication action $(b, g) \mapsto g b^{-1}$ of $B_J$ on $\mathrm{GL}_J$. -/
noncomputable def upperTriangularRightAction :
    KGroupAction (upperTriangularGroupFunctor k J) (generalLinearGroupFunctor k J).toKFunctor where
  action R :=
    { smul := fun (b : upperTriangularSubgroup J R) (g : (ColFiniteMatrix J J R)ˣ) ↦
        (g * b.1⁻¹ : (ColFiniteMatrix J J R)ˣ)
      one_smul := fun (g : (ColFiniteMatrix J J R)ˣ) ↦ by
        change (g * (1 : (ColFiniteMatrix J J R)ˣ)⁻¹ : (ColFiniteMatrix J J R)ˣ) = g; simp
      mul_smul := fun (b₁ b₂ : upperTriangularSubgroup J R) (g : (ColFiniteMatrix J J R)ˣ) ↦ by
        change (g * (b₁.1 * b₂.1)⁻¹ : (ColFiniteMatrix J J R)ˣ) = (g * b₂.1⁻¹) * b₁.1⁻¹
        rw [mul_inv_rev, mul_assoc] }
  map_smul φ (b : upperTriangularSubgroup J _) (g : (ColFiniteMatrix J J _)ˣ) := by
    let Φ := Units.map (ColFiniteMatrix.mapRingHom J φ.hom.toRingHom).toMonoidHom
    change Φ (g * b.1⁻¹) = Φ g * (Φ b.1)⁻¹; rw [map_mul, map_inv]
theorem upperTriangularRightAction_smul {R : CommAlgCat.{u} k}
    (b : upperTriangularSubgroup J R) (g : (ColFiniteMatrix J J R)ˣ) :
    (upperTriangularRightAction k J).smul b g = (g * b.1⁻¹ : (ColFiniteMatrix J J R)ˣ) := rfl
theorem isFree_upperTriangularRightAction : (upperTriangularRightAction k J).IsFree :=
  fun _ (b : upperTriangularSubgroup J _) (g : (ColFiniteMatrix J J _)ˣ) hbg ↦ Subtype.ext <|
    inv_eq_one.mp <| mul_left_cancel (a := g) (by rw [mul_one]; exact hbg)
end UpperTriangularFunctor
end AlgebraicGeometry

/-! ### 4. Standard $I$-Flag, Stabilizer, Naive Orbit, and fppf-Orbit $\mathcal{F}_I$ -/
section StandardFlagRingLevel
/-- Standard well-ordered $I$-flag $E^R$ in $R^{\oplus I_s}$ with pieces
$E^R_i = \mathrm{Span}_R \{ e_j \mid j \in I_s, j \le i \}$. -/
noncomputable def standardIFlag (R : Type*) [CommRing R] (I : Type*) [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I :=
  Module.Basis.toIFlag (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R))
theorem standardIFlag_def (R : Type*) [CommRing R] (I : Type*) [LinearOrder I] [WellFoundedLT I]
    [OrderTop I] : standardIFlag R I =
      Module.Basis.toIFlag (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R)) := rfl
theorem standardIFlag_apply (R : Type*) [CommRing R] (I : Type*) [LinearOrder I] [WellFoundedLT I]
    [OrderTop I] (i : I) :
    standardIFlag R I i =
      Submodule.span R ((fun j : Order.SuccessorSubtype I ↦ Finsupp.single j (1 : R)) ''
        { j : Order.SuccessorSubtype I | j.1 ≤ i }) := by
  rw [standardIFlag_def, toIFlag_apply, Finsupp.coe_basisSingleOne]
/-- Coordinate characterization: $v \in E^R_i$ iff $v_j = 0$ for all $j \in I_s$ with $i < j$. -/
@[simp, grind =] theorem mem_standardIFlag_iff {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] {i : I} {v : Order.SuccessorSubtype I →₀ R} :
    v ∈ standardIFlag R I i ↔ ∀ j : Order.SuccessorSubtype I, i < j.1 → v j = 0 := by
  rw [standardIFlag_apply]
  let P : Submodule R (Order.SuccessorSubtype I →₀ R) :=
    { carrier := { w | ∀ j : Order.SuccessorSubtype I, i < j.1 → w j = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      smul_mem' := fun _ _ ha j hj ↦ by simp [ha j hj] }
  refine ⟨fun hv ↦ (Submodule.span_le (p := P)).mpr ?_ hv, fun hv ↦ ?_⟩
  · rintro _ ⟨m, hmi, rfl⟩ j hij
    exact Finsupp.single_eq_of_ne'
      (fun h ↦ (lt_of_le_of_lt hmi hij).ne' (congrArg Subtype.val h.symm))
  · rw [← Finsupp.sum_single v, Finsupp.sum]; refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hji : j.1 ≤ i := le_of_not_gt fun hij ↦ (Finsupp.mem_support_iff.mp hj) (hv j hij)
    have hsingle : Finsupp.single j (v j) = v j • Finsupp.single j (1 : R) := by ext; simp
    rw [hsingle]; exact Submodule.smul_mem _ (v j) (Submodule.subset_span ⟨j, hji, rfl⟩)
theorem isSuccessivelyFree_standardIFlag (R I : Type*) [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] : (standardIFlag R I).IsSuccessivelyFree := by
  rw [standardIFlag_def]; apply isSuccessivelyFree_toIFlag
@[simp] theorem baseChange_standardIFlag {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (I : Type*) [LinearOrder I] [WellFoundedLT I] [OrderTop I] :
    (standardIFlag R I).baseChange φ = standardIFlag S I := by
  refine Module.IFlag.ext fun i ↦ ?_
  rw [Module.IFlag.baseChange_apply, standardIFlag_apply, standardIFlag_apply,
    Submodule.finsuppMap_span, ← Set.image_comp]
  refine congrArg (Submodule.span S) (congrArg (· '' { j : Order.SuccessorSubtype I | j.1 ≤ i }) ?_)
  ext j p; simp [Finsupp.mapRange_single]
/-- Bridge identifying `standardIFlag R (WithTop ℕ)` with `Module.IFlag.finsuppWithTopNat R` under
`Order.withTopNatSuccessorOrderIso`. -/
theorem map_domLCongr_standardIFlag_withTop_nat (R : Type*) [CommRing R] (i : WithTop ℕ) :
    (standardIFlag R (WithTop ℕ) i).map
        (Finsupp.domLCongr (R := R) (M := R)
          Order.withTopNatSuccessorOrderIso.toEquiv).toLinearMap =
      Module.IFlag.finsuppWithTopNat R i := by
  let e := Finsupp.domLCongr (R := R) (M := R) Order.withTopNatSuccessorOrderIso.toEquiv
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    cases i with
    | top => simp
    | coe k =>
      change e v ∈ Submodule.PosetFiltration.finsuppPrefixSubmodule R k; intro n hkn
      have hlt : (k : WithTop ℕ) < (Order.withTopNatSuccessorOrderIso.symm n).1 := by
        rw [Order.withTopNatSuccessorOrderIso_symm_apply]
        change ((k : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ); exact Nat.cast_lt.mpr (by omega)
      simpa [e, Finsupp.domLCongr_apply] using
        mem_standardIFlag_iff.mp hv (Order.withTopNatSuccessorOrderIso.symm n) hlt
  · intro hw; refine ⟨e.symm w, mem_standardIFlag_iff.mpr fun j hij ↦ ?_, e.apply_symm_apply w⟩
    cases i with
    | top => exact (not_top_lt hij).elim
    | coe k =>
      change w ∈ Submodule.PosetFiltration.finsuppPrefixSubmodule R k at hw
      have hij' : ((k : ℕ) : WithTop ℕ) <
          ((Order.withTopNatSuccessorOrderIso j + 1 : ℕ) : WithTop ℕ) :=
        (Order.coe_eq_succ_withTopNatSuccessorOrderIso j) ▸ hij
      have hlt := Nat.cast_lt.mp hij'
      simpa [e, Finsupp.domLCongr_symm] using hw (Order.withTopNatSuccessorOrderIso j) (by omega)
private theorem map_standardIFlag_le_of_isUpperTriangular {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I]
    {x : ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R}
    (hx : x.IsUpperTriangular) (i : I) :
    (standardIFlag R I i).map (ColFiniteMatrix.toLinearMapEquiv x) ≤ standardIFlag R I i := by
  have hspan := standardIFlag_apply R I i
  rw [hspan, Submodule.map_span, Submodule.span_le, ← hspan]
  rintro _ ⟨_, ⟨m, hmi, rfl⟩, rfl⟩; rw [SetLike.mem_coe, mem_standardIFlag_iff]; intro p hip
  rw [ColFiniteMatrix.toLinearMapEquiv_single_one_apply]
  exact hx p m (Subtype.coe_lt_coe.mp (lt_of_le_of_lt hmi hip))
/-- Ring-level form of Proposition `\label{prop: stab of standard flag is upper triangulars}`:
$g \in \mathrm{GL}_{I_s}(R)$ fixes $E^R$ iff $g \in B_{I_s}(R)$. -/
theorem toLinearEquiv_smul_standardIFlag_eq_iff {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I]
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    ColFiniteMatrix.toLinearEquiv g • standardIFlag R I = standardIFlag R I ↔
      g ∈ upperTriangularSubgroup (Order.SuccessorSubtype I) R := by
  refine ⟨fun h p q hqp ↦ ?_, fun hg ↦ Module.IFlag.ext fun i ↦ le_antisymm ?_ ?_⟩
  · have heq : ((ColFiniteMatrix.toLinearEquiv g • standardIFlag R I) q.1) =
        standardIFlag R I q.1 := congrArg (fun F ↦ F q.1) h
    have hq_mem : Finsupp.single q (1 : R) ∈ standardIFlag R I q.1 :=
      mem_standardIFlag_iff.mpr fun j hj ↦ Finsupp.single_eq_of_ne' (Subtype.coe_ne_coe.mp hj.ne)
    have hg_mem : ColFiniteMatrix.toLinearEquiv g (Finsupp.single q 1) ∈ standardIFlag R I q.1 :=
      heq ▸ ⟨Finsupp.single q 1, hq_mem, rfl⟩
    simpa [ColFiniteMatrix.toLinearEquiv_apply, ColFiniteMatrix.toLinearMapEquiv_single_one_apply]
      using mem_standardIFlag_iff.mp hg_mem p (Subtype.coe_lt_coe.mpr hqp)
  · exact map_standardIFlag_le_of_isUpperTriangular hg i
  · have hinv := map_standardIFlag_le_of_isUpperTriangular (I := I) hg.units_inv i
    have hcomp : ((standardIFlag R I i).map (ColFiniteMatrix.toLinearMapEquiv g.inv)).map
        (ColFiniteMatrix.toLinearEquiv g).toLinearMap = standardIFlag R I i := by
      change ((standardIFlag R I i).map (ColFiniteMatrix.toLinearEquiv g⁻¹).toLinearMap).map
        (ColFiniteMatrix.toLinearEquiv g).toLinearMap = standardIFlag R I i
      rw [← Submodule.map_comp]
      have hid : (ColFiniteMatrix.toLinearEquiv g).toLinearMap.comp
          (ColFiniteMatrix.toLinearEquiv g⁻¹).toLinearMap = LinearMap.id := by
        change (ColFiniteMatrix.toLinearEquiv g * ColFiniteMatrix.toLinearEquiv g⁻¹).toLinearMap =
          LinearMap.id
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hid, Submodule.map_id]
    exact hcomp ▸ Submodule.map_mono hinv
theorem toLinearEquiv_mem_flagStabilizer_standardIFlag_iff {R I : Type*} [CommRing R]
    [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    {g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ} :
    ColFiniteMatrix.toLinearEquiv g ∈ flagStabilizer (standardIFlag R I) ↔
      g ∈ upperTriangularSubgroup (Order.SuccessorSubtype I) R :=
  toLinearEquiv_smul_standardIFlag_eq_iff
/-- Ring-level form of Proposition `\label{prop: naive orbit of the standard flag}`:
$F \in \mathrm{Fl}_I(R)$ lies in the $\mathrm{GL}_{I_s}(R)$-orbit of $E^R$ iff $F$ is successively
free. -/
theorem exists_toLinearEquiv_smul_standardIFlag_eq_iff {R I : Type*} [CommRing R] [LinearOrder I]
    [WellFoundedLT I] [OrderTop I] {F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I} :
    (∃ g : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ,
      ColFiniteMatrix.toLinearEquiv g • standardIFlag R I = F) ↔ F.IsSuccessivelyFree := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ (isSuccessivelyFree_standardIFlag R I).smul _, fun hF ↦ ?_⟩
  by_cases hR : Nontrivial R
  · obtain ⟨e, he⟩ := exists_linearEquiv_smul_eq_of_isSuccessivelyFree
      (Finsupp.basisSingleOne (ι := Order.SuccessorSubtype I) (R := R)) hF
    refine ⟨ColFiniteMatrix.toLinearEquiv.symm e, ?_⟩
    rw [standardIFlag_def, MulEquiv.apply_symm_apply]; exact he
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _ : Subsingleton (Order.SuccessorSubtype I →₀ R) := Module.subsingleton R _
    exact ⟨1, Module.IFlag.ext fun _ ↦ Subsingleton.elim _ _⟩
end StandardFlagRingLevel

namespace AlgebraicGeometry
universe u
section StandardFlagOrbitAndStabilizer
variable (k : Type u) [CommRing k] (I : Type u) [LinearOrder I] [WellFoundedLT I] [OrderTop I]
/-- The standard $I$-flag $E \in \mathrm{Fl}_I(k)$ viewed as a $k$-base point. -/
noncomputable def standardFlagBasePoint : (flagFunctor k I).obj (CommAlgCat.of k k) :=
  standardIFlag k I
@[simp, grind =] theorem basePoint_standardFlagBasePoint (R : CommAlgCat.{u} k) :
    basePoint (flagFunctor k I) (standardFlagBasePoint k I) R = standardIFlag R I :=
  baseChange_standardIFlag (Algebra.ofId k R).toRingHom I
/-- **Proposition**, subgroup level:
$\mathrm{Stab}_{\mathrm{GL}_{I_s}}(E)(R) = B_{I_s}(R)$. -/
theorem stabilizerSubgroup_standardFlagBasePoint (R : CommAlgCat.{u} k) :
    (glFlagAction k I).stabilizerSubgroup (standardFlagBasePoint k I) R =
      upperTriangularSubgroup (Order.SuccessorSubtype I) R := by
  ext g; rw [KGroupAction.mem_stabilizerSubgroup_iff, basePoint_standardFlagBasePoint]
  exact toLinearEquiv_smul_standardIFlag_eq_iff (g := g)
/-- **Proposition**, subfunctor level:
$\mathrm{Stab}_{\mathrm{GL}_{I_s}}(E) = B_{I_s}$ inside $\mathrm{GL}_{I_s}$. -/
theorem stabilizerSubfunctor_standardFlagBasePoint :
    (glFlagAction k I).stabilizerSubfunctor (standardFlagBasePoint k I) =
      upperTriangularSubfunctor k (Order.SuccessorSubtype I) :=
  Subfunctor.ext <| funext fun R ↦ Set.ext fun g ↦
    SetLike.ext_iff.mp (stabilizerSubgroup_standardFlagBasePoint k I R) g
/-- **Proposition**, $k$-group functor
isomorphism $\mathrm{Stab}_{\mathrm{GL}_{I_s}}(E) \cong B_{I_s}$. -/
noncomputable def stabilizerGroupFunctorIsoUpperTriangular :
    (glFlagAction k I).stabilizerGroupFunctor (standardFlagBasePoint k I) ≅
      upperTriangularGroupFunctor k (Order.SuccessorSubtype I) :=
  NatIso.ofComponents
    (fun R ↦ MulEquiv.toGrpIso
      (MulEquiv.subgroupCongr (stabilizerSubgroup_standardFlagBasePoint k I R)))
    (fun {_ _} _ ↦ GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ Subtype.ext rfl)
/-- Subfunctor of $\mathrm{Fl}_I$ consisting of successively free $I$-flags. -/
def successivelyFreeSubfunctor : Subfunctor (flagFunctor k I) where
  obj R := { F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I | F.IsSuccessivelyFree }
  map {R S} φ (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) hF := by
    obtain ⟨g, rfl⟩ := exists_toLinearEquiv_smul_standardIFlag_eq_iff.mpr hF
    have hmap : ((ColFiniteMatrix.toLinearEquiv g • standardIFlag R I).baseChange φ.hom.toRingHom) =
        ColFiniteMatrix.toLinearEquiv (Units.map
          (ColFiniteMatrix.mapRingHom (Order.SuccessorSubtype I) φ.hom.toRingHom).toMonoidHom g) •
          standardIFlag S I := by
      rw [Module.IFlag.baseChange_smul_toLinearEquiv, baseChange_standardIFlag]
    exact exists_toLinearEquiv_smul_standardIFlag_eq_iff.mp ⟨_, hmap.symm⟩
@[simp, grind =] theorem mem_successivelyFreeSubfunctor_iff {R : CommAlgCat.{u} k}
    {F : (flagFunctor k I).obj R} :
    F ∈ (successivelyFreeSubfunctor k I).obj R ↔
      (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I).IsSuccessivelyFree := Iff.rfl
/-- **Proposition**, objectwise form (noting the
harmless subscript typo $\mathrm{GL}_I$ for $\mathrm{GL}_{I_s}$ in the source prose). -/
theorem range_orbitMap_standardFlagBasePoint_obj (R : CommAlgCat.{u} k) :
    (Subfunctor.range ((glFlagAction k I).orbitMap (standardFlagBasePoint k I))).obj R =
      { F : (flagFunctor k I).obj R |
          (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I).IsSuccessivelyFree } := by
  ext F
  change (∃ g, (glFlagAction k I).smul g
      (basePoint (flagFunctor k I) (standardFlagBasePoint k I) R) = F) ↔
    (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I).IsSuccessivelyFree
  rw [basePoint_standardFlagBasePoint]; exact exists_toLinearEquiv_smul_standardIFlag_eq_iff
@[grind =] theorem mem_range_orbitMap_standardFlagBasePoint_iff {R : CommAlgCat.{u} k}
    {F : (flagFunctor k I).obj R} :
    F ∈ (Subfunctor.range ((glFlagAction k I).orbitMap (standardFlagBasePoint k I))).obj R ↔
      (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I).IsSuccessivelyFree :=
  Set.ext_iff.mp (range_orbitMap_standardFlagBasePoint_obj k I R) F
/-- **Proposition**, subfunctor form. -/
theorem range_orbitMap_standardFlagBasePoint :
    Subfunctor.range ((glFlagAction k I).orbitMap (standardFlagBasePoint k I)) =
      successivelyFreeSubfunctor k I :=
  Subfunctor.ext <| funext fun R ↦ range_orbitMap_standardFlagBasePoint_obj k I R
/-- The fppf-orbit $\mathcal{F}_I := \mathrm{Orb}_{\mathrm{GL}_{I_s}}(E) \subseteq \mathrm{Fl}_I$
of the standard $I$-flag. -/
noncomputable def fppfStandardFlagOrbit : Subfunctor (flagFunctor k I) :=
  (glFlagAction k I).fppfOrbit (standardFlagBasePoint k I)
theorem fppfStandardFlagOrbit_eq_fppfSheafify_successivelyFree :
    fppfStandardFlagOrbit k I = fppfSheafifySubfunctor (successivelyFreeSubfunctor k I) := by
  change fppfSheafifySubfunctor (Subfunctor.range
    ((glFlagAction k I).orbitMap (standardFlagBasePoint k I))) = _
  rw [range_orbitMap_standardFlagBasePoint]
/-- Explicit fppf-locally-successively-free description of $\mathcal{F}_I(R)$. -/
@[simp, grind =] theorem mem_fppfStandardFlagOrbit_iff {R : CommAlgCat.{u} k}
    {F : (flagFunctor k I).obj R} :
    F ∈ (fppfStandardFlagOrbit k I).obj R ↔
      ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧
        (((flagFunctor k I).map φ F :
          Module.IFlag S (Order.SuccessorSubtype I →₀ S) I)).IsSuccessivelyFree := by
  rw [fppfStandardFlagOrbit_eq_fppfSheafify_successivelyFree, mem_fppfSheafifySubfunctor_iff]; rfl
theorem isFppfSheaf_fppfStandardFlagOrbit : IsFppfSheaf (fppfStandardFlagOrbit k I).toFunctor :=
  isFppfSheaf_fppfImage ((glFlagAction k I).orbitMap (standardFlagBasePoint k I))
    (isFppfSheaf_generalLinearGroupFunctor k (Order.SuccessorSubtype I)).satisfiesFP1
    (isFppfSheaf_flagFunctor k I)
/-- **Orbit-Stabilizer Theorem for the Standard Flag** (noting the harmless display typo
$\mathrm{Gr}_{I_s} / B_{I_s}$ for $\mathrm{GL}_{I_s} / B_{I_s}$ in the Subsection 7.3 display). -/
theorem isFppfQuotient_fppfStandardFlagOrbit :
    ((glFlagAction k I).stabilizerRightAction (standardFlagBasePoint k I)).IsFppfQuotient
      (fppfStandardFlagOrbit k I).toFunctor
      ((glFlagAction k I).toFppfOrbit (standardFlagBasePoint k I)) :=
  (glFlagAction k I).isFppfQuotient_fppfOrbit (standardFlagBasePoint k I)
    (isFppfSheaf_generalLinearGroupFunctor k (Order.SuccessorSubtype I)).satisfiesFP1
    (isFppfSheaf_flagFunctor k I)
/-- **Orbit-Stabilizer Theorem for $\mathrm{GL}_{I_s} / B_{I_s} \cong \mathcal{F}_I$**:
$\mathcal{F}_I$ is directly the fppf quotient of $\mathrm{GL}_{I_s}$ by `upperTriangularRightAction`
of $B_{I_s}$. -/
theorem isFppfQuotient_upperTriangularRightAction_fppfStandardFlagOrbit :
    (upperTriangularRightAction k (Order.SuccessorSubtype I)).IsFppfQuotient
      (fppfStandardFlagOrbit k I).toFunctor
      ((glFlagAction k I).toFppfOrbit (standardFlagBasePoint k I)) := by
  refine (upperTriangularRightAction k
    (Order.SuccessorSubtype I)).isFppfQuotient_fppfImage_of_fiber_iff
    ((glFlagAction k I).orbitMap (standardFlagBasePoint k I))
    (isFppfSheaf_generalLinearGroupFunctor k (Order.SuccessorSubtype I)).satisfiesFP1
    (isFppfSheaf_flagFunctor k I) fun R g₁ g₂ ↦ ?_
  rw [KGroupAction.orbitMap_app_apply, KGroupAction.orbitMap_app_apply,
    basePoint_standardFlagBasePoint]
  let m₁ : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ := g₁
  let m₂ : (ColFiniteMatrix (Order.SuccessorSubtype I) (Order.SuccessorSubtype I) R)ˣ := g₂
  change ColFiniteMatrix.toLinearEquiv m₁ • standardIFlag R I =
      ColFiniteMatrix.toLinearEquiv m₂ • standardIFlag R I ↔
    ∃ b : upperTriangularSubgroup (Order.SuccessorSubtype I) R, (m₁ * b.1⁻¹ : _) = m₂
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · have hmem : m₁⁻¹ * m₂ ∈ upperTriangularSubgroup (Order.SuccessorSubtype I) R := by
      rw [← toLinearEquiv_smul_standardIFlag_eq_iff, map_mul, mul_smul, ← heq, ← mul_smul,
        ← map_mul, inv_mul_cancel, map_one, one_smul]
    exact ⟨⟨(m₁⁻¹ * m₂)⁻¹, (upperTriangularSubgroup _ R).inv_mem hmem⟩, by simp⟩
  · rw [← hb, map_mul, mul_smul,
      toLinearEquiv_smul_standardIFlag_eq_iff.mpr ((upperTriangularSubgroup _ R).inv_mem b.2)]
/-- Canonical isomorphism $Q \cong \mathcal{F}_I$ from any fppf quotient $Q = \mathrm{GL}_{I_s} /
B_{I_s}$ to $\mathcal{F}_I$. -/
noncomputable def fppfStandardFlagOrbitIsoQuotient {Q : KFunctor k}
    {π : (generalLinearGroupFunctor k (Order.SuccessorSubtype I)).toKFunctor ⟶ Q}
    (hQ : (upperTriangularRightAction k (Order.SuccessorSubtype I)).IsFppfQuotient Q π) :
    Q ≅ (fppfStandardFlagOrbit k I).toFunctor :=
  hQ.iso (isFppfQuotient_upperTriangularRightAction_fppfStandardFlagOrbit k I)
end StandardFlagOrbitAndStabilizer
end AlgebraicGeometry
end Papers.arxiv_2112_00327
