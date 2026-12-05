module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13887.Defs
public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoid
public import PaperLib.Geometry.Manifold.VBGroupoid.Basic

/-!
# Groupoids, Double Groupoids, and Material Double Groupoids

Formalizes Sections 4.1–4.3 of Marcelo Epstein, *Double groupoids in the theory of material
uniformity* (`arXiv:2112.13887v1`), under standard Lean axioms.

Composition convention: `main.tex:323` composes arrows in function-application order (`u v` when
`α(u) = β(v)`), whereas Mathlib's `CategoryTheory` uses diagrammatic order (`v ≫ u` for
`v : X ⟶ Y`, `u : Y ⟶ Z`), matching `ContinuousLinearEquiv.trans` on `OneJetObj`.

* **§4.1 (`main.tex:317–370`)**: `IsTransitive`, vertex-group conjugacy for `ConstitutiveLaw`,
  `PairObj ≌ PairGroupoid`, and the `ex:pair` erratum witness (`main.tex:369`).
* **§4.2 (`main.tex:372–552`)**: `scoped instance` `DoubleGroupoid (TransposeDouble D)`,
  `fig:transpose` boundary exchange, `CoarseDouble`/`SquareDouble` slimness/filling, and
  `PairDoubleObj` (`ex:pairdouble`).
* **§4.3 (`main.tex:549, 554–563, 596`)**: `materialDoubleGroupoid`,
  `constitutiveDoubleGroupoid`, `double1_comm_iff`, and `core_transitive_iff_composite_isUniform`.
-/

public section

open CategoryTheory StrictDoubleCategory

namespace Papers.arxiv_2112_13887

/-! ### Groupoids, transitivity, and vertex group conjugacy (`main.tex:317–368`) -/

section TransitiveGroupoids

/-- A groupoid `G` is transitive if all pairs of objects have an arrow (`main.tex:323`). -/
def IsTransitive (G : Type*) [Groupoid G] : Prop := ∀ x y : G, Nonempty (x ⟶ y)

theorem isTransitive_def (G : Type*) [Groupoid G] :
    IsTransitive G = ∀ x y : G, Nonempty (x ⟶ y) := by rfl

@[simp] theorem isTransitive_iff (G : Type*) [Groupoid G] :
    IsTransitive G ↔ ∀ x y : G, Nonempty (x ⟶ y) := by rfl

/-- In a transitive groupoid, all vertex groups are mutually conjugate (`main.tex:365`). -/
theorem vertexGroupIsom_of_transitive {G : Type*} [Groupoid G] (hG : IsTransitive G) (x y : G) :
    ∃ (f : x ⟶ y) (e : (x ⟶ x) ≃* (y ⟶ y)),
      ∀ γ : x ⟶ x, e γ = CategoryTheory.inv f ≫ γ ≫ f := by
  obtain ⟨f⟩ := hG x y
  exact ⟨f, Groupoid.vertexGroupIsomOfMap f, fun γ ↦
    (Groupoid.vertexGroupIsomOfMap_apply f γ).trans (by rw [Groupoid.inv_eq_inv])⟩

end TransitiveGroupoids

section ConstitutiveGroupoid

open OneJetObj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V Stress : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Material uniformity of `T` iff `T.materialSubgroupoid` is transitive (`main.tex:365`). -/
theorem isUniform_iff_isTransitive (T : ConstitutiveLaw I M V Stress) :
    T.IsUniform ↔ IsTransitive T.materialSubgroupoid.objs := by
  rw [T.isUniform_iff_nonempty_hom, isTransitive_iff]
  exact ⟨fun h ⟨x, _⟩ ⟨y, _⟩ ↦ h x y,
    fun h x y ↦ h ⟨x, T.mem_materialSubgroupoid_objs x⟩ ⟨y, T.mem_materialSubgroupoid_objs y⟩⟩

/-- Conjugation by a material isomorphism preserves local symmetry (`main.tex:365`). -/
theorem isSymmetryAt_conj_iff_of_isMaterialIso (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g)
    (h : TangentSpace I x.as ≃L[ℝ] TangentSpace I x.as) :
    T.IsSymmetryAt y.as ((toCLE g).symm.trans (h.trans (toCLE g))) ↔ T.IsSymmetryAt x.as h := by
  rw [ConstitutiveLaw.isMaterialIso_iff] at hg
  simp only [ConstitutiveLaw.isSymmetryAt_iff]
  constructor
  · intro hy F
    have hL : ((toCLE g).symm.trans (h.trans (toCLE g))).trans ((toCLE g).symm.trans F) =
        (toCLE g).symm.trans (h.trans F) := by ext v; simp
    have h1 := hy ((toCLE g).symm.trans F)
    rw [hL, ← hg, show (toCLE g).trans ((toCLE g).symm.trans (h.trans F)) = h.trans F by
      ext v; simp, ← hg, show (toCLE g).trans ((toCLE g).symm.trans F) = F by ext v; simp] at h1
    exact h1
  · intro hx F
    have hc : (toCLE g).trans (((toCLE g).symm.trans (h.trans (toCLE g))).trans F) =
        h.trans ((toCLE g).trans F) := by ext v; simp
    rw [← hg, hc, hx, hg]

/-- Forward transfer of local material symmetry along a material isomorphism `g : x ⟶ y`. -/
theorem isSymmetryAt_conj_of_isMaterialIso (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g)
    {h : TangentSpace I x.as ≃L[ℝ] TangentSpace I x.as} (hh : T.IsSymmetryAt x.as h) :
    T.IsSymmetryAt y.as ((toCLE g).symm.trans (h.trans (toCLE g))) :=
  (isSymmetryAt_conj_iff_of_isMaterialIso T hg h).mpr hh

/-- Conjugation isomorphism between vertex subgroups of `T.materialSubgroupoid` along a material
isomorphism `g : x ⟶ y` (`main.tex:365`). -/
noncomputable def vertexSubgroupIsoOfIsMaterialIso (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g) :
    T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs x) ≃*
      T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs y) where
  toFun γ := ⟨CategoryTheory.inv g ≫ γ.1 ≫ g, by
    rw [← Groupoid.inv_eq_inv]
    exact T.materialSubgroupoid.mul
      (T.materialSubgroupoid.inv ((T.mem_materialSubgroupoid_arrows g).mpr hg))
      (T.materialSubgroupoid.mul γ.2 ((T.mem_materialSubgroupoid_arrows g).mpr hg))⟩
  invFun δ := ⟨g ≫ δ.1 ≫ CategoryTheory.inv g, by
    rw [← Groupoid.inv_eq_inv]
    exact T.materialSubgroupoid.mul ((T.mem_materialSubgroupoid_arrows g).mpr hg)
      (T.materialSubgroupoid.mul δ.2
        (T.materialSubgroupoid.inv ((T.mem_materialSubgroupoid_arrows g).mpr hg)))⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv δ := Subtype.ext (by simp)
  map_mul' γ₁ γ₂ := Subtype.ext (by
    change CategoryTheory.inv g ≫ (γ₁.1 ≫ γ₂.1) ≫ g =
      (CategoryTheory.inv g ≫ γ₁.1 ≫ g) ≫ (CategoryTheory.inv g ≫ γ₂.1 ≫ g); simp)

@[simp] theorem vertexSubgroupIsoOfIsMaterialIso_apply (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g)
    (γ : T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs x)) :
    (vertexSubgroupIsoOfIsMaterialIso T hg γ : y ⟶ y) =
      CategoryTheory.inv g ≫ γ.1 ≫ g := by rfl

@[simp] theorem vertexSubgroupIsoOfIsMaterialIso_symm_apply (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g)
    (δ : T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs y)) :
    ((vertexSubgroupIsoOfIsMaterialIso T hg).symm δ : x ⟶ x) =
      g ≫ δ.1 ≫ CategoryTheory.inv g := by rfl

/-- Conjugation by `g : x ⟶ y` maps the vertex subgroup of `T.materialSubgroupoid` at `x` onto
the vertex subgroup at `y`. -/
theorem vertexSubgroup_map_conj_of_isMaterialIso (T : ConstitutiveLaw I M V Stress)
    {x y : OneJetObj I M} {g : x ⟶ y} (hg : T.IsMaterialIso g) :
    (T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs x)).map
        (Groupoid.vertexGroupIsomOfMap g).toMonoidHom =
      T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs y) := by
  have hg' := (T.mem_materialSubgroupoid_arrows g).mpr hg
  ext δ; simp only [Subgroup.mem_map]; constructor
  · rintro ⟨γ, hγ, rfl⟩
    change (Groupoid.vertexGroupIsomOfMap g) γ ∈ T.materialSubgroupoid.arrows y y
    rw [Groupoid.vertexGroupIsomOfMap_apply]
    exact T.materialSubgroupoid.mul (T.materialSubgroupoid.inv hg')
      (T.materialSubgroupoid.mul hγ hg')
  · intro hδ
    refine ⟨g ≫ δ ≫ CategoryTheory.inv g, ?_, ?_⟩
    · change g ≫ δ ≫ CategoryTheory.inv g ∈ T.materialSubgroupoid.arrows x x
      rw [← Groupoid.inv_eq_inv]
      exact T.materialSubgroupoid.mul hg'
        (T.materialSubgroupoid.mul hδ (T.materialSubgroupoid.inv hg'))
    · change (Groupoid.vertexGroupIsomOfMap g) (g ≫ δ ≫ CategoryTheory.inv g) = δ
      rw [Groupoid.vertexGroupIsomOfMap_apply, Groupoid.inv_eq_inv]; simp

/-- In a uniform law `T`, all vertex symmetry subgroups are conjugate (`main.tex:365`). -/
theorem vertexSubgroup_conj_of_isUniform (T : ConstitutiveLaw I M V Stress) (hT : T.IsUniform)
    (x y : OneJetObj I M) :
    ∃ g : x ⟶ y, T.IsMaterialIso g ∧
      (T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs x)).map
          (Groupoid.vertexGroupIsomOfMap g).toMonoidHom =
        T.materialSubgroupoid.vertexSubgroup (T.mem_materialSubgroupoid_objs y) := by
  rw [T.isUniform_iff_nonempty_hom] at hT
  obtain ⟨⟨g, hg'⟩⟩ := hT x y
  have hg := (T.mem_materialSubgroupoid_arrows g).mp hg'
  exact ⟨g, hg, vertexSubgroup_map_conj_of_isMaterialIso T hg⟩

end ConstitutiveGroupoid

/-! ### Example 4.1: The pair groupoid and erratum witness (`ex:pair`, `main.tex:369–370`) -/

section PairGroupoidSection

/-- Thin object wrapper for the pair groupoid over `B` (`ex:pair`, `main.tex:369`). -/
@[ext]
structure PairObj (B : Type*) where
  /-- Wrap an object `x : B` as an object of the pair groupoid. -/
  mk ::
  /-- Underlying point in `B`. -/
  as : B

namespace PairObj

@[simp] theorem mk_as {B : Type*} (x : PairObj B) : mk x.as = x := rfl

/-- Category structure on `PairObj B` with `Hom x y := {p : B × B // p.2 = x.as ∧ p.1 = y.as}`
(second projection = source `x`, first projection = target `y`) and `(y, x) ≫ (z, y) = (z, x)`. -/
instance instCategory {B : Type*} : Category (PairObj B) where
  Hom x y := {p : B × B // p.2 = x.as ∧ p.1 = y.as}
  id x := ⟨(x.as, x.as), rfl, rfl⟩
  comp p q := ⟨(q.1.1, p.1.2), p.2.1, q.2.2⟩
  id_comp p := Subtype.ext (Prod.ext rfl p.2.1.symm)
  comp_id p := Subtype.ext (Prod.ext p.2.2.symm rfl)
  assoc _ _ _ := Subtype.ext (Prod.ext rfl rfl)

/-- Groupoid structure on `PairObj B` with `inv (y, x) = (x, y)` (`ex:pair`, `main.tex:369`). -/
instance instGroupoid {B : Type*} : Groupoid (PairObj B) where
  inv p := ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩
  inv_comp p := Subtype.ext (Prod.ext p.2.2 p.2.2)
  comp_inv p := Subtype.ext (Prod.ext p.2.1 p.2.1)

/-- Canonical arrow `(y.as, x.as) : x ⟶ y` in `PairObj B`. -/
@[expose] def ofPair {B : Type*} (x y : PairObj B) : x ⟶ y := ⟨(y.as, x.as), rfl, rfl⟩

/-- Underlying ordered pair `B × B` of a morphism in `PairObj B`. -/
@[expose] def toPair {B : Type*} {x y : PairObj B} (p : x ⟶ y) : B × B := p.1

/-- Uniqueness of morphisms between any two objects of `PairObj B`. -/
instance instSubsingletonHom {B : Type*} (x y : PairObj B) : Subsingleton (x ⟶ y) :=
  ⟨fun p q ↦ Subtype.ext (Prod.ext (p.2.2.trans q.2.2.symm) (p.2.1.trans q.2.1.symm))⟩

theorem toPair_eq {B : Type*} {x y : PairObj B} (p : x ⟶ y) : toPair p = (y.as, x.as) :=
  Prod.ext p.2.2 p.2.1

@[simp] theorem toPair_ofPair {B : Type*} (x y : PairObj B) :
    toPair (ofPair x y) = (y.as, x.as) := rfl

@[simp] theorem toPair_id {B : Type*} (x : PairObj B) : toPair (𝟙 x) = (x.as, x.as) := rfl

@[simp] theorem toPair_comp {B : Type*} {x y z : PairObj B} (p : x ⟶ y) (q : y ⟶ z) :
    toPair (p ≫ q) = ((toPair q).1, (toPair p).2) := rfl

@[simp] theorem toPair_inv {B : Type*} {x y : PairObj B} (p : x ⟶ y) :
    toPair (CategoryTheory.inv p) = ((toPair p).2, (toPair p).1) := by
  rw [← Groupoid.inv_eq_inv]; rfl

end PairObj

/-- Equivalence of groupoids between `PairObj B` and `PaperLib`'s `PairGroupoid B`. -/
def pairObjEquivPairGroupoid (B : Type*) : PairObj B ≌ PairGroupoid B where
  functor := { obj := fun x ↦ ⟨x.as⟩, map := fun _ ↦ PUnit.unit }
  inverse :=
    { obj := fun x ↦ PairObj.mk x.val
      map := fun {x y} _ ↦ PairObj.ofPair (PairObj.mk x.val) (PairObj.mk y.val) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- The pair groupoid `PairObj B` is transitive (`ex:pair`, `main.tex:369`). -/
theorem pairObj_isTransitive (B : Type*) : IsTransitive (PairObj B) :=
  fun x y ↦ ⟨PairObj.ofPair x y⟩

/-- Every vertex group of `PairObj B` is trivial (`ex:pair`, `main.tex:369`). -/
theorem pairObj_vertexGroup_subsingleton (B : Type*) (x : PairObj B) : Subsingleton (x ⟶ x) :=
  PairObj.instSubsingletonHom x x

/-- Every element of a vertex group of `PairObj B` equals the identity. -/
theorem pairObj_vertexGroup_eq_one (B : Type*) (x : PairObj B) (γ : x ⟶ x) : γ = 1 :=
  Subsingleton.elim γ 1

/-- Erratum witness for `ex:pair` (`main.tex:369`): if `α((Y, X)) = Y` and `β((Y, X)) = X` while
requiring `α(u) = β(v)` (`main.tex:323`), then `(Z, Y)` and `(Y, X)` fail composability whenever
`Z ≠ X`. -/
theorem pairGroupoid_erratum_not_composable {B : Type*} {X Y Z : B} (hZX : Z ≠ X) :
    let α : B × B → B := Prod.fst
    let β : B × B → B := Prod.snd
    α (Z, Y) ≠ β (Y, X) := hZX

/-- Concrete `Fin 2` witness contrasting the inverted text formula `α((Y, X)) = Y`,
`β((Y, X)) = X` with the footnote convention `α((Y, X)) = X`, `β((Y, X)) = Y` (`main.tex:369`). -/
theorem pairGroupoid_erratum_witness :
    ∃ X Y Z : Fin 2,
      Prod.fst (Z, Y) ≠ Prod.snd (Y, X) ∧ Prod.snd (Z, Y) = Prod.fst (Y, X) :=
  ⟨0, 1, 1, by decide, rfl⟩

end PairGroupoidSection

/-! ### Double groupoids and transpose (`main.tex:372–550`, `dg1`–`dg7`, `fig:transpose`) -/

section TransposeDoubleGroupoid

/-- Scoped vertical groupoid structure on `TransposeDouble D` via horizontal inverses in `D`. -/
scoped instance instGroupoidTransposeDouble {D : Type*} [DoubleGroupoid D] :
    Groupoid (TransposeDouble D) where
  inv M := DoubleGroupoid.hInv (D := D) M
  inv_comp M := DoubleGroupoid.hInv_hComp (D := D) M
  comp_inv M := DoubleGroupoid.hComp_hInv (D := D) M

/-- Scoped `DoubleGroupoid` on `TransposeDouble D` (`fig:transpose`, `main.tex:511–547`). -/
scoped instance instDoubleGroupoidTransposeDouble {D : Type*} [DoubleGroupoid D] :
    DoubleGroupoid (TransposeDouble D) where
  hInv u := Groupoid.inv (obj := D) u
  hInv_hComp u := Groupoid.inv_comp (obj := D) u
  hComp_hInv u := Groupoid.comp_inv (obj := D) u
  vInvSq α := DoubleGroupoid.hInvSq (D := D) α
  vInvSq_vCompSq α := DoubleGroupoid.hInvSq_hCompSq (D := D) α
  vCompSq_vInvSq α := DoubleGroupoid.hCompSq_hInvSq (D := D) α
  hInvSq α := DoubleGroupoid.vInvSq (D := D) α
  hInvSq_hCompSq α := DoubleGroupoid.vInvSq_vCompSq (D := D) α
  hCompSq_hInvSq α := DoubleGroupoid.vCompSq_vInvSq (D := D) α

section TransposeExchange

variable {D : Type*} [DoubleGroupoid D]

/-- Vertical morphisms in `TransposeDouble D` are proarrows of `D` (`fig:transpose`). -/
theorem transpose_hom_eq (a b : TransposeDouble D) : (a ⟶ b) = Pro a.as b.as := rfl

/-- Horizontal proarrows in `TransposeDouble D` are morphisms of `D` (`fig:transpose`). -/
theorem transpose_pro_eq (a b : TransposeDouble D) : Pro a b = (a.as ⟶ b.as) := rfl

/-- Boundary-exchange identity for squares (`fig:transpose`, swapping corners `X` and `Y`). -/
theorem transpose_sq_eq {a b a' b' : TransposeDouble D}
    (u : Pro a b) (M : a ⟶ a') (N : b ⟶ b') (v : Pro a' b') :
    Sq u M N v = Sq (D := D) M u v N := rfl

theorem transpose_vIdSq {a b : TransposeDouble D} (u : Pro a b) :
    vIdSq u = hIdSq (D := D) u := rfl

theorem transpose_hIdSq {a b : TransposeDouble D} (M : a ⟶ b) :
    hIdSq M = vIdSq (D := D) M := rfl

/-- Vertical square composition in `TransposeDouble D` is horizontal composition in `D`. -/
theorem transpose_vCompSq {a b a' b' a'' b'' : TransposeDouble D}
    {u : Pro a b} {v : Pro a' b'} {w : Pro a'' b''}
    {M : a ⟶ a'} {N : b ⟶ b'} {M' : a' ⟶ a''} {N' : b' ⟶ b''}
    (α : Sq u M N v) (γ : Sq v M' N' w) :
    vCompSq α γ = hCompSq (D := D) α γ := rfl

/-- Horizontal square composition in `TransposeDouble D` is vertical composition in `D`. -/
theorem transpose_hCompSq {a b c a' b' c' : TransposeDouble D}
    {u : Pro a b} {w : Pro b c} {v : Pro a' b'} {v' : Pro b' c'}
    {M : a ⟶ a'} {N : b ⟶ b'} {P : c ⟶ c'}
    (α : Sq u M N v) (β : Sq w N P v') :
    hCompSq α β = vCompSq (D := D) α β := rfl

theorem transpose_vInvSq {a b a' b' : TransposeDouble D}
    {u : Pro a b} {v : Pro a' b'} {M : a ⟶ a'} {N : b ⟶ b'} (α : Sq u M N v) :
    DoubleGroupoid.vInvSq α = DoubleGroupoid.hInvSq (D := D) α := rfl

theorem transpose_hInvSq {a b a' b' : TransposeDouble D}
    {u : Pro a b} {v : Pro a' b'} {M : a ⟶ a'} {N : b ⟶ b'} (α : Sq u M N v) :
    DoubleGroupoid.hInvSq α = DoubleGroupoid.vInvSq (D := D) α := rfl

end TransposeExchange

/-- Slimness is invariant under transposition `D ↦ TransposeDouble D`. -/
theorem transpose_isSlim_iff (D : Type*) [DoubleGroupoid D] :
    DoubleGroupoid.IsSlim (TransposeDouble D) ↔ DoubleGroupoid.IsSlim D := by
  rw [DoubleGroupoid.isSlim_iff, DoubleGroupoid.isSlim_iff]
  exact ⟨fun h a b a' b' M u v M' ↦ @h ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ u M M' v,
    fun h a b a' b' u M N v ↦ @h a.as a'.as b.as b'.as M u v N⟩

/-- Corner filling (`dg7`, `main.tex:496–507`) is invariant under transposition. -/
theorem transpose_hasFillingCondition_iff (D : Type*) [DoubleGroupoid D] :
    DoubleGroupoid.HasFillingCondition (TransposeDouble D) ↔
      DoubleGroupoid.HasFillingCondition D := by
  rw [DoubleGroupoid.hasFillingCondition_iff, DoubleGroupoid.hasFillingCondition_iff]
  exact ⟨fun h a b a' M u ↦ let ⟨b', N, v, ⟨α⟩⟩ := @h ⟨a⟩ ⟨a'⟩ ⟨b⟩ u M; ⟨b'.as, v, N, ⟨α⟩⟩,
    fun h a b a' u M ↦ let ⟨b', v, N, ⟨α⟩⟩ := h M u; ⟨⟨b'⟩, N, v, ⟨α⟩⟩⟩

/-- Slimness and corner-filling characterization on `CoarseDouble` (`main.tex:509`). -/
theorem coarseDouble_isSlim_and_filling_iff (V H : Type*) [Groupoid V] [Groupoid H] (φ : V → H) :
    DoubleGroupoid.IsSlim (CoarseDouble V H φ) ∧
      (DoubleGroupoid.HasFillingCondition (CoarseDouble V H φ) ↔
        ∀ {a b a' : V}, (φ a ⟶ φ b) → (a ⟶ a') →
          ∃ b' : V, Nonempty (b ⟶ b') ∧ Nonempty (φ a' ⟶ φ b')) :=
  ⟨CoarseDouble.isSlim, CoarseDouble.hasFillingCondition_iff⟩

/-- `SquareDouble G` is slim and satisfies the filling condition (`main.tex:496–509`). -/
theorem squareDouble_isSlim_and_filling (G : Type*) [Groupoid G] :
    DoubleGroupoid.IsSlim (SquareDouble G) ∧
      DoubleGroupoid.HasFillingCondition (SquareDouble G) :=
  ⟨SquareDouble.isSlim, SquareDouble.hasFillingCondition⟩

/-- The natural strict double functor `D → CoarseDouble D (HorGroupoid D) HorGroupoid.mk`
(`main.tex:509`) is injective on squares iff `D` is slim
(`DoubleGroupoid.isSlim_iff_injective_toCoarse`). -/
theorem doubleGroupoid_toCoarse_injective_iff_isSlim (D : Type*) [DoubleGroupoid D] :
    (∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
      Function.Injective (fun α : Sq M u v M' ↦ (DoubleGroupoid.toCoarse D).mapSq α)) ↔
      DoubleGroupoid.IsSlim D :=
  (DoubleGroupoid.isSlim_iff_injective_toCoarse D).symm

/-- Without slimness, the natural strict double functor `DoubleGroupoid.toCoarse D` (`main.tex:509`)
fails injectivity on squares by collapsing distinct squares with common boundaries. -/
theorem nonSlim_toCoarse_not_injective (D : Type*) [DoubleGroupoid D]
    (h : ¬ DoubleGroupoid.IsSlim D) :
    ∃ (a b a' b' : D) (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b')
      (α β : Sq M u v M'),
      α ≠ β ∧ (DoubleGroupoid.toCoarse D).mapSq α = (DoubleGroupoid.toCoarse D).mapSq β := by
  by_contra hnone
  apply h
  rw [DoubleGroupoid.isSlim_iff_injective_toCoarse]
  intro a b a' b' M u v M' α β heq
  by_contra hne
  exact hnone ⟨a, b, a', b', M, u, v, M', α, β, hne, heq⟩

/-- One-object double groupoid whose side groupoids are `PUnit` and whose squares are `ℤ` under
addition (`0` as units, negation as inverses), serving as a non-slim counterexample to the
unqualified inclusion claim of `main.tex:509`. -/
structure IntSqObj where
  /-- Unique object of `IntSqObj`. -/
  mk ::

namespace IntSqObj

/-- Trivial vertical category on `IntSqObj`. -/
instance instCategory : Category IntSqObj where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Trivial vertical groupoid on `IntSqObj`. -/
instance instGroupoid : Groupoid IntSqObj where
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Additive `ℤ`-squares `StrictDoubleCategory` on `IntSqObj`. -/
instance instStrictDoubleCategory : StrictDoubleCategory IntSqObj where
  Pro _ _ := Unit
  hId _ := ()
  hComp _ _ := ()
  hId_hComp _ := rfl
  hComp_hId _ := rfl
  hComp_assoc _ _ _ := rfl
  Sq _ _ _ _ := ℤ
  vIdSq _ := (0 : ℤ)
  vCompSq α γ := α + γ
  vIdSq_vCompSq α := heq_of_eq (zero_add α)
  vCompSq_vIdSq α := heq_of_eq (add_zero α)
  vCompSq_assoc α β γ := heq_of_eq (add_assoc α β γ)
  hIdSq _ := (0 : ℤ)
  hIdSq_id _ := rfl
  hIdSq_comp _ _ := (zero_add (0 : ℤ)).symm
  hCompSq α β := α + β
  hIdSq_hCompSq α := heq_of_eq (zero_add α)
  hCompSq_hIdSq α := heq_of_eq (add_zero α)
  hCompSq_assoc α β γ := heq_of_eq (add_assoc α β γ)
  hCompSq_vIdSq _ _ := (zero_add (0 : ℤ)).symm
  interchange α₁ α₂ γ₁ γ₂ := add_add_add_comm α₁ α₂ γ₁ γ₂

/-- Double groupoid structure on `IntSqObj`. -/
instance instDoubleGroupoid : DoubleGroupoid IntSqObj where
  hInv _ := ()
  hInv_hComp _ := rfl
  hComp_hInv _ := rfl
  vInvSq α := let n : ℤ := α; -n
  vInvSq_vCompSq α := let n : ℤ := α; heq_of_eq (neg_add_cancel n)
  vCompSq_vInvSq α := let n : ℤ := α; heq_of_eq (add_neg_cancel n)
  hInvSq α := let n : ℤ := α; -n
  hInvSq_hCompSq α := let n : ℤ := α; heq_of_eq (neg_add_cancel n)
  hCompSq_hInvSq α := let n : ℤ := α; heq_of_eq (add_neg_cancel n)

end IntSqObj

/-- Counterexample to `main.tex:509`: `IntSqObj` is a valid non-slim double groupoid whose
comparison functor `DoubleGroupoid.toCoarse IntSqObj` collapses distinct squares `0 ≠ 1 : ℤ` to
`()`. -/
theorem intSqObj_not_isSlim_and_toCoarse_not_injective :
    ¬ DoubleGroupoid.IsSlim IntSqObj ∧
      ∃ (α β : Sq (hId IntSqObj.mk) (𝟙 IntSqObj.mk) (𝟙 IntSqObj.mk) (hId IntSqObj.mk)),
        α ≠ β ∧
          (DoubleGroupoid.toCoarse IntSqObj).mapSq α =
            (DoubleGroupoid.toCoarse IntSqObj).mapSq β := by
  refine ⟨fun hslim ↦ ?_, (0 : ℤ), (1 : ℤ), Int.zero_ne_one, rfl⟩
  have heq : (0 : ℤ) = (1 : ℤ) :=
    hslim.sq_eq (M := hId IntSqObj.mk) (u := 𝟙 IntSqObj.mk) (v := 𝟙 IntSqObj.mk)
      (M' := hId IntSqObj.mk) (0 : ℤ) (1 : ℤ)
  exact absurd heq (by decide)

end TransposeDoubleGroupoid

/-! ### Example 4.2: The pair double groupoid (`ex:pairdouble`, `main.tex:551–552`) -/

section PairDoubleGroupoid

/-- Object carrier of the pair double groupoid `□(B², B²)` (`ex:pairdouble`, `main.tex:551`). -/
abbrev PairDoubleObj (B : Type*) := CoarseDouble (PairObj B) (PairObj B) id

/-- Dependent tuple of a square `𝔸` in `PairDoubleObj B` with corners `(W, X, Y, Z)` and
boundaries `s = α̃_V(𝔸)`, `ŝ = α̃_H(𝔸)`, `t̂ = β̃_H(𝔸)`, `t = β̃_V(𝔸)`. -/
abbrev PairDoubleSquare (B : Type*) :=
  Σ (W X Y Z : PairDoubleObj B) (s : Pro W Y) (sHat : W ⟶ X) (tHat : Y ⟶ Z) (t : Pro X Z),
    Sq s sHat tHat t

/-- Explicit bijection between squares of `PairDoubleObj B` and corner quadruples
`(W, X, Y, Z) : B × B × B × B` (`ex:pairdouble`, `main.tex:551`). -/
def pairDoubleSquareEquiv (B : Type*) : PairDoubleSquare B ≃ B × B × B × B where
  toFun A := (A.1.as.as, A.2.1.as.as, A.2.2.1.as.as, A.2.2.2.1.as.as)
  invFun p :=
    ⟨⟨⟨p.1⟩⟩, ⟨⟨p.2.1⟩⟩, ⟨⟨p.2.2.1⟩⟩, ⟨⟨p.2.2.2⟩⟩,
      PairObj.ofPair ⟨p.1⟩ ⟨p.2.2.1⟩, PairObj.ofPair ⟨p.1⟩ ⟨p.2.1⟩,
      PairObj.ofPair ⟨p.2.2.1⟩ ⟨p.2.2.2⟩, PairObj.ofPair ⟨p.2.1⟩ ⟨p.2.2.2⟩, PUnit.unit⟩
  left_inv := by
    rintro ⟨⟨⟨W⟩⟩, ⟨⟨X⟩⟩, ⟨⟨Y⟩⟩, ⟨⟨Z⟩⟩, s, sHat, tHat, t, ⟨⟩⟩
    obtain rfl := (PairObj.instSubsingletonHom ⟨W⟩ ⟨Y⟩).elim s (PairObj.ofPair ⟨W⟩ ⟨Y⟩)
    obtain rfl := (PairObj.instSubsingletonHom ⟨W⟩ ⟨X⟩).elim sHat (PairObj.ofPair ⟨W⟩ ⟨X⟩)
    obtain rfl := (PairObj.instSubsingletonHom ⟨Y⟩ ⟨Z⟩).elim tHat (PairObj.ofPair ⟨Y⟩ ⟨Z⟩)
    obtain rfl := (PairObj.instSubsingletonHom ⟨X⟩ ⟨Z⟩).elim t (PairObj.ofPair ⟨X⟩ ⟨Z⟩)
    rfl
  right_inv _ := rfl

/-- Boundary identification matching `main.tex:551` verbatim:
`α̃_V(𝔸) = (Y, W)`, `β̃_V(𝔸) = (Z, X)`, `α̃_H(𝔸) = (X, W)`, and `β̃_H(𝔸) = (Z, Y)`. -/
theorem pairDoubleSquare_boundaries {B : Type*} (A : PairDoubleSquare B) :
    let (W, X, Y, Z) := pairDoubleSquareEquiv B A
    PairObj.toPair A.2.2.2.2.1 = (Y, W) ∧ PairObj.toPair A.2.2.2.2.2.2.2.1 = (Z, X) ∧
      PairObj.toPair A.2.2.2.2.2.1 = (X, W) ∧ PairObj.toPair A.2.2.2.2.2.2.1 = (Z, Y) := by
  rcases A with ⟨W, X, Y, Z, s, sHat, tHat, t, _⟩
  exact ⟨PairObj.toPair_eq s, PairObj.toPair_eq t, PairObj.toPair_eq sHat, PairObj.toPair_eq tHat⟩

/-- The pair double groupoid `PairDoubleObj B` is slim. -/
theorem pairDoubleObj_isSlim (B : Type*) : DoubleGroupoid.IsSlim (PairDoubleObj B) :=
  CoarseDouble.isSlim

/-- The pair double groupoid `PairDoubleObj B` satisfies the corner filling condition. -/
theorem pairDoubleObj_hasFillingCondition (B : Type*) :
    DoubleGroupoid.HasFillingCondition (PairDoubleObj B) :=
  CoarseDouble.hasFillingCondition_of_ver_nonempty (pairObj_isTransitive B)

end PairDoubleGroupoid

/-! ### Material double groupoid of a composite (`main.tex:554–563`, `double1`) -/

section MaterialDoubleGroupoid

open OneJetObj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Material double groupoid of two wide subgroupoids `H₁, H₂ ≤ Π¹(M, M)` (`main.tex:556`). -/
abbrev materialDoubleGroupoid (H₁ H₂ : Subgroupoid (OneJetObj I M))
    (h₁ : H₁.IsWide) (h₂ : H₂.IsWide) :=
  CommutingSubdouble H₁ H₂ h₁ h₂

/-- Every material double groupoid is slim. -/
theorem materialDoubleGroupoid_isSlim (H₁ H₂ : Subgroupoid (OneJetObj I M))
    (h₁ : H₁.IsWide) (h₂ : H₂.IsWide) :
    DoubleGroupoid.IsSlim (materialDoubleGroupoid H₁ H₂ h₁ h₂) :=
  CommutingSubdouble.isSlim

/-- Diagrammatic form of `double1`: `Sq s ŝ t̂ t` is inhabited iff `ŝ.1 ≫ t.1 = s.1 ≫ t̂.1`. -/
theorem double1_comm_comp_iff {H₁ H₂ : Subgroupoid (OneJetObj I M)}
    {h₁ : H₁.IsWide} {h₂ : H₂.IsWide}
    {W X Y Z : materialDoubleGroupoid H₁ H₂ h₁ h₂}
    (s : Pro W Y) (t : Pro X Z) (sHat : W ⟶ X) (tHat : Y ⟶ Z) :
    Nonempty (Sq s sHat tHat t) ↔ sHat.1 ≫ t.1 = s.1 ≫ tHat.1 :=
  ⟨fun ⟨α⟩ ↦ α.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Commutation condition `double1` (`main.tex:558`, `t ŝ = t̂ s` in Epstein's function
composition order, i.e., `ŝ ≫ t = s ≫ t̂` in diagrammatic order). -/
theorem double1_comm_iff {H₁ H₂ : Subgroupoid (OneJetObj I M)} {h₁ : H₁.IsWide} {h₂ : H₂.IsWide}
    {W X Y Z : materialDoubleGroupoid H₁ H₂ h₁ h₂}
    (s : Pro W Y) (t : Pro X Z) (sHat : W ⟶ X) (tHat : Y ⟶ Z) :
    Nonempty (Sq s sHat tHat t) ↔
      (toCLE sHat.1).trans (toCLE t.1) = (toCLE s.1).trans (toCLE tHat.1) := by
  rw [double1_comm_comp_iff, ← toCLE_comp, ← toCLE_comp]
  exact ⟨congrArg toCLE, fun h ↦ by simpa only [ofCLE_toCLE] using congrArg ofCLE h⟩

/-- The Brown–Mackenzie core groupoid of `materialDoubleGroupoid H₁ H₂ h₁ h₂` is transitive
iff `H₁ ⊓ H₂` is transitive (`main.tex:549, 596`). -/
theorem core_isTransitive_iff_inf_isTransitive (H₁ H₂ : Subgroupoid (OneJetObj I M))
    (h₁ : H₁.IsWide) (h₂ : H₂.IsWide) :
    IsTransitive (CoreGroupoid (materialDoubleGroupoid H₁ H₂ h₁ h₂)) ↔
      IsTransitive (H₁ ⊓ H₂).objs := by
  let e := CommutingSubdouble.coreEquivInf H₁ H₂ h₁ h₂
  rw [isTransitive_iff, isTransitive_iff]
  exact ⟨fun h x y ↦ let ⟨α⟩ := h (e.inverse.obj x) (e.inverse.obj y); ⟨e.inverse.preimage α⟩,
    fun h x y ↦ let ⟨f⟩ := h (e.functor.obj x) (e.functor.obj y); ⟨e.functor.preimage f⟩⟩

section CompositeLaws

variable {V₁ Stress₁ V₂ Stress₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- Material double groupoid of two constitutive laws `T₁` and `T₂` on `M` (`main.tex:556`). -/
abbrev constitutiveDoubleGroupoid
    (T₁ : ConstitutiveLaw I M V₁ Stress₁) (T₂ : ConstitutiveLaw I M V₂ Stress₂) :=
  CommutingSubdouble T₁.materialSubgroupoid T₂.materialSubgroupoid
    T₁.materialSubgroupoid_isWide T₂.materialSubgroupoid_isWide

/-- Specialization of `double1_comm_iff` to `constitutiveDoubleGroupoid T₁ T₂`. -/
theorem constitutiveDoubleGroupoid_sq_iff
    (T₁ : ConstitutiveLaw I M V₁ Stress₁) (T₂ : ConstitutiveLaw I M V₂ Stress₂)
    {W X Y Z : constitutiveDoubleGroupoid T₁ T₂}
    (s : Pro W Y) (t : Pro X Z) (sHat : W ⟶ X) (tHat : Y ⟶ Z) :
    Nonempty (Sq s sHat tHat t) ↔
      (toCLE sHat.1).trans (toCLE t.1) = (toCLE s.1).trans (toCLE tHat.1) :=
  double1_comm_iff s t sHat tHat

/-- Explicit `Grpd` isomorphism identifying `CoreGroupoid (constitutiveDoubleGroupoid T₁ T₂)`
with `(T₁.materialSubgroupoid ⊓ T₂.materialSubgroupoid).objs` (`main.tex:549, 596`). -/
noncomputable def constitutiveCoreGrpdIsoInf
    (T₁ : ConstitutiveLaw I M V₁ Stress₁) (T₂ : ConstitutiveLaw I M V₂ Stress₂) :
    Grpd.of (CoreGroupoid (constitutiveDoubleGroupoid T₁ T₂)) ≅
      Grpd.of (T₁.materialSubgroupoid ⊓ T₂.materialSubgroupoid).objs :=
  CommutingSubdouble.coreGrpdIsoInf T₁.materialSubgroupoid T₂.materialSubgroupoid
    T₁.materialSubgroupoid_isWide T₂.materialSubgroupoid_isWide

/-- Composite uniformity criterion (`main.tex:596`): `CoreGroupoid` of
`constitutiveDoubleGroupoid T₁ T₂` is transitive iff every pair of points has a joint material
isomorphism for `T₁` and `T₂`. -/
theorem core_transitive_iff_composite_isUniform
    (T₁ : ConstitutiveLaw I M V₁ Stress₁) (T₂ : ConstitutiveLaw I M V₂ Stress₂) :
    IsTransitive (CoreGroupoid (constitutiveDoubleGroupoid T₁ T₂)) ↔
      ∀ x y : OneJetObj I M, ∃ g : x ⟶ y, T₁.IsMaterialIso g ∧ T₂.IsMaterialIso g := by
  rw [core_isTransitive_iff_inf_isTransitive, isTransitive_iff]
  constructor
  · intro h x y
    obtain ⟨⟨g, hg₁, hg₂⟩⟩ := h
      ⟨x, ⟨𝟙 x, T₁.materialSubgroupoid_isWide.id_mem x, T₂.materialSubgroupoid_isWide.id_mem x⟩⟩
      ⟨y, ⟨𝟙 y, T₁.materialSubgroupoid_isWide.id_mem y, T₂.materialSubgroupoid_isWide.id_mem y⟩⟩
    exact ⟨g, (T₁.mem_materialSubgroupoid_arrows g).mp hg₁,
      (T₂.mem_materialSubgroupoid_arrows g).mp hg₂⟩
  · intro h ⟨x, _⟩ ⟨y, _⟩
    obtain ⟨g, hg₁, hg₂⟩ := h x y
    exact ⟨⟨g, (T₁.mem_materialSubgroupoid_arrows g).mpr hg₁,
      (T₂.mem_materialSubgroupoid_arrows g).mpr hg₂⟩⟩

/-- Every core arrow of `constitutiveDoubleGroupoid` has equal 1-jet sides (`main.tex:596`). -/
theorem constitutiveCoreHom_ver_eq_hor
    (T₁ : ConstitutiveLaw I M V₁ Stress₁) (T₂ : ConstitutiveLaw I M V₂ Stress₂)
    {x y : CoreGroupoid (constitutiveDoubleGroupoid T₁ T₂)} (α : x ⟶ y) :
    α.ver.1 = α.hor.1 :=
  CommutingSubdouble.coreHom_ver_val_eq_hor_val T₁.materialSubgroupoid T₂.materialSubgroupoid
    T₁.materialSubgroupoid_isWide T₂.materialSubgroupoid_isWide α

end CompositeLaws

end MaterialDoubleGroupoid

end Papers.arxiv_2112_13887
