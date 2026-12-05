module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Papers.arxiv_2112_00327.Background.Functors
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.RingTheory.Flat.Pi

/-!
# Zariski and fppf Sheaves of $k$-Functors

This module develops Sections 2.25--2.26 of Nathaniel Gallup, *Well-Ordered Flag Spaces as
Functors of Points* (`arXiv:2112.00327v1`):

* Finite-product preservation `(FP1)` (`SatisfiesFP1`) and single-cover fppf descent `(FP2)`
  (`SatisfiesFP2`).
* Zariski sheaves (`IsZariskiSheaf`), `IsZariskiSheaf.satisfiesFP1`, and
  `IsClosedSubfunctor.isZariskiSheaf`.
* Fppf morphisms (`IsFppfHom`) and fppf covering families (`IsFppfCoveringFamily`), together with
  fppf sheaves (`IsFppfSheaf`).
* `IsFppfSheaf.isZariskiSheaf`, the characterization
  `isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2`, and `IsSchemeRepresentable.isFppfSheaf` /
  `IsAffineRepresentable.isFppfSheaf`.

## Source correspondence

* Section 2.25 (`prop: zariski sheaves satisfy fp1`,
  `prop: closed subfunctors of zariski sheaves are zariski sheaves`) and Section 2.26
  (`prop: fppf sheaves are zariski sheaves`, `thm: fppf sheaf characterization`,
  `thm: representable by schemes implies fppf sheaf`) of `AG_Paper.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.TensorProduct

namespace AlgebraicGeometry

universe u

section ZariskiSheaves

variable {k : Type u} [CommRing k]

/-- Finite-product preservation property `(FP1)`: $X(\prod_{i=1}^n R_i) \to \prod_{i=1}^n X(R_i)$
is bijective for every finite family of commutative $k$-algebras. -/
def SatisfiesFP1 (X : KFunctor k) : Prop :=
  ∀ (n : ℕ) (R : Fin n → CommAlgCat.{u} k),
    Function.Bijective (fun (x : X.obj (CommAlgCat.piAlg R)) (i : Fin n) ↦
      X.map (CommAlgCat.piProj R i) x)

theorem satisfiesFP1_def (X : KFunctor k) :
    SatisfiesFP1 X = ∀ (n : ℕ) (R : Fin n → CommAlgCat.{u} k),
      Function.Bijective (fun (x : X.obj (CommAlgCat.piAlg R)) (i : Fin n) ↦
        X.map (CommAlgCat.piProj R i) x) := rfl

@[simp, grind =] theorem satisfiesFP1_iff {X : KFunctor k} :
    SatisfiesFP1 X ↔ ∀ (n : ℕ) (R : Fin n → CommAlgCat.{u} k),
      Function.Bijective (fun (x : X.obj (CommAlgCat.piAlg R)) (i : Fin n) ↦
        X.map (CommAlgCat.piProj R i) x) := Iff.rfl

theorem SatisfiesFP1.of_iso {X Y : KFunctor k} (hX : SatisfiesFP1 X) (e : X ≅ Y) :
    SatisfiesFP1 Y := by
  intro n R
  let eP : X.obj (CommAlgCat.piAlg R) ≃ Y.obj (CommAlgCat.piAlg R) := Iso.toEquiv (e.app _)
  let eProd : (∀ i, X.obj (R i)) ≃ (∀ i, Y.obj (R i)) :=
    Equiv.piCongrRight fun i ↦ Iso.toEquiv (e.app (R i))
  have hcomm : (fun (y : Y.obj (CommAlgCat.piAlg R)) i ↦ Y.map (CommAlgCat.piProj R i) y) =
      eProd ∘ (fun x i ↦ X.map (CommAlgCat.piProj R i) x) ∘ eP.symm := by
    ext y i
    have hnat := NatTrans.naturality_apply e.hom (CommAlgCat.piProj R i) (e.inv.app _ y)
    have hinv : e.hom.app (CommAlgCat.piAlg R) (e.inv.app (CommAlgCat.piAlg R) y) = y :=
      congrFun (congrArg (fun η ↦ η.app _) e.inv_hom_id) y
    change Y.map (CommAlgCat.piProj R i) y =
      e.hom.app (R i) (X.map (CommAlgCat.piProj R i) (e.inv.app _ y))
    exact (congrArg (Y.map (CommAlgCat.piProj R i)) hinv).symm.trans hnat.symm
  rw [hcomm]
  exact eProd.bijective.comp ((hX n R).comp eP.symm.bijective)

private def isoZeroAlg {A B : CommAlgCat.{u} k} [Subsingleton A] [Subsingleton B] : A ≅ B where
  hom := CommAlgCat.ofHom
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  inv := CommAlgCat.ofHom
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)

/-- Any $k$-functor satisfying `(FP1)` takes a subsingleton value on every zero $k$-algebra. -/
theorem SatisfiesFP1.subsingleton_of_subsingleton {X : KFunctor k} (hX : SatisfiesFP1 X)
    (A : CommAlgCat.{u} k) [Subsingleton A] : Subsingleton (X.obj A) :=
  let R₀ : Fin 0 → CommAlgCat.{u} k := Fin.elim0
  let hsub : Subsingleton (CommAlgCat.piAlg R₀) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  let e : A ≅ CommAlgCat.piAlg R₀ := @isoZeroAlg k _ A (CommAlgCat.piAlg R₀) _ hsub
  let bij := (Equiv.ofBijective _ (hX 0 R₀)).symm.trans (Iso.toEquiv (X.mapIso e.symm))
  bij.symm.subsingleton

/-- Principal localization $R_f$ packaged as an object of `CommAlgCat.{u} k`. -/
noncomputable def locAwayAlg (R : CommAlgCat.{u} k) (f : R) : CommAlgCat.{u} k :=
  CommAlgCat.of k (Localization.Away f)

/-- Canonical $k$-algebra localization morphism $R \longrightarrow R_f$. -/
noncomputable def locAwayMap (R : CommAlgCat.{u} k) (f : R) : R ⟶ locAwayAlg R f :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))

/-- Canonical morphism $R_f \longrightarrow R_{fg}$ induced by $f \mid fg$. -/
noncomputable def locAwayMulLeft (R : CommAlgCat.{u} k) (f g : R) :
    locAwayAlg R f ⟶ locAwayAlg R (f * g) :=
  CommAlgCat.ofHom <| (IsLocalization.Away.liftAlgHom f
    (f := Algebra.ofId R (Localization.Away (f * g)))
    (IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_right f g))).restrictScalars k

/-- Canonical morphism $R_g \longrightarrow R_{fg}$ induced by $g \mid fg$. -/
noncomputable def locAwayMulRight (R : CommAlgCat.{u} k) (f g : R) :
    locAwayAlg R g ⟶ locAwayAlg R (f * g) :=
  CommAlgCat.ofHom <| (IsLocalization.Away.liftAlgHom g
    (f := Algebra.ofId R (Localization.Away (f * g)))
    (IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_left g f))).restrictScalars k

@[reassoc (attr := simp)] theorem locAwayMap_mulLeft (R : CommAlgCat.{u} k) (f g : R) :
    locAwayMap R f ≫ locAwayMulLeft R f g = locAwayMap R (f * g) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
  change (IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R (Localization.Away (f * g)))
    (IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_right f g)))
    (algebraMap R (Localization.Away f) r) = algebraMap R (Localization.Away (f * g)) r
  exact IsLocalization.Away.lift_eq f
    (IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_right f g)) r

@[reassoc (attr := simp)] theorem locAwayMap_mulRight (R : CommAlgCat.{u} k) (f g : R) :
    locAwayMap R g ≫ locAwayMulRight R f g = locAwayMap R (f * g) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
  change (IsLocalization.Away.liftAlgHom g (f := Algebra.ofId R (Localization.Away (f * g)))
    (IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_left g f)))
    (algebraMap R (Localization.Away g) r) = algebraMap R (Localization.Away (f * g)) r
  exact IsLocalization.Away.lift_eq g
    (IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_left g f)) r

/-- A $k$-functor $X$ is a Zariski sheaf if $X(R) \to \prod_i X(R_{f_i}) \rightrightarrows
\prod_{i,j} X(R_{f_i f_j})$ is an equalizer whenever $(f_1, \dots, f_n) = R$. -/
def IsZariskiSheaf (X : KFunctor k) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (n : ℕ) (f : Fin n → R),
    Ideal.span (Set.range f) = ⊤ →
    (∀ x y : X.obj R,
      (∀ i : Fin n, X.map (locAwayMap R (f i)) x = X.map (locAwayMap R (f i)) y) → x = y) ∧
    (∀ s : ∀ i : Fin n, X.obj (locAwayAlg R (f i)),
      (∀ i j : Fin n,
        X.map (locAwayMulLeft R (f i) (f j)) (s i) =
          X.map (locAwayMulRight R (f i) (f j)) (s j)) →
      ∃ x : X.obj R, ∀ i : Fin n, X.map (locAwayMap R (f i)) x = s i)

theorem isZariskiSheaf_def (X : KFunctor k) :
    IsZariskiSheaf X = (∀ (R : CommAlgCat.{u} k) (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ →
      (∀ x y : X.obj R,
        (∀ i : Fin n, X.map (locAwayMap R (f i)) x = X.map (locAwayMap R (f i)) y) → x = y) ∧
      (∀ s : ∀ i : Fin n, X.obj (locAwayAlg R (f i)),
        (∀ i j : Fin n,
          X.map (locAwayMulLeft R (f i) (f j)) (s i) =
            X.map (locAwayMulRight R (f i) (f j)) (s j)) →
        ∃ x : X.obj R, ∀ i : Fin n, X.map (locAwayMap R (f i)) x = s i)) := rfl

@[simp, grind =] theorem isZariskiSheaf_iff {X : KFunctor k} :
    IsZariskiSheaf X ↔ ∀ (R : CommAlgCat.{u} k) (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ →
      (∀ x y : X.obj R,
        (∀ i : Fin n, X.map (locAwayMap R (f i)) x = X.map (locAwayMap R (f i)) y) → x = y) ∧
      (∀ s : ∀ i : Fin n, X.obj (locAwayAlg R (f i)),
        (∀ i j : Fin n,
          X.map (locAwayMulLeft R (f i) (f j)) (s i) =
            X.map (locAwayMulRight R (f i) (f j)) (s j)) →
        ∃ x : X.obj R, ∀ i : Fin n, X.map (locAwayMap R (f i)) x = s i) := Iff.rfl

private theorem isZariskiSheaf_subsingleton {X : KFunctor k} (hX : IsZariskiSheaf X)
    (A : CommAlgCat.{u} k) [Subsingleton A] : Subsingleton (X.obj A) :=
  ⟨fun x y ↦ (hX A 0 Fin.elim0 (Subsingleton.elim _ _)).1 x y fun i ↦ Fin.elim0 i⟩

/-- Every Zariski sheaf satisfies `(FP1)`. -/
theorem IsZariskiSheaf.satisfiesFP1 {X : KFunctor k} (hX : IsZariskiSheaf X) : SatisfiesFP1 X := by
  classical
  intro n R
  let P := CommAlgCat.piAlg R
  let e : Fin n → P := fun i ↦ Pi.single i 1
  have hspan : Ideal.span (Set.range e) = ⊤ := Ideal.span_single_eq_top (fun i ↦ R i)
  let _ (i : Fin n) : Algebra P (R i) := (Pi.evalAlgHom k (fun j ↦ R j) i).toRingHom.toAlgebra
  have hloc (i : Fin n) : IsLocalization.Away (e i) (R i) := by
    refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
      (Pi.evalRingHom (fun j ↦ R j) i).surjective
    exact funext fun r ↦ by
      change e i r * e i r = e i r
      by_cases hr : r = i
      · subst hr; simp [e]
      · simp [e, hr]
  let isoLoc (i : Fin n) : locAwayAlg P (e i) ≅ R i :=
    CommAlgCat.isoMk
      { IsLocalization.algEquiv (Submonoid.powers (e i)) (Localization.Away (e i)) (R i) with
        commutes' := fun c ↦ by
          change (IsLocalization.algEquiv (Submonoid.powers (e i))
            (Localization.Away (e i)) (R i)) (algebraMap P _ (algebraMap k P c)) =
            algebraMap k (R i) c
          rw [AlgEquiv.commutes]
          rfl }
  have hfac (i : Fin n) : locAwayMap P (e i) ≫ (isoLoc i).hom = CommAlgCat.piProj R i := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    change (IsLocalization.algEquiv (Submonoid.powers (e i))
      (Localization.Away (e i)) (R i)) (algebraMap P (Localization.Away (e i)) x) = x i
    rw [AlgEquiv.commutes]
    rfl
  obtain ⟨hinj, hglue⟩ := hX P n e hspan
  refine ⟨fun x y hxy ↦ hinj x y fun i ↦ ?_, fun t ↦ ?_⟩
  · have hi := congrFun hxy i
    change X.map (CommAlgCat.piProj R i) x = X.map (CommAlgCat.piProj R i) y at hi
    rw [← hfac i, Functor.map_comp, types_comp_apply, types_comp_apply] at hi
    exact (Iso.toEquiv (X.mapIso (isoLoc i))).injective hi
  · let s : ∀ i : Fin n, X.obj (locAwayAlg P (e i)) := fun i ↦ X.map (isoLoc i).inv (t i)
    have hcompat : ∀ i j : Fin n,
        X.map (locAwayMulLeft P (e i) (e j)) (s i) =
          X.map (locAwayMulRight P (e i) (e j)) (s j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        suffices locAwayMulLeft P (e i) (e i) = locAwayMulRight P (e i) (e i) by rw [this]
        refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ RingHom.congr_fun
          (IsLocalization.ringHom_ext (M := Submonoid.powers (e i)) (S := Localization.Away (e i))
            (RingHom.ext fun r ↦ ?_)) z)
        exact congrArg (fun φ : P ⟶ locAwayAlg P (e i * e i) ↦ φ.hom r)
          ((locAwayMap_mulLeft P (e i) (e i)).trans (locAwayMap_mulRight P (e i) (e i)).symm)
      · have hzero : e i * e j = 0 := funext fun r ↦ by
          change e i r * e j r = 0
          by_cases h1 : r = i
          · subst h1; simp [e, hij]
          · simp [e, h1]
        have hu : IsUnit (0 : Localization.Away (e i * e j)) := by
          rw [← map_zero (algebraMap (CommAlgCat.piAlg R : Type u) (Localization.Away (e i * e j))),
            ← hzero]
          exact IsLocalization.Away.algebraMap_isUnit (e i * e j)
        have _ : Subsingleton (locAwayAlg P (e i * e j)) :=
          subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact (isZariskiSheaf_subsingleton hX _).elim _ _
    obtain ⟨x, hx⟩ := hglue s hcompat
    refine ⟨x, funext fun i ↦ ?_⟩
    change X.map (CommAlgCat.piProj R i) x = t i
    rw [← hfac i, Functor.map_comp, types_comp_apply, hx i]
    simp [s, ← Functor.map_comp_apply]

/-- Every closed subfunctor of a Zariski sheaf is a Zariski sheaf. -/
theorem IsClosedSubfunctor.isZariskiSheaf {X : KFunctor k} {Y : Subfunctor X}
    (hX : IsZariskiSheaf X) (hY : IsClosedSubfunctor Y) : IsZariskiSheaf Y.toFunctor := by
  intro R n f hspan
  obtain ⟨hinj, hglue⟩ := hX R n f hspan
  refine ⟨fun x y hxy ↦ Subtype.ext <| hinj x.1 y.1 fun i ↦ congrArg Subtype.val (hxy i), ?_⟩
  intro s hs
  obtain ⟨x, hx⟩ := hglue (fun i ↦ (s i).1) fun i j ↦ congrArg Subtype.val (hs i j)
  let η : coyonedaAlg R ⟶ X := (coyonedaAlgEquiv R X).symm x
  obtain ⟨𝔯, h𝔯⟩ := hY R η
  have h𝔯_bot : 𝔯 = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    let ann : Ideal R :=
      { carrier := { a : R | a * r = 0 }
        add_mem' := fun {a b} (ha : a * r = 0) (hb : b * r = 0) ↦ by
          change (a + b) * r = 0; rw [add_mul, ha, hb, add_zero]
        zero_mem' := zero_mul r
        smul_mem' := fun c {a} (ha : a * r = 0) ↦ by
          change (c * a) * r = 0; rw [mul_assoc, ha, mul_zero] }
    have hrad : Ideal.span (Set.range f) ≤ ann.radical := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem_i : locAwayMap R (f i) ∈ (Y.preimage η).obj (locAwayAlg R (f i)) := by
        change X.map (locAwayMap R (f i)) x ∈ Y.obj (locAwayAlg R (f i))
        rw [hx i]; exact (s i).2
      rw [h𝔯, mem_zeroLocusSubfunctor_iff] at hmem_i
      have hzero : algebraMap R (Localization.Away (f i)) r = 0 := hmem_i hr
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (f i))
          (Localization.Away (f i)) r).mp hzero
      exact ⟨m, hm⟩
    rw [hspan, top_le_iff] at hrad
    obtain ⟨m, hm⟩ := Ideal.eq_top_iff_one _ |>.mp hrad
    simpa [ann] using hm
  have hxY : x ∈ Y.obj R := by
    have hid : 𝟙 R ∈ (Y.preimage η).obj R := by
      rw [h𝔯, h𝔯_bot, zeroLocusSubfunctor_bot]; trivial
    have hmem : η.app R (𝟙 R) ∈ Y.obj R := hid
    rw [coyonedaAlgEquiv_symm_app_apply x R (𝟙 R)] at hmem
    change X.map (𝟙 R) x ∈ Y.obj R at hmem
    rw [CategoryTheory.Functor.map_id, types_id_apply] at hmem
    exact hmem
  exact ⟨⟨x, hxY⟩, fun i ↦ Subtype.ext (hx i)⟩

end ZariskiSheaves

section FppfSheaves

variable {k : Type u} [CommRing k]

/-- A $k$-algebra morphism $\varphi : R \longrightarrow S$ is fppf if it is faithfully flat and of
finite presentation. -/
def IsFppfHom {R S : CommAlgCat.{u} k} (φ : R ⟶ S) : Prop :=
  φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.toRingHom.FinitePresentation

theorem isFppfHom_def {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    IsFppfHom φ = (φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.toRingHom.FinitePresentation) := rfl

@[simp, grind =] theorem isFppfHom_iff {R S : CommAlgCat.{u} k} {φ : R ⟶ S} :
    IsFppfHom φ ↔ φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.toRingHom.FinitePresentation := Iff.rfl

theorem IsFppfHom.id (R : CommAlgCat.{u} k) : IsFppfHom (𝟙 R) :=
  ⟨RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id R⟩

theorem IsFppfHom.comp {R S T : CommAlgCat.{u} k} {φ : R ⟶ S} {ψ : S ⟶ T}
    (hφ : IsFppfHom φ) (hψ : IsFppfHom ψ) : IsFppfHom (φ ≫ ψ) :=
  ⟨RingHom.FaithfullyFlat.stableUnderComposition _ _ hφ.1 hψ.1,
    RingHom.FinitePresentation.comp hψ.2 hφ.2⟩

theorem IsFppfHom.of_iso {R S : CommAlgCat.{u} k} (e : R ≅ S) : IsFppfHom e.hom := by
  let eqv := CommAlgCat.algEquivOfIso e
  have hbij : Function.Bijective e.hom.hom.toRingHom := eqv.bijective
  refine ⟨RingHom.FaithfullyFlat.of_bijective hbij, ?_⟩
  exact RingHom.FinitePresentation.of_surjective _ hbij.surjective
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hbij.injective]; exact Submodule.fg_bot)

theorem IsFppfHom.injective {R S : CommAlgCat.{u} k} {φ : R ⟶ S} (hφ : IsFppfHom φ) :
    Function.Injective φ.hom := hφ.1.injective

/-- Pushout stability of `IsFppfHom` along the left inclusion $S \to S \otimes_R T$. -/
theorem IsFppfHom.pushoutInl_of_right {R S T : CommAlgCat.{u} k} (f : R ⟶ S) {g : R ⟶ T}
    (hg : IsFppfHom g) : IsFppfHom (pushoutInl f g) := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  have _ : Module.FaithfullyFlat R T := hg.1
  have _ : Algebra.FinitePresentation R T := hg.2
  have h1 : (algebraMap S (S ⊗[R] T)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have h2 : (algebraMap S (S ⊗[R] T)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have hAlg : algebraMap (S : Type u) (S ⊗[R] T) = (pushoutInl f g).hom.toRingHom := rfl
  exact ⟨hAlg ▸ h1, hAlg ▸ h2⟩

/-- Pushout stability of `IsFppfHom` along the right inclusion $T \to S \otimes_R T$. -/
theorem IsFppfHom.pushoutInr_of_left {R S T : CommAlgCat.{u} k} {f : R ⟶ S} (hf : IsFppfHom f)
    (g : R ⟶ T) : IsFppfHom (pushoutInr f g) := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  let _ : IsScalarTower k R T := IsScalarTower.of_algHom g.hom
  let e : pushoutAlg g f ≅ pushoutAlg f g :=
    CommAlgCat.isoMk ((Algebra.TensorProduct.comm R T S).restrictScalars k)
  have he : pushoutInl g f ≫ e.hom = pushoutInr f g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun t ↦ ?_)
    change (Algebra.TensorProduct.comm R T S) (t ⊗ₜ[R] 1) = (1 : S) ⊗ₜ[R] t
    rfl
  rw [← he]
  exact (hf.pushoutInl_of_right g).comp (IsFppfHom.of_iso e)

/-- Componentwise finite products preserve `IsFppfHom`. -/
theorem IsFppfHom.piMap {n : ℕ} {A B : Fin n → CommAlgCat.{u} k} {φ : ∀ i : Fin n, A i ⟶ B i}
    (hφ : ∀ i : Fin n, IsFppfHom (φ i)) : IsFppfHom (CommAlgCat.piMap φ) := by
  classical
  let _ (i : Fin n) : Algebra (A i) (B i) := (φ i).hom.toRingHom.toAlgebra
  let _ : Algebra (∀ j, A j) (∀ j, B j) :=
    Pi.instAlgebraForall (fun j ↦ B j) (fun j ↦ A j)
  let _ (i : Fin n) : Algebra (∀ j, A j) (A i) := (Pi.evalRingHom (fun j ↦ A j) i).toAlgebra
  let _ (i : Fin n) : Algebra (∀ j, A j) (B i) :=
    ((φ i).hom.toRingHom.comp (Pi.evalRingHom (fun j ↦ A j) i)).toAlgebra
  have hlocA (i : Fin n) :
      IsLocalization (Submonoid.powers (Pi.single i (1 : A i) : ∀ j, A j)) (A i) :=
    IsLocalization.away_of_isIdempotentElem
      (funext fun r ↦ by
        change (Pi.single i (1 : A i) : ∀ j, A j) r * (Pi.single i (1 : A i) : ∀ j, A j) r =
          (Pi.single i (1 : A i) : ∀ j, A j) r
        by_cases hr : r = i
        · subst hr; simp
        · simp [hr])
      (RingHom.ker_evalRingHom _ _) (Pi.evalRingHom (fun j ↦ A j) i).surjective
  have hflatA (i : Fin n) : Module.Flat (∀ j, A j) (A i) :=
    IsLocalization.flat (R := ∀ j, A j) (A i) (Submonoid.powers (Pi.single i (1 : A i)))
  have hfpA (i : Fin n) : Algebra.FinitePresentation (∀ j, A j) (A i) :=
    @IsLocalization.Away.finitePresentation (∀ j, A j) _ (Pi.single i (1 : A i)) (A i) _ _
      (hlocA i)
  have htowerB (i : Fin n) : IsScalarTower (∀ j, A j) (A i) (B i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hffB (i : Fin n) : Module.FaithfullyFlat (A i) (B i) := (hφ i).1
  have hfpAB (i : Fin n) : Algebra.FinitePresentation (A i) (B i) := (hφ i).2
  have hflatB (i : Fin n) : Module.Flat (∀ j, A j) (B i) := Module.Flat.trans (∀ j, A j) (A i) (B i)
  have hfpPB (i : Fin n) : Algebra.FinitePresentation (∀ j, A j) (B i) :=
    Algebra.FinitePresentation.trans (∀ j, A j) (A i) (B i)
  have hflatProd : Module.FaithfullyFlat (∀ j, A j) (∀ j, B j) := by
    refine Module.FaithfullyFlat.pi_of_exists_submodule_ne_top fun m hm ↦ ?_
    have hprod : (∏ i : Fin n, (1 - (Pi.single i 1 : ∀ j, A j))) = 0 :=
      funext fun j ↦ by
        rw [Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hmem : ∏ i ∈ Finset.univ, (1 - (Pi.single i 1 : ∀ j, A j)) ∈ m := hprod ▸ m.zero_mem
    obtain ⟨j, _, hj⟩ := hm.isPrime.prod_mem_iff.mp hmem
    let mj : Ideal (A j) := Ideal.map (Pi.evalRingHom (fun r ↦ A r) j) m
    have hmj_ne_top : mj ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one] at htop
      obtain ⟨x, hx, hxj⟩ := (Ideal.mem_map_iff_of_surjective _
        (Pi.evalRingHom (fun r ↦ A r) j).surjective).mp htop
      have hej : (Pi.single j 1 : ∀ r, A r) * x = Pi.single j 1 := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simpa [Pi.single_apply] using hxj
        · simp [hr]
      have h1 : (1 : ∀ r, A r) = (1 - Pi.single j 1) + Pi.single j 1 * x := by rw [hej]; abel
      exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr (h1 ▸ m.add_mem hj (m.mul_mem_left _ hx)))
    obtain ⟨M, hMmax, hle⟩ := mj.exists_le_maximal hmj_ne_top
    refine ⟨j, fun htopB ↦ Module.FaithfullyFlat.submodule_ne_top (R := A j) (M := B j) hMmax ?_⟩
    rw [eq_top_iff] at htopB ⊢
    intro b _
    have hb : b ∈ m • (⊤ : Submodule (∀ j, A j) (B j)) := htopB trivial
    refine Submodule.smul_induction_on hb (fun p hp x _ ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    have hpj : Pi.evalRingHom (fun r ↦ A r) j p ∈ M := hle (Ideal.mem_map_of_mem _ hp)
    change (Pi.evalRingHom (fun r ↦ A r) j p) • x ∈ M • (⊤ : Submodule (A j) (B j))
    exact Submodule.smul_mem_smul hpj trivial
  let _ (i : Fin n) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom (fun j ↦ B j) i).toAlgebra
  have hlocB (i : Fin n) :
      IsLocalization (Submonoid.powers (Pi.single i (1 : B i) : ∀ j, B j)) (B i) :=
    IsLocalization.away_of_isIdempotentElem
      (funext fun r ↦ by
        change (Pi.single i (1 : B i) : ∀ j, B j) r * (Pi.single i (1 : B i) : ∀ j, B j) r =
          (Pi.single i (1 : B i) : ∀ j, B j) r
        by_cases hr : r = i
        · subst hr; simp
        · simp [hr])
      (RingHom.ker_evalRingHom _ _) (Pi.evalRingHom (fun j ↦ B j) i).surjective
  have htowerAB (i : Fin n) : IsScalarTower (∀ j, A j) (∀ j, B j) (B i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfpProd : Algebra.FinitePresentation (∀ j, A j) (∀ j, B j) := by
    refine Algebra.FinitePresentation.of_span_eq_top_target
      (Set.range (fun i : Fin n ↦ (Pi.single i 1 : ∀ j, B j)))
      (Ideal.span_single_eq_top (fun i ↦ B i)) ?_
    rintro _ ⟨i, rfl⟩
    have heqv : Localization.Away (Pi.single i (1 : B i) : ∀ j, B j) ≃ₐ[∀ j, A j] B i :=
      { IsLocalization.algEquiv (Submonoid.powers (Pi.single i (1 : B i) : ∀ j, B j))
          (Localization.Away (Pi.single i (1 : B i) : ∀ j, B j)) (B i) with
        commutes' := fun x ↦ by
          change (IsLocalization.algEquiv _ _ (B i))
            (algebraMap (∀ j, B j) _ (algebraMap (∀ j, A j) (∀ j, B j) x)) = _
          rw [AlgEquiv.commutes]
          rfl }
    exact Algebra.FinitePresentation.equiv heqv.symm
  let _ : Algebra (CommAlgCat.piAlg A : Type u) (CommAlgCat.piAlg B : Type u) :=
    (CommAlgCat.piMap φ).hom.toRingHom.toAlgebra
  have h1 : RingHom.FaithfullyFlat (CommAlgCat.piMap φ).hom.toRingHom := by
    change Module.FaithfullyFlat (CommAlgCat.piAlg A : Type u) (CommAlgCat.piAlg B : Type u)
    exact hflatProd
  have h2 : RingHom.FinitePresentation (CommAlgCat.piMap φ).hom.toRingHom := by
    change Algebra.FinitePresentation (CommAlgCat.piAlg A : Type u) (CommAlgCat.piAlg B : Type u)
    exact hfpProd
  exact ⟨h1, h2⟩

/-- An fppf covering family of $R$ is a finite family $\varphi_i : R \to S_i$ of finitely
presented $R$-algebras such that $R \to \prod_i S_i$ is faithfully flat. -/
def IsFppfCoveringFamily {R : CommAlgCat.{u} k} {n : ℕ} {S : Fin n → CommAlgCat.{u} k}
    (φ : ∀ i : Fin n, R ⟶ S i) : Prop :=
  (∀ i : Fin n, (φ i).hom.toRingHom.FinitePresentation) ∧
    (CommAlgCat.piLift φ).hom.toRingHom.FaithfullyFlat

theorem isFppfCoveringFamily_def {R : CommAlgCat.{u} k} {n : ℕ} {S : Fin n → CommAlgCat.{u} k}
    (φ : ∀ i : Fin n, R ⟶ S i) :
    IsFppfCoveringFamily φ = ((∀ i : Fin n, (φ i).hom.toRingHom.FinitePresentation) ∧
      (CommAlgCat.piLift φ).hom.toRingHom.FaithfullyFlat) := rfl

@[simp, grind =] theorem isFppfCoveringFamily_iff {R : CommAlgCat.{u} k} {n : ℕ}
    {S : Fin n → CommAlgCat.{u} k} {φ : ∀ i : Fin n, R ⟶ S i} :
    IsFppfCoveringFamily φ ↔ (∀ i : Fin n, (φ i).hom.toRingHom.FinitePresentation) ∧
      (CommAlgCat.piLift φ).hom.toRingHom.FaithfullyFlat := Iff.rfl

/-- A family $\varphi_i : R \to S_i$ is an fppf covering family if and only if the product map
$R \to \prod_i S_i$ satisfies `IsFppfHom`. -/
theorem isFppfCoveringFamily_iff_isFppfHom_piLift {R : CommAlgCat.{u} k} {n : ℕ}
    {S : Fin n → CommAlgCat.{u} k} {φ : ∀ i : Fin n, R ⟶ S i} :
    IsFppfCoveringFamily φ ↔ IsFppfHom (CommAlgCat.piLift φ) := by
  classical
  let Φ := CommAlgCat.piLift φ
  let _ (i : Fin n) : Algebra R (S i) := (φ i).hom.toRingHom.toAlgebra
  let _ : Algebra R (∀ j, S j) := Pi.algebra _ _
  let _ (i : Fin n) : Algebra (∀ j, S j) (S i) := (Pi.evalRingHom (fun j ↦ S j) i).toAlgebra
  have htower (i : Fin n) : IsScalarTower R (∀ j, S j) (S i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hloc (i : Fin n) :
      IsLocalization (Submonoid.powers (Pi.single i (1 : S i) : ∀ j, S j)) (S i) :=
    IsLocalization.away_of_isIdempotentElem
      (funext fun r ↦ by
        change (Pi.single i (1 : S i) : ∀ j, S j) r * (Pi.single i (1 : S i) : ∀ j, S j) r =
          (Pi.single i (1 : S i) : ∀ j, S j) r
        by_cases hr : r = i
        · subst hr; simp
        · simp [hr])
      (RingHom.ker_evalRingHom _ _) (Pi.evalRingHom (fun j ↦ S j) i).surjective
  have hfpP (i : Fin n) : Algebra.FinitePresentation (∀ j, S j) (S i) :=
    @IsLocalization.Away.finitePresentation (∀ j, S j) _ (Pi.single i (1 : S i)) (S i) _ _
      (hloc i)
  let _ : Algebra R (CommAlgCat.piAlg S : Type u) := Φ.hom.toRingHom.toAlgebra
  refine ⟨fun ⟨hfp, hff⟩ ↦ ⟨hff, ?_⟩, fun ⟨hff, hfp⟩ ↦ ⟨fun i ↦ ?_, hff⟩⟩
  · have _ (i : Fin n) : Algebra.FinitePresentation R (S i) := hfp i
    have hpi : Algebra.FinitePresentation R (∀ j, S j) :=
      Algebra.FinitePresentation.of_span_eq_top_target
        (Set.range (fun i : Fin n ↦ (Pi.single i 1 : ∀ j, S j)))
        (Ideal.span_single_eq_top (fun i ↦ S i)) (by
          rintro _ ⟨i, rfl⟩
          have heqv : Localization.Away (Pi.single i (1 : S i) : ∀ j, S j) ≃ₐ[R] S i :=
            { IsLocalization.algEquiv (Submonoid.powers (Pi.single i (1 : S i) : ∀ j, S j))
                (Localization.Away (Pi.single i (1 : S i) : ∀ j, S j)) (S i) with
              commutes' := fun x ↦ by
                change (IsLocalization.algEquiv _ _ (S i))
                  (algebraMap (∀ j, S j) _ (algebraMap R (∀ j, S j) x)) = _
                rw [AlgEquiv.commutes]
                rfl }
          exact Algebra.FinitePresentation.equiv heqv.symm)
    change Algebra.FinitePresentation R (CommAlgCat.piAlg S : Type u)
    exact hpi
  · have _ : Algebra.FinitePresentation R (∀ j, S j) := hfp
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.trans R (∀ j, S j) (S i))

/-- A $k$-functor $X$ is an fppf sheaf if $X(R) \to \prod_i X(R_i) \rightrightarrows \prod_{i,j}
X(R_i \otimes_R R_j)$ is an equalizer for every fppf covering family of $R$. -/
def IsFppfSheaf (X : KFunctor k) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (n : ℕ) (S : Fin n → CommAlgCat.{u} k) (φ : ∀ i : Fin n, R ⟶ S i),
    IsFppfCoveringFamily φ →
    (∀ x y : X.obj R, (∀ i : Fin n, X.map (φ i) x = X.map (φ i) y) → x = y) ∧
    (∀ s : ∀ i : Fin n, X.obj (S i),
      (∀ i j : Fin n,
        X.map (pushoutInl (φ i) (φ j)) (s i) = X.map (pushoutInr (φ i) (φ j)) (s j)) →
      ∃ x : X.obj R, ∀ i : Fin n, X.map (φ i) x = s i)

theorem isFppfSheaf_def (X : KFunctor k) :
    IsFppfSheaf X = (∀ (R : CommAlgCat.{u} k) (n : ℕ) (S : Fin n → CommAlgCat.{u} k)
      (φ : ∀ i : Fin n, R ⟶ S i), IsFppfCoveringFamily φ →
      (∀ x y : X.obj R, (∀ i : Fin n, X.map (φ i) x = X.map (φ i) y) → x = y) ∧
      (∀ s : ∀ i : Fin n, X.obj (S i),
        (∀ i j : Fin n,
          X.map (pushoutInl (φ i) (φ j)) (s i) = X.map (pushoutInr (φ i) (φ j)) (s j)) →
        ∃ x : X.obj R, ∀ i : Fin n, X.map (φ i) x = s i)) := rfl

@[simp, grind =] theorem isFppfSheaf_iff {X : KFunctor k} :
    IsFppfSheaf X ↔ ∀ (R : CommAlgCat.{u} k) (n : ℕ) (S : Fin n → CommAlgCat.{u} k)
      (φ : ∀ i : Fin n, R ⟶ S i), IsFppfCoveringFamily φ →
      (∀ x y : X.obj R, (∀ i : Fin n, X.map (φ i) x = X.map (φ i) y) → x = y) ∧
      (∀ s : ∀ i : Fin n, X.obj (S i),
        (∀ i j : Fin n,
          X.map (pushoutInl (φ i) (φ j)) (s i) = X.map (pushoutInr (φ i) (φ j)) (s j)) →
        ∃ x : X.obj R, ∀ i : Fin n, X.map (φ i) x = s i) := Iff.rfl

theorem IsFppfSheaf.of_iso {X Y : KFunctor k} (hX : IsFppfSheaf X) (e : X ≅ Y) : IsFppfSheaf Y := by
  intro R n S φ hφ
  obtain ⟨hinj, hglue⟩ := hX R n S φ hφ
  refine ⟨fun x y hxy ↦ ?_, fun s hs ↦ ?_⟩
  · apply (Iso.toEquiv (e.app R)).symm.injective
    refine hinj _ _ fun i ↦ ?_
    change X.map (φ i) (e.inv.app R x) = X.map (φ i) (e.inv.app R y)
    rw [← NatTrans.naturality_apply e.inv (φ i) x, ← NatTrans.naturality_apply e.inv (φ i) y,
      hxy i]
  · obtain ⟨x, hx⟩ := hglue (fun i ↦ e.inv.app (S i) (s i)) fun i j ↦ by
      rw [← NatTrans.naturality_apply e.inv, ← NatTrans.naturality_apply e.inv, hs i j]
    refine ⟨e.hom.app R x, fun i ↦ ?_⟩
    rw [← NatTrans.naturality_apply e.hom (φ i) x, hx i]
    exact congrFun (congrArg (fun η ↦ η.app (S i)) e.inv_hom_id) (s i)

/-- Single-cover equalizer property `(FP2)`: $X(R) \to X(S) \rightrightarrows X(S \otimes_R S)$ is
an equalizer for every fppf morphism $\varphi : R \longrightarrow S$. -/
def SatisfiesFP2 (X : KFunctor k) : Prop :=
  ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), IsFppfHom φ →
    (∀ x y : X.obj R, X.map φ x = X.map φ y → x = y) ∧
    (∀ s : X.obj S, X.map (pushoutInl φ φ) s = X.map (pushoutInr φ φ) s →
      ∃ x : X.obj R, X.map φ x = s)

theorem satisfiesFP2_def (X : KFunctor k) :
    SatisfiesFP2 X = (∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), IsFppfHom φ →
      (∀ x y : X.obj R, X.map φ x = X.map φ y → x = y) ∧
      (∀ s : X.obj S, X.map (pushoutInl φ φ) s = X.map (pushoutInr φ φ) s →
        ∃ x : X.obj R, X.map φ x = s)) := rfl

@[simp, grind =] theorem satisfiesFP2_iff {X : KFunctor k} :
    SatisfiesFP2 X ↔ ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), IsFppfHom φ →
      (∀ x y : X.obj R, X.map φ x = X.map φ y → x = y) ∧
      (∀ s : X.obj S, X.map (pushoutInl φ φ) s = X.map (pushoutInr φ φ) s →
        ∃ x : X.obj R, X.map φ x = s) := Iff.rfl

private noncomputable def pushoutLocAwayIso (R : CommAlgCat.{u} k) (f g : R) :
    pushoutAlg (locAwayMap R f) (locAwayMap R g) ≅ locAwayAlg R (f * g) :=
  let _ : Algebra R (Localization.Away f) := inferInstance
  let _ : Algebra R (Localization.Away g) := inferInstance
  let _ : Algebra R (locAwayAlg R f : Type u) := (locAwayMap R f).hom.toRingHom.toAlgebra
  let _ : Algebra R (locAwayAlg R g : Type u) := (locAwayMap R g).hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R (locAwayAlg R f : Type u) :=
    IsScalarTower.of_algHom (locAwayMap R f).hom
  let baseRingHom : (R : Type u) →+*
      ((locAwayAlg R f : Type u) ⊗[R] (locAwayAlg R g : Type u)) :=
    (Algebra.TensorProduct.includeLeftRingHom (R := R)
      (A := (locAwayAlg R f : Type u)) (B := (locAwayAlg R g : Type u))).comp
      (locAwayMap R f).hom.toRingHom
  have hunit : IsUnit (baseRingHom (f * g)) := by
    rw [map_mul]
    have hf0 : IsUnit ((locAwayMap R f).hom f) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    have hf : IsUnit (baseRingHom f) :=
      hf0.map Algebra.TensorProduct.includeLeftRingHom
    have hg0 : IsUnit ((locAwayMap R g).hom g) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
    have hsq : baseRingHom g = (1 : (locAwayAlg R f : Type u)) ⊗ₜ[R] ((locAwayMap R g).hom g) :=
      RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := R) (A := (locAwayAlg R f : Type u)) (B := (locAwayAlg R g : Type u))) g
    have hg : IsUnit (baseRingHom g) := by
      rw [hsq]
      exact hg0.map (Algebra.TensorProduct.includeRight (R := R)
        (A := (locAwayAlg R f : Type u)) (B := (locAwayAlg R g : Type u))).toRingHom
    exact hf.mul hg
  let invRingHom : Localization.Away (f * g) →+*
      ((locAwayAlg R f : Type u) ⊗[R] (locAwayAlg R g : Type u)) :=
    IsLocalization.Away.lift (f * g) hunit
  let invHom : locAwayAlg R (f * g) ⟶ pushoutAlg (locAwayMap R f) (locAwayMap R g) :=
    CommAlgCat.ofHom
      { toRingHom := invRingHom
        commutes' := fun c ↦ by
          change invRingHom (algebraMap R (Localization.Away (f * g)) (algebraMap k R c)) =
            (algebraMap k (locAwayAlg R f : Type u) c) ⊗ₜ[R] (1 : (locAwayAlg R g : Type u))
          rw [IsLocalization.Away.lift_eq (f * g) hunit]
          change (locAwayMap R f).hom (algebraMap k R c) ⊗ₜ[R] (1 : (locAwayAlg R g : Type u)) = _
          rw [(locAwayMap R f).hom.commutes c] }
  let homHom : pushoutAlg (locAwayMap R f) (locAwayMap R g) ⟶ locAwayAlg R (f * g) :=
    pushoutDesc (locAwayMulLeft R f g) (locAwayMulRight R f g)
      ((locAwayMap_mulLeft R f g).trans (locAwayMap_mulRight R f g).symm)
  have hcond : locAwayMap R f ≫ locAwayMulLeft R f g =
      locAwayMap R g ≫ locAwayMulRight R f g :=
    (locAwayMap_mulLeft R f g).trans (locAwayMap_mulRight R f g).symm
  { hom := homHom
    inv := invHom
    hom_inv_id := by
      refine pushout_hom_ext ?_ ?_
      · refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ RingHom.congr_fun
          (IsLocalization.ringHom_ext (M := Submonoid.powers f) (S := Localization.Away f)
            (RingHom.ext fun r ↦ ?_)) z)
        have h1 : (locAwayMulLeft R f g).hom (algebraMap R (Localization.Away f) r) =
            algebraMap R (Localization.Away (f * g)) r :=
          congrArg (fun ψ : R ⟶ _ ↦ ψ.hom r) (locAwayMap_mulLeft R f g)
        have h2 : invRingHom (algebraMap R (Localization.Away (f * g)) r) =
            (algebraMap R (locAwayAlg R f : Type u) r) ⊗ₜ[R] (1 : (locAwayAlg R g : Type u)) :=
          IsLocalization.Away.lift_eq (f * g) hunit r
        have hl : ((pushoutInl (locAwayMap R f) (locAwayMap R g) ≫ homHom ≫ invHom).hom)
              (algebraMap R (Localization.Away f) r) =
            invRingHom ((locAwayMulLeft R f g).hom (algebraMap R (Localization.Away f) r)) := by
          change invHom.hom (homHom.hom ((algebraMap R (Localization.Away f) r) ⊗ₜ[R] 1)) = _
          have hd : homHom.hom ((algebraMap R (Localization.Away f) r) ⊗ₜ[R]
                (1 : (locAwayAlg R g : Type u))) =
              (locAwayMulLeft R f g).hom (algebraMap R (Localization.Away f) r) :=
            congrArg (fun (ψ : locAwayAlg R f ⟶ locAwayAlg R (f * g)) ↦
                ψ.hom (algebraMap R (Localization.Away f) r))
              (pushoutInl_desc (locAwayMulLeft R f g) (locAwayMulRight R f g) hcond)
          exact congrArg invHom.hom hd
        exact hl.trans ((congrArg invRingHom h1).trans h2)
      · refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ RingHom.congr_fun
          (IsLocalization.ringHom_ext (M := Submonoid.powers g) (S := Localization.Away g)
            (RingHom.ext fun r ↦ ?_)) z)
        have h1 : (locAwayMulRight R f g).hom (algebraMap R (Localization.Away g) r) =
            algebraMap R (Localization.Away (f * g)) r :=
          congrArg (fun ψ : R ⟶ _ ↦ ψ.hom r) (locAwayMap_mulRight R f g)
        have h2 : invRingHom (algebraMap R (Localization.Away (f * g)) r) =
            (1 : (locAwayAlg R f : Type u)) ⊗ₜ[R] (algebraMap R (locAwayAlg R g : Type u) r) := by
          have hL : invRingHom (algebraMap R (Localization.Away (f * g)) r) = baseRingHom r :=
            IsLocalization.Away.lift_eq (f * g) hunit r
          have hsq : baseRingHom r =
              (1 : (locAwayAlg R f : Type u)) ⊗ₜ[R] (algebraMap R (locAwayAlg R g : Type u) r) :=
            RingHom.congr_fun
              (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
                (R := R) (A := (locAwayAlg R f : Type u))
                (B := (locAwayAlg R g : Type u))) r
          exact hL.trans hsq
        have hr : ((pushoutInr (locAwayMap R f) (locAwayMap R g) ≫ homHom ≫ invHom).hom)
              (algebraMap R (Localization.Away g) r) =
            invRingHom ((locAwayMulRight R f g).hom (algebraMap R (Localization.Away g) r)) := by
          change invHom.hom (homHom.hom ((1 : (locAwayAlg R f : Type u)) ⊗ₜ[R]
              (algebraMap R (Localization.Away g) r))) = _
          have hd : homHom.hom ((1 : (locAwayAlg R f : Type u)) ⊗ₜ[R]
                (algebraMap R (Localization.Away g) r)) =
              (locAwayMulRight R f g).hom (algebraMap R (Localization.Away g) r) :=
            congrArg (fun (ψ : locAwayAlg R g ⟶ locAwayAlg R (f * g)) ↦
                ψ.hom (algebraMap R (Localization.Away g) r))
              (pushoutInr_desc (locAwayMulLeft R f g) (locAwayMulRight R f g) hcond)
          exact congrArg invHom.hom hd
        exact hr.trans ((congrArg invRingHom h1).trans h2)
    inv_hom_id := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ RingHom.congr_fun
        (IsLocalization.ringHom_ext (M := Submonoid.powers (f * g))
          (S := Localization.Away (f * g)) (RingHom.ext fun r ↦ ?_)) z)
      have h1 : invRingHom (algebraMap R (Localization.Away (f * g)) r) =
          (algebraMap R (locAwayAlg R f : Type u) r) ⊗ₜ[R] (1 : (locAwayAlg R g : Type u)) :=
        IsLocalization.Away.lift_eq (f * g) hunit r
      have h2 : homHom.hom
            ((algebraMap R (locAwayAlg R f : Type u) r) ⊗ₜ[R]
              (1 : (locAwayAlg R g : Type u))) =
          (locAwayMulLeft R f g).hom (algebraMap R (Localization.Away f) r) :=
        congrArg (fun (ψ : locAwayAlg R f ⟶ locAwayAlg R (f * g)) ↦
            ψ.hom (algebraMap R (Localization.Away f) r))
          (pushoutInl_desc (locAwayMulLeft R f g) (locAwayMulRight R f g) hcond)
      exact ((congrArg homHom.hom h1).trans h2).trans
        (congrArg (fun ψ : R ⟶ _ ↦ ψ.hom r) (locAwayMap_mulLeft R f g)) }

private theorem pushoutLocAwayIso_hom_inl (R : CommAlgCat.{u} k) (f g : R) :
    pushoutInl (locAwayMap R f) (locAwayMap R g) ≫ (pushoutLocAwayIso R f g).hom =
      locAwayMulLeft R f g :=
  pushoutInl_desc (locAwayMulLeft R f g) (locAwayMulRight R f g)
    ((locAwayMap_mulLeft R f g).trans (locAwayMap_mulRight R f g).symm)

private theorem pushoutLocAwayIso_hom_inr (R : CommAlgCat.{u} k) (f g : R) :
    pushoutInr (locAwayMap R f) (locAwayMap R g) ≫ (pushoutLocAwayIso R f g).hom =
      locAwayMulRight R f g :=
  pushoutInr_desc (locAwayMulLeft R f g) (locAwayMulRight R f g)
    ((locAwayMap_mulLeft R f g).trans (locAwayMap_mulRight R f g).symm)

/-- Every fppf sheaf is a Zariski sheaf. -/
theorem IsFppfSheaf.isZariskiSheaf {X : KFunctor k} (hX : IsFppfSheaf X) : IsZariskiSheaf X := by
  intro R n f hspan
  let S : Fin n → CommAlgCat.{u} k := fun i ↦ locAwayAlg R (f i)
  let φ : ∀ i : Fin n, R ⟶ S i := fun i ↦ locAwayMap R (f i)
  have hcov : IsFppfCoveringFamily φ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hfp : Algebra.FinitePresentation R (Localization.Away (f i)) :=
        IsLocalization.Away.finitePresentation (f i)
      exact (@RingHom.finitePresentation_algebraMap R (Localization.Away (f i)) _ _ _).mpr hfp
    · let _ : Algebra R (∀ i : Fin n, Localization.Away (f i)) := Pi.algebra _ _
      have hflat (i : Fin n) : Module.Flat R (Localization.Away (f i)) :=
        IsLocalization.flat (Localization.Away (f i)) (Submonoid.powers (f i))
      have hffPi : Module.FaithfullyFlat R (∀ i : Fin n, Localization.Away (f i)) := by
        refine Module.FaithfullyFlat.pi_of_exists_submodule_ne_top fun m hm ↦ ?_
        by_contra! hall
        have hrange : Set.range f ≤ m := by
          rintro _ ⟨i, rfl⟩
          by_contra hfi
          have htop_map : Ideal.map (algebraMap R (Localization.Away (f i))) m = ⊤ := by
            simpa [Ideal.smul_top_eq_map] using hall i
          have hdisj : ¬ Disjoint ((Submonoid.powers (f i) : Set R)) (m : Set R) := by
            rw [← IsLocalization.map_algebraMap_ne_top_iff_disjoint
              (Submonoid.powers (f i)) (Localization.Away (f i)) m]
            exact not_not.mpr htop_map
          obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := Set.not_disjoint_iff.mp hdisj
          exact hfi (hm.isPrime.mem_of_pow_mem m' hm')
        exact hm.ne_top (top_le_iff.mp (hspan ▸ Ideal.span_le.mpr hrange))
      have hffRing : RingHom.FaithfullyFlat (algebraMap R (∀ i : Fin n, Localization.Away (f i))) :=
        RingHom.faithfullyFlat_algebraMap_iff.mpr hffPi
      have heq : (CommAlgCat.piLift φ).hom.toRingHom =
          algebraMap R (∀ i : Fin n, Localization.Away (f i)) :=
        RingHom.ext fun _ ↦ funext fun _ ↦ rfl
      rw [heq]
      exact hffRing
  obtain ⟨hinj, hglue⟩ := hX R n S φ hcov
  refine ⟨hinj, fun s hs ↦ hglue s fun i j ↦ ?_⟩
  let e := pushoutLocAwayIso R (f i) (f j)
  have hl : pushoutInl (φ i) (φ j) ≫ e.hom = locAwayMulLeft R (f i) (f j) :=
    pushoutLocAwayIso_hom_inl R (f i) (f j)
  have hr : pushoutInr (φ i) (φ j) ≫ e.hom = locAwayMulRight R (f i) (f j) :=
    pushoutLocAwayIso_hom_inr R (f i) (f j)
  apply (Iso.toEquiv (X.mapIso e)).injective
  have lhs_eq : (Iso.toEquiv (X.mapIso e))
      (X.map (pushoutInl (φ i) (φ j)) (s i)) = X.map (locAwayMulLeft R (f i) (f j)) (s i) := by
    change X.map e.hom (X.map (pushoutInl (φ i) (φ j)) (s i)) = _
    rw [← Functor.map_comp_apply, hl]
  have rhs_eq : (Iso.toEquiv (X.mapIso e))
      (X.map (pushoutInr (φ i) (φ j)) (s j)) = X.map (locAwayMulRight R (f i) (f j)) (s j) := by
    change X.map e.hom (X.map (pushoutInr (φ i) (φ j)) (s j)) = _
    rw [← Functor.map_comp_apply, hr]
  rw [lhs_eq, rhs_eq]
  exact hs i j

/-- Every fppf sheaf satisfies `(FP1)`. -/
theorem IsFppfSheaf.satisfiesFP1 {X : KFunctor k} (hX : IsFppfSheaf X) : SatisfiesFP1 X :=
  hX.isZariskiSheaf.satisfiesFP1

/-- Characterization of fppf sheaves: $X$ is an fppf sheaf if and only if it satisfies `(FP1)`
and `(FP2)`. -/
theorem isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2 {X : KFunctor k} :
    IsFppfSheaf X ↔ SatisfiesFP1 X ∧ SatisfiesFP2 X := by
  refine ⟨fun hX ↦ ⟨hX.satisfiesFP1, fun {R S} φ hφ ↦ ?_⟩, fun ⟨hfp1, hfp2⟩ R n S φ hcov ↦ ?_⟩
  · let S₁ : Fin 1 → CommAlgCat.{u} k := fun _ ↦ S
    let φ₁ : ∀ _ : Fin 1, R ⟶ S := fun _ ↦ φ
    let eS : CommAlgCat.piAlg S₁ ≅ S :=
      CommAlgCat.isoMk
        { toFun := fun v ↦ v 0
          invFun := fun s _ ↦ s
          left_inv := fun v ↦ funext fun i ↦ by rw [Fin.eq_zero i]
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
    have hLift : CommAlgCat.piLift φ₁ ≫ eS.hom = φ :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
    have hcov₁ : IsFppfCoveringFamily φ₁ := by
      rw [isFppfCoveringFamily_iff_isFppfHom_piLift]
      have heq : CommAlgCat.piLift φ₁ = φ ≫ eS.inv := by simp [← hLift]
      rw [heq]; exact hφ.comp (IsFppfHom.of_iso eS.symm)
    obtain ⟨hinj, hglue⟩ := hX R 1 S₁ φ₁ hcov₁
    exact ⟨fun x y hxy ↦ hinj x y fun _ ↦ hxy,
      fun s hs ↦ let ⟨x, hx⟩ := hglue (fun _ ↦ s) fun _ _ ↦ hs; ⟨x, hx 0⟩⟩
  · have hΦ : IsFppfHom (CommAlgCat.piLift φ) :=
      isFppfCoveringFamily_iff_isFppfHom_piLift.mp hcov
    let P := CommAlgCat.piAlg S
    let Φ := CommAlgCat.piLift φ
    obtain ⟨hinjP, hglueP⟩ := hfp2 Φ hΦ
    let fProj (x : X.obj P) (i : Fin n) : X.obj (S i) := X.map (CommAlgCat.piProj S i) x
    have hbijS : Function.Bijective fProj := hfp1 n S
    let eProj : X.obj P ≃ ∀ i : Fin n, X.obj (S i) := Equiv.ofBijective fProj hbijS
    refine ⟨fun x y hxy ↦ hinjP x y <| eProj.injective <| funext fun i ↦ ?_, fun s hs ↦ ?_⟩
    · change fProj (X.map Φ x) i = fProj (X.map Φ y) i
      dsimp [fProj]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, CommAlgCat.piLift_piProj]
      exact hxy i
    · let _ (i : Fin n) : Algebra R (S i) := (φ i).hom.toRingHom.toAlgebra
      let _ : Algebra R (∀ i, S i) := Pi.algebra _ _
      let _ : IsScalarTower k R (∀ i, S i) := IsScalarTower.of_algHom Φ.hom
      let _ (i : Fin n) : IsScalarTower k R (S i) := IsScalarTower.of_algHom (φ i).hom
      let T : Fin (n * n) → CommAlgCat.{u} k := fun q ↦
        pushoutAlg (φ (finProdFinEquiv.symm q).1) (φ (finProdFinEquiv.symm q).2)
      let _ (q : Fin (n * n)) : Algebra R (T q : Type u) :=
        ((φ (finProdFinEquiv.symm q).1) ≫
          pushoutInl (φ (finProdFinEquiv.symm q).1)
            (φ (finProdFinEquiv.symm q).2)).hom.toRingHom.toAlgebra
      let _ : Algebra R (∀ q : Fin (n * n), (T q : Type u)) := Pi.algebra _ _
      let e₁ : (∀ i, S i) ⊗[R] (∀ j, S j) ≃ₐ[R] ∀ j : Fin n, (∀ i, S i) ⊗[R] S j :=
        Algebra.TensorProduct.piRight R R (∀ i, S i) (fun j ↦ (S j : Type u))
      let e₂ : (∀ j : Fin n, (∀ i, S i) ⊗[R] S j) ≃ₐ[R] ∀ j i : Fin n, S i ⊗[R] S j :=
        AlgEquiv.piCongrRight fun j ↦
          (Algebra.TensorProduct.comm R (∀ i, S i) (S j)).trans
            ((Algebra.TensorProduct.piRight R R (S j) (fun i ↦ (S i : Type u))).trans
              (AlgEquiv.piCongrRight fun i ↦ Algebra.TensorProduct.comm R (S j) (S i)))
      let e₃a : (∀ j i : Fin n, S i ⊗[R] S j) ≃ₐ[R]
          ∀ p : Fin n × Fin n, (S p.1 : Type u) ⊗[R] (S p.2 : Type u) :=
        { toFun := fun f p ↦ f p.2 p.1
          invFun := fun g j i ↦ g (i, j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun r ↦ funext fun p ↦ by
            simp [Algebra.TensorProduct.algebraMap_apply] }
      let e₃b : (∀ p : Fin n × Fin n, (S p.1 : Type u) ⊗[R] (S p.2 : Type u)) ≃ₐ[R]
          ∀ q : Fin (n * n), (T q : Type u) :=
        { toEquiv :=
            Equiv.piCongrLeft' (fun p : Fin n × Fin n ↦ (S p.1 : Type u) ⊗[R] (S p.2 : Type u))
              finProdFinEquiv
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      let e₃ : (∀ j i : Fin n, S i ⊗[R] S j) ≃ₐ[R] ∀ q : Fin (n * n), (T q : Type u) :=
        e₃a.trans e₃b
      let isoPP : pushoutAlg Φ Φ ≅ CommAlgCat.piAlg T :=
        CommAlgCat.isoMk ((e₁.trans (e₂.trans e₃)).restrictScalars k)
      have he123 (p₁ p₂ : ∀ i, S i) (q : Fin (n * n)) :
          (e₁.trans (e₂.trans e₃)) (p₁ ⊗ₜ[R] p₂) q =
            p₁ (finProdFinEquiv.symm q).1 ⊗ₜ[R] p₂ (finProdFinEquiv.symm q).2 := by
        change e₃b (e₃a (e₂ (e₁ (p₁ ⊗ₜ[R] p₂)))) q = _
        have h1 : e₁ (p₁ ⊗ₜ[R] p₂) = fun j ↦ p₁ ⊗ₜ[R] p₂ j := by
          ext j; simp [e₁, Algebra.TensorProduct.piRight_tmul]
        rw [h1]
        rfl
      have hinl (q : Fin (n * n)) :
          pushoutInl Φ Φ ≫ isoPP.hom ≫ CommAlgCat.piProj T q =
            CommAlgCat.piProj S (finProdFinEquiv.symm q).1 ≫
              pushoutInl (φ (finProdFinEquiv.symm q).1) (φ (finProdFinEquiv.symm q).2) := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun p ↦ ?_)
        change (e₁.trans (e₂.trans e₃)) (p ⊗ₜ[R] 1) q =
          (p (finProdFinEquiv.symm q).1) ⊗ₜ[R] (1 : (S (finProdFinEquiv.symm q).2 : Type u))
        exact he123 p 1 q
      have hinr (q : Fin (n * n)) :
          pushoutInr Φ Φ ≫ isoPP.hom ≫ CommAlgCat.piProj T q =
            CommAlgCat.piProj S (finProdFinEquiv.symm q).2 ≫
              pushoutInr (φ (finProdFinEquiv.symm q).1) (φ (finProdFinEquiv.symm q).2) := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun p ↦ ?_)
        change (e₁.trans (e₂.trans e₃)) (1 ⊗ₜ[R] p) q =
          (1 : (S (finProdFinEquiv.symm q).1 : Type u)) ⊗ₜ[R] (p (finProdFinEquiv.symm q).2)
        exact he123 1 p q
      let sP : X.obj P := eProj.symm s
      have hsP (i : Fin n) : X.map (CommAlgCat.piProj S i) sP = s i :=
        congrFun (eProj.apply_symm_apply s) i
      have hPP : X.map (pushoutInl Φ Φ) sP = X.map (pushoutInr Φ Φ) sP := by
        apply (Iso.toEquiv (X.mapIso isoPP)).injective
        apply (Equiv.ofBijective _ (hfp1 (n * n) T)).injective
        refine funext fun q ↦ ?_
        have hL1 : X.map (CommAlgCat.piProj T q) (X.map isoPP.hom (X.map (pushoutInl Φ Φ) sP)) =
            X.map (pushoutInl Φ Φ ≫ isoPP.hom ≫ CommAlgCat.piProj T q) sP := by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        have hR1 : X.map (CommAlgCat.piProj T q) (X.map isoPP.hom (X.map (pushoutInr Φ Φ) sP)) =
            X.map (pushoutInr Φ Φ ≫ isoPP.hom ≫ CommAlgCat.piProj T q) sP := by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        change X.map (CommAlgCat.piProj T q) (X.map isoPP.hom (X.map (pushoutInl Φ Φ) sP)) =
          X.map (CommAlgCat.piProj T q) (X.map isoPP.hom (X.map (pushoutInr Φ Φ) sP))
        rw [hL1, hR1, hinl q, hinr q, Functor.map_comp_apply, Functor.map_comp_apply, hsP, hsP]
        exact hs _ _
      obtain ⟨x, hx⟩ := hglueP sP hPP
      refine ⟨x, fun i ↦ ?_⟩
      have hi : φ i = Φ ≫ CommAlgCat.piProj S i := (CommAlgCat.piLift_piProj φ i).symm
      rw [hi, Functor.map_comp_apply, hx, hsP]

private theorem schemePointsFunctor_isSheaf_zariski (Y : Over (Spec (CommRingCat.of k))) :
    IsZariskiSheaf (schemePointsFunctor Y) := by
  let Ysh : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (Type u) :=
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))).yoneda.obj Y
  have hSheaf : Presieve.IsSheaf (TauCeti.CommAlgCat.fppfTopology k)
      ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (algSpec (CommRingCat.of k)).op_comp_isSheaf
        (TauCeti.CommAlgCat.fppfTopology k)
        (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) Ysh
  intro R n f hspan
  let S_fam (i : Fin n) := locAwayAlg R (f i)
  let g_fam (i : Fin n) : op (S_fam i) ⟶ op R := (locAwayMap R (f i)).op
  have hmem : Sieve.ofArrows (fun i ↦ op (S_fam i)) g_fam ∈
      TauCeti.CommAlgCat.fppfTopology k (op R) := by
    let _ : (algSpec (CommRingCat.of k)).Full :=
      (algSpec.fullyFaithful (R := CommRingCat.of k)).full
    let _ : (algSpec (CommRingCat.of k)).Faithful :=
      (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
    rw [TauCeti.CommAlgCat.fppfTopology_def, Functor.mem_inducedTopology_iff_of_isCoverDense,
      Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows]
    refine Precoverage.generate_mem_toGrothendieck
      (Scheme.zariskiPrecoverage_le_fppfPrecoverage _ ?_)
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
    · have hxR : (x : PrimeSpectrum R) ∈ (⊤ : TopologicalSpace.Opens (PrimeSpectrum R)) :=
        trivial
      rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hspan] at hxR
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxR
      have hi' : x ∈ Set.range ⇑(Spec.map (CommRingCat.ofHom
          (algebraMap (R : Type u) (Localization.Away (f i))))) := by
        change x ∈ Set.range (PrimeSpectrum.comap
          (algebraMap (R : Type u) (Localization.Away (f i))))
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
        exact hi
      exact ⟨i, hi'⟩
    · change IsOpenImmersion
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f i)))))
      exact IsOpenImmersion.of_isLocalization (f i)
  have hFor := (Presieve.isSheafFor_iff_generate _).mpr (hSheaf _ hmem)
  rw [Presieve.isSheafFor_arrows_iff] at hFor
  refine ⟨fun x y hxy ↦ ?_, fun s hs ↦ ?_⟩
  · have hx' : ∀ i : Fin n,
        ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map (g_fam i).op x =
          (schemePointsFunctor Y).map (locAwayMap R (f i)) x := fun _ ↦ rfl
    let fam : ∀ i : Fin n, ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).obj (op (op (S_fam i))) :=
      fun i ↦ (schemePointsFunctor Y).map (locAwayMap R (f i)) x
    have hcomp : Presieve.Arrows.Compatible ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj) g_fam fam :=
      fun i j Z p₁ p₂ hp ↦ by
        have h1 : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op (fam i) =
            (schemePointsFunctor Y).map (locAwayMap R (f i) ≫ p₁.unop) x := by
          change (schemePointsFunctor Y).map p₁.unop
              ((schemePointsFunctor Y).map (locAwayMap R (f i)) x) =
            (schemePointsFunctor Y).map (locAwayMap R (f i) ≫ p₁.unop) x
          rw [← CategoryTheory.Functor.map_comp_apply]
        have h2 : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op (fam j) =
            (schemePointsFunctor Y).map (locAwayMap R (f j) ≫ p₂.unop) x := by
          change (schemePointsFunctor Y).map p₂.unop
              ((schemePointsFunctor Y).map (locAwayMap R (f j)) x) =
            (schemePointsFunctor Y).map (locAwayMap R (f j) ≫ p₂.unop) x
          rw [← CategoryTheory.Functor.map_comp_apply]
        have hcond : locAwayMap R (f i) ≫ p₁.unop = locAwayMap R (f j) ≫ p₂.unop :=
          Quiver.Hom.op_inj hp
        rw [h1, h2, hcond]
    obtain ⟨z, _, huniq⟩ := hFor fam hcomp
    have hzx : x = z := huniq x fun _ ↦ rfl
    have hzy : y = z := huniq y fun i ↦ (hxy i).symm
    exact hzx.trans hzy.symm
  · have hcomp : Presieve.Arrows.Compatible ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj) g_fam s :=
      fun i j Z p₁ p₂ hp ↦ by
        let α : S_fam i ⟶ Z.unop := p₁.unop
        let β : S_fam j ⟶ Z.unop := p₂.unop
        have hcond : locAwayMap R (f i) ≫ α = locAwayMap R (f j) ≫ β := Quiver.Hom.op_inj hp
        let d : pushoutAlg (locAwayMap R (f i)) (locAwayMap R (f j)) ⟶ Z.unop :=
          pushoutDesc α β hcond
        let u := (pushoutLocAwayIso R (f i) (f j)).inv ≫ d
        have hl : locAwayMulLeft R (f i) (f j) ≫ u = α := by
          rw [← pushoutLocAwayIso_hom_inl R (f i) (f j), Category.assoc, Iso.hom_inv_id_assoc,
            pushoutInl_desc]
        have hr : locAwayMulRight R (f i) (f j) ≫ u = β := by
          rw [← pushoutLocAwayIso_hom_inr R (f i) (f j), Category.assoc, Iso.hom_inv_id_assoc,
            pushoutInr_desc]
        have lhs_eq : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op (s i) =
            (schemePointsFunctor Y).map α (s i) := rfl
        have rhs_eq : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op (s j) =
            (schemePointsFunctor Y).map β (s j) := rfl
        have hlhs : (schemePointsFunctor Y).map α (s i) =
            (schemePointsFunctor Y).map u
              ((schemePointsFunctor Y).map (locAwayMulLeft R (f i) (f j)) (s i)) := by
          rw [← hl, CategoryTheory.Functor.map_comp_apply]
        have hrhs : (schemePointsFunctor Y).map β (s j) =
            (schemePointsFunctor Y).map u
              ((schemePointsFunctor Y).map (locAwayMulRight R (f i) (f j)) (s j)) := by
          rw [← hr, CategoryTheory.Functor.map_comp_apply]
        rw [lhs_eq, rhs_eq, hlhs, hrhs, hs i j]
    obtain ⟨z, hz, _⟩ := hFor s hcomp
    exact ⟨z, hz⟩

private theorem schemePointsFunctor_satisfiesFP2 (Y : Over (Spec (CommRingCat.of k))) :
    SatisfiesFP2 (schemePointsFunctor Y) := by
  let Ysh : Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (Type u) :=
    (Scheme.fppfTopology.over (Spec (CommRingCat.of k))).yoneda.obj Y
  have hSheaf : Presieve.IsSheaf (TauCeti.CommAlgCat.fppfTopology k)
      ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (algSpec (CommRingCat.of k)).op_comp_isSheaf
        (TauCeti.CommAlgCat.fppfTopology k)
        (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) Ysh
  intro R S φ hφ
  have hmem := TauCeti.CommAlgCat.generate_singleton_op_mem_fppfTopology φ hφ.1 hφ.2
  have hFor := Presieve.isSheafFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hSheaf _ hmem))
  refine ⟨fun x y hxy ↦ ?_, fun s hs ↦ ?_⟩
  · have hcomp : ∀ {Z : (CommAlgCat.{u} k)ᵒᵖ} (p₁ p₂ : Z ⟶ op S), p₁ ≫ φ.op = p₂ ≫ φ.op →
        ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op ((schemePointsFunctor Y).map φ x) =
          ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op
            ((schemePointsFunctor Y).map φ x) := by
      intro Z p₁ p₂ hp
      have h1 : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op
            ((schemePointsFunctor Y).map φ x) =
          (schemePointsFunctor Y).map (φ ≫ p₁.unop) x := by
        change (schemePointsFunctor Y).map p₁.unop ((schemePointsFunctor Y).map φ x) =
          (schemePointsFunctor Y).map (φ ≫ p₁.unop) x
        rw [← CategoryTheory.Functor.map_comp_apply]
      have h2 : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op
            ((schemePointsFunctor Y).map φ x) =
          (schemePointsFunctor Y).map (φ ≫ p₂.unop) x := by
        change (schemePointsFunctor Y).map p₂.unop ((schemePointsFunctor Y).map φ x) =
          (schemePointsFunctor Y).map (φ ≫ p₂.unop) x
        rw [← CategoryTheory.Functor.map_comp_apply]
      have hcond : φ ≫ p₁.unop = φ ≫ p₂.unop := Quiver.Hom.op_inj hp
      rw [h1, h2, hcond]
    obtain ⟨z, _, huniq⟩ := hFor ((schemePointsFunctor Y).map φ x) hcomp
    have hzx : x = z := huniq x rfl
    have hzy : y = z := huniq y hxy.symm
    exact hzx.trans hzy.symm
  · have hcomp : ∀ {Z : (CommAlgCat.{u} k)ᵒᵖ} (p₁ p₂ : Z ⟶ op S), p₁ ≫ φ.op = p₂ ≫ φ.op →
        ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op s =
          ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op s := by
      intro Z p₁ p₂ hp
      have hcond : φ ≫ p₁.unop = φ ≫ p₂.unop := Quiver.Hom.op_inj hp
      let u := pushoutDesc p₁.unop p₂.unop hcond
      have hl : pushoutInl φ φ ≫ u = p₁.unop := pushoutInl_desc _ _ _
      have hr : pushoutInr φ φ ≫ u = p₂.unop := pushoutInr_desc _ _ _
      have lhs_eq : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₁.op s =
          (schemePointsFunctor Y).map p₁.unop s := rfl
      have rhs_eq : ((algSpec (CommRingCat.of k)).op ⋙ Ysh.obj).map p₂.op s =
          (schemePointsFunctor Y).map p₂.unop s := rfl
      rw [lhs_eq, rhs_eq, ← hl, ← hr, CategoryTheory.Functor.map_comp_apply,
        CategoryTheory.Functor.map_comp_apply, hs]
    obtain ⟨z, hz, _⟩ := hFor s hcomp
    exact ⟨z, hz⟩

/-- Every $k$-functor representable by schemes over $\mathrm{Spec}\,k$ is an fppf sheaf. -/
theorem IsSchemeRepresentable.isFppfSheaf {X : KFunctor k} (hX : IsSchemeRepresentable X) :
    IsFppfSheaf X := by
  obtain ⟨Y, ⟨e⟩⟩ := hX
  refine IsFppfSheaf.of_iso ?_ e
  rw [isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2]
  exact ⟨(schemePointsFunctor_isSheaf_zariski Y).satisfiesFP1,
    schemePointsFunctor_satisfiesFP2 Y⟩

/-- Every affinely representable $k$-functor is an fppf sheaf. -/
theorem IsAffineRepresentable.isFppfSheaf {X : KFunctor k} (hX : IsAffineRepresentable X) :
    IsFppfSheaf X :=
  hX.isSchemeRepresentable.isFppfSheaf

end FppfSheaves

end AlgebraicGeometry

end Papers.arxiv_2112_00327
