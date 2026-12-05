module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2112_00327.Background.Sheaves

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# General Linear Group Functor, fppf Sheafification, Group Quotients, and Ind-Schemes

Formalizes the finite general linear group functor example (`AG_Paper.tex`, lines 887--895) and
Sections 2.27--2.28 (`Quotients and Sheafification` and `Ind-Schemes`, lines 981--1075) of
Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), under
standard Lean axioms.

* **Main declarations**: `generalLinearFinGroupFunctor`,
  `coyonedaAlgIsoGeneralLinearFinGroupFunctor`, `IsClosedSubfunctor.image_ι`,
  `fppfSheafifySubfunctor`, `isFppfSheaf_fppfSheafifySubfunctor`,
  `fppfSheafifySubfunctor_existsUnique`, `IsClosedSubfunctor.isFppfSheaf`, `fppfImage`,
  `KGroupAction`, `FppfSheafCat`, `KGroupAction.IsFppfQuotient`,
  `KGroupAction.stabilizerGroupFunctor`, `KGroupAction.fppfOrbit`,
  `KGroupAction.orbitStabilizerIso`, `KGroupAction.fppfSuborbit`,
  `KGroupAction.isFppfQuotient_fppfSuborbit`, `IsIndScheme`, `IsIndScheme.isFppfSheaf`.
* **Notation note**: In `\label{eq: image of a subfunctor under the quotient map}` (`AG_Paper.tex`,
  line 1055, `arXiv:2112.00327v1`), specializing `\eqref{eq: fppf-image description}` (line 1030)
  and `\eqref{eq: fppf orbit}` (line 1041) along an fppf morphism `\varphi : R \to S` types the
  witness in `S` (`z \in \mathcal{Z}(S)` acting on `x^S`, `KGroupAction.mem_fppfSuborbit_iff`).
* **Source discrepancies**: None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.TensorProduct

namespace AlgebraicGeometry
universe u

/-! ### 1. Finite General Linear Group Functor and Transitivity of Closed Subfunctors -/

section GeneralLinearAndClosedTransitivity
/-- The finite general linear $k$-group functor $\mathrm{GL}_n : R \mapsto \mathrm{GL}_n(R)$. -/
def generalLinearFinGroupFunctor (k : Type u) [CommRing k] (n : ℕ) : KGroupFunctor k where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl
  map_comp _ _ :=
    GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl
@[grind =] theorem generalLinearFinGroupFunctor_obj (k : Type u) [CommRing k] (n : ℕ)
    (R : CommAlgCat.{u} k) :
    ((generalLinearFinGroupFunctor k n).obj R : Type u) = Matrix.GeneralLinearGroup (Fin n) R := rfl
@[simp] theorem generalLinearFinGroupFunctor_map_apply (k : Type u) [CommRing k] (n : ℕ)
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (((generalLinearFinGroupFunctor k n).map φ).hom g :
      Matrix.GeneralLinearGroup (Fin n) S).1 i j = φ.hom (g.1 i j) := rfl

/-- Generic $n \times n$ matrix over $k[x_{ij}]$ with $(i, j)$-entry $X_{(i, j)}$. -/
noncomputable def genericFinMatrix (k : Type u) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) := Matrix.of fun i j ↦ .X (i, j)
/-- Determinant of the generic $n \times n$ matrix `genericFinMatrix k n`. -/
noncomputable def genericFinDet (k : Type u) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) k := Matrix.det (genericFinMatrix k n)
/-- Coordinate $k$-algebra $k[x_{ij}]_{\det(x)}$ representing $\mathrm{GL}_n$. -/
noncomputable def generalLinearFinCoordAlg (k : Type u) [CommRing k] (n : ℕ) : CommAlgCat.{u} k :=
  CommAlgCat.of k (Localization.Away (genericFinDet k n))
theorem generalLinearFinDet_isUnit {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    IsUnit ((MvPolynomial.aeval fun p : Fin n × Fin n ↦ g.1 p.1 p.2) (genericFinDet k n)) := by
  let ev : MvPolynomial (Fin n × Fin n) k →ₐ[k] R := MvPolynomial.aeval fun p ↦ g.1 p.1 p.2
  have hmap : ev.toRingHom.mapMatrix (genericFinMatrix k n) = g.1 :=
    Matrix.ext fun i j ↦ MvPolynomial.aeval_X _ (i, j)
  have hdet : ev (genericFinDet k n) = g.1.det := by
    rw [← hmap]; exact RingHom.map_det ev.toRingHom (genericFinMatrix k n)
  exact hdet ▸ (Matrix.GeneralLinearGroup.det g).isUnit
/-- Classifying $k$-algebra morphism `generalLinearFinCoordAlg k n ⟶ R` associated to $g$. -/
noncomputable def generalLinearFinLift {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k}
    (g : Matrix.GeneralLinearGroup (Fin n) R) : generalLinearFinCoordAlg k n ⟶ R :=
  let P := MvPolynomial (Fin n × Fin n) k
  let ev : P →ₐ[k] R := MvPolynomial.aeval fun p : Fin n × Fin n ↦ g.1 p.1 p.2
  let _ : Algebra P R := ev.toRingHom.toAlgebra; let _ : IsScalarTower k P R := .of_algHom ev
  CommAlgCat.ofHom <| (IsLocalization.Away.liftAlgHom (genericFinDet k n)
    (f := Algebra.ofId P R) (generalLinearFinDet_isUnit g)).restrictScalars k
theorem generalLinearFinLift_algebraMap_X {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (generalLinearFinLift g).hom (algebraMap (MvPolynomial (Fin n × Fin n) k)
      (Localization.Away (genericFinDet k n)) (MvPolynomial.X (i, j))) = g.1 i j := by
  let P := MvPolynomial (Fin n × Fin n) k
  let _ : Algebra P R := (MvPolynomial.aeval fun p : Fin n × Fin n ↦ g.1 p.1 p.2).toAlgebra
  change IsLocalization.Away.lift (genericFinDet k n) (generalLinearFinDet_isUnit g)
    (algebraMap P (Localization.Away (genericFinDet k n)) (MvPolynomial.X (i, j))) = g.1 i j
  exact (IsLocalization.Away.lift_eq (genericFinDet k n) (generalLinearFinDet_isUnit g)
    (MvPolynomial.X (i, j))).trans (MvPolynomial.aeval_X _ (i, j))
/-- Evaluation of `generalLinearFinCoordAlg k n ⟶ R` in $\mathrm{GL}_n(R)$. -/
noncomputable def generalLinearFinEval {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k}
    (ψ : generalLinearFinCoordAlg k n ⟶ R) : Matrix.GeneralLinearGroup (Fin n) R :=
  let P := MvPolynomial (Fin n × Fin n) k; let d : P := genericFinDet k n
  let ψP : P →ₐ[k] R := ψ.hom.comp (IsScalarTower.toAlgHom k P (Localization.Away d))
  have hdet : (ψP.toRingHom.mapMatrix (genericFinMatrix k n)).det =
      ψ.hom (algebraMap P (Localization.Away d) d) :=
    (RingHom.map_det ψP.toRingHom (genericFinMatrix k n)).symm
  Matrix.GeneralLinearGroup.mk'' (ψP.toRingHom.mapMatrix (genericFinMatrix k n))
    (hdet ▸ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map ψ.hom)
/-- Bijection $(k[x_{ij}]_{\det(x)} \longrightarrow R) \simeq \mathrm{GL}_n(R)$. -/
noncomputable def generalLinearFinEquiv (k : Type u) [CommRing k] (n : ℕ) (R : CommAlgCat.{u} k) :
    (generalLinearFinCoordAlg k n ⟶ R) ≃ Matrix.GeneralLinearGroup (Fin n) R where
  toFun := generalLinearFinEval
  invFun := generalLinearFinLift
  left_inv ψ := by
    let P := MvPolynomial (Fin n × Fin n) k; let d : P := genericFinDet k n
    have halg : (generalLinearFinLift (generalLinearFinEval ψ)).hom.comp
        (IsScalarTower.toAlgHom k P (Localization.Away d)) =
        ψ.hom.comp (IsScalarTower.toAlgHom k P (Localization.Away d)) :=
      MvPolynomial.algHom_ext fun p ↦
        generalLinearFinLift_algebraMap_X (generalLinearFinEval ψ) p.1 p.2
    exact CommAlgCat.hom_ext <| AlgHom.ext <| RingHom.congr_fun <|
      IsLocalization.ringHom_ext (M := Submonoid.powers d) (S := Localization.Away d) <|
        RingHom.ext fun z ↦ AlgHom.congr_fun halg z
  right_inv g := Matrix.GeneralLinearGroup.ext fun i j ↦ generalLinearFinLift_algebraMap_X g i j
/-- Explicit natural isomorphism $h^{k[x_{ij}]_{\det(x)}} \cong \mathrm{GL}_n$. -/
noncomputable def coyonedaAlgIsoGeneralLinearFinGroupFunctor (k : Type u) [CommRing k] (n : ℕ) :
    coyonedaAlg (generalLinearFinCoordAlg k n) ≅ (generalLinearFinGroupFunctor k n).toKFunctor :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso (generalLinearFinEquiv k n R))
    fun {R _} φ ↦ ConcreteCategory.hom_ext _ _ fun (ψ : generalLinearFinCoordAlg k n ⟶ R) ↦
      Matrix.GeneralLinearGroup.ext (A := generalLinearFinEval (ψ ≫ φ))
        (B := Matrix.GeneralLinearGroup.map φ.hom.toRingHom (generalLinearFinEval ψ)) fun _ _ ↦ rfl
theorem isAffineRepresentable_generalLinearFinGroupFunctor (k : Type u) [CommRing k] (n : ℕ) :
    (generalLinearFinGroupFunctor k n).IsAffineRepresentable :=
  ⟨generalLinearFinCoordAlg k n, ⟨coyonedaAlgIsoGeneralLinearFinGroupFunctor k n⟩⟩
theorem isFppfSheaf_generalLinearFinGroupFunctor (k : Type u) [CommRing k] (n : ℕ) :
    IsFppfSheaf (generalLinearFinGroupFunctor k n).toKFunctor :=
  (isAffineRepresentable_generalLinearFinGroupFunctor k n).isFppfSheaf
variable {k : Type u} [CommRing k]
/-- Transitivity of closed subfunctors: if $Z \subseteq X$ is closed in $X$ and $W \subseteq Z$ is
closed in $Z$, then `W.image Z.ι` is closed in $X$. -/
theorem IsClosedSubfunctor.image_ι {X : KFunctor k} {Z : Subfunctor X}
    (hZ : IsClosedSubfunctor Z) {W : Subfunctor Z.toFunctor} (hW : IsClosedSubfunctor W) :
    IsClosedSubfunctor (W.image Z.ι) := fun R f ↦ by
  obtain ⟨𝔞, h𝔞⟩ := hZ R f; let Q : CommAlgCat.{u} k := CommAlgCat.of k (R ⧸ 𝔞)
  let q : R ⟶ Q := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k 𝔞)
  have hrange : Subfunctor.range (coyonedaAlgMap q ≫ f) ≤ Z := by
    rintro A _ ⟨ψ : Q ⟶ A, rfl⟩
    have h0 : q ≫ ψ ∈ (zeroLocusSubfunctor R 𝔞).obj A := fun r hr ↦ by
      change ψ.hom (Ideal.Quotient.mk 𝔞 r) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    rw [← h𝔞] at h0; exact h0
  let g : coyonedaAlg Q ⟶ Z.toFunctor := Subfunctor.lift (coyonedaAlgMap q ≫ f) hrange
  obtain ⟨𝔟, h𝔟⟩ := hW Q g
  refine ⟨𝔟.comap (Ideal.Quotient.mk 𝔞), Subfunctor.ext (funext fun A ↦ Set.ext fun φ ↦ ?_)⟩
  change f.app A φ ∈ (W.image Z.ι).obj A ↔
    𝔟.comap (Ideal.Quotient.mk 𝔞) ≤ RingHom.ker φ.hom.toRingHom
  refine ⟨fun ⟨z, hzW, hzf⟩ ↦ ?_, fun hker ↦ ?_⟩
  · have hφZ : φ ∈ (Z.preimage f).obj A := by change f.app A φ ∈ Z.obj A; rw [← hzf]; exact z.2
    rw [h𝔞] at hφZ
    let ψ : Q ⟶ A := CommAlgCat.ofHom (Ideal.Quotient.liftₐ 𝔞 φ.hom fun _ hr ↦ hφZ hr)
    have hqψ : q ≫ ψ = φ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
    have hgψ : g.app A ψ = z := Subtype.ext <| by
      change f.app A (q ≫ ψ) = z.1; rw [hqψ]; exact hzf.symm
    have hψW : ψ ∈ (W.preimage g).obj A := by change g.app A ψ ∈ W.obj A; rw [hgψ]; exact hzW
    rw [h𝔟] at hψW; exact fun _ hr ↦ hψW hr
  · have h𝔞_ker : ∀ r ∈ 𝔞, φ.hom r = 0 := fun r hr ↦ hker (by
      change Ideal.Quotient.mk 𝔞 r ∈ 𝔟; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact 𝔟.zero_mem)
    let ψ : Q ⟶ A := CommAlgCat.ofHom (Ideal.Quotient.liftₐ 𝔞 φ.hom h𝔞_ker)
    have hψ𝔟 : ψ ∈ (zeroLocusSubfunctor Q 𝔟).obj A := fun b hb ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b; exact hker hb
    rw [← h𝔟] at hψ𝔟
    exact ⟨g.app A ψ, hψ𝔟, by
      change f.app A (q ≫ ψ) = f.app A φ
      rw [show q ≫ ψ = φ from CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)]⟩

theorem IsClosedSubfunctor.of_preimage_ι {X : KFunctor k} {U Z : Subfunctor X} (hUZ : U ≤ Z)
    (hZ : IsClosedSubfunctor Z) (hU : IsClosedSubfunctor (U.preimage Z.ι)) :
    IsClosedSubfunctor U := by
  have himg : (U.preimage Z.ι).image Z.ι = U := Subfunctor.ext <| funext fun R ↦ Set.ext fun x ↦
    ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx ↦ ⟨⟨x, hUZ R hx⟩, hx, rfl⟩⟩
  exact himg ▸ hZ.image_ι hU

end GeneralLinearAndClosedTransitivity

/-! ### 2. Explicit fppf Sheafification of Subfunctors and fppf Images -/

section EasyFppfSheafification
variable {k : Type u} [CommRing k]

/-- Explicit fppf sheafification $\mathrm{sh}(X) \subseteq Y$ of a subfunctor $X \subseteq Y$. -/
def fppfSheafifySubfunctor {Y : KFunctor k} (X : Subfunctor Y) : Subfunctor Y where
  obj R := { y : Y.obj R | ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧ Y.map φ y ∈ X.obj S }
  map {_ _} ψ y := by
    rintro ⟨S, φ, hφ, hy⟩; refine ⟨pushoutAlg φ ψ, pushoutInr φ ψ, hφ.pushoutInr_of_left ψ, ?_⟩
    have hcomm : Y.map (pushoutInr φ ψ) (Y.map ψ y) = Y.map (pushoutInl φ ψ) (Y.map φ y) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, pushout_condition]
    exact hcomm ▸ X.map (pushoutInl φ ψ) hy
theorem fppfSheafifySubfunctor_def {Y : KFunctor k} (X : Subfunctor Y) (R : CommAlgCat.{u} k) :
    (fppfSheafifySubfunctor X).obj R =
      { y : Y.obj R | ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧ Y.map φ y ∈ X.obj S } :=
  rfl
@[simp, grind =] theorem mem_fppfSheafifySubfunctor_iff {Y : KFunctor k} {X : Subfunctor Y}
    {R : CommAlgCat.{u} k} {y : Y.obj R} : y ∈ (fppfSheafifySubfunctor X).obj R ↔
      ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧ Y.map φ y ∈ X.obj S := Iff.rfl
theorem le_fppfSheafifySubfunctor {Y : KFunctor k} (X : Subfunctor Y) :
    X ≤ fppfSheafifySubfunctor X := fun R _ hy ↦ ⟨R, 𝟙 R, IsFppfHom.id R, by simpa using hy⟩
theorem fppfSheafifySubfunctor_mono {Y : KFunctor k} : Monotone (@fppfSheafifySubfunctor k _ Y) :=
  fun _ _ h _ _ ⟨S, φ, hφ, hy⟩ ↦ ⟨S, φ, hφ, h S hy⟩
@[simp] theorem fppfSheafifySubfunctor_idem {Y : KFunctor k} (X : Subfunctor Y) :
    fppfSheafifySubfunctor (fppfSheafifySubfunctor X) = fppfSheafifySubfunctor X :=
  le_antisymm (fun _ _ ⟨_, φ, hφ, T, ψ, hψ, hy⟩ ↦
    ⟨T, φ ≫ ψ, hφ.comp hψ, by simpa [Functor.map_comp_apply] using hy⟩)
    (le_fppfSheafifySubfunctor _)

theorem satisfiesFP1_fppfSheafifySubfunctor {Y : KFunctor k} {X : Subfunctor Y}
    (hY : SatisfiesFP1 Y) (hX : SatisfiesFP1 X.toFunctor) :
    SatisfiesFP1 (fppfSheafifySubfunctor X).toFunctor := fun n R ↦ by
  refine ⟨fun x y hxy ↦ Subtype.ext <| (hY n R).1
      (funext fun i ↦ congrArg Subtype.val (congrFun hxy i)), fun t ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hY n R).2 fun i ↦ (t i).1; choose S φ hφ hx using fun i ↦ (t i).2
  obtain ⟨z, hz⟩ := (hX n S).2 fun i ↦ ⟨Y.map (φ i) (t i).1, hx i⟩
  have hmap_eq : Y.map (CommAlgCat.piMap φ) y = z.1 := (hY n S).1 <| funext fun i ↦ by
    have hi : Y.map (CommAlgCat.piProj S i) z.1 = Y.map (φ i) (t i).1 :=
      congrArg Subtype.val (congrFun hz i)
    have hyi : Y.map (CommAlgCat.piProj R i) y = (t i).1 := congrFun hy i
    change Y.map (CommAlgCat.piProj S i) (Y.map (CommAlgCat.piMap φ) y) =
      Y.map (CommAlgCat.piProj S i) z.1
    rw [← Functor.map_comp_apply, CommAlgCat.piMap_piProj, Functor.map_comp_apply, hyi, hi]
  exact ⟨⟨y, CommAlgCat.piAlg S, CommAlgCat.piMap φ, IsFppfHom.piMap hφ, hmap_eq ▸ z.2⟩,
    funext fun i ↦ Subtype.ext (congrFun hy i)⟩
theorem satisfiesFP2_fppfSheafifySubfunctor {Y : KFunctor k} (hY : SatisfiesFP2 Y)
    (X : Subfunctor Y) : SatisfiesFP2 (fppfSheafifySubfunctor X).toFunctor := fun {_ _} φ hφ ↦ by
  obtain ⟨hinj, hglue⟩ := hY φ hφ
  refine ⟨fun x y hxy ↦ Subtype.ext (hinj x.1 y.1 (congrArg Subtype.val hxy)), fun s hs ↦ ?_⟩
  obtain ⟨y, hy⟩ := hglue s.1 (congrArg Subtype.val hs); obtain ⟨T, ψ, hψ, hxT⟩ := s.2
  exact ⟨⟨y, T, φ ≫ ψ, hφ.comp hψ, by rw [Functor.map_comp_apply, hy]; exact hxT⟩, Subtype.ext hy⟩

/-- **Theorem (`thm: easy fppf sheafification`)**: sheaf property and universal property. -/
theorem isFppfSheaf_fppfSheafifySubfunctor {Y : KFunctor k} {X : Subfunctor Y}
    (hY : IsFppfSheaf Y) (hX : SatisfiesFP1 X.toFunctor) :
    IsFppfSheaf (fppfSheafifySubfunctor X).toFunctor := by
  obtain ⟨hY1, hY2⟩ := isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hY
  exact isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mpr
    ⟨satisfiesFP1_fppfSheafifySubfunctor hY1 hX, satisfiesFP2_fppfSheafifySubfunctor hY2 X⟩
theorem fppfSheafifySubfunctor_existsUnique {Y W : KFunctor k} (X : Subfunctor Y)
    (hW : IsFppfSheaf W) (α : X.toFunctor ⟶ W) :
    ∃! α' : (fppfSheafifySubfunctor X).toFunctor ⟶ W,
      Subfunctor.homOfLe (le_fppfSheafifySubfunctor X) ≫ α' = α := by
  have hW2 : SatisfiesFP2 W := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hW).2
  have hpush {R S₁ S₂ : CommAlgCat.{u} k} (y : Y.obj R) (φ₁ : R ⟶ S₁) (φ₂ : R ⟶ S₂)
      (hx₁ : Y.map φ₁ y ∈ X.obj S₁) (hx₂ : Y.map φ₂ y ∈ X.obj S₂) :
      W.map (pushoutInl φ₁ φ₂) (α.app S₁ ⟨Y.map φ₁ y, hx₁⟩) =
        W.map (pushoutInr φ₁ φ₂) (α.app S₂ ⟨Y.map φ₂ y, hx₂⟩) := by
    rw [← NatTrans.naturality_apply α, ← NatTrans.naturality_apply α]; congr 1; apply Subtype.ext
    change Y.map (pushoutInl φ₁ φ₂) (Y.map φ₁ y) = Y.map (pushoutInr φ₁ φ₂) (Y.map φ₂ y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, pushout_condition]
  have hex (R : CommAlgCat.{u} k) (y : (fppfSheafifySubfunctor X).toFunctor.obj R) :
      ∃ w : W.obj R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (hx : Y.map φ y.1 ∈ X.obj S),
        W.map φ w = α.app S ⟨Y.map φ y.1, hx⟩ := by
    obtain ⟨S₀, φ₀, hφ₀, hx₀⟩ := y.2
    obtain ⟨w, hw₀⟩ := (hW2 φ₀ hφ₀).2 _ (hpush y.1 φ₀ φ₀ hx₀ hx₀)
    refine ⟨w, fun S φ hx ↦ (hW2 (pushoutInr φ₀ φ) (hφ₀.pushoutInr_of_left φ)).1 _ _ ?_⟩
    rw [← Functor.map_comp_apply, ← pushout_condition, Functor.map_comp_apply, hw₀]
    exact hpush y.1 φ₀ φ hx₀ hx
  choose wFn hwFn using hex
  let α' : (fppfSheafifySubfunctor X).toFunctor ⟶ W :=
    { app := fun R ↦ ↾fun y ↦ wFn R y
      naturality := fun R R' ψ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
        obtain ⟨S', φ', hφ', hx'⟩ := ((fppfSheafifySubfunctor X).toFunctor.map ψ y).2
        apply (hW2 φ' hφ').1
        change W.map φ' (wFn R' ((fppfSheafifySubfunctor X).toFunctor.map ψ y)) =
          W.map φ' (W.map ψ (wFn R y))
        have hxcomp : Y.map (ψ ≫ φ') y.1 ∈ X.obj S' := by simpa [Functor.map_comp_apply] using hx'
        rw [hwFn R' _ S' φ' hx', ← Functor.map_comp_apply, hwFn R y S' (ψ ≫ φ') hxcomp]
        congr 1; exact Subtype.ext (Functor.map_comp_apply Y ψ φ' y.1).symm }
  refine ⟨α', NatTrans.ext (funext fun R ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_),
    fun β hβ ↦ NatTrans.ext (funext fun R ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)⟩
  · have hxR : Y.map (𝟙 R) x.1 ∈ X.obj R := by simp
    have h1 := hwFn R ((Subfunctor.homOfLe (le_fppfSheafifySubfunctor X)).app R x) R (𝟙 R) hxR
    rw [CategoryTheory.Functor.map_id, types_id_apply] at h1
    refine h1.trans (congrArg (α.app R) (Subtype.ext ?_))
    change Y.map (𝟙 R) x.1 = x.1; rw [CategoryTheory.Functor.map_id, types_id_apply]
  · obtain ⟨S, φ, hφ, hx⟩ := y.2; apply (hW2 φ hφ).1
    have hβS : β.app S ((fppfSheafifySubfunctor X).toFunctor.map φ y) = α.app S ⟨Y.map φ y.1, hx⟩ :=
      congrArg (fun η : X.toFunctor ⟶ W ↦ η.app S ⟨Y.map φ y.1, hx⟩) hβ
    change W.map φ (β.app R y) = W.map φ (wFn R y)
    rw [← NatTrans.naturality_apply β φ y, hβS, ← hwFn R y S φ hx]

/-- **Corollaries (`cor: fppf subfunctor...` and `cor: closed subfunctors of sheaves`)**. -/
theorem fppfSheafifySubfunctor_le {Y : KFunctor k} {X Z : Subfunctor Y}
    (hY : IsFppfSheaf Y) (hZ : IsFppfSheaf Z.toFunctor) (hXZ : X ≤ Z) :
    fppfSheafifySubfunctor X ≤ Z := fun _ y ⟨S, φ, hφ, hyX⟩ ↦ by
  have hY2 := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hY).2 φ hφ
  have hZ2 := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hZ).2 φ hφ
  let zS : Z.toFunctor.obj S := ⟨Y.map φ y, hXZ S hyX⟩
  have hcompat : Z.toFunctor.map (pushoutInl φ φ) zS = Z.toFunctor.map (pushoutInr φ φ) zS := by
    apply Subtype.ext; change Y.map (pushoutInl φ φ) (Y.map φ y) = Y.map (pushoutInr φ φ) _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, pushout_condition]
  obtain ⟨zR, hzR⟩ := hZ2.2 zS hcompat; exact hY2.1 zR.1 y (congrArg Subtype.val hzR) ▸ zR.2
theorem isLeast_fppfSheafifySubfunctor {Y : KFunctor k} {X : Subfunctor Y}
    (hY : IsFppfSheaf Y) (hX : SatisfiesFP1 X.toFunctor) :
    IsLeast { Z : Subfunctor Y | X ≤ Z ∧ IsFppfSheaf Z.toFunctor } (fppfSheafifySubfunctor X) :=
  ⟨⟨le_fppfSheafifySubfunctor X, isFppfSheaf_fppfSheafifySubfunctor hY hX⟩,
    fun _ ⟨hXZ, hZ⟩ ↦ fppfSheafifySubfunctor_le hY hZ hXZ⟩
theorem IsClosedSubfunctor.fppfSheafifySubfunctor_eq_self {Y : KFunctor k}
    {X : Subfunctor Y} (hX : IsClosedSubfunctor X) : fppfSheafifySubfunctor X = X := by
  refine le_antisymm (fun R y ⟨S, φ, hφ, hy⟩ ↦ ?_) (le_fppfSheafifySubfunctor X)
  let η : coyonedaAlg R ⟶ Y := (coyonedaAlgEquiv R Y).symm y; obtain ⟨𝔞, h𝔞⟩ := hX R η
  have hφ_mem : φ ∈ (X.preimage η).obj S := hy; rw [h𝔞] at hφ_mem
  have h𝔞_bot : 𝔞 = ⊥ := eq_bot_iff.mpr fun _ hr ↦
    hφ.injective ((hφ_mem hr).trans (map_zero φ.hom).symm)
  have hid : 𝟙 R ∈ (X.preimage η).obj R := by rw [h𝔞, h𝔞_bot, zeroLocusSubfunctor_bot]; trivial
  have hmem : Y.map (𝟙 R) y ∈ X.obj R := hid
  rwa [CategoryTheory.Functor.map_id, types_id_apply] at hmem
theorem IsClosedSubfunctor.isFppfSheaf {Y : KFunctor k} {X : Subfunctor Y}
    (hY : IsFppfSheaf Y) (hX : IsClosedSubfunctor X) : IsFppfSheaf X.toFunctor := by
  have hsh := isFppfSheaf_fppfSheafifySubfunctor hY
    (hX.isZariskiSheaf hY.isZariskiSheaf).satisfiesFP1
  rwa [hX.fppfSheafifySubfunctor_eq_self] at hsh

theorem SatisfiesFP1.range {X Y : KFunctor k} (f : X ⟶ Y) (hX : SatisfiesFP1 X)
    (hY : SatisfiesFP1 Y) : SatisfiesFP1 (Subfunctor.range f).toFunctor := fun n R ↦ by
  refine ⟨fun u v huv ↦ Subtype.ext <| (hY n R).1
      (funext fun i ↦ congrArg Subtype.val (congrFun huv i)), fun t ↦ ?_⟩
  choose x hx using fun i ↦ (t i).2; obtain ⟨xP, hxP⟩ := (hX n R).2 x
  refine ⟨⟨f.app _ xP, xP, rfl⟩, funext fun i ↦ Subtype.ext ?_⟩
  have hxPi : X.map (CommAlgCat.piProj R i) xP = x i := congrFun hxP i
  change Y.map (CommAlgCat.piProj R i) (f.app _ xP) = (t i).1
  rw [← NatTrans.naturality_apply f, hxPi, hx i]

/-- The fppf image $\mathrm{sh}(\mathrm{im}\,f) \subseteq Y$ (`eq: fppf-image description`). -/
def fppfImage {X Y : KFunctor k} (f : X ⟶ Y) : Subfunctor Y :=
  fppfSheafifySubfunctor (Subfunctor.range f)
theorem fppfImage_def {X Y : KFunctor k} (f : X ⟶ Y) :
    fppfImage f = fppfSheafifySubfunctor (Subfunctor.range f) := rfl
@[simp, grind =] theorem mem_fppfImage_iff {X Y : KFunctor k} {f : X ⟶ Y} {R : CommAlgCat.{u} k}
    {y : Y.obj R} : y ∈ (fppfImage f).obj R ↔
      ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), IsFppfHom φ ∧ ∃ x : X.obj S, Y.map φ y = f.app S x := by
  simp only [fppfImage_def, mem_fppfSheafifySubfunctor_iff, Subfunctor.range_obj, Set.mem_range]
  exact ⟨fun ⟨S, φ, hφ, x, hx⟩ ↦ ⟨S, φ, hφ, x, hx.symm⟩,
    fun ⟨S, φ, hφ, x, hx⟩ ↦ ⟨S, φ, hφ, x, hx.symm⟩⟩
theorem range_le_fppfImage {X Y : KFunctor k} (f : X ⟶ Y) : Subfunctor.range f ≤ fppfImage f :=
  le_fppfSheafifySubfunctor (Subfunctor.range f)
/-- Canonical morphism $X \longrightarrow \mathrm{sh}(\mathrm{im}\,f)$ factoring $f$. -/
def toFppfImage {X Y : KFunctor k} (f : X ⟶ Y) : X ⟶ (fppfImage f).toFunctor :=
  Subfunctor.lift f (range_le_fppfImage f)
@[grind =] theorem toFppfImage_app_val {X Y : KFunctor k} (f : X ⟶ Y) (R : CommAlgCat.{u} k)
    (x : X.obj R) : ((toFppfImage f).app R x).1 = f.app R x := rfl
@[reassoc (attr := simp)] theorem toFppfImage_ι {X Y : KFunctor k} (f : X ⟶ Y) :
    toFppfImage f ≫ (fppfImage f).ι = f := rfl
theorem isFppfSheaf_fppfImage {X Y : KFunctor k} (f : X ⟶ Y) (hX : SatisfiesFP1 X)
    (hY : IsFppfSheaf Y) : IsFppfSheaf (fppfImage f).toFunctor :=
  isFppfSheaf_fppfSheafifySubfunctor hY (SatisfiesFP1.range f hX hY.satisfiesFP1)

end EasyFppfSheafification

/-! ### 3. Group Functor Actions, fppf Quotients, and Orbit-Stabilizer -/

section GroupActionsAndOrbitStabilizer

/-- Full subcategory $\mathbf{Sh}_{\mathrm{fppf}}$ of fppf $k$-sheaves inside `KFunctor k`. -/
abbrev FppfSheafCat (k : Type u) [CommRing k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFppfSheaf (k := k))

variable {k : Type u} [CommRing k]

/-- Pointwise Cartesian product $F_1 \times F_2$ of two $k$-functors. -/
def prodKFunctor (F₁ F₂ : KFunctor k) : KFunctor k where
  obj R := F₁.obj R × F₂.obj R
  map φ := ↾fun p ↦ (F₁.map φ p.1, F₂.map φ p.2)
theorem IsFppfSheaf.prod {F₁ F₂ : KFunctor k} (h₁ : IsFppfSheaf F₁) (h₂ : IsFppfSheaf F₂) :
    IsFppfSheaf (prodKFunctor F₁ F₂) := fun R n S φ hφ ↦ by
  obtain ⟨hinj₁, hglue₁⟩ := h₁ R n S φ hφ; obtain ⟨hinj₂, hglue₂⟩ := h₂ R n S φ hφ
  refine ⟨fun x y hxy ↦ Prod.ext (hinj₁ x.1 y.1 fun i ↦ congrArg Prod.fst (hxy i))
      (hinj₂ x.2 y.2 fun i ↦ congrArg Prod.snd (hxy i)), fun s hs ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := hglue₁ (fun i ↦ (s i).1) fun i j ↦ congrArg Prod.fst (hs i j)
  obtain ⟨x₂, hx₂⟩ := hglue₂ (fun i ↦ (s i).2) fun i j ↦ congrArg Prod.snd (hs i j)
  exact ⟨(x₁, x₂), fun i ↦ Prod.ext (hx₁ i) (hx₂ i)⟩

/-- A left action of a $k$-group functor $G$ on a $k$-functor $X$. -/
structure KGroupAction (G : KGroupFunctor k) (X : KFunctor k) where
  /-- Pointwise left action of $G(R)$ on $X(R)$ for each commutative $k$-algebra $R$. -/
  action : ∀ R : CommAlgCat.{u} k, MulAction (G.obj R) (X.obj R)
  /-- Naturality of the $G(R)$-action along every $k$-algebra morphism $\varphi : R \to S$. -/
  map_smul : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (x : X.obj R),
    X.map φ ((action R).smul g x) = (action S).smul ((G.map φ).hom g) (X.map φ x)

namespace KGroupAction
variable {G : KGroupFunctor k} {X : KFunctor k}

/-- Pointwise scalar action $(g, x) \mapsto g \cdot x$ of $G(R)$ on $X(R)$. -/
def smul (act : KGroupAction G X) {R : CommAlgCat.{u} k} (g : G.obj R) (x : X.obj R) : X.obj R :=
  (act.action R).smul g x
@[simp, grind =] theorem one_smul (act : KGroupAction G X) {R : CommAlgCat.{u} k} (x : X.obj R) :
    act.smul (1 : G.obj R) x = x := (act.action R).one_smul x
@[simp, grind =] theorem mul_smul (act : KGroupAction G X) {R : CommAlgCat.{u} k}
    (g₁ g₂ : G.obj R) (x : X.obj R) : act.smul (g₁ * g₂) x = act.smul g₁ (act.smul g₂ x) :=
  (act.action R).mul_smul g₁ g₂ x
@[simp, grind =] theorem map_smul_apply (act : KGroupAction G X) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (g : G.obj R) (x : X.obj R) :
    X.map φ (act.smul g x) = act.smul ((G.map φ).hom g) (X.map φ x) := act.map_smul φ g x
/-- Action natural transformation $G \times X \longrightarrow X$, $(g, x) \mapsto g \cdot x$. -/
def actionNatTrans (act : KGroupAction G X) : prodKFunctor G.toKFunctor X ⟶ X where
  app _ := ↾fun p ↦ act.smul p.1 p.2
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun p ↦ (act.map_smul φ p.1 p.2).symm
/-- Second-projection natural transformation $G \times X \longrightarrow X$, $(g, x) \mapsto x$. -/
def sndNatTrans (_act : KGroupAction G X) : prodKFunctor G.toKFunctor X ⟶ X where
  app _ := ↾fun p ↦ p.2
theorem comp_actionNatTrans_eq_iff (act : KGroupAction G X) {Y : KFunctor k} (f : X ⟶ Y) :
    act.actionNatTrans ≫ f = act.sndNatTrans ≫ f ↔
      ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x : X.obj R), f.app R (act.smul g x) = f.app R x :=
  ⟨fun h R g x ↦ congrArg (fun η : prodKFunctor G.toKFunctor X ⟶ Y ↦ η.app R (g, x)) h,
    fun h ↦ NatTrans.ext (funext fun R ↦ ConcreteCategory.hom_ext _ _ fun p ↦ h R p.1 p.2)⟩
/-- A $G$-action on $X$ is free if $g \cdot x = x \implies g = 1$ for all $R$, $g$, and $x$. -/
def IsFree (act : KGroupAction G X) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x : X.obj R), act.smul g x = x → g = 1
/-- A subfunctor $Y \subseteq X$ is $G$-invariant if $Y(R)$ is $G(R)$-stable for every $R$. -/
def IsInvariant (act : KGroupAction G X) (Y : Subfunctor X) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R) {y : X.obj R}, y ∈ Y.obj R → act.smul g y ∈ Y.obj R
/-- Restricted $G$-action on a $G$-invariant subfunctor $Y \subseteq X$. -/
def restrict {act : KGroupAction G X} {Y : Subfunctor X} (hY : act.IsInvariant Y) :
    KGroupAction G Y.toFunctor where
  action R := { smul := fun g y ↦ ⟨act.smul g y.1, hY R g y.2⟩
                one_smul := fun y ↦ Subtype.ext (act.one_smul y.1)
                mul_smul := fun g₁ g₂ y ↦ Subtype.ext (act.mul_smul g₁ g₂ y.1) }
  map_smul φ g y := Subtype.ext (act.map_smul φ g y.1)

/-- $(Q, \pi)$ is a quotient $X / G$ in $\mathbf{Sh}_{\mathrm{fppf}}$. -/
def IsFppfQuotient (act : KGroupAction G X) (Q : KFunctor k) (π : X ⟶ Q) : Prop :=
  IsFppfSheaf Q ∧ act.actionNatTrans ≫ π = act.sndNatTrans ≫ π ∧
    ∀ {W : KFunctor k}, IsFppfSheaf W → ∀ (f : X ⟶ W),
      act.actionNatTrans ≫ f = act.sndNatTrans ≫ f → ∃! f' : Q ⟶ W, π ≫ f' = f
theorem isFppfQuotient_iff_nonempty_isColimit (act : KGroupAction G X)
    (hG : IsFppfSheaf G.toKFunctor) (hX : IsFppfSheaf X) {Q : KFunctor k} (hQ : IsFppfSheaf Q)
    (π : X ⟶ Q) (hπ : act.actionNatTrans ≫ π = act.sndNatTrans ≫ π) :
    act.IsFppfQuotient Q π ↔ Nonempty (IsColimit (Cofork.ofπ
      (f := (ObjectProperty.homMk act.actionNatTrans :
        (⟨prodKFunctor G.toKFunctor X, hG.prod hX⟩ : FppfSheafCat k) ⟶ ⟨X, hX⟩))
      (g := ObjectProperty.homMk act.sndNatTrans)
      (ObjectProperty.homMk π : (⟨X, hX⟩ : FppfSheafCat k) ⟶ ⟨Q, hQ⟩)
      (InducedCategory.hom_ext hπ))) := by
  refine ⟨fun ⟨_, _, huniv⟩ ↦ ⟨Cofork.IsColimit.ofExistsUnique fun s ↦ ?_⟩,
    fun ⟨hc⟩ ↦ ⟨hQ, hπ, fun {W} hW f hf ↦ ?_⟩⟩
  · obtain ⟨f', hf', huniq⟩ := huniv s.pt.2 s.π.hom (congrArg InducedCategory.Hom.hom s.condition)
    exact ⟨ObjectProperty.homMk f', InducedCategory.hom_ext hf',
      fun m hm ↦ InducedCategory.hom_ext (huniq m.hom (congrArg InducedCategory.Hom.hom hm))⟩
  · obtain ⟨l, hl, huniq⟩ := Cofork.IsColimit.existsUnique hc
      (ObjectProperty.homMk f : (⟨X, hX⟩ : FppfSheafCat k) ⟶ ⟨W, hW⟩) (InducedCategory.hom_ext hf)
    exact ⟨l.hom, congrArg InducedCategory.Hom.hom hl, fun f' hf' ↦
      congrArg InducedCategory.Hom.hom
        (huniq (ObjectProperty.homMk f') (InducedCategory.hom_ext hf'))⟩
/-- Canonical isomorphism $Q_1 \cong Q_2$ between two fppf quotients of the same $G$-action. -/
noncomputable def IsFppfQuotient.iso {act : KGroupAction G X} {Q₁ Q₂ : KFunctor k}
    {π₁ : X ⟶ Q₁} {π₂ : X ⟶ Q₂} (h₁ : act.IsFppfQuotient Q₁ π₁)
    (h₂ : act.IsFppfQuotient Q₂ π₂) : Q₁ ≅ Q₂ :=
  let h₁₂ := h₁.2.2 h₂.1 π₂ h₂.2.1; let h₂₁ := h₂.2.2 h₁.1 π₁ h₁.2.1
  have eq₁₂ : π₁ ≫ h₁₂.choose = π₂ := h₁₂.choose_spec.1
  have eq₂₁ : π₂ ≫ h₂₁.choose = π₁ := h₂₁.choose_spec.1
  { hom := h₁₂.choose, inv := h₂₁.choose
    hom_inv_id := (h₁.2.2 h₁.1 π₁ h₁.2.1).unique (by rw [← Category.assoc, eq₁₂, eq₂₁])
      (Category.comp_id π₁)
    inv_hom_id := (h₂.2.2 h₂.1 π₂ h₂.2.1).unique (by rw [← Category.assoc, eq₂₁, eq₁₂])
      (Category.comp_id π₂) }
@[reassoc (attr := simp)] theorem IsFppfQuotient.π_iso_hom {act : KGroupAction G X}
    {Q₁ Q₂ : KFunctor k} {π₁ : X ⟶ Q₁} {π₂ : X ⟶ Q₂}
    (h₁ : act.IsFppfQuotient Q₁ π₁) (h₂ : act.IsFppfQuotient Q₂ π₂) :
    π₁ ≫ (h₁.iso h₂).hom = π₂ := (h₁.2.2 h₂.1 π₂ h₂.2.1).choose_spec.1
theorem restrict_comp_ι_eq {act : KGroupAction G X} {Y : Subfunctor X} (hY : act.IsInvariant Y)
    {W : KFunctor k} {f : X ⟶ W} (hf : act.actionNatTrans ≫ f = act.sndNatTrans ≫ f) :
    (act.restrict hY).actionNatTrans ≫ Y.ι ≫ f = (act.restrict hY).sndNatTrans ≫ Y.ι ≫ f :=
  ((act.restrict hY).comp_actionNatTrans_eq_iff _).mpr fun R g y ↦
    ((act.comp_actionNatTrans_eq_iff f).mp hf) R g y.1
/-- Induced morphism $Y / G \to X / G$ for a $G$-invariant subfunctor $Y \subseteq X$. -/
noncomputable def IsFppfQuotient.mapOfInvariant {act : KGroupAction G X} {Y : Subfunctor X}
    (hY : act.IsInvariant Y) {Q_Y Q_X : KFunctor k} {π_Y : Y.toFunctor ⟶ Q_Y} {π_X : X ⟶ Q_X}
    (hQY : (act.restrict hY).IsFppfQuotient Q_Y π_Y) (hQX : act.IsFppfQuotient Q_X π_X) :
    Q_Y ⟶ Q_X := (hQY.2.2 hQX.1 (Y.ι ≫ π_X) (restrict_comp_ι_eq hY hQX.2.1)).choose
@[reassoc (attr := simp)] theorem IsFppfQuotient.π_mapOfInvariant {act : KGroupAction G X}
    {Y : Subfunctor X} (hY : act.IsInvariant Y) {Q_Y Q_X : KFunctor k}
    {π_Y : Y.toFunctor ⟶ Q_Y} {π_X : X ⟶ Q_X}
    (hQY : (act.restrict hY).IsFppfQuotient Q_Y π_Y) (hQX : act.IsFppfQuotient Q_X π_X) :
    π_Y ≫ IsFppfQuotient.mapOfInvariant hY hQY hQX = Y.ι ≫ π_X :=
  (hQY.2.2 hQX.1 (Y.ι ≫ π_X) (restrict_comp_ι_eq hY hQX.2.1)).choose_spec.1

theorem isFppfQuotient_fppfImage_of_fiber_iff (act : KGroupAction G X) {Y : KFunctor k}
    (p : X ⟶ Y) (hX : SatisfiesFP1 X) (hY : IsFppfSheaf Y)
    (hfib : ∀ (R : CommAlgCat.{u} k) (x₁ x₂ : X.obj R),
      p.app R x₁ = p.app R x₂ ↔ ∃ g : G.obj R, act.smul g x₁ = x₂) :
    act.IsFppfQuotient (fppfImage p).toFunctor (toFppfImage p) := by
  refine ⟨isFppfSheaf_fppfImage p hX hY, (act.comp_actionNatTrans_eq_iff _).mpr fun R g x ↦
    Subtype.ext ((hfib R _ _).mpr ⟨g⁻¹, by rw [← act.mul_smul, inv_mul_cancel, act.one_smul]⟩),
    fun {W} hW f hf ↦ ?_⟩
  have hconst := (act.comp_actionNatTrans_eq_iff f).mp hf
  have heq_f (R : CommAlgCat.{u} k) {x₁ x₂ : X.obj R} (hp : p.app R x₁ = p.app R x₂) :
      f.app R x₁ = f.app R x₂ := by
    obtain ⟨g, rfl⟩ := (hfib R x₁ x₂).mp hp; exact (hconst R g x₁).symm
  let f₀ : (Subfunctor.range p).toFunctor ⟶ W :=
    { app := fun R ↦ ↾fun y ↦ f.app R y.2.choose
      naturality := fun R S φ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
        have hyS : p.app S ((Subfunctor.range p).toFunctor.map φ y).2.choose =
            p.app S (X.map φ y.2.choose) := by
          rw [((Subfunctor.range p).toFunctor.map φ y).2.choose_spec, NatTrans.naturality_apply p,
            y.2.choose_spec]; rfl
        exact (heq_f S hyS).trans (NatTrans.naturality_apply f φ y.2.choose) }
  obtain ⟨f', hf', huniq⟩ := fppfSheafifySubfunctor_existsUnique (Subfunctor.range p) hW f₀
  let f'' : (fppfImage p).toFunctor ⟶ W := f'
  have hto_f₀ : Subfunctor.toRange p ≫ f₀ = f := NatTrans.ext <| funext fun R ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ heq_f R ((Subfunctor.toRange p).app R x).2.choose_spec
  refine ⟨f'', ?_, fun β hβ ↦ ?_⟩
  · change (Subfunctor.toRange p ≫ Subfunctor.homOfLe (le_fppfSheafifySubfunctor _)) ≫ f' = f
    rw [Category.assoc, hf', hto_f₀]
  · let β' : (fppfSheafifySubfunctor (Subfunctor.range p)).toFunctor ⟶ W := β
    have hβ' : (Subfunctor.toRange p ≫ Subfunctor.homOfLe (le_fppfSheafifySubfunctor _)) ≫ β' =
      f := hβ
    exact huniq β' ((cancel_epi (Subfunctor.toRange p)).mp (by rw [← Category.assoc, hβ', hto_f₀]))

end KGroupAction

/-- Base-changed element $x^R = X(\phi_R)(x) \in X(R)$ and singleton subfunctor $\{x^R\}$. -/
def basePoint (X : KFunctor k) (x : X.obj (CommAlgCat.of k k)) (R : CommAlgCat.{u} k) : X.obj R :=
  X.map (CommAlgCat.ofHom (Algebra.ofId k R)) x
@[simp, grind =] theorem basePoint_base (X : KFunctor k) (x : X.obj (CommAlgCat.of k k)) :
    basePoint X x (CommAlgCat.of k k) = x := by
  have hid : CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k k)) = 𝟙 (CommAlgCat.of k k) :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  rw [basePoint, hid, CategoryTheory.Functor.map_id, types_id_apply]
@[simp, grind =] theorem map_basePoint (X : KFunctor k) (x : X.obj (CommAlgCat.of k k))
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) : X.map φ (basePoint X x R) = basePoint X x S := by
  rw [basePoint, basePoint, ← Functor.map_comp_apply]
  exact congrArg (fun ψ ↦ X.map ψ x) (CommAlgCat.hom_ext (AlgHom.ext fun c ↦ φ.hom.commutes c))
/-- Singleton subfunctor $R \mapsto \{x^R\}$ generated by a $k$-point $x \in X(k)$. -/
def pointSubfunctor (X : KFunctor k) (x : X.obj (CommAlgCat.of k k)) : Subfunctor X where
  obj R := { basePoint X x R }
  map {_ _} φ _ hy := by change X.map φ _ = _; rw [hy, map_basePoint]

namespace KGroupAction
variable {G : KGroupFunctor k} {X : KFunctor k} (act : KGroupAction G X)
  (x : X.obj (CommAlgCat.of k k))

/-- Stabilizer subgroup $\mathrm{Stab}_G(x)(R) \le G(R)$ of $x^R \in X(R)$. -/
def stabilizerSubgroup (R : CommAlgCat.{u} k) : Subgroup (G.obj R) where
  carrier := { g : G.obj R | act.smul g (basePoint X x R) = basePoint X x R }
  mul_mem' {a b} ha hb := by change act.smul (a * b) _ = _; rw [act.mul_smul, hb, ha]
  one_mem' := act.one_smul _
  inv_mem' {a} ha := by
    change act.smul a⁻¹ (basePoint X x R) = basePoint X x R
    calc act.smul a⁻¹ (basePoint X x R) = act.smul a⁻¹ (act.smul a (basePoint X x R)) := by rw [ha]
      _ = basePoint X x R := by rw [← act.mul_smul, inv_mul_cancel, act.one_smul]
@[simp, grind =] theorem mem_stabilizerSubgroup_iff {R : CommAlgCat.{u} k} {g : G.obj R} :
    g ∈ act.stabilizerSubgroup x R ↔ act.smul g (basePoint X x R) = basePoint X x R := Iff.rfl
/-- Stabilizer subfunctor $\mathrm{Stab}_G(x) \subseteq G$ of $x \in X(k)$. -/
def stabilizerSubfunctor : Subfunctor G.toKFunctor where
  obj R := (act.stabilizerSubgroup x R : Set (G.obj R))
  map {_ S} φ g hg := by
    change act.smul ((G.map φ).hom g) _ = _; rw [← map_basePoint X x φ, ← act.map_smul_apply, hg]
/-- Stabilizer $k$-group functor $\mathrm{Stab}_G(x) : R \mapsto \mathrm{Stab}_G(x)(R)$. -/
def stabilizerGroupFunctor : KGroupFunctor k where
  obj R := GrpCat.of (act.stabilizerSubgroup x R)
  map {R S} φ := GrpCat.ofHom <|
    ((G.map φ).hom.comp (act.stabilizerSubgroup x R).subtype).codRestrict
      (act.stabilizerSubgroup x S) fun g ↦ (act.stabilizerSubfunctor x).map φ g.2
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Subtype.ext <|
    congrArg (fun ψ : G.obj R ⟶ G.obj R ↦ ψ.hom g.1) (G.map_id R)
  map_comp {R _ T} φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Subtype.ext <|
    congrArg (fun χ : G.obj R ⟶ G.obj T ↦ χ.hom g.1) (G.map_comp φ ψ)

theorem isFppfSheaf_stabilizerGroupFunctor (hG : IsFppfSheaf G.toKFunctor) (hX : IsFppfSheaf X) :
    IsFppfSheaf (act.stabilizerGroupFunctor x).toKFunctor := by
  obtain ⟨hG1, hG2⟩ := isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hG
  obtain ⟨hX1, hX2⟩ := isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp hX
  refine isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mpr ⟨fun n R ↦ ?_, fun {R S} φ hφ ↦ ?_⟩
  · refine ⟨fun u v huv ↦ Subtype.ext <| (hG1 n R).1
        (funext fun i ↦ congrArg Subtype.val (congrFun huv i)), fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := (hG1 n R).2 fun i ↦ (t i).1
    refine ⟨⟨g, (hX1 n R).1 <| funext fun i ↦ ?_⟩, funext fun i ↦ Subtype.ext (congrFun hg i)⟩
    have hgi : (G.map (CommAlgCat.piProj R i)).hom g = (t i).1 := congrFun hg i
    change X.map (CommAlgCat.piProj R i) (act.smul g _) = X.map (CommAlgCat.piProj R i) _
    rw [act.map_smul_apply, map_basePoint, hgi]; exact (t i).2
  · refine ⟨fun u v huv ↦ Subtype.ext ((hG2 φ hφ).1 u.1 v.1 (congrArg Subtype.val huv)),
      fun s hs ↦ ?_⟩
    obtain ⟨g, hg⟩ := (hG2 φ hφ).2 s.1 (congrArg Subtype.val hs)
    have hg' : (G.map φ).hom g = s.1 := hg
    exact ⟨⟨g, (hX2 φ hφ).1 _ _ (by rw [act.map_smul_apply, map_basePoint, hg']; exact s.2)⟩,
      Subtype.ext hg⟩

/-- Free action of $\mathrm{Stab}_G(x)$ on $G$ via $(h, g) \mapsto g h^{-1}$. -/
def stabilizerRightAction : KGroupAction (act.stabilizerGroupFunctor x) G.toKFunctor where
  action R :=
    { smul := fun (h : act.stabilizerSubgroup x R) (g : G.obj R) ↦ (g * h.1⁻¹ : G.obj R)
      one_smul := fun (g : G.obj R) ↦ by change (g * (1 : G.obj R)⁻¹ : G.obj R) = g; simp
      mul_smul := fun (h₁ h₂ : act.stabilizerSubgroup x R) (g : G.obj R) ↦ by
        change (g * (h₁.1 * h₂.1)⁻¹ : G.obj R) = (g * h₂.1⁻¹) * h₁.1⁻¹
        rw [mul_inv_rev, mul_assoc] }
  map_smul φ (h : act.stabilizerSubgroup x _) (g : G.obj _) := by
    change (G.map φ).hom (g * h.1⁻¹) = (G.map φ).hom g * ((G.map φ).hom h.1)⁻¹
    rw [map_mul, map_inv]
theorem isFree_stabilizerRightAction : (act.stabilizerRightAction x).IsFree :=
  fun R (h : act.stabilizerSubgroup x R) (g : G.obj R) hgh ↦ Subtype.ext <| inv_eq_one.mp <|
    mul_left_cancel (a := g) (by rw [mul_one]; exact hgh)
theorem stabilizerRightAction_comp_eq_iff {W : KFunctor k} (f : G.toKFunctor ⟶ W) :
    (act.stabilizerRightAction x).actionNatTrans ≫ f =
        (act.stabilizerRightAction x).sndNatTrans ≫ f ↔
      ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (h : act.stabilizerSubgroup x R),
        f.app R (g * h.1 : G.obj R) = f.app R g := by
  rw [(act.stabilizerRightAction x).comp_actionNatTrans_eq_iff]
  refine ⟨fun H R g h ↦ ?_, fun H R (h : act.stabilizerSubgroup x R) (g : G.obj R) ↦ H R g h⁻¹⟩
  have H' := H R (h⁻¹ : act.stabilizerSubgroup x R) g
  change f.app R (g * (h⁻¹ : act.stabilizerSubgroup x R).1⁻¹ : G.obj R) = f.app R g at H'
  simpa using H'

/-- Orbit map $\pi^x : G \to X$, $g \mapsto g \cdot x^R$. -/
def orbitMap : G.toKFunctor ⟶ X where
  app R := ↾fun g ↦ act.smul g (basePoint X x R)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun g ↦ by
    change act.smul ((G.map φ).hom g) _ = X.map φ (act.smul g _)
    rw [act.map_smul_apply, map_basePoint]
@[grind =] theorem orbitMap_app_apply (R : CommAlgCat.{u} k) (g : G.obj R) :
    (act.orbitMap x).app R g = act.smul g (basePoint X x R) := rfl
/-- The fppf orbit $\mathrm{Orb}_G(x) = \mathrm{sh}(\mathrm{im}\,\pi^x)$ (`eq: fppf orbit`). -/
def fppfOrbit : Subfunctor X := fppfImage (act.orbitMap x)
@[simp, grind =] theorem mem_fppfOrbit_iff {R : CommAlgCat.{u} k} {y : X.obj R} :
    y ∈ (act.fppfOrbit x).obj R ↔ ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      IsFppfHom φ ∧ ∃ g : G.obj S, X.map φ y = act.smul g (basePoint X x S) := mem_fppfImage_iff
/-- Canonical quotient morphism $G \longrightarrow \mathrm{Orb}_G(x)$ factoring $\pi^x$. -/
def toFppfOrbit : G.toKFunctor ⟶ (act.fppfOrbit x).toFunctor := toFppfImage (act.orbitMap x)
private theorem orbit_fiber_iff {R : CommAlgCat.{u} k} (g₁ g₂ : G.obj R) :
    act.smul g₁ (basePoint X x R) = act.smul g₂ (basePoint X x R) ↔
      ∃ h : act.stabilizerSubgroup x R, (g₁ * h.1⁻¹ : G.obj R) = g₂ :=
  ⟨fun heq ↦ ⟨⟨(g₁⁻¹ * g₂)⁻¹, (act.stabilizerSubgroup x R).inv_mem <| by
      change act.smul (g₁⁻¹ * g₂) _ = _
      rw [act.mul_smul, ← heq, ← act.mul_smul, inv_mul_cancel, act.one_smul]⟩, by simp⟩,
    fun ⟨h, hh⟩ ↦ by rw [← hh, act.mul_smul, (act.stabilizerSubgroup x R).inv_mem h.2]⟩

/-- **Orbit-Stabilizer Theorem** (`AG_Paper.tex`, lines 1046--1048). -/
theorem isFppfQuotient_fppfOrbit (hG : SatisfiesFP1 G.toKFunctor) (hX : IsFppfSheaf X) :
    (act.stabilizerRightAction x).IsFppfQuotient
      (act.fppfOrbit x).toFunctor (act.toFppfOrbit x) :=
  (act.stabilizerRightAction x).isFppfQuotient_fppfImage_of_fiber_iff (act.orbitMap x) hG hX
    fun _ g₁ g₂ ↦ act.orbit_fiber_iff x g₁ g₂
/-- Orbit-Stabilizer isomorphism $G / \mathrm{Stab}_G(x) \cong \mathrm{Orb}_G(x)$ (`AG_Paper.tex`,
line 1047). -/
noncomputable def orbitStabilizerIso (hG : SatisfiesFP1 G.toKFunctor) (hX : IsFppfSheaf X)
    {Q : KFunctor k} {π : G.toKFunctor ⟶ Q}
    (hQ : (act.stabilizerRightAction x).IsFppfQuotient Q π) :
    Q ≅ (act.fppfOrbit x).toFunctor := hQ.iso (act.isFppfQuotient_fppfOrbit x hG hX)
@[reassoc (attr := simp)] theorem π_orbitStabilizerIso_hom (hG : SatisfiesFP1 G.toKFunctor)
    (hX : IsFppfSheaf X) {Q : KFunctor k} {π : G.toKFunctor ⟶ Q}
    (hQ : (act.stabilizerRightAction x).IsFppfQuotient Q π) :
    π ≫ (act.orbitStabilizerIso x hG hX hQ).hom = act.toFppfOrbit x :=
  hQ.π_iso_hom (act.isFppfQuotient_fppfOrbit x hG hX)

/-- Right-$\mathrm{Stab}_G(x)$-stability predicate on subfunctors $Z \subseteq G$. -/
def IsRightStabInvariant (Z : Subfunctor G.toKFunctor) : Prop :=
  ∀ (R : CommAlgCat.{u} k) {z : G.obj R} (h : act.stabilizerSubgroup x R),
    z ∈ Z.obj R → (z * h.1 : G.obj R) ∈ Z.obj R
/-- Restricted free right $\mathrm{Stab}_G(x)$-action on a right-$\mathrm{Stab}_G(x)$-stable
subfunctor $Z \subseteq G$. -/
def restrictStabilizerRightAction {Z : Subfunctor G.toKFunctor}
    (hZ : act.IsRightStabInvariant x Z) :
    KGroupAction (act.stabilizerGroupFunctor x) Z.toFunctor :=
  (act.stabilizerRightAction x).restrict fun R (h : act.stabilizerSubgroup x R) {_} hz ↦ hZ R h⁻¹ hz
/-- Suborbit $\mathrm{sh}(\pi^x(Z)) \subseteq X$ realizing $Z / \mathrm{Stab}_G(x)$ (`AG_Paper.tex`,
line 1055). -/
def fppfSuborbit (Z : Subfunctor G.toKFunctor) : Subfunctor X := fppfImage (Z.ι ≫ act.orbitMap x)
@[simp, grind =] theorem mem_fppfSuborbit_iff {Z : Subfunctor G.toKFunctor} {R : CommAlgCat.{u} k}
    {y : X.obj R} : y ∈ (act.fppfSuborbit x Z).obj R ↔ ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      IsFppfHom φ ∧ ∃ z ∈ Z.obj S, X.map φ y = act.smul z (basePoint X x S) := by
  simp only [fppfSuborbit, mem_fppfImage_iff]
  exact ⟨fun ⟨S, φ, hφ, z, hz⟩ ↦ ⟨S, φ, hφ, z.1, z.2, hz⟩,
    fun ⟨S, φ, hφ, z, hzS, hz⟩ ↦ ⟨S, φ, hφ, ⟨z, hzS⟩, hz⟩⟩
theorem isFppfSheaf_fppfSuborbit {Z : Subfunctor G.toKFunctor} (hZ : SatisfiesFP1 Z.toFunctor)
    (hX : IsFppfSheaf X) : IsFppfSheaf (act.fppfSuborbit x Z).toFunctor :=
  isFppfSheaf_fppfImage (Z.ι ≫ act.orbitMap x) hZ hX
theorem fppfSuborbit_le_fppfOrbit (Z : Subfunctor G.toKFunctor) :
    act.fppfSuborbit x Z ≤ act.fppfOrbit x :=
  fppfSheafifySubfunctor_mono (Subfunctor.range_comp_le Z.ι (act.orbitMap x))
/-- Canonical monomorphism $Z / \mathrm{Stab}_G(x) \hookrightarrow \mathrm{Orb}_G(x)$. -/
def fppfSuborbitIncl (Z : Subfunctor G.toKFunctor) :
    (act.fppfSuborbit x Z).toFunctor ⟶ (act.fppfOrbit x).toFunctor :=
  Subfunctor.homOfLe (act.fppfSuborbit_le_fppfOrbit x Z)
instance mono_fppfSuborbitIncl (Z : Subfunctor G.toKFunctor) : Mono (act.fppfSuborbitIncl x Z) :=
  inferInstanceAs (Mono (Subfunctor.homOfLe _))
/-- Canonical quotient morphism $Z \longrightarrow Z / \mathrm{Stab}_G(x)$. -/
def toFppfSuborbit (Z : Subfunctor G.toKFunctor) :
    Z.toFunctor ⟶ (act.fppfSuborbit x Z).toFunctor := toFppfImage (Z.ι ≫ act.orbitMap x)
theorem isFppfQuotient_fppfSuborbit {Z : Subfunctor G.toKFunctor}
    (hZinv : act.IsRightStabInvariant x Z) (hZ : SatisfiesFP1 Z.toFunctor) (hX : IsFppfSheaf X) :
    (act.restrictStabilizerRightAction x hZinv).IsFppfQuotient
      (act.fppfSuborbit x Z).toFunctor (act.toFppfSuborbit x Z) :=
  (act.restrictStabilizerRightAction x hZinv).isFppfQuotient_fppfImage_of_fiber_iff
    (Z.ι ≫ act.orbitMap x) hZ hX fun _ z₁ z₂ ↦ (act.orbit_fiber_iff x z₁.1 z₂.1).trans
      ⟨fun ⟨h, hh⟩ ↦ ⟨h, Subtype.ext hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, congrArg Subtype.val hh⟩⟩

end KGroupAction
end GroupActionsAndOrbitStabilizer

/-! ### 4. Ind-Schemes and Filtered Colimits of fppf Sheaves -/

section IndSchemes
variable {k : Type u} [CommRing k]
/-- A (weak) $k$-ind-scheme is a small filtered colimit of scheme-representable $k$-functors. -/
def IsIndScheme (X : KFunctor k) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ KFunctor k) (c : Cocone D),
    (∀ j : J, IsSchemeRepresentable (D.obj j)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)
@[simp, grind =] theorem isIndScheme_iff {X : KFunctor k} :
    IsIndScheme X ↔ ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ KFunctor k)
      (c : Cocone D), (∀ j : J, IsSchemeRepresentable (D.obj j)) ∧
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := Iff.rfl
theorem IsIndScheme.of_iso {X Y : KFunctor k} (hX : IsIndScheme X) (e : X ≅ Y) : IsIndScheme Y :=
  let ⟨J, hcat, hfilt, D, c, hD, hc, ⟨e₀⟩⟩ := hX; ⟨J, hcat, hfilt, D, c, hD, hc, ⟨e₀ ≪≫ e⟩⟩
/-- An ind-scheme is *ind-affine* if it is a small filtered colimit of affine $k$-functors. -/
def IsIndAffineIndScheme (X : KFunctor k) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ KFunctor k) (c : Cocone D),
    (∀ j : J, IsAffineRepresentable (D.obj j)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)
@[simp, grind =] theorem isIndAffineIndScheme_iff {X : KFunctor k} :
    IsIndAffineIndScheme X ↔ ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ KFunctor k) (c : Cocone D), (∀ j : J, IsAffineRepresentable (D.obj j)) ∧
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := Iff.rfl
theorem IsIndAffineIndScheme.of_iso {X Y : KFunctor k} (hX : IsIndAffineIndScheme X) (e : X ≅ Y) :
    IsIndAffineIndScheme Y :=
  let ⟨J, hcat, hfilt, D, c, hD, hc, ⟨e₀⟩⟩ := hX; ⟨J, hcat, hfilt, D, c, hD, hc, ⟨e₀ ≪≫ e⟩⟩
theorem IsIndAffineIndScheme.isIndScheme {X : KFunctor k} (hX : IsIndAffineIndScheme X) :
    IsIndScheme X :=
  let ⟨J, hcat, hfilt, D, c, hD, hc, he⟩ := hX
  ⟨J, hcat, hfilt, D, c, fun j ↦ (hD j).isSchemeRepresentable, hc, he⟩
private theorem finUpperBound {J : Type u} [SmallCategory J] [IsFiltered J] :
    ∀ (n : ℕ) (idx : Fin n → J), ∃ (m : J), Nonempty (∀ i : Fin n, idx i ⟶ m)
  | 0, _ => ⟨IsFiltered.nonempty.some, ⟨fun i ↦ Fin.elim0 i⟩⟩
  | n + 1, idx =>
    let ⟨m₀, ⟨v₀⟩⟩ := finUpperBound n fun i ↦ idx i.castSucc
    ⟨IsFiltered.max m₀ (idx (Fin.last n)), ⟨Fin.lastCases
      (IsFiltered.rightToMax _ _) fun i ↦ v₀ i ≫ IsFiltered.leftToMax _ _⟩⟩
private theorem finCommonExt {J : Type u} [SmallCategory J] [IsFiltered J] (j₀ : J) :
    ∀ (n : ℕ) (idx : Fin n → J) (u : ∀ i : Fin n, j₀ ⟶ idx i),
      ∃ (m : J) (v : ∀ i : Fin n, idx i ⟶ m) (w : j₀ ⟶ m), ∀ i : Fin n, u i ≫ v i = w
  | 0, _, _ => ⟨j₀, fun i ↦ Fin.elim0 i, 𝟙 j₀, fun i ↦ Fin.elim0 i⟩
  | n + 1, idx, u => by
    obtain ⟨m₀, v₀, w₀, hw₀⟩ := finCommonExt j₀ n (fun i ↦ idx i.castSucc) fun i ↦ u i.castSucc
    let l := IsFiltered.leftToMax m₀ (idx (Fin.last n))
    let r := IsFiltered.rightToMax m₀ (idx (Fin.last n))
    let c := IsFiltered.coeqHom (w₀ ≫ l) (u (Fin.last n) ≫ r)
    refine ⟨IsFiltered.coeq (w₀ ≫ l) (u (Fin.last n) ≫ r),
      Fin.lastCases (r ≫ c) (fun i ↦ v₀ i ≫ l ≫ c), (w₀ ≫ l) ≫ c, Fin.lastCases ?_ fun i ↦ ?_⟩
    · simp only [Fin.lastCases_last, ← Category.assoc]
      exact (IsFiltered.coeq_condition (w₀ ≫ l) (u (Fin.last n) ≫ r)).symm
    · simp only [Fin.lastCases_castSucc, ← Category.assoc, hw₀ i]
/-- Filtered colimits of fppf $k$-sheaves in `KFunctor k` are fppf $k$-sheaves. -/
theorem IsFppfSheaf.of_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ KFunctor k} {c : Cocone D} (hc : IsColimit c) (hD : ∀ j : J, IsFppfSheaf (D.obj j)) :
    IsFppfSheaf c.pt := by
  let ev (R : CommAlgCat.{u} k) := (evaluation (CommAlgCat.{u} k) (Type u)).obj R
  have hcR (R : CommAlgCat.{u} k) : IsColimit ((ev R).mapCocone c) := isColimitOfPreserves (ev R) hc
  have hsurj (R : CommAlgCat.{u} k) (x : c.pt.obj R) :
      ∃ (j : J) (xj : (D.obj j).obj R), (c.ι.app j).app R xj = x :=
    Types.jointly_surjective_of_isColimit (hcR R) x
  have heq_iff (R : CommAlgCat.{u} k) {j : J} (x y : (D.obj j).obj R) :
      (c.ι.app j).app R x = (c.ι.app j).app R y ↔
        ∃ (j' : J) (u : j ⟶ j'), (D.map u).app R x = (D.map u).app R y :=
    Types.FilteredColimit.isColimit_eq_iff' (hcR R) x y
  have hι_w {j j' : J} (u : j ⟶ j') (R : CommAlgCat.{u} k) (x : (D.obj j).obj R) :
      (c.ι.app j').app R ((D.map u).app R x) = (c.ι.app j).app R x :=
    congrArg (fun η : D.obj j ⟶ c.pt ↦ η.app R x) (c.w u)
  have hι_nat (j : J) {A B : CommAlgCat.{u} k} (ψ : A ⟶ B) (x : (D.obj j).obj A) :
      (c.ι.app j).app B ((D.obj j).map ψ x) = c.pt.map ψ ((c.ι.app j).app A x) :=
    NatTrans.naturality_apply (c.ι.app j) ψ x
  have hmax (R : CommAlgCat.{u} k) (x y : c.pt.obj R) :
      ∃ (j₀ : J) (x₀ y₀ : (D.obj j₀).obj R),
        (c.ι.app j₀).app R x₀ = x ∧ (c.ι.app j₀).app R y₀ = y := by
    obtain ⟨j₁, x₁, rfl⟩ := hsurj R x; obtain ⟨j₂, y₂, rfl⟩ := hsurj R y
    exact ⟨IsFiltered.max j₁ j₂, (D.map (IsFiltered.leftToMax j₁ j₂)).app R x₁,
      (D.map (IsFiltered.rightToMax j₁ j₂)).app R y₂, hι_w _ R x₁, hι_w _ R y₂⟩
  refine isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mpr ⟨fun n R ↦ ?_, fun {R S} φ hφ ↦ ?_⟩
  · let P := CommAlgCat.piAlg R; refine ⟨fun x y hxy ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨j₀, x₀, y₀, rfl, rfl⟩ := hmax P x y
      have hproj (i : Fin n) : ∃ (idx : J) (u : j₀ ⟶ idx),
          (D.map u).app (R i) ((D.obj j₀).map (CommAlgCat.piProj R i) x₀) =
            (D.map u).app (R i) ((D.obj j₀).map (CommAlgCat.piProj R i) y₀) :=
        (heq_iff (R i) _ _).mp (by rw [hι_nat j₀, hι_nat j₀]; exact congrFun hxy i)
      choose idx u hu using hproj; obtain ⟨m, v, w, hw⟩ := finCommonExt j₀ n idx u
      have hmw : (D.map w).app P x₀ = (D.map w).app P y₀ :=
        ((hD m).satisfiesFP1 n R).1 <| funext fun i ↦ by
          change (D.obj m).map (CommAlgCat.piProj R i) ((D.map w).app P x₀) =
            (D.obj m).map (CommAlgCat.piProj R i) ((D.map w).app P y₀)
          rw [← NatTrans.naturality_apply (D.map w), ← NatTrans.naturality_apply (D.map w),
            ← hw i, D.map_comp, NatTrans.comp_app, types_comp_apply, types_comp_apply, hu i]
      rw [← hι_w w P x₀, ← hι_w w P y₀, hmw]
    · choose idx ti hti using fun i ↦ hsurj (R i) (t i); obtain ⟨m, ⟨v⟩⟩ := finUpperBound n idx
      obtain ⟨z, hz⟩ := ((hD m).satisfiesFP1 n R).2 fun i ↦ (D.map (v i)).app (R i) (ti i)
      refine ⟨(c.ι.app m).app P z, funext fun i ↦ ?_⟩
      have hzi : (D.obj m).map (CommAlgCat.piProj R i) z = (D.map (v i)).app (R i) (ti i) :=
        congrFun hz i
      change c.pt.map (CommAlgCat.piProj R i) ((c.ι.app m).app P z) = t i
      rw [← hι_nat m, hzi, hι_w (v i) (R i) (ti i), hti i]
  · refine ⟨fun x y hxy ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨j₀, x₀, y₀, rfl, rfl⟩ := hmax R x y
      obtain ⟨j', u, hu⟩ := (heq_iff S ((D.obj j₀).map φ x₀) ((D.obj j₀).map φ y₀)).mp
        (by rw [hι_nat j₀, hι_nat j₀, hxy])
      have hD2 := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp (hD j')).2 φ hφ
      have heq_j' : (D.map u).app R x₀ = (D.map u).app R y₀ := hD2.1 _ _ <| by
        rw [← NatTrans.naturality_apply (D.map u), ← NatTrans.naturality_apply (D.map u), hu]
      rw [← hι_w u R x₀, ← hι_w u R y₀, heq_j']
    · obtain ⟨j₀, s₀, rfl⟩ := hsurj S s
      obtain ⟨j₁, u, hu⟩ := (heq_iff (pushoutAlg φ φ)
          ((D.obj j₀).map (pushoutInl φ φ) s₀) ((D.obj j₀).map (pushoutInr φ φ) s₀)).mp
        (by rw [hι_nat j₀, hι_nat j₀, hs])
      have hD2 := (isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mp (hD j₁)).2 φ hφ
      obtain ⟨x₁, hx₁⟩ := hD2.2 ((D.map u).app S s₀) <| by
        rw [← NatTrans.naturality_apply (D.map u), ← NatTrans.naturality_apply (D.map u), hu]
      exact ⟨(c.ι.app j₁).app R x₁, by rw [← hι_nat j₁, hx₁, hι_w u S s₀]⟩
/-- **Proposition (`prop: ind-schemes are fppf sheaves`)**: ind-schemes are fppf sheaves. -/
theorem IsIndScheme.isFppfSheaf {X : KFunctor k} (hX : IsIndScheme X) : IsFppfSheaf X := by
  obtain ⟨J, _, _, D, c, hD, ⟨hc⟩, ⟨e⟩⟩ := hX
  exact (IsFppfSheaf.of_filtered_colimit hc fun j ↦ (hD j).isFppfSheaf).of_iso e
theorem IsIndAffineIndScheme.isFppfSheaf {X : KFunctor k} (hX : IsIndAffineIndScheme X) :
    IsFppfSheaf X := hX.isIndScheme.isFppfSheaf
end IndSchemes
end AlgebraicGeometry
end Papers.arxiv_2112_00327
