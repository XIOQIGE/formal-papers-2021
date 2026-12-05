module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_00327.Grassmannian.Sheaf
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The Full Flag $k$-Functor and its fppf Sheaf Property

This module formalizes under standard Lean axioms the full well-ordered flag $k$-functor
$\mathrm{Fl}_I$ and proves directly that $\mathrm{Fl}_I$ is an fppf sheaf, from Nathaniel Gallup,
*Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`, Section 6).

## Main declarations

- **Pushforward of filtrations, gradations, and $I$-flags**:
  `Submodule.PosetFiltration.IsGradation.isSummand`, `Submodule.PosetFiltration.finsuppMap`,
  `Submodule.PosetFiltration.IsGradation.finsuppMap`, `Module.IFlag.baseChange`,
  `Module.IFlag.baseChange_id`, `Module.IFlag.baseChange_comp`.
- **Functoriality of $\mathrm{Fl}_I$, technical lemmas, and fppf sheaf theorem**:
  `AlgebraicGeometry.grassmannianFunctor_comp_posetFiltration`,
  `AlgebraicGeometry.grassmannianFunctor_preserves_isGradation`,
  `AlgebraicGeometry.grassmannianFunctor_comp_iFlag`, `AlgebraicGeometry.flagFunctor`,
  `Pi.isBaseChange_proj`, `Pi.isAdapted_eval`, `AlgebraicGeometry.satisfiesFP1_flagFunctor`,
  `CategoryTheory.Limits.isColimitNestedSubmoduleCocone`,
  `AlgebraicGeometry.not_satisfiesFP1_flagFunctor_of_isEmpty`,
  `AlgebraicGeometry.satisfiesFP2_flagFunctor`, `AlgebraicGeometry.isFppfSheaf_flagFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped _root_.TensorProduct _root_.ChangeOfRings

/-! ### 1. Scalar Extension of Filtrations, Gradations, and Well-Ordered $I$-Flags -/

section FiltrationAndFlagPushforward

private noncomputable def supDisjointQuotEquiv {A₀ M₀ : Type*} [Ring A₀] [AddCommGroup M₀]
    [Module A₀ M₀] {A B D : _root_.Submodule A₀ M₀} (hsup : A ⊔ B = D) (hdisj : Disjoint A B) :
    ↥B ≃ₗ[A₀] ↥D ⧸ A.comap D.subtype := by
  have hCompl : _root_.IsCompl (A.comap D.subtype) (B.comap D.subtype) := by
    refine ⟨_root_.Submodule.disjoint_def.mpr fun _ hx₁ hx₂ ↦ Subtype.ext (hdisj.le_bot ⟨hx₁, hx₂⟩),
      codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := _root_.Submodule.mem_sup.mp (hsup ▸ x.2 : x.1 ∈ A ⊔ B)
    exact (Subtype.ext hab.symm : x = ⟨a, hsup ▸ _root_.Submodule.mem_sup_left ha⟩ +
      ⟨b, hsup ▸ _root_.Submodule.mem_sup_right hb⟩) ▸ _root_.Submodule.add_mem_sup ha hb
  let h := Submodule.map_subtype_of_isCompl_comap (hsup ▸ le_sup_left) hCompl
  exact LinearEquiv.ofEq _ _ (_root_.Submodule.map_comap_eq_self
    (by rw [_root_.Submodule.range_subtype, ← hsup]; exact le_sup_right)).symm ≪≫ₗ h.2.2.2.some

private theorem isSummand_right_of_sup_disjoint {A₀ M₀ : Type*} [Ring A₀] [AddCommGroup M₀]
    [Module A₀ M₀] {A B D : _root_.Submodule A₀ M₀} (hsup : A ⊔ B = D) (hdisj : Disjoint A B)
    (hD : Submodule.IsSummand D) : Submodule.IsSummand B := by
  obtain ⟨K, hDK⟩ := hD; refine ⟨A ⊔ K, ⟨_root_.Submodule.disjoint_def.mpr fun x hxB hxAK ↦ ?_,
    codisjoint_iff_le_sup.mpr fun m _ ↦ ?_⟩⟩
  · obtain ⟨a, ha, k, hk, hak⟩ := _root_.Submodule.mem_sup.mp hxAK
    have hxa : x - a ∈ D := hsup ▸ sub_mem (_root_.Submodule.mem_sup_right hxB)
      (_root_.Submodule.mem_sup_left ha)
    have hk0 : k = 0 := hDK.disjoint.le_bot ⟨(eq_sub_iff_add_eq'.mpr hak) ▸ hxa, hk⟩
    exact hdisj.symm.le_bot ⟨hxB, (by simpa [hk0] using hak.symm : x = a) ▸ ha⟩
  · have hm : m ∈ D ⊔ K := by rw [hDK.sup_eq_top]; trivial
    rwa [← hsup, sup_comm A B, sup_assoc] at hm

namespace Submodule.PosetFiltration
variable {R S J P : Type*} [CommRing R] [CommRing S] [PartialOrder P]

/-- Every term of a gradation of a summand-valued poset filtration is a direct summand. -/
theorem IsGradation.isSummand {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {F : PosetFiltration R₀ M₀ P} (hF : ∀ p : P, Submodule.IsSummand (F p))
    {C : P → _root_.Submodule R₀ M₀} (hC : F.IsGradation C) (p : P) : Submodule.IsSummand (C p) :=
  isSummand_right_of_sup_disjoint (hC.isAlmostGradation p).1 (hC.isAlmostGradation p).2 (hF p)

/-- Pushforward of a poset filtration $F$ of $R^{\oplus J}$ along $\varphi : R \to S$. -/
noncomputable def finsuppMap (φ : R →+* S) (F : PosetFiltration R (J →₀ R) P) :
    PosetFiltration S (J →₀ S) P where
  toFun p := Submodule.finsuppMap φ (F p)
  exists_bot := let ⟨p, hp⟩ := F.exists_bot; ⟨p, by simp [show F p = ⊥ from hp]⟩
  exists_top := let ⟨q, hq⟩ := F.exists_top; ⟨q, by simp [show F q = ⊤ from hq]⟩
  mono' _ _ hpq := Submodule.finsuppMap_mono φ (F.mono hpq)
@[simp, grind =] theorem finsuppMap_apply (φ : R →+* S) (F : PosetFiltration R (J →₀ R) P)
    (p : P) : F.finsuppMap φ p = Submodule.finsuppMap φ (F p) := rfl

/-- Scalar extension along $\varphi : R \to S$ preserves gradations of summand-valued poset
filtrations of $R^{\oplus J}$. -/
theorem IsGradation.finsuppMap (φ : R →+* S) {F : PosetFiltration R (J →₀ R) P}
    (hF : ∀ p : P, Submodule.IsSummand (F p)) {C : P → _root_.Submodule R (J →₀ R)}
    (hC : F.IsGradation C) :
    (F.finsuppMap φ).IsGradation (fun p ↦ Submodule.finsuppMap φ (C p)) := fun p ↦ by
  have hsub : (⨆ q : { q : P // q ≤ p }, C q.1) = F p := by simpa [iSup_subtype'] using (hC p).1
  obtain ⟨hsup', hind'⟩ :=
    Submodule.finsuppMap_directSum φ (hF p) (fun q : { q : P // q ≤ p } ↦ C q.1) hsub (hC p).2
  exact ⟨by simpa [iSup_subtype'] using hsup', hind'⟩
end Submodule.PosetFiltration

namespace Module.IFlag
variable {R S T J I : Type*} [CommRing R] [CommRing S] [CommRing T] [LinearOrder I]
  [WellFoundedLT I]

theorem baseChange_obligations (φ : R →+* S) (F : IFlag R (J →₀ R) I) :
    (∀ ⦃i j : I⦄, i ⋖ j → Module.Finite S (↥(F.toPosetFiltration.finsuppMap φ j) ⧸
      (F.toPosetFiltration.finsuppMap φ i).comap (F.toPosetFiltration.finsuppMap φ j).subtype)) ∧
    (∀ ⦃i j : I⦄, i ⋖ j → ∀ 𝔮 : PrimeSpectrum S, Module.rankAtStalk
      (↥(F.toPosetFiltration.finsuppMap φ j) ⧸ (F.toPosetFiltration.finsuppMap φ i).comap
        (F.toPosetFiltration.finsuppMap φ j).subtype) 𝔮 = 1) ∧
    (∀ ⦃i : I⦄, Order.IsUpperLimitElem i →
      (F.toPosetFiltration.finsuppMap φ).ltSup i = F.toPosetFiltration.finsuppMap φ i) := by
  algebraize [φ]
  have hstep {i j : I} (hij : i ⋖ j) :
      Nonempty (↥(F.canonicalGradation j) ≃ₗ[R] ↥(F j) ⧸ (F i).comap (F j).subtype) ∧
      Nonempty (S ⊗[R] ↥(F.canonicalGradation j) ≃ₗ[S]
        ↥(Submodule.finsuppMap (algebraMap R S) (F j)) ⧸
          (Submodule.finsuppMap (algebraMap R S) (F i)).comap
            (Submodule.finsuppMap (algebraMap R S) (F j)).subtype) := by
    obtain ⟨hsup, hdisj, he₁⟩ := F.canonicalGradation_spec_of_covBy hij
    have hN := F.isGradation_canonicalGradation.isSummand F.isSummand j
    obtain ⟨hsup', hdisj'⟩ :=
      Submodule.finsuppMap_sup_disjoint (algebraMap R S) (F.isSummand j) hsup hdisj
    exact ⟨he₁, ⟨(Submodule.isBaseChange_finsuppMapRangeLinear (S := S) hN).equiv.trans
      (supDisjointQuotEquiv hsup' hdisj')⟩⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij 𝔮 ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hstep hij; have _ := F.step_finite hij
    have _ : Module.Finite R ↥(F.canonicalGradation j) := Module.Finite.equiv e₁.symm
    have _ := Module.Finite.baseChange R S ↥(F.canonicalGradation j); exact Module.Finite.equiv e₂
  · obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hstep hij; have _ := F.step_projective hij
    have _ : Module.Projective R ↥(F.canonicalGradation j) := Module.Projective.of_equiv' e₁.symm
    change Module.rankAtStalk (↥(Submodule.finsuppMap (algebraMap R S) (F j)) ⧸
      (Submodule.finsuppMap (algebraMap R S) (F i)).comap
        (Submodule.finsuppMap (algebraMap R S) (F j)).subtype) 𝔮 = 1
    rw [congrFun (Module.rankAtStalk_eq_of_equiv e₂.symm) 𝔮,
      Module.Projective.rankAtStalk_baseChange_eq (R := R) (S := S) (M := ↥(F.canonicalGradation j))
        𝔮, congrFun (Module.rankAtStalk_eq_of_equiv e₁) (𝔮.comap (algebraMap R S))]
    exact F.step_rankAtStalk hij (𝔮.comap (algebraMap R S))
  · have hC := F.isGradation_canonicalGradation; obtain ⟨hlt_sup, hlt_ind⟩ := hC.ltSup_directSum i
    have hlt_eq : (⨆ q : { q : I // q < i }, F.canonicalGradation q.1) = F i := by
      simpa [iSup_subtype', F.ltSup_eq_of_isUpperLimit hi] using hlt_sup
    obtain ⟨hsup_S, -⟩ := Submodule.finsuppMap_directSum φ (F.isSummand i)
      (fun q : { q : I // q < i } ↦ F.canonicalGradation q.1) hlt_eq hlt_ind
    rw [← (hC.finsuppMap φ F.isSummand).biSup_lt_eq_ltSup i]; simpa [iSup_subtype'] using hsup_S

/-- Scalar extension of an $I$-flag $F$ in $R^{\oplus J}$ along $\varphi : R \to S$. -/
noncomputable def baseChange (φ : R →+* S) (F : IFlag R (J →₀ R) I) : IFlag S (J →₀ S) I :=
  mkOfProjective (F.toPosetFiltration.finsuppMap φ) (fun i ↦ (F.isSummand i).finsuppMap φ)
    (baseChange_obligations φ F).1 (baseChange_obligations φ F).2.1 (baseChange_obligations φ F).2.2
@[simp, grind =] theorem baseChange_apply (φ : R →+* S) (F : IFlag R (J →₀ R) I) (i : I) :
    F.baseChange φ i = Submodule.finsuppMap φ (F i) := rfl
@[simp] theorem baseChange_toPosetFiltration (φ : R →+* S) (F : IFlag R (J →₀ R) I) :
    (F.baseChange φ).toPosetFiltration = F.toPosetFiltration.finsuppMap φ := rfl
@[simp] theorem baseChange_id (F : IFlag R (J →₀ R) I) : F.baseChange (RingHom.id R) = F :=
  ext fun i ↦ Submodule.finsuppMap_id (F i)
theorem baseChange_comp (φ : R →+* S) (ψ : S →+* T) (F : IFlag R (J →₀ R) I) :
    F.baseChange (ψ.comp φ) = (F.baseChange φ).baseChange ψ :=
  ext fun i ↦ Submodule.finsuppMap_comp φ ψ (F i)
end Module.IFlag
end FiltrationAndFlagPushforward

/-! ### 2. Technical Lemmas: Finite Product Projections and Nested Submodule Colimits -/

section TechnicalLemmas
namespace Pi
/-- Coordinate projection $(\prod_{j : \mathrm{Fin}\,n} M_j) \to M_i$ as a linear map over
$\prod_j R_j$ (via $\pi_i : \prod_j R_j \to R_i$). -/
def projLinearMap {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)] (i : Fin n) :
    let _ : Module (∀ j, R j) (M i) := Module.compHom (M i) (Pi.evalRingHom R i)
    (∀ j, M j) →ₗ[∀ j, R j] M i :=
  let _ : Module (∀ j, R j) (M i) := Module.compHom (M i) (Pi.evalRingHom R i)
  { toFun := fun m ↦ m i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Coordinate projection $(\prod_{j : \mathrm{Fin}\,n} M_j) \to M_i$ exhibits $M_i$ as the base
change $R_i \otimes_{\prod_j R_j} (\prod_j M_j)$ along $\pi_i : \prod_j R_j \to R_i$. -/
theorem isBaseChange_proj {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)] (i : Fin n) :
    let _ : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
    let _ : Module (∀ j, R j) (M i) := Module.compHom (M i) (Pi.evalRingHom R i)
    have : IsScalarTower (∀ j, R j) (R i) (M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange (R i) (projLinearMap R M i) := by
  let _ := (Pi.evalRingHom R i).toAlgebra; let _ := Module.compHom (M i) (Pi.evalRingHom R i)
  have _ : IsScalarTower (∀ j, R j) (R i) (M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hsmul (r : R i) (m : ∀ j, M j) :
      (Pi.single i (r • m i) : ∀ j, M j) = (Pi.single i r : ∀ j, R j) • m := by
    ext j; obtain rfl | hji := eq_or_ne j i <;> simp [*]
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  let g : M i →ₗ[R i] R i ⊗[∀ j, R j] (∀ j, M j) :=
    { toFun := fun m ↦ (1 : R i) ⊗ₜ[∀ j, R j] Pi.single i m
      map_add' := fun x y ↦ by rw [Pi.single_add, TensorProduct.tmul_add]
      map_smul' := fun r m ↦ by
        have hsingle : (Pi.single i (r • m) : ∀ j, M j) =
            (Pi.single i r : ∀ j, R j) • (Pi.single i m : ∀ j, M j) := by
          simpa using hsmul r (Pi.single i m)
        change (1 : R i) ⊗ₜ[∀ j, R j] Pi.single i (r • m) =
          r • ((1 : R i) ⊗ₜ[∀ j, R j] Pi.single i m)
        rw [hsingle, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change (Pi.evalRingHom R i (Pi.single i r)) ⊗ₜ[∀ j, R j] Pi.single i m = _; simp }
  refine ⟨Function.LeftInverse.injective (g := g) fun z ↦ ?_, fun m ↦ ⟨g m, by
    dsimp [g]; rw [one_smul]; exact Pi.single_eq_same i m⟩⟩
  change (g ∘ₗ (projLinearMap R M i).liftBaseChange (R i)) z = LinearMap.id (R := R i) z
  refine LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.curry_injective <|
    LinearMap.ext fun r ↦ LinearMap.ext fun m ↦ ?_) z
  change (1 : R i) ⊗ₜ[∀ j, R j] Pi.single i (r • m i) = r ⊗ₜ[∀ j, R j] m
  rw [hsmul r m, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  change (Pi.evalRingHom R i (Pi.single i r)) ⊗ₜ[∀ j, R j] m = r ⊗ₜ[∀ j, R j] m; simp

/-- `LinearMap.IsAdapted` formulation of `Pi.isBaseChange_proj`. -/
theorem linearMap_isAdapted_proj {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)] (i : Fin n) :
    let _ : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
    let _ : Module (∀ j, R j) (M i) := Module.compHom (M i) (Pi.evalRingHom R i)
    have : IsScalarTower (∀ j, R j) (R i) (M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    LinearMap.IsAdapted (R i) (projLinearMap R M i) := by
  let _ := (Pi.evalRingHom R i).toAlgebra; let _ := Module.compHom (M i) (Pi.evalRingHom R i)
  have _ : IsScalarTower (∀ j, R j) (R i) (M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [LinearMap.isAdapted_iff_isBaseChange]; exact isBaseChange_proj R M i

/-- Coordinate projection $(\prod_{j : \mathrm{Fin}\,n} M_j) \to M_i$ is adapted to $\pi_i$. -/
theorem isAdapted_eval {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    (M : Fin n → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)] (i : Fin n) :
    RingHom.IsAdapted (Pi.evalRingHom R i) (fun m : ∀ j, M j ↦ m i) := by
  let _ := (Pi.evalRingHom R i).toAlgebra; let _ := Module.compHom (M i) (Pi.evalRingHom R i)
  have _ : IsScalarTower (∀ j, R j) (R i) (M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact (RingHom.isAdapted_algebraMap_iff (projLinearMap R M i)).mpr (isBaseChange_proj R M i)
end Pi

namespace CategoryTheory.Limits
open _root_.CategoryTheory _root_.CategoryTheory.Limits

section NestedUnionColimit
universe u v w
variable {R : Type u} [Ring R] {M : Type w} [AddCommGroup M] [Module R M]
  {I : Type v} [LinearOrder I]

/-- Factored cocone $(\sum_{i \in I} \eta_i(\mathcal{E}(i)), \nu)$ over $\mathcal{E} : I \⥤
\mathbf{Mod}_R$ obtained from $\eta : \mathcal{E} \to \Delta(M)$. -/
def nestedSubmoduleCocone (E : I ⥤ _root_.ModuleCat.{w} R)
    (η : E ⟶ (Functor.const I).obj (_root_.ModuleCat.of R M)) : Cocone E :=
  let S_sup : _root_.Submodule R M := ⨆ i : I, LinearMap.range ((η.app i).hom : E.obj i →ₗ[R] M)
  { pt := _root_.ModuleCat.of R ↥S_sup
    ι := { app := fun i ↦ ConcreteCategory.ofHom (C := _root_.ModuleCat.{w} R)
             (X := E.obj i) (Y := _root_.ModuleCat.of R ↥S_sup) <|
             ((η.app i).hom : E.obj i →ₗ[R] M).codRestrict S_sup fun x ↦
               _root_.Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)
           naturality := fun _ _ f ↦ _root_.ModuleCat.hom_ext <| LinearMap.ext fun x ↦
             Subtype.ext (ConcreteCategory.congr_hom (η.naturality f) x) } }

@[grind =] theorem nestedSubmoduleCocone_ι_app_coe (E : I ⥤ _root_.ModuleCat.{w} R)
    (η : E ⟶ (Functor.const I).obj (_root_.ModuleCat.of R M)) (i : I) (x : E.obj i) :
    (((nestedSubmoduleCocone E η).ι.app i x).1 : M) = η.app i x := rfl

/-- If $I$ is totally ordered and every leg $\eta_j : \mathcal{E}(j) \to M$ is injective, then
`nestedSubmoduleCocone E η` is a colimit cocone of $\mathcal{E}$ in $\mathbf{Mod}_R$. -/
noncomputable def isColimitNestedSubmoduleCocone (E : I ⥤ _root_.ModuleCat.{w} R)
    (η : E ⟶ (Functor.const I).obj (_root_.ModuleCat.of R M))
    (hinj : ∀ j : I, Function.Injective (η.app j)) :
    IsColimit (nestedSubmoduleCocone E η) := by
  classical
  let S_sup : _root_.Submodule R M := ⨆ i : I, LinearMap.range ((η.app i).hom : E.obj i →ₗ[R] M)
  if hEmpty : IsEmpty I then
    have hbot : S_sup = ⊥ := by simp [S_sup]
    exact { desc := fun μ ↦ ConcreteCategory.ofHom (C := _root_.ModuleCat.{w} R)
              (X := (nestedSubmoduleCocone E η).pt) (Y := μ.pt) (0 : ↥S_sup →ₗ[R] μ.pt)
            fac := fun _ j ↦ (hEmpty.false j).elim
            uniq := fun μ m _ ↦ _root_.ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
              have hx0 : (x : ↥S_sup) = 0 :=
                Subtype.ext ((_root_.Submodule.mem_bot R).mp (hbot ▸ x.2))
              change m x = 0; rw [hx0, map_zero] }
  else
    have _ : Nonempty I := not_isEmpty_iff.mp hEmpty
    have hunion : ∀ x ∈ S_sup, ∃ j : I, ∃ y : E.obj j, η.app j y = x := by
      let U : _root_.Submodule R M :=
        { carrier := { x : M | ∃ j : I, ∃ y : E.obj j, η.app j y = x }
          zero_mem' := ⟨Classical.arbitrary I, 0, map_zero _⟩
          add_mem' := by
            rintro _ _ ⟨j₁, y₁, rfl⟩ ⟨j₂, y₂, rfl⟩; rcases le_total j₁ j₂ with hle | hle
            · exact ⟨j₂, E.map (homOfLE hle) y₁ + y₂, (map_add ((η.app j₂).hom : _ →ₗ[R] M) _ _
                ).trans (congrArg (· + η.app j₂ y₂)
                  (ConcreteCategory.congr_hom (η.naturality (homOfLE hle)) y₁))⟩
            · exact ⟨j₁, y₁ + E.map (homOfLE hle) y₂, (map_add ((η.app j₁).hom : _ →ₗ[R] M) _ _
                ).trans (congrArg (η.app j₁ y₁ + ·)
                  (ConcreteCategory.congr_hom (η.naturality (homOfLE hle)) y₂))⟩
          smul_mem' := fun r _ ⟨j, y, hx⟩ ↦
            ⟨j, r • y, hx ▸ map_smul ((η.app j).hom : E.obj j →ₗ[R] M) r y⟩ }
      have hSU : S_sup ≤ U := iSup_le fun j _ ⟨y, hy⟩ ↦ ⟨j, y, hy⟩
      exact fun x hx ↦ hSU hx
    have hwd (μ : Cocone E) {j₁ j₂ : I} {y₁ : E.obj j₁} {y₂ : E.obj j₂}
        (hxy : η.app j₁ y₁ = η.app j₂ y₂) : μ.ι.app j₁ y₁ = μ.ι.app j₂ y₂ := by
      have hle_case {a b : I} (hab : a ≤ b) (ua : E.obj a) (ub : E.obj b)
          (heq : η.app a ua = η.app b ub) : μ.ι.app a ua = μ.ι.app b ub :=
        (ConcreteCategory.congr_hom (μ.w (homOfLE hab)) ua).symm.trans
          (congrArg (μ.ι.app b) (hinj b
            ((ConcreteCategory.congr_hom (η.naturality (homOfLE hab)) ua).trans heq)))
      exact (le_total j₁ j₂).elim (fun h ↦ hle_case h y₁ y₂ hxy)
        (fun h ↦ (hle_case h y₂ y₁ hxy.symm).symm)
    let idx (x : ↥S_sup) : I := (hunion x.1 x.2).choose
    let lift (x : ↥S_sup) : E.obj (idx x) := (hunion x.1 x.2).choose_spec.choose
    have hlift (x : ↥S_sup) : η.app (idx x) (lift x) = x.1 :=
      (hunion x.1 x.2).choose_spec.choose_spec
    exact { desc := fun μ ↦ ConcreteCategory.ofHom (C := _root_.ModuleCat.{w} R)
              (X := (nestedSubmoduleCocone E η).pt) (Y := μ.pt)
              ({ toFun := fun x ↦ μ.ι.app (idx x) (lift x)
                 map_add' := fun x₁ x₂ ↦ by
                   let k : I := max (idx x₁) (idx x₂)
                   let z₁ : E.obj k := E.map (homOfLE (le_max_left _ _)) (lift x₁)
                   let z₂ : E.obj k := E.map (homOfLE (le_max_right _ _)) (lift x₂)
                   have hz₁ : η.app k z₁ = x₁.1 := (ConcreteCategory.congr_hom
                     (η.naturality (homOfLE (le_max_left _ _))) _).trans (hlift x₁)
                   have hz₂ : η.app k z₂ = x₂.1 := (ConcreteCategory.congr_hom
                     (η.naturality (homOfLE (le_max_right _ _))) _).trans (hlift x₂)
                   have hsum : η.app (idx (x₁ + x₂)) (lift (x₁ + x₂)) = η.app k (z₁ + z₂) := by
                     rw [hlift]; change x₁.1 + x₂.1 = ((η.app k).hom : E.obj k →ₗ[R] M) (z₁ + z₂)
                     rw [map_add, hz₁, hz₂]
                   exact (hwd μ hsum).trans <| (map_add (μ.ι.app k).hom z₁ z₂).trans <|
                     congrArg₂ (· + ·) (hwd μ (hz₁.trans (hlift x₁).symm))
                       (hwd μ (hz₂.trans (hlift x₂).symm))
                 map_smul' := fun r x ↦ by
                   have h : η.app (idx (r • x)) (lift (r • x)) = η.app (idx x) (r • lift x) := by
                     rw [hlift]; change r • x.1 = ((η.app (idx x)).hom : _ →ₗ[R] M) (r • lift x)
                     rw [map_smul, hlift]
                   exact (hwd μ h).trans (map_smul (μ.ι.app (idx x)).hom r (lift x)) } :
                ↥S_sup →ₗ[R] μ.pt)
            fac := fun μ j ↦ _root_.ModuleCat.hom_ext <| LinearMap.ext fun y ↦
              hwd μ (hlift ((nestedSubmoduleCocone E η).ι.app j y))
            uniq := fun μ m hm ↦ _root_.ModuleCat.hom_ext <| LinearMap.ext fun x ↦
              (congrArg m (Subtype.ext (hlift x) :
                (nestedSubmoduleCocone E η).ι.app (idx x) (lift x) = x).symm).trans
                (ConcreteCategory.congr_hom (hm (idx x)) (lift x)) }
end NestedUnionColimit
end CategoryTheory.Limits
end TechnicalLemmas

/-! ### 3. The Full Flag $k$-Functor $\mathrm{Fl}_I$ and its fppf Sheaf Property -/

namespace AlgebraicGeometry
universe u

section FlagFunctorDefinition
variable {k : Type u} [CommRing k]

/-- Composing a summand-valued poset filtration $F$ of $R^{\oplus I_s}$ with
$\mathrm{Gr}_{I_s}(\varphi)$ yields a poset filtration of $S^{\oplus I_s}$. -/
noncomputable def grassmannianFunctor_comp_posetFiltration {P I : Type u} [PartialOrder P]
    [PartialOrder I] {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (F : Submodule.PosetFiltration R (Order.SuccessorSubtype I →₀ R) P) :
    Submodule.PosetFiltration S (Order.SuccessorSubtype I →₀ S) P := F.finsuppMap φ.hom.toRingHom
@[simp, grind =] theorem grassmannianFunctor_comp_posetFiltration_apply {P I : Type u}
    [PartialOrder P] [PartialOrder I] {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (F : Submodule.PosetFiltration R (Order.SuccessorSubtype I →₀ R) P)
    (hF : ∀ p : P, Submodule.IsSummand (F p)) (p : P) :
    grassmannianFunctor_comp_posetFiltration φ F p =
      ((grassmannianFunctor k (Order.SuccessorSubtype I)).map φ ⟨F p, hF p⟩).1 := rfl

/-- $\mathrm{Gr}_{I_s}(\varphi)$ preserves gradations of summand-valued poset filtrations. -/
theorem grassmannianFunctor_preserves_isGradation {P I : Type u} [PartialOrder P] [PartialOrder I]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    {F : Submodule.PosetFiltration R (Order.SuccessorSubtype I →₀ R) P}
    (hF : ∀ p : P, Submodule.IsSummand (F p))
    (C : P → (grassmannianFunctor k (Order.SuccessorSubtype I)).obj R)
    (hC : F.IsGradation (fun p ↦ (C p).1)) :
    (grassmannianFunctor_comp_posetFiltration φ F).IsGradation
      (fun p ↦ ((grassmannianFunctor k (Order.SuccessorSubtype I)).map φ (C p)).1) :=
  hC.finsuppMap φ.hom.toRingHom hF

/-- Composing an $I$-flag $F$ in $R^{\oplus I_s}$ with $\mathrm{Gr}_{I_s}(\varphi)$ yields an
$I$-flag in $S^{\oplus I_s}$. -/
noncomputable def grassmannianFunctor_comp_iFlag {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) :
    Module.IFlag S (Order.SuccessorSubtype I →₀ S) I := F.baseChange φ.hom.toRingHom
@[simp, grind =] theorem grassmannianFunctor_comp_iFlag_apply {I : Type u} [LinearOrder I]
    [WellFoundedLT I] {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (F : Module.IFlag R (Order.SuccessorSubtype I →₀ R) I) (i : I) :
    grassmannianFunctor_comp_iFlag φ F i =
      ((grassmannianFunctor k (Order.SuccessorSubtype I)).map φ ⟨F i, F.isSummand i⟩).1 := rfl

variable (k)
/-- The full well-ordered flag $k$-functor $\mathrm{Fl}_I : \mathbf{Alg}_k \to \mathbf{Set}$. -/
noncomputable def flagFunctor (I : Type u) [LinearOrder I] [WellFoundedLT I] : KFunctor k where
  obj R := Module.IFlag R (Order.SuccessorSubtype I →₀ R) I
  map φ := ↾fun F ↦ F.baseChange φ.hom.toRingHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun F ↦ F.baseChange_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun F ↦
    F.baseChange_comp φ.hom.toRingHom ψ.hom.toRingHom
noncomputable instance instFunLikeFlagFunctorObj (I : Type u) [LinearOrder I] [WellFoundedLT I]
    (R : CommAlgCat.{u} k) :
    FunLike ((flagFunctor k I).obj R) I (_root_.Submodule R (Order.SuccessorSubtype I →₀ R)) :=
  Module.IFlag.instFunLike
@[grind =] theorem flagFunctor_obj (I : Type u) [LinearOrder I] [WellFoundedLT I]
    (R : CommAlgCat.{u} k) :
    (flagFunctor k I).obj R = Module.IFlag R (Order.SuccessorSubtype I →₀ R) I := rfl
variable {k}
@[simp, grind =] theorem flagFunctor_map_apply {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (F : (flagFunctor k I).obj R) (i : I) :
    ((flagFunctor k I).map φ F) i = Submodule.finsuppMap φ.hom.toRingHom (F i) := rfl
theorem flagFunctor_map_apply_eq_grassmannianFunctor {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (F : (flagFunctor k I).obj R) (i : I) :
    ((flagFunctor k I).map φ F) i =
      ((grassmannianFunctor k (Order.SuccessorSubtype I)).map φ ⟨F i, F.isSummand i⟩).1 := rfl
end FlagFunctorDefinition

section FlagFunctorSheaf

private theorem exists_primeSpectrum_comap_eval {n : ℕ} (R : Fin n → Type*)
    [∀ j, CommRing (R j)] (𝔮 : PrimeSpectrum (∀ j : Fin n, R j)) :
    ∃ (j : Fin n) (𝔭 : PrimeSpectrum (R j)), 𝔮 = 𝔭.comap (Pi.evalRingHom R j) := by
  have hprod : (∏ l : Fin n, (1 - (Pi.single l 1 : ∀ m, R m))) = 0 := funext fun m ↦ by
    rw [Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  obtain ⟨j, _, hj⟩ := 𝔮.isPrime.prod_mem_iff.mp (hprod ▸ 𝔮.asIdeal.zero_mem)
  let πj := Pi.evalRingHom R j; let 𝔭_ideal : Ideal (R j) := Ideal.map πj 𝔮.asIdeal
  have hπj_surj : Function.Surjective πj := fun r ↦ ⟨Pi.single j r, by simp [πj]⟩
  have hcomap : 𝔭_ideal.comap πj = 𝔮.asIdeal := le_antisymm (fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective πj hπj_surj).mp hx
    have hmul : (Pi.single j 1 : ∀ m, R m) * x = Pi.single j 1 * y := funext fun m ↦ by
      obtain rfl | hmj := eq_or_ne m j
      · simpa [Pi.single_apply, πj] using hyx.symm
      · simp [Pi.single_eq_of_ne hmj]
    exact (show x = (1 - Pi.single j 1) * x + Pi.single j 1 * y by rw [← hmul]; ring) ▸
      𝔮.asIdeal.add_mem (𝔮.asIdeal.mul_mem_right x hj)
        (𝔮.asIdeal.mul_mem_left (Pi.single j 1) hy)) Ideal.le_comap_map
  refine ⟨j, ⟨𝔭_ideal, fun htop ↦ 𝔮.isPrime.ne_top ?_, fun {a b} hab ↦ ?_⟩,
    PrimeSpectrum.ext hcomap.symm⟩
  · rw [Ideal.eq_top_iff_one] at htop ⊢; rw [← hcomap]; simpa using htop
  · have hab_comap : Pi.single j a * Pi.single j b ∈ 𝔮.asIdeal := by
      rw [← hcomap, Ideal.mem_comap, ← Pi.single_mul]; simpa [πj] using hab
    exact (𝔮.isPrime.mem_or_mem hab_comap).imp
      (fun ha ↦ by simpa [πj] using Ideal.mem_map_of_mem πj ha)
      (fun hb ↦ by simpa [πj] using Ideal.mem_map_of_mem πj hb)

private theorem module_finite_piRing {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    (Q : Fin n → Type*) [∀ j, AddCommGroup (Q j)] [∀ j, Module (R j) (Q j)]
    [∀ j : Fin n, Module.Finite (R j) (Q j)] : Module.Finite (∀ j, R j) (∀ j, Q j) := by
  classical
  choose s hs using fun j : Fin n ↦ (Module.Finite.fg_top (R := R j) (M := Q j))
  refine Module.finite_def.mpr ⟨Finset.univ.biUnion fun j ↦ (s j).image (Pi.single j),
    eq_top_iff.mpr fun q _ ↦ ?_⟩
  rw [show q = ∑ j : Fin n, Pi.single j (q j) by ext l; rw [Finset.sum_apply]; simp]
  refine _root_.Submodule.sum_mem _ fun j _ ↦ _root_.Submodule.span_induction
    (fun v hv ↦ _root_.Submodule.subset_span <| Finset.mem_coe.mpr <|
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem (Pi.single j) hv⟩)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [Pi.single_add]; exact add_mem hx hy)
    (fun r x _ hx ↦ by
      rw [show (Pi.single j (r • x) : ∀ l, Q l) =
          (Pi.single j r : ∀ l, R l) • (Pi.single j x : ∀ l, Q l) by
        ext l; obtain rfl | hlj := eq_or_ne l j <;> simp [*]]
      exact _root_.Submodule.smul_mem _ (Pi.single j r) hx)
    (by rw [hs j]; trivial : q j ∈ _root_.Submodule.span (R j) (s j : Set (Q j)))

private noncomputable def piRingStepQuotEquiv {n : ℕ} (R : Fin n → Type*) [∀ j, CommRing (R j)]
    {M : Fin n → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module (R j) (M j)]
    (A B : ∀ j : Fin n, _root_.Submodule (R j) (M j)) :
    (↥(Submodule.piRing B) ⧸ (Submodule.piRing A).comap (Submodule.piRing B).subtype) ≃ₗ[∀ j, R j]
      ∀ j : Fin n, ↥(B j) ⧸ (A j).comap (B j).subtype := by
  let f : ↥(Submodule.piRing B) →ₗ[∀ j, R j] ∀ j : Fin n, ↥(B j) ⧸ (A j).comap (B j).subtype :=
    { toFun := fun x j ↦ ((A j).comap (B j).subtype).mkQ ⟨x.1 j, x.2 j⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl, map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hf_surj : Function.Surjective f := fun q ↦ by
    choose y hy using fun j ↦ _root_.Submodule.mkQ_surjective _ (q j)
    exact ⟨⟨fun j ↦ (y j).1, fun j ↦ (y j).2⟩, funext hy⟩
  have hker : (Submodule.piRing A).comap (Submodule.piRing B).subtype = LinearMap.ker f := by
    ext x; simp [f, funext_iff, _root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.mk_eq_zero]
  exact _root_.Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hf_surj

private theorem finite_of_faithfullyFlat_tensorProduct {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M]
    [Module.Finite B (B ⊗[A] M)] : Module.Finite A M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := B ⊗[A] M)
  have hex (z : B ⊗[A] M) : ∃ t : Finset M,
      z ∈ (_root_.Submodule.span A (t : Set M)).baseChange B :=
    TensorProduct.inductionOn
      (motive := fun z ↦ ∃ t : Finset M, z ∈ (_root_.Submodule.span A (t : Set M)).baseChange B) z
      (fun b m ↦ ⟨{m}, by
        simpa [TensorProduct.smul_tmul'] using _root_.Submodule.smul_mem _ b
          (_root_.Submodule.tmul_mem_baseChange_of_mem (A := B) 1
            (_root_.Submodule.subset_span (by simp) : m ∈ _root_.Submodule.span A ({m} : Set M)))⟩)
      fun _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ⟨t₁ ∪ t₂, add_mem
        (_root_.Submodule.baseChange_mono B (_root_.Submodule.span_mono (by simp)) ht₁)
        (_root_.Submodule.baseChange_mono B (_root_.Submodule.span_mono (by simp)) ht₂)⟩
  choose t ht using hex; refine Module.finite_def.mpr ⟨s.biUnion t,
    _root_.Submodule.baseChange_injective (A := B) ?_⟩
  rw [_root_.Submodule.baseChange_top, ← top_le_iff, ← hs, _root_.Submodule.span_le]
  exact fun z hz ↦ _root_.Submodule.baseChange_mono B
    (_root_.Submodule.span_mono fun _ hm ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨z, hz, hm⟩)) (ht z)

/-- Finite-product preservation `(FP1)` for $\mathrm{Fl}_I$ on any nonempty well-ordered set $I$. -/
theorem satisfiesFP1_flagFunctor (k : Type u) [CommRing k] (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] : SatisfiesFP1 (flagFunctor k I) := by
  let Is := Order.SuccessorSubtype I; have hGr := satisfiesFP1_grassmannianFunctor k Is
  intro n R; let P := CommAlgCat.piAlg R
  refine ⟨fun F F' hFF' ↦ Module.IFlag.ext fun i ↦ ?_, fun F ↦ ?_⟩
  · let a₁ : (grassmannianFunctor k Is).obj P := ⟨F i, F.isSummand i⟩
    let a₂ : (grassmannianFunctor k Is).obj P := ⟨F' i, F'.isSummand i⟩
    exact congrArg Subtype.val ((hGr n R).1 (a₁ := a₁) (a₂ := a₂)
      (funext fun j ↦ Subtype.ext (congrArg (fun G ↦ G i) (congrFun hFF' j))))
  · let G (j : Fin n) : Module.IFlag (R j) (Is →₀ R j) I := F j
    let R_pi := ∀ j : Fin n, (R j : Type u); let ev := Finsupp.piEquiv (fun j ↦ (R j : Type u)) Is
    let F_pi (i : I) := Submodule.piRing (fun j ↦ G j i)
    let L (i : I) : _root_.Submodule R_pi (Is →₀ R_pi) := (F_pi i).comap ev.toLinearMap
    have ⟨hbot, htop⟩ : (∃ i₀ : I, L i₀ = ⊥) ∧ (∃ i_top : I, L i_top = ⊤) := by
      by_cases hnt : ∃ j₀ : Fin n, Nontrivial (R j₀)
      · obtain ⟨j₀, _⟩ := hnt; obtain ⟨i₀, hi₀_le, -⟩ := (G j₀).exists_least_eq_bot
        obtain ⟨i_top, hi_top_ge, -⟩ := (G j₀).exists_greatest_eq_top
        refine ⟨⟨i₀, le_bot_iff.mp fun x hx ↦ ev.injective <| funext fun j ↦ ?_⟩,
          ⟨i_top, top_le_iff.mp fun x _ j ↦ ?_⟩⟩
        · obtain ⟨a, ha⟩ := (G j).exists_bot
          have hji₀ : G j i₀ = ⊥ :=
            le_bot_iff.mp ((show G j a = ⊥ from ha) ▸ (G j).mono (hi₀_le a))
          have hxj : ev x j ∈ G j i₀ := hx j; rw [hji₀] at hxj
          rw [map_zero, Pi.zero_apply]; exact (_root_.Submodule.mem_bot (R j)).mp hxj
        · obtain ⟨b, hb⟩ := (G j).exists_top
          have hji : G j i_top = ⊤ :=
            top_le_iff.mp ((show G j b = ⊤ from hb) ▸ (G j).mono (hi_top_ge b))
          change ev x j ∈ G j i_top; rw [hji]; trivial
      · push Not at hnt
        have _ : Subsingleton R_pi := ⟨fun a b ↦ funext fun j ↦ (hnt j).elim (a j) (b j)⟩
        have _ : Subsingleton (Is →₀ R_pi) :=
          ⟨fun a b ↦ _root_.Finsupp.ext fun q ↦ Subsingleton.elim (a q) (b q)⟩
        exact ⟨⟨Classical.arbitrary I, Subsingleton.elim _ _⟩,
          ⟨Classical.arbitrary I, Subsingleton.elim _ _⟩⟩
    let L_filt : Submodule.PosetFiltration R_pi (Is →₀ R_pi) I :=
      { toFun := L, exists_bot := hbot, exists_top := htop,
        mono' := fun _ _ hle _ hx j ↦ (G j).mono hle (hx j) }
    have hL_sum : ∀ i : I, Submodule.IsSummand (L_filt i) := fun i ↦
      let ⟨K_pi, hCompl_pi⟩ := Submodule.IsSummand.piRing (fun j ↦ (G j).isSummand i)
      ⟨K_pi.comap ev.toLinearMap, Submodule.isCompl_comap_equiv ev hCompl_pi⟩
    have hL_quot (i m : I) :
        Nonempty ((↥(L_filt m) ⧸ (L_filt i).comap (L_filt m).subtype) ≃ₗ[R_pi]
          ∀ j : Fin n, ↥(G j m) ⧸ (G j i).comap (G j m).subtype) := by
      let eSub : ↥(L_filt m) ≃ₗ[R_pi] ↥(F_pi m) :=
        { toFun := fun x ↦ ⟨ev x.1, x.2⟩
          invFun := fun y ↦ ⟨ev.symm y.1, by
            change ev (ev.symm y.1) ∈ F_pi m; rw [ev.apply_symm_apply]; exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (ev.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (ev.apply_symm_apply y.1)
          map_add' := fun x y ↦ Subtype.ext (map_add ev x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul ev r x.1) }
      have hcomap_eq : ((L_filt i).comap (L_filt m).subtype).map eSub.toLinearMap =
          (F_pi i).comap (F_pi m).subtype := by
        ext y; simp only [_root_.Submodule.mem_map, _root_.Submodule.mem_comap]
        exact ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hy ↦ ⟨eSub.symm y, by
          change ev (ev.symm y.1) ∈ F_pi i; rw [ev.apply_symm_apply]; exact hy,
          eSub.apply_symm_apply y⟩⟩
      exact ⟨(_root_.Submodule.Quotient.equiv _ _ eSub hcomap_eq).trans
        (piRingStepQuotEquiv (fun j ↦ R j) (fun j ↦ G j i) (fun j ↦ G j m))⟩
    let E : Module.IFlag R_pi (Is →₀ R_pi) I := Module.IFlag.mkOfProjective L_filt hL_sum
      (fun i m him ↦ by
        obtain ⟨eQ⟩ := hL_quot i m
        have _ : ∀ j, Module.Finite (R j) _ := fun j ↦ (G j).step_finite him
        have _ := module_finite_piRing (fun j ↦ R j)
          fun j ↦ ↥(G j m) ⧸ (G j i).comap (G j m).subtype
        exact Module.Finite.equiv eQ.symm)
      (fun i m him 𝔮 ↦ by
        obtain ⟨eQ⟩ := hL_quot i m
        have _ : Module.Projective R_pi (↥(L_filt m) ⧸ (L_filt i).comap (L_filt m).subtype) :=
          (Submodule.exists_compl_of_le_of_isSummand (L_filt.mono him.le) (hL_sum i) (hL_sum m)).1
        let QFam (j : Fin n) := ↥(G j m) ⧸ (G j i).comap (G j m).subtype
        have _ : Module.Projective R_pi (∀ j, QFam j) := Module.Projective.of_equiv' eQ
        obtain ⟨j, 𝔭, rfl⟩ := exists_primeSpectrum_comap_eval (fun l ↦ (R l : Type u)) 𝔮
        let _ : Algebra R_pi (R j) := (Pi.evalRingHom (fun l ↦ (R l : Type u)) j).toAlgebra
        let _ : Module R_pi (QFam j) :=
          Module.compHom (QFam j) (Pi.evalRingHom (fun l ↦ (R l : Type u)) j)
        have _ : IsScalarTower R_pi (R j) (QFam j) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        let eBC := (Pi.isBaseChange_proj (fun l ↦ (R l : Type u)) QFam j).equiv
        change Module.rankAtStalk (↥(L_filt m) ⧸ (L_filt i).comap (L_filt m).subtype)
          (𝔭.comap (Pi.evalRingHom (fun l ↦ (R l : Type u)) j)) = 1
        rw [congrFun (Module.rankAtStalk_eq_of_equiv eQ) _]
        change Module.rankAtStalk (∀ l, QFam l) (𝔭.comap (algebraMap R_pi (R j))) = 1
        rw [← Module.Projective.rankAtStalk_baseChange_eq (R := R_pi) (S := R j)
          (M := ∀ l, QFam l) 𝔭, congrFun (Module.rankAtStalk_eq_of_equiv eBC) 𝔭]
        exact (G j).step_rankAtStalk him 𝔭)
      (fun i hi ↦ by
        refine le_antisymm (L_filt.ltSup_le i) fun x hx ↦ ?_
        have hj_mem (j : Fin n) : ev x j ∈ (G j).toPosetFiltration.ltSup i := by
          rw [(G j).ltSup_eq_of_isUpperLimit hi]; exact hx j
        by_cases hex_lt : ∃ l : I, l < i
        · choose l hl_lt hxl using fun j : Fin n ↦
            ((G j).toPosetFiltration.mem_ltSup_iff_of_exists_lt hex_lt).mp (hj_mem j)
          have hx_sum : x = ∑ j : Fin n, ev.symm (Pi.single j (ev x j)) := ev.injective <| by
            rw [map_sum]; ext j₀; rw [Finset.sum_apply]; simp [LinearEquiv.apply_symm_apply]
          rw [hx_sum]; refine _root_.Submodule.sum_mem _ fun j _ ↦ ?_
          refine L_filt.le_ltSup_of_lt (hl_lt j) ?_
          change ev (ev.symm (Pi.single j (ev x j))) ∈ F_pi (l j)
          rw [LinearEquiv.apply_symm_apply]; intro j'
          obtain rfl | hjj' := eq_or_ne j' j
          · rw [Pi.single_eq_same]; exact hxl j'
          · simp [Pi.single_eq_of_ne hjj', (G j' (l j)).zero_mem]
        · push Not at hex_lt
          have hx0 : x = 0 := ev.injective <| by
            rw [map_zero]; exact funext fun j ↦ by
              have hj := hj_mem j
              rw [(G j).toPosetFiltration.ltSup_eq_bot_of_isMin fun l _ ↦ hex_lt l] at hj
              simpa using hj
          rw [hx0]; exact zero_mem _)
    refine ⟨E, funext fun j ↦ Module.IFlag.ext fun i ↦ ?_⟩
    have hπ : Function.Surjective (CommAlgCat.piProj R j).hom := fun r ↦ ⟨Pi.single j r, by simp⟩
    let L_obj : (grassmannianFunctor k Is).obj P := ⟨L i, hL_sum i⟩
    change ((grassmannianFunctor k Is).map (CommAlgCat.piProj R j) L_obj).1 = G j i
    ext y; rw [mem_grassmannianFunctor_map_iff_of_surjective hπ L_obj]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx j, fun hy ↦
      ⟨_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y, fun j' ↦ ?_,
        by ext q; change (Pi.single j (y q) : ∀ l : Fin n, R l) j = y q; simp⟩⟩
    change ev (_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y) j' ∈ G j' i
    obtain rfl | hjj' := eq_or_ne j' j
    · rwa [show ev (_root_.Finsupp.mapRange (Pi.single j') (Pi.single_zero j') y) j' = y
        by ext; simp [ev]]
    · rw [show ev (_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y) j' = 0
        by ext; simp [ev, Pi.single_eq_of_ne hjj']]; exact (G j' i).zero_mem

/-- Sharpness of `[Nonempty I]` in `satisfiesFP1_flagFunctor`: when $I$ is empty, $\mathrm{Fl}_I(R)$
is empty for every $R$, so `(FP1)` fails on the empty product ($n = 0$). -/
theorem not_satisfiesFP1_flagFunctor_of_isEmpty (k : Type u) [CommRing k] (I : Type u)
    [LinearOrder I] [WellFoundedLT I] [IsEmpty I] : ¬ SatisfiesFP1 (flagFunctor k I) := by
  intro hfp1; obtain ⟨F, -⟩ := (hfp1 0 Fin.elim0).2 fun j ↦ j.elim0
  exact IsEmpty.false F.exists_bot.choose

/-- Single-cover fppf equalizer property `(FP2)` for $\mathrm{Fl}_I$. -/
theorem satisfiesFP2_flagFunctor (k : Type u) [CommRing k] (I : Type u) [LinearOrder I]
    [WellFoundedLT I] : SatisfiesFP2 (flagFunctor k I) := by
  let Is := Order.SuccessorSubtype I; intro R S φ hφ
  refine ⟨fun F F' hFF' ↦ Module.IFlag.ext fun i ↦ ?_, fun F hF ↦ ?_⟩
  · exact congrArg Subtype.val (grassmannianFunctor_map_injective_of_faithfullyFlat hφ.1
      (Subtype.ext (congrArg (fun G ↦ G i) hFF') :
        (grassmannianFunctor k Is).map φ ⟨F i, F.isSummand i⟩ =
          (grassmannianFunctor k Is).map φ ⟨F' i, F'.isSummand i⟩))
  · algebraize [φ.hom.toRingHom]; have _ : Module.FaithfullyFlat R S := hφ.1
    let FS : Module.IFlag S (Is →₀ S) I := F
    let E_sub (i : I) := grassmannianDescentSubmodule φ (FS i)
    have hdesc (i : I) := isSummand_and_map_grassmannianDescentSubmodule hφ.1
      ⟨FS i, FS.isSummand i⟩ (Subtype.ext (congrArg (fun G ↦ G i) hF))
    have hE_sum (i : I) : Submodule.IsSummand (E_sub i) := (hdesc i).choose
    have hE_map_sub (i : I) : Submodule.finsuppMap (algebraMap R S) (E_sub i) = FS i :=
      congrArg Subtype.val (hdesc i).choose_spec
    let E_filt : Submodule.PosetFiltration R (Is →₀ R) I :=
      { toFun := E_sub
        exists_bot := let ⟨i₀, hi₀⟩ := FS.exists_bot; ⟨i₀, by
          dsimp [E_sub]; rw [show FS i₀ = ⊥ from hi₀]
          exact grassmannianDescentSubmodule_bot_of_injective hφ.injective⟩
        exists_top := let ⟨i_top, hi_top⟩ := FS.exists_top; ⟨i_top, by
          dsimp [E_sub]; rw [show FS i_top = ⊤ from hi_top, grassmannianDescentSubmodule_top]⟩
        mono' := fun _ _ hij ↦ grassmannianDescentSubmodule_mono φ (FS.mono hij) }
    have hE_filt_eq (k₀ : I) : E_filt k₀ = E_sub k₀ := rfl
    have hStepDescend {j i : I} (hji : j ⋖ i) :
        ∃ C : _root_.Submodule R (Is →₀ R), Module.Projective R ↥C ∧
          Nonempty (↥C ≃ₗ[R] ↥(E_filt i) ⧸ (E_filt j).comap (E_filt i).subtype) ∧
          Nonempty (S ⊗[R] ↥C ≃ₗ[S] ↥(FS i) ⧸ (FS j).comap (FS i).subtype) := by
      obtain ⟨_, ⟨C, _, hsup, hdisj, hC_proj⟩⟩ :=
        Submodule.exists_compl_of_le_of_isSummand (E_filt.mono hji.le) (hE_sum j) (hE_sum i)
      have hC_sum := isSummand_right_of_sup_disjoint hsup hdisj (hE_sum i)
      obtain ⟨hsup_S, hdisj_S⟩ :=
        Submodule.finsuppMap_sup_disjoint (algebraMap R S) (hE_sum i) hsup hdisj
      rw [hE_filt_eq j, hE_map_sub j] at hsup_S hdisj_S; rw [hE_map_sub i] at hsup_S
      exact ⟨C, hC_proj, ⟨supDisjointQuotEquiv hsup hdisj⟩,
        ⟨(Submodule.isBaseChange_finsuppMapRangeLinear (S := S) hC_sum).equiv.trans
          (supDisjointQuotEquiv hsup_S hdisj_S)⟩⟩
    let E : Module.IFlag R (Is →₀ R) I := Module.IFlag.mkOfProjective E_filt hE_sum
      (fun _ i hji ↦ by
        obtain ⟨C, _, ⟨eCE⟩, ⟨eCS⟩⟩ := hStepDescend hji; have _ := FS.step_finite hji
        have _ : Module.Finite S (S ⊗[R] ↥C) := Module.Finite.equiv eCS.symm
        have _ := finite_of_faithfullyFlat_tensorProduct (A := R) (B := S) (M := ↥C)
        exact Module.Finite.equiv eCE)
      (fun j i hji 𝔭 ↦ by
        obtain ⟨C, _, ⟨eCE⟩, ⟨eCS⟩⟩ := hStepDescend hji
        obtain ⟨𝔮, rfl⟩ : ∃ 𝔮 : PrimeSpectrum S, 𝔮.comap (algebraMap R S) = 𝔭 :=
          PrimeSpectrum.comap_surjective_of_faithfullyFlat 𝔭
        change Module.rankAtStalk (↥(E_filt i) ⧸ (E_filt j).comap (E_filt i).subtype)
          (𝔮.comap (algebraMap R S)) = 1
        rw [congrFun (Module.rankAtStalk_eq_of_equiv eCE.symm) _,
          ← Module.Projective.rankAtStalk_baseChange_eq (R := R) (S := S) (M := ↥C) 𝔮,
          congrFun (Module.rankAtStalk_eq_of_equiv eCS) 𝔮]; exact FS.step_rankAtStalk hji 𝔮)
      (fun i hi ↦ by
        let J := { j : I // j < i }
        let extS := _root_.ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
        let D : J ⥤ _root_.ModuleCat.{u} R :=
          { obj := fun j ↦ _root_.ModuleCat.of R ↥(E_filt j.1)
            map := fun f ↦
              _root_.ModuleCat.ofHom (_root_.Submodule.inclusion (E_filt.mono (leOfHom f)))
            map_id := fun _ ↦ _root_.ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
            map_comp := fun _ _ ↦ _root_.ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
        let η_R : D ⟶ (Functor.const J).obj (_root_.ModuleCat.of R (Is →₀ R)) :=
          { app := fun j ↦ _root_.ModuleCat.ofHom (E_filt j.1).subtype
            naturality := fun _ _ _ ↦ _root_.ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
        let c_R := CategoryTheory.Limits.nestedSubmoduleCocone D η_R
        have hc_S1 : IsColimit (extS.mapCocone c_R) := CategoryTheory.Adjunction.isColimitMapCocone
          (_root_.ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
          (CategoryTheory.Limits.isColimitNestedSubmoduleCocone D η_R fun _ ↦ Subtype.val_injective)
        have hext_nat {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
            (g : X →ₗ[R] Y) : extS.map (_root_.ModuleCat.ofHom g) ≫
              (_root_.ModuleCat.extendScalarsAlgebraMapIso (_root_.ModuleCat.of R Y)).hom =
            (_root_.ModuleCat.extendScalarsAlgebraMapIso (_root_.ModuleCat.of R X)).hom ≫
              _root_.ModuleCat.ofHom (g.baseChange S) := by
          rw [← Iso.inv_comp_eq, ← Category.assoc]
          refine _root_.ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
          induction z using TensorProduct.inductionOn with
          | tmul s x =>
            dsimp only [extS]; rw [_root_.ModuleCat.hom_ofHom, LinearMap.baseChange_tmul,
              _root_.ModuleCat.hom_comp, LinearMap.comp_apply, _root_.ModuleCat.hom_comp,
              LinearMap.comp_apply, _root_.ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
            exact (congrArg (fun u ↦ (_root_.ModuleCat.extendScalarsAlgebraMapIso (S := S)
              (_root_.ModuleCat.of R Y)).hom u) (_root_.ModuleCat.ExtendScalars.map_tmul
                (algebraMap R S) (_root_.ModuleCat.ofHom g) s x)).trans
              (_root_.ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := S)
                (_root_.ModuleCat.of R Y) s _)
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        let eExtF := _root_.ModuleCat.extendScalarsAlgebraMapIso (S := S)
          (_root_.ModuleCat.of R (Is →₀ R)); let N_T := S ⊗[R] (Is →₀ R)
        let η_S : (D ⋙ extS) ⟶ (Functor.const J).obj (_root_.ModuleCat.of S N_T) :=
          { app := fun j ↦ extS.map (η_R.app j) ≫ eExtF.hom
            naturality := fun _ _ f ↦ by
              dsimp; rw [← Category.assoc, ← extS.map_comp, η_R.naturality f]; simp }
        have hη_S_inj (j : J) : Function.Injective (η_S.app j) := fun u v huv ↦ by
          obtain ⟨_, hCompl⟩ := hE_sum j.1; let eJ := _root_.ModuleCat.extendScalarsAlgebraMapIso
            (S := S) (_root_.ModuleCat.of R ↥(E_filt j.1))
          have huv1 : (E_filt j.1).subtype.baseChange S (eJ.hom u) =
              (E_filt j.1).subtype.baseChange S (eJ.hom v) := by
            rw [show η_S.app j = _ from hext_nat (E_filt j.1).subtype,
              _root_.ModuleCat.comp_apply, _root_.ModuleCat.comp_apply] at huv; exact huv
          have hinv (w : (D ⋙ extS).obj j) : eJ.inv (eJ.hom w) = w :=
            ConcreteCategory.congr_hom eJ.hom_inv_id w
          exact (hinv u).symm.trans ((congrArg eJ.inv
            (Submodule.baseChange_subtype_injective_of_isCompl S hCompl huv1)).trans (hinv v))
        let c_S := CategoryTheory.Limits.nestedSubmoduleCocone (D ⋙ extS) η_S
        let hc_S2 := CategoryTheory.Limits.isColimitNestedSubmoduleCocone (D ⋙ extS) η_S hη_S_inj
        let S_sum : _root_.Submodule S N_T :=
          ⨆ j : J, LinearMap.range ((η_S.app j).hom : (D ⋙ extS).obj j →ₗ[S] N_T)
        let S_lt : _root_.Submodule R (Is →₀ R) :=
          ⨆ j : J, LinearMap.range ((η_R.app j).hom : D.obj j →ₗ[R] (Is →₀ R))
        let a_hom : c_R.pt ⟶ _root_.ModuleCat.of R (Is →₀ R) := _root_.ModuleCat.ofHom S_lt.subtype
        let a_S : c_S.pt ⟶ _root_.ModuleCat.of S N_T := _root_.ModuleCat.ofHom S_sum.subtype
        let isoColim : (extS.mapCocone c_R).pt ≅ c_S.pt := hc_S1.coconePointUniqueUpToIso hc_S2
        have hfac_a : extS.map a_hom ≫ eExtF.hom = isoColim.hom ≫ a_S :=
          (hc_S1.uniq { pt := _root_.ModuleCat.of S N_T, ι := η_S } _ fun j ↦ by
            dsimp [η_S]; rw [← Category.assoc, ← extS.map_comp]; rfl).trans
            (hc_S1.uniq { pt := _root_.ModuleCat.of S N_T, ι := η_S } _ fun j ↦ by
              rw [← Category.assoc, hc_S1.comp_coconePointUniqueUpToIso_hom hc_S2 j]
              exact _root_.ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)).symm
        have hrange_sub (N_sub : _root_.Submodule R (Is →₀ R)) :
            LinearMap.range ((extS.map (_root_.ModuleCat.ofHom N_sub.subtype) ≫ eExtF.hom).hom :
              _ →ₗ[S] N_T) = N_sub.baseChange S := by
          let eIso := _root_.ModuleCat.extendScalarsAlgebraMapIso (S := S)
            (_root_.ModuleCat.of R ↥N_sub)
          have hbij := (Iso.toEquiv ((forget (_root_.ModuleCat S)).mapIso eIso)).bijective
          rw [hext_nat N_sub.subtype]; change LinearMap.range
            (N_sub.subtype.baseChange S ∘ₗ eIso.hom.hom) = N_sub.baseChange S
          rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hbij.2),
            Submodule.range_baseChange_subtype]
        have hrange_a : S_lt.baseChange S = S_sum := by
          have hbij := (Iso.toEquiv ((forget (_root_.ModuleCat S)).mapIso isoColim)).bijective
          have h2 : LinearMap.range (isoColim.hom ≫ a_S).hom = S_sum := by
            rw [_root_.ModuleCat.hom_comp,
              LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hbij.2)]
            exact _root_.Submodule.range_subtype S_sum
          exact (hrange_sub S_lt).symm.trans
            ((congrArg (fun f ↦ LinearMap.range f.hom) hfac_a).trans h2)
        have hmap_sum : (S_sum.map (Finsupp.baseChangeEquiv R S Is).toLinearMap) = FS i := by
          dsimp [S_sum]; rw [_root_.Submodule.map_iSup]
          have hpiece (j : J) : (LinearMap.range ((η_S.app j).hom : _ →ₗ[S] N_T)).map
              (Finsupp.baseChangeEquiv R S Is).toLinearMap = FS j.1 := by
            rw [hrange_sub (E_filt j.1), ← Submodule.finsuppMap_algebraMap, hE_filt_eq, hE_map_sub]
          simp_rw [hpiece]; simpa [Submodule.PosetFiltration.ltSup_def, iSup_subtype'] using
            FS.ltSup_eq_of_isUpperLimit hi
        have hF1 : Submodule.finsuppMap (algebraMap R S) S_lt =
            Submodule.finsuppMap (algebraMap R S) (E_filt i) := by
          rw [Submodule.finsuppMap_algebraMap, hrange_a, hmap_sum, hE_filt_eq, ← hE_map_sub i]
        rw [Submodule.finsuppMap_algebraMap, Submodule.finsuppMap_algebraMap] at hF1
        rw [Submodule.PosetFiltration.ltSup_def, iSup_subtype', show (⨆ j : J, E_filt j.1) = S_lt
          from iSup_congr fun j ↦ (_root_.Submodule.range_subtype (E_filt j.1)).symm]
        exact _root_.Submodule.baseChange_injective (A := S)
          (_root_.Submodule.map_injective_of_injective (Finsupp.baseChangeEquiv R S Is).injective
            hF1))
    exact ⟨E, Module.IFlag.ext fun i ↦ hE_map_sub i⟩

/-- **Main Theorem (Section 6)**: for any commutative ring $k$ and nonempty well-ordered set $I$,
the full flag $k$-functor $\mathrm{Fl}_I$ is an fppf sheaf. -/
theorem isFppfSheaf_flagFunctor (k : Type u) [CommRing k] (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] : IsFppfSheaf (flagFunctor k I) :=
  isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mpr
    ⟨satisfiesFP1_flagFunctor k I, satisfiesFP2_flagFunctor k I⟩

end FlagFunctorSheaf
end AlgebraicGeometry
end Papers.arxiv_2112_00327
end
