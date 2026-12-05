module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_00327.Background.Descent
public import Papers.arxiv_2112_00327.Background.Sheaves
public import Papers.arxiv_2112_00327.Filtration.Basic

import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The Grassmannian $k$-Functor and its fppf Sheaf Property

This module formalizes under standard Lean axioms the Grassmannian $k$-functor $\mathrm{Gr}_I$
for an arbitrary index set $I$ and proves directly that $\mathrm{Gr}_I$ is an fppf sheaf, from
Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`,
Section 3).

## Main declarations

- **Ring-level scalar extension on $R^{\oplus I}$ (`Finsupp`, `Submodule`)**: `Finsupp.piEquiv`,
  `Submodule.piRing`, `Submodule.finsuppMap`, `Submodule.finsuppMap_eq_span_image`,
  `Submodule.finsuppMap_directSum`, `Submodule.isAdapted_finsuppMapRange`.
- **The Grassmannian $k$-functor and its fppf sheaf theorem (`AlgebraicGeometry`)**:
  `AlgebraicGeometry.grassmannianProjectiveQuotientEquiv`, `AlgebraicGeometry.grassmannianFunctor`,
  `AlgebraicGeometry.grassmannianFunctor_map_directSum`,
  `AlgebraicGeometry.grassmannianFunctor_map_coe_eq_span_image`,
  `AlgebraicGeometry.grassmannianFunctor_map_coe_of_surjective`,
  `AlgebraicGeometry.isAdapted_grassmannianMapRange`,
  `AlgebraicGeometry.satisfiesFP1_grassmannianFunctor`,
  `AlgebraicGeometry.isSummand_and_map_grassmannianDescentSubmodule`,
  `AlgebraicGeometry.satisfiesFP2_grassmannianFunctor`,
  `AlgebraicGeometry.isFppfSheaf_grassmannianFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped _root_.TensorProduct

/-! ### 1. Universe-Polymorphic Scalar Extension of Submodules of $R^{\oplus I}$ -/

section RingLevelFinsuppSubmodules
namespace Finsupp

theorem sum_apply_eq {α I A : Type*} [AddCommMonoid A] (s : Finset α) (g : α → (I →₀ A)) (i : I) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum ({ toFun := fun f : I →₀ A ↦ f i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    (I →₀ A) →+ A) g s

/-- Canonical $(\prod_{j : \mathrm{Fin}\,n} R_j)$-linear isomorphism between
$(I \to_0 \prod_j R_j)$ and $\prod_j (I \to_0 R_j)$. -/
noncomputable def piEquiv {n : ℕ} (R : Fin n → Type*) [∀ j, Semiring (R j)] (I : Type*) :
    (I →₀ ∀ j : Fin n, R j) ≃ₗ[∀ j : Fin n, R j] ∀ j : Fin n, I →₀ R j where
  toFun x j := _root_.Finsupp.mapRange (fun r ↦ r j) rfl x
  invFun y := ∑ j : Fin n, _root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) (y j)
  map_add' _ _ := funext fun _ ↦ _root_.Finsupp.ext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ _root_.Finsupp.ext fun _ ↦ rfl
  left_inv _ := _root_.Finsupp.ext fun _ ↦ funext fun _ ↦ by
    rw [sum_apply_eq, Finset.sum_apply]; simp [_root_.Finsupp.mapRange_apply]
  right_inv y := funext fun l ↦ _root_.Finsupp.ext fun i ↦ by
    change (∑ j : Fin n, _root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) (y j)) i l = y l i
    rw [sum_apply_eq, Finset.sum_apply]; simp [_root_.Finsupp.mapRange_apply]

@[simp, grind =] theorem piEquiv_apply {n : ℕ} (R : Fin n → Type*) [∀ j, Semiring (R j)]
    (I : Type*) (x : I →₀ ∀ j : Fin n, R j) (j : Fin n) :
    piEquiv R I x j = _root_.Finsupp.mapRange (fun r ↦ r j) rfl x := rfl
@[simp, grind =] theorem piEquiv_apply_apply {n : ℕ} (R : Fin n → Type*) [∀ j, Semiring (R j)]
    (I : Type*) (x : I →₀ ∀ j : Fin n, R j) (j : Fin n) (i : I) :
    piEquiv R I x j i = x i j := rfl
end Finsupp

namespace Submodule
open _root_.Submodule

/-- Product $(\prod_j R_j)$-submodule $N_1 \times \dots \times N_n \subseteq \prod_j M_j$. -/
def piRing {n : ℕ} {R : Fin n → Type*} [∀ j, Semiring (R j)] {M : Fin n → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module (R j) (M j)]
    (N : ∀ j : Fin n, _root_.Submodule (R j) (M j)) :
    _root_.Submodule (∀ j : Fin n, R j) (∀ j : Fin n, M j) where
  carrier := { x | ∀ j : Fin n, x j ∈ N j }
  zero_mem' j := (N j).zero_mem; add_mem' hx hy j := (N j).add_mem (hx j) (hy j)
  smul_mem' r _ hx j := (N j).smul_mem (r j) (hx j)

@[simp, grind =] theorem mem_piRing_iff {n : ℕ} {R : Fin n → Type*} [∀ j, Semiring (R j)]
    {M : Fin n → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module (R j) (M j)]
    {N : ∀ j : Fin n, _root_.Submodule (R j) (M j)} {x : ∀ j : Fin n, M j} :
    x ∈ piRing N ↔ ∀ j : Fin n, x j ∈ N j := Iff.rfl

theorem isCompl_piRing {n : ℕ} {R : Fin n → Type*} [∀ j, Semiring (R j)] {M : Fin n → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module (R j) (M j)]
    {N N' : ∀ j : Fin n, _root_.Submodule (R j) (M j)}
    (h : ∀ j : Fin n, _root_.IsCompl (N j) (N' j)) : _root_.IsCompl (piRing N) (piRing N') := by
  refine ⟨disjoint_def.mpr fun x hx₁ hx₂ ↦ funext fun j ↦ (h j).disjoint.le_bot ⟨hx₁ j, hx₂ j⟩,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  choose a ha b hb hab using fun j ↦
    mem_sup.mp (show x j ∈ N j ⊔ N' j by rw [(h j).sup_eq_top]; trivial)
  exact (funext hab : a + b = x) ▸ add_mem_sup ha hb

theorem IsSummand.piRing {n : ℕ} {R : Fin n → Type*} [∀ j, Semiring (R j)] {M : Fin n → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module (R j) (M j)]
    {N : ∀ j : Fin n, _root_.Submodule (R j) (M j)} (hN : ∀ j : Fin n, IsSummand (N j)) :
    IsSummand (Submodule.piRing N) := by
  choose N' hN' using hN; exact ⟨Submodule.piRing N', isCompl_piRing hN'⟩

theorem isCompl_comap_equiv {R₁ M₁ M₂ : Type*} [Semiring R₁] [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R₁ M₁] [Module R₁ M₂] (e : M₁ ≃ₗ[R₁] M₂) {A B : _root_.Submodule R₁ M₂}
    (h : _root_.IsCompl A B) : _root_.IsCompl (A.comap e.toLinearMap) (B.comap e.toLinearMap) := by
  refine ⟨disjoint_def.mpr fun x hxA hxB ↦ e.injective <|
      (h.disjoint.le_bot ⟨hxA, hxB⟩).trans (map_zero e).symm,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp (show e x ∈ A ⊔ B by rw [h.sup_eq_top]; trivial)
  exact (show e.symm a + e.symm b = x by rw [← map_add, hab, e.symm_apply_apply]) ▸
    add_mem_sup (by simpa using ha) (by simpa using hb)

section FinsuppPushforward
variable {R S T I : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Scalar extension of $N \subseteq R^{\oplus I}$ along $\varphi : R \to S$. -/
noncomputable def finsuppMap (φ : R →+* S) (N : _root_.Submodule R (I →₀ R)) :
    _root_.Submodule S (I →₀ S) :=
  let _ : Algebra R S := φ.toAlgebra; (N.baseChange S).map (Finsupp.baseChangeEquiv R S I).1

theorem finsuppMap_def (φ : R →+* S) (N : _root_.Submodule R (I →₀ R)) : finsuppMap φ N =
    (let _ : Algebra R S := φ.toAlgebra
     (N.baseChange S).map (Finsupp.baseChangeEquiv R S I).toLinearMap) := rfl

/-- `finsuppMap φ N` coincides with the $S$-submodule generated by $\varphi^I(N)$. -/
theorem finsuppMap_eq_span_image (φ : R →+* S) (N : _root_.Submodule R (I →₀ R)) :
    finsuppMap φ N =
      _root_.Submodule.span S (_root_.Finsupp.mapRange φ (map_zero φ) '' (N : Set (I →₀ R))) := by
  algebraize [φ]; exact Finsupp.map_baseChange_eq_span_image N

theorem finsuppMap_algebraMap [Algebra R S] (N : _root_.Submodule R (I →₀ R)) :
    finsuppMap (algebraMap R S) N =
      (N.baseChange S).map (Finsupp.baseChangeEquiv R S I).toLinearMap :=
  (finsuppMap_eq_span_image (algebraMap R S) N).trans (Finsupp.map_baseChange_eq_span_image N).symm

theorem mapRange_mem_finsuppMap (φ : R →+* S) {N : _root_.Submodule R (I →₀ R)} {x : I →₀ R}
    (hx : x ∈ N) : _root_.Finsupp.mapRange φ (map_zero φ) x ∈ finsuppMap φ N := by
  rw [finsuppMap_eq_span_image]; exact subset_span ⟨x, hx, rfl⟩

@[simp] theorem finsuppMap_bot (φ : R →+* S) :
    finsuppMap φ (⊥ : _root_.Submodule R (I →₀ R)) = ⊥ := by rw [finsuppMap_eq_span_image]; simp
@[simp] theorem finsuppMap_top (φ : R →+* S) :
    finsuppMap φ (⊤ : _root_.Submodule R (I →₀ R)) = ⊤ := by
  algebraize [φ]; change finsuppMap (algebraMap R S) ⊤ = ⊤
  rw [finsuppMap_algebraMap, baseChange_top, ← LinearMap.range_eq_map]; exact LinearEquiv.range _
theorem finsuppMap_mono (φ : R →+* S) {N₁ N₂ : _root_.Submodule R (I →₀ R)} (h : N₁ ≤ N₂) :
    finsuppMap φ N₁ ≤ finsuppMap φ N₂ := by
  rw [finsuppMap_eq_span_image, finsuppMap_eq_span_image]; exact span_mono (Set.image_mono h)
@[simp] theorem finsuppMap_id (N : _root_.Submodule R (I →₀ R)) :
    finsuppMap (RingHom.id R) N = N := by
  rw [finsuppMap_eq_span_image, show _root_.Finsupp.mapRange (RingHom.id R) (map_zero _) ''
    (N : Set (I →₀ R)) = N by ext x; simp [_root_.Finsupp.mapRange_id], span_eq]

theorem finsuppMap_comp (φ : R →+* S) (ψ : S →+* T) (N : _root_.Submodule R (I →₀ R)) :
    finsuppMap (ψ.comp φ) N = finsuppMap ψ (finsuppMap φ N) := by
  rw [finsuppMap_eq_span_image, finsuppMap_eq_span_image, finsuppMap_eq_span_image,
    show _root_.Finsupp.mapRange (ψ.comp φ) (map_zero _) '' (N : Set (I →₀ R)) =
      _root_.Finsupp.mapRange ψ (map_zero ψ) ''
        (_root_.Finsupp.mapRange φ (map_zero φ) '' (N : Set (I →₀ R))) by
      ext z; simp only [Set.mem_image, exists_exists_and_eq_and]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ by rw [← h]; ext; rfl, fun h ↦ by rw [← h]; ext; rfl⟩]
  refine le_antisymm (span_mono (Set.image_mono subset_span)) (span_le.mpr ?_)
  rintro _ ⟨y, hy, rfl⟩
  refine span_induction (fun u hu ↦ subset_span (Set.mem_image_of_mem _ hu)) (by simp)
    (fun u v _ _ hu hv ↦ (show _root_.Finsupp.mapRange ψ (map_zero ψ) (u + v) =
      _root_.Finsupp.mapRange ψ (map_zero ψ) u + _root_.Finsupp.mapRange ψ (map_zero ψ) v
      by ext; simp) ▸ add_mem hu hv)
    (fun s u _ hu ↦ (show _root_.Finsupp.mapRange ψ (map_zero ψ) (s • u) =
      ψ s • _root_.Finsupp.mapRange ψ (map_zero ψ) u by ext; simp) ▸ smul_mem _ (ψ s) hu) hy

theorem isCompl_finsuppMap (φ : R →+* S) {N N' : _root_.Submodule R (I →₀ R)}
    (h : _root_.IsCompl N N') : _root_.IsCompl (finsuppMap φ N) (finsuppMap φ N') := by
  algebraize [φ]
  change _root_.IsCompl (finsuppMap (algebraMap R S) N) (finsuppMap (algebraMap R S) N')
  rw [finsuppMap_algebraMap, finsuppMap_algebraMap]
  exact (_root_.Submodule.orderIsoMapComap (Finsupp.baseChangeEquiv R S I)).isCompl_iff.mp
    (IsCompl.baseChange S h)

theorem IsSummand.finsuppMap (φ : R →+* S) {N : _root_.Submodule R (I →₀ R)} (hN : IsSummand N) :
    IsSummand (Submodule.finsuppMap φ N) :=
  let ⟨N', hNN'⟩ := hN; ⟨Submodule.finsuppMap φ N', isCompl_finsuppMap φ hNN'⟩

theorem range_baseChange_subtype {A M : Type*} [CommRing A] [AddCommGroup M] [Module R M]
    [Algebra R A] (K : _root_.Submodule R M) :
    LinearMap.range (K.subtype.baseChange A) = K.baseChange A := by
  rw [baseChange_eq_span]
  refine le_antisymm ?_ (span_le.mpr fun _ ⟨x, hx, hzx⟩ ↦ hzx ▸ ⟨1 ⊗ₜ[R] ⟨x, hx⟩, rfl⟩)
  rintro _ ⟨w, rfl⟩; induction w using TensorProduct.inductionOn with
  | tmul a k =>
    simpa [TensorProduct.smul_tmul'] using
      smul_mem _ a (subset_span (R := A) (Set.mem_image_of_mem (TensorProduct.mk R A M 1) k.2))
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

private theorem finsuppMap_directSum_of_injective [Algebra R S] {J X : Type*} [AddCommGroup X]
    [Module R X] {N : _root_.Submodule R (I →₀ R)} (ιR : X →ₗ[R] I →₀ R)
    (hinjR : Function.Injective ιR) (hrange : LinearMap.range ιR = N)
    (hr_bc : LinearMap.range (ιR.baseChange S) = N.baseChange S)
    (hinjS : Function.Injective (ιR.baseChange S)) (M : J → _root_.Submodule R (I →₀ R))
    (hsup : (⨆ j : J, M j) = N) (hind : _root_.iSupIndep M) :
    (⨆ j : J, finsuppMap (algebraMap R S) (M j)) = finsuppMap (algebraMap R S) N ∧
      _root_.iSupIndep (fun j : J ↦ finsuppMap (algebraMap R S) (M j)) := by
  classical
  have hle : ∀ j : J, M j ≤ N := fun j ↦ hsup ▸ le_iSup M j
  let M' : J → _root_.Submodule R X := fun j ↦ (M j).comap ιR
  have hM'_sup : (⨆ j : J, M' j) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmap : (⨆ j : J, M' j).map ιR = ⨆ j : J, M j := by
      rw [_root_.Submodule.map_iSup]
      exact iSup_congr fun j ↦ map_comap_eq_self (hrange.symm ▸ hle j)
    obtain ⟨y, hy, hyx⟩ :=
      hmap ▸ (hsup.symm ▸ hrange ▸ LinearMap.mem_range_self ιR x : ιR x ∈ ⨆ j, M j)
    exact hinjR hyx ▸ hy
  have hM'_ind : _root_.iSupIndep M' := by
    rw [_root_.iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind ⊢
    exact fun s v hv hsum j hj ↦ hinjR <| by
      rw [map_zero]
      exact hind s (fun l ↦ ιR (v l)) (fun l hl ↦ hv l hl) (by rw [← map_sum, hsum, map_zero]) j hj
  have hInt : DirectSum.IsInternal (fun j : J ↦ (M' j).baseChange S) :=
    DirectSum.IsInternal.baseChange S
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hM'_ind hM'_sup)
  let Φ := Finsupp.baseChangeEquiv R S I; let ι := Φ.toLinearMap ∘ₗ ιR.baseChange S
  have hι_inj : Function.Injective ι := Φ.injective.comp hinjS
  have hmap_piece (j : J) : ((M' j).baseChange S).map ι =
      finsuppMap (algebraMap R S) (M j) := by
    have hsub : ((M' j).baseChange S).map (ιR.baseChange S) = (M j).baseChange S := by
      rw [baseChange_eq_span, baseChange_eq_span, map_span]
      refine congrArg (_root_.Submodule.span S) (Set.ext fun z ↦ ?_)
      simp only [Set.mem_image, SetLike.mem_coe, mem_map, TensorProduct.mk_apply]
      refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨ιR y, hy, hz⟩, fun ⟨x, hx, hz⟩ ↦ ?_⟩
      obtain ⟨y, rfl⟩ : x ∈ LinearMap.range ιR := hrange.symm ▸ hle j hx
      exact ⟨1 ⊗ₜ[R] y, ⟨y, hx, rfl⟩, hz⟩
    dsimp [ι]; rw [_root_.Submodule.map_comp, hsub, finsuppMap_algebraMap]
  have hmap_top : (⊤ : _root_.Submodule S (S ⊗[R] X)).map ι = finsuppMap (algebraMap R S) N := by
    dsimp [ι]; rw [_root_.Submodule.map_comp, ← LinearMap.range_eq_map, hr_bc,
      finsuppMap_algebraMap]
  refine ⟨?_, ?_⟩
  · rw [← hmap_top, ← hInt.submodule_iSup_eq_top, _root_.Submodule.map_iSup]
    exact iSup_congr fun j ↦ (hmap_piece j).symm
  · have hind_S := hInt.submodule_iSupIndep
    rw [_root_.iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind_S ⊢; intro s v hv hsum j hj
    choose u hu using fun l : J ↦
      if hl : l ∈ s then
        let ⟨u, hu, huv⟩ := (hmap_piece l).symm ▸ hv l hl
        (⟨u, fun _ ↦ ⟨hu, huv⟩⟩ : ∃ u : S ⊗[R] X, l ∈ s → u ∈ (M' l).baseChange S ∧ ι u = v l)
      else ⟨0, fun h ↦ (hl h).elim⟩
    have hsum_u : ∑ l ∈ s, u l = 0 := hι_inj <| by
      rw [map_sum, map_zero, ← hsum]; exact Finset.sum_congr rfl fun l hl ↦ (hu l hl).2
    rw [← (hu j hj).2, hind_S s u (fun l hl ↦ (hu l hl).1) hsum_u j hj, map_zero]

/-- Scalar extension along $\varphi : R \to S$ preserves internal direct sum decompositions of any
direct summand $N \subseteq R^{\oplus I}$. -/
theorem finsuppMap_directSum {J : Type*} (φ : R →+* S) {N : _root_.Submodule R (I →₀ R)}
    (hN : IsSummand N) (M : J → _root_.Submodule R (I →₀ R))
    (hsup : (⨆ j : J, M j) = N) (hind : _root_.iSupIndep M) :
    (⨆ j : J, finsuppMap φ (M j)) = finsuppMap φ N ∧
      _root_.iSupIndep (fun j : J ↦ finsuppMap φ (M j)) := by
  algebraize [φ]; obtain ⟨_, hCompl⟩ := hN
  exact finsuppMap_directSum_of_injective N.subtype Subtype.val_injective
    (_root_.Submodule.range_subtype N) (range_baseChange_subtype N)
    (Submodule.baseChange_subtype_injective_of_isCompl S hCompl) M hsup hind

/-- Binary internal direct sum specialization of `Submodule.finsuppMap_directSum`. -/
theorem finsuppMap_sup_disjoint (φ : R →+* S) {N M₁ M₂ : _root_.Submodule R (I →₀ R)}
    (hN : IsSummand N) (hsup : M₁ ⊔ M₂ = N) (hdisj : Disjoint M₁ M₂) :
    finsuppMap φ M₁ ⊔ finsuppMap φ M₂ = finsuppMap φ N ∧
      Disjoint (finsuppMap φ M₁) (finsuppMap φ M₂) := by
  let fam (b : Bool) : _root_.Submodule R (I →₀ R) := cond b M₁ M₂
  have hneR (b : Bool) : (⨆ (j) (_ : j ≠ b), fam j) = fam (!b) :=
    le_antisymm (iSup₂_le fun j hj ↦ by cases j <;> cases b <;> first | exact (hj rfl).elim | rfl)
      (le_iSup₂_of_le (!b) (by cases b <;> decide) le_rfl)
  have hneS : (⨆ (j : Bool) (_ : j ≠ true), finsuppMap φ (fam j)) = finsuppMap φ M₂ :=
    le_antisymm (iSup₂_le fun j hj ↦ Bool.casesOn j (fun _ ↦ le_rfl) (fun h ↦ (h rfl).elim) hj)
      (le_iSup₂_of_le false (by decide) le_rfl)
  have hfam_ind : _root_.iSupIndep fam := iSupIndep_def.mpr fun
    | false => by rw [hneR false]; exact hdisj.symm
    | true => by rw [hneR true]; exact hdisj
  obtain ⟨hsup', hind'⟩ := finsuppMap_directSum φ hN fam (by rwa [iSup_bool_eq]) hfam_ind
  exact ⟨by simpa [fam, iSup_bool_eq] using hsup',
    by simpa [fam, hneS] using iSupIndep_def.mp hind' true⟩

/-- If $\varphi : R \to S$ is surjective, the carrier of `finsuppMap φ N` is $\varphi^I(N)$. -/
theorem coe_finsuppMap_of_surjective {φ : R →+* S} (hφ : Function.Surjective φ)
    (N : _root_.Submodule R (I →₀ R)) :
    (finsuppMap φ N : Set (I →₀ S)) =
      _root_.Finsupp.mapRange φ (map_zero φ) '' (N : Set (I →₀ R)) := by
  let Q : _root_.Submodule S (I →₀ S) :=
    { carrier := _root_.Finsupp.mapRange φ (map_zero φ) '' (N : Set (I →₀ R))
      zero_mem' := ⟨0, N.zero_mem, _root_.Finsupp.mapRange_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, N.add_mem hx hy, by ext; simp⟩
      smul_mem' := by
        rintro s _ ⟨x, hx, rfl⟩; obtain ⟨r, rfl⟩ := hφ s
        exact ⟨r • x, N.smul_mem r hx, by ext; simp⟩ }
  exact congrArg SetLike.coe ((finsuppMap_eq_span_image φ N).trans (span_eq Q))

/-- Coordinatewise restriction $\varphi^I : N \to \mathrm{finsuppMap}\,\varphi\,N$. -/
noncomputable def finsuppMapRange (φ : R →+* S) (N : _root_.Submodule R (I →₀ R)) (x : ↥N) :
    ↥(finsuppMap φ N) := ⟨_root_.Finsupp.mapRange φ (map_zero φ) x.1, mapRange_mem_finsuppMap φ x.2⟩
@[simp, grind =] theorem coe_finsuppMapRange (φ : R →+* S) (N : _root_.Submodule R (I →₀ R))
    (x : ↥N) : (finsuppMapRange φ N x : I →₀ S) = _root_.Finsupp.mapRange φ (map_zero φ) x.1 := rfl

/-- `R`-linear form of `finsuppMapRange (algebraMap R S) N` for an `R`-algebra `S`. -/
noncomputable def finsuppMapRangeLinear [Algebra R S] (N : _root_.Submodule R (I →₀ R)) :
    ↥N →ₗ[R] ↥(finsuppMap (algebraMap R S) N) where
  toFun := finsuppMapRange (algebraMap R S) N
  map_add' _ _ := Subtype.ext <| _root_.Finsupp.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| _root_.Finsupp.ext fun _ ↦ by simp [Algebra.smul_def]
@[simp, grind =] theorem coe_finsuppMapRangeLinear [Algebra R S]
    (N : _root_.Submodule R (I →₀ R)) (x : ↥N) :
    (finsuppMapRangeLinear (S := S) N x : I →₀ S) =
      _root_.Finsupp.mapRange (algebraMap R S) (map_zero _) x.1 := rfl

/-- On a summand $N \subseteq R^{\oplus I}$, `finsuppMapRangeLinear N` is an $S$-base change. -/
theorem isBaseChange_finsuppMapRangeLinear [Algebra R S] {N : _root_.Submodule R (I →₀ R)}
    (hN : IsSummand N) : IsBaseChange S (finsuppMapRangeLinear (S := S) N) := by
  rw [IsBaseChange.iff_liftBaseChange_bijective]; obtain ⟨N', hCompl⟩ := hN
  let M_S := finsuppMap (algebraMap R S) N; let Φ := Finsupp.baseChangeEquiv R S I
  have hcomp : M_S.subtype ∘ₗ (finsuppMapRangeLinear (S := S) N).liftBaseChange S =
      Φ.toLinearMap ∘ₗ N.subtype.baseChange S :=
    TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext fun _ ↦
      LinearMap.ext fun _ ↦ by simp [Φ, Finsupp.baseChangeEquiv_tmul]
  have hinj_rhs := Φ.injective.comp (Submodule.baseChange_subtype_injective_of_isCompl S hCompl)
  refine ⟨fun u v huv ↦ hinj_rhs ((LinearMap.congr_fun hcomp u).symm.trans <|
    (congrArg M_S.subtype huv).trans (LinearMap.congr_fun hcomp v)), fun y ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ : y.1 ∈ (N.baseChange S).map Φ.toLinearMap := by
    rw [← finsuppMap_algebraMap]; exact y.2
  rw [← range_baseChange_subtype] at hz; obtain ⟨w, rfl⟩ := hz
  exact ⟨w, Subtype.ext <| (LinearMap.congr_fun hcomp w).trans hzy⟩

/-- When $N$ is a summand of $R^{\oplus I}$, $\varphi^I : N \to \mathrm{finsuppMap}\,\varphi\,N$
is adapted to $\varphi$. -/
theorem isAdapted_finsuppMapRange (φ : R →+* S) {N : _root_.Submodule R (I →₀ R)}
    (hN : IsSummand N) : RingHom.IsAdapted φ (finsuppMapRange φ N) := by
  algebraize [φ]
  have had := (RingHom.isAdapted_algebraMap_iff (finsuppMapRangeLinear (S := S) N)).mpr
    (isBaseChange_finsuppMapRangeLinear hN)
  rwa [show (⇑(finsuppMapRangeLinear (S := S) N) : ↥N → ↥(finsuppMap φ N)) = finsuppMapRange φ N
    from funext fun _ ↦ Subtype.ext rfl] at had

end FinsuppPushforward
end Submodule
end RingLevelFinsuppSubmodules

/-! ### 2. Definition and Basic Lemmas for the Grassmannian $k$-Functor $\mathrm{Gr}_I$ -/

namespace AlgebraicGeometry
universe u

section GrassmannianDefinition
variable (k : Type u) [CommRing k] (I : Type u)

/-- Equivalence between direct summands $N \subseteq R^{\oplus I}$ and submodules with projective
quotient $R^{\oplus I} / N$. -/
def grassmannianProjectiveQuotientEquiv (R : CommAlgCat.{u} k) :
    { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N } ≃
      { N : _root_.Submodule R (I →₀ R) // Module.Projective R ((I →₀ R) ⧸ N) } where
  toFun N := ⟨N.1, (Submodule.isSummand_iff_projective_quotient N.1).mp N.2⟩
  invFun N := ⟨N.1, (Submodule.isSummand_iff_projective_quotient N.1).mpr N.2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem grassmannianProjectiveQuotientEquiv_coe (R : CommAlgCat.{u} k)
    (N : { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N }) :
    ((grassmannianProjectiveQuotientEquiv k I R N) : _root_.Submodule R (I →₀ R)) = N.1 := rfl

/-- The Grassmannian $k$-functor $\mathrm{Gr}_I : \mathbf{Alg}_k \to \mathbf{Set}$. -/
noncomputable def grassmannianFunctor : KFunctor k where
  obj R := { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N }
  map φ := ↾fun N ↦ ⟨Submodule.finsuppMap φ.hom.toRingHom N.1, N.2.finsuppMap φ.hom.toRingHom⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun N ↦ Subtype.ext (Submodule.finsuppMap_id N.1)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun N ↦
    Subtype.ext (Submodule.finsuppMap_comp φ.hom.toRingHom ψ.hom.toRingHom N.1)

@[grind =] theorem grassmannianFunctor_obj (R : CommAlgCat.{u} k) :
    (grassmannianFunctor k I).obj R =
      { N : _root_.Submodule R (I →₀ R) // Submodule.IsSummand N } := rfl
@[simp, grind =] theorem grassmannianFunctor_map_coe {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) :
    ((grassmannianFunctor k I).map φ N).1 = Submodule.finsuppMap φ.hom.toRingHom N.1 := rfl
theorem grassmannianFunctor_map_coe_eq_map_baseChange {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) : ((grassmannianFunctor k I).map φ N).1 =
      (let _ : Algebra R S := φ.hom.toRingHom.toAlgebra
       (N.1.baseChange S).map (Finsupp.baseChangeEquiv R S I).toLinearMap) := rfl
end GrassmannianDefinition

section GrassmannianLemmas
variable {k : Type u} [CommRing k] {I : Type u}

/-- $\mathrm{Gr}_I(\varphi)$ preserves arbitrary internal direct sums of summands. -/
theorem grassmannianFunctor_map_directSum {J : Type*} {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) (M : J → (grassmannianFunctor k I).obj R)
    (hsup : (⨆ j : J, (M j).1) = N.1) (hind : _root_.iSupIndep (fun j : J ↦ (M j).1)) :
    (⨆ j : J, ((grassmannianFunctor k I).map φ (M j)).1) = ((grassmannianFunctor k I).map φ N).1 ∧
      _root_.iSupIndep (fun j : J ↦ ((grassmannianFunctor k I).map φ (M j)).1) :=
  Submodule.finsuppMap_directSum φ.hom.toRingHom N.2 (fun j ↦ (M j).1) hsup hind

theorem grassmannianFunctor_map_sup_disjoint {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N M₁ M₂ : (grassmannianFunctor k I).obj R)
    (hsup : M₁.1 ⊔ M₂.1 = N.1) (hdisj : Disjoint M₁.1 M₂.1) :
    ((grassmannianFunctor k I).map φ M₁).1 ⊔ ((grassmannianFunctor k I).map φ M₂).1 =
        ((grassmannianFunctor k I).map φ N).1 ∧
      Disjoint (((grassmannianFunctor k I).map φ M₁).1) (((grassmannianFunctor k I).map φ M₂).1) :=
  Submodule.finsuppMap_sup_disjoint φ.hom.toRingHom N.2 hsup hdisj

theorem grassmannianFunctor_map_isCompl {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (M₁ M₂ : (grassmannianFunctor k I).obj R) (h : _root_.IsCompl M₁.1 M₂.1) :
    _root_.IsCompl (((grassmannianFunctor k I).map φ M₁).1)
      (((grassmannianFunctor k I).map φ M₂).1) := Submodule.isCompl_finsuppMap φ.hom.toRingHom h

/-- $\mathrm{Gr}_I(\varphi)(N)$ equals the $S$-submodule generated by $\varphi^I(N)$. -/
theorem grassmannianFunctor_map_coe_eq_span_image {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) : ((grassmannianFunctor k I).map φ N).1 =
      _root_.Submodule.span S (_root_.Finsupp.mapRange φ.hom (map_zero _) '' (N.1 : Set _)) :=
  Submodule.finsuppMap_eq_span_image φ.hom.toRingHom N.1

/-- When $\varphi : R \to S$ is surjective, the carrier of $\mathrm{Gr}_I(\varphi)(N)$ is
$\varphi^I(N)$. -/
theorem grassmannianFunctor_map_coe_of_surjective {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : Function.Surjective φ.hom) (N : (grassmannianFunctor k I).obj R) :
    (((grassmannianFunctor k I).map φ N).1 : Set (I →₀ S)) =
      _root_.Finsupp.mapRange φ.hom (map_zero _) '' (N.1 : Set (I →₀ R)) :=
  Submodule.coe_finsuppMap_of_surjective hφ N.1

theorem mem_grassmannianFunctor_map_iff_of_surjective {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : Function.Surjective φ.hom) (N : (grassmannianFunctor k I).obj R) {y : I →₀ S} :
    y ∈ ((grassmannianFunctor k I).map φ N).1 ↔
      ∃ x ∈ N.1, _root_.Finsupp.mapRange φ.hom (map_zero _) x = y := by
  rw [← SetLike.mem_coe, grassmannianFunctor_map_coe_of_surjective hφ N]; rfl

/-- Coordinatewise restriction $\varphi^I : N \to \mathrm{Gr}_I(\varphi)(N)$. -/
noncomputable def grassmannianMapRange {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) : ↥N.1 → ↥(((grassmannianFunctor k I).map φ N).1) :=
  Submodule.finsuppMapRange φ.hom.toRingHom N.1
@[simp, grind =] theorem coe_grassmannianMapRange {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) (x : ↥N.1) :
    (grassmannianMapRange φ N x : I →₀ S) = _root_.Finsupp.mapRange φ.hom (map_zero _) x.1 := rfl

/-- For any morphism $\varphi : R \to S$ and $N \in \mathrm{Gr}_I(R)$, the restricted map
$\varphi^I : N \to \mathrm{Gr}_I(\varphi)(N)$ is adapted to $\varphi$. -/
theorem isAdapted_grassmannianMapRange {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) :
    RingHom.IsAdapted φ.hom.toRingHom (grassmannianMapRange φ N) :=
  Submodule.isAdapted_finsuppMapRange φ.hom.toRingHom N.2

theorem linearMap_isAdapted_grassmannianMapRange {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : (grassmannianFunctor k I).obj R) :
    let _ : Algebra R S := φ.hom.toRingHom.toAlgebra
    LinearMap.IsAdapted S (Submodule.finsuppMapRangeLinear (S := S) N.1) := by
  algebraize [φ.hom.toRingHom]; exact (LinearMap.isAdapted_iff_isBaseChange S _).mpr
    (Submodule.isBaseChange_finsuppMapRangeLinear N.2)
end GrassmannianLemmas

/-! ### 3. The Grassmannian $\mathrm{Gr}_I$ is an fppf Sheaf -/

section GrassmannianSheaf
variable {k : Type u} [CommRing k] {I : Type u}

variable (k I) in
/-- Finite-product preservation `(FP1)` for $\mathrm{Gr}_I$. -/
theorem satisfiesFP1_grassmannianFunctor : SatisfiesFP1 (grassmannianFunctor k I) := by
  intro n R; let P := CommAlgCat.piAlg R
  have hπ_surj : ∀ j : Fin n, Function.Surjective (CommAlgCat.piProj R j).hom :=
    fun j r ↦ ⟨Pi.single j r, by simp⟩
  refine ⟨fun M N hMN ↦ ?_, fun M ↦ ?_⟩
  · have hle (A B : (grassmannianFunctor k I).obj P)
        (hAB : ∀ j, (grassmannianFunctor k I).map (CommAlgCat.piProj R j) A =
          (grassmannianFunctor k I).map (CommAlgCat.piProj R j) B) : A.1 ≤ B.1 := fun m hm ↦ by
      choose x hxB hxm using fun j : Fin n ↦
        (mem_grassmannianFunctor_map_iff_of_surjective (hπ_surj j) B).mp
          ((hAB j ▸ (mem_grassmannianFunctor_map_iff_of_surjective (hπ_surj j) A).mpr
            ⟨m, hm, rfl⟩))
      let e : Fin n → P := fun j ↦ Pi.single j 1
      have hsum_eq : ∑ j : Fin n, e j • x j = m := _root_.Finsupp.ext fun i ↦ funext fun l ↦ by
        have hl := _root_.Finsupp.ext_iff.mp (hxm l) i
        simp only [_root_.Finsupp.mapRange_apply] at hl
        change (CommAlgCat.piProj R l).hom ((∑ j : Fin n, e j • x j) i) =
          (CommAlgCat.piProj R l).hom (m i)
        rw [Finsupp.sum_apply_eq, map_sum, ← hl, Finset.sum_eq_single l (fun j _ hjl ↦ by
          rw [_root_.Finsupp.smul_apply, smul_eq_mul, map_mul]
          have he0 : (Pi.single j (1 : R j) : ∀ r : Fin n, R r) l = 0 :=
            Pi.single_eq_of_ne hjl.symm 1
          rw [show (CommAlgCat.piProj R l).hom (e j) = 0 from he0, zero_mul])
          (fun h ↦ (h (Finset.mem_univ l)).elim)]
        rw [_root_.Finsupp.smul_apply, smul_eq_mul, map_mul]
        have he1 : (CommAlgCat.piProj R l).hom (e l) = 1 := Pi.single_eq_same l 1; rw [he1, one_mul]
      exact hsum_eq ▸ _root_.Submodule.sum_mem B.1 fun j _ ↦ B.1.smul_mem (e j) (hxB j)
    have hMN' := fun j ↦ congrFun hMN j
    exact Subtype.ext (le_antisymm (hle M N hMN') (hle N M fun j ↦ (hMN' j).symm))
  · let ev := Finsupp.piEquiv (fun j ↦ (R j : Type u)) I
    let M_sub (j : Fin n) : _root_.Submodule (R j) (I →₀ R j) := (M j).1
    obtain ⟨K_pi, hCompl_pi⟩ := Submodule.IsSummand.piRing (N := M_sub) fun j ↦ (M j).2
    let L_obj : (grassmannianFunctor k I).obj P := ⟨(Submodule.piRing M_sub).comap ev.toLinearMap,
      K_pi.comap ev.toLinearMap, Submodule.isCompl_comap_equiv ev hCompl_pi⟩
    refine ⟨L_obj, funext fun j ↦ Subtype.ext ?_⟩
    ext y; change y ∈ ((grassmannianFunctor k I).map (CommAlgCat.piProj R j) L_obj).1 ↔ y ∈ M_sub j
    rw [mem_grassmannianFunctor_map_iff_of_surjective (hπ_surj j) L_obj]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx j, fun hy ↦ ?_⟩
    refine ⟨_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y, fun l ↦ ?_,
      by ext i; change (Pi.single j (y i) : ∀ l : Fin n, R l) j = y i; simp⟩
    change ev (_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y) l ∈ M_sub l
    by_cases hlj : l = j
    · subst hlj; rwa [show ev (_root_.Finsupp.mapRange (Pi.single l) (Pi.single_zero l) y) l = y
        by ext; simp [ev]]
    · rw [show ev (_root_.Finsupp.mapRange (Pi.single j) (Pi.single_zero j) y) l = 0
        by ext; simp [ev, Pi.single_eq_of_ne hlj]]; exact (M_sub l).zero_mem

private theorem mem_range_of_one_tmul_mem_range_baseChange {A B M X : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M]
    [AddCommGroup X] [Module A X] {f : X →ₗ[A] M}
    (hf_BB : Function.Injective (f.baseChange (B ⊗[A] B))) {m : M}
    (hm : (1 : B) ⊗ₜ[A] m ∈ LinearMap.range (f.baseChange B)) : m ∈ LinearMap.range f := by
  obtain ⟨u, hu⟩ := hm; let e₁X := TensorProduct.comm A B X; let e₁M := TensorProduct.comm A B M
  let dX : X ⊗[A] B →ₗ[A] (X ⊗[A] B) ⊗[A] B :=
    (TensorProduct.mk A (X ⊗[A] B) B).flip 1 - ((TensorProduct.mk A X B).flip 1).rTensor B
  let dM : M ⊗[A] B →ₗ[A] (M ⊗[A] B) ⊗[A] B :=
    (TensorProduct.mk A (M ⊗[A] B) B).flip 1 - ((TensorProduct.mk A M B).flip 1).rTensor B
  let e₂ (Y : Type u) [AddCommGroup Y] [Module A Y] :
      (Y ⊗[A] B) ⊗[A] B ≃ₗ[A] (B ⊗[A] B) ⊗[A] Y :=
    (TensorProduct.assoc A Y B B).trans (TensorProduct.comm A Y (B ⊗[A] B))
  have hnat (w : B ⊗[A] X) : e₂ M (dM (e₁M (f.baseChange B w))) =
      (f.baseChange (B ⊗[A] B)).restrictScalars A (e₂ X (dX (e₁X w))) := by
    induction w using TensorProduct.inductionOn with
    | tmul s x => simp [e₁X, e₁M, dX, dM, e₂]
    | add a b ha hb => simp [map_add, ha, hb]
  have hdM_zero : dM (e₁M (f.baseChange B u)) = 0 := by
    rw [hu]; exact sub_self ((m ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B))
  have hdX_zero : dX (e₁X u) = 0 := (e₂ X).injective <| hf_BB <| by
    rw [map_zero, map_zero]
    exact ((LinearMap.restrictScalars_apply A _ _).symm.trans (hnat u).symm).trans
      (by rw [hdM_zero, map_zero])
  obtain ⟨x, hx⟩ := (Module.FaithfullyFlat.exact_tmul_one_rTensor A B X (e₁X u)).mp hdX_zero
  have hxm : e₁M (f.baseChange B u) = f x ⊗ₜ[A] (1 : B) := by
    rw [show u = (1 : B) ⊗ₜ[A] x from e₁X.injective hx.symm]; rfl
  rw [hu] at hxm; exact ⟨x, (Module.FaithfullyFlat.tmul_one_injective A B M hxm).symm⟩

private theorem finsuppMap_le_of_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] {M N : _root_.Submodule A (I →₀ A)}
    (hN : Submodule.IsSummand N)
    (hMN : Submodule.finsuppMap (algebraMap A B) M = Submodule.finsuppMap (algebraMap A B) N) :
    M ≤ N := by
  obtain ⟨N', hComplN⟩ := hN; intro m hm
  have hbc_eq : M.baseChange B = N.baseChange B := by
    rw [Submodule.finsuppMap_algebraMap, Submodule.finsuppMap_algebraMap] at hMN
    exact _root_.Submodule.map_injective_of_injective (Finsupp.baseChangeEquiv A B I).injective hMN
  have hm_mem : (1 : B) ⊗ₜ[A] m ∈ LinearMap.range (N.subtype.baseChange B) := by
    rw [Submodule.range_baseChange_subtype, ← hbc_eq]
    exact _root_.Submodule.tmul_mem_baseChange_of_mem 1 hm
  have hr := mem_range_of_one_tmul_mem_range_baseChange
    (Submodule.baseChange_subtype_injective_of_isCompl (B ⊗[A] B) hComplN) hm_mem
  rwa [_root_.Submodule.range_subtype] at hr

/-- `(EQ1)` for $\mathrm{Gr}_I$: along any faithfully flat $k$-algebra morphism $\varphi : R \to S$,
$\mathrm{Gr}_I(\varphi)$ is injective. -/
theorem grassmannianFunctor_map_injective_of_faithfullyFlat {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    Function.Injective ((grassmannianFunctor k I).map φ) := by
  algebraize [φ.hom.toRingHom]; have _ : Module.FaithfullyFlat R S := hφ; intro M N hMN
  have hval : Submodule.finsuppMap (algebraMap R S) M.1 =
      Submodule.finsuppMap (algebraMap R S) N.1 := congrArg Subtype.val hMN
  exact Subtype.ext (le_antisymm (finsuppMap_le_of_faithfullyFlat N.2 hval)
    (finsuppMap_le_of_faithfullyFlat M.2 hval.symm))

/-- Candidate descended $R$-submodule $(\varphi^I)^{-1}(\ker(\delta^I - \varepsilon^I) \cap N)$ of
$R^{\oplus I}$ associated to $\varphi : R \to S$ and $N \subseteq S^{\oplus I}$. -/
def grassmannianDescentSubmodule {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (N : _root_.Submodule S (I →₀ S)) : _root_.Submodule R (I →₀ R) where
  carrier := { x : I →₀ R |
    _root_.Finsupp.mapRange (pushoutInl φ φ).hom (map_zero _)
        (_root_.Finsupp.mapRange φ.hom (map_zero _) x) =
      _root_.Finsupp.mapRange (pushoutInr φ φ).hom (map_zero _)
        (_root_.Finsupp.mapRange φ.hom (map_zero _) x) ∧
      _root_.Finsupp.mapRange φ.hom (map_zero _) x ∈ N }
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨_root_.Finsupp.ext fun i ↦
      congrArg (fun ψ : R ⟶ pushoutAlg φ φ ↦ ψ.hom ((a + b) i)) (pushout_condition φ φ),
    (show _root_.Finsupp.mapRange φ.hom (map_zero _) (a + b) =
      _root_.Finsupp.mapRange φ.hom (map_zero _) a + _root_.Finsupp.mapRange φ.hom (map_zero _) b
      by ext; simp) ▸ N.add_mem ha.2 hb.2⟩
  smul_mem' r x hx := ⟨_root_.Finsupp.ext fun i ↦
      congrArg (fun ψ : R ⟶ pushoutAlg φ φ ↦ ψ.hom ((r • x) i)) (pushout_condition φ φ),
    (show _root_.Finsupp.mapRange φ.hom (map_zero _) (r • x) =
      φ.hom r • _root_.Finsupp.mapRange φ.hom (map_zero _) x by ext; simp) ▸
      N.smul_mem (φ.hom r) hx.2⟩

@[simp, grind =] theorem mem_grassmannianDescentSubmodule_iff {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    {N : _root_.Submodule S (I →₀ S)} {x : I →₀ R} :
    x ∈ grassmannianDescentSubmodule φ N ↔ _root_.Finsupp.mapRange φ.hom (map_zero _) x ∈ N :=
  ⟨fun hx ↦ hx.2, fun hx ↦ ⟨_root_.Finsupp.ext fun i ↦
    congrArg (fun ψ : R ⟶ pushoutAlg φ φ ↦ ψ.hom (x i)) (pushout_condition φ φ), hx⟩⟩

theorem grassmannianDescentSubmodule_mono {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    {N₁ N₂ : _root_.Submodule S (I →₀ S)} (h : N₁ ≤ N₂) :
    grassmannianDescentSubmodule φ N₁ ≤ grassmannianDescentSubmodule φ N₂ := fun _ hx ↦
  mem_grassmannianDescentSubmodule_iff.mpr (h (mem_grassmannianDescentSubmodule_iff.mp hx))

@[simp] theorem grassmannianDescentSubmodule_top {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    grassmannianDescentSubmodule φ (⊤ : _root_.Submodule S (I →₀ S)) = ⊤ := by ext; simp

theorem grassmannianDescentSubmodule_bot_of_injective {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : Function.Injective φ.hom) :
    grassmannianDescentSubmodule φ (⊥ : _root_.Submodule S (I →₀ S)) = ⊥ := by
  ext x; simp only [mem_grassmannianDescentSubmodule_iff, _root_.Submodule.mem_bot]
  exact ⟨fun hx ↦ _root_.Finsupp.ext fun i ↦ hφ (by simpa using _root_.Finsupp.ext_iff.mp hx i),
    fun hx ↦ by simp [hx]⟩

private noncomputable def algHomFinsuppMapLinear {R₀ A B : Type u} [CommRing R₀] [CommRing A]
    [CommRing B] [Algebra R₀ A] [Algebra R₀ B] (ψ : A →ₐ[R₀] B)
    (P : _root_.Submodule A (I →₀ A)) (Q : _root_.Submodule B (I →₀ B))
    (hPQ : Submodule.finsuppMap ψ.toRingHom P = Q) : ↥P →ₗ[R₀] ↥Q where
  toFun x := ⟨(Submodule.finsuppMapRange ψ.toRingHom P x).1,
    hPQ ▸ (Submodule.finsuppMapRange ψ.toRingHom P x).2⟩
  map_add' _ _ := Subtype.ext <| _root_.Finsupp.ext fun _ ↦ by simp
  map_smul' r x := Subtype.ext <| _root_.Finsupp.ext fun i ↦ map_smul ψ r (x.1 i)

private theorem isAdapted_algHomFinsuppMapLinear {R₀ A B : Type u} [CommRing R₀] [CommRing A]
    [CommRing B] [Algebra R₀ A] [Algebra R₀ B] (ψ : A →ₐ[R₀] B)
    {P : _root_.Submodule A (I →₀ A)} (hP : Submodule.IsSummand P)
    (Q : _root_.Submodule B (I →₀ B)) (hPQ : Submodule.finsuppMap ψ.toRingHom P = Q) :
    RingHom.IsAdapted ψ.toRingHom (algHomFinsuppMapLinear (I := I) ψ P Q hPQ) := by
  subst hPQ; exact Submodule.isAdapted_finsuppMapRange ψ.toRingHom hP

private theorem exists_kerSubEquiv {A B XN XK XL XM : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B]
    [AddCommGroup XN] [Module A XN] [Module B XN] [IsScalarTower A B XN]
    [AddCommGroup XK] [Module A XK] [Module (B ⊗[A] B) XK] [IsScalarTower A (B ⊗[A] B) XK]
    [AddCommGroup XL] [Module A XL] [Module ((B ⊗[A] B) ⊗[A] B) XL]
    [IsScalarTower A ((B ⊗[A] B) ⊗[A] B) XL] [AddCommGroup XM] [Module A XM]
    {d e : XN →ₗ[A] XK} {a b c : XK →ₗ[A] XL}
    (hd : RingHom.IsAdapted (Algebra.TensorProduct.cofaceLeft A B).toRingHom d)
    (he : RingHom.IsAdapted (Algebra.TensorProduct.cofaceRight A B).toRingHom e)
    (ha : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₁ A B).toRingHom a)
    (hb : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₂ A B).toRingHom b)
    (hc : RingHom.IsAdapted (Algebra.TensorProduct.cofaceThree₃ A B).toRingHom c)
    (habd : a ∘ₗ d = b ∘ₗ d) (haecd : a ∘ₗ e = c ∘ₗ d) (hbce : b ∘ₗ e = c ∘ₗ e)
    (φ : XM →ₗ[A] XN) (hφ_ker : ∀ m, d (φ m) = e (φ m)) (hφ_inj : Function.Injective φ)
    (hφ_surj : ∀ y, d y = e y → ∃ m, φ m = y) :
    ∃ f : B ⊗[A] XM ≃ₗ[B] XN, ∀ (s : B) (m : XM), f (s ⊗ₜ[A] m) = s • φ m := by
  let φJ : XM →ₗ[A] LinearMap.ker (d - e) :=
    { toFun := fun m ↦ ⟨φ m, by rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hφ_ker]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x) }
  have hbij : Function.Bijective φJ := ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun y ↦
    let ⟨m, hm⟩ := hφ_surj y.1 (sub_eq_zero.mp y.2); ⟨m, Subtype.ext hm⟩⟩
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (LinearEquiv.ofBijective φJ hbij)).trans
      (Module.FaithfullyFlat.kerSubBaseChangeEquiv hd he ha hb hc habd haecd hbce),
    fun s m ↦ by simp [φJ]⟩

private theorem descent_summand_of_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] {N_sub : _root_.Submodule B (I →₀ B)}
    (hN_sum : Submodule.IsSummand N_sub)
    (hcoface : Submodule.finsuppMap (Algebra.TensorProduct.cofaceLeft A B).toRingHom N_sub =
      Submodule.finsuppMap (Algebra.TensorProduct.cofaceRight A B).toRingHom N_sub)
    (M : _root_.Submodule A (I →₀ A))
    (hM_mem : ∀ x, x ∈ M ↔ _root_.Finsupp.mapRange (algebraMap A B) (map_zero _) x ∈ N_sub) :
    Submodule.IsSummand M ∧ Submodule.finsuppMap (algebraMap A B) M = N_sub := by
  let δ := Algebra.TensorProduct.cofaceLeft A B; let ε := Algebra.TensorProduct.cofaceRight A B
  let α := Algebra.TensorProduct.cofaceThree₁ A B; let β := Algebra.TensorProduct.cofaceThree₂ A B
  let γ := Algebra.TensorProduct.cofaceThree₃ A B
  let K := Submodule.finsuppMap δ.toRingHom N_sub; let L := Submodule.finsuppMap α.toRingHom K
  have hK_sum : Submodule.IsSummand K := hN_sum.finsuppMap δ.toRingHom
  have hK_ε : Submodule.finsuppMap ε.toRingHom N_sub = K := hcoface.symm
  have hαδ : α.toRingHom.comp δ.toRingHom = β.toRingHom.comp δ.toRingHom :=
    RingHom.ext fun s ↦ by change α (δ s) = β (δ s); simp [δ, α, β]
  have hγδ : γ.toRingHom.comp δ.toRingHom = α.toRingHom.comp ε.toRingHom :=
    RingHom.ext fun s ↦ by change γ (δ s) = α (ε s); simp [δ, ε, α, γ]
  have hβε : β.toRingHom.comp ε.toRingHom = γ.toRingHom.comp ε.toRingHom :=
    RingHom.ext fun s ↦ by change β (ε s) = γ (ε s); simp [ε, β, γ]
  have hL_β : Submodule.finsuppMap β.toRingHom K = L := by
    dsimp only [K, L]; rw [← Submodule.finsuppMap_comp, ← hαδ, Submodule.finsuppMap_comp]
  have hL_γ : Submodule.finsuppMap γ.toRingHom K = L := by
    rw [← hL_β, ← hK_ε, ← Submodule.finsuppMap_comp, ← hβε, Submodule.finsuppMap_comp]
  let φMN : ↥M →ₗ[A] ↥N_sub :=
    { toFun := fun m ↦ ⟨_root_.Finsupp.mapRange (algebraMap A B) (map_zero _) m.1,
        (hM_mem m.1).mp m.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| _root_.Finsupp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| _root_.Finsupp.ext fun _ ↦ by simp [Algebra.smul_def] }
  obtain ⟨f, hf_tmul⟩ := exists_kerSubEquiv
    (isAdapted_algHomFinsuppMapLinear δ hN_sum K rfl)
    (isAdapted_algHomFinsuppMapLinear ε hN_sum K hK_ε)
    (isAdapted_algHomFinsuppMapLinear α hK_sum L rfl)
    (isAdapted_algHomFinsuppMapLinear β hK_sum L hL_β)
    (isAdapted_algHomFinsuppMapLinear γ hK_sum L hL_γ)
    (LinearMap.ext fun x ↦ Subtype.ext <| _root_.Finsupp.ext fun i ↦ RingHom.congr_fun hαδ _)
    (LinearMap.ext fun x ↦ Subtype.ext <| _root_.Finsupp.ext fun i ↦ RingHom.congr_fun hγδ.symm _)
    (LinearMap.ext fun x ↦ Subtype.ext <| _root_.Finsupp.ext fun i ↦ RingHom.congr_fun hβε _)
    φMN (fun m ↦ Subtype.ext <| _root_.Finsupp.ext fun i ↦
      (δ.commutes (m.1 i)).trans (ε.commutes (m.1 i)).symm)
    (fun _ _ hm ↦ Subtype.ext <| _root_.Finsupp.ext fun i ↦
      FaithfulSMul.algebraMap_injective A B <| by
        simpa [φMN] using _root_.Finsupp.ext_iff.mp (congrArg Subtype.val hm) i)
    (fun y hy ↦ by
      classical
      choose r hr using fun i : I ↦
        (Module.FaithfullyFlat.mem_range_algebraMap_iff_tmul_one_eq_one_tmul A B (y.1 i)).mpr
          (_root_.Finsupp.ext_iff.mp (congrArg Subtype.val hy) i)
      let x : I →₀ A := ∑ i ∈ y.1.support, _root_.Finsupp.single i (r i)
      have hx_map : _root_.Finsupp.mapRange (algebraMap A B) (map_zero _) x = y.1 := by
        ext j; simp only [x, _root_.Finsupp.mapRange_apply, Finsupp.sum_apply_eq, map_sum,
          _root_.Finsupp.single_apply, apply_ite (algebraMap A B), map_zero]
        by_cases hj : j ∈ y.1.support <;> simp [hj, hr, _root_.Finsupp.notMem_support_iff.mp]
      exact ⟨⟨x, (hM_mem x).mpr (hx_map ▸ y.2)⟩, Subtype.ext hx_map⟩)
  let Φ : B ⊗[A] (I →₀ A) ≃ₗ[B] (I →₀ B) := Finsupp.baseChangeEquiv A B I
  have hsq : N_sub.subtype ∘ₗ f.toLinearMap = Φ.toLinearMap ∘ₗ M.subtype.baseChange B :=
    TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext fun s ↦
      LinearMap.ext fun m ↦ by
        change (f (s ⊗ₜ[A] m) : I →₀ B) = Φ (s ⊗ₜ[A] (m : I →₀ A))
        rw [hf_tmul s m]; simp [Φ, φMN, Finsupp.baseChangeEquiv_tmul]
  let qA : ((I →₀ A) ⧸ M) →ₗ[A] ((I →₀ B) ⧸ N_sub) :=
    M.liftQ (N_sub.mkQ.restrictScalars A ∘ₗ
      _root_.Finsupp.mapRange.linearMap (Algebra.linearMap A B)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        _root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.mk_eq_zero]; exact (hM_mem x).mp hx
  have hqA_mk (s : B) (x : I →₀ A) : s • qA (M.mkQ x) = N_sub.mkQ (Φ (s ⊗ₜ[A] x)) := by
    change s • N_sub.mkQ (_root_.Finsupp.mapRange (algebraMap A B) (map_zero _) x) = _
    rw [← map_smul, Finsupp.baseChangeEquiv_tmul]
  let h_fwd : B ⊗[A] ((I →₀ A) ⧸ M) →ₗ[B] ((I →₀ B) ⧸ N_sub) := qA.liftBaseChange B
  have hmk_sub : M.mkQ ∘ₗ M.subtype = 0 := LinearMap.ext fun _ ↦ by simp
  let h_inv : ((I →₀ B) ⧸ N_sub) →ₗ[B] B ⊗[A] ((I →₀ A) ⧸ M) :=
    N_sub.liftQ ((M.mkQ.baseChange B) ∘ₗ Φ.symm.toLinearMap) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]; obtain ⟨w, hw⟩ := f.surjective ⟨y, hy⟩
      have hyΦ : y = Φ (M.subtype.baseChange B w) :=
        (congrArg Subtype.val hw).symm.trans (LinearMap.congr_fun hsq w)
      rw [hyΦ, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hmk_sub, LinearMap.baseChange_zero, LinearMap.zero_apply]
  let hh_equiv : B ⊗[A] ((I →₀ A) ⧸ M) ≃ₗ[B] ((I →₀ B) ⧸ N_sub) :=
    LinearEquiv.ofLinearMap h_fwd h_inv
      (LinearMap.ext fun q ↦ _root_.Submodule.Quotient.induction_on _ q fun y ↦ by
        obtain ⟨z, rfl⟩ := Φ.surjective y
        change ((h_fwd ∘ₗ h_inv) ∘ₗ N_sub.mkQ ∘ₗ Φ.toLinearMap) z = (N_sub.mkQ ∘ₗ Φ.toLinearMap) z
        refine LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.curry_injective <|
          LinearMap.ext fun s ↦ LinearMap.ext fun x ↦ ?_) z
        change h_fwd (M.mkQ.baseChange B (Φ.symm (Φ (s ⊗ₜ[A] x)))) = N_sub.mkQ (Φ (s ⊗ₜ[A] x))
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
          LinearMap.liftBaseChange_tmul, hqA_mk])
      (TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext fun s ↦
        LinearMap.ext fun q ↦ _root_.Submodule.Quotient.induction_on _ q fun x ↦ by
          change h_inv (s • qA (M.mkQ x)) = s ⊗ₜ[A] M.mkQ x; rw [hqA_mk s x]
          change M.mkQ.baseChange B (Φ.symm (Φ (s ⊗ₜ[A] x))) = s ⊗ₜ[A] M.mkQ x
          rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul])
  have _ : Module.Projective B ((I →₀ B) ⧸ N_sub) := hN_sum.projective_quotient
  have _ : Module.Projective A ((I →₀ A) ⧸ M) :=
    (Module.Projective.baseChange_and_descent A B ((I →₀ A) ⧸ M)).2 inferInstance
      (Module.Projective.of_equiv' hh_equiv.symm)
  refine ⟨Submodule.isSummand_of_projective_quotient M, ?_⟩
  rw [Submodule.finsuppMap_algebraMap, ← Submodule.range_baseChange_subtype, ← LinearMap.range_comp,
    ← hsq, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range f),
    _root_.Submodule.range_subtype]

/-- `(EQ2)` descent construction for $\mathrm{Gr}_I$: if $\varphi : R \to S$ is faithfully flat and
$N \in \mathrm{Gr}_I(S)$ satisfies $\mathrm{Gr}_I(\delta)(N) = \mathrm{Gr}_I(\varepsilon)(N)$, then
$M = \mathrm{grassmannianDescentSubmodule}\,\varphi\,N$ is a direct summand of $R^{\oplus I}$ with
$\mathrm{Gr}_I(\varphi)(M) = N$. -/
theorem isSummand_and_map_grassmannianDescentSubmodule {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) (N : (grassmannianFunctor k I).obj S)
    (hN : (grassmannianFunctor k I).map (pushoutInl φ φ) N =
      (grassmannianFunctor k I).map (pushoutInr φ φ) N) :
    ∃ hM : Submodule.IsSummand (grassmannianDescentSubmodule φ N.1),
      (grassmannianFunctor k I).map φ ⟨grassmannianDescentSubmodule φ N.1, hM⟩ = N := by
  algebraize [φ.hom.toRingHom]; have _ : Module.FaithfullyFlat R S := hφ
  obtain ⟨hM, hmap⟩ := descent_summand_of_faithfullyFlat N.2 (congrArg Subtype.val hN)
    (grassmannianDescentSubmodule φ N.1) fun _ ↦ mem_grassmannianDescentSubmodule_iff
  exact ⟨hM, Subtype.ext hmap⟩

variable (k I) in
/-- Single-cover fppf equalizer property `(FP2)` for $\mathrm{Gr}_I$. -/
theorem satisfiesFP2_grassmannianFunctor : SatisfiesFP2 (grassmannianFunctor k I) := fun _ hφ ↦
  ⟨fun _ _ hMN ↦ grassmannianFunctor_map_injective_of_faithfullyFlat hφ.1 hMN, fun N hN ↦
    let ⟨hM, hmap⟩ := isSummand_and_map_grassmannianDescentSubmodule hφ.1 N hN
    ⟨⟨grassmannianDescentSubmodule _ N.1, hM⟩, hmap⟩⟩

variable (k I) in
/-- **Main Theorem (Section 3)**: for any commutative ring $k$ and set $I$, the Grassmannian
$k$-functor $\mathrm{Gr}_I$ is an fppf sheaf. -/
theorem isFppfSheaf_grassmannianFunctor : IsFppfSheaf (grassmannianFunctor k I) :=
  isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2.mpr
    ⟨satisfiesFP1_grassmannianFunctor k I, satisfiesFP2_grassmannianFunctor k I⟩

end GrassmannianSheaf
end AlgebraicGeometry
end Papers.arxiv_2112_00327
end
