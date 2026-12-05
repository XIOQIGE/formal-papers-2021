module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.MDAlgebras

import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Decomposability Reduction, SMD Center Triviality, and Second-Derived Quotient

This module formalizes decomposable vs. indecomposable MD-algebras, triviality of the center of
non-abelian SMD-algebras, and the second-derived-ideal quotient reduction of Hieu Ha Van,
Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using
Techniques in Matrix Theory* (`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), under
standard Lean axioms:

1. **Complementary ideals and decomposability**: `lie_eq_zero_of_isCompl`,
   `le_center_of_isCompl_of_isLieAbelian`, `prodLieEquivOfIsCompl`, `IsDecomposable`,
   `IsIndecomposable`, and isomorphism invariance (`isDecomposable_lieEquiv_iff`,
   `isIndecomposable_lieEquiv_iff`).
2. **Decomposability reduction for $\mathrm{MD}_k$-algebras**: a non-abelian Lie algebra is a
   decomposable $\mathrm{MD}_k$-algebra (respectively MD-algebra) iff it splits as a direct product
   of an indecomposable $\mathrm{MD}_k$-algebra (respectively non-abelian MD-algebra) and a
   nontrivial finite-dimensional abelian Lie algebra.
3. **SMD center triviality and indecomposability**: every non-abelian SMD-algebra has trivial
   center and is indecomposable.
4. **Second-derived-ideal quotient theorem**: for any $\mathrm{MD}_k(n)$-algebra $L$,
   $\dim_K L^2 \le n - k$, the quotient $L / L^2$ is an $\mathrm{MD}_k$-algebra, and if
   $L^1$ is non-abelian then $L / L^2$ is $1$-step solvable.

## Main declarations

- `Papers.arxiv_2108_08159.lie_eq_zero_of_isCompl`,
  `Papers.arxiv_2108_08159.le_center_of_isCompl_of_isLieAbelian`,
  `Papers.arxiv_2108_08159.prodLieEquivOfIsCompl`,
  `Papers.arxiv_2108_08159.prodLieEquivOfIsCompl_apply`.
- `Papers.arxiv_2108_08159.IsDecomposable`, `Papers.arxiv_2108_08159.isDecomposable_def`,
  `Papers.arxiv_2108_08159.isDecomposable_iff`, `Papers.arxiv_2108_08159.IsIndecomposable`,
  `Papers.arxiv_2108_08159.isIndecomposable_def`,
  `Papers.arxiv_2108_08159.isIndecomposable_iff`,
  `Papers.arxiv_2108_08159.isDecomposable_of_lieEquiv_prod`,
  `Papers.arxiv_2108_08159.isDecomposable_iff_exists_lieEquiv_prod`,
  `Papers.arxiv_2108_08159.isDecomposable_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.isIndecomposable_lieEquiv_iff`.
- `Papers.arxiv_2108_08159.IsMDkAlgebra.prod_of_isLieAbelian`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDkAlgebra_iff`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDkAlgebra_iff_exists_prod`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDAlgebra_iff_of_not_isLieAbelian`.
- `Papers.arxiv_2108_08159.IsMDkAlgebra.center_eq_bot_of_finrank`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.isIndecomposable_of_finrank`.
- `Papers.arxiv_2108_08159.IsMDkAlgebra.finrank_derivedSeries_two_le`,
  `Papers.arxiv_2108_08159.IsMDkNAlgebra.finrank_derivedSeries_two_le`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.quotient_derivedSeries_two`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.isStepSolvable_one_quotient_derivedSeries_two`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Theorem 3.1 (`\label{theorem0}`, lines 250–317):
  `Papers.arxiv_2108_08159.IsDecomposable`, `Papers.arxiv_2108_08159.IsIndecomposable`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.prod_of_isLieAbelian`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDkAlgebra_iff`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDkAlgebra_iff_exists_prod`,
  `Papers.arxiv_2108_08159.isDecomposable_and_isMDAlgebra_iff_of_not_isLieAbelian`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.center_eq_bot_of_finrank`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.isIndecomposable_of_finrank`.
- Theorem 3.5 (`\label{theorem3}`, lines 507–539):
  `Papers.arxiv_2108_08159.IsMDkAlgebra.finrank_derivedSeries_two_le`,
  `Papers.arxiv_2108_08159.IsMDkNAlgebra.finrank_derivedSeries_two_le`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.quotient_derivedSeries_two`,
  `Papers.arxiv_2108_08159.IsMDkAlgebra.isStepSolvable_one_quotient_derivedSeries_two`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra Module.Dual TauCeti

/-! ### 1. Complementary Lie Ideals and Decomposability -/

section ComplEquiv
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Two complementary Lie ideals $I, J \le L$ have vanishing cross-brackets. -/
theorem lie_eq_zero_of_isCompl {I J : LieIdeal R L}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    ⁅x, y⁆ = 0 := by
  have hmemI : ⁅x, y⁆ ∈ I := by rw [← lie_skew x y]; exact neg_mem (I.lie_mem hx)
  exact (Submodule.mem_bot R).mp (hIJ.disjoint.le_bot ⟨hmemI, J.lie_mem hy⟩)

/-- An abelian Lie ideal admitting a complementary Lie ideal lies in `LieAlgebra.center R L`. -/
theorem le_center_of_isCompl_of_isLieAbelian {I A : LieIdeal R L}
    (hIA : IsCompl I.toSubmodule A.toSubmodule) [IsLieAbelian ↥A] :
    A ≤ center R L := by
  intro a ha; rw [LieModule.mem_maxTrivSubmodule]; intro x
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Submodule.mem_sup.mp (hIA.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ I.toSubmodule ⊔ _)
  rw [add_lie, lie_eq_zero_of_isCompl hIA hu ha, zero_add]
  exact LieIdeal.lie_eq_zero_of_mem hv ha

/-- For complementary Lie ideals $I, J \le L$, $(x, y) \mapsto x + y$ is a canonical Lie algebra
isomorphism $(I \times J) \simeq_L L$. -/
noncomputable def prodLieEquivOfIsCompl (I J : LieIdeal R L)
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) : (↥I × ↥J) ≃ₗ⁅R⁆ L :=
  LieEquiv.ofBijective
    { toLinearMap := (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule hIJ).toLinearMap
      map_lie' := fun {p q} ↦ by
        change ((⁅p.1, q.1⁆ : ↥I) : L) + ((⁅p.2, q.2⁆ : ↥J) : L) =
          ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
        simp only [add_lie, lie_add, lie_eq_zero_of_isCompl hIJ p.1.2 q.2.2,
          lie_eq_zero_of_isCompl hIJ.symm p.2.2 q.1.2, add_zero, zero_add]
        rfl }
    (Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule hIJ).bijective

@[simp, grind =] theorem prodLieEquivOfIsCompl_apply (I J : LieIdeal R L)
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) (p : ↥I × ↥J) :
    prodLieEquivOfIsCompl I J hIJ p = (p.1 : L) + (p.2 : L) := rfl

end ComplEquiv

section Decomposable
universe u
variable (R : Type*) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L]

/-- A Lie algebra $L$ over $R$ is *decomposable* if it splits into two nontrivial Lie ideals. -/
def IsDecomposable : Prop :=
  ∃ I J : LieIdeal R L, I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I.toSubmodule J.toSubmodule

theorem isDecomposable_def :
    IsDecomposable R L =
      ∃ I J : LieIdeal R L, I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I.toSubmodule J.toSubmodule := rfl

@[simp, grind =] theorem isDecomposable_iff :
    IsDecomposable R L ↔
      ∃ I J : LieIdeal R L, I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I.toSubmodule J.toSubmodule := Iff.rfl

/-- A Lie algebra $L$ over $R$ is *indecomposable* if it is nontrivial and not decomposable. -/
def IsIndecomposable : Prop := Nontrivial L ∧ ¬ IsDecomposable R L

theorem isIndecomposable_def :
    IsIndecomposable R L = (Nontrivial L ∧ ¬ IsDecomposable R L) := rfl

@[simp, grind =] theorem isIndecomposable_iff :
    IsIndecomposable R L ↔ Nontrivial L ∧ ¬ IsDecomposable R L := Iff.rfl

variable {R L}

private theorem exists_isCompl_ideals_of_lieEquiv_prod {K₁ K₂ : Type*}
    [LieRing K₁] [LieAlgebra R K₁] [LieRing K₂] [LieAlgebra R K₂] (e : L ≃ₗ⁅R⁆ K₁ × K₂) :
    ∃ I J : LieIdeal R L, Nonempty (↥I ≃ₗ⁅R⁆ K₁) ∧ Nonempty (↥J ≃ₗ⁅R⁆ K₂) ∧
      IsCompl I.toSubmodule J.toSubmodule := by
  let I : LieIdeal R L := ((LieHom.snd R K₁ K₂).comp e.toLieHom).ker
  let J : LieIdeal R L := ((LieHom.fst R K₁ K₂).comp e.toLieHom).ker
  let eI : ↥I ≃ₗ⁅R⁆ K₁ :=
    { toFun := fun x ↦ (e x.1).1, invFun := fun u ↦ ⟨e.symm (u, 0), by simp [I]⟩
      left_inv := fun x ↦ Subtype.ext <| e.injective <| Prod.ext (by simp)
        (by have hx : (e x.1).2 = 0 := x.2; simp [hx])
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_lie' := fun {x y} ↦ by change (e ⁅(x : L), (y : L)⁆).1 = _; rw [e.map_lie]; rfl }
  let eJ : ↥J ≃ₗ⁅R⁆ K₂ :=
    { toFun := fun y ↦ (e y.1).2, invFun := fun v ↦ ⟨e.symm (0, v), by simp [J]⟩
      left_inv := fun y ↦ Subtype.ext <| e.injective <| Prod.ext
        (by have hy : (e y.1).1 = 0 := y.2; simp [hy]) (by simp)
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_lie' := fun {x y} ↦ by change (e ⁅(x : L), (y : L)⁆).2 = _; rw [e.map_lie]; rfl }
  refine ⟨I, J, ⟨eI⟩, ⟨eJ⟩, disjoint_iff.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxI, hxJ⟩ ↦ e.injective ?_, fun hx ↦ by subst hx; exact ⟨zero_mem _, zero_mem _⟩⟩
    rw [map_zero]; exact Prod.ext hxJ hxI
  · have hx : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by rw [← map_add]; simp
    rw [hx]
    exact Submodule.add_mem_sup (show e.symm ((e x).1, 0) ∈ I by simp [I])
      (show e.symm (0, (e x).2) ∈ J by simp [J])

private theorem lieIdeal_ne_bot_iff_nontrivial (I : LieIdeal R L) :
    I ≠ ⊥ ↔ Nontrivial ↥I := by
  rw [not_iff_comm, not_nontrivial_iff_subsingleton, LieSubmodule.eq_bot_iff]
  exact ⟨fun h x hx ↦ congrArg Subtype.val (h.elim ⟨x, hx⟩ 0),
    fun h ↦ ⟨fun a b ↦ Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩⟩

/-- Any Lie algebra isomorphic to a product of two nontrivial Lie algebras is decomposable. -/
theorem isDecomposable_of_lieEquiv_prod {K₁ K₂ : Type*} [LieRing K₁] [LieAlgebra R K₁]
    [LieRing K₂] [LieAlgebra R K₂] [Nontrivial K₁] [Nontrivial K₂] (e : L ≃ₗ⁅R⁆ K₁ × K₂) :
    IsDecomposable R L := by
  obtain ⟨I, J, ⟨eI⟩, ⟨eJ⟩, hIJ⟩ := exists_isCompl_ideals_of_lieEquiv_prod e
  exact ⟨I, J, (lieIdeal_ne_bot_iff_nontrivial I).mpr eI.symm.toLinearEquiv.injective.nontrivial,
    (lieIdeal_ne_bot_iff_nontrivial J).mpr eJ.symm.toLinearEquiv.injective.nontrivial, hIJ⟩

/-- $L$ is decomposable iff $L \simeq K_1 \times K_2$ for two nontrivial Lie algebras $K_1, K_2$. -/
theorem isDecomposable_iff_exists_lieEquiv_prod :
    IsDecomposable R L ↔
      ∃ (K₁ K₂ : Type u) (_ : LieRing K₁) (_ : LieAlgebra R K₁)
        (_ : LieRing K₂) (_ : LieAlgebra R K₂),
        Nontrivial K₁ ∧ Nontrivial K₂ ∧ Nonempty (L ≃ₗ⁅R⁆ K₁ × K₂) := by
  refine ⟨fun ⟨I, J, hI, hJ, hIJ⟩ ↦ ⟨↥I, ↥J, inferInstance, inferInstance, inferInstance,
    inferInstance, (lieIdeal_ne_bot_iff_nontrivial I).mp hI,
    (lieIdeal_ne_bot_iff_nontrivial J).mp hJ, ⟨(prodLieEquivOfIsCompl I J hIJ).symm⟩⟩, ?_⟩
  rintro ⟨K₁, K₂, _, _, _, _, _, _, ⟨e⟩⟩
  exact isDecomposable_of_lieEquiv_prod (R := R) e

/-- Invariance of `IsDecomposable` under Lie algebra isomorphisms. -/
theorem isDecomposable_lieEquiv_iff {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') : IsDecomposable R L ↔ IsDecomposable R L' := by
  refine ⟨fun ⟨I, J, hI, hJ, hIJ⟩ ↦ ?_, fun ⟨I, J, hI, hJ, hIJ⟩ ↦ ?_⟩
  · have := (lieIdeal_ne_bot_iff_nontrivial I).mp hI
    have := (lieIdeal_ne_bot_iff_nontrivial J).mp hJ
    exact isDecomposable_of_lieEquiv_prod (R := R)
      (e.symm.trans (prodLieEquivOfIsCompl I J hIJ).symm)
  · have := (lieIdeal_ne_bot_iff_nontrivial I).mp hI
    have := (lieIdeal_ne_bot_iff_nontrivial J).mp hJ
    exact isDecomposable_of_lieEquiv_prod (R := R)
      (e.trans (prodLieEquivOfIsCompl I J hIJ).symm)

/-- Invariance of `IsIndecomposable` under Lie algebra isomorphisms. -/
theorem isIndecomposable_lieEquiv_iff {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') : IsIndecomposable R L ↔ IsIndecomposable R L' := by
  rw [isIndecomposable_iff (R := R), isIndecomposable_iff (R := R),
    isDecomposable_lieEquiv_iff e]
  exact and_congr ⟨fun _ ↦ e.toLinearEquiv.injective.nontrivial,
    fun _ ↦ e.symm.toLinearEquiv.injective.nontrivial⟩ Iff.rfl

end Decomposable

/-! ### 2. Decomposability Reduction, SMD Center, and Second-Derived Quotient -/

section TheoremZeroAndThree
universe u
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A direct product $M \times A$ of an $\mathrm{MD}_k$-algebra $M$ with a finite-dimensional
abelian Lie algebra $A$ is an $\mathrm{MD}_k$-algebra. -/
theorem IsMDkAlgebra.prod_of_isLieAbelian {K M A : Type*} [Field K] [LieRing M] [LieAlgebra K M]
    [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] [IsLieAbelian A] {k : ℕ}
    (hM : IsMDkAlgebra K M k) : IsMDkAlgebra K (M × A) k := by
  obtain ⟨hfinM, hsolvM, hkpos, ⟨F₀, hF₀⟩, horb⟩ := (isMDkAlgebra_iff K M).mp hM
  have hsolv : IsSolvable (M × A) := by
    refine isSolvable_of_isSolvable_ker (f := LieHom.fst K M A) ?_ hsolvM
    have hker_ab : IsLieAbelian ↥(LieHom.fst K M A).ker :=
      ⟨fun x y ↦ Subtype.ext <| Prod.ext (by have hx : x.1.1 = 0 := x.2; simp [hx])
        (trivial_lie_zero A A x.1.2 y.1.2)⟩
    infer_instance
  have hA0 (G : Module.Dual K A) : coadjointOrbitDim G = 0 :=
    forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mpr inferInstance G
  refine (isMDkAlgebra_iff K (M × A)).mpr ⟨inferInstance, hsolv, hkpos,
    ⟨F₀.coprod 0, by rw [coadjointOrbitDim_coprod, hA0, add_zero, hF₀]⟩, fun F ↦ ?_⟩
  let F₁ : Module.Dual K M := F.comp (LinearMap.inl K M A)
  let F₂ : Module.Dual K A := F.comp (LinearMap.inr K M A)
  have hF_eq : F = F₁.coprod F₂ := LinearMap.ext fun ⟨m, a⟩ ↦ by
    simp only [LinearMap.coprod_apply, F₁, F₂, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hF_eq, coadjointOrbitDim_coprod, hA0 F₂, add_zero]
  exact horb F₁

private theorem isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod {K M N : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    (hMD : IsMDAlgebra K (M × N)) : IsLieAbelian M ∨ IsLieAbelian N := by
  obtain ⟨hfin, -, horb⟩ := (isMDAlgebra_iff K (M × N)).mp hMD
  have : FiniteDimensional K M :=
    FiniteDimensional.of_injective (LinearMap.inl K M N) LinearMap.inl_injective
  have : FiniteDimensional K N :=
    FiniteDimensional.of_injective (LinearMap.inr K M N) LinearMap.inr_injective
  by_contra hboth; push Not at hboth; obtain ⟨hM, hN⟩ := hboth
  have hM' : ∃ F₁ : Module.Dual K M, coadjointOrbitDim F₁ ≠ 0 := by
    by_contra! hall
    exact hM (forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hall)
  have hN' : ∃ F₂ : Module.Dual K N, coadjointOrbitDim F₂ ≠ 0 := by
    by_contra! hall
    exact hN (forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hall)
  obtain ⟨F₁, hF₁⟩ := hM'; obtain ⟨F₂, hF₂⟩ := hN'
  have h0N : coadjointOrbitDim (0 : Module.Dual K N) = 0 :=
    (coadjointOrbitDim_eq_zero_iff (0 : Module.Dual K N)).mpr restrictDerivedOne_zero
  have hd1 : coadjointOrbitDim (F₁.coprod (0 : Module.Dual K N)) =
      coadjointOrbitDim F₁ := by rw [coadjointOrbitDim_coprod, h0N, add_zero]
  have hd12 := coadjointOrbitDim_coprod F₁ F₂
  have heq := horb (F₁.coprod 0) (F₁.coprod F₂) (by omega) (by omega)
  omega

private theorem isMDkAlgebra_left_of_prod_isLieAbelian {K M A : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] [LieRing A] [LieAlgebra K A] [IsLieAbelian A] {k : ℕ}
    (h : IsMDkAlgebra K (M × A) k) : IsMDkAlgebra K M k := by
  obtain ⟨hfin, hsolv, hkpos, ⟨F₀, hF₀⟩, horb⟩ := (isMDkAlgebra_iff K (M × A)).mp h
  have : FiniteDimensional K M :=
    FiniteDimensional.of_injective (LinearMap.inl K M A) LinearMap.inl_injective
  have : FiniteDimensional K A :=
    FiniteDimensional.of_injective (LinearMap.inr K M A) LinearMap.inr_injective
  have hA0 (G : Module.Dual K A) : coadjointOrbitDim G = 0 :=
    forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mpr inferInstance G
  let F₀₁ : Module.Dual K M := F₀.comp (LinearMap.inl K M A)
  let F₀₂ : Module.Dual K A := F₀.comp (LinearMap.inr K M A)
  have hF₀_eq : F₀ = F₀₁.coprod F₀₂ := LinearMap.ext fun ⟨m, a⟩ ↦ by
    simp only [LinearMap.coprod_apply, F₀₁, F₀₂, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hF₀_eq, coadjointOrbitDim_coprod, hA0 F₀₂, add_zero] at hF₀
  refine (isMDkAlgebra_iff K M).mpr ⟨inferInstance,
    (LieHom.fst_surjective (R := K) (L₁ := M) (L₂ := A)).lieAlgebra_isSolvable,
    hkpos, ⟨F₀₁, hF₀⟩, fun F₁ ↦ ?_⟩
  have horb₁ := horb (F₁.coprod 0)
  rwa [coadjointOrbitDim_coprod, hA0 0, add_zero] at horb₁

private def prodCongrLieEquiv {R M₁ N₁ M₂ N₂ : Type*} [CommRing R]
    [LieRing M₁] [LieAlgebra R M₁] [LieRing N₁] [LieAlgebra R N₁]
    [LieRing M₂] [LieAlgebra R M₂] [LieRing N₂] [LieAlgebra R N₂]
    (e₁ : M₁ ≃ₗ⁅R⁆ N₁) (e₂ : M₂ ≃ₗ⁅R⁆ N₂) : (M₁ × M₂) ≃ₗ⁅R⁆ (N₁ × N₂) where
  toFun p := (e₁ p.1, e₂ p.2); invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_smul' c p := Prod.ext (map_smul e₁ c p.1) (map_smul e₂ c p.2)
  map_lie' {p q} := Prod.ext (e₁.map_lie p.1 q.1) (e₂.map_lie p.2 q.2)

private def prodAssocLieEquiv {R M₁ M₂ M₃ : Type*} [CommRing R]
    [LieRing M₁] [LieAlgebra R M₁] [LieRing M₂] [LieAlgebra R M₂] [LieRing M₃] [LieAlgebra R M₃] :
    ((M₁ × M₂) × M₃) ≃ₗ⁅R⁆ (M₁ × (M₂ × M₃)) where
  toFun p := (p.1.1, (p.1.2, p.2)); invFun q := ((q.1, q.2.1), q.2.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl

private theorem exists_indecomposable_compl_of_isDecomposable_aux {K : Type*} [Field K] {k : ℕ}
    (n : ℕ) :
    ∀ (L : Type u) [LieRing L] [LieAlgebra K L],
      Module.finrank K L = n → IsDecomposable K L → IsMDkAlgebra K L k →
      ∃ I A : LieIdeal K L,
        IsCompl I.toSubmodule A.toSubmodule ∧ IsIndecomposable K ↥I ∧ IsMDkAlgebra K ↥I k ∧
          Nontrivial ↥A ∧ FiniteDimensional K ↥A ∧ IsLieAbelian ↥A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L _ _ hn hdec hMDk
    have : FiniteDimensional K L := ((isMDkAlgebra_iff K L).mp hMDk).1
    obtain ⟨P, Q, hPne, hQne, hPQ⟩ := hdec
    have habPQ := isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod
      (hMDk.isMDAlgebra.of_lieEquiv (prodLieEquivOfIsCompl P Q hPQ).symm)
    obtain ⟨I₀, A₀, hI₀ne, hA₀ne, hI₀A₀, habA₀⟩ : ∃ I₀ A₀ : LieIdeal K L,
        I₀ ≠ ⊥ ∧ A₀ ≠ ⊥ ∧ IsCompl I₀.toSubmodule A₀.toSubmodule ∧ IsLieAbelian ↥A₀ :=
      habPQ.elim (fun h ↦ ⟨Q, P, hQne, hPne, hPQ.symm, h⟩) (fun h ↦ ⟨P, Q, hPne, hQne, hPQ, h⟩)
    have : Nontrivial ↥A₀ := (lieIdeal_ne_bot_iff_nontrivial A₀).mp hA₀ne
    have : Nontrivial ↥I₀ := (lieIdeal_ne_bot_iff_nontrivial I₀).mp hI₀ne
    have hMDk_I₀ : IsMDkAlgebra K ↥I₀ k := isMDkAlgebra_left_of_prod_isLieAbelian
      (hMDk.of_lieEquiv (prodLieEquivOfIsCompl I₀ A₀ hI₀A₀).symm)
    by_cases hdecI₀ : IsDecomposable K ↥I₀
    · have hsum : Module.finrank K ↥I₀ + Module.finrank K ↥A₀ = n := by
        rw [← hn, ← (Submodule.prodEquivOfIsCompl I₀.toSubmodule A₀.toSubmodule hI₀A₀).finrank_eq,
          Module.finrank_prod]; rfl
      have hposA₀ : 0 < Module.finrank K ↥A₀ := Module.finrank_pos
      obtain ⟨I₁, A₁, hI₁A₁, hindI₁, hMDkI₁, _, _, habA₁⟩ :=
        ih (Module.finrank K ↥I₀) (by omega) ↥I₀ rfl hdecI₀ hMDk_I₀
      let eL : L ≃ₗ⁅K⁆ ↥I₁ × (↥A₁ × ↥A₀) :=
        ((prodLieEquivOfIsCompl I₀ A₀ hI₀A₀).symm.trans
          (prodCongrLieEquiv (prodLieEquivOfIsCompl I₁ A₁ hI₁A₁).symm LieEquiv.refl)).trans
          prodAssocLieEquiv
      obtain ⟨I, A, ⟨eI⟩, ⟨eA⟩, hIA⟩ := exists_isCompl_ideals_of_lieEquiv_prod eL
      have habProd : IsLieAbelian (↥A₁ × ↥A₀) :=
        ⟨fun p q ↦ Prod.ext (trivial_lie_zero _ _ p.1 q.1) (trivial_lie_zero _ _ p.2 q.2)⟩
      exact ⟨I, A, hIA, (isIndecomposable_lieEquiv_iff eI).mpr hindI₁, hMDkI₁.of_lieEquiv eI.symm,
        eA.symm.toLinearEquiv.injective.nontrivial, inferInstance,
        (lie_abelian_iff_equiv_lie_abelian eA).mpr habProd⟩
    · exact ⟨I₀, A₀, hI₀A₀, ⟨inferInstance, hdecI₀⟩, hMDk_I₀, inferInstance, inferInstance, habA₀⟩

/-- $L$ is a decomposable $\mathrm{MD}_k$-algebra over $K$ iff $L$ splits internally as the direct
sum of an indecomposable $\mathrm{MD}_k$-ideal and a nontrivial finite-dimensional abelian ideal. -/
theorem isDecomposable_and_isMDkAlgebra_iff {K : Type*} {L : Type u} [Field K] [LieRing L]
    [LieAlgebra K L] {k : ℕ} :
    (IsDecomposable K L ∧ IsMDkAlgebra K L k) ↔
      ∃ I A : LieIdeal K L,
        IsCompl I.toSubmodule A.toSubmodule ∧ IsIndecomposable K ↥I ∧ IsMDkAlgebra K ↥I k ∧
          Nontrivial ↥A ∧ FiniteDimensional K ↥A ∧ IsLieAbelian ↥A := by
  refine ⟨fun ⟨hdec, hMDk⟩ ↦
    exists_indecomposable_compl_of_isDecomposable_aux (Module.finrank K L) L rfl hdec hMDk, ?_⟩
  rintro ⟨I, A, hIA, hindI, hMDkI, hntA, hfinA, habA⟩
  have : Nontrivial ↥I := hindI.1
  let e := prodLieEquivOfIsCompl I A hIA
  exact ⟨isDecomposable_of_lieEquiv_prod (R := K) e.symm,
    (hMDkI.prod_of_isLieAbelian (A := ↥A)).of_lieEquiv e⟩

/-- External direct-product form: $L$ is a decomposable $\mathrm{MD}_k$-algebra over $K$ iff
$L \simeq M \times K^r$ for some indecomposable $\mathrm{MD}_k$-algebra $M$ and $r \ge 1$. -/
theorem isDecomposable_and_isMDkAlgebra_iff_exists_prod {K : Type*} {L : Type u} [Field K]
    [LieRing L] [LieAlgebra K L] {k : ℕ} :
    (IsDecomposable K L ∧ IsMDkAlgebra K L k) ↔
      ∃ (M : Type u) (_ : LieRing M) (_ : LieAlgebra K M) (r : ℕ),
        1 ≤ r ∧ IsIndecomposable K M ∧ IsMDkAlgebra K M k ∧
          Nonempty (L ≃ₗ⁅K⁆ M × (Fin r → K)) := by
  rw [isDecomposable_and_isMDkAlgebra_iff]
  constructor
  · rintro ⟨I, A, hIA, hindI, hMDkI, hntA, hfinA, habA⟩
    let r := Module.finrank K ↥A
    have hr : 1 ≤ r := Module.finrank_pos
    have habK : IsLieAbelian (Fin r → K) := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let bA := Module.finBasis K ↥A
    let eA : ↥A ≃ₗ⁅K⁆ (Fin r → K) :=
      { bA.equivFun with
        map_lie' := fun {_ _} ↦ by
          rw [trivial_lie_zero, trivial_lie_zero]; exact bA.equivFun.map_zero }
    let eL : L ≃ₗ⁅K⁆ ↥I × (Fin r → K) :=
      (prodLieEquivOfIsCompl I A hIA).symm.trans (prodCongrLieEquiv LieEquiv.refl eA)
    exact ⟨↥I, inferInstance, inferInstance, r, hr, hindI, hMDkI, ⟨eL⟩⟩
  · rintro ⟨M, _, _, r, hr, hindM, hMDkM, ⟨eL⟩⟩
    have habK : IsLieAbelian (Fin r → K) := isMulCommutative_iff_isLieAbelian.mp inferInstance
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have : Nontrivial (Fin r → K) := Function.nontrivial
    obtain ⟨I, A, ⟨eI⟩, ⟨eA⟩, hIA⟩ := exists_isCompl_ideals_of_lieEquiv_prod eL
    exact ⟨I, A, hIA, (isIndecomposable_lieEquiv_iff eI).mpr hindM, hMDkM.of_lieEquiv eI.symm,
      eA.symm.toLinearEquiv.injective.nontrivial, eA.symm.toLinearEquiv.finiteDimensional,
      (lie_abelian_iff_equiv_lie_abelian eA).mpr habK⟩

/-- A non-abelian Lie algebra $L$ over $K$ is a decomposable MD-algebra iff it splits into an
indecomposable non-abelian MD-ideal and a nontrivial finite-dimensional abelian ideal. -/
theorem isDecomposable_and_isMDAlgebra_iff_of_not_isLieAbelian {K : Type*} {L : Type u} [Field K]
    [LieRing L] [LieAlgebra K L] (hnab : ¬ IsLieAbelian L) :
    (IsDecomposable K L ∧ IsMDAlgebra K L) ↔
      ∃ I A : LieIdeal K L,
        IsCompl I.toSubmodule A.toSubmodule ∧ IsIndecomposable K ↥I ∧
          ¬ IsLieAbelian ↥I ∧ IsMDAlgebra K ↥I ∧
          Nontrivial ↥A ∧ FiniteDimensional K ↥A ∧ IsLieAbelian ↥A := by
  constructor
  · rintro ⟨hdec, hMD⟩
    have : FiniteDimensional K L := ((isMDAlgebra_iff K L).mp hMD).1
    obtain ⟨k, hk⟩ :=
      (isMDAlgebra_iff_isLieAbelian_or_exists_isMDkAlgebra.mp hMD).resolve_left hnab
    obtain ⟨I, A, hIA, hindI, hMDkI, hntA, hfinA, habA⟩ :=
      isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, hk⟩
    exact ⟨I, A, hIA, hindI, hMDkI.not_isLieAbelian, hMDkI.isMDAlgebra, hntA, hfinA, habA⟩
  · rintro ⟨I, A, hIA, hindI, hnabI, hMDI, hntA, hfinA, habA⟩
    have : FiniteDimensional K ↥I := ((isMDAlgebra_iff K ↥I).mp hMDI).1
    obtain ⟨k, hk⟩ :=
      (isMDAlgebra_iff_isLieAbelian_or_exists_isMDkAlgebra.mp hMDI).resolve_left hnabI
    obtain ⟨hdec, hMDk⟩ :=
      isDecomposable_and_isMDkAlgebra_iff.mpr ⟨I, A, hIA, hindI, hk, hntA, hfinA, habA⟩
    exact ⟨hdec, hMDk.isMDAlgebra⟩

/-- Every non-abelian SMD-algebra (an $\mathrm{MD}_{\dim_K L}$-algebra) has trivial center. -/
theorem IsMDkAlgebra.center_eq_bot_of_finrank {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : IsMDkAlgebra K L (Module.finrank K L)) :
    center K L = ⊥ := by
  obtain ⟨hfin, -, -, ⟨F, hF⟩, -⟩ := (isMDkAlgebra_iff K L).mp h
  have hsum := Submodule.finrank_quotient_add_finrank (lieAnnihilator K L F).toSubmodule
  rw [← coadjointOrbitDim_def, hF] at hsum
  have hbot : (lieAnnihilator K L F).toSubmodule = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [eq_bot_iff]; intro z hz
  have hz_ann : z ∈ (lieAnnihilator K L F).toSubmodule := by
    rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator]; ext y
    rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero, ← lie_skew z y,
      (LieModule.mem_maxTrivSubmodule K L L z).mp hz y, neg_zero, map_zero]
  rw [hbot, Submodule.mem_bot] at hz_ann
  exact (LieSubmodule.mem_bot _).mpr hz_ann

/-- Every non-abelian SMD-algebra (an $\mathrm{MD}_{\dim_K L}$-algebra) is indecomposable. -/
theorem IsMDkAlgebra.isIndecomposable_of_finrank {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (h : IsMDkAlgebra K L (Module.finrank K L)) :
    IsIndecomposable K L := by
  obtain ⟨hfin, -, hkpos, -, -⟩ := (isMDkAlgebra_iff K L).mp h
  refine ⟨Module.nontrivial_of_finrank_pos hkpos, fun hdec ↦ ?_⟩
  obtain ⟨I, A, hIA, -, -, hntA, -, habA⟩ := isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, h⟩
  have hcen : A ≤ center K L := le_center_of_isCompl_of_isLieAbelian hIA
  rw [h.center_eq_bot_of_finrank, le_bot_iff] at hcen
  exact (lieIdeal_ne_bot_iff_nontrivial (R := K) A).mpr hntA hcen

private theorem IsMDkAlgebra.exists_dual_coadjointOrbitDim_eq_and_derivedSeries_two_eq_zero
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {k : ℕ} (h : IsMDkAlgebra K L k) :
    ∃ F : Module.Dual K L, coadjointOrbitDim F = k ∧ ∀ z ∈ derivedSeries K L 2, F z = 0 := by
  obtain ⟨hfin, hsolv, -⟩ := (isMDkAlgebra_iff K L).mp h
  obtain ⟨w₀, hw₀1, hw₀2⟩ := IsConcreteLE.exists_of_lt
    (derivedSeries_succ_lt_of_isSolvable_of_ne_bot (R := K)
      (derivedSeries_one_ne_bot_of_not_isLieAbelian (R := K) h.not_isLieAbelian))
  obtain ⟨F, hFw₀, hFmap⟩ :=
    (derivedSeries K L 2).toSubmodule.exists_dual_map_eq_bot_of_notMem hw₀2 inferInstance
  refine ⟨F, h.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero
    (fun h0 ↦ hFw₀ (by simpa [restrictDerivedOne_apply] using LinearMap.congr_fun h0 ⟨w₀, hw₀1⟩)),
    fun z hz ↦ ?_⟩
  exact (Submodule.mem_bot K).mp (hFmap ▸ Submodule.mem_map_of_mem hz)

/-- For any $\mathrm{MD}_k$-algebra $L$ over $K$, $\dim_K L^2 \le \dim_K L - k$. -/
theorem IsMDkAlgebra.finrank_derivedSeries_two_le {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {k : ℕ} (h : IsMDkAlgebra K L k) :
    Module.finrank K (derivedSeries K L 2) ≤ Module.finrank K L - k := by
  have : FiniteDimensional K L := ((isMDkAlgebra_iff K L).mp h).1
  obtain ⟨F, hFk, hFzero⟩ := h.exists_dual_coadjointOrbitDim_eq_and_derivedSeries_two_eq_zero
  have hmono : Module.finrank K (derivedSeries K L 2) ≤
      Module.finrank K (lieAnnihilator K L F).toSubmodule :=
    Submodule.finrank_mono
      (lieIdeal_le_lieAnnihilator_of_forall_eq_zero (derivedSeries K L 2) F hFzero)
  have hsum := Submodule.finrank_quotient_add_finrank (lieAnnihilator K L F).toSubmodule
  rw [← coadjointOrbitDim_def, hFk] at hsum
  omega

/-- For any $\mathrm{MD}_k(n)$-algebra $L$ over $K$, $\dim_K L^2 \le n - k$. -/
theorem IsMDkNAlgebra.finrank_derivedSeries_two_le {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {k n : ℕ} (h : IsMDkNAlgebra K L k n) :
    Module.finrank K (derivedSeries K L 2) ≤ n - k := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff K L).mp h
  exact hn ▸ hMDk.finrank_derivedSeries_two_le

/-- For any $\mathrm{MD}_k$-algebra $L$ over $K$, the quotient $L / L^2$ is also an
$\mathrm{MD}_k$-algebra. -/
theorem IsMDkAlgebra.quotient_derivedSeries_two {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {k : ℕ} (h : IsMDkAlgebra K L k) :
    IsMDkAlgebra K (L ⧸ derivedSeries K L 2) k := by
  obtain ⟨hfin, hsolv, hkpos, -, horb⟩ := (isMDkAlgebra_iff K L).mp h
  let I₂ : LieIdeal K L := derivedSeries K L 2
  obtain ⟨F₀, hF₀k, hF₀zero⟩ := h.exists_dual_coadjointOrbitDim_eq_and_derivedSeries_two_eq_zero
  let Fbar₀ : Module.Dual K (L ⧸ I₂) := I₂.toSubmodule.liftQ F₀ (fun z hz ↦ hF₀zero z hz)
  have hFbar₀_comp : Fbar₀.comp (I₂.mkQ : L →ₗ[K] L ⧸ I₂) = F₀ := by ext x; rfl
  have hFbar₀_dim : coadjointOrbitDim Fbar₀ = k := by
    rw [← coadjointOrbitDim_eq_of_surjective_comp Fbar₀ I₂.surjective_mkQ hFbar₀_comp, hF₀k]
  refine (isMDkAlgebra_iff K (L ⧸ I₂)).mpr ⟨inferInstance, I₂.surjective_mkQ.lieAlgebra_isSolvable,
    hkpos, ⟨Fbar₀, hFbar₀_dim⟩, fun Fbar ↦ ?_⟩
  rw [← coadjointOrbitDim_eq_of_surjective_comp Fbar I₂.surjective_mkQ rfl]
  exact horb (Fbar.comp (I₂.mkQ : L →ₗ[K] L ⧸ I₂))

/-- For any $\mathrm{MD}_k$-algebra $L$ over $K$, the quotient $L / L^2$ is $1$-step solvable. -/
theorem IsMDkAlgebra.isStepSolvable_one_quotient_derivedSeries_two {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] {k : ℕ} (h : IsMDkAlgebra K L k) :
    IsStepSolvable K (L ⧸ derivedSeries K L 2) 1 := by
  let I₂ : LieIdeal K L := derivedSeries K L 2
  have hd2Q : derivedSeries K (L ⧸ I₂) 2 = ⊥ := by
    rw [← LieIdeal.derivedSeries_map_eq 2 I₂.surjective_mkQ, LieIdeal.map_eq_bot_iff, I₂.mkQ_ker]
  exact isStepSolvable_iff_derivedSeries_eq_bot.mpr
    ⟨derivedSeries_one_ne_bot_of_not_isLieAbelian h.quotient_derivedSeries_two.not_isLieAbelian,
      hd2Q⟩

end TheoremZeroAndThree

end Papers.arxiv_2108_08159
