module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.GroupTheory.Frattini
import Mathlib.Data.Nat.Squarefree

/-!
# Frattini-Like Subgroups, Transitive Generating Sets, and Normal Edge-Transitive Cayley Graphs

Foundational definitions and results from Sections 1–2 of Behnam Khosravi and Cheryl E. Praeger,
*Normal edge-transitive Cayley graphs and Frattini-like subgroups* (`arXiv:2102.10876v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_10876.IsInvClosedSet`, `Papers.arxiv_2102_10876.IsInvClosedGenSet`
* `Papers.arxiv_2102_10876.autSetStab`, `Papers.arxiv_2102_10876.IsAutSetStabInvariant`,
  `Papers.arxiv_2102_10876.invNormalProperSubgroups`,
  `Papers.arxiv_2102_10876.maxInvNormalProperSubgroups`, `Papers.arxiv_2102_10876.relFrattini`
* `Papers.arxiv_2102_10876.IsNormalCClosed`, `Papers.arxiv_2102_10876.normalCClosure`,
  `Papers.arxiv_2102_10876.isNormalCClosed_and_closure_sdiff_inter_relFrattini_eq_top`,
  `Papers.arxiv_2102_10876.relFrattini_coe_eq_nongenerating`
* `Papers.arxiv_2102_10876.frattini_le_relFrattini`,
  `Papers.arxiv_2102_10876.eq_iInf_conj_aut_of_mem_maxInvNormalProperSubgroups`,
  `Papers.arxiv_2102_10876.relFrattini_multiplicative_zmod_eq_zpowers_prod_primeFactors`,
  `Papers.arxiv_2102_10876.relFrattini_multiplicative_zmod_eq_bot_iff_squarefree`
* `Papers.arxiv_2102_10876.IsTransitiveGenSet`,
  `Papers.arxiv_2102_10876.isTransitiveGenSet_iff_forall_exists_eq_or_inv`,
  `Papers.arxiv_2102_10876.disjoint_relFrattini_of_isTransitiveGenSet`,
  `Papers.arxiv_2102_10876.exists_pos_card_inter_leftCoset_relFrattini`
* `Papers.arxiv_2102_10876.cayleyGraph`, `Papers.arxiv_2102_10876.cayleyNormalizer`,
  `Papers.arxiv_2102_10876.IsNormalEdgeTransitiveCayley`,
  `Papers.arxiv_2102_10876.isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet`,
  `Papers.arxiv_2102_10876.quotientConnSet`, `Papers.arxiv_2102_10876.IsNormCayCS`,
  `Papers.arxiv_2102_10876.isNormCayCS_quotientConnSet`

## Source correspondence

Corresponds to `main.tex` (Sections 1–2, lines 132–391):
* ``, ``, `` (lines 135–150): `IsInvClosedSet`,
  `IsInvClosedGenSet`, `autSetStab`, `IsAutSetStabInvariant`, `invNormalProperSubgroups`,
  `maxInvNormalProperSubgroups`, `relFrattini`, `bot_mem_invNormalProperSubgroups`,
  `maxInvNormalProperSubgroups_nonempty`, `relFrattini_mem_invNormalProperSubgroups`,
  `relFrattini_eq_bot_of_isSimpleGroup`.
* `` (Theorem 1.1, lines 153–167 & 348–356): `IsNormalCClosed`, `normalCClosure`,
  `isNormalCClosed_and_closure_sdiff_inter_relFrattini_eq_top`,
  `mem_relFrattini_iff_nongenerating`, `relFrattini_coe_eq_nongenerating`.
* Cayley graphs, Praeger Proposition 1(b) & Theorem 3, and $\mathsf{NormCayCS}$ (lines 171–186,
  434–435, 455–456): `cayleyGraph`, `rightRegSubgroup`, `autStabGraphSubgroup`,
  `cayleyNormalizer`, `IsNormalEdgeTransitiveCayley`,
  `isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet`, `quotientConnSet`,
  `isTransitiveGenSet_quotientConnSet`, `isNormalEdgeTransitiveCayley_quotientConnSet`,
  `isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups`,
  `invNormalProperSubgroups_quotient_eq_singleton_bot`, `IsNormCayCS`,
  `isNormCayCS_quotientConnSet`.
* `` (Lemma 2.1, lines 249–265): `frattini_le_relFrattini`,
  `eq_iInf_conj_aut_of_mem_maxInvNormalProperSubgroups`.
* `` (Example 2.2, lines 269–278): `characteristic_subgroup_multiplicative_zmod`,
  `isCoatom_subgroup_multiplicative_zmod_iff`,
  `mem_maxInvNormalProperSubgroups_multiplicative_zmod_iff`,
  `frattini_eq_relFrattini_multiplicative_zmod`,
  `relFrattini_multiplicative_zmod_eq_zpowers_prod_primeFactors`,
  `relFrattini_multiplicative_zmod_eq_bot_iff_squarefree`.
  (Example 2.4 (``) is formalized in
  `Papers.arxiv_2102_10876.AlmostSimpleExample`.)
* `` (Definition 2.1, lines 362–367): `IsTransitiveGenSet`,
  `isTransitiveGenSet_iff_forall_exists_eq_or_inv`.
* `` (Lemma 2.5, lines 371–390): `disjoint_relFrattini_of_isTransitiveGenSet`,
  `inter_relFrattini_eq_empty_of_isTransitiveGenSet`,
  `exists_pos_card_inter_leftCoset_relFrattini`,
  `exists_autSetStab_image_leftCoset_relFrattini_eq_or_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2102_10876

/-! ### 1. Inverse-Closed Subsets and Inverse-Closed Generating Sets -/

section InvClosed
variable {G H : Type*} [Group G] [Group H]

/-- A subset $C \subseteq G$ is an *inverse-closed subset* of $G \setminus \{1\}$ if $C$ is
nonempty, $1 \notin C$, and $c^{-1} \in C$ for every $c \in C$. -/
def IsInvClosedSet (C : Set G) : Prop :=
  C.Nonempty ∧ (1 : G) ∉ C ∧ ∀ ⦃c : G⦄, c ∈ C → c⁻¹ ∈ C

theorem isInvClosedSet_def (C : Set G) :
    IsInvClosedSet C = (C.Nonempty ∧ (1 : G) ∉ C ∧ ∀ ⦃c : G⦄, c ∈ C → c⁻¹ ∈ C) := rfl
@[simp, grind =] theorem isInvClosedSet_iff {C : Set G} :
    IsInvClosedSet C ↔ C.Nonempty ∧ (1 : G) ∉ C ∧ ∀ ⦃c : G⦄, c ∈ C → c⁻¹ ∈ C := Iff.rfl

theorem IsInvClosedSet.nonempty {C : Set G} (hC : IsInvClosedSet C) : C.Nonempty := hC.1
theorem IsInvClosedSet.one_notMem {C : Set G} (hC : IsInvClosedSet C) : (1 : G) ∉ C := hC.2.1
theorem IsInvClosedSet.inv_mem {C : Set G} (hC : IsInvClosedSet C) {c : G} (hc : c ∈ C) :
    c⁻¹ ∈ C := hC.2.2 hc
theorem IsInvClosedSet.ne_one_of_mem {C : Set G} (hC : IsInvClosedSet C) {c : G} (hc : c ∈ C) :
    c ≠ 1 := fun h1 ↦ hC.one_notMem (h1 ▸ hc)
theorem IsInvClosedSet.inv_mem_iff {C : Set G} (hC : IsInvClosedSet C) {c : G} :
    c⁻¹ ∈ C ↔ c ∈ C := ⟨fun h ↦ inv_inv c ▸ hC.inv_mem h, fun h ↦ hC.inv_mem h⟩

/-- Pointwise inversion identity $C^{-1} = C$ for an inverse-closed subset $C$. -/
theorem inv_eq_of_isInvClosedSet {C : Set G} (hC : IsInvClosedSet C) : C⁻¹ = C :=
  Set.ext fun _ ↦ hC.inv_mem_iff

theorem IsInvClosedSet.inv_eq {C : Set G} (hC : IsInvClosedSet C) : C⁻¹ = C :=
  inv_eq_of_isInvClosedSet hC

/-- Any group admitting an inverse-closed subset $C \subseteq G \setminus \{1\}$ is nontrivial. -/
theorem IsInvClosedSet.nontrivial {C : Set G} (hC : IsInvClosedSet C) : Nontrivial G :=
  let ⟨c, hc⟩ := hC.nonempty; ⟨c, 1, hC.ne_one_of_mem hc⟩

/-- Multiplicative group isomorphisms preserve `IsInvClosedSet`. -/
theorem IsInvClosedSet.image_mulEquiv {C : Set G} (hC : IsInvClosedSet C) (e : G ≃* H) :
    IsInvClosedSet (e '' C) := by
  refine ⟨hC.nonempty.image e, fun ⟨c, hc, h1⟩ ↦
    hC.ne_one_of_mem hc (e.injective (h1.trans (map_one e).symm)), ?_⟩
  rintro _ ⟨c, hc, rfl⟩; exact ⟨c⁻¹, hC.inv_mem hc, map_inv e c⟩

/-- A subset $C \subseteq G$ is an *inverse-closed generating set* for $G$ if $C$ is an
inverse-closed subset of $G \setminus \{1\}$ and $\langle C \rangle = G$. -/
def IsInvClosedGenSet (C : Set G) : Prop := IsInvClosedSet C ∧ Subgroup.closure C = ⊤

theorem isInvClosedGenSet_def (C : Set G) :
    IsInvClosedGenSet C = (IsInvClosedSet C ∧ Subgroup.closure C = ⊤) := rfl
@[simp, grind =] theorem isInvClosedGenSet_iff {C : Set G} :
    IsInvClosedGenSet C ↔ IsInvClosedSet C ∧ Subgroup.closure C = ⊤ := Iff.rfl

theorem IsInvClosedGenSet.isInvClosedSet {C : Set G} (hC : IsInvClosedGenSet C) :
    IsInvClosedSet C := hC.1
theorem IsInvClosedGenSet.closure_eq_top {C : Set G} (hC : IsInvClosedGenSet C) :
    Subgroup.closure C = ⊤ := hC.2
theorem IsInvClosedGenSet.nonempty {C : Set G} (hC : IsInvClosedGenSet C) : C.Nonempty :=
  hC.1.nonempty
theorem IsInvClosedGenSet.one_notMem {C : Set G} (hC : IsInvClosedGenSet C) : (1 : G) ∉ C :=
  hC.1.one_notMem
theorem IsInvClosedGenSet.inv_mem {C : Set G} (hC : IsInvClosedGenSet C) {c : G} (hc : c ∈ C) :
    c⁻¹ ∈ C := hC.1.inv_mem hc
theorem IsInvClosedGenSet.inv_eq {C : Set G} (hC : IsInvClosedGenSet C) : C⁻¹ = C := hC.1.inv_eq
theorem IsInvClosedGenSet.nontrivial {C : Set G} (hC : IsInvClosedGenSet C) : Nontrivial G :=
  hC.1.nontrivial
theorem IsInvClosedGenSet.isSymmetricGeneratingSet {C : Set G} (hC : IsInvClosedGenSet C) :
    Group.IsSymmetricGeneratingSet C := ⟨hC.inv_eq, hC.closure_eq_top⟩

/-- Multiplicative group isomorphisms preserve `IsInvClosedGenSet`. -/
theorem IsInvClosedGenSet.image_mulEquiv {C : Set G} (hC : IsInvClosedGenSet C) (e : G ≃* H) :
    IsInvClosedGenSet (e '' C) := by
  refine ⟨hC.isInvClosedSet.image_mulEquiv e, ?_⟩
  have himg : (e : G → H) '' C = e.toMonoidHom '' C := rfl
  rw [himg, ← MonoidHom.map_closure, hC.closure_eq_top]
  exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective

end InvClosed

/-! ### 2. Automorphism Setwise Stabilizer and the Relative Frattini Subgroup $\Phi(G; C)$ -/

/-- The subgroup $\mathrm{Aut}(G; C) \le \mathrm{Aut}(G)$ of group automorphisms fixing
$C \subseteq G$ setwise ($\sigma(C) = C$). -/
def autSetStab (G : Type*) [Group G] (C : Set G) : Subgroup (MulAut G) where
  carrier := {σ : MulAut G | σ '' C = C}
  mul_mem' {σ τ} hσ hτ := by
    change (σ * τ) '' C = C
    have hcomp : ((σ * τ : MulAut G) : G → G) = σ ∘ τ := rfl
    rw [hcomp, Set.image_comp, hτ, hσ]
  one_mem' := by exact Set.image_id C
  inv_mem' {σ} hσ := by change (σ⁻¹ : MulAut G) '' C = C; nth_rw 1 [← hσ]; ext x; simp

theorem autSetStab_def (G : Type*) [Group G] (C : Set G) :
    (autSetStab G C : Set (MulAut G)) = {σ : MulAut G | σ '' C = C} := rfl

section AutSetStabAPI
variable {G : Type*} [Group G]

@[simp, grind =] theorem mem_autSetStab_iff {C : Set G} {σ : MulAut G} :
    σ ∈ autSetStab G C ↔ σ '' C = C := Iff.rfl

theorem image_eq_of_mem_autSetStab {C : Set G} {σ : MulAut G} (hσ : σ ∈ autSetStab G C) :
    σ '' C = C := hσ
theorem apply_mem_of_mem_autSetStab {C : Set G} {σ : MulAut G} (hσ : σ ∈ autSetStab G C)
    {c : G} (hc : c ∈ C) : σ c ∈ C := hσ ▸ Set.mem_image_of_mem σ hc

theorem apply_mem_iff_of_mem_autSetStab {C : Set G} {σ : MulAut G}
    (hσ : σ ∈ autSetStab G C) {x : G} : σ x ∈ C ↔ x ∈ C :=
  ⟨fun hx ↦ by simpa using apply_mem_of_mem_autSetStab ((autSetStab G C).inv_mem hσ) hx,
    apply_mem_of_mem_autSetStab hσ⟩

/-- A subgroup $N \le G$ is *$\mathrm{Aut}(G; C)$-invariant* if $\sigma(N) = N$ for every
$\sigma \in \mathrm{Aut}(G; C)$. -/
def IsAutSetStabInvariant (C : Set G) (N : Subgroup G) : Prop :=
  ∀ σ ∈ autSetStab G C, N.map σ.toMonoidHom = N

theorem isAutSetStabInvariant_def (C : Set G) (N : Subgroup G) :
    IsAutSetStabInvariant C N = (∀ σ ∈ autSetStab G C, N.map σ.toMonoidHom = N) := rfl
@[simp, grind =] theorem isAutSetStabInvariant_iff {C : Set G} {N : Subgroup G} :
    IsAutSetStabInvariant C N ↔ ∀ σ ∈ autSetStab G C, N.map σ.toMonoidHom = N := Iff.rfl

theorem isAutSetStabInvariant_iff_forall_mem {C : Set G} {N : Subgroup G} :
    IsAutSetStabInvariant C N ↔ ∀ σ ∈ autSetStab G C, ∀ x : G, σ x ∈ N ↔ x ∈ N := by
  refine ⟨fun h σ hσ x ↦ ⟨fun hx ↦ ?_, fun hx ↦ h σ hσ ▸ Subgroup.mem_map_of_mem _ hx⟩,
    fun h σ hσ ↦ ?_⟩
  · simpa using (h σ⁻¹ ((autSetStab G C).inv_mem hσ) ▸ Subgroup.mem_map_of_mem _ hx : σ⁻¹ (σ x) ∈ N)
  · ext y; rw [Subgroup.mem_map]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (h σ hσ x).mpr hx,
      fun hy ↦ ⟨σ⁻¹ y, (h σ⁻¹ ((autSetStab G C).inv_mem hσ) y).mpr hy, by simp⟩⟩

theorem isAutSetStabInvariant_iff_forall_imp {C : Set G} {N : Subgroup G} :
    IsAutSetStabInvariant C N ↔ ∀ σ ∈ autSetStab G C, ∀ x ∈ N, σ x ∈ N := by
  rw [isAutSetStabInvariant_iff_forall_mem]
  refine ⟨fun h σ hσ x hx ↦ (h σ hσ x).mpr hx, fun h σ hσ x ↦ ⟨fun hx ↦ ?_, h σ hσ x⟩⟩
  simpa using h σ⁻¹ ((autSetStab G C).inv_mem hσ) (σ x) hx

/-- Every characteristic subgroup of $G$ is $\mathrm{Aut}(G; C)$-invariant for $C \subseteq G$. -/
theorem IsAutSetStabInvariant.of_characteristic (C : Set G) (N : Subgroup G)
    [hN : N.Characteristic] : IsAutSetStabInvariant C N :=
  fun σ _ ↦ Subgroup.characteristic_iff_map_eq.mp hN σ

theorem isAutSetStabInvariant_bot (C : Set G) :
    IsAutSetStabInvariant C (⊥ : Subgroup G) := IsAutSetStabInvariant.of_characteristic C ⊥
theorem isAutSetStabInvariant_top (C : Set G) :
    IsAutSetStabInvariant C (⊤ : Subgroup G) := IsAutSetStabInvariant.of_characteristic C ⊤

theorem IsAutSetStabInvariant.inf {C : Set G} {M N : Subgroup G}
    (hM : IsAutSetStabInvariant C M) (hN : IsAutSetStabInvariant C N) :
    IsAutSetStabInvariant C (M ⊓ N) := by
  rw [isAutSetStabInvariant_iff_forall_imp] at hM hN ⊢
  exact fun σ hσ x ⟨hxM, hxN⟩ ↦ ⟨hM σ hσ x hxM, hN σ hσ x hxN⟩

theorem isAutSetStabInvariant_biInf {ι : Type*} {C : Set G} {S : Set ι} {F : ι → Subgroup G}
    (hF : ∀ i ∈ S, IsAutSetStabInvariant C (F i)) : IsAutSetStabInvariant C (⨅ i ∈ S, F i) := by
  rw [isAutSetStabInvariant_iff_forall_imp]
  intro σ hσ x hx; simp only [Subgroup.mem_iInf] at hx ⊢
  exact fun i hi ↦ isAutSetStabInvariant_iff_forall_imp.mp (hF i hi) σ hσ x (hx i hi)

end AutSetStabAPI

/-- The family $\mathcal{A}(G; C)$ of proper normal $\mathrm{Aut}(G; C)$-invariant subgroups of
$G$. -/
def invNormalProperSubgroups (G : Type*) [Group G] (C : Set G) : Set (Subgroup G) :=
  {N : Subgroup G | N.Normal ∧ N ≠ ⊤ ∧ IsAutSetStabInvariant C N}

theorem invNormalProperSubgroups_def (G : Type*) [Group G] (C : Set G) :
    invNormalProperSubgroups G C =
      {N : Subgroup G | N.Normal ∧ N ≠ ⊤ ∧ IsAutSetStabInvariant C N} := rfl
@[simp, grind =] theorem mem_invNormalProperSubgroups_iff {G : Type*} [Group G] {C : Set G}
    {N : Subgroup G} :
    N ∈ invNormalProperSubgroups G C ↔ N.Normal ∧ N ≠ ⊤ ∧ IsAutSetStabInvariant C N := Iff.rfl

/-- In any nontrivial group $G$, the trivial subgroup $\bot$ belongs to $\mathcal{A}(G; C)$. -/
theorem bot_mem_invNormalProperSubgroups (G : Type*) [Group G] [Nontrivial G] (C : Set G) :
    ⊥ ∈ invNormalProperSubgroups G C :=
  ⟨Subgroup.normal_bot, bot_ne_top, isAutSetStabInvariant_bot C⟩

/-- In a simple group $G$, $\mathcal{A}(G; C) = \{\bot\}$. -/
theorem invNormalProperSubgroups_eq_singleton_bot_of_isSimpleGroup (G : Type*) [Group G]
    [IsSimpleGroup G] (C : Set G) : invNormalProperSubgroups G C = {⊥} := by
  ext N; rw [mem_invNormalProperSubgroups_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hNorm, hNeTop, _⟩ ↦ hNorm.eq_bot_or_eq_top.resolve_right hNeTop,
    fun h ↦ h ▸ bot_mem_invNormalProperSubgroups G C⟩

/-- The subset $\mathcal{A}_{\max}(G; C) \subseteq \mathcal{A}(G; C)$ of inclusion-maximal proper
normal $\mathrm{Aut}(G; C)$-invariant subgroups of $G$. -/
def maxInvNormalProperSubgroups (G : Type*) [Group G] (C : Set G) : Set (Subgroup G) :=
  {N : Subgroup G | Maximal (· ∈ invNormalProperSubgroups G C) N}

theorem maxInvNormalProperSubgroups_def (G : Type*) [Group G] (C : Set G) :
    maxInvNormalProperSubgroups G C =
      {N : Subgroup G | Maximal (· ∈ invNormalProperSubgroups G C) N} := rfl
@[simp, grind =] theorem mem_maxInvNormalProperSubgroups_iff {G : Type*} [Group G] {C : Set G}
    {N : Subgroup G} :
    N ∈ maxInvNormalProperSubgroups G C ↔ Maximal (· ∈ invNormalProperSubgroups G C) N := Iff.rfl

theorem mem_maxInvNormalProperSubgroups_iff_forall_eq {G : Type*} [Group G] {C : Set G}
    {N : Subgroup G} :
    N ∈ maxInvNormalProperSubgroups G C ↔ N ∈ invNormalProperSubgroups G C ∧
      ∀ ⦃M : Subgroup G⦄, M ∈ invNormalProperSubgroups G C → N ≤ M → M = N := by
  rw [mem_maxInvNormalProperSubgroups_iff, Maximal]
  exact and_congr_right' (forall₂_congr fun _ _ ↦
    ⟨fun h hNM ↦ le_antisymm (h hNM) hNM, fun h hNM ↦ (h hNM).le⟩)

/-- In a finite group $G$, every $N \in \mathcal{A}(G; C)$ is contained in some
$M \in \mathcal{A}_{\max}(G; C)$. -/
theorem exists_le_mem_maxInvNormalProperSubgroups {G : Type*} [Group G] [Finite G] {C : Set G}
    {N : Subgroup G} (hN : N ∈ invNormalProperSubgroups G C) :
    ∃ M ∈ maxInvNormalProperSubgroups G C, N ≤ M :=
  let ⟨M, hNM, hMax⟩ := (Set.toFinite (invNormalProperSubgroups G C)).exists_le_maximal hN
  ⟨M, hMax, hNM⟩

/-- For any nontrivial finite group $G$ and subset $C \subseteq G$, $\mathcal{A}_{\max}(G; C)$ is
nonempty. -/
theorem maxInvNormalProperSubgroups_nonempty {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (C : Set G) : (maxInvNormalProperSubgroups G C).Nonempty :=
  let ⟨M, hM, _⟩ :=
    exists_le_mem_maxInvNormalProperSubgroups (bot_mem_invNormalProperSubgroups G C)
  ⟨M, hM⟩

/-- In a simple group $G$, $\mathcal{A}_{\max}(G; C) = \{\bot\}$. -/
theorem maxInvNormalProperSubgroups_eq_singleton_bot_of_isSimpleGroup (G : Type*) [Group G]
    [IsSimpleGroup G] (C : Set G) : maxInvNormalProperSubgroups G C = {⊥} := by
  ext N; rw [mem_maxInvNormalProperSubgroups_iff_forall_eq,
    invNormalProperSubgroups_eq_singleton_bot_of_isSimpleGroup]; simp [eq_comm]

/-- The Frattini-like subgroup $\Phi(G; C) = \bigcap_{N \in \mathcal{A}_{\max}(G; C)} N$. -/
def relFrattini (G : Type*) [Group G] (C : Set G) : Subgroup G :=
  ⨅ N ∈ maxInvNormalProperSubgroups G C, N

theorem relFrattini_def (G : Type*) [Group G] (C : Set G) :
    relFrattini G C = ⨅ N ∈ maxInvNormalProperSubgroups G C, N := rfl
@[simp, grind =] theorem mem_relFrattini_iff {G : Type*} [Group G] {C : Set G} {x : G} :
    x ∈ relFrattini G C ↔ ∀ N ∈ maxInvNormalProperSubgroups G C, x ∈ N := by simp [relFrattini]

theorem relFrattini_le_of_mem_maxInvNormalProperSubgroups {G : Type*} [Group G] {C : Set G}
    {N : Subgroup G} (hN : N ∈ maxInvNormalProperSubgroups G C) : relFrattini G C ≤ N :=
  biInf_le _ hN

/-- Normality instance for the relative Frattini subgroup $\Phi(G; C) \trianglelefteq G$. -/
instance instNormalRelFrattini (G : Type*) [Group G] (C : Set G) : (relFrattini G C).Normal := by
  rw [relFrattini_def]
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun hN ↦ hN.prop.1

/-- The relative Frattini subgroup $\Phi(G; C)$ is normal in $G$. -/
theorem relFrattini_normal (G : Type*) [Group G] (C : Set G) : (relFrattini G C).Normal :=
  inferInstance

/-- The relative Frattini subgroup $\Phi(G; C)$ is $\mathrm{Aut}(G; C)$-invariant. -/
theorem relFrattini_isAutSetStabInvariant (G : Type*) [Group G] (C : Set G) :
    IsAutSetStabInvariant C (relFrattini G C) :=
  isAutSetStabInvariant_biInf fun _ hN ↦ hN.prop.2.2

/-- In any nontrivial finite group $G$, $\Phi(G; C)$ is a proper subgroup of $G$. -/
theorem relFrattini_ne_top {G : Type*} [Group G] [Finite G] [Nontrivial G] (C : Set G) :
    relFrattini G C ≠ ⊤ :=
  let ⟨_, hN⟩ := maxInvNormalProperSubgroups_nonempty (G := G) C
  fun htop ↦
    hN.prop.2.1 (top_le_iff.mp (htop ▸ relFrattini_le_of_mem_maxInvNormalProperSubgroups hN))

/-- In any nontrivial finite group $G$, $\Phi(G; C) \in \mathcal{A}(G; C)$. -/
theorem relFrattini_mem_invNormalProperSubgroups {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (C : Set G) : relFrattini G C ∈ invNormalProperSubgroups G C :=
  ⟨relFrattini_normal G C, relFrattini_ne_top C, relFrattini_isAutSetStabInvariant G C⟩

/-- In any simple group $G$, $\Phi(G; C) = \bot$. -/
@[simp] theorem relFrattini_eq_bot_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (C : Set G) : relFrattini G C = ⊥ := by
  rw [relFrattini_def, maxInvNormalProperSubgroups_eq_singleton_bot_of_isSimpleGroup]; simp

/-! ### 3. Normal $C$-Closed Subsets, Normal $C$-Closure, and Non-Generating Characterization -/

section NormalCClosure
variable {G : Type*} [Group G]

/-- A subset $X \subseteq G$ is *normal $C$-closed* if $(x^g)^\sigma = \sigma(g^{-1} x g) \in X$
for all $x \in X$, $g \in G$, and $\sigma \in \mathrm{Aut}(G; C)$. -/
def IsNormalCClosed (C X : Set G) : Prop :=
  ∀ ⦃x : G⦄, x ∈ X → ∀ (g : G), ∀ σ ∈ autSetStab G C, σ (g⁻¹ * x * g) ∈ X

theorem isNormalCClosed_def (C X : Set G) :
    IsNormalCClosed C X =
      (∀ ⦃x : G⦄, x ∈ X → ∀ (g : G), ∀ σ ∈ autSetStab G C, σ (g⁻¹ * x * g) ∈ X) := rfl
@[simp, grind =] theorem isNormalCClosed_iff {C X : Set G} :
    IsNormalCClosed C X ↔
      ∀ ⦃x : G⦄, x ∈ X → ∀ (g : G), ∀ σ ∈ autSetStab G C, σ (g⁻¹ * x * g) ∈ X := Iff.rfl

theorem isNormalCClosed_iff_conj {C X : Set G} :
    IsNormalCClosed C X ↔
      ∀ ⦃x : G⦄, x ∈ X → ∀ (g : G), ∀ σ ∈ autSetStab G C, σ (g * x * g⁻¹) ∈ X :=
  ⟨fun h _ hx g σ hσ ↦ by simpa using h hx g⁻¹ σ hσ,
    fun h _ hx g σ hσ ↦ by simpa using h hx g⁻¹ σ hσ⟩

theorem isNormalCClosed_coe_of_normal_of_isAutSetStabInvariant {C : Set G} {N : Subgroup G}
    [hNorm : N.Normal] (hInv : IsAutSetStabInvariant C N) :
    IsNormalCClosed C (N : Set G) := fun x hx g σ hσ ↦
  isAutSetStabInvariant_iff_forall_imp.mp hInv σ hσ _ (by simpa using hNorm.conj_mem x hx g⁻¹)

theorem isNormalCClosed_coe_relFrattini (C : Set G) :
    IsNormalCClosed C (relFrattini G C : Set G) :=
  isNormalCClosed_coe_of_normal_of_isAutSetStabInvariant (relFrattini_isAutSetStabInvariant G C)

theorem IsNormalCClosed.sdiff {C X Y : Set G} (hX : IsNormalCClosed C X)
    (hY : IsNormalCClosed C Y) : IsNormalCClosed C (X \ Y) := by
  intro x ⟨hxX, hxY⟩ g σ hσ
  refine ⟨hX hxX g σ hσ, fun hyY ↦ hxY ?_⟩
  have hback := hY hyY (σ g⁻¹) σ⁻¹ ((autSetStab G C).inv_mem hσ)
  have heq : (σ⁻¹ : MulAut G) ((σ g⁻¹)⁻¹ * σ (g⁻¹ * x * g) * σ g⁻¹) = x := by
    simp only [map_mul, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply]; group
  exact heq ▸ hback

theorem normal_closure_of_isNormalCClosed {C Y : Set G} (hY : IsNormalCClosed C Y) :
    (Subgroup.closure Y).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hle : Subgroup.closure Y ≤ (Subgroup.closure Y).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun y hy ↦ by
      change g * y * g⁻¹ ∈ Subgroup.closure Y
      exact Subgroup.subset_closure
        (isNormalCClosed_iff_conj.mp hY hy g 1 (autSetStab G C).one_mem)
  exact hle hx

theorem isAutSetStabInvariant_closure_of_isNormalCClosed {C Y : Set G}
    (hY : IsNormalCClosed C Y) : IsAutSetStabInvariant C (Subgroup.closure Y) := by
  rw [isAutSetStabInvariant_iff_forall_imp]
  intro σ hσ x hx
  have hle : Subgroup.closure Y ≤ (Subgroup.closure Y).comap σ.toMonoidHom :=
    (Subgroup.closure_le _).mpr fun y hy ↦ by
      change σ y ∈ Subgroup.closure Y
      simpa using Subgroup.subset_closure (hY hy 1 σ hσ)
  exact hle hx

/-- The *normal $C$-closure* of $X \subseteq G$, consisting of all elements
$\sigma(g^{-1} x g)$ with $x \in X$, $g \in G$, and $\sigma \in \mathrm{Aut}(G; C)$. -/
def normalCClosure (C X : Set G) : Set G :=
  {y : G | ∃ x ∈ X, ∃ (g : G), ∃ σ ∈ autSetStab G C, y = σ (g⁻¹ * x * g)}

theorem normalCClosure_def (C X : Set G) :
    normalCClosure C X =
      {y : G | ∃ x ∈ X, ∃ (g : G), ∃ σ ∈ autSetStab G C, y = σ (g⁻¹ * x * g)} := rfl
@[simp, grind =] theorem mem_normalCClosure_iff {C X : Set G} {y : G} :
    y ∈ normalCClosure C X ↔
      ∃ x ∈ X, ∃ (g : G), ∃ σ ∈ autSetStab G C, y = σ (g⁻¹ * x * g) := Iff.rfl

theorem subset_normalCClosure (C X : Set G) : X ⊆ normalCClosure C X :=
  fun x hx ↦ ⟨x, hx, 1, (1 : MulAut G), (autSetStab G C).one_mem, by simp⟩

theorem isNormalCClosed_normalCClosure (C X : Set G) :
    IsNormalCClosed C (normalCClosure C X) := by
  rintro _ ⟨x, hx, g₁, σ₁, hσ₁, rfl⟩ g₂ σ₂ hσ₂
  refine ⟨x, hx, g₁ * σ₁⁻¹ g₂, σ₂ * σ₁, (autSetStab G C).mul_mem hσ₂ hσ₁, ?_⟩
  simp only [MulAut.mul_apply, map_mul, map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]; group

theorem normalCClosure_eq_self_of_isNormalCClosed {C X : Set G} (hX : IsNormalCClosed C X) :
    normalCClosure C X = X := by
  refine Set.Subset.antisymm ?_ (subset_normalCClosure C X)
  rintro _ ⟨x, hx, g, σ, hσ, rfl⟩; exact hX hx g σ hσ

/-- Removing all elements of $\Phi(G; C)$ from a normal $C$-closed generating set $X$ of a finite
group $G$ yields another normal $C$-closed generating set of $G$. -/
theorem isNormalCClosed_and_closure_sdiff_inter_relFrattini_eq_top [Finite G] {C X : Set G}
    (hX_closed : IsNormalCClosed C X) (hX_gen : Subgroup.closure X = ⊤) :
    IsNormalCClosed C (X \ (X ∩ (relFrattini G C : Set G))) ∧
      Subgroup.closure (X \ (X ∩ (relFrattini G C : Set G))) = ⊤ := by
  have hsdiff_eq : X \ (X ∩ (relFrattini G C : Set G)) = X \ (relFrattini G C : Set G) := by
    ext z; simp
  have hY_closed : IsNormalCClosed C (X \ (X ∩ (relFrattini G C : Set G))) :=
    hsdiff_eq ▸ hX_closed.sdiff (isNormalCClosed_coe_relFrattini C)
  refine ⟨hY_closed, ?_⟩
  by_contra hK_ne
  obtain ⟨N, hN, hKN⟩ := exists_le_mem_maxInvNormalProperSubgroups
    ⟨normal_closure_of_isNormalCClosed hY_closed, hK_ne,
      isAutSetStabInvariant_closure_of_isNormalCClosed hY_closed⟩
  have hX_sub : X ⊆ (N : Set G) := fun x hx ↦ by
    by_cases hxΦ : x ∈ relFrattini G C
    · exact relFrattini_le_of_mem_maxInvNormalProperSubgroups hN hxΦ
    · exact hKN (Subgroup.subset_closure ⟨hx, fun h ↦ hxΦ h.2⟩)
  exact hN.prop.2.1 (top_le_iff.mp (hX_gen ▸ (Subgroup.closure_le N).mpr hX_sub))

/-- Elementwise characterization of $\Phi(G; C)$ in a finite group $G$ via normal $C$-closures. -/
theorem mem_relFrattini_iff_nongenerating [Finite G] {C : Set G} {y : G} :
    y ∈ relFrattini G C ↔
      ∀ X : Set G, Subgroup.closure (normalCClosure C (X ∪ {y})) = ⊤ →
        Subgroup.closure (normalCClosure C X) = ⊤ := by
  refine ⟨fun hy X hgen ↦ ?_, fun hy ↦ mem_relFrattini_iff.mpr fun N hN ↦ ?_⟩
  · set Z := normalCClosure C (X ∪ {y})
    have hZ := (isNormalCClosed_and_closure_sdiff_inter_relFrattini_eq_top
      (isNormalCClosed_normalCClosure C (X ∪ {y})) hgen).2
    have hsub : Z \ (Z ∩ (relFrattini G C : Set G)) ⊆ normalCClosure C X := by
      rintro z ⟨⟨x, hx, g, σ, hσ, rfl⟩, hz_not⟩
      rcases hx with hxX | rfl
      · exact ⟨x, hxX, g, σ, hσ, rfl⟩
      · exact (hz_not ⟨⟨x, Or.inr rfl, g, σ, hσ, rfl⟩,
          isNormalCClosed_coe_relFrattini C hy g σ hσ⟩).elim
    exact top_le_iff.mp (hZ ▸ Subgroup.closure_mono hsub)
  · by_contra hyN
    set M := Subgroup.closure (normalCClosure C ((N : Set G) ∪ {y}))
    have hNM : N ≤ M := by
      rw [← Subgroup.closure_eq N]
      exact Subgroup.closure_mono (Set.subset_union_left.trans (subset_normalCClosure C _))
    have hyM : y ∈ M := Subgroup.subset_closure (subset_normalCClosure C _ (Or.inr rfl))
    have hM_top : M = ⊤ := by
      by_contra hM_ne
      exact hyN (((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
        ⟨normal_closure_of_isNormalCClosed (isNormalCClosed_normalCClosure _ _), hM_ne,
          isAutSetStabInvariant_closure_of_isNormalCClosed (isNormalCClosed_normalCClosure _ _)⟩
        hNM) ▸ hyM)
    have hN_gen : Subgroup.closure (normalCClosure C (N : Set G)) = ⊤ := hy (N : Set G) hM_top
    have hN_closed : normalCClosure C (N : Set G) = (N : Set G) :=
      normalCClosure_eq_self_of_isNormalCClosed
        (@isNormalCClosed_coe_of_normal_of_isAutSetStabInvariant G _ C N hN.prop.1 hN.prop.2.2)
    rw [hN_closed, Subgroup.closure_eq] at hN_gen; exact hN.prop.2.1 hN_gen

/-- Set-level characterization of $\Phi(G; C)$ as elements omissible from normal $C$-closures. -/
theorem relFrattini_coe_eq_nongenerating [Finite G] (C : Set G) :
    (relFrattini G C : Set G) =
      {y : G | ∀ X : Set G, Subgroup.closure (normalCClosure C (X ∪ {y})) = ⊤ →
        Subgroup.closure (normalCClosure C X) = ⊤} :=
  Set.ext fun _ ↦ mem_relFrattini_iff_nongenerating

end NormalCClosure

/-! ### 4. Comparison with the Classical Frattini Subgroup $\Phi(G)$ and Concrete Examples -/

section FrattiniComparison
variable {G : Type*} [Group G]

private lemma mem_map_conj_inv_map_aut_iff {M : Subgroup G} {g : G} {σ : MulAut G} {x : G} :
    x ∈ (M.map (MulAut.conj g⁻¹).toMonoidHom).map σ.toMonoidHom ↔ g * σ⁻¹ x * g⁻¹ ∈ M := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  refine ⟨?_, fun hm ↦ ⟨g⁻¹ * (g * σ⁻¹ x * g⁻¹) * g, ⟨g * σ⁻¹ x * g⁻¹, hm, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have heq : g * (σ⁻¹ : MulAut G) (σ (g⁻¹ * m * g)) * g⁻¹ = m := by
      rw [MulAut.inv_apply, MulEquiv.symm_apply_apply]; group
    rwa [heq]
  · have heq : g⁻¹ * (g * (σ⁻¹ : MulAut G) x * g⁻¹) * g = (σ⁻¹ : MulAut G) x := by group
    rw [heq, MulAut.inv_apply, MulEquiv.apply_symm_apply]

/-- For $N \in \mathcal{A}_{\max}(G; C)$ contained in a maximal proper subgroup $M < G$,
$N = \bigcap_{g \in G, \sigma \in \mathrm{Aut}(G; C)} (M^g)^\sigma$. -/
theorem eq_iInf_conj_aut_of_mem_maxInvNormalProperSubgroups {C : Set G} {N M : Subgroup G}
    (hN : N ∈ maxInvNormalProperSubgroups G C) (hM : IsCoatom M) (hNM : N ≤ M) :
    N = ⨅ (g : G) (σ : autSetStab G C),
      (M.map (MulAut.conj g⁻¹).toMonoidHom).map σ.1.toMonoidHom := by
  set K : Subgroup G := ⨅ (g : G) (σ : autSetStab G C),
    (M.map (MulAut.conj g⁻¹).toMonoidHom).map σ.1.toMonoidHom
  have hmem_K : ∀ x : G, x ∈ K ↔ ∀ (g : G) (σ : autSetStab G C), g * σ.1⁻¹ x * g⁻¹ ∈ M := by
    intro x; simp only [K, Subgroup.mem_iInf, mem_map_conj_inv_map_aut_iff]
  have hK_norm : K.Normal := ⟨fun x hx h ↦ (hmem_K _).mpr fun g σ ↦ by
    have hspec := (hmem_K x).mp hx (g * σ.1⁻¹ h) σ
    have heq : (g * (σ.1⁻¹ : MulAut G) h) * (σ.1⁻¹ : MulAut G) x *
        (g * (σ.1⁻¹ : MulAut G) h)⁻¹ = g * (σ.1⁻¹ : MulAut G) (h * x * h⁻¹) * g⁻¹ := by
      simp only [map_mul, map_inv]; group
    exact heq ▸ hspec⟩
  have hK_ne_top : K ≠ ⊤ := fun htop ↦
    hM.1 (top_le_iff.mp (htop ▸ fun x hx ↦ by simpa using (hmem_K x).mp hx 1 1))
  have hK_inv : IsAutSetStabInvariant C K :=
    isAutSetStabInvariant_iff_forall_imp.mpr fun τ hτ x hx ↦ (hmem_K _).mpr fun g σ ↦ by
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, MulAut.mul_apply] using
        (hmem_K x).mp hx g (⟨τ, hτ⟩⁻¹ * σ)
  have hNK : N ≤ K := fun x hx ↦ (hmem_K x).mpr fun g σ ↦
    hNM (hN.prop.1.conj_mem _ (isAutSetStabInvariant_iff_forall_imp.mp hN.prop.2.2 σ.1⁻¹
      ((autSetStab G C).inv_mem σ.2) x hx) g)
  exact ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
    ⟨hK_norm, hK_ne_top, hK_inv⟩ hNK).symm

/-- For every finite group $G$ and subset $C \subseteq G$, $\Phi(G) \le \Phi(G; C)$. -/
theorem frattini_le_relFrattini [Finite G] (C : Set G) : frattini G ≤ relFrattini G C := by
  rw [relFrattini_def]
  refine le_iInf₂ fun N hN ↦ ?_
  obtain ⟨M, hM_coatom, hNM⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN.prop.2.1
  rw [eq_iInf_conj_aut_of_mem_maxInvNormalProperSubgroups hN hM_coatom hNM]
  refine le_iInf₂ fun g σ ↦ frattini_le_coatom ?_
  let e : Subgroup G ≃o Subgroup G := (σ.1 * MulAut.conj g⁻¹).mapSubgroup
  have himg : (M.map (MulAut.conj g⁻¹).toMonoidHom).map σ.1.toMonoidHom = e M := by
    ext x; simp [e, Subgroup.mem_map, MulAut.mul_apply]
  rw [himg]; exact (OrderIso.isCoatom_iff e M).mpr hM_coatom

end FrattiniComparison

section CyclicZMod

/-- Every subgroup of $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ is characteristic. -/
theorem characteristic_subgroup_multiplicative_zmod (n : ℕ)
    (H : Subgroup (Multiplicative (ZMod n))) : H.Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro σ x hx
  have hgen : ∀ y : Multiplicative (ZMod n), ∃ m : ℤ, Multiplicative.ofAdd 1 ^ m = y := fun y ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · let z : ℤ := Multiplicative.toAdd y
      exact ⟨z, Multiplicative.toAdd.injective (by change (z : ℤ) • (1 : ℤ) = z; exact zsmul_one z)⟩
    · have : NeZero n := ⟨hn0⟩
      exact ⟨(Multiplicative.toAdd y).val, Multiplicative.toAdd.injective (by simp)⟩
  obtain ⟨k, hk⟩ := hgen (σ⁻¹ (Multiplicative.ofAdd 1))
  obtain ⟨m, hm⟩ := hgen (σ x)
  have hx_eq : x = (σ x) ^ k := by
    calc x = σ⁻¹ (σ x) := by simp
      _ = σ⁻¹ (Multiplicative.ofAdd 1 ^ m) := by rw [hm]
      _ = (Multiplicative.ofAdd 1 ^ k) ^ m := by rw [map_zpow, hk]
      _ = (Multiplicative.ofAdd 1 ^ m) ^ k := by rw [← zpow_mul, ← zpow_mul, mul_comm]
      _ = (σ x) ^ k := by rw [hm]
  exact hx_eq ▸ H.zpow_mem hx k

private lemma mem_zpowers_ofAdd_iff_dvd_val {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : Multiplicative (ZMod n)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (d : ZMod n)) ↔
      d ∣ (Multiplicative.toAdd x).val := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
  · have hmod : ((Multiplicative.toAdd x).val : ZMod n) = (q * d : ℤ) := by
      simpa [zsmul_eq_mul, Int.cast_mul] using congrArg Multiplicative.toAdd hq.symm
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, Int.ModEq] at hmod
    have hsub : (n : ℤ) ∣ ((Multiplicative.toAdd x).val : ℤ) - q * d :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    exact Int.ofNat_dvd.mp
      (by simpa using dvd_add (dvd_trans (Int.ofNat_dvd.mpr hd) hsub) (dvd_mul_left (d : ℤ) q))
  · apply Multiplicative.toAdd.injective
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hq]; simp [mul_comm]

private lemma zpowers_ofAdd_le_iff_dvd {n d₁ : ℕ} [NeZero n] (hd₁ : d₁ ∣ n) (d₂ : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd (d₂ : ZMod n)) ≤
      Subgroup.zpowers (Multiplicative.ofAdd (d₁ : ZMod n)) ↔ d₁ ∣ d₂ := by
  rw [Subgroup.zpowers_le, mem_zpowers_ofAdd_iff_dvd_val hd₁]
  change d₁ ∣ ((d₂ : ZMod n)).val ↔ d₁ ∣ d₂; rw [ZMod.val_natCast, Nat.dvd_mod_iff hd₁]

private lemma exists_dvd_eq_zpowers_ofAdd {n : ℕ} [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n))) :
    ∃ d : ℕ, d ∣ n ∧ H = Subgroup.zpowers (Multiplicative.ofAdd (d : ZMod n)) := by
  obtain ⟨⟨g, hgH⟩, hgen⟩ := (Subgroup.isCyclic H).exists_generator
  let k : ℕ := (Multiplicative.toAdd g).val
  have hg_eq : g = Multiplicative.ofAdd (k : ZMod n) :=
    Multiplicative.toAdd.injective (ZMod.natCast_zmod_val _).symm
  have hH_eq : H = Subgroup.zpowers (Multiplicative.ofAdd (k : ZMod n)) := by
    rw [← hg_eq]; ext x
    exact ⟨fun hx ↦ let ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨x, hx⟩)
      ⟨m, congrArg Subtype.val hm⟩,
      fun hx ↦ let ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx; hm ▸ H.zpow_mem hgH m⟩
  refine ⟨Nat.gcd k n, Nat.gcd_dvd_right k n, le_antisymm ?_ ?_⟩
  · rw [hH_eq, zpowers_ofAdd_le_iff_dvd (Nat.gcd_dvd_right k n) k]; exact Nat.gcd_dvd_left k n
  · rw [hH_eq, Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
    refine ⟨Nat.gcdA k n, Multiplicative.toAdd.injective ?_⟩
    have hcast : ((Nat.gcd k n : ℕ) : ZMod n) = (Nat.gcdA k n : ℤ) • (k : ZMod n) := by
      simpa [zsmul_eq_mul, mul_comm] using
        congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab k n)
    simpa using hcast.symm

/-- For $n \ge 2$, the maximal proper subgroups of $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$
are precisely $\langle a^p \rangle$ for prime divisors $p \mid n$. -/
theorem isCoatom_subgroup_multiplicative_zmod_iff {n : ℕ} (hn : 2 ≤ n)
    {M : Subgroup (Multiplicative (ZMod n))} :
    IsCoatom M ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      M = Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have htop_eq : (⊤ : Subgroup (Multiplicative (ZMod n))) =
      Subgroup.zpowers (Multiplicative.ofAdd ((1 : ℕ) : ZMod n)) := by
    ext x; exact ⟨fun _ ↦ Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd x).val,
      Multiplicative.toAdd.injective (by simp)⟩, fun _ ↦ Subgroup.mem_top x⟩
  refine ⟨fun hM ↦ ?_, ?_⟩
  · obtain ⟨d, hdn, rfl⟩ := exists_dvd_eq_zpowers_ofAdd M
    let p : ℕ := d.minFac
    have hp : p.Prime := Nat.minFac_prime fun h1 ↦ hM.1 (by rw [htop_eq, h1])
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpn : p ∣ n := dvd_trans hpd hdn
    have hp_ne_top : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod n)) ≠ ⊤ := fun htop ↦
      hp.ne_one (Nat.dvd_one.mp ((zpowers_ofAdd_le_iff_dvd hpn 1).mp (htop_eq ▸ htop).ge))
    exact ⟨p, hp, hpn, by
      by_contra hne
      exact hp_ne_top (hM.2 _ (lt_of_le_of_ne ((zpowers_ofAdd_le_iff_dvd hpn d).mpr hpd) hne))⟩
  · rintro ⟨p, hp, hpn, rfl⟩
    refine ⟨fun htop ↦ hp.ne_one (Nat.dvd_one.mp
      ((zpowers_ofAdd_le_iff_dvd hpn 1).mp (htop_eq ▸ htop).ge)), fun K hlt ↦ ?_⟩
    obtain ⟨d, hdn, rfl⟩ := exists_dvd_eq_zpowers_ofAdd K
    rcases hp.eq_one_or_self_of_dvd d ((zpowers_ofAdd_le_iff_dvd hdn p).mp hlt.le) with rfl | rfl
    · exact htop_eq.symm
    · exact (lt_irrefl _ hlt).elim

/-- For $n \ge 2$ and any $C \subseteq \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$, the
maximal normal $\mathrm{Aut}(G; C)$-invariant proper subgroups are $\langle a^p \rangle$ ($p \mid n$
prime). -/
theorem mem_maxInvNormalProperSubgroups_multiplicative_zmod_iff {n : ℕ} (hn : 2 ≤ n)
    (C : Set (Multiplicative (ZMod n))) {M : Subgroup (Multiplicative (ZMod n))} :
    M ∈ maxInvNormalProperSubgroups (Multiplicative (ZMod n)) C ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        M = Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod n)) := by
  have hall : ∀ K : Subgroup (Multiplicative (ZMod n)),
      K ∈ invNormalProperSubgroups (Multiplicative (ZMod n)) C ↔ K ≠ ⊤ := fun K ↦
    let hchar := characteristic_subgroup_multiplicative_zmod n K
    ⟨fun h ↦ h.2.1, fun hne ↦ ⟨@Subgroup.normal_of_characteristic _ _ K hchar, hne,
      @IsAutSetStabInvariant.of_characteristic _ _ C K hchar⟩⟩
  rw [← isCoatom_subgroup_multiplicative_zmod_iff hn,
    mem_maxInvNormalProperSubgroups_iff_forall_eq]
  simp only [hall, IsCoatom]
  refine and_congr_right fun _ ↦ ⟨fun h b hlt ↦ ?_, fun h b hb hle ↦ ?_⟩
  · by_contra hb_top; exact hlt.ne' (h hb_top hlt.le)
  · by_contra hne; exact hb (h _ (lt_of_le_of_ne hle (Ne.symm hne)))

/-- On $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ ($n \ge 2$), $\Phi(G) = \Phi(G; C)$ for
every subset $C$. -/
theorem frattini_eq_relFrattini_multiplicative_zmod {n : ℕ} (hn : 2 ≤ n)
    (C : Set (Multiplicative (ZMod n))) :
    frattini (Multiplicative (ZMod n)) = relFrattini (Multiplicative (ZMod n)) C := by
  ext x; simp only [frattini, Order.radical, relFrattini, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  exact forall_congr' fun _ ↦ imp_congr_left ((isCoatom_subgroup_multiplicative_zmod_iff hn).trans
    (mem_maxInvNormalProperSubgroups_multiplicative_zmod_iff hn C).symm)

/-- Explicit radical generator formula
$\Phi(G; C) = \langle a^{\prod_{p \in \mathrm{primeFactors}(n)} p} \rangle$ on
$\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ ($n \ge 2$). -/
theorem relFrattini_multiplicative_zmod_eq_zpowers_prod_primeFactors {n : ℕ} (hn : 2 ≤ n)
    (C : Set (Multiplicative (ZMod n))) :
    relFrattini (Multiplicative (ZMod n)) C =
      Subgroup.zpowers (Multiplicative.ofAdd ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have hrad_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  ext x; rw [mem_relFrattini_iff, mem_zpowers_ofAdd_iff_dvd_val hrad_dvd]
  simp only [mem_maxInvNormalProperSubgroups_multiplicative_zmod_iff hn C]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hk0 : (Multiplicative.toAdd x).val = 0
    · rw [hk0]; exact dvd_zero _
    · rw [Nat.prod_primeFactors_dvd_iff hk0]
      intro p hp_mem
      obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hp_mem
      have hxp := hx (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod n))) ⟨p, hp, hpn, rfl⟩
      rw [mem_zpowers_ofAdd_iff_dvd_val hpn] at hxp
      exact Nat.mem_primeFactors.mpr ⟨hp, hxp, hk0⟩
  · rintro hrad M ⟨p, hp, hpn, rfl⟩
    rw [mem_zpowers_ofAdd_iff_dvd_val hpn]
    exact dvd_trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)) hrad

/-- On $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ ($n \ge 2$), $\Phi(G; C) = \bot$ if and
only if $n$ is squarefree. -/
theorem relFrattini_multiplicative_zmod_eq_bot_iff_squarefree {n : ℕ} (hn : 2 ≤ n)
    (C : Set (Multiplicative (ZMod n))) :
    relFrattini (Multiplicative (ZMod n)) C = ⊥ ↔ Squarefree n := by
  have : NeZero n := ⟨by omega⟩
  have hbot_eq : (⊥ : Subgroup (Multiplicative (ZMod n))) =
      Subgroup.zpowers (Multiplicative.ofAdd (n : ZMod n)) := by ext x; simp
  rw [relFrattini_multiplicative_zmod_eq_zpowers_prod_primeFactors hn C, ← le_bot_iff, hbot_eq,
    zpowers_ofAdd_le_iff_dvd dvd_rfl _]
  exact ⟨fun hdvd ↦ Nat.dvd_antisymm hdvd (Nat.prod_primeFactors_dvd n) ▸
    Nat.squarefree_prod_primeFactors n, fun hsq ↦ by rw [Nat.prod_primeFactors_of_squarefree hsq]⟩

end CyclicZMod

/-! ### 5. Transitive Inverse-Closed Generating Sets and Coset Intersection Properties -/

section TransitiveGenSets
variable {G H : Type*} [Group G] [Group H]

/-- An inverse-closed generating set $C$ for a group $G$ is *transitive* if either
$\mathrm{Aut}(G; C)$ acts transitively on $C$, or $C = C_+ \cup C_-$ is the disjoint union of two
$\mathrm{Aut}(G; C)$-orbits $C_+$ and $C_- = C_+^{-1}$. -/
def IsTransitiveGenSet (C : Set G) : Prop :=
  IsInvClosedGenSet C ∧
    ((∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∨
      ∃ Cpos Cneg : Set G, C = Cpos ∪ Cneg ∧ Disjoint Cpos Cneg ∧ Cneg = Cpos⁻¹ ∧
        (∃ x ∈ Cpos, Cpos = {y : G | ∃ σ ∈ autSetStab G C, σ x = y}) ∧
        (∃ x ∈ Cneg, Cneg = {y : G | ∃ σ ∈ autSetStab G C, σ x = y}))

theorem isTransitiveGenSet_def (C : Set G) :
    IsTransitiveGenSet C =
      (IsInvClosedGenSet C ∧
        ((∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∨
          ∃ Cpos Cneg : Set G, C = Cpos ∪ Cneg ∧ Disjoint Cpos Cneg ∧ Cneg = Cpos⁻¹ ∧
            (∃ x ∈ Cpos, Cpos = {y : G | ∃ σ ∈ autSetStab G C, σ x = y}) ∧
            (∃ x ∈ Cneg, Cneg = {y : G | ∃ σ ∈ autSetStab G C, σ x = y}))) := rfl
@[simp, grind =] theorem isTransitiveGenSet_iff {C : Set G} :
    IsTransitiveGenSet C ↔
      IsInvClosedGenSet C ∧
        ((∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∨
          ∃ Cpos Cneg : Set G, C = Cpos ∪ Cneg ∧ Disjoint Cpos Cneg ∧ Cneg = Cpos⁻¹ ∧
            (∃ x ∈ Cpos, Cpos = {y : G | ∃ σ ∈ autSetStab G C, σ x = y}) ∧
            (∃ x ∈ Cneg, Cneg = {y : G | ∃ σ ∈ autSetStab G C, σ x = y})) := Iff.rfl

theorem IsTransitiveGenSet.isInvClosedGenSet {C : Set G} (hC : IsTransitiveGenSet C) :
    IsInvClosedGenSet C := hC.1
theorem IsTransitiveGenSet.isInvClosedSet {C : Set G} (hC : IsTransitiveGenSet C) :
    IsInvClosedSet C := hC.1.isInvClosedSet
theorem IsTransitiveGenSet.closure_eq_top {C : Set G} (hC : IsTransitiveGenSet C) :
    Subgroup.closure C = ⊤ := hC.1.closure_eq_top
theorem IsTransitiveGenSet.nontrivial {C : Set G} (hC : IsTransitiveGenSet C) : Nontrivial G :=
  hC.1.nontrivial

private lemma orbit_trans {C : Set G} {x a b : G}
    (ha : a ∈ {y : G | ∃ σ ∈ autSetStab G C, σ x = y})
    (hb : b ∈ {y : G | ∃ σ ∈ autSetStab G C, σ x = y}) :
    ∃ σ ∈ autSetStab G C, σ a = b := by
  obtain ⟨σ₁, hσ₁, rfl⟩ := ha; obtain ⟨σ₂, hσ₂, rfl⟩ := hb
  exact ⟨σ₂ * σ₁⁻¹, (autSetStab G C).mul_mem hσ₂ ((autSetStab G C).inv_mem hσ₁),
    by simp [MulAut.mul_apply]⟩

/-- Equivalence of `IsTransitiveGenSet C` with $\mathrm{Aut}(G; C)$-transitivity on inverse pairs:
for every $c, c' \in C$, some $\sigma \in \mathrm{Aut}(G; C)$ maps $c'$ to $c$ or $c^{-1}$. -/
theorem isTransitiveGenSet_iff_forall_exists_eq_or_inv {C : Set G} :
    IsTransitiveGenSet C ↔
      IsInvClosedGenSet C ∧ ∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c' = c ∨ σ c' = c⁻¹ := by
  refine ⟨fun ⟨hC, hOr⟩ ↦ ⟨hC, fun c hc c' hc' ↦ ?_⟩, fun ⟨hC, hPair⟩ ↦ ⟨hC, ?_⟩⟩
  · rcases hOr with hTrans | ⟨Cpos, Cneg, hUnion, _, hInvEq, ⟨x₁, _, hOrb₁⟩, ⟨x₂, _, hOrb₂⟩⟩
    · obtain ⟨σ, hσ, hEq⟩ := hTrans c' hc' c hc; exact ⟨σ, hσ, Or.inl hEq⟩
    · rcases (hUnion ▸ hc : c ∈ Cpos ∪ Cneg) with hcPos | hcNeg
      · have hcinvNeg : c⁻¹ ∈ Cneg := by rw [hInvEq]; exact Set.inv_mem_inv.mpr hcPos
        rcases (hUnion ▸ hc' : c' ∈ Cpos ∪ Cneg) with hc'Pos | hc'Neg
        · obtain ⟨σ, hσ, hEq⟩ := orbit_trans (hOrb₁ ▸ hc'Pos) (hOrb₁ ▸ hcPos)
          exact ⟨σ, hσ, Or.inl hEq⟩
        · obtain ⟨σ, hσ, hEq⟩ := orbit_trans (hOrb₂ ▸ hc'Neg) (hOrb₂ ▸ hcinvNeg)
          exact ⟨σ, hσ, Or.inr hEq⟩
      · have hcinvPos : c⁻¹ ∈ Cpos := Set.mem_inv.mp (hInvEq ▸ hcNeg)
        rcases (hUnion ▸ hc' : c' ∈ Cpos ∪ Cneg) with hc'Pos | hc'Neg
        · obtain ⟨σ, hσ, hEq⟩ := orbit_trans (hOrb₁ ▸ hc'Pos) (hOrb₁ ▸ hcinvPos)
          exact ⟨σ, hσ, Or.inr hEq⟩
        · obtain ⟨σ, hσ, hEq⟩ := orbit_trans (hOrb₂ ▸ hc'Neg) (hOrb₂ ▸ hcNeg)
          exact ⟨σ, hσ, Or.inl hEq⟩
  · obtain ⟨c₀, hc₀⟩ := hC.nonempty
    let Cpos : Set G := {y : G | ∃ σ ∈ autSetStab G C, σ c₀ = y}
    let Cneg : Set G := {y : G | ∃ σ ∈ autSetStab G C, σ c₀⁻¹ = y}
    have hInvEq : Cneg = Cpos⁻¹ := by
      ext y; simp only [Cneg, Cpos, Set.mem_inv, Set.mem_ofPred_eq, map_inv]
      exact exists_congr fun _ ↦ and_congr_right'
        ⟨fun h ↦ inv_inj.mp (h.trans (inv_inv y).symm), fun h ↦ by rw [h, inv_inv]⟩
    have hUnion : C = Cpos ∪ Cneg := by
      ext y; refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨σ, hσ, hEq | hEq⟩ := hPair c₀ hc₀ y hy
        · exact Or.inl ⟨σ⁻¹, (autSetStab G C).inv_mem hσ, by rw [← hEq]; simp⟩
        · exact Or.inr ⟨σ⁻¹, (autSetStab G C).inv_mem hσ, by rw [← hEq]; simp⟩
      · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
        · exact apply_mem_of_mem_autSetStab hσ hc₀
        · exact apply_mem_of_mem_autSetStab hσ (hC.inv_mem hc₀)
    by_cases hsame : c₀⁻¹ ∈ Cpos
    · left
      have hC_eq : C = Cpos := by
        refine hUnion.trans (Set.union_eq_self_of_subset_right ?_)
        rintro _ ⟨σ, hσ, rfl⟩; obtain ⟨τ, hτ, hτeq⟩ := hsame
        exact ⟨σ * τ, (autSetStab G C).mul_mem hσ hτ, by rw [MulAut.mul_apply, hτeq]⟩
      intro c hc c' hc'; rw [hC_eq] at hc hc'; exact orbit_trans hc hc'
    · right
      refine ⟨Cpos, Cneg, hUnion, Set.disjoint_left.mpr ?_, hInvEq,
        ⟨c₀, ⟨1, (autSetStab G C).one_mem, rfl⟩, rfl⟩,
        ⟨c₀⁻¹, ⟨1, (autSetStab G C).one_mem, rfl⟩, rfl⟩⟩
      rintro y ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, hEq⟩
      exact hsame ⟨σ₂⁻¹ * σ₁, (autSetStab G C).mul_mem ((autSetStab G C).inv_mem hσ₂) hσ₁,
        by rw [MulAut.mul_apply, ← hEq]; simp⟩

/-- Multiplicative group isomorphisms preserve `IsTransitiveGenSet`. -/
theorem IsTransitiveGenSet.image_mulEquiv {C : Set G} (hC : IsTransitiveGenSet C) (e : G ≃* H) :
    IsTransitiveGenSet (e '' C) := by
  rw [isTransitiveGenSet_iff_forall_exists_eq_or_inv] at hC ⊢
  refine ⟨hC.1.image_mulEquiv e, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  obtain ⟨σ, hσ, hEq⟩ := hC.2 c hc c' hc'
  let τ : MulAut H := (e.symm.trans σ).trans e
  have hτ : τ ∈ autSetStab H (e '' C) := by
    rw [mem_autSetStab_iff]; ext y; simp only [Set.mem_image, τ, MulEquiv.trans_apply]
    refine ⟨?_, fun ⟨x, hx, hy⟩ ↦ ⟨e (σ⁻¹ x),
      ⟨σ⁻¹ x, apply_mem_of_mem_autSetStab ((autSetStab G C).inv_mem hσ) hx, rfl⟩, by simp [hy]⟩⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨σ x, apply_mem_of_mem_autSetStab hσ (by simpa using hx), by simp⟩
  exact ⟨τ, hτ, hEq.imp (fun h1 ↦ by simp [τ, h1]) (fun h2 ↦ by simp [τ, h2])⟩

/-- If $C$ is a transitive inverse-closed generating set of $G$, then $C$ is disjoint from every
$N \in \mathcal{A}(G; C)$. -/
theorem disjoint_of_isTransitiveGenSet_of_mem_invNormalProperSubgroups {C : Set G}
    (hC : IsTransitiveGenSet C) {N : Subgroup G} (hN : N ∈ invNormalProperSubgroups G C) :
    Disjoint C (N : Set G) := by
  rw [Set.disjoint_left]; intro c hcC hcN
  have hsub : C ⊆ (N : Set G) := fun c' hc' ↦ by
    obtain ⟨σ, hσ, hEq | hEq⟩ :=
      (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 c' hc' c hcC
    · exact hEq ▸ isAutSetStabInvariant_iff_forall_imp.mp hN.2.2 σ hσ c hcN
    · have hmem := isAutSetStabInvariant_iff_forall_imp.mp hN.2.2 σ hσ c hcN
      rw [hEq] at hmem; exact inv_inv c' ▸ N.inv_mem hmem
  exact hN.2.1 (top_le_iff.mp (hC.closure_eq_top ▸ (Subgroup.closure_le N).mpr hsub))

/-- For any finite group $G$ with transitive inverse-closed generating set $C$, $C$ and
$\Phi(G; C)$ are disjoint. -/
theorem disjoint_relFrattini_of_isTransitiveGenSet [Finite G] {C : Set G}
    (hC : IsTransitiveGenSet C) : Disjoint C (relFrattini G C : Set G) :=
  have := hC.nontrivial
  disjoint_of_isTransitiveGenSet_of_mem_invNormalProperSubgroups hC
    (relFrattini_mem_invNormalProperSubgroups C)

/-- Set-intersection formulation $C \cap \Phi(G; C) = \emptyset$ for transitive $C$. -/
theorem inter_relFrattini_eq_empty_of_isTransitiveGenSet [Finite G] {C : Set G}
    (hC : IsTransitiveGenSet C) : C ∩ (relFrattini G C : Set G) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (disjoint_relFrattini_of_isTransitiveGenSet hC)

private lemma leftCoset_eq_of_mem {N : Subgroup G} {y c : G}
    (hc : c ∈ (y * ·) '' (N : Set G)) : (c * ·) '' (N : Set G) = (y * ·) '' (N : Set G) := by
  obtain ⟨n₀, hn₀, rfl⟩ := hc; ext z; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨n, hn, hz⟩ ↦ ⟨n₀ * n, N.mul_mem hn₀ hn, by rw [← mul_assoc, hz]⟩,
    fun ⟨n, hn, hz⟩ ↦ ⟨n₀⁻¹ * n, N.mul_mem (N.inv_mem hn₀) hn,
      by rw [← mul_assoc, mul_inv_cancel_right, hz]⟩⟩

private lemma leftCoset_inv_eq_of_normal {N : Subgroup G} [hNorm : N.Normal] {y c : G}
    (hc : c ∈ (y * ·) '' (N : Set G)) : (c⁻¹ * ·) '' (N : Set G) = (y⁻¹ * ·) '' (N : Set G) := by
  obtain ⟨n₀, hn₀, rfl⟩ := hc
  exact leftCoset_eq_of_mem ⟨y * n₀⁻¹ * y⁻¹, hNorm.conj_mem n₀⁻¹ (N.inv_mem hn₀) y, by group⟩

private lemma inv_image_leftCoset_of_normal {N : Subgroup G} [hNorm : N.Normal] (c : G) :
    ((c * ·) '' (N : Set G))⁻¹ = (c⁻¹ * ·) '' (N : Set G) := by
  ext z; simp only [Set.mem_inv, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨n, hn, hz⟩ ↦ ⟨c * n⁻¹ * c⁻¹, hNorm.conj_mem n⁻¹ (N.inv_mem hn) c, ?_⟩,
    fun ⟨n, hn, hz⟩ ↦ ⟨c⁻¹ * n⁻¹ * c, by simpa using hNorm.conj_mem n⁻¹ (N.inv_mem hn) c⁻¹,
      by rw [← hz]; group⟩⟩
  have hz' : z = (c * n)⁻¹ := inv_inj.mp (by rw [inv_inv, hz])
  rw [hz']; group

/-- If $C$ is a transitive inverse-closed generating set of $G$ and both $C \cap y\Phi(G; C)$ and
$C \cap y'\Phi(G; C)$ are nonempty, then some $\sigma \in \mathrm{Aut}(G; C)$ maps
$y'\Phi(G; C)$ to either $y\Phi(G; C)$ or $y^{-1}\Phi(G; C)$. -/
theorem exists_autSetStab_image_leftCoset_relFrattini_eq_or_inv {C : Set G}
    (hC : IsTransitiveGenSet C) {y y' : G}
    (hy : (C ∩ ((y * ·) '' (relFrattini G C : Set G))).Nonempty)
    (hy' : (C ∩ ((y' * ·) '' (relFrattini G C : Set G))).Nonempty) :
    ∃ σ ∈ autSetStab G C,
      σ '' ((y' * ·) '' (relFrattini G C : Set G)) = (y * ·) '' (relFrattini G C : Set G) ∨
        σ '' ((y' * ·) '' (relFrattini G C : Set G)) = (y⁻¹ * ·) '' (relFrattini G C : Set G) := by
  obtain ⟨c, hcC, hcCos⟩ := hy; obtain ⟨c', hc'C, hc'Cos⟩ := hy'
  obtain ⟨σ, hσ, hEq⟩ :=
    (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 c hcC c' hc'C
  have hcos_sigma : σ '' ((y' * ·) '' (relFrattini G C : Set G)) =
      (σ c' * ·) '' (relFrattini G C : Set G) := by
    rw [← leftCoset_eq_of_mem hc'Cos]; ext z; simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨σ n, (isAutSetStabInvariant_iff_forall_mem.mp
        (relFrattini_isAutSetStabInvariant G C) σ hσ n).mpr hn, (map_mul σ c' n).symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨c' * σ⁻¹ m, ⟨σ⁻¹ m, (isAutSetStabInvariant_iff_forall_mem.mp
        (relFrattini_isAutSetStabInvariant G C) σ⁻¹ ((autSetStab G C).inv_mem hσ) m).mpr hm,
        rfl⟩, by simp [map_mul]⟩
  refine ⟨σ, hσ, ?_⟩
  rcases hEq with h1 | h2
  · exact Or.inl (by rw [hcos_sigma, h1, leftCoset_eq_of_mem hcCos])
  · exact Or.inr (by rw [hcos_sigma, h2, leftCoset_inv_eq_of_normal hcCos])

/-- For any finite group $G$ with transitive inverse-closed generating set $C$, there is an
integer $\ell > 0$ such that $|C \cap y\Phi(G; C)| \in \{0, \ell\}$ for every $y \in G$. -/
theorem exists_pos_card_inter_leftCoset_relFrattini [Finite G] {C : Set G}
    (hC : IsTransitiveGenSet C) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ y : G,
      Nat.card ↥(C ∩ ((y * ·) '' (relFrattini G C : Set G))) ∈ ({0, ℓ} : Set ℕ) := by
  obtain ⟨c₀, hc₀⟩ := hC.isInvClosedGenSet.nonempty
  set S₀ : Set G := C ∩ ((c₀ * ·) '' (relFrattini G C : Set G))
  have hc₀_S₀ : c₀ ∈ S₀ := ⟨hc₀, 1, (relFrattini G C).one_mem, mul_one c₀⟩
  have : Nonempty ↥S₀ := ⟨⟨c₀, hc₀_S₀⟩⟩
  refine ⟨Nat.card ↥S₀, Nat.card_pos, fun y ↦ ?_⟩
  by_cases hy : (C ∩ ((y * ·) '' (relFrattini G C : Set G))).Nonempty
  · right; rw [Set.mem_singleton_iff]
    obtain ⟨σ, hσ, hOrb⟩ :=
      exists_autSetStab_image_leftCoset_relFrattini_eq_or_inv hC ⟨c₀, hc₀_S₀⟩ hy
    have hcard_eq : Nat.card ↥(C ∩ ((y * ·) '' (relFrattini G C : Set G))) =
        Nat.card ↥(C ∩ (σ '' ((y * ·) '' (relFrattini G C : Set G)))) := by
      have himg : σ '' (C ∩ ((y * ·) '' (relFrattini G C : Set G))) =
          C ∩ (σ '' ((y * ·) '' (relFrattini G C : Set G))) := by
        rw [Set.image_inter σ.injective, image_eq_of_mem_autSetStab hσ]
      rw [← himg]; exact Nat.card_congr (Equiv.Set.image σ _ σ.injective)
    rw [hcard_eq]
    rcases hOrb with hEq | hInv
    · rw [hEq]
    · rw [hInv]
      have hinv_set : S₀⁻¹ = C ∩ ((c₀⁻¹ * ·) '' (relFrattini G C : Set G)) := by
        rw [Set.inter_inv, hC.isInvClosedSet.inv_eq, inv_image_leftCoset_of_normal]
      rw [← hinv_set]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.1⁻¹, Set.mem_inv.mp x.2⟩
          invFun := fun x ↦ ⟨x.1⁻¹, Set.inv_mem_inv.mpr x.2⟩
          left_inv := fun x ↦ by exact Subtype.ext (inv_inv x.1)
          right_inv := fun x ↦ by exact Subtype.ext (inv_inv x.1) }
  · left; rw [Set.not_nonempty_iff_eq_empty.mp hy]; simp

end TransitiveGenSets

/-! ### 6. Cayley Graphs, Normalizers, Normal Edge-Transitivity, and Normal Quotients -/

/-- The undirected Cayley graph $\mathrm{Cay}(G; C)$ of $G$ with connection set $C \subseteq G$. -/
abbrev cayleyGraph (G : Type*) [Group G] (C : Set G) : SimpleGraph G :=
  SimpleGraph.rightCayley C

theorem cayleyGraph_def (G : Type*) [Group G] (C : Set G) :
    cayleyGraph G C = SimpleGraph.rightCayley C := rfl

/-- Right-regular group homomorphism $g \mapsto \rho_{g^{-1}}$ from $G$ into
$\mathrm{Aut}(\mathrm{Cay}(G; C))$. -/
def rightRegHom (G : Type*) [Group G] (C : Set G) :
    G →* (cayleyGraph G C ≃g cayleyGraph G C) where
  toFun g := SimpleGraph.rightCayleyMulRightIso C g⁻¹
  map_one' := by ext x; simp
  map_mul' g h := by ext x; change x * (g * h)⁻¹ = (x * h⁻¹) * g⁻¹; rw [mul_inv_rev, mul_assoc]

theorem rightRegHom_def (G : Type*) [Group G] (C : Set G) (g : G) :
    rightRegHom G C g = SimpleGraph.rightCayleyMulRightIso C g⁻¹ := rfl
@[simp, grind =] theorem rightRegHom_apply_apply {G : Type*} [Group G] (C : Set G) (g x : G) :
    rightRegHom G C g x = x * g⁻¹ := rfl

theorem rightRegHom_injective (G : Type*) [Group G] (C : Set G) :
    Function.Injective (rightRegHom G C) := fun g h heq ↦ by
  have h1 : rightRegHom G C g 1 = rightRegHom G C h 1 := congrArg (fun φ ↦ φ 1) heq
  rwa [rightRegHom_apply_apply, rightRegHom_apply_apply, one_mul, one_mul, inv_inj] at h1

/-- The right-regular subgroup
$G_R = \{\rho_g \mid g \in G\} \le \mathrm{Aut}(\mathrm{Cay}(G; C))$. -/
def rightRegSubgroup (G : Type*) [Group G] (C : Set G) :
    Subgroup (cayleyGraph G C ≃g cayleyGraph G C) := (rightRegHom G C).range

theorem rightRegSubgroup_def (G : Type*) [Group G] (C : Set G) :
    rightRegSubgroup G C = (rightRegHom G C).range := rfl

/-- Canonical embedding of $\mathrm{Aut}(G; C)$ into $\mathrm{Aut}(\mathrm{Cay}(G; C))$. -/
def autStabGraphHom (G : Type*) [Group G] (C : Set G) :
    autSetStab G C →* (cayleyGraph G C ≃g cayleyGraph G C) where
  toFun σ :=
    { toEquiv := σ.1.toEquiv
      map_rel_iff' {u v} := by
        change (SimpleGraph.rightCayley C).Adj (σ.1 u) (σ.1 v) ↔
          (SimpleGraph.rightCayley C).Adj u v
        simp only [SimpleGraph.rightCayley_adj_iff_mul_inv, σ.1.injective.ne_iff,
          ← map_inv, ← map_mul, apply_mem_iff_of_mem_autSetStab σ.2] }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =] theorem autStabGraphHom_apply_apply {G : Type*} [Group G] (C : Set G)
    (σ : autSetStab G C) (x : G) : autStabGraphHom G C σ x = σ.1 x := rfl

theorem autStabGraphHom_injective (G : Type*) [Group G] (C : Set G) :
    Function.Injective (autStabGraphHom G C) := fun _ _ heq ↦ by
  ext x; exact congrArg (fun φ ↦ φ x) heq

/-- Image subgroup of $\mathrm{Aut}(G; C)$ inside $\mathrm{Aut}(\mathrm{Cay}(G; C))$. -/
def autStabGraphSubgroup (G : Type*) [Group G] (C : Set G) :
    Subgroup (cayleyGraph G C ≃g cayleyGraph G C) := (autStabGraphHom G C).range

theorem autStabGraphSubgroup_def (G : Type*) [Group G] (C : Set G) :
    autStabGraphSubgroup G C = (autStabGraphHom G C).range := rfl

theorem rightRegSubgroup_inf_autStabGraphSubgroup (G : Type*) [Group G] (C : Set G) :
    rightRegSubgroup G C ⊓ autStabGraphSubgroup G C = ⊥ := by
  rw [eq_bot_iff]; rintro φ ⟨⟨g, rfl⟩, ⟨σ, hσ⟩⟩
  have h1 : autStabGraphHom G C σ 1 = rightRegHom G C g 1 := congrArg (fun ψ ↦ ψ 1) hσ
  rw [autStabGraphHom_apply_apply, map_one, rightRegHom_apply_apply, one_mul] at h1
  rw [inv_eq_one.mp h1.symm, map_one]; exact Subgroup.one_mem ⊥

/-- The Cayley normalizer subgroup
$N(G; C) = G_R \rtimes \mathrm{Aut}(G; C) \le \mathrm{Aut}(\mathrm{Cay}(G; C))$. -/
def cayleyNormalizer (G : Type*) [Group G] (C : Set G) :
    Subgroup (cayleyGraph G C ≃g cayleyGraph G C) :=
  rightRegSubgroup G C ⊔ autStabGraphSubgroup G C

theorem cayleyNormalizer_def (G : Type*) [Group G] (C : Set G) :
    cayleyNormalizer G C = rightRegSubgroup G C ⊔ autStabGraphSubgroup G C := rfl

private lemma sym2_map_aut_mul {V : Type*} {Γ : SimpleGraph V} (α β : Γ ≃g Γ) (e : Sym2 V) :
    Sym2.map (⇑(α * β)) e = Sym2.map ⇑α (Sym2.map ⇑β e) := Sym2.ind (fun _ _ ↦ rfl) e

private lemma sym2_map_aut_inv {V : Type*} {Γ : SimpleGraph V} (α : Γ ≃g Γ) (e : Sym2 V) :
    Sym2.map (⇑(α⁻¹)) (Sym2.map ⇑α e) = e := Sym2.ind (fun _ _ ↦ by simp [Sym2.map_mk]) e

section NormalEdgeTransitiveCayley
variable {G : Type*} [Group G]

theorem cayleyGraph_adj_iff_mul_inv_mem {C : Set G} (hC : IsInvClosedSet C) {g h : G} :
    (cayleyGraph G C).Adj g h ↔ g * h⁻¹ ∈ C := by
  rw [SimpleGraph.rightCayley_adj_of_symm hC.inv_eq]
  refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hmem ↦ ⟨?_, ?_⟩⟩
  · have hinv := hC.inv_mem hmem; rwa [mul_inv_rev, inv_inv] at hinv
  · rintro rfl; exact hC.one_notMem (by simpa using hmem)
  · have hinv := hC.inv_mem hmem; rwa [mul_inv_rev, inv_inv] at hinv

theorem cayleyGraph_adj_iff_rev_mul_inv_mem {C : Set G} (hC : IsInvClosedSet C) {g h : G} :
    (cayleyGraph G C).Adj g h ↔ h * g⁻¹ ∈ C := by
  rw [cayleyGraph_adj_iff_mul_inv_mem hC, ← hC.inv_mem_iff, mul_inv_rev, inv_inv]

theorem connected_cayleyGraph_of_isInvClosedGenSet {C : Set G} (hC : IsInvClosedGenSet C) :
    (cayleyGraph G C).Connected :=
  SimpleGraph.connected_rightCayley hC.isSymmetricGeneratingSet

@[simp, grind =] theorem mem_rightRegSubgroup_iff {C : Set G}
    {φ : cayleyGraph G C ≃g cayleyGraph G C} :
    φ ∈ rightRegSubgroup G C ↔ ∃ g : G, SimpleGraph.rightCayleyMulRightIso C g = φ := by
  rw [rightRegSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa [rightRegHom_def] using hg⟩⟩

@[simp, grind =] theorem mem_autStabGraphSubgroup_iff {C : Set G}
    {φ : cayleyGraph G C ≃g cayleyGraph G C} :
    φ ∈ autStabGraphSubgroup G C ↔ ∃ σ : autSetStab G C, autStabGraphHom G C σ = φ :=
  MonoidHom.mem_range

theorem autStabGraphHom_conj_rightCayleyMulRightIso (C : Set G) (σ : autSetStab G C) (g : G) :
    autStabGraphHom G C σ * SimpleGraph.rightCayleyMulRightIso C g *
      (autStabGraphHom G C σ)⁻¹ = SimpleGraph.rightCayleyMulRightIso C (σ.1 g) := by
  ext x; change σ.1 ((σ.1⁻¹ x) * g) = x * σ.1 g
  rw [map_mul, MulAut.inv_apply, MulEquiv.apply_symm_apply]

@[simp, grind =] theorem mem_cayleyNormalizer_iff {C : Set G}
    {φ : cayleyGraph G C ≃g cayleyGraph G C} :
    φ ∈ cayleyNormalizer G C ↔
      ∃ (g : G) (σ : autSetStab G C),
        SimpleGraph.rightCayleyMulRightIso C g * autStabGraphHom G C σ = φ := by
  let S : Subgroup (cayleyGraph G C ≃g cayleyGraph G C) :=
    { carrier := {ψ | ∃ (g : G) (σ : autSetStab G C),
        SimpleGraph.rightCayleyMulRightIso C g * autStabGraphHom G C σ = ψ}
      one_mem' := ⟨1, 1, by ext x; simp⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, σ₁, rfl⟩ ⟨g₂, σ₂, rfl⟩; refine ⟨σ₁.1 g₂ * g₁, σ₁ * σ₂, ?_⟩
        ext x; change σ₁.1 (σ₂.1 x) * (σ₁.1 g₂ * g₁) = (σ₁.1 (σ₂.1 x * g₂)) * g₁
        rw [map_mul, mul_assoc]
      inv_mem' := by
        rintro _ ⟨g, σ, rfl⟩; refine ⟨σ.1⁻¹ g⁻¹, σ⁻¹, ?_⟩
        symm; apply mul_eq_one_iff_inv_eq.mp; ext x
        change σ.1 ((σ.1⁻¹ x) * σ.1⁻¹ g⁻¹) * g = x
        simp only [map_mul, MulAut.inv_apply, MulEquiv.apply_symm_apply, inv_mul_cancel_right] }
  have hEq : cayleyNormalizer G C = S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro φ hφ; obtain ⟨g, rfl⟩ := mem_rightRegSubgroup_iff.mp hφ; exact ⟨g, 1, by ext x; simp⟩
    · rintro φ ⟨σ, rfl⟩; exact ⟨1, σ, by ext x; simp⟩
    · rintro _ ⟨g, σ, rfl⟩
      exact (cayleyNormalizer G C).mul_mem
        (Subgroup.mem_sup_left (mem_rightRegSubgroup_iff.mpr ⟨g, rfl⟩))
        (Subgroup.mem_sup_right (mem_autStabGraphSubgroup_iff.mpr ⟨σ, rfl⟩))
  exact SetLike.ext_iff.mp hEq φ

/-- The Cayley graph $\mathrm{Cay}(G; C)$ is *normal edge-transitive* if $C \subseteq G \setminus
\{1\}$ is nonempty and inverse-closed and $N(G; C)$ acts transitively on $E(G; C)$. -/
def IsNormalEdgeTransitiveCayley (C : Set G) : Prop :=
  IsInvClosedSet C ∧
    ∀ e₁ ∈ (cayleyGraph G C).edgeSet, ∀ e₂ ∈ (cayleyGraph G C).edgeSet,
      ∃ φ ∈ cayleyNormalizer G C, Sym2.map φ e₁ = e₂

theorem isNormalEdgeTransitiveCayley_def (C : Set G) :
    IsNormalEdgeTransitiveCayley C = (IsInvClosedSet C ∧
      ∀ e₁ ∈ (cayleyGraph G C).edgeSet, ∀ e₂ ∈ (cayleyGraph G C).edgeSet,
        ∃ φ ∈ cayleyNormalizer G C, Sym2.map φ e₁ = e₂) := rfl
@[simp, grind =] theorem isNormalEdgeTransitiveCayley_iff {C : Set G} :
    IsNormalEdgeTransitiveCayley C ↔ IsInvClosedSet C ∧
      ∀ e₁ ∈ (cayleyGraph G C).edgeSet, ∀ e₂ ∈ (cayleyGraph G C).edgeSet,
        ∃ φ ∈ cayleyNormalizer G C, Sym2.map φ e₁ = e₂ := Iff.rfl

private lemma exists_cayleyNormalizer_map_eq_one_edge {C : Set G} (hC : IsInvClosedSet C)
    {e : Sym2 G} (he : e ∈ (cayleyGraph G C).edgeSet) :
    ∃ c ∈ C, ∃ ψ ∈ cayleyNormalizer G C, Sym2.map ⇑ψ e = s(1, c) := by
  refine Sym2.ind (fun u v huv ↦ ?_) e he
  rw [SimpleGraph.mem_edgeSet, cayleyGraph_adj_iff_rev_mul_inv_mem hC] at huv
  exact ⟨v * u⁻¹, huv, SimpleGraph.rightCayleyMulRightIso C u⁻¹,
    Subgroup.mem_sup_left (mem_rightRegSubgroup_iff.mpr ⟨u⁻¹, rfl⟩), by simp⟩

/-- **Praeger's characterization**: for an inverse-closed generating set $C$ of $G$,
$\mathrm{Cay}(G; C)$ is normal edge-transitive if and only if $C$ is transitive in the sense of
`IsTransitiveGenSet`. -/
theorem isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet {C : Set G}
    (hC : IsInvClosedGenSet C) : IsNormalEdgeTransitiveCayley C ↔ IsTransitiveGenSet C := by
  rw [isTransitiveGenSet_iff_forall_exists_eq_or_inv]
  have hedge : ∀ c ∈ C, s((1 : G), c) ∈ (cayleyGraph G C).edgeSet := fun c hc ↦ by
    rw [SimpleGraph.mem_edgeSet, cayleyGraph_adj_iff_rev_mul_inv_mem hC.isInvClosedSet]
    simpa using hc
  refine ⟨fun ⟨_, hTrans⟩ ↦ ⟨hC, fun c hc c' hc' ↦ ?_⟩,
    fun ⟨_, hPair⟩ ↦ ⟨hC.isInvClosedSet, fun e₁ he₁ e₂ he₂ ↦ ?_⟩⟩
  · obtain ⟨φ, hφ, hmap⟩ := hTrans _ (hedge c' hc') _ (hedge c hc)
    obtain ⟨g, σ, rfl⟩ := mem_cayleyNormalizer_iff.mp hφ
    have hpair_eq : s(g, σ.1 c' * g) = s((1 : G), c) := by
      have h1 : (SimpleGraph.rightCayleyMulRightIso C g * autStabGraphHom G C σ) 1 = g := by
        change σ.1 1 * g = g; simp
      simpa [Sym2.map_mk, h1] using hmap
    rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨σ.1, σ.2, Or.inl (by simpa using h2)⟩
    · exact ⟨σ.1, σ.2, Or.inr (mul_eq_one_iff_eq_inv.mp h2)⟩
  · obtain ⟨c₁, hc₁, ψ₁, hψ₁, hmap₁⟩ :=
      exists_cayleyNormalizer_map_eq_one_edge hC.isInvClosedSet he₁
    obtain ⟨c₂, hc₂, ψ₂, hψ₂, hmap₂⟩ :=
      exists_cayleyNormalizer_map_eq_one_edge hC.isInvClosedSet he₂
    obtain ⟨σ, hσ, hEq | hEq⟩ := hPair c₂ hc₂ c₁ hc₁
    · let θ := autStabGraphHom G C ⟨σ, hσ⟩
      have hθ : θ ∈ cayleyNormalizer G C :=
        Subgroup.mem_sup_right (mem_autStabGraphSubgroup_iff.mpr ⟨⟨σ, hσ⟩, rfl⟩)
      refine ⟨ψ₂⁻¹ * θ * ψ₁, (cayleyNormalizer G C).mul_mem
        ((cayleyNormalizer G C).mul_mem ((cayleyNormalizer G C).inv_mem hψ₂) hθ) hψ₁, ?_⟩
      have hθ_map : Sym2.map ⇑θ s((1 : G), c₁) = s(1, c₂) := by simp [θ, hEq]
      rw [sym2_map_aut_mul, sym2_map_aut_mul, hmap₁, hθ_map, ← hmap₂, sym2_map_aut_inv]
    · let θ := SimpleGraph.rightCayleyMulRightIso C c₂ * autStabGraphHom G C ⟨σ, hσ⟩
      have hθ : θ ∈ cayleyNormalizer G C := mem_cayleyNormalizer_iff.mpr ⟨c₂, ⟨σ, hσ⟩, rfl⟩
      refine ⟨ψ₂⁻¹ * θ * ψ₁, (cayleyNormalizer G C).mul_mem
        ((cayleyNormalizer G C).mul_mem ((cayleyNormalizer G C).inv_mem hψ₂) hθ) hψ₁, ?_⟩
      have hθ1 : θ 1 = c₂ := by change σ 1 * c₂ = c₂; simp
      have hθc : θ c₁ = 1 := by change σ c₁ * c₂ = 1; rw [hEq, inv_mul_cancel]
      have hθ_map : Sym2.map ⇑θ s((1 : G), c₁) = s(1, c₂) := by
        rw [Sym2.map_mk, hθ1, hθc, Sym2.eq_swap]
      rw [sym2_map_aut_mul, sym2_map_aut_mul, hmap₁, hθ_map, ← hmap₂, sym2_map_aut_inv]

/-- The normal quotient connection set $(CN / N) \setminus \{1\} \subseteq G / N$. -/
def quotientConnSet (C : Set G) (N : Subgroup G) [N.Normal] : Set (G ⧸ N) :=
  (QuotientGroup.mk' N '' C) \ {1}

theorem quotientConnSet_def (C : Set G) (N : Subgroup G) [N.Normal] :
    quotientConnSet C N = (QuotientGroup.mk' N '' C) \ {1} := rfl
@[simp, grind =] theorem mem_quotientConnSet_iff {C : Set G} {N : Subgroup G} [N.Normal]
    {q : G ⧸ N} : q ∈ quotientConnSet C N ↔ q ∈ QuotientGroup.mk' N '' C ∧ q ≠ 1 := Iff.rfl

theorem quotientConnSet_eq_image_of_disjoint {C : Set G} {N : Subgroup G} [N.Normal]
    (hDisj : Disjoint C (N : Set G)) : quotientConnSet C N = QuotientGroup.mk' N '' C := by
  ext q; simp only [mem_quotientConnSet_iff, and_iff_left_iff_imp]
  rintro ⟨c, hcC, rfl⟩ h1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact Set.disjoint_left.mp hDisj hcC h1

/-- For any inverse-closed generating set $C$ of $G$ and proper normal subgroup $N \neq \top$,
`quotientConnSet C N` is an inverse-closed generating set of $G / N$. -/
theorem isInvClosedGenSet_quotientConnSet {C : Set G} (hC : IsInvClosedGenSet C)
    {N : Subgroup G} [N.Normal] (hN_ne_top : N ≠ ⊤) :
    IsInvClosedGenSet (quotientConnSet C N) := by
  refine ⟨⟨?_, fun h ↦ h.2 rfl, ?_⟩, ?_⟩
  · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : C ⊆ (N : Set G) := fun c hc ↦ by
      by_contra hcN
      have hne1 : QuotientGroup.mk' N c ≠ 1 := by
        rw [QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]; exact hcN
      have hmem : QuotientGroup.mk' N c ∈ quotientConnSet C N := ⟨⟨c, hc, rfl⟩, hne1⟩
      rw [hempty] at hmem; exact hmem
    exact hN_ne_top (top_le_iff.mp (hC.closure_eq_top ▸ (Subgroup.closure_le N).mpr hsub))
  · rintro _ ⟨⟨c, hc, rfl⟩, hne1⟩
    exact ⟨⟨c⁻¹, hC.inv_mem hc, map_inv (QuotientGroup.mk' N) c⟩, inv_ne_one.mpr hne1⟩
  · have hcl_eq : Subgroup.closure (quotientConnSet C N) =
        Subgroup.closure (QuotientGroup.mk' N '' C) := by
      refine le_antisymm (Subgroup.closure_mono Set.sdiff_subset) ((Subgroup.closure_le _).mpr ?_)
      intro q hq
      by_cases hq1 : q = 1
      · exact hq1 ▸ (Subgroup.closure _).one_mem
      · exact Subgroup.subset_closure ⟨hq, hq1⟩
    rw [hcl_eq, ← MonoidHom.map_closure, hC.closure_eq_top]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)

/-- Induced quotient automorphism $\overline{\sigma} \in \mathrm{Aut}(G / N)$ for an
$\mathrm{Aut}(G; C)$-invariant normal subgroup $N$ and $\sigma \in \mathrm{Aut}(G; C)$. -/
def quotientMulAut {C : Set G} {N : Subgroup G} [N.Normal]
    (hInv : IsAutSetStabInvariant C N) (σ : autSetStab G C) : MulAut (G ⧸ N) :=
  QuotientGroup.congr N N σ.1 (hInv σ.1 σ.2)

theorem quotientMulAut_def {C : Set G} {N : Subgroup G} [N.Normal]
    (hInv : IsAutSetStabInvariant C N) (σ : autSetStab G C) :
    quotientMulAut hInv σ = QuotientGroup.congr N N σ.1 (hInv σ.1 σ.2) := rfl
@[simp, grind =] theorem quotientMulAut_apply_mk {C : Set G} {N : Subgroup G} [N.Normal]
    (hInv : IsAutSetStabInvariant C N) (σ : autSetStab G C) (g : G) :
    quotientMulAut hInv σ (g : G ⧸ N) = (σ.1 g : G ⧸ N) := rfl

theorem quotientMulAut_mem_autSetStab {C : Set G} {N : Subgroup G} [N.Normal]
    (hInv : IsAutSetStabInvariant C N) (σ : autSetStab G C) :
    quotientMulAut hInv σ ∈ autSetStab (G ⧸ N) (quotientConnSet C N) := by
  rw [mem_autSetStab_iff]; ext q
  simp only [Set.mem_image, mem_quotientConnSet_iff, QuotientGroup.mk'_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨c, hc, rfl⟩, hne1⟩, rfl⟩
    exact ⟨⟨σ.1 c, apply_mem_of_mem_autSetStab σ.2 hc, rfl⟩,
      fun h1 ↦ hne1 ((quotientMulAut hInv σ).injective (h1.trans (map_one _).symm))⟩
  · rintro ⟨⟨c, hc, rfl⟩, hne1⟩
    let σinv : autSetStab G C := σ⁻¹
    refine ⟨(σ.1⁻¹ c : G ⧸ N), ⟨⟨σ.1⁻¹ c, apply_mem_of_mem_autSetStab σinv.2 hc, rfl⟩, ?_⟩,
      by rw [quotientMulAut_apply_mk]; simp⟩
    intro h1
    have himg : quotientMulAut hInv σ (σ.1⁻¹ c : G ⧸ N) = 1 := by rw [h1, map_one]
    rw [quotientMulAut_apply_mk] at himg
    simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply] at himg; exact hne1 himg

/-- If $C$ is a transitive inverse-closed generating set of $G$ and $N \in \mathcal{A}(G; C)$,
then `quotientConnSet C N` is a transitive inverse-closed generating set of $G / N$. -/
theorem isTransitiveGenSet_quotientConnSet {C : Set G} (hC : IsTransitiveGenSet C)
    {N : Subgroup G} [N.Normal] (hN : N ∈ invNormalProperSubgroups G C) :
    IsTransitiveGenSet (quotientConnSet C N) := by
  rw [isTransitiveGenSet_iff_forall_exists_eq_or_inv]
  refine ⟨isInvClosedGenSet_quotientConnSet hC.isInvClosedGenSet hN.2.1, ?_⟩
  rintro _ ⟨⟨c, hc, rfl⟩, _⟩ _ ⟨⟨c', hc', rfl⟩, _⟩
  obtain ⟨σ, hσ, hEq⟩ :=
    (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 c hc c' hc'
  refine ⟨quotientMulAut hN.2.2 ⟨σ, hσ⟩, quotientMulAut_mem_autSetStab hN.2.2 ⟨σ, hσ⟩, ?_⟩
  simp only [QuotientGroup.mk'_apply, quotientMulAut_apply_mk]
  exact hEq.imp (congrArg _) (fun h ↦ by rw [h, QuotientGroup.mk_inv])

/-- **Praeger's normal quotient theorem**: for a connected normal edge-transitive Cayley graph
$\mathrm{Cay}(G; C)$ and $N \in \mathcal{A}(G; C)$, the normal quotient
$\mathrm{Cay}(G / N; CN / N)$ is connected and normal edge-transitive. -/
theorem isNormalEdgeTransitiveCayley_quotientConnSet {C : Set G} (hC : IsInvClosedGenSet C)
    (hNET : IsNormalEdgeTransitiveCayley C) {N : Subgroup G} [N.Normal]
    (hN : N ∈ invNormalProperSubgroups G C) :
    IsNormalEdgeTransitiveCayley (quotientConnSet C N) :=
  (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet
    (isInvClosedGenSet_quotientConnSet hC hN.2.1)).mpr
    (isTransitiveGenSet_quotientConnSet
      ((isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hC).mp hNET) hN)

/-- If $N \in \mathcal{A}_{\max}(G; C)$, then $G / N$ is characteristically simple. -/
theorem isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups {C : Set G}
    {N : Subgroup G} [N.Normal] (hN : N ∈ maxInvNormalProperSubgroups G C) :
    Group.IsCharacteristicallySimple (G ⧸ N) where
  exists_pair_ne := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ N := by
      by_contra! hall; exact hN.prop.2.1 (eq_top_iff.mpr fun x _ ↦ hall x)
    exact ⟨(g : G ⧸ N), 1, by rw [ne_eq, QuotientGroup.eq_one_iff]; exact hg⟩
  eq_bot_or_eq_top_of_characteristic K hK := by
    let M : Subgroup G := K.comap (QuotientGroup.mk' N)
    have hK_map : M.map (QuotientGroup.mk' N) = K :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) K
    have hM_inv : IsAutSetStabInvariant C M := by
      rw [isAutSetStabInvariant_iff_forall_imp]; intro σ hσ x hx
      let σbar := quotientMulAut hN.prop.2.2 ⟨σ, hσ⟩
      change σbar (x : G ⧸ N) ∈ K
      exact Subgroup.characteristic_iff_map_eq.mp hK σbar ▸ Subgroup.mem_map_of_mem _ hx
    by_cases hM_top : M = ⊤
    · exact Or.inr (hK_map ▸ hM_top ▸
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N))
    · have hMN : M = N := (mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
        ⟨K.normal_of_characteristic.comap (QuotientGroup.mk' N), hM_top, hM_inv⟩
        (QuotientGroup.le_comap_mk' N K)
      left; rw [← hK_map, hMN, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- If $N \in \mathcal{A}_{\max}(G; C)$, then $\mathcal{A}(G / N; CN / N) = \{\bot\}$. -/
theorem invNormalProperSubgroups_quotient_eq_singleton_bot {C : Set G} {N : Subgroup G}
    [N.Normal] (hN : N ∈ maxInvNormalProperSubgroups G C) :
    invNormalProperSubgroups (G ⧸ N) (quotientConnSet C N) = {⊥} := by
  have := (isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups hN).toNontrivial
  ext K; rw [Set.mem_singleton_iff]
  refine ⟨fun ⟨hK_norm, hK_ne_top, hK_inv⟩ ↦ ?_,
    fun h ↦ h ▸ bot_mem_invNormalProperSubgroups (G ⧸ N) (quotientConnSet C N)⟩
  let M : Subgroup G := K.comap (QuotientGroup.mk' N)
  have hK_map : M.map (QuotientGroup.mk' N) = K :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) K
  have hM_ne_top : M ≠ ⊤ := fun htop ↦
    hK_ne_top (hK_map ▸ htop ▸ Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N))
  have hM_inv : IsAutSetStabInvariant C M :=
    isAutSetStabInvariant_iff_forall_imp.mpr fun σ hσ x hx ↦
      isAutSetStabInvariant_iff_forall_imp.mp hK_inv (quotientMulAut hN.prop.2.2 ⟨σ, hσ⟩)
        (quotientMulAut_mem_autSetStab hN.prop.2.2 ⟨σ, hσ⟩) (x : G ⧸ N) hx
  have hMN : M = N := (mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
    ⟨hK_norm.comap (QuotientGroup.mk' N), hM_ne_top, hM_inv⟩ (QuotientGroup.le_comap_mk' N K)
  rw [← hK_map, hMN, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- Membership predicate for the class $\mathsf{NormCayCS}$ of connected normal edge-transitive
Cayley graphs $\mathrm{Cay}(H; D)$ of finite characteristically simple groups $H$. -/
def IsNormCayCS {H : Type*} [Group H] (D : Set H) : Prop :=
  Finite H ∧ Nontrivial H ∧ Group.IsCharacteristicallySimple H ∧
    IsInvClosedGenSet D ∧ IsNormalEdgeTransitiveCayley D

theorem isNormCayCS_def {H : Type*} [Group H] (D : Set H) :
    IsNormCayCS D = (Finite H ∧ Nontrivial H ∧ Group.IsCharacteristicallySimple H ∧
      IsInvClosedGenSet D ∧ IsNormalEdgeTransitiveCayley D) := rfl
@[simp, grind =] theorem isNormCayCS_iff {H : Type*} [Group H] {D : Set H} :
    IsNormCayCS D ↔ Finite H ∧ Nontrivial H ∧ Group.IsCharacteristicallySimple H ∧
      IsInvClosedGenSet D ∧ IsNormalEdgeTransitiveCayley D := Iff.rfl

/-- Every Cayley graph belonging to $\mathsf{NormCayCS}$ is connected. -/
theorem IsNormCayCS.connected {H : Type*} [Group H] {D : Set H} (h : IsNormCayCS D) :
    (cayleyGraph H D).Connected := connected_cayleyGraph_of_isInvClosedGenSet h.2.2.2.1

/-- For a finite group $G$ with normal edge-transitive inverse-closed generating set $C$ and
$N \in \mathcal{A}_{\max}(G; C)$, the normal quotient $\mathrm{Cay}(G / N; CN / N)$ belongs to
$\mathsf{NormCayCS}$. -/
theorem isNormCayCS_quotientConnSet [Finite G] {C : Set G} (hC : IsInvClosedGenSet C)
    (hNET : IsNormalEdgeTransitiveCayley C) {N : Subgroup G} [N.Normal]
    (hN : N ∈ maxInvNormalProperSubgroups G C) : IsNormCayCS (quotientConnSet C N) :=
  let hCS := isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups hN
  ⟨inferInstance, hCS.toNontrivial, hCS, isInvClosedGenSet_quotientConnSet hC hN.prop.2.1,
    isNormalEdgeTransitiveCayley_quotientConnSet hC hNET hN.prop⟩

end NormalEdgeTransitiveCayley

end Papers.arxiv_2102_10876

end
