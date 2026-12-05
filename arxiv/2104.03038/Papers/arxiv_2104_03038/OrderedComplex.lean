module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.RealizationMetric
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import Papers.arxiv_2104_03038.SymmetricTC
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import Mathlib.Data.Finsupp.Order
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
import TauCeti.Order.Chain

/-!
# Ordered Simplicial Complexes, Powers, and Equivariant Simplicial Approximation

Ordered simplicial complexes, cartesian products and $n$-fold powers, equivariant barycentric
subdivisions, mesh-shrink simplicial approximation, and symmetric contiguity from Subsections 3.1
and 3.5 of Amit Kumar Paul and Debasis Sen, *Simplicial and combinatorial versions of higher
symmetric topological complexity* (`arXiv:2104.03038v1`), under standard Lean axioms.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2104.03038v1`), lines 312–393, 425, 565:
  `OrderedSimplicialComplex`, `orderedProd`, `orderedPower`, `orderedProdRealizationHomeomorph`,
  `orderedPowerRealizationHomeomorph`, `IsSimplicialComplexAction`, `iterSubdiv`,
  `orderedApproxId`, `iterOrderedApproxId`, `iterSubdiv_face_diam_bound`,
  `exists_iterSubdiv_subordinate_cover`, `exists_iterSubdiv_joint_simplicialApprox`,
  `SymmetricallyContiguous`.
- Formalization note (`main.tex` line 351, Definition 3.4): $|K \times L| \to |K| \times |L|$ and
  $|K^n| \to |K|^n$ are continuous bijections in general and homeomorphisms for finite complexes,
  but fail to be homeomorphisms for infinite complexes
  (`not_isHomeomorph_orderedPowerRealizationMap_infinite`).
-/

public section

open Finset Topology Filter TauCeti TauCeti.SetLike Finsupp
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open TauCeti.PreAbstractSimplicialComplex
  (mem_barycentricSubdivision_iff card_le_of_mem_barycentricSubdivision)

namespace Papers.arxiv_2104_03038

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### 1. Ordered Simplicial Complexes -/

/-- An **ordered simplicial complex** is an abstract simplicial complex whose faces are chains. -/
@[ext] structure OrderedSimplicialComplex (V : Type*) [PartialOrder V] where
  /-- The underlying abstract simplicial complex. -/
  toComplex : AbstractSimplicialComplex V
  /-- Every face is a chain in the vertex partial order. -/
  isChain_face : ∀ ⦃σ : Finset V⦄, σ ∈ toComplex → IsChain (· ≤ ·) (σ : Set V)
instance instCoeOutOrderedSimplicialComplex {V : Type*} [PartialOrder V] :
    CoeOut (OrderedSimplicialComplex V) (AbstractSimplicialComplex V) := ⟨(·.toComplex)⟩
namespace OrderedSimplicialComplex
/-- Equipping a vertex type with a linear order makes any simplicial complex ordered. -/
@[expose] def ofLinearOrder {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V) :
    OrderedSimplicialComplex V := ⟨K, fun _ _ ↦ isChain_of_trichotomous _⟩
@[simp] theorem ofLinearOrder_toComplex {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) : (ofLinearOrder K).toComplex = K := rfl
/-- The order complex $\mathcal{K}(P)$ of any poset $P$ as an ordered simplicial complex. -/
@[expose] noncomputable def ofOrderComplex (P : Type*) [PartialOrder P] :
    OrderedSimplicialComplex P := ⟨orderComplex P, fun _ hσ ↦ (mem_orderComplex_iff.mp hσ).2⟩
@[simp] theorem ofOrderComplex_toComplex (P : Type*) [PartialOrder P] :
    (ofOrderComplex P).toComplex = orderComplex P := rfl
/-- The barycentric subdivision $\mathrm{sd}(K)$ as an ordered simplicial complex. -/
@[expose] noncomputable def ofBarycentricSubdivision {V : Type*}
    (K : AbstractSimplicialComplex V) : OrderedSimplicialComplex 𝒳(K) :=
  ⟨sd(K), fun _ hσ ↦ (mem_barycentricSubdivision_iff.mp hσ).2⟩
@[simp] theorem ofBarycentricSubdivision_toComplex {V : Type*} (K : AbstractSimplicialComplex V) :
    (ofBarycentricSubdivision K).toComplex = sd(K) := rfl
end OrderedSimplicialComplex
open OrderedSimplicialComplex

/-! ### 2. Cartesian Products, Powers, and Realization Homeomorphisms -/

private lemma image_eq_image {α β : Type*} {i₁ i₂ : DecidableEq β} (f : α → β) (s : Finset α) :
    @Finset.image α β i₁ f s = @Finset.image α β i₂ f s := by ext; simp
private lemma isChain_image {α β : Type*} [Preorder α] [Preorder β] [DecidableEq β] {s : Finset α}
    (hs : IsChain (· ≤ ·) (s : Set α)) {p : α → β} (hp : Monotone p) :
    IsChain (· ≤ ·) ((s.image p : Finset β) : Set β) :=
  coe_image (f := p) (s := s) ▸ hp.isChain_image hs
private def mkRealization {V : Type*} (K : AbstractSimplicialComplex V) (x : V →₀ ℝ)
    (hsupp : x.support ∈ K) (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) :
    K.Realization := by
  classical
  exact ⟨x, (mem_realization_iff (K := K)).mpr ⟨x.support, hsupp, by
    rw [coe_image]; exact mem_standardSimplex_iff.mpr ⟨hnn, hsum, Finset.Subset.rfl⟩⟩⟩

namespace OrderedSimplicialComplex
section ProdPower
variable {V W : Type*} [PartialOrder V] [PartialOrder W]
  (K : OrderedSimplicialComplex V) (L : OrderedSimplicialComplex W)
/-- The cartesian product $K \times L$ of two ordered simplicial complexes. -/
noncomputable def orderedProd : OrderedSimplicialComplex (V × W) :=
  let _ := Classical.decEq V; let _ := Classical.decEq W
  ⟨(K.toComplex.categoricalProd L.toComplex) ⊓ orderComplex (V × W),
    fun _ hσ ↦ (mem_orderComplex_iff.mp hσ.2).2⟩
/-- First coordinate projection $p_1 : K \times L \to K$ as a simplicial map. -/
def orderedProdFst [DecidableEq V] : (K.orderedProd L).toComplex →ₛ K.toComplex :=
  ⟨Prod.fst, fun σ hσ ↦ image_eq_image (i₁ := Classical.decEq V) Prod.fst σ ▸ hσ.1.1⟩
@[simp] theorem orderedProdFst_apply [DecidableEq V] (p : V × W) :
    K.orderedProdFst L p = p.1 := by dsimp [orderedProdFst]; rfl
/-- Second coordinate projection $p_2 : K \times L \to L$ as a simplicial map. -/
def orderedProdSnd [DecidableEq W] : (K.orderedProd L).toComplex →ₛ L.toComplex :=
  ⟨Prod.snd, fun σ hσ ↦ image_eq_image (i₁ := Classical.decEq W) Prod.snd σ ▸ hσ.1.2⟩
@[simp] theorem orderedProdSnd_apply [DecidableEq W] (p : V × W) :
    K.orderedProdSnd L p = p.2 := by dsimp [orderedProdSnd]; rfl
@[simp] theorem mem_orderedProd_iff [DecidableEq V] [DecidableEq W] {K : OrderedSimplicialComplex V}
    {L : OrderedSimplicialComplex W} {σ : Finset (V × W)} :
    σ ∈ (K.orderedProd L).toComplex ↔ σ.image Prod.fst ∈ K.toComplex ∧
      σ.image Prod.snd ∈ L.toComplex ∧ IsChain (· ≤ ·) (σ : Set (V × W)) := by
  change ((@Finset.image _ _ (Classical.decEq V) Prod.fst σ ∈ K.toComplex ∧
    @Finset.image _ _ (Classical.decEq W) Prod.snd σ ∈ L.toComplex) ∧
    σ ∈ orderComplex (V × W)) ↔ _
  rw [image_eq_image (i₂ := ‹DecidableEq V›), image_eq_image (i₂ := ‹DecidableEq W›),
    mem_orderComplex_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦
    ⟨⟨h1, h2⟩, image_nonempty.mp (K.toComplex.isRelLowerSet_faces h1).1, h3⟩⟩
variable (n : ℕ)
/-- The $n$-fold cartesian power $K^n$ of an ordered simplicial complex $K$. -/
def orderedPower : OrderedSimplicialComplex (Fin n → V) where
  toComplex :=
    { faces := {σ | σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set (Fin n → V)) ∧
        ∀ j : Fin n, @Finset.image _ _ (Classical.decEq V) (· j) σ ∈ K.toComplex}
      isRelLowerSet_faces := fun _ ⟨hne, hch, hp⟩ ↦ ⟨hne, fun _ hτσ hτ ↦
        ⟨hτ, hch.mono (coe_subset.mpr hτσ), fun j ↦ (K.toComplex.isRelLowerSet_faces (hp j)).2
          (@Finset.image_subset_image _ _ (Classical.decEq V) _ _ _ hτσ)
          ((@Finset.image_nonempty _ _ (Classical.decEq V) _ _).mpr hτ)⟩⟩
      singleton_mem := fun u ↦ ⟨singleton_nonempty u, by simp, fun j ↦ by
        rw [@Finset.image_singleton _ _ (Classical.decEq V)]; exact K.toComplex.singleton_mem _⟩ }
  isChain_face _ hσ := hσ.2.1
/-- The $j$-th coordinate projection $p_j : K^n \to K$ as a simplicial map. -/
def orderedPowerProj [DecidableEq V] (j : Fin n) : (K.orderedPower n).toComplex →ₛ K.toComplex :=
  ⟨(· j), fun σ hσ ↦ image_eq_image (i₁ := Classical.decEq V) (· j) σ ▸ hσ.2.2 j⟩
@[simp] theorem orderedPowerProj_apply [DecidableEq V] (j : Fin n) (u : Fin n → V) :
    K.orderedPowerProj n j u = u j := by dsimp [orderedPowerProj]; rfl
@[simp] theorem mem_orderedPower_iff [DecidableEq V] {K : OrderedSimplicialComplex V} {n : ℕ}
    {σ : Finset (Fin n → V)} : σ ∈ (K.orderedPower n).toComplex ↔ σ.Nonempty ∧
      IsChain (· ≤ ·) (σ : Set (Fin n → V)) ∧ ∀ j : Fin n, σ.image (· j) ∈ K.toComplex := by
  change (σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set (Fin n → V)) ∧
    ∀ j : Fin n, @Finset.image _ _ (Classical.decEq V) (· j) σ ∈ K.toComplex) ↔ _
  simp_rw [image_eq_image (i₂ := ‹DecidableEq V›)]
end ProdPower
end OrderedSimplicialComplex

theorem orderedPower_ofOrderComplex (P : Type*) [PartialOrder P] (n : ℕ) :
    ((ofOrderComplex P).orderedPower n).toComplex = orderComplex (Fin n → P) := by
  classical
  refine SetLike.ext fun σ ↦ ⟨fun h ↦ mem_orderComplex_iff.mpr
    ⟨(mem_orderedPower_iff.mp h).1, (mem_orderedPower_iff.mp h).2.1⟩, fun h ↦ ?_⟩
  rcases mem_orderComplex_iff.mp h with ⟨hne, hch⟩
  exact mem_orderedPower_iff.mpr ⟨hne, hch, fun j ↦
    mem_orderComplex_iff.mpr ⟨image_nonempty.mpr hne, isChain_image hch fun _ _ hij ↦ hij j⟩⟩

section RealizationProd
variable {V W : Type*} [PartialOrder V] [PartialOrder W]
  (K : OrderedSimplicialComplex V) (L : OrderedSimplicialComplex W)
/-- Canonical realization map $|K \times L| \to |K| \times |L|$ induced by $p_1$ and $p_2$. -/
noncomputable def orderedProdRealizationMap :
    (K.orderedProd L).toComplex.Realization → K.toComplex.Realization × L.toComplex.Realization :=
  let _ := Classical.decEq V; let _ := Classical.decEq W
  fun x ↦ ((K.orderedProdFst L).realizationMap x, (K.orderedProdSnd L).realizationMap x)
@[simp] theorem orderedProdRealizationMap_fst_val (x : (K.orderedProd L).toComplex.Realization) :
    (orderedProdRealizationMap K L x).1.1 = mapDomain Prod.fst x.1 := by
  classical exact SimplicialMap.realizationMap_val _ x
@[simp] theorem orderedProdRealizationMap_snd_val (x : (K.orderedProd L).toComplex.Realization) :
    (orderedProdRealizationMap K L x).2.1 = mapDomain Prod.snd x.1 := by
  classical exact SimplicialMap.realizationMap_val _ x
theorem continuous_orderedProdRealizationMap : Continuous (orderedProdRealizationMap K L) := by
  classical
  exact (K.orderedProdFst L).realizationMap.continuous.prodMk
    (K.orderedProdSnd L).realizationMap.continuous
end RealizationProd

private lemma mapDomain_subtypeDomain_eq {γ : Type*} {P : γ → Prop}
    (h : γ →₀ ℝ) (hp : ∀ x ∈ h.support, P x) : mapDomain Subtype.val (h.subtypeDomain P) = h := by
  classical
  exact (embDomain_eq_mapDomain (.subtype _) _).symm.trans
    ((extendDomain_eq_embDomain_subtype _).symm.trans (extendDomain_subtypeDomain _ hp))

private lemma exists_nonneg_isChain_mapDomain_poset {α β : Type*} [PartialOrder α]
    [PartialOrder β] (f : α →₀ ℝ) (g : β →₀ ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hcf : IsChain (· ≤ ·) (f.support : Set α)) (hcg : IsChain (· ≤ ·) (g.support : Set β))
    (hmass : f.sum (fun _ r ↦ r) = g.sum fun _ r ↦ r) :
    ∃ w : (α × β) →₀ ℝ, 0 ≤ w ∧ IsChain (· ≤ ·) (w.support : Set (α × β)) ∧
      mapDomain Prod.fst w = f ∧ mapDomain Prod.snd w = g := by
  classical
  let _ : LinearOrder f.support := hcf.lt_of_le.linearOrder
  let _ : LinearOrder g.support := hcg.lt_of_le.linearOrder
  have hm₀ : (f.subtypeDomain (· ∈ f.support)).sum (fun _ r ↦ r) =
      (g.subtypeDomain (· ∈ g.support)).sum (fun _ r ↦ r) := by
    rw [sum_subtypeDomain_index (h := fun _ r ↦ r) (fun _ hx ↦ hx),
      sum_subtypeDomain_index (h := fun _ r ↦ r) (fun _ hx ↦ hx), hmass]
  obtain ⟨w₀, hw₀, hwc, hwf, hwg⟩ := exists_nonneg_isChain_mapDomain
    (f.subtypeDomain (· ∈ f.support)) (g.subtypeDomain (· ∈ g.support))
    (fun x ↦ hf x.1) (fun y ↦ hg y.1) hm₀
  let emb : f.support × g.support → α × β := fun p ↦ (p.1.1, p.2.1)
  exact ⟨mapDomain emb w₀, mapDomain_nonneg hw₀,
    (support_mapDomain_of_nonneg hw₀ emb).symm ▸ isChain_image hwc (fun _ _ h ↦ h),
    by rw [← mapDomain_comp, show Prod.fst ∘ emb = Subtype.val ∘ Prod.fst from rfl,
         mapDomain_comp, hwf]; exact mapDomain_subtypeDomain_eq f fun _ ↦ id,
    by rw [← mapDomain_comp, show Prod.snd ∘ emb = Subtype.val ∘ Prod.snd from rfl,
         mapDomain_comp, hwg]; exact mapDomain_subtypeDomain_eq g fun _ ↦ id⟩

theorem orderedProdRealizationMap_bijective {V W : Type*} [PartialOrder V] [PartialOrder W]
    (K : OrderedSimplicialComplex V) (L : OrderedSimplicialComplex W) :
    Function.Bijective (orderedProdRealizationMap K L) := by
  classical
  refine ⟨fun x y h ↦ Subtype.ext (eq_of_mapDomain_eq_of_isChain_support x.1 y.1
      (Realization.nonneg _ x) (Realization.nonneg _ y)
      ((K.orderedProd L).isChain_face (support_mem _ x))
      ((K.orderedProd L).isChain_face (support_mem _ y))
      (by simpa using congrArg (fun p ↦ p.1.1) h) (by simpa using congrArg (fun p ↦ p.2.1) h)),
    fun ⟨x, y⟩ ↦ ?_⟩
  obtain ⟨w, hw, hwc, hwx, hwy⟩ := exists_nonneg_isChain_mapDomain_poset x.1 y.1
    (Realization.nonneg _ x) (Realization.nonneg _ y)
    (K.isChain_face (support_mem _ x)) (L.isChain_face (support_mem _ y))
    ((Realization.sum_eq_one _ x).trans (Realization.sum_eq_one _ y).symm)
  exact ⟨mkRealization _ w (mem_orderedProd_iff.mpr
      ⟨by rw [← support_mapDomain_of_nonneg hw, hwx]; exact support_mem _ x,
       by rw [← support_mapDomain_of_nonneg hw, hwy]; exact support_mem _ y, hwc⟩) hw
      ((sum_mapDomain_index (f := Prod.fst) (s := w) (h := fun _ (r : ℝ) ↦ r)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm.trans (hwx ▸ Realization.sum_eq_one _ x)),
    Prod.ext (Subtype.ext ((orderedProdRealizationMap_fst_val K L _).trans hwx))
      (Subtype.ext ((orderedProdRealizationMap_snd_val K L _).trans hwy))⟩

/-- Homeomorphism $|K \times L| \simeq_t |K| \times |L|$ for finite ordered complexes. -/
noncomputable def orderedProdRealizationHomeomorph {V W : Type*} [PartialOrder V] [PartialOrder W]
    [Finite V] [Finite W] (K : OrderedSimplicialComplex V) (L : OrderedSimplicialComplex W) :
    (K.orderedProd L).toComplex.Realization ≃ₜ
      K.toComplex.Realization × L.toComplex.Realization :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (orderedProdRealizationMap_bijective K L))
    (continuous_orderedProdRealizationMap K L)
@[simp] theorem orderedProdRealizationHomeomorph_apply {V W : Type*} [PartialOrder V]
    [PartialOrder W] [Finite V] [Finite W] (K : OrderedSimplicialComplex V)
    (L : OrderedSimplicialComplex W) (x : (K.orderedProd L).toComplex.Realization) :
    orderedProdRealizationHomeomorph K L x = orderedProdRealizationMap K L x := by
  dsimp [orderedProdRealizationHomeomorph]; rfl

private lemma existsUnique_chainPowerCoupling {V : Type*} [PartialOrder V] (n : ℕ)
    (y : Fin n → V →₀ ℝ) (hy_n : ∀ j, 0 ≤ y j)
    (hy_c : ∀ j, IsChain (· ≤ ·) ((y j).support : Set V))
    (hy_m : ∀ j, (y j).sum (fun _ r ↦ r) = 1) :
    ∃ f : (Fin n → V) →₀ ℝ, 0 ≤ f ∧ IsChain (· ≤ ·) (f.support : Set (Fin n → V)) ∧
      f.sum (fun _ r ↦ r) = 1 ∧ (∀ j, mapDomain (· j) f = y j) ∧
      ∀ g : (Fin n → V) →₀ ℝ, 0 ≤ g → IsChain (· ≤ ·) (g.support : Set (Fin n → V)) →
        g.sum (fun _ r ↦ r) = 1 → (∀ j, mapDomain (· j) g = y j) → g = f := by
  classical
  induction n with
  | zero =>
    refine ⟨single Fin.elim0 1, single_nonneg.mpr zero_le_one, by simp, by simp,
      fun j ↦ Fin.elim0 j, fun g _ _ hgs _ ↦ Finsupp.ext fun u ↦ ?_⟩
    obtain rfl : u = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    have hs := sum_subset (s₁ := g.support) (s₂ := {Fin.elim0}) (fun _ _ ↦
      mem_singleton.mpr (funext fun j ↦ Fin.elim0 j)) fun _ _ ↦ notMem_support_iff.mp
    simp [show g Fin.elim0 = 1 by simpa [Finsupp.sum] using hs.symm.trans hgs]
  | succ n ih =>
    obtain ⟨f', hf'n, hf'c, hf'm, hf'd, hf'u⟩ := ih (fun j ↦ y j.succ)
      (fun j ↦ hy_n j.succ) (fun j ↦ hy_c j.succ) (fun j ↦ hy_m j.succ)
    let e : V × (Fin n → V) ≃o (Fin (n + 1) → V) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := Fin.cons_self_tail
        map_rel_iff' := @fun ⟨_, _⟩ ⟨_, _⟩ ↦ Fin.cons_le_cons }
    obtain ⟨w, hwn, hwc, hwfst, hwsnd⟩ := exists_nonneg_isChain_mapDomain_poset (y 0) f'
      (hy_n 0) hf'n (hy_c 0) hf'c ((hy_m 0).trans hf'm.symm)
    refine ⟨mapDomain e w, mapDomain_nonneg hwn,
      (support_mapDomain_of_nonneg hwn e).symm ▸ isChain_image hwc e.monotone,
      (sum_mapDomain_index (f := e) (s := w) (h := fun _ (r : ℝ) ↦ r) (fun _ ↦ rfl)
        (fun _ _ _ ↦ rfl)).trans ((sum_mapDomain_index (f := Prod.fst) (s := w)
        (h := fun _ (r : ℝ) ↦ r) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm.trans (hwfst ▸ hy_m 0)),
      Fin.cases (by rw [← mapDomain_comp, show (· 0) ∘ e = Prod.fst from rfl, hwfst])
        (fun j ↦ by rw [← mapDomain_comp, show (· j.succ) ∘ e = (· j) ∘ Prod.snd from rfl,
          mapDomain_comp, hwsnd, hf'd j]), fun g hgn hgc hgs hgd ↦ ?_⟩
    have hg' := hf'u (mapDomain Prod.snd (mapDomain e.symm g))
      (mapDomain_nonneg (mapDomain_nonneg hgn))
      (by rw [support_mapDomain_of_nonneg (mapDomain_nonneg hgn) Prod.snd,
            support_mapDomain_of_nonneg hgn e.symm]
          exact isChain_image (isChain_image hgc e.symm.monotone) fun _ _ h ↦ h.2)
      (by rw [← mapDomain_comp, sum_mapDomain_index (h := fun _ (r : ℝ) ↦ r)
            (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hgs])
      fun j ↦ by rw [← mapDomain_comp, ← mapDomain_comp]; exact hgd j.succ
    have heq := congrArg (mapDomain e) (eq_of_mapDomain_eq_of_isChain_support (mapDomain e.symm g)
      w (mapDomain_nonneg hgn) hwn ((support_mapDomain_of_nonneg hgn e.symm).symm ▸
        isChain_image hgc e.symm.monotone) hwc
      (by rw [← mapDomain_comp, show Prod.fst ∘ e.symm = (· 0) from rfl, hgd 0, hwfst])
      (hg'.trans hwsnd.symm))
    rwa [← mapDomain_comp, show (e : _ → Fin (n + 1) → V) ∘ e.symm = id from
      funext e.right_inv, mapDomain_id] at heq

section RealizationPower
variable {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V) (n : ℕ)
/-- Canonical realization map $|K^n| \to |K|^n$ induced by the coordinate projections $p_j$. -/
noncomputable def orderedPowerRealizationMap :
    (K.orderedPower n).toComplex.Realization → (Fin n → K.toComplex.Realization) :=
  let _ := Classical.decEq V; fun x j ↦ (K.orderedPowerProj n j).realizationMap x
@[simp] theorem orderedPowerRealizationMap_apply_val
    (x : (K.orderedPower n).toComplex.Realization) (j : Fin n) :
    (orderedPowerRealizationMap K n x j).1 = mapDomain (fun u : Fin n → V ↦ u j) x.1 := by
  classical exact SimplicialMap.realizationMap_val _ x
theorem orderedPowerRealizationMap_apply_proj [DecidableEq V]
    (x : (K.orderedPower n).toComplex.Realization) (j : Fin n) :
    orderedPowerRealizationMap K n x j = (K.orderedPowerProj n j).realizationMap x :=
  Subtype.ext ((orderedPowerRealizationMap_apply_val K n x j).trans
    ((K.orderedPowerProj n j).realizationMap_val x).symm)
theorem continuous_orderedPowerRealizationMap : Continuous (orderedPowerRealizationMap K n) := by
  classical exact continuous_pi fun j ↦ (K.orderedPowerProj n j).realizationMap.continuous
theorem orderedPowerRealizationMap_bijective :
    Function.Bijective (orderedPowerRealizationMap K n) := by
  classical
  refine ⟨fun x y h ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, huniq⟩ := existsUnique_chainPowerCoupling n
      (fun j ↦ (orderedPowerRealizationMap K n y j).1) (fun j ↦ Realization.nonneg _ _)
      (fun j ↦ K.isChain_face (support_mem _ _)) (fun j ↦ Realization.sum_eq_one _ _)
    exact (huniq x.1 (Realization.nonneg _ x) ((K.orderedPower n).isChain_face (support_mem _ x))
        (Realization.sum_eq_one _ x) fun j ↦ by
          rw [← orderedPowerRealizationMap_apply_val, h]).trans
      (huniq y.1 (Realization.nonneg _ y) ((K.orderedPower n).isChain_face (support_mem _ y))
        (Realization.sum_eq_one _ y) fun j ↦
          (orderedPowerRealizationMap_apply_val K n y j).symm).symm
  · obtain ⟨f, hfn, hfc, hfs, hfm, _⟩ := existsUnique_chainPowerCoupling n (fun j ↦ (y j).1)
      (fun j ↦ Realization.nonneg _ (y j)) (fun j ↦ K.isChain_face (support_mem _ (y j)))
      (fun j ↦ Realization.sum_eq_one _ (y j))
    have hne : f.support.Nonempty := by
      by_contra h0; rw [Finsupp.sum, not_nonempty_iff_eq_empty.mp h0, sum_empty] at hfs
      exact zero_ne_one hfs
    exact ⟨mkRealization _ f (mem_orderedPower_iff.mpr ⟨hne, hfc, fun j ↦ by
      rw [← support_mapDomain_of_nonneg hfn, hfm j]; exact support_mem _ (y j)⟩) hfn hfs,
      funext fun j ↦ Subtype.ext ((orderedPowerRealizationMap_apply_val K n _ j).trans (hfm j))⟩
/-- Homeomorphism $|K^n| \simeq_t |K|^n$ for a finite ordered simplicial complex $K$. -/
noncomputable def orderedPowerRealizationHomeomorph [Finite V] :
    (K.orderedPower n).toComplex.Realization ≃ₜ (Fin n → K.toComplex.Realization) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (orderedPowerRealizationMap_bijective K n))
    (continuous_orderedPowerRealizationMap K n)
@[simp] theorem orderedPowerRealizationHomeomorph_apply [Finite V]
    (x : (K.orderedPower n).toComplex.Realization) :
    orderedPowerRealizationHomeomorph K n x = orderedPowerRealizationMap K n x := by
  dsimp [orderedPowerRealizationHomeomorph]; rfl
theorem orderedPowerRealizationHomeomorph_apply_proj [Finite V] [DecidableEq V]
    (x : (K.orderedPower n).toComplex.Realization) (j : Fin n) :
    orderedPowerRealizationHomeomorph K n x j = (K.orderedPowerProj n j).realizationMap x :=
  orderedPowerRealizationMap_apply_proj K n x j
end RealizationPower

theorem not_isHomeomorph_orderedPowerRealizationMap_infinite :
    ∃ (V : Type) (_ : LinearOrder V) (K : AbstractSimplicialComplex V),
      ¬ IsHomeomorph (orderedPowerRealizationMap (ofLinearOrder K) 2) := by
  let _ : DecidableEq (Option (ℕ ⊕ (ℕ → ℕ))) := Classical.decEq _
  let K : AbstractSimplicialComplex (Option (ℕ ⊕ (ℕ → ℕ))) :=
    { faces := {σ | σ.Nonempty ∧ (σ.erase none).card ≤ 1}
      isRelLowerSet_faces := fun _ h ↦
        ⟨h.1, fun _ hτσ hτ ↦ ⟨hτ, (card_le_card (erase_subset_erase none hτσ)).trans h.2⟩⟩
      singleton_mem := fun v ↦ ⟨singleton_nonempty v, (card_le_card (erase_subset _ _)).trans
        (by simp)⟩ }
  let instLO : LinearOrder (Option (ℕ ⊕ (ℕ → ℕ))) := IsWellOrder.linearOrder WellOrderingRel
  let edge (a : ℕ ⊕ (ℕ → ℕ)) : (⊤ : AbstractSimplicialComplex (Fin 2)) →ₛ K :=
    ⟨![none, some a], fun σ hσ ↦ ⟨image_nonempty.mpr hσ,
      (card_le_card (t := {some a}) fun _ hv ↦ by
        rcases mem_image.mp (mem_erase.mp hv).2 with ⟨i, _, rfl⟩
        fin_cases i
        · exact False.elim ((mem_erase.mp hv).1 rfl)
        · exact mem_singleton_self _).trans (by simp)⟩⟩
  let wt (k : ℕ) : unitInterval :=
    ⟨1 / ((k : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  let ray (a : ℕ ⊕ (ℕ → ℕ)) (k : ℕ) : K.Realization :=
    (edge a).realizationMap (realizationOneSimplexHomeomorphUnitInterval.symm (wt k))
  have hray_t (a : ℕ ⊕ (ℕ → ℕ)) : Tendsto (ray a) atTop (𝓝 (K.vertex none)) := by
    have hz : (edge a).realizationMap (realizationOneSimplexHomeomorphUnitInterval.symm 0) =
        K.vertex none := by
      rw [(Homeomorph.symm_apply_eq _).mpr
        realizationOneSimplexHomeomorphUnitInterval_vertex_zero.symm,
        SimplicialMap.realizationMap_vertex]; rfl
    exact hz ▸ ((edge a).realizationMap.continuous.comp
      realizationOneSimplexHomeomorphUnitInterval.symm.continuous).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hray_s (a : ℕ ⊕ (ℕ → ℕ)) (k : ℕ) : some a ∈ (ray a k).1.support := by
    rw [mem_support_iff]; dsimp [ray]
    rw [SimplicialMap.realizationMap_val, show mapDomain (edge a) _ (some a) =
      mapDomain ![none, some a] _ (![none, some a] 1) from rfl, mapDomain_apply_of_injective
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> cases h <;> rfl),
      realizationOneSimplexHomeomorphUnitInterval_symm_apply_val_one]
    exact ne_of_gt (by dsimp [wt]; positivity)
  let S : Set (Fin 2 → K.Realization) :=
    {p | ∃ (m : ℕ) (f : ℕ → ℕ), p = ![ray (.inl m) (f m), ray (.inr f) m]}
  let Φ := orderedPowerRealizationMap (ofLinearOrder K) 2
  have hΦ := orderedPowerRealizationMap_bijective (ofLinearOrder K) 2
  have hT_closed : IsClosed (Φ ⁻¹' S) := by
    rw [isClosed_iff_faceInclusion]; intro σ
    refine Set.Subsingleton.isClosed fun z₁ ⟨m₁, f₁, hz₁⟩ z₂ ⟨m₂, f₂, hz₂⟩ ↦ ?_
    have hinj (j : Fin 2) (a₁ a₂ : ℕ ⊕ (ℕ → ℕ))
        (h₁ : some a₁ ∈ (Φ (faceInclusion _ σ z₁) j).1.support)
        (h₂ : some a₂ ∈ (Φ (faceInclusion _ σ z₂) j).1.support) : a₁ = a₂ := by
      have hc (z : StandardSimplex σ.1) (a : ℕ ⊕ (ℕ → ℕ))
          (ha : some a ∈ (Φ (faceInclusion _ σ z) j).1.support) :
          some a ∈ (σ.1.image (· j)).erase none := by
        rw [orderedPowerRealizationMap_apply_val,
          support_mapDomain_of_nonneg (Realization.nonneg _ _)] at ha
        exact mem_erase.mpr ⟨Option.some_ne_none a,
          image_subset_image (by simpa using StandardSimplex.support_subset z) ha⟩
      exact Option.some.inj (card_le_one.mp (σ.2.2.2 j).2 _ (hc z₁ a₁ h₁) _ (hc z₂ a₂ h₂))
    obtain rfl : m₁ = m₂ := Sum.inl.inj (hinj 0 _ _
      (congrFun hz₁ 0 ▸ hray_s _ _) (congrFun hz₂ 0 ▸ hray_s _ _))
    obtain rfl : f₁ = f₂ := Sum.inr.inj (hinj 1 _ _
      (congrFun hz₁ 1 ▸ hray_s _ _) (congrFun hz₂ 1 ▸ hray_s _ _))
    exact Subtype.ext (by
      simpa [faceInclusion_val] using congrArg Subtype.val (hΦ.1 (hz₁.trans hz₂.symm)))
  let p₀ : Fin 2 → K.Realization := fun _ ↦ K.vertex none
  have hp₀_not : p₀ ∉ S := fun ⟨m, f, h⟩ ↦ Option.some_ne_none _ (mem_singleton.mp
    ((support_vertex K none ▸ congrArg (fun q : K.Realization ↦ q.1.support) (congrFun h 0)) ▸
      hray_s (.inl m) (f m)))
  have hp₀_cl : p₀ ∈ closure S := mem_closure_iff_nhds.mpr fun W hW ↦ by
    obtain ⟨I, U, hUm, hUW⟩ := Filter.mem_pi'.mp (nhds_pi (a := p₀) ▸ hW)
    choose f hf using fun m : ℕ ↦ ((hray_t (.inl m)).eventually (hUm 0)).exists
    obtain ⟨m, hm⟩ := ((hray_t (.inr f)).eventually (hUm 1)).exists
    exact ⟨_, hUW fun j _ ↦ match j with | 0 => hf m | 1 => hm, m, f, rfl⟩
  exact ⟨Option (ℕ ⊕ (ℕ → ℕ)), instLO, K, fun hh ↦ hp₀_not
    ((Set.image_preimage_eq S hΦ.2 ▸ hh.isClosedMap _ hT_closed).closure_subset hp₀_cl)⟩

/-! ### 3. Equivariant Simplicial Complexes and Iterated Subdivision -/

/-- Left group action of $G$ on $V$ sending faces of $K$ to faces of $K$. -/
def IsSimplicialComplexAction (G : Type*) [Group G] {V : Type*}
    (act : G → V → V) (K : AbstractSimplicialComplex V) : Prop :=
  (∀ v : V, act 1 v = v) ∧ (∀ (g₁ g₂ : G) (v : V), act (g₁ * g₂) v = act g₁ (act g₂ v)) ∧
  (∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → @Finset.image _ _ (Classical.decEq V) (act g) σ ∈ K)
theorem isSimplicialComplexAction_def (G : Type*) [Group G] {V : Type*}
    (act : G → V → V) (K : AbstractSimplicialComplex V) :
    IsSimplicialComplexAction G act K ↔ (∀ v : V, act 1 v = v) ∧
      (∀ (g₁ g₂ : G) (v : V), act (g₁ * g₂) v = act g₁ (act g₂ v)) ∧
      (∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → @Finset.image _ _ (Classical.decEq V) (act g) σ ∈ K) :=
  Iff.rfl
@[simp] theorem isSimplicialComplexAction_iff_image (G : Type*) [Group G] {V : Type*}
    [DecidableEq V] (act : G → V → V) (K : AbstractSimplicialComplex V) :
    IsSimplicialComplexAction G act K ↔ (∀ v : V, act 1 v = v) ∧
      (∀ (g₁ g₂ : G) (v : V), act (g₁ * g₂) v = act g₁ (act g₂ v)) ∧
      (∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K → σ.image (act g) ∈ K) := by
  rw [isSimplicialComplexAction_def]; simp_rw [image_eq_image (i₂ := ‹DecidableEq V›)]
theorem isSimplicialComplexAction_iff_isSimplicialAction {G V : Type*} [Group G] [MulAction G V]
    (K : AbstractSimplicialComplex V) :
    IsSimplicialComplexAction G (· • ·) K ↔ K.IsSimplicialAction G := by
  classical
  rw [isSimplicialComplexAction_iff_image, isSimplicialAction_iff]
  refine ⟨fun ⟨_, _, h⟩ g _ hσ ↦ ?_, fun h ↦ ⟨one_smul G, mul_smul, fun g _ hσ ↦ ?_⟩⟩ <;>
    simpa [Finset.map_eq_image] using h g hσ

section ActionAPI
variable {G V : Type*} [Group G] {act : G → V → V} {K : AbstractSimplicialComplex V}
theorem IsSimplicialComplexAction.image_mem [DecidableEq V]
    (hact : IsSimplicialComplexAction G act K) (g : G) {σ : Finset V} (hσ : σ ∈ K) :
    σ.image (act g) ∈ K := ((isSimplicialComplexAction_iff_image G act K).mp hact).2.2 g hσ
theorem IsSimplicialComplexAction.injective (hact : IsSimplicialComplexAction G act K) (g : G) :
    Function.Injective (act g) := fun u v huv ↦ by
  rw [show u = act (g⁻¹ * g) u by rw [inv_mul_cancel, hact.1], hact.2.1, huv, ← hact.2.1,
    inv_mul_cancel, hact.1]
/-- Simplicial automorphism $g : K \to K$ induced by `act g`. -/
def actionSimplicialMap [DecidableEq V] (hact : IsSimplicialComplexAction G act K) (g : G) :
    K →ₛ K := ⟨act g, fun _ hσ ↦ hact.image_mem g hσ⟩
@[simp] theorem actionSimplicialMap_apply [DecidableEq V]
    (hact : IsSimplicialComplexAction G act K) (g : G) (v : V) :
    actionSimplicialMap hact g v = act g v := by dsimp [actionSimplicialMap]; rfl
theorem image_actionSimplicialMap_openStarRealization [DecidableEq V]
    (hact : IsSimplicialComplexAction G act K) (g : G) (v : V) :
    (actionSimplicialMap hact g).realizationMap '' K.openStarRealization v =
      K.openStarRealization (act g v) := by
  have hsub (h : G) (u : V) : (actionSimplicialMap hact h).realizationMap ''
      K.openStarRealization u ⊆ K.openStarRealization (act h u) := by
    rintro _ ⟨x, hx, rfl⟩; rw [mem_openStarRealization] at hx ⊢
    rwa [SimplicialMap.realizationMap_val, show ⇑(actionSimplicialMap hact h) = act h from rfl,
      mapDomain_apply_of_injective (hact.injective h)]
  refine Set.Subset.antisymm (hsub g v) fun y hy ↦
    ⟨(actionSimplicialMap hact g⁻¹).realizationMap y,
     by simpa [← hact.2.1, hact.1] using hsub g⁻¹ (act g v) ⟨y, hy, rfl⟩, Subtype.ext ?_⟩
  rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val, ← mapDomain_comp,
    show ⇑(actionSimplicialMap hact g) ∘ ⇑(actionSimplicialMap hact g⁻¹) = id from
      funext fun _ ↦ by simp [← hact.2.1, hact.1], mapDomain_id]
/-- Induced left action of $G$ on the face poset of $K$. -/
noncomputable def facePermAct (hact : IsSimplicialComplexAction G act K) (g : G) (σ : 𝒳(K)) :
    𝒳(K) := let _ := Classical.decEq V; ⟨σ.1.image (act g), hact.image_mem g σ.2⟩
@[simp] theorem facePermAct_coe [DecidableEq V] (hact : IsSimplicialComplexAction G act K) (g : G)
    (σ : 𝒳(K)) : (facePermAct hact g σ : Finset V) = σ.1.image (act g) := by
  classical ext v; simp [facePermAct]
@[simp] theorem mem_facePermAct_iff (hact : IsSimplicialComplexAction G act K) (g : G)
    (σ : 𝒳(K)) (w : V) : w ∈ (facePermAct hact g σ).1 ↔ ∃ v ∈ σ.1, act g v = w := by
  classical rw [facePermAct_coe, mem_image]
theorem isSimplicialComplexAction_barycentricSubdivision
    (hact : IsSimplicialComplexAction G act K) :
    IsSimplicialComplexAction G (facePermAct hact) sd(K) := by
  classical
  refine (isSimplicialComplexAction_iff_image _ _ _).mpr
    ⟨fun _ ↦ Subtype.ext (by ext; simp [hact.1]),
     fun _ _ _ ↦ Subtype.ext (by ext; simp [hact.2.1]), fun g _ hτ ↦ ?_⟩
  rw [mem_barycentricSubdivision_iff] at hτ ⊢
  exact ⟨image_nonempty.mpr hτ.1, isChain_image hτ.2 fun σ₁ σ₂ h ↦ by
    change (facePermAct hact g σ₁).1 ⊆ (facePermAct hact g σ₂).1; simp [image_subset_image h]⟩
end ActionAPI

/-- Simplicial $G$-action on an ordered complex preserving vertex order on every simplex. -/
def IsOrderedSimplicialComplexAction (G : Type*) [Group G] {V : Type*} [PartialOrder V]
    (act : G → V → V) (K : OrderedSimplicialComplex V) : Prop :=
  IsSimplicialComplexAction G act K.toComplex ∧
  ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K.toComplex → ∀ u ∈ σ, ∀ v ∈ σ, u ≤ v → act g u ≤ act g v
theorem isOrderedSimplicialComplexAction_def (G : Type*) [Group G] {V : Type*} [PartialOrder V]
    (act : G → V → V) (K : OrderedSimplicialComplex V) :
    IsOrderedSimplicialComplexAction G act K ↔ IsSimplicialComplexAction G act K.toComplex ∧
      ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K.toComplex →
        ∀ u ∈ σ, ∀ v ∈ σ, u ≤ v → act g u ≤ act g v := Iff.rfl
theorem IsOrderedSimplicialComplexAction.toSimplicial {G V : Type*} [Group G] [PartialOrder V]
    {act : G → V → V} {K : OrderedSimplicialComplex V}
    (hact : IsOrderedSimplicialComplexAction G act K) :
    IsSimplicialComplexAction G act K.toComplex := hact.1

/-- $G$-equivariance of a vertex map $\phi : V \to W$. -/
def IsEquivariantSimplicialMap (G : Type*) {V W : Type*}
    (actV : G → V → V) (actW : G → W → W) (φ : V → W) : Prop :=
  ∀ (g : G) (v : V), φ (actV g v) = actW g (φ v)
@[simp] theorem isEquivariantSimplicialMap_iff (G : Type*) {V W : Type*}
    (actV : G → V → V) (actW : G → W → W) (φ : V → W) :
    IsEquivariantSimplicialMap G actV actW φ ↔
      ∀ (g : G) (v : V), φ (actV g v) = actW g (φ v) := Iff.rfl

theorem isOrderedSimplicialComplexAction_orderedPower {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := V) (n := n)) (K.orderedPower n) := by
  classical
  have hmono : ∀ g : Equiv.Perm (Fin n), Monotone (permActTuple (X := V) g) :=
    fun g _ _ h k ↦ by rw [permActTuple_apply, permActTuple_apply]; exact h (g⁻¹ k)
  refine ⟨(isSimplicialComplexAction_iff_image _ _ _).mpr
    ⟨one_permActTuple, mul_permActTuple, fun g σ hσ ↦ ?_⟩, fun g _ _ _ _ _ _ h ↦ hmono g h⟩
  rw [mem_orderedPower_iff] at hσ ⊢
  refine ⟨image_nonempty.mpr hσ.1, isChain_image hσ.2.1 (hmono g), fun j ↦ ?_⟩
  rw [show (σ.image (permActTuple g)).image (· j) = σ.image (· (g⁻¹ j)) by ext; simp]
  exact hσ.2.2 (g⁻¹ j)
theorem orderedPowerRealizationMap_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n : ℕ) (g : Equiv.Perm (Fin n))
    (x : (K.orderedPower n).toComplex.Realization) :
    orderedPowerRealizationMap K n ((actionSimplicialMap
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial g).realizationMap x) =
      permActTuple g (orderedPowerRealizationMap K n x) := by
  ext j : 1; apply Subtype.ext
  rw [orderedPowerRealizationMap_apply_val, SimplicialMap.realizationMap_val,
    ← mapDomain_comp, permActTuple_apply, orderedPowerRealizationMap_apply_val]
  congr 1; ext u; exact permActTuple_apply g u j
theorem isOrderedSimplicialComplexAction_barycentricSubdivision {G V : Type*} [Group G]
    {act : G → V → V} {K : AbstractSimplicialComplex V}
    (hact : IsSimplicialComplexAction G act K) :
    IsOrderedSimplicialComplexAction G (facePermAct hact) (ofBarycentricSubdivision K) := by
  classical
  refine ⟨isSimplicialComplexAction_barycentricSubdivision hact, fun g _ _ σ₁ _ σ₂ _ hle ↦ ?_⟩
  change (facePermAct hact g σ₁).1 ⊆ (facePermAct hact g σ₂).1; simp [image_subset_image hle]

/-! ### 4. Iterated Barycentric Subdivision and Simplicial Approximation of Identity -/

section IterSubdivDefs
variable {V : Type*} (K : AbstractSimplicialComplex V)
/-- Dependent pair bundling the $r$-th iterated barycentric subdivision $\mathrm{sd}^r(K)$. -/
@[expose] noncomputable def iterSubdivPair : ℕ → Σ (W : Type _), AbstractSimplicialComplex W
  | 0 => ⟨V, K⟩ | r + 1 => ⟨𝒳((iterSubdivPair r).2), sd((iterSubdivPair r).2)⟩
/-- Ambient vertex type of $\mathrm{sd}^r(K)$. -/
abbrev IterSubdivVertex (r : ℕ) : Type _ := (iterSubdivPair K r).1
instance instDecidableEqIterSubdivVertex [DecidableEq V] :
    (r : ℕ) → DecidableEq (IterSubdivVertex K r)
  | 0 => ‹DecidableEq V›
  | r + 1 => let _ := instDecidableEqIterSubdivVertex r; (inferInstance : DecidableEq 𝒳(_))
/-- The $r$-th iterated barycentric subdivision $\mathrm{sd}^r(K)$. -/
@[expose] noncomputable def iterSubdiv (r : ℕ) :
    AbstractSimplicialComplex (IterSubdivVertex K r) := (iterSubdivPair K r).2
theorem iterSubdiv_zero : iterSubdiv K 0 = K := rfl
theorem iterSubdiv_succ (r : ℕ) : iterSubdiv K (r + 1) = sd(iterSubdiv K r) := rfl
/-- Canonical homeomorphism $|\mathrm{sd}^r(K)| \simeq_t |K|$. -/
noncomputable def iterSubdivRealizationHomeomorph :
    (r : ℕ) → (iterSubdiv K r).Realization ≃ₜ K.Realization
  | 0 => Homeomorph.refl _
  | r + 1 => (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r)).trans
      (iterSubdivRealizationHomeomorph r)
@[simp] theorem iterSubdivRealizationHomeomorph_zero (x : K.Realization) :
    iterSubdivRealizationHomeomorph K 0 x = x := by dsimp [iterSubdivRealizationHomeomorph]; rfl
@[simp] theorem iterSubdivRealizationHomeomorph_succ (r : ℕ)
    (x : (iterSubdiv K (r + 1)).Realization) : iterSubdivRealizationHomeomorph K (r + 1) x =
      iterSubdivRealizationHomeomorph K r
        (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r) x) := by
  dsimp [iterSubdivRealizationHomeomorph]; rfl
/-- Barycenter of a face $\sigma \in K$ in $|K|$. -/
noncomputable def simplexBarycenter (σ : Finset V) (hσ : σ ∈ K) : K.Realization := by
  classical
  exact ⟨K.faceBarycenter ⟨σ, hσ⟩,
    (mem_realization_iff (K := K)).mpr ⟨σ, hσ, K.faceBarycenter_mem ⟨σ, hσ⟩⟩⟩
theorem simplexBarycenter_mem_openStar {σ : Finset V} (hσ : σ ∈ K) {v : V} (hv : v ∈ σ) :
    simplexBarycenter K σ hσ ∈ K.openStarRealization v := by
  classical
  rw [mem_openStarRealization]; change 0 < K.faceBarycenter ⟨σ, hσ⟩ v
  rw [faceBarycenter_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)]
  exact inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨v, hv⟩))
end IterSubdivDefs

section IterSubdivEquiv
variable {G V : Type*} [Group G] {act : G → V → V} {K : AbstractSimplicialComplex V}
/-- Induced left group action on `IterSubdivVertex K r` from a simplicial action on `K`. -/
noncomputable def iterSubdivAction (hact : IsSimplicialComplexAction G act K) :
    (r : ℕ) → Σ' (act_r : G → IterSubdivVertex K r → IterSubdivVertex K r),
      IsSimplicialComplexAction G act_r (iterSubdiv K r)
  | 0 => ⟨act, hact⟩
  | r + 1 => let prev := iterSubdivAction hact r
      ⟨facePermAct prev.2, isSimplicialComplexAction_barycentricSubdivision prev.2⟩
@[simp] theorem iterSubdivAction_zero_fst (hact : IsSimplicialComplexAction G act K) :
    (iterSubdivAction hact 0).1 = act := by dsimp [iterSubdivAction]
@[simp] theorem iterSubdivAction_succ_fst (hact : IsSimplicialComplexAction G act K) (r : ℕ) :
    (iterSubdivAction hact (r + 1)).1 = facePermAct (iterSubdivAction hact r).2 := by
  dsimp [iterSubdivAction]; rfl
theorem barycentricSubdivisionRealizationHomeomorph_actionSimplicialMap [DecidableEq V]
    (hact : IsSimplicialComplexAction G act K) (g : G) (x : sd(K).Realization) :
    barycentricSubdivisionRealizationHomeomorph K
      ((actionSimplicialMap (isSimplicialComplexAction_barycentricSubdivision hact) g
        ).realizationMap x) = (actionSimplicialMap hact g).realizationMap
        (barycentricSubdivisionRealizationHomeomorph K x) := by
  apply Subtype.ext
  simp only [barycentricSubdivisionRealizationHomeomorph_apply, SimplicialMap.realizationMap_val,
    barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_eq_linearCombination]
  have hcomp := Finsupp.lmapDomain_linearCombination ℝ
    (actionSimplicialMap (isSimplicialComplexAction_barycentricSubdivision hact) g)
    (v := K.faceBarycenter) (v' := K.faceBarycenter)
    (Finsupp.lmapDomain ℝ ℝ (actionSimplicialMap hact g)) fun σ ↦ by
      ext w; simp only [Finsupp.lmapDomain_apply, faceBarycenter_apply]
      rw [show w = act g (act g⁻¹ w) by rw [← hact.2.1, mul_inv_cancel, hact.1],
        show ⇑(actionSimplicialMap hact g) = act g from rfl,
        mapDomain_apply_of_injective (hact.injective g),
        show ((actionSimplicialMap (isSimplicialComplexAction_barycentricSubdivision hact) g
          σ).1 : Finset V) = σ.1.image (act g) from facePermAct_coe hact g σ,
        card_image_of_injective σ.1 (hact.injective g)]
      simp [(hact.injective g).eq_iff]
  simpa only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] using
    congrArg (fun φ : (𝒳(K) →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) ↦ φ x.1) hcomp
theorem iterSubdivRealizationHomeomorph_actionSimplicialMap [DecidableEq V]
    (hact : IsSimplicialComplexAction G act K) (r : ℕ) (g : G)
    (x : (iterSubdiv K r).Realization) :
    iterSubdivRealizationHomeomorph K r
      ((actionSimplicialMap (iterSubdivAction hact r).2 g).realizationMap x) =
      (actionSimplicialMap hact g).realizationMap (iterSubdivRealizationHomeomorph K r x) := by
  induction r with
  | zero => rfl
  | succ r ih => exact (congrArg (iterSubdivRealizationHomeomorph K r)
      (barycentricSubdivisionRealizationHomeomorph_actionSimplicialMap
        (iterSubdivAction hact r).2 g (x : sd(iterSubdiv K r).Realization))).trans (ih _)
end IterSubdivEquiv

/-- Star condition characterizing simplicial approximations $\phi : V(K) \to V(L)$ of $f$. -/
def IsSimplicialApprox {V W : Type*} (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (f : K.Realization → L.Realization) (φ : V → W) : Prop :=
  ∀ v : V, f '' K.openStarRealization v ⊆ L.openStarRealization (φ v)
@[simp] theorem isSimplicialApprox_iff {V W : Type*} (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (f : K.Realization → L.Realization) (φ : V → W) :
    IsSimplicialApprox K L f φ ↔
      ∀ v : V, f '' K.openStarRealization v ⊆ L.openStarRealization (φ v) := Iff.rfl

section ApproxMap
variable {V W : Type*} [DecidableEq W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} {f : K.Realization → L.Realization}
private lemma approx_image_subset_support {φ : V → W} (hφ : IsSimplicialApprox K L f φ)
    {σ : Finset V} (hσ : σ ∈ K) : σ.image φ ⊆ (f (simplexBarycenter K σ hσ)).1.support :=
  fun _ hw ↦ let ⟨v, hv, hvw⟩ := mem_image.mp hw
    hvw ▸ L.mem_openStarRealization_iff_mem_support.mp
      (hφ v ⟨_, simplexBarycenter_mem_openStar K hσ hv, rfl⟩)
/-- Simplicial map $K \to L$ induced by a vertex map satisfying `IsSimplicialApprox`. -/
def simplicialMapOfApprox {φ : V → W} (happrox : IsSimplicialApprox K L f φ) : K →ₛ L :=
  ⟨φ, fun _ hσ ↦ (L.isRelLowerSet_faces (support_mem L _)).2
    (approx_image_subset_support happrox hσ) (image_nonempty.mpr (K.isRelLowerSet_faces hσ).1)⟩
@[simp] theorem simplicialMapOfApprox_apply {φ : V → W} (happrox : IsSimplicialApprox K L f φ)
    (v : V) : simplicialMapOfApprox happrox v = φ v := by dsimp [simplicialMapOfApprox]; rfl
theorem areContiguous_of_isSimplicialApprox {φ ψ : K →ₛ L} (hφ : IsSimplicialApprox K L f φ)
    (hψ : IsSimplicialApprox K L f ψ) : AreContiguous φ ψ :=
  fun _ hσ ↦ (L.isRelLowerSet_faces (support_mem L _)).2
    (union_subset (approx_image_subset_support hφ hσ) (approx_image_subset_support hψ hσ))
    (Finset.Nonempty.inl (image_nonempty.mpr (K.isRelLowerSet_faces hσ).1))
theorem support_realizationMap_subset_of_isSimplicialApprox {φ : K →ₛ L}
    (hφ : IsSimplicialApprox K L f φ) (x : K.Realization) :
    (φ.realizationMap x).1.support ⊆ (f x).1.support := fun _ hw ↦ by
  rw [SimplicialMap.realizationMap_val, support_mapDomain_of_nonneg (Realization.nonneg _ x),
    mem_image] at hw
  rcases hw with ⟨v, hv, rfl⟩
  exact L.mem_openStarRealization_iff_mem_support.mp
    (hφ v ⟨x, K.mem_openStarRealization_iff_mem_support.mpr hv, rfl⟩)
end ApproxMap

section OrderedApprox
variable {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V)
private lemma exists_max_face (σ : 𝒳(K.toComplex)) : ∃ x, IsGreatest (σ.1 : Set V) x :=
  (K.isChain_face σ.2).exists_isGreatest σ.1.finite_toSet
    (coe_nonempty.mpr (K.toComplex.isRelLowerSet_faces σ.2).1)
/-- Greatest vertex of a face $\sigma$ of an ordered simplicial complex $K$. -/
noncomputable def orderedMaxVertex (σ : 𝒳(K.toComplex)) : V := (exists_max_face K σ).choose
theorem orderedMaxVertex_mem (σ : 𝒳(K.toComplex)) : orderedMaxVertex K σ ∈ σ.1 :=
  mem_coe.mp (exists_max_face K σ).choose_spec.1
theorem le_orderedMaxVertex (σ : 𝒳(K.toComplex)) {v : V} (hv : v ∈ σ.1) :
    v ≤ orderedMaxVertex K σ := (exists_max_face K σ).choose_spec.2 (mem_coe.mpr hv)
/-- Order-preserving map $\tau : \mathcal{X}(K) \to V(K)$ sending each face to its max vertex. -/
noncomputable def orderedMaxVertexOrderHom : 𝒳(K.toComplex) →o V :=
  ⟨orderedMaxVertex K, fun σ₁ σ₂ hle ↦ le_orderedMaxVertex K σ₂ (hle (orderedMaxVertex_mem K σ₁))⟩
@[simp] theorem orderedMaxVertexOrderHom_apply (σ : 𝒳(K.toComplex)) :
    orderedMaxVertexOrderHom K σ = orderedMaxVertex K σ := by
  dsimp [orderedMaxVertexOrderHom]; rfl
/-- Canonical simplicial approximation $\iota : \mathrm{sd}(K) \to K$ of $\mathrm{id}_{|K|}$. -/
noncomputable def orderedApproxId [DecidableEq V] : sd(K.toComplex) →ₛ K.toComplex :=
  ⟨orderedMaxVertex K, fun τ hτ ↦ by
    have hτ' := mem_barycentricSubdivision_iff.mp hτ
    obtain ⟨σm, _, hge⟩ := hτ'.2.exists_isGreatest τ.finite_toSet (coe_nonempty.mpr hτ'.1)
    exact (K.toComplex.isRelLowerSet_faces σm.2).2 (fun _ hv ↦ let ⟨σ, hσ, h⟩ := mem_image.mp hv
      h ▸ hge (mem_coe.mpr hσ) (orderedMaxVertex_mem K σ)) (image_nonempty.mpr hτ'.1)⟩
@[simp] theorem orderedApproxId_apply [DecidableEq V] (σ : 𝒳(K.toComplex)) :
    orderedApproxId K σ = orderedMaxVertex K σ := by dsimp [orderedApproxId]; rfl
theorem isSimplicialApprox_orderedApproxId [DecidableEq V] :
    IsSimplicialApprox sd(K.toComplex) K.toComplex
      (barycentricSubdivisionRealizationHomeomorph K.toComplex) (orderedApproxId K) := by
  rintro σ _ ⟨x, hx, rfl⟩; rw [mem_openStarRealization] at hx ⊢
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply]
  have hpos : 0 < x.1 σ * if orderedApproxId K σ ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0 := by
    rw [ite_eq_left_iff.mpr fun h ↦
      False.elim (h (orderedApproxId_apply K σ ▸ orderedMaxVertex_mem K σ))]
    exact mul_pos hx (inv_pos.mpr
      (Nat.cast_pos.mpr (card_pos.mpr (K.toComplex.isRelLowerSet_faces σ.2).1)))
  exact hpos.trans_le ((single_le_sum (f := fun ρ ↦ x.1 ρ * if orderedApproxId K σ ∈ ρ.1 then
      (ρ.1.card : ℝ)⁻¹ else 0) (fun ρ _ ↦ mul_nonneg (Realization.nonneg _ x ρ)
      (by split_ifs <;> positivity)) (mem_support_iff.mpr hx.ne')).trans_eq
    (sum_congr rfl fun _ _ ↦ by congr 1; split_ifs <;> rfl))
instance instPartialOrderIterSubdivVertex :
    (r : ℕ) → PartialOrder (IterSubdivVertex K.toComplex r)
  | 0 => ‹PartialOrder V› | r + 1 => (inferInstance : PartialOrder 𝒳(iterSubdiv K.toComplex r))
/-- Canonical ordered simplicial complex structure on $\mathrm{sd}^r(K)$. -/
@[expose] noncomputable def iterOrderedSubdiv (r : ℕ) :
    OrderedSimplicialComplex (IterSubdivVertex K.toComplex r) where
  toComplex := iterSubdiv K.toComplex r
  isChain_face := match r with
    | 0 => K.isChain_face | _ + 1 => fun _ hσ ↦ (mem_barycentricSubdivision_iff.mp hσ).2
@[simp] theorem iterOrderedSubdiv_toComplex (r : ℕ) :
    (iterOrderedSubdiv K r).toComplex = iterSubdiv K.toComplex r := rfl
/-- Iterated $r$-fold simplicial approximation $\iota^r : \mathrm{sd}^r(K) \to K$. -/
noncomputable def iterOrderedApproxId [DecidableEq V] :
    (r : ℕ) → (iterSubdiv K.toComplex r) →ₛ K.toComplex
  | 0 => SimplicialMap.id K.toComplex.toPreAbstractSimplicialComplex
  | r + 1 => (iterOrderedApproxId r).comp (orderedApproxId (iterOrderedSubdiv K r))
@[simp] theorem iterOrderedApproxId_zero [DecidableEq V] : iterOrderedApproxId K 0 =
    SimplicialMap.id K.toComplex.toPreAbstractSimplicialComplex := by dsimp [iterOrderedApproxId]
@[simp] theorem iterOrderedApproxId_succ [DecidableEq V] (r : ℕ) :
    iterOrderedApproxId K (r + 1) =
      (iterOrderedApproxId K r).comp (orderedApproxId (iterOrderedSubdiv K r)) := by
  dsimp [iterOrderedApproxId]; rfl
theorem iterOrderedApproxId_one [DecidableEq V] :
    iterOrderedApproxId K 1 = orderedApproxId K := by
  rw [iterOrderedApproxId_succ, iterOrderedApproxId_zero]; exact SimplicialMap.id_comp _
theorem isSimplicialApprox_iterOrderedApproxId [DecidableEq V] (r : ℕ) :
    IsSimplicialApprox (iterSubdiv K.toComplex r) K.toComplex
      (iterSubdivRealizationHomeomorph K.toComplex r) (iterOrderedApproxId K r) := by
  induction r with
  | zero =>
    rintro v _ ⟨x, hx, rfl⟩
    let v' : V := v
    let x' : K.toComplex.Realization := x
    change iterSubdivRealizationHomeomorph K.toComplex 0 x' ∈
      K.toComplex.openStarRealization (iterOrderedApproxId K 0 v)
    rw [iterSubdivRealizationHomeomorph_zero, iterOrderedApproxId_zero]
    change x' ∈ K.toComplex.openStarRealization
      (SimplicialMap.id K.toComplex.toPreAbstractSimplicialComplex v')
    rw [SimplicialMap.id_apply]
    exact hx
  | succ r ih =>
    rintro σ _ ⟨x, hx, rfl⟩
    change (iterSubdivRealizationHomeomorph K.toComplex r)
        (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K.toComplex r) x) ∈
      K.toComplex.openStarRealization (iterOrderedApproxId K (r + 1) σ)
    have heq : iterOrderedApproxId K (r + 1) σ =
        iterOrderedApproxId K r (orderedApproxId (iterOrderedSubdiv K r) σ) :=
      (congrFun (congrArg DFunLike.coe (iterOrderedApproxId_succ K r)) σ).trans
        (SimplicialMap.comp_apply _ _ σ)
    rw [heq]
    exact ih _ ⟨_, isSimplicialApprox_orderedApproxId (iterOrderedSubdiv K r) σ ⟨x, hx, rfl⟩,
      rfl⟩
end OrderedApprox

theorem orderedApproxId_equivariant {G V : Type*} [Group G] [PartialOrder V] [DecidableEq V]
    {act : G → V → V} {K : OrderedSimplicialComplex V}
    (hact : IsOrderedSimplicialComplexAction G act K) :
    IsEquivariantSimplicialMap G (facePermAct hact.toSimplicial) act (orderedApproxId K) := by
  intro g σ; rw [orderedApproxId_apply, orderedApproxId_apply]
  let τ := facePermAct hact.toSimplicial g σ
  obtain ⟨v, hv, hve⟩ := (mem_facePermAct_iff hact.toSimplicial g σ _).mp
    (orderedMaxVertex_mem K τ)
  exact le_antisymm (hve ▸ hact.2 g σ.2 v hv _ (orderedMaxVertex_mem K σ)
    (le_orderedMaxVertex K σ hv)) (le_orderedMaxVertex K τ
      ((mem_facePermAct_iff hact.toSimplicial g σ _).mpr ⟨_, orderedMaxVertex_mem K σ, rfl⟩))
theorem iterOrderedApproxId_equivariant {G V : Type*} [Group G] [PartialOrder V] [DecidableEq V]
    {act : G → V → V} {K : OrderedSimplicialComplex V}
    (hact : IsOrderedSimplicialComplexAction G act K) (r : ℕ) :
    IsEquivariantSimplicialMap G (iterSubdivAction hact.toSimplicial r).1 act
      (iterOrderedApproxId K r) := by
  have hord : ∀ k : ℕ, IsOrderedSimplicialComplexAction G
      (iterSubdivAction hact.toSimplicial k).1 (iterOrderedSubdiv K k)
    | 0 => hact
    | k + 1 => isOrderedSimplicialComplexAction_barycentricSubdivision
        (iterSubdivAction hact.toSimplicial k).2
  induction r with
  | zero =>
    intro g v
    rw [iterSubdivAction_zero_fst, iterOrderedApproxId_zero]
    let v' : V := v
    change SimplicialMap.id K.toComplex.toPreAbstractSimplicialComplex (act g v') =
      act g (SimplicialMap.id K.toComplex.toPreAbstractSimplicialComplex v')
    simp only [SimplicialMap.id_apply]
  | succ r ih =>
    intro g σ
    have hs (τ : 𝒳(iterSubdiv K.toComplex r)) : iterOrderedApproxId K (r + 1) τ =
        iterOrderedApproxId K r (orderedApproxId (iterOrderedSubdiv K r) τ) :=
      (congrFun (congrArg DFunLike.coe (iterOrderedApproxId_succ K r)) τ).trans
        (SimplicialMap.comp_apply _ _ τ)
    exact (hs (facePermAct (iterSubdivAction hact.toSimplicial r).2 g σ)).trans
      ((congrArg (iterOrderedApproxId K r) (orderedApproxId_equivariant (hord r) g σ)).trans
        ((ih g _).trans (congrArg (act g) (hs σ).symm)))

/-! ### 5. Mesh Shrink and Finite-Complex Joint Simplicial Approximation -/

private noncomputable def iterSubdivLinearMap {V : Type*} (K : AbstractSimplicialComplex V) :
    (r : ℕ) → (IterSubdivVertex K r →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)
  | 0 => LinearMap.id
  | r + 1 => (iterSubdivLinearMap K r).comp (barycentricSubdivisionLinearMap (iterSubdiv K r))
private lemma iterSubdivRealizationHomeomorph_val {V : Type*} (K : AbstractSimplicialComplex V) :
    ∀ (r : ℕ) (x : (iterSubdiv K r).Realization),
      (iterSubdivRealizationHomeomorph K r x).1 = iterSubdivLinearMap K r x.1
  | 0, _ => rfl
  | r + 1, x => by
      let y : sd(iterSubdiv K r).Realization := x
      change (iterSubdivRealizationHomeomorph K r
          (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r) y)).1 =
        iterSubdivLinearMap K r (barycentricSubdivisionLinearMap (iterSubdiv K r) y.1)
      rw [iterSubdivRealizationHomeomorph_val K r,
        barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val]
private noncomputable def l1Norm {V : Type*} [Fintype V] (v : V →₀ ℝ) : ℝ := ∑ c : V, |v c|
private lemma l1Norm_sum_smul_le {V ι : Type*} [Fintype V] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (g : ι → V →₀ ℝ) (B : ℝ) (hB : ∀ i ∈ s, l1Norm (g i) ≤ B) :
    l1Norm (∑ i ∈ s, r i • g i) ≤ (∑ i ∈ s, r i) * B := by
  calc l1Norm (∑ i ∈ s, r i • g i) ≤ ∑ c : V, ∑ i ∈ s, r i * |g i c| := sum_le_sum fun c _ ↦ by
        rw [Finset.sum_apply']
        exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i hi ↦ by
          rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hr i hi)])
    _ = ∑ i ∈ s, r i * l1Norm (g i) := by
        rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ i ∈ s, r i) * B := by
        rw [Finset.sum_mul]
        exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hB i hi) (hr i hi)
private lemma l1_barycentric_step {V W : Type*} [Fintype V] (M : AbstractSimplicialComplex W)
    (L : (W →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)) {B : ℝ} (hB0 : 0 ≤ B) (hdim : ∀ τ ∈ M, τ.card ≤ Fintype.card V)
    (hM : ∀ τ ∈ M, ∀ w ∈ τ, ∀ z ∈ τ, l1Norm (L (single w 1) - L (single z 1)) ≤ B)
    {σ : Finset 𝒳(M)} (hσ : σ ∈ sd(M)) {a b : 𝒳(M)} (ha : a ∈ σ) (hb : b ∈ σ) :
    l1Norm (L.comp (barycentricSubdivisionLinearMap M) (single a 1) -
      L.comp (barycentricSubdivisionLinearMap M) (single b 1)) ≤
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1)) * B := by
  classical
  let p := fun w : W ↦ L (single w 1)
  have hbary (ρ : 𝒳(M)) : L.comp (barycentricSubdivisionLinearMap M) (single ρ 1) =
      (ρ.1.card : ℝ)⁻¹ • ∑ w ∈ ρ.1, p w := by
    have hfb : M.faceBarycenter ρ = (ρ.1.card : ℝ)⁻¹ • ∑ w ∈ ρ.1, single w (1 : ℝ) := by
      ext u; simp [faceBarycenter_apply, single_apply]
    rw [LinearMap.comp_apply, barycentricSubdivisionLinearMap_single, hfb, map_smul, map_sum]
  have hle (ρ₁ ρ₂ : 𝒳(M)) (h12 : ρ₁ ≤ ρ₂) : l1Norm (L.comp (barycentricSubdivisionLinearMap M)
      (single ρ₁ 1) - L.comp (barycentricSubdivisionLinearMap M) (single ρ₂ 1)) ≤
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1)) * B := by
    have h1p := card_pos.mpr (M.isRelLowerSet_faces ρ₁.2).1
    have hc₁ : (0 : ℝ) < ρ₁.1.card := Nat.cast_pos.mpr h1p
    have hc₂ : (0 : ℝ) < ρ₂.1.card := Nat.cast_pos.mpr (card_pos.mpr (M.isRelLowerSet_faces ρ₂.2).1)
    let B' := ρ₂.1 \ ρ₁.1; let S := ρ₁.1 ×ˢ B'
    have hcardB : (B'.card : ℝ) + ρ₁.1.card = ρ₂.1.card := by
      exact_mod_cast card_sdiff_add_card_eq_card h12
    have hid : (ρ₁.1.card : ℝ)⁻¹ • (∑ w ∈ ρ₁.1, p w) - (ρ₂.1.card : ℝ)⁻¹ • (∑ z ∈ ρ₂.1, p z) =
        ∑ q ∈ S, ((ρ₁.1.card : ℝ) * ρ₂.1.card)⁻¹ • (p q.1 - p q.2) := by
      rw [← Finset.smul_sum, sum_product]; apply Finsupp.ext; intro c
      have hsumB : (∑ z ∈ B', p z c) + (∑ w ∈ ρ₁.1, p w c) = ∑ z ∈ ρ₂.1, p z c := sum_sdiff h12
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul,
        sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hnum : (B'.card : ℝ) * (∑ x ∈ ρ₁.1, p x c) - (ρ₁.1.card : ℝ) * (∑ x ∈ B', p x c) =
          (ρ₂.1.card : ℝ) * (∑ x ∈ ρ₁.1, p x c) - (ρ₁.1.card : ℝ) * (∑ x ∈ ρ₂.1, p x c) := by
        linear_combination (∑ x ∈ ρ₁.1, p x c) * hcardB - (ρ₁.1.card : ℝ) * hsumB
      rw [hnum]; field_simp [ne_of_gt hc₁, ne_of_gt hc₂]
    rw [hbary ρ₁, hbary ρ₂, hid]
    refine (l1Norm_sum_smul_le S (fun _ ↦ ((ρ₁.1.card : ℝ) * ρ₂.1.card)⁻¹)
      (fun _ _ ↦ by positivity) (fun q ↦ p q.1 - p q.2) B fun q hq ↦
        let ⟨hw, hz⟩ := mem_product.mp hq
        hM ρ₂.1 ρ₂.2 q.1 (h12 hw) q.2 (sdiff_subset hz)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul,
      show (ρ₁.1.card : ℝ) * B'.card * ((ρ₁.1.card : ℝ) * ρ₂.1.card)⁻¹ =
        (B'.card : ℝ) / ρ₂.1.card by field_simp [ne_of_gt hc₁, ne_of_gt hc₂]]
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hc₂ (by positivity)).mpr
      (by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr h1p,
        show (ρ₂.1.card : ℝ) ≤ Fintype.card V from Nat.cast_le.mpr (hdim ρ₂.1 ρ₂.2)])) hB0
  rcases (mem_barycentricSubdivision_iff.mp hσ).2.total (mem_coe.mpr ha) (mem_coe.mpr hb) with
    h | h
  · exact hle a b h
  · simpa [l1Norm, abs_sub_comm] using hle b a h

theorem iterSubdiv_face_diam_bound {V : Type*} [Finite V] (K : AbstractSimplicialComplex V) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (r : ℕ) (σ : Finset (IterSubdivVertex K r)), σ ∈ iterSubdiv K r →
      ∀ (x y : (iterSubdiv K r).Realization), x.1.support ⊆ σ → y.1.support ⊆ σ →
        l1HalfDist K (iterSubdivRealizationHomeomorph K r x)
          (iterSubdivRealizationHomeomorph K r y) ≤ q ^ r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let q : ℝ := (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1)
  have hdim : ∀ (k : ℕ) (τ : Finset (IterSubdivVertex K k)),
      τ ∈ iterSubdiv K k → τ.card ≤ Fintype.card V := by
    intro k; induction k with
    | zero => exact fun (τ : Finset V) _ ↦ card_le_univ τ
    | succ _ ihk => exact fun _ hτ ↦ card_le_of_mem_barycentricSubdivision ihk hτ
  have hvert : ∀ (r : ℕ) (σ : Finset (IterSubdivVertex K r)), σ ∈ iterSubdiv K r →
      ∀ a ∈ σ, ∀ b ∈ σ,
        l1Norm (iterSubdivLinearMap K r (single a 1) - iterSubdivLinearMap K r (single b 1)) ≤
          2 * q ^ r := by
    intro r; induction r with
    | zero =>
        intro _ _ a _ b _; rw [pow_zero, mul_one]; let a' : V := a; let b' : V := b
        have h := l1HalfDist_vertex_le_one K (K.vertex a') b'
        rw [l1HalfDist_eq_sum K (subset_univ _) (subset_univ _), vertex_val, vertex_val] at h
        change l1Norm (single a' (1 : ℝ) - single b' (1 : ℝ)) ≤ 2; dsimp [l1Norm]
        have h2 : ∑ c : V, |single a' (1 : ℝ) c - single b' (1 : ℝ) c| ≤ 2 := by linarith
        simpa [Finsupp.sub_apply] using h2
    | succ r ih =>
        exact fun _ hσ _ ha _ hb ↦ (l1_barycentric_step (iterSubdiv K r) (iterSubdivLinearMap K r)
          (by positivity) (hdim r) ih hσ ha hb).trans_eq (by rw [pow_succ']; ring)
  refine ⟨q, by positivity, by rw [div_lt_one (by positivity)]; linarith,
    fun r σ hσ x y hx hy ↦ ?_⟩
  let L := iterSubdivLinearMap K r
  have hconv (z : (iterSubdiv K r).Realization) (v : V →₀ ℝ)
      (hzv : ∀ a ∈ z.1.support, l1Norm (L (single a 1) - v) ≤ 2 * q ^ r) :
      l1Norm (L z.1 - v) ≤ 2 * q ^ r := by
    have hz1 : ∑ a ∈ z.1.support, z.1 a = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one _ z
    have hLz : L z.1 - v = ∑ a ∈ z.1.support, z.1 a • (L (single a 1) - v) := by
      simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hz1, one_smul]; congr 1
      conv_lhs => rw [← (by simpa [Finsupp.sum] using z.1.sum_single :
        ∑ a ∈ z.1.support, z.1 a • single a (1 : ℝ) = z.1)]
      rw [map_sum]; exact sum_congr rfl fun _ _ ↦ map_smul L _ _
    simpa [← hLz, hz1, one_mul] using l1Norm_sum_smul_le z.1.support z.1
      (fun a _ ↦ Realization.nonneg _ z a) (fun a ↦ L (single a 1) - v) (2 * q ^ r) hzv
  rw [l1HalfDist_eq_sum K (subset_univ _) (subset_univ _),
    iterSubdivRealizationHomeomorph_val, iterSubdivRealizationHomeomorph_val]
  have hxy := hconv y (L x.1) fun b hb ↦ by
    simpa [l1Norm, abs_sub_comm] using
      hconv x (L (single b 1)) fun a ha ↦ hvert r σ hσ a (hx ha) b (hy hb)
  have hsym : (∑ c : V, |L x.1 c - L y.1 c|) = l1Norm (L y.1 - L x.1) :=
    sum_congr rfl fun c _ ↦ by rw [Finsupp.sub_apply, abs_sub_comm]
  linarith

theorem exists_iterSubdiv_subordinate_cover {V ι : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) (U : ι → Set K.Realization) (hopen : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) : ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (∀ σ ∈ iterSubdiv K r,
        ∃ i, iterSubdivRealizationHomeomorph K r '' {x | x.1.support ⊆ σ} ⊆ U i) ∧
      (∀ v : IterSubdivVertex K r, ∃ i,
        iterSubdivRealizationHomeomorph K r '' (iterSubdiv K r).openStarRealization v ⊆ U i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hind := (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isInducing
  choose W hWo hWp using fun i ↦ hind.isOpen_iff.mp (hopen i)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range K.continuous_realization_coe) hWo fun _ ⟨x, hx⟩ ↦ by
      subst hx; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨i, by rwa [← hWp i] at hi⟩
  obtain ⟨q, hq0, hq1, hdiam⟩ := iterSubdiv_face_diam_bound K
  obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one hδ hq1; refine ⟨r₀, fun r hr ↦ ?_⟩
  let h := iterSubdivRealizationHomeomorph K r
  have hsub (S : Set (iterSubdiv K r).Realization) (v₀ : IterSubdivVertex K r)
      (hS : ∀ x ∈ S, l1HalfDist K (h x) (h ((iterSubdiv K r).vertex v₀)) ≤ q ^ r) :
      ∃ i, h '' S ⊆ U i := by
    let z₀ := (iterSubdiv K r).vertex v₀
    obtain ⟨i, hi⟩ := hleb ((h z₀).1 : V → ℝ) ⟨h z₀, rfl⟩; refine ⟨i, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [← hWp i]; refine hi (Metric.mem_ball.mpr ?_)
    exact ((dist_pi_le_iff (l1HalfDist_nonneg K _ _)).mpr fun w ↦ by
      rw [Real.dist_eq]; exact abs_sub_le_l1HalfDist K _ _ w).trans_lt
      ((hS x hx).trans_lt ((pow_le_pow_of_le_one hq0 hq1.le hr).trans_lt hr₀))
  refine ⟨fun σ hσ ↦ let ⟨v₀, hv₀⟩ := ((iterSubdiv K r).isRelLowerSet_faces hσ).1
    hsub _ v₀ fun x hx ↦ hdiam r σ hσ x _ hx (by rwa [support_vertex, singleton_subset_iff]),
    fun v ↦ hsub _ v fun x hx ↦ hdiam r x.1.support (support_mem _ x) x _ Finset.Subset.rfl (by
      rw [support_vertex, singleton_subset_iff]
      exact (iterSubdiv K r).mem_openStarRealization_iff_mem_support.mp hx)⟩

theorem exists_iterSubdiv_joint_simplicialApprox {V W : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) {c : ℕ}
    (f g : Fin c → C(K.Realization, L.Realization))
    (hfg : ∀ (l : Fin c) (x : K.Realization),
      ∃ w : W, f l x ∈ L.openStarRealization w ∧ g l x ∈ L.openStarRealization w) :
    ∃ r₀ : ℕ, ∀ (l : Fin c) (v : IterSubdivVertex K r₀), ∃ w : W,
      (f l ∘ iterSubdivRealizationHomeomorph K r₀) ''
        (iterSubdiv K r₀).openStarRealization v ⊆ L.openStarRealization w ∧
      (g l ∘ iterSubdivRealizationHomeomorph K r₀) ''
        (iterSubdiv K r₀).openStarRealization v ⊆ L.openStarRealization w := by
  let U : (Fin c → W) → Set K.Realization := fun ω ↦
    ⋂ l, ((f l) ⁻¹' L.openStarRealization (ω l) ∩ (g l) ⁻¹' L.openStarRealization (ω l))
  obtain ⟨r₀, hr₀⟩ := exists_iterSubdiv_subordinate_cover K U
    (fun ω ↦ isOpen_iInter_of_finite fun l ↦
      ((L.isOpen_openStarRealization (ω l)).preimage (f l).continuous).inter
        ((L.isOpen_openStarRealization (ω l)).preimage (g l).continuous))
    (Set.eq_univ_of_forall fun x ↦ by
      choose ω hω using fun l ↦ hfg l x; exact Set.mem_iUnion.mpr ⟨ω, Set.mem_iInter.mpr hω⟩)
  refine ⟨r₀, fun l v ↦ let ⟨ω, hω⟩ := (hr₀ r₀ le_rfl).2 v
    ⟨ω l, fun _ ⟨x, hx, he⟩ ↦ he ▸ ((Set.mem_iInter.mp (hω ⟨x, hx, rfl⟩)) l).1,
     fun _ ⟨x, hx, he⟩ ↦ he ▸ ((Set.mem_iInter.mp (hω ⟨x, hx, rfl⟩)) l).2⟩⟩

/-! ### 6. Symmetric Contiguity of Simplicial Maps -/

/-- Simplicial maps $\phi_1, \dots, \phi_n : K \to L$ on a simplicial $\Sigma_n$-complex $K$ are
**symmetrically contiguous** if $\phi_{g(j)}(g \cdot v) = \phi_j(v)$ and they connect to a
$\Sigma_n$-invariant map $\phi_* : K \to L$ through equivariant $1$-contiguous steps. -/
def SymmetricallyContiguous {V W : Type*} [DecidableEq W] {n : ℕ}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (act : Equiv.Perm (Fin n) → V → V) (φ : Fin n → (K →ₛ L)) : Prop :=
  (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (v : V), φ (g j) (act g v) = φ j v) ∧
  ∃ (c : ℕ), 0 < c ∧ ∃ (φ_star : K →ₛ L) (chain : Fin (c + 1) → Fin n → (K →ₛ L)),
    (∀ (g : Equiv.Perm (Fin n)) (v : V), φ_star (act g v) = φ_star v) ∧
    (∀ j : Fin n, chain 0 j = φ_star) ∧ (∀ j : Fin n, chain (Fin.last c) j = φ j) ∧
    (∀ (l : Fin c) (j : Fin n), AreContiguous (chain l.castSucc j) (chain l.succ j)) ∧
    (∀ (l : Fin (c + 1)) (g : Equiv.Perm (Fin n)) (j : Fin n) (v : V),
      chain l (g j) (act g v) = chain l j v)
theorem symmetricallyContiguous_def {V W : Type*} [DecidableEq W] {n : ℕ}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (act : Equiv.Perm (Fin n) → V → V) (φ : Fin n → (K →ₛ L)) :
    SymmetricallyContiguous act φ ↔
      (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (v : V), φ (g j) (act g v) = φ j v) ∧
      ∃ (c : ℕ), 0 < c ∧ ∃ (φ_star : K →ₛ L) (chain : Fin (c + 1) → Fin n → (K →ₛ L)),
        (∀ (g : Equiv.Perm (Fin n)) (v : V), φ_star (act g v) = φ_star v) ∧
        (∀ j : Fin n, chain 0 j = φ_star) ∧ (∀ j : Fin n, chain (Fin.last c) j = φ j) ∧
        (∀ (l : Fin c) (j : Fin n), AreContiguous (chain l.castSucc j) (chain l.succ j)) ∧
        (∀ (l : Fin (c + 1)) (g : Equiv.Perm (Fin n)) (j : Fin n) (v : V),
          chain l (g j) (act g v) = chain l j v) := Iff.rfl
theorem SymmetricallyContiguous.comp_right {V V' W : Type*} [DecidableEq V] [DecidableEq W] {n : ℕ}
    {K' : AbstractSimplicialComplex V'} {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} {act' : Equiv.Perm (Fin n) → V' → V'}
    {act : Equiv.Perm (Fin n) → V → V} {φ : Fin n → (K →ₛ L)} (h : SymmetricallyContiguous act φ)
    (ψ : K' →ₛ K) (hψ : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) act' act ψ) :
    SymmetricallyContiguous act' (fun j ↦ (φ j).comp ψ) := by
  obtain ⟨heq, c, hc, φ_star, chain, hstar, h0, hlast, hcont, hchain_eq⟩ := h
  exact ⟨fun g j v ↦ by simp [hψ g v, heq g j (ψ v)], c, hc, φ_star.comp ψ,
    fun l j ↦ (chain l j).comp ψ, fun g v ↦ by simp [hψ g v, hstar g (ψ v)],
    fun j ↦ by simp [h0 j], fun j ↦ by simp [hlast j], fun l j ↦ (hcont l j).comp_right ψ,
    fun l g j v ↦ by simp [hψ g v, hchain_eq l g j (ψ v)]⟩
end Papers.arxiv_2104_03038
