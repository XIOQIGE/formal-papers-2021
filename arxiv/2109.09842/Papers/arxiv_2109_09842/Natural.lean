module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2109_09842.DigraphHomotopy

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Natural Path Homology of Directed Hypergraphs

This module formalizes the natural digraph functor $\mathfrak{N} : \mathcal{DH} \to \mathcal{D}$,
the natural path homology groups $H_*^{\mathbf{n}}(G; R) = H_*(\mathfrak{D} \circ \mathfrak{N}(G);
R)$, the explicit all-degree calculation of $H_*^{\mathbf{n}}(G; \mathbb{R})$ on the 8-vertex,
9-arrow directed hypergraph whose natural digraph is the double cone over a directed 3-cycle, the
box-product commutation $\mathfrak{N}(G) \mathbin{\square} I_1 \cong
\mathfrak{N}(G \mathbin{\square} I_1)$, and unconditional homotopy invariance of natural path
homology on $\mathcal{DH}$ and ${h}\mathcal{DH}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09842.naturalDigraph`,
  `Papers.arxiv_2109_09842.isLoopless_naturalDigraph`,
  `Papers.arxiv_2109_09842.naturalDigraphVertMap`,
  `Papers.arxiv_2109_09842.naturalDigraphHom`,
  `Papers.arxiv_2109_09842.naturalDigraphMap`,
  `Papers.arxiv_2109_09842.naturalDigraphFunctor`,
  `Papers.arxiv_2109_09842.naturalPathComplexFunctor`,
  `Papers.arxiv_2109_09842.naturalPathHomology`,
  `Papers.arxiv_2109_09842.naturalPathHomologyMap`,
  `Papers.arxiv_2109_09842.naturalPathHomologyFunctor`
- `Papers.arxiv_2109_09842.example319G`,
  `Papers.arxiv_2109_09842.suspCycle3Digraph`,
  `Papers.arxiv_2109_09842.naturalDigraphExample319Iso`,
  `Papers.arxiv_2109_09842.naturalPathHomologyExample319Equiv`,
  `Papers.arxiv_2109_09842.omegaSubmodule_suspCycle3Digraph_add_three_eq_bot`,
  `Papers.arxiv_2109_09842.example319_naturalPathHomology_real`
- `Papers.arxiv_2109_09842.naturalBoxProdEquiv`,
  `Papers.arxiv_2109_09842.naturalBoxProdIso`,
  `Papers.arxiv_2109_09842.naturalBoxProdToMap`,
  `Papers.arxiv_2109_09842.naturalBoxProdFromMap`,
  `Papers.arxiv_2109_09842.naturalDigraphMap_homotopic`,
  `Papers.arxiv_2109_09842.naturalPathHomologyMap_eq_of_homotopic`,
  `Papers.arxiv_2109_09842.naturalPathHomologyIso_of_homotopyEquiv`,
  `Papers.arxiv_2109_09842.homotopyNaturalHomologyFunctor`,
  `Papers.arxiv_2109_09842.naturalPathHomologyIso_G₀_H₀`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.4, ``):
  - ``: `naturalDigraph`, `isLoopless_naturalDigraph`, `naturalDigraphVertMap`,
    `naturalDigraphHom`, `naturalDigraphMap`, `naturalDigraphFunctor`, `naturalPathComplexFunctor`,
    `naturalPathHomology`, `naturalPathHomologyMap`.
  - ``, ``: `example319G`, `suspCycle3Digraph`,
    `naturalDigraphExample319Iso`, `naturalPathHomologyExample319Equiv`,
    `finrank_naturalPathHomology_example319_zero`,
    `subsingleton_naturalPathHomology_example319_one`,
    `naturalPathHomologyExample319TwoEquiv`,
    `subsingleton_naturalPathHomology_example319_add_three`,
    `example319_naturalPathHomology_real`.
  - ``: `naturalBoxProdEquiv`, `naturalBoxProdIso`, `naturalBoxProdToMap`,
    `naturalBoxProdFromMap`.
  - ``: `naturalDigraphMap_homotopic`, `naturalPathHomologyMap_eq_of_homotopic`,
    `naturalPathHomologyIso_of_homotopyEquiv`, `homotopyNaturalHomologyFunctor`,
    `naturalPathHomologyIso_G₀_H₀`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Natural Digraph $\mathfrak{N}(G)$, Functoriality, and Natural Path Homology -/

section NaturalDigraph

/-- The natural digraph $\mathfrak{N}(G) = (V_G^n, E_G^n)$ of a directed hypergraph `G`, whose
vertices are the nonempty endpoint subsets $C \in \mathbf{P}_{01}(G)$ and whose directed edges are
pairs $(C_1, C_2)$ with $(C_1, C_2) \in E_G$. -/
def naturalDigraph {V : Type*} (G : DirHypergraph V) : Digraph G.endpointSets where
  Adj C₁ C₂ := (C₁.1, C₂.1) ∈ G.arrows

/-- Definitional unfolding of `naturalDigraph`. -/
lemma naturalDigraph_def {V : Type*} (G : DirHypergraph V) :
    naturalDigraph G = ⟨fun C₁ C₂ ↦ (C₁.1, C₂.1) ∈ G.arrows⟩ := rfl

@[simp, grind =] theorem naturalDigraph_adj_iff {V : Type*} {G : DirHypergraph V}
    {C₁ C₂ : G.endpointSets} :
    (naturalDigraph G).Adj C₁ C₂ ↔ (C₁.1, C₂.1) ∈ G.arrows := .rfl

/-- For every directed hypergraph `G`, its natural digraph $\mathfrak{N}(G)$ is loopless, because
every arrow of `G` has nonempty disjoint origin and end sets. -/
theorem isLoopless_naturalDigraph {V : Type*} (G : DirHypergraph V) :
    (naturalDigraph G).IsLoopless := by
  intro C hC
  obtain ⟨x, hx⟩ := G.orig_nonempty (C.1, C.1) hC
  exact Set.disjoint_left.mp (G.disjoint_orig_end (C.1, C.1) hC) hx hx

/-- Vertex map $f_V^n : V_G^n \to V_H^n$ induced by a morphism `f : G.Hom H` of directed
hypergraphs, sending each endpoint subset $C \in \mathbf{P}_{01}(G)$ to $f_V(C) \in
\mathbf{P}_{01}(H)$. -/
def naturalDigraphVertMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) (C : G.endpointSets) : H.endpointSets :=
  ⟨f.mapVerts '' C.1, by exact f.map_endpointSets C.2⟩

@[simp] theorem coe_naturalDigraphVertMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) (C : G.endpointSets) :
    (naturalDigraphVertMap f C : Set W) = f.mapVerts '' C.1 := rfl

@[simp] theorem naturalDigraphVertMap_id {V : Type*} (G : DirHypergraph V) (C : G.endpointSets) :
    naturalDigraphVertMap (DirHypergraph.Hom.id G) C = C :=
  Subtype.ext (Set.image_id C.1)

@[simp] theorem naturalDigraphVertMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) (C : F.endpointSets) :
    naturalDigraphVertMap (g.comp f) C =
      naturalDigraphVertMap g (naturalDigraphVertMap f C) :=
  Subtype.ext (Set.image_comp g.mapVerts f.mapVerts C.1)

/-- Every morphism of directed hypergraphs strictly maps directed edges of $\mathfrak{N}(G)$ to
directed edges of $\mathfrak{N}(H)$. -/
theorem naturalDigraphVertMap_adj {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {C₁ C₂ : G.endpointSets} (h : (naturalDigraph G).Adj C₁ C₂) :
    (naturalDigraph H).Adj (naturalDigraphVertMap f C₁) (naturalDigraphVertMap f C₂) :=
  f.map_arrow_mem h

/-- Strict arc-preserving digraph homomorphism $\mathfrak{N}(G) \to \mathfrak{N}(H)$ induced by a
morphism `f : G.Hom H` of directed hypergraphs. -/
def naturalDigraphHom {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : (naturalDigraph G).Hom (naturalDigraph H) where
  toFun := naturalDigraphVertMap f
  map_rel' := by exact fun h ↦ naturalDigraphVertMap_adj f h

@[simp] theorem naturalDigraphHom_apply {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) (C : G.endpointSets) :
    naturalDigraphHom f C = naturalDigraphVertMap f C := rfl

@[simp] theorem naturalDigraphHom_id {V : Type*} (G : DirHypergraph V) :
    naturalDigraphHom (DirHypergraph.Hom.id G) = RelHom.id _ :=
  RelHom.ext (naturalDigraphVertMap_id G)

/-- Composition law for `naturalDigraphHom`. -/
theorem naturalDigraphHom_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) :
    naturalDigraphHom (g.comp f) = (naturalDigraphHom g).comp (naturalDigraphHom f) :=
  RelHom.ext (naturalDigraphVertMap_comp g f)

/-- Induced morphism $[\mathfrak{N}(f)] : \mathfrak{N}(G) \to \mathfrak{N}(H)$ of digraphs
associated to a morphism `f : G.Hom H` of directed hypergraphs. -/
def naturalDigraphMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : DigraphMap (naturalDigraph G) (naturalDigraph H) where
  mapVerts := naturalDigraphVertMap f
  map_adj h := by exact Or.inl (naturalDigraphVertMap_adj f h)

@[simp] theorem naturalDigraphMap_mapVerts {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) :
    (naturalDigraphMap f).mapVerts = naturalDigraphVertMap f := rfl

@[simp] theorem naturalDigraphMap_id {V : Type*} (G : DirHypergraph V) :
    naturalDigraphMap (DirHypergraph.Hom.id G) = DigraphMap.id (naturalDigraph G) :=
  DigraphMap.ext (funext (naturalDigraphVertMap_id G))

/-- Functoriality of `naturalDigraphMap` under composition of directed hypergraph morphisms. -/
theorem naturalDigraphMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) :
    naturalDigraphMap (g.comp f) = (naturalDigraphMap g).comp (naturalDigraphMap f) :=
  DigraphMap.ext (funext (naturalDigraphVertMap_comp g f))

/-- The natural digraph functor $\mathfrak{N} : \mathcal{DH} \to \mathcal{D}$ from the category of
directed hypergraphs to the category of loopless digraphs. -/
def naturalDigraphFunctor : DirHypergraphCat.{u} ⥤ LooplessDigraphCat.{u} where
  obj G :=
    { V := G.hypergraph.endpointSets
      digraph := naturalDigraph G.hypergraph
      isLoopless := by exact isLoopless_naturalDigraph G.hypergraph }
  map f := naturalDigraphMap f
  map_id G := by exact naturalDigraphMap_id G.hypergraph
  map_comp f g := by exact naturalDigraphMap_comp g f

/-- The composite functor $\mathfrak{D} \circ \mathfrak{N} : \mathcal{DH} \to \mathcal{P}$ sending
a directed hypergraph `G` to the GLMY path complex of its natural digraph $\mathfrak{N}(G)$. -/
def naturalPathComplexFunctor : DirHypergraphCat.{u} ⥤ PathComplexCat.{u} :=
  naturalDigraphFunctor.{u} ⋙ digraphPathComplexFunctor.{u}

/-- The natural path homology $H_n^{\mathbf{n}}(G; R) = H_n(\mathfrak{D}(\mathfrak{N}(G)); R)$ of a
directed hypergraph `G` in degree `n` with coefficients in `R`. -/
abbrev naturalPathHomology (R : Type*) [CommRing R] {V : Type*} (G : DirHypergraph V) (n : ℕ) :
    Type _ :=
  digraphPathHomology R (naturalDigraph G) n

/-- Induced `R`-linear map $H_n^{\mathbf{n}}(f; R) : H_n^{\mathbf{n}}(G; R) \to
H_n^{\mathbf{n}}(H; R)$ on natural path homology. -/
noncomputable def naturalPathHomologyMap (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) (n : ℕ) :
    naturalPathHomology R G n →ₗ[R] naturalPathHomology R H n :=
  pathHomologyMap R (digraphMapToPathComplexHom (naturalDigraphMap f)) n

@[simp] theorem naturalPathHomologyMap_id (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) :
    naturalPathHomologyMap R (DirHypergraph.Hom.id G) n = LinearMap.id := by
  rw [naturalPathHomologyMap, naturalDigraphMap_id, digraphMapToPathComplexHom_id,
    pathHomologyMap_id]

/-- Composition law for `naturalPathHomologyMap`. -/
theorem naturalPathHomologyMap_comp (R : Type*) [CommRing R] {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) (n : ℕ) :
    naturalPathHomologyMap R (g.comp f) n =
      (naturalPathHomologyMap R g n).comp (naturalPathHomologyMap R f n) := by
  rw [naturalPathHomologyMap, naturalDigraphMap_comp, digraphMapToPathComplexHom_comp,
    pathHomologyMap_comp]
  rfl

/-- Natural path homology functor $H_n^{\mathbf{n}}(-; R) : \mathcal{DH} \to \mathrm{Mod}_R$. -/
noncomputable def naturalPathHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    DirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R where
  obj G := ModuleCat.of R (naturalPathHomology R G.hypergraph n)
  map f := ModuleCat.ofHom (naturalPathHomologyMap R f n)
  map_id G := by
    apply ModuleCat.hom_ext
    exact naturalPathHomologyMap_id R G.hypergraph n
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact naturalPathHomologyMap_comp R g f n

/-- Forward `DigraphMap` associated to a digraph isomorphism `φ : D₁.Iso D₂`. -/
def naturalDigraphIsoMap {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : DigraphMap D₁ D₂ where
  mapVerts := φ
  map_adj h := by exact Or.inl (φ.map_rel_iff.mpr h)

/-- Isomorphism of GLMY path complexes induced by a digraph isomorphism `φ : D₁.Iso D₂`. -/
def naturalDigraphIsoPathComplexIso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : (digraphPathComplex D₁).Iso (digraphPathComplex D₂) where
  hom := digraphMapToPathComplexHom (naturalDigraphIsoMap φ)
  inv := digraphMapToPathComplexHom (naturalDigraphIsoMap φ.symm)
  inv_comp_hom := by exact PathComplex.Hom.ext (funext φ.symm_apply_apply)
  hom_comp_inv := by exact PathComplex.Hom.ext (funext φ.apply_symm_apply)

/-- Linear isomorphism on digraph path homology induced by a digraph isomorphism `φ : D₁.Iso D₂`. -/
noncomputable def naturalDigraphIsoHomologyEquiv (R : Type*) [CommRing R] {V W : Type*}
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) (n : ℕ) :
    digraphPathHomology R D₁ n ≃ₗ[R] digraphPathHomology R D₂ n :=
  pathHomologyIso R (naturalDigraphIsoPathComplexIso φ) n

end NaturalDigraph

/-! ## 2. Explicit Natural Path Homology Computation (`` and ``) -/

section Example319

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (g : α → β →₀ M) (b : β) :
    (∑ a ∈ s, g a) b = ∑ a ∈ s, g a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma toRegChain_apply (R : Type*) [CommRing R] {V : Type*} {n : ℕ}
    (c : AllChain R V n) (f : RegPath V n) :
    toRegChain R V n c f = c f.1 := rfl

private lemma regBoundary_single_apply (R : Type*) [CommRing R] {V : Type*} [DecidableEq V] {n : ℕ}
    (p : RegPath V (n + 1)) (r : R) (f : RegPath V n) :
    regBoundary R V n (Finsupp.single p r) f =
      ∑ q : Fin (n + 2), if facePath q p.1 = f.1 then (-1 : R) ^ (q : ℕ) * r else 0 := by
  rw [regBoundary_single, toRegChain_apply, allBoundary_single, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h₁
  · exact mul_one _
  · exact mul_zero _

private lemma regBoundary_apply (R : Type*) [CommRing R] {V : Type*} [DecidableEq V] {n : ℕ}
    (x : RegChain R V (n + 1)) (f : RegPath V n) :
    regBoundary R V n x f =
      ∑ p ∈ x.support, ∑ q : Fin (n + 2),
        if facePath q p.1 = f.1 then (-1 : R) ^ (q : ℕ) * x p else 0 := by
  conv_lhs => rw [← x.sum_single]
  rw [Finsupp.sum, map_sum, finsupp_sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ regBoundary_single_apply R p (x p) f

private lemma facePath_two_eq_iff {V : Type*} (p : Fin 3 → V) (f : Fin 2 → V) :
    (facePath (0 : Fin 3) p = f ↔ p 1 = f 0 ∧ p 2 = f 1) ∧
    (facePath (1 : Fin 3) p = f ↔ p 0 = f 0 ∧ p 2 = f 1) ∧
    (facePath (2 : Fin 3) p = f ↔ p 0 = f 0 ∧ p 1 = f 1) := by
  refine ⟨⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩,
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩,
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩⟩ <;>
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> [exact h0; exact h1]

private lemma regBoundary_two_apply (R : Type*) [CommRing R] {V : Type*} [DecidableEq V]
    (p : RegPath V 2) (r : R) (f : RegPath V 1) :
    regBoundary R V 1 (Finsupp.single p r) f =
      (if p.1 1 = f.1 0 ∧ p.1 2 = f.1 1 then r else 0) +
      (if p.1 0 = f.1 0 ∧ p.1 2 = f.1 1 then -r else 0) +
      (if p.1 0 = f.1 0 ∧ p.1 1 = f.1 1 then r else 0) := by
  rw [regBoundary_single_apply, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := facePath_two_eq_iff p.1 f.1
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, even_two, Even.neg_one_pow, h0, h1, h2]

private lemma adj_of_regPath_mem_digraphPathComplex {V : Type*} {D : Digraph V} {n : ℕ}
    {p : RegPath V n} (hp : p.1 ∈ (digraphPathComplex D).paths n) (k : Fin n) :
    D.Adj (p.1 k.castSucc) (p.1 k.succ) :=
  (hp k).resolve_right (p.2 k)

private lemma digraphPathComplex_paths_zero {V : Type*} (D : Digraph V) :
    (digraphPathComplex D).paths 0 = Set.univ := by
  ext p; simp

private lemma omegaSubmodule_digraphPathComplex_one (R : Type*) [CommRing R] {V : Type*}
    (D : Digraph V) :
    omegaSubmodule R (digraphPathComplex D) 1 =
      allowedRegSubmodule R (digraphPathComplex D) 1 := by
  ext x
  simp only [mem_omegaSubmodule_succ_iff, mem_allowedRegSubmodule_iff,
    digraphPathComplex_paths_zero, mem_univ, implies_true, and_true]

/-- The 8-vertex, 9-arrow directed hypergraph on `Fin 8` (`0..7` representing `{1..8}`), with six
arrows from `{0}` and `{1}` to `{2, 3}`, `{4, 5}`, `{6, 7}` and three arrows forming a directed
3-cycle on `{2, 3}`, `{4, 5}`, and `{6, 7}`. -/
def example319G : DirHypergraph (Fin 8) where
  arrows :=
    {({0}, {2, 3}), ({0}, {4, 5}), ({0}, {6, 7}),
     ({1}, {2, 3}), ({1}, {4, 5}), ({1}, {6, 7}),
     ({2, 3}, {4, 5}), ({4, 5}, {6, 7}), ({6, 7}, {2, 3})}
  orig_nonempty := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  end_nonempty := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  disjoint_orig_end := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;> fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ := by
    intro v; fin_cases v
    · exact ⟨({0}, {2, 3}), Or.inl rfl, by simp⟩
    · exact ⟨({1}, {2, 3}), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
    · exact ⟨({0}, {2, 3}), Or.inl rfl, by simp⟩
    · exact ⟨({0}, {2, 3}), Or.inl rfl, by simp⟩
    · exact ⟨({0}, {4, 5}), Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨({0}, {4, 5}), Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨({0}, {6, 7}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨({0}, {6, 7}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩

/-- The 5-vertex double-cone digraph over a directed 3-cycle, with cone apices `0, 1` directed to
each vertex of the 3-cycle `2 → 3 → 4 → 2`. -/
def suspCycle3Digraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)

/-- Decidable adjacency instance on `suspCycle3Digraph`. -/
instance instDecidableRelSuspCycle3DigraphAdj : DecidableRel suspCycle3Digraph.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable
      ((u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)))

/-- `suspCycle3Digraph` is loopless. -/
theorem isLoopless_suspCycle3Digraph : suspCycle3Digraph.IsLoopless := by
  intro v; fin_cases v <;> decide

/-- Enumeration of the five endpoint subsets `{0}, {1}, {2, 3}, {4, 5}, {6, 7}` of `example319G`.
-/
def suspCycle3VertSet : Fin 5 → Set (Fin 8)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2, 3}
  | 3 => {4, 5}
  | 4 => {6, 7}

private lemma suspCycle3VertSet_mem_endpointSets (i : Fin 5) :
    suspCycle3VertSet i ∈ example319G.endpointSets := by
  fin_cases i
  · exact Or.inl ⟨{2, 3}, Or.inl rfl⟩
  · exact Or.inl ⟨{2, 3}, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact Or.inr ⟨{0}, Or.inl rfl⟩
  · exact Or.inr ⟨{0}, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨{0}, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma suspCycle3VertSet_injective : Function.Injective suspCycle3VertSet := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso
       have h0 := Set.ext_iff.mp h 0
       have h1 := Set.ext_iff.mp h 1
       have h2 := Set.ext_iff.mp h 2
       have h4 := Set.ext_iff.mp h 4
       simp [suspCycle3VertSet] at h0 h1 h2 h4)

private lemma exists_suspCycle3VertSet_of_mem_endpointSets {C : Set (Fin 8)}
    (hC : C ∈ example319G.endpointSets) : ∃ i : Fin 5, suspCycle3VertSet i = C := by
  rcases hC with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with h | h | h | h | h | h | h | h | h
  · exact ⟨0, (congrArg Prod.fst h).symm⟩
  · exact ⟨0, (congrArg Prod.fst h).symm⟩
  · exact ⟨0, (congrArg Prod.fst h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm⟩
  · exact ⟨1, (congrArg Prod.fst h).symm⟩
  · exact ⟨2, (congrArg Prod.fst h).symm⟩
  · exact ⟨3, (congrArg Prod.fst h).symm⟩
  · exact ⟨4, (congrArg Prod.fst h).symm⟩
  · exact ⟨2, (congrArg Prod.snd h).symm⟩
  · exact ⟨3, (congrArg Prod.snd h).symm⟩
  · exact ⟨4, (congrArg Prod.snd h).symm⟩
  · exact ⟨2, (congrArg Prod.snd h).symm⟩
  · exact ⟨3, (congrArg Prod.snd h).symm⟩
  · exact ⟨4, (congrArg Prod.snd h).symm⟩
  · exact ⟨3, (congrArg Prod.snd h).symm⟩
  · exact ⟨4, (congrArg Prod.snd h).symm⟩
  · exact ⟨2, (congrArg Prod.snd h).symm⟩

private lemma suspCycle3VertSet_arrow_iff (i j : Fin 5) :
    (suspCycle3VertSet i, suspCycle3VertSet j) ∈ example319G.arrows ↔
      suspCycle3Digraph.Adj i j := by
  constructor
  · intro h
    have step {a b : Fin 5}
        (heq : (suspCycle3VertSet i, suspCycle3VertSet j) =
          (suspCycle3VertSet a, suspCycle3VertSet b))
        (hadj : suspCycle3Digraph.Adj a b) : suspCycle3Digraph.Adj i j := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      rwa [suspCycle3VertSet_injective h1, suspCycle3VertSet_injective h2]
    rcases h with h | h | h | h | h | h | h | h | h
    · exact step (a := 0) (b := 2) h (by decide)
    · exact step (a := 0) (b := 3) h (by decide)
    · exact step (a := 0) (b := 4) h (by decide)
    · exact step (a := 1) (b := 2) h (by decide)
    · exact step (a := 1) (b := 3) h (by decide)
    · exact step (a := 1) (b := 4) h (by decide)
    · exact step (a := 2) (b := 3) h (by decide)
    · exact step (a := 3) (b := 4) h (by decide)
    · exact step (a := 4) (b := 2) h (by decide)
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Canonical bijection between `Fin 5` and the endpoint sets of `example319G`. -/
noncomputable def suspCycle3Equiv : Fin 5 ≃ example319G.endpointSets :=
  Equiv.ofBijective
    (fun i ↦ ⟨suspCycle3VertSet i, by exact suspCycle3VertSet_mem_endpointSets i⟩)
    (by
      refine ⟨fun _ _ h ↦ suspCycle3VertSet_injective (congrArg Subtype.val h), fun C ↦ ?_⟩
      obtain ⟨i, hi⟩ := exists_suspCycle3VertSet_of_mem_endpointSets C.2
      exact ⟨i, Subtype.ext hi⟩)

/-- Canonical digraph isomorphism between $\mathfrak{N}(\text{`example319G`})$ and
`suspCycle3Digraph`. -/
noncomputable def naturalDigraphExample319Iso :
    (naturalDigraph example319G).Iso suspCycle3Digraph where
  toEquiv := suspCycle3Equiv.symm
  map_rel_iff' {C₁ C₂} := by
    obtain ⟨i, rfl⟩ := suspCycle3Equiv.surjective C₁
    obtain ⟨j, rfl⟩ := suspCycle3Equiv.surjective C₂
    simp only [Equiv.symm_apply_apply]
    exact (suspCycle3VertSet_arrow_iff i j).symm

/-- Induced isomorphism of GLMY path complexes between $\mathfrak{D}(\mathfrak{N}
(\text{`example319G`}))$ and $\mathfrak{D}(\text{`suspCycle3Digraph`})$. -/
noncomputable def naturalPathComplexExample319Iso :
    (digraphPathComplex (naturalDigraph example319G)).Iso
      (digraphPathComplex suspCycle3Digraph) :=
  naturalDigraphIsoPathComplexIso naturalDigraphExample319Iso

/-- Canonical `R`-linear isomorphism between the natural path homology of `example319G` and the
regular path homology of `suspCycle3Digraph` in every degree `n`. -/
noncomputable def naturalPathHomologyExample319Equiv (R : Type*) [CommRing R] (n : ℕ) :
    naturalPathHomology R example319G n ≃ₗ[R] digraphPathHomology R suspCycle3Digraph n :=
  naturalDigraphIsoHomologyEquiv R naturalDigraphExample319Iso n

/-! ### Degree `0` computation -/

private lemma reflTransGen_symmGen_symm {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen (Relation.SymmGen r) a b) :
    Relation.ReflTransGen (Relation.SymmGen r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact Relation.ReflTransGen.head hxy.symm ih

private lemma suspCycle3Digraph_connected :
    ∀ u v : Fin 5,
      Relation.ReflTransGen
        (Relation.SymmGen fun a b : Fin 5 ↦
          a ≠ b ∧ ![a, b] ∈ (digraphPathComplex suspCycle3Digraph).paths 1) u v := by
  have hto2 (u : Fin 5) :
      Relation.ReflTransGen
        (Relation.SymmGen fun a b : Fin 5 ↦
          a ≠ b ∧ ![a, b] ∈ (digraphPathComplex suspCycle3Digraph).paths 1) u 2 := by
    fin_cases u
    · exact .single (.inl ⟨by decide, fun k ↦ by fin_cases k; decide⟩)
    · exact .single (.inl ⟨by decide, fun k ↦ by fin_cases k; decide⟩)
    · exact .refl
    · exact .single (.inr ⟨by decide, fun k ↦ by fin_cases k; decide⟩)
    · exact .single (.inl ⟨by decide, fun k ↦ by fin_cases k; decide⟩)
  exact fun u v ↦ (hto2 u).trans (reflTransGen_symmGen_symm (hto2 v))

/-- In degree `0`, $\dim_K \Omega_0(\mathfrak{D}(\text{`suspCycle3Digraph`}); K) = 5$. -/
theorem finrank_omegaSubmodule_suspCycle3Digraph_zero (K : Type*) [Field K] :
    Module.finrank K (omegaSubmodule K (digraphPathComplex suspCycle3Digraph) 0) = 5 := by
  rw [omegaSubmodule_zero, finrank_allowedRegSubmodule, digraphPathComplex_paths_zero]
  have hset : ({ p : RegPath (Fin 5) 0 | p.1 ∈ (Set.univ : Set (Fin 1 → Fin 5)) }) = Set.univ :=
    Set.ext fun _ ↦ iff_of_true (Set.mem_univ _) trivial
  have heq : ({ p : RegPath (Fin 5) 0 | p.1 ∈ (Set.univ : Set (Fin 1 → Fin 5)) }).ncard =
      Nat.card (Fin 5) := by
    rw [hset, Set.ncard_univ]
    exact Nat.card_congr
      { toFun := fun p ↦ p.1 0
        invFun := fun v ↦ ⟨fun _ ↦ v, isRegularPath_zero _⟩
        left_inv := fun p ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
  simpa using heq

/-- In degree `0`, $\dim_K H_0(\text{`suspCycle3Digraph`}; K) = 1$ by weak connectedness. -/
theorem finrank_digraphPathHomology_suspCycle3Digraph_zero (K : Type*) [Field K] :
    Module.finrank K (digraphPathHomology K suspCycle3Digraph 0) = 1 :=
  finrank_pathHomology_zero_eq_one_of_connected
    (digraphPathComplex suspCycle3Digraph)
    (digraphPathComplex_paths_zero suspCycle3Digraph)
    suspCycle3Digraph_connected

/-- The image of $\partial_0$ on $\Omega_1(\mathfrak{D}(\text{`suspCycle3Digraph`}); K)$ has
dimension `4`. -/
theorem finrank_range_omegaBoundary_suspCycle3Digraph_zero (K : Type*) [Field K] :
    Module.finrank K
      (LinearMap.range (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 0)) = 4 := by
  have h0 := finrank_pathHomology_zero (K := K) (digraphPathComplex suspCycle3Digraph)
  rw [finrank_digraphPathHomology_suspCycle3Digraph_zero K,
    finrank_omegaSubmodule_suspCycle3Digraph_zero K] at h0
  omega

/-- In degree `0`, $\dim_{\mathbb{R}} H_0^{\mathbf{n}}(\text{`example319G`}; \mathbb{R}) = 1$. -/
theorem finrank_naturalPathHomology_example319_zero :
    Module.finrank ℝ (naturalPathHomology ℝ example319G 0) = 1 := by
  rw [(naturalPathHomologyExample319Equiv ℝ 0).finrank_eq]
  exact finrank_digraphPathHomology_suspCycle3Digraph_zero ℝ

/-- In degree `0`, $H_0^{\mathbf{n}}(\text{`example319G`}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem nonempty_naturalPathHomology_example319_zero_equiv :
    Nonempty (naturalPathHomology ℝ example319G 0 ≃ₗ[ℝ] ℝ) :=
  (Module.nonempty_linearEquiv_of_finrank_eq_one
    finrank_naturalPathHomology_example319_zero).map LinearEquiv.symm

/-! ### Vanishing in all degrees `n ≥ 3` (`m + 3`) -/

private lemma suspCycle3Digraph_target_mem {u v : Fin 5} (h : suspCycle3Digraph.Adj u v) :
    v = 2 ∨ v = 3 ∨ v = 4 := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

private lemma suspCycle3Digraph_two_steps_cycle {a b c : Fin 5}
    (ha : a = 2 ∨ a = 3 ∨ a = 4)
    (hab : suspCycle3Digraph.Adj a b) (hbc : suspCycle3Digraph.Adj b c) :
    a ≠ c ∧ ¬ suspCycle3Digraph.Adj a c ∧ ∀ y : Fin 5, suspCycle3Digraph.Adj a y → y = b := by
  rcases ha with rfl | rfl | rfl <;> fin_cases b <;> fin_cases c <;>
    revert hab hbc <;> decide

/-- For every `m : ℕ` and every commutative ring `R`, the chain module
$\Omega_{m + 3}(\mathfrak{D}(\text{`suspCycle3Digraph`}); R)$ vanishes identically. -/
theorem omegaSubmodule_suspCycle3Digraph_add_three_eq_bot (R : Type*) [CommRing R] (m : ℕ) :
    omegaSubmodule R (digraphPathComplex suspCycle3Digraph) (m + 3) = ⊥ := by
  classical
  let P := digraphPathComplex suspCycle3Digraph
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx_ne
  obtain ⟨p, hp_supp⟩ := Finsupp.support_nonempty_iff.mpr hx_ne
  have hp_mem : p.1 ∈ P.paths (m + 3) :=
    (mem_allowedRegSubmodule_iff R P (m + 3) x).mp hx.1 p hp_supp
  let i₁ : Fin (m + 4) := ⟨m + 1, by omega⟩
  let q₀ : Fin (m + 4) := ⟨m + 2, by omega⟩
  let i₃ : Fin (m + 4) := ⟨m + 3, by omega⟩
  have ha_mem : p.1 i₁ = 2 ∨ p.1 i₁ = 3 ∨ p.1 i₁ = 4 := by
    have hstep := adj_of_regPath_mem_digraphPathComplex hp_mem ⟨m, by omega⟩
    exact suspCycle3Digraph_target_mem hstep
  have hab : suspCycle3Digraph.Adj (p.1 i₁) (p.1 q₀) :=
    adj_of_regPath_mem_digraphPathComplex hp_mem ⟨m + 1, by omega⟩
  have hbc : suspCycle3Digraph.Adj (p.1 q₀) (p.1 i₃) :=
    adj_of_regPath_mem_digraphPathComplex hp_mem ⟨m + 2, by omega⟩
  obtain ⟨hac_ne, hac_nadj, hb_uniq⟩ := suspCycle3Digraph_two_steps_cycle ha_mem hab hbc
  let f : Fin (m + 3) → Fin 5 := facePath q₀ p.1
  let k_last : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hf_last_cast : f k_last.castSucc = p.1 i₁ := by
    simp only [f, facePath_apply]
    have hlt : k_last.castSucc.castSucc < q₀ := Fin.lt_def.mpr (by simp [k_last, q₀])
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  have hf_last_succ : f k_last.succ = p.1 i₃ := by
    simp only [f, facePath_apply]
    have hle : q₀ ≤ k_last.succ.castSucc := Fin.le_def.mpr (by simp [k_last, q₀])
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact congrArg p.1 (Fin.ext (by simp [k_last, i₃]))
  have hf_reg : IsRegularPath f := by
    intro k
    by_cases hk : k.1 < m + 1
    · have hlt1 : k.castSucc.castSucc < q₀ := Fin.lt_def.mpr (by dsimp [q₀]; omega)
      have hlt2 : k.succ.castSucc < q₀ := Fin.lt_def.mpr (by dsimp [q₀]; omega)
      simp only [f, facePath_apply, Fin.succAbove_of_castSucc_lt _ _ hlt1,
        Fin.succAbove_of_castSucc_lt _ _ hlt2]
      exact p.2 ⟨k.1, by omega⟩
    · have hk_eq : k = k_last := Fin.ext (by simp [k_last]; omega)
      rw [hk_eq, hf_last_cast, hf_last_succ]
      exact hac_ne
  let f_reg : RegPath (Fin 5) (m + 2) := ⟨f, hf_reg⟩
  have hf_not_mem : f_reg.1 ∉ P.paths (m + 2) := by
    intro hmem
    rcases hmem k_last with hadj | heq
    · change suspCycle3Digraph.Adj (f k_last.castSucc) (f k_last.succ) at hadj
      rw [hf_last_cast, hf_last_succ] at hadj
      exact hac_nadj hadj
    · change f k_last.castSucc = f k_last.succ at heq
      rw [hf_last_cast, hf_last_succ] at heq
      exact hac_ne heq
  have huniq : ∀ p' ∈ x.support, ∀ q : Fin (m + 4),
      facePath q p'.1 = f → p' = p ∧ q = q₀ := by
    intro p' hp'_supp q hface
    have hp'_mem : p'.1 ∈ P.paths (m + 3) :=
      (mem_allowedRegSubmodule_iff R P (m + 3) x).mp hx.1 p' hp'_supp
    have hq_eq : q = q₀ := by
      by_cases hq1 : q.1 ≤ m + 1
      · have hle1 : q ≤ k_last.castSucc.castSucc := Fin.le_def.mpr (by simp [k_last]; omega)
        have hle2 : q ≤ k_last.succ.castSucc := Fin.le_def.mpr (by simp [k_last]; omega)
        have hv1 : p'.1 q₀ = p.1 i₁ := by
          calc p'.1 q₀ = facePath q p'.1 k_last.castSucc := by
                simp only [facePath_apply, Fin.succAbove_of_le_castSucc _ _ hle1]; rfl
            _ = f k_last.castSucc := congrFun hface k_last.castSucc
            _ = p.1 i₁ := hf_last_cast
        have hv2 : p'.1 i₃ = p.1 i₃ := by
          calc p'.1 i₃ = facePath q p'.1 k_last.succ := by
                simp only [facePath_apply, Fin.succAbove_of_le_castSucc _ _ hle2]; rfl
            _ = f k_last.succ := congrFun hface k_last.succ
            _ = p.1 i₃ := hf_last_succ
        have hadj' := adj_of_regPath_mem_digraphPathComplex hp'_mem ⟨m + 2, by omega⟩
        change suspCycle3Digraph.Adj (p'.1 q₀) (p'.1 i₃) at hadj'
        rw [hv1, hv2] at hadj'
        exact absurd hadj' hac_nadj
      · by_cases hq2 : q.1 = m + 3
        · have hlt1 : k_last.castSucc.castSucc < q := Fin.lt_def.mpr (by simp [k_last, hq2])
          have hlt2 : k_last.succ.castSucc < q := Fin.lt_def.mpr (by simp [k_last, hq2])
          have hv1 : p'.1 i₁ = p.1 i₁ := by
            calc p'.1 i₁ = facePath q p'.1 k_last.castSucc := by
                  simp only [facePath_apply, Fin.succAbove_of_castSucc_lt _ _ hlt1]; rfl
              _ = f k_last.castSucc := congrFun hface k_last.castSucc
              _ = p.1 i₁ := hf_last_cast
          have hv2 : p'.1 q₀ = p.1 i₃ := by
            calc p'.1 q₀ = facePath q p'.1 k_last.succ := by
                  simp only [facePath_apply, Fin.succAbove_of_castSucc_lt _ _ hlt2]; rfl
              _ = f k_last.succ := congrFun hface k_last.succ
              _ = p.1 i₃ := hf_last_succ
          have hadj' := adj_of_regPath_mem_digraphPathComplex hp'_mem ⟨m + 1, by omega⟩
          change suspCycle3Digraph.Adj (p'.1 i₁) (p'.1 q₀) at hadj'
          rw [hv1, hv2] at hadj'
          exact absurd hadj' hac_nadj
        · exact Fin.ext (by have := q.isLt; simp [q₀]; omega)
    subst hq_eq
    refine ⟨Subtype.ext (funext fun j ↦ ?_), rfl⟩
    by_cases hj : j.1 < m + 2
    · let j' : Fin (m + 3) := ⟨j.1, by omega⟩
      have hlt : j'.castSucc < q₀ := Fin.lt_def.mpr (by simp [j', q₀, hj])
      have hj_eq : q₀.succAbove j' = j :=
        Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl)
      calc p'.1 j = facePath q₀ p'.1 j' := by rw [facePath_apply, hj_eq]
        _ = facePath q₀ p.1 j' := congrFun hface j'
        _ = p.1 j := by rw [facePath_apply, hj_eq]
    · by_cases hj2 : j.1 = m + 2
      · have hj_q₀ : j = q₀ := Fin.ext hj2
        rw [hj_q₀]
        have hi₁_eq : p'.1 i₁ = p.1 i₁ := by
          have hlt : k_last.castSucc.castSucc < q₀ := Fin.lt_def.mpr (by simp [k_last, q₀])
          calc p'.1 i₁ = facePath q₀ p'.1 k_last.castSucc := by
                simp only [facePath_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
            _ = f k_last.castSucc := congrFun hface k_last.castSucc
            _ = p.1 i₁ := hf_last_cast
        have hadj' : suspCycle3Digraph.Adj (p'.1 i₁) (p'.1 q₀) :=
          adj_of_regPath_mem_digraphPathComplex hp'_mem ⟨m + 1, by omega⟩
        rw [hi₁_eq] at hadj'
        exact hb_uniq (p'.1 q₀) hadj'
      · have hj3 : j = i₃ := Fin.ext (by have := j.isLt; simp [i₃]; omega)
        rw [hj3]
        calc p'.1 i₃ = facePath q₀ p'.1 k_last.succ := by
              have hle : q₀ ≤ k_last.succ.castSucc := Fin.le_def.mpr (by simp [k_last, q₀])
              simp only [facePath_apply, Fin.succAbove_of_le_castSucc _ _ hle]; rfl
          _ = f k_last.succ := congrFun hface k_last.succ
          _ = p.1 i₃ := hf_last_succ
  have hbd_zero : regBoundary R (Fin 5) (m + 2) x f_reg = 0 := by
    by_contra hne
    have hmem_supp : f_reg ∈ (regBoundary R (Fin 5) (m + 2) x).support :=
      Finsupp.mem_support_iff.mpr hne
    exact hf_not_mem ((mem_allowedRegSubmodule_iff R P (m + 2) _).mp hx.2 f_reg hmem_supp)
  have hbd_eval : regBoundary R (Fin 5) (m + 2) x f_reg = (-1 : R) ^ (q₀ : ℕ) * x p := by
    rw [regBoundary_apply]
    rw [Finset.sum_eq_single p
      (fun p' hp' hne ↦ Finset.sum_eq_zero fun q _ ↦ by
        split_ifs with hf_eq
        · exact absurd (huniq p' hp' q hf_eq).1 hne
        · rfl)
      (fun hp_not ↦ absurd hp_supp hp_not)]
    rw [Finset.sum_eq_single q₀
      (fun q _ hne ↦ by
        split_ifs with hf_eq
        · exact absurd (huniq p hp_supp q hf_eq).2 hne
        · rfl)
      (fun hq_not ↦ absurd (Finset.mem_univ q₀) hq_not)]
    exact ite_eq_left rfl
  rw [hbd_eval] at hbd_zero
  have hxp_zero : x p = 0 := by
    have hmul := congrArg (fun r : R ↦ (-1 : R) ^ (q₀ : ℕ) * r) hbd_zero
    simp only [mul_zero, ← mul_assoc] at hmul
    have hsq : (-1 : R) ^ (q₀ : ℕ) * (-1 : R) ^ (q₀ : ℕ) = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rwa [hsq, one_mul] at hmul
  exact (Finsupp.mem_support_iff.mp hp_supp) hxp_zero

/-- For every `m : ℕ` and every commutative ring `R`, the regular path homology of
`suspCycle3Digraph` vanishes in degree `m + 3`. -/
theorem subsingleton_digraphPathHomology_suspCycle3Digraph_add_three (R : Type*) [CommRing R]
    (m : ℕ) : Subsingleton (digraphPathHomology R suspCycle3Digraph (m + 3)) :=
  subsingleton_pathHomology_of_omega_eq_bot (omegaSubmodule_suspCycle3Digraph_add_three_eq_bot R m)

/-- For every `m : ℕ` and every commutative ring `R`, the natural path homology of `example319G`
vanishes in degree `m + 3`. -/
theorem subsingleton_naturalPathHomology_example319_add_three (R : Type*) [CommRing R] (m : ℕ) :
    Subsingleton (naturalPathHomology R example319G (m + 3)) :=
  have := subsingleton_digraphPathHomology_suspCycle3Digraph_add_three R m
  (naturalPathHomologyExample319Equiv R (m + 3)).toEquiv.subsingleton

/-! ### Degrees `1` and `2` computation -/

/-- In degree `1`, $\dim_K \Omega_1(\mathfrak{D}(\text{`suspCycle3Digraph`}); K) = 9$, equal to
the number of directed arcs of `suspCycle3Digraph`. -/
theorem finrank_omegaSubmodule_suspCycle3Digraph_one (K : Type*) [Field K] :
    Module.finrank K (omegaSubmodule K (digraphPathComplex suspCycle3Digraph) 1) = 9 := by
  rw [omegaSubmodule_digraphPathComplex_one, finrank_allowedRegSubmodule]
  let S : Set (RegPath (Fin 5) 1) :=
    { p : RegPath (Fin 5) 1 | p.1 ∈ (digraphPathComplex suspCycle3Digraph).paths 1 }
  let eBij : S ≃ { e : Fin 5 × Fin 5 // suspCycle3Digraph.Adj e.1 e.2 } :=
    { toFun := fun p ↦ ⟨(p.1.1 0, p.1.1 1), adj_of_regPath_mem_digraphPathComplex p.2 0⟩
      invFun := fun e ↦
        ⟨⟨![e.1.1, e.1.2], fun k ↦ by
            fin_cases k; exact isLoopless_suspCycle3Digraph.ne_of_adj e.2⟩,
         fun k ↦ by fin_cases k; exact Or.inl e.2⟩
      left_inv := fun p ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun e ↦ by ext <;> rfl }
  have heq : S.ncard = Fintype.card { e : Fin 5 × Fin 5 // suspCycle3Digraph.Adj e.1 e.2 } := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eBij, Nat.card_eq_fintype_card]
  have hcard : Fintype.card { e : Fin 5 × Fin 5 // suspCycle3Digraph.Adj e.1 e.2 } = 9 := by
    decide
  exact heq.trans hcard

/-- The six cone regular 2-paths `![0, 2, 3], ![0, 3, 4], ![0, 4, 2], ![1, 2, 3], ![1, 3, 4],
![1, 4, 2]` spanning $\Omega_2(\mathfrak{D}(\text{`suspCycle3Digraph`}); R)$. -/
def suspCycle3ConePath2 : Fin 6 → RegPath (Fin 5) 2
  | 0 => ⟨![0, 2, 3], by decide⟩
  | 1 => ⟨![0, 3, 4], by decide⟩
  | 2 => ⟨![0, 4, 2], by decide⟩
  | 3 => ⟨![1, 2, 3], by decide⟩
  | 4 => ⟨![1, 3, 4], by decide⟩
  | 5 => ⟨![1, 4, 2], by decide⟩

private def cyclePath2 : Fin 3 → RegPath (Fin 5) 2
  | 0 => ⟨![2, 3, 4], by decide⟩
  | 1 => ⟨![3, 4, 2], by decide⟩
  | 2 => ⟨![4, 2, 3], by decide⟩

private def edgeRegPath (u v : Fin 5) (huv : u ≠ v) : RegPath (Fin 5) 1 :=
  ⟨![u, v], fun k ↦ by fin_cases k; exact huv⟩

private lemma suspCycle3ConePath2_injective : Function.Injective suspCycle3ConePath2 := by
  intro i j h
  have h0 : (suspCycle3ConePath2 i).1 0 = (suspCycle3ConePath2 j).1 0 :=
    congrFun (congrArg Subtype.val h) 0
  have h1 : (suspCycle3ConePath2 i).1 1 = (suspCycle3ConePath2 j).1 1 :=
    congrFun (congrArg Subtype.val h) 1
  fin_cases i <;> fin_cases j <;> simp [suspCycle3ConePath2] at h0 h1 <;> rfl

private lemma suspCycle3ConePath2_mem_omegaSubmodule (R : Type*) [CommRing R] (i : Fin 6)
    (r : R) :
    Finsupp.single (suspCycle3ConePath2 i) r ∈
      omegaSubmodule R (digraphPathComplex suspCycle3Digraph) 2 := by
  refine ⟨single_mem_allowedRegSubmodule R _ ?_ r, ?_⟩
  · fin_cases i <;> intro k <;> fin_cases k <;> decide
  · change regBoundary R (Fin 5) 1 (Finsupp.single (suspCycle3ConePath2 i) r) ∈
      allowedRegSubmodule R (digraphPathComplex suspCycle3Digraph) 1
    rw [mem_allowedRegSubmodule_iff]
    intro f hf
    have hf_ne : regBoundary R (Fin 5) 1 (Finsupp.single (suspCycle3ConePath2 i) r) f ≠ 0 :=
      Finsupp.mem_support_iff.mp hf
    rw [regBoundary_single_apply] at hf_ne
    obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf_ne
    have hface : facePath q (suspCycle3ConePath2 i).1 = f.1 := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hq_ne
      exact hq_ne rfl
    rw [← hface]
    fin_cases i <;> fin_cases q <;> intro k <;> fin_cases k <;> decide

private lemma suspCycle3_allowed_two_path_cases {p : RegPath (Fin 5) 2}
    (hp : p.1 ∈ (digraphPathComplex suspCycle3Digraph).paths 2) :
    (∃ i : Fin 6, p = suspCycle3ConePath2 i) ∨ (∃ j : Fin 3, p = cyclePath2 j) := by
  have h01 := adj_of_regPath_mem_digraphPathComplex hp 0
  have h12 := adj_of_regPath_mem_digraphPathComplex hp 1
  change suspCycle3Digraph.Adj (p.1 0) (p.1 1) at h01
  change suspCycle3Digraph.Adj (p.1 1) (p.1 2) at h12
  have hp_ext {a b c : Fin 5} (h0 : p.1 0 = a) (h1 : p.1 1 = b) (h2 : p.1 2 = c) :
      p.1 = ![a, b, c] := by
    ext k; fin_cases k <;> simp [h0, h1, h2]
  have hadj2 {w : Fin 5} (hw : suspCycle3Digraph.Adj 2 w) : w = 3 := by
    fin_cases w <;> revert hw <;> decide
  have hadj3 {w : Fin 5} (hw : suspCycle3Digraph.Adj 3 w) : w = 4 := by
    fin_cases w <;> revert hw <;> decide
  have hadj4 {w : Fin 5} (hw : suspCycle3Digraph.Adj 4 w) : w = 2 := by
    fin_cases w <;> revert hw <;> decide
  rcases h01 with ⟨h0, h1 | h1 | h1⟩ | ⟨h0, h1 | h1 | h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h1] at h12; exact Or.inl ⟨0, Subtype.ext (hp_ext h0 h1 (hadj2 h12))⟩
  · rw [h1] at h12; exact Or.inl ⟨1, Subtype.ext (hp_ext h0 h1 (hadj3 h12))⟩
  · rw [h1] at h12; exact Or.inl ⟨2, Subtype.ext (hp_ext h0 h1 (hadj4 h12))⟩
  · rw [h1] at h12; exact Or.inl ⟨3, Subtype.ext (hp_ext h0 h1 (hadj2 h12))⟩
  · rw [h1] at h12; exact Or.inl ⟨4, Subtype.ext (hp_ext h0 h1 (hadj3 h12))⟩
  · rw [h1] at h12; exact Or.inl ⟨5, Subtype.ext (hp_ext h0 h1 (hadj4 h12))⟩
  · rw [h1] at h12; exact Or.inr ⟨0, Subtype.ext (hp_ext h0 h1 (hadj3 h12))⟩
  · rw [h1] at h12; exact Or.inr ⟨1, Subtype.ext (hp_ext h0 h1 (hadj4 h12))⟩
  · rw [h1] at h12; exact Or.inr ⟨2, Subtype.ext (hp_ext h0 h1 (hadj2 h12))⟩

private lemma coeff_cyclePath2_eq_zero_of_mem_omega (R : Type*) [CommRing R]
    {x : RegChain R (Fin 5) 2}
    (hx : x ∈ omegaSubmodule R (digraphPathComplex suspCycle3Digraph) 2) (j : Fin 3) :
    x (cyclePath2 j) = 0 := by
  classical
  let P := digraphPathComplex suspCycle3Digraph
  let nonEdge : Fin 3 → RegPath (Fin 5) 1
    | 0 => edgeRegPath 2 4 (by decide)
    | 1 => edgeRegPath 3 2 (by decide)
    | 2 => edgeRegPath 4 3 (by decide)
  have hnot_mem : (nonEdge j).1 ∉ P.paths 1 := by
    intro hmem
    have hadj := adj_of_regPath_mem_digraphPathComplex hmem 0
    fin_cases j <;> revert hadj <;> decide
  have hbd_zero : regBoundary R (Fin 5) 1 x (nonEdge j) = 0 := by
    by_contra hne
    exact hnot_mem ((mem_allowedRegSubmodule_iff R P 1 _).mp hx.2 (nonEdge j)
      (Finsupp.mem_support_iff.mpr hne))
  have hcone_zero (i : Fin 6) (r : R) :
      regBoundary R (Fin 5) 1 (Finsupp.single (suspCycle3ConePath2 i) r) (nonEdge j) = 0 := by
    rw [regBoundary_two_apply]
    fin_cases i <;> fin_cases j <;> simp [suspCycle3ConePath2, nonEdge, edgeRegPath]
  have hcyc_eval (j' : Fin 3) (r : R) :
      regBoundary R (Fin 5) 1 (Finsupp.single (cyclePath2 j') r) (nonEdge j) =
        if j' = j then -r else 0 := by
    rw [regBoundary_two_apply]
    fin_cases j' <;> fin_cases j <;> simp [cyclePath2, nonEdge, edgeRegPath]
  have hsum : regBoundary R (Fin 5) 1 x (nonEdge j) = -x (cyclePath2 j) := by
    conv_lhs => rw [← x.sum_single]
    rw [Finsupp.sum, map_sum, finsupp_sum_apply]
    by_cases hsupp : cyclePath2 j ∈ x.support
    · rw [Finset.sum_eq_single (cyclePath2 j)
        (fun p hp hne ↦ by
          have hp_mem := (mem_allowedRegSubmodule_iff R P 2 x).mp hx.1 p hp
          rcases suspCycle3_allowed_two_path_cases hp_mem with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · exact hcone_zero i _
          · rw [hcyc_eval]
            exact ite_eq_right_iff.mpr fun hj ↦ absurd (congrArg cyclePath2 hj) hne)
        (fun hnot ↦ absurd hsupp hnot)]
      rw [hcyc_eval, ite_eq_left rfl]
    · have hzero_sum : (∑ p ∈ x.support,
          regBoundary R (Fin 5) 1 (Finsupp.single p (x p)) (nonEdge j)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_mem := (mem_allowedRegSubmodule_iff R P 2 x).mp hx.1 p hp
          rcases suspCycle3_allowed_two_path_cases hp_mem with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · exact hcone_zero i _
          · rw [hcyc_eval]
            exact ite_eq_right_iff.mpr fun hj ↦ absurd (hj ▸ hp) hsupp
      rw [hzero_sum, Finsupp.notMem_support_iff.mp hsupp, neg_zero]
  rw [hsum, neg_eq_zero] at hbd_zero
  exact hbd_zero

/-- Explicit `R`-linear isomorphism identifying
$\Omega_2(\mathfrak{D}(\text{`suspCycle3Digraph`}); R)$ with `Fin 6 → R` via the six cone 2-paths
`![0, 2, 3], ![0, 3, 4], ![0, 4, 2], ![1, 2, 3], ![1, 3, 4], ![1, 4, 2]`. -/
noncomputable def suspCycle3Omega2Equiv (R : Type*) [CommRing R] :
    (Fin 6 → R) ≃ₗ[R] omegaSubmodule R (digraphPathComplex suspCycle3Digraph) 2 where
  toFun c :=
    ⟨∑ i : Fin 6, Finsupp.single (suspCycle3ConePath2 i) (c i),
     by exact Submodule.sum_mem _ fun i _ ↦ suspCycle3ConePath2_mem_omegaSubmodule R i (c i)⟩
  map_add' c₁ c₂ := Subtype.ext (by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib, Submodule.coe_add])
  map_smul' r c := Subtype.ext (by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul])
  invFun x i := x.1 (suspCycle3ConePath2 i)
  left_inv c := by
    ext j
    dsimp only
    rw [finsupp_sum_apply]
    rw [Finset.sum_eq_single j
      (fun i _ hne ↦ by
        rw [Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (suspCycle3ConePath2_injective h) hne)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finsupp.single_eq_same]
  right_inv x := by
    apply Subtype.ext
    ext p
    dsimp only
    rw [finsupp_sum_apply]
    by_cases hp_cone : ∃ i : Fin 6, suspCycle3ConePath2 i = p
    · obtain ⟨i, rfl⟩ := hp_cone
      rw [Finset.sum_eq_single i
        (fun i' _ hne ↦ by
          rw [Finsupp.single_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (suspCycle3ConePath2_injective h) hne)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ hp_cone]
      symm
      by_contra hxp
      have hp_mem := (mem_allowedRegSubmodule_iff R _ 2 x.1).mp x.2.1 p
        (Finsupp.mem_support_iff.mpr hxp)
      rcases suspCycle3_allowed_two_path_cases hp_mem with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hp_cone ⟨i, rfl⟩
      · exact hxp (coeff_cyclePath2_eq_zero_of_mem_omega R x.2 j)

@[simp] theorem coe_suspCycle3Omega2Equiv (R : Type*) [CommRing R] (c : Fin 6 → R) :
    (suspCycle3Omega2Equiv R c : RegChain R (Fin 5) 2) =
      ∑ i : Fin 6, Finsupp.single (suspCycle3ConePath2 i) (c i) := rfl

/-- In degree `2`, $\dim_K \Omega_2(\mathfrak{D}(\text{`suspCycle3Digraph`}); K) = 6$. -/
theorem finrank_omegaSubmodule_suspCycle3Digraph_two (K : Type*) [Field K] :
    Module.finrank K (omegaSubmodule K (digraphPathComplex suspCycle3Digraph) 2) = 6 := by
  rw [← (suspCycle3Omega2Equiv K).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma regBoundary_suspCycle3Omega2Equiv_eq_zero_iff (R : Type*) [CommRing R]
    (c : Fin 6 → R) :
    omegaBoundary R (digraphPathComplex suspCycle3Digraph) 1 (suspCycle3Omega2Equiv R c) = 0 ↔
      c 1 = c 0 ∧ c 2 = c 0 ∧ c 3 = -c 0 ∧ c 4 = -c 0 ∧ c 5 = -c 0 := by
  have heval (u v : Fin 5) (huv : u ≠ v) :
      regBoundary R (Fin 5) 1 (suspCycle3Omega2Equiv R c).1 (edgeRegPath u v huv) =
        ∑ i : Fin 6,
          regBoundary R (Fin 5) 1
            (Finsupp.single (suspCycle3ConePath2 i) (c i)) (edgeRegPath u v huv) := by
    rw [coe_suspCycle3Omega2Equiv, map_sum, finsupp_sum_apply]
  constructor
  · intro h0
    have hbd : regBoundary R (Fin 5) 1 (suspCycle3Omega2Equiv R c).1 = 0 :=
      congrArg Subtype.val h0
    have h_at (u v : Fin 5) (huv : u ≠ v) :
        ∑ i : Fin 6, regBoundary R (Fin 5) 1
          (Finsupp.single (suspCycle3ConePath2 i) (c i)) (edgeRegPath u v huv) = 0 := by
      rw [← heval, hbd]; rfl
    have e03 : -c 0 + c 1 = 0 := by
      have h := h_at 0 3 (by decide)
      simp only [Fin.sum_univ_six, regBoundary_two_apply] at h
      simpa [suspCycle3ConePath2, edgeRegPath] using h
    have e02 : c 0 + -c 2 = 0 := by
      have h := h_at 0 2 (by decide)
      simp only [Fin.sum_univ_six, regBoundary_two_apply] at h
      simpa [suspCycle3ConePath2, edgeRegPath] using h
    have e23 : c 0 + c 3 = 0 := by
      have h := h_at 2 3 (by decide)
      simp only [Fin.sum_univ_six, regBoundary_two_apply] at h
      simpa [suspCycle3ConePath2, edgeRegPath] using h
    have e13 : -c 3 + c 4 = 0 := by
      have h := h_at 1 3 (by decide)
      simp only [Fin.sum_univ_six, regBoundary_two_apply] at h
      simpa [suspCycle3ConePath2, edgeRegPath] using h
    have e12 : c 3 + -c 5 = 0 := by
      have h := h_at 1 2 (by decide)
      simp only [Fin.sum_univ_six, regBoundary_two_apply] at h
      simpa [suspCycle3ConePath2, edgeRegPath] using h
    have hc1 : c 1 = c 0 := by
      calc c 1 = (-c 0 + c 1) + c 0 := by abel
        _ = c 0 := by rw [e03, zero_add]
    have hc2 : c 2 = c 0 := by
      calc c 2 = c 0 - (c 0 + -c 2) := by abel
        _ = c 0 := by rw [e02, sub_zero]
    have hc3 : c 3 = -c 0 := by
      calc c 3 = (c 0 + c 3) - c 0 := by abel
        _ = -c 0 := by rw [e23, zero_sub]
    have hc4 : c 4 = -c 0 := by
      calc c 4 = (-c 3 + c 4) + c 3 := by abel
        _ = -c 0 := by rw [e13, hc3, zero_add]
    have hc5 : c 5 = -c 0 := by
      calc c 5 = c 3 - (c 3 + -c 5) := by abel
        _ = -c 0 := by rw [e12, hc3, sub_zero]
    exact ⟨hc1, hc2, hc3, hc4, hc5⟩
  · rintro ⟨hc1, hc2, hc3, hc4, hc5⟩
    have hzero (u v : Fin 5) (huv : u ≠ v) :
        regBoundary R (Fin 5) 1 (suspCycle3Omega2Equiv R c).1 (edgeRegPath u v huv) = 0 := by
      rw [heval, Fin.sum_univ_six]
      simp only [regBoundary_two_apply]
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd rfl huv
        | simp [suspCycle3ConePath2, edgeRegPath, hc1, hc2, hc3, hc4, hc5]
    apply Subtype.ext
    change regBoundary R (Fin 5) 1 (suspCycle3Omega2Equiv R c).1 = 0
    ext f
    have hf_eq : f = edgeRegPath (f.1 0) (f.1 1) (f.2 0) := by
      ext k; fin_cases k <;> rfl
    rw [hf_eq, Finsupp.zero_apply]
    exact hzero (f.1 0) (f.1 1) (f.2 0)

/-- Explicit `R`-linear isomorphism between `R` and the cycle space
$\ker \partial_1 \le \Omega_2(\mathfrak{D}(\text{`suspCycle3Digraph`}); R)$, generated by
$e_{023} + e_{034} + e_{042} - e_{123} - e_{134} - e_{142}$. -/
noncomputable def suspCycle3KerBoundary1Equiv (R : Type*) [CommRing R] :
    R ≃ₗ[R] LinearMap.ker (omegaBoundary R (digraphPathComplex suspCycle3Digraph) 1) where
  toFun t :=
    ⟨suspCycle3Omega2Equiv R ![t, t, t, -t, -t, -t], by
      rw [LinearMap.mem_ker, regBoundary_suspCycle3Omega2Equiv_eq_zero_iff]
      simp⟩
  map_add' t₁ t₂ := Subtype.ext (by
    rw [Submodule.coe_add, ← map_add]
    refine congrArg (suspCycle3Omega2Equiv R) (funext fun i ↦ ?_)
    fin_cases i <;> dsimp <;> abel)
  map_smul' r t := Subtype.ext (by
    rw [RingHom.id_apply, Submodule.coe_smul, ← map_smul]
    refine congrArg (suspCycle3Omega2Equiv R) (funext fun i ↦ ?_)
    fin_cases i <;> simp [mul_neg])
  invFun z := (suspCycle3Omega2Equiv R).symm z.1 0
  left_inv t := by simp
  right_inv z := by
    apply Subtype.ext
    let c := (suspCycle3Omega2Equiv R).symm z.1
    have hz : z.1 = suspCycle3Omega2Equiv R c :=
      ((suspCycle3Omega2Equiv R).apply_symm_apply z.1).symm
    have hker : omegaBoundary R (digraphPathComplex suspCycle3Digraph) 1
        (suspCycle3Omega2Equiv R c) = 0 := hz ▸ LinearMap.mem_ker.mp z.2
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
      (regBoundary_suspCycle3Omega2Equiv_eq_zero_iff R c).mp hker
    rw [hz]
    refine congrArg (suspCycle3Omega2Equiv R) (funext fun i ↦ ?_)
    fin_cases i <;> simp [c, hc1, hc2, hc3, hc4, hc5]

/-- The cycle submodule $\ker \partial_1$ of `suspCycle3Digraph` has dimension `1` over any field
`K`. -/
theorem finrank_ker_omegaBoundary_suspCycle3Digraph_one (K : Type*) [Field K] :
    Module.finrank K
      (LinearMap.ker (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 1)) = 1 := by
  rw [← (suspCycle3KerBoundary1Equiv K).finrank_eq, Module.finrank_self]

/-- The boundary image $\mathrm{im}\,\partial_1$ of `suspCycle3Digraph` has dimension `5` over any
field `K`. -/
theorem finrank_range_omegaBoundary_suspCycle3Digraph_one (K : Type*) [Field K] :
    Module.finrank K
      (LinearMap.range (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 1)) = 5 := by
  have hrk :=
    (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 1).finrank_range_add_finrank_ker
  rw [finrank_ker_omegaBoundary_suspCycle3Digraph_one K,
    finrank_omegaSubmodule_suspCycle3Digraph_two K] at hrk
  omega

/-- In degree `1`, $\dim_K H_1(\text{`suspCycle3Digraph`}; K) = 0$ over any field `K`. -/
theorem finrank_digraphPathHomology_suspCycle3Digraph_one (K : Type*) [Field K] :
    Module.finrank K (digraphPathHomology K suspCycle3Digraph 1) = 0 := by
  have h1 := finrank_pathHomology_succ (K := K) (digraphPathComplex suspCycle3Digraph) 0
  change Module.finrank K (digraphPathHomology K suspCycle3Digraph 1) +
    Module.finrank K (LinearMap.range (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 1)) +
    Module.finrank K (LinearMap.range (omegaBoundary K (digraphPathComplex suspCycle3Digraph) 0)) =
    Module.finrank K (omegaSubmodule K (digraphPathComplex suspCycle3Digraph) 1) at h1
  rw [finrank_range_omegaBoundary_suspCycle3Digraph_one K,
    finrank_range_omegaBoundary_suspCycle3Digraph_zero K,
    finrank_omegaSubmodule_suspCycle3Digraph_one K] at h1
  omega

/-- In degree `1`, $H_1(\text{`suspCycle3Digraph`}; K)$ vanishes over any field `K`. -/
theorem subsingleton_digraphPathHomology_suspCycle3Digraph_one (K : Type*) [Field K] :
    Subsingleton (digraphPathHomology K suspCycle3Digraph 1) :=
  subsingleton_pathHomology_of_finrank_eq_zero _ 1
    (finrank_digraphPathHomology_suspCycle3Digraph_one K)

/-- In degree `1`, $H_1^{\mathbf{n}}(\text{`example319G`}; \mathbb{R}) = 0$. -/
theorem subsingleton_naturalPathHomology_example319_one :
    Subsingleton (naturalPathHomology ℝ example319G 1) :=
  have := subsingleton_digraphPathHomology_suspCycle3Digraph_one ℝ
  (naturalPathHomologyExample319Equiv ℝ 1).toEquiv.subsingleton

/-- Explicit `R`-linear isomorphism $H_2(\text{`suspCycle3Digraph`}; R) \simeq_R R$ over any
commutative ring `R`. -/
noncomputable def digraphPathHomologySuspCycle3TwoEquiv (R : Type*) [CommRing R] :
    digraphPathHomology R suspCycle3Digraph 2 ≃ₗ[R] R := by
  have hbot : boundariesSubmodule R (digraphPathComplex suspCycle3Digraph) 2 = ⊥ := by
    have : Subsingleton (omegaSubmodule R (digraphPathComplex suspCycle3Digraph) 3) :=
      omegaSubmodule_suspCycle3Digraph_add_three_eq_bot R 0 ▸ inferInstance
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  exact (Submodule.quotEquivOfEqBot _ hbot).trans (suspCycle3KerBoundary1Equiv R).symm

/-- Explicit `R`-linear isomorphism $H_2^{\mathbf{n}}(\text{`example319G`}; R) \simeq_R R$ over any
commutative ring `R`. -/
noncomputable def naturalPathHomologyExample319TwoEquiv (R : Type*) [CommRing R] :
    naturalPathHomology R example319G 2 ≃ₗ[R] R :=
  (naturalPathHomologyExample319Equiv R 2).trans (digraphPathHomologySuspCycle3TwoEquiv R)

/-- In degree `2`, $\dim_{\mathbb{R}} H_2^{\mathbf{n}}(\text{`example319G`}; \mathbb{R}) = 1$. -/
theorem finrank_naturalPathHomology_example319_two :
    Module.finrank ℝ (naturalPathHomology ℝ example319G 2) = 1 := by
  rw [(naturalPathHomologyExample319TwoEquiv ℝ).finrank_eq, Module.finrank_self]

/-- In degree `2`, $H_2^{\mathbf{n}}(\text{`example319G`}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem nonempty_naturalPathHomology_example319_two_equiv :
    Nonempty (naturalPathHomology ℝ example319G 2 ≃ₗ[ℝ] ℝ) :=
  ⟨naturalPathHomologyExample319TwoEquiv ℝ⟩

/-- Complete all-degree real natural path homology of `example319G`:
$H_0^{\mathbf{n}}(G; \mathbb{R}) \cong \mathbb{R}$,
$H_2^{\mathbf{n}}(G; \mathbb{R}) \cong \mathbb{R}$, and $H_i^{\mathbf{n}}(G; \mathbb{R}) = 0$ for
all $i \notin \{0, 2\}$. -/
theorem example319_naturalPathHomology_real :
    Nonempty (naturalPathHomology ℝ example319G 0 ≃ₗ[ℝ] ℝ) ∧
    Nonempty (naturalPathHomology ℝ example319G 2 ≃ₗ[ℝ] ℝ) ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ 2 → Subsingleton (naturalPathHomology ℝ example319G i) := by
  refine ⟨nonempty_naturalPathHomology_example319_zero_equiv,
    nonempty_naturalPathHomology_example319_two_equiv, ?_⟩
  intro i hi0 hi2
  match i with
  | 0 => exact absurd rfl hi0
  | 1 => exact subsingleton_naturalPathHomology_example319_one
  | 2 => exact absurd rfl hi2
  | m + 3 => exact subsingleton_naturalPathHomology_example319_add_three ℝ m

end Example319

/-! ## 3. Box Product Commutation (``) and Homotopy Invariance (``) -/

section BoxProdAndHomotopy

private lemma prod_singleton_inj {V W : Type*} {C₁ C₂ : Set V} (hC₁ : C₁.Nonempty)
    {w₁ w₂ : W} (h : C₁ ×ˢ ({w₁} : Set W) = C₂ ×ˢ ({w₂} : Set W)) :
    C₁ = C₂ ∧ w₁ = w₂ := by
  obtain ⟨v₀, hv₀⟩ := hC₁
  have hmem₀ : (v₀, w₁) ∈ C₂ ×ˢ ({w₂} : Set W) := by
    rw [← h]; exact ⟨hv₀, rfl⟩
  have hw : w₁ = w₂ := mem_singleton_iff.mp hmem₀.2
  subst hw
  refine ⟨Set.ext fun v ↦ ?_, rfl⟩
  constructor
  · intro hv
    have hv' : (v, w₁) ∈ C₂ ×ˢ ({w₁} : Set W) := by rw [← h]; exact ⟨hv, rfl⟩
    exact hv'.1
  · intro hv
    have hv' : (v, w₁) ∈ C₁ ×ˢ ({w₁} : Set W) := by rw [h]; exact ⟨hv, rfl⟩
    exact hv'.1

private lemma prod_singleton_mem_boxProd_endpointSets {V : Type*} (G : DirHypergraph V)
    (C : G.endpointSets) (i : Fin 2) :
    C.1 ×ˢ ({i} : Set (Fin 2)) ∈ (G.boxProd (lineDirHypergraphOne true)).endpointSets := by
  rw [DirHypergraph.mem_boxProd_endpointSets_iff]
  refine ⟨C.1, C.2, {i}, ?_, rfl⟩
  rw [lineDirHypergraphOne_endpointSets]
  fin_cases i <;> simp

/-- Canonical bijection between the vertex set $\mathbf{P}_{01}(G) \times \{0, 1\}$ of
$\mathfrak{N}(G) \mathbin{\square} I_1$ and the vertex set
$\mathbf{P}_{01}(G \mathbin{\square} I_1)$ of $\mathfrak{N}(G \mathbin{\square} I_1)$, sending
$(C, i)$ to $C \times \{i\}$. -/
noncomputable def naturalBoxProdEquiv {V : Type*} (G : DirHypergraph V) :
    G.endpointSets × Fin 2 ≃ (G.boxProd (lineDirHypergraphOne true)).endpointSets :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 ×ˢ {p.2}, by exact prod_singleton_mem_boxProd_endpointSets G p.1 p.2⟩)
    (by
      refine ⟨fun p₁ p₂ h ↦ ?_, fun S ↦ ?_⟩
      · obtain ⟨hC, hi⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets p₁.1.2)
          (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext hC) hi
      · obtain ⟨A, hA, K, hK, hS⟩ := DirHypergraph.mem_boxProd_endpointSets_iff.mp S.2
        rw [lineDirHypergraphOne_endpointSets] at hK
        rcases hK with rfl | rfl
        · exact ⟨(⟨A, hA⟩, 0), Subtype.ext hS.symm⟩
        · exact ⟨(⟨A, hA⟩, 1), Subtype.ext hS.symm⟩)

@[simp] theorem coe_naturalBoxProdEquiv {V : Type*} (G : DirHypergraph V)
    (C : G.endpointSets) (i : Fin 2) :
    (naturalBoxProdEquiv G (C, i) : Set (V × Fin 2)) = C.1 ×ˢ {i} := rfl

/-- Canonical digraph isomorphism $\mathfrak{N}(G) \mathbin{\square} I_1 \cong
\mathfrak{N}(G \mathbin{\square} I_1)$ identifying vertices $(C, i)$ with $C \times \{i\}$ and
preserving and reflecting all directed edges. -/
noncomputable def naturalBoxProdIso {V : Type*} (G : DirHypergraph V) :
    ((naturalDigraph G).boxProd (Digraph.orientedPath 2)).Iso
      (naturalDigraph (G.boxProd (lineDirHypergraphOne true))) where
  toEquiv := naturalBoxProdEquiv G
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨C₁, i₁⟩
    rcases p₂ with ⟨C₂, i₂⟩
    rw [naturalDigraph_adj_iff, Digraph.boxProd_adj, naturalDigraph_adj_iff,
      Digraph.orientedPath_adj]
    change (C₁.1 ×ˢ {i₁}, C₂.1 ×ˢ {i₂}) ∈ (G.boxProd (lineDirHypergraphOne true)).arrows ↔
      ((C₁.1, C₂.1) ∈ G.arrows ∧ i₁ = i₂) ∨ (C₁ = C₂ ∧ i₁.1 + 1 = i₂.1)
    rw [mem_boxProd_lineDirHypergraphOne_true_arrows_iff]
    constructor
    · rintro (⟨e, he, hEq⟩ | ⟨e, he, hEq⟩ | ⟨A, _, hEq⟩)
      · obtain ⟨hC₁, hi₁⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₁.2)
          (congrArg Prod.fst hEq)
        obtain ⟨hC₂, hi₂⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₂.2)
          (congrArg Prod.snd hEq)
        exact Or.inl ⟨by rwa [hC₁, hC₂], hi₁.trans hi₂.symm⟩
      · obtain ⟨hC₁, hi₁⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₁.2)
          (congrArg Prod.fst hEq)
        obtain ⟨hC₂, hi₂⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₂.2)
          (congrArg Prod.snd hEq)
        exact Or.inl ⟨by rwa [hC₁, hC₂], hi₁.trans hi₂.symm⟩
      · obtain ⟨hC₁, hi₁⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₁.2)
          (congrArg Prod.fst hEq)
        obtain ⟨hC₂, hi₂⟩ := prod_singleton_inj (G.nonempty_of_mem_endpointSets C₂.2)
          (congrArg Prod.snd hEq)
        rw [hi₁, hi₂]
        exact Or.inr ⟨Subtype.ext (hC₁.trans hC₂.symm), rfl⟩
    · rintro (⟨hadj, rfl⟩ | ⟨rfl, h12⟩)
      · fin_cases i₁
        · exact Or.inl ⟨(C₁.1, C₂.1), hadj, rfl⟩
        · exact Or.inr (Or.inl ⟨(C₁.1, C₂.1), hadj, rfl⟩)
      · have h01 : i₁ = 0 ∧ i₂ = 1 := by fin_cases i₁ <;> fin_cases i₂ <;> simp_all
        rcases h01 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨C₁.1, C₁.2, rfl⟩)

/-- Forward digraph morphism $\mathfrak{N}(G) \mathbin{\square} I_1 \to
\mathfrak{N}(G \mathbin{\square} I_1)$ sending $(C, i)$ to $C \times \{i\}$. -/
noncomputable def naturalBoxProdToMap {V : Type*} (G : DirHypergraph V) :
    DigraphMap ((naturalDigraph G).boxProd (Digraph.orientedPath 2))
      (naturalDigraph (G.boxProd (lineDirHypergraphOne true))) where
  mapVerts := naturalBoxProdIso G
  map_adj h := by exact Or.inl ((naturalBoxProdIso G).map_rel_iff.mpr h)

/-- Inverse digraph morphism $\mathfrak{N}(G \mathbin{\square} I_1) \to
\mathfrak{N}(G) \mathbin{\square} I_1$ inverse to `naturalBoxProdToMap G`. -/
noncomputable def naturalBoxProdFromMap {V : Type*} (G : DirHypergraph V) :
    DigraphMap (naturalDigraph (G.boxProd (lineDirHypergraphOne true)))
      ((naturalDigraph G).boxProd (Digraph.orientedPath 2)) where
  mapVerts := (naturalBoxProdIso G).symm
  map_adj h := by exact Or.inl ((naturalBoxProdIso G).symm.map_rel_iff.mpr h)

@[simp] theorem naturalBoxProdFromMap_comp_toMap {V : Type*} (G : DirHypergraph V) :
    (naturalBoxProdFromMap G).comp (naturalBoxProdToMap G) =
      DigraphMap.id ((naturalDigraph G).boxProd (Digraph.orientedPath 2)) :=
  DigraphMap.ext (funext (naturalBoxProdIso G).symm_apply_apply)

@[simp] theorem naturalBoxProdToMap_comp_fromMap {V : Type*} (G : DirHypergraph V) :
    (naturalBoxProdToMap G).comp (naturalBoxProdFromMap G) =
      DigraphMap.id (naturalDigraph (G.boxProd (lineDirHypergraphOne true))) :=
  DigraphMap.ext (funext (naturalBoxProdIso G).apply_symm_apply)

/-- Compatibility of `naturalBoxProdToMap` with the bottom slice inclusions at `0`. -/
theorem naturalBoxProdToMap_comp_inl {V : Type*} (G : DirHypergraph V) :
    (naturalBoxProdToMap G).comp (digraphInlBoxInterval (naturalDigraph G)) =
      naturalDigraphMap (G.sliceZero true) := by
  refine DigraphMap.ext (funext fun C ↦ Subtype.ext ?_)
  change C.1 ×ˢ ({0} : Set (Fin 2)) = (fun v ↦ (v, (0 : Fin 2))) '' C.1
  ext ⟨v, i⟩
  simp [eq_comm]

/-- Compatibility of `naturalBoxProdToMap` with the top slice inclusions at `1`. -/
theorem naturalBoxProdToMap_comp_inr {V : Type*} (G : DirHypergraph V) :
    (naturalBoxProdToMap G).comp (digraphInrBoxInterval (naturalDigraph G)) =
      naturalDigraphMap (G.sliceOne true) := by
  refine DigraphMap.ext (funext fun C ↦ Subtype.ext ?_)
  change C.1 ×ˢ ({1} : Set (Fin 2)) = (fun v ↦ (v, (1 : Fin 2))) '' C.1
  ext ⟨v, i⟩
  simp [eq_comm]

private theorem naturalDigraphMap_oneStepHomotopic_of_true {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (F : (G.boxProd (lineDirHypergraphOne true)).Hom H)
    (hf₀ : F.comp (G.sliceZero true) = f₀) (hf₁ : F.comp (G.sliceOne true) = f₁) :
    DigraphOneStepHomotopic (naturalDigraphMap f₀) (naturalDigraphMap f₁) := by
  refine ⟨(naturalDigraphMap F).comp (naturalBoxProdToMap G), ?_, ?_⟩
  · have hassoc : ((naturalDigraphMap F).comp (naturalBoxProdToMap G)).comp
        (digraphInlBoxInterval (naturalDigraph G)) =
      (naturalDigraphMap F).comp
        ((naturalBoxProdToMap G).comp (digraphInlBoxInterval (naturalDigraph G))) := rfl
    rw [hassoc, naturalBoxProdToMap_comp_inl, ← naturalDigraphMap_comp, hf₀]
  · have hassoc : ((naturalDigraphMap F).comp (naturalBoxProdToMap G)).comp
        (digraphInrBoxInterval (naturalDigraph G)) =
      (naturalDigraphMap F).comp
        ((naturalBoxProdToMap G).comp (digraphInrBoxInterval (naturalDigraph G))) := rfl
    rw [hassoc, naturalBoxProdToMap_comp_inr, ← naturalDigraphMap_comp, hf₁]

/-- Every one-step homotopy of directed hypergraph morphisms induces a digraph homotopy between
their natural digraph morphisms. -/
theorem naturalDigraphMap_homotopic_of_oneStepHomotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (h : OneStepHomotopic f₀ f₁) :
    DigraphHomotopic (naturalDigraphMap f₀) (naturalDigraphMap f₁) := by
  rcases h with ⟨dir, F, hf₀, hf₁⟩
  cases dir
  · let F' : (G.boxProd (lineDirHypergraphOne true)).Hom H :=
      F.comp (DirHypergraph.Hom.boxProdMap (DirHypergraph.Hom.id G) (swapLineOneHom false))
    have hstep := naturalDigraphMap_oneStepHomotopic_of_true (f₀ := f₁) (f₁ := f₀) F'
      (by rw [← hf₁]; ext v; simp [F']) (by rw [← hf₀]; ext v; simp [F'])
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep)
  · exact Relation.EqvGen.rel _ _ (naturalDigraphMap_oneStepHomotopic_of_true F hf₀ hf₁)

/-- Homotopic morphisms of directed hypergraphs induce homotopic morphisms of natural digraphs. -/
theorem naturalDigraphMap_homotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : Homotopic f g) :
    DigraphHomotopic (naturalDigraphMap f) (naturalDigraphMap g) := by
  rw [homotopic_iff_eqvGen_oneStepHomotopic] at h
  induction h with
  | rel _ _ hstep => exact naturalDigraphMap_homotopic_of_oneStepHomotopic hstep
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Homotopy-equivalent directed hypergraphs have homotopy-equivalent natural digraphs. -/
theorem naturalDigraph_homotopyEquiv {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (h : HomotopyEquiv G H) :
    DigraphHomotopyEquiv (naturalDigraph G) (naturalDigraph H) := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  refine ⟨naturalDigraphMap f, naturalDigraphMap g, ?_, ?_⟩
  · rw [← naturalDigraphMap_comp, ← naturalDigraphMap_id]
    exact naturalDigraphMap_homotopic hfg
  · rw [← naturalDigraphMap_comp, ← naturalDigraphMap_id]
    exact naturalDigraphMap_homotopic hgf

/-- Homotopic morphisms of directed hypergraphs induce identical linear maps on natural path
homology $H_n^{\mathbf{n}}(-; R)$ in every degree `n` and over every commutative ring `R`. -/
theorem naturalPathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : Homotopic f g) (n : ℕ) :
    naturalPathHomologyMap R f n = naturalPathHomologyMap R g n :=
  digraphPathHomologyMap_eq_of_homotopic R (naturalDigraphMap_homotopic h) n

/-- Homotopy-equivalent directed hypergraphs have isomorphic natural path homology groups
$H_n^{\mathbf{n}}(G; R) \simeq_R H_n^{\mathbf{n}}(H; R)$ in all degrees `n`. -/
noncomputable def naturalPathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (h : HomotopyEquiv G H) (n : ℕ) :
    naturalPathHomology R G n ≃ₗ[R] naturalPathHomology R H n :=
  digraphPathHomologyIso_of_homotopyEquiv R (naturalDigraph_homotopyEquiv h) n

/-- Natural path homology descends to a well-defined functor
${h}\mathcal{DH} \to \mathrm{Mod}_R$ on the homotopy category of directed hypergraphs. -/
noncomputable def homotopyNaturalHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    HomotopyDirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R :=
  CategoryTheory.Quotient.lift dirHypergraphHomRel.{u} (naturalPathHomologyFunctor.{u, v} R n)
    (fun _ _ _ _ hfg ↦ ModuleCat.hom_ext (naturalPathHomologyMap_eq_of_homotopic R hfg n))

/-- The descended functor `homotopyNaturalHomologyFunctor` factors `naturalPathHomologyFunctor`
through `homotopyQuotientFunctor`. -/
theorem homotopyQuotientFunctor_comp_homotopyNaturalHomologyFunctor
    (R : Type v) [CommRing R] (n : ℕ) :
    homotopyQuotientFunctor.{u} ⋙ homotopyNaturalHomologyFunctor.{u, v} R n =
      naturalPathHomologyFunctor.{u, v} R n :=
  CategoryTheory.Quotient.lift_spec dirHypergraphHomRel.{u}
    (naturalPathHomologyFunctor.{u, v} R n) _

/-! ### Non-vacuity instantiation on multi-vertex directed hypergraphs `G₀` and `H₀` -/

/-- Concrete natural path homology isomorphism $H_n^{\mathbf{n}}(G_0; R) \simeq_R
H_n^{\mathbf{n}}(H_0; R)$ between the homotopy-equivalent, non-isomorphic multi-vertex directed
hypergraphs `G₀` and `H₀`. -/
noncomputable def naturalPathHomologyIso_G₀_H₀ (R : Type*) [CommRing R] (n : ℕ) :
    naturalPathHomology R G₀ n ≃ₗ[R] naturalPathHomology R H₀ n :=
  naturalPathHomologyIso_of_homotopyEquiv R homotopyEquiv_G₀_H₀ n

/-- Even after passing to natural digraphs, $\mathfrak{N}(G_0)$ (2 vertices) and $\mathfrak{N}(H_0)$
(3 vertices) are not isomorphic as digraphs, confirming non-triviality of homotopy invariance. -/
theorem isEmpty_naturalDigraph_iso_G₀_H₀ :
    IsEmpty ((naturalDigraph G₀).Iso (naturalDigraph H₀)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hG₀ : G₀.endpointSets = {{0, 1}, {2, 3}} := by
    ext C
    simp only [DirHypergraph.mem_endpointSets_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.snd h)
      · exact Or.inl (congrArg Prod.snd h)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨{2, 3}, Or.inl rfl⟩
      · exact Or.inl ⟨{0, 1}, Or.inr rfl⟩
  have hH₀ : H₀.endpointSets = {{0, 1}, {2, 3}, {4, 5}} := by
    ext C
    simp only [DirHypergraph.mem_endpointSets_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h⟩)
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (Or.inl (congrArg Prod.fst h))
      · exact Or.inr (Or.inr (congrArg Prod.fst h))
      · exact Or.inr (Or.inl (congrArg Prod.fst h))
      · exact Or.inr (Or.inl (congrArg Prod.snd h))
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (Or.inl (congrArg Prod.snd h))
      · exact Or.inr (Or.inr (congrArg Prod.snd h))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨{2, 3}, Or.inl rfl⟩
      · exact Or.inl ⟨{0, 1}, Or.inr (Or.inl rfl)⟩
      · exact Or.inl ⟨{2, 3}, Or.inr (Or.inr (Or.inl rfl))⟩
  have hcard := Nat.card_congr φ.toEquiv
  have hcG : Nat.card G₀.endpointSets = 2 := by
    rw [Nat.card_coe_set_eq, hG₀, Set.ncard_pair]
    intro h
    have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := by rw [← h]; simp
    simp at h0
  have hcH : Nat.card H₀.endpointSets = 3 := by
    rw [Nat.card_coe_set_eq, hH₀, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h
      have h2 : (2 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) := by rw [← h]; simp
      simp at h2
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 : (0 : Fin 6) ∈ ({2, 3} : Set (Fin 6)) := by rw [← h]; simp
        simp at h0
      · have h0 : (0 : Fin 6) ∈ ({4, 5} : Set (Fin 6)) := by rw [← h]; simp
        simp at h0
  omega

/-- Both $H_0^{\mathbf{n}}(G_0; \mathbb{R})$ and $H_0^{\mathbf{n}}(H_0; \mathbb{R})$ are nontrivial
1-dimensional real vector spaces. -/
theorem finrank_naturalPathHomology_G₀_and_H₀_zero :
    Module.finrank ℝ (naturalPathHomology ℝ G₀ 0) = 1 ∧
    Module.finrank ℝ (naturalPathHomology ℝ H₀ 0) = 1 := by
  have : Nonempty G₀.endpointSets := ⟨⟨{0, 1}, Or.inl ⟨{2, 3}, Or.inl rfl⟩⟩⟩
  have hG₀_one : Module.finrank ℝ (naturalPathHomology ℝ G₀ 0) = 1 := by
    refine finrank_pathHomology_zero_eq_one_of_connected
      (digraphPathComplex (naturalDigraph G₀))
      (digraphPathComplex_paths_zero (naturalDigraph G₀)) ?_
    let c₀ : G₀.endpointSets := ⟨{0, 1}, Or.inl ⟨{2, 3}, Or.inl rfl⟩⟩
    let c₁ : G₀.endpointSets := ⟨{2, 3}, Or.inl ⟨{0, 1}, Or.inr rfl⟩⟩
    have hc_ne : c₀ ≠ c₁ := by
      intro h
      have hset : ({0, 1} : Set (Fin 4)) = {2, 3} := congrArg Subtype.val h
      have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := by rw [← hset]; simp
      simp at h0
    have hcases (u : G₀.endpointSets) : u = c₀ ∨ u = c₁ := by
      rcases u with ⟨C, ⟨_, h | h⟩ | ⟨_, h | h⟩⟩
      · exact Or.inl (Subtype.ext (congrArg Prod.fst h))
      · exact Or.inr (Subtype.ext (congrArg Prod.fst h))
      · exact Or.inr (Subtype.ext (congrArg Prod.snd h))
      · exact Or.inl (Subtype.ext (congrArg Prod.snd h))
    have hadj : ![c₀, c₁] ∈ (digraphPathComplex (naturalDigraph G₀)).paths 1 := by
      intro k; fin_cases k; exact Or.inl (Or.inl rfl)
    intro u v
    rcases hcases u with rfl | rfl <;> rcases hcases v with rfl | rfl
    · exact .refl
    · exact .single (.inl ⟨hc_ne, hadj⟩)
    · exact .single (.inr ⟨hc_ne, hadj⟩)
    · exact .refl
  exact ⟨hG₀_one, (naturalPathHomologyIso_G₀_H₀ ℝ 0).symm.finrank_eq.trans hG₀_one⟩

end BoxProdAndHomotopy

end Papers.arxiv_2109_09842
