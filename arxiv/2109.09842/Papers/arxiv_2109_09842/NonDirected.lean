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

/-!
# Non-Directed Path Homology of Directed Hypergraphs

This module formalizes Section 3.3 of `arXiv:2109.09842v1` under standard Lean axioms:
the forgetful functor $\mathfrak{E} : \mathcal{DH} \to \mathcal{H}$, the density-$q$ path-complex
functors $\mathfrak{H}^q : \mathcal{H} \to \mathcal{P}$ and homology $H_*^{\mathbf{e}(q)}(G; R)$,
the density-$1$ isomorphism $H_*^{\mathbf{e}}(G; R) \cong H_*(\Pi_V)$, complete calculation of
$H_*^{\mathbf{e}(q)}(G; \mathbb{R})$ ($q = 1, 2, 3$) on the $6$-vertex benchmark via retraction onto
its $5$-cycle sub-hypergraph, comparison of box and Dörfler–Waller products, and homotopy invariance
of $H_*^{\mathbf{e}(2)}(G; R)$ descending to ${h}\mathcal{DH}$.

## Main declarations

- `unionSetPair`, `underlyingHypergraph`, `underlyingHypergraphFunctor`, `hypergraphPathComplex`,
  `hypergraphPathComplexFunctor`, `nonDirectedPathHomology`, `firstNonDirectedPathHomologyIsoFull`
- `example314G`, `cycle5Hypergraph`, `example314_e1_zero`, `example314_e1_ge_one`,
  `example314_e2_zero`, `example314_e2_one`, `example314_e2_ge_two`, `example314_e3_iso_e2`,
  `example314_omegaTwo_e3_ne_e2`
- `hypergraphPathComplex_boxProd_le_dorflerWallerProd`, `prop315CounterexampleG`,
  `hypergraphPathComplex_two_boxProd_lt_dorflerWallerProd`,
  `not_edgeSet_boxProd_subset_dorflerWallerProd`
- `cylinderToNonDirectedTwoBoxProd`, `nonDirectedTwoPathHomologyMap_eq_of_homotopic`,
  `nonDirectedTwoPathHomologyIso_of_homotopyEquiv`, `homotopyNonDirectedTwoHomologyFunctor`,
  `nonDirectedTwoPathHomologyIso_G₀_H₀`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.3, lines 857–1176):
  ``, ``, ``, ``, ``,
  ``, ``, ``.

## Formalization Notes

1. In Example 3.14 (`main.tex`, lines 1019–1034), $\Omega_2^{\mathbf{e}(3)}(G) \ne
   \Omega_2^{\mathbf{e}(2)}(G)$ on the $6$-vertex directed hypergraph $G$ itself
   (`example314_omegaTwo_e3_ne_e2`, via $e_{134} - e_{154}$ in $0$-based `Fin 6` indexing);
   retracting first onto the $5$-cycle $C_5$ (`example314_homotopyEquiv_cycle5`), where
   $\Omega_n(\mathfrak{H}^3(C_5)) = \Omega_n(\mathfrak{H}^2(C_5))$ in all degrees
   (`omegaSubmodule_cycle5_three_eq_two`), yields $H_n^{\mathbf{e}(3)}(G; R) \cong
   H_n^{\mathbf{e}(2)}(G; R)$ (`example314_e3_iso_e2`). Line 1016 also writes $H_i^{\mathbf{e}}(G)$
   for $H_i^{\mathbf{e}(2)}(G)$ ($i \ge 2$).
2. In Proposition 3.15 (`main.tex`, line 1099), $E_{01}' \subset E_{01}''$ fails on $\{0\} \to
   \{1\}$ via $\{0\} \times \{0, 1\} \in E_{01}'$ (`not_edgeSet_boxProd_subset_dorflerWallerProd`),
   while hyperedge refinement still gives $\mathfrak{H}^q[\mathfrak{E}(G \mathbin{\square} I_1)] \le
   \mathfrak{H}^q[\mathfrak{E}(G) \times I]$ (`hypergraphPathComplex_boxProd_le_dorflerWallerProd`).
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Underlying Undirected Hypergraph $\mathfrak{E}(G)$ and Functor $\mathfrak{E}$ -/

/-- The union map $\sigma_X : \mathbb{P}(X) \to \mathbf{P}(X)$ sending `(A, B)` to `A ∪ B`. -/
def unionSetPair {X : Type*} (p : NonemptySetPair X) : Set X := p.1.1 ∪ p.2.1
/-- Unfolding lemma for `unionSetPair`. -/
lemma unionSetPair_def {X : Type*} (p : NonemptySetPair X) : unionSetPair p = p.1.1 ∪ p.2.1 := rfl
@[simp, grind =] theorem unionSetPair_apply {X : Type*} (p : NonemptySetPair X) :
    unionSetPair p = p.1.1 ∪ p.2.1 := rfl
/-- The union of a pair of nonempty subsets is nonempty. -/
theorem unionSetPair_nonempty {X : Type*} (p : NonemptySetPair X) : (unionSetPair p).Nonempty :=
  p.1.2.mono subset_union_left
/-- `unionSetPair` commutes with `mapNonemptySetPair` and set image. -/
theorem unionSetPair_mapNonemptySetPair {V W : Type*} (f : V → W) (p : NonemptySetPair V) :
    unionSetPair (mapNonemptySetPair f p) = f '' unionSetPair p := (image_union f p.1.1 p.2.1).symm

/-- The underlying covering undirected hypergraph $\mathfrak{E}(G)$ of a directed hypergraph `G`. -/
def underlyingHypergraph {V : Type*} (G : DirHypergraph V) : CoveringHypergraph V :=
  CoveringHypergraph.ofEdges { C : Set V | ∃ e ∈ G.arrows, C = e.1 ∪ e.2 }
    (by rintro C ⟨e, he, rfl⟩; exact (G.orig_nonempty e he).mono subset_union_left)
    (by ext v; simp only [mem_sUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨e, he, hv⟩ := G.iUnion_arrows_eq_univ v; exact ⟨e.1 ∪ e.2, ⟨e, he, rfl⟩, hv⟩)
@[simp, grind =] theorem mem_underlyingHypergraph_edgeSet_iff {V : Type*}
    {G : DirHypergraph V} {C : Set V} :
    C ∈ (underlyingHypergraph G).toHypergraph.edgeSet ↔ ∃ e ∈ G.arrows, C = e.1 ∪ e.2 := .rfl
@[simp] theorem underlyingHypergraph_vertexSet {V : Type*} (G : DirHypergraph V) :
    (underlyingHypergraph G).toHypergraph.vertexSet = Set.univ := rfl

/-- The hyperedge set of $\mathfrak{E}(G)$ is the range of $\sigma_V \circ \varphi_G$. -/
theorem underlyingHypergraph_edgeSet_eq_range {V : Type*} (G : DirHypergraph V) :
    (underlyingHypergraph G).toHypergraph.edgeSet =
      Set.range (fun e : G.arrows ↦ unionSetPair (G.arrowPairMap e)) := by
  ext C; simp only [mem_underlyingHypergraph_edgeSet_iff, mem_range, Subtype.exists,
    unionSetPair_apply, DirHypergraph.arrowPairMap_fst_coe, DirHypergraph.arrowPairMap_snd_coe]
  exact ⟨fun ⟨e, he, hC⟩ ↦ ⟨e, he, hC.symm⟩, fun ⟨e, he, hC⟩ ↦ ⟨e, he, hC.symm⟩⟩

/-- On any nonempty vertex type, $\mathfrak{E}(G)$ is a strict hypergraph. -/
theorem isStrictHypergraph_underlyingHypergraph {V : Type*} [Nonempty V] (G : DirHypergraph V) :
    IsStrictHypergraph (underlyingHypergraph G).toHypergraph := by
  refine ⟨univ_nonempty, (underlyingHypergraph G).sUnion_edges, ?_⟩
  rintro C ⟨e, he, rfl⟩; obtain ⟨a, ha⟩ := G.orig_nonempty e he
  obtain ⟨b, hb⟩ := G.end_nonempty e he
  exact ⟨a, Or.inl ha, b, Or.inr hb,
    fun hab ↦ Set.disjoint_left.mp (G.disjoint_orig_end e he) ha (hab ▸ hb)⟩

/-- Induced morphism $\mathfrak{E}(f) : \mathfrak{E}(G) \to \mathfrak{E}(H)$. -/
def underlyingHypergraphMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : (underlyingHypergraph G).Hom (underlyingHypergraph H) :=
  CoveringHypergraph.Hom.ofMapVerts f.mapVerts (by
    rintro C ⟨e, he, rfl⟩; rw [image_union]
    exact ⟨(f.mapVerts '' e.1, f.mapVerts '' e.2), f.map_arrow_mem he, rfl⟩)
@[simp] theorem underlyingHypergraphMap_mapVerts {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) :
    (underlyingHypergraphMap f).mapVerts = f.mapVerts := rfl
@[simp] theorem underlyingHypergraphMap_id {V : Type*} (G : DirHypergraph V) :
    underlyingHypergraphMap (DirHypergraph.Hom.id G) =
      CoveringHypergraph.Hom.id (underlyingHypergraph G) := CoveringHypergraph.Hom.ext rfl

/-- Functoriality of `underlyingHypergraphMap` under composition. -/
theorem underlyingHypergraphMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W} (g : G.Hom H) (f : F.Hom G) :
    underlyingHypergraphMap (g.comp f) =
      (underlyingHypergraphMap g).comp (underlyingHypergraphMap f) := CoveringHypergraph.Hom.ext rfl

/-- The forgetful functor $\mathfrak{E} : \mathcal{DH} \to \mathcal{H}$. -/
def underlyingHypergraphFunctor : DirHypergraphCat.{u} ⥤ HypergraphCat.{u} where
  obj G := ⟨G.V, underlyingHypergraph G.hypergraph⟩
  map f := underlyingHypergraphMap f
  map_id _ := CoveringHypergraph.Hom.ext rfl
  map_comp _ _ := CoveringHypergraph.Hom.ext rfl

/-! ## 2. Density-$q$ Hypergraph Path Complexes $\mathfrak{H}^q$ and Homology $H_*^{\mathbf{e}(q)}$
-/

/-- An elementary `n`-path `p` is allowed at density `q` in `H` if every contiguous window `[i, j]`
with `j - i < q` lies in a single hyperedge of `H`. -/
def isHypergraphAllowedPath (q : ℕ) {V : Type*} (H : CoveringHypergraph V) {n : ℕ}
    (p : Fin (n + 1) → V) : Prop :=
  ∀ i j : Fin (n + 1), i ≤ j → j.1 - i.1 < q →
    ∃ e ∈ H.toHypergraph.edgeSet, ∀ k : Fin (n + 1), i ≤ k → k ≤ j → p k ∈ e

/-- Unfolding lemma for `isHypergraphAllowedPath`. -/
lemma isHypergraphAllowedPath_def (q : ℕ) {V : Type*} (H : CoveringHypergraph V) {n : ℕ}
    (p : Fin (n + 1) → V) :
    isHypergraphAllowedPath q H p = ∀ i j : Fin (n + 1), i ≤ j → j.1 - i.1 < q →
      ∃ e ∈ H.toHypergraph.edgeSet, ∀ k : Fin (n + 1), i ≤ k → k ≤ j → p k ∈ e := rfl

@[simp, grind =] theorem isHypergraphAllowedPath_iff (q : ℕ) {V : Type*} (H : CoveringHypergraph V)
    {n : ℕ} {p : Fin (n + 1) → V} :
    isHypergraphAllowedPath q H p ↔ ∀ i j : Fin (n + 1), i ≤ j → j.1 - i.1 < q →
      ∃ e ∈ H.toHypergraph.edgeSet, ∀ k : Fin (n + 1), i ≤ k → k ≤ j → p k ∈ e := .rfl

/-- `isHypergraphAllowedPath` is closed under `dropFirst`. -/
theorem isHypergraphAllowedPath_dropFirst (q : ℕ) {V : Type*} (H : CoveringHypergraph V) {n : ℕ}
    {p : Fin (n + 2) → V} (hp : isHypergraphAllowedPath q H p) :
    isHypergraphAllowedPath q H (dropFirst p) := by
  intro i j hij hq
  obtain ⟨e, he, hmem⟩ := hp i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    (by simpa [Fin.val_succ] using hq)
  exact ⟨e, he, fun k hik hkj ↦
    hmem k.succ (Fin.succ_le_succ_iff.mpr hik) (Fin.succ_le_succ_iff.mpr hkj)⟩

/-- `isHypergraphAllowedPath` is closed under `dropLast`. -/
theorem isHypergraphAllowedPath_dropLast (q : ℕ) {V : Type*} (H : CoveringHypergraph V) {n : ℕ}
    {p : Fin (n + 2) → V} (hp : isHypergraphAllowedPath q H p) :
    isHypergraphAllowedPath q H (dropLast p) := by
  intro i j hij hq
  obtain ⟨e, he, hmem⟩ := hp i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
    (by simpa [Fin.val_castSucc] using hq)
  refine ⟨e, he, fun k hik hkj ↦ ?_⟩; rw [dropLast_apply]
  exact hmem k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hik)
    (Fin.castSucc_le_castSucc_iff.mpr hkj)

/-- The density-`q` path complex $\mathfrak{H}^q(H)$ of a covering undirected hypergraph `H`. -/
def hypergraphPathComplex (q : ℕ) {V : Type*} (H : CoveringHypergraph V) : PathComplex V where
  paths _ := { p | isHypergraphAllowedPath q H p }
  dropFirst_mem := isHypergraphAllowedPath_dropFirst q H
  dropLast_mem := isHypergraphAllowedPath_dropLast q H

@[simp] theorem mem_hypergraphPathComplex_iff {q : ℕ} {V : Type*} {H : CoveringHypergraph V}
    {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ (hypergraphPathComplex q H).paths n ↔ ∀ i j : Fin (n + 1), i ≤ j → j.1 - i.1 < q →
      ∃ e ∈ H.toHypergraph.edgeSet, ∀ k : Fin (n + 1), i ≤ k → k ≤ j → p k ∈ e := .rfl

@[simp] theorem hypergraphPathComplex_paths_zero (q : ℕ) {V : Type*} (H : CoveringHypergraph V) :
    (hypergraphPathComplex q H).paths 0 = Set.univ := by
  ext p; simp only [mem_hypergraphPathComplex_iff, mem_univ, iff_true]
  intro _ _ _ _; obtain ⟨e, he, hv⟩ := H.exists_edge_mem (p 0)
  exact ⟨e, he, fun k _ _ ↦ by fin_cases k; exact hv⟩

/-- Any path taking values inside a single hyperedge of `H` is allowed at every density `q`. -/
theorem mem_hypergraphPathComplex_of_mem_edge (q : ℕ) {V : Type*} {H : CoveringHypergraph V}
    {n : ℕ} {p : Fin (n + 1) → V} {e : Set V} (he : e ∈ H.toHypergraph.edgeSet)
    (hp : ∀ k : Fin (n + 1), p k ∈ e) : p ∈ (hypergraphPathComplex q H).paths n :=
  fun _ _ _ _ ↦ ⟨e, he, fun k _ _ ↦ hp k⟩

/-- Antitonicity of $\mathfrak{H}^q(H)$ in `q`. -/
theorem hypergraphPathComplex_anti {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {V : Type*}
    (H : CoveringHypergraph V) : hypergraphPathComplex q₂ H ≤ hypergraphPathComplex q₁ H :=
  fun _ _ hp i j hij hlt ↦ hp i j hij (lt_of_lt_of_le hlt hq)

/-- Monotonicity of $\mathfrak{H}^q$ under hyperedge refinement. -/
theorem hypergraphPathComplex_mono_of_refines (q : ℕ) {V : Type*} {H₁ H₂ : CoveringHypergraph V}
    (href : ∀ e₁ ∈ H₁.toHypergraph.edgeSet, ∃ e₂ ∈ H₂.toHypergraph.edgeSet, e₁ ⊆ e₂) :
    hypergraphPathComplex q H₁ ≤ hypergraphPathComplex q H₂ := by
  intro n p hp i j hij hlt
  obtain ⟨e₁, he₁, hmem⟩ := hp i j hij hlt; obtain ⟨e₂, he₂, hsub⟩ := href e₁ he₁
  exact ⟨e₂, he₂, fun k hik hkj ↦ hsub (hmem k hik hkj)⟩

/-- At density `q = 2` and positive path length `m + 1`, a path is allowed iff every consecutive
pair lies in a hyperedge of `H`. -/
theorem mem_hypergraphPathComplex_two_succ_iff {V : Type*} {H : CoveringHypergraph V} {m : ℕ}
    {p : Fin (m + 2) → V} :
    p ∈ (hypergraphPathComplex 2 H).paths (m + 1) ↔
      ∀ r : Fin (m + 1), ∃ e ∈ H.toHypergraph.edgeSet, p r.castSucc ∈ e ∧ p r.succ ∈ e := by
  constructor
  · intro hp r
    obtain ⟨e, he, hmem⟩ := hp r.castSucc r.succ
      (Fin.le_def.mpr (Nat.le_succ r.1)) (by simp [Fin.val_castSucc, Fin.val_succ])
    exact ⟨e, he, hmem _ le_rfl (Fin.le_def.mpr (Nat.le_succ r.1)),
      hmem _ (Fin.le_def.mpr (Nat.le_succ r.1)) le_rfl⟩
  · intro hp i j hij hlt
    rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt_ij
    · obtain ⟨e, he, hv⟩ := H.exists_edge_mem (p i)
      exact ⟨e, he, fun k hik hkj ↦
        (Fin.ext (by have := Fin.le_def.mp hik; have := Fin.le_def.mp hkj; omega) : k = i) ▸ hv⟩
    · let r : Fin (m + 1) := ⟨i.1, by have := j.isLt; omega⟩
      obtain ⟨e, he, h1, h2⟩ := hp r; refine ⟨e, he, fun k hik hkj ↦ ?_⟩
      rcases (by have := Fin.le_def.mp hik; have := Fin.le_def.mp hkj; omega :
          k.1 = i.1 ∨ k.1 = i.1 + 1) with hk0 | hk1
      · exact (Fin.ext hk0 : k = r.castSucc) ▸ h1
      · exact (Fin.ext hk1 : k = r.succ) ▸ h2

/-- At density `q = 3` and degree `1`, allowed `1`-paths are pairs in a common hyperedge. -/
theorem mem_hypergraphPathComplex_three_one_iff {V : Type*} {H : CoveringHypergraph V}
    {p : Fin 2 → V} :
    p ∈ (hypergraphPathComplex 3 H).paths 1 ↔ ∃ e ∈ H.toHypergraph.edgeSet, p 0 ∈ e ∧ p 1 ∈ e :=
  ⟨fun hp ↦ ((mem_hypergraphPathComplex_two_succ_iff (m := 0)).mp
      (hypergraphPathComplex_anti (by decide : 2 ≤ 3) H 1 p hp)) 0,
   fun ⟨_, he, h0, h1⟩ ↦
      mem_hypergraphPathComplex_of_mem_edge 3 he fun k ↦ by fin_cases k <;> assumption⟩

/-- Allowed `1`-paths in $\mathfrak{H}^3(H)$ and $\mathfrak{H}^2(H)$ coincide. -/
theorem hypergraphPathComplex_three_paths_one_eq_two {V : Type*} (H : CoveringHypergraph V) :
    (hypergraphPathComplex 3 H).paths 1 = (hypergraphPathComplex 2 H).paths 1 := by
  ext p; rw [mem_hypergraphPathComplex_three_one_iff, mem_hypergraphPathComplex_two_succ_iff,
    Fin.forall_fin_one]; rfl

/-- At density `q = 3` and path length `m + 2 ≥ 2`, a path is allowed iff every consecutive triple
lies in a single hyperedge of `H`. -/
theorem mem_hypergraphPathComplex_three_add_two_iff {V : Type*} {H : CoveringHypergraph V}
    {m : ℕ} {p : Fin (m + 3) → V} :
    p ∈ (hypergraphPathComplex 3 H).paths (m + 2) ↔
      ∀ r : Fin (m + 1), ∃ e ∈ H.toHypergraph.edgeSet,
        p r.castSucc.castSucc ∈ e ∧ p r.castSucc.succ ∈ e ∧ p r.succ.succ ∈ e := by
  constructor
  · intro hp r
    obtain ⟨e, he, hmem⟩ := hp r.castSucc.castSucc r.succ.succ
      (Fin.le_def.mpr (by simp; omega)) (by simp; omega)
    exact ⟨e, he, hmem _ le_rfl (Fin.le_def.mpr (by simp; omega)),
      hmem _ (Fin.le_def.mpr (by simp)) (Fin.le_def.mpr (by simp)),
      hmem _ (Fin.le_def.mpr (by simp; omega)) le_rfl⟩
  · intro hp i j hij hlt
    let r : Fin (m + 1) := ⟨min i.1 m, Nat.lt_succ_of_le (Nat.min_le_right i.1 m)⟩
    obtain ⟨e, he, h0, h1, h2⟩ := hp r; refine ⟨e, he, fun k hik hkj ↦ ?_⟩
    have hr_le : r.1 ≤ k.1 := Nat.le_trans (Nat.min_le_left i.1 m) (Fin.le_def.mp hik)
    have hk_le : k.1 ≤ r.1 + 2 := by
      have := Fin.le_def.mp hij; have := Fin.le_def.mp hkj; have := j.isLt; dsimp [r]; omega
    rcases (by omega : k.1 = r.1 ∨ k.1 = r.1 + 1 ∨ k.1 = r.1 + 2) with hk | hk | hk
    · exact (Fin.ext hk : k = r.castSucc.castSucc) ▸ h0
    · exact (Fin.ext hk : k = r.castSucc.succ) ▸ h1
    · exact (Fin.ext hk : k = r.succ.succ) ▸ h2

/-- Induced morphism $\mathfrak{H}^q(f) : \mathfrak{H}^q(H_1) \to \mathfrak{H}^q(H_2)$. -/
def hypergraphPathComplexMap (q : ℕ) {V W : Type*}
    {H₁ : CoveringHypergraph V} {H₂ : CoveringHypergraph W} (f : H₁.Hom H₂) :
    (hypergraphPathComplex q H₁).Hom (hypergraphPathComplex q H₂) where
  mapVerts := f.mapVerts
  map_paths hp i j hij hlt := by
    obtain ⟨e, he, hmem⟩ := hp i j hij hlt
    refine ⟨(f.mapEdges ⟨e, he⟩ : Set W), (f.mapEdges ⟨e, he⟩).2, fun k hik hkj ↦ ?_⟩
    rw [f.comm ⟨e, he⟩]; exact mem_image_of_mem f.mapVerts (hmem k hik hkj)

@[simp] theorem hypergraphPathComplexMap_mapVerts (q : ℕ) {V W : Type*}
    {H₁ : CoveringHypergraph V} {H₂ : CoveringHypergraph W} (f : H₁.Hom H₂) :
    (hypergraphPathComplexMap q f).mapVerts = f.mapVerts := rfl

@[simp] theorem hypergraphPathComplexMap_id (q : ℕ) {V : Type*} (H : CoveringHypergraph V) :
    hypergraphPathComplexMap q (CoveringHypergraph.Hom.id H) =
      PathComplex.Hom.id (hypergraphPathComplex q H) := PathComplex.Hom.ext rfl

/-- Composition law for `hypergraphPathComplexMap`. -/
theorem hypergraphPathComplexMap_comp (q : ℕ) {U V W : Type*}
    {H₁ : CoveringHypergraph U} {H₂ : CoveringHypergraph V} {H₃ : CoveringHypergraph W}
    (g : H₂.Hom H₃) (f : H₁.Hom H₂) :
    hypergraphPathComplexMap q (g.comp f) =
      (hypergraphPathComplexMap q g).comp (hypergraphPathComplexMap q f) := PathComplex.Hom.ext rfl

/-- The density-`q` path-complex functor $\mathfrak{H}^q : \mathcal{H} \to \mathcal{P}$. -/
def hypergraphPathComplexFunctor (q : ℕ) : HypergraphCat.{u} ⥤ PathComplexCat.{u} where
  obj H := ⟨H.V, hypergraphPathComplex q H.hypergraph⟩
  map f := hypergraphPathComplexMap q f
  map_id _ := PathComplex.Hom.ext rfl
  map_comp _ _ := PathComplex.Hom.ext rfl

/-- Composite functor $\mathfrak{H}^q \circ \mathfrak{E} : \mathcal{DH} \to \mathcal{P}$. -/
def nonDirectedPathComplexFunctor (q : ℕ) : DirHypergraphCat.{u} ⥤ PathComplexCat.{u} :=
  underlyingHypergraphFunctor.{u} ⋙ hypergraphPathComplexFunctor.{u} q

/-- Non-directed path homology $H_n^{\mathbf{e}(q)}(G; R)$ of density `q` of `G`. -/
abbrev nonDirectedPathHomology (R : Type*) [CommRing R] (q : ℕ) {V : Type*}
    (G : DirHypergraph V) (n : ℕ) : Type _ :=
  pathHomology R (hypergraphPathComplex q (underlyingHypergraph G)) n

/-- Density-$1$ non-directed path homology $H_n^{\mathbf{e}}(G; R) = H_n^{\mathbf{e}(1)}(G; R)$. -/
abbrev firstNonDirectedPathHomology (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) : Type _ := nonDirectedPathHomology R 1 G n

/-- Induced `R`-linear map $H_n^{\mathbf{e}(q)}(f)$ on non-directed path homology. -/
noncomputable def nonDirectedPathHomologyMap (R : Type*) [CommRing R] (q : ℕ) {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) (n : ℕ) :
    nonDirectedPathHomology R q G n →ₗ[R] nonDirectedPathHomology R q H n :=
  pathHomologyMap R (hypergraphPathComplexMap q (underlyingHypergraphMap f)) n

@[simp] theorem nonDirectedPathHomologyMap_id (R : Type*) [CommRing R] (q : ℕ) {V : Type*}
    (G : DirHypergraph V) (n : ℕ) :
    nonDirectedPathHomologyMap R q (DirHypergraph.Hom.id G) n = LinearMap.id := by
  simp [nonDirectedPathHomologyMap]

/-- Functoriality of `nonDirectedPathHomologyMap` under composition. -/
theorem nonDirectedPathHomologyMap_comp (R : Type*) [CommRing R] (q : ℕ) {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) (n : ℕ) :
    nonDirectedPathHomologyMap R q (g.comp f) n =
      (nonDirectedPathHomologyMap R q g n).comp (nonDirectedPathHomologyMap R q f n) := by
  rw [nonDirectedPathHomologyMap, underlyingHypergraphMap_comp, hypergraphPathComplexMap_comp,
    pathHomologyMap_comp]; rfl

/-- Density filtration homomorphism $H_n^{\mathbf{e}(q_2)}(G; R) \to H_n^{\mathbf{e}(q_1)}(G; R)$
for `q₁ ≤ q₂`. -/
noncomputable def nonDirectedPathHomologyFiltrationMap (R : Type*) [CommRing R] {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) {V : Type*} (G : DirHypergraph V) (n : ℕ) :
    nonDirectedPathHomology R q₂ G n →ₗ[R] nonDirectedPathHomology R q₁ G n :=
  pathHomologyMap R (PathComplex.Hom.ofLe (hypergraphPathComplex_anti hq (underlyingHypergraph G)))
    n

/-- At density `q = 1`, $\mathfrak{H}^1(H)$ coincides with the complete path complex $\Pi_V$. -/
theorem hypergraphPathComplex_one_eq_fullPathComplex {V : Type*} (H : CoveringHypergraph V) :
    hypergraphPathComplex 1 H = fullPathComplex V := by
  ext n p; simp only [mem_hypergraphPathComplex_iff, mem_fullPathComplex, iff_true]
  intro i j hij hlt; obtain ⟨e, he, hv⟩ := H.exists_edge_mem (p i)
  exact ⟨e, he, fun k hik hkj ↦ (Fin.ext (by
    have := Fin.le_def.mp hij; have := Fin.le_def.mp hik; have := Fin.le_def.mp hkj; omega) :
      k = i) ▸ hv⟩

/-- For any directed hypergraph `G` on `V`, $\mathfrak{H}^1(\mathfrak{E}(G)) = \Pi_V$. -/
theorem nonDirectedPathComplex_one_eq_fullPathComplex {V : Type*} (G : DirHypergraph V) :
    hypergraphPathComplex 1 (underlyingHypergraph G) = fullPathComplex V :=
  hypergraphPathComplex_one_eq_fullPathComplex (underlyingHypergraph G)

/-- Canonical `R`-linear isomorphism $H_n^{\mathbf{e}}(G; R) \simeq_R H_n(\Pi_V; R)$. -/
noncomputable def firstNonDirectedPathHomologyIsoFull (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) :
    firstNonDirectedPathHomology R G n ≃ₗ[R] pathHomology R (fullPathComplex V) n :=
  pathHomologyIso R
    { hom := PathComplex.Hom.ofLe (nonDirectedPathComplex_one_eq_fullPathComplex G).le
      inv := PathComplex.Hom.ofLe (nonDirectedPathComplex_one_eq_fullPathComplex G).ge
      inv_comp_hom := PathComplex.Hom.ext rfl, hom_comp_inv := PathComplex.Hom.ext rfl } n

/-- On a nonempty vertex set `V`, $H_0^{\mathbf{e}}(G; R) \simeq_R R$ by contractibility of $\Pi_V$.
-/
noncomputable def firstNonDirectedPathHomologyZeroIso (R : Type*) [CommRing R] {V : Type*}
    [Nonempty V] (G : DirHypergraph V) : firstNonDirectedPathHomology R G 0 ≃ₗ[R] R :=
  (firstNonDirectedPathHomologyIsoFull R G 0).trans (pathHomology_fullPathComplex_zero R V)

/-- For every directed hypergraph `G` and `i : ℕ`, $H_{i + 1}^{\mathbf{e}}(G; R)$ vanishes. -/
theorem subsingleton_firstNonDirectedPathHomology_succ (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (i : ℕ) : Subsingleton (firstNonDirectedPathHomology R G (i + 1)) := by
  have := subsingleton_pathHomology_fullPathComplex_succ R V i
  exact (firstNonDirectedPathHomologyIsoFull R G (i + 1)).toEquiv.subsingleton

/-! ## 3. Benchmark Computation at Densities $q = 1, 2, 3$ -/

/-- The $6$-vertex directed hypergraph on `Fin 6` ($0$-indexed for $\{1, \dots, 6\}$) with arrows
$(\{0\} \to \{1\})$, $(\{0\} \to \{2\})$, $(\{1\} \to \{3, 5\})$, $(\{2\} \to \{4\})$, and
$(\{3\} \to \{4, 5\})$. -/
def example314G : DirHypergraph (Fin 6) where
  arrows := {({0}, {1}), ({0}, {2}), ({1}, {3, 5}), ({2}, {4}), ({3}, {4, 5})}
  orig_nonempty := by rintro e (rfl | rfl | rfl | rfl | rfl) <;> exact singleton_nonempty _
  end_nonempty := by
    rintro e (rfl | rfl | rfl | rfl | rfl) <;>
      [exact singleton_nonempty 1; exact singleton_nonempty 2; exact ⟨3, by simp⟩;
       exact singleton_nonempty 4; exact ⟨4, by simp⟩]
  disjoint_orig_end := by
    rintro e (rfl | rfl | rfl | rfl | rfl) <;> rw [Set.disjoint_left] <;>
      intro x hx₁ hx₂ <;> fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ := by
    intro v; fin_cases v <;>
      [exact ⟨({0}, {1}), Or.inl rfl, by simp⟩; exact ⟨({0}, {1}), Or.inl rfl, by simp⟩;
       exact ⟨({0}, {2}), Or.inr (Or.inl rfl), by simp⟩;
       exact ⟨({1}, {3, 5}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩;
       exact ⟨({2}, {4}), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩;
       exact ⟨({1}, {3, 5}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩]

/-- Explicit hyperedge set of $\mathfrak{E}(\mathrm{example314G})$. -/
theorem underlyingHypergraph_example314G_edgeSet :
    (underlyingHypergraph example314G).toHypergraph.edgeSet =
      {{0, 1}, {0, 2}, {1, 3, 5}, {2, 4}, {3, 4, 5}} := by
  ext C
  simp only [mem_underlyingHypergraph_edgeSet_iff, example314G, mem_insert_iff, mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]
  exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;>
            [refine Or.inl ?_; refine Or.inr (Or.inl ?_); refine Or.inr (Or.inr (Or.inl ?_));
             refine Or.inr (Or.inr (Or.inr (Or.inl ?_)));
             refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))] <;> (ext x; simp; tauto),
    by rintro (rfl | rfl | rfl | rfl | rfl) <;>
       [refine Or.inl ?_; refine Or.inr (Or.inl ?_); refine Or.inr (Or.inr (Or.inl ?_));
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_)));
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))] <;> (ext x; simp; tauto)⟩

/-- At density `q = 1`, $H_0^{\mathbf{e}}(\mathrm{example314G}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem example314_e1_zero : Nonempty (nonDirectedPathHomology ℝ 1 example314G 0 ≃ₗ[ℝ] ℝ) :=
  ⟨firstNonDirectedPathHomologyZeroIso ℝ example314G⟩

/-- At density `q = 1`, $H_i^{\mathbf{e}}(\mathrm{example314G}; \mathbb{R}) = 0$ for `i ≥ 1`. -/
theorem example314_e1_ge_one {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (nonDirectedPathHomology ℝ 1 example314G i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact subsingleton_firstNonDirectedPathHomology_succ ℝ example314G k

/-- The $5$-cycle covering undirected hypergraph on `Fin 5`. -/
def cycle5Hypergraph : CoveringHypergraph (Fin 5) :=
  CoveringHypergraph.ofEdges {{0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}}
    (by rintro e (rfl | rfl | rfl | rfl | rfl) <;>
          [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
           exact ⟨2, by simp⟩; exact ⟨3, by simp⟩])
    (by ext v; simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
        fin_cases v <;>
          [exact ⟨{0, 1}, Or.inl rfl, by simp⟩; exact ⟨{0, 1}, Or.inl rfl, by simp⟩;
           exact ⟨{0, 2}, Or.inr (Or.inl rfl), by simp⟩;
           exact ⟨{1, 3}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩;
           exact ⟨{2, 4}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩])

@[simp] theorem cycle5Hypergraph_edgeSet :
    cycle5Hypergraph.toHypergraph.edgeSet = {{0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}} := rfl

/-- Vertex retraction `Fin 6 → Fin 5` folding vertex `5` onto vertex `3`. -/
def example314RetrVerts : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 3]

private lemma example314RetrVerts_castSucc (x : Fin 5) :
    example314RetrVerts x.castSucc = x := by fin_cases x <;> rfl

private lemma castSucc_example314RetrVerts_mem_edge {e : Set (Fin 6)}
    (he : e ∈ (underlyingHypergraph example314G).toHypergraph.edgeSet) {x : Fin 6} (hx : x ∈ e) :
    (example314RetrVerts x).castSucc ∈ e := by
  rw [underlyingHypergraph_example314G_edgeSet] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> fin_cases x <;> simp_all [example314RetrVerts]

/-- Hypergraph retraction morphism $\mathfrak{E}(\mathrm{example314G}) \to C_5$. -/
def example314RetrHypergraphHom : (underlyingHypergraph example314G).Hom cycle5Hypergraph :=
  CoveringHypergraph.Hom.ofMapVerts example314RetrVerts (by
    intro e he; rw [underlyingHypergraph_example314G_edgeSet] at he; rw [cycle5Hypergraph_edgeSet]
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      [refine Or.inl ?_; refine Or.inr (Or.inl ?_); refine Or.inr (Or.inr (Or.inl ?_));
       refine Or.inr (Or.inr (Or.inr (Or.inl ?_)));
       refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))] <;>
      (ext y; fin_cases y <;> simp [example314RetrVerts]))

/-- Inclusion of path complexes $\mathfrak{H}^q(C_5) \to
\mathfrak{H}^q(\mathfrak{E}(\mathrm{example314G}))$ induced by `Fin.castSucc`. -/
def cycle5InclPathHom (q : ℕ) :
    (hypergraphPathComplex q cycle5Hypergraph).Hom
      (hypergraphPathComplex q (underlyingHypergraph example314G)) where
  mapVerts := Fin.castSucc
  map_paths {_} {p} hp i j hij hlt := by
    obtain ⟨e, he, hmem⟩ := hp i j hij hlt; rw [cycle5Hypergraph_edgeSet] at he
    have hex : ∃ e' ∈ (underlyingHypergraph example314G).toHypergraph.edgeSet,
        ∀ x ∈ e, x.castSucc ∈ e' := by
      rw [underlyingHypergraph_example314G_edgeSet]
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        [exact ⟨{0, 1}, Or.inl rfl, by rintro x (rfl | rfl) <;> simp⟩;
         exact ⟨{0, 2}, Or.inr (Or.inl rfl), by rintro x (rfl | rfl) <;> simp⟩;
         exact ⟨{1, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by rintro x (rfl | rfl) <;> simp⟩;
         exact ⟨{2, 4}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rintro x (rfl | rfl) <;> simp⟩;
         exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rintro x (rfl | rfl) <;> simp⟩]
    obtain ⟨e', he', hsub⟩ := hex; exact ⟨e', he', fun k hik hkj ↦ hsub (p k) (hmem k hik hkj)⟩

/-- For every density `q`, $\mathfrak{H}^q(\mathfrak{E}(\mathrm{example314G}))$ is cylinder homotopy
equivalent to $\mathfrak{H}^q(C_5)$. -/
theorem example314_homotopyEquiv_cycle5 (q : ℕ) :
    (hypergraphPathComplex q (underlyingHypergraph example314G)).HomotopyEquiv
      (hypergraphPathComplex q cycle5Hypergraph) := by
  let P := hypergraphPathComplex q (underlyingHypergraph example314G)
  let Q := hypergraphPathComplex q cycle5Hypergraph
  let rMap : P.Hom Q := hypergraphPathComplexMap q example314RetrHypergraphHom
  let iMap : Q.Hom P := cycle5InclPathHom q
  refine ⟨rMap, iMap, ?_, (PathComplex.CylinderHomotopic.homotopic ?_).symm⟩
  · have hri : rMap.comp iMap = PathComplex.Hom.id Q := by
      ext x; exact congrArg Fin.val (example314RetrVerts_castSucc x)
    exact hri ▸ PathComplex.Homotopic.refl _
  · refine ⟨{ mapVerts := fun vt ↦ if vt.2 = 0 then vt.1 else (example314RetrVerts vt.1).castSucc
              map_paths := ?_ }, PathComplex.Hom.ext rfl, PathComplex.Hom.ext rfl⟩
    intro n r hr; cases n with
    | zero => rw [hypergraphPathComplex_paths_zero]; exact mem_univ _
    | succ m =>
      intro i j hij hlt; rw [PathComplex.mem_cylinder_paths_succ] at hr
      rcases hr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k₀, p, hp, rfl⟩
      · obtain ⟨e, he, hmem⟩ := hp i j hij hlt; exact ⟨e, he, fun k hik hkj ↦ hmem k hik hkj⟩
      · obtain ⟨e, he, hmem⟩ := hp i j hij hlt
        exact ⟨e, he, fun k hik hkj ↦ castSucc_example314RetrVerts_mem_edge he (hmem k hik hkj)⟩
      · let idx : Fin (m + 2) → Fin (m + 1) := fun s ↦
          if hs : s.1 ≤ k₀.1 then ⟨s.1, Nat.lt_of_le_of_lt hs k₀.isLt⟩ else ⟨s.1 - 1, by omega⟩
        have hmono : ∀ {a b : Fin (m + 2)}, a ≤ b → idx a ≤ idx b := by
          intro a b hab; have := Fin.le_def.mp hab
          rw [Fin.le_def]; dsimp [idx]; split_ifs <;> simp <;> omega
        have hdiff : (idx j).1 - (idx i).1 < q := by
          have := Fin.le_def.mp hij; dsimp [idx]; split_ifs <;> simp <;> omega
        obtain ⟨e, he, hmem⟩ := hp (idx i) (idx j) (hmono hij) hdiff
        refine ⟨e, he, fun k hik hkj ↦ ?_⟩
        have hpk : p (idx k) ∈ e := hmem (idx k) (hmono hik) (hmono hkj)
        dsimp only [Function.comp_apply]
        by_cases hk₀ : k.1 ≤ k₀.1
        · rw [prismPath_apply_le k₀ p hk₀]; simpa [idx, hk₀] using hpk
        · rw [prismPath_apply_gt k₀ p (Nat.lt_of_not_le hk₀)]
          exact castSucc_example314RetrVerts_mem_edge he (by simpa [idx, hk₀] using hpk)

/-! ### Alternating chains and $\Omega_*$ calculation on the $5$-cycle `cycle5Hypergraph` -/

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private lemma facePath_lt {V : Type*} {n : ℕ} {s : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.1 < s.1) (p : Fin (n + 2) → V) : facePath s p i = p i.castSucc := by
  rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using h))]
private lemma facePath_ge {V : Type*} {n : ℕ} {s : Fin (n + 2)} {i : Fin (n + 1)}
    (h : s.1 ≤ i.1) (p : Fin (n + 2) → V) : facePath s p i = p i.succ := by
  rw [facePath_apply, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using h))]

private def c5AdjBool (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) || (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3)
private lemma c5AdjBool_symm {u v : Fin 5} (h : c5AdjBool u v = true) :
    c5AdjBool v u = true := by revert u v; decide
private lemma ne_of_c5AdjBool {u v : Fin 5} (h : c5AdjBool u v = true) : u ≠ v := by
  revert u v; decide
private lemma c5_no_triangle : ∀ a b c : Fin 5, c5AdjBool a b = true → c5AdjBool b c = true →
    a ≠ c → c5AdjBool a c = false := by decide
private lemma c5_unique_common_neighbor : ∀ a b b' c : Fin 5, c5AdjBool a b = true →
    c5AdjBool b c = true → a ≠ c → c5AdjBool a b' = true → c5AdjBool b' c = true → b' = b := by
  decide
private lemma c5AdjBool_iff_ne_and_edge {u v : Fin 5} :
    c5AdjBool u v = true ↔
      u ≠ v ∧ ∃ e ∈ cycle5Hypergraph.toHypergraph.edgeSet, u ∈ e ∧ v ∈ e := by
  have hp : (∃ e ∈ cycle5Hypergraph.toHypergraph.edgeSet, u ∈ e ∧ v ∈ e) ↔
      u = v ∨ c5AdjBool u v = true := by
    rw [cycle5Hypergraph_edgeSet]; simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨by rintro ⟨e, rfl | rfl | rfl | rfl | rfl, hu, hv⟩ <;>
                fin_cases u <;> fin_cases v <;> simp_all [c5AdjBool],
      by fin_cases u <;> fin_cases v <;> simp [c5AdjBool]⟩
  rw [hp]; exact ⟨fun h ↦ ⟨ne_of_c5AdjBool h, Or.inr h⟩, fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

private def altPath {V : Type*} (n : ℕ) (a b : V) (i : Fin (n + 1)) : V :=
  if i.1 % 2 = 0 then a else b
private lemma isRegularPath_altPath {V : Type*} (n : ℕ) {a b : V} (hab : a ≠ b) :
    IsRegularPath (altPath n a b) := by
  intro k; dsimp [altPath]; rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
  · simp [hk, show (k.1 + 1) % 2 = 1 by omega, hab]
  · simp [hk, show (k.1 + 1) % 2 = 0 by omega, hab.symm]
private def altRegPath {V : Type*} (n : ℕ) (a b : V) (hab : a ≠ b) : RegPath V n :=
  ⟨altPath n a b, isRegularPath_altPath n hab⟩
private lemma altPath_succ_inj {V : Type*} {m : ℕ} {a₁ b₁ a₂ b₂ : V}
    (h : altPath (m + 1) a₁ b₁ = altPath (m + 1) a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrFun h 0, congrFun h 1⟩
private lemma altPath_mem_cycle5 (q n : ℕ) {a b : Fin 5} (hab : c5AdjBool a b = true) :
    altPath n a b ∈ (hypergraphPathComplex q cycle5Hypergraph).paths n := by
  obtain ⟨_, e, he, ha, hb⟩ := c5AdjBool_iff_ne_and_edge.mp hab
  exact mem_hypergraphPathComplex_of_mem_edge q he fun k ↦ by
    dsimp [altPath]; split_ifs <;> assumption
private lemma facePath_zero_altPath {V : Type*} (m : ℕ) (a b : V) :
    facePath 0 (altPath (m + 2) a b) = altPath (m + 1) b a := by
  ext i; simp only [facePath_apply, Fin.succAbove_zero, altPath, Fin.val_succ]
  rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi
  · simp [hi, show (i.1 + 1) % 2 = 1 by omega]
  · simp [hi, show (i.1 + 1) % 2 = 0 by omega]
private lemma facePath_last_altPath {V : Type*} (m : ℕ) (a b : V) :
    facePath (Fin.last (m + 1)).succ (altPath (m + 2) a b) = altPath (m + 1) a b := by
  ext i; rw [show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl,
    facePath_apply, Fin.succAbove_last]; rfl
private lemma not_isRegularPath_facePath_mid_altPath {V : Type*} (m : ℕ) (a b : V)
    (k : Fin (m + 1)) : ¬ IsRegularPath (facePath k.castSucc.succ (altPath (m + 2) a b)) := by
  intro hreg; refine hreg k ?_; rw [facePath_lt (by simp), facePath_ge (by simp)]
  dsimp [altPath]; simp [Nat.add_mod_right k.1 2]

private lemma regBoundary_altRegPath (R : Type*) [CommRing R] {V : Type*} (m : ℕ)
    {a b : V} (hab : a ≠ b) :
    regBoundary R V (m + 1) (Finsupp.single (altRegPath (m + 2) a b hab) 1) =
      Finsupp.single (altRegPath (m + 1) b a hab.symm) 1 +
        (-1 : R) ^ (m + 2) • Finsupp.single (altRegPath (m + 1) a b hab) 1 := by
  classical
  rw [regBoundary_single]; conv_lhs => dsimp only [altRegPath]
  rw [allBoundary_single_one, map_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : toRegChain R V (m + 1) ((-1 : R) ^ ((0 : Fin (m + 3)) : ℕ) •
      Finsupp.single (facePath 0 (altPath (m + 2) a b)) 1) =
      Finsupp.single (altRegPath (m + 1) b a hab.symm) 1 := by
    rw [Fin.val_zero, pow_zero, one_smul, facePath_zero_altPath, toRegChain_single,
      dite_eq_left (isRegularPath_altPath (m + 1) hab.symm)]; rfl
  have hmid : ∑ k : Fin (m + 1), toRegChain R V (m + 1) ((-1 : R) ^ (k.castSucc.succ : ℕ) •
      Finsupp.single (facePath k.castSucc.succ (altPath (m + 2) a b)) 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, toRegChain_single,
        dite_eq_right (not_isRegularPath_facePath_mid_altPath m a b k), smul_zero]
  have hlast : toRegChain R V (m + 1) ((-1 : R) ^ ((Fin.last (m + 1)).succ : ℕ) •
      Finsupp.single (facePath (Fin.last (m + 1)).succ (altPath (m + 2) a b)) 1) =
      (-1 : R) ^ (m + 2) • Finsupp.single (altRegPath (m + 1) a b hab) 1 := by
    rw [map_smul, facePath_last_altPath, Fin.val_succ, Fin.val_last, toRegChain_single,
      dite_eq_left (isRegularPath_altPath (m + 1) hab)]; rfl
  rw [h0, hmid, hlast, zero_add]

private lemma cycle5_omega_support_alternating {R : Type*} [CommRing R] {m : ℕ}
    {x : RegChain R (Fin 5) (m + 2)}
    (hx : x ∈ omegaSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 2))
    {p : RegPath (Fin 5) (m + 2)} (hp : p ∈ x.support) (r : Fin (m + 1)) :
    p.1 r.castSucc.castSucc = p.1 r.succ.succ := by
  classical
  by_contra hne
  have hp_mem := mem_hypergraphPathComplex_two_succ_iff.mp
    ((mem_allowedRegSubmodule_iff R _ (m + 2) x).mp hx.1 p hp)
  have hadj_step : ∀ t : Fin (m + 2), c5AdjBool (p.1 t.castSucc) (p.1 t.succ) = true :=
    fun t ↦ c5AdjBool_iff_ne_and_edge.mpr ⟨p.2 t, hp_mem t⟩
  let a := p.1 r.castSucc.castSucc; let b := p.1 r.castSucc.succ; let c := p.1 r.succ.succ
  have hab := hadj_step r.castSucc; have hbc := hadj_step r.succ
  have hac_false : c5AdjBool a c = false := c5_no_triangle a b c hab hbc hne
  let q₀ : Fin (m + 2) → Fin 5 := facePath r.castSucc.succ p.1
  have hq₀_r1 : q₀ r.castSucc = a := facePath_lt (by simp) p.1
  have hq₀_r2 : q₀ r.succ = c := facePath_ge (by simp) p.1
  have hq₀_reg : IsRegularPath q₀ := by
    intro t; rcases lt_trichotomy t r with htr | rfl | htr
    · have := Fin.lt_def.mp htr; dsimp only [q₀]
      rw [facePath_lt (by simp; omega), facePath_lt (by simp; omega), Fin.castSucc_succ]
      exact p.2 t.castSucc
    · rw [hq₀_r1, hq₀_r2]; exact hne
    · have := Fin.lt_def.mp htr; dsimp only [q₀]
      rw [facePath_ge (by simp; omega), facePath_ge (by simp; omega), ← Fin.castSucc_succ]
      exact p.2 t.succ
  let q : RegPath (Fin 5) (m + 1) := ⟨q₀, hq₀_reg⟩
  have hq_not_mem : q.1 ∉ (hypergraphPathComplex 2 cycle5Hypergraph).paths (m + 1) := by
    rw [mem_hypergraphPathComplex_two_succ_iff]; intro hmem
    have hadj_ac : c5AdjBool a c = true := by
      rw [← hq₀_r1, ← hq₀_r2, c5AdjBool_iff_ne_and_edge]
      exact ⟨hq₀_r1.symm ▸ hq₀_r2.symm ▸ hne, hmem r⟩
    exact Bool.false_ne_true (hac_false.symm.trans hadj_ac)
  have hbd_zero : regBoundary R (Fin 5) (m + 1) x q = 0 := by
    by_contra hnz; exact hq_not_mem ((mem_allowedRegSubmodule_iff R _ (m + 1) _).mp hx.2 q
      (Finsupp.mem_support_iff.mpr hnz))
  have hunique : ∀ p' ∈ x.support, ∀ s : Fin (m + 3),
      facePath s p'.1 = q₀ → p' = p ∧ s = r.castSucc.succ := by
    intro p' hp' s hs
    have hp'_mem := mem_hypergraphPathComplex_two_succ_iff.mp
      ((mem_allowedRegSubmodule_iff R _ (m + 2) x).mp hx.1 p' hp')
    have hadj' : ∀ t : Fin (m + 2), c5AdjBool (p'.1 t.castSucc) (p'.1 t.succ) = true :=
      fun t ↦ c5AdjBool_iff_ne_and_edge.mpr ⟨p'.2 t, hp'_mem t⟩
    have hs_eq : s = r.castSucc.succ := by
      rcases lt_trichotomy s r.castSucc.succ with hlt_s | heq_s | hgt_s
      · exfalso; have hlt_v : s.1 < r.1 + 1 := by
          have := Fin.lt_def.mp hlt_s; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
        have heq1 : p'.1 r.castSucc.succ = a := by rw [← hq₀_r1, ← hs, facePath_ge (by simp; omega)]
        have heq2 : p'.1 r.succ.succ = c := by rw [← hq₀_r2, ← hs, facePath_ge (by simp; omega)]
        have hstep := hadj' r.succ
        rw [Fin.castSucc_succ, heq1, heq2, hac_false] at hstep; exact Bool.false_ne_true hstep
      · exact heq_s
      · exfalso; have hgt_v : r.1 + 1 < s.1 := by
          have := Fin.lt_def.mp hgt_s; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
        have heq1 : p'.1 r.castSucc.castSucc = a := by
          rw [← hq₀_r1, ← hs, facePath_lt (by simp; omega)]
        have heq2 : p'.1 r.castSucc.succ = c := by
          rw [← hq₀_r2, ← hs, facePath_lt (by simp; omega), Fin.castSucc_succ]
        have hstep := hadj' r.castSucc
        rw [heq1, heq2, hac_false] at hstep; exact Bool.false_ne_true hstep
    subst hs_eq; refine ⟨Subtype.ext (funext fun k ↦ ?_), rfl⟩
    rcases lt_trichotomy k r.castSucc.succ with hkl | rfl | hkg
    · have hkl_v : k.1 < r.1 + 1 := by
        have := Fin.lt_def.mp hkl; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
      let idx : Fin (m + 2) := ⟨k.1, by have := r.isLt; omega⟩
      have hval := congrFun hs idx; rw [facePath_lt (by simp [idx]; omega)] at hval
      dsimp only [q₀] at hval; rwa [facePath_lt (by simp [idx]; omega)] at hval
    · have ha' : p'.1 r.castSucc.castSucc = a := by
        have hval := congrFun hs r.castSucc; rwa [facePath_lt (by simp), hq₀_r1] at hval
      have hc' : p'.1 r.succ.succ = c := by
        have hval := congrFun hs r.succ; rwa [facePath_ge (by simp), hq₀_r2] at hval
      exact c5_unique_common_neighbor a b (p'.1 r.castSucc.succ) c hab hbc hne
        (ha' ▸ hadj' r.castSucc) (hc' ▸ hadj' r.succ)
    · have hkg_v : r.1 + 1 < k.1 := by
        have := Fin.lt_def.mp hkg; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
      let idx : Fin (m + 2) := ⟨k.1 - 1, by have := k.isLt; omega⟩
      have hidx_succ : idx.succ = k := Fin.ext (by simp [idx]; omega)
      have hval := congrFun hs idx; rw [facePath_ge (by simp [idx]; omega), hidx_succ] at hval
      dsimp only [q₀] at hval; rwa [facePath_ge (by simp [idx]; omega), hidx_succ] at hval
  have hbd_eval : regBoundary R (Fin 5) (m + 1) x q =
      (-1 : R) ^ (r.castSucc.succ : ℕ) * x p := by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    rw [finset_sum_finsupp_apply, Finset.sum_eq_single p]
    · rw [regBoundary_single, allBoundary_single, map_sum, finset_sum_finsupp_apply,
        Finset.sum_eq_single r.castSucc.succ]
      · rw [map_smul, toRegChain_single, dite_eq_left hq₀_reg, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro s _ hs_ne; rw [map_smul, toRegChain_single]; split_ifs with hreg_s
        · rw [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
          exact fun hq_eq ↦ hs_ne (hunique p hp s (congrArg Subtype.val hq_eq.symm)).2
        · rw [smul_zero]; rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro p' hp' hp'_ne
      rw [regBoundary_single, allBoundary_single, map_sum, finset_sum_finsupp_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [map_smul, toRegChain_single]; split_ifs with hreg_s
      · rw [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        exact fun hq_eq ↦ hp'_ne (hunique p' hp' s (congrArg Subtype.val hq_eq.symm)).1
      · rw [smul_zero]; rfl
    · intro hp_not; exact absurd hp hp_not
  rw [hbd_eval] at hbd_zero
  have hmul := congrArg (fun z ↦ (-1 : R) ^ (r.castSucc.succ : ℕ) * z) hbd_zero
  rw [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  exact (Finsupp.mem_support_iff.mp hp) hmul

private lemma eq_altPath_of_alternating {m : ℕ} {p : RegPath (Fin 5) (m + 2)}
    (hp2 : p.1 ∈ (hypergraphPathComplex 2 cycle5Hypergraph).paths (m + 2))
    (halt : ∀ r : Fin (m + 1), p.1 r.castSucc.castSucc = p.1 r.succ.succ) :
    c5AdjBool (p.1 0) (p.1 1) = true ∧ p.1 = altPath (m + 2) (p.1 0) (p.1 1) := by
  rw [mem_hypergraphPathComplex_two_succ_iff] at hp2
  refine ⟨c5AdjBool_iff_ne_and_edge.mpr ⟨p.2 0, hp2 0⟩, funext fun ⟨k, hk⟩ ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k'
    · rfl
    · rfl
    · let r : Fin (m + 1) := ⟨k', by omega⟩
      have hstep : p.1 ⟨k' + 2, hk⟩ = p.1 ⟨k', by omega⟩ := (halt r).symm
      rw [hstep, ih k' (by omega) (by omega)]; dsimp [altPath]; simp [Nat.add_mod_right k' 2]

/-- On `cycle5Hypergraph`, $\Omega_n(\mathfrak{H}^3(C_5); R) = \Omega_n(\mathfrak{H}^2(C_5); R)$
in every degree `n : ℕ` over any commutative ring `R`. -/
theorem omegaSubmodule_cycle5_three_eq_two (R : Type*) [CommRing R] (n : ℕ) :
    omegaSubmodule R (hypergraphPathComplex 3 cycle5Hypergraph) n =
      omegaSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) n := by
  have hle_path := hypergraphPathComplex_anti (by decide : 2 ≤ 3) cycle5Hypergraph
  have hle_allowed : ∀ k : ℕ,
      allowedRegSubmodule R (hypergraphPathComplex 3 cycle5Hypergraph) k ≤
        allowedRegSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) k := by
    intro k x hx; rw [mem_allowedRegSubmodule_iff] at hx ⊢
    exact fun p hp ↦ hle_path k p.1 (hx p hp)
  have hsub_allowed : ∀ m : ℕ, ∀ x : RegChain R (Fin 5) (m + 2),
      x ∈ omegaSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 2) →
      x ∈ allowedRegSubmodule R (hypergraphPathComplex 3 cycle5Hypergraph) (m + 2) := by
    intro m x hx; rw [mem_allowedRegSubmodule_iff]; intro p hp
    have hp2 := (mem_allowedRegSubmodule_iff R _ (m + 2) x).mp hx.1 p hp
    obtain ⟨hadj, heq⟩ := eq_altPath_of_alternating hp2 (cycle5_omega_support_alternating hx hp)
    exact heq ▸ altPath_mem_cycle5 3 (m + 2) hadj
  rcases n with _ | _ | m
  · simp only [omegaSubmodule_zero, allowedRegSubmodule_def, hypergraphPathComplex_paths_zero]
  · rw [omegaSubmodule_succ, omegaSubmodule_succ]
    change allowedRegSubmodule R (hypergraphPathComplex 3 cycle5Hypergraph) 1 ⊓ _ =
      allowedRegSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) 1 ⊓ _
    simp only [allowedRegSubmodule_def, hypergraphPathComplex_three_paths_one_eq_two,
      hypergraphPathComplex_paths_zero]
  · refine le_antisymm (fun x hx ↦ ⟨hle_allowed (m + 2) hx.1, hle_allowed (m + 1) hx.2⟩) ?_
    intro x hx; refine ⟨hsub_allowed m x hx, ?_⟩
    cases m with
    | zero =>
      have heq1 : allowedRegSubmodule R (hypergraphPathComplex 3 cycle5Hypergraph) 1 =
          allowedRegSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) 1 := by
        simp only [allowedRegSubmodule_def, hypergraphPathComplex_three_paths_one_eq_two]
      exact heq1 ▸ hx.2
    | succ m' =>
      exact hsub_allowed m' (regBoundary R (Fin 5) (m' + 2) x)
        (regBoundary_mem_omegaSubmodule R _ (m' + 2) hx)

/-- Linear isomorphism $H_n(P_1; R) \simeq_R H_n(P_2; R)$ induced by `P₁ ≤ P₂` when $\Omega_n$ and
$\Omega_{n + 1}$ coincide. -/
noncomputable def pathHomologyIsoOfOmegaEq (R : Type*) [CommRing R] {V : Type*}
    {P₁ P₂ : PathComplex V} (hle : P₁ ≤ P₂) (n : ℕ)
    (h₀ : omegaSubmodule R P₁ n = omegaSubmodule R P₂ n)
    (h₁ : omegaSubmodule R P₁ (n + 1) = omegaSubmodule R P₂ (n + 1)) :
    pathHomology R P₁ n ≃ₗ[R] pathHomology R P₂ n := by
  let ι : P₁.Hom P₂ := PathComplex.Hom.ofLe hle
  let invOmega₀ : omegaSubmodule R P₂ n →ₗ[R] omegaSubmodule R P₁ n :=
    { toFun := fun x ↦ ⟨x.1, h₀.symm ▸ x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invOmega₁ : omegaSubmodule R P₂ (n + 1) →ₗ[R] omegaSubmodule R P₁ (n + 1) :=
    { toFun := fun x ↦ ⟨x.1, h₁.symm ▸ x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invCycles : cyclesSubmodule R P₂ n →ₗ[R] cyclesSubmodule R P₁ n :=
    { toFun := fun z ↦ ⟨invOmega₀ z.1, by
        cases n with
        | zero => exact Submodule.mem_top
        | succ m =>
          have hz : omegaBoundary R P₂ m z.1 = 0 := LinearMap.mem_ker.mp z.2
          have hz' : (omegaBoundary R P₂ m z.1 : RegChain R V m) = 0 := congrArg Subtype.val hz
          rw [cyclesSubmodule_succ, LinearMap.mem_ker]; exact Subtype.ext hz'⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbd : boundariesSubmodule R P₂ n ≤ (boundariesSubmodule R P₁ n).comap invCycles := by
    rintro _ ⟨x, rfl⟩; exact ⟨invOmega₁ x, Subtype.ext (Subtype.ext rfl)⟩
  let invHom : pathHomology R P₂ n →ₗ[R] pathHomology R P₁ n := Submodule.mapQ _ _ invCycles hbd
  refine LinearEquiv.ofLinearMap (pathHomologyMap R ι n) invHom ?_ ?_
  · refine LinearMap.ext fun q ↦ ?_; induction q using Submodule.Quotient.induction_on with
    | H z =>
      simp only [LinearMap.comp_apply, invHom, Submodule.mapQ_apply, pathHomologyMap_mk,
        LinearMap.id_apply]; congr 1; ext; simp [ι, invCycles, invOmega₀]
  · refine LinearMap.ext fun q ↦ ?_; induction q using Submodule.Quotient.induction_on with
    | H z =>
      simp only [LinearMap.comp_apply, pathHomologyMap_mk, invHom, Submodule.mapQ_apply,
        LinearMap.id_apply]; congr 1; ext; simp [ι, invCycles, invOmega₀]

/-- Path-homology isomorphism $H_n(\mathfrak{H}^3(C_5); R) \simeq_R H_n(\mathfrak{H}^2(C_5); R)$
for all degrees `n : ℕ`. -/
noncomputable def pathHomologyIso_cycle5_three_two (R : Type*) [CommRing R] (n : ℕ) :
    pathHomology R (hypergraphPathComplex 3 cycle5Hypergraph) n ≃ₗ[R]
      pathHomology R (hypergraphPathComplex 2 cycle5Hypergraph) n :=
  pathHomologyIsoOfOmegaEq R (hypergraphPathComplex_anti (by decide : 2 ≤ 3) cycle5Hypergraph) n
    (omegaSubmodule_cycle5_three_eq_two R n) (omegaSubmodule_cycle5_three_eq_two R (n + 1))

private abbrev C5DirEdge : Type := { ab : Fin 5 × Fin 5 // c5AdjBool ab.1 ab.2 = true }
private lemma card_c5DirEdge : Fintype.card C5DirEdge = 10 := by decide
private def c5AltEdgePath (m : ℕ) (e : C5DirEdge) : RegPath (Fin 5) (m + 1) :=
  altRegPath (m + 1) e.1.1 e.1.2 (ne_of_c5AdjBool e.2)
private lemma c5AltEdgePath_injective (m : ℕ) : Function.Injective (c5AltEdgePath m) := by
  intro e₁ e₂ h; obtain ⟨h1, h2⟩ := altPath_succ_inj (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext h1 h2)

private noncomputable def altOmegaChain (R : Type*) [CommRing R] (n : ℕ) (e : C5DirEdge) :
    omegaSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) (n + 1) :=
  ⟨Finsupp.single (c5AltEdgePath n e) 1, by
    cases n with
    | zero =>
      refine ⟨single_mem_allowedRegSubmodule R _ (altPath_mem_cycle5 2 1 e.2) 1, ?_⟩
      change regBoundary R (Fin 5) 0 (Finsupp.single (c5AltEdgePath 0 e) 1) ∈
        allowedRegSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) 0
      rw [mem_allowedRegSubmodule_iff]; intro q _; rw [hypergraphPathComplex_paths_zero]
      exact mem_univ _
    | succ m =>
      refine ⟨single_mem_allowedRegSubmodule R _ (altPath_mem_cycle5 2 (m + 2) e.2) 1, ?_⟩
      change regBoundary R (Fin 5) (m + 1) (Finsupp.single (c5AltEdgePath (m + 1) e) 1) ∈
        allowedRegSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)
      dsimp only [c5AltEdgePath]; rw [regBoundary_altRegPath]
      exact add_mem
        (single_mem_allowedRegSubmodule R _
          (altPath_mem_cycle5 2 (m + 1) (c5AdjBool_symm e.2)) 1)
        (Submodule.smul_mem _ _
          (single_mem_allowedRegSubmodule R _ (altPath_mem_cycle5 2 (m + 1) e.2) 1))⟩

private lemma omegaSubmodule_cycle5_succ_eq_supported (R : Type*) [CommRing R] (m : ℕ) :
    omegaSubmodule R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1) =
      Finsupp.supported R R (Set.range (c5AltEdgePath m)) := by
  ext x; rw [Finsupp.mem_supported, Set.subset_def]; constructor
  · intro hx p hp; cases m with
    | zero =>
      have hp2 := mem_hypergraphPathComplex_two_succ_iff.mp
        ((mem_allowedRegSubmodule_iff R _ 1 x).mp hx.1 p hp)
      refine ⟨⟨(p.1 0, p.1 1), c5AdjBool_iff_ne_and_edge.mpr ⟨p.2 0, hp2 0⟩⟩,
        Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)⟩
    | succ m' =>
      have hp2 := (mem_allowedRegSubmodule_iff R _ (m' + 2) x).mp hx.1 p hp
      obtain ⟨hadj, heq⟩ := eq_altPath_of_alternating hp2 (cycle5_omega_support_alternating hx hp)
      exact ⟨⟨(p.1 0, p.1 1), hadj⟩, Subtype.ext heq.symm⟩
  · intro hsupp; classical
    have hx_sum : x = ∑ p ∈ x.support, x p • Finsupp.single p 1 := by
      conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hx_sum]; refine Submodule.sum_mem _ fun p hp ↦ ?_
    obtain ⟨e, rfl⟩ := hsupp p hp
    exact Submodule.smul_mem _ (x (c5AltEdgePath m e)) (altOmegaChain R m e).2

private def c5PosEdge : Fin 5 → C5DirEdge
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(1, 3), by decide⟩
  | 3 => ⟨(2, 4), by decide⟩ | 4 => ⟨(3, 4), by decide⟩

private lemma c5PosEdge_lt (i : Fin 5) : (c5PosEdge i).1.1 < (c5PosEdge i).1.2 := by
  fin_cases i <;> decide
private lemma c5PosEdge_inj {i j : Fin 5} (h1 : (c5PosEdge i).1.1 = (c5PosEdge j).1.1)
    (h2 : (c5PosEdge i).1.2 = (c5PosEdge j).1.2) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [c5PosEdge]

private lemma c5DirEdge_dichotomy (e : C5DirEdge) :
    (∃ i : Fin 5, e = c5PosEdge i) ∨
    (∃ i : Fin 5, e.1 = ((c5PosEdge i).1.2, (c5PosEdge i).1.1)) := by
  rcases e with ⟨⟨u, v⟩, huv⟩; revert huv; fin_cases u <;> fin_cases v <;> intro huv
  all_goals first
    | exact absurd huv (by decide)
    | exact Or.inl ⟨0, rfl⟩ | exact Or.inl ⟨1, rfl⟩ | exact Or.inl ⟨2, rfl⟩
    | exact Or.inl ⟨3, rfl⟩ | exact Or.inl ⟨4, rfl⟩
    | exact Or.inr ⟨0, rfl⟩ | exact Or.inr ⟨1, rfl⟩ | exact Or.inr ⟨2, rfl⟩
    | exact Or.inr ⟨3, rfl⟩ | exact Or.inr ⟨4, rfl⟩

private noncomputable def c5BdGen (R : Type*) [CommRing R] (m : ℕ) (i : Fin 5) :
    LinearMap.range (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)) :=
  ⟨omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)
      (altOmegaChain R (m + 1) (c5PosEdge i)), ⟨altOmegaChain R (m + 1) (c5PosEdge i), rfl⟩⟩
private noncomputable def c5BdToCoord (R : Type*) [CommRing R] (m : ℕ) :
    LinearMap.range (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)) →ₗ[R]
      (Fin 5 → R) where
  toFun y i := y.1.1 (altRegPath (m + 1) (c5PosEdge i).1.2 (c5PosEdge i).1.1
    (ne_of_c5AdjBool (c5PosEdge i).2).symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private noncomputable def c5BdFromCoord (R : Type*) [CommRing R] (m : ℕ) :
    (Fin 5 → R) →ₗ[R]
      LinearMap.range (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)) where
  toFun c := ∑ i : Fin 5, c i • c5BdGen R m i
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_smul r (c i) (c5BdGen R m i)).symm

private lemma c5BdToCoord_fromCoord (R : Type*) [CommRing R] (m : ℕ) (c : Fin 5 → R) :
    c5BdToCoord R m (c5BdFromCoord R m c) = c := by
  ext i₀
  have hcoe : (c5BdFromCoord R m c).1.1 = ∑ i : Fin 5, c i • (c5BdGen R m i).1.1 := by
    change ((∑ i : Fin 5, c i • c5BdGen R m i : LinearMap.range _).1 : omegaSubmodule _ _ _).1 = _
    rw [Submodule.coe_sum, Submodule.coe_sum]; rfl
  change (c5BdFromCoord R m c).1.1
    (altRegPath (m + 1) (c5PosEdge i₀).1.2 (c5PosEdge i₀).1.1 _) = c i₀
  rw [hcoe, finset_sum_finsupp_apply, Finset.sum_eq_single i₀]
  · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, c5BdGen, coe_omegaBoundary,
      altOmegaChain, c5AltEdgePath, regBoundary_altRegPath, Finsupp.add_apply]
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
    · simp
    · exact fun heq ↦ absurd (altPath_succ_inj (congrArg Subtype.val heq)).1
        (ne_of_gt (c5PosEdge_lt i₀))
  · intro i _ hi
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, c5BdGen, coe_omegaBoundary,
      altOmegaChain, c5AltEdgePath, regBoundary_altRegPath, Finsupp.add_apply]
    rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
    · simp
    · intro heq; obtain ⟨h1, h2⟩ := altPath_succ_inj (congrArg Subtype.val heq)
      have := c5PosEdge_lt i; have := c5PosEdge_lt i₀; omega
    · intro heq; obtain ⟨h1, h2⟩ := altPath_succ_inj (congrArg Subtype.val heq)
      exact hi (c5PosEdge_inj h2.symm h1.symm)
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private noncomputable def cycle5BoundaryRangeEquiv (R : Type*) [CommRing R] (m : ℕ) :
    LinearMap.range (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)) ≃ₗ[R]
      (Fin 5 → R) := by
  have hedge_in_range : ∀ e : C5DirEdge, LinearMap.rangeRestrict
      (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1))
      (altOmegaChain R (m + 1) e) ∈ LinearMap.range (c5BdFromCoord R m) := by
    intro e; rcases c5DirEdge_dichotomy e with ⟨i, rfl⟩ | ⟨i, hswap⟩
    · refine ⟨fun j : Fin 5 ↦ if j = i then (1 : R) else 0, ?_⟩
      change ∑ j : Fin 5, (if j = i then (1 : R) else 0) • c5BdGen R m j = c5BdGen R m i
      rw [Finset.sum_eq_single i] <;>
        [simp; (intro j _ hj; simp [hj]); exact fun h ↦ absurd (Finset.mem_univ _) h]
    · refine ⟨fun j : Fin 5 ↦ if j = i then (-1 : R) ^ (m + 2) else 0, ?_⟩
      change ∑ j : Fin 5, (if j = i then (-1 : R) ^ (m + 2) else 0) • c5BdGen R m j = _
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; apply Subtype.ext; apply Subtype.ext
        have he1 := congrArg Prod.fst hswap; have he2 := congrArg Prod.snd hswap
        change (-1 : R) ^ (m + 2) • regBoundary R (Fin 5) (m + 1)
            (Finsupp.single (altRegPath (m + 2) (c5PosEdge i).1.1 (c5PosEdge i).1.2
              (ne_of_c5AdjBool (c5PosEdge i).2)) 1) =
          regBoundary R (Fin 5) (m + 1)
            (Finsupp.single (altRegPath (m + 2) e.1.1 e.1.2 (ne_of_c5AdjBool e.2)) 1)
        rw [regBoundary_altRegPath, regBoundary_altRegPath, smul_add, smul_smul,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
          show altRegPath (m + 1) (c5PosEdge i).1.2 (c5PosEdge i).1.1
              (ne_of_c5AdjBool (c5PosEdge i).2).symm =
              altRegPath (m + 1) e.1.1 e.1.2 (ne_of_c5AdjBool e.2) by
            ext k; simp [altRegPath, he1, he2],
          show altRegPath (m + 1) (c5PosEdge i).1.1 (c5PosEdge i).1.2
              (ne_of_c5AdjBool (c5PosEdge i).2) =
              altRegPath (m + 1) e.1.2 e.1.1 (ne_of_c5AdjBool e.2).symm by
            ext k; simp [altRegPath, he1, he2]]; abel
      · intro j _ hj; simp [hj]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hsurj : ∀ y : LinearMap.range
      (omegaBoundary R (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)),
      y ∈ LinearMap.range (c5BdFromCoord R m) := by
    rintro ⟨_, ⟨x, rfl⟩⟩; classical
    have hsupp : (x.1.support : Set (RegPath (Fin 5) (m + 2))) ⊆
        Set.range (c5AltEdgePath (m + 1)) := by
      rw [← Finsupp.mem_supported (R := R), ← omegaSubmodule_cycle5_succ_eq_supported]; exact x.2
    have hx_eq : x = ∑ p ∈ x.1.support.attach,
        (x.1 p.1) • altOmegaChain R (m + 1) (hsupp p.2).choose := by
      apply Subtype.ext; conv_lhs => rw [← Finsupp.sum_single x.1, Finsupp.sum]
      rw [Submodule.coe_sum, ← Finset.sum_attach x.1.support]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Submodule.coe_smul]
      change Finsupp.single p.1 (x.1 p.1) =
        x.1 p.1 • Finsupp.single (c5AltEdgePath (m + 1) (hsupp p.2).choose) 1
      rw [(hsupp p.2).choose_spec, Finsupp.smul_single, smul_eq_mul, mul_one]
    change LinearMap.rangeRestrict _ x ∈ LinearMap.range (c5BdFromCoord R m)
    rw [hx_eq, map_sum]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (hedge_in_range _)
  exact LinearEquiv.ofLinearMap (c5BdToCoord R m) (c5BdFromCoord R m)
    (LinearMap.ext (c5BdToCoord_fromCoord R m))
    (LinearMap.ext fun y ↦ by obtain ⟨c, rfl⟩ := hsurj y; rw [LinearMap.comp_apply,
      c5BdToCoord_fromCoord]; rfl)

/-- Degree-$0$ homology of $\mathfrak{H}^2(C_5)$ over $\mathbb{R}$ has dimension $1$. -/
theorem finrank_pathHomology_cycle5_two_zero :
    Module.finrank ℝ (pathHomology ℝ (hypergraphPathComplex 2 cycle5Hypergraph) 0) = 1 := by
  refine finrank_pathHomology_zero_eq_one_of_connected (hypergraphPathComplex 2 cycle5Hypergraph)
    (hypergraphPathComplex_paths_zero 2 cycle5Hypergraph) fun u v ↦ ?_
  let step (a b : Fin 5) (hab : c5AdjBool a b = true) :
      Relation.ReflTransGen (Relation.SymmGen fun x y : Fin 5 ↦
        x ≠ y ∧ ![x, y] ∈ (hypergraphPathComplex 2 cycle5Hypergraph).paths 1) a b :=
    Relation.ReflTransGen.single (.inl ⟨ne_of_c5AdjBool hab,
      (show ![a, b] = altPath 1 a b by ext i; fin_cases i <;> rfl) ▸ altPath_mem_cycle5 2 1 hab⟩)
  have h0 : ∀ w : Fin 5, Relation.ReflTransGen (Relation.SymmGen fun x y : Fin 5 ↦
      x ≠ y ∧ ![x, y] ∈ (hypergraphPathComplex 2 cycle5Hypergraph).paths 1) 0 w := by
    intro w; fin_cases w <;>
      [exact .refl; exact step 0 1 (by decide); exact step 0 2 (by decide);
       exact (step 0 1 (by decide)).trans (step 1 3 (by decide));
       exact (step 0 2 (by decide)).trans (step 2 4 (by decide))]
  have hu0 : Relation.ReflTransGen (Relation.SymmGen fun x y : Fin 5 ↦
      x ≠ y ∧ ![x, y] ∈ (hypergraphPathComplex 2 cycle5Hypergraph).paths 1) u 0 := by
    induction h0 u with
    | refl => exact .refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head hxy.symm ih
  exact hu0.trans (h0 v)

private lemma finrank_omega_cycle5_zero :
    Module.finrank ℝ (omegaSubmodule ℝ (hypergraphPathComplex 2 cycle5Hypergraph) 0) = 5 := by
  rw [omegaSubmodule_zero, finrank_allowedRegSubmodule, show { p : RegPath (Fin 5) 0 |
      p.1 ∈ (hypergraphPathComplex 2 cycle5Hypergraph).paths 0 } = Set.univ by ext p; simp,
    Set.ncard_univ]
  have e : RegPath (Fin 5) 0 ≃ Fin 5 :=
    { toFun := fun p ↦ p.1 0, invFun := fun v ↦ ⟨fun _ ↦ v, isRegularPath_zero _⟩
      left_inv := fun p ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
private lemma finrank_omega_cycle5_succ (m : ℕ) :
    Module.finrank ℝ (omegaSubmodule ℝ (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)) = 10 :=
  by
  classical
  let s : Set (RegPath (Fin 5) (m + 1)) := Set.range (c5AltEdgePath m)
  rw [omegaSubmodule_cycle5_succ_eq_supported ℝ m,
    (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) s).finrank_eq, Module.finrank_finsupp_self,
    ← Fintype.card_congr (Equiv.ofInjective (c5AltEdgePath m) (c5AltEdgePath_injective m)),
    card_c5DirEdge]
private lemma finrank_range_omegaBoundary_cycle5_succ (m : ℕ) :
    Module.finrank ℝ
      (LinearMap.range (omegaBoundary ℝ (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1))) = 5 :=
  by rw [(cycle5BoundaryRangeEquiv ℝ m).finrank_eq, Module.finrank_fintype_fun_eq_card,
       Fintype.card_fin]

/-- Degree-$1$ homology of $\mathfrak{H}^2(C_5)$ over $\mathbb{R}$ has dimension $1$. -/
theorem finrank_pathHomology_cycle5_two_one :
    Module.finrank ℝ (pathHomology ℝ (hypergraphPathComplex 2 cycle5Hypergraph) 1) = 1 := by
  have h0 := finrank_pathHomology_zero (K := ℝ) (hypergraphPathComplex 2 cycle5Hypergraph)
  have h1 := finrank_pathHomology_succ (K := ℝ) (hypergraphPathComplex 2 cycle5Hypergraph) 0
  rw [finrank_pathHomology_cycle5_two_zero, finrank_omega_cycle5_zero] at h0
  rw [finrank_range_omegaBoundary_cycle5_succ 0, finrank_omega_cycle5_succ 0] at h1; linarith

/-- Higher homology $H_{m + 2}(\mathfrak{H}^2(C_5); \mathbb{R})$ vanishes for all `m : ℕ`. -/
theorem finrank_pathHomology_cycle5_two_add_two (m : ℕ) :
    Module.finrank ℝ (pathHomology ℝ (hypergraphPathComplex 2 cycle5Hypergraph) (m + 2)) = 0 := by
  have hm := finrank_pathHomology_succ (K := ℝ) (hypergraphPathComplex 2 cycle5Hypergraph) (m + 1)
  rw [finrank_range_omegaBoundary_cycle5_succ (m + 1), finrank_range_omegaBoundary_cycle5_succ m,
    finrank_omega_cycle5_succ (m + 1)] at hm; linarith

/-- At density `q = 2`, $H_0^{\mathbf{e}(2)}(\mathrm{example314G}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem example314_e2_zero : Nonempty (nonDirectedPathHomology ℝ 2 example314G 0 ≃ₗ[ℝ] ℝ) := by
  have e := pathHomologyIso_of_homotopyEquiv ℝ (example314_homotopyEquiv_cycle5 2) 0
  obtain ⟨eC⟩ := pathHomology_equiv_self_of_finrank_eq_one _ 0 finrank_pathHomology_cycle5_two_zero
  exact ⟨e.trans eC⟩

/-- At density `q = 2`, $H_1^{\mathbf{e}(2)}(\mathrm{example314G}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem example314_e2_one : Nonempty (nonDirectedPathHomology ℝ 2 example314G 1 ≃ₗ[ℝ] ℝ) := by
  have e := pathHomologyIso_of_homotopyEquiv ℝ (example314_homotopyEquiv_cycle5 2) 1
  obtain ⟨eC⟩ := pathHomology_equiv_self_of_finrank_eq_one _ 1 finrank_pathHomology_cycle5_two_one
  exact ⟨e.trans eC⟩

/-- At density `q = 2`, $H_i^{\mathbf{e}(2)}(\mathrm{example314G}; \mathbb{R}) = 0$ for `i ≥ 2`. -/
theorem example314_e2_ge_two {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (nonDirectedPathHomology ℝ 2 example314G i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have e := pathHomologyIso_of_homotopyEquiv ℝ (example314_homotopyEquiv_cycle5 2) (m + 2)
  have := subsingleton_pathHomology_of_finrank_eq_zero _ (m + 2)
    (finrank_pathHomology_cycle5_two_add_two m)
  exact e.toEquiv.subsingleton

/-- Isomorphism $H_n^{\mathbf{e}(3)}(\mathrm{example314G}; R) \simeq_R
H_n^{\mathbf{e}(2)}(\mathrm{example314G}; R)$ in every degree `n : ℕ`. -/
noncomputable def example314_e3_iso_e2 (R : Type*) [CommRing R] (n : ℕ) :
    nonDirectedPathHomology R 3 example314G n ≃ₗ[R] nonDirectedPathHomology R 2 example314G n :=
  ((pathHomologyIso_of_homotopyEquiv R (example314_homotopyEquiv_cycle5 3) n).trans
    (pathHomologyIso_cycle5_three_two R n)).trans
    (pathHomologyIso_of_homotopyEquiv R (example314_homotopyEquiv_cycle5 2) n).symm

/-- At density `q = 3`, $H_0^{\mathbf{e}(3)}(\mathrm{example314G}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem example314_e3_zero : Nonempty (nonDirectedPathHomology ℝ 3 example314G 0 ≃ₗ[ℝ] ℝ) :=
  example314_e2_zero.map (example314_e3_iso_e2 ℝ 0).trans

/-- At density `q = 3`, $H_1^{\mathbf{e}(3)}(\mathrm{example314G}; \mathbb{R}) \cong \mathbb{R}$. -/
theorem example314_e3_one : Nonempty (nonDirectedPathHomology ℝ 3 example314G 1 ≃ₗ[ℝ] ℝ) :=
  example314_e2_one.map (example314_e3_iso_e2 ℝ 1).trans

/-- At density `q = 3`, $H_i^{\mathbf{e}(3)}(\mathrm{example314G}; \mathbb{R}) = 0$ for `i ≥ 2`. -/
theorem example314_e3_ge_two {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (nonDirectedPathHomology ℝ 3 example314G i) := by
  have := example314_e2_ge_two hi; exact (example314_e3_iso_e2 ℝ i).toEquiv.subsingleton

/-- On `example314G` itself, $\Omega_2^{\mathbf{e}(3)}(G) \ne \Omega_2^{\mathbf{e}(2)}(G)$,
witnessed by the diamond chain $e_{134} - e_{154}$. -/
theorem example314_omegaTwo_e3_ne_e2 :
    omegaSubmodule ℝ (hypergraphPathComplex 3 (underlyingHypergraph example314G)) 2 ≠
      omegaSubmodule ℝ (hypergraphPathComplex 2 (underlyingHypergraph example314G)) 2 := by
  intro heq
  let p₁ : RegPath (Fin 6) 2 := ⟨![1, 3, 4], by intro k; fin_cases k <;> decide⟩
  let p₂ : RegPath (Fin 6) 2 := ⟨![1, 5, 4], by intro k; fin_cases k <;> decide⟩
  let c : RegChain ℝ (Fin 6) 2 := Finsupp.single p₁ 1 - Finsupp.single p₂ 1
  have hp1_mem2 : p₁.1 ∈ (hypergraphPathComplex 2 (underlyingHypergraph example314G)).paths 2 := by
    rw [mem_hypergraphPathComplex_two_succ_iff]; intro r
    rw [underlyingHypergraph_example314G_edgeSet]; fin_cases r <;>
      [exact ⟨{1, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by simp [p₁]⟩;
       exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp [p₁]⟩]
  have hp2_mem2 : p₂.1 ∈ (hypergraphPathComplex 2 (underlyingHypergraph example314G)).paths 2 := by
    rw [mem_hypergraphPathComplex_two_succ_iff]; intro r
    rw [underlyingHypergraph_example314G_edgeSet]; fin_cases r <;>
      [exact ⟨{1, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by simp [p₂]⟩;
       exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp [p₂]⟩]
  have hc_mem2 : c ∈ omegaSubmodule ℝ
      (hypergraphPathComplex 2 (underlyingHypergraph example314G)) 2 := by
    refine ⟨sub_mem (single_mem_allowedRegSubmodule ℝ _ hp1_mem2 1)
      (single_mem_allowedRegSubmodule ℝ _ hp2_mem2 1), ?_⟩
    change regBoundary ℝ (Fin 6) 1 c ∈
      allowedRegSubmodule ℝ (hypergraphPathComplex 2 (underlyingHypergraph example314G)) 1
    have hbd : regBoundary ℝ (Fin 6) 1 c =
        toRegChain ℝ (Fin 6) 1 (Finsupp.single ![3, 4] 1) +
        toRegChain ℝ (Fin 6) 1 (Finsupp.single ![1, 3] 1) -
        toRegChain ℝ (Fin 6) 1 (Finsupp.single ![5, 4] 1) -
        toRegChain ℝ (Fin 6) 1 (Finsupp.single ![1, 5] 1) := by
      dsimp only [c]; rw [map_sub, regBoundary_single, regBoundary_single,
        allBoundary_single_one, allBoundary_single_one, Fin.sum_univ_three, Fin.sum_univ_three,
        show facePath 0 p₁.1 = ![3, 4] by ext i; fin_cases i <;> rfl,
        show facePath 1 p₁.1 = ![1, 4] by ext i; fin_cases i <;> rfl,
        show facePath 2 p₁.1 = ![1, 3] by ext i; fin_cases i <;> rfl,
        show facePath 0 p₂.1 = ![5, 4] by ext i; fin_cases i <;> rfl,
        show facePath 1 p₂.1 = ![1, 4] by ext i; fin_cases i <;> rfl,
        show facePath 2 p₂.1 = ![1, 5] by ext i; fin_cases i <;> rfl]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, Fin.val_two, neg_one_sq,
        neg_one_smul, map_add, map_neg]; abel
    rw [hbd]
    have hmem_face : ∀ (q : Fin 2 → Fin 6) (hreg : IsRegularPath q),
        (∃ e ∈ (underlyingHypergraph example314G).toHypergraph.edgeSet, q 0 ∈ e ∧ q 1 ∈ e) →
        toRegChain ℝ (Fin 6) 1 (Finsupp.single q 1) ∈
          allowedRegSubmodule ℝ (hypergraphPathComplex 2 (underlyingHypergraph example314G)) 1 := by
      intro q hreg hedge; classical
      rw [toRegChain_single, dite_eq_left hreg]; refine single_mem_allowedRegSubmodule ℝ _ ?_ 1
      rw [mem_hypergraphPathComplex_two_succ_iff]; intro r; fin_cases r; exact hedge
    refine sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_ <;>
      refine hmem_face _ (by intro k; fin_cases k; decide) ?_ <;>
      rw [underlyingHypergraph_example314G_edgeSet] <;>
      [exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩;
       exact ⟨{1, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩;
       exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩;
       exact ⟨{1, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩]
  rw [← heq] at hc_mem2
  have hp1_supp : p₁ ∈ c.support := by
    rw [Finsupp.mem_support_iff]; simp only [c, Finsupp.sub_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne] <;> [norm_num;
      (intro h; have h1 := congrFun (congrArg Subtype.val h) 1; simp [p₁, p₂] at h1)]
  obtain ⟨e, he, h0, h1, h2⟩ := (mem_hypergraphPathComplex_three_add_two_iff.mp
    ((mem_allowedRegSubmodule_iff ℝ _ 2 c).mp hc_mem2.1 p₁ hp1_supp)) 0
  rw [underlyingHypergraph_example314G_edgeSet] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [p₁] at h0 h1 h2

/-! ## 4. Comparison of Box and Dörfler–Waller Products -/

/-- Explicit decomposition $E_0' \cup E_1' \cup E_{01}'$ of the hyperedges of
$\mathfrak{E}(G \mathbin{\square} I_1)$. -/
theorem mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff {V : Type*}
    {G : DirHypergraph V} {S : Set (V × Fin 2)} :
    S ∈ (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true))).toHypergraph.edgeSet ↔
      (∃ e ∈ G.arrows, S = (e.1 ∪ e.2) ×ˢ ({0} : Set (Fin 2))) ∨
      (∃ e ∈ G.arrows, S = (e.1 ∪ e.2) ×ˢ ({1} : Set (Fin 2))) ∨
      (∃ A ∈ G.endpointSets, S = A ×ˢ ({0, 1} : Set (Fin 2))) := by
  rw [mem_underlyingHypergraph_edgeSet_iff]
  have hpr : ∀ (C D : Set V) (t : Fin 2),
      C ×ˢ ({t} : Set (Fin 2)) ∪ D ×ˢ ({t} : Set (Fin 2)) = (C ∪ D) ×ˢ ({t} : Set (Fin 2)) := by
    intro C D t; ext ⟨v, s⟩; simp
  have hpl : ∀ A : Set V,
      A ×ˢ ({0} : Set (Fin 2)) ∪ A ×ˢ ({1} : Set (Fin 2)) = A ×ˢ ({0, 1} : Set (Fin 2)) := by
    intro A; ext ⟨v, s⟩; simp [and_or_left]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩; rw [mem_boxProd_lineDirHypergraphOne_true_arrows_iff] at hp
    rcases hp with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨A, hA, rfl⟩
    · exact Or.inl ⟨e, he, hpr e.1 e.2 0⟩
    · exact Or.inr (Or.inl ⟨e, he, hpr e.1 e.2 1⟩)
    · exact Or.inr (Or.inr ⟨A, hA, hpl A⟩)
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨A, hA, rfl⟩)
    · exact ⟨(e.1 ×ˢ {0}, e.2 ×ˢ {0}),
        mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inl ⟨e, he, rfl⟩),
        (hpr e.1 e.2 0).symm⟩
    · exact ⟨(e.1 ×ˢ {1}, e.2 ×ˢ {1}),
        mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)),
        (hpr e.1 e.2 1).symm⟩
    · exact ⟨(A ×ˢ {0}, A ×ˢ {1}),
        mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inr ⟨A, hA, rfl⟩)),
        (hpl A).symm⟩

/-- Every hyperedge of $\mathfrak{E}(G \mathbin{\square} I_1)$ is a subset of some hyperedge of the
Dörfler–Waller product $\mathfrak{E}(G) \times I$. -/
theorem exists_dorflerWaller_superset_of_mem_boxProd_edgeSet {V : Type*}
    {G : DirHypergraph V} {S : Set (V × Fin 2)}
    (hS : S ∈ (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true))).toHypergraph.edgeSet) :
    ∃ T ∈ (dorflerWallerProd (underlyingHypergraph G) intervalHypergraph).toHypergraph.edgeSet,
      S ⊆ T := by
  rw [mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff] at hS
  have hmem_dw : ∀ {e : Set V × Set V}, e ∈ G.arrows → ∀ {J : Set (Fin 2)},
      J ∈ intervalHypergraph.toHypergraph.edgeSet → (e.1 ∪ e.2) ×ˢ J ∈
        (dorflerWallerProd (underlyingHypergraph G) intervalHypergraph).toHypergraph.edgeSet := by
    intro e he J hJ
    rw [mem_dorflerWallerProd_edgeSet, fst_image_prod _ (intervalHypergraph.edge_nonempty J hJ),
      snd_image_prod ((G.orig_nonempty e he).mono subset_union_left) _]; exact ⟨⟨e, he, rfl⟩, hJ⟩
  rcases hS with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨A, ⟨B, hAB⟩ | ⟨B, hBA⟩, rfl⟩
  · exact ⟨(e.1 ∪ e.2) ×ˢ {0}, hmem_dw he (by simp), Subset.rfl⟩
  · exact ⟨(e.1 ∪ e.2) ×ˢ {1}, hmem_dw he (by simp), Subset.rfl⟩
  · exact ⟨(A ∪ B) ×ˢ {0, 1}, hmem_dw hAB (by simp), prod_mono subset_union_left Subset.rfl⟩
  · exact ⟨(B ∪ A) ×ˢ {0, 1}, hmem_dw hBA (by simp), prod_mono subset_union_right Subset.rfl⟩

/-- Natural inclusion $\mathfrak{H}^q[\mathfrak{E}(G \mathbin{\square} I_1)] \le
\mathfrak{H}^q[\mathfrak{E}(G) \times I]$ for every directed hypergraph `G` and `q : ℕ`. -/
theorem hypergraphPathComplex_boxProd_le_dorflerWallerProd (q : ℕ) {V : Type*}
    (G : DirHypergraph V) :
    hypergraphPathComplex q (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true))) ≤
      hypergraphPathComplex q (dorflerWallerProd (underlyingHypergraph G) intervalHypergraph) :=
  hypergraphPathComplex_mono_of_refines q
    fun _ hS ↦ exists_dorflerWaller_superset_of_mem_boxProd_edgeSet hS

/-- Canonical inclusion morphism $\mathfrak{H}^q[\mathfrak{E}(G \mathbin{\square} I_1)] \to
\mathfrak{H}^q[\mathfrak{E}(G) \times I]$. -/
def boxProdToDorflerWallerPathHom (q : ℕ) {V : Type*} (G : DirHypergraph V) :
    (hypergraphPathComplex q (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true)))).Hom
      (hypergraphPathComplex q (dorflerWallerProd (underlyingHypergraph G) intervalHypergraph)) :=
  PathComplex.Hom.ofLe (hypergraphPathComplex_boxProd_le_dorflerWallerProd q G)

/-- Single-arrow directed hypergraph $\{0\} \to \{1\}$ on `Fin 2`. -/
def prop315CounterexampleG : DirHypergraph (Fin 2) where
  arrows := {({0}, {1})}
  orig_nonempty := by rintro _ rfl; exact singleton_nonempty 0
  end_nonempty := by rintro _ rfl; exact singleton_nonempty 1
  disjoint_orig_end := by rintro _ rfl; simp
  iUnion_arrows_eq_univ := fun v ↦ ⟨({0}, {1}), rfl, by fin_cases v <;> simp⟩

/-- For every `q ≥ 2`, $\mathfrak{H}^q[\mathfrak{E}(G \mathbin{\square} I_1)] <
\mathfrak{H}^q[\mathfrak{E}(G) \times I]$ on `prop315CounterexampleG`, witnessed by
`![(0, 0), (1, 1)]`. -/
theorem hypergraphPathComplex_boxProd_lt_dorflerWallerProd_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    hypergraphPathComplex q
        (underlyingHypergraph (prop315CounterexampleG.boxProd (lineDirHypergraphOne true))) <
      hypergraphPathComplex q
        (dorflerWallerProd (underlyingHypergraph prop315CounterexampleG) intervalHypergraph) := by
  refine lt_of_le_of_ne (hypergraphPathComplex_boxProd_le_dorflerWallerProd q _) fun heq ↦ ?_
  have hmem_dw : (![(0, 0), (1, 1)] : Fin 2 → Fin 2 × Fin 2) ∈
      (hypergraphPathComplex q
        (dorflerWallerProd (underlyingHypergraph prop315CounterexampleG) intervalHypergraph)).paths
        1 :=
    mem_hypergraphPathComplex_of_mem_edge q (e := ({0, 1} : Set (Fin 2)) ×ˢ {0, 1})
      (by rw [mem_dorflerWallerProd_edgeSet, fst_image_prod _ ⟨0, by simp⟩,
            snd_image_prod ⟨0, by simp⟩ _]
          exact ⟨⟨({0}, {1}), rfl, by ext x; simp; tauto⟩, by simp⟩)
      (fun k ↦ by fin_cases k <;> simp)
  rw [← heq, mem_hypergraphPathComplex_iff] at hmem_dw
  obtain ⟨S, hS, h01⟩ := hmem_dw 0 1 (by decide) (by simp; omega)
  have h00 := h01 0 le_rfl (by decide); have h11 := h01 1 (by decide) le_rfl
  rw [mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff] at hS
  rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨A, hA, rfl⟩
  · simp at h11
  · simp at h00
  · simp only [DirHypergraph.mem_endpointSets_iff, prop315CounterexampleG,
      mem_singleton_iff, Prod.mk.injEq] at hA
    rcases hA with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ <;> [simp at h11; simp at h00]

/-- Specialization of strictness at `q = 2` on `prop315CounterexampleG`. -/
theorem hypergraphPathComplex_two_boxProd_lt_dorflerWallerProd :
    hypergraphPathComplex 2
        (underlyingHypergraph (prop315CounterexampleG.boxProd (lineDirHypergraphOne true))) <
      hypergraphPathComplex 2
        (dorflerWallerProd (underlyingHypergraph prop315CounterexampleG) intervalHypergraph) :=
  hypergraphPathComplex_boxProd_lt_dorflerWallerProd_of_two_le le_rfl

/-- Witness that the hyperedge set of $\mathfrak{E}(G \mathbin{\square} I_1)$ is not a subset of
the hyperedge set of $\mathfrak{E}(G) \times I$ on `prop315CounterexampleG`, via `{0} ×ˢ {0, 1}`. -/
theorem not_edgeSet_boxProd_subset_dorflerWallerProd :
    ¬ (underlyingHypergraph
        (prop315CounterexampleG.boxProd (lineDirHypergraphOne true))).toHypergraph.edgeSet ⊆
      (dorflerWallerProd
        (underlyingHypergraph prop315CounterexampleG) intervalHypergraph).toHypergraph.edgeSet := by
  intro hsub
  have hS_dw := hsub (a := ({0} : Set (Fin 2)) ×ˢ ({0, 1} : Set (Fin 2))) (by
    rw [mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff]
    exact Or.inr (Or.inr ⟨{0}, Or.inl ⟨{1}, rfl⟩, rfl⟩))
  rw [mem_dorflerWallerProd_edgeSet, fst_image_prod _ ⟨0, by simp⟩,
    mem_underlyingHypergraph_edgeSet_iff] at hS_dw
  obtain ⟨⟨e, he, heq⟩, _⟩ := hS_dw
  have he_eq : e = ({0}, {1}) := he; subst he_eq
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := by rw [heq]; exact Or.inr (mem_singleton 1)
  simp at h1

/-! ## 5. Cylinder Inclusion and Homotopy Invariance of $H_*^{\mathbf{e}(2)}(G; R)$ -/

/-- For every directed hypergraph `G`, $[\mathfrak{H}^2(\mathfrak{E}(G))]^{\uparrow} \le
\mathfrak{H}^2(\mathfrak{E}(G \mathbin{\square} I_1))$. -/
theorem cylinder_le_nonDirectedTwoBoxProd {V : Type*} (G : DirHypergraph V) :
    (hypergraphPathComplex 2 (underlyingHypergraph G)).cylinder ≤
      hypergraphPathComplex 2 (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true))) := by
  intro n q hq; cases n with
  | zero => rw [hypergraphPathComplex_paths_zero]; exact mem_univ _
  | succ m =>
    rw [mem_hypergraphPathComplex_two_succ_iff, PathComplex.mem_cylinder_paths_succ] at *
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
    · intro r; obtain ⟨_, ⟨e, he, rfl⟩, h1, h2⟩ := mem_hypergraphPathComplex_two_succ_iff.mp hp r
      exact ⟨(e.1 ∪ e.2) ×ˢ {0},
        mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff.mpr (Or.inl ⟨e, he, rfl⟩),
        ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    · intro r; obtain ⟨_, ⟨e, he, rfl⟩, h1, h2⟩ := mem_hypergraphPathComplex_two_succ_iff.mp hp r
      exact ⟨(e.1 ∪ e.2) ×ˢ {1},
        mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff.mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)),
        ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    · intro r; by_cases hr_lt : r.1 < k.1
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by have := k.isLt; omega : 0 < m)
        let r' : Fin (m' + 1) := ⟨r.1, by have := k.isLt; omega⟩
        obtain ⟨_, ⟨e, he, rfl⟩, h1, h2⟩ := mem_hypergraphPathComplex_two_succ_iff.mp hp r'
        rw [prismPath_apply_le _ _ (by simp [hr_lt.le]),
          prismPath_apply_le _ _ (by simp [Nat.succ_le_of_lt hr_lt])]
        exact ⟨(e.1 ∪ e.2) ×ˢ {0},
          mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff.mpr (Or.inl ⟨e, he, rfl⟩),
          ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
      · by_cases hr_eq : r.1 = k.1
        · have hrk : r = k := Fin.ext hr_eq; subst hrk
          rw [prismPath_apply_le _ _ (by simp), prismPath_apply_gt _ _ (by simp)]
          obtain ⟨A, hA, hv⟩ := G.exists_mem_endpointSets (p r)
          exact ⟨A ×ˢ {0, 1}, mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff.mpr
            (Or.inr (Or.inr ⟨A, hA, rfl⟩)), by simpa using hv, by simpa using hv⟩
        · have hr_gt : k.1 < r.1 := by omega
          obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by have := r.isLt; omega : 0 < m)
          let r' : Fin (m' + 1) := ⟨r.1 - 1, by have := r.isLt; omega⟩
          obtain ⟨_, ⟨e, he, rfl⟩, h1, h2⟩ := mem_hypergraphPathComplex_two_succ_iff.mp hp r'
          rw [prismPath_apply_gt _ _ (by simp [Fin.val_castSucc, hr_gt]),
            prismPath_apply_gt _ _ (by simp [Fin.val_succ]; omega),
            show (⟨r.castSucc.1 - 1, by have := r.isLt; simp; omega⟩ : Fin (m' + 2)) =
              r'.castSucc from Fin.ext (by simp [r']),
            show (⟨r.succ.1 - 1, by simp⟩ : Fin (m' + 2)) = r'.succ from
              Fin.ext (by simp [r']; omega)]
          exact ⟨(e.1 ∪ e.2) ×ˢ {1},
            mem_underlyingHypergraph_boxProd_lineOne_edgeSet_iff.mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)),
            ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩

/-- Canonical inclusion morphism $\mu : [\mathfrak{H}^2(\mathfrak{E}(G))]^{\uparrow} \to
\mathfrak{H}^2(\mathfrak{E}(G \mathbin{\square} I_1))$ of path complexes. -/
def cylinderToNonDirectedTwoBoxProd {V : Type*} (G : DirHypergraph V) :
    (hypergraphPathComplex 2 (underlyingHypergraph G)).cylinder.Hom
      (hypergraphPathComplex 2 (underlyingHypergraph (G.boxProd (lineDirHypergraphOne true)))) :=
  PathComplex.Hom.ofLe (cylinder_le_nonDirectedTwoBoxProd G)

@[simp] theorem cylinderToNonDirectedTwoBoxProd_mapVerts {V : Type*} (G : DirHypergraph V) :
    (cylinderToNonDirectedTwoBoxProd G).mapVerts = _root_.id := rfl

/-- `cylinderToNonDirectedTwoBoxProd` intertwines `inlCylinder` with `sliceZero`. -/
theorem cylinderToNonDirectedTwoBoxProd_comp_inlCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToNonDirectedTwoBoxProd G).comp
        (hypergraphPathComplex 2 (underlyingHypergraph G)).inlCylinder =
      hypergraphPathComplexMap 2 (underlyingHypergraphMap (G.sliceZero true)) :=
  PathComplex.Hom.ext rfl

/-- `cylinderToNonDirectedTwoBoxProd` intertwines `inrCylinder` with `sliceOne`. -/
theorem cylinderToNonDirectedTwoBoxProd_comp_inrCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToNonDirectedTwoBoxProd G).comp
        (hypergraphPathComplex 2 (underlyingHypergraph G)).inrCylinder =
      hypergraphPathComplexMap 2 (underlyingHypergraphMap (G.sliceOne true)) :=
  PathComplex.Hom.ext rfl

/-- One-step homotopic morphisms of directed hypergraphs induce homotopic morphisms on density-$2$
non-directed path complexes. -/
theorem nonDirectedTwoPathComplexMap_homotopic_of_oneStepHomotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H} (h : OneStepHomotopic f₀ f₁) :
    PathComplex.Homotopic (hypergraphPathComplexMap 2 (underlyingHypergraphMap f₀))
      (hypergraphPathComplexMap 2 (underlyingHypergraphMap f₁)) := by
  obtain ⟨dir, F, hf₀, hf₁⟩ := h; cases dir
  · let F' : (G.boxProd (lineDirHypergraphOne true)).Hom H :=
      F.comp (DirHypergraph.Hom.boxProdMap (DirHypergraph.Hom.id G) (swapLineOneHom false))
    have hf₁' : F'.comp (G.sliceZero true) = f₁ := by rw [← hf₁]; ext v; simp [F']
    have hf₀' : F'.comp (G.sliceOne true) = f₀ := by rw [← hf₀]; ext v; simp [F']
    refine (PathComplex.CylinderHomotopic.homotopic
      ⟨(hypergraphPathComplexMap 2 (underlyingHypergraphMap F')).comp
        (cylinderToNonDirectedTwoBoxProd G), ?_, ?_⟩).symm
    · rw [PathComplex.Hom.comp_assoc, cylinderToNonDirectedTwoBoxProd_comp_inlCylinder,
        ← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp, hf₁']
    · rw [PathComplex.Hom.comp_assoc, cylinderToNonDirectedTwoBoxProd_comp_inrCylinder,
        ← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp, hf₀']
  · refine PathComplex.CylinderHomotopic.homotopic
      ⟨(hypergraphPathComplexMap 2 (underlyingHypergraphMap F)).comp
        (cylinderToNonDirectedTwoBoxProd G), ?_, ?_⟩
    · rw [PathComplex.Hom.comp_assoc, cylinderToNonDirectedTwoBoxProd_comp_inlCylinder,
        ← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp, hf₀]
    · rw [PathComplex.Hom.comp_assoc, cylinderToNonDirectedTwoBoxProd_comp_inrCylinder,
        ← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp, hf₁]

/-- Homotopic morphisms of directed hypergraphs induce homotopic morphisms on density-$2$
non-directed path complexes. -/
theorem nonDirectedTwoPathComplexMap_homotopic_of_homotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} (h : Homotopic f g) :
    PathComplex.Homotopic (hypergraphPathComplexMap 2 (underlyingHypergraphMap f))
      (hypergraphPathComplexMap 2 (underlyingHypergraphMap g)) := by
  rw [homotopic_iff_eqvGen_oneStepHomotopic] at h; induction h with
  | rel _ _ hstep => exact nonDirectedTwoPathComplexMap_homotopic_of_oneStepHomotopic hstep
  | refl _ => exact PathComplex.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopy-equivalent directed hypergraphs have homotopy-equivalent density-$2$ non-directed path
complexes. -/
theorem nonDirectedTwoPathComplex_homotopyEquiv_of_homotopyEquiv {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (h : HomotopyEquiv G H) :
    (hypergraphPathComplex 2 (underlyingHypergraph G)).HomotopyEquiv
      (hypergraphPathComplex 2 (underlyingHypergraph H)) := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  refine ⟨hypergraphPathComplexMap 2 (underlyingHypergraphMap f),
    hypergraphPathComplexMap 2 (underlyingHypergraphMap g), ?_, ?_⟩
  · rw [← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp,
      ← hypergraphPathComplexMap_id 2 (underlyingHypergraph H), ← underlyingHypergraphMap_id H]
    exact nonDirectedTwoPathComplexMap_homotopic_of_homotopic hfg
  · rw [← hypergraphPathComplexMap_comp, ← underlyingHypergraphMap_comp,
      ← hypergraphPathComplexMap_id 2 (underlyingHypergraph G), ← underlyingHypergraphMap_id G]
    exact nonDirectedTwoPathComplexMap_homotopic_of_homotopic hgf

/-- One-step homotopic morphisms of directed hypergraphs induce identical maps on density-$2$
non-directed path homology $H_n^{\mathbf{e}(2)}(-; R)$. -/
theorem nonDirectedTwoPathHomologyMap_eq_of_oneStepHomotopic (R : Type*) [CommRing R]
    {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (h : OneStepHomotopic f₀ f₁) (n : ℕ) :
    nonDirectedPathHomologyMap R 2 f₀ n = nonDirectedPathHomologyMap R 2 f₁ n :=
  pathHomologyMap_eq_of_homotopic R
    (nonDirectedTwoPathComplexMap_homotopic_of_oneStepHomotopic h) n

/-- Homotopic morphisms of directed hypergraphs induce identical maps on density-$2$ non-directed
path homology $H_n^{\mathbf{e}(2)}(-; R)$. -/
theorem nonDirectedTwoPathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} (h : Homotopic f g) (n : ℕ) :
    nonDirectedPathHomologyMap R 2 f n = nonDirectedPathHomologyMap R 2 g n :=
  pathHomologyMap_eq_of_homotopic R (nonDirectedTwoPathComplexMap_homotopic_of_homotopic h) n

/-- Homotopy-equivalent directed hypergraphs have isomorphic density-$2$ non-directed path homology
groups $H_n^{\mathbf{e}(2)}(G; R) \simeq_R H_n^{\mathbf{e}(2)}(H; R)$. -/
noncomputable def nonDirectedTwoPathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R]
    {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W} (h : HomotopyEquiv G H) (n : ℕ) :
    nonDirectedPathHomology R 2 G n ≃ₗ[R] nonDirectedPathHomology R 2 H n := by
  classical
  let f := h.choose; let g := h.choose_spec.choose
  have hfg := nonDirectedTwoPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.1 n
  have hgf := nonDirectedTwoPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.2 n
  rw [nonDirectedPathHomologyMap_comp, nonDirectedPathHomologyMap_id] at hfg hgf
  exact LinearEquiv.ofLinearMap
    (nonDirectedPathHomologyMap R 2 f n) (nonDirectedPathHomologyMap R 2 g n) hfg hgf

/-- Density-$2$ non-directed path homology descends to a functor
${h}\mathcal{DH} \to \mathrm{Mod}_R$ on the homotopy category of directed hypergraphs. -/
noncomputable def homotopyNonDirectedTwoHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    HomotopyDirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R :=
  CategoryTheory.Quotient.lift dirHypergraphHomRel.{u}
    (nonDirectedPathComplexFunctor.{u} 2 ⋙ pathHomologyFunctor.{u, v} R n)
    (fun _ _ _ _ h ↦ ModuleCat.hom_ext (nonDirectedTwoPathHomologyMap_eq_of_homotopic R h n))

/-- Factorization identity for `homotopyNonDirectedTwoHomologyFunctor`. -/
theorem homotopyNonDirectedTwoHomologyFunctor_comm (R : Type v) [CommRing R] (n : ℕ) :
    homotopyQuotientFunctor.{u} ⋙ homotopyNonDirectedTwoHomologyFunctor.{u, v} R n =
      nonDirectedPathComplexFunctor.{u} 2 ⋙ pathHomologyFunctor.{u, v} R n :=
  CategoryTheory.Quotient.lift_spec dirHypergraphHomRel.{u} _ _

/-- Concrete instantiation of density-$2$ homotopy invariance on `G₀` and `H₀`. -/
noncomputable def nonDirectedTwoPathHomologyIso_G₀_H₀ (R : Type*) [CommRing R] (n : ℕ) :
    nonDirectedPathHomology R 2 G₀ n ≃ₗ[R] nonDirectedPathHomology R 2 H₀ n :=
  nonDirectedTwoPathHomologyIso_of_homotopyEquiv R homotopyEquiv_G₀_H₀ n

end Papers.arxiv_2109_09842
