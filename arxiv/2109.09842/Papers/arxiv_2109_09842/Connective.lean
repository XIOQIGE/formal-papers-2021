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
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2109_09842.DigraphHomotopy

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Connective Path Complexes, Digraph Comparison, and Homotopy Invariance

This module formalizes Section 3.1 of `arXiv:2109.09842v1` (`k`-connective path homology of
directed hypergraphs) under standard Lean axioms: `connectiveStepCount`, the density-`c` connective
path complex $\mathfrak{C}^c(G)$ and its descending filtration, functoriality of
$\mathfrak{C} = \mathfrak{C}^1$ and non-functoriality of $\mathfrak{C}^2$, the underlying loopless
digraph functor $\mathfrak{G} : \mathcal{DH} \to \mathcal{D}$ with $\mathfrak{C}^1(G) =
\mathfrak{D}(\mathfrak{G}(G))$, complete real homology computations for `example34G` across all
densities $k \ge 1$ and degrees $i \ge 0$, the cylinder inclusion $[\mathfrak{C}(G)]^{\uparrow} \le
\mathfrak{C}(G \mathbin{\square} I_1)$ with its sharp subsingleton-endpoint equality
characterization and multi-vertex counterexample `lemma35CounterexampleG`, and unconditional
homotopy invariance of $H_*^{\mathbf{c}}(G; R)$ descending to `HomotopyDirHypergraphCat`.

## Main declarations

- `connectiveStepCount`, `connectivePathComplex`, `connectiveFiltrationHom`,
  `connectivePathHomology`, `firstConnectivePathHomology`, `connectiveHomologyFiltrationMap`
- `connectivePathComplexMap`, `connectivePathComplexFunctor`, `connectiveDigraph`,
  `connectiveDigraphFunctor`, `connectivePathComplex_one_eq_digraphPathComplex`,
  `connectivePathComplexFunctorIso`, `firstConnectivePathHomologyIsoDigraph`
- `example32G`, `example32H`, `example32Hom`, `example34G`, `finrank_omega_two_example34G`
- `cylinder_le_connectiveBoxProd`, `cylinderToConnectiveBoxProd`,
  `cylinder_eq_connectiveBoxProd_iff`, `lemma35CounterexampleG`,
  `isEmpty_iso_connectiveBoxProd_cylinder_lemma35CounterexampleG`
- `connectivePathHomologyMap_eq_of_homotopic`, `firstConnectivePathHomologyIso_of_homotopyEquiv`,
  `homotopyConnectiveHomologyFunctor`, `firstConnectivePathHomologyIso_G₀_H₀`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.1, lines 261–442):
  - ``, ``: `connectiveStepCount`, `connectivePathComplex`,
    `connectiveFiltrationHom`, `connectivePathHomology`, `connectiveHomologyFiltrationMap`.
  - ``: `connectivePathComplexMap`, `connectivePathComplexFunctor`.
  - ``: `singleArrowDirHypergraph`, `connectiveDigraph_adj_of_arrows_singleton` (i),
    `example32G`, `example32H`, `example32Hom`,
    `not_exists_connectivePathComplex_two_hom_example32` (ii).
  - ``: `connectiveDigraph`, `connectiveDigraphFunctor`,
    `connectivePathComplex_one_eq_digraphPathComplex`, `connectivePathComplexFunctorIso`,
    `firstConnectivePathHomologyIsoDigraph`.
  - ``: `example34G`, `connectiveStepCount_example34G`, `finrank_omega_two_example34G`,
    `connectivePathHomology_one_example34G_zero`, `connectivePathHomology_one_example34G_one`,
    `subsingleton_connectivePathHomology_one_example34G_of_ge_two`,
    `connectivePathHomology_two_example34G_zero`,
    `subsingleton_connectivePathHomology_two_example34G_of_ge_one`,
    `connectivePathHomology_example34G_zero_of_ge_three`,
    `subsingleton_connectivePathHomology_example34G_of_ge_three`.
  - ``: `cylinder_le_connectiveBoxProd`, `cylinderToConnectiveBoxProd`,
    `cylinder_eq_connectiveBoxProd_iff`, `lemma35CounterexampleG`,
    `isEmpty_iso_connectiveBoxProd_cylinder_lemma35CounterexampleG`.
  - ``: `connectivePathHomologyMap_eq_of_oneStepHomotopic`,
    `connectivePathHomologyMap_eq_of_homotopic`, `firstConnectivePathHomologyIso_of_homotopyEquiv`,
    `homotopyConnectiveHomologyFunctor`, `firstConnectivePathHomologyIso_G₀_H₀`.

## Formalization Notes

- Lemma 3.5 (``, lines 410–435) asserts $\mathfrak{C}(G \mathbin{\square} I_1) \cong
  [\mathfrak{C}(G)]^{\uparrow}$ for all $G$ and $I_1 = (0 \to 1)$. Inclusion
  $[\mathfrak{C}(G)]^{\uparrow} \subseteq \mathfrak{C}(G \mathbin{\square} I_1)$ holds for all $G$
  (`cylinder_le_connectiveBoxProd`), while equality holds iff every $C \in \mathbf{P}_{01}(G)$ is a
  subsingleton (`cylinder_eq_connectiveBoxProd_iff`), failing on `lemma35CounterexampleG` (`15` vs
  `13` allowed `1`-paths, `isEmpty_iso_connectiveBoxProd_cylinder_lemma35CounterexampleG`). Theorem
  3.6 (``) only requires `cylinderToConnectiveBoxProd` and holds unconditionally.
- In Example 3.4 (``, line 387), $\Omega_2(\mathfrak{C}^1(G); \mathbb{R})$ has dimension
  `1` (`finrank_omega_two_example34G`), while $\Omega_i = 0$ for $i \ge 3$; all homology holds.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Density-`c` Connective Path Complex $\mathfrak{C}^c(G)$ and Filtration -/

section ConnectiveFiltration

/-- Number of directed hyperedges `(A, B) ∈ G.arrows` with `u ∈ A` and `w ∈ B`, valued in `ℕ∞` so
that density thresholds work uniformly without finiteness assumptions on `V`. -/
noncomputable def connectiveStepCount {V : Type*} (G : DirHypergraph V) (u w : V) : ℕ∞ :=
  { e ∈ G.arrows | u ∈ e.1 ∧ w ∈ e.2 }.encard

/-- Unfolding lemma for `connectiveStepCount`. -/
lemma connectiveStepCount_def {V : Type*} (G : DirHypergraph V) (u w : V) :
    connectiveStepCount G u w = { e ∈ G.arrows | u ∈ e.1 ∧ w ∈ e.2 }.encard := rfl

/-- The density-`c` connective path complex $\mathfrak{C}^c(G)$ of a directed hypergraph `G`: an
elementary `n`-path `p` is allowed if and only if each consecutive pair `(p k, p (k + 1))` is
either equal or traversed by at least `c` distinct arrows of `G`. -/
def connectivePathComplex (c : ℕ) {V : Type*} (G : DirHypergraph V) : PathComplex V where
  paths n :=
    { p : Fin (n + 1) → V |
      ∀ k : Fin n,
        p k.castSucc = p k.succ ∨ (c : ℕ∞) ≤ connectiveStepCount G (p k.castSucc) (p k.succ) }
  dropFirst_mem hp k := by simpa only [dropFirst_apply, Fin.succ_castSucc] using hp k.succ
  dropLast_mem hp k := by simpa only [dropLast_apply, Fin.succ_castSucc] using hp k.castSucc

@[simp, grind =] theorem mem_connectivePathComplex_iff {c : ℕ} {V : Type*} {G : DirHypergraph V}
    {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ (connectivePathComplex c G).paths n ↔
      ∀ k : Fin n,
        p k.castSucc = p k.succ ∨ (c : ℕ∞) ≤ connectiveStepCount G (p k.castSucc) (p k.succ) :=
  .rfl

/-- Every elementary `0`-path is allowed in `connectivePathComplex c G` for every density `c`. -/
@[simp] theorem connectivePathComplex_paths_zero (c : ℕ) {V : Type*} (G : DirHypergraph V) :
    (connectivePathComplex c G).paths 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ k ↦ Fin.elim0 k

/-- At density `c = 1`, an elementary `n`-path belongs to $\mathfrak{C}^1(G)$ if and only if every
consecutive vertex pair is either equal or connected by at least one arrow of `G`. -/
theorem mem_connectivePathComplex_one_iff {V : Type*} {G : DirHypergraph V} {n : ℕ}
    {p : Fin (n + 1) → V} :
    p ∈ (connectivePathComplex 1 G).paths n ↔
      ∀ k : Fin n,
        p k.castSucc = p k.succ ∨ ∃ e ∈ G.arrows, p k.castSucc ∈ e.1 ∧ p k.succ ∈ e.2 := by
  simp only [mem_connectivePathComplex_iff, Nat.cast_one, connectiveStepCount_def,
    Set.one_le_encard_iff_nonempty]
  rfl

/-- Antitonicity of the connective path complex in the density parameter `c`:
$c_1 \le c_2 \implies \mathfrak{C}^{c_2}(G) \le \mathfrak{C}^{c_1}(G)$. -/
theorem connectivePathComplex_anti {c₁ c₂ : ℕ} {V : Type*} {G : DirHypergraph V} (hc : c₁ ≤ c₂) :
    connectivePathComplex c₂ G ≤ connectivePathComplex c₁ G :=
  fun _ _ hp k ↦ (hp k).imp_right (le_trans (Nat.cast_le.mpr hc))

/-- Inclusion morphism $\mathfrak{C}^{c_2}(G) \to \mathfrak{C}^{c_1}(G)$ in the density filtration
for $c_1 \le c_2$. -/
def connectiveFiltrationHom {V : Type*} (G : DirHypergraph V) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    (connectivePathComplex c₂ G).Hom (connectivePathComplex c₁ G) :=
  PathComplex.Hom.ofLe (connectivePathComplex_anti hc)

@[simp] theorem connectiveFiltrationHom_mapVerts {V : Type*} (G : DirHypergraph V)
    {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    (connectiveFiltrationHom G hc).mapVerts = _root_.id := rfl

@[simp] theorem connectiveFiltrationHom_refl {V : Type*} (G : DirHypergraph V) (c : ℕ) :
    connectiveFiltrationHom G (le_refl c) = PathComplex.Hom.id (connectivePathComplex c G) :=
  PathComplex.Hom.ext rfl

/-- Functoriality of `connectiveFiltrationHom` under transitive density inequalities. -/
theorem connectiveFiltrationHom_trans {V : Type*} (G : DirHypergraph V) {c₁ c₂ c₃ : ℕ}
    (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    connectiveFiltrationHom G (le_trans h₁₂ h₂₃) =
      (connectiveFiltrationHom G h₁₂).comp (connectiveFiltrationHom G h₂₃) :=
  PathComplex.Hom.ext rfl

/-- The `c`-connective regular path homology module $H_n^{\mathbf{c}(c)}(G; R) =
H_n(\mathfrak{C}^c(G); R)$ of a directed hypergraph `G` with coefficients in `R`. -/
abbrev connectivePathHomology (R : Type*) [CommRing R] (c : ℕ) {V : Type*} (G : DirHypergraph V)
    (n : ℕ) : Type _ :=
  pathHomology R (connectivePathComplex c G) n

/-- The first (`c = 1`) connective path homology module $H_n^{\mathbf{c}}(G; R) =
H_n^{\mathbf{c}(1)}(G; R)$. -/
abbrev firstConnectivePathHomology (R : Type*) [CommRing R] {V : Type*} (G : DirHypergraph V)
    (n : ℕ) : Type _ :=
  connectivePathHomology R 1 G n

/-- Filtration-induced `R`-linear homomorphism
$H_n^{\mathbf{c}(c_2)}(G; R) \to H_n^{\mathbf{c}(c_1)}(G; R)$ for $c_1 \le c_2$. -/
noncomputable def connectiveHomologyFiltrationMap (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    connectivePathHomology R c₂ G n →ₗ[R] connectivePathHomology R c₁ G n :=
  pathHomologyMap R (connectiveFiltrationHom G hc) n

@[simp] theorem connectiveHomologyFiltrationMap_refl (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n c : ℕ) :
    connectiveHomologyFiltrationMap R G n (le_refl c) = LinearMap.id := by
  simp [connectiveHomologyFiltrationMap]

/-- Composition law for the density filtration maps on connective path homology. -/
theorem connectiveHomologyFiltrationMap_trans (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) {c₁ c₂ c₃ : ℕ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    connectiveHomologyFiltrationMap R G n (le_trans h₁₂ h₂₃) =
      (connectiveHomologyFiltrationMap R G n h₁₂).comp
        (connectiveHomologyFiltrationMap R G n h₂₃) := by
  rw [connectiveHomologyFiltrationMap, connectiveFiltrationHom_trans, pathHomologyMap_comp]; rfl

end ConnectiveFiltration

/-! ## 2. Functoriality of $\mathfrak{C} = \mathfrak{C}^1 : \mathcal{DH} \to \mathcal{P}$ -/

section Functoriality

/-- Morphism of path complexes $\mathfrak{C}(f) : \mathfrak{C}^1(G) \to \mathfrak{C}^1(H)$ induced
by a morphism `f : G.Hom H` of directed hypergraphs. -/
def connectivePathComplexMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : (connectivePathComplex 1 G).Hom (connectivePathComplex 1 H) where
  mapVerts := f.mapVerts
  map_paths hp := by
    rw [mem_connectivePathComplex_one_iff] at hp ⊢; intro k
    rcases hp k with heq | ⟨e, he, hu, hw⟩
    · exact Or.inl (congrArg f.mapVerts heq)
    · exact Or.inr ⟨(f.mapVerts '' e.1, f.mapVerts '' e.2), f.map_arrow_mem he,
        Set.mem_image_of_mem f.mapVerts hu, Set.mem_image_of_mem f.mapVerts hw⟩

@[simp] theorem connectivePathComplexMap_mapVerts {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) :
    (connectivePathComplexMap f).mapVerts = f.mapVerts := rfl

@[simp] theorem connectivePathComplexMap_id {V : Type*} (G : DirHypergraph V) :
    connectivePathComplexMap (DirHypergraph.Hom.id G) =
      PathComplex.Hom.id (connectivePathComplex 1 G) :=
  PathComplex.Hom.ext rfl

/-- Composition law $\mathfrak{C}(g \circ f) = \mathfrak{C}(g) \circ \mathfrak{C}(f)$ for
`connectivePathComplexMap`. -/
theorem connectivePathComplexMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) :
    connectivePathComplexMap (g.comp f) =
      (connectivePathComplexMap g).comp (connectivePathComplexMap f) :=
  PathComplex.Hom.ext rfl

/-- The first connective path-complex functor $\mathfrak{C} : \mathcal{DH} \to \mathcal{P}$. -/
def connectivePathComplexFunctor : DirHypergraphCat.{u} ⥤ PathComplexCat.{u} where
  obj G := ⟨G.V, connectivePathComplex 1 G.hypergraph⟩
  map f := connectivePathComplexMap f
  map_id _ := PathComplex.Hom.ext rfl
  map_comp _ _ := PathComplex.Hom.ext rfl

@[simp] theorem connectivePathComplexFunctor_map {G H : DirHypergraphCat.{u}} (f : G ⟶ H) :
    connectivePathComplexFunctor.map f = connectivePathComplexMap f := rfl

end Functoriality

/-! ## 3. Underlying Digraph Functor $\mathfrak{G}$, Non-Functoriality of $\mathfrak{C}^2$, and
Digraph Comparison -/

section DigraphComparison

/-- The underlying digraph $\mathfrak{G}(G)$ of a directed hypergraph `G`, with an edge `v → w`
whenever some arrow `(A, B) ∈ G.arrows` satisfies `v ∈ A` and `w ∈ B`. -/
def connectiveDigraph {V : Type*} (G : DirHypergraph V) : Digraph V where
  Adj v w := ∃ e ∈ G.arrows, v ∈ e.1 ∧ w ∈ e.2

/-- Unfolding lemma for `connectiveDigraph`. -/
lemma connectiveDigraph_def {V : Type*} (G : DirHypergraph V) (v w : V) :
    (connectiveDigraph G).Adj v w = ∃ e ∈ G.arrows, v ∈ e.1 ∧ w ∈ e.2 := rfl

@[simp, grind =] theorem connectiveDigraph_adj_iff {V : Type*} {G : DirHypergraph V} {v w : V} :
    (connectiveDigraph G).Adj v w ↔ ∃ e ∈ G.arrows, v ∈ e.1 ∧ w ∈ e.2 := .rfl

/-- Every directed hypergraph `G` has a loopless underlying digraph $\mathfrak{G}(G)$, because the
origin and end of each arrow in `G` are disjoint. -/
theorem isLoopless_connectiveDigraph {V : Type*} (G : DirHypergraph V) :
    (connectiveDigraph G).IsLoopless :=
  fun _ ⟨e, he, hv₁, hv₂⟩ ↦ Set.disjoint_left.mp (G.disjoint_orig_end e he) hv₁ hv₂

/-- Morphism of digraphs $\mathfrak{G}(f) : \mathfrak{G}(G) \to \mathfrak{G}(H)$ induced by a
morphism `f : G.Hom H` of directed hypergraphs. -/
def connectiveDigraphMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : DigraphMap (connectiveDigraph G) (connectiveDigraph H) where
  mapVerts := f.mapVerts
  map_adj := fun ⟨e, he, hu, hv⟩ ↦
    Or.inl ⟨(f.mapVerts '' e.1, f.mapVerts '' e.2), f.map_arrow_mem he,
      Set.mem_image_of_mem f.mapVerts hu, Set.mem_image_of_mem f.mapVerts hv⟩

@[simp] theorem connectiveDigraphMap_mapVerts {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) :
    (connectiveDigraphMap f).mapVerts = f.mapVerts := rfl

@[simp] theorem connectiveDigraphMap_id {V : Type*} (G : DirHypergraph V) :
    connectiveDigraphMap (DirHypergraph.Hom.id G) = DigraphMap.id (connectiveDigraph G) :=
  DigraphMap.ext rfl

/-- Composition law $\mathfrak{G}(g \circ f) = \mathfrak{G}(g) \circ \mathfrak{G}(f)$ for
`connectiveDigraphMap`. -/
theorem connectiveDigraphMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) :
    connectiveDigraphMap (g.comp f) =
      (connectiveDigraphMap g).comp (connectiveDigraphMap f) :=
  DigraphMap.ext rfl

/-- The underlying loopless digraph functor $\mathfrak{G} : \mathcal{DH} \to \mathcal{D}$. -/
def connectiveDigraphFunctor : DirHypergraphCat.{u} ⥤ LooplessDigraphCat.{u} where
  obj G := ⟨G.V, connectiveDigraph G.hypergraph, isLoopless_connectiveDigraph G.hypergraph⟩
  map f := connectiveDigraphMap f
  map_id _ := DigraphMap.ext rfl
  map_comp _ _ := DigraphMap.ext rfl

@[simp] theorem connectiveDigraphFunctor_map {G H : DirHypergraphCat.{u}} (f : G ⟶ H) :
    connectiveDigraphFunctor.map f = connectiveDigraphMap f := rfl

/-- A directed hypergraph on `V` whose arrow set is a single ordered pair `(A, B)` of disjoint
nonempty subsets partitioning `V`. -/
def singleArrowDirHypergraph {V : Type*} (A B : Set V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ) : DirHypergraph V where
  arrows := {(A, B)}
  orig_nonempty := by rintro _ rfl; exact hA
  end_nonempty := by rintro _ rfl; exact hB
  disjoint_orig_end := by rintro _ rfl; exact hdisj
  iUnion_arrows_eq_univ v := ⟨(A, B), rfl, hcov.symm ▸ Set.mem_univ v⟩

/-- Whenever a directed hypergraph `G` has a single arrow `(A, B)`, its underlying digraph
$\mathfrak{G}(G)$ is the complete bipartite digraph directed from `A` to `B`. -/
theorem connectiveDigraph_adj_of_arrows_singleton {V : Type*} (G : DirHypergraph V)
    (A B : Set V) (hE : G.arrows = {(A, B)}) (v w : V) :
    (connectiveDigraph G).Adj v w ↔ v ∈ A ∧ w ∈ B := by
  simp [connectiveDigraph_adj_iff, hE]

/-- Adjacency in $\mathfrak{G}(G)$ for `singleArrowDirHypergraph` holds iff `v ∈ A` and `w ∈ B`. -/
theorem singleArrowDirHypergraph_adj_iff {V : Type*} (A B : Set V) (hA : A.Nonempty)
    (hB : B.Nonempty) (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ) (v w : V) :
    (connectiveDigraph (singleArrowDirHypergraph A B hA hB hdisj hcov)).Adj v w ↔
      v ∈ A ∧ w ∈ B :=
  connectiveDigraph_adj_of_arrows_singleton _ A B rfl v w

/-- Four-vertex directed hypergraph with two arrows `({0}, {1, 2})` and `({0}, {1, 3})` witnessing
non-functoriality of $\mathfrak{C}^2$. -/
def example32G : DirHypergraph (Fin 4) where
  arrows := {({0}, {1, 2}), ({0}, {1, 3})}
  orig_nonempty := by rintro e (rfl | rfl) <;> exact Set.singleton_nonempty 0
  end_nonempty := by rintro e (rfl | rfl) <;> exact ⟨1, by simp⟩
  disjoint_orig_end := by
    rintro e (rfl | rfl) <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
      fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ v := by
    fin_cases v <;> [exact ⟨({0}, {1, 2}), Or.inl rfl, by simp⟩;
      exact ⟨({0}, {1, 2}), Or.inl rfl, by simp⟩;
      exact ⟨({0}, {1, 2}), Or.inl rfl, by simp⟩;
      exact ⟨({0}, {1, 3}), Or.inr rfl, by simp⟩]

/-- Three-vertex directed hypergraph with single arrow `({0}, {1, 2})`. -/
def example32H : DirHypergraph (Fin 3) where
  arrows := {({0}, {1, 2})}
  orig_nonempty := by rintro _ rfl; exact Set.singleton_nonempty 0
  end_nonempty := by rintro _ rfl; exact ⟨1, by simp⟩
  disjoint_orig_end := by
    rintro _ rfl; rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ v := ⟨({0}, {1, 2}), rfl, by fin_cases v <;> simp⟩

/-- Directed hypergraph morphism `example32G → example32H` collapsing vertices `2` and `3` to `2`
and merging the two arrows of `example32G` into the single arrow of `example32H`. -/
def example32Hom : example32G.Hom example32H :=
  DirHypergraph.Hom.ofMapVerts ![0, 1, 2, 2] (by
    rintro e (rfl | rfl) <;>
      rw [Set.image_singleton, Set.image_insert_eq, Set.image_singleton] <;> rfl)

@[simp] theorem example32Hom_mapVerts : example32Hom.mapVerts = ![0, 1, 2, 2] := rfl

/-- The elementary `1`-path `![0, 1]` belongs to $\mathfrak{C}^2(\mathrm{example32G})$ because both
arrows of `example32G` step from `0` to `1`. -/
theorem mem_paths_example32G : ![0, 1] ∈ (connectivePathComplex 2 example32G).paths 1 := by
  intro k; fin_cases k; refine Or.inr ?_
  have hset : { e ∈ example32G.arrows | (0 : Fin 4) ∈ e.1 ∧ (1 : Fin 4) ∈ e.2 } =
      {(({0}, {1, 2}) : Set (Fin 4) × Set (Fin 4)), ({0}, {1, 3})} := by
    ext e; simp only [Set.mem_ofPred_eq, example32G, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl],
      by rintro (rfl | rfl) <;> simp⟩
  have hne : (({0}, {1, 2}) : Set (Fin 4) × Set (Fin 4)) ≠ ({0}, {1, 3}) := fun h ↦ by
    have h2 := congrArg (fun S : Set (Fin 4) ↦ (2 : Fin 4) ∈ S) (congrArg Prod.snd h); simp at h2
  change ((2 : ℕ) : ℕ∞) ≤ connectiveStepCount example32G 0 1
  rw [Nat.cast_ofNat, connectiveStepCount_def, hset, Set.encard_pair hne]

/-- Pushing `![0, 1]` forward along `example32Hom` produces `![0, 1]` in `Fin 3`, which does not
belong to $\mathfrak{C}^2(\mathrm{example32H})$ because `example32H` has only one arrow. -/
theorem not_mem_paths_example32H :
    (example32Hom.mapVerts ∘ ![0, 1]) ∉ (connectivePathComplex 2 example32H).paths 1 := by
  intro hp; rcases hp 0 with heq | hstep
  · simp [example32Hom_mapVerts] at heq
  · have hle : connectiveStepCount example32H
        ((example32Hom.mapVerts ∘ ![0, 1]) 0) ((example32Hom.mapVerts ∘ ![0, 1]) 1) ≤ 1 :=
      (Set.encard_le_encard (Set.sep_subset _ _)).trans_eq (Set.encard_singleton _)
    have hbad : (2 : ℕ∞) ≤ 1 := le_trans hstep hle
    norm_num at hbad

/-- Non-functoriality of $\mathfrak{C}^2$: no path-complex morphism
$\mathfrak{C}^2(\mathrm{example32G}) \to \mathfrak{C}^2(\mathrm{example32H})$ extends the vertex map
of `example32Hom`. -/
theorem not_exists_connectivePathComplex_two_hom_example32 :
    ¬ ∃ φ : (connectivePathComplex 2 example32G).Hom (connectivePathComplex 2 example32H),
        φ.mapVerts = example32Hom.mapVerts :=
  fun ⟨φ, hφ⟩ ↦ not_mem_paths_example32H (hφ ▸ φ.map_paths mem_paths_example32G)

/-- For every directed hypergraph `G`, the first connective path complex $\mathfrak{C}^1(G)$
coincides on the nose with the digraph path complex $\mathfrak{D}(\mathfrak{G}(G))$. -/
theorem connectivePathComplex_one_eq_digraphPathComplex {V : Type*} (G : DirHypergraph V) :
    connectivePathComplex 1 G = digraphPathComplex (connectiveDigraph G) := by
  ext n p; rw [mem_connectivePathComplex_one_iff, mem_digraphPathComplex_iff]
  exact forall_congr' fun _ ↦ Or.comm

/-- Identity-on-vertices path-complex isomorphism
$\mathfrak{C}^1(G) \cong \mathfrak{D}(\mathfrak{G}(G))$. -/
def connectiveOneIsoDigraphPathComplex {V : Type*} (G : DirHypergraph V) :
    (connectivePathComplex 1 G).Iso (digraphPathComplex (connectiveDigraph G)) where
  hom := PathComplex.Hom.ofLe (connectivePathComplex_one_eq_digraphPathComplex G).le
  inv := PathComplex.Hom.ofLe (connectivePathComplex_one_eq_digraphPathComplex G).ge
  inv_comp_hom := PathComplex.Hom.ext rfl
  hom_comp_inv := PathComplex.Hom.ext rfl

/-- Natural isomorphism $\mathfrak{C} \cong \mathfrak{G} \ggg \mathfrak{D}$ of functors
`DirHypergraphCat ⥤ PathComplexCat`. -/
def connectivePathComplexFunctorIso :
    connectivePathComplexFunctor.{u} ≅
      connectiveDigraphFunctor.{u} ⋙ digraphPathComplexFunctor.{u} :=
  NatIso.ofComponents
    (fun G ↦ { hom := (connectiveOneIsoDigraphPathComplex G.hypergraph).hom
               inv := (connectiveOneIsoDigraphPathComplex G.hypergraph).inv
               hom_inv_id := PathComplex.Hom.ext rfl
               inv_hom_id := PathComplex.Hom.ext rfl })
    (fun _ ↦ PathComplex.Hom.ext rfl)

/-- `R`-linear isomorphism $H_n^{\mathbf{c}}(G; R) \simeq_R H_n(\mathfrak{D}(\mathfrak{G}(G)); R)$
identifying first connective path homology of `G` with regular digraph path homology of
$\mathfrak{G}(G)$. -/
noncomputable def firstConnectivePathHomologyIsoDigraph (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) :
    firstConnectivePathHomology R G n ≃ₗ[R] digraphPathHomology R (connectiveDigraph G) n :=
  pathHomologyIso R (connectiveOneIsoDigraphPathComplex G) n

/-- Naturality of `firstConnectivePathHomologyIsoDigraph` with respect to morphisms of directed
hypergraphs. -/
theorem firstConnectivePathHomologyIsoDigraph_naturality (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) (n : ℕ) :
    (firstConnectivePathHomologyIsoDigraph R H n).toLinearMap.comp
        (pathHomologyMap R (connectivePathComplexMap f) n) =
      (pathHomologyMap R (digraphMapToPathComplexHom (connectiveDigraphMap f)) n).comp
        (firstConnectivePathHomologyIsoDigraph R G n).toLinearMap := by
  change (pathHomologyMap R (connectiveOneIsoDigraphPathComplex H).hom n).comp
      (pathHomologyMap R (connectivePathComplexMap f) n) =
    (pathHomologyMap R (digraphMapToPathComplexHom (connectiveDigraphMap f)) n).comp
      (pathHomologyMap R (connectiveOneIsoDigraphPathComplex G).hom n)
  rw [← pathHomologyMap_comp, ← pathHomologyMap_comp]
  exact congrArg (fun φ ↦ pathHomologyMap R φ n) (PathComplex.Hom.ext rfl)

end DigraphComparison

/-! ## 4. Explicit Connective Path Homology Computations Across All Densities -/

section Example34Computation

/-- Four-vertex directed hypergraph with six arrows
`({0}, {1})`, `({1}, {2, 3})`, `({3}, {0})`, `({0}, {1, 2})`, `({1}, {2})`, `({1}, {3})`
illustrating the density filtration on connective path homology. -/
def example34G : DirHypergraph (Fin 4) where
  arrows := {({0}, {1}), ({1}, {2, 3}), ({3}, {0}), ({0}, {1, 2}), ({1}, {2}), ({1}, {3})}
  orig_nonempty := by rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  end_nonempty := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact Set.singleton_nonempty _ | exact ⟨2, by simp⟩
  disjoint_orig_end := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;> fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ v := by
    fin_cases v <;> [exact ⟨({0}, {1}), Or.inl rfl, by simp⟩;
      exact ⟨({0}, {1}), Or.inl rfl, by simp⟩;
      exact ⟨({1}, {2}), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩;
      exact ⟨({3}, {0}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩]

/-- Definitional characterization of the arrow set of `example34G`. -/
theorem example34G_arrows_eq :
    example34G.arrows =
      {({0}, {1}), ({1}, {2, 3}), ({3}, {0}), ({0}, {1, 2}), ({1}, {2}), ({1}, {3})} :=
  rfl

/-- Exact step multiplicities `connectiveStepCount example34G u w` for every ordered pair of
vertices `u, w : Fin 4`. -/
theorem connectiveStepCount_example34G (u w : Fin 4) :
    connectiveStepCount example34G u w =
      if (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 1 ∧ w = 3) then 2
      else if (u = 0 ∧ w = 2) ∨ (u = 3 ∧ w = 0) then 1 else 0 := by
  have hEq : { e ∈ example34G.arrows | u ∈ e.1 ∧ w ∈ e.2 } =
      { e : Set (Fin 4) × Set (Fin 4) |
        (e = ({0}, {1}) ∧ u = 0 ∧ w = 1) ∨ (e = ({1}, {2, 3}) ∧ u = 1 ∧ (w = 2 ∨ w = 3)) ∨
        (e = ({3}, {0}) ∧ u = 3 ∧ w = 0) ∨ (e = ({0}, {1, 2}) ∧ u = 0 ∧ (w = 1 ∨ w = 2)) ∨
        (e = ({1}, {2}) ∧ u = 1 ∧ w = 2) ∨ (e = ({1}, {3}) ∧ u = 1 ∧ w = 3) } := by
    ext e; simp only [Set.mem_ofPred_eq, example34G_arrows_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, ha, hb⟩ <;> simp_all,
      by rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp⟩
  have hpair_encard {x y : Set (Fin 4) × Set (Fin 4)} (hne : x ≠ y) :
      { e : Set (Fin 4) × Set (Fin 4) | e = x ∨ e = y }.encard = 2 := by
    convert Set.encard_pair hne using 2; ext; simp
  have hne2 (A B : Set (Fin 4)) (hA : (2 : Fin 4) ∈ A) (hB : (2 : Fin 4) ∉ B)
      (X : Set (Fin 4)) : (X, A) ≠ (X, B) := fun h ↦ hB ((Prod.mk.inj h).2 ▸ hA)
  have hne3 (A B : Set (Fin 4)) (hA : (3 : Fin 4) ∈ A) (hB : (3 : Fin 4) ∉ B)
      (X : Set (Fin 4)) : (X, A) ≠ (X, B) := fun h ↦ hB ((Prod.mk.inj h).2 ▸ hA)
  rw [connectiveStepCount_def, hEq]; fin_cases u <;> fin_cases w <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, zero_ne_one,
      one_ne_zero, and_self, and_true, and_false, or_self, or_true, or_false, false_or, ↓reduceIte,
      Set.ofPred_false, Set.encard_empty, Set.ofPred_eq_eq_singleton, Set.encard_singleton] <;>
    first | exact (hne2 {1, 2} {1} (by simp) (by simp) {0}).symm |> hpair_encard
          | exact hpair_encard (hne3 {2, 3} {2} (by simp) (by simp) {1})
          | exact hpair_encard (hne2 {2, 3} {3} (by simp) (by simp) {1})

private lemma one_le_connectiveStepCount_example34G_iff (u w : Fin 4) :
    (1 : ℕ∞) ≤ connectiveStepCount example34G u w ↔ (u = 0 ∧ w = 1) ∨ (u = 0 ∧ w = 2) ∨
      (u = 1 ∧ w = 2) ∨ (u = 1 ∧ w = 3) ∨ (u = 3 ∧ w = 0) := by
  rw [connectiveStepCount_example34G]; fin_cases u <;> fin_cases w <;> decide

private lemma two_le_connectiveStepCount_example34G_iff (u w : Fin 4) :
    (2 : ℕ∞) ≤ connectiveStepCount example34G u w ↔
      (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 1 ∧ w = 3) := by
  rw [connectiveStepCount_example34G]; fin_cases u <;> fin_cases w <;> decide

private lemma connectiveStepCount_example34G_le_two (u w : Fin 4) :
    connectiveStepCount example34G u w ≤ 2 := by
  rw [connectiveStepCount_example34G]; split_ifs <;> decide

private lemma omegaSubmodule_connective_one (R : Type*) [CommRing R] (c : ℕ) {V : Type*}
    (G : DirHypergraph V) :
    omegaSubmodule R (connectivePathComplex c G) 1 =
      allowedRegSubmodule R (connectivePathComplex c G) 1 := by
  have h0 : allowedRegSubmodule R (connectivePathComplex c G) 0 = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_allowedRegSubmodule_iff, connectivePathComplex_paths_zero]
    intro _ _; exact Set.mem_univ _
  rw [omegaSubmodule_succ, h0, Submodule.comap_top, inf_top_eq]

private lemma finrank_omegaSubmodule_connective_zero (K : Type*) [Field K] (c : ℕ) {V : Type*}
    [Fintype V] (G : DirHypergraph V) :
    Module.finrank K (omegaSubmodule K (connectivePathComplex c G) 0) = Fintype.card V := by
  rw [omegaSubmodule_zero, finrank_allowedRegSubmodule, connectivePathComplex_paths_zero]
  have heq : { p : RegPath V 0 | p.1 ∈ (Set.univ : Set (Fin 1 → V)) } = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_univ _
  have e : RegPath V 0 ≃ V := ⟨fun p ↦ p.1 0, fun v ↦ ⟨fun _ ↦ v, isRegularPath_zero _⟩,
    fun p ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
  rw [heq, Set.ncard_univ, Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma finrank_omegaSubmodule_connective_one (K : Type*) [Field K] {c : ℕ} (hc : 1 ≤ c)
    {V : Type*} [Finite V] (G : DirHypergraph V) :
    Module.finrank K (omegaSubmodule K (connectivePathComplex c G) 1) =
      { pair : V × V | (c : ℕ∞) ≤ connectiveStepCount G pair.1 pair.2 }.ncard := by
  rw [omegaSubmodule_connective_one, finrank_allowedRegSubmodule]
  have hne : ∀ u w : V, (c : ℕ∞) ≤ connectiveStepCount G u w → u ≠ w := fun u w hstep heq ↦ by
    subst heq
    obtain ⟨e, he, hu₁, hu₂⟩ := Set.one_le_encard_iff_nonempty.mp
      (le_trans (Nat.cast_le.mpr hc) hstep)
    exact isLoopless_connectiveDigraph G u ⟨e, he, hu₁, hu₂⟩
  let S₁ : Set (RegPath V 1) := { p | p.1 ∈ (connectivePathComplex c G).paths 1 }
  let S₂ : Set (V × V) := { pair | (c : ℕ∞) ≤ connectiveStepCount G pair.1 pair.2 }
  have e : S₁ ≃ S₂ := ⟨fun ⟨p, hp⟩ ↦ ⟨(p.1 0, p.1 1), (hp 0).resolve_left (p.2 0)⟩,
    fun ⟨pair, hstep⟩ ↦ ⟨⟨![pair.1, pair.2], fun k ↦ by fin_cases k; exact hne _ _ hstep⟩,
      fun k ↦ by fin_cases k; exact Or.inr hstep⟩,
    fun ⟨p, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)),
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  change S₁.ncard = S₂.ncard; rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

private lemma finrank_range_omegaBoundary_of_eq_bot {K : Type*} [Field K] {V : Type*}
    {P : PathComplex V} {n : ℕ} (h : omegaSubmodule K P (n + 1) = ⊥) :
    Module.finrank K (LinearMap.range (omegaBoundary K P n)) = 0 := by
  have hrng : LinearMap.range (omegaBoundary K P n) = ⊥ := by
    rw [LinearMap.range_eq_bot]; refine LinearMap.ext fun x ↦ ?_
    have hx0 : x.1 ∈ (⊥ : Submodule K _) := h ▸ x.2
    rw [Submodule.mem_bot] at hx0; exact Subtype.ext (by simp [hx0])
  rw [hrng, finrank_bot]

private lemma regBoundary_apply_eq_of_unique_face {R : Type*} [CommRing R] {V : Type*} {n : ℕ}
    (x : RegChain R V (n + 1)) (q : RegPath V (n + 1)) (r : Fin (n + 2))
    (f₀ : RegPath V n) (hf₀ : facePath r q.1 = f₀.1)
    (huniq : ∀ q' ∈ x.support, ∀ r' : Fin (n + 2), facePath r' q'.1 = f₀.1 → q' = q ∧ r' = r) :
    regBoundary R V n x f₀ = (-1 : R) ^ (r : ℕ) * x q := by
  classical
  change Finsupp.lapply (R := R) f₀.1 (allBoundary R V n (ofRegChain R V (n + 1) x)) = _
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, ofRegChain_single, allBoundary_single,
    Finsupp.lapply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hq : q ∈ x.support
  · rw [Finset.sum_eq_single q
      (fun q' hq' hne ↦ Finset.sum_eq_zero fun r' _ ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hf ↦ False.elim (hne (huniq q' hq' r' hf).1)) (fun hnot ↦ False.elim (hnot hq)),
      Finset.sum_eq_single r (fun r' _ hne ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hf ↦ False.elim (hne (huniq q hq r' hf).2))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ r)))]
    simp [hf₀]
  · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
    refine Finset.sum_eq_zero fun q' hq' ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    exact fun hf ↦ False.elim (hq ((huniq q' hq' r' hf).1 ▸ hq'))

private lemma not_mem_support_of_omega_face_one {c : ℕ} {V : Type*} {G : DirHypergraph V} {n : ℕ}
    {x : RegChain ℝ V (n + 2)} (hx : x ∈ omegaSubmodule ℝ (connectivePathComplex c G) (n + 2))
    {q : RegPath V (n + 2)} (hq : q ∈ x.support) (h02_ne : q.1 0 ≠ q.1 ⟨2, by omega⟩)
    (h02_not : ¬ (c : ℕ∞) ≤ connectiveStepCount G (q.1 0) (q.1 ⟨2, by omega⟩))
    (hdet1 : ∀ q' ∈ x.support, q'.1 0 = q.1 0 →
      q'.1 ⟨2, by omega⟩ = q.1 ⟨2, by omega⟩ → q'.1 1 = q.1 1) : False := by
  classical
  have hsa1 : (1 : Fin (n + 3)).succAbove 1 = ⟨2, by omega⟩ := by ext; simp [Fin.succAbove]
  have hf_reg : IsRegularPath (facePath 1 q.1) := fun k ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change q.1 ((1 : Fin (n + 3)).succAbove 0) ≠ q.1 ((1 : Fin (n + 3)).succAbove 1)
      rw [show (1 : Fin (n + 3)).succAbove 0 = 0 from rfl, hsa1]; exact h02_ne
    · change q.1 ((1 : Fin (n + 3)).succAbove j.succ.castSucc) ≠
        q.1 ((1 : Fin (n + 3)).succAbove j.succ.succ)
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))]
      exact q.2 j.succ.succ
  let f₀ : RegPath V (n + 1) := ⟨facePath 1 q.1, hf_reg⟩
  have hf₀_0 : f₀.1 0 = q.1 0 := rfl
  have hf₀_1 : f₀.1 1 = q.1 ⟨2, by omega⟩ := congrArg q.1 hsa1
  have hf₀_not_mem : f₀.1 ∉ (connectivePathComplex c G).paths (n + 1) := fun hf ↦ by
    rcases hf 0 with heq | hst
    · change f₀.1 0 = f₀.1 1 at heq; rw [hf₀_0, hf₀_1] at heq; exact h02_ne heq
    · change (c : ℕ∞) ≤ connectiveStepCount G (f₀.1 0) (f₀.1 1) at hst
      rw [hf₀_0, hf₀_1] at hst; exact h02_not hst
  have hbd_zero : regBoundary ℝ V (n + 1) x f₀ = 0 := by
    by_contra hnz
    exact hf₀_not_mem ((mem_allowedRegSubmodule_iff ℝ _ (n + 1) _).mp hx.2 f₀
      (Finsupp.mem_support_iff.mpr hnz))
  have huniq : ∀ q' ∈ x.support, ∀ r' : Fin (n + 3),
      facePath r' q'.1 = f₀.1 → q' = q ∧ r' = 1 := by
    intro q' hq' r' hface
    have hq'_mem := (mem_allowedRegSubmodule_iff ℝ _ (n + 2) x).mp hx.1 q' hq'
    let s₀ : Fin (n + 2) := ⟨0, by omega⟩
    let s₁ : Fin (n + 2) := ⟨1, by omega⟩
    have hr'_eq : r' = 1 := by
      by_cases hr0 : r' = 0
      · subst hr0; exfalso
        have ha : q'.1 1 = q.1 0 := (congrFun hface 0).trans hf₀_0
        have hb : q'.1 ⟨2, by omega⟩ = q.1 ⟨2, by omega⟩ := (congrFun hface 1).trans hf₀_1
        have hst := (hq'_mem s₁).resolve_left (q'.2 s₁)
        change (c : ℕ∞) ≤ connectiveStepCount G (q'.1 1) (q'.1 ⟨2, by omega⟩) at hst
        rw [ha, hb] at hst; exact h02_not hst
      · by_cases hr1 : r' = 1
        · exact hr1
        · exfalso
          have hr_ge : 2 ≤ r'.1 := by
            have h0' : r'.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
            have h1' : r'.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h)
            omega
          have ha : q'.1 0 = q.1 0 := by
            have h := congrFun hface 0
            rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hr_ge))] at h
            exact h.trans hf₀_0
          have hb : q'.1 1 = q.1 ⟨2, by omega⟩ := by
            have h := congrFun hface 1
            rw [facePath_apply, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (Nat.lt_of_lt_of_le (by decide : 1 < 2) hr_ge))] at h
            exact h.trans hf₀_1
          have hst := (hq'_mem s₀).resolve_left (q'.2 s₀)
          change (c : ℕ∞) ≤ connectiveStepCount G (q'.1 0) (q'.1 1) at hst
          rw [ha, hb] at hst; exact h02_not hst
    subst hr'_eq; refine ⟨?_, rfl⟩
    have h0_eq : q'.1 0 = q.1 0 := (congrFun hface 0).trans hf₀_0
    have h2_eq : q'.1 ⟨2, by omega⟩ = q.1 ⟨2, by omega⟩ :=
      (congrArg q'.1 hsa1).symm.trans ((congrFun hface 1).trans hf₀_1)
    have h1_eq : q'.1 1 = q.1 1 := hdet1 q' hq' h0_eq h2_eq
    refine Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)
    match k with
    | 0 => exact h0_eq
    | 1 => exact h1_eq
    | k' + 2 =>
      let j : Fin (n + 2) := ⟨k' + 1, by omega⟩
      have hj := congrFun hface j
      have hsa : (1 : Fin (n + 3)).succAbove j = ⟨k' + 2, hk⟩ := by ext; simp [Fin.succAbove, j]
      change (facePath 1 q'.1) j = (facePath 1 q.1) j at hj
      simpa only [facePath_apply, hsa] using hj
  have hval := regBoundary_apply_eq_of_unique_face x q 1 f₀ rfl huniq
  rw [hbd_zero, Fin.val_one, pow_one, neg_one_mul, eq_comm, neg_eq_zero] at hval
  exact Finsupp.mem_support_iff.mp hq hval

private lemma step_example34G_one {u w : Fin 4} (hne : u ≠ w)
    (h : u = w ∨ (1 : ℕ∞) ≤ connectiveStepCount example34G u w) :
    (u = 0 ∧ (w = 1 ∨ w = 2)) ∨ (u = 1 ∧ (w = 2 ∨ w = 3)) ∨ (u = 3 ∧ w = 0) := by
  have h1 := (one_le_connectiveStepCount_example34G_iff u w).mp (h.resolve_left hne)
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma prefix_three_example34G {m : ℕ} (p : RegPath (Fin 4) (m + 2))
    (hp : p.1 ∈ (connectivePathComplex 1 example34G).paths (m + 2)) :
    (p.1 0 = 0 ∧ p.1 1 = 1 ∧ (p.1 ⟨2, by omega⟩ = 2 ∨ p.1 ⟨2, by omega⟩ = 3)) ∨
    (p.1 0 = 1 ∧ p.1 1 = 3 ∧ p.1 ⟨2, by omega⟩ = 0) ∨
    (p.1 0 = 3 ∧ p.1 1 = 0 ∧ (p.1 ⟨2, by omega⟩ = 1 ∨ p.1 ⟨2, by omega⟩ = 2)) := by
  let i₀ : Fin (m + 2) := ⟨0, by omega⟩
  let i₁ : Fin (m + 2) := ⟨1, by omega⟩
  have hu := step_example34G_one (p.2 i₀) (hp i₀)
  have hv := step_example34G_one (p.2 i₁) (hp i₁)
  rw [show i₀.castSucc = (0 : Fin (m + 3)) by ext; simp [i₀],
      show i₀.succ = (1 : Fin (m + 3)) by ext; simp [i₀]] at hu
  rw [show i₁.castSucc = (1 : Fin (m + 3)) by ext; simp [i₁],
      show i₁.succ = (⟨2, by omega⟩ : Fin (m + 3)) by ext; simp [i₁]] at hv
  rcases hu with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ | ⟨h0, h1⟩ <;>
    rcases hv with ⟨h1', h2⟩ | ⟨h1', h2⟩ | ⟨h1', h2⟩ <;> simp_all

private def regPath012Example34 : RegPath (Fin 4) 2 :=
  ⟨![0, 1, 2], fun k ↦ by fin_cases k <;> decide⟩

private noncomputable def chain012Example34 : RegChain ℝ (Fin 4) 2 :=
  Finsupp.single regPath012Example34 1

private lemma chain012Example34_mem_omega :
    chain012Example34 ∈ omegaSubmodule ℝ (connectivePathComplex 1 example34G) 2 := by
  refine ⟨single_mem_allowedRegSubmodule ℝ (connectivePathComplex 1 example34G)
    (fun k ↦ by fin_cases k <;> refine Or.inr ?_ <;>
      simp [one_le_connectiveStepCount_example34G_iff, regPath012Example34]) 1, ?_⟩
  classical
  change regBoundary ℝ (Fin 4) 1 chain012Example34 ∈
    allowedRegSubmodule ℝ (connectivePathComplex 1 example34G) 1
  rw [mem_allowedRegSubmodule_iff]; intro r hr
  rw [chain012Example34, regBoundary_single, allBoundary_single_one, map_sum] at hr
  obtain ⟨q, _, hrq⟩ := Finsupp.mem_support_finsetSum r hr
  rw [map_smul, toRegChain_single] at hrq; split_ifs at hrq with hreg
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hrq))]
    intro k; fin_cases k; fin_cases q <;> refine Or.inr ?_ <;>
      (dsimp; rw [Nat.cast_one, one_le_connectiveStepCount_example34G_iff]; decide)
  · simp at hrq

private lemma omega_two_example34G_eq_span :
    omegaSubmodule ℝ (connectivePathComplex 1 example34G) 2 =
      Submodule.span ℝ {chain012Example34} := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr chain012Example34_mem_omega))
  have hx_eq : x = x regPath012Example34 • chain012Example34 := by
    ext q; by_cases hq : q = regPath012Example34
    · subst hq; simp [chain012Example34]
    · have hzero : x q = 0 := by
        by_contra hnz
        have hq_sup : q ∈ x.support := Finsupp.mem_support_iff.mpr hnz
        have htri := prefix_three_example34G q ((mem_allowedRegSubmodule_iff ℝ _ 2 x).mp hx.1 q
          hq_sup)
        have hcases : (q.1 0 = 0 ∧ q.1 1 = 1 ∧ q.1 2 = 3) ∨ (q.1 0 = 1 ∧ q.1 1 = 3 ∧ q.1 2 = 0) ∨
            (q.1 0 = 3 ∧ q.1 1 = 0 ∧ (q.1 2 = 1 ∨ q.1 2 = 2)) := by
          rcases htri with ⟨h0, h1, h2 | h2⟩ | h | h
          · exact False.elim (hq (Subtype.ext (funext fun i ↦
              by fin_cases i <;> [exact h0; exact h1; exact h2])))
          · exact Or.inl ⟨h0, h1, h2⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        exact not_mem_support_of_omega_face_one (n := 0) hx hq_sup
          (by rcases hcases with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ | ⟨h0, _, h2 | h2⟩ <;> simp [h0, h2])
          (by rw [Nat.cast_one, one_le_connectiveStepCount_example34G_iff]
              rcases hcases with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ | ⟨h0, _, h2 | h2⟩ <;> simp [h0, h2])
          (fun q' hq' h0 _ ↦ by
            have htri' := prefix_three_example34G q'
              ((mem_allowedRegSubmodule_iff ℝ _ 2 x).mp hx.1 q' hq')
            rcases htri with ⟨hq0, hq1, _⟩ | ⟨hq0, hq1, _⟩ | ⟨hq0, hq1, _⟩ <;>
              rcases htri' with ⟨hq'0, hq'1, _⟩ | ⟨hq'0, hq'1, _⟩ | ⟨hq'0, hq'1, _⟩ <;> simp_all)
      simp [chain012Example34, hzero, hq]
  rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- At density `1`, $\Omega_2(\mathfrak{C}^1(\mathrm{example34G}); \mathbb{R})$ has dimension `1`,
spanned by the transitive `2`-path `![0, 1, 2]`. -/
theorem finrank_omega_two_example34G :
    Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex 1 example34G) 2) = 1 := by
  rw [omega_two_example34G_eq_span]; refine finrank_span_singleton fun h0 ↦ ?_
  have h1 : chain012Example34 regPath012Example34 = 0 := by rw [h0]; rfl
  simp [chain012Example34] at h1

private lemma finrank_range_omegaBoundary_one_example34G :
    Module.finrank ℝ
      (LinearMap.range (omegaBoundary ℝ (connectivePathComplex 1 example34G) 1)) = 1 := by
  let g₀ : omegaSubmodule ℝ (connectivePathComplex 1 example34G) 2 :=
    ⟨chain012Example34, chain012Example34_mem_omega⟩
  have hrange : LinearMap.range (omegaBoundary ℝ (connectivePathComplex 1 example34G) 1) =
      Submodule.span ℝ {omegaBoundary ℝ (connectivePathComplex 1 example34G) 1 g₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨g₀, rfl⟩))
    rintro _ ⟨y, rfl⟩
    have hmem : y.1 ∈ Submodule.span ℝ {chain012Example34} := omega_two_example34G_eq_span ▸ y.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hy : y = c • g₀ := Subtype.ext hc.symm
    rw [hy, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [hrange]
  refine finrank_span_singleton fun h0 ↦ ?_
  let e₁₂ : RegPath (Fin 4) 1 := ⟨![1, 2], fun k ↦ by fin_cases k; decide⟩
  have hval : regBoundary ℝ (Fin 4) 1 chain012Example34 e₁₂ = 0 := by
    change (omegaBoundary ℝ (connectivePathComplex 1 example34G) 1 g₀ : RegChain ℝ (Fin 4) 1) e₁₂
      = 0
    rw [h0]; rfl
  have hcalc : regBoundary ℝ (Fin 4) 1 chain012Example34 e₁₂ = 1 := by
    have huniq : ∀ q' ∈ chain012Example34.support, ∀ r' : Fin 3,
        facePath r' q'.1 = e₁₂.1 → q' = regPath012Example34 ∧ r' = 0 := by
      intro q' hq' r' hf
      have hq'_eq : q' = regPath012Example34 := by simpa using Finsupp.support_single_subset hq'
      subst hq'_eq; refine ⟨rfl, ?_⟩
      fin_cases r' <;> [rfl;
        (exfalso; have h := congrFun hf 0; simp [facePath_apply, regPath012Example34, e₁₂] at h);
        (exfalso; have h := congrFun hf 0; simp [facePath_apply, regPath012Example34, e₁₂] at h)]
    rw [regBoundary_apply_eq_of_unique_face chain012Example34 regPath012Example34 0 e₁₂
      (funext fun i ↦ by fin_cases i <;> rfl) huniq]
    simp [chain012Example34]
  linarith

/-- At density `1`, $\Omega_{m + 3}(\mathfrak{C}^1(\mathrm{example34G}); \mathbb{R}) = \bot$ for
every $m : \mathbb{N}$. -/
theorem omega_add_three_example34G_eq_bot (m : ℕ) :
    omegaSubmodule ℝ (connectivePathComplex 1 example34G) (m + 3) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  by_contra hne
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpre : ∀ p : RegPath (Fin 4) (m + 3),
      p.1 ∈ (connectivePathComplex 1 example34G).paths (m + 3) →
      (p.1 0 = 0 ∧ p.1 1 = 1 ∧ p.1 ⟨2, by omega⟩ = 3) ∨
      (p.1 0 = 1 ∧ p.1 1 = 3 ∧ p.1 ⟨2, by omega⟩ = 0) ∨
      (p.1 0 = 3 ∧ p.1 1 = 0 ∧ p.1 ⟨2, by omega⟩ = 1) := by
    intro p hp
    have h01 := prefix_three_example34G (m := m + 1) p hp
    let i₂ : Fin (m + 3) := ⟨2, by omega⟩
    have hs2 := step_example34G_one (p.2 i₂) (hp i₂)
    rw [show i₂.castSucc = (⟨2, by omega⟩ : Fin (m + 4)) by ext; simp [i₂]] at hs2
    rcases h01 with ⟨h0, h1, h2 | h2⟩ | h | ⟨h0, h1, h2 | h2⟩ <;> simp_all
  have hq_pre := hpre q ((mem_allowedRegSubmodule_iff ℝ _ (m + 3) x).mp hx.1 q hq)
  exact not_mem_support_of_omega_face_one (n := m + 1) hx hq
    (by rcases hq_pre with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> simp [h0, h2])
    (by rw [Nat.cast_one, one_le_connectiveStepCount_example34G_iff]
        rcases hq_pre with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> simp [h0, h2])
    (fun q' hq' h0 _ ↦ by
      have hq'_pre := hpre q' ((mem_allowedRegSubmodule_iff ℝ _ (m + 3) x).mp hx.1 q' hq')
      rcases hq_pre with ⟨hq0, hq1, _⟩ | ⟨hq0, hq1, _⟩ | ⟨hq0, hq1, _⟩ <;>
        rcases hq'_pre with ⟨hq'0, hq'1, _⟩ | ⟨hq'0, hq'1, _⟩ | ⟨hq'0, hq'1, _⟩ <;> simp_all)

private lemma weaklyConnected_example34G (c : ℕ) (hc : c = 1 ∨ c = 2) :
    ∀ u v : Fin 4, Relation.ReflTransGen
      (Relation.SymmGen fun a b : Fin 4 ↦
        a ≠ b ∧ ![a, b] ∈ (connectivePathComplex c example34G).paths 1) u v := by
  have hstep (a b : Fin 4) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3)) :
      a ≠ b ∧ ![a, b] ∈ (connectivePathComplex c example34G).paths 1 := by
    have h2 := (two_le_connectiveStepCount_example34G_iff a b).mpr hab
    have hc2 : (c : ℕ∞) ≤ 2 := by rcases hc with rfl | rfl <;> decide
    exact ⟨by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
      fun k ↦ by fin_cases k; exact Or.inr (le_trans hc2 h2)⟩
  have h0_reach (v : Fin 4) : Relation.ReflTransGen
      (Relation.SymmGen fun a b : Fin 4 ↦
        a ≠ b ∧ ![a, b] ∈ (connectivePathComplex c example34G).paths 1) 0 v := by
    fin_cases v <;> [exact .refl; exact .single (.inl (hstep 0 1 (Or.inl ⟨rfl, rfl⟩)));
      exact (Relation.ReflTransGen.single (.inl (hstep 0 1 (Or.inl ⟨rfl, rfl⟩)))).tail
        (.inl (hstep 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))));
      exact (Relation.ReflTransGen.single (.inl (hstep 0 1 (Or.inl ⟨rfl, rfl⟩)))).tail
        (.inl (hstep 1 3 (Or.inr (Or.inr ⟨rfl, rfl⟩))))]
  intro u v
  have hu : Relation.ReflTransGen
      (Relation.SymmGen fun a b : Fin 4 ↦
        a ≠ b ∧ ![a, b] ∈ (connectivePathComplex c example34G).paths 1) u 0 := by
    induction h0_reach u with
    | refl => exact .refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head hxy.symm ih
  exact hu.trans (h0_reach v)

/-- For `example34G` at density `1`, $H_0^{\mathbf{c}(1)}(G; \mathbb{R}) \simeq_{\mathbb{R}}
\mathbb{R}$. -/
theorem connectivePathHomology_one_example34G_zero :
    Nonempty (connectivePathHomology ℝ 1 example34G 0 ≃ₗ[ℝ] ℝ) :=
  pathHomology_equiv_self_of_finrank_eq_one _ 0
    (finrank_pathHomology_zero_eq_one_of_connected (connectivePathComplex 1 example34G)
      (connectivePathComplex_paths_zero 1 example34G) (weaklyConnected_example34G 1 (Or.inl rfl)))

/-- For `example34G` at density `1`, $H_1^{\mathbf{c}(1)}(G; \mathbb{R}) \simeq_{\mathbb{R}}
\mathbb{R}$. -/
theorem connectivePathHomology_one_example34G_one :
    Nonempty (connectivePathHomology ℝ 1 example34G 1 ≃ₗ[ℝ] ℝ) := by
  refine pathHomology_equiv_self_of_finrank_eq_one _ 1 ?_
  have hH0 := finrank_pathHomology_zero_eq_one_of_connected (K := ℝ)
    (connectivePathComplex 1 example34G) (connectivePathComplex_paths_zero 1 example34G)
    (weaklyConnected_example34G 1 (Or.inl rfl))
  have hΩ0 : Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex 1 example34G) 0) = 4 := by
    simpa using finrank_omegaSubmodule_connective_zero ℝ 1 example34G
  have hΩ1 : Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex 1 example34G) 1) = 5 := by
    rw [finrank_omegaSubmodule_connective_one ℝ (le_refl 1) example34G]
    let S : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 2), (1, 3), (3, 0)}
    have hS : { pair : Fin 4 × Fin 4 |
        ((1 : ℕ) : ℕ∞) ≤ connectiveStepCount example34G pair.1 pair.2 } = (S : Set _) := by
      ext ⟨u, w⟩; simp [S, one_le_connectiveStepCount_example34G_iff]
    rw [hS, Set.ncard_coe_finset]; decide
  have hbd0 := finrank_pathHomology_zero (K := ℝ) (connectivePathComplex 1 example34G)
  have hbd1 := finrank_pathHomology_succ (K := ℝ) (connectivePathComplex 1 example34G) 0
  have hrk1 := finrank_range_omegaBoundary_one_example34G; linarith

/-- For `example34G` at density `1`, $H_i^{\mathbf{c}(1)}(G; \mathbb{R})$ vanishes for all
$i \ge 2$. -/
theorem subsingleton_connectivePathHomology_one_example34G_of_ge_two {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (connectivePathHomology ℝ 1 example34G i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; cases d with
  | zero =>
    refine subsingleton_pathHomology_of_finrank_eq_zero (K := ℝ)
      (connectivePathComplex 1 example34G) 2 ?_
    have hbd2 := finrank_pathHomology_succ (K := ℝ) (connectivePathComplex 1 example34G) 1
    have hΩ2 := finrank_omega_two_example34G
    have hrk1 := finrank_range_omegaBoundary_one_example34G
    have hrk2 := finrank_range_omegaBoundary_of_eq_bot (omega_add_three_example34G_eq_bot 0)
    linarith
  | succ m =>
    rw [show 2 + (m + 1) = m + 3 by omega]
    exact subsingleton_pathHomology_of_omega_eq_bot (omega_add_three_example34G_eq_bot m)

private lemma omega_two_connective_two_example34G_eq_bot :
    omegaSubmodule ℝ (connectivePathComplex 2 example34G) 2 = ⊥ := by
  classical
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hne
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpre2 (p : RegPath (Fin 4) 2) (hp : p.1 ∈ (connectivePathComplex 2 example34G).paths 2) :
      p.1 0 = 0 ∧ p.1 1 = 1 ∧ (p.1 2 = 2 ∨ p.1 2 = 3) := by
    have h0 := (two_le_connectiveStepCount_example34G_iff _ _).mp ((hp 0).resolve_left (p.2 0))
    have h1 := (two_le_connectiveStepCount_example34G_iff _ _).mp ((hp 1).resolve_left (p.2 1))
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl] at h0
    rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl] at h1
    rcases h0 with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
      rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp_all
  have hq012 := hpre2 q ((mem_allowedRegSubmodule_iff ℝ _ 2 x).mp hx.1 q hq)
  exact not_mem_support_of_omega_face_one (n := 0) hx hq
    (by rcases hq012 with ⟨h0, _, h2 | h2⟩ <;> simp [h0, h2])
    (by rw [Nat.cast_ofNat, two_le_connectiveStepCount_example34G_iff]
        rcases hq012 with ⟨h0, _, h2 | h2⟩ <;> simp [h0, h2])
    (fun q' hq' _ _ ↦
      (hpre2 q' ((mem_allowedRegSubmodule_iff ℝ _ 2 x).mp hx.1 q' hq')).2.1.trans hq012.2.1.symm)

private lemma allowed_add_three_connective_two_example34G_eq_bot (m : ℕ) :
    allowedRegSubmodule ℝ (connectivePathComplex 2 example34G) (m + 3) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hne
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hq_mem := (mem_allowedRegSubmodule_iff ℝ _ (m + 3) x).mp hx q hq
  let i₀ : Fin (m + 3) := ⟨0, by omega⟩
  let i₁ : Fin (m + 3) := ⟨1, by omega⟩
  let i₂ : Fin (m + 3) := ⟨2, by omega⟩
  have h0 := (two_le_connectiveStepCount_example34G_iff _ _).mp ((hq_mem i₀).resolve_left (q.2 i₀))
  have h1 := (two_le_connectiveStepCount_example34G_iff _ _).mp ((hq_mem i₁).resolve_left (q.2 i₁))
  have h2 := (two_le_connectiveStepCount_example34G_iff _ _).mp ((hq_mem i₂).resolve_left (q.2 i₂))
  rw [show i₀.succ = i₁.castSucc by ext; simp [i₀, i₁]] at h0
  rw [show i₁.succ = i₂.castSucc by ext; simp [i₁, i₂]] at h1
  rcases h0 with ⟨_, hq1⟩ | ⟨_, hq1⟩ | ⟨_, hq1⟩ <;>
    rcases h1 with ⟨h1', hq2⟩ | ⟨_, hq2⟩ | ⟨_, hq2⟩ <;> simp_all

/-- For `example34G` at density `2`, $H_0^{\mathbf{c}(2)}(G; \mathbb{R}) \simeq_{\mathbb{R}}
\mathbb{R}$. -/
theorem connectivePathHomology_two_example34G_zero :
    Nonempty (connectivePathHomology ℝ 2 example34G 0 ≃ₗ[ℝ] ℝ) :=
  pathHomology_equiv_self_of_finrank_eq_one _ 0
    (finrank_pathHomology_zero_eq_one_of_connected (connectivePathComplex 2 example34G)
      (connectivePathComplex_paths_zero 2 example34G) (weaklyConnected_example34G 2 (Or.inr rfl)))

/-- For `example34G` at density `2`, $H_i^{\mathbf{c}(2)}(G; \mathbb{R})$ vanishes for all
$i \ge 1$. -/
theorem subsingleton_connectivePathHomology_two_example34G_of_ge_one {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (connectivePathHomology ℝ 2 example34G i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; match d with
  | 0 =>
    refine subsingleton_pathHomology_of_finrank_eq_zero (K := ℝ)
      (connectivePathComplex 2 example34G) 1 ?_
    have hH0 := finrank_pathHomology_zero_eq_one_of_connected (K := ℝ)
      (connectivePathComplex 2 example34G) (connectivePathComplex_paths_zero 2 example34G)
      (weaklyConnected_example34G 2 (Or.inr rfl))
    have hΩ0 : Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex 2 example34G) 0) = 4 := by
      simpa using finrank_omegaSubmodule_connective_zero ℝ 2 example34G
    have hΩ1 : Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex 2 example34G) 1) = 3 := by
      rw [finrank_omegaSubmodule_connective_one ℝ (by decide : 1 ≤ 2) example34G]
      let S : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (1, 3)}
      have hS : { pair : Fin 4 × Fin 4 |
          ((2 : ℕ) : ℕ∞) ≤ connectiveStepCount example34G pair.1 pair.2 } = (S : Set _) := by
        ext ⟨u, w⟩; simp [S, two_le_connectiveStepCount_example34G_iff]
      rw [hS, Set.ncard_coe_finset]; decide
    have hrk1 := finrank_range_omegaBoundary_of_eq_bot omega_two_connective_two_example34G_eq_bot
    have hbd0 := finrank_pathHomology_zero (K := ℝ) (connectivePathComplex 2 example34G)
    have hbd1 := finrank_pathHomology_succ (K := ℝ) (connectivePathComplex 2 example34G) 0; linarith
  | 1 => exact subsingleton_pathHomology_of_omega_eq_bot omega_two_connective_two_example34G_eq_bot
  | m + 2 =>
    rw [show 1 + (m + 2) = m + 3 by omega]
    exact subsingleton_pathHomology_of_allowed_eq_bot
      (allowed_add_three_connective_two_example34G_eq_bot m)

private lemma allowed_succ_example34G_eq_bot_of_ge_three {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    allowedRegSubmodule ℝ (connectivePathComplex k example34G) (m + 1) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hne
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hst := (((mem_allowedRegSubmodule_iff ℝ _ (m + 1) x).mp hx q hq) 0).resolve_left (q.2 0)
  have hbad : (3 : ℕ∞) ≤ 2 :=
    le_trans (Nat.cast_le.mpr hk) (le_trans hst (connectiveStepCount_example34G_le_two _ _))
  norm_num at hbad

/-- For `example34G` and every density `k ≥ 3`,
$H_0^{\mathbf{c}(k)}(G; \mathbb{R}) \simeq_{\mathbb{R}} \mathbb{R}^4$. -/
theorem connectivePathHomology_example34G_zero_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    Nonempty (connectivePathHomology ℝ k example34G 0 ≃ₗ[ℝ] (Fin 4 → ℝ)) := by
  refine pathHomology_equiv_of_finrank_eq (connectivePathComplex k example34G) 0 4 ?_
  have hΩ0 : Module.finrank ℝ (omegaSubmodule ℝ (connectivePathComplex k example34G) 0) = 4 := by
    simpa using finrank_omegaSubmodule_connective_zero ℝ k example34G
  have hΩ1 : omegaSubmodule ℝ (connectivePathComplex k example34G) 1 = ⊥ :=
    (omegaSubmodule_connective_one ℝ k example34G).trans
      (allowed_succ_example34G_eq_bot_of_ge_three hk 0)
  have hrk0 := finrank_range_omegaBoundary_of_eq_bot hΩ1
  have hbd0 := finrank_pathHomology_zero (K := ℝ) (connectivePathComplex k example34G)
  linarith

/-- For `example34G` and every density `k ≥ 3`, $H_i^{\mathbf{c}(k)}(G; \mathbb{R})$ vanishes for
all $i \ge 1$. -/
theorem subsingleton_connectivePathHomology_example34G_of_ge_three {k : ℕ} (hk : 3 ≤ k)
    {i : ℕ} (hi : 1 ≤ i) : Subsingleton (connectivePathHomology ℝ k example34G i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 1 m]
  exact subsingleton_pathHomology_of_allowed_eq_bot
    (allowed_succ_example34G_eq_bot_of_ge_three hk m)

end Example34Computation

/-! ## 5. Cylinder Inclusion, Sharp Equality Characterization, and Multi-Vertex Counterexample -/

section CylinderAndBoxProduct

/-- Unconditional inclusion $[\mathfrak{C}^1(G)]^{\uparrow} \le
\mathfrak{C}^1(G \mathbin{\square} I_1)$ for every directed hypergraph `G`, where
$I_1 = (0 \to 1)$ (`lineDirHypergraphOne true`). -/
theorem cylinder_le_connectiveBoxProd {V : Type*} (G : DirHypergraph V) :
    (connectivePathComplex 1 G).cylinder ≤
      connectivePathComplex 1 (G.boxProd (lineDirHypergraphOne true)) := by
  intro n q hq
  cases n with
  | zero => rw [connectivePathComplex_paths_zero]; exact Set.mem_univ _
  | succ m =>
    rw [PathComplex.mem_cylinder_paths_succ] at hq
    rw [mem_connectivePathComplex_one_iff]
    have hslice (b : Fin 2) (hb : b = 0 ∨ b = 1) {u w : V}
        (hst : u = w ∨ ∃ e ∈ G.arrows, u ∈ e.1 ∧ w ∈ e.2) :
        (u, b) = (w, b) ∨
          ∃ e' ∈ (G.boxProd (lineDirHypergraphOne true)).arrows, (u, b) ∈ e'.1 ∧ (w, b) ∈ e'.2 := by
      rcases hst with heq | ⟨e, he, hu, hw⟩
      · exact Or.inl (Prod.ext heq rfl)
      · rcases hb with rfl | rfl
        · exact Or.inr ⟨(e.1 ×ˢ {0}, e.2 ×ˢ {0}),
            mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inl ⟨e, he, rfl⟩),
            ⟨hu, rfl⟩, ⟨hw, rfl⟩⟩
        · exact Or.inr ⟨(e.1 ×ˢ {1}, e.2 ×ˢ {1}),
            mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)),
            ⟨hu, rfl⟩, ⟨hw, rfl⟩⟩
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
    · exact fun r ↦ hslice 0 (Or.inl rfl) ((mem_connectivePathComplex_one_iff.mp hp) r)
    · exact fun r ↦ hslice 1 (Or.inr rfl) ((mem_connectivePathComplex_one_iff.mp hp) r)
    · intro r; rw [mem_connectivePathComplex_one_iff] at hp
      by_cases hr_lt : r.1 < k.1
      · rw [prismPath_apply_le _ _ (by simp [hr_lt.le]),
          prismPath_apply_le _ _ (by simp [Nat.succ_le_of_lt hr_lt])]
        exact hslice 0 (Or.inl rfl) (hp ⟨r.1, by have := k.isLt; omega⟩)
      · by_cases hr_eq : r.1 = k.1
        · rw [prismPath_apply_le _ _ (by simp [hr_eq]), prismPath_apply_gt _ _ (by simp [hr_eq])]
          have hlt_k : r.castSucc.1 < m + 1 := by simp [hr_eq, k.isLt]
          rw [show (⟨r.succ.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) = ⟨r.castSucc.1, hlt_k⟩
            by ext; simp]
          obtain ⟨C, hC, hv⟩ := G.exists_mem_endpointSets (p ⟨r.castSucc.1, hlt_k⟩)
          exact Or.inr ⟨(C ×ˢ {0}, C ×ˢ {1}),
            mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inr ⟨C, hC, rfl⟩)),
            ⟨hv, rfl⟩, ⟨hv, rfl⟩⟩
        · have hr_gt : k.1 < r.1 := by omega
          rw [prismPath_apply_gt _ _ (by simp [hr_gt]), prismPath_apply_gt _ _ (by simp; omega)]
          let r' : Fin m := ⟨r.1 - 1, by have := r.isLt; omega⟩
          rw [show (⟨r.castSucc.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) = r'.castSucc by
                ext; simp [r'],
            show (⟨r.succ.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) = r'.succ by
              ext; simp [r']; omega]
          exact hslice 1 (Or.inr rfl) (hp r')

/-- Canonical path-complex morphism $[\mathfrak{C}^1(G)]^{\uparrow} \to
\mathfrak{C}^1(G \mathbin{\square} I_1)$ induced by the identity on `V × Fin 2`. -/
def cylinderToConnectiveBoxProd {V : Type*} (G : DirHypergraph V) :
    (connectivePathComplex 1 G).cylinder.Hom
      (connectivePathComplex 1 (G.boxProd (lineDirHypergraphOne true))) :=
  PathComplex.Hom.ofLe (cylinder_le_connectiveBoxProd G)

@[simp] theorem cylinderToConnectiveBoxProd_mapVerts {V : Type*} (G : DirHypergraph V) :
    (cylinderToConnectiveBoxProd G).mapVerts = _root_.id := rfl

@[simp] theorem cylinderToConnectiveBoxProd_comp_inlCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToConnectiveBoxProd G).comp (connectivePathComplex 1 G).inlCylinder =
      connectivePathComplexMap (G.sliceZero true) :=
  PathComplex.Hom.ext rfl

@[simp] theorem cylinderToConnectiveBoxProd_comp_inrCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToConnectiveBoxProd G).comp (connectivePathComplex 1 G).inrCylinder =
      connectivePathComplexMap (G.sliceOne true) :=
  PathComplex.Hom.ext rfl

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma step_connectiveBoxProd {V : Type*} {G : DirHypergraph V}
    (hG : ∀ C ∈ G.endpointSets, C.Subsingleton) {a b : V × Fin 2}
    (h : a = b ∨ ∃ p ∈ (G.boxProd (lineDirHypergraphOne true)).arrows, a ∈ p.1 ∧ b ∈ p.2) :
    (a.2 = 0 ∧ b.2 = 0 ∧ (a.1 = b.1 ∨ ∃ e ∈ G.arrows, a.1 ∈ e.1 ∧ b.1 ∈ e.2)) ∨
    (a.2 = 1 ∧ b.2 = 1 ∧ (a.1 = b.1 ∨ ∃ e ∈ G.arrows, a.1 ∈ e.1 ∧ b.1 ∈ e.2)) ∨
    (a.2 = 0 ∧ b.2 = 1 ∧ a.1 = b.1) := by
  rcases h with rfl | ⟨p, hp, ha, hb⟩
  · exact (fin_two_eq_zero_or_one a.2).imp (fun h2 ↦ ⟨h2, h2, Or.inl rfl⟩)
      (fun h2 ↦ Or.inl ⟨h2, h2, Or.inl rfl⟩)
  · rw [mem_boxProd_lineDirHypergraphOne_true_arrows_iff] at hp
    rcases hp with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact Or.inl ⟨ha.2, hb.2, Or.inr ⟨e, he, ha.1, hb.1⟩⟩
    · exact Or.inr (Or.inl ⟨ha.2, hb.2, Or.inr ⟨e, he, ha.1, hb.1⟩⟩)
    · exact Or.inr (Or.inr ⟨ha.2, hb.2, hG C hC ha.1 hb.1⟩)

private lemma exists_transition_fin {m : ℕ} (b : Fin (m + 2) → Fin 2)
    (hmono : ∀ r : Fin (m + 1), b r.castSucc ≤ b r.succ)
    (h0 : b 0 = 0) (h1 : ∃ j : Fin (m + 2), b j = 1) :
    ∃ k : Fin (m + 1),
      (∀ i : Fin (m + 2), i.1 ≤ k.1 → b i = 0) ∧
      (∀ i : Fin (m + 2), k.1 < i.1 → b i = 1) := by
  induction m with
  | zero =>
    obtain ⟨j, hj⟩ := h1
    have hb1 : b 1 = 1 := by fin_cases j <;> simp_all
    refine ⟨0, fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> fin_cases i <;> simp_all
  | succ m' ih =>
    by_cases hb1 : b 1 = 1
    · have hall1 : ∀ u : Fin (m' + 2), b u.succ = 1 :=
        Fin.induction hb1 fun u ihu ↦ le_antisymm (Fin.le_last _) (ihu ▸ hmono u.succ)
      refine ⟨0, fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
        (cases i using Fin.cases with | zero => simp_all | succ u => simp_all [hall1 u])
    · have hb1_zero : b 1 = 0 := (fin_two_eq_zero_or_one (b 1)).resolve_right hb1
      obtain ⟨j, hj⟩ := h1
      have hj_ne0 : j ≠ 0 := fun h ↦ by subst h; rw [h0] at hj; simp at hj
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj_ne0
      obtain ⟨k', hk'0, hk'1⟩ := ih (fun i ↦ b i.succ) (fun r ↦ hmono r.succ) hb1_zero ⟨j', hj⟩
      refine ⟨k'.succ, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => exact h0
        | succ i' => exact hk'0 i' (by simpa [Fin.val_succ] using hi)
      · cases i using Fin.cases with
        | zero => simp at hi
        | succ i' => exact hk'1 i' (by simpa [Fin.val_succ] using hi)

/-- Sharp characterization of equality between $[\mathfrak{C}^1(G)]^{\uparrow}$ and
$\mathfrak{C}^1(G \mathbin{\square} I_1)$: the two path complexes on `V × Fin 2` coincide if and
only if every endpoint set $C \in \mathbf{P}_{01}(G)$ has at most one vertex. -/
theorem cylinder_eq_connectiveBoxProd_iff {V : Type*} (G : DirHypergraph V) :
    (connectivePathComplex 1 G).cylinder =
      connectivePathComplex 1 (G.boxProd (lineDirHypergraphOne true)) ↔
      ∀ C ∈ G.endpointSets, C.Subsingleton := by
  constructor
  · intro hEq C hC u hu v hv
    by_contra huv
    let q : Fin 2 → V × Fin 2 := ![(u, 0), (v, 1)]
    have hq_box : q ∈
        (connectivePathComplex 1 (G.boxProd (lineDirHypergraphOne true))).paths 1 := by
      rw [mem_connectivePathComplex_one_iff]; intro k; fin_cases k
      exact Or.inr ⟨(C ×ˢ {0}, C ×ˢ {1}),
        mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inr ⟨C, hC, rfl⟩)),
        ⟨hu, rfl⟩, ⟨hv, rfl⟩⟩
    rw [← hEq, PathComplex.mem_cylinder_paths_succ] at hq_box
    rcases hq_box with ⟨_, _, hpq⟩ | ⟨_, _, hpq⟩ | ⟨k, _, _, hpq⟩
    · have h1 := congrArg Prod.snd (congrFun hpq 1); simp [q] at h1
    · have h0 := congrArg Prod.snd (congrFun hpq 0); simp [q] at h0
    · fin_cases k
      exact huv ((congrArg Prod.fst (congrFun hpq 0)).trans
        (congrArg Prod.fst (congrFun hpq 1)).symm)
  · intro hG
    refine le_antisymm (cylinder_le_connectiveBoxProd G) fun n q hq ↦ ?_
    cases n with
    | zero =>
      rw [PathComplex.mem_cylinder_paths_zero]
      exact (fin_two_eq_zero_or_one (q 0).2).imp
        (fun h2 ↦ ⟨fun i ↦ (q i).1, by simp, funext fun i ↦ by fin_cases i; exact Prod.ext rfl h2⟩)
        (fun h2 ↦ ⟨fun i ↦ (q i).1, by simp, funext fun i ↦ by fin_cases i; exact Prod.ext rfl h2⟩)
    | succ m =>
      rw [mem_connectivePathComplex_one_iff] at hq
      rw [PathComplex.mem_cylinder_paths_succ]
      by_cases hall0 : ∀ i : Fin (m + 2), (q i).2 = 0
      · refine Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
          funext fun i ↦ Prod.ext rfl (hall0 i)⟩
        rcases step_connectiveBoxProd hG (hq r) with ⟨_, _, hstep⟩ | ⟨h2, _, _⟩ | ⟨_, h2, _⟩ <;>
          [exact hstep; (rw [hall0 r.castSucc] at h2; simp at h2);
            (rw [hall0 r.succ] at h2; simp at h2)]
      · by_cases hall1 : ∀ i : Fin (m + 2), (q i).2 = 1
        · refine Or.inr (Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
            funext fun i ↦ Prod.ext rfl (hall1 i)⟩)
          rcases step_connectiveBoxProd hG (hq r) with ⟨h2, _, _⟩ | ⟨_, _, hstep⟩ | ⟨h2, _, _⟩ <;>
            [(rw [hall1 r.castSucc] at h2; simp at h2); exact hstep;
              (rw [hall1 r.castSucc] at h2; simp at h2)]
        · push Not at hall0 hall1
          obtain ⟨i₁, hi₁_ne⟩ := hall0
          obtain ⟨i₀, hi₀_ne⟩ := hall1
          have hi₁ : (q i₁).2 = 1 := (fin_two_eq_zero_or_one (q i₁).2).resolve_left hi₁_ne
          have hi₀ : (q i₀).2 = 0 := (fin_two_eq_zero_or_one (q i₀).2).resolve_right hi₀_ne
          have hmono : ∀ r : Fin (m + 1), (q r.castSucc).2 ≤ (q r.succ).2 := fun r ↦ by
            rcases step_connectiveBoxProd hG (hq r) with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ <;>
              simp [ha, hb]
          have hq0 : (q 0).2 = 0 := by
            have hle : ∀ u : Fin (m + 2), (q 0).2 ≤ (q u).2 :=
              Fin.induction (le_refl _) fun u ihu ↦ le_trans ihu (hmono u)
            exact le_antisymm (hi₀ ▸ hle i₀) (Fin.zero_le _)
          obtain ⟨k, hk0, hk1⟩ := exists_transition_fin (fun i ↦ (q i).2) hmono hq0 ⟨i₁, hi₁⟩
          have hcross : (q k.castSucc).1 = (q k.succ).1 := by
            rcases step_connectiveBoxProd hG (hq k) with ⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨_, _, heq⟩
            · rw [hk1 k.succ (by simp)] at hb; simp at hb
            · rw [hk0 k.castSucc (by simp)] at ha; simp at ha
            · exact heq
          let p : Fin (m + 1) → V := fun j ↦
            if j.1 ≤ k.1 then (q j.castSucc).1 else (q j.succ).1
          refine Or.inr (Or.inr ⟨k, p, mem_connectivePathComplex_one_iff.mpr fun s ↦ ?_, ?_⟩)
          · by_cases hsk : s.1 < k.1
            · rw [show p s.castSucc = _ from ite_eq_left (by simp [hsk.le]),
                show p s.succ = _ from ite_eq_left (by simp [Nat.succ_le_of_lt hsk]),
                ← Fin.succ_castSucc]
              rcases step_connectiveBoxProd hG (hq s.castSucc) with
                ⟨_, _, hst⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩
              · exact hst
              · rw [hk0 s.castSucc.castSucc (by simp; omega)] at ha; simp at ha
              · rw [hk0 s.castSucc.succ (by simp [Fin.val_succ]; omega)] at hb; simp at hb
            · by_cases hse : s.1 = k.1
              · have hp1 : p s.castSucc = (q s.succ.castSucc).1 := by
                  rw [show p s.castSucc = _ from ite_eq_left (by simp [hse]),
                    show s.castSucc = k from Fin.ext (by simp [hse]), hcross,
                    show k.succ = s.succ.castSucc from Fin.ext (by simp [hse])]
                rw [hp1, show p s.succ = _ from ite_eq_right (by simp [hse])]
                rcases step_connectiveBoxProd hG (hq s.succ) with
                  ⟨ha, _, _⟩ | ⟨_, _, hst⟩ | ⟨ha, _, _⟩ <;>
                  [(rw [hk1 s.succ.castSucc (by simp [hse])] at ha; simp at ha); exact hst;
                    (rw [hk1 s.succ.castSucc (by simp [hse])] at ha; simp at ha)]
              · rw [show p s.castSucc = _ from ite_eq_right (by simp; omega), Fin.succ_castSucc,
                  show p s.succ = _ from ite_eq_right (by simp; omega)]
                rcases step_connectiveBoxProd hG (hq s.succ) with
                  ⟨ha, _, _⟩ | ⟨_, _, hst⟩ | ⟨ha, _, _⟩ <;>
                  [(rw [hk1 s.succ.castSucc (by simp; omega)] at ha; simp at ha); exact hst;
                    (rw [hk1 s.succ.castSucc (by simp; omega)] at ha; simp at ha)]
          · ext i
            · by_cases hik : i.1 ≤ k.1
              · rw [prismPath_apply_le _ _ hik]; dsimp only [p]; rw [ite_eq_left hik]
                exact congrArg (fun idx ↦ (q idx).1) (Fin.ext rfl)
              · have hgt : k.1 < i.1 := Nat.lt_of_not_le hik
                rw [prismPath_apply_gt _ _ hgt]; dsimp only [p]
                by_cases hi_eq : i.1 = k.1 + 1
                · rw [ite_eq_left (by simp [hi_eq])]
                  have hi_k : i = k.succ := Fin.ext hi_eq
                  have hsub_k : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).castSucc = k.castSucc :=
                    Fin.ext (by simp [hi_eq])
                  exact (congrArg (fun idx ↦ (q idx).1) hi_k).trans
                    (hcross.symm.trans (congrArg (fun idx ↦ (q idx).1) hsub_k.symm))
                · rw [ite_eq_right (by simp; omega)]
                  exact congrArg (fun idx ↦ (q idx).1) (Fin.ext (by simp; omega))
            · by_cases hik : i.1 ≤ k.1
              · rw [prismPath_apply_le _ _ hik, hk0 i hik]
              · have hgt : k.1 < i.1 := Nat.lt_of_not_le hik
                rw [prismPath_apply_gt _ _ hgt, hk1 i hgt]

/-- Path-complex isomorphism $\mathfrak{C}^1(G \mathbin{\square} I_1) \cong
[\mathfrak{C}^1(G)]^{\uparrow}$ whenever all endpoint sets in $\mathbf{P}_{01}(G)$ are
subsingletons (including all digraphs viewed as directed hypergraphs). -/
def cylinderIsoConnectiveBoxProd_of_subsingleton_endpointSets {V : Type*} (G : DirHypergraph V)
    (hG : ∀ C ∈ G.endpointSets, C.Subsingleton) :
    (connectivePathComplex 1 (G.boxProd (lineDirHypergraphOne true))).Iso
      (connectivePathComplex 1 G).cylinder where
  hom := PathComplex.Hom.ofLe ((cylinder_eq_connectiveBoxProd_iff G).mpr hG).ge
  inv := cylinderToConnectiveBoxProd G
  inv_comp_hom := PathComplex.Hom.ext rfl
  hom_comp_inv := PathComplex.Hom.ext rfl

/-- An isomorphism of path complexes `P₁.Iso P₂` induces a bijection `P₁.paths n ≃ P₂.paths n` in
every degree `n : ℕ`. -/
def PathComplex.Iso.pathsEquiv {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (e : P₁.Iso P₂) (n : ℕ) : P₁.paths n ≃ P₂.paths n where
  toFun p := ⟨e.hom.mapVerts ∘ p.1, e.hom.map_paths p.2⟩
  invFun q := ⟨e.inv.mapVerts ∘ q.1, e.inv.map_paths q.2⟩
  left_inv p := Subtype.ext (funext fun i ↦
    congrFun (congrArg PathComplex.Hom.mapVerts e.inv_comp_hom) (p.1 i))
  right_inv q := Subtype.ext (funext fun i ↦
    congrFun (congrArg PathComplex.Hom.mapVerts e.hom_comp_inv) (q.1 i))

/-- Three-vertex multi-vertex directed hypergraph `({0}, {1, 2})` serving as a concrete
counterexample to isomorphism between $\mathfrak{C}^1(G \mathbin{\square} I_1)$ and
$[\mathfrak{C}^1(G)]^{\uparrow}$. -/
def lemma35CounterexampleG : DirHypergraph (Fin 3) := example32H

@[simp] theorem lemma35CounterexampleG_arrows :
    lemma35CounterexampleG.arrows = {({0}, {1, 2})} := rfl

private lemma lemma35CounterexampleG_endpointSets :
    lemma35CounterexampleG.endpointSets = {{0}, {1, 2}} := by
  ext C
  simp only [DirHypergraph.mem_endpointSets_iff, lemma35CounterexampleG_arrows,
    Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_insert_iff]
  exact ⟨by rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr rfl],
    by rintro (rfl | rfl) <;> [exact Or.inl ⟨{1, 2}, rfl, rfl⟩; exact Or.inr ⟨{0}, rfl, rfl⟩]⟩

/-- The path complex $\mathfrak{C}^1(\mathrm{lemma35CounterexampleG} \mathbin{\square} I_1)$ has
exactly `15` allowed elementary `1`-paths. -/
theorem ncard_paths_one_connectiveBoxProd_lemma35CounterexampleG :
    ((connectivePathComplex 1
      (lemma35CounterexampleG.boxProd (lineDirHypergraphOne true))).paths 1).ncard = 15 := by
  let S : Finset (Fin 2 → Fin 3 × Fin 2) := Finset.univ.filter fun q ↦
    q 0 = q 1 ∨
    ((q 0).2 = 0 ∧ (q 1).2 = 0 ∧ (q 0).1 = 0 ∧ ((q 1).1 = 1 ∨ (q 1).1 = 2)) ∨
    ((q 0).2 = 1 ∧ (q 1).2 = 1 ∧ (q 0).1 = 0 ∧ ((q 1).1 = 1 ∨ (q 1).1 = 2)) ∨
    ((q 0).2 = 0 ∧ (q 1).2 = 1 ∧ (((q 0).1 = 0 ∧ (q 1).1 = 0) ∨
      (((q 0).1 = 1 ∨ (q 0).1 = 2) ∧ ((q 1).1 = 1 ∨ (q 1).1 = 2))))
  have hEq : (connectivePathComplex 1
      (lemma35CounterexampleG.boxProd (lineDirHypergraphOne true))).paths 1 = (S : Set _) := by
    ext q; rw [mem_connectivePathComplex_one_iff]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S,
      Fin.forall_fin_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      mem_boxProd_lineDirHypergraphOne_true_arrows_iff, lemma35CounterexampleG_arrows,
      lemma35CounterexampleG_endpointSets, Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro (heq | ⟨_, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩, ha, hb⟩)
      · exact Or.inl heq
      · exact Or.inr (Or.inl ⟨ha.2, hb.2, ha.1, hb.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ha.2, hb.2, ha.1, hb.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha.2, hb.2, Or.inl ⟨ha.1, hb.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha.2, hb.2, Or.inr ⟨ha.1, hb.1⟩⟩))
    · rintro (heq | ⟨h2a, h2b, ha, hb⟩ | ⟨h2a, h2b, ha, hb⟩ | ⟨h2a, h2b, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
      · exact Or.inl heq
      · exact Or.inr ⟨_, Or.inl ⟨({0}, {1, 2}), rfl, rfl⟩, ⟨ha, h2a⟩, ⟨hb, h2b⟩⟩
      · exact Or.inr ⟨_, Or.inr (Or.inl ⟨({0}, {1, 2}), rfl, rfl⟩), ⟨ha, h2a⟩, ⟨hb, h2b⟩⟩
      · exact Or.inr ⟨_, Or.inr (Or.inr ⟨{0}, Or.inl rfl, rfl⟩), ⟨ha, h2a⟩, ⟨hb, h2b⟩⟩
      · exact Or.inr ⟨_, Or.inr (Or.inr ⟨{1, 2}, Or.inr rfl, rfl⟩), ⟨ha, h2a⟩, ⟨hb, h2b⟩⟩
  rw [hEq, Set.ncard_coe_finset]; decide

/-- The cylinder path complex $[\mathfrak{C}^1(\mathrm{lemma35CounterexampleG})]^{\uparrow}$ has
exactly `13` allowed elementary `1`-paths. -/
theorem ncard_paths_one_cylinder_lemma35CounterexampleG :
    ((connectivePathComplex 1 lemma35CounterexampleG).cylinder.paths 1).ncard = 13 := by
  let S : Finset (Fin 2 → Fin 3 × Fin 2) := Finset.univ.filter fun q ↦
    q 0 = q 1 ∨
    ((q 0).2 = 0 ∧ (q 1).2 = 0 ∧ (q 0).1 = 0 ∧ ((q 1).1 = 1 ∨ (q 1).1 = 2)) ∨
    ((q 0).2 = 1 ∧ (q 1).2 = 1 ∧ (q 0).1 = 0 ∧ ((q 1).1 = 1 ∨ (q 1).1 = 2)) ∨
    ((q 0).2 = 0 ∧ (q 1).2 = 1 ∧ (q 0).1 = (q 1).1)
  have hEq : (connectivePathComplex 1 lemma35CounterexampleG).cylinder.paths 1 = (S : Set _) := by
    ext q; rw [PathComplex.mem_cylinder_paths_succ]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩ | ⟨k, _, _, rfl⟩)
      · rcases (mem_connectivePathComplex_one_iff.mp hp) 0 with heq | ⟨e, he, ha, hb⟩
        · exact Or.inl (Prod.ext heq rfl)
        · rw [lemma35CounterexampleG_arrows, Set.mem_singleton_iff] at he; subst he
          exact Or.inr (Or.inl ⟨rfl, rfl, ha, hb⟩)
      · rcases (mem_connectivePathComplex_one_iff.mp hp) 0 with heq | ⟨e, he, ha, hb⟩
        · exact Or.inl (Prod.ext heq rfl)
        · rw [lemma35CounterexampleG_arrows, Set.mem_singleton_iff] at he; subst he
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha, hb⟩))
      · fin_cases k; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · rintro (heq | ⟨h2a, h2b, ha, hb⟩ | ⟨h2a, h2b, ha, hb⟩ | ⟨h2a, h2b, heq1⟩)
      · rcases fin_two_eq_zero_or_one (q 0).2 with h2 | h2
        · refine Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
            funext fun i ↦ ?_⟩
          · fin_cases r; exact Or.inl (congrArg Prod.fst heq)
          · fin_cases i
            · exact Prod.ext rfl h2
            · exact Prod.ext rfl ((congrArg Prod.snd heq).symm.trans h2)
        · refine Or.inr (Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
            funext fun i ↦ ?_⟩)
          · fin_cases r; exact Or.inl (congrArg Prod.fst heq)
          · fin_cases i
            · exact Prod.ext rfl h2
            · exact Prod.ext rfl ((congrArg Prod.snd heq).symm.trans h2)
      · refine Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
          funext fun i ↦ by fin_cases i <;> [exact Prod.ext rfl h2a; exact Prod.ext rfl h2b]⟩
        fin_cases r; exact Or.inr ⟨({0}, {1, 2}), rfl, ha, hb⟩
      · refine Or.inr (Or.inl ⟨fun i ↦ (q i).1, mem_connectivePathComplex_one_iff.mpr fun r ↦ ?_,
          funext fun i ↦ by fin_cases i <;> [exact Prod.ext rfl h2a; exact Prod.ext rfl h2b]⟩)
        fin_cases r; exact Or.inr ⟨({0}, {1, 2}), rfl, ha, hb⟩
      · exact Or.inr (Or.inr ⟨0, fun _ ↦ (q 0).1, by simp,
          funext fun i ↦ by fin_cases i <;> [exact Prod.ext rfl h2a; exact Prod.ext heq1.symm h2b]⟩)
  rw [hEq, Set.ncard_coe_finset]; decide

/-- There is no isomorphism of path complexes between
$\mathfrak{C}^1(\mathrm{lemma35CounterexampleG} \mathbin{\square} I_1)$ and
$[\mathfrak{C}^1(\mathrm{lemma35CounterexampleG})]^{\uparrow}$ (`15` vs `13` allowed `1`-paths). -/
theorem isEmpty_iso_connectiveBoxProd_cylinder_lemma35CounterexampleG :
    IsEmpty
      ((connectivePathComplex 1
        (lemma35CounterexampleG.boxProd (lineDirHypergraphOne true))).Iso
        (connectivePathComplex 1 lemma35CounterexampleG).cylinder) := by
  refine ⟨fun e ↦ ?_⟩
  have hbij := Nat.card_congr (e.pathsEquiv 1)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_paths_one_connectiveBoxProd_lemma35CounterexampleG,
    ncard_paths_one_cylinder_lemma35CounterexampleG] at hbij
  omega

end CylinderAndBoxProduct

/-! ## 6. Unconditional Homotopy Invariance of $H_*^{\mathbf{c}}(G; R)$ -/

section HomotopyInvariance

private lemma cylinderHomotopic_of_dir_true {V W : Type*} {G : DirHypergraph V}
    {H : DirHypergraph W} {f g : G.Hom H}
    (F : (G.boxProd (lineDirHypergraphOne true)).Hom H)
    (hf : F.comp (G.sliceZero true) = f) (hg : F.comp (G.sliceOne true) = g) :
    PathComplex.CylinderHomotopic (connectivePathComplexMap f) (connectivePathComplexMap g) :=
  ⟨(connectivePathComplexMap F).comp (cylinderToConnectiveBoxProd G),
    by rw [PathComplex.Hom.comp_assoc, cylinderToConnectiveBoxProd_comp_inlCylinder,
         ← connectivePathComplexMap_comp, hf],
    by rw [PathComplex.Hom.comp_assoc, cylinderToConnectiveBoxProd_comp_inrCylinder,
         ← connectivePathComplexMap_comp, hg]⟩

/-- One-step homotopic morphisms of directed hypergraphs induce homotopic morphisms on first
connective path complexes. -/
theorem connectivePathComplexMap_homotopic_of_oneStepHomotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : OneStepHomotopic f g) :
    PathComplex.Homotopic (connectivePathComplexMap f) (connectivePathComplexMap g) := by
  obtain ⟨dir, F, hf, hg⟩ := h
  cases dir
  · let F' : (G.boxProd (lineDirHypergraphOne true)).Hom H :=
      F.comp (DirHypergraph.Hom.boxProdMap (DirHypergraph.Hom.id G) (swapLineOneHom false))
    have hg' : F'.comp (G.sliceZero true) = g := by rw [← hg]; ext v; simp [F']
    have hf' : F'.comp (G.sliceOne true) = f := by rw [← hf]; ext v; simp [F']
    exact (cylinderHomotopic_of_dir_true F' hg' hf').homotopic.symm
  · exact (cylinderHomotopic_of_dir_true F hf hg).homotopic

/-- One-step homotopic morphisms of directed hypergraphs induce identical maps on first connective
path homology. -/
theorem connectivePathHomologyMap_eq_of_oneStepHomotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : OneStepHomotopic f g) (n : ℕ) :
    pathHomologyMap R (connectivePathComplexMap f) n =
      pathHomologyMap R (connectivePathComplexMap g) n :=
  pathHomologyMap_eq_of_homotopic R (connectivePathComplexMap_homotopic_of_oneStepHomotopic h) n

/-- Homotopic morphisms of directed hypergraphs induce homotopic morphisms on first connective path
complexes. -/
theorem connectivePathComplexMap_homotopic_of_homotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : Homotopic f g) :
    PathComplex.Homotopic (connectivePathComplexMap f) (connectivePathComplexMap g) := by
  rw [homotopic_iff_eqvGen_oneStepHomotopic] at h
  induction h with
  | rel _ _ hstep => exact connectivePathComplexMap_homotopic_of_oneStepHomotopic hstep
  | refl _ => exact PathComplex.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopic morphisms of directed hypergraphs induce identical `R`-linear maps on first
connective path homology $H_n^{\mathbf{c}}(-; R)$ for every degree `n`. -/
theorem connectivePathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : Homotopic f g) (n : ℕ) :
    pathHomologyMap R (connectivePathComplexMap f) n =
      pathHomologyMap R (connectivePathComplexMap g) n :=
  pathHomologyMap_eq_of_homotopic R (connectivePathComplexMap_homotopic_of_homotopic h) n

/-- Unconditional homotopy invariance of first connective path homology: homotopy-equivalent
directed hypergraphs `G` and `H` have isomorphic homology modules
$H_n^{\mathbf{c}}(G; R) \simeq_R H_n^{\mathbf{c}}(H; R)$ in every degree `n`. -/
noncomputable def firstConnectivePathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R]
    {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (h : HomotopyEquiv G H) (n : ℕ) :
    firstConnectivePathHomology R G n ≃ₗ[R] firstConnectivePathHomology R H n := by
  classical
  let f := h.choose
  let g := h.choose_spec.choose
  have hfg := connectivePathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.1 n
  have hgf := connectivePathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.2 n
  refine LinearEquiv.ofLinearMap
    (pathHomologyMap R (connectivePathComplexMap f) n)
    (pathHomologyMap R (connectivePathComplexMap g) n) ?_ ?_ <;>
  · rw [← pathHomologyMap_comp, ← connectivePathComplexMap_comp]
    first | rw [hfg] | rw [hgf]
    rw [connectivePathComplexMap_id, pathHomologyMap_id]

/-- Induced first connective path-homology functor
$H_n^{\mathbf{c}}(-; R) : {h}\mathcal{DH} \to \mathrm{Mod}_R$ descending to the homotopy category of
directed hypergraphs. -/
noncomputable def homotopyConnectiveHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    HomotopyDirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R :=
  CategoryTheory.Quotient.lift dirHypergraphHomRel.{u}
    (connectivePathComplexFunctor.{u} ⋙ pathHomologyFunctor.{u, v} R n)
    (fun _ _ _ _ h ↦ ModuleCat.hom_ext (connectivePathHomologyMap_eq_of_homotopic R h n))

/-- Natural isomorphism identifying `homotopyQuotientFunctor ⋙ homotopyConnectiveHomologyFunctor`
with the first connective path-homology functor on `DirHypergraphCat`. -/
noncomputable def homotopyConnectiveHomologyFunctorIsoLift (R : Type v) [CommRing R] (n : ℕ) :
    homotopyQuotientFunctor.{u} ⋙ homotopyConnectiveHomologyFunctor.{u, v} R n ≅
      connectivePathComplexFunctor.{u} ⋙ pathHomologyFunctor.{u, v} R n :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- Concrete multi-vertex instantiation of homotopy invariance on the non-isomorphic homotopy
equivalent $2 \to 2$ directed hypergraphs `G₀` (`4` vertices) and `H₀` (`6` vertices). -/
noncomputable def firstConnectivePathHomologyIso_G₀_H₀ (R : Type*) [CommRing R] (n : ℕ) :
    firstConnectivePathHomology R G₀ n ≃ₗ[R] firstConnectivePathHomology R H₀ n :=
  firstConnectivePathHomologyIso_of_homotopyEquiv R homotopyEquiv_G₀_H₀ n

end HomotopyInvariance

end Papers.arxiv_2109_09842
