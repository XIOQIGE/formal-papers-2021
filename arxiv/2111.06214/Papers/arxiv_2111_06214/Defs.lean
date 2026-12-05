module
/- Source paper attribution (adapted work): "A simplified proof of the Johansson-Molloy
   Theorem using the Rosenfeld counting method" by Anders Martinsson (2021),
   https://arxiv.org/abs/2111.06214.
   Copyright (c) 2021 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.Combinatorics.Domination.Contraction
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for the Rosenfeld Proof of the Johansson-Molloy Theorem

This module formalizes the foundational graph-coloring, list-coloring, and finite uniform
probability definitions of Anders Martinsson, *A simplified proof of the Johansson-Molloy
Theorem using the Rosenfeld counting method* (`arXiv:2111.06214`).

## Main declarations

* `Papers.arxiv_2111_06214.numColors`: the palette size
  `k = ⌈(1 + ε) * Δ / ln Δ⌉₊` (`main.tex:135`).
* `Papers.arxiv_2111_06214.defaultGrowthFactor`: the reference Rosenfeld growth factor
  `ℓ(Δ) = (ln Δ) ^ 2` (`main.tex:137`).
* `Papers.arxiv_2111_06214.properColorings`: the finite set `𝒞(G)` of proper `k`-colorings
  of `G` (`main.tex:135`).
* `Papers.arxiv_2111_06214.deleteVertex`, `deleteTwoVertices`, `deleteClosedNeighborhood`:
  the induced subgraphs `G - v`, `G - v - u`, and `G₀ = G - v - N(v)` (`main.tex:139, 152, 158`).
* `Papers.arxiv_2111_06214.availableColors`: the set `L_c(u)` of available colors for `u`
  not appearing in the colored neighborhood of `u` (`main.tex:146`).
* `Papers.arxiv_2111_06214.IsProperListColoring`, `IsChoosable`, `listChromaticNumber`:
  proper list colorings, `k`-choosability, and list chromatic number `χ_ℓ(G)` (`main.tex:130`).
* `Papers.arxiv_2111_06214.properListColoringsOn`, `availableListColorsOn`:
  finite-subset proper list colorings and available color sets used in the inductive counting
  argument, together with canonical equivalences to `SimpleGraph.Coloring`.
* `Papers.arxiv_2111_06214.uniformProb`, `uniformExpect`, `uniformVar`:
  uniform probability, expectation, and variance over finite sample spaces, with Markov's
  inequality, Chebyshev's inequality, and fiberwise total expectation.
-/

public section

namespace Papers.arxiv_2111_06214

open Finset SimpleGraph
open scoped BigOperators

universe u

/-! ### Palette size and Rosenfeld growth factor -/

/-- Number of colors `k = ⌈(1 + ε) * Δ / ln Δ⌉₊` from `main.tex:135`. -/
@[expose] noncomputable def numColors (ε : ℝ) (Δ : ℕ) : ℕ :=
  ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊

lemma le_cast_numColors (ε : ℝ) (Δ : ℕ) :
    (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤ (numColors ε Δ : ℝ) :=
  Nat.le_ceil _

/-- Concrete reference growth factor `ℓ(Δ) = (ln Δ) ^ 2` from `main.tex:137`. -/
@[expose] noncomputable def defaultGrowthFactor (Δ : ℕ) : ℝ :=
  (Real.log (Δ : ℝ)) ^ 2

lemma defaultGrowthFactor_nonneg (Δ : ℕ) : 0 ≤ defaultGrowthFactor Δ :=
  sq_nonneg _

lemma defaultGrowthFactor_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < defaultGrowthFactor Δ := by
  unfold defaultGrowthFactor
  apply sq_pos_of_pos
  apply Real.log_pos
  exact_mod_cast hΔ

/-! ### Induced subgraphs and proper colorings of `SimpleGraph` -/

/-- The finite set `𝒞(G)` of proper `k`-colorings of `G` (`main.tex:135`). -/
@[expose]
noncomputable def properColorings {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (G.Coloring (Fin k)) :=
  Finset.univ

@[simp]
theorem mem_properColorings {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : G.Coloring (Fin k)) : c ∈ properColorings G k :=
  Finset.mem_univ c

@[simp]
theorem card_properColorings {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    #(properColorings G k) = Fintype.card (G.Coloring (Fin k)) :=
  Finset.card_univ

/-- The vertex-deleted induced subgraph `G - v` (`main.tex:139`). -/
abbrev deleteVertex {V : Type u} (G : SimpleGraph V) (v : V) :
    SimpleGraph {x : V // x ≠ v} :=
  G.deleteVertex v

/-- The two-vertex-deleted induced subgraph `G - v - u` (`main.tex:152`). -/
@[expose] def deleteTwoVertices {V : Type u} (G : SimpleGraph V) (v u : V) :
    SimpleGraph {x : V // x ≠ v ∧ x ≠ u} :=
  G.induce {x : V | x ≠ v ∧ x ≠ u}

/-- The induced subgraph `G₀ := G - v - N(v)` obtained by deleting `v` and its neighborhood
(`main.tex:158`). -/
abbrev deleteClosedNeighborhood {V : Type u} (G : SimpleGraph V) (v : V) :
    SimpleGraph {x : V // x ∉ G.closedNeighborSet v} :=
  G.deleteClosedNeighborhood v

/-- Decidable adjacency on the two-vertex-deleted induced subgraph `deleteTwoVertices G v u`. -/
scoped instance instDecidableRelDeleteTwoVertices {V : Type u} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u : V) : DecidableRel (deleteTwoVertices G v u).Adj :=
  inferInstanceAs (DecidableRel (G.induce {x : V | x ≠ v ∧ x ≠ u}).Adj)

/-- Induced subgraphs inherit `n`-clique-freeness (in particular triangle-freeness `n = 3`). -/
theorem cliqueFree_induce {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hcf : G.CliqueFree n) (s : Set V) : (G.induce s).CliqueFree n :=
  hcf.comap (Embedding.induce s).isContained

theorem cliqueFree_deleteVertex {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hcf : G.CliqueFree n) (v : V) : (deleteVertex G v).CliqueFree n :=
  cliqueFree_induce hcf _

/-- Vertex degrees do not increase when passing to an induced subgraph. -/
theorem degree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] (x : s) :
    (G.induce s).degree x ≤ G.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.coe_injective.injOn
  intro y hy
  simpa using hy

/-- Maximum degree upper bounds pass to every induced subgraph. -/
theorem maxDegree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) (s : Set V) [Fintype s] :
    (G.induce s).maxDegree ≤ Δ := by
  apply maxDegree_le_of_forall_degree_le
  intro x
  exact (degree_induce_le G s x).trans ((G.degree_le_maxDegree x.1).trans hΔ)

/-! ### Available colors `L_c(u)` (`main.tex:146`) -/

/-- The set `L_c(u)` of available colors in `Fin k` for a vertex `u : V` under a partial proper
coloring `c` defined on `s ⊆ V`: all colors in `Fin k` not assigned to any colored neighbor of `u`
(`main.tex:146`, defined regardless of whether `u ∈ s`). -/
noncomputable def availableColors {V : Type u} (G : SimpleGraph V)
    {s : Set V} [Fintype s] {k : ℕ} (c : (G.induce s).Coloring (Fin k)) (u : V) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun col ↦ ∀ w : s, G.Adj u w.1 → c w ≠ col)

theorem mem_availableColors {V : Type u} (G : SimpleGraph V)
    {s : Set V} [Fintype s] {k : ℕ} (c : (G.induce s).Coloring (Fin k)) (u : V) (col : Fin k) :
    col ∈ availableColors G c u ↔ ∀ w : s, G.Adj u w.1 → c w ≠ col := by
  classical
  simp [availableColors]

theorem mem_availableColors_deleteVertex {V : Type u} (G : SimpleGraph V) (v : V)
    [Fintype {x : V // x ≠ v}] {k : ℕ}
    (c : (deleteVertex G v).Coloring (Fin k)) (u : V) (col : Fin k) :
    col ∈ availableColors G c u ↔ ∀ w : {x : V // x ≠ v}, G.Adj u w.1 → c w ≠ col :=
  mem_availableColors G c u col

theorem mem_availableColors_deleteClosedNeighborhood {V : Type u} (G : SimpleGraph V) (v : V)
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] {k : ℕ}
    (c : (deleteClosedNeighborhood G v).Coloring (Fin k)) (u : V) (col : Fin k) :
    col ∈ availableColors G c u ↔
      ∀ w : {x : V // x ∉ G.closedNeighborSet v}, G.Adj u w.1 → c w ≠ col :=
  mem_availableColors G c u col

/-! ### Proper list colorings and list chromatic number (`main.tex:130`) -/

/-- A map `c : V → α` is a proper `L`-list coloring of `G` if every vertex receives a color from
its assigned list `L v` and adjacent vertices receive distinct colors. -/
@[expose] def IsProperListColoring {V : Type u} {α : Type*} (G : SimpleGraph V)
    (L : V → Finset α) (c : V → α) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

theorem isProperListColoring_iff {V : Type u} {α : Type*} (G : SimpleGraph V)
    (L : V → Finset α) (c : V → α) :
    IsProperListColoring G L c ↔ (∀ v, c v ∈ L v) ∧ ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- A graph `G` is `k`-choosable (or `k`-list-colorable) if every list assignment giving each
vertex at least `k` colors admits a proper list coloring. -/
@[expose] def IsChoosable {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃α : Type u⦄ [DecidableEq α] (L : V → Finset α),
    (∀ v, k ≤ #(L v)) → ∃ c : V → α, IsProperListColoring G L c

theorem IsChoosable.mono {V : Type u} {G : SimpleGraph V} {k m : ℕ}
    (hkm : k ≤ m) (hk : IsChoosable G k) : IsChoosable G m := by
  intro α _ L hL
  exact hk L (fun v ↦ hkm.trans (hL v))

/-- Every `k`-choosable graph is `k`-colorable in the sense of `SimpleGraph.Colorable`. -/
theorem IsChoosable.colorable {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hk : IsChoosable G k) : G.Colorable k := by
  let L : V → Finset (ULift.{u} (Fin k)) :=
    fun _ ↦ Finset.univ.map Equiv.ulift.symm.toEmbedding
  have hL : ∀ v : V, k ≤ #(L v) := by
    intro v
    simp [L]
  obtain ⟨c, _, hproper⟩ := hk L hL
  refine ⟨Coloring.mk (fun v ↦ (c v).down) ?_⟩
  intro u v huv hEq
  apply hproper huv
  exact ULift.ext hEq

/-- Universe-polymorphic elimination for `IsChoosable` on finite graphs: a `k`-choosable finite
graph admits a proper `L`-list coloring for lists in an arbitrary universe `Type*`. -/
theorem IsChoosable.properListColoring_of_finite {V : Type u} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : IsChoosable G k)
    {β : Type*} (L : V → Finset β) (hL : ∀ v, k ≤ #(L v)) :
    ∃ c : V → β, IsProperListColoring G L c := by
  classical
  cases nonempty_fintype V
  let U : Finset β := Finset.univ.biUnion L
  let e : ↥U ≃ Fin #U := U.equivFin
  let emb : ↥U ↪ ULift.{u} (Fin #U) :=
    e.toEmbedding.trans Equiv.ulift.symm.toEmbedding
  have hmemU : ∀ (v : V) (x : β), x ∈ L v → x ∈ U := by
    intro v x hx
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩
  let mapVert : ∀ v : V, ↥(L v) ↪ ULift.{u} (Fin #U) :=
    fun v ↦
      { toFun := fun x ↦ emb ⟨x.1, hmemU v x.1 x.2⟩
        inj' := fun a b hab ↦
          Subtype.ext (congrArg (Subtype.val : ↥U → β) (emb.injective hab)) }
  let L' : V → Finset (ULift.{u} (Fin #U)) := fun v ↦ (L v).attach.map (mapVert v)
  have hcard : ∀ v : V, k ≤ #(L' v) := by
    intro v
    simp only [L', Finset.card_map, Finset.card_attach]
    exact hL v
  obtain ⟨c', hc'mem, hc'adj⟩ := hk L' hcard
  have hc'src : ∀ v : V, ∃ x : ↥(L v), mapVert v x = c' v := by
    intro v
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (hc'mem v)
    exact ⟨x, hx⟩
  refine ⟨fun v ↦ (Classical.choose (hc'src v)).1, ?_, ?_⟩
  · intro v
    exact (Classical.choose (hc'src v)).2
  · intro u v huv hEq
    dsimp only at hEq
    apply hc'adj huv
    have hu := Classical.choose_spec (hc'src u)
    have hv := Classical.choose_spec (hc'src v)
    rw [← hu, ← hv]
    simp only [mapVert]
    change emb ⟨(Classical.choose (hc'src u)).1, _⟩ =
      emb ⟨(Classical.choose (hc'src v)).1, _⟩
    exact congrArg emb (Subtype.ext hEq)

/-- The list chromatic number (choice number) `χ_ℓ(G)` valued in `ℕ∞` (matching the codomain
convention of `SimpleGraph.chromaticNumber`, so non-finitely-choosable graphs evaluate to `⊤`). -/
noncomputable def listChromaticNumber {V : Type u} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (IsChoosable G), (n : ℕ∞)

theorem IsChoosable.listChromaticNumber_le {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hk : IsChoosable G k) : listChromaticNumber G ≤ k := by
  unfold listChromaticNumber
  exact biInf_le (fun n : ℕ ↦ (n : ℕ∞)) hk

theorem chromaticNumber_le_listChromaticNumber {V : Type u} (G : SimpleGraph V) :
    G.chromaticNumber ≤ listChromaticNumber G := by
  unfold listChromaticNumber
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact hk.colorable.chromaticNumber_le

theorem listChromaticNumber_le_iff_isChoosable {V : Type u} {G : SimpleGraph V} {k : ℕ} :
    listChromaticNumber G ≤ k ↔ IsChoosable G k := by
  refine ⟨fun h ↦ ?_, IsChoosable.listChromaticNumber_le⟩
  have hne_top : listChromaticNumber G ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  have hex : ∃ m : ℕ, IsChoosable G m := by
    by_contra! hno
    apply hne_top
    simp [listChromaticNumber, hno]
  obtain ⟨m, hm⟩ := hex
  have hset_ne : { n : ℕ | IsChoosable G n }.Nonempty := ⟨m, hm⟩
  have hmin : IsChoosable G (sInf { n : ℕ | IsChoosable G n }) := Nat.sInf_mem hset_ne
  have hsInf_le : sInf { n : ℕ | IsChoosable G n } ≤ k := by
    have heq : listChromaticNumber G = (sInf { n : ℕ | IsChoosable G n } : ℕ) := by
      unfold listChromaticNumber
      rw [ENat.natCast_sInf]
      exact hset_ne
    rw [heq, Nat.cast_le] at h
    exact h
  exact hmin.mono hsInf_le

/-! ### Finite-subset list colorings for inductive Rosenfeld counting -/

/-- The `Finset` of proper `L`-list colorings of `G` restricted to a finite vertex subset `S`. -/
noncomputable def properListColoringsOn {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α) (S : Finset V) :
    Finset (↥S → α) := by
  classical
  exact (Fintype.piFinset (fun x : ↥S ↦ L x.1)).filter
    (fun c ↦ ∀ x y : ↥S, G.Adj x.1 y.1 → c x ≠ c y)

theorem mem_properListColoringsOn {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α) (S : Finset V) (c : ↥S → α) :
    c ∈ properListColoringsOn G L S ↔
      (∀ x : ↥S, c x ∈ L x.1) ∧ ∀ x y : ↥S, G.Adj x.1 y.1 → c x ≠ c y := by
  classical
  simp only [properListColoringsOn, Finset.mem_filter, Fintype.mem_piFinset]

/-- Restriction of a partial assignment on `S` to a subset `T ⊆ S`. -/
@[expose] def restrictColoringOn {V : Type u} {α : Type*} {T S : Finset V} (hTS : T ⊆ S)
    (c : ↥S → α) : ↥T → α :=
  fun x ↦ c ⟨x.1, hTS x.2⟩

theorem restrictColoringOn_apply {V : Type u} {α : Type*} {T S : Finset V} (hTS : T ⊆ S)
    (c : ↥S → α) (x : ↥T) :
    restrictColoringOn hTS c x = c ⟨x.1, hTS x.2⟩ :=
  rfl

theorem restrictColoringOn_mem {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α)
    {T S : Finset V} (hTS : T ⊆ S) {c : ↥S → α}
    (hc : c ∈ properListColoringsOn G L S) :
    restrictColoringOn hTS c ∈ properListColoringsOn G L T := by
  rw [mem_properListColoringsOn] at hc ⊢
  refine ⟨fun x ↦ hc.1 ⟨x.1, hTS x.2⟩, fun x y hxy ↦ hc.2 ⟨x.1, hTS x.2⟩ ⟨y.1, hTS y.2⟩ hxy⟩

/-- Available colors in `L u` for vertex `u : V` given a coloring `c` on `S : Finset V`
(`main.tex:146`, defined regardless of whether `u ∈ S`). -/
noncomputable def availableListColorsOn {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α) (S : Finset V)
    (c : ↥S → α) (u : V) : Finset α := by
  classical
  exact (L u).filter (fun col ↦ ∀ x : ↥S, G.Adj u x.1 → c x ≠ col)

theorem mem_availableListColorsOn {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α) (S : Finset V)
    (c : ↥S → α) (u : V) (col : α) :
    col ∈ availableListColorsOn G L S c u ↔
      col ∈ L u ∧ ∀ x : ↥S, G.Adj u x.1 → c x ≠ col := by
  classical
  simp only [availableListColorsOn, Finset.mem_filter]

/-- Equivalence between `properListColoringsOn G (fun _ ↦ univ) S` and proper `Fin k`-colorings
of the induced subgraph `G.induce s` whenever `S` and `s` have the same members. -/
noncomputable def properListColoringsOnConstEquiv {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (s : Set V) (hSs : ∀ x : V, x ∈ S ↔ x ∈ s) (k : ℕ) :
    { c // c ∈ properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k))) S } ≃
      (G.induce s).Coloring (Fin k) where
  toFun c :=
    Coloring.mk (fun x : s ↦ c.1 ⟨x.1, (hSs x.1).mpr x.2⟩) (by
      intro x y hxy
      exact ((mem_properListColoringsOn G _ S c.1).mp c.2).2
        ⟨x.1, (hSs x.1).mpr x.2⟩ ⟨y.1, (hSs y.1).mpr y.2⟩ hxy)
  invFun C :=
    ⟨fun x : ↥S ↦ C ⟨x.1, (hSs x.1).mp x.2⟩, by
      rw [mem_properListColoringsOn]
      refine ⟨fun _ ↦ Finset.mem_univ _, fun x y hxy ↦ ?_⟩
      exact C.valid hxy⟩
  left_inv c := by
    ext x
    rfl
  right_inv C := by
    ext x
    rfl

theorem card_properListColoringsOn_const_eq {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (s : Set V) [Fintype s] (hSs : ∀ x : V, x ∈ S ↔ x ∈ s) (k : ℕ) :
    #(properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k))) S) =
      Fintype.card ((G.induce s).Coloring (Fin k)) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (properListColoringsOnConstEquiv G S s hSs k)

theorem card_properColorings_eq_listOn_univ {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    #(properColorings G k) =
      #(properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k))) Finset.univ) := by
  rw [card_properColorings]
  let e : { c // c ∈ properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
      Finset.univ } ≃ G.Coloring (Fin k) :=
    { toFun := fun c ↦ Coloring.mk (fun x ↦ c.1 ⟨x, Finset.mem_univ x⟩) (by
        intro x y hxy
        exact ((mem_properListColoringsOn G _ Finset.univ c.1).mp c.2).2
          ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hxy)
      invFun := fun C ↦ ⟨fun x ↦ C x.1, by
        rw [mem_properListColoringsOn]
        exact ⟨fun _ ↦ Finset.mem_univ _, fun x y hxy ↦ C.valid hxy⟩⟩
      left_inv := fun c ↦ by
        ext x
        rfl
      right_inv := fun C ↦ by
        ext x
        rfl }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr e.symm

theorem card_properColorings_deleteVertex_eq_listOn_erase {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    #(properColorings (deleteVertex G v) k) =
      #(properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
        (Finset.univ.erase v)) := by
  simp only [card_properColorings, SimpleGraph.deleteVertex_def]
  symm
  apply card_properListColoringsOn_const_eq G (Finset.univ.erase v) {x : V | x ≠ v}
  intro x
  simp

theorem card_properColorings_deleteTwoVertices_eq_listOn {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v u : V) (k : ℕ) :
    #(properColorings (deleteTwoVertices G v u) k) =
      #(properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
        ((Finset.univ.erase v).erase u)) := by
  rw [card_properColorings, deleteTwoVertices]
  symm
  apply card_properListColoringsOn_const_eq G ((Finset.univ.erase v).erase u)
    {x : V | x ≠ v ∧ x ≠ u}
  intro x
  simp [and_comm]

theorem availableColors_eq_availableListColorsOn {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (s : Set V) [Fintype s]
    (hSs : ∀ x : V, x ∈ S ↔ x ∈ s) {k : ℕ}
    (c : { c // c ∈ properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k))) S })
    (u : V) :
    availableColors G (properListColoringsOnConstEquiv G S s hSs k c) u =
      availableListColorsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k))) S c.1 u := by
  ext col
  simp only [mem_availableColors, mem_availableListColorsOn, Finset.mem_univ, true_and]
  constructor
  · intro h x hux
    exact h ⟨x.1, (hSs x.1).mp x.2⟩ hux
  · intro h w huw
    exact h ⟨w.1, (hSs w.1).mpr w.2⟩ huw

/-- Canonical equivalence between `properListColoringsOn G (fun _ ↦ univ) (univ.erase v)` and
`(deleteVertex G v).Coloring (Fin k)`, avoiding cross-module unfolding of `deleteVertex`. -/
noncomputable def properListColoringsOnEraseEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    { c // c ∈ properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
        (Finset.univ.erase v) } ≃
      (deleteVertex G v).Coloring (Fin k) :=
  properListColoringsOnConstEquiv G (Finset.univ.erase v) {x : V | x ≠ v}
    (fun _ ↦ by simp) k

theorem availableColors_properListColoringsOnEraseEquiv {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (v : V) {k : ℕ}
    (c : { c // c ∈ properListColoringsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
        (Finset.univ.erase v) })
    (u : V) :
    availableColors G (properListColoringsOnEraseEquiv G v k c) u =
      availableListColorsOn G (fun _ : V ↦ (Finset.univ : Finset (Fin k)))
        (Finset.univ.erase v) c.1 u :=
  availableColors_eq_availableListColorsOn G (Finset.univ.erase v) {x : V | x ≠ v}
    (fun _ ↦ by simp) c u

/-! ### Finite uniform probability, expectation, and variance -/

/-- Uniform probability `ℙ(E) = |{ω ∈ Ω : E ω}| / |Ω|` on a finite sample space `Ω`. -/
noncomputable def uniformProb {β : Type*} (Ω : Finset β) (E : β → Prop) : ℝ := by
  classical
  exact (#(Ω.filter E) : ℝ) / (#Ω : ℝ)

/-- Uniform expectation `𝔼[f] = (∑ ω ∈ Ω, f ω) / |Ω|` on a finite sample space `Ω`. -/
@[expose] noncomputable def uniformExpect {β : Type*} (Ω : Finset β) (f : β → ℝ) : ℝ :=
  (∑ ω ∈ Ω, f ω) / (#Ω : ℝ)

/-- Uniform variance `Var(f) = 𝔼[(f - 𝔼[f])²]` on a finite sample space `Ω`. -/
noncomputable def uniformVar {β : Type*} (Ω : Finset β) (f : β → ℝ) : ℝ :=
  uniformExpect Ω (fun ω ↦ (f ω - uniformExpect Ω f) ^ 2)

lemma uniformProb_eq_card_filter_div {β : Type*} (Ω : Finset β) (E : β → Prop)
    [DecidablePred E] :
    uniformProb Ω E = (#(Ω.filter E) : ℝ) / (#Ω : ℝ) := by
  classical
  unfold uniformProb
  congr 3
  ext ω
  simp

lemma uniformProb_nonneg {β : Type*} (Ω : Finset β) (E : β → Prop) :
    0 ≤ uniformProb Ω E := by
  classical
  rw [uniformProb_eq_card_filter_div]
  positivity

lemma uniformProb_le_one {β : Type*} (Ω : Finset β) (E : β → Prop) :
    uniformProb Ω E ≤ 1 := by
  classical
  rw [uniformProb_eq_card_filter_div]
  by_cases hΩ : #Ω = 0
  · simp [hΩ]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ))]
    exact_mod_cast Finset.card_filter_le Ω E

lemma uniformProb_compl {β : Type*} {Ω : Finset β} (hΩ : Ω.Nonempty) (E : β → Prop) :
    uniformProb Ω (fun ω ↦ ¬ E ω) = 1 - uniformProb Ω E := by
  classical
  rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
  have hpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ.card_pos
  have hunion : Ω.filter (fun ω ↦ ¬ E ω) ∪ Ω.filter E = Ω := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (Ω.filter (fun ω ↦ ¬ E ω)) (Ω.filter E) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard : #(Ω.filter (fun ω ↦ ¬ E ω)) + #(Ω.filter E) = #Ω := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast : (#(Ω.filter (fun ω ↦ ¬ E ω)) : ℝ) = (#Ω : ℝ) - (#(Ω.filter E) : ℝ) := by
    have hcast0 : (#(Ω.filter (fun ω ↦ ¬ E ω)) : ℝ) + (#(Ω.filter E) : ℝ) = (#Ω : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hcast, sub_div, div_self hpos.ne']

lemma uniformProb_mono {β : Type*} (Ω : Finset β) {E F : β → Prop}
    (hEF : ∀ ω ∈ Ω, E ω → F ω) :
    uniformProb Ω E ≤ uniformProb Ω F := by
  classical
  rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hω).1,
      hEF ω (Finset.mem_filter.mp hω).1 (Finset.mem_filter.mp hω).2⟩)

lemma uniformProb_eq_uniformExpect_indicator {β : Type*} (Ω : Finset β) (E : β → Prop)
    [DecidablePred E] :
    uniformProb Ω E = uniformExpect Ω (fun ω ↦ if E ω then (1 : ℝ) else 0) := by
  rw [uniformProb_eq_card_filter_div]
  unfold uniformExpect
  congr 1
  simp [Finset.sum_boole]

lemma uniformExpect_nonneg {β : Type*} {Ω : Finset β} {f : β → ℝ}
    (hf : ∀ ω ∈ Ω, 0 ≤ f ω) : 0 ≤ uniformExpect Ω f := by
  unfold uniformExpect
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

lemma uniformExpect_mono {β : Type*} {Ω : Finset β} {f g : β → ℝ}
    (hfg : ∀ ω ∈ Ω, f ω ≤ g ω) : uniformExpect Ω f ≤ uniformExpect Ω g := by
  unfold uniformExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

lemma uniformExpect_const {β : Type*} {Ω : Finset β} (hΩ : Ω.Nonempty) (c : ℝ) :
    uniformExpect Ω (fun _ ↦ c) = c := by
  unfold uniformExpect
  have hpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ.card_pos
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos.ne']

lemma uniformExpect_add {β : Type*} (Ω : Finset β) (f g : β → ℝ) :
    uniformExpect Ω (fun ω ↦ f ω + g ω) = uniformExpect Ω f + uniformExpect Ω g := by
  unfold uniformExpect
  rw [Finset.sum_add_distrib, add_div]

lemma uniformExpect_sub {β : Type*} (Ω : Finset β) (f g : β → ℝ) :
    uniformExpect Ω (fun ω ↦ f ω - g ω) = uniformExpect Ω f - uniformExpect Ω g := by
  unfold uniformExpect
  rw [Finset.sum_sub_distrib, sub_div]

lemma uniformExpect_mul_const {β : Type*} (Ω : Finset β) (c : ℝ) (f : β → ℝ) :
    uniformExpect Ω (fun ω ↦ c * f ω) = c * uniformExpect Ω f := by
  unfold uniformExpect
  rw [← Finset.mul_sum, mul_div_assoc]

lemma uniformExpect_sum {β ι : Type*} (Ω : Finset β) (s : Finset ι) (f : ι → β → ℝ) :
    uniformExpect Ω (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, uniformExpect Ω (f i) := by
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Markov's inequality on a nonempty finite uniform sample space (`main.tex:154`). -/
theorem uniformProb_markov {β : Type*} {Ω : Finset β} (hΩ : Ω.Nonempty)
    {f : β → ℝ} (hf : ∀ ω ∈ Ω, 0 ≤ f ω) {b : ℝ} (hb : 0 < b) :
    uniformProb Ω (fun ω ↦ b ≤ f ω) ≤ uniformExpect Ω f / b := by
  classical
  rw [uniformProb_eq_card_filter_div]
  unfold uniformExpect
  have hpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ.card_pos
  rw [div_div, div_le_div_iff₀ hpos (mul_pos hpos hb)]
  have hsum : b * (#(Ω.filter (fun ω ↦ b ≤ f ω)) : ℝ) ≤ ∑ ω ∈ Ω, f ω := by
    calc
      b * (#(Ω.filter (fun ω ↦ b ≤ f ω)) : ℝ)
          = ∑ _ω ∈ Ω.filter (fun ω ↦ b ≤ f ω), b := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Ω.filter (fun ω ↦ b ≤ f ω), f ω := by
            apply Finset.sum_le_sum
            intro ω hω
            exact (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω ∈ Ω, f ω := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro ω hω _
            exact hf ω hω
  nlinarith

/-- Variance identity `Var(f) = 𝔼[f²] - (𝔼[f])²` (`main.tex:162`). -/
theorem uniformVar_eq_expect_sq_sub_sq_expect {β : Type*} {Ω : Finset β} (hΩ : Ω.Nonempty)
    (f : β → ℝ) :
    uniformVar Ω f = uniformExpect Ω (fun ω ↦ (f ω) ^ 2) - (uniformExpect Ω f) ^ 2 := by
  unfold uniformVar
  set μ := uniformExpect Ω f
  have hexp : ∀ ω, (f ω - μ) ^ 2 = (f ω) ^ 2 - (2 * μ * f ω - μ ^ 2) := by
    intro ω
    ring
  simp_rw [hexp]
  rw [uniformExpect_sub, uniformExpect_sub, uniformExpect_mul_const, uniformExpect_const hΩ]
  change uniformExpect Ω (fun ω ↦ (f ω) ^ 2) - (2 * μ * μ - μ ^ 2) =
    uniformExpect Ω (fun ω ↦ (f ω) ^ 2) - μ ^ 2
  ring

/-- Lower-tail Chebyshev inequality `ℙ(f ≤ 𝔼[f] - a) ≤ Var(f) / a²` (`main.tex:162`). -/
theorem uniformProb_chebyshev_lower {β : Type*} {Ω : Finset β} (hΩ : Ω.Nonempty)
    (f : β → ℝ) {a : ℝ} (ha : 0 < a) :
    uniformProb Ω (fun ω ↦ f ω ≤ uniformExpect Ω f - a) ≤ uniformVar Ω f / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hmono : uniformProb Ω (fun ω ↦ f ω ≤ uniformExpect Ω f - a) ≤
      uniformProb Ω (fun ω ↦ a ^ 2 ≤ (f ω - uniformExpect Ω f) ^ 2) := by
    apply uniformProb_mono
    intro ω _ hω
    nlinarith
  exact hmono.trans (uniformProb_markov hΩ (fun _ _ ↦ sq_nonneg _) ha2)

/-- Law of total expectation along fibers of any map `π : β → γ` (`main.tex:158`). -/
theorem uniformExpect_fiber_decomp {β γ : Type*} [DecidableEq γ]
    (Ω : Finset β) (π : β → γ) (f : β → ℝ) :
    ∑ g ∈ Ω.image π,
      uniformProb Ω (fun ω ↦ π ω = g) *
        uniformExpect (Ω.filter (fun ω ↦ π ω = g)) f =
      uniformExpect Ω f := by
  unfold uniformExpect
  have hterm : ∀ g ∈ Ω.image π,
      uniformProb Ω (fun ω ↦ π ω = g) *
        ((∑ ω ∈ Ω.filter (fun ω ↦ π ω = g), f ω) /
          (#(Ω.filter (fun ω ↦ π ω = g)) : ℝ)) =
        (∑ ω ∈ Ω.filter (fun ω ↦ π ω = g), f ω) / (#Ω : ℝ) := by
    intro g hg
    rw [uniformProb_eq_card_filter_div]
    obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.mp hg
    have hfg_pos : 0 < #(Ω.filter (fun ω ↦ π ω = π ω₀)) :=
      Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨hω₀, rfl⟩⟩
    have hfg_ne : (#(Ω.filter (fun ω ↦ π ω = π ω₀)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hfg_pos.ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (fun _ hω ↦ Finset.mem_image_of_mem π hω) f

end Papers.arxiv_2111_06214
