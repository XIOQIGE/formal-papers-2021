module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# k-Edge-Hamiltonian Graphs, k-Hamiltonian Graphs, and the s-Closure

This module formalizes linear forests, $k$-edge-Hamiltonian graphs, $k$-Hamiltonian graphs,
and the Bondy--Chvátal $s$-closure $\mathrm{cl}_s(G)$ on finite simple graphs, proving
Theorem 3.4 and its subsequent Remark from Yongtao Li and Yuejian Peng,
*Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or $k$-Hamiltonian*
(`arXiv:2109.01973`, final revised version 2021-12-20). All declarations live inside
`namespace Papers.arxiv_2109_01973`.

## Main declarations

* `IsLinearForest`: acyclic simple graphs with every neighborhood of cardinality at most `2`,
  with `_def`, `@[simp, grind =] _iff`, `anti`, `Iso.isLinearForest_iff`,
  `isLinearForest_iff_isAcyclic_and_degree_le_two`, and
  `exists_isHamiltonian_walk_of_connected_isLinearForest`.
* `HasHamCycleContaining`: predicate that `G` admits a Hamiltonian cycle containing every edge
  of `F`, with `_def` and `_iff`.
* `IsKEdgeHamiltonian`: every linear forest subgraph with at most `k` edges extends to a
  Hamiltonian cycle, with `_def`, `_iff`, `anti_k`, `Iso.isKEdgeHamiltonian_iff`,
  `isKEdgeHamiltonian_zero_iff_isHamiltonian`, `IsKEdgeHamiltonian.isHamiltonian`, and
  `isKEdgeHamiltonian_top`.
* `IsKHamiltonian`: deleting any vertex subset of cardinality at most `k` leaves a Hamiltonian
  induced subgraph, with `_def`, `_iff`, `mono`, `anti_k`, `Iso.isKHamiltonian_iff`,
  `isKHamiltonian_zero_iff_isHamiltonian`, `IsKHamiltonian.isHamiltonian`, and
  `isKHamiltonian_top`.
* `IsSClosed`, `sClosureStep`, `sClosure`: generalized $s$-closedness, one-step $s$-augmentation,
  and the canonical closure operator on `SimpleGraph V`, with
  `sClosure_card_eq_bondyChvatalClosure`, isomorphism covariance, and stabilization in
  `(Fintype.card V).choose 2` steps.
* `hasHamCycleContaining_of_sup_edge_ncard`, `hasHamCycleContaining_of_sClosure`,
  `isKEdgeHamiltonian_of_sup_edge_ncard`, `isKEdgeHamiltonian_of_sClosure`,
  `isKEdgeHamiltonian_sup_edge_zero_iff_ncard`, `isKEdgeHamiltonian_sClosure_zero_iff`,
  `isKHamiltonian_sup_edge_iff_ncard`, `isKHamiltonian_sClosure_iff`:
  single-pair and $(n + k)$-closure stability theorems for $k$-edge-Hamiltonicity and
  $k$-Hamiltonicity.
* `sClosure_eq_top_of_add_degree_ge`, `isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge`,
  `isKHamiltonian_of_minDegree_ge`: Ore-type degree-sum and Chartrand–Kapoor–Lick / Chvátal
  minimum-degree criteria for `sClosure (n + k) G = ⊤`, $k$-edge-Hamiltonicity, and
  $k$-Hamiltonicity.
* Concrete witnesses and counterexamples on `Fin 4` and `Fin 5`:
  `isKEdgeHamiltonian_cycleGraph_four_one`, `isKHamiltonian_completeGraph_fin_four_one`,
  `not_isKHamiltonian_cycleGraph_four_one`, `not_isKEdgeHamiltonian_cycleGraph_four_sup_edge`,
  `fiveVertexClosureCounterexample`, `exists_isKEdgeHamiltonian_and_not_sup_edge`, and
  `exists_isKEdgeHamiltonian_and_not_sClosure`.

## Source correspondence

* Section 2.1 (`k`-edge-Hamiltonian definition): `IsLinearForest`, `IsKEdgeHamiltonian`.
* Section 2.2 (`k`-Hamiltonian definition and Chartrand–Kapoor–Lick / Chvátal condition):
  `IsKHamiltonian`, `isKHamiltonian_of_minDegree_ge`.
* Section 3, `s`-closure definition (`\mathrm{cl}_s(G)`): `IsSClosed`, `sClosureStep`, `sClosure`.
* Section 3, Theorem 3.4: `isKEdgeHamiltonian_of_sClosure` and
  `isKEdgeHamiltonian_sClosure_zero_iff` (part (1)); `isKHamiltonian_sClosure_iff` (part (2)).
* Section 3, Remark following `\label{thm33}`: `sClosure_eq_top_of_add_degree_ge`,
  `isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge`.

## Formalization Notes

Statement discrepancy in Theorem 3.4(1), `arXiv:2109.01973` (2021-12-20):
the paper states that $G$ is $k$-edge-Hamiltonian if and only if $\mathrm{cl}_{n+k}(G)$ is
$k$-edge-Hamiltonian. While the backward implication ($\mathrm{cl}_{n+k}(G)$ is
$k$-edge-Hamiltonian $\implies G$ is $k$-edge-Hamiltonian) holds for all $n$ and $k$ (proved
here as `isKEdgeHamiltonian_of_sClosure`), and the full equivalence holds for $k = 0$
(`isKEdgeHamiltonian_sClosure_zero_iff`), the forward implication fails for $k \ge 1$ because
adding edges can create new linear forests that do not lie on any Hamiltonian cycle. Explicitly,
`fiveVertexClosureCounterexample` on `Fin 5` (`k = 1`, `n + k = 6`) is $1$-edge-Hamiltonian and
satisfies `deg 0 + deg 1 = 6`, yet joining `{0, 1}` produces its `6`-closure, which is not
$1$-edge-Hamiltonian (`SimpleGraph.edge 0 1` cannot extend to a 5-cycle). Similarly,
`IsKEdgeHamiltonian` is not monotone under spanning supergraphs for $k \ge 1$
(`not_isKEdgeHamiltonian_cycleGraph_four_sup_edge`).
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph

/-! ### 1. Linear Forests -/

section LinearForest
variable {V W : Type*}

/-- A simple graph `F` is a *linear forest* if it is acyclic and every vertex has neighborhood
cardinality at most `2` (every connected component is a path). -/
def IsLinearForest (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 2

/-- Definitional expansion of `IsLinearForest`. -/
theorem isLinearForest_def (F : SimpleGraph V) :
    IsLinearForest F = (F.IsAcyclic ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 2) := rfl

/-- Logical characterization of `IsLinearForest`. -/
@[simp, grind =] theorem isLinearForest_iff (F : SimpleGraph V) :
    IsLinearForest F ↔ F.IsAcyclic ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 2 := Iff.rfl

/-- The empty simple graph `⊥` is a linear forest. -/
theorem isLinearForest_bot : IsLinearForest (⊥ : SimpleGraph V) :=
  ⟨isAcyclic_bot, fun v ↦ by simp⟩

/-- A single-edge graph `SimpleGraph.edge u v` is a linear forest. -/
theorem isLinearForest_edge (u v : V) : IsLinearForest (edge u v) := by
  classical
  refine ⟨fun a c hc ↦ ?_, fun x ↦ ?_⟩
  · have hlen : 3 ≤ c.edges.length := by rw [Walk.length_edges]; exact hc.three_le_length
    have hsub : c.edges.toFinset ⊆ {s(u, v)} := fun e he ↦ by
      have hadj := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [edgeSet_edge] at hadj; exact Finset.mem_singleton.mpr hadj.1
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup] at hcard; omega
  · have hsub : (edge u v).neighborSet x ⊆ ({u, v} : Set V) := fun y hy ↦ by
      rw [mem_neighborSet, edge_adj] at hy; rcases hy.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    exact ((Set.ncard_le_ncard hsub ((Set.finite_singleton v).insert u)).trans
      (Set.ncard_insert_le u {v})).trans (by simp)

/-- Subgraph antimonotonicity on finite vertex types: every spanning subgraph of a finite linear
forest is a linear forest. -/
theorem IsLinearForest.anti [Finite V] {F₁ F₂ : SimpleGraph V} (hF : F₁ ≤ F₂)
    (hF₂ : IsLinearForest F₂) : IsLinearForest F₁ :=
  ⟨hF₂.1.anti hF, fun v ↦ (Set.ncard_le_ncard (neighborSet_mono hF v)).trans (hF₂.2 v)⟩

/-- Graph isomorphisms preserve `IsLinearForest`. -/
theorem Iso.isLinearForest_iff {F₁ : SimpleGraph V} {F₂ : SimpleGraph W} (e : F₁ ≃g F₂) :
    IsLinearForest F₁ ↔ IsLinearForest F₂ := by
  rw [Papers.arxiv_2109_01973.isLinearForest_iff,
    Papers.arxiv_2109_01973.isLinearForest_iff, e.isAcyclic_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · rw [← e.apply_symm_apply w, ← e.image_neighborSet (v := e.symm w),
      Set.ncard_image_of_injective _ e.injective]; exact h (e.symm w)
  · have hv := h (e v)
    rwa [← e.image_neighborSet (v := v), Set.ncard_image_of_injective _ e.injective] at hv

/-- On a finite vertex type, `F` is a linear forest if and only if it is acyclic and every vertex
has degree at most `2`. -/
theorem isLinearForest_iff_isAcyclic_and_degree_le_two [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : IsLinearForest F ↔ F.IsAcyclic ∧ ∀ v : V, F.degree v ≤ 2 := by
  simp_rw [isLinearForest_iff, ncard_neighborSet]

end LinearForest

/-! ### 2. k-Edge-Hamiltonian Graphs -/

section KEdgeHamiltonian

/-- A simple graph `G` satisfies `HasHamCycleContaining G F` if `G` admits a Hamiltonian cycle
containing every edge of `F`. -/
def HasHamCycleContaining {V : Type*} [DecidableEq V] (G F : SimpleGraph V) : Prop :=
  ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧ ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges

/-- Definitional expansion of `HasHamCycleContaining`. -/
theorem hasHamCycleContaining_def {V : Type*} [DecidableEq V] (G F : SimpleGraph V) :
    HasHamCycleContaining G F = (∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧
      ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges) := rfl

/-- Logical characterization of `HasHamCycleContaining`. -/
@[grind =] theorem hasHamCycleContaining_iff {V : Type*} [DecidableEq V] (G F : SimpleGraph V) :
    HasHamCycleContaining G F ↔ ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧
      ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges := Iff.rfl

/-- A simple graph `G` is *`k`-edge-Hamiltonian* if every linear forest subgraph `F ≤ G` with
at most `k` edges is contained in some Hamiltonian cycle of `G`. -/
def IsKEdgeHamiltonian {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ F : SimpleGraph V, F ≤ G → IsLinearForest F → F.edgeSet.ncard ≤ k →
    ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧ ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges

/-- Definitional expansion of `IsKEdgeHamiltonian`. -/
theorem isKEdgeHamiltonian_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKEdgeHamiltonian G k = (∀ F : SimpleGraph V, F ≤ G → IsLinearForest F →
      F.edgeSet.ncard ≤ k → ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧
        ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges) := rfl

/-- Logical characterization of `IsKEdgeHamiltonian`. -/
theorem isKEdgeHamiltonian_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKEdgeHamiltonian G k ↔ ∀ F : SimpleGraph V, F ≤ G → IsLinearForest F →
      F.edgeSet.ncard ≤ k → ∃ (a : V) (c : G.Walk a a), c.IsHamiltonianCycle ∧
        ∀ ⦃u v : V⦄, F.Adj u v → s(u, v) ∈ c.edges := Iff.rfl

/-- Antimonotonicity in `k`: every `k₂`-edge-Hamiltonian graph is `k₁`-edge-Hamiltonian whenever
`k₁ ≤ k₂`. -/
theorem IsKEdgeHamiltonian.anti_k {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hG : IsKEdgeHamiltonian G k₂) : IsKEdgeHamiltonian G k₁ :=
  fun F hFG hFlf hcard ↦ hG F hFG hFlf (hcard.trans hk)

private lemma isKEdgeHamiltonian_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (hG : IsKEdgeHamiltonian G k) : IsKEdgeHamiltonian H k := by
  intro F hFH hFlf hcard
  let F' : SimpleGraph V := F.comap e
  have hF'edge : F.edgeSet = Sym2.map e '' F'.edgeSet := by
    ext x; induction x using Sym2.ind with
    | h w₁ w₂ =>
      simp only [mem_edgeSet, Set.mem_image, Sym2.exists]
      refine ⟨fun hadj ↦ ⟨e.symm w₁, e.symm w₂, by simp [F', hadj], by simp⟩, ?_⟩
      rintro ⟨v₁, v₂, hv, hmk⟩
      rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hv, hv.symm]
  have hF'card : F'.edgeSet.ncard ≤ k := by
    rwa [hF'edge, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] at hcard
  obtain ⟨a, c, hc, hmem⟩ := hG F' (fun u v huv ↦ e.map_adj_iff.mp (hFH huv))
    ((Iso.isLinearForest_iff (Iso.comap e.toEquiv F)).mpr hFlf) hF'card
  refine ⟨e a, c.map e.toHom, hc.map e.bijective, fun u v huv ↦ ?_⟩
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(e.symm u, e.symm v), hmem (by simpa [F'] using huv), by simp⟩

/-- Graph isomorphisms preserve `IsKEdgeHamiltonian`. -/
theorem Iso.isKEdgeHamiltonian_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsKEdgeHamiltonian G k ↔ IsKEdgeHamiltonian H k :=
  ⟨isKEdgeHamiltonian_of_iso e, isKEdgeHamiltonian_of_iso e.symm⟩

/-- Every `k`-edge-Hamiltonian graph on a finite vertex type is Hamiltonian. -/
theorem IsKEdgeHamiltonian.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKEdgeHamiltonian G k) : G.IsHamiltonian := fun _ ↦ by
  obtain ⟨a, c, hc, _⟩ := hG ⊥ bot_le isLinearForest_bot (by simp); exact ⟨a, c, hc⟩

/-- On a finite vertex type of cardinality at least `3`, `0`-edge-Hamiltonicity is equivalent to
Hamiltonicity. -/
theorem isKEdgeHamiltonian_zero_iff_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) : IsKEdgeHamiltonian G 0 ↔ G.IsHamiltonian := by
  refine ⟨IsKEdgeHamiltonian.isHamiltonian, fun hG F _ _ hcard ↦ ?_⟩
  have hbot : F = ⊥ := by
    rw [← edgeSet_eq_empty]
    exact (Set.ncard_eq_zero (Set.toFinite F.edgeSet)).mp (Nat.le_zero.mp hcard)
  subst hbot; obtain ⟨a, c, hc⟩ := hG (by omega); exact ⟨a, c, hc, fun _ _ h ↦ h.elim⟩

/-- For `k = 0`, `IsKEdgeHamiltonian` is monotone under spanning supergraphs. -/
theorem IsKEdgeHamiltonian.mono_zero {V : Type*} [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) (hG₁ : IsKEdgeHamiltonian G₁ 0) : IsKEdgeHamiltonian G₂ 0 :=
  fun F _ _ hcard ↦ by
    obtain ⟨a, c, hc, _⟩ := hG₁ ⊥ bot_le isLinearForest_bot (by simp)
    have hV : Finite V := hc.finite
    have hbot : F = ⊥ := by
      rw [← edgeSet_eq_empty]
      exact (Set.ncard_eq_zero (Set.toFinite F.edgeSet)).mp (Nat.le_zero.mp hcard)
    subst hbot; exact ⟨a, c.mapLe h, hc.map Function.bijective_id, fun _ _ hbot ↦ hbot.elim⟩

/-- Every connected finite linear forest admits a Hamiltonian path. -/
theorem exists_isHamiltonian_walk_of_connected_isLinearForest {V : Type*} [DecidableEq V]
    [Finite V] {T : SimpleGraph V} (hconn : T.Connected) (hT : IsLinearForest T) :
    ∃ (a b : V) (p : T.Walk a b), p.IsHamiltonian := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  refine ⟨a, b, p, hp.isHamiltonian_of_mem fun w ↦ ?_⟩
  by_contra hw
  obtain ⟨q, _⟩ := hconn.exists_isPath w a
  let Pset : Finset V := p.support.toFinset
  obtain ⟨z, B, _, _, hzP, hBnot, _⟩ := Walk.exists_eq_append_of_exists_mem_support Pset q
    ⟨a, q.end_mem_support, by simp [Pset]⟩
  have hBnil : ¬ B.Nil := fun hnil ↦ hw (hnil.eq ▸ (by simpa [Pset] using hzP))
  let y := B.penultimate
  have hy_adj : T.Adj y z := B.adj_penultimate hBnil
  have hy_not_p : y ∉ p.support := by
    have := hBnot y (B.penultimate_mem_dropLast_support hBnil |> List.mem_of_mem_dropLast) hy_adj.ne
    simpa [Pset] using this
  obtain ⟨i, hiz, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (by simpa [Pset] using hzP)
  by_cases hi0 : i = 0
  · subst hi0; rw [Walk.getVert_zero] at hiz; subst hiz
    have hlen := hmax y b (Walk.cons hy_adj p) (hp.cons hy_not_p)
    rw [Walk.length_cons] at hlen; omega
  · by_cases hil : i = p.length
    · subst hil; rw [Walk.getVert_length] at hiz; subst hiz
      have hlen := hmax a y (p.concat hy_adj.symm) (hp.concat hy_not_p hy_adj.symm)
      rw [Walk.length_concat] at hlen; omega
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hi_lt : i < p.length := Nat.lt_of_le_of_ne hi_le hil
      let u₁ := p.getVert (i - 1); let u₂ := p.getVert (i + 1)
      have hu₁ : T.Adj z u₁ := by
        rw [← hiz]; have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel hi1] at hstep; exact hstep.symm
      have hu₂ : T.Adj z u₂ := hiz ▸ p.adj_getVert_succ hi_lt
      have hu₁_ne_u₂ : u₁ ≠ u₂ := fun heq ↦ by
        have := hp.getVert_injOn (by simp; omega : i - 1 ≤ p.length)
          (by simp; omega : i + 1 ≤ p.length) heq; omega
      have hu₁_ne_y : u₁ ≠ y := fun heq ↦ hy_not_p (heq ▸ p.getVert_mem_support (i - 1))
      have hu₂_ne_y : u₂ ≠ y := fun heq ↦ hy_not_p (heq ▸ p.getVert_mem_support (i + 1))
      have hsub : ({u₁, u₂, y} : Set V) ⊆ T.neighborSet z := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl; exacts [hu₁, hu₂, hy_adj.symm]
      have hcard3 : ({u₁, u₂, y} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hu₁_ne_u₂, hu₁_ne_y]), Set.ncard_pair hu₂_ne_y]
      have hle2 := hT.2 z
      have h3le := hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      omega

private lemma exists_connected_isLinearForest_le {V : Type*} [Finite V] [Nonempty V]
    {F : SimpleGraph V} (hF : IsLinearForest F) :
    ∃ T : SimpleGraph V, F ≤ T ∧ T.Connected ∧ IsLinearForest T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices haux : ∀ d : ℕ, ∀ F₀ : SimpleGraph V,
      IsLinearForest F₀ → Fintype.card V - 1 - F₀.edgeSet.ncard ≤ d →
      ∃ T : SimpleGraph V, F₀ ≤ T ∧ T.Connected ∧ IsLinearForest T from
    haux (Fintype.card V - 1 - F.edgeSet.ncard) F hF le_rfl
  intro d
  induction d with
  | zero =>
    intro F₀ hF₀ _
    have hcard_le : F₀.edgeSet.ncard + 1 ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hF₀.1.ncard_edgeSet_add_one_le_card
    have hconn : F₀.Connected := by
      have heq := hF₀.1.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_eq_fintype_card (α := V)] at heq
      exact card_connectedComponent_eq_one_iff.mp (by omega)
    exact ⟨F₀, le_rfl, hconn, hF₀⟩
  | succ d ih =>
    intro F₀ hF₀ hd
    by_cases hconn : F₀.Connected
    · exact ⟨F₀, le_rfl, hconn, hF₀⟩
    · let _ : Fintype F₀.ConnectedComponent := Fintype.ofFinite _
      have hnot_one : Fintype.card F₀.ConnectedComponent ≠ 1 := by
        rw [← Nat.card_eq_fintype_card, ne_eq, card_connectedComponent_eq_one_iff]; exact hconn
      have hcc_pos : 0 < Fintype.card F₀.ConnectedComponent := Fintype.card_pos
      have hcc_nontriv : Nontrivial F₀.ConnectedComponent :=
        Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨C₁, C₂, hCne⟩ := exists_pair_ne F₀.ConnectedComponent
      have hdeg_le_one : ∀ C : F₀.ConnectedComponent, ∃ v : V,
          C = F₀.connectedComponentMk v ∧ (F₀.neighborSet v).ncard ≤ 1 := fun C ↦ by
        have hT := hF₀.1.isTree_connectedComponent C
        have : Nonempty C.supp := C.nonempty_supp.to_subtype
        obtain ⟨⟨v, hv⟩, hvdeg⟩ := hT.isAcyclic.exists_degree_le_one
        have hCv : C = F₀.connectedComponentMk v := (C.mem_supp_iff v).mp hv |>.symm
        have hsub : (F₀.neighborSet v) ⊆ Subtype.val '' C.toSimpleGraph.neighborSet ⟨v, hv⟩ := by
          intro w hw
          have hwC : w ∈ C.supp := (C.mem_supp_iff w).mpr
            ((ConnectedComponent.sound hw.reachable).symm.trans hCv.symm)
          exact ⟨⟨w, hwC⟩, hw, rfl⟩
        have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
          (Set.ncard_image_of_injective _ Subtype.val_injective)
        rw [ncard_neighborSet (G := C.toSimpleGraph)] at hle
        exact ⟨v, hCv, hle.trans hvdeg⟩
      obtain ⟨u, hCu, hu_deg⟩ := hdeg_le_one C₁
      obtain ⟨v, hCv, hv_deg⟩ := hdeg_le_one C₂
      have hnreach : ¬ F₀.Reachable u v := fun hr ↦
        hCne (hCu.trans ((ConnectedComponent.sound hr).trans hCv.symm))
      have huv : u ≠ v := fun h ↦ hnreach (h ▸ Reachable.refl u)
      have hnotadj : ¬ F₀.Adj u v := fun hadj ↦ hnreach hadj.reachable
      let F₁ := F₀ ⊔ edge u v
      have hF₁_acyc : F₁.IsAcyclic := hF₀.1.sup_edge_of_not_reachable hnreach
      have hF₁_deg : ∀ w : V, (F₁.neighborSet w).ncard ≤ 2 := fun w ↦ by
        by_cases hwu : w = u
        · have hsub : F₁.neighborSet w ⊆ insert v (F₀.neighborSet w) := fun x hx ↦ by
            rw [mem_neighborSet, sup_adj, edge_adj] at hx
            rcases hx with h | ⟨⟨hw1, hx1⟩ | ⟨hw1, hx1⟩, hne⟩
            · exact .inr h
            · rw [hx1]; exact .inl rfl
            · exact absurd (hwu.symm.trans hw1) huv
          exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (Set.ncard_insert_le _ _)).trans (by rw [hwu]; omega)
        · by_cases hwv : w = v
          · have hsub : F₁.neighborSet w ⊆ insert u (F₀.neighborSet w) := fun x hx ↦ by
              rw [mem_neighborSet, sup_adj, edge_adj] at hx
              rcases hx with h | ⟨⟨hw1, hx1⟩ | ⟨hw1, hx1⟩, hne⟩
              · exact .inr h
              · exact absurd (hwv.symm.trans hw1) huv.symm
              · rw [hx1]; exact .inl rfl
            exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              (Set.ncard_insert_le _ _)).trans (by rw [hwv]; omega)
          · have heq : F₁.neighborSet w = F₀.neighborSet w := by
              ext x; simp only [mem_neighborSet, F₁, sup_adj, edge_adj]; tauto
            rw [heq]; exact hF₀.2 w
      have hcard_lt : F₀.edgeSet.ncard < F₁.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (F₀.lt_sup_edge u v huv hnotadj))
      have hcard_F₁ : F₁.edgeSet.ncard + 1 ≤ Fintype.card V := by
        simpa [Nat.card_eq_fintype_card] using hF₁_acyc.ncard_edgeSet_add_one_le_card
      obtain ⟨T, hF₁T, hTconn, hTlf⟩ := ih F₁ ⟨hF₁_acyc, hF₁_deg⟩ (by omega)
      exact ⟨T, le_sup_left.trans hF₁T, hTconn, hTlf⟩

/-- Every complete graph on at least `3` vertices is `k`-edge-Hamiltonian for every `k : ℕ`. -/
theorem isKEdgeHamiltonian_top {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hn : 3 ≤ Fintype.card V) : IsKEdgeHamiltonian (⊤ : SimpleGraph V) k := fun F _ hFlf _ ↦ by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, hFT, hTconn, hTlf⟩ := exists_connected_isLinearForest_le hFlf
  obtain ⟨a, b, p, hp⟩ := exists_isHamiltonian_walk_of_connected_isLinearForest hTconn hTlf
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  have hab : a ≠ b := fun heq ↦ by
    subst heq; rw [(Walk.isPath_iff_nil.mp hp.isPath).length_eq_zero] at hlen; omega
  have hT_edges : p.edges.toFinset = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))) ?_
    rw [List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup, Walk.length_edges, hlen]
    have htree_card := (⟨hTconn, hTlf.1⟩ : T.IsTree).card_edgeFinset; omega
  let c : (⊤ : SimpleGraph V).Walk b b := Walk.cons (by simp [hab.symm]) (p.mapLe le_top)
  have hc_cyc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp.isPath.mapLe le_top, fun hmem ↦ ?_⟩
    rw [Walk.edges_mapLe_eq_edges, Sym2.eq_swap] at hmem
    have hsnd := hp.isPath.eq_snd_of_mem_edges hmem
    have hinj := hp.isPath.getVert_injOn (by omega : 1 ≤ p.length) (le_refl p.length)
      (by simpa [Walk.snd] using hsnd.symm.trans (Walk.getVert_length p).symm)
    omega
  have hc_len : c.length = Fintype.card V := by
    simp only [c, Walk.length_cons, Walk.length_mapLe, hlen]; omega
  refine ⟨b, c, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc_cyc, hc_len⟩,
    fun u v huv ↦ ?_⟩
  have he_T : s(u, v) ∈ T.edgeFinset := mem_edgeFinset.mpr (hFT huv)
  rw [← hT_edges, List.mem_toFinset] at he_T
  simp [c, Walk.edges_cons, he_T]

end KEdgeHamiltonian

/-! ### 3. k-Hamiltonian Graphs -/

section KHamiltonian
variable {V W : Type*}

private lemma isHamiltonian_congr_fintype {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (f₁ f₂ : Fintype α) : @IsHamiltonian α _ f₁ G ↔ @IsHamiltonian α _ f₂ G := by
  cases Subsingleton.elim f₁ f₂; rfl

private lemma isHamiltonian_iff_of_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHamiltonian ↔ H.IsHamiltonian := by
  refine ⟨fun hG hW ↦ ?_, fun hH hV ↦ ?_⟩
  · obtain ⟨a, c, hc⟩ := hG (by rwa [e.card_eq]); exact ⟨e a, c.map e.toHom, hc.map e.bijective⟩
  · obtain ⟨b, c, hc⟩ := hH (by rwa [← e.card_eq])
    exact ⟨e.symm b, c.map e.symm.toHom, hc.map e.symm.bijective⟩

/-- A finite simple graph `G` is *`k`-Hamiltonian* if for every subset `S ⊆ V` of cardinality
at most `k`, the induced subgraph `G.induce Sᶜ` is Hamiltonian. -/
def IsKHamiltonian [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Set V, S.ncard ≤ k →
    let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
    (G.induce Sᶜ).IsHamiltonian

/-- Definitional expansion of `IsKHamiltonian`. -/
theorem isKHamiltonian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKHamiltonian G k = (∀ S : Set V, S.ncard ≤ k →
      let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
      (G.induce Sᶜ).IsHamiltonian) := rfl

/-- Logical characterization of `IsKHamiltonian` with respect to any `Fintype` instance on `Sᶜ`. -/
theorem isKHamiltonian_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKHamiltonian G k ↔
      ∀ (S : Set V) [Fintype ↥Sᶜ], S.ncard ≤ k → (G.induce Sᶜ).IsHamiltonian := by
  refine ⟨fun h S inst hS ↦ ?_, fun h S hS ↦ @h S (Fintype.ofFinite _) hS⟩
  have h0 := h S hS; rwa [isHamiltonian_congr_fintype inst (Fintype.ofFinite _)]

/-- Monotonicity of `IsKHamiltonian` under spanning supergraphs. -/
theorem IsKHamiltonian.mono [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (h : G₁ ≤ G₂) (hG₁ : IsKHamiltonian G₁ k) : IsKHamiltonian G₂ k := fun S hS ↦
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
  (hG₁ S hS).mono fun _ _ hadj ↦ h hadj

/-- Antimonotonicity in `k`: every `k₂`-Hamiltonian graph is `k₁`-Hamiltonian whenever
`k₁ ≤ k₂`. -/
theorem IsKHamiltonian.anti_k [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hG : IsKHamiltonian G k₂) : IsKHamiltonian G k₁ :=
  fun S hS ↦ hG S (hS.trans hk)

private lemma isKHamiltonian_of_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (hG : IsKHamiltonian G k) :
    IsKHamiltonian H k := fun S hS ↦ by
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
  let T : Set V := e.symm '' S
  have hT : T.ncard ≤ k := by rwa [Set.ncard_image_of_injective _ e.symm.injective]
  have hbij : Set.BijOn e Tᶜ Sᶜ := by
    refine ⟨fun x hx hmem ↦ hx ⟨e x, hmem, e.symm_apply_apply x⟩, e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, fun hmem ↦ ?_, e.apply_symm_apply y⟩⟩
    obtain ⟨w, hw, heqw⟩ := hmem; exact hy (e.symm.injective heqw ▸ hw)
  let _ : Fintype ↥Tᶜ := Fintype.ofFinite _
  exact (isHamiltonian_iff_of_iso (e.induce hbij)).mp (hG T hT)

/-- Graph isomorphisms preserve `IsKHamiltonian`. -/
theorem Iso.isKHamiltonian_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsKHamiltonian G k ↔ IsKHamiltonian H k :=
  ⟨isKHamiltonian_of_iso e, isKHamiltonian_of_iso e.symm⟩

/-- Every `k`-Hamiltonian graph is Hamiltonian. -/
theorem IsKHamiltonian.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKHamiltonian G k) : G.IsHamiltonian := by
  let _ : Fintype ↥(∅ : Set V)ᶜ := Fintype.ofFinite _
  let e : G.induce (∅ : Set V)ᶜ ≃g G :=
    { toEquiv := Equiv.subtypeUnivEquiv fun x ↦ by simp, map_rel_iff' := Iff.rfl }
  exact (isHamiltonian_iff_of_iso e).mp (hG ∅ (by simp))

/-- A finite simple graph is `0`-Hamiltonian if and only if it is Hamiltonian. -/
theorem isKHamiltonian_zero_iff_isHamiltonian [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsKHamiltonian G 0 ↔ G.IsHamiltonian := by
  refine ⟨IsKHamiltonian.isHamiltonian, fun hG S hS ↦ ?_⟩
  have hS0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (Nat.le_zero.mp hS)
  subst hS0
  let _ : Fintype ↥(∅ : Set V)ᶜ := Fintype.ofFinite _
  let e : G.induce (∅ : Set V)ᶜ ≃g G :=
    { toEquiv := Equiv.subtypeUnivEquiv fun x ↦ by simp, map_rel_iff' := Iff.rfl }
  exact (isHamiltonian_iff_of_iso e).mpr hG

/-- Every complete graph on at least `k + 3` vertices is `k`-Hamiltonian. -/
theorem isKHamiltonian_top [Fintype V] [DecidableEq V] {k : ℕ} (hn : k + 3 ≤ Fintype.card V) :
    IsKHamiltonian (⊤ : SimpleGraph V) k := fun S hS ↦ by
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
  have hsum : S.ncard + (Sᶜ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hcard_compl : 3 ≤ Fintype.card ↥Sᶜ := by
    have hnc : (Sᶜ : Set V).ncard = Fintype.card ↥Sᶜ := by rw [← Set.fintypeCard_eq_ncard]
    omega
  rw [induce_top]; exact isHamiltonian_top hcard_compl

end KHamiltonian

/-! ### 4. The Generalized s-Closure -/

section SClosure
variable {V : Type*}

/-- A simple graph `G` is *`s`-closed* if any two distinct vertices whose neighborhood
cardinalities sum to at least `s` are adjacent in `G`. -/
def IsSClosed (s : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v

/-- Definitional expansion of `IsSClosed`. -/
theorem isSClosed_def (s : ℕ) (G : SimpleGraph V) : IsSClosed s G = (∀ ⦃u v : V⦄,
    u ≠ v → s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v) := rfl

/-- Logical characterization of `IsSClosed`. -/
@[grind =] theorem isSClosed_iff (s : ℕ) (G : SimpleGraph V) : IsSClosed s G ↔ ∀ ⦃u v : V⦄,
    u ≠ v → s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v := Iff.rfl

/-- Characterization of `IsSClosed` in terms of `SimpleGraph.degree`. -/
theorem isSClosed_iff_degree [Fintype V] (s : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSClosed s G ↔ ∀ ⦃u v : V⦄, u ≠ v → s ≤ G.degree u + G.degree v → G.Adj u v := by
  simp_rw [isSClosed_iff, ncard_neighborSet]

/-- The complete graph `⊤` is `s`-closed for every `s`. -/
@[simp] theorem isSClosed_top (s : ℕ) : IsSClosed s (⊤ : SimpleGraph V) :=
  fun _ _ huv _ ↦ (top_adj _ _).mpr huv

/-- Arbitrary infima of `s`-closed spanning graphs on a finite vertex type are `s`-closed. -/
theorem isSClosed_sInf [Finite V] {s : ℕ} {S : Set (SimpleGraph V)}
    (hS : ∀ H ∈ S, IsSClosed s H) : IsSClosed s (sInf S) := fun u v huv hdeg ↦
  sInf_adj.mpr ⟨fun H hHS ↦ hS H hHS huv (hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) u))
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) v)))), huv⟩

/-- `(Fintype.card V)`-closedness coincides with Bondy--Chvátal closedness. -/
theorem isSClosed_card_iff_isBondyChvatalClosed [Fintype V] (G : SimpleGraph V) :
    IsSClosed (Fintype.card V) G ↔ G.IsBondyChvatalClosed := by
  rw [isSClosed_iff, isBondyChvatalClosed_iff]

/-- The *one-step `s`-closure augmentation* of `G`, joining distinct vertices `u` and `v` iff
they are adjacent in `G` or their neighborhood cardinalities sum to at least `s`. -/
def sClosureStep (s : ℕ) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp Adj.symm (by rw [add_comm]; exact id)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `sClosureStep`. -/
theorem sClosureStep_def (s : ℕ) (G : SimpleGraph V) : sClosureStep s G = SimpleGraph.mk
    (fun u v ↦ u ≠ v ∧ (G.Adj u v ∨ s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard))
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Adj.symm (by rw [add_comm]; exact id)⟩⟩
    ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Adjacency characterization of `sClosureStep`. -/
@[simp, grind =] theorem sClosureStep_adj (s : ℕ) (G : SimpleGraph V) (u v : V) :
    (sClosureStep s G).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ∨ s ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) := Iff.rfl

/-- Adjacency in `sClosureStep s G` expressed in terms of `G.degree`. -/
theorem sClosureStep_adj_iff_degree [Fintype V] (s : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (sClosureStep s G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ s ≤ G.degree u + G.degree v) := by
  rw [sClosureStep_adj, ncard_neighborSet, ncard_neighborSet]

/-- Decidable adjacency on `sClosureStep s G` induced by decidable equality and adjacency. -/
instance instDecidableRelSClosureStep [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (sClosureStep s G).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (G.Adj u v ∨ s ≤ G.degree u + G.degree v))
    (sClosureStep_adj_iff_degree s G u v).symm

/-- Every simple graph is a spanning subgraph of its one-step `s`-closure augmentation. -/
theorem le_sClosureStep (s : ℕ) (G : SimpleGraph V) : G ≤ sClosureStep s G :=
  fun _ _ hadj ↦ ⟨G.ne_of_adj hadj, .inl hadj⟩

/-- The one-step `s`-closure operator is monotone on finite `SimpleGraph V`. -/
@[gcongr, mono] theorem sClosureStep_mono [Finite V] (s : ℕ) {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : sClosureStep s G₁ ≤ sClosureStep s G₂ := fun u v huv ↦ by
  rw [sClosureStep_adj] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun hadj ↦ h hadj) fun hdeg ↦ hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono h u)) (Set.ncard_le_ncard (neighborSet_mono h v)))⟩

/-- Fixed points of `sClosureStep s` are precisely `s`-closed graphs. -/
@[simp] theorem sClosureStep_eq_self_iff (s : ℕ) (G : SimpleGraph V) :
    sClosureStep s G = G ↔ IsSClosed s G :=
  ⟨fun heq _ _ huv hdeg ↦ heq ▸ (sClosureStep_adj s G _ _).mpr ⟨huv, .inr hdeg⟩,
    fun hcl ↦ le_antisymm (fun _ _ h ↦ h.2.elim id (hcl h.1)) (le_sClosureStep s G)⟩

/-- The one-step `s`-closure augmentation of the complete graph `⊤` is `⊤`. -/
@[simp] theorem sClosureStep_top (s : ℕ) : sClosureStep s (⊤ : SimpleGraph V) = ⊤ :=
  (sClosureStep_eq_self_iff s ⊤).mpr (isSClosed_top s)

/-- `sClosureStep (Fintype.card V) G` agrees with `G.bondyChvatalStep`. -/
theorem sClosureStep_card_eq_bondyChvatalStep [Fintype V] (G : SimpleGraph V) :
    sClosureStep (Fintype.card V) G = G.bondyChvatalStep := by
  ext u v; rw [sClosureStep_adj, bondyChvatalStep_adj]

/-- The canonical *`s`-closure* operator on `SimpleGraph V` for a finite vertex type `V`. -/
noncomputable def sClosure [Finite V] (s : ℕ) : ClosureOperator (SimpleGraph V) :=
  ClosureOperator.ofCompletePred (IsSClosed s) fun _ hS ↦ isSClosed_sInf hS

/-- Definitional expansion of `sClosure`. -/
theorem sClosure_def [Finite V] (s : ℕ) : (sClosure (V := V) s) =
    ClosureOperator.ofCompletePred (IsSClosed s) (fun _ hS ↦ isSClosed_sInf hS) := rfl

/-- `sClosure s G` equals the infimum of all `s`-closed spanning supergraphs of `G`. -/
theorem sClosure_apply_eq_sInf [Finite V] (s : ℕ) (G : SimpleGraph V) :
    sClosure s G = sInf {H : SimpleGraph V | G ≤ H ∧ IsSClosed s H} :=
  le_antisymm (le_sInf fun _ ⟨hGH, hH⟩ ↦ (sClosure s).closure_min hGH hH)
    (sInf_le ⟨(sClosure s).le_closure G, (sClosure s).isClosed_closure G⟩)

/-- For every graph `G`, `sClosure s G` is `s`-closed. -/
@[simp] theorem isSClosed_sClosure [Finite V] (s : ℕ) (G : SimpleGraph V) :
    IsSClosed s (sClosure s G) := (sClosure s).isClosed_closure G

/-- Extensivity of the `s`-closure: `G ≤ sClosure s G`. -/
theorem le_sClosure [Finite V] (s : ℕ) (G : SimpleGraph V) : G ≤ sClosure s G :=
  (sClosure s).le_closure G

/-- Minimality of the `s`-closure among `s`-closed supergraphs of `G`. -/
theorem sClosure_le_of_isSClosed [Finite V] {s : ℕ} {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : IsSClosed s H) : sClosure s G ≤ H := (sClosure s).closure_min hGH hH

/-- Universal property of `sClosure s` with respect to `s`-closed graphs. -/
theorem sClosure_le_iff [Finite V] {s : ℕ} {G H : SimpleGraph V} (hH : IsSClosed s H) :
    sClosure s G ≤ H ↔ G ≤ H := ClosureOperator.IsClosed.closure_le_iff hH

/-- Monotonicity of `sClosure s`. -/
@[gcongr, mono] theorem sClosure_mono [Finite V] (s : ℕ) {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    sClosure s G₁ ≤ sClosure s G₂ := (sClosure s).monotone h

/-- Idempotence of `sClosure s`. -/
theorem sClosure_idem [Finite V] (s : ℕ) (G : SimpleGraph V) :
    sClosure s (sClosure s G) = sClosure s G := (sClosure s).idempotent G

/-- A graph equals its `s`-closure if and only if it is `s`-closed. -/
@[simp] theorem sClosure_eq_self_iff [Finite V] (s : ℕ) (G : SimpleGraph V) :
    sClosure s G = G ↔ IsSClosed s G := ((sClosure s).isClosed_iff (x := G)).symm

/-- The `s`-closure of `⊤` is `⊤`. -/
theorem sClosure_top [Finite V] (s : ℕ) : sClosure s (⊤ : SimpleGraph V) = ⊤ :=
  (sClosure s).closure_top

/-- One step of `s`-closure augmentation stays inside `sClosure s G`. -/
theorem sClosureStep_le_sClosure [Finite V] (s : ℕ) (G : SimpleGraph V) :
    sClosureStep s G ≤ sClosure s G :=
  (sClosureStep_mono s (le_sClosure s G)).trans_eq
    ((sClosureStep_eq_self_iff s _).mpr (isSClosed_sClosure s G))

/-- Applying `sClosure s` after `sClosureStep s` yields the same closure. -/
@[simp] theorem sClosure_sClosureStep [Finite V] (s : ℕ) (G : SimpleGraph V) :
    sClosure s (sClosureStep s G) = sClosure s G :=
  le_antisymm (sClosure_le_of_isSClosed (sClosureStep_le_sClosure s G) (isSClosed_sClosure s G))
    (sClosure_mono s (le_sClosureStep s G))

/-- Iterating `sClosureStep s` stays bounded above by `sClosure s G`. -/
theorem iterate_sClosureStep_le_sClosure [Finite V] (s : ℕ) (G : SimpleGraph V) (k : ℕ) :
    (sClosureStep s)^[k] G ≤ sClosure s G := by
  induction k with
  | zero => exact le_sClosure s G
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (sClosureStep_mono s ih).trans_eq
      ((sClosureStep_eq_self_iff s _).mpr (isSClosed_sClosure s G))

/-- **Finite stabilization of `s`-closure augmentation**: iterating `sClosureStep s` at least
`(Fintype.card V).choose 2` times stabilizes at `sClosure s G`. -/
theorem iterate_sClosureStep_eq_sClosure [Fintype V] (s : ℕ) (G : SimpleGraph V) {m : ℕ}
    (hm : (Fintype.card V).choose 2 ≤ m) : (sClosureStep s)^[m] G = sClosure s G := by
  have hex : ∃ t ≤ (Fintype.card V).choose 2,
      sClosureStep s ((sClosureStep s)^[t] G) = (sClosureStep s)^[t] G := by
    by_contra! hne
    have hlt_step : ∀ k ≤ (Fintype.card V).choose 2,
        ((sClosureStep s)^[k] G).edgeSet.ncard <
          ((sClosureStep s)^[k + 1] G).edgeSet.ncard := fun k hk ↦ by
      rw [Function.iterate_succ_apply']
      exact Set.ncard_lt_ncard <| edgeSet_ssubset_edgeSet.mpr <|
        lt_of_le_of_ne (le_sClosureStep s _) (hne k hk).symm
    have hge : ∀ k ≤ (Fintype.card V).choose 2 + 1,
        k ≤ ((sClosureStep s)^[k] G).edgeSet.ncard := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_le := Nat.le_of_succ_le_succ hk
        exact Nat.succ_le_of_lt ((ih (Nat.le_succ_of_le hk_le)).trans_lt (hlt_step k hk_le))
    have htop := hge ((Fintype.card V).choose 2 + 1) le_rfl
    have hub : ((sClosureStep s)^[(Fintype.card V).choose 2 + 1] G).edgeSet.ncard ≤
        (Fintype.card V).choose 2 := by
      classical
      let H := (sClosureStep s)^[(Fintype.card V).choose 2 + 1] G
      let _ : DecidableRel H.Adj := Classical.decRel H.Adj
      rw [← Set.fintypeCard_eq_ncard, card_edgeSet]; exact card_edgeFinset_le_card_choose_two
    omega
  obtain ⟨t, ht, hfix⟩ := hex
  have hstab : ∀ d : ℕ, (sClosureStep s)^[t + d] G = (sClosureStep s)^[t] G := fun d ↦ by
    induction d with | zero => simp | succ d ih => rw [← add_assoc, iterate_succ_apply', ih, hfix]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (ht.trans hm); rw [hstab d]
  refine le_antisymm (iterate_sClosureStep_le_sClosure s G t)
    (sClosure_le_of_isSClosed ?_ ((sClosureStep_eq_self_iff s _).mp hfix))
  have hmono : Monotone fun k ↦ (sClosureStep s)^[k] G := monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']; exact le_sClosureStep s _
  exact hmono (Nat.zero_le t)

/-- When `s = Fintype.card V`, `sClosure (Fintype.card V)` agrees with `bondyChvatalClosure`. -/
theorem sClosure_card_eq_bondyChvatalClosure [Fintype V] :
    (sClosure (V := V) (Fintype.card V)) = bondyChvatalClosure :=
  ClosureOperator.ext_isClosed _ _ fun G ↦ by
    change IsSClosed (Fintype.card V) G ↔ G.IsBondyChvatalClosed
    exact isSClosed_card_iff_isBondyChvatalClosed G

end SClosure

private lemma ncard_neighborSet_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (f v)).ncard := by
  rw [← f.image_neighborSet, Set.ncard_image_of_injective _ f.injective]

section SClosureIso
variable {V W : Type*}

/-- Graph isomorphisms preserve `s`-closedness. -/
theorem Iso.isSClosed_iff {s : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsSClosed s G ↔ IsSClosed s H := by
  refine ⟨fun hG u v huv hdeg ↦ ?_, fun hH u v huv hdeg ↦ ?_⟩
  · have h1 := ncard_neighborSet_iso' f.symm u; have h2 := ncard_neighborSet_iso' f.symm v
    simpa using f.map_adj_iff.mpr (hG (f.symm.injective.ne huv) (by omega))
  · have h1 := ncard_neighborSet_iso' f u; have h2 := ncard_neighborSet_iso' f v
    exact f.map_adj_iff.mp (hH (f.injective.ne huv) (by omega))

/-- Pulling back along a vertex bijection preserves `s`-closedness. -/
@[simp] theorem isSClosed_comap_equiv (s : ℕ) (e : V ≃ W) (H : SimpleGraph W) :
    IsSClosed s (H.comap e) ↔ IsSClosed s H := Iso.isSClosed_iff (Iso.comap e H)

/-- Pushing forward along a vertex bijection preserves `s`-closedness. -/
@[simp] theorem isSClosed_map_equiv (s : ℕ) (e : V ≃ W) (G : SimpleGraph V) :
    IsSClosed s (G.map e) ↔ IsSClosed s G := Iso.isSClosed_iff (Iso.map e G).symm

/-- `sClosureStep` commutes with pulling back along a bijection of vertex types. -/
theorem sClosureStep_comap_equiv (s : ℕ) (e : V ≃ W) (H : SimpleGraph W) :
    sClosureStep s (H.comap e) = (sClosureStep s H).comap e := by
  let iso := Iso.comap e H; ext u v
  simp only [sClosureStep_adj, comap_adj, e.injective.ne_iff]
  rw [ncard_neighborSet_iso' iso u, ncard_neighborSet_iso' iso v]; rfl

/-- `sClosureStep` commutes with pushing forward along a bijection of vertex types. -/
theorem sClosureStep_map_equiv (s : ℕ) (e : V ≃ W) (G : SimpleGraph V) :
    sClosureStep s (G.map e.toEmbedding) = (sClosureStep s G).map e.toEmbedding := by
  rw [← G.comap_symm e, ← (sClosureStep s G).comap_symm e]
  exact sClosureStep_comap_equiv s e.symm G

variable [Finite V] [Finite W]

/-- `sClosure` commutes with pulling back along a bijection of vertex types. -/
theorem sClosure_comap_equiv (s : ℕ) (e : V ≃ W) (H : SimpleGraph W) :
    sClosure s (H.comap e) = (sClosure s H).comap e := by
  refine le_antisymm (sClosure_le_of_isSClosed
    (comap_monotone e.toEmbedding (le_sClosure s H))
    ((isSClosed_comap_equiv s e _).mpr (isSClosed_sClosure s H))) ?_
  have hclosed : IsSClosed s ((sClosure s (H.comap e)).comap e.symm) :=
    (isSClosed_comap_equiv s e.symm _).mpr (isSClosed_sClosure s (H.comap e))
  have hle : H ≤ (sClosure s (H.comap e)).comap e.symm := fun u v huv ↦ by
    simpa using le_sClosure s (H.comap e) (by simpa using huv : (H.comap e).Adj _ _)
  intro u v huv; simpa using sClosure_le_of_isSClosed hle hclosed huv

/-- `sClosure` commutes with pushing forward along a bijection of vertex types. -/
theorem sClosure_map_equiv (s : ℕ) (e : V ≃ W) (G : SimpleGraph V) :
    sClosure s (G.map e.toEmbedding) = (sClosure s G).map e.toEmbedding := by
  rw [← G.comap_symm e, ← (sClosure s G).comap_symm e]
  exact sClosure_comap_equiv s e.symm G

/-- Any graph isomorphism `G ≃g H` lifts canonically to an isomorphism
`sClosure s G ≃g sClosure s H` with the same underlying vertex bijection. -/
noncomputable def sClosureIso (s : ℕ) {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    sClosure s G ≃g sClosure s H where
  __ := f.toEquiv
  map_rel_iff' {u v} := by
    have hG : G = H.comap f.toEquiv := by ext x y; exact f.map_adj_iff.symm
    conv_rhs => rw [hG, sClosure_comap_equiv]
    rfl

/-- Forward vertex evaluation of `sClosureIso`. -/
@[simp] theorem sClosureIso_apply (s : ℕ) {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) : sClosureIso s f v = f v := rfl

/-- Inverse vertex evaluation of `sClosureIso`. -/
@[simp] theorem sClosureIso_symm_apply (s : ℕ) {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (w : W) : (sClosureIso s f).symm w = f.symm w := rfl

/-- Graph isomorphism covariance of `sClosure`: pushing `sClosure s G` forward along the
underlying equivalence of `f : G ≃g H` yields `sClosure s H`. -/
theorem sClosure_iso_equiv (s : ℕ) {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    (sClosure s G).map f.toEquiv.toEmbedding = sClosure s H := by
  rw [← sClosure_map_equiv]; congr 1; ext u v
  rw [← G.comap_symm f.toEquiv, comap_adj]; exact f.symm.map_adj_iff

end SClosureIso

/-! ### 5. Closure Stability Theorems (Theorem 3.4 & Remark) -/

section StabilityTheorems

private lemma edges_subset_of_notMem_sup_edge {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : (G ⊔ edge u v).Walk x y) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep; exact (he hep).elim

variable {V : Type*} [Fintype V]

private lemma card_ge_add_four_of_ncard_sum {G : SimpleGraph V} {u v : V} {k : ℕ}
    (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hdeg : Fintype.card V + k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    k + 4 ≤ Fintype.card V := by
  have hsub_u : G.neighborSet u ⊆ ({u, v} : Set V)ᶜ := fun w hw ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(G.ne_of_adj hw).symm, fun h ↦ hnot (h ▸ hw)⟩
  have hsub_v : G.neighborSet v ⊆ ({u, v} : Set V)ᶜ := fun w hw ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hnot (h ▸ hw.symm), (G.ne_of_adj hw).symm⟩
  have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
  have hcompl : ({u, v} : Set V).ncard + ({u, v} : Set V)ᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hcu := Set.ncard_le_ncard hsub_u (Set.toFinite _)
  have hcv := Set.ncard_le_ncard hsub_v (Set.toFinite _)
  omega

omit [Fintype V] in
private lemma exists_walk_containing_of_sup_edge [DecidableEq V] {G F : SimpleGraph V} {u v : V}
    (hFG : F ≤ G) (hnot : ¬ G.Adj u v)
    (c : (G ⊔ edge u v).Walk v v) (hc : c.IsHamiltonianCycle) (he : s(u, v) ∈ c.edges)
    (hFc : ∀ ⦃x y : V⦄, F.Adj x y → s(x, y) ∈ c.edges) :
    ∃ p : G.Walk u v, p.IsHamiltonian ∧ ∀ ⦃x y : V⦄, F.Adj x y → s(x, y) ∈ p.edges := by
  have he' : s(v, u) ∈ c.edges := by rwa [Sym2.eq_swap]
  have hne_edge : ∀ ⦃x y : V⦄, F.Adj x y → s(x, y) ≠ s(u, v) := fun x y hxy heq ↦ by
    have hGxy : G.Adj x y := hFG hxy
    rw [← G.mem_edgeSet, heq, G.mem_edgeSet] at hGxy; exact hnot hGxy
  rcases hc.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
    hsnd | hpen
  · have hnd := hc.isCycle.edges_nodup
    rw [← c.cons_tail_eq hc.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
    have hnotmem : s(u, v) ∉ c.tail.edges :=
      (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c.snd)) ▸ hnd.1
    let p₀ : (G ⊔ edge u v).Walk u v := c.tail.copy hsnd.symm rfl
    have htr := edges_subset_of_notMem_sup_edge p₀ (by rwa [Walk.edges_copy])
    refine ⟨p₀.transfer G htr, (hc.isHamiltonian_tail.copy hsnd.symm rfl).transfer htr,
      fun x y hxy ↦ ?_⟩
    rw [Walk.edges_transfer, Walk.edges_copy]
    have hc_mem := hFc hxy
    rw [← c.cons_tail_eq hc.not_nil, Walk.edges_cons, List.mem_cons] at hc_mem
    refine hc_mem.resolve_left ?_; rw [← hsnd, Sym2.eq_swap]
    exact fun h ↦ hne_edge hxy (by simpa [Sym2.eq_swap] using h)
  · have hnd := hc.isCycle.edges_nodup
    rw [← c.concat_dropLast (c.adj_penultimate hc.not_nil), Walk.edges_concat,
      List.nodup_concat] at hnd
    have hnotmem : s(u, v) ∉ c.dropLast.edges :=
      (by rw [← hpen] : s(u, v) = s(c.penultimate, v)) ▸ hnd.1
    let p₀ : (G ⊔ edge u v).Walk u v := c.dropLast.reverse.copy hpen.symm rfl
    have htr := edges_subset_of_notMem_sup_edge p₀
      (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
    refine ⟨p₀.transfer G htr,
      (hc.isHamiltonian_dropLast.reverse.copy hpen.symm rfl).transfer htr,
      fun x y hxy ↦ ?_⟩
    rw [Walk.edges_transfer, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    have hc_mem := hFc hxy
    rw [← c.concat_dropLast (c.adj_penultimate hc.not_nil), Walk.edges_concat,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at hc_mem
    refine hc_mem.resolve_right ?_; rw [← hpen]; exact hne_edge hxy

private lemma isHamiltonianCycle_containing_of_walk [DecidableEq V] {G F : SimpleGraph V}
    {u v : V} {k : ℕ} (hk4 : k + 4 ≤ Fintype.card V)
    (hdeg : Fintype.card V + k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hFk : F.edgeSet.ncard ≤ k) (p : G.Walk u v) (hp : p.IsHamiltonian)
    (hFp : ∀ ⦃x y : V⦄, F.Adj x y → s(x, y) ∈ p.edges) :
    ∃ c : G.Walk u u, c.IsHamiltonianCycle ∧ ∀ ⦃x y : V⦄, F.Adj x y → s(x, y) ∈ c.edges := by
  classical
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  let m := p.length
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
  let B : Finset (Fin m) := Finset.univ.filter fun i ↦ G.Adj (p.getVert i.val) v
  let C : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ F.Adj (p.getVert i.val) (p.getVert (i.val + 1))
  have hcardA : (G.neighborSet u).ncard = #A := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ Fin.ext (by
        have := hpath.getVert_injOn (by dsimp; omega) (by dsimp; omega) hij; omega)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨t, ht_eq, ht⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    rw [← ht_eq] at hw
    have ht0 : t ≠ 0 := by rintro rfl; simp at hw
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    exact ⟨⟨t - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [Nat.sub_add_cancel ht1]⟩, by simp [Nat.sub_add_cancel ht1, ht_eq]⟩
  have hcardB : (G.neighborSet v).ncard = #B := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((Finset.mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ Fin.ext (hpath.getVert_injOn i.isLt.le j.isLt.le hij)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨t, ht_eq, ht⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    rw [← ht_eq] at hw
    have ht_lt : t < m := by
      rcases ht.eq_or_lt with rfl | hlt
      · exact absurd (Walk.getVert_length p ▸ hw) (G.irrefl)
      · exact hlt
    exact ⟨⟨t, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.symm⟩, ht_eq⟩
  have hcardC : #C ≤ k := by
    have hle_F : #C ≤ #F.edgeFinset := by
      refine Finset.card_le_card_of_injOn (fun i ↦ s(p.getVert i.val, p.getVert (i.val + 1)))
        (fun i hi ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]; exact hi.2)
        fun i _ j _ hij ↦ ?_
      dsimp only at hij
      have hi_e : i.val < p.edges.length := by rw [Walk.length_edges]; exact i.isLt
      have hj_e : j.val < p.edges.length := by rw [Walk.length_edges]; exact j.isLt
      rw [← p.getElem_edges hi_e, ← p.getElem_edges hj_e] at hij
      have heq_fin : (⟨i.val, hi_e⟩ : Fin p.edges.length) = ⟨j.val, hj_e⟩ :=
        List.nodup_iff_injective_getElem.mp hpath.isTrail.edges_nodup hij
      exact Fin.ext (Fin.mk.inj heq_fin)
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet] at hFk; exact hle_F.trans hFk
  have hgood_pos : 0 < #((A ∩ B) \ C) := by
    have hunion : #(A ∪ B) ≤ m := (Finset.card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := Finset.card_union_add_card_inter A B
    have hsdiff := Finset.card_sdiff_add_card_inter (A ∩ B) C
    have hinter_le : #((A ∩ B) ∩ C) ≤ #C := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hgood_pos
  rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter] at hi
  have hi_le : i.val ≤ p.length := i.isLt.le
  have hip1_le : i.val + 1 ≤ p.length := i.isLt
  have hdisj : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
    have hnd := hpath.support_nodup
    rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ; rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(u, p.getVert (i.val + 1)) ≠ s(v, p.getVert i.val) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
    · have hu0 : p.getVert 0 = p.getVert p.length := by simpa using huv_eq
      have := hpath.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) hu0; omega
    · have := (hpath.getVert_eq_start_iff hi_le).mp hu_eq.symm
      have := (hpath.getVert_eq_end_iff hip1_le).mp hv_eq; omega
  let cyc : G.Walk u u := Walk.cons hi.1.1.2
    ((p.drop (i.val + 1)).append (Walk.cons hi.1.2.2.symm (p.take i.val).reverse))
  have hcyc : cyc.IsCycle :=
    (hpath.take i.val).isCycle_cons_append_cons_reverse (hpath.drop (i.val + 1)) hdisj
      hi.1.1.2 hi.1.2.2.symm hne_sym
  have hcyc_len : cyc.length = Fintype.card V := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have hmin : i.val ⊓ p.length = i.val := Nat.min_eq_left hi_le; omega
  refine ⟨cyc, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩,
    fun x y hxy ↦ ?_⟩
  have hmem_p := hFp hxy
  have hi_e : i.val < p.edges.length := by rw [Walk.length_edges]; exact i.isLt
  have hne_i : s(x, y) ≠ p.edges[i.val] := fun heq ↦ by
    rw [p.getElem_edges hi_e] at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hi.2 ⟨Finset.mem_univ _, hxy⟩
    · exact hi.2 ⟨Finset.mem_univ _, hxy.symm⟩
  have hdecomp : p.edges =
      p.edges.take i.val ++ p.edges[i.val] :: p.edges.drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val p.edges, List.drop_eq_getElem_cons hi_e]
  rw [hdecomp, List.mem_append, List.mem_cons] at hmem_p
  have hmem_side : s(x, y) ∈ (p.take i.val).edges ∨ s(x, y) ∈ (p.drop (i.val + 1)).edges := by
    rw [Walk.edges_take, Walk.edges_drop]
    rcases hmem_p with hl | hmid | hr
    · exact .inl hl
    · exact (hne_i hmid).elim
    · exact .inr hr
  simp only [cyc, Walk.edges_cons, Walk.edges_append, Walk.edges_reverse, List.mem_cons,
    List.mem_append, List.mem_reverse]
  rcases hmem_side with htake | hdrop; exacts [.inr (.inr (.inr htake)), .inr (.inl hdrop)]

private lemma prop_of_sClosure_add (k : ℕ) (P : SimpleGraph V → Prop)
    (hstep : ∀ ⦃H : SimpleGraph V⦄ ⦃u v : V⦄,
      Fintype.card V + k ≤ (H.neighborSet u).ncard + (H.neighborSet v).ncard →
      P (H ⊔ edge u v) → P H)
    {G : SimpleGraph V} (hcl : P (sClosure (Fintype.card V + k) G)) : P G := by
  classical
  suffices haux : ∀ (d : ℕ) (H : SimpleGraph V),
      (sClosure (Fintype.card V + k) H).edgeSet.ncard - H.edgeSet.ncard ≤ d →
      P (sClosure (Fintype.card V + k) H) → P H from haux _ G le_rfl hcl
  intro d; induction d with
  | zero =>
    intro H hdiff hHcl
    have hsub := edgeSet_mono (le_sClosure (Fintype.card V + k) H)
    have hle_ncard := Set.ncard_le_ncard hsub
    rwa [edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub (by omega))]
  | succ d ih =>
    intro H hdiff hHcl
    by_cases hclosed : IsSClosed (Fintype.card V + k) H
    · rwa [(sClosure_eq_self_iff (Fintype.card V + k) H).mpr hclosed] at hHcl
    · simp only [isSClosed_iff, not_forall] at hclosed
      obtain ⟨u, v, huv, hdeg, hnotadj⟩ := hclosed
      let H' := H ⊔ edge u v
      have hH'_le_step : H' ≤ sClosureStep (Fintype.card V + k) H := by
        refine sup_le (le_sClosureStep (Fintype.card V + k) H) ?_
        rw [edge_le_iff]; exact .inr ((sClosureStep_adj _ H u v).mpr ⟨huv, .inr hdeg⟩)
      have hcl_eq : sClosure (Fintype.card V + k) H' = sClosure (Fintype.card V + k) H :=
        le_antisymm ((sClosure_mono _ hH'_le_step).trans_eq (sClosure_sClosureStep _ H))
          (sClosure_mono _ le_sup_left)
      have hlt_ncard : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (H.lt_sup_edge u v huv hnotadj))
      have hle_cl_ncard : H'.edgeSet.ncard ≤ (sClosure (Fintype.card V + k) H').edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono (le_sClosure _ H'))
      rw [hcl_eq] at hle_cl_ncard
      exact hstep hdeg (ih H' (by rw [hcl_eq]; omega) (hcl_eq ▸ hHcl))

/-- Single-pair `(n + k)`-closure preservation for a fixed subgraph `F ≤ G` with at most `k`
edges: if `Fintype.card V + k ≤ deg u + deg v` and `G ⊔ edge u v` satisfies
`HasHamCycleContaining`, then so does `G`. -/
theorem hasHamCycleContaining_of_sup_edge_ncard [DecidableEq V] {G F : SimpleGraph V} {u v : V}
    {k : ℕ} (hFG : F ≤ G) (hFk : F.edgeSet.ncard ≤ k)
    (hdeg : Fintype.card V + k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hH : HasHamCycleContaining (G ⊔ edge u v) F) : HasHamCycleContaining G F := by
  by_cases huv : u = v; · subst huv; simpa [edge_self_eq_bot] using hH
  by_cases hadj : G.Adj u v; · rwa [G.sup_edge_of_adj hadj] at hH
  have hk4 : k + 4 ≤ Fintype.card V := card_ge_add_four_of_ncard_sum huv hadj hdeg
  obtain ⟨a, c, hc, hFc⟩ := hH
  by_cases he : s(u, v) ∈ c.edges
  · have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    obtain ⟨p, hp, hFp⟩ := exists_walk_containing_of_sup_edge hFG hadj c' (hc.rotate hv_mem)
      ((c.rotate_edges v hv_mem).mem_iff.mpr he)
      (fun x y hxy ↦ (c.rotate_edges v hv_mem).mem_iff.mpr (hFc hxy))
    obtain ⟨cyc, hcyc, hFcyc⟩ := isHamiltonianCycle_containing_of_walk hk4 hdeg hFk p hp hFp
    exact ⟨u, cyc, hcyc, hFcyc⟩
  · have htr := edges_subset_of_notMem_sup_edge c he
    exact ⟨a, c.transfer G htr, hc.transfer htr, fun x y hxy ↦ by
      rw [Walk.edges_transfer]; exact hFc hxy⟩

/-- Closure preservation for a fixed subgraph `F ≤ G` with at most `k` edges: if
`sClosure (Fintype.card V + k) G` admits a Hamiltonian cycle containing `F`, then so does `G`. -/
theorem hasHamCycleContaining_of_sClosure [DecidableEq V] {G F : SimpleGraph V} {k : ℕ}
    (hFG : F ≤ G) (hFk : F.edgeSet.ncard ≤ k)
    (hcl : HasHamCycleContaining (sClosure (Fintype.card V + k) G) F) :
    HasHamCycleContaining G F :=
  prop_of_sClosure_add k (fun H ↦ F ≤ H → HasHamCycleContaining H F)
    (fun _ _ _ hdeg hH hFH ↦ hasHamCycleContaining_of_sup_edge_ncard hFH hFk hdeg
      (hH (hFH.trans le_sup_left)))
    (fun _ ↦ hcl) hFG

/-- **One-way single-pair stability for `k`-edge-Hamiltonicity**: if adjoining `{u, v}` yields
a `k`-edge-Hamiltonian graph and the neighborhood cardinalities of `u` and `v` in `G` sum to at
least `Fintype.card V + k`, then `G` itself is `k`-edge-Hamiltonian. (Note: the converse holds for
`k = 0`, see `isKEdgeHamiltonian_sup_edge_zero_iff_ncard`, but fails for `k ≥ 1`, see
`exists_isKEdgeHamiltonian_and_not_sup_edge`.) -/
theorem isKEdgeHamiltonian_of_sup_edge_ncard [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {k : ℕ} (hdeg : Fintype.card V + k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hH : IsKEdgeHamiltonian (G ⊔ edge u v) k) : IsKEdgeHamiltonian G k :=
  fun F hFG hFlf hFk ↦
    hasHamCycleContaining_of_sup_edge_ncard hFG hFk hdeg (hH F (hFG.trans le_sup_left) hFlf hFk)

/-- **Theorem 3.4(1) (`\label{thm33}`, valid implication)**: if `sClosure (Fintype.card V + k) G`
is `k`-edge-Hamiltonian, then `G` is `k`-edge-Hamiltonian. -/
theorem isKEdgeHamiltonian_of_sClosure [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hcl : IsKEdgeHamiltonian (sClosure (Fintype.card V + k) G) k) :
    IsKEdgeHamiltonian G k :=
  prop_of_sClosure_add k (fun H ↦ IsKEdgeHamiltonian H k)
    (fun _ _ _ hdeg ↦ isKEdgeHamiltonian_of_sup_edge_ncard hdeg) hcl

/-- For `k = 0`, single-pair `(n + 0)`-stability for `0`-edge-Hamiltonicity is an equivalence. -/
theorem isKEdgeHamiltonian_sup_edge_zero_iff_ncard [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hdeg : Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    IsKEdgeHamiltonian (G ⊔ edge u v) 0 ↔ IsKEdgeHamiltonian G 0 :=
  ⟨isKEdgeHamiltonian_of_sup_edge_ncard (by simpa using hdeg), fun hG ↦ hG.mono_zero le_sup_left⟩

/-- For `k = 0`, `0`-edge-Hamiltonicity is invariant under `sClosure (Fintype.card V)`. -/
theorem isKEdgeHamiltonian_sClosure_zero_iff [DecidableEq V] {G : SimpleGraph V} :
    IsKEdgeHamiltonian (sClosure (Fintype.card V + 0) G) 0 ↔ IsKEdgeHamiltonian G 0 :=
  ⟨isKEdgeHamiltonian_of_sClosure, fun hG ↦ hG.mono_zero (le_sClosure _ G)⟩

omit [Fintype V] in
private lemma notMem_neighborFinset_compl_union [Finite V] {G : SimpleGraph V} {S : Set V}
    {x : V} (hx : x ∈ Sᶜ) :
    (G.neighborSet x).ncard ≤ ((G.induce Sᶜ).neighborSet ⟨x, hx⟩).ncard + S.ncard := by
  have hsub : G.neighborSet x ⊆ (Subtype.val '' (G.induce Sᶜ).neighborSet ⟨x, hx⟩) ∪ S := by
    intro w hw; by_cases hwS : w ∈ S; exacts [.inr hwS, .inl ⟨⟨w, hwS⟩, hw, rfl⟩]
  have h1 := Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
  have h2 := h1.trans (Set.ncard_union_le _ _)
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h2

/-- **Single-pair stability for `k`-Hamiltonicity**: if `Fintype.card V + k ≤ deg u + deg v`,
then `G ⊔ edge u v` is `k`-Hamiltonian if and only if `G` is `k`-Hamiltonian. -/
theorem isKHamiltonian_sup_edge_iff_ncard [DecidableEq V] {G : SimpleGraph V} {u v : V} {k : ℕ}
    (hdeg : Fintype.card V + k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    IsKHamiltonian (G ⊔ edge u v) k ↔ IsKHamiltonian G k := by
  classical
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.mono le_sup_left⟩
  by_cases huv : u = v
  · subst huv; simpa [edge_self_eq_bot] using hH
  by_cases hadj : G.Adj u v
  · rwa [G.sup_edge_of_adj hadj] at hH
  have hk4 : k + 4 ≤ Fintype.card V := card_ge_add_four_of_ncard_sum huv hadj hdeg
  rw [isKHamiltonian_iff]
  intro S _ hSk
  have hHS : ((G ⊔ edge u v).induce Sᶜ).IsHamiltonian := ((isKHamiltonian_iff _ k).mp hH S hSk)
  by_cases huS : u ∈ S ∨ v ∈ S
  · have hind_eq : (G ⊔ edge u v).induce Sᶜ = G.induce Sᶜ := by
      ext x y; simp only [induce_adj, sup_adj, edge_adj]; refine ⟨?_, .inl⟩
      rintro (h | ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, _⟩)
      · exact h
      · rcases huS with hu | hv; exacts [(x.2 (hx ▸ hu)).elim, (y.2 (hy ▸ hv)).elim]
      · rcases huS with hu | hv; exacts [(y.2 (hy ▸ hu)).elim, (x.2 (hx ▸ hv)).elim]
    rwa [hind_eq] at hHS
  · push Not at huS
    let u' : ↥Sᶜ := ⟨u, huS.1⟩; let v' : ↥Sᶜ := ⟨v, huS.2⟩
    have hind_eq : (G ⊔ edge u v).induce Sᶜ = G.induce Sᶜ ⊔ edge u' v' := by
      ext x y
      simp only [induce_adj, sup_adj, edge_adj, ne_eq, Subtype.ext_iff, u', v']
    rw [hind_eq] at hHS
    have hsum_card : S.ncard + Fintype.card ↥Sᶜ = Fintype.card V := by
      have h1 := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard (s := Sᶜ)] at h1
      have hcard_eq : @Fintype.card ↥Sᶜ (Fintype.ofFinite _) = Fintype.card ↥Sᶜ :=
        congrArg (@Fintype.card ↥Sᶜ) (Subsingleton.elim (Fintype.ofFinite _) ‹Fintype ↥Sᶜ›)
      omega
    have hcard_compl : 3 ≤ Fintype.card ↥Sᶜ := by omega
    have hdeg_u := notMem_neighborFinset_compl_union (G := G) huS.1
    have hdeg_v := notMem_neighborFinset_compl_union (G := G) huS.2
    have hdeg_compl : Fintype.card ↥Sᶜ ≤
        ((G.induce Sᶜ).neighborSet u').ncard + ((G.induce Sᶜ).neighborSet v').ncard := by
      dsimp only [u', v']; omega
    exact (isHamiltonian_sup_edge_iff_ncard hcard_compl hdeg_compl).mp hHS

/-- **Theorem 3.4(2)**: `sClosure (Fintype.card V + k) G` is `k`-Hamiltonian
if and only if `G` is `k`-Hamiltonian. -/
theorem isKHamiltonian_sClosure_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKHamiltonian (sClosure (Fintype.card V + k) G) k ↔ IsKHamiltonian G k :=
  ⟨prop_of_sClosure_add k (fun H ↦ IsKHamiltonian H k)
    (fun _ _ _ hdeg hH ↦ (isKHamiltonian_sup_edge_iff_ncard hdeg).mp hH),
   fun hG ↦ hG.mono (le_sClosure _ G)⟩

/-- **Remark (closure completeness)**: if every pair of distinct non-adjacent vertices in `G`
satisfies `Fintype.card V + k ≤ G.degree u + G.degree v`, then
`sClosure (Fintype.card V + k) G = ⊤`. -/
theorem sClosure_eq_top_of_add_degree_ge {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V + k ≤ G.degree u + G.degree v) :
    sClosure (Fintype.card V + k) G = ⊤ := by
  have hstep : sClosureStep (Fintype.card V + k) G = ⊤ := by
    rw [eq_top_iff_forall_ne_adj]; intro u v huv; rw [sClosureStep_adj_iff_degree]
    exact if hadj : G.Adj u v then ⟨huv, .inl hadj⟩ else ⟨huv, .inr (hdeg huv hadj)⟩
  rw [← sClosure_sClosureStep (Fintype.card V + k) G, hstep, sClosure_top]

/-- **Remark (Ore-type criterion for `k`-edge-Hamiltonicity and `k`-Hamiltonicity)**: if
`k + 3 ≤ Fintype.card V` and every pair of distinct non-adjacent vertices in `G` has degree sum
at least `Fintype.card V + k`, then `G` is both `k`-edge-Hamiltonian and `k`-Hamiltonian. -/
theorem isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hn : k + 3 ≤ Fintype.card V)
    (hdeg : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V + k ≤ G.degree u + G.degree v) :
    IsKEdgeHamiltonian G k ∧ IsKHamiltonian G k := by
  have hcl := sClosure_eq_top_of_add_degree_ge hdeg
  refine ⟨isKEdgeHamiltonian_of_sClosure ?_, (isKHamiltonian_sClosure_iff G k).mp ?_⟩
  · rw [hcl]; exact isKEdgeHamiltonian_top (by omega)
  · rw [hcl]; exact isKHamiltonian_top hn

/-- **Chartrand–Kapoor–Lick (1970) / Chvátal (1972) minimum-degree theorem for `k`-Hamiltonicity**:
if `k + 3 ≤ Fintype.card V` and `Fintype.card V + k ≤ 2 * G.minDegree`, then `G` is
`k`-Hamiltonian. -/
theorem isKHamiltonian_of_minDegree_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hn : k + 3 ≤ Fintype.card V) (hmin : Fintype.card V + k ≤ 2 * G.minDegree) :
    IsKHamiltonian G k :=
  (isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge hn fun u v _ _ ↦ by
    have hu := G.minDegree_le_degree u; have hv := G.minDegree_le_degree v; omega).2

end StabilityTheorems

/-! ### 6. Concrete Witnesses and Erratum Counterexamples -/

section Witnesses

private lemma mem_edges_cycleGraph_four_cycle {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    s(u, v) ∈ (cycleGraph.cycle 1).edges := by
  have hgv : ∀ m ≤ 4, (cycleGraph.cycle 1).getVert m = ⟨(4 - m) % 4, Nat.mod_lt _ (by omega)⟩ :=
    fun m hm ↦ cycleGraph.getVert_cycle hm
  have hsupp : (cycleGraph.cycle 1).support = [0, 3, 2, 1, 0] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [Walk.support_getElem_eq_getVert, hgv i (by simp at hi; omega)]
    match i with | 0 | 1 | 2 | 3 | 4 => rfl
  rw [← Walk.infix_support_iff_mem_edges, hsupp]
  have hcov : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
      [a, b] <:+: [0, 3, 2, 1, 0] ∨ [b, a] <:+: [0, 3, 2, 1, 0] := by decide
  exact hcov u v h

/-- Positive witness: `cycleGraph 4` is `1`-edge-Hamiltonian. -/
theorem isKEdgeHamiltonian_cycleGraph_four_one : IsKEdgeHamiltonian (cycleGraph 4) 1 :=
  fun _ hF _ _ ↦ ⟨0, cycleGraph.cycle 1, Walk.IsHamiltonianCycle.cycleGraph_cycle 1,
    fun _ _ huv ↦ mem_edges_cycleGraph_four_cycle (hF huv)⟩

/-- Positive witness: `completeGraph (Fin 4)` is `1`-Hamiltonian. -/
theorem isKHamiltonian_completeGraph_fin_four_one : IsKHamiltonian (completeGraph (Fin 4)) 1 :=
  isKHamiltonian_top (V := Fin 4) (k := 1) (by decide)

/-- Negative witness: `cycleGraph 4` is not `1`-Hamiltonian (deleting `{0}` leaves a path of
length `2`, which has no Hamiltonian cycle). -/
theorem not_isKHamiltonian_cycleGraph_four_one : ¬ IsKHamiltonian (cycleGraph 4) 1 := by
  intro hH
  have h0 := hH ({0} : Set (Fin 4)) (by simp)
  let _ : Fintype ↥(({0} : Set (Fin 4))ᶜ) := Fintype.ofFinite _
  have hcard3 : Fintype.card ↥(({0} : Set (Fin 4))ᶜ) = 3 := by
    have h1 := Set.ncard_add_ncard_compl ({0} : Set (Fin 4))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← Set.fintypeCard_eq_ncard] at h1
    omega
  obtain ⟨_, c, hc⟩ := h0 (by omega)
  have h1_mem : (⟨1, by decide⟩ : ↥(({0} : Set (Fin 4))ᶜ)) ∈ c.support := hc.mem_support _
  let c' := c.rotate ⟨1, by decide⟩ h1_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate h1_mem
  have hlen : c'.length = 3 := by rw [hc'.length_eq, hcard3]
  have hadj1 : (cycleGraph 4).Adj 1 (c'.getVert 1).1 := by
    simpa [Walk.getVert_zero] using c'.adj_getVert_succ (i := 0) (by omega)
  have hadj3 : (cycleGraph 4).Adj (c'.getVert 2).1 1 := by
    simpa [c'.getVert_of_length_le (by omega : c'.length ≤ 3)] using
      c'.adj_getVert_succ (i := 2) (by omega)
  have honly2 : ∀ x : Fin 4, x ≠ 0 → (cycleGraph 4).Adj 1 x → x = 2 := by decide
  have hv1 : c'.getVert 1 = ⟨2, by decide⟩ := Subtype.ext (honly2 _ (c'.getVert 1).2 hadj1)
  have hv2 : c'.getVert 2 = ⟨2, by decide⟩ := Subtype.ext (honly2 _ (c'.getVert 2).2 hadj3.symm)
  exact hc'.isCycle.snd_ne_penultimate (by simp [Walk.snd, Walk.penultimate, hlen, hv1, hv2])

/-- Monotonicity counterexample: `cycleGraph 4 ≤ cycleGraph 4 ⊔ edge 0 2` and `cycleGraph 4` is
`1`-edge-Hamiltonian, yet `cycleGraph 4 ⊔ edge 0 2` is not `1`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_cycleGraph_four_sup_edge :
    cycleGraph 4 ≤ cycleGraph 4 ⊔ edge 0 2 ∧
      IsKEdgeHamiltonian (cycleGraph 4) 1 ∧
      ¬ IsKEdgeHamiltonian (cycleGraph 4 ⊔ edge 0 2) 1 := by
  refine ⟨le_sup_left, isKEdgeHamiltonian_cycleGraph_four_one, fun hH ↦ ?_⟩
  obtain ⟨_, c, hc, hmem⟩ := hH (edge 0 2) le_sup_right (isLinearForest_edge 0 2) (by
    rw [edgeSet_edge_of_ne (by decide : (0 : Fin 4) ≠ 2), Set.ncard_singleton])
  have h1_mem : (1 : Fin 4) ∈ c.support := hc.mem_support 1
  let c' := c.rotate 1 h1_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate h1_mem
  have hlen : c'.length = 4 := by rw [hc'.length_eq, Fintype.card_fin]
  have h02 : s((0 : Fin 4), 2) ∈ c'.edges := (c.rotate_edges 1 h1_mem).mem_iff.mpr
    (hmem ((edge_adj 0 2 0 2).mpr ⟨.inl ⟨rfl, rfl⟩, by decide⟩))
  have hadj1 : (cycleGraph 4 ⊔ edge 0 2).Adj 1 (c'.getVert 1) := by
    simpa [Walk.getVert_zero] using c'.adj_getVert_succ (i := 0) (by omega)
  have hadj3 : (cycleGraph 4 ⊔ edge 0 2).Adj (c'.getVert 3) 1 := by
    simpa [c'.getVert_of_length_le (by omega : c'.length ≤ 4)] using
      c'.adj_getVert_succ (i := 3) (by omega)
  have h1_nbr : ∀ x : Fin 4, (cycleGraph 4 ⊔ edge 0 2).Adj 1 x → x = 0 ∨ x = 2 := fun x hx ↦ by
    rw [sup_adj, edge_adj] at hx
    rcases hx with h | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · fin_cases x <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
    all_goals exact absurd h1 (by decide)
  have hinj : Set.InjOn c'.getVert {i | 1 ≤ i ∧ i ≤ 4} := by
    simpa [hlen] using hc'.isCycle.getVert_injOn
  have hv1 := h1_nbr _ hadj1; have hv3 := h1_nbr _ hadj3.symm
  have h1ne3 : c'.getVert 1 ≠ c'.getVert 3 := fun h ↦ by have := hinj (by simp) (by simp) h; omega
  have h2ne1 : c'.getVert 2 ≠ c'.getVert 1 := fun h ↦ by have := hinj (by simp) (by simp) h; omega
  have h2ne3 : c'.getVert 2 ≠ c'.getVert 3 := fun h ↦ by have := hinj (by simp) (by simp) h; omega
  have hv2_not02 : c'.getVert 2 ≠ 0 ∧ c'.getVert 2 ≠ 2 := by
    rcases hv1 with h1 | h1 <;> rcases hv3 with h3 | h3
    · exact absurd (h1.trans h3.symm) h1ne3
    · exact ⟨fun h ↦ h2ne1 (h.trans h1.symm), fun h ↦ h2ne3 (h.trans h3.symm)⟩
    · exact ⟨fun h ↦ h2ne3 (h.trans h3.symm), fun h ↦ h2ne1 (h.trans h1.symm)⟩
    · exact absurd (h1.trans h3.symm) h1ne3
  obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists c').mp h02
  have hget0 : c'.getVert 0 = 1 := Walk.getVert_zero c'
  have hget4 : c'.getVert 4 = 1 := c'.getVert_of_length_le (by omega)
  match i with
  | 0 =>
    rw [hget0] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  | 1 => rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h0⟩; exacts [hv2_not02.2 h2, hv2_not02.1 h0]
  | 2 => rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h2, _⟩; exacts [hv2_not02.1 h0, hv2_not02.2 h2]
  | 3 =>
    rw [hget4] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  | _ + 4 => omega

/-- Five-vertex counterexample to the forward implication of Theorem 3.4(1):
the graph `K_{2,3}` with one extra edge `{2, 3}` on `Fin 5` is `1`-edge-Hamiltonian and satisfies
`deg 0 + deg 1 = 3 + 3 = 6 = 5 + 1`, while adding `{0, 1}` produces its `6`-closure, which is
not `1`-edge-Hamiltonian. -/
def fiveVertexClosureCounterexample : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    {s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3)}

/-- Definitional expansion of `fiveVertexClosureCounterexample`. -/
theorem fiveVertexClosureCounterexample_def :
    fiveVertexClosureCounterexample = SimpleGraph.fromEdgeSet
      ({s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3)} :
        Set (Sym2 (Fin 5))) := rfl

/-- Adjacency characterization of `fiveVertexClosureCounterexample`. -/
@[simp, grind =] theorem fiveVertexClosureCounterexample_adj (u v : Fin 5) :
    fiveVertexClosureCounterexample.Adj u v ↔
      (s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 2) ∨
        s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 3)) ∧ u ≠ v := by
  simp [fiveVertexClosureCounterexample]

/-- Decidable adjacency instance for `fiveVertexClosureCounterexample`. -/
instance instDecidableRelFiveVertexClosureCounterexample :
    DecidableRel fiveVertexClosureCounterexample.Adj := fun u v ↦
  decidable_of_iff _ (fiveVertexClosureCounterexample_adj u v).symm

/-- Non-adjacent vertices `0` and `1` of `fiveVertexClosureCounterexample` have degree sum
`6 = Fintype.card (Fin 5) + 1`. -/
theorem degree_zero_add_degree_one_fiveVertexClosureCounterexample :
    ¬ fiveVertexClosureCounterexample.Adj 0 1 ∧
      Fintype.card (Fin 5) + 1 ≤
        fiveVertexClosureCounterexample.degree 0 + fiveVertexClosureCounterexample.degree 1 := by
  decide

/-- `fiveVertexClosureCounterexample` is `1`-edge-Hamiltonian. -/
theorem isKEdgeHamiltonian_fiveVertexClosureCounterexample :
    IsKEdgeHamiltonian fiveVertexClosureCounterexample 1 := by
  let c₁ : fiveVertexClosureCounterexample.Walk 0 0 :=
    .cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.cons (v := 1) (by decide)
      (.cons (v := 4) (by decide) (.cons (v := 0) (by decide) .nil))))
  let c₂ : fiveVertexClosureCounterexample.Walk 0 0 :=
    .cons (v := 3) (by decide) (.cons (v := 2) (by decide) (.cons (v := 1) (by decide)
      (.cons (v := 4) (by decide) (.cons (v := 0) (by decide) .nil))))
  have hc₁ : c₁.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  have hc₂ : c₂.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  have hcov_list : ∀ u v : Fin 5, fiveVertexClosureCounterexample.Adj u v →
      ([u, v] <:+: [0, 2, 3, 1, 4, 0] ∨ [v, u] <:+: [0, 2, 3, 1, 4, 0]) ∨
      ([u, v] <:+: [0, 3, 2, 1, 4, 0] ∨ [v, u] <:+: [0, 3, 2, 1, 4, 0]) := by decide
  have hcov : ∀ u v : Fin 5, fiveVertexClosureCounterexample.Adj u v →
      s(u, v) ∈ c₁.edges ∨ s(u, v) ∈ c₂.edges := fun u v huv ↦ by
    rw [← Walk.infix_support_iff_mem_edges, ← Walk.infix_support_iff_mem_edges]
    exact hcov_list u v huv
  intro F hFG _ hFk
  by_cases hempty : F.edgeSet = ∅
  · refine ⟨0, c₁, hc₁, fun u v huv ↦ ?_⟩
    have hmem : s(u, v) ∈ F.edgeSet := huv; rw [hempty] at hmem; exact hmem.elim
  · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hsing : F.edgeSet = {e₀} := by
      refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr he₀)
        ?_ (Set.toFinite _)).symm
      simpa using hFk
    induction e₀ using Sym2.ind with
    | h a b =>
      have hab : fiveVertexClosureCounterexample.Adj a b := hFG he₀
      have huniq : ∀ ⦃u v : Fin 5⦄, F.Adj u v → s(u, v) = s(a, b) := fun u v huv ↦ by
        have hmem : s(u, v) ∈ F.edgeSet := huv; rwa [hsing, Set.mem_singleton_iff] at hmem
      rcases hcov a b hab with hc1m | hc2m
      · exact ⟨0, c₁, hc₁, fun u v huv ↦ huniq huv ▸ hc1m⟩
      · exact ⟨0, c₂, hc₂, fun u v huv ↦ huniq huv ▸ hc2m⟩

/-- Adding the degree-sum-eligible edge `s(0, 1)` to `fiveVertexClosureCounterexample` yields a
graph that is not `1`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_fiveVertexClosureCounterexample_sup_edge :
    ¬ IsKEdgeHamiltonian (fiveVertexClosureCounterexample ⊔ edge 0 1) 1 := by
  intro hH
  obtain ⟨_, c, hc, hmem⟩ := hH (edge 0 1) le_sup_right (isLinearForest_edge 0 1) (by
    rw [edgeSet_edge_of_ne (by decide : (0 : Fin 5) ≠ 1), Set.ncard_singleton])
  have h4_mem : (4 : Fin 5) ∈ c.support := hc.mem_support 4
  let c' := c.rotate 4 h4_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate h4_mem
  have hlen : c'.length = 5 := by rw [hc'.length_eq, Fintype.card_fin]
  have h01 : s((0 : Fin 5), 1) ∈ c'.edges := (c.rotate_edges 4 h4_mem).mem_iff.mpr
    (hmem ((edge_adj 0 1 0 1).mpr ⟨.inl ⟨rfl, rfl⟩, by decide⟩))
  have h4_adj1 : (fiveVertexClosureCounterexample ⊔ edge 0 1).Adj 4 (c'.getVert 1) := by
    simpa [Walk.getVert_zero] using c'.adj_getVert_succ (i := 0) (by omega)
  have h4_adj4 : (fiveVertexClosureCounterexample ⊔ edge 0 1).Adj (c'.getVert 4) 4 := by
    simpa [c'.getVert_of_length_le (by omega : c'.length ≤ 5)] using
      c'.adj_getVert_succ (i := 4) (by omega)
  have h4_nbr : ∀ x : Fin 5, (fiveVertexClosureCounterexample ⊔ edge 0 1).Adj 4 x →
      x = 0 ∨ x = 1 := fun x hx ↦ by
    rw [sup_adj, edge_adj] at hx
    rcases hx with h | ⟨⟨h4, _⟩ | ⟨h4, _⟩, _⟩
    · fin_cases x <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
    all_goals exact absurd h4 (by decide)
  have hinj : Set.InjOn c'.getVert {i | 1 ≤ i ∧ i ≤ 5} := by
    simpa [hlen] using hc'.isCycle.getVert_injOn
  have h4_v1 := h4_nbr _ h4_adj1; have h4_v4 := h4_nbr _ h4_adj4.symm
  have h1ne4 : c'.getVert 1 ≠ c'.getVert 4 := fun h ↦ by have := hinj (by simp) (by simp) h; omega
  have hnot01 : ∀ k, c'.getVert k ≠ c'.getVert 1 → c'.getVert k ≠ c'.getVert 4 →
      c'.getVert k ≠ 0 ∧ c'.getVert k ≠ 1 := fun k hk1 hk4 ↦ by
    rcases h4_v1 with h1 | h1 <;> rcases h4_v4 with h4 | h4
    · exact absurd (h1.trans h4.symm) h1ne4
    · exact ⟨fun h ↦ hk1 (h.trans h1.symm), fun h ↦ hk4 (h.trans h4.symm)⟩
    · exact ⟨fun h ↦ hk4 (h.trans h4.symm), fun h ↦ hk1 (h.trans h1.symm)⟩
    · exact absurd (h1.trans h4.symm) h1ne4
  have hv2_not01 := hnot01 2 (fun h ↦ by have := hinj (by simp) (by simp) h; omega)
    (fun h ↦ by have := hinj (by simp) (by simp) h; omega)
  have hv3_not01 := hnot01 3 (fun h ↦ by have := hinj (by simp) (by simp) h; omega)
    (fun h ↦ by have := hinj (by simp) (by simp) h; omega)
  obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists c').mp h01
  have hget0 : c'.getVert 0 = 4 := Walk.getVert_zero c'
  have hget5 : c'.getVert 5 = 4 := c'.getVert_of_length_le (by omega)
  match i with
  | 0 =>
    rw [hget0] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  | 1 => rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨_, h0⟩; exacts [hv2_not01.2 h1, hv2_not01.1 h0]
  | 2 => rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h1, _⟩; exacts [hv2_not01.1 h0, hv2_not01.2 h1]
  | 3 => rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h1, _⟩; exacts [hv3_not01.1 h0, hv3_not01.2 h1]
  | 4 =>
    rw [hget5] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  | _ + 5 => omega

private def fiveVertexPlusEdge01 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨
    s(u, v) = s(2, 3))
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

private instance : DecidableRel fiveVertexPlusEdge01.Adj := fun u v ↦ by
  dsimp [fiveVertexPlusEdge01]; infer_instance

private lemma fiveVertexCounterexample_sup_eq :
    fiveVertexClosureCounterexample ⊔ edge 0 1 = fiveVertexPlusEdge01 := by
  ext u v; rw [sup_adj, fiveVertexClosureCounterexample_adj, edge_adj]
  change _ ↔ u ≠ v ∧ _; revert u v; decide

/-- The `6`-closure of `fiveVertexClosureCounterexample` equals
`fiveVertexClosureCounterexample ⊔ edge 0 1`. -/
theorem sClosure_six_fiveVertexClosureCounterexample :
    sClosure (Fintype.card (Fin 5) + 1) fiveVertexClosureCounterexample =
      fiveVertexClosureCounterexample ⊔ edge 0 1 := by
  have hstep : sClosureStep (Fintype.card (Fin 5) + 1) fiveVertexClosureCounterexample =
      fiveVertexPlusEdge01 := by
    ext u v; rw [sClosureStep_adj_iff_degree]
    change _ ↔ u ≠ v ∧ _; revert u v; decide
  have hclosed : IsSClosed (Fintype.card (Fin 5) + 1) fiveVertexPlusEdge01 := by
    rw [isSClosed_iff_degree]; decide
  rw [← sClosure_sClosureStep (Fintype.card (Fin 5) + 1) fiveVertexClosureCounterexample, hstep,
    (sClosure_eq_self_iff (Fintype.card (Fin 5) + 1) _).mpr hclosed,
    fiveVertexCounterexample_sup_eq]

/-- Counterexample refuting the single-pair forward implication for `k`-edge-Hamiltonicity when
`k = 1`: there exist `G : SimpleGraph (Fin 5)` and non-adjacent `u ≠ v` with
`Fintype.card (Fin 5) + 1 ≤ G.degree u + G.degree v` such that `G` is `1`-edge-Hamiltonian
while `G ⊔ edge u v` is not `1`-edge-Hamiltonian. -/
theorem exists_isKEdgeHamiltonian_and_not_sup_edge :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (u v : Fin 5),
      u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card (Fin 5) + 1 ≤ G.degree u + G.degree v ∧
      IsKEdgeHamiltonian G 1 ∧ ¬ IsKEdgeHamiltonian (G ⊔ edge u v) 1 :=
  ⟨fiveVertexClosureCounterexample, instDecidableRelFiveVertexClosureCounterexample, 0, 1,
    by decide, degree_zero_add_degree_one_fiveVertexClosureCounterexample.1,
    degree_zero_add_degree_one_fiveVertexClosureCounterexample.2,
    isKEdgeHamiltonian_fiveVertexClosureCounterexample,
    not_isKEdgeHamiltonian_fiveVertexClosureCounterexample_sup_edge⟩

/-- Counterexample refuting the forward implication of Theorem 3.4(1) for
`k = 1`: `fiveVertexClosureCounterexample` is `1`-edge-Hamiltonian, whereas its `(n + 1)`-closure
is not `1`-edge-Hamiltonian. -/
theorem exists_isKEdgeHamiltonian_and_not_sClosure :
    ∃ G : SimpleGraph (Fin 5), IsKEdgeHamiltonian G 1 ∧
      ¬ IsKEdgeHamiltonian (sClosure (Fintype.card (Fin 5) + 1) G) 1 :=
  ⟨fiveVertexClosureCounterexample, isKEdgeHamiltonian_fiveVertexClosureCounterexample,
    sClosure_six_fiveVertexClosureCounterexample ▸
      not_isKEdgeHamiltonian_fiveVertexClosureCounterexample_sup_edge⟩

end Witnesses

end Papers.arxiv_2109_01973
