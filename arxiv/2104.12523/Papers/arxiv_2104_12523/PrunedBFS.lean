module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import Papers.arxiv_2104_12523.Hyperbolicity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Pruned BFS, BFS Cache Soundness, and Algorithm 2 (`arXiv:2104.12523`, §4.4 & §5.1)

Formalization of Optimisation 1 (lower-bound initialization), Optimisation 2 (bounded-capacity
LRU BFS cache), Optimisation 3 (pruned BFS), and Algorithm 2 (`alg:hyp2`) from Coudert, Nusser,
and Viennot (`arXiv:2104.12523`, Section 4.4 and Section 5.1, `main.tex:389-528`), built on
`Cslib.Reachability.search` from `CslibFrontier.Algorithms.Reachability.BreadthFirst`.

## Main definitions

* `Papers.arxiv_2104_12523.pruneThreshold`: Equation (1) threshold
  `c_{x, y, δ_L} = 3 δ_L - 3 / 2 - d(x, y)` (`eq:prune`, `main.tex:467-470`).
* `Papers.arxiv_2104_12523.prunedBfsVisited`, `Papers.arxiv_2104_12523.prunedBfsSet`,
  `Papers.arxiv_2104_12523.prunedBfsDist`: the $c$-pruned BFS search built on
  `Cslib.Reachability.search`, its visited vertex set $V_{x, y, \delta_L}$, and its BFS
  discovery-round distance function.
* `Papers.arxiv_2104_12523.BfsCache`, `Papers.arxiv_2104_12523.cacheAccess`,
  `Papers.arxiv_2104_12523.coudertNusserViennotHyperbolicity`: bounded-capacity LRU BFS cache
  (`main.tex:520-526`) and Algorithm 2 (`alg:hyp2`, `main.tex:412-441`).

## Main results

* `Papers.arxiv_2104_12523.mem_prunedBfsVisited_iff` and
  `Papers.arxiv_2104_12523.prunedBfsDist_eq_dist`: a $c$-pruned BFS from `x` visits precisely
  `{v | c ≤ ecc(v) - d(x, v)}` and computes exact graph distances to every visited vertex.
* **Lemma 6** (`lem:prunedBFS`, `main.tex:474-482`):
  `Papers.arxiv_2104_12523.acceptable_subset_prunedBfsSet` — the $c_{x, y, \delta_L}$-pruned
  BFS from `x` visits all `(x, y, δ_L)`-acceptable nodes (and likewise for the tighter threshold
  `3 δ_L + 3 / 2 - d(x, y)`).
* **Lemma 7** (`lem:prunedBFS:distance`, `main.tex:486-488`):
  `Papers.arxiv_2104_12523.prunedBfsSet_eq_of_dist_eq`.
* **Corollary 3** (`cor:prunedBFS:eq`, `main.tex:491-493`):
  `Papers.arxiv_2104_12523.prunedBfsSet_subset_of_dist_le`.
* **Corollary 4** (`cor:prunedBFS:sub`, `main.tex:495-497`):
  `Papers.arxiv_2104_12523.prunedBfsSet_subset_of_delta_le`.
* **Algorithm 2 Exactness** (`alg:hyp2`, `main.tex:412-441`):
  `Papers.arxiv_2104_12523.coudertNusserViennotHyperbolicity_eq_hyperbolicity`.
* **BFS Cache Access Bound** (`main.tex:527`):
  `Papers.arxiv_2104_12523.alg2_cacheAccesses_le`.
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

/-! ### Pruned BFS via `Cslib.Reachability.search` (Lemmas 6–7 & Corollaries 3–4) -/

section PrunedBFS

variable {V : Type*}

/-- **Equation (1)** (`eq:prune`, `main.tex:467-470`): pruning threshold
`c_{x, y, δ_L} = 3 δ_L - 3 / 2 - d(x, y)`. -/
noncomputable def pruneThreshold (G : SimpleGraph V) (x y : V) (δ_L : ℝ) : ℝ :=
  3 * δ_L - 3 / 2 - (G.dist x y : ℝ)

/-- Pruning inequality of Equation (1) (`main.tex:467`): `ecc(v) - d(x, v) ≥ c`. -/
def SatisfiesPruneBound (G : SimpleGraph V) (x : V) (c : ℝ) (v : V) : Prop :=
  c ≤ (ecc G v : ℝ) - (G.dist x v : ℝ)

/-- Logical characterization of `SatisfiesPruneBound`. -/
theorem satisfiesPruneBound_iff {G : SimpleGraph V} {x : V} {c : ℝ} {v : V} :
    SatisfiesPruneBound G x c v ↔ c ≤ (ecc G v : ℝ) - (G.dist x v : ℝ) :=
  Iff.rfl

/-- Successor function for a `c`-pruned BFS from `x`: enqueues only neighbors `w` of `u`
satisfying `SatisfiesPruneBound G x c w` (`main.tex:472`). -/
noncomputable def prunedSucc [Fintype V] (G : SimpleGraph V) (x : V) (c : ℝ) (u : V) : List V := by
  classical
  exact ((G.neighborFinset u).filter (SatisfiesPruneBound G x c)).toList

/-- Membership in `prunedSucc G x c u`. -/
theorem mem_prunedSucc_iff [Fintype V] {G : SimpleGraph V} {x : V} {c : ℝ} {u w : V} :
    w ∈ prunedSucc G x c u ↔ G.Adj u w ∧ SatisfiesPruneBound G x c w := by
  classical
  simp [prunedSucc]

/-- Vertices visited by a `c`-pruned BFS search from `x`, implemented directly on
`Cslib.Reachability.search` (`main.tex:472`). If `x` itself fails the pruning bound, no vertex
satisfies it and the search visits `∅`. -/
noncomputable def prunedBfsVisited [Fintype V] (G : SimpleGraph V) (x : V) (c : ℝ) : Finset V := by
  classical
  exact if SatisfiesPruneBound G x c x then
    (Cslib.Reachability.search (prunedSucc G x c) (Fintype.card V) x).toFinset
  else
    ∅

/-- The set $V_{x, y, \delta_L}$ of nodes visited by a $c_{x, y, \delta_L}$-pruned BFS search from
`x` (`main.tex:484-497`). -/
noncomputable def prunedBfsSet [Fintype V] (G : SimpleGraph V) (x y : V) (δ_L : ℝ) : Finset V :=
  prunedBfsVisited G x (pruneThreshold G x y δ_L)

/-- Discovery-round distance computed by the `c`-pruned BFS from `x`: the least BFS round `r` at
which `v` appears in `Cslib.Reachability.search (prunedSucc G x c) r x`. -/
noncomputable def prunedBfsDist [Fintype V] (G : SimpleGraph V) (x : V) (c : ℝ) (v : V) : ℕ := by
  classical
  exact sInf {r : ℕ | v ∈ Cslib.Reachability.search (prunedSucc G x c) r x}

/-- Key monotonicity step in the proof of Lemma 6 (`main.tex:481`): if `u` is a neighbor of `v`
at distance `d(x, v) - 1` from `x`, then `ecc(u) - d(x, u) ≥ ecc(v) - d(x, v)`. -/
theorem ecc_sub_dist_mono_step [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {x u v : V}
    (hadj : G.Adj u v) (hdist : G.dist x u + 1 = G.dist x v) :
    (ecc G v : ℝ) - (G.dist x v : ℝ) ≤ (ecc G u : ℝ) - (G.dist x u : ℝ) := by
  have hecc : ecc G v ≤ ecc G u + 1 := ecc_le_ecc_add_one_of_adj hconn hadj.symm
  have heccR : (ecc G v : ℝ) ≤ (ecc G u : ℝ) + 1 := by exact_mod_cast hecc
  have hdistR : (G.dist x u : ℝ) + 1 = (G.dist x v : ℝ) := by exact_mod_cast hdist
  linarith

/-- Every vertex appearing at round `r` of `prunedSucc` BFS has graph distance at most `r` from
`x`. -/
private lemma dist_le_of_mem_search_prunedSucc [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V} {c : ℝ} :
    ∀ (r : ℕ) {v : V}, v ∈ Cslib.Reachability.search (prunedSucc G x c) r x → G.dist x v ≤ r
  | 0, v, hv => by
    rw [Cslib.Reachability.search_zero, List.mem_singleton] at hv
    subst hv
    simp
  | r + 1, v, hv => by
    rw [Cslib.Reachability.search_succ, Cslib.Reachability.mem_expand] at hv
    rcases hv with hprev | ⟨u, hu, huv⟩
    · exact (dist_le_of_mem_search_prunedSucc hconn r hprev).trans (Nat.le_succ r)
    · have hadj : G.Adj u v := (mem_prunedSucc_iff.mp huv).1
      have hu_le := dist_le_of_mem_search_prunedSucc hconn r hu
      have htri := hconn.dist_triangle (u := x) (v := u) (w := v)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      omega

/-- Every vertex satisfying `SatisfiesPruneBound G x c v` is reached by round `G.dist x v` of the
`c`-pruned BFS from `x`, and forces `SatisfiesPruneBound G x c x`. -/
private lemma mem_search_prunedSucc_of_satisfies [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V} {c : ℝ} :
    ∀ (k : ℕ) (v : V), G.dist x v = k → SatisfiesPruneBound G x c v →
      SatisfiesPruneBound G x c x ∧
      v ∈ Cslib.Reachability.search (prunedSucc G x c) k x := by
  intro k
  induction k with
  | zero =>
    intro v hv hsat
    have hxv : x = v := hconn.dist_eq_zero_iff.mp hv
    subst hxv
    exact ⟨hsat, by simp [Cslib.Reachability.search_zero]⟩
  | succ k ih =>
    intro v hv hsat
    have hvne : v ≠ x := by
      rintro rfl
      simp at hv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
    have hpos : 0 < p.length := hp ▸ hconn.pos_dist_of_ne hvne
    cases p with
    | nil => simp at hpos
    | @cons _ u _ hadj q =>
      simp only [Walk.length_cons] at hp
      have hq : G.dist u x ≤ q.length := dist_le q
      have htri : G.dist x v ≤ G.dist x u + 1 := by
        have := hconn.dist_triangle (u := x) (v := u) (w := v)
        rwa [dist_eq_one_iff_adj.mpr hadj.symm] at this
      rw [SimpleGraph.dist_comm (u := v) (v := x)] at hp
      rw [SimpleGraph.dist_comm (u := u) (v := x)] at hq
      have hdu : G.dist x u = k := by omega
      have hstep : G.dist x u + 1 = G.dist x v := by omega
      have hsat_u : SatisfiesPruneBound G x c u := by
        rw [satisfiesPruneBound_iff] at hsat ⊢
        exact hsat.trans (ecc_sub_dist_mono_step hconn hadj.symm hstep)
      obtain ⟨hsat_x, hu_mem⟩ := ih u hdu hsat_u
      refine ⟨hsat_x, ?_⟩
      rw [Cslib.Reachability.search_succ, Cslib.Reachability.mem_expand]
      exact Or.inr ⟨u, hu_mem, mem_prunedSucc_iff.mpr ⟨hadj.symm, hsat⟩⟩

/-- **Exact characterization of `prunedBfsVisited`** (`main.tex:478-482`): a `c`-pruned BFS
search from `x` visits a vertex `v` if and only if `v` satisfies `ecc(v) - d(x, v) ≥ c`. -/
theorem mem_prunedBfsVisited_iff [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {c : ℝ} {v : V} :
    v ∈ prunedBfsVisited G x c ↔ SatisfiesPruneBound G x c v := by
  classical
  have hbound : ∀ l : List V, l.Nodup →
      (∀ b ∈ l, Relation.ReflTransGen (fun b y ↦ y ∈ prunedSucc G x c b) x b) →
      l.length ≤ Fintype.card V := fun l hnod _ ↦ hnod.length_le_card
  constructor
  · intro hv
    unfold prunedBfsVisited at hv
    split_ifs at hv with hx
    · rw [List.mem_toFinset] at hv
      have hrt := Cslib.Reachability.reflTransGen_of_mem_search hv
      induction hrt with
      | refl => exact hx
      | tail _ hstep _ => exact (mem_prunedSucc_iff.mp hstep).2
    · exact absurd hv (Finset.notMem_empty v)
  · intro hsat
    obtain ⟨hsat_x, hv_mem⟩ := mem_search_prunedSucc_of_satisfies hconn (G.dist x v) v rfl hsat
    unfold prunedBfsVisited
    simp only [hsat_x, ↓reduceIte, List.mem_toFinset]
    have hrt := Cslib.Reachability.reflTransGen_of_mem_search hv_mem
    exact (Cslib.Reachability.mem_search_iff hbound le_rfl).mpr hrt

/-- **Exact distance preservation of pruned BFS**: for every vertex `v` visited by the `c`-pruned
BFS from `x`, its pruned-BFS discovery distance `prunedBfsDist G x c v` equals `G.dist x v`. -/
theorem prunedBfsDist_eq_dist [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {c : ℝ} {v : V} (hv : v ∈ prunedBfsVisited G x c) :
    prunedBfsDist G x c v = G.dist x v := by
  classical
  have hsat : SatisfiesPruneBound G x c v := (mem_prunedBfsVisited_iff hconn).mp hv
  obtain ⟨_, hmem_d⟩ := mem_search_prunedSucc_of_satisfies hconn (G.dist x v) v rfl hsat
  have hne : {r : ℕ | v ∈ Cslib.Reachability.search (prunedSucc G x c) r x}.Nonempty :=
    ⟨G.dist x v, hmem_d⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem_d
  · have hmem_inf := Nat.sInf_mem hne
    exact dist_le_of_mem_search_prunedSucc hconn _ hmem_inf

/-- Condition 4 negation for any `(x, y, δ_L)`-acceptable vertex `v`. -/
private lemma max_dist_le_of_isAcceptable {G : SimpleGraph V} {seen : Finset (Sym2 V)}
    {x y : V} {δ_L : ℝ} {v : V} (hacc : IsAcceptable G seen x y δ_L v) :
    max (G.dist x v : ℝ) (G.dist y v : ℝ) ≤
      (ecc G v : ℝ) + (G.dist x y : ℝ) - 3 * δ_L - 3 / 2 := by
  rw [isAcceptable_iff] at hacc
  exact le_of_not_gt fun h4 ↦ hacc (isSkippable_iff.mpr (Or.inr (Or.inr (Or.inr h4))))

/-- **Lemma 6** (`lem:prunedBFS`, `main.tex:474-482`): a $c_{x, y, \delta_L}$-pruned BFS search
from `x` visits every `(x, y, δ_L)`-acceptable node. -/
theorem acceptable_subset_prunedBfsSet [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {x y : V} {δ_L : ℝ} {v : V}
    (hacc : IsAcceptable G seen x y δ_L v) : v ∈ prunedBfsSet G x y δ_L := by
  rw [prunedBfsSet, mem_prunedBfsVisited_iff hconn, satisfiesPruneBound_iff, pruneThreshold]
  have hle := max_dist_le_of_isAcceptable hacc
  have hxv : (G.dist x v : ℝ) ≤ max (G.dist x v : ℝ) (G.dist y v : ℝ) := le_max_left _ _
  linarith

/-- Symmetric form of **Lemma 6** (`lem:prunedBFS`): a $c_{y, x, \delta_L}$-pruned BFS from `y`
also visits every `(x, y, δ_L)`-acceptable node. -/
theorem acceptable_subset_prunedBfsSet_right [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {x y : V} {δ_L : ℝ} {v : V}
    (hacc : IsAcceptable G seen x y δ_L v) : v ∈ prunedBfsSet G y x δ_L := by
  rw [prunedBfsSet, mem_prunedBfsVisited_iff hconn, satisfiesPruneBound_iff, pruneThreshold,
    SimpleGraph.dist_comm (u := y) (v := x)]
  have hle := max_dist_le_of_isAcceptable hacc
  have hyv : (G.dist y v : ℝ) ≤ max (G.dist x v : ℝ) (G.dist y v : ℝ) := le_max_right _ _
  linarith

/-- Strengthened observation for Equation (1): every `(x, y, δ_L)`-acceptable node even satisfies
the tighter bound `ecc(v) - d(x, v) ≥ 3 δ_L + 3 / 2 - d(x, y)`. -/
theorem acceptable_subset_prunedBfsVisited_tighter [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {seen : Finset (Sym2 V)} {x y : V} {δ_L : ℝ} {v : V}
    (hacc : IsAcceptable G seen x y δ_L v) :
    v ∈ prunedBfsVisited G x (3 * δ_L + 3 / 2 - (G.dist x y : ℝ)) := by
  rw [mem_prunedBfsVisited_iff hconn, satisfiesPruneBound_iff]
  have hle := max_dist_le_of_isAcceptable hacc
  have hxv : (G.dist x v : ℝ) ≤ max (G.dist x v : ℝ) (G.dist y v : ℝ) := le_max_left _ _
  linarith

/-- **Lemma 7** (`lem:prunedBFS:distance`, `main.tex:486-488`): for any `z` with
`G.dist x y = G.dist x z`, we have `V_{x, z, δ_L} = V_{x, y, δ_L}`. -/
theorem prunedBfsSet_eq_of_dist_eq [Fintype V] {G : SimpleGraph V} {x y z : V} {δ_L : ℝ}
    (hdist : G.dist x y = G.dist x z) :
    prunedBfsSet G x z δ_L = prunedBfsSet G x y δ_L := by
  unfold prunedBfsSet pruneThreshold
  rw [hdist]

/-- Antitonicity of `prunedBfsVisited` in the pruning threshold `c`. -/
theorem prunedBfsVisited_subset_of_le [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    prunedBfsVisited G x c₂ ⊆ prunedBfsVisited G x c₁ := by
  intro v hv
  rw [mem_prunedBfsVisited_iff hconn, satisfiesPruneBound_iff] at hv ⊢
  exact hc.trans hv

/-- **Corollary 3** (`cor:prunedBFS:eq`, `main.tex:491-493`): for any `z` with
`G.dist x y ≥ G.dist x z`, we have `V_{x, z, δ_L} ⊆ V_{x, y, δ_L}`. -/
theorem prunedBfsSet_subset_of_dist_le [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x y z : V} {δ_L : ℝ} (hdist : G.dist x z ≤ G.dist x y) :
    prunedBfsSet G x z δ_L ⊆ prunedBfsSet G x y δ_L := by
  refine prunedBfsVisited_subset_of_le hconn ?_
  unfold pruneThreshold
  have hR : (G.dist x z : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_le.mpr hdist
  linarith

/-- **Corollary 4** (`cor:prunedBFS:sub`, `main.tex:495-497`): for any `δ > δ_L` (in fact
`δ_L ≤ δ`), we have `V_{x, y, δ} ⊆ V_{x, y, δ_L}`. -/
theorem prunedBfsSet_subset_of_delta_le [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} {δ δ_L : ℝ} (hδ : δ_L ≤ δ) :
    prunedBfsSet G x y δ ⊆ prunedBfsSet G x y δ_L := by
  refine prunedBfsVisited_subset_of_le hconn ?_
  unfold pruneThreshold
  linarith

/-- **Cached Pruned BFS Reuse Soundness** (`main.tex:499-502`): a pruned BFS from `x` computed
earlier at `(x, y', δ'_L)` with `G.dist x y ≤ G.dist x y'` and `δ'_L ≤ δ_L` remains valid for
`(x, y, δ_L)`: it contains `V_{x, y, δ_L}`, visits every `(x, y, δ_L)`-acceptable node, and
yields exact graph distances on all visited vertices. -/
theorem cached_prunedBfs_valid [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {x y y' : V} {δ_L δ'_L : ℝ}
    (hdist : G.dist x y ≤ G.dist x y') (hδ : δ'_L ≤ δ_L) :
    prunedBfsSet G x y δ_L ⊆ prunedBfsSet G x y' δ'_L ∧
    (∀ v : V, IsAcceptable G seen x y δ_L v →
      v ∈ prunedBfsSet G x y' δ'_L ∧
      prunedBfsDist G x (pruneThreshold G x y' δ'_L) v = G.dist x v) := by
  have hsub : prunedBfsSet G x y δ_L ⊆ prunedBfsSet G x y' δ'_L :=
    (prunedBfsSet_subset_of_dist_le hconn hdist).trans
      (prunedBfsSet_subset_of_delta_le hconn hδ)
  refine ⟨hsub, fun v hv ↦ ?_⟩
  have hmem : v ∈ prunedBfsSet G x y' δ'_L := hsub (acceptable_subset_prunedBfsSet hconn hv)
  exact ⟨hmem, prunedBfsDist_eq_dist hconn hmem⟩

/-- **Smaller-BFS Scanning Equivalence** (`main.tex:503`): to determine all `(x, y, δ_L)`-acceptable
or `c`-valuable vertices, it suffices to scan either `V_{x, y, δ_L}` or `V_{y, x, δ_L}` (hence
whichever is smaller). -/
theorem filter_acceptable_smaller_prunedBfs [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (seen : Finset (Sym2 V)) (c x y : V) (δ_L : ℝ) :
    let Vx := prunedBfsSet G x y δ_L
    let Vy := prunedBfsSet G y x δ_L
    let scan := if Vx.card ≤ Vy.card then Vx else Vy
    (∀ v : V, (v ∈ scan ∧ IsAcceptable G seen x y δ_L v) ↔ IsAcceptable G seen x y δ_L v) ∧
    (∀ v : V, (v ∈ scan ∧ IsValuable G seen c x y δ_L v) ↔ IsValuable G seen c x y δ_L v) := by
  have hmem : ∀ v : V, IsAcceptable G seen x y δ_L v →
      v ∈ if (prunedBfsSet G x y δ_L).card ≤ (prunedBfsSet G y x δ_L).card then
        prunedBfsSet G x y δ_L else prunedBfsSet G y x δ_L := fun v hv ↦ by
    split_ifs
    · exact acceptable_subset_prunedBfsSet hconn hv
    · exact acceptable_subset_prunedBfsSet_right hconn hv
  refine ⟨fun v ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hmem v h, h⟩⟩,
    fun v ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hmem v (isValuable_iff.mp h).1, h⟩⟩⟩

end PrunedBFS

/-! ### Bounded-Capacity LRU BFS Cache & Algorithm 2 (`alg:hyp2`, `main.tex:412-441, 520-527`) -/

section Algorithm2

variable {V : Type*}

/-- Entry in the LRU BFS cache (`main.tex:520-526`): visited vertex set `visited`, distance
function `distFn` computed by a pruned BFS, and last-access timestamp `age`. -/
@[ext]
structure BfsCacheEntry (V : Type*) where
  /-- Set of vertices visited by the cached pruned BFS. -/
  visited : Finset V
  /-- Distance map computed by the cached pruned BFS. -/
  distFn : V → ℕ
  /-- Last-access timestamp `a_x` (`main.tex:522`). -/
  age : ℕ

/-- Bounded-capacity LRU BFS cache (`main.tex:520-526`) with capacity `capacity`, monotonic access
counter `clock` (`τ`), and vertex-indexed cache map `entries`. -/
@[ext]
structure BfsCache (V : Type*) where
  /-- Maximum number of cached BFS entries `κ`. -/
  capacity : ℕ
  /-- Access counter `τ` incremented on every hit or insertion. -/
  clock : ℕ
  /-- Map from vertex `x` to its cached pruned BFS and age `a_x`. -/
  entries : V → Option (BfsCacheEntry V)

/-- Initially empty BFS cache with bounded capacity `κ` (`τ = 0`). -/
def emptyBfsCache (κ : ℕ) : BfsCache V where
  capacity := κ
  clock := 0
  entries := fun _ ↦ none

/-- Look up vertex `x` in the LRU BFS cache, or run a `c`-pruned BFS from `x` and insert it
(evicting a least-recently-used entry minimizing `age` when at capacity `κ > 0`,
`main.tex:520-526`). Returns the updated cache together with `(visited, distFn)`. -/
noncomputable def cacheAccess [Fintype V] (G : SimpleGraph V) (cache : BfsCache V)
    (x : V) (c : ℝ) : BfsCache V × Finset V × (V → ℕ) := by
  classical
  let τ' := cache.clock + 1
  exact match cache.entries x with
  | some entry =>
    let updated : BfsCache V :=
      { capacity := cache.capacity
        clock := τ'
        entries := Function.update cache.entries x (some { entry with age := τ' }) }
    (updated, entry.visited, entry.distFn)
  | none =>
    let vis := prunedBfsVisited G x c
    let dfn := prunedBfsDist G x c
    let newEntry : BfsCacheEntry V := ⟨vis, dfn, τ'⟩
    let keys : Finset V := Finset.univ.filter fun u ↦ (cache.entries u).isSome
    if cache.capacity = 0 then
      ({ cache with clock := τ' }, vis, dfn)
    else if keys.card < cache.capacity then
      ({ capacity := cache.capacity
         clock := τ'
         entries := Function.update cache.entries x (some newEntry) }, vis, dfn)
    else if hne : keys.Nonempty then
      let victim := Classical.choose (Finset.exists_min_image keys
        (fun u ↦ match cache.entries u with | some e => e.age | none => 0) hne)
      let afterEvict := Function.update cache.entries victim none
      ({ capacity := cache.capacity
         clock := τ'
         entries := Function.update afterEvict x (some newEntry) }, vis, dfn)
    else
      ({ cache with clock := τ' }, vis, dfn)

/-- Validity invariant for a BFS cache at current distance bound `d_cur` and current lower bound
`k_cur / 2`: every cached entry for vertex `u` was produced by a pruned BFS at some threshold
`c_u ≤ 3 * (k_cur / 2) - 3 / 2 - d_cur` and computes exact graph distances on all its visited
vertices. -/
def CacheValid [Fintype V] (G : SimpleGraph V) (d_cur k_cur : ℕ) (cache : BfsCache V) : Prop :=
  ∀ u : V, ∀ entry : BfsCacheEntry V, cache.entries u = some entry →
    ∃ c_u : ℝ,
      c_u ≤ 3 * ((k_cur : ℝ) / 2) - 3 / 2 - (d_cur : ℝ) ∧
      entry.visited = prunedBfsVisited G u c_u ∧
      ∀ v ∈ entry.visited, entry.distFn v = G.dist u v

/-- An empty BFS cache is valid for any `(d_cur, k_cur)`. -/
theorem cacheValid_empty [Fintype V] (G : SimpleGraph V) (d_cur k_cur κ : ℕ) :
    CacheValid G d_cur k_cur (emptyBfsCache κ) := by
  intro u entry h
  simp [emptyBfsCache] at h

/-- `CacheValid` is monotone as the distance decreases (`d' ≤ d`) and the lower bound increases
(`k ≤ k'`), reflecting Lemma 7 and Corollaries 3–4 (`main.tex:499-500`). -/
theorem CacheValid.mono [Fintype V] {G : SimpleGraph V} {d d' k k' : ℕ} {cache : BfsCache V}
    (hvalid : CacheValid G d k cache) (hd : d' ≤ d) (hk : k ≤ k') :
    CacheValid G d' k' cache := by
  intro u entry hu
  obtain ⟨c_u, hc_u, hvis, hdist⟩ := hvalid u entry hu
  refine ⟨c_u, ?_, hvis, hdist⟩
  have hdR : (d' : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hkR : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hk
  linarith

/-- Accessing or inserting a pruned BFS at threshold `c = 3 * (k / 2) - 3 / 2 - d` preserves
`CacheValid G d k` and returns a superset of `prunedBfsVisited G x c` with exact distances. -/
theorem cacheAccess_spec [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {d k : ℕ} {cache : BfsCache V} (hvalid : CacheValid G d k cache) (x : V) :
    let c := 3 * ((k : ℝ) / 2) - 3 / 2 - (d : ℝ)
    let res := cacheAccess G cache x c
    CacheValid G d k res.1 ∧
    prunedBfsVisited G x c ⊆ res.2.1 ∧
    (∀ v ∈ res.2.1, res.2.2 v = G.dist x v) ∧
    res.1.clock = cache.clock + 1 := by
  classical
  set c := 3 * ((k : ℝ) / 2) - 3 / 2 - (d : ℝ)
  unfold cacheAccess
  cases hx : cache.entries x with
  | some entry =>
    dsimp only
    obtain ⟨c_x, hcx_le, hvis, hdist⟩ := hvalid x entry hx
    refine ⟨?_, ?_, hdist, rfl⟩
    · intro u e hu
      by_cases hux : u = x
      · subst hux
        simp only [Function.update_self, Option.some.injEq] at hu
        subst hu
        exact ⟨c_x, hcx_le, hvis, hdist⟩
      · dsimp only at hu
        rw [Function.update_of_ne hux] at hu
        exact hvalid u e hu
    · rw [hvis]
      exact prunedBfsVisited_subset_of_le hconn hcx_le
  | none =>
    dsimp only
    have hself_dist : ∀ v ∈ prunedBfsVisited G x c, prunedBfsDist G x c v = G.dist x v :=
      fun v hv ↦ prunedBfsDist_eq_dist hconn hv
    split_ifs with hcap0 hlt hne
    · exact ⟨hvalid, Finset.Subset.refl _, hself_dist, rfl⟩
    · refine ⟨?_, Finset.Subset.refl _, hself_dist, rfl⟩
      intro u e hu
      by_cases hux : u = x
      · subst hux
        simp only [Function.update_self, Option.some.injEq] at hu
        subst hu
        exact ⟨c, le_rfl, rfl, hself_dist⟩
      · dsimp only at hu
        rw [Function.update_of_ne hux] at hu
        exact hvalid u e hu
    · refine ⟨?_, Finset.Subset.refl _, hself_dist, rfl⟩
      intro u e hu
      by_cases hux : u = x
      · subst hux
        simp only [Function.update_self, Option.some.injEq] at hu
        subst hu
        exact ⟨c, le_rfl, rfl, hself_dist⟩
      · dsimp only at hu
        rw [Function.update_of_ne hux] at hu
        set victim := Classical.choose (Finset.exists_min_image
          (Finset.univ.filter fun u ↦ (cache.entries u).isSome)
          (fun u ↦ match cache.entries u with | some e => e.age | none => 0) hne)
        by_cases huv : u = victim
        · subst huv
          simp only [Function.update_self, reduceCtorEq] at hu
        · rw [Function.update_of_ne huv] at hu
          exact hvalid u e hu
    · exact ⟨hvalid, Finset.Subset.refl _, hself_dist, rfl⟩

/-- Distance-map four-point evaluation using the cached pruned-BFS distances `dx`, `dy` from `x`
and `y` together with `dxy = G.dist x y` and `dvw = G.dist v w` (as provided by `next(F)` and
`mates(F, v, d)` in Algorithm 2, `main.tex:406`, `425`, `431`). -/
def twiceDeltaFromDists (dxy dvw dxv dyw dxw dyv : ℕ) : ℕ :=
  let s₁ := dxy + dvw
  let s₂ := dxv + dyw
  let s₃ := dxw + dyv
  max (s₁ - max s₂ s₃) (max (s₂ - max s₁ s₃) (s₃ - max s₁ s₂))

/-- When `dx`, `dy` agree with `G.dist x` and `G.dist y` at `v` and `w`, `twiceDeltaFromDists`
equals `twiceDeltaFour G x y v w`. -/
private lemma twiceDeltaFromDists_eq {G : SimpleGraph V} {x y v w : V} {dx dy : V → ℕ}
    (hxv : dx v = G.dist x v) (hyw : dy w = G.dist y w)
    (hxw : dx w = G.dist x w) (hyv : dy v = G.dist y v) :
    twiceDeltaFromDists (G.dist x y) (G.dist v w) (dx v) (dy w) (dx w) (dy v) =
      twiceDeltaFour G x y v w := by
  rw [hxv, hyw, hxw, hyv]
  unfold twiceDeltaFromDists
  dsimp only
  apply le_antisymm
  · have hle := (twiceDeltaFour_le_iff (G := G) (u := x) (v := y) (x := v) (y := w)
      (k := twiceDeltaFour G x y v w)).mp le_rfl
    rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at hle
    omega
  · rw [twiceDeltaFour_le_iff, fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
    omega

/-- One iteration body of **Algorithm 2** (`alg:hyp2`, lines 427–436):
uses the pruned-BFS visited sets `(Vx, dx)` and `(Vy, dy)`, scans the smaller of `Vx` and `Vy`
(`main.tex:503`) to classify `(x, y, δ_L)`-acceptable and `c`-valuable nodes using only `dx` and
`dy`, and evaluates `twiceDeltaFromDists` over `(v ∈ valuable, w ∈ mates[v] ∩ acceptable)`. -/
noncomputable def alg2PairUpdate (G : SimpleGraph V) (seen : Finset (Sym2 V))
    (c x y : V) (k : ℕ) (Vx Vy : Finset V) (dx dy : V → ℕ) : ℕ := by
  classical
  let scan := if Vx.card ≤ Vy.card then Vx else Vy
  let isAcc : V → Prop := fun v ↦
    v ∈ Vx ∧ v ∈ Vy ∧
    HasSeenMate seen v ∧
    ¬ (min (dx v : ℝ) (dy v : ℝ) ≤ (k : ℝ) / 2) ∧
    ¬ (2 * (ecc G v : ℝ) - (dx v : ℝ) - (dy v : ℝ) <
        4 * ((k : ℝ) / 2) + 2 - (G.dist x y : ℝ)) ∧
    ¬ ((ecc G v : ℝ) + (G.dist x y : ℝ) - 3 * ((k : ℝ) / 2) - 3 / 2 <
        max (dx v : ℝ) (dy v : ℝ))
  let isVal : V → Prop := fun v ↦
    isAcc v ∧ (dx v : ℝ) + (dy v : ℝ) - (G.dist x y : ℝ) <
      2 * (G.dist c v : ℝ) - 2 * ((k : ℝ) / 2)
  let acceptable := scan.filter isAcc
  let valuable := scan.filter isVal
  let best := valuable.sup fun v ↦
    (acceptable.filter fun w ↦ s(v, w) ∈ seen).sup fun w ↦
      twiceDeltaFromDists (G.dist x y) (G.dist v w) (dx v) (dy w) (dx w) (dy v)
  exact max k best

/-- When `(Vx, dx)` and `(Vy, dy)` contain `V_{x, y, k/2}` and `V_{y, x, k/2}` respectively with
exact distances on all visited nodes, `alg2PairUpdate` equals `borassiPairUpdate` exactly! -/
theorem alg2PairUpdate_eq_borassiPairUpdate [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {c x y : V} {k : ℕ} {Vx Vy : Finset V} {dx dy : V → ℕ}
    (hVx : prunedBfsSet G x y ((k : ℝ) / 2) ⊆ Vx)
    (hVy : prunedBfsSet G y x ((k : ℝ) / 2) ⊆ Vy)
    (hdx : ∀ v ∈ Vx, dx v = G.dist x v) (hdy : ∀ v ∈ Vy, dy v = G.dist y v) :
    alg2PairUpdate G seen c x y k Vx Vy dx dy = borassiPairUpdate G seen c x y k := by
  classical
  have hacc_iff : ∀ v : V,
      (v ∈ (if Vx.card ≤ Vy.card then Vx else Vy) ∧
        v ∈ Vx ∧ v ∈ Vy ∧
        HasSeenMate seen v ∧
        ¬ (min (dx v : ℝ) (dy v : ℝ) ≤ (k : ℝ) / 2) ∧
        ¬ (2 * (ecc G v : ℝ) - (dx v : ℝ) - (dy v : ℝ) <
            4 * ((k : ℝ) / 2) + 2 - (G.dist x y : ℝ)) ∧
        ¬ ((ecc G v : ℝ) + (G.dist x y : ℝ) - 3 * ((k : ℝ) / 2) - 3 / 2 <
            max (dx v : ℝ) (dy v : ℝ))) ↔
        IsAcceptable G seen x y ((k : ℝ) / 2) v := by
    intro v
    constructor
    · rintro ⟨_, hvx, hvy, h1, h2, h3, h4⟩
      rw [hdx v hvx, hdy v hvy] at h2 h3 h4
      rw [isAcceptable_iff, isSkippable_iff]
      push Not
      exact ⟨h1, by linarith [not_le.mp h2], by linarith [not_lt.mp h3], by linarith [not_lt.mp h4]⟩
    · intro hacc
      have hvx : v ∈ Vx := hVx (acceptable_subset_prunedBfsSet hconn hacc)
      have hvy : v ∈ Vy := hVy (acceptable_subset_prunedBfsSet_right hconn hacc)
      have hscan : v ∈ (if Vx.card ≤ Vy.card then Vx else Vy) := by
        split_ifs <;> assumption
      rw [isAcceptable_iff, isSkippable_iff] at hacc
      push Not at hacc
      rw [hdx v hvx, hdy v hvy]
      exact ⟨hscan, hvx, hvy, hacc.1, not_le.mpr hacc.2.1, not_lt.mpr hacc.2.2.1,
        not_lt.mpr hacc.2.2.2⟩
  apply le_antisymm
  · unfold alg2PairUpdate
    dsimp only
    refine max_le (le_borassiPairUpdate G seen c x y k) (Finset.sup_le fun v hv ↦
      Finset.sup_le fun w hw ↦ ?_)
    rw [Finset.mem_filter] at hv hw
    obtain ⟨hscan_v, hacc_v', hval_v'⟩ := hv
    have hacc_v : IsAcceptable G seen x y ((k : ℝ) / 2) v := (hacc_iff v).mp ⟨hscan_v, hacc_v'⟩
    have hval_v : IsValuable G seen c x y ((k : ℝ) / 2) v := by
      rw [isValuable_iff]
      refine ⟨hacc_v, ?_⟩
      rwa [hdx v hacc_v'.1, hdy v hacc_v'.2.1] at hval_v'
    rw [Finset.mem_filter] at hw
    obtain ⟨⟨hscan_w, hacc_w'⟩, hvw⟩ := hw
    have hacc_w : IsAcceptable G seen x y ((k : ℝ) / 2) w := (hacc_iff w).mp ⟨hscan_w, hacc_w'⟩
    rw [twiceDeltaFromDists_eq (hdx v hacc_v'.1) (hdy w hacc_w'.2.1)
      (hdx w hacc_w'.1) (hdy v hacc_v'.2.1)]
    exact (borassiPairUpdate_le_iff.mp le_rfl).2 v w hval_v hacc_w hvw
  · rw [borassiPairUpdate_le_iff]
    unfold alg2PairUpdate
    dsimp only
    refine ⟨le_max_left k _, fun v w hval_v hacc_w hvw ↦ ?_⟩
    have hacc_v : IsAcceptable G seen x y ((k : ℝ) / 2) v := (isValuable_iff.mp hval_v).1
    obtain ⟨hscan_v, hacc_v'⟩ := (hacc_iff v).mpr hacc_v
    obtain ⟨hscan_w, hacc_w'⟩ := (hacc_iff w).mpr hacc_w
    have hval_v' : (dx v : ℝ) + (dy v : ℝ) - (G.dist x y : ℝ) <
        2 * (G.dist c v : ℝ) - 2 * ((k : ℝ) / 2) := by
      rw [hdx v hacc_v'.1, hdy v hacc_v'.2.1]
      exact (isValuable_iff.mp hval_v).2
    refine le_trans ?_ (le_max_right k _)
    let scan := if Vx.card ≤ Vy.card then Vx else Vy
    let isAcc : V → Prop := fun u ↦
      u ∈ Vx ∧ u ∈ Vy ∧
      HasSeenMate seen u ∧
      ¬ (min (dx u : ℝ) (dy u : ℝ) ≤ (k : ℝ) / 2) ∧
      ¬ (2 * (ecc G u : ℝ) - (dx u : ℝ) - (dy u : ℝ) <
          4 * ((k : ℝ) / 2) + 2 - (G.dist x y : ℝ)) ∧
      ¬ ((ecc G u : ℝ) + (G.dist x y : ℝ) - 3 * ((k : ℝ) / 2) - 3 / 2 <
          max (dx u : ℝ) (dy u : ℝ))
    let isVal : V → Prop := fun u ↦
      isAcc u ∧ (dx u : ℝ) + (dy u : ℝ) - (G.dist x y : ℝ) <
        2 * (G.dist c u : ℝ) - 2 * ((k : ℝ) / 2)
    have hv_mem : v ∈ scan.filter isVal :=
      Finset.mem_filter.mpr ⟨hscan_v, hacc_v', hval_v'⟩
    refine le_trans ?_ (Finset.le_sup (f := fun v ↦
      ((scan.filter isAcc).filter fun w ↦ s(v, w) ∈ seen).sup fun w ↦
        twiceDeltaFromDists (G.dist x y) (G.dist v w) (dx v) (dy w) (dx w) (dy v)) hv_mem)
    have hw_mem : w ∈ (scan.filter isAcc).filter (fun w ↦ s(v, w) ∈ seen) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hscan_w, hacc_w'⟩, hvw⟩
    rw [← twiceDeltaFromDists_eq (hdx v hacc_v'.1) (hdy w hacc_w'.2.1)
      (hdx w hacc_w'.1) (hdy v hacc_v'.2.1)]
    exact Finset.le_sup (f := fun w ↦
      twiceDeltaFromDists (G.dist x y) (G.dist v w) (dx v) (dy w) (dx w) (dy v)) hw_mem

/-- Main loop of **Algorithm 2** (`alg:hyp2`, `main.tex:412-441`): iterates over the far-apart
pair stream `F` while maintaining `(seen, k, cache)` and counting BFS cache accesses (2 per
non-terminating iteration, lines 427–428). Returns `(finalTwiceDelta, cacheAccessCount)`. -/
noncomputable def alg2Loop [Fintype V] (G : SimpleGraph V) (c : V) :
    List (V × V) → Finset (Sym2 V) → ℕ → BfsCache V → ℕ × ℕ
  | [], _, k, _ => (k, 0)
  | (x, y) :: rest, seen, k, cache =>
    if G.dist x y ≤ k then
      (k, 0)
    else
      let thresh := pruneThreshold G x y ((k : ℝ) / 2)
      let (cache₁, Vx, dx) := cacheAccess G cache x thresh
      let (cache₂, Vy, dy) := cacheAccess G cache₁ y thresh
      let k' := alg2PairUpdate G seen c x y k Vx Vy dx dy
      let (resK, accRest) := alg2Loop G c rest (insertPair seen x y) k' cache₂
      (resK, accRest + 2)

/-- **Algorithm 2** (`alg:hyp2`, `main.tex:412-441`): Coudert–Nusser–Viennot memory-efficient
hyperbolicity algorithm combining the lazy far-apart pair iterator (`enumerateFarApartPairs`),
lower-bound heuristic initialization (`k₀ / 2`), bounded-capacity LRU BFS cache (`κ`), and
pruned BFS. -/
noncomputable def coudertNusserViennotHyperbolicity [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (c : V) (k₀ κ : ℕ) : ℝ :=
  ((alg2Loop G c (enumerateFarApartPairs G) ∅ k₀ (emptyBfsCache κ)).1 : ℝ) / 2

/-- Number of BFS cache accesses performed by Algorithm 2 (`main.tex:527`). -/
noncomputable def alg2CacheAccesses [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (c : V) (k₀ κ : ℕ) : ℕ :=
  (alg2Loop G c (enumerateFarApartPairs G) ∅ k₀ (emptyBfsCache κ)).2

/-- Lockstep equivalence between `alg2Loop` and `borassiLoop` starting from the same `(seen, k)`,
and exact cache-access bound along any decreasing-distance list `F`. -/
private lemma alg2Loop_eq_borassiLoop_and_accesses [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {c : V} :
    ∀ (F : List (V × V)) (seen : Finset (Sym2 V)) (k : ℕ) (cache : BfsCache V),
      F.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) →
      (∀ p ∈ F, CacheValid G (G.dist p.1 p.2) k cache) →
      (alg2Loop G c F seen k cache).1 = borassiLoop G c F seen k ∧
      (∀ u₁ u₂ v₁ v₂ : V,
        twiceDeltaFour G u₁ u₂ v₁ v₂ = twiceHyperbolicity G →
        fourPointSum₂ G u₁ u₂ v₁ v₂ ≤ fourPointSum₁ G u₁ u₂ v₁ v₂ →
        fourPointSum₃ G u₁ u₂ v₁ v₂ ≤ fourPointSum₁ G u₁ u₂ v₁ v₂ →
        s(u₁, u₂) ≠ s(v₁, v₂) →
        (s(u₁, u₂) ∈ seen ∨ ∃ p ∈ F, s(p.1, p.2) = s(u₁, u₂)) →
        (s(v₁, v₂) ∈ seen ∨ ∃ p ∈ F, s(p.1, p.2) = s(v₁, v₂)) →
        (s(u₁, u₂) ∈ seen ∧ s(v₁, v₂) ∈ seen → twiceHyperbolicity G ≤ k) →
        (alg2Loop G c F seen k cache).2 ≤
          2 * (F.filter fun p ↦ twiceHyperbolicity G ≤ G.dist p.1 p.2).length) := by
  intro F
  induction F with
  | nil =>
    intro seen k cache _ _
    rw [borassiLoop_nil]
    exact ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _⟩
  | cons p rest ih =>
    intro seen k cache hchain hvalid_all
    rcases p with ⟨x, y⟩
    have hvalid_xy : CacheValid G (G.dist x y) k cache :=
      hvalid_all (x, y) (List.mem_cons_self ..)
    unfold alg2Loop
    rw [borassiLoop_cons]
    by_cases hstop : G.dist x y ≤ k
    · simp only [hstop, ↓reduceIte]
      exact ⟨trivial, fun _ _ _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _⟩
    · simp only [hstop, ↓reduceIte]
      have hthresh : pruneThreshold G x y ((k : ℝ) / 2) =
          3 * ((k : ℝ) / 2) - 3 / 2 - (G.dist x y : ℝ) := rfl
      have hacc1 := cacheAccess_spec hconn hvalid_xy x
      set cache₁ := (cacheAccess G cache x (pruneThreshold G x y ((k : ℝ) / 2))).1
      set Vx := (cacheAccess G cache x (pruneThreshold G x y ((k : ℝ) / 2))).2.1
      set dx := (cacheAccess G cache x (pruneThreshold G x y ((k : ℝ) / 2))).2.2
      have hacc2 := cacheAccess_spec hconn hacc1.1 y
      set cache₂ := (cacheAccess G cache₁ y (pruneThreshold G x y ((k : ℝ) / 2))).1
      set Vy := (cacheAccess G cache₁ y (pruneThreshold G x y ((k : ℝ) / 2))).2.1
      set dy := (cacheAccess G cache₁ y (pruneThreshold G x y ((k : ℝ) / 2))).2.2
      have hVy_sub : prunedBfsSet G y x ((k : ℝ) / 2) ⊆ Vy := by
        have hsym_t : pruneThreshold G y x ((k : ℝ) / 2) =
            3 * ((k : ℝ) / 2) - 3 / 2 - (G.dist x y : ℝ) := by
          unfold pruneThreshold
          rw [SimpleGraph.dist_comm]
        rw [prunedBfsSet, hsym_t]
        exact hacc2.2.1
      have hupd_eq : alg2PairUpdate G seen c x y k Vx Vy dx dy =
          borassiPairUpdate G seen c x y k :=
        alg2PairUpdate_eq_borassiPairUpdate hconn hacc1.2.1 hVy_sub hacc1.2.2.1 hacc2.2.2.1
      set k' := borassiPairUpdate G seen c x y k
      have hk_le : k ≤ k' := le_borassiPairUpdate G seen c x y k
      have hchain_rest : rest.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons q qs => exact (List.isChain_cons_cons.mp hchain).2
      have hvalid_rest : ∀ q ∈ rest, CacheValid G (G.dist q.1 q.2) k' cache₂ := fun q hq ↦
        hacc2.1.mono (dist_le_head_of_isChain hchain q hq) hk_le
      obtain ⟨heq_rest, hacc_rest⟩ := ih (insertPair seen x y) k' cache₂ hchain_rest hvalid_rest
      rw [hupd_eq]
      refine ⟨heq_rest, ?_⟩
      intro u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs hu hv hboth
      -- Show `twiceHyperbolicity G ≤ G.dist x y`: otherwise both `u` and `v` are already in `seen`,
      -- forcing `twiceHyperbolicity G ≤ k`, contradicting `¬ G.dist x y ≤ k`!
      have hge_hyp : twiceHyperbolicity G ≤ G.dist x y := by
        by_contra hlt_hyp
        push Not at hlt_hyp
        have hshape := twiceDeltaFour_le_min_of_sum₁_max hconn h12 h13
        rw [htd] at hshape
        have hu_seen : s(u₁, u₂) ∈ seen := by
          refine hu.resolve_right ?_
          rintro ⟨q, hq, hqeq⟩
          have hdq : G.dist u₁ u₂ = G.dist q.1 q.2 := by
            rw [Sym2.eq_iff] at hqeq
            rcases hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact SimpleGraph.dist_comm
          have hqle : G.dist q.1 q.2 ≤ G.dist x y := by
            rw [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact le_rfl
            · exact dist_le_head_of_isChain hchain q hq
          omega
        have hv_seen : s(v₁, v₂) ∈ seen := by
          refine hv.resolve_right ?_
          rintro ⟨q, hq, hqeq⟩
          have hdq : G.dist v₁ v₂ = G.dist q.1 q.2 := by
            rw [Sym2.eq_iff] at hqeq
            rcases hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact SimpleGraph.dist_comm
          have hqle : G.dist q.1 q.2 ≤ G.dist x y := by
            rw [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact le_rfl
            · exact dist_le_head_of_isChain hchain q hq
          omega
        have hle_k := hboth ⟨hu_seen, hv_seen⟩
        omega
      have hu' : s(u₁, u₂) ∈ insertPair seen x y ∨ ∃ q ∈ rest, s(q.1, q.2) = s(u₁, u₂) := by
        rcases hu with h | ⟨q, hq, hqeq⟩
        · exact Or.inl (mem_insertPair.mpr (Or.inr h))
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (mem_insertPair.mpr (Or.inl hqeq.symm))
          · exact Or.inr ⟨q, hq, hqeq⟩
      have hv' : s(v₁, v₂) ∈ insertPair seen x y ∨ ∃ q ∈ rest, s(q.1, q.2) = s(v₁, v₂) := by
        rcases hv with h | ⟨q, hq, hqeq⟩
        · exact Or.inl (mem_insertPair.mpr (Or.inr h))
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (mem_insertPair.mpr (Or.inl hqeq.symm))
          · exact Or.inr ⟨q, hq, hqeq⟩
      have hboth' : s(u₁, u₂) ∈ insertPair seen x y ∧ s(v₁, v₂) ∈ insertPair seen x y →
          twiceHyperbolicity G ≤ k' := by
        rintro ⟨hu_ins, hv_ins⟩
        rw [mem_insertPair] at hu_ins hv_ins
        have hcapture : ∀ a b : V,
            twiceDeltaFour G x y a b = twiceHyperbolicity G →
            fourPointSum₂ G x y a b ≤ fourPointSum₁ G x y a b →
            fourPointSum₃ G x y a b ≤ fourPointSum₁ G x y a b →
            s(a, b) ∈ seen → twiceHyperbolicity G ≤ k' := by
          intro a b hab h12ab h13ab hab_seen
          by_cases hge : twiceHyperbolicity G ≤ k
          · exact hge.trans hk_le
          · push Not at hge
            have hgt_real : (k : ℝ) / 2 < deltaFour G x y a b := by
              rw [deltaFour_eq_twiceDeltaFour_div_two]
              have : (k : ℝ) < (twiceDeltaFour G x y a b : ℝ) := by
                rw [hab]; exact_mod_cast hge
              linarith
            obtain ⟨hacc_a, hacc_b⟩ :=
              isAcceptable_both_of_deltaFour_gt hconn hab_seen h12ab h13ab hgt_real
            have hval := exists_isValuable_of_deltaFour_gt hconn c hab_seen h12ab h13ab hgt_real
            have hle_upd := (borassiPairUpdate_le_iff (G := G) (seen := seen) (c := c)
              (x := x) (y := y) (k := k) (m := k').mp le_rfl).2
            rcases hval with hva | hvb
            · exact hab ▸ hle_upd a b hva hacc_b hab_seen
            · have hswap := twiceDeltaFour_swap_right G x y b a
              rw [← hab, hswap]
              exact hle_upd b a hvb hacc_a (Sym2.eq_swap ▸ hab_seen)
        rcases hu_ins with hueq | hu_s
        · rcases hv_ins with hveq | hv_s
          · exact absurd (hueq.trans hveq.symm) hne_pairs
          · rw [Sym2.eq_iff] at hueq
            rcases hueq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcapture v₁ v₂ htd h12 h13 hv_s
            · refine hcapture v₁ v₂ ?_ ?_ ?_ hv_s
              · rw [twiceDeltaFour_swap_left]; exact htd
              · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h13 ⊢
                have := G.dist_comm (u := u₁) (v := u₂); omega
              · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h12 ⊢
                have := G.dist_comm (u := u₁) (v := u₂); omega
        · rcases hv_ins with hveq | hv_s
          · rw [Sym2.eq_iff] at hveq
            rcases hveq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine hcapture u₁ u₂ ?_ ?_ ?_ hu_s
              · rw [twiceDeltaFour_swap_pairs]; exact htd
              · simp only [fourPointSum₁_eq, fourPointSum₂_eq] at h12 ⊢
                have := G.dist_comm (u := v₁) (v := u₁)
                have := G.dist_comm (u := v₂) (v := u₂); omega
              · simp only [fourPointSum₁_eq, fourPointSum₃_eq] at h13 ⊢
                have := G.dist_comm (u := v₁) (v := u₂)
                have := G.dist_comm (u := v₂) (v := u₁); omega
            · refine hcapture u₁ u₂ ?_ ?_ ?_ hu_s
              · rw [twiceDeltaFour_swap_left, twiceDeltaFour_swap_pairs]; exact htd
              · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h13 ⊢
                have := G.dist_comm (u := v₁) (v := v₂)
                have := G.dist_comm (u := v₂) (v := u₁)
                have := G.dist_comm (u := v₁) (v := u₂); omega
              · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h12 ⊢
                have := G.dist_comm (u := v₁) (v := v₂)
                have := G.dist_comm (u := v₂) (v := u₂)
                have := G.dist_comm (u := v₁) (v := u₁); omega
          · exact (hboth ⟨hu_s, hv_s⟩).trans hk_le
      have hrest_bound := hacc_rest u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs hu' hv' hboth'
      have hfilt : (((x, y) :: rest).filter fun p ↦ twiceHyperbolicity G ≤ G.dist p.1 p.2).length =
          (rest.filter fun p ↦ twiceHyperbolicity G ≤ G.dist p.1 p.2).length + 1 := by
        simp [hge_hyp]
      omega

/-- **Correctness of Algorithm 2** (`alg:hyp2`, `main.tex:412-441`): for any finite connected
graph `G`, any pivot `c : V`, any valid initial half-integer heuristic lower bound
`k₀ / 2 ≤ hyperbolicity G`, and any BFS cache capacity `κ`, Algorithm 2 computes the exact
hyperbolicity `hyperbolicity G`. -/
theorem coudertNusserViennotHyperbolicity_eq_hyperbolicity [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hconn : G.Connected) (c : V) {k₀ : ℕ}
    (hk₀ : (k₀ : ℝ) / 2 ≤ hyperbolicity G) (κ : ℕ) :
    coudertNusserViennotHyperbolicity G c k₀ κ = hyperbolicity G := by
  have hk₀_nat : k₀ ≤ twiceHyperbolicity G := by
    rw [hyperbolicity_eq_twiceHyperbolicity_div_two] at hk₀
    have : (k₀ : ℝ) ≤ (twiceHyperbolicity G : ℝ) := by linarith
    exact Nat.cast_le.mp this
  obtain ⟨_, hchain, hmem⟩ := enumerateFarApartPairs_spec hconn
  have hvalid0 : ∀ p ∈ enumerateFarApartPairs G,
      CacheValid G (G.dist p.1 p.2) k₀ (emptyBfsCache κ) :=
    fun p _ ↦ cacheValid_empty G (G.dist p.1 p.2) k₀ κ
  obtain ⟨heq_borassi, _⟩ :=
    alg2Loop_eq_borassiLoop_and_accesses hconn (enumerateFarApartPairs G) ∅ k₀ (emptyBfsCache κ)
      hchain hvalid0
  rw [coudertNusserViennotHyperbolicity, heq_borassi, hyperbolicity_eq_twiceHyperbolicity_div_two]
  congr 1
  norm_cast
  have hle : borassiLoop G c (enumerateFarApartPairs G) ∅ k₀ ≤ twiceHyperbolicity G :=
    borassiLoop_le_twiceHyperbolicity _ _ _ hk₀_nat
  apply le_antisymm hle
  by_cases hzero : twiceHyperbolicity G = 0
  · rw [hzero]; exact Nat.zero_le _
  · obtain ⟨u₁, u₂, v₁, v₂, hfa_u, hfa_v, hdelta, h12, h13⟩ :=
      exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max hconn
    have htd : twiceDeltaFour G u₁ u₂ v₁ v₂ = twiceHyperbolicity G := by
      rw [deltaFour_eq_twiceDeltaFour_div_two,
        hyperbolicity_eq_twiceHyperbolicity_div_two] at hdelta
      have : (twiceDeltaFour G u₁ u₂ v₁ v₂ : ℝ) = (twiceHyperbolicity G : ℝ) := by linarith
      exact Nat.cast_injective this
    have hne_u : u₁ ≠ u₂ := by
      rintro rfl
      rw [twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_v : v₁ ≠ v₂ := by
      rintro rfl
      rw [twiceDeltaFour_swap_pairs, twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_pairs : s(u₁, u₂) ≠ s(v₁, v₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
      · rw [twiceDeltaFour_swap_right, twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
    have hcov : ∀ a b : V, a ≠ b → IsFarApart G a b →
        ∃ p ∈ enumerateFarApartPairs G, s(p.1, p.2) = s(a, b) := fun a b hne hfa ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), (hmem (a, b)).mpr ⟨hlt, hfa⟩, rfl⟩
      · exact ⟨(b, a), (hmem (b, a)).mpr ⟨hgt, hfa.symm⟩, Sym2.eq_swap⟩
    exact twiceHyperbolicity_le_borassiLoop hconn (enumerateFarApartPairs G) ∅ k₀ hchain
      u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs
      (Or.inr (hcov u₁ u₂ hne_u hfa_u)) (Or.inr (hcov v₁ v₂ hne_v hfa_v))
      (fun h ↦ absurd h.1 (Finset.notMem_empty _))

/-- **BFS Cache Access Bound** (`main.tex:527`): Algorithm 2 accesses the BFS cache at most twice
the number of unordered far-apart pairs at distance at least `2 δ(G)`. -/
theorem alg2_cacheAccesses_le [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hconn : G.Connected) (c : V) (k₀ κ : ℕ) :
    alg2CacheAccesses G c k₀ κ ≤
      2 * ((enumerateFarApartPairs G).filter
        fun p ↦ twiceHyperbolicity G ≤ G.dist p.1 p.2).length := by
  obtain ⟨_, hchain, hmem⟩ := enumerateFarApartPairs_spec hconn
  have hvalid0 : ∀ p ∈ enumerateFarApartPairs G,
      CacheValid G (G.dist p.1 p.2) k₀ (emptyBfsCache κ) :=
    fun p _ ↦ cacheValid_empty G (G.dist p.1 p.2) k₀ κ
  by_cases hzero : twiceHyperbolicity G = 0
  · -- When `δ(G) = 0`, every pair has `0 ≤ G.dist p.1 p.2`, so the filter keeps all pairs,
    -- and `alg2Loop` performs at most 2 accesses per pair in `F`.
    have hall : ((enumerateFarApartPairs G).filter fun p ↦
        twiceHyperbolicity G ≤ G.dist p.1 p.2) = enumerateFarApartPairs G := by
      rw [List.filter_eq_self]
      intro p _
      simp [hzero]
    rw [hall, alg2CacheAccesses]
    have htriv : ∀ (F : List (V × V)) (seen : Finset (Sym2 V)) (k : ℕ) (cache : BfsCache V),
        (alg2Loop G c F seen k cache).2 ≤ 2 * F.length := by
      intro F
      induction F with
      | nil => intro _ _ _; simp [alg2Loop]
      | cons p rest ih =>
        intro seen k cache
        rcases p with ⟨x, y⟩
        unfold alg2Loop
        split_ifs
        · simp
        · rcases h1 : cacheAccess G cache x (pruneThreshold G x y ((k : ℝ) / 2)) with ⟨c₁, Vx, dx⟩
          rcases h2 : cacheAccess G c₁ y (pruneThreshold G x y ((k : ℝ) / 2)) with ⟨c₂, Vy, dy⟩
          have hih := ih (insertPair seen x y) (alg2PairUpdate G seen c x y k Vx Vy dx dy) c₂
          simp only [h1, h2, List.length_cons]
          omega
    exact htriv _ _ _ _
  · obtain ⟨_, hacc⟩ :=
      alg2Loop_eq_borassiLoop_and_accesses hconn (enumerateFarApartPairs G) ∅ k₀ (emptyBfsCache κ)
        hchain hvalid0
    obtain ⟨u₁, u₂, v₁, v₂, hfa_u, hfa_v, hdelta, h12, h13⟩ :=
      exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max hconn
    have htd : twiceDeltaFour G u₁ u₂ v₁ v₂ = twiceHyperbolicity G := by
      rw [deltaFour_eq_twiceDeltaFour_div_two,
        hyperbolicity_eq_twiceHyperbolicity_div_two] at hdelta
      have : (twiceDeltaFour G u₁ u₂ v₁ v₂ : ℝ) = (twiceHyperbolicity G : ℝ) := by linarith
      exact Nat.cast_injective this
    have hne_u : u₁ ≠ u₂ := by
      rintro rfl
      rw [twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_v : v₁ ≠ v₂ := by
      rintro rfl
      rw [twiceDeltaFour_swap_pairs, twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_pairs : s(u₁, u₂) ≠ s(v₁, v₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
      · rw [twiceDeltaFour_swap_right, twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
    have hcov : ∀ a b : V, a ≠ b → IsFarApart G a b →
        ∃ p ∈ enumerateFarApartPairs G, s(p.1, p.2) = s(a, b) := fun a b hne hfa ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), (hmem (a, b)).mpr ⟨hlt, hfa⟩, rfl⟩
      · exact ⟨(b, a), (hmem (b, a)).mpr ⟨hgt, hfa.symm⟩, Sym2.eq_swap⟩
    exact hacc u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs
      (Or.inr (hcov u₁ u₂ hne_u hfa_u)) (Or.inr (hcov v₁ v₂ hne_v hfa_v))
      (fun h ↦ absurd h.1 (Finset.notMem_empty _))

end Algorithm2

end Papers.arxiv_2104_12523
