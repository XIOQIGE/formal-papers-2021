module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.SpanEquiv

/-!
# `n`-Friendly Graphs, Harmonic-Even Graphs, and Span Bounds (`arXiv:2111.08980`)

This module formalizes Section 6 (Open problems) of Banič and Taranenko, *Span of a Graph:
Keeping the Safety Distance* (`arXiv:2111.08980`, DMTCS 25:1, 2023):

1. The family $\mathcal{G}_n$ of $n$-friendly graphs (`IsNFriendly`) together with basic metric
   properties (`one_le`, `connected`, `le_ediam`, `le_diam`, `exists_dist_eq`,
   `exists_dist_eq_of_vert`, `le_toNat_radius`).
2. Even graphs (`IsEvenGraph`) and harmonic-even graphs (`IsHarmonicEvenGraph`), the unique
   antipodal map `IsEvenGraph.antipode`, its involutivity, and the antipodal graph automorphism
   `IsHarmonicEvenGraph.antipodeIso : G ≃g G`.
3. The three example families of $n$-friendly graphs:
   - every finite nontrivial harmonic-even graph $G$ is $\mathrm{diam}(G)$-friendly
     (`IsHarmonicEvenGraph.isNFriendly_diam`),
   - every cycle $C_k$ with $n \ge 3$ and $k \ge 2n$ is $n$-friendly (`cycleGraph_isNFriendly`),
   - every hypercube $Q_k$ with $n \ge 2$ and $k \ge n$ is $n$-friendly
     (`hypercubeGraph_isNFriendly`).
4. Span bounds for finite $n$-friendly graphs (`IsNFriendly.span_bounds`): lower and upper
   bounds for all six span variants (strong, direct, and Cartesian edge and vertex spans),
   together with exact equality to $\mathrm{rad}(G)$ for the strong and direct spans when
   $n = \mathrm{rad}(G)$.
5. Concrete joint non-vacuity witnesses on `cycleGraph 6` and `hypercubeGraph 3`, plus
   `hypercubeGraph_one_isNFriendly` and nonemptiness of `\mathcal{G}_n` for all `1 ≤ n`
   (`exists_isNFriendly`).

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- Section 6 (`Open problems`, lines 792–841): nonemptiness of `\mathcal{G}_n` (`exists_isNFriendly`,
  L801), `def:familyGn` (L803–805), even and harmonic-even graphs (L807), example bullets
  (L811–813), and the span-bounds observation (L816–833).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 1. `n`-Friendly Graphs -/

section NFriendly

variable {V : Type*} {n : ℕ} {G : SimpleGraph V}

/-- A graph `G` is *`n`-friendly* if `1 ≤ n`, `G` is connected with extended diameter at least
`n`, and whenever `G.dist u v = n` and `w` is adjacent to `u`, there exists a neighbor `z` of
`v` at distance `n` from `w`. -/
def IsNFriendly (n : ℕ) (G : SimpleGraph V) : Prop :=
  1 ≤ n ∧ G.Connected ∧ (n : ℕ∞) ≤ G.ediam ∧
    ∀ u v w : V, G.dist u v = n → G.Adj u w → ∃ z : V, G.Adj v z ∧ G.dist w z = n

/-- Definitional expansion of `IsNFriendly`. -/
theorem isNFriendly_def (n : ℕ) (G : SimpleGraph V) :
    IsNFriendly n G =
      (1 ≤ n ∧ G.Connected ∧ (n : ℕ∞) ≤ G.ediam ∧
        ∀ u v w : V, G.dist u v = n → G.Adj u w → ∃ z : V, G.Adj v z ∧ G.dist w z = n) := (rfl)

/-- Characterizing equivalence for `IsNFriendly`. -/
@[simp, grind =]
theorem isNFriendly_iff :
    IsNFriendly n G ↔
      1 ≤ n ∧ G.Connected ∧ (n : ℕ∞) ≤ G.ediam ∧
        ∀ u v w : V, G.dist u v = n → G.Adj u w → ∃ z : V, G.Adj v z ∧ G.dist w z = n :=
  Iff.rfl

/-- An `n`-friendly graph has positive parameter `1 ≤ n`. -/
theorem IsNFriendly.one_le (h : IsNFriendly n G) : 1 ≤ n :=
  (isNFriendly_iff.mp h).1

/-- Every `n`-friendly graph is connected. -/
theorem IsNFriendly.connected (h : IsNFriendly n G) : G.Connected :=
  (isNFriendly_iff.mp h).2.1

/-- The extended diameter of an `n`-friendly graph is at least `n`. -/
theorem IsNFriendly.le_ediam (h : IsNFriendly n G) : (n : ℕ∞) ≤ G.ediam :=
  (isNFriendly_iff.mp h).2.2.1

/-- The natural-number diameter of a finite `n`-friendly graph is at least `n`. -/
theorem IsNFriendly.le_diam [Finite V] (h : IsNFriendly n G) : n ≤ G.diam := by
  have hne : G.ediam ≠ ⊤ := h.connected.ediam_ne_top
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_diam_eq_ediam_iff.mpr hne]
  exact h.le_ediam

/-- One-step lifting property of an `n`-friendly graph: moving `u` to an adjacent vertex `w`
can be matched by moving `v` to an adjacent vertex `z` while preserving distance `n`. -/
theorem IsNFriendly.exists_adj_dist_eq (h : IsNFriendly n G) {u v w : V}
    (huv : G.dist u v = n) (huw : G.Adj u w) :
    ∃ z : V, G.Adj v z ∧ G.dist w z = n :=
  (isNFriendly_iff.mp h).2.2.2 u v w huv huw

private lemma exists_walk_getVert_le {u v : V} (p : G.Walk u v) :
    ∀ k ≤ p.length, ∃ q : G.Walk u (p.getVert k), q.length ≤ k := by
  intro k hk
  induction k with
  | zero => exact ⟨Walk.nil.copy rfl (Walk.getVert_zero p).symm, by simp⟩
  | succ k ih =>
    have hlt : k < p.length := hk
    obtain ⟨q, hq⟩ := ih (Nat.le_of_lt hlt)
    exact ⟨q.append (Walk.cons (p.adj_getVert_succ hlt) .nil),
      by simp [Walk.length_append]; omega⟩

private lemma dist_le_add_of_reachable {u x v : V}
    (hux : G.Reachable u x) (hxv : G.Reachable x v) :
    G.dist u v ≤ G.dist u x + G.dist x v := by
  rw [← Nat.cast_le (α := ℕ∞), (hux.trans hxv).coe_dist_eq_edist, Nat.cast_add,
    hux.coe_dist_eq_edist, hxv.coe_dist_eq_edist]
  exact SimpleGraph.edist_triangle

private lemma dist_getVert_geodesic {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {k : ℕ} (hk : k ≤ p.length) : G.dist u (p.getVert k) = k := by
  obtain ⟨q₁, hq₁⟩ := exists_walk_getVert_le p k hk
  have hk_rev : p.length - k ≤ p.reverse.length := by simp
  obtain ⟨q₂, hq₂⟩ := exists_walk_getVert_le p.reverse (p.length - k) hk_rev
  have hrev_vert : p.reverse.getVert (p.length - k) = p.getVert k := by
    rw [Walk.getVert_reverse]
    congr 1
    omega
  have h1 : G.dist u (p.getVert k) ≤ k := (SimpleGraph.dist_le q₁).trans hq₁
  have h2 : G.dist (p.getVert k) v ≤ p.length - k := by
    rw [← hrev_vert, G.dist_comm]
    exact (SimpleGraph.dist_le q₂).trans hq₂
  have hr2 : G.Reachable (p.getVert k) v := by
    rw [← hrev_vert]
    exact ⟨q₂.reverse⟩
  have htri : G.dist u v ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) v :=
    dist_le_add_of_reachable ⟨q₁⟩ hr2
  omega

private lemma exists_dist_eq_diam [Finite V] (hG : G.Connected) :
    ∃ u v : V, G.dist u v = G.diam := by
  have : Nonempty V := hG.nonempty
  have hne : (Set.range fun u : V ↦ (G.eccent u).toNat).Nonempty := Set.range_nonempty _
  have hfin : (Set.range fun u : V ↦ (G.eccent u).toNat).Finite := Set.finite_range _
  have hmem : G.diam ∈ Set.range fun u : V ↦ (G.eccent u).toNat := by
    rw [hG.diam_eq_sSup_range_toNat_eccent]
    exact Nat.sSup_mem hne hfin.bddAbove
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨v, hv⟩ := hG.exists_dist_eq_toNat_eccent u
  exact ⟨u, v, hv.trans hu⟩

/-- A finite `n`-friendly graph contains a pair of vertices at distance exactly `n`. -/
theorem IsNFriendly.exists_dist_eq [Finite V] (h : IsNFriendly n G) :
    ∃ u v : V, G.dist u v = n := by
  obtain ⟨u, v, huv⟩ := exists_dist_eq_diam h.connected
  obtain ⟨p, hp⟩ := (h.connected u v).exists_walk_length_eq_dist
  have hn : n ≤ p.length := by rw [hp, huv]; exact h.le_diam
  exact ⟨u, p.getVert n, dist_getVert_geodesic p hp hn⟩

private lemma lift_walk_of_isNFriendly (h : IsNFriendly n G) {u₀ u₁ : V} (w : G.Walk u₀ u₁)
    {v₀ : V} (hd : G.dist u₀ v₀ = n) :
    ∃ (v₁ : V) (w' : G.Walk v₀ v₁),
      w'.length = w.length ∧ ∀ k ≤ w.length, G.dist (w.getVert k) (w'.getVert k) = n := by
  induction w generalizing v₀ with
  | nil =>
    refine ⟨v₀, .nil, rfl, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa using hd
  | @cons a b c hab w_rest ih =>
    obtain ⟨v_next, hv, hd'⟩ := h.exists_adj_dist_eq hd hab
    obtain ⟨v₁, w'_rest, hlen, hdist⟩ := ih hd'
    refine ⟨v₁, Walk.cons hv w'_rest, by simp [hlen], fun k hk ↦ ?_⟩
    cases k with
    | zero => simpa using hd
    | succ k' =>
      simp only [Walk.getVert_cons_succ]
      exact hdist k' (Nat.le_of_succ_le_succ hk)

/-- In a finite `n`-friendly graph, every vertex `u` has at least one vertex `v` at distance
`n` from it. -/
theorem IsNFriendly.exists_dist_eq_of_vert [Finite V] (h : IsNFriendly n G) (u : V) :
    ∃ v : V, G.dist u v = n := by
  obtain ⟨u₀, v₀, hd₀⟩ := h.exists_dist_eq
  obtain ⟨w⟩ := h.connected u₀ u
  obtain ⟨v₁, w', hlen, hdist⟩ := lift_walk_of_isNFriendly h w hd₀
  have hlast := hdist w.length le_rfl
  rw [Walk.getVert_length, ← hlen, Walk.getVert_length] at hlast
  exact ⟨v₁, hlast⟩

/-- Every finite `n`-friendly graph satisfies `n ≤ G.radius.toNat`. -/
theorem IsNFriendly.le_toNat_radius [Finite V] (h : IsNFriendly n G) :
    n ≤ G.radius.toNat := by
  obtain ⟨c, _, hc⟩ := h.connected.exists_mem_center_toNat_eccent_eq
  obtain ⟨v, hv⟩ := h.exists_dist_eq_of_vert c
  rw [← hc, ← hv]
  exact h.connected.dist_le_toNat_eccent c v

end NFriendly

/-! ### 2. Even Graphs and Harmonic-Even Graphs -/

section HarmonicEven

variable {V : Type*} {G : SimpleGraph V}

/-- A connected graph `G` is *even* if every vertex `v` has a unique antipodal vertex `v'` at
extended distance `G.ediam` (forcing `G.ediam ≠ ⊤`). -/
def IsEvenGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, ∃! v' : V, G.edist v v' = G.ediam

/-- Definitional expansion of `IsEvenGraph`. -/
theorem isEvenGraph_def (G : SimpleGraph V) :
    IsEvenGraph G = (G.Connected ∧ ∀ v : V, ∃! v' : V, G.edist v v' = G.ediam) := (rfl)

/-- Characterizing equivalence for `IsEvenGraph`. -/
@[simp, grind =]
theorem isEvenGraph_iff :
    IsEvenGraph G ↔ G.Connected ∧ ∀ v : V, ∃! v' : V, G.edist v v' = G.ediam := Iff.rfl

/-- Every even graph is connected. -/
theorem IsEvenGraph.connected (h : IsEvenGraph G) : G.Connected :=
  (isEvenGraph_iff.mp h).1

/-- Every even graph has finite extended diameter `G.ediam ≠ ⊤`. -/
theorem IsEvenGraph.ediam_ne_top (h : IsEvenGraph G) : G.ediam ≠ ⊤ := by
  obtain ⟨v⟩ := h.connected.nonempty
  obtain ⟨v', hv', -⟩ := (isEvenGraph_iff.mp h).2 v
  exact hv' ▸ edist_ne_top_iff_reachable.mpr (h.connected v v')

private lemma edist_eq_ediam_iff_dist_eq_diam {G : SimpleGraph V}
    (hconn : G.Connected) (hed : G.ediam ≠ ⊤) (u v : V) :
    G.edist u v = G.ediam ↔ G.dist u v = G.diam := by
  rw [← (hconn u v).coe_dist_eq_edist, ← G.natCast_diam_eq_ediam_iff.mpr hed, Nat.cast_inj]

/-- The unique antipode map of an even graph, sending each vertex `v` to the unique vertex at
extended distance `G.ediam` from `v`. -/
noncomputable def IsEvenGraph.antipode (h : IsEvenGraph G) (v : V) : V :=
  ((isEvenGraph_iff.mp h).2 v).choose

/-- Each vertex in an even graph lies at extended distance `G.ediam` from its antipode. -/
theorem IsEvenGraph.edist_antipode (h : IsEvenGraph G) (v : V) :
    G.edist v (h.antipode v) = G.ediam :=
  ((isEvenGraph_iff.mp h).2 v).choose_spec.1

/-- Each vertex in an even graph lies at distance `G.diam` from its antipode. -/
theorem IsEvenGraph.dist_antipode (h : IsEvenGraph G) (v : V) :
    G.dist v (h.antipode v) = G.diam :=
  (edist_eq_ediam_iff_dist_eq_diam h.connected h.ediam_ne_top v _).mp (h.edist_antipode v)

/-- Uniqueness of the antipode: any vertex at extended distance `G.ediam` from `v` equals
`h.antipode v`. -/
theorem IsEvenGraph.eq_antipode_of_edist_eq_ediam (h : IsEvenGraph G) {v v' : V}
    (hv : G.edist v v' = G.ediam) : v' = h.antipode v :=
  ((isEvenGraph_iff.mp h).2 v).choose_spec.2 v' hv

/-- Uniqueness of the antipode: any vertex at distance `G.diam` from `v` equals `h.antipode v`. -/
theorem IsEvenGraph.eq_antipode_of_dist_eq_diam (h : IsEvenGraph G) {v v' : V}
    (hv : G.dist v v' = G.diam) : v' = h.antipode v :=
  h.eq_antipode_of_edist_eq_ediam
    ((edist_eq_ediam_iff_dist_eq_diam h.connected h.ediam_ne_top v v').mpr hv)

/-- Characterization of `G.edist v v' = G.ediam` in an even graph via `h.antipode`. -/
theorem IsEvenGraph.edist_eq_ediam_iff_eq_antipode (h : IsEvenGraph G) (v v' : V) :
    G.edist v v' = G.ediam ↔ v' = h.antipode v :=
  ⟨h.eq_antipode_of_edist_eq_ediam, fun heq ↦ heq ▸ h.edist_antipode v⟩

/-- Characterization of `G.dist v v' = G.diam` in an even graph via `h.antipode`. -/
theorem IsEvenGraph.dist_eq_diam_iff_eq_antipode (h : IsEvenGraph G) (v v' : V) :
    G.dist v v' = G.diam ↔ v' = h.antipode v :=
  ⟨h.eq_antipode_of_dist_eq_diam, fun heq ↦ heq ▸ h.dist_antipode v⟩

/-- The antipode map of an even graph is an involution. -/
theorem IsEvenGraph.antipode_antipode (h : IsEvenGraph G) (v : V) :
    h.antipode (h.antipode v) = v := by
  have hsym : G.edist (h.antipode v) v = G.ediam := by
    rw [G.edist_comm]; exact h.edist_antipode v
  exact (h.eq_antipode_of_edist_eq_ediam hsym).symm

/-- The antipode map of an even graph is bijective. -/
theorem IsEvenGraph.antipode_bijective (h : IsEvenGraph G) :
    Function.Bijective h.antipode :=
  Function.Involutive.bijective h.antipode_antipode

/-- An even graph `G` is *harmonic-even* if adjacency of antipodal vertices implies adjacency
of the original vertices (`G.Adj u' v' → G.Adj u v`). -/
def IsHarmonicEvenGraph (G : SimpleGraph V) : Prop :=
  IsEvenGraph G ∧
    ∀ u v u' v' : V,
      G.edist u u' = G.ediam → G.edist v v' = G.ediam → G.Adj u' v' → G.Adj u v

/-- Definitional expansion of `IsHarmonicEvenGraph`. -/
theorem isHarmonicEvenGraph_def (G : SimpleGraph V) :
    IsHarmonicEvenGraph G =
      (IsEvenGraph G ∧
        ∀ u v u' v' : V,
          G.edist u u' = G.ediam → G.edist v v' = G.ediam → G.Adj u' v' → G.Adj u v) := (rfl)

/-- Characterizing equivalence for `IsHarmonicEvenGraph`. -/
@[simp, grind =]
theorem isHarmonicEvenGraph_iff :
    IsHarmonicEvenGraph G ↔
      IsEvenGraph G ∧
        ∀ u v u' v' : V,
          G.edist u u' = G.ediam → G.edist v v' = G.ediam → G.Adj u' v' → G.Adj u v := Iff.rfl

/-- Every harmonic-even graph is even. -/
theorem IsHarmonicEvenGraph.isEvenGraph (h : IsHarmonicEvenGraph G) : IsEvenGraph G :=
  (isHarmonicEvenGraph_iff.mp h).1

/-- Every harmonic-even graph is connected. -/
theorem IsHarmonicEvenGraph.connected (h : IsHarmonicEvenGraph G) : G.Connected :=
  h.isEvenGraph.connected

/-- In a harmonic-even graph, adjacency of antipodes implies adjacency of the original vertices. -/
theorem IsHarmonicEvenGraph.adj_of_adj_antipode (h : IsHarmonicEvenGraph G) {u v : V}
    (hadj : G.Adj (h.isEvenGraph.antipode u) (h.isEvenGraph.antipode v)) : G.Adj u v :=
  (isHarmonicEvenGraph_iff.mp h).2 u v _ _
    (h.isEvenGraph.edist_antipode u) (h.isEvenGraph.edist_antipode v) hadj

/-- In a harmonic-even graph, adjacency of vertices at distance `G.diam` implies adjacency of the
original vertices. -/
theorem IsHarmonicEvenGraph.adj_of_dist_eq_diam (h : IsHarmonicEvenGraph G) {u v u' v' : V}
    (hu : G.dist u u' = G.diam) (hv : G.dist v v' = G.diam) (hadj : G.Adj u' v') : G.Adj u v :=
  (isHarmonicEvenGraph_iff.mp h).2 u v u' v'
    ((edist_eq_ediam_iff_dist_eq_diam h.connected h.isEvenGraph.ediam_ne_top u u').mpr hu)
    ((edist_eq_ediam_iff_dist_eq_diam h.connected h.isEvenGraph.ediam_ne_top v v').mpr hv)
    hadj

/-- In a harmonic-even graph, two vertices are adjacent if and only if their antipodes are
adjacent. -/
theorem IsHarmonicEvenGraph.adj_antipode_iff (h : IsHarmonicEvenGraph G) (u v : V) :
    G.Adj (h.isEvenGraph.antipode u) (h.isEvenGraph.antipode v) ↔ G.Adj u v := by
  refine ⟨h.adj_of_adj_antipode, fun hadj ↦ h.adj_of_adj_antipode ?_⟩
  rwa [h.isEvenGraph.antipode_antipode, h.isEvenGraph.antipode_antipode]

/-- The antipode map of a harmonic-even graph is an involutive graph automorphism `G ≃g G`. -/
noncomputable def IsHarmonicEvenGraph.antipodeIso (h : IsHarmonicEvenGraph G) : G ≃g G where
  toFun := h.isEvenGraph.antipode
  invFun := h.isEvenGraph.antipode
  left_inv := h.isEvenGraph.antipode_antipode
  right_inv := h.isEvenGraph.antipode_antipode
  map_rel_iff' := h.adj_antipode_iff _ _

/-- Evaluation lemma for `IsHarmonicEvenGraph.antipodeIso`. -/
@[simp, grind =]
theorem IsHarmonicEvenGraph.antipodeIso_apply (h : IsHarmonicEvenGraph G) (v : V) :
    h.antipodeIso v = h.isEvenGraph.antipode v := by rfl

/-- The antipode automorphism of a harmonic-even graph is self-inverse. -/
@[simp, grind =]
theorem IsHarmonicEvenGraph.antipodeIso_symm (h : IsHarmonicEvenGraph G) :
    h.antipodeIso.symm = h.antipodeIso := by rfl

end HarmonicEven

/-! ### 3. Three Example Families of `n`-Friendly Graphs -/

section Examples

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite nontrivial harmonic-even graph `G` is `G.diam`-friendly. -/
theorem IsHarmonicEvenGraph.isNFriendly_diam [Finite V] [Nontrivial V]
    (h : IsHarmonicEvenGraph G) : IsNFriendly G.diam G := by
  have hconn : G.Connected := h.connected
  have h1 : 1 ≤ G.diam := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have hpos : 0 < G.dist a b := Nat.pos_of_ne_zero fun h0 ↦
      hab ((hconn a b).dist_eq_zero_iff.mp h0)
    exact hpos.trans_le (dist_le_diam hconn.ediam_ne_top)
  have hediam : (G.diam : ℕ∞) ≤ G.ediam :=
    (G.natCast_diam_eq_ediam_iff.mpr hconn.ediam_ne_top).le
  refine isNFriendly_iff.mpr ⟨h1, hconn, hediam, fun u v w huv huw ↦ ?_⟩
  have hv : v = h.isEvenGraph.antipode u := h.isEvenGraph.eq_antipode_of_dist_eq_diam huv
  refine ⟨h.isEvenGraph.antipode w, ?_, h.isEvenGraph.dist_antipode w⟩
  rw [hv, h.adj_antipode_iff]
  exact huw

/-- Every cycle graph `cycleGraph k` with `3 ≤ n` and `2 * n ≤ k` is `n`-friendly. -/
theorem cycleGraph_isNFriendly {n k : ℕ} (hn : 3 ≤ n) (hk : 2 * n ≤ k) :
    IsNFriendly n (cycleGraph k) := by
  have hk1 : 1 ≤ k := by omega
  have hconn : (cycleGraph k).Connected := connected_cycleGraph hk1
  have : NeZero k := ⟨by omega⟩
  have hediam : (n : ℕ∞) ≤ (cycleGraph k).ediam := by
    have hdist : (cycleGraph k).edist (0 : Fin k) (cycleAntipodeIso k 0) = ↑(k / 2) := by
      rw [edist_cycleGraph, ← dist_cycleGraph, dist_cycleGraph_cycleAntipodeIso]
    calc (n : ℕ∞) ≤ ↑(k / 2) := Nat.cast_le.mpr (by omega)
      _ = (cycleGraph k).edist (0 : Fin k) (cycleAntipodeIso k 0) := hdist.symm
      _ ≤ (cycleGraph k).ediam := (cycleGraph k).edist_le_ediam
  refine isNFriendly_iff.mpr ⟨by omega, hconn, hediam, fun u v w huv huw ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let z : Fin (m + 2) := v + (w - u)
  have hsub1 : v - z = u - w := by dsimp [z]; abel
  have hsub2 : z - v = w - u := by dsimp [z]; abel
  have hsub3 : z - w = v - u := by dsimp [z]; abel
  have hsub4 : w - z = u - v := by dsimp [z]; abel
  refine ⟨z, ?_, ?_⟩
  · rw [cycleGraph_adj] at huw ⊢
    rw [hsub1, hsub2]
    exact huw
  · rw [dist_cycleGraph, cycleDist_def, hsub3, hsub4, ← cycleDist_def, ← dist_cycleGraph]
    exact huv

/-- Every hypercube graph `hypercubeGraph k` with `2 ≤ n` and `n ≤ k` is `n`-friendly. -/
theorem hypercubeGraph_isNFriendly {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    IsNFriendly n (hypercubeGraph k) := by
  have hconn : (hypercubeGraph k).Connected := connected_hypercubeGraph k
  have hediam : (n : ℕ∞) ≤ (hypercubeGraph k).ediam := by
    let x₀ : Fin k → Bool := fun _ ↦ false
    have hdist : (hypercubeGraph k).edist x₀ (hypercubeComplementIso k x₀) = ↑k := by
      rw [edist_hypercubeGraph, ← dist_hypercubeGraph, dist_hypercubeGraph_complement]
    calc (n : ℕ∞) ≤ ↑k := Nat.cast_le.mpr hk
      _ = (hypercubeGraph k).edist x₀ (hypercubeComplementIso k x₀) := hdist.symm
      _ ≤ (hypercubeGraph k).ediam := (hypercubeGraph k).edist_le_ediam
  refine isNFriendly_iff.mpr ⟨by omega, hconn, hediam, fun u v w huv huw ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp huw
  let z : Fin k → Bool := Function.update v i (!v i)
  refine ⟨z, hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩, ?_⟩
  rw [dist_hypercubeGraph] at huv ⊢
  let φ : Fin k → Bool → Bool := fun r b ↦ if r = i then !b else b
  have hφ : ∀ r : Fin k, Function.Injective (φ r) := by
    intro r a b hab
    by_cases hr : r = i
    · cases a <;> cases b <;> simp_all [φ]
    · simpa [φ, hr] using hab
  have hu_eq : Function.update u i (!u i) = fun r ↦ φ r (u r) := by
    ext r
    by_cases hr : r = i <;> simp [φ, hr]
  have hz_eq : z = fun r ↦ φ r (v r) := by
    ext r
    by_cases hr : r = i <;> simp [φ, hr, z]
  rw [hu_eq, hz_eq, ← huv]
  exact hammingDist_comp φ hφ

end Examples

/-! ### 4. Span Bounds for `n`-Friendly Graphs -/

section SpanBounds

variable {V : Type*} {n : ℕ} {G : SimpleGraph V}

private lemma exists_walk_covering_verts (hG : G.Connected) (u₀ : V) (L : List V) :
    ∃ (u₁ : V) (w : G.Walk u₀ u₁), ∀ x ∈ L, x ∈ w.support := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons a L' ih =>
    obtain ⟨u₁, w, hw⟩ := ih
    obtain ⟨p⟩ := hG u₁ a
    refine ⟨a, w.append p, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Walk.end_mem_support (w.append p)
    · rw [Walk.support_append]
      exact List.mem_append_left _ (hw x hx')

private lemma exists_walk_covering_edges (hG : G.Connected) (u₀ : V) (L : List (V × V))
    (hL : ∀ e ∈ L, G.Adj e.1 e.2) :
    ∃ (u₁ : V) (w : G.Walk u₀ u₁),
      ∀ e ∈ L, ∃ k : ℕ, k < w.length ∧ w.getVert k = e.1 ∧ w.getVert (k + 1) = e.2 := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons e L' ih =>
    have he : G.Adj e.1 e.2 := hL e List.mem_cons_self
    obtain ⟨u₁, w, hw⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem e hq)
    obtain ⟨r⟩ := hG u₁ e.1
    let step : G.Walk e.1 e.2 := Walk.cons he .nil
    let w' : G.Walk u₀ e.2 := (w.append r).append step
    refine ⟨e.2, w', fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨(w.append r).length, ?_, ?_, ?_⟩
      · simp [w', step]
      · simp only [w', Walk.getVert_append', le_refl, ↓reduceIte, Walk.getVert_length]
      · simp [w', step, Walk.getVert_append']
    · obtain ⟨k, hk, hk1, hk2⟩ := hw q hq'
      have hk_len : k ≤ w.length := hk.le
      have hk1_len : k + 1 ≤ w.length := hk
      have hkr : k ≤ (w.append r).length := by simp [Walk.length_append]; omega
      have hk1r : k + 1 ≤ (w.append r).length := by simp [Walk.length_append]; omega
      refine ⟨k, ?_, ?_, ?_⟩
      · simp [w', step, Walk.length_append]; omega
      · simp only [w', Walk.getVert_append', hkr, ↓reduceIte, hk_len, hk1]
      · simp only [w', Walk.getVert_append', hk1r, ↓reduceIte, hk1_len, hk2]

private lemma exists_full_covering_walk [Finite V] (hG : G.Connected) (u₀ : V) :
    ∃ (u₁ : V) (w : G.Walk u₀ u₁),
      (∀ v : V, ∃ k ≤ w.length, w.getVert k = v) ∧
      (∀ a b : V, G.Adj a b →
        ∃ k < w.length, w.getVert k = a ∧ w.getVert (k + 1) = b) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨u₁, w₁, hw₁⟩ := exists_walk_covering_verts hG u₀ (Finset.univ : Finset V).toList
  let Le : List (V × V) := (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2).toList
  obtain ⟨u₂, w₂, hw₂⟩ := exists_walk_covering_edges hG u₁ Le fun e he ↦ by
    simpa [Le] using he
  let w : G.Walk u₀ u₂ := w₁.append w₂
  refine ⟨u₂, w, fun v ↦ ?_, fun a b hab ↦ ?_⟩
  · have hmem : v ∈ w.support := by
      rw [Walk.support_append]
      exact List.mem_append_left _ (hw₁ v (by simp))
    obtain ⟨k, hget, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    exact ⟨k, hk, hget⟩
  · have hmem : (a, b) ∈ Le :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    obtain ⟨k, hk, hk1, hk2⟩ := hw₂ (a, b) hmem
    refine ⟨w₁.length + k, ?_, ?_, ?_⟩
    · simp [w, Walk.length_append]; omega
    · simp only [w, Walk.getVert_append]
      have hnot : ¬ w₁.length + k < w₁.length := by omega
      simp [hnot, hk1]
    · simp only [w, Walk.getVert_append]
      have hnot : ¬ w₁.length + k + 1 < w₁.length := by omega
      have hsub : w₁.length + k + 1 - w₁.length = k + 1 := by omega
      simp [hnot, hsub, hk2]

private lemma exists_paired_covering_walks [Finite V] (h : IsNFriendly n G) :
    ∃ (L : ℕ) (u₀ u₂ v₀ v₂ : V) (wA : G.Walk u₀ u₂) (wB : G.Walk v₀ v₂),
      wA.length = L ∧ wB.length = L ∧
      (∀ k ≤ L, G.dist (wA.getVert k) (wB.getVert k) = n) ∧
      (∀ v : V, ∃ k ≤ L, wA.getVert k = v) ∧
      (∀ a b : V, G.Adj a b → ∃ k < L, wA.getVert k = a ∧ wA.getVert (k + 1) = b) ∧
      (∀ v : V, ∃ k ≤ L, wB.getVert k = v) ∧
      (∀ a b : V, G.Adj a b → ∃ k < L, wB.getVert k = a ∧ wB.getVert (k + 1) = b) := by
  obtain ⟨u₀, v₀, hd₀⟩ := h.exists_dist_eq
  obtain ⟨u₁, wA₁, hvA₁, heA₁⟩ := exists_full_covering_walk h.connected u₀
  obtain ⟨v₁, wB₁, hlen₁, hdist₁⟩ := lift_walk_of_isNFriendly h wA₁ hd₀
  have hd₁ : G.dist v₁ u₁ = n := by
    have hlast := hdist₁ wA₁.length le_rfl
    rw [Walk.getVert_length, ← hlen₁, Walk.getVert_length, G.dist_comm] at hlast
    exact hlast
  obtain ⟨v₂, wB₂, hvB₂, heB₂⟩ := exists_full_covering_walk h.connected v₁
  obtain ⟨u₂, wA₂, hlen₂, hdist₂⟩ := lift_walk_of_isNFriendly h wB₂ hd₁
  let wA : G.Walk u₀ u₂ := wA₁.append wA₂
  let wB : G.Walk v₀ v₂ := wB₁.append wB₂
  have hlenA : wA.length = wA₁.length + wA₂.length := Walk.length_append wA₁ wA₂
  have hlenB : wB.length = wA₁.length + wA₂.length := by
    rw [Walk.length_append, hlen₁, hlen₂]
  refine ⟨wA₁.length + wA₂.length, u₀, u₂, v₀, v₂, wA, wB, hlenA, hlenB, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hle : k ≤ wA₁.length
    · have hle' : k ≤ wB₁.length := hlen₁ ▸ hle
      simp only [wA, wB, Walk.getVert_append', hle, hle', ↓reduceIte]
      exact hdist₁ k hle
    · have hgt : ¬ k ≤ wA₁.length := hle
      simp only [wA, wB, Walk.getVert_append', hgt, ↓reduceIte, hlen₁]
      rw [G.dist_comm]
      exact hdist₂ (k - wA₁.length) (by omega)
  · intro v
    obtain ⟨k, hk, hget⟩ := hvA₁ v
    refine ⟨k, by omega, ?_⟩
    simp only [wA, Walk.getVert_append', hk, ↓reduceIte, hget]
  · intro a b hab
    obtain ⟨k, hk, hk1, hk2⟩ := heA₁ a b hab
    have hk_le : k ≤ wA₁.length := hk.le
    have hk1_le : k + 1 ≤ wA₁.length := hk
    refine ⟨k, by omega, ?_, ?_⟩
    · simp only [wA, Walk.getVert_append', hk_le, ↓reduceIte, hk1]
    · simp only [wA, Walk.getVert_append', hk1_le, ↓reduceIte, hk2]
  · intro v
    obtain ⟨k, hk, hget⟩ := hvB₂ v
    refine ⟨wA₁.length + k, by omega, ?_⟩
    simp only [wB, Walk.getVert_append, hlen₁]
    have hnot : ¬ wA₁.length + k < wA₁.length := by omega
    simp [hnot, hget]
  · intro a b hab
    obtain ⟨k, hk, hk1, hk2⟩ := heB₂ a b hab
    refine ⟨wA₁.length + k, by omega, ?_, ?_⟩
    · simp only [wB, Walk.getVert_append, hlen₁]
      have hnot : ¬ wA₁.length + k < wA₁.length := by omega
      simp [hnot, hk1]
    · simp only [wB, Walk.getVert_append, hlen₁]
      have hnot : ¬ wA₁.length + k + 1 < wA₁.length := by omega
      have hsub : wA₁.length + k + 1 - wA₁.length = k + 1 := by omega
      simp [hnot, hsub, hk2]

/-- Every finite `n`-friendly graph has direct edge span at least `n`. -/
theorem IsNFriendly.le_directEdgeSpan [Finite V] (h : IsNFriendly n G) :
    n ≤ directEdgeSpan G := by
  obtain ⟨L, u₀, u₂, v₀, v₂, wA, wB, hlenA, hlenB, hdist, hvA, heA, hvB, heB⟩ :=
    exists_paired_covering_walks h
  let f : Fin (L + 1) → V := fun i ↦ wA.getVert i.1
  let g : Fin (L + 1) → V := fun i ↦ wB.getVert i.1
  have hal : IsAlignedWeakHom (pathGraph (L + 1)) G f g := by
    refine isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr fun i j hij ↦ Or.inl ?_
    rcases pathGraph_adj.mp hij with h1 | h2
    · have hA := wA.adj_getVert_succ (by omega : i.1 < wA.length)
      have hB := wB.adj_getVert_succ (by omega : i.1 < wB.length)
      rw [h1] at hA hB
      exact tensorProd_adj.mpr ⟨hA, hB⟩
    · have hA := (wA.adj_getVert_succ (by omega : j.1 < wA.length)).symm
      have hB := (wB.adj_getVert_succ (by omega : j.1 < wB.length)).symm
      rw [h2] at hA hB
      exact tensorProd_adj.mpr ⟨hA, hB⟩
  have hfe : IsEdgeSurjective (pathGraph (L + 1)) G f := by
    refine isEdgeSurjective_iff.mpr ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨k, hk, hget⟩ := hvA v
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hget⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := heA a b hab
      exact ⟨⟨k, Nat.lt_succ_of_le hk.le⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩,
        pathGraph_adj.mpr (Or.inl rfl), hk1, hk2⟩
  have hge : IsEdgeSurjective (pathGraph (L + 1)) G g := by
    refine isEdgeSurjective_iff.mpr ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨k, hk, hget⟩ := hvB v
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hget⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := heB a b hab
      exact ⟨⟨k, Nat.lt_succ_of_le hk.le⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩,
        pathGraph_adj.mpr (Or.inl rfl), hk1, hk2⟩
  have hmin : n ≤ G.pairDistMin f g :=
    (G.le_pairDistMin_iff).mpr fun i ↦ (hdist i.1 (Nat.le_of_lt_succ i.2)).ge
  exact hmin.trans
    (le_directEdgeSpan_of_connected h.connected (connected_pathGraph_add_one L) hal hfe hge)

/-- Every finite `n`-friendly graph has strong edge span at least `n`. -/
theorem IsNFriendly.le_strongEdgeSpan [Finite V] (h : IsNFriendly n G) :
    n ≤ strongEdgeSpan G :=
  h.le_directEdgeSpan.trans (directEdgeSpan_le_strongEdgeSpan h.connected)

/-- Every finite `n`-friendly graph has Cartesian edge span at least `n - 1`. -/
theorem IsNFriendly.sub_one_le_cartesianEdgeSpan [Finite V] (h : IsNFriendly n G) :
    n - 1 ≤ cartesianEdgeSpan G := by
  obtain ⟨L, u₀, u₂, v₀, v₂, wA, wB, hlenA, hlenB, hdist, hvA, heA, hvB, heB⟩ :=
    exists_paired_covering_walks h
  let f : Fin (2 * L + 1) → V := fun t ↦ wA.getVert ((t.1 + 1) / 2)
  let g : Fin (2 * L + 1) → V := fun t ↦ wB.getVert (t.1 / 2)
  have hstep : ∀ t : ℕ, t < 2 * L →
      (G □ G).Adj (wA.getVert ((t + 1) / 2), wB.getVert (t / 2))
        (wA.getVert ((t + 2) / 2), wB.getVert ((t + 1) / 2)) := by
    intro t ht
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hkL : k < L := by omega
      have hA : G.Adj (wA.getVert k) (wA.getVert (k + 1)) := wA.adj_getVert_succ (by omega)
      have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k + 2) / 2 = k + 1 := by omega
      have h3 : (k + k) / 2 = k := by omega
      rw [h1, h2, h3]
      exact boxProd_adj_left.mpr hA
    · have hkL : k < L := by omega
      have hB : G.Adj (wB.getVert k) (wB.getVert (k + 1)) := wB.adj_getVert_succ (by omega)
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, h3]
      exact boxProd_adj_right.mpr hB
  have hopp : IsOppositeWeakHom (pathGraph (2 * L + 1)) G f g := by
    refine isOppositeWeakHom_iff_adj_boxProd.mpr fun i j hij ↦ ?_
    rcases pathGraph_adj.mp hij with h1 | h2
    · have ht : i.1 < 2 * L := by omega
      have h := hstep i.1 ht
      simpa only [f, g, ← h1] using h
    · have ht : j.1 < 2 * L := by omega
      have h := (hstep j.1 ht).symm
      simpa only [f, g, ← h2] using h
  have hfe : IsEdgeSurjective (pathGraph (2 * L + 1)) G f := by
    refine isEdgeSurjective_iff.mpr ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨k, hk, hget⟩ := hvA v
      refine ⟨⟨2 * k, by omega⟩, ?_⟩
      have h1 : (2 * k + 1) / 2 = k := by omega
      simpa [f, h1] using hget
    · obtain ⟨k, hk, hk1, hk2⟩ := heA a b hab
      refine ⟨⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩,
        pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
      · have h1 : (2 * k + 1) / 2 = k := by omega
        simpa [f, h1] using hk1
      · have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        simpa [f, h2] using hk2
  have hge : IsEdgeSurjective (pathGraph (2 * L + 1)) G g := by
    refine isEdgeSurjective_iff.mpr ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨k, hk, hget⟩ := hvB v
      refine ⟨⟨2 * k, by omega⟩, ?_⟩
      have h1 : (2 * k) / 2 = k := by omega
      simpa [g, h1] using hget
    · obtain ⟨k, hk, hk1, hk2⟩ := heB a b hab
      refine ⟨⟨2 * k + 1, by omega⟩, ⟨2 * k + 2, by omega⟩,
        pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
      · have h1 : (2 * k + 1) / 2 = k := by omega
        simpa [g, h1] using hk1
      · have h2 : (2 * k + 2) / 2 = k + 1 := by omega
        simpa [g, h2] using hk2
  have hmin : n - 1 ≤ G.pairDistMin f g := by
    refine (G.le_pairDistMin_iff).mpr fun t ↦ ?_
    rcases Nat.even_or_odd t.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkL : k ≤ L := by omega
      have h1 : (t.1 + 1) / 2 = k := by omega
      have h2 : t.1 / 2 = k := by omega
      dsimp only [f, g]
      rw [h1, h2, hdist k hkL]
      exact Nat.sub_le n 1
    · have hkL : k < L := by omega
      have h1 : (t.1 + 1) / 2 = k + 1 := by omega
      have h2 : t.1 / 2 = k := by omega
      dsimp only [f, g]
      rw [h1, h2]
      have hA : G.Adj (wA.getVert k) (wA.getVert (k + 1)) := wA.adj_getVert_succ (by omega)
      have htri : G.dist (wA.getVert k) (wB.getVert k) ≤
          G.dist (wA.getVert k) (wA.getVert (k + 1)) +
            G.dist (wA.getVert (k + 1)) (wB.getVert k) := h.connected.dist_triangle
      rw [hdist k hkL.le, dist_eq_one_iff_adj.mpr hA] at htri
      omega
  exact hmin.trans
    (le_cartesianEdgeSpan_of_connected h.connected
      (connected_pathGraph_add_one (2 * L)) hopp hfe hge)

/-- Span bounds for finite `n`-friendly graphs: lower and upper bounds for all six span
variants (strong, direct, and Cartesian edge and vertex spans), together with exact equality
to `G.radius.toNat` for the strong and direct spans whenever `n = G.radius.toNat`. -/
theorem IsNFriendly.span_bounds [Finite V] (h : IsNFriendly n G) :
    (n ≤ strongEdgeSpan G ∧ strongEdgeSpan G ≤ G.strongVertexSpan ∧
      G.strongVertexSpan ≤ G.radius.toNat) ∧
    (n ≤ directEdgeSpan G ∧ directEdgeSpan G ≤ G.directVertexSpan ∧
      G.directVertexSpan ≤ G.radius.toNat) ∧
    (n - 1 ≤ cartesianEdgeSpan G ∧ cartesianEdgeSpan G ≤ G.cartesianVertexSpan ∧
      G.cartesianVertexSpan ≤ G.radius.toNat) ∧
    (n = G.radius.toNat →
      (strongEdgeSpan G = G.strongVertexSpan ∧ G.strongVertexSpan = G.radius.toNat) ∧
      (directEdgeSpan G = G.directVertexSpan ∧ G.directVertexSpan = G.radius.toNat)) := by
  have hs1 : n ≤ strongEdgeSpan G := h.le_strongEdgeSpan
  have hs2 : strongEdgeSpan G ≤ G.strongVertexSpan := strongEdgeSpan_le_strongVertexSpan h.connected
  have hs3 : G.strongVertexSpan ≤ G.radius.toNat := h.connected.strongVertexSpan_le_toNat_radius
  have hd1 : n ≤ directEdgeSpan G := h.le_directEdgeSpan
  have hd2 : directEdgeSpan G ≤ G.directVertexSpan := directEdgeSpan_le_directVertexSpan h.connected
  have hd3 : G.directVertexSpan ≤ G.radius.toNat := h.connected.directVertexSpan_le_toNat_radius
  have hc1 : n - 1 ≤ cartesianEdgeSpan G := h.sub_one_le_cartesianEdgeSpan
  have hc2 : cartesianEdgeSpan G ≤ G.cartesianVertexSpan :=
    cartesianEdgeSpan_le_cartesianVertexSpan h.connected
  have hc3 : G.cartesianVertexSpan ≤ G.radius.toNat :=
    h.connected.cartesianVertexSpan_le_toNat_radius
  refine ⟨⟨hs1, hs2, hs3⟩, ⟨hd1, hd2, hd3⟩, ⟨hc1, hc2, hc3⟩, fun hrad ↦ ?_⟩
  omega

end SpanBounds

/-! ### 5. Harmonic-Even Families and Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma diam_cycleGraph {k : ℕ} (hk : 1 ≤ k) : (cycleGraph k).diam = k / 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hconn := connected_cycleGraph hk
  rw [hconn.diam_eq_sSup_range_toNat_eccent]
  have hrange : (Set.range fun u : Fin k ↦ ((cycleGraph k).eccent u).toNat) = {k / 2} := by
    ext d
    simp only [Set.mem_range, eccent_cycleGraph, ENat.toNat_natCast, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hk⟩, h.symm⟩⟩
  rw [hrange, csSup_singleton]

private lemma diam_hypercubeGraph (k : ℕ) : (hypercubeGraph k).diam = k := by
  have hconn := connected_hypercubeGraph k
  rw [hconn.diam_eq_sSup_range_toNat_eccent]
  have hrange :
      (Set.range fun u : Fin k → Bool ↦ ((hypercubeGraph k).eccent u).toNat) = {k} := by
    ext d
    simp only [Set.mem_range, eccent_hypercubeGraph, ENat.toNat_natCast, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ false, h.symm⟩⟩
  rw [hrange, csSup_singleton]

/-- Every even cycle `cycleGraph (2 * m)` with `1 ≤ m` is harmonic-even. -/
theorem cycleGraph_two_mul_isHarmonicEvenGraph {m : ℕ} (hm : 1 ≤ m) :
    IsHarmonicEvenGraph (cycleGraph (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hdiam : (cycleGraph (2 * m)).diam = m := by
    rw [diam_cycleGraph (by omega)]; omega
  have huniq : ∀ v v' : Fin (2 * m),
      (cycleGraph (2 * m)).dist v v' = m ↔ v' = cycleAntipodeIso (2 * m) v := by
    intro v v'
    constructor
    · intro hd
      rw [dist_cycleGraph, cycleDist_def] at hd
      have hne : v ≠ v' := by
        rintro rfl
        simp at hd
        omega
      have hsum : (v' - v).val + (v - v').val = 2 * m := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
          have h2 := Fin.coe_sub_iff_lt.mpr hlt
          omega
        · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
          have h2 := Fin.coe_sub_iff_lt.mpr hgt
          omega
      have hval : (v' - v).val = m := by omega
      have hsub : v' - v = Fin.ofNat (2 * m) m := by
        ext
        rw [hval, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm2 : 2 * m / 2 = m := by omega
      rw [cycleAntipodeIso_apply, hm2, ← hsub, add_sub_cancel]
    · rintro rfl
      rw [dist_cycleGraph_cycleAntipodeIso]
      omega
  have hconn := connected_cycleGraph (by omega : 1 ≤ 2 * m)
  have hev : ∀ v v' : Fin (2 * m),
      (cycleGraph (2 * m)).edist v v' = (cycleGraph (2 * m)).ediam ↔
        v' = cycleAntipodeIso (2 * m) v := fun v v' ↦ by
    rw [edist_eq_ediam_iff_dist_eq_diam hconn hconn.ediam_ne_top, hdiam]
    exact huniq v v'
  have heven : IsEvenGraph (cycleGraph (2 * m)) := by
    refine isEvenGraph_iff.mpr ⟨hconn, fun v ↦ ?_⟩
    exact ⟨cycleAntipodeIso (2 * m) v, (hev v _).mpr rfl, fun v' hv' ↦ (hev v v').mp hv'⟩
  refine isHarmonicEvenGraph_iff.mpr ⟨heven, fun u v u' v' hu hv hadj ↦ ?_⟩
  have hu' : u' = cycleAntipodeIso (2 * m) u := (hev u u').mp hu
  have hv' : v' = cycleAntipodeIso (2 * m) v := (hev v v').mp hv
  rw [hu', hv'] at hadj
  exact (cycleAntipodeIso (2 * m)).map_rel_iff.mp hadj

/-- Every hypercube graph `hypercubeGraph k` is harmonic-even. -/
theorem hypercubeGraph_isHarmonicEvenGraph (k : ℕ) :
    IsHarmonicEvenGraph (hypercubeGraph k) := by
  have hdiam : (hypercubeGraph k).diam = k := diam_hypercubeGraph k
  have huniq : ∀ x y : Fin k → Bool,
      (hypercubeGraph k).dist x y = k ↔ y = hypercubeComplementIso k x := by
    intro x y
    constructor
    · intro hd
      rw [dist_hypercubeGraph] at hd
      have hsum := hammingDist_add_hammingDist_not x y
      rw [hd, Fintype.card_fin] at hsum
      have hzero : hammingDist (fun i ↦ !x i) y = 0 := by omega
      ext i
      rw [hypercubeComplementIso_apply]
      exact (congrFun (hammingDist_eq_zero.mp hzero) i).symm
    · rintro rfl
      exact dist_hypercubeGraph_complement k x
  have hconn := connected_hypercubeGraph k
  have hev : ∀ x y : Fin k → Bool,
      (hypercubeGraph k).edist x y = (hypercubeGraph k).ediam ↔
        y = hypercubeComplementIso k x := fun x y ↦ by
    rw [edist_eq_ediam_iff_dist_eq_diam hconn hconn.ediam_ne_top, hdiam]
    exact huniq x y
  have heven : IsEvenGraph (hypercubeGraph k) := by
    refine isEvenGraph_iff.mpr ⟨hconn, fun x ↦ ?_⟩
    exact ⟨hypercubeComplementIso k x, (hev x _).mpr rfl, fun y hy ↦ (hev x y).mp hy⟩
  refine isHarmonicEvenGraph_iff.mpr ⟨heven, fun u v u' v' hu hv hadj ↦ ?_⟩
  have hu' : u' = hypercubeComplementIso k u := (hev u u').mp hu
  have hv' : v' = hypercubeComplementIso k v := (hev v v').mp hv
  rw [hu', hv'] at hadj
  exact (hypercubeComplementIso k).map_rel_iff.mp hadj

/-- Joint non-vacuity witness on `cycleGraph 6`: it is harmonic-even, `3`-friendly, has radius
`3`, achieves exact strong and direct spans equal to `3`, and satisfies Cartesian span bounds
`2 ≤ cartesianEdgeSpan (cycleGraph 6) ≤ (cycleGraph 6).cartesianVertexSpan ≤ 3`. -/
theorem cycleGraph_six_witness :
    IsHarmonicEvenGraph (cycleGraph 6) ∧
    IsNFriendly 3 (cycleGraph 6) ∧
    (cycleGraph 6).radius.toNat = 3 ∧
    strongEdgeSpan (cycleGraph 6) = 3 ∧
    (cycleGraph 6).strongVertexSpan = 3 ∧
    directEdgeSpan (cycleGraph 6) = 3 ∧
    (cycleGraph 6).directVertexSpan = 3 ∧
    2 ≤ cartesianEdgeSpan (cycleGraph 6) ∧
    cartesianEdgeSpan (cycleGraph 6) ≤ (cycleGraph 6).cartesianVertexSpan ∧
    (cycleGraph 6).cartesianVertexSpan ≤ 3 := by
  have hhe : IsHarmonicEvenGraph (cycleGraph 6) := cycleGraph_two_mul_isHarmonicEvenGraph (m := 3)
    (by omega)
  have hnf : IsNFriendly 3 (cycleGraph 6) := cycleGraph_isNFriendly (by omega) (by omega)
  have hrad : (cycleGraph 6).radius.toNat = 3 := toNat_radius_cycleGraph (by omega)
  have hbounds := hnf.span_bounds
  have heq := hbounds.2.2.2 hrad.symm
  refine ⟨hhe, hnf, hrad, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact heq.1.1.trans (heq.1.2.trans hrad)
  · exact heq.1.2.trans hrad
  · exact heq.2.1.trans (heq.2.2.trans hrad)
  · exact heq.2.2.trans hrad
  · exact hbounds.2.2.1.1
  · exact hbounds.2.2.1.2.1
  · exact hbounds.2.2.1.2.2.trans_eq hrad

/-- Joint non-vacuity witness on `hypercubeGraph 3`: it is harmonic-even, both `2`-friendly and
`3`-friendly, has radius `3`, achieves exact strong and direct spans equal to `3`, and satisfies
Cartesian span bounds
`2 ≤ cartesianEdgeSpan (hypercubeGraph 3) ≤ (hypercubeGraph 3).cartesianVertexSpan ≤ 3`. -/
theorem hypercubeGraph_three_witness :
    IsHarmonicEvenGraph (hypercubeGraph 3) ∧
    IsNFriendly 2 (hypercubeGraph 3) ∧
    IsNFriendly 3 (hypercubeGraph 3) ∧
    (hypercubeGraph 3).radius.toNat = 3 ∧
    strongEdgeSpan (hypercubeGraph 3) = 3 ∧
    (hypercubeGraph 3).strongVertexSpan = 3 ∧
    directEdgeSpan (hypercubeGraph 3) = 3 ∧
    (hypercubeGraph 3).directVertexSpan = 3 ∧
    2 ≤ cartesianEdgeSpan (hypercubeGraph 3) ∧
    cartesianEdgeSpan (hypercubeGraph 3) ≤ (hypercubeGraph 3).cartesianVertexSpan ∧
    (hypercubeGraph 3).cartesianVertexSpan ≤ 3 := by
  have hhe : IsHarmonicEvenGraph (hypercubeGraph 3) := hypercubeGraph_isHarmonicEvenGraph 3
  have hnf2 : IsNFriendly 2 (hypercubeGraph 3) := hypercubeGraph_isNFriendly (by omega) (by omega)
  have hnf3 : IsNFriendly 3 (hypercubeGraph 3) := hypercubeGraph_isNFriendly (by omega) (by omega)
  have hrad : (hypercubeGraph 3).radius.toNat = 3 := toNat_radius_hypercubeGraph 3
  have hbounds := hnf3.span_bounds
  have heq := hbounds.2.2.2 hrad.symm
  refine ⟨hhe, hnf2, hnf3, hrad, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact heq.1.1.trans (heq.1.2.trans hrad)
  · exact heq.1.2.trans hrad
  · exact heq.2.1.trans (heq.2.2.trans hrad)
  · exact heq.2.2.trans hrad
  · exact hbounds.2.2.1.1
  · exact hbounds.2.2.1.2.1
  · exact hbounds.2.2.1.2.2.trans_eq hrad

/-- The 1-cube `hypercubeGraph 1` (i.e., `K_2`) is `1`-friendly. -/
theorem hypercubeGraph_one_isNFriendly : IsNFriendly 1 (hypercubeGraph 1) := by
  have h := (hypercubeGraph_isHarmonicEvenGraph 1).isNFriendly_diam
  rwa [diam_hypercubeGraph] at h

/-- For every positive integer `n ≥ 1`, the family of `n`-friendly graphs is nonempty
(`dmtcs-final.tex:801`). -/
theorem exists_isNFriendly {n : ℕ} (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsNFriendly n G := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact ⟨Fin 1 → Bool, inferInstance, hypercubeGraph 1, hypercubeGraph_one_isNFriendly⟩
  · exact ⟨Fin n → Bool, inferInstance, hypercubeGraph n, hypercubeGraph_isNFriendly h2 le_rfl⟩

end NonVacuity

end Papers.arxiv_2111_08980
