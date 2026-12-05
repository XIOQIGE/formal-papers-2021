module

/- Source paper attribution (adapted work):
   Adapted from: Ghurumuruhan Ganesan, "Strong Identification Codes for Graphs",
   arXiv:2108.06733 (v1), https://arxiv.org/abs/2108.06733
   (Discrete Mathematics, DOI: https://doi.org/10.1016/j.disc.2021.112475).
   Copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source preprint; no endorsement by the original author is
   implied.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Strong Identification Codes and Strong Neighborhood Graphs

Foundational definitions, structural properties, extremal degree and domination bounds, and
concrete graph-family realizations for strong identification codes and strong neighborhood graphs
on `SimpleGraph`, formalized under standard Lean axioms.

Given a graph $G = (V, E)$ and an index $r \in \mathbb{N}$, a vertex set $\mathcal{C} \subseteq V$
is an identification code with index $r$ (`IsStrongIdentifyingCode`) if every
ordered pair of distinct vertices $v \neq u$ satisfies
$|(N[v] \setminus N[u]) \cap \mathcal{C}| \geq r$.
Existence of such a code on a finite vertex set is equivalent to the $r$-strong neighborhood
property $|N[v] \setminus N[u]| \geq r$ for all $v \neq u$
(`Papers.arxiv_2108_06733.HasStrongNeighborhood`), under which
`Papers.arxiv_2108_06733.strongIdentifyingCodeNumber` records the minimum size $\theta_n(G, r)$ of
an identification code with index $r$.

## Main declarations

- **Strong identification codes**: `Papers.arxiv_2108_06733.IsStrongIdentifyingCode`,
  `Papers.arxiv_2108_06733.isStrongIdentifyingCode_def`,
  `Papers.arxiv_2108_06733.isStrongIdentifyingCode_coe_iff`,
  `Papers.arxiv_2108_06733.isStrongIdentifyingCode_zero`,
  `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.mono`,
  `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.anti_index`,
  `Papers.arxiv_2108_06733.Iso.isStrongIdentifyingCode_image_iff`,
  `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.le_ncard_inter_closedNeighborSet`,
  `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.isDominatingSet`.
- **Strong neighborhood property**: `Papers.arxiv_2108_06733.HasStrongNeighborhood`,
  `Papers.arxiv_2108_06733.hasStrongNeighborhood_def`,
  `Papers.arxiv_2108_06733.hasStrongNeighborhood_finset_iff`,
  `Papers.arxiv_2108_06733.hasStrongNeighborhood_zero`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.anti`,
  `Papers.arxiv_2108_06733.Iso.hasStrongNeighborhood_iff`,
  `Papers.arxiv_2108_06733.isStrongIdentifyingCode_univ_iff`,
  `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.hasStrongNeighborhood`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.le_ncard_closedNeighborSet`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.le_degree_add_one`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.sub_one_le_minDegree`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.add_two_le_ncard_closedNeighborSet_of_connected`,
  `Papers.arxiv_2108_06733.ncard_closedNeighborSet_sdiff_ge`.
- **Minimum strong identification code size**: `strongIdentifyingCodeNumber`,
  `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_def`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.exists_isStrongIdentifyingCode_card_eq`,
  `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_le_of_isStrongIdentifyingCode`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.strongIdentifyingCodeNumber_le_card`,
  `Papers.arxiv_2108_06733.Iso.strongIdentifyingCodeNumber_eq`,
  `Papers.arxiv_2108_06733.HasStrongNeighborhood.dominationNumber_le_strongIdentifyingCodeNumber`,
  `Papers.arxiv_2108_06733.card_le_card_mul_maxDegree_add_one_of_isDominatingSet`,
  `Papers.arxiv_2108_06733.one_div_maxDegree_add_one_le_strongIdentifyingCodeNumber_div`.
- **Benchmark graph families**: `Papers.arxiv_2108_06733.cycleGraph_hasStrongNeighborhood_one`,
  `Papers.arxiv_2108_06733.not_cycleGraph_three_hasStrongNeighborhood_one`,
  `Papers.arxiv_2108_06733.not_cycleGraph_hasStrongNeighborhood_two`,
  `Papers.arxiv_2108_06733.hypercubeGraph_hasStrongNeighborhood`.

## Source correspondence

- `main.tex` (`arXiv:2108.06733v1`):
  - Section 2, Definition 1 (Eq. (2.1), lines 341–346):
    `Papers.arxiv_2108_06733.IsStrongIdentifyingCode`,
    `Papers.arxiv_2108_06733.isStrongIdentifyingCode_coe_iff`,
    `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.isDominatingSet`.
  - Section 2 (Eq. (2.2), lines 349–356 & line 411):
    `Papers.arxiv_2108_06733.HasStrongNeighborhood`,
    `Papers.arxiv_2108_06733.hasStrongNeighborhood_finset_iff`,
    `Papers.arxiv_2108_06733.isStrongIdentifyingCode_univ_iff`,
    `Papers.arxiv_2108_06733.IsStrongIdentifyingCode.hasStrongNeighborhood`,
    `Papers.arxiv_2108_06733.HasStrongNeighborhood.le_degree_add_one`,
    `Papers.arxiv_2108_06733.HasStrongNeighborhood.sub_one_le_minDegree`,
    `Papers.arxiv_2108_06733.HasStrongNeighborhood.add_two_le_ncard_closedNeighborSet_of_connected`.
  - Section 2, Theorem 1 (Eq. (2.3), lines 357–360 & 368):
    `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber`,
    `Papers.arxiv_2108_06733.card_le_card_mul_maxDegree_add_one_of_isDominatingSet`,
    `Papers.arxiv_2108_06733.one_div_maxDegree_add_one_le_strongIdentifyingCodeNumber_div`.
  - Section 3, line 438 & Lemma 3 (line 510):
    `Papers.arxiv_2108_06733.ncard_closedNeighborSet_sdiff_ge`,
    `Papers.arxiv_2108_06733.cycleGraph_hasStrongNeighborhood_one`,
    `Papers.arxiv_2108_06733.not_cycleGraph_three_hasStrongNeighborhood_one`,
    `Papers.arxiv_2108_06733.not_cycleGraph_hasStrongNeighborhood_two`,
    `Papers.arxiv_2108_06733.hypercubeGraph_hasStrongNeighborhood`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2108_06733

open SimpleGraph

/-! ### 1. Strong Identification Codes -/

section StrongIdentifyingCode

/-- A set of vertices `C` is an identification code for `G` with index `r` if for every pair of
distinct vertices `v ≠ u`, at least `r` vertices in `C` belong to `G.closedNeighborSet v` and not
to `G.closedNeighborSet u`. -/
def IsStrongIdentifyingCode {V : Type*} (G : SimpleGraph V) (r : ℕ) (C : Set V) : Prop :=
  ∀ ⦃v u : V⦄, v ≠ u → r ≤ ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ C).ncard

/-- Definitional expansion of `IsStrongIdentifyingCode`. -/
theorem isStrongIdentifyingCode_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (C : Set V) :
    IsStrongIdentifyingCode G r C ↔
      ∀ ⦃v u : V⦄, v ≠ u → r ≤ ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ C).ncard :=
  Iff.rfl

/-- Finset cardinality characterization of `IsStrongIdentifyingCode` on a finite
vertex type with decidable equality. -/
@[simp, grind =]
theorem isStrongIdentifyingCode_coe_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (C : Finset V) :
    IsStrongIdentifyingCode G r (C : Set V) ↔
      ∀ ⦃v u : V⦄, v ≠ u →
        r ≤ #((G.closedNeighborFinset v \ G.closedNeighborFinset u) ∩ C) := by
  rw [isStrongIdentifyingCode_def]
  refine forall₂_congr fun v u ↦ imp_congr_right fun _ ↦ ?_
  have hcoe :
      (((G.closedNeighborFinset v \ G.closedNeighborFinset u) ∩ C : Finset V) : Set V) =
        (G.closedNeighborSet v \ G.closedNeighborSet u) ∩ (C : Set V) := by
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Every vertex set is an identification code with index `0`. -/
@[simp]
theorem isStrongIdentifyingCode_zero {V : Type*} (G : SimpleGraph V) (C : Set V) :
    IsStrongIdentifyingCode G 0 C := fun _ _ _ ↦ Nat.zero_le _

/-- On a finite vertex type, enlarging a vertex set preserves `IsStrongIdentifyingCode`
at the same index `r`. -/
theorem IsStrongIdentifyingCode.mono {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂) (hC₁ : IsStrongIdentifyingCode G r C₁) :
    IsStrongIdentifyingCode G r C₂ := fun _ _ hvu ↦
  (hC₁ hvu).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _))

/-- Decreasing the index from `r₂` to `r₁ ≤ r₂` preserves `IsStrongIdentifyingCode`. -/
theorem IsStrongIdentifyingCode.anti_index {V : Type*} {G : SimpleGraph V} {r₁ r₂ : ℕ}
    {C : Set V} (hr : r₁ ≤ r₂) (hC : IsStrongIdentifyingCode G r₂ C) :
    IsStrongIdentifyingCode G r₁ C := fun _ _ hvu ↦ hr.trans (hC hvu)

/-- Graph isomorphisms preserve strong identification codes of every index `r`. -/
theorem Iso.isStrongIdentifyingCode_image_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (C : Set V) :
    IsStrongIdentifyingCode H r (e '' C) ↔ IsStrongIdentifyingCode G r C := by
  have himg (v u : V) :
      (H.closedNeighborSet (e v) \ H.closedNeighborSet (e u)) ∩ (e '' C) =
        e '' ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ C) := by
    rw [Set.image_inter e.injective, Set.image_sdiff e.injective, e.image_closedNeighborSet,
      e.image_closedNeighborSet]
  refine ⟨fun h v u hvu ↦ ?_, fun h w₁ w₂ hw ↦ ?_⟩
  · have he : e v ≠ e u := e.injective.ne hvu
    have hcard := h he
    rwa [himg, Set.ncard_image_of_injective _ e.injective] at hcard
  · have hsymm : e.symm w₁ ≠ e.symm w₂ := e.symm.injective.ne hw
    have hcard := h hsymm
    have hrew := himg (e.symm w₁) (e.symm w₂)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hrew
    rwa [hrew, Set.ncard_image_of_injective _ e.injective]

/-- In a finite nontrivial graph, every identification code `C` with index `r` intersects each
closed neighborhood `G.closedNeighborSet v` in at least `r` vertices. -/
theorem IsStrongIdentifyingCode.le_ncard_inter_closedNeighborSet {V : Type*} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} {r : ℕ} {C : Set V}
    (hC : IsStrongIdentifyingCode G r C) (v : V) :
    r ≤ (G.closedNeighborSet v ∩ C).ncard := by
  obtain ⟨u, huv⟩ := exists_ne v
  exact (hC huv.symm).trans
    (Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset) (Set.toFinite _))

/-- In a nontrivial graph, every identification code `C` with index `r ≥ 1` is a dominating set. -/
theorem IsStrongIdentifyingCode.isDominatingSet {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    {r : ℕ} {C : Set V} (hr : 1 ≤ r) (hC : IsStrongIdentifyingCode G r C) :
    G.IsDominatingSet C := by
  rw [isDominatingSet_iff]
  intro v hv
  obtain ⟨u, huv⟩ := exists_ne v
  have hpos : 0 < ((G.closedNeighborSet v \ G.closedNeighborSet u) ∩ C).ncard :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (hr.trans (hC huv.symm))
  obtain ⟨w, ⟨⟨hwv, -⟩, hwC⟩⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  rw [mem_closedNeighborSet] at hwv
  rcases hwv with rfl | hadj
  · exact (hv hwC).elim
  · exact ⟨w, hwC, hadj⟩

end StrongIdentifyingCode

/-! ### 2. The Strong Neighborhood Property -/

section StrongNeighborhood

/-- A graph `G` satisfies the `r`-strong neighborhood property if for every pair of distinct
vertices `v ≠ u`, `G.closedNeighborSet v \ G.closedNeighborSet u` has cardinality at least `r`. -/
def HasStrongNeighborhood {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ ⦃v u : V⦄, v ≠ u → r ≤ (G.closedNeighborSet v \ G.closedNeighborSet u).ncard

/-- Definitional expansion of `HasStrongNeighborhood`. -/
theorem hasStrongNeighborhood_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    HasStrongNeighborhood G r ↔
      ∀ ⦃v u : V⦄, v ≠ u → r ≤ (G.closedNeighborSet v \ G.closedNeighborSet u).ncard :=
  Iff.rfl

/-- Finset cardinality characterization of `HasStrongNeighborhood` on a finite vertex
type with decidable equality. -/
@[simp, grind =]
theorem hasStrongNeighborhood_finset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) :
    HasStrongNeighborhood G r ↔
      ∀ ⦃v u : V⦄, v ≠ u → r ≤ #(G.closedNeighborFinset v \ G.closedNeighborFinset u) := by
  rw [hasStrongNeighborhood_def]
  refine forall₂_congr fun v u ↦ imp_congr_right fun _ ↦ ?_
  have hcoe :
      ((G.closedNeighborFinset v \ G.closedNeighborFinset u : Finset V) : Set V) =
        G.closedNeighborSet v \ G.closedNeighborSet u := by
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Every graph satisfies the `0`-strong neighborhood property. -/
@[simp]
theorem hasStrongNeighborhood_zero {V : Type*} (G : SimpleGraph V) :
    HasStrongNeighborhood G 0 := fun _ _ _ ↦ Nat.zero_le _

/-- Decreasing the parameter from `r₂` to `r₁ ≤ r₂` preserves `HasStrongNeighborhood`. -/
theorem HasStrongNeighborhood.anti {V : Type*} {G : SimpleGraph V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : HasStrongNeighborhood G r₂) :
    HasStrongNeighborhood G r₁ := fun _ _ hvu ↦ hr.trans (h hvu)

/-- The full vertex set `Set.univ` is an identification code with index `r` if and only if `G`
satisfies the `r`-strong neighborhood property. -/
@[simp, grind =]
theorem isStrongIdentifyingCode_univ_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    IsStrongIdentifyingCode G r Set.univ ↔ HasStrongNeighborhood G r := by
  simp [isStrongIdentifyingCode_def, hasStrongNeighborhood_def]

/-- Graph isomorphisms preserve `HasStrongNeighborhood` for every `r`. -/
theorem Iso.hasStrongNeighborhood_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    HasStrongNeighborhood H r ↔ HasStrongNeighborhood G r := by
  rw [← isStrongIdentifyingCode_univ_iff, ← isStrongIdentifyingCode_univ_iff,
    ← Set.image_univ_of_surjective e.surjective, Iso.isStrongIdentifyingCode_image_iff]

/-- On a finite vertex type, any graph admitting an identification code with index `r` satisfies
the `r`-strong neighborhood property. -/
theorem IsStrongIdentifyingCode.hasStrongNeighborhood {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} {C : Set V} (hC : IsStrongIdentifyingCode G r C) :
    HasStrongNeighborhood G r :=
  (isStrongIdentifyingCode_univ_iff G r).mp (hC.mono (Set.subset_univ C))

/-- In a finite nontrivial graph with the `r`-strong neighborhood property, every closed
neighborhood has cardinality at least `r`. -/
theorem HasStrongNeighborhood.le_ncard_closedNeighborSet {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {r : ℕ} (h : HasStrongNeighborhood G r) (v : V) :
    r ≤ (G.closedNeighborSet v).ncard := by
  have huniv : IsStrongIdentifyingCode G r Set.univ :=
    (isStrongIdentifyingCode_univ_iff G r).mpr h
  simpa using huniv.le_ncard_inter_closedNeighborSet v

/-- In a finite nontrivial decidable graph with the `r`-strong neighborhood property, every vertex
`v` satisfies `r ≤ G.degree v + 1`. -/
theorem HasStrongNeighborhood.le_degree_add_one {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (h : HasStrongNeighborhood G r) (v : V) :
    r ≤ G.degree v + 1 := by
  have hncard := h.le_ncard_closedNeighborSet v
  have hnotMem : v ∉ G.neighborSet v := G.notMem_neighborSet_self
  rwa [closedNeighborSet_def, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    ncard_neighborSet] at hncard

/-- In a finite nontrivial decidable graph with the `r`-strong neighborhood property, the minimum
degree is at least `r - 1`. -/
theorem HasStrongNeighborhood.sub_one_le_minDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (h : HasStrongNeighborhood G r) :
    r - 1 ≤ G.minDegree := by
  refine G.le_minDegree_of_forall_le_degree (r - 1) fun v ↦ ?_
  have hv := h.le_degree_add_one v
  omega

/-- In a connected finite nontrivial graph with the `r`-strong neighborhood property, every closed
neighborhood has cardinality at least `r + 2` since each vertex shares itself and an adjacent
neighbor with that neighbor's closed neighborhood. -/
theorem HasStrongNeighborhood.add_two_le_ncard_closedNeighborSet_of_connected {V : Type*}
    [Finite V] [Nontrivial V] {G : SimpleGraph V} {r : ℕ} (hconn : G.Connected)
    (h : HasStrongNeighborhood G r) (v : V) :
    r + 2 ≤ (G.closedNeighborSet v).ncard := by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hvw.symm
  let u : V := p.snd
  have hadj : G.Adj v u := p.adj_snd hp
  have hvu : v ≠ u := hadj.ne
  have hpair : ({v, u} : Set V) ⊆ G.closedNeighborSet v ∩ G.closedNeighborSet u := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxv | hxu
    · rw [hxv]; exact ⟨self_mem_closedNeighborSet G v, Or.inr hadj.symm⟩
    · rw [hxu]; exact ⟨Or.inr hadj, self_mem_closedNeighborSet G u⟩
  have hinter : 2 ≤ (G.closedNeighborSet v ∩ G.closedNeighborSet u).ncard := by
    rw [← Set.ncard_pair hvu]
    exact Set.ncard_le_ncard hpair (Set.toFinite _)
  have hsdiff : r ≤ (G.closedNeighborSet v \ G.closedNeighborSet u).ncard := h hvu
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (G.closedNeighborSet v) (G.closedNeighborSet u) (Set.toFinite _)
  omega

private lemma closedNeighborSet_sdiff_eq_of_adj {V : Type*} (G : SimpleGraph V) {v u : V}
    (hadj : G.Adj v u) :
    G.closedNeighborSet v \ G.closedNeighborSet u = (G.neighborSet v \ G.neighborSet u) \ {u} := by
  ext w
  simp only [Set.mem_sdiff, mem_closedNeighborSet, mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hwv, hwu⟩ ↦ ?_, fun ⟨⟨hwv, hwu⟩, hne⟩ ↦ ⟨Or.inr hwv, not_or.mpr ⟨hne, hwu⟩⟩⟩
  rcases hwv with rfl | hwv
  · exact (hwu (Or.inr hadj.symm)).elim
  · exact ⟨⟨hwv, fun huw ↦ hwu (Or.inr huw)⟩, fun hweq ↦ hwu (Or.inl hweq)⟩

private lemma closedNeighborSet_sdiff_eq_of_not_adj {V : Type*} (G : SimpleGraph V) {v u : V}
    (hvu : v ≠ u) (hnadj : ¬ G.Adj v u) :
    G.closedNeighborSet v \ G.closedNeighborSet u =
      insert v (G.neighborSet v \ G.neighborSet u) := by
  ext w
  simp only [Set.mem_sdiff, mem_closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
  refine ⟨fun ⟨hwv, hwu⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hwv with rfl | hwv
    · exact Or.inl rfl
    · exact Or.inr ⟨hwv, fun huw ↦ hwu (Or.inr huw)⟩
  · rcases h with rfl | ⟨hwv, hwu⟩
    · exact ⟨Or.inl rfl, not_or.mpr ⟨hvu, fun huv ↦ hnadj huv.symm⟩⟩
    · exact ⟨Or.inr hwv, not_or.mpr ⟨fun hweq ↦ hnadj (hweq ▸ hwv), hwu⟩⟩

/-- For any two distinct vertices `v ≠ u` in a finite graph `G`, the number of vertices in
`G.closedNeighborSet v \ G.closedNeighborSet u` is at least
`(G.neighborSet v).ncard - (G.neighborSet v ∩ G.neighborSet u).ncard - 1`. -/
theorem ncard_closedNeighborSet_sdiff_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {v u : V} (hvu : v ≠ u) :
    (G.neighborSet v).ncard - (G.neighborSet v ∩ G.neighborSet u).ncard - 1 ≤
      (G.closedNeighborSet v \ G.closedNeighborSet u).ncard := by
  have hdiff := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (G.neighborSet v) (G.neighborSet u) (Set.toFinite _)
  by_cases hadj : G.Adj v u
  · rw [closedNeighborSet_sdiff_eq_of_adj G hadj]
    have hu : u ∈ G.neighborSet v \ G.neighborSet u :=
      ⟨hadj, G.notMem_neighborSet_self⟩
    rw [Set.ncard_sdiff_singleton_of_mem hu]
    omega
  · rw [closedNeighborSet_sdiff_eq_of_not_adj G hvu hadj]
    have hv : v ∉ G.neighborSet v \ G.neighborSet u :=
      fun h ↦ G.notMem_neighborSet_self h.1
    rw [Set.ncard_insert_of_notMem hv (Set.toFinite _)]
    omega

end StrongNeighborhood

/-! ### 3. Minimum Strong Identification Code Size -/

section StrongIdentifyingCodeNumber

/-- The minimum cardinality of a finite identification code with index `r` in a graph `G`. When `V`
is finite and `G.HasStrongNeighborhood r` holds, `Finset.univ` is an identification code with index
`r`, so the infimum is taken over a nonempty set of natural numbers (and defaults to `0` when no
such finite code exists). -/
noncomputable def strongIdentifyingCodeNumber {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset V, IsStrongIdentifyingCode G r (C : Set V) ∧ #C = k}

/-- Definitional expansion of `strongIdentifyingCodeNumber`. -/
theorem strongIdentifyingCodeNumber_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    strongIdentifyingCodeNumber G r =
      sInf {k : ℕ | ∃ C : Finset V, IsStrongIdentifyingCode G r (C : Set V) ∧ #C = k} :=
  rfl

/-- Every finite graph satisfying `HasStrongNeighborhood G r` admits a finite identification code
with index `r` of cardinality equal to `strongIdentifyingCodeNumber G r`. -/
theorem HasStrongNeighborhood.exists_isStrongIdentifyingCode_card_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : ℕ} (h : HasStrongNeighborhood G r) :
    ∃ C : Finset V, IsStrongIdentifyingCode G r (C : Set V) ∧
      #C = strongIdentifyingCodeNumber G r := by
  let _ := Fintype.ofFinite V
  rw [strongIdentifyingCodeNumber_def]
  refine Nat.sInf_mem
    (s := {k : ℕ | ∃ C : Finset V, IsStrongIdentifyingCode G r (C : Set V) ∧ #C = k})
    ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
  simpa using h

/-- The size of any finite identification code `C` with index `r` is at least
`strongIdentifyingCodeNumber G r`. -/
theorem strongIdentifyingCodeNumber_le_of_isStrongIdentifyingCode {V : Type*}
    {G : SimpleGraph V} {r : ℕ} {C : Finset V}
    (hC : IsStrongIdentifyingCode G r (C : Set V)) :
    strongIdentifyingCodeNumber G r ≤ #C :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- When `G` satisfies `HasStrongNeighborhood G r`, `strongIdentifyingCodeNumber G r` is at most
`Fintype.card V`. -/
theorem HasStrongNeighborhood.strongIdentifyingCodeNumber_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (h : HasStrongNeighborhood G r) :
    strongIdentifyingCodeNumber G r ≤ Fintype.card V := by
  have huniv : IsStrongIdentifyingCode G r ((Finset.univ : Finset V) : Set V) := by
    simpa using h
  exact (strongIdentifyingCodeNumber_le_of_isStrongIdentifyingCode huniv).trans_eq Finset.card_univ

/-- Graph isomorphisms preserve `strongIdentifyingCodeNumber` for every `r`. -/
theorem Iso.strongIdentifyingCodeNumber_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    strongIdentifyingCodeNumber G r = strongIdentifyingCodeNumber H r := by
  rw [strongIdentifyingCodeNumber_def, strongIdentifyingCodeNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨C, hC, hc⟩ ↦ ⟨C.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (Iso.isStrongIdentifyingCode_image_iff e r (C : Set V)).mpr hC
  · simpa [Finset.coe_map] using (Iso.isStrongIdentifyingCode_image_iff e.symm r (D : Set W)).mpr hD

/-- In a finite nontrivial graph satisfying `HasStrongNeighborhood G r` for `1 ≤ r`, the domination
number `G.dominationNumber` is at most `strongIdentifyingCodeNumber G r`. -/
theorem HasStrongNeighborhood.dominationNumber_le_strongIdentifyingCodeNumber {V : Type*}
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (h : HasStrongNeighborhood G r) :
    G.dominationNumber ≤ strongIdentifyingCodeNumber G r := by
  obtain ⟨C, hC, hcard⟩ := h.exists_isStrongIdentifyingCode_card_eq
  rw [← hcard]
  exact G.dominationNumber_le_of_isDominatingSet (hC.isDominatingSet hr)

/-- Every dominating finset `C` of a finite decidable graph `G` satisfies
`Fintype.card V ≤ #C * (G.maxDegree + 1)`. -/
theorem card_le_card_mul_maxDegree_add_one_of_isDominatingSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsDominatingSet (C : Set V)) :
    Fintype.card V ≤ #C * (G.maxDegree + 1) := by
  classical
  have huniv : C.biUnion G.closedNeighborFinset = Finset.univ := by
    rw [← G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
      ← G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
    exact hC
  calc
    Fintype.card V = #(Finset.univ : Finset V) := Finset.card_univ.symm
    _ = #(C.biUnion G.closedNeighborFinset) := by rw [huniv]
    _ ≤ ∑ v ∈ C, #(G.closedNeighborFinset v) := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ C, (G.maxDegree + 1) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [G.closedNeighborFinset_def v,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
    _ = #C * (G.maxDegree + 1) := by simp

/-- In a finite nontrivial decidable graph satisfying `G.HasStrongNeighborhood r` for `1 ≤ r`, the
minimum fraction of vertices in an identification code with index `r` is at least
`1 / (G.maxDegree + 1)`. -/
theorem one_div_maxDegree_add_one_le_strongIdentifyingCodeNumber_div {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hstrong : HasStrongNeighborhood G r) :
    1 / ((G.maxDegree : ℝ) + 1) ≤
      (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := hstrong.exists_isStrongIdentifyingCode_card_eq
  have hdom : Fintype.card V ≤ strongIdentifyingCodeNumber G r * (G.maxDegree + 1) := by
    rw [← hcard]
    exact card_le_card_mul_maxDegree_add_one_of_isDominatingSet G (hC.isDominatingSet hr)
  have hcast : (Fintype.card V : ℝ) ≤
      (strongIdentifyingCodeNumber G r : ℝ) * ((G.maxDegree : ℝ) + 1) := by
    exact_mod_cast hdom
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hdeg_pos hcard_pos]
  linarith

end StrongIdentifyingCodeNumber

/-! ### 4. Benchmark Graph Families: Cycle Graphs and Hypercubes -/

section Benchmarks

/-- Every cycle graph `SimpleGraph.cycleGraph n` on `n ≥ 4` vertices satisfies the `1`-strong
neighborhood property. -/
theorem cycleGraph_hasStrongNeighborhood_one {n : ℕ} (hn : 4 ≤ n) :
    HasStrongNeighborhood (SimpleGraph.cycleGraph n) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = (m + 2) + 2 := ⟨n - 4, by omega⟩
  have h1 : (1 : Fin ((m + 2) + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < (m + 2) + 2)] at hv
  have h2 : (2 : Fin ((m + 2) + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < (m + 2) + 2)] at hv
  have h3 : (3 : Fin ((m + 2) + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 3 < (m + 2) + 2)] at hv
  have notMem_succ_pred (x : Fin ((m + 2) + 2)) :
      x + 1 ∉ (cycleGraph ((m + 2) + 2)).closedNeighborSet (x - 1) := by
    rw [mem_closedNeighborSet, cycleGraph_adj]
    rintro (heq | hdiff | hdiff)
    · exact h2 (calc
        (2 : Fin ((m + 2) + 2)) = (1 : Fin ((m + 2) + 2)) + 1 := rfl
        _ = (x + 1) - (x - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq)
    · have hzero : ((x + 1) - (x - 1)) + ((x - 1) - (x + 1)) = 0 := by abel
      rw [hdiff] at hzero
      exact h3 (calc
        (3 : Fin ((m + 2) + 2)) = (1 : Fin ((m + 2) + 2)) + 1 + 1 := rfl
        _ = ((x + 1) - (x - 1)) + 1 := by abel
        _ = 0 := hzero)
    · exact h1 (calc
        (1 : Fin ((m + 2) + 2)) = ((x + 1) - (x - 1)) - 1 := by abel
        _ = 1 - 1 := by rw [hdiff]
        _ = 0 := sub_self _)
  intro v u hvu
  by_cases hadj : (cycleGraph ((m + 2) + 2)).Adj v u
  · rcases cycleGraph_adj.mp hadj with hsub | hsub
    · refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v + 1, ?_, ?_⟩)
      · exact Or.inr (cycleGraph_adj.mpr (Or.inr (by abel)))
      · have hu : u = v - 1 := by
          calc u = v - (v - u) := by abel
            _ = v - 1 := by rw [hsub]
        exact hu ▸ notMem_succ_pred v
    · refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v - 1, ?_, ?_⟩)
      · exact Or.inr (cycleGraph_adj.mpr (Or.inl (by abel)))
      · have hu : u = v + 1 := by
          calc u = v + (u - v) := by abel
            _ = v + 1 := by rw [hsub]
        rw [hu, mem_closedNeighborSet]
        rintro (heq | hadj')
        · exact notMem_succ_pred v (Or.inl heq.symm)
        · exact notMem_succ_pred v (Or.inr hadj'.symm)
  · refine Nat.succ_le_of_lt
      ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, self_mem_closedNeighborSet _ v, ?_⟩)
    rw [mem_closedNeighborSet]
    exact not_or.mpr ⟨hvu, fun huv ↦ hadj huv.symm⟩

/-- The triangle `SimpleGraph.cycleGraph 3` does not satisfy the `1`-strong neighborhood property,
since every closed neighborhood equals `Set.univ`. -/
theorem not_cycleGraph_three_hasStrongNeighborhood_one :
    ¬ HasStrongNeighborhood (SimpleGraph.cycleGraph 3) 1 := by
  intro h
  have h01 := h (by decide : (0 : Fin 3) ≠ 1)
  rw [cycleGraph_three_eq_top, closedNeighborSet_top, closedNeighborSet_top, Set.sdiff_self,
    Set.ncard_empty] at h01
  omega

/-- No cycle graph `SimpleGraph.cycleGraph n` on `n ≥ 4` vertices satisfies the `2`-strong
neighborhood property. -/
theorem not_cycleGraph_hasStrongNeighborhood_two {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasStrongNeighborhood (SimpleGraph.cycleGraph n) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  intro h
  have h01 : 2 ≤
      ((cycleGraph ((m + 2) + 2)).closedNeighborSet 0 \
        (cycleGraph ((m + 2) + 2)).closedNeighborSet 1).ncard := by
    simpa [Nat.add_assoc] using h (v := ⟨0, by omega⟩) (u := ⟨1, by omega⟩) (by simp)
  have hsub :
      (cycleGraph ((m + 2) + 2)).closedNeighborSet 0 \
        (cycleGraph ((m + 2) + 2)).closedNeighborSet 1 ⊆ {(-1 : Fin ((m + 2) + 2))} := by
    intro w ⟨hw0, hw1⟩
    rw [closedNeighborSet_def, cycleGraph_neighborSet] at hw0
    rcases hw0 with rfl | rfl | hw
    · exfalso; exact hw1 (Or.inr (cycleGraph_adj.mpr (Or.inl (by abel))))
    · simp
    · exfalso
      have hw' : w = 1 := by simpa using hw
      exact hw1 (Or.inl hw')
  have hle :
      ((cycleGraph ((m + 2) + 2)).closedNeighborSet 0 \
        (cycleGraph ((m + 2) + 2)).closedNeighborSet 1).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

private lemma notMem_closedNeighborSet_hypercubeGraph_of_two_ne {m : ℕ}
    {x y : Fin m → Bool} {a b : Fin m} (hab : a ≠ b) (ha : x a ≠ y a) (hb : x b ≠ y b) :
    y ∉ (hypercubeGraph m).closedNeighborSet x := by
  rw [mem_closedNeighborSet]
  rintro (rfl | ⟨i, _, huniq⟩)
  · exact ha rfl
  · have hai : a = i := by_contra fun h ↦ ha (huniq a h)
    have hbi : b = i := by_contra fun h ↦ hb (huniq b h)
    exact hab (hai.trans hbi.symm)

private def flipCoordEmbedding {m : ℕ} (v : Fin m → Bool) : Fin m ↪ (Fin m → Bool) where
  toFun j := Function.update v j (!v j)
  inj' j₁ j₂ h := by
    by_contra hne
    have hval := congrFun h j₁
    simp [hne] at hval

@[simp]
private lemma flipCoordEmbedding_apply {m : ℕ} (v : Fin m → Bool) (j : Fin m) :
    flipCoordEmbedding v j = Function.update v j (!v j) := rfl

/-- For every `k : ℕ`, the `(k + 1)`-dimensional hypercube graph
`SimpleGraph.hypercubeGraph (k + 1)` satisfies the `k`-strong neighborhood property. -/
theorem hypercubeGraph_hasStrongNeighborhood (k : ℕ) :
    HasStrongNeighborhood (SimpleGraph.hypercubeGraph (k + 1)) k := by
  intro v u hvu
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hvu
  by_cases htwo : ∃ i₂ : Fin (k + 1), i₂ ≠ i₁ ∧ v i₂ ≠ u i₂
  · obtain ⟨i₂, hi₂₁, hi₂⟩ := htwo
    have hk : 1 ≤ k := by
      have hcard : 1 < Fintype.card (Fin (k + 1)) :=
        Fintype.one_lt_card_iff.mpr ⟨i₂, i₁, hi₂₁⟩
      simp only [Fintype.card_fin] at hcard
      omega
    let S : Finset (Fin (k + 1) → Bool) :=
      insert v (((Finset.univ.erase i₁).erase i₂).map (flipCoordEmbedding v))
    have hv_notMem : v ∉ ((Finset.univ.erase i₁).erase i₂).map (flipCoordEmbedding v) := by
      simp only [Finset.mem_map]
      rintro ⟨j, -, hj⟩
      have hval := congrFun hj j
      simp at hval
    have hcardS : #S = k := by
      have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin (k + 1))).erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₂₁, Finset.mem_univ i₂⟩
      rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_map,
        Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : (S : Set (Fin (k + 1) → Bool)) ⊆
        (hypercubeGraph (k + 1)).closedNeighborSet v \
          (hypercubeGraph (k + 1)).closedNeighborSet u := by
      intro w hw
      simp only [S, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
      rcases hw with hwv | ⟨j, ⟨hji₂, hji₁⟩, hwj⟩
      · rw [hwv]
        exact ⟨self_mem_closedNeighborSet _ v,
          notMem_closedNeighborSet_hypercubeGraph_of_two_ne hi₂₁ hi₂.symm hi₁.symm⟩
      · rw [← hwj]
        refine ⟨Or.inr (adj_hypercubeGraph_update v j (Bool.not_ne_self (v j))), ?_⟩
        refine notMem_closedNeighborSet_hypercubeGraph_of_two_ne hi₂₁ ?_ ?_
        · simpa [hji₂.symm] using hi₂.symm
        · simpa [hji₁.symm] using hi₁.symm
    calc
      k = #S := hcardS.symm
      _ = (S : Set (Fin (k + 1) → Bool)).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  · push Not at htwo
    let S : Finset (Fin (k + 1) → Bool) := (Finset.univ.erase i₁).map (flipCoordEmbedding v)
    have hcardS : #S = k := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
        Fintype.card_fin]
      omega
    have hsub : (S : Set (Fin (k + 1) → Bool)) ⊆
        (hypercubeGraph (k + 1)).closedNeighborSet v \
          (hypercubeGraph (k + 1)).closedNeighborSet u := by
      intro w hw
      simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_univ, and_true] at hw
      obtain ⟨j, hji₁, hwj⟩ := hw
      rw [← hwj]
      refine ⟨Or.inr (adj_hypercubeGraph_update v j (Bool.not_ne_self (v j))), ?_⟩
      refine notMem_closedNeighborSet_hypercubeGraph_of_two_ne hji₁ ?_ ?_
      · have huj : u j = v j := (htwo j hji₁).symm
        simp [huj]
      · simpa [hji₁.symm] using hi₁.symm
    calc
      k = #S := hcardS.symm
      _ = (S : Set (Fin (k + 1) → Bool)).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end Benchmarks

end Papers.arxiv_2108_06733
