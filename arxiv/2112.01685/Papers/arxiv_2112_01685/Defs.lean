module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Characterizations for Redundant Identifying Codes

Core definitions and foundational characterizations from Section 1 and Section 3 of
Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special Classes of Graphs*
(`arXiv:2112.01685`), formalized on Mathlib `SimpleGraph` carriers under standard Lean axioms.

## Main definitions

* `closedNeighborSet`, `identifyingSet`: closed neighborhoods $N[v]$ and identifying sets
  $N[v] \cap S$ (Definitions 1–2).
* `IsKDominated`, `IsAtLeastKDominated`, `IsKDistinguished`: $k$-domination and
  $k$-distinguishing predicates (Definitions 3–4).
* `IsIdentifyingCode`, `HasIdentifyingCode`, `icNum`: identifying codes and minimum IC
  cardinality $\mathrm{IC}(G)$.
* `IsRedundantIdentifyingCode`, `HasRedundantIdentifyingCode`, `redIcNum`: redundant identifying
  codes and minimum RED:IC cardinality $\mathrm{RED:IC}(G)$.
* `IsLeafVertex`, `IsSupportVertex`, `IsPureInteriorVertex`, `AreClosedTwins`, `AreOpenTwins`,
  `IsClosedTwinFree`, `IsCubic` (Definitions 5–7).

## Main results

* `isIdentifyingCode_iff_dom_dist` (**Theorem 1**, `paper.md:39`): $S$ is an identifying code iff
  every vertex is at least $1$-dominated and every distinct pair is $1$-distinguished.
* `isRedundantIdentifyingCode_iff_dom_dist` (**Theorem 2**, `paper.md:41`): $S$ is a redundant
  identifying code iff every vertex is at least $2$-dominated and every distinct pair is
  $2$-distinguished.
* `isRedundantIdentifyingCode_of_edist_le_two`: local radius-$2$ verification criterion for
  redundant identifying codes.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

variable {V W : Type*}

/-! ### 1. Open and Closed Neighborhoods, Identifying Sets -/

/-- The closed neighborhood $N[v] = N(v) \cup \{v\}$ of a vertex `v` in `G` (Definition 2). -/
@[expose]
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Membership in the closed neighborhood $N[v]$. -/
@[simp]
theorem mem_closedNeighborSet {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborSet G v ↔ w = v ∨ G.Adj v w :=
  Iff.rfl

/-- Closed neighborhood equals `insert v (G.neighborSet v)`. -/
theorem closedNeighborSet_eq_insert_neighborSet (G : SimpleGraph V) (v : V) :
    closedNeighborSet G v = insert v (G.neighborSet v) :=
  rfl

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) : v ∈ closedNeighborSet G v :=
  Or.inl rfl

/-- Closed-neighborhood membership is symmetric. -/
theorem mem_closedNeighborSet_comm {G : SimpleGraph V} {u v : V} :
    u ∈ closedNeighborSet G v ↔ v ∈ closedNeighborSet G u := by
  simp only [mem_closedNeighborSet, eq_comm, SimpleGraph.adj_comm]

/-- A graph isomorphism maps closed neighborhoods to closed neighborhoods. -/
theorem iso_image_closedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e '' closedNeighborSet G v = closedNeighborSet H (e v) := by
  ext w
  constructor
  · rintro ⟨u, rfl | hadj, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (e.map_rel_iff.mpr hadj)
  · rintro (rfl | hadj)
    · exact ⟨v, Or.inl rfl, rfl⟩
    · refine ⟨e.symm w, Or.inr ?_, e.apply_symm_apply w⟩
      have h : H.Adj (e v) (e (e.symm w)) := by simpa using hadj
      exact e.map_rel_iff.mp h

/-- The closed neighborhood has `encard` equal to `1 + (G.neighborSet v).encard`. -/
theorem encard_closedNeighborSet (G : SimpleGraph V) (v : V) :
    (closedNeighborSet G v).encard = (G.neighborSet v).encard + 1 :=
  Set.encard_insert_of_notMem G.notMem_neighborSet_self

/-- The identifying set $N[v] \cap S$ of a vertex `v` with respect to detector set `S`. -/
@[expose]
def identifyingSet (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  closedNeighborSet G v ∩ S

/-- `identifyingSet G S v` equals the intersection `closedNeighborSet G v ∩ S`. -/
theorem identifyingSet_eq_inter (G : SimpleGraph V) (S : Set V) (v : V) :
    identifyingSet G S v = closedNeighborSet G v ∩ S :=
  rfl

/-- Membership in `identifyingSet G S v`. -/
@[simp]
theorem mem_identifyingSet {G : SimpleGraph V} {S : Set V} {v w : V} :
    w ∈ identifyingSet G S v ↔ (w = v ∨ G.Adj v w) ∧ w ∈ S :=
  Iff.rfl

/-- Identifying sets are monotone in the detector set `S`. -/
@[gcongr]
theorem identifyingSet_mono {G : SimpleGraph V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) (v : V) :
    identifyingSet G S₁ v ⊆ identifyingSet G S₂ v :=
  Set.inter_subset_inter_right _ h

/-- The identifying set for the empty detector set is empty. -/
@[simp]
theorem identifyingSet_empty (G : SimpleGraph V) (v : V) : identifyingSet G ∅ v = ∅ :=
  Set.inter_empty _

/-- The identifying set for the full vertex set is the closed neighborhood. -/
@[simp]
theorem identifyingSet_univ (G : SimpleGraph V) (v : V) :
    identifyingSet G Set.univ v = closedNeighborSet G v :=
  Set.inter_univ _

/-- Removing a vertex from `S` removes it from every identifying set. -/
theorem identifyingSet_diff_singleton (G : SimpleGraph V) (S : Set V) (x v : V) :
    identifyingSet G (S \ {x}) v = identifyingSet G S v \ {x} := by
  ext w
  simp only [mem_identifyingSet, Set.mem_sdiff, Set.mem_singleton_iff]
  tauto

/-- The symmetric difference of identifying sets equals `(N[u] ∆ N[v]) ∩ S`. -/
theorem identifyingSet_symmDiff_eq (G : SimpleGraph V) (S : Set V) (u v : V) :
    identifyingSet G S u ∆ identifyingSet G S v =
      (closedNeighborSet G u ∆ closedNeighborSet G v) ∩ S := by
  ext w
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, mem_identifyingSet, mem_closedNeighborSet]
  tauto

/-- Symmetric difference of identifying sets under deleting one detector `x`. -/
theorem identifyingSet_diff_singleton_symmDiff (G : SimpleGraph V) (S : Set V) (x u v : V) :
    identifyingSet G (S \ {x}) u ∆ identifyingSet G (S \ {x}) v =
      (identifyingSet G S u ∆ identifyingSet G S v) \ {x} := by
  ext w
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff, mem_identifyingSet]
  tauto

/-- Graph isomorphisms commute with `identifyingSet`. -/
theorem iso_image_identifyingSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (v : V) :
    e '' identifyingSet G S v = identifyingSet H (e '' S) (e v) := by
  rw [identifyingSet, Set.image_inter e.injective, iso_image_closedNeighborSet, identifyingSet]

/-! ### 2. Domination, Distinguishing, Identifying Codes, and Redundant Identifying Codes -/

/-- The domination count $|N[v] \cap S|$ of vertex `v` by `S` in `G` (in `ℕ∞`). -/
noncomputable def domCount (G : SimpleGraph V) (S : Set V) (v : V) : ℕ∞ :=
  (identifyingSet G S v).encard

/-- A vertex `v` is **$k$-dominated** by `S` if $|N[v] \cap S| = k$ (Definition 3). -/
@[expose]
def IsKDominated (G : SimpleGraph V) (S : Set V) (k : ℕ) (v : V) : Prop :=
  (identifyingSet G S v).encard = k

/-- A vertex `v` is **at least $k$-dominated** by `S` if $|N[v] \cap S| \ge k$ (Definition 3). -/
@[expose]
def IsAtLeastKDominated (G : SimpleGraph V) (S : Set V) (k : ℕ) (v : V) : Prop :=
  (k : ℕ∞) ≤ (identifyingSet G S v).encard

/-- Two vertices `u, v` are **$k$-distinguished** by `S` if
$|(N[u] \cap S) \triangle (N[v] \cap S)| \ge k$ (Definition 4). -/
@[expose]
def IsKDistinguished (G : SimpleGraph V) (S : Set V) (k : ℕ) (u v : V) : Prop :=
  (k : ℕ∞) ≤ (identifyingSet G S u ∆ identifyingSet G S v).encard

/-- Characterization of `IsAtLeastKDominated` in terms of `encard`. -/
theorem isAtLeastKDominated_iff_le_encard {G : SimpleGraph V} {S : Set V} {k : ℕ} {v : V} :
    IsAtLeastKDominated G S k v ↔ (k : ℕ∞) ≤ (identifyingSet G S v).encard :=
  Iff.rfl

/-- Characterization of `IsKDistinguished` in terms of `encard` of the symmetric difference. -/
theorem isKDistinguished_iff_le_encard {G : SimpleGraph V} {S : Set V} {k : ℕ} {u v : V} :
    IsKDistinguished G S k u v ↔ (k : ℕ∞) ≤ (identifyingSet G S u ∆ identifyingSet G S v).encard :=
  Iff.rfl

/-- `IsAtLeastKDominated G S 1 v` holds iff `identifyingSet G S v` is nonempty. -/
theorem isAtLeastKDominated_one_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    IsAtLeastKDominated G S 1 v ↔ (identifyingSet G S v).Nonempty := by
  rw [IsAtLeastKDominated, Nat.cast_one, Set.one_le_encard_iff_nonempty]

private theorem two_le_encard_iff {α : Type*} {s : Set α} :
    (2 : ℕ∞) ≤ s.encard ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  have h12 : (2 : ℕ∞) ≤ s.encard ↔ 1 < s.encard := by
    cases s.encard with
    | top => simp
    | coe n => norm_cast
  rw [h12, Set.one_lt_encard_iff]
  exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ha, hb, hab⟩⟩

/-- `IsAtLeastKDominated G S 2 v` holds iff `identifyingSet G S v` has two distinct elements. -/
theorem isAtLeastKDominated_two_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    IsAtLeastKDominated G S 2 v ↔
      ∃ a ∈ identifyingSet G S v, ∃ b ∈ identifyingSet G S v, a ≠ b := by
  rw [IsAtLeastKDominated, Nat.cast_ofNat, two_le_encard_iff]

/-- `IsKDistinguished G S 1 u v` holds iff the identifying sets of `u` and `v` differ. -/
theorem isKDistinguished_one_iff {G : SimpleGraph V} {S : Set V} {u v : V} :
    IsKDistinguished G S 1 u v ↔ identifyingSet G S u ≠ identifyingSet G S v := by
  rw [IsKDistinguished, Nat.cast_one, Set.one_le_encard_iff_nonempty,
    Set.nonempty_iff_ne_empty, ← Set.bot_eq_empty, ne_eq, symmDiff_eq_bot]

/-- `IsKDistinguished G S 2 u v` holds iff the symmetric difference of identifying sets has two
distinct elements. -/
theorem isKDistinguished_two_iff {G : SimpleGraph V} {S : Set V} {u v : V} :
    IsKDistinguished G S 2 u v ↔
      ∃ a ∈ identifyingSet G S u ∆ identifyingSet G S v,
        ∃ b ∈ identifyingSet G S u ∆ identifyingSet G S v, a ≠ b := by
  rw [IsKDistinguished, Nat.cast_ofNat, two_le_encard_iff]

/-- An **identifying code** (IC) on `G`: every vertex is detected by at least one detector in `S`
and distinct vertices produce distinct detector subsets. -/
@[expose]
def IsIdentifyingCode (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ v : V, (identifyingSet G S v).Nonempty) ∧ Function.Injective (identifyingSet G S)

/-- **Theorem 1** (`paper.md:39`): A detector set $S \subseteq V(G)$ is an identifying code if and
only if each vertex is at least $1$-dominated and all distinct pairs are $1$-distinguished. -/
theorem isIdentifyingCode_iff_dom_dist {G : SimpleGraph V} {S : Set V} :
    IsIdentifyingCode G S ↔
      (∀ v : V, IsAtLeastKDominated G S 1 v) ∧
        ∀ ⦃u v : V⦄, u ≠ v → IsKDistinguished G S 1 u v := by
  simp only [IsIdentifyingCode, isAtLeastKDominated_one_iff, isKDistinguished_one_iff,
    Function.Injective]
  exact and_congr_right' ⟨fun hinj u v huv h ↦ huv (hinj h),
    fun h u v heq ↦ by_contra fun hne ↦ h hne heq⟩

/-- Every identifying code is a dominating set (`SimpleGraph.IsDominatingSet` from
`CslibFrontier`). -/
theorem IsIdentifyingCode.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : IsIdentifyingCode G S) : G.IsDominatingSet S := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro v
  obtain ⟨w, hw⟩ := h.1 v
  rcases hw with ⟨rfl | hadj, hwS⟩
  · exact Or.inl hwS
  · exact Or.inr ⟨w, hwS, hadj⟩

/-- Any superset of an identifying code is an identifying code. -/
theorem IsIdentifyingCode.mono {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h : IsIdentifyingCode G S₁) (hsub : S₁ ⊆ S₂) : IsIdentifyingCode G S₂ := by
  refine ⟨fun v ↦ (h.1 v).mono (identifyingSet_mono hsub v), fun u v heq ↦ h.2 ?_⟩
  ext w
  have hw := Set.ext_iff.mp heq w
  simp only [mem_identifyingSet] at hw ⊢
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hw.mp ⟨h1, hsub h2⟩).1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(hw.mpr ⟨h1, hsub h2⟩).1, h2⟩⟩

/-- Graph isomorphisms preserve identifying codes. -/
theorem iso_isIdentifyingCode_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : IsIdentifyingCode H (e '' S) ↔ IsIdentifyingCode G S := by
  constructor
  · rintro ⟨hdom, hinj⟩
    refine ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩
    · obtain ⟨w, hw⟩ := hdom (e v)
      rw [← iso_image_identifyingSet e S v] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact ⟨u, hu⟩
    · apply e.injective
      apply hinj
      rw [← iso_image_identifyingSet, ← iso_image_identifyingSet, heq]
  · rintro ⟨hdom, hinj⟩
    refine ⟨fun w ↦ ?_, fun w₁ w₂ heq ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := e.surjective w
      rw [← iso_image_identifyingSet]
      exact (hdom v).image e
    · obtain ⟨u, rfl⟩ := e.surjective w₁
      obtain ⟨v, rfl⟩ := e.surjective w₂
      rw [← iso_image_identifyingSet, ← iso_image_identifyingSet] at heq
      exact congrArg e (hinj (Set.image_injective.mpr e.injective heq))

/-- A **redundant identifying code** (RED:IC) on `G`: an identifying code that remains an
identifying code whenever any single detector goes offline or is removed. -/
@[expose]
def IsRedundantIdentifyingCode (G : SimpleGraph V) (S : Set V) : Prop :=
  IsIdentifyingCode G S ∧ ∀ x ∈ S, IsIdentifyingCode G (S \ {x})

/-- Equivalently, `S` is a redundant identifying code iff `S \ {x}` is an identifying code for
every vertex `x : V` (including `x ∉ S`). -/
theorem isRedundantIdentifyingCode_iff_forall_diff {G : SimpleGraph V} {S : Set V} :
    IsRedundantIdentifyingCode G S ↔
      IsIdentifyingCode G S ∧ ∀ x : V, IsIdentifyingCode G (S \ {x}) := by
  refine ⟨fun ⟨hS, hrem⟩ ↦ ⟨hS, fun x ↦ ?_⟩, fun ⟨hS, hrem⟩ ↦ ⟨hS, fun x _ ↦ hrem x⟩⟩
  by_cases hx : x ∈ S
  · exact hrem x hx
  · rwa [Set.sdiff_singleton_eq_self hx]

/-- Every redundant identifying code is an identifying code. -/
theorem IsRedundantIdentifyingCode.isIdentifyingCode {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) : IsIdentifyingCode G S :=
  h.1

/-- Removing any single vertex from a redundant identifying code yields an identifying code. -/
theorem IsRedundantIdentifyingCode.diff_singleton {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) (x : V) : IsIdentifyingCode G (S \ {x}) :=
  (isRedundantIdentifyingCode_iff_forall_diff.mp h).2 x

/-- **Theorem 2** (`paper.md:41`): A detector set $S \subseteq V(G)$ is a redundant identifying
code if and only if each vertex is at least $2$-dominated and all distinct pairs of vertices are
$2$-distinguished. -/
theorem isRedundantIdentifyingCode_iff_dom_dist {G : SimpleGraph V} {S : Set V} :
    IsRedundantIdentifyingCode G S ↔
      (∀ v : V, IsAtLeastKDominated G S 2 v) ∧
        ∀ ⦃u v : V⦄, u ≠ v → IsKDistinguished G S 2 u v := by
  rw [isRedundantIdentifyingCode_iff_forall_diff]
  constructor
  · rintro ⟨hS, hrem⟩
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [isAtLeastKDominated_two_iff]
      obtain ⟨a, ha⟩ := hS.1 v
      obtain ⟨b, hb⟩ := (hrem a).1 v
      rw [identifyingSet_diff_singleton] at hb
      exact ⟨a, ha, b, hb.1, Ne.symm hb.2⟩
    · rw [isKDistinguished_two_iff]
      have hS_dist := (isIdentifyingCode_iff_dom_dist.mp hS).2 huv
      rw [IsKDistinguished, Nat.cast_one, Set.one_le_encard_iff_nonempty] at hS_dist
      obtain ⟨a, ha⟩ := hS_dist
      have hrem_dist := (isIdentifyingCode_iff_dom_dist.mp (hrem a)).2 huv
      rw [IsKDistinguished, Nat.cast_one, Set.one_le_encard_iff_nonempty] at hrem_dist
      obtain ⟨b, hb⟩ := hrem_dist
      rw [identifyingSet_diff_singleton_symmDiff] at hb
      exact ⟨a, ha, b, hb.1, Ne.symm hb.2⟩
  · rintro ⟨hdom, hdist⟩
    have h1 : IsIdentifyingCode G S := by
      rw [isIdentifyingCode_iff_dom_dist]
      refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
      · exact le_trans (by norm_num) (hdom v)
      · exact le_trans (by norm_num) (hdist huv)
    refine ⟨h1, fun x ↦ ?_⟩
    rw [isIdentifyingCode_iff_dom_dist]
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [isAtLeastKDominated_one_iff, identifyingSet_diff_singleton]
      obtain ⟨a, ha, b, hb, hab⟩ := isAtLeastKDominated_two_iff.mp (hdom v)
      by_cases hax : a = x
      · exact ⟨b, hb, by rintro rfl; exact hab hax⟩
      · exact ⟨a, ha, hax⟩
    · rw [isKDistinguished_one_iff]
      intro heq
      obtain ⟨a, ha, b, hb, hab⟩ := isKDistinguished_two_iff.mp (hdist huv)
      have hempty : (identifyingSet G S u ∆ identifyingSet G S v) \ {x} = ∅ := by
        rw [← identifyingSet_diff_singleton_symmDiff, heq, symmDiff_self, Set.bot_eq_empty]
      have hax : a = x := by
        by_contra hne
        have : a ∈ (identifyingSet G S u ∆ identifyingSet G S v) \ {x} := ⟨ha, hne⟩
        rw [hempty] at this
        exact this
      have hbx : b = x := by
        by_contra hne
        have : b ∈ (identifyingSet G S u ∆ identifyingSet G S v) \ {x} := ⟨hb, hne⟩
        rw [hempty] at this
        exact this
      exact hab (hax.trans hbx.symm)

/-- Explicit two-witness characterization of `IsRedundantIdentifyingCode`. -/
theorem isRedundantIdentifyingCode_iff_exists_two {G : SimpleGraph V} {S : Set V} :
    IsRedundantIdentifyingCode G S ↔
      (∀ v : V, ∃ a ∈ identifyingSet G S v, ∃ b ∈ identifyingSet G S v, a ≠ b) ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          ∃ a ∈ identifyingSet G S u ∆ identifyingSet G S v,
            ∃ b ∈ identifyingSet G S u ∆ identifyingSet G S v, a ≠ b := by
  rw [isRedundantIdentifyingCode_iff_dom_dist]
  simp only [isAtLeastKDominated_two_iff, isKDistinguished_two_iff]

/-- Every vertex is at least $2$-dominated under a redundant identifying code. -/
theorem IsRedundantIdentifyingCode.two_le_dom {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) (v : V) : IsAtLeastKDominated G S 2 v :=
  (isRedundantIdentifyingCode_iff_dom_dist.mp h).1 v

/-- Every distinct pair of vertices is $2$-distinguished under a redundant identifying code. -/
theorem IsRedundantIdentifyingCode.two_distinguished {G : SimpleGraph V} {S : Set V}
    (h : IsRedundantIdentifyingCode G S) {u v : V} (huv : u ≠ v) :
    IsKDistinguished G S 2 u v :=
  (isRedundantIdentifyingCode_iff_dom_dist.mp h).2 huv

/-- Any superset of a redundant identifying code is a redundant identifying code. -/
theorem IsRedundantIdentifyingCode.mono {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h : IsRedundantIdentifyingCode G S₁) (hsub : S₁ ⊆ S₂) :
    IsRedundantIdentifyingCode G S₂ := by
  rw [isRedundantIdentifyingCode_iff_forall_diff] at h ⊢
  refine ⟨h.1.mono hsub, fun x ↦ (h.2 x).mono (Set.sdiff_subset_sdiff_left hsub)⟩

/-- Graph isomorphisms preserve redundant identifying codes. -/
theorem iso_isRedundantIdentifyingCode_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsRedundantIdentifyingCode H (e '' S) ↔ IsRedundantIdentifyingCode G S := by
  rw [isRedundantIdentifyingCode_iff_forall_diff, isRedundantIdentifyingCode_iff_forall_diff,
    iso_isIdentifyingCode_iff e S]
  refine and_congr_right' ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have himg : e '' (S \ {x}) = (e '' S) \ {e x} := by
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    exact (iso_isIdentifyingCode_iff e (S \ {x})).mp (himg ▸ h (e x))
  · obtain ⟨x, rfl⟩ := e.surjective y
    have himg : e '' (S \ {x}) = (e '' S) \ {e x} := by
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    exact himg ▸ (iso_isIdentifyingCode_iff e (S \ {x})).mpr (h x)

/-- Local radius-$2$ criterion for redundant identifying codes: if every vertex is at least
$2$-dominated and all distinct vertices at extended distance at most $2$ are $2$-distinguished,
then `S` is a redundant identifying code. -/
theorem isRedundantIdentifyingCode_of_edist_le_two {G : SimpleGraph V} {S : Set V}
    (hdom : ∀ v : V, IsAtLeastKDominated G S 2 v)
    (hdist : ∀ ⦃u v : V⦄, u ≠ v → G.edist u v ≤ 2 → IsKDistinguished G S 2 u v) :
    IsRedundantIdentifyingCode G S := by
  rw [isRedundantIdentifyingCode_iff_dom_dist]
  refine ⟨hdom, fun u v huv ↦ ?_⟩
  by_cases hed : G.edist u v ≤ 2
  · exact hdist huv hed
  · have hdisj : Disjoint (identifyingSet G S u) (identifyingSet G S v) := by
      rw [Set.disjoint_left]
      intro z hzu hzv
      have huz : G.edist u z ≤ 1 := by
        rcases hzu.1 with rfl | hadj
        · simp
        · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      have hzv' : G.edist z v ≤ 1 := by
        rcases hzv.1 with rfl | hadj
        · simp
        · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm).le
      have hle : G.edist u v ≤ 2 :=
        calc G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
          _ ≤ 1 + 1 := add_le_add huz hzv'
          _ = 2 := one_add_one_eq_two
      exact hed hle
    have hsub : identifyingSet G S u ⊆ identifyingSet G S u ∆ identifyingSet G S v := by
      intro z hz
      exact Or.inl ⟨hz, Set.disjoint_left.mp hdisj hz⟩
    exact (hdom u).trans (Set.encard_le_encard hsub)

/-! ### 3. Existence Predicates and Cardinality Parameters $\mathrm{IC}(G)$, $\mathrm{RED:IC}(G)$ -/

/-- `G` admits an identifying code. -/
@[expose]
def HasIdentifyingCode (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, IsIdentifyingCode G S

/-- `G` admits a redundant identifying code. -/
@[expose]
def HasRedundantIdentifyingCode (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, IsRedundantIdentifyingCode G S

/-- `G` admits a redundant identifying code iff the full vertex set `Set.univ` is one. -/
theorem hasRedundantIdentifyingCode_iff_univ {G : SimpleGraph V} :
    HasRedundantIdentifyingCode G ↔ IsRedundantIdentifyingCode G Set.univ :=
  ⟨fun ⟨_, hS⟩ ↦ hS.mono (Set.subset_univ _), fun h ↦ ⟨Set.univ, h⟩⟩

/-- Graph isomorphisms preserve existence of redundant identifying codes. -/
theorem iso_hasRedundantIdentifyingCode_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasRedundantIdentifyingCode G ↔ HasRedundantIdentifyingCode H := by
  rw [hasRedundantIdentifyingCode_iff_univ, hasRedundantIdentifyingCode_iff_univ,
    ← iso_isRedundantIdentifyingCode_iff e Set.univ, Set.image_univ_of_surjective e.surjective]

/-- Minimum cardinality $\mathrm{IC}(G)$ of a finite identifying code on `G`
(equals `0` when no finite identifying code exists). -/
noncomputable def icNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsIdentifyingCode G (S : Set V) ∧ S.card = k}

/-- Minimum cardinality $\mathrm{RED:IC}(G)$ of a finite redundant identifying code on `G`
(equals `0` when no finite redundant identifying code exists). -/
noncomputable def redIcNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsRedundantIdentifyingCode G (S : Set V) ∧ S.card = k}

/-- Any finite identifying code upper-bounds `icNum G`. -/
theorem icNum_le_of_isIC {G : SimpleGraph V} {S : Finset V}
    (hS : IsIdentifyingCode G (S : Set V)) : icNum G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite graph admitting an identifying code, `icNum G` is attained by some `Finset V`. -/
theorem exists_isIC_card_eq_icNum [Finite V] {G : SimpleGraph V}
    (h : HasIdentifyingCode G) :
    ∃ S : Finset V, IsIdentifyingCode G (S : Set V) ∧ S.card = icNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := h
  have hne : {k : ℕ | ∃ S : Finset V, IsIdentifyingCode G (S : Set V) ∧ S.card = k}.Nonempty :=
    ⟨T.toFinset.card, T.toFinset, by simpa using hT, rfl⟩
  exact Nat.sInf_mem hne

/-- Any finite redundant identifying code upper-bounds `redIcNum G`. -/
theorem redIcNum_le_of_isRedIC {G : SimpleGraph V} {S : Finset V}
    (hS : IsRedundantIdentifyingCode G (S : Set V)) : redIcNum G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite graph admitting a RED:IC, `redIcNum G` is attained by some `Finset V`. -/
theorem exists_isRedIC_card_eq_redIcNum [Finite V] {G : SimpleGraph V}
    (h : HasRedundantIdentifyingCode G) :
    ∃ S : Finset V, IsRedundantIdentifyingCode G (S : Set V) ∧ S.card = redIcNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := h
  have hne :
      {k : ℕ | ∃ S : Finset V, IsRedundantIdentifyingCode G (S : Set V) ∧ S.card = k}.Nonempty :=
    ⟨T.toFinset.card, T.toFinset, by simpa using hT, rfl⟩
  exact Nat.sInf_mem hne

/-- A uniform lower bound on all redundant identifying codes lower-bounds `redIcNum G`. -/
theorem le_redIcNum_of_forall [Finite V] {G : SimpleGraph V} (h : HasRedundantIdentifyingCode G)
    {k : ℕ} (hle : ∀ S : Finset V, IsRedundantIdentifyingCode G (S : Set V) → k ≤ S.card) :
    k ≤ redIcNum G := by
  obtain ⟨S, hS, hcard⟩ := exists_isRedIC_card_eq_redIcNum h
  exact hcard ▸ hle S hS

/-- On any finite graph, `redIcNum G ≤ Fintype.card V` whenever a RED:IC exists. -/
theorem redIcNum_le_card [Fintype V] {G : SimpleGraph V} (h : HasRedundantIdentifyingCode G) :
    redIcNum G ≤ Fintype.card V := by
  have huniv : IsRedundantIdentifyingCode G (Finset.univ : Finset V) := by
    simpa using hasRedundantIdentifyingCode_iff_univ.mp h
  simpa using redIcNum_le_of_isRedIC huniv

/-- Graph isomorphisms preserve `redIcNum`. -/
theorem iso_redIcNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : redIcNum G = redIcNum H := by
  classical
  unfold redIcNum
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.image e, ?_, Finset.card_image_of_injective S e.injective⟩
    rw [Finset.coe_image]
    exact (iso_isRedundantIdentifyingCode_iff e (S : Set V)).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.image e.symm, ?_, Finset.card_image_of_injective T e.symm.injective⟩
    rw [Finset.coe_image]
    exact (iso_isRedundantIdentifyingCode_iff e.symm (T : Set W)).mpr hT

/-! ### 4. Leaves, Support Vertices, Pure Interior Vertices, Twins, and Cubic Graphs -/

/-- A vertex `u` is a **leaf vertex** if $N(u) = \{v\}$ for some vertex `v` (Definition 5). -/
@[expose]
def IsLeafVertex (G : SimpleGraph V) (u : V) : Prop :=
  ∃ v : V, G.neighborSet u = {v}

/-- A vertex `v` is a **support vertex** if it is adjacent to some leaf vertex (Definition 5). -/
@[expose]
def IsSupportVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u : V, G.Adj v u ∧ IsLeafVertex G u

/-- A vertex `v` is a **pure interior vertex** if it is neither a leaf nor a support vertex
(Definition 6). -/
@[expose]
def IsPureInteriorVertex (G : SimpleGraph V) (v : V) : Prop :=
  ¬ IsLeafVertex G v ∧ ¬ IsSupportVertex G v

/-- Distinct vertices `u, v` are **closed twins** if $N[u] = N[v]$ (Definition 7). -/
@[expose]
def AreClosedTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ closedNeighborSet G u = closedNeighborSet G v

/-- Distinct vertices `u, v` are **open twins** if $N(u) = N(v)$ (Definition 7). -/
@[expose]
def AreOpenTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- A graph is **closed-twin-free** if it contains no pair of closed twins. -/
@[expose]
def IsClosedTwinFree (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ¬ AreClosedTwins G u v

/-- Closed-twin-freeness is equivalent to injectivity of `closedNeighborSet G`. -/
theorem isClosedTwinFree_iff_injective {G : SimpleGraph V} :
    IsClosedTwinFree G ↔ Function.Injective (closedNeighborSet G) := by
  constructor
  · intro h u v heq
    by_contra hne
    exact h u v ⟨hne, heq⟩
  · intro hinj u v ⟨hne, heq⟩
    exact hne (hinj heq)

/-- A graph is **cubic** ($3$-regular) if every vertex has exactly $3$ neighbors. -/
@[expose]
def IsCubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).encard = 3

/-- For locally finite graphs, `IsLeafVertex G u` holds iff `G.degree u = 1`. -/
theorem isLeafVertex_iff_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite] {u : V} :
    IsLeafVertex G u ↔ G.degree u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨v, Finset.ext fun w ↦ ?_⟩
    rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_neighborSet, hv,
      Set.mem_singleton_iff, Finset.mem_singleton]
  · intro hdeg
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨v, hv⟩ := hdeg
    refine ⟨v, Set.ext fun w ↦ ?_⟩
    rw [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset, hv,
      Finset.mem_singleton, Set.mem_singleton_iff]

/-- For locally finite graphs, `IsCubic G` holds iff `G.IsRegularOfDegree 3`. -/
theorem isCubic_iff_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] :
    IsCubic G ↔ G.IsRegularOfDegree 3 := by
  constructor
  · intro h v
    have hv := h v
    rw [← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
      G.card_neighborFinset_eq_degree] at hv
    exact Nat.cast_injective hv
  · intro h v
    rw [← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
      G.card_neighborFinset_eq_degree, h v]
    rfl

end Papers.arxiv_2112_01685
