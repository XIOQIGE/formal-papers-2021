module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vojtěch Dvořák, Harry Metrebian, "A new upper bound for the Ramsey number of fans",
arXiv:2109.07935 (v1), https://arxiv.org/abs/2109.07935 (DOI:
https://doi.org/10.1016/j.ejc.2022.103680). Original paper copyright (c) 2021-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and Section 5
thereof). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hall.MasterMap
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import TauCeti.Combinatorics.Hall.Deficiency

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Neighborhoods, Matchings, Hall's Deficiency Theorem, Lin–Li, and the Crucial Lemma

This module builds the matching, Hall-deficiency, and Gallai–Edmonds toolkit required for the
formalization of Dvořák and Metrebian, *A new upper bound for the Ramsey number of fans*
(`arXiv:2109.07935v1`):

1. **Neighborhood, Clique, Independent-Set, and Matching-to-Fan Assembly API**:
   complementary relative neighborhoods (`neighborsIn_compl_univ`,
   `card_neighborsIn_add_compl`), clique–independent-set intersection bound
   (`isClique_inter_isIndepSet_card_le_one`), clique and disjoint-union matching assembly
   (`isMatchOn_pair_clique`, `isMatchOn_union_disjoint`, `isMatchOn_truncate`,
   `isMatchOn_bipartite_maximal`), fan containment from neighborhood matchings
   (`cliqueUnion_two_isContained_of_isMatchOn`,
   `friendshipGraph_isContained_of_isMatchOn_neighborsIn`), and a complete multipartite
   complement-matching criterion (`complete_multipartite_matching`).
2. **Hall's Deficiency Theorem**: bipartite deficiency characterization via
   `Finset.hallDeficiency` (`hall_matching_deficiency_iff`,
   `hall_isMatchOn_deficiency_iff`) and matching conversion (`isMatchOn_of_bipartite_injOn`).
3. **Lin–Li Theorem $R(n K_2, F_n) \le 3n$**: proved via the Gallai–Edmonds structure and
   tightness theorems together with `complete_multipartite_matching`
   (`linLi_matching_or_friendship`, `card_neighborsIn_le_three_mul_of_not_friendshipGraph`).
4. **Crucial Lemma**: proved via Gallai–Edmonds decomposition and maximal complement matching on
   the largest part (`crucial_lemma`, `exists_monochromatic_clique_of_not_friendshipGraph`).

## Main declarations

- `Papers.arxiv_2109_07935.neighborsIn_compl_univ`,
  `Papers.arxiv_2109_07935.card_neighborsIn_add_compl`
- `Papers.arxiv_2109_07935.isClique_inter_isIndepSet_card_le_one`
- `Papers.arxiv_2109_07935.isMatchOn_pair_clique`,
  `Papers.arxiv_2109_07935.isMatchOn_union_disjoint`,
  `Papers.arxiv_2109_07935.isMatchOn_truncate`,
  `Papers.arxiv_2109_07935.isMatchOn_bipartite_maximal`
- `Papers.arxiv_2109_07935.cliqueUnion_two_isContained_of_isMatchOn`,
  `Papers.arxiv_2109_07935.friendshipGraph_isContained_of_isMatchOn_neighborsIn`
- `Papers.arxiv_2109_07935.complete_multipartite_matching`
- `Papers.arxiv_2109_07935.hall_matching_deficiency_iff`,
  `Papers.arxiv_2109_07935.isMatchOn_of_bipartite_injOn`,
  `Papers.arxiv_2109_07935.hall_isMatchOn_deficiency_iff`
- `Papers.arxiv_2109_07935.linLi_matching_or_friendship`,
  `Papers.arxiv_2109_07935.card_neighborsIn_le_three_mul_of_not_friendshipGraph`
- `Papers.arxiv_2109_07935.crucial_lemma`,
  `Papers.arxiv_2109_07935.exists_monochromatic_clique_of_not_friendshipGraph`

## Source correspondence

Corresponds to `septemberv1.tex` (`arXiv:2109.07935v1`):
- Section 2, Theorem 2.1 (`septemberv1.tex:137-139`):
  `Papers.arxiv_2109_07935.hall_matching_deficiency_iff`,
  `Papers.arxiv_2109_07935.isMatchOn_of_bipartite_injOn`,
  `Papers.arxiv_2109_07935.hall_isMatchOn_deficiency_iff`.
- Section 2, Lemma 2.2 (`septemberv1.tex:150-152`):
  `Papers.arxiv_2109_07935.crucial_lemma`,
  `Papers.arxiv_2109_07935.exists_monochromatic_clique_of_not_friendshipGraph`.
- Section 4.1, Lin–Li bound $R(n K_2, F_n) \le 3n$ (`septemberv1.tex:248`):
  `Papers.arxiv_2109_07935.linLi_matching_or_friendship`,
  `Papers.arxiv_2109_07935.card_neighborsIn_le_three_mul_of_not_friendshipGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

/-! ### 1. Neighborhoods, Cliques, and Matching Assembly -/

section NeighborhoodAndClique

variable {V : Type*}

/-- The relative neighborhood of `{v}` inside `Y` in the complement graph `Gᶜ` equals
`Y.erase v \ G.neighborsIn Y {v}`. -/
theorem neighborsIn_compl_univ [DecidableEq V] (G : SimpleGraph V) (Y : Finset V) (v : V) :
    (Gᶜ).neighborsIn Y {v} = Y.erase v \ G.neighborsIn Y {v} := by
  ext u
  simp only [mem_neighborsIn, mem_singleton, exists_eq_left, mem_sdiff, mem_erase, compl_adj]
  refine ⟨fun ⟨huY, hvu, hnot⟩ ↦ ⟨⟨hvu.symm, huY⟩, fun ⟨_, hadj⟩ ↦ hnot hadj⟩,
    fun ⟨⟨huv, huY⟩, hnot⟩ ↦ ⟨huY, huv.symm, fun hadj ↦ hnot ⟨huY, hadj⟩⟩⟩

/-- In a finite graph `G`, the numbers of `G`-neighbors and `Gᶜ`-neighbors of any vertex `v` sum
to `Fintype.card V - 1`. -/
theorem card_neighborsIn_add_compl [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborsIn Finset.univ {v}).card + (Gᶜ.neighborsIn Finset.univ {v}).card =
      Fintype.card V - 1 := by
  classical
  have hsub : G.neighborsIn Finset.univ {v} ⊆ Finset.univ.erase v := by
    intro u hu
    obtain ⟨_, x, hx, hxu⟩ := mem_neighborsIn.mp hu
    rw [mem_singleton.mp hx] at hxu
    exact mem_erase.mpr ⟨(G.ne_of_adj hxu).symm, mem_univ u⟩
  rw [neighborsIn_compl_univ, add_comm, card_sdiff_add_card_eq_card hsub,
    card_erase_of_mem (mem_univ v), card_univ]

/-- Any clique and independent set of `G` intersect in at most one vertex. -/
theorem isClique_inter_isIndepSet_card_le_one [DecidableEq V] {G : SimpleGraph V}
    {A S : Finset V} (hA : G.IsClique (A : Set V)) (hS : G.IsIndepSet (S : Set V)) :
    (A ∩ S).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hne
  rw [Finset.mem_inter] at hx hy
  exact hS hx.2 hy.2 hne (hA hx.1 hy.1 hne)

end NeighborhoodAndClique

section MatchAssembly

variable {V W : Type*}

private def addMatchEdge [DecidableEq V] (m : V → Option V) (u v : V) : V → Option V :=
  fun x ↦ if x = u then some v else if x = v then some u else m x

private lemma isMatchOn_addMatchEdge [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : H.IsMatchOn S m) {u v : V} (huS : u ∈ S) (hvS : v ∈ S)
    (hadj : H.Adj u v) (hu : m u = none) (hv : m v = none) :
    H.IsMatchOn S (addMatchEdge m u v) := by
  have hm_prop := (isMatchOn_def H S m).mp hm
  have hne := H.ne_of_adj hadj
  rw [isMatchOn_def]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [addMatchEdge] at hxy
    split_ifs at hxy with h1 h2
    · cases hxy; exact ⟨h1 ▸ huS, hvS, h1 ▸ hadj⟩
    · cases hxy; exact ⟨h2 ▸ hvS, huS, h2 ▸ hadj.symm⟩
    · exact hm_prop.1 x y hxy
  · simp only [addMatchEdge] at hxy ⊢
    split_ifs at hxy with h1 h2
    · cases hxy; simp [hne.symm, h1]
    · cases hxy; simp [h2]
    · have hyu : y ≠ u := fun h ↦ by
        have hmy := hm_prop.2 x y hxy
        rw [h, hu] at hmy
        cases hmy
      have hyv : y ≠ v := fun h ↦ by
        have hmy := hm_prop.2 x y hxy
        rw [h, hv] at hmy
        cases hmy
      simp [hyu, hyv, hm_prop.2 x y hxy]

private lemma matchedOn_addMatchEdge [DecidableEq V] {S : Finset V} {m : V → Option V}
    {u v : V} (huS : u ∈ S) (hvS : v ∈ S) (hne : u ≠ v) (hu : m u = none) (hv : m v = none) :
    matchedOn S (addMatchEdge m u v) = matchedOn S m + 2 := by
  have hset : S.filter (fun x ↦ (addMatchEdge m u v x).isSome) =
      insert u (insert v (S.filter fun x ↦ (m x).isSome)) := by
    ext x
    simp only [mem_filter, mem_insert]
    by_cases hxu : x = u
    · subst hxu; simp [addMatchEdge, huS]
    · by_cases hxv : x = v
      · subst hxv; simp [addMatchEdge, hvS, hne.symm]
      · simp [addMatchEdge, hxu, hxv]
  rw [matchedOn_def, matchedOn_def, hset, card_insert_of_notMem (by simp [hne, hu]),
    card_insert_of_notMem (by simp [hv])]

private def delMatchEdge [DecidableEq V] (m : V → Option V) (u v : V) : V → Option V :=
  fun x ↦ if x = u ∨ x = v then none else m x

private lemma isMatchOn_delMatchEdge [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : H.IsMatchOn S m) {u v : V} (huv : m u = some v) :
    H.IsMatchOn S (delMatchEdge m u v) ∧
      matchedOn S (delMatchEdge m u v) + 2 = matchedOn S m := by
  have hm_prop := (isMatchOn_def H S m).mp hm
  have hvu := hm_prop.2 u v huv
  have huS := (hm_prop.1 u v huv).1
  have hvS := (hm_prop.1 u v huv).2.1
  have hne := H.ne_of_adj (hm_prop.1 u v huv).2.2
  have hm' : H.IsMatchOn S (delMatchEdge m u v) := by
    rw [isMatchOn_def]
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases h : x = u ∨ x = v
      · simp only [delMatchEdge, h, ↓reduceIte] at hxy; cases hxy
      · simp only [delMatchEdge, h, ↓reduceIte] at hxy; exact hm_prop.1 x y hxy
    · by_cases h : x = u ∨ x = v
      · simp only [delMatchEdge, h, ↓reduceIte] at hxy; cases hxy
      · simp only [delMatchEdge, h, ↓reduceIte] at hxy ⊢
        push Not at h
        have hyu : y ≠ u := fun hy ↦ h.2 (Option.some.inj ((hm_prop.2 x y hxy).symm.trans
          (hy ▸ huv)))
        have hyv : y ≠ v := fun hy ↦ h.1 (Option.some.inj ((hm_prop.2 x y hxy).symm.trans
          (hy ▸ hvu)))
        simp [hyu, hyv, hm_prop.2 x y hxy]
  refine ⟨hm', ?_⟩
  have hset : S.filter (fun x ↦ (m x).isSome) =
      insert u (insert v (S.filter fun x ↦ (delMatchEdge m u v x).isSome)) := by
    ext x
    simp only [mem_filter, mem_insert]
    by_cases hxu : x = u
    · subst hxu; simp [huS, huv]
    · by_cases hxv : x = v
      · subst hxv; simp [hvS, hvu, hne.symm]
      · simp [delMatchEdge, hxu, hxv]
  have hv_not : v ∉ S.filter fun x ↦ (delMatchEdge m u v x).isSome := fun hv ↦ by
    have h := (mem_filter.mp hv).2
    simp [delMatchEdge] at h
  have hu_not : u ∉ insert v (S.filter fun x ↦ (delMatchEdge m u v x).isSome) := fun hu ↦ by
    rcases mem_insert.mp hu with rfl | hu'
    · exact hne rfl
    · have h := (mem_filter.mp hu').2
      simp [delMatchEdge] at h
  rw [matchedOn_def, matchedOn_def, hset, card_insert_of_notMem hu_not,
    card_insert_of_notMem hv_not]

private lemma isMatchOn_filter_isSome {H : SimpleGraph V} {P : Finset V}
    {M : V → Option V} (hM : H.IsMatchOn P M) :
    H.IsMatchOn (P.filter fun x ↦ (M x).isSome) M ∧
      matchedOn (P.filter fun x ↦ (M x).isSome) M = matchedOn P M := by
  classical
  have hprop := (isMatchOn_def H P M).mp hM
  have hMf : H.IsMatchOn (P.filter fun x ↦ (M x).isSome) M := by
    rw [isMatchOn_def]
    refine ⟨fun x y hxy ↦ ?_, hprop.2⟩
    have hxy' := hprop.1 x y hxy
    exact ⟨mem_filter.mpr ⟨hxy'.1, by simp [hxy]⟩,
      mem_filter.mpr ⟨hxy'.2.1, by simp [hprop.2 x y hxy]⟩, hxy'.2.2⟩
  exact ⟨hMf, matchedOn_eq_of_isMatchOn hMf (filter_subset _ P)⟩

/-- Any clique `S` of `H` admits a matching on `S` covering `2 * (S.card / 2)` vertices. -/
theorem isMatchOn_pair_clique {H : SimpleGraph V} {S : Finset V} (hS : H.IsClique (S : Set V)) :
    ∃ M : V → Option V, H.IsMatchOn S M ∧ matchedOn S M = 2 * (S.card / 2) := by
  classical
  have haux : ∀ n (T : Finset V), T.card = n → H.IsClique (T : Set V) →
      ∃ M : V → Option V, H.IsMatchOn T M ∧ matchedOn T M = 2 * (T.card / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTc hTcq
      by_cases hle : T.card ≤ 1
      · refine ⟨fun _ ↦ none, H.isMatchOn_none T, ?_⟩
        rw [matchedOn_none, show T.card / 2 = 0 by omega]
      · have hgt : 1 < T.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
        let T' := (T.erase u).erase v
        have hT'sub : T' ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
        have hv' : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 := card_erase_add_one hv'
          have h2 := card_erase_add_one hu
          dsimp only [T']
          omega
        have hlt : T'.card < n := by omega
        obtain ⟨M', hM', hM'c⟩ := ih T'.card hlt T' rfl (hTcq.subset hT'sub)
        have hM'u : M' u = none := isMatchOn_none_of_notMem hM' (by simp [T'])
        have hM'v : M' v = none := isMatchOn_none_of_notMem hM' (by simp [T'])
        refine ⟨addMatchEdge M' u v,
          isMatchOn_addMatchEdge (isMatchOn_mono hM' hT'sub) hu hv (hTcq hu hv huv) hM'u hM'v,
          ?_⟩
        rw [matchedOn_addMatchEdge hu hv huv hM'u hM'v,
          ← matchedOn_eq_of_isMatchOn hM' hT'sub, hM'c]
        omega
  exact haux S.card S rfl hS

/-- Disjoint matchings on `S₁` and `S₂` combine into a matching on `S₁ ∪ S₂` whose matched count
is the sum of the two matched counts. -/
theorem isMatchOn_union_disjoint [DecidableEq V] {H : SimpleGraph V} {S₁ S₂ : Finset V}
    {M₁ M₂ : V → Option V} (hdisj : Disjoint S₁ S₂) (hM₁ : H.IsMatchOn S₁ M₁)
    (hM₂ : H.IsMatchOn S₂ M₂) :
    ∃ M : V → Option V, H.IsMatchOn (S₁ ∪ S₂) M ∧
      matchedOn (S₁ ∪ S₂) M = matchedOn S₁ M₁ + matchedOn S₂ M₂ := by
  have hm₁ := (isMatchOn_def H S₁ M₁).mp hM₁
  have hm₂ := (isMatchOn_def H S₂ M₂).mp hM₂
  let M : V → Option V := fun x ↦ if x ∈ S₁ then M₁ x else M₂ x
  have hM : H.IsMatchOn (S₁ ∪ S₂) M := by
    rw [isMatchOn_def]
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp only [M] at huv
      split_ifs at huv with hu
      · have h := hm₁.1 u v huv
        exact ⟨mem_union_left S₂ h.1, mem_union_left S₂ h.2.1, h.2.2⟩
      · have h := hm₂.1 u v huv
        exact ⟨mem_union_right S₁ h.1, mem_union_right S₁ h.2.1, h.2.2⟩
    · dsimp only [M] at huv ⊢
      split_ifs at huv with hu
      · have hv : v ∈ S₁ := (hm₁.1 u v huv).2.1
        simp [hv, hm₁.2 u v huv]
      · have hv : v ∈ S₂ := (hm₂.1 u v huv).2.1
        have hv1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
        simp [hv1, hm₂.2 u v huv]
  refine ⟨M, hM, ?_⟩
  have hfilt : (S₁ ∪ S₂).filter (fun x ↦ (M x).isSome) =
      S₁.filter (fun x ↦ (M₁ x).isSome) ∪ S₂.filter (fun x ↦ (M₂ x).isSome) := by
    ext x
    simp only [mem_filter, mem_union, M]
    by_cases hx1 : x ∈ S₁
    · have hx2 : x ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
      simp [hx1, hx2]
    · simp [hx1]
  rw [matchedOn_def, matchedOn_def, matchedOn_def, hfilt,
    card_union_of_disjoint (disjoint_filter_filter hdisj)]

/-- Any matching on `S` covering at least `2 * k` vertices can be truncated to a matching on `S`
covering exactly `2 * k` vertices. -/
theorem isMatchOn_truncate {H : SimpleGraph V} {S : Finset V} {M : V → Option V} {k : ℕ}
    (hM : H.IsMatchOn S M) (hk : 2 * k ≤ matchedOn S M) :
    ∃ M' : V → Option V, H.IsMatchOn S M' ∧ matchedOn S M' = 2 * k := by
  classical
  obtain ⟨r, hr⟩ := even_matchedOn hM
  have haux : ∀ d (M : V → Option V), H.IsMatchOn S M → matchedOn S M = 2 * k + 2 * d →
      ∃ M' : V → Option V, H.IsMatchOn S M' ∧ matchedOn S M' = 2 * k := by
    intro d
    induction d with
    | zero =>
      intro M hM hMc
      exact ⟨M, hM, by omega⟩
    | succ d ih =>
      intro M hM hMc
      have hpos : 0 < matchedOn S M := by omega
      rw [matchedOn_def] at hpos
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      obtain ⟨_, hmu⟩ := mem_filter.mp hu
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
      obtain ⟨hM', hMc'⟩ := isMatchOn_delMatchEdge hM huv
      exact ih (delMatchEdge M u v) hM' (by omega)
  exact haux (r - k) M hM (by omega)

/-- Any bipartite graph between disjoint sets `X` and `Y` admits a maximal bipartite matching `M`
whose matched edges all cross between `X` and `Y` and whose unmatched vertices in `X` have no
`H`-edges to its unmatched vertices in `Y`. -/
theorem isMatchOn_bipartite_maximal [DecidableEq V] (H : SimpleGraph V) {X Y : Finset V}
    (hdisj : Disjoint X Y) :
    ∃ M : V → Option V, H.IsMatchOn (X ∪ Y) M ∧
      (∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      (∀ x ∈ X.filter fun x ↦ M x = none,
        ∀ y ∈ Y.filter fun y ↦ M y = none, ¬ H.Adj x y) := by
  classical
  induction X using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ none, H.isMatchOn_none _, fun _ _ h ↦ ?_, fun x hx ↦ ?_⟩
    · cases h
    · simp at hx
  | @insert x₀ X' hx₀ ih =>
    have hdisj' : Disjoint X' Y := hdisj.mono_left (subset_insert x₀ X')
    have hx₀Y : x₀ ∉ Y := Finset.disjoint_left.mp hdisj (mem_insert_self x₀ X')
    obtain ⟨M', hM', hcross', hmax'⟩ := ih hdisj'
    have hsub : X' ∪ Y ⊆ insert x₀ X' ∪ Y := union_subset_union_left (subset_insert x₀ X')
    have hM'x₀ : M' x₀ = none := isMatchOn_none_of_notMem hM' (by simp [hx₀, hx₀Y])
    by_cases hex : ∃ y₀ ∈ Y, M' y₀ = none ∧ H.Adj x₀ y₀
    · obtain ⟨y₀, hy₀Y, hM'y₀, hadj⟩ := hex
      let M := addMatchEdge M' x₀ y₀
      have hM : H.IsMatchOn (insert x₀ X' ∪ Y) M :=
        isMatchOn_addMatchEdge (isMatchOn_mono hM' hsub)
          (mem_union_left Y (mem_insert_self x₀ X')) (mem_union_right _ hy₀Y) hadj hM'x₀ hM'y₀
      refine ⟨M, hM, fun u v huv ↦ ?_, fun x hx y hy ↦ ?_⟩
      · simp only [M, addMatchEdge] at huv
        split_ifs at huv with h1 h2
        · cases huv; exact Or.inl ⟨h1 ▸ mem_insert_self x₀ X', hy₀Y⟩
        · cases huv; exact Or.inr ⟨h2 ▸ hy₀Y, mem_insert_self x₀ X'⟩
        · rcases hcross' u v huv with ⟨huX', hvY⟩ | ⟨huY, hvX'⟩
          · exact Or.inl ⟨mem_insert_of_mem huX', hvY⟩
          · exact Or.inr ⟨huY, mem_insert_of_mem hvX'⟩
      · obtain ⟨hxX, hMx⟩ := mem_filter.mp hx
        obtain ⟨hyY, hMy⟩ := mem_filter.mp hy
        have hxx₀ : x ≠ x₀ := by
          rintro rfl
          simp [M, addMatchEdge] at hMx
        have hxy₀ : x ≠ y₀ := by
          rintro rfl
          have hx' : x ∈ X' := (mem_insert.mp hxX).resolve_left hxx₀
          exact Finset.disjoint_left.mp hdisj' hx' hy₀Y
        have hyx₀ : y ≠ x₀ := fun h ↦ hx₀Y (h ▸ hyY)
        have hyy₀ : y ≠ y₀ := by
          rintro rfl
          simp [M, addMatchEdge, hyx₀] at hMy
        have hM'x : M' x = none := by
          simpa [M, addMatchEdge, hxx₀, hxy₀] using hMx
        have hM'y : M' y = none := by
          simpa [M, addMatchEdge, hyx₀, hyy₀] using hMy
        exact hmax' x (mem_filter.mpr ⟨(mem_insert.mp hxX).resolve_left hxx₀, hM'x⟩)
          y (mem_filter.mpr ⟨hyY, hM'y⟩)
    · push Not at hex
      refine ⟨M', isMatchOn_mono hM' hsub, fun u v huv ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rcases hcross' u v huv with ⟨huX', hvY⟩ | ⟨huY, hvX'⟩
        · exact Or.inl ⟨mem_insert_of_mem huX', hvY⟩
        · exact Or.inr ⟨huY, mem_insert_of_mem hvX'⟩
      · obtain ⟨hxX, hMx⟩ := mem_filter.mp hx
        obtain ⟨hyY, hMy⟩ := mem_filter.mp hy
        rcases mem_insert.mp hxX with rfl | hxX'
        · exact hex y hyY hMy
        · exact hmax' x (mem_filter.mpr ⟨hxX', hMx⟩) y (mem_filter.mpr ⟨hyY, hMy⟩)

/-- Any matching `M` of `G` on `S` covering at least `2 * l` vertices yields an induced copy of
`l K_2` inside `G.induce (S : Set V)`. -/
theorem cliqueUnion_two_isContained_of_isMatchOn {G : SimpleGraph V} {S : Finset V}
    {M : V → Option V} {l : ℕ} (hM : G.IsMatchOn S M) (hl : 2 * l ≤ matchedOn S M) :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (S : Set V) := by
  classical
  induction l generalizing S M with
  | zero => exact cliqueUnion_two_isContained_zero _
  | succ l ih =>
    have hpos : 0 < matchedOn S M := by omega
    rw [matchedOn_def] at hpos
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    obtain ⟨huS, hmu⟩ := mem_filter.mp hu
    obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
    have hM_prop := (isMatchOn_def G S M).mp hM
    have hvS := (hM_prop.1 u v huv).2.1
    have hadj := (hM_prop.1 u v huv).2.2
    have hne := G.ne_of_adj hadj
    obtain ⟨hM1, hMc1⟩ := isMatchOn_delMatchEdge hM huv
    let M1 := delMatchEdge M u v
    let S' := (S.erase u).erase v
    have hS'sub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hM1' : G.IsMatchOn S' M1 := by
      rw [isMatchOn_def]
      refine ⟨fun x y hxy ↦ ?_, ((isMatchOn_def G S M1).mp hM1).2⟩
      have hxy1 := ((isMatchOn_def G S M1).mp hM1).1 x y hxy
      have hxu : x ≠ u := fun hx ↦ by simp [M1, delMatchEdge, hx] at hxy
      have hxv : x ≠ v := fun hx ↦ by simp [M1, delMatchEdge, hx] at hxy
      have hyu : y ≠ u := fun hy ↦ by
        have hmy := ((isMatchOn_def G S M1).mp hM1).2 x y hxy
        simp [M1, delMatchEdge, hy] at hmy
      have hyv : y ≠ v := fun hy ↦ by
        have hmy := ((isMatchOn_def G S M1).mp hM1).2 x y hxy
        simp [M1, delMatchEdge, hy] at hmy
      exact ⟨mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxy1.1⟩⟩,
        mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, hxy1.2.1⟩⟩, hxy1.2.2⟩
    have hMc' : matchedOn S' M1 = matchedOn S M1 := matchedOn_eq_of_isMatchOn hM1' hS'sub
    change matchedOn S M1 + 2 = matchedOn S M at hMc1
    have ih_res := ih hM1' (by omega)
    have hpair : cliqueUnion (fun _ : Fin 1 ↦ 2) ⊑ G.induce ({u, v} : Set V) :=
      cliqueUnion_two_isContained_one_iff.mpr ⟨⟨u, by simp⟩, ⟨v, by simp⟩, hadj⟩
    have hdisj : Disjoint (S' : Set V) ({u, v} : Set V) := by
      rw [Set.disjoint_left]
      intro x hx hxuv
      simp only [mem_coe, S', mem_erase] at hx
      rcases hxuv with rfl | rfl
      · exact hx.2.1 rfl
      · exact hx.1 rfl
    have hunion := cliqueUnion_two_isContained_induce_union hdisj ih_res hpair
    refine cliqueUnion_two_isContained_induce_mono (fun x hx ↦ ?_) hunion
    rcases hx with hx | hx
    · exact hS'sub hx
    · rcases hx with rfl | rfl <;> assumption

/-- A matching `M` of `G` supported on a subset `S` of `v`'s neighbors with at least `2 * l`
matched vertices yields a copy of the friendship graph `F_l` in `G`. -/
theorem friendshipGraph_isContained_of_isMatchOn_neighborsIn [Fintype V] {G : SimpleGraph V}
    {v : V} {S : Finset V} {M : V → Option V} {l : ℕ}
    (hS : S ⊆ G.neighborsIn Finset.univ {v}) (hM : G.IsMatchOn S M)
    (hl : 2 * l ≤ matchedOn S M) :
    friendshipGraph l ⊑ G := by
  refine friendshipGraph_isContained_iff.mpr ⟨v, ?_⟩
  have hsub : (S : Set V) ⊆ G.neighborSet v := fun u hu ↦ by
    obtain ⟨_, x, hx, hxu⟩ := mem_neighborsIn.mp (hS hu)
    rwa [mem_singleton.mp hx] at hxu
  exact cliqueUnion_two_isContained_induce_mono hsub
    (cliqueUnion_two_isContained_of_isMatchOn hM hl)

private lemma exists_injOn_of_card_le {A B : Finset W} (hAB : A.card ≤ B.card) :
    ∃ f : W → W, Set.InjOn f A ∧ ∀ x ∈ A, f x ∈ B := by
  classical
  let eA : A ≃ Fin A.card := A.equivFin
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let f : W → W := fun x ↦ if hx : x ∈ A then (eB (Fin.castLE hAB (eA ⟨x, hx⟩))).1 else x
  refine ⟨f, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [f] at hxy
    split_ifs at hxy with hx' hy'
    · have hEq := eB.injective (Subtype.ext hxy)
      have hEq' : eA ⟨x, hx'⟩ = eA ⟨y, hy'⟩ := Fin.castLE_injective hAB hEq
      exact congrArg Subtype.val (eA.injective hEq')
    · exact False.elim (hy' hy)
    · exact False.elim (hx' hx)
    · exact False.elim (hx' hx)
  · dsimp only [f]
    split_ifs
    exact (eB (Fin.castLE hAB (eA ⟨x, hx⟩))).2

private lemma isMatchOn_of_bipartite_injOn_aux [DecidableEq W] {H : SimpleGraph W}
    {X Y X₀ : Finset W} {f : W → W} (hdisj : Disjoint X Y) (hX₀ : X₀ ⊆ X)
    (hinj : Set.InjOn f X₀) (hf : ∀ x ∈ X₀, f x ∈ Y ∧ H.Adj x (f x)) :
    ∃ M : W → Option W, H.IsMatchOn (X ∪ Y) M ∧ matchedOn (X ∪ Y) M = 2 * X₀.card ∧
      (X ∪ Y).filter (fun v ↦ (M v).isSome) = X₀ ∪ X₀.image f ∧
      (∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := by
  induction X₀ using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ none, H.isMatchOn_none _, by simp, by simp, fun _ _ h ↦ ?_⟩
    cases h
  | @insert x₀ X₀' hx₀ ih =>
    have hX₀' : X₀' ⊆ X := (subset_insert x₀ X₀').trans hX₀
    have hinj' : Set.InjOn f X₀' := hinj.mono (subset_insert x₀ X₀')
    have hf' : ∀ x ∈ X₀', f x ∈ Y ∧ H.Adj x (f x) := fun x hx ↦ hf x (mem_insert_of_mem hx)
    obtain ⟨M', hM', hMc', hfilt', hcross'⟩ := ih hX₀' hinj' hf'
    have hx₀_prop := hf x₀ (mem_insert_self x₀ X₀')
    have hx₀X : x₀ ∈ X := hX₀ (mem_insert_self x₀ X₀')
    have hx₀Y : x₀ ∉ Y := Finset.disjoint_left.mp hdisj hx₀X
    have hy₀X : f x₀ ∉ X := Finset.disjoint_right.mp hdisj hx₀_prop.1
    have hM'x₀ : M' x₀ = none := by
      by_contra hne
      have hx₀_filt : x₀ ∈ (X ∪ Y).filter (fun v ↦ (M' v).isSome) :=
        mem_filter.mpr ⟨mem_union_left Y hx₀X, Option.isSome_iff_ne_none.mpr hne⟩
      rw [hfilt', mem_union, mem_image] at hx₀_filt
      rcases hx₀_filt with hx₀' | ⟨z, hz, hzx₀⟩
      · exact hx₀ hx₀'
      · exact hx₀Y (hzx₀ ▸ (hf' z hz).1)
    have hM'y₀ : M' (f x₀) = none := by
      by_contra hne
      have hy₀_filt : f x₀ ∈ (X ∪ Y).filter (fun v ↦ (M' v).isSome) :=
        mem_filter.mpr ⟨mem_union_right X hx₀_prop.1, Option.isSome_iff_ne_none.mpr hne⟩
      rw [hfilt', mem_union, mem_image] at hy₀_filt
      rcases hy₀_filt with hy₀' | ⟨z, hz, hzy₀⟩
      · exact hy₀X (hX₀' hy₀')
      · exact hx₀ (hinj (mem_insert_of_mem hz) (mem_insert_self x₀ X₀') hzy₀ ▸ hz)
    have hne : x₀ ≠ f x₀ := H.ne_of_adj hx₀_prop.2
    let M := addMatchEdge M' x₀ (f x₀)
    refine ⟨M, isMatchOn_addMatchEdge hM' (mem_union_left Y hx₀X)
      (mem_union_right X hx₀_prop.1) hx₀_prop.2 hM'x₀ hM'y₀, ?_, ?_, ?_⟩
    · rw [matchedOn_addMatchEdge (mem_union_left Y hx₀X) (mem_union_right X hx₀_prop.1)
        hne hM'x₀ hM'y₀, hMc', card_insert_of_notMem hx₀]
      omega
    · have hfilt : (X ∪ Y).filter (fun v ↦ (M v).isSome) =
          insert x₀ (insert (f x₀) ((X ∪ Y).filter fun v ↦ (M' v).isSome)) := by
        ext v
        simp only [mem_filter, mem_insert, M, addMatchEdge]
        by_cases hv1 : v = x₀
        · subst hv1; simp [hx₀X]
        · by_cases hv2 : v = f x₀
          · subst hv2; simp [hx₀_prop.1, hne.symm]
          · simp [hv1, hv2]
      rw [hfilt, hfilt', image_insert]
      ext v
      simp only [mem_insert, mem_union]
      tauto
    · intro u v huv
      simp only [M, addMatchEdge] at huv
      split_ifs at huv with h1 h2
      · cases huv; exact Or.inl ⟨h1 ▸ hx₀X, hx₀_prop.1⟩
      · cases huv; exact Or.inr ⟨h2 ▸ hx₀_prop.1, hx₀X⟩
      · exact hcross' u v huv

private lemma complete_multipartite_matching_balanced [DecidableEq W] {H : SimpleGraph W} :
    ∀ k (Parts : Finset (Finset W)), (Parts.biUnion id).card = k →
      (Parts : Set (Finset W)).PairwiseDisjoint id →
      (∀ P₁ ∈ Parts, ∀ P₂ ∈ Parts, P₁ ≠ P₂ → ∀ u ∈ P₁, ∀ v ∈ P₂, Hᶜ.Adj u v) →
      (∀ P ∈ Parts, 2 * P.card ≤ (Parts.biUnion id).card) →
      ∃ M : W → Option W, Hᶜ.IsMatchOn (Parts.biUnion id) M ∧
        matchedOn (Parts.biUnion id) M = 2 * ((Parts.biUnion id).card / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Parts hk hdisj hadj hbal
    set U := Parts.biUnion id
    by_cases hU1 : U.card ≤ 1
    · refine ⟨fun _ ↦ none, Hᶜ.isMatchOn_none U, ?_⟩
      rw [matchedOn_none, show U.card / 2 = 0 by omega]
    · have hU2 : 2 ≤ U.card := by omega
      let PParts := Parts.filter Finset.Nonempty
      have hPParts_ne : PParts.Nonempty := by
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < U.card)
        obtain ⟨P, hP, hwP⟩ := mem_biUnion.mp hw
        exact ⟨P, mem_filter.mpr ⟨hP, ⟨w, hwP⟩⟩⟩
      obtain ⟨P₁, hP₁f, hP₁max⟩ := Finset.exists_max_image PParts Finset.card hPParts_ne
      have hP₁ : P₁ ∈ Parts := (mem_filter.mp hP₁f).1
      have hP₁ne : P₁.Nonempty := (mem_filter.mp hP₁f).2
      have hU_gt_P₁ : P₁.card < U.card := by
        have := hbal P₁ hP₁
        omega
      have hRem_ne : (PParts.erase P₁).Nonempty := by
        by_contra hno
        rw [not_nonempty_iff_eq_empty] at hno
        have hUeq : U ⊆ P₁ := by
          intro x hx
          obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hx
          have hPf : P ∈ PParts := mem_filter.mpr ⟨hP, ⟨x, hxP⟩⟩
          by_cases hPP₁ : P = P₁
          · exact hPP₁ ▸ hxP
          · exact False.elim (notMem_empty P (hno ▸ mem_erase.mpr ⟨hPP₁, hPf⟩))
        have := card_le_card hUeq
        omega
      obtain ⟨P₂, hP₂f, hP₂max⟩ := Finset.exists_max_image (PParts.erase P₁) Finset.card hRem_ne
      have hP₂ne₁ : P₂ ≠ P₁ := (mem_erase.mp hP₂f).1
      have hP₂ : P₂ ∈ Parts := (mem_filter.mp (mem_erase.mp hP₂f).2).1
      have hP₂ne : P₂.Nonempty := (mem_filter.mp (mem_erase.mp hP₂f).2).2
      obtain ⟨u, hu⟩ := hP₁ne
      obtain ⟨v, hv⟩ := hP₂ne
      have hdisj₁₂ : Disjoint P₁ P₂ := hdisj hP₁ hP₂ hP₂ne₁.symm
      have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj₁₂ hu (h ▸ hv)
      have huU : u ∈ U := mem_biUnion.mpr ⟨P₁, hP₁, hu⟩
      have hvU : v ∈ U := mem_biUnion.mpr ⟨P₂, hP₂, hv⟩
      have hadj_uv : Hᶜ.Adj u v := hadj P₁ hP₁ P₂ hP₂ hP₂ne₁.symm u hu v hv
      let U' := (U.erase u).erase v
      have hU'_card : U'.card + 2 = U.card := by
        have h1 := card_erase_add_one (mem_erase.mpr ⟨huv_ne.symm, hvU⟩)
        have h2 := card_erase_add_one huU
        dsimp only [U']
        omega
      by_cases hU'1 : U'.card ≤ 1
      · refine ⟨addMatchEdge (fun _ ↦ none) u v,
          isMatchOn_addMatchEdge (Hᶜ.isMatchOn_none U) huU hvU hadj_uv rfl rfl, ?_⟩
        rw [matchedOn_addMatchEdge huU hvU huv_ne rfl rfl, matchedOn_none]
        omega
      · have hU'2 : 2 ≤ U'.card := by omega
        have hU4 : 4 ≤ U.card := by omega
        let Parts' := (Parts.image fun P ↦ (P.erase u).erase v).filter Finset.Nonempty
        have hParts'_biUnion : Parts'.biUnion id = U' := by
          ext x
          simp only [Parts', mem_biUnion, id_eq, mem_filter, mem_image, U', mem_erase]
          constructor
          · rintro ⟨Q, ⟨⟨P, hP, rfl⟩, _⟩, hxQ⟩
            simp only [mem_erase] at hxQ
            exact ⟨hxQ.1, hxQ.2.1, mem_biUnion.mpr ⟨P, hP, hxQ.2.2⟩⟩
          · rintro ⟨hxv, hxu, hxU⟩
            obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hxU
            have hxQ : x ∈ (P.erase u).erase v := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxP⟩⟩
            exact ⟨(P.erase u).erase v, ⟨⟨P, hP, rfl⟩, ⟨x, hxQ⟩⟩, hxQ⟩
        have hanc : ∀ Q ∈ Parts', ∃ P ∈ Parts, Q = (P.erase u).erase v ∧
            ∀ P' ∈ Parts, Q ⊆ P' → P' = P := by
          intro Q hQ
          obtain ⟨hQimg, ⟨w, hw⟩⟩ := mem_filter.mp hQ
          obtain ⟨P, hP, hPQ⟩ := mem_image.mp hQimg
          subst hPQ
          have hwP : w ∈ P := erase_subset _ _ (erase_subset _ _ hw)
          refine ⟨P, hP, rfl, fun P' hP' hsub ↦ ?_⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hP' hP hne) (hsub hw) hwP
        have hdisj' : (Parts' : Set (Finset W)).PairwiseDisjoint id := by
          intro Q₁ hQ₁ Q₂ hQ₂ hne
          obtain ⟨P₁', hP₁', rfl, _⟩ := hanc Q₁ hQ₁
          obtain ⟨P₂', hP₂', rfl, _⟩ := hanc Q₂ hQ₂
          have hPne : P₁' ≠ P₂' := by
            rintro rfl
            exact hne rfl
          exact (hdisj hP₁' hP₂' hPne).mono
            ((erase_subset _ _).trans (erase_subset _ _))
            ((erase_subset _ _).trans (erase_subset _ _))
        have hadj' : ∀ Q₁ ∈ Parts', ∀ Q₂ ∈ Parts', Q₁ ≠ Q₂ →
            ∀ x ∈ Q₁, ∀ y ∈ Q₂, Hᶜ.Adj x y := by
          intro Q₁ hQ₁ Q₂ hQ₂ hne x hx y hy
          obtain ⟨P₁', hP₁', rfl, _⟩ := hanc Q₁ hQ₁
          obtain ⟨P₂', hP₂', rfl, _⟩ := hanc Q₂ hQ₂
          have hPne : P₁' ≠ P₂' := by
            rintro rfl
            exact hne rfl
          exact hadj P₁' hP₁' P₂' hP₂' hPne x
            (erase_subset _ _ (erase_subset _ _ hx)) y
            (erase_subset _ _ (erase_subset _ _ hy))
        have hbal' : ∀ Q ∈ Parts', 2 * Q.card ≤ (Parts'.biUnion id).card := by
          intro Q hQ
          rw [hParts'_biUnion]
          obtain ⟨P, hP, rfl, _⟩ := hanc Q hQ
          by_cases hPP₁ : P = P₁
          · subst hPP₁
            have huP : u ∈ P := hu
            have hle : ((P.erase u).erase v).card ≤ P.card - 1 := by
              calc ((P.erase u).erase v).card ≤ (P.erase u).card := card_erase_le
                _ = P.card - 1 := card_erase_of_mem huP
            have := hbal P hP
            omega
          · by_cases hPP₂ : P = P₂
            · subst hPP₂
              have hsub : (P.erase u).erase v ⊆ P.erase v := fun x hx ↦
                mem_erase.mpr ⟨(mem_erase.mp hx).1, erase_subset _ _ (mem_erase.mp hx).2⟩
              have hle : ((P.erase u).erase v).card ≤ P.card - 1 := by
                calc ((P.erase u).erase v).card ≤ (P.erase v).card := card_le_card hsub
                  _ = P.card - 1 := card_erase_of_mem hv
              have := hbal P hP
              omega
            · have hleQ : ((P.erase u).erase v).card ≤ P.card :=
                (card_erase_le).trans card_erase_le
              by_cases hP_le1 : P.card ≤ 1
              · omega
              · have hPf : P ∈ PParts := mem_filter.mpr ⟨hP, card_pos.mp (by omega)⟩
                have hP_le_P₂ : P.card ≤ P₂.card := hP₂max P (mem_erase.mpr ⟨hPP₁, hPf⟩)
                have hP₂_le_P₁ : P₂.card ≤ P₁.card := hP₁max P₂ (mem_erase.mp hP₂f).2
                have hsub3 : P₁ ∪ P₂ ∪ P ⊆ U :=
                  union_subset (union_subset (subset_biUnion_of_mem id hP₁)
                    (subset_biUnion_of_mem id hP₂)) (subset_biUnion_of_mem id hP)
                have hdisj_12_P : Disjoint (P₁ ∪ P₂) P :=
                  disjoint_union_left.mpr ⟨hdisj hP₁ hP (Ne.symm hPP₁),
                    hdisj hP₂ hP (Ne.symm hPP₂)⟩
                have hsum_le : P₁.card + P₂.card + P.card ≤ U.card := by
                  rw [← card_union_of_disjoint hdisj₁₂, ← card_union_of_disjoint hdisj_12_P]
                  exact card_le_card hsub3
                omega
        have hlt : (Parts'.biUnion id).card < k := by
          rw [hParts'_biUnion]
          omega
        obtain ⟨M', hM', hM'c⟩ := ih (Parts'.biUnion id).card hlt Parts' rfl hdisj' hadj' hbal'
        rw [hParts'_biUnion] at hM' hM'c
        have hU'sub : U' ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
        have hM'u : M' u = none := isMatchOn_none_of_notMem hM' (by simp [U'])
        have hM'v : M' v = none := isMatchOn_none_of_notMem hM' (by simp [U'])
        refine ⟨addMatchEdge M' u v,
          isMatchOn_addMatchEdge (isMatchOn_mono hM' hU'sub) huU hvU hadj_uv hM'u hM'v, ?_⟩
        rw [matchedOn_addMatchEdge huU hvU huv_ne hM'u hM'v,
          ← matchedOn_eq_of_isMatchOn hM' hU'sub, hM'c]
        omega

/-- Complement-matching criterion on a multipartite partition: if `Parts` partitions `U` into
pairwise disjoint parts with no `H`-edges between distinct parts, `2 * n ≤ U.card`, and
`n ≤ U.card - P.card` for every `P ∈ Parts`, then `Hᶜ` has a matching on `U` covering at least
`2 * n` vertices. -/
theorem complete_multipartite_matching [DecidableEq W] {H : SimpleGraph W}
    {Parts : Finset (Finset W)} {U : Finset W} {n : ℕ}
    (hdisj : (Parts : Set (Finset W)).PairwiseDisjoint id)
    (hU : U = Parts.biUnion id)
    (hadj : ∀ P₁ ∈ Parts, ∀ P₂ ∈ Parts, P₁ ≠ P₂ → ∀ u ∈ P₁, ∀ v ∈ P₂, Hᶜ.Adj u v)
    (h2n : 2 * n ≤ U.card) (hpart : ∀ P ∈ Parts, n ≤ U.card - P.card) :
    ∃ M : W → Option W, Hᶜ.IsMatchOn U M ∧ 2 * n ≤ matchedOn U M := by
  subst hU
  by_cases hbal : ∀ P ∈ Parts, 2 * P.card ≤ (Parts.biUnion id).card
  · obtain ⟨M, hM, hMc⟩ := complete_multipartite_matching_balanced
      (Parts.biUnion id).card Parts rfl hdisj hadj hbal
    exact ⟨M, hM, by omega⟩
  · push Not at hbal
    obtain ⟨P₀, hP₀, hbig⟩ := hbal
    let R := Parts.biUnion id \ P₀
    have hP₀sub : P₀ ⊆ Parts.biUnion id := subset_biUnion_of_mem id hP₀
    have hRP₀_union : R ∪ P₀ = Parts.biUnion id := sdiff_union_of_subset hP₀sub
    have hRcard : R.card = (Parts.biUnion id).card - P₀.card := card_sdiff_of_subset hP₀sub
    have hRP₀_le : R.card ≤ P₀.card := by omega
    obtain ⟨f, hinj, hf⟩ := exists_injOn_of_card_le hRP₀_le
    have hf_adj : ∀ x ∈ R, f x ∈ P₀ ∧ Hᶜ.Adj x (f x) := fun x hx ↦ by
      obtain ⟨hxU, hxP₀⟩ := mem_sdiff.mp hx
      obtain ⟨P₁, hP₁, hxP₁⟩ := mem_biUnion.mp hxU
      have hne : P₁ ≠ P₀ := fun h ↦ hxP₀ (h ▸ hxP₁)
      exact ⟨hf x hx, hadj P₁ hP₁ P₀ hP₀ hne x hxP₁ (f x) (hf x hx)⟩
    obtain ⟨M, hM, hMc, _, _⟩ := isMatchOn_of_bipartite_injOn_aux
      disjoint_sdiff_self_left Subset.rfl hinj hf_adj
    rw [hRP₀_union] at hM hMc
    have hnR := hpart P₀ hP₀
    exact ⟨M, hM, by omega⟩

end MatchAssembly

/-! ### 2. Hall's Deficiency Theorem -/

section HallDeficiency

variable {V : Type*}

/-- Turns a partial injective adjacency map `(X₀, f)` between disjoint sets `X` and `Y` into a
matching `M` on `X ∪ Y` covering `2 * X₀.card` vertices, with exact matched support
`X₀ ∪ X₀.image f`. -/
theorem isMatchOn_of_bipartite_injOn [DecidableEq V] {H : SimpleGraph V} {X Y X₀ : Finset V}
    {f : V → V} (hdisj : Disjoint X Y) (hX₀ : X₀ ⊆ X) (hinj : Set.InjOn f X₀)
    (hf : ∀ x ∈ X₀, f x ∈ Y ∧ H.Adj x (f x)) :
    ∃ M : V → Option V, H.IsMatchOn (X ∪ Y) M ∧ matchedOn (X ∪ Y) M = 2 * X₀.card ∧
      (X ∪ Y).filter (fun v ↦ (M v).isSome) = X₀ ∪ X₀.image f :=
  let ⟨M, hM, hMc, hfilt, _⟩ := isMatchOn_of_bipartite_injOn_aux hdisj hX₀ hinj hf
  ⟨M, hM, hMc, hfilt⟩

/-- **Hall's Deficiency Theorem** (partial injective map form): there exists a subset `X₀ ⊆ X`
with `X.card ≤ X₀.card + d` and an injective map `f` on `X₀` sending every `x ∈ X₀` to an
adjacent vertex `f x ∈ Y` if and only if `S.card ≤ (H.neighborsIn Y S).card + d` for every
`S ⊆ X`. -/
theorem hall_matching_deficiency_iff {H : SimpleGraph V} {X Y : Finset V} (d : ℕ) :
    (∃ X₀ ⊆ X, ∃ f : V → V,
      X.card ≤ X₀.card + d ∧ Set.InjOn f X₀ ∧ ∀ x ∈ X₀, f x ∈ Y ∧ H.Adj x (f x)) ↔
      ∀ S ⊆ X, S.card ≤ (H.neighborsIn Y S).card + d := by
  classical
  let t : ↥X → Finset V := fun x ↦ H.neighborsIn Y {x.1}
  have hbi : ∀ U : Finset ↥X, U.biUnion t = H.neighborsIn Y (U.image Subtype.val) := by
    intro U
    ext y
    simp only [t, mem_biUnion, mem_neighborsIn, mem_singleton, exists_eq_left, mem_image]
    exact ⟨fun ⟨x, hxU, hyY, hxy⟩ ↦ ⟨hyY, x.1, ⟨x, hxU, rfl⟩, hxy⟩,
      fun ⟨hyY, _, ⟨x, hxU, rfl⟩, hxy⟩ ↦ ⟨x, hxU, hyY, hxy⟩⟩
  constructor
  · rintro ⟨X₀, hX₀, f, hcard, hinj, hf⟩ S hSX
    let D : Finset ↥X := X.attach.filter fun x ↦ x.1 ∈ X₀
    let U : Finset ↥X := X.attach.filter fun x ↦ x.1 ∈ S
    have hD_img : D.image Subtype.val = X₀ := by
      ext x
      simp only [D, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨x, hX₀ hx, hx, rfl⟩⟩
    have hU_img : U.image Subtype.val = S := by
      ext x
      simp only [U, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨x, hSX hx, hx, rfl⟩⟩
    have hDcard : D.card = X₀.card := by
      rw [← hD_img, card_image_of_injective _ Subtype.val_injective]
    have hUcard : U.card = S.card := by
      rw [← hU_img, card_image_of_injective _ Subtype.val_injective]
    let g : D → V := fun x ↦ f x.1.1
    have hg_inj : Function.Injective g := fun x y hxy ↦ by
      have hx : x.1.1 ∈ X₀ := (mem_filter.mp x.2).2
      have hy : y.1.1 ∈ X₀ := (mem_filter.mp y.2).2
      exact Subtype.ext (Subtype.ext (hinj hx hy hxy))
    have hgt : ∀ x : D, g x ∈ t x.1 := fun x ↦ by
      have hx : x.1.1 ∈ X₀ := (mem_filter.mp x.2).2
      exact mem_neighborsIn.mpr ⟨(hf _ hx).1, x.1.1, mem_singleton_self _, (hf _ hx).2⟩
    have hweak := Finset.card_add_card_le_card_add_card_biUnion_of_partialInjective
      t D U g hg_inj hgt
    rw [hbi U, hU_img, hDcard, hUcard, Fintype.card_coe] at hweak
    omega
  · intro hHall
    have hHall_coe : ∀ U : Finset ↥X, U.card ≤ (U.biUnion t).card + d := by
      intro U
      have hsub : U.image Subtype.val ⊆ X := fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := mem_image.mp hx
        exact u.2
      rw [hbi U, ← card_image_of_injective U Subtype.val_injective]
      exact hHall (U.image Subtype.val) hsub
    have hdef : Finset.hallDeficiency t ≤ d := (Finset.hallDeficiency_le_iff t d).mpr hHall_coe
    obtain ⟨D, g, hg_inj, hgt, hDcard⟩ :=
      Finset.exists_partialInjective_card_eq_card_sub_hallDeficiency t
    let X₀ : Finset V := D.image Subtype.val
    have hX₀sub : X₀ ⊆ X := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact u.2
    have hX₀card : X₀.card = D.card := card_image_of_injective D Subtype.val_injective
    let f : V → V := fun v ↦
      if hv : ∃ h : v ∈ X, (⟨v, h⟩ : ↥X) ∈ D then g ⟨⟨v, hv.1⟩, hv.2⟩ else v
    refine ⟨X₀, hX₀sub, f, ?_, ?_, ?_⟩
    · rw [hX₀card, hDcard, Fintype.card_coe]
      omega
    · intro x hx y hy hxy
      obtain ⟨ux, huxD, rfl⟩ := mem_image.mp hx
      obtain ⟨uy, huyD, rfl⟩ := mem_image.mp hy
      have hpx : ∃ h : ux.1 ∈ X, (⟨ux.1, h⟩ : ↥X) ∈ D := ⟨ux.2, huxD⟩
      have hpy : ∃ h : uy.1 ∈ X, (⟨uy.1, h⟩ : ↥X) ∈ D := ⟨uy.2, huyD⟩
      simp only [f, hpx, hpy, ↓reduceDIte] at hxy
      exact congrArg (fun p : D ↦ p.1.1) (hg_inj hxy)
    · intro x hx
      obtain ⟨ux, huxD, rfl⟩ := mem_image.mp hx
      have hpx : ∃ h : ux.1 ∈ X, (⟨ux.1, h⟩ : ↥X) ∈ D := ⟨ux.2, huxD⟩
      simp only [f, hpx, ↓reduceDIte]
      have hmem := mem_neighborsIn.mp (hgt ⟨ux, huxD⟩)
      exact ⟨hmem.1, by obtain ⟨_, _, h1, h2⟩ := hmem; rwa [mem_singleton.mp h1] at h2⟩

/-- Matching-predicate form of Hall's deficiency theorem between disjoint parts `X` and `Y`. -/
theorem hall_isMatchOn_deficiency_iff [DecidableEq V] {H : SimpleGraph V} {X Y : Finset V}
    (hdisj : Disjoint X Y) (d : ℕ) :
    (∃ M : V → Option V, H.IsMatchOn (X ∪ Y) M ∧
      (∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      2 * X.card ≤ matchedOn (X ∪ Y) M + 2 * d) ↔
      ∀ S ⊆ X, S.card ≤ (H.neighborsIn Y S).card + d := by
  constructor
  · rintro ⟨M, hM, hcross, hcard⟩
    let X₀ : Finset V := X.filter fun x ↦ (M x).isSome
    let f : V → V := fun x ↦ (M x).getD x
    have hX₀_sub : X₀ ⊆ X := filter_subset _ X
    have hM_prop := (isMatchOn_def H (X ∪ Y) M).mp hM
    have hf : ∀ x ∈ X₀, f x ∈ Y ∧ H.Adj x (f x) := fun x hx ↦ by
      obtain ⟨_, hmx⟩ := mem_filter.mp hx
      obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hmx
      have hyY : y ∈ Y := by
        rcases hcross x y hxy with ⟨_, hy⟩ | ⟨hxY, _⟩
        · exact hy
        · exact False.elim (Finset.disjoint_left.mp hdisj (hX₀_sub hx) hxY)
      simpa [f, hxy] using ⟨hyY, (hM_prop.1 x y hxy).2.2⟩
    have hinj : Set.InjOn f X₀ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      obtain ⟨_, hm₁⟩ := mem_filter.mp hx₁
      obtain ⟨_, hm₂⟩ := mem_filter.mp hx₂
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hm₁
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hm₂
      simp only [f, hy₁, hy₂, Option.getD_some] at heq
      subst heq
      exact Option.some.inj ((hM_prop.2 x₁ y₁ hy₁).symm.trans (hM_prop.2 x₂ y₁ hy₂))
    have hX₀_2 : matchedOn (X ∪ Y) M = 2 * X₀.card := by
      have hfilt : (X ∪ Y).filter (fun v ↦ (M v).isSome) =
          X₀ ∪ Y.filter (fun y ↦ (M y).isSome) := by
        ext v
        simp only [mem_filter, mem_union, X₀]
        tauto
      have himg : (Y.filter fun y ↦ (M y).isSome) = X₀.image f := by
        ext y
        simp only [mem_filter, mem_image, X₀]
        constructor
        · rintro ⟨hyY, hmy⟩
          obtain ⟨x, hyx⟩ := Option.isSome_iff_exists.mp hmy
          have hxX : x ∈ X := by
            rcases hcross y x hyx with ⟨hyX, _⟩ | ⟨_, hxX⟩
            · exact False.elim (Finset.disjoint_right.mp hdisj hyY hyX)
            · exact hxX
          have hxy := hM_prop.2 y x hyx
          exact ⟨x, ⟨hxX, by simp [hxy]⟩, by simp [f, hxy]⟩
        · rintro ⟨x, ⟨hxX, hmx⟩, rfl⟩
          obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hmx
          have hfx : f x = y := by simp [f, hxy]
          have hyY : y ∈ Y := hfx ▸ (hf x (mem_filter.mpr ⟨hxX, hmx⟩)).1
          have hyx := hM_prop.2 x y hxy
          rw [hfx]
          exact ⟨hyY, by simp [hyx]⟩
      have hdisj_img : Disjoint X₀ (X₀.image f) :=
        hdisj.mono hX₀_sub (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          exact (hf x hx).1)
      have hcard_img : (X₀.image f).card = X₀.card := card_image_of_injOn hinj
      rw [matchedOn_def, hfilt, himg, card_union_of_disjoint hdisj_img, hcard_img]
      omega
    exact (hall_matching_deficiency_iff d).mp ⟨X₀, hX₀_sub, f, by omega, hinj, hf⟩
  · intro hHall
    obtain ⟨X₀, hX₀, f, hcard, hinj, hf⟩ := (hall_matching_deficiency_iff d).mpr hHall
    obtain ⟨M, hM, hMc, _, hcross⟩ := isMatchOn_of_bipartite_injOn_aux hdisj hX₀ hinj hf
    exact ⟨M, hM, hcross, by omega⟩

end HallDeficiency

/-! ### 3. Lin–Li Theorem and Neighborhood Degree Bounds -/

section LinLiAndCrucial

variable {W : Type*}

private lemma gallaiEdmonds_A_card_le {H : SimpleGraph W} {S : Finset W}
    {m : ℕ} (hmax : H.maxMatchedOn S = 2 * m) :
    (H.gallaiEdmondsA S).card ≤ m := by
  classical
  obtain ⟨M, hM, hMc⟩ := H.exists_isMatchOn_maxMatchedOn S
  obtain ⟨hA_match, _⟩ := H.gallai_edmonds_tightness hM hMc
  let A := H.gallaiEdmondsA S
  let D := H.gallaiEdmondsD S
  let f : W → W := fun a ↦ (M a).getD a
  have hM_prop := (isMatchOn_def H S M).mp hM
  have hf_maps : Set.MapsTo f (A : Set W) (D : Set W) := fun a ha ↦ by
    obtain ⟨v, hvD, hMa⟩ := hA_match a ha
    change f a ∈ D
    dsimp only [f]
    rw [hMa, Option.getD_some]
    exact hvD
  have hf_inj : Set.InjOn f (A : Set W) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    obtain ⟨v₁, _, hMa₁⟩ := hA_match a₁ ha₁
    obtain ⟨v₂, _, hMa₂⟩ := hA_match a₂ ha₂
    simp only [f, hMa₁, hMa₂, Option.getD_some] at heq
    subst heq
    exact Option.some.inj ((hM_prop.2 a₁ v₁ hMa₁).symm.trans (hM_prop.2 a₂ v₁ hMa₂))
  have hdisj_AD : Disjoint A D := (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S).symm
  have hdisj_img : Disjoint A (A.image f) :=
    hdisj_AD.mono_right (fun v hv ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      exact hf_maps ha)
  have hsub_matched : A ∪ A.image f ⊆ S.filter fun v ↦ (M v).isSome := by
    intro v hv
    rcases mem_union.mp hv with hvA | hvImg
    · obtain ⟨w, _, hMw⟩ := hA_match v hvA
      exact mem_filter.mpr ⟨H.gallaiEdmondsA_subset S hvA, by simp [hMw]⟩
    · obtain ⟨a, haA, rfl⟩ := mem_image.mp hvImg
      obtain ⟨w, hwD, hMa⟩ := hA_match a haA
      have hfw : f a = w := by simp [f, hMa]
      rw [hfw]
      exact mem_filter.mpr ⟨H.gallaiEdmondsD_subset S hwD, by simp [hM_prop.2 a w hMa]⟩
  have hcard_img : (A.image f).card = A.card := card_image_of_injOn hf_inj
  have hcard_le : (A ∪ A.image f).card ≤ matchedOn S M := by
    rw [matchedOn_def]
    exact card_le_card hsub_matched
  rw [card_union_of_disjoint hdisj_img, hcard_img, hMc, hmax] at hcard_le
  dsimp only [A] at hcard_le
  omega

private lemma gallaiEdmonds_comps_card_le_sdiff (H : SimpleGraph W) (S : Finset W) :
    ∑ K ∈ H.gallaiEdmondsComps S, K.card ≤ S.card - (H.gallaiEdmondsA S).card := by
  classical
  obtain ⟨_, _, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  have hsum : ∑ K ∈ H.gallaiEdmondsComps S, K.card = (H.gallaiEdmondsD S).card := by
    rw [← hCun, card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne)]
    simp only [id_eq]
  rw [hsum]
  have hDsub : H.gallaiEdmondsD S ⊆ S \ H.gallaiEdmondsA S := fun v hv ↦
    mem_sdiff.mpr ⟨H.gallaiEdmondsD_subset S hv,
      Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hv⟩
  rw [← card_sdiff_of_subset (H.gallaiEdmondsA_subset S)]
  exact card_le_card hDsub

private lemma gallaiEdmonds_compl_multipartite_props [DecidableEq W] {H : SimpleGraph W}
    {S C₁ : Finset W} (hC₁ : C₁ ∈ H.gallaiEdmondsComps S) :
    let D := H.gallaiEdmondsD S
    let A := H.gallaiEdmondsA S
    let Comps := H.gallaiEdmondsComps S
    let C := S \ (D ∪ A)
    let U := S \ (A ∪ C₁)
    let Parts := Comps.erase C₁ ∪ if C.Nonempty then {C} else ∅
    (Parts : Set (Finset W)).PairwiseDisjoint id ∧
      Parts.biUnion id = U ∧
      (∀ P₁ ∈ Parts, ∀ P₂ ∈ Parts, P₁ ≠ P₂ → ∀ u ∈ P₁, ∀ v ∈ P₂, Hᶜ.Adj u v) ∧
      (∀ v₀ ∈ C₁, U ⊆ Hᶜ.neighborsIn S {v₀}) ∧
      (∀ P₀ ∈ Parts, Comps.card - 2 ≤ (U \ P₀).card) ∧
      U.card + A.card + C₁.card = S.card := by
  intro D A Comps C U Parts
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  have hC_disj_D : Disjoint C D := Finset.disjoint_left.mpr fun x hxC hxD ↦
    (mem_sdiff.mp hxC).2 (mem_union_left A hxD)
  have hP_disj_C : ∀ K ∈ Comps, Disjoint K C := fun K hK ↦
    hC_disj_D.symm.mono_left (hCbasic K hK).2.1
  have hmem_Parts : ∀ P, P ∈ Parts ↔ P ∈ Comps.erase C₁ ∨ (C.Nonempty ∧ P = C) := fun P ↦ by
    simp only [Parts, mem_union]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · split_ifs at h with hCne
        · exact Or.inr ⟨hCne, mem_singleton.mp h⟩
        · exact False.elim (notMem_empty P h)
    · rintro (h | ⟨hCne, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by simp [hCne])
  have hdisj_Parts : (Parts : Set (Finset W)).PairwiseDisjoint id := by
    intro P₁ hP₁ P₂ hP₂ hne
    rcases (hmem_Parts P₁).mp hP₁ with hP₁K | ⟨_, rfl⟩ <;>
      rcases (hmem_Parts P₂).mp hP₂ with hP₂K | ⟨_, rfl⟩
    · exact hCdisj (mem_of_mem_erase hP₁K) (mem_of_mem_erase hP₂K) hne
    · exact hP_disj_C P₁ (mem_of_mem_erase hP₁K)
    · exact (hP_disj_C P₂ (mem_of_mem_erase hP₂K)).symm
    · exact False.elim (hne rfl)
  have hbi_Parts : Parts.biUnion id = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hx
      rcases (hmem_Parts P).mp hP with hPK | ⟨_, rfl⟩
      · obtain ⟨hPC₁, hPK⟩ := mem_erase.mp hPK
        have hxD : x ∈ D := (hCbasic P hPK).2.1 hxP
        refine mem_sdiff.mpr ⟨H.gallaiEdmondsD_subset S hxD, fun hxAC₁ ↦ ?_⟩
        rcases mem_union.mp hxAC₁ with hxA | hxC₁
        · exact Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hxD hxA
        · exact Finset.disjoint_left.mp (hCdisj hPK hC₁ hPC₁) hxP hxC₁
      · obtain ⟨hxS, hxDA⟩ := mem_sdiff.mp hxP
        refine mem_sdiff.mpr ⟨hxS, fun hxAC₁ ↦ hxDA ?_⟩
        rcases mem_union.mp hxAC₁ with hxA | hxC₁
        · exact mem_union_right D hxA
        · exact mem_union_left A ((hCbasic C₁ hC₁).2.1 hxC₁)
    · intro hx
      obtain ⟨hxS, hxAC₁⟩ := mem_sdiff.mp hx
      by_cases hxD : x ∈ D
      · have hxUn : x ∈ Comps.biUnion id := by rwa [hCun]
        obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp hxUn
        have hPC₁ : P ≠ C₁ := fun h ↦ hxAC₁ (mem_union_right A (h ▸ hxP))
        exact mem_biUnion.mpr ⟨P, (hmem_Parts P).mpr (Or.inl (mem_erase.mpr ⟨hPC₁, hP⟩)), hxP⟩
      · have hxC : x ∈ C := mem_sdiff.mpr ⟨hxS, fun h ↦ by
          rcases mem_union.mp h with hD | hA
          · exact hxD hD
          · exact hxAC₁ (mem_union_left C₁ hA)⟩
        exact mem_biUnion.mpr ⟨C, (hmem_Parts C).mpr (Or.inr ⟨⟨x, hxC⟩, rfl⟩), hxC⟩
  have hadj_DC : ∀ d ∈ D, ∀ u ∈ S, u ∉ D → u ∉ A → ¬ H.Adj d u := by
    intro d hd u hu huD huA hadj
    exact huA (mem_gallaiEdmondsA.mpr ⟨hu, huD, d, hd, hadj⟩)
  have hadj_Parts : ∀ P₁ ∈ Parts, ∀ P₂ ∈ Parts, P₁ ≠ P₂ →
      ∀ u ∈ P₁, ∀ v ∈ P₂, Hᶜ.Adj u v := by
    intro P₁ hP₁ P₂ hP₂ hne u hu v hv
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hdisj_Parts hP₁ hP₂ hne) hu (h ▸ hv)
    refine (compl_adj _ _ _).mpr ⟨huv, ?_⟩
    rcases (hmem_Parts P₁).mp hP₁ with hP₁K | ⟨_, rfl⟩ <;>
      rcases (hmem_Parts P₂).mp hP₂ with hP₂K | ⟨_, rfl⟩
    · intro hadj
      have hmem := hCclosed P₁ (mem_of_mem_erase hP₁K) u hu v
        ((hCbasic P₂ (mem_of_mem_erase hP₂K)).2.1 hv) hadj
      exact Finset.disjoint_left.mp (hdisj_Parts hP₁ hP₂ hne) hmem hv
    · obtain ⟨hvS, hvDA⟩ := mem_sdiff.mp hv
      exact hadj_DC u ((hCbasic P₁ (mem_of_mem_erase hP₁K)).2.1 hu) v hvS
        (fun h ↦ hvDA (mem_union_left A h)) (fun h ↦ hvDA (mem_union_right D h))
    · obtain ⟨huS, huDA⟩ := mem_sdiff.mp hu
      intro hadj
      exact hadj_DC v ((hCbasic P₂ (mem_of_mem_erase hP₂K)).2.1 hv) u huS
        (fun h ↦ huDA (mem_union_left A h)) (fun h ↦ huDA (mem_union_right D h)) hadj.symm
    · exact False.elim (hne rfl)
  have hnb_C₁ : ∀ v₀ ∈ C₁, U ⊆ Hᶜ.neighborsIn S {v₀} := by
    intro v₀ hv₀ u hu
    obtain ⟨huS, huAC₁⟩ := mem_sdiff.mp hu
    have huA : u ∉ A := fun h ↦ huAC₁ (mem_union_left C₁ h)
    have huC₁ : u ∉ C₁ := fun h ↦ huAC₁ (mem_union_right A h)
    have huv₀ : v₀ ≠ u := fun h ↦ huC₁ (h ▸ hv₀)
    refine mem_neighborsIn.mpr ⟨huS, v₀, mem_singleton_self v₀, (compl_adj _ _ _).mpr ⟨huv₀, ?_⟩⟩
    intro hadj
    by_cases huD : u ∈ D
    · exact huC₁ (hCclosed C₁ hC₁ v₀ hv₀ u huD hadj)
    · exact hadj_DC v₀ ((hCbasic C₁ hC₁).2.1 hv₀) u huS huD huA hadj
  have hrem_card : ∀ P₀ ∈ Parts, Comps.card - 2 ≤ (U \ P₀).card := by
    intro P₀ hP₀
    let Comps' := (Comps.erase C₁).erase P₀
    have hdisj' : (Comps' : Set (Finset W)).PairwiseDisjoint id :=
      hCdisj.subset (fun K hK ↦ mem_of_mem_erase (mem_of_mem_erase hK))
    have hsub_rem : Comps'.biUnion id ⊆ U \ P₀ := by
      intro x hx
      obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
      have hKP₀ : K ≠ P₀ := (mem_erase.mp hK).1
      have hK1 : K ∈ Comps.erase C₁ := (mem_erase.mp hK).2
      have hxU : x ∈ U := by
        rw [← hbi_Parts]
        exact mem_biUnion.mpr ⟨K, mem_union_left _ hK1, hxK⟩
      refine mem_sdiff.mpr ⟨hxU, fun hxP₀ ↦ ?_⟩
      exact Finset.disjoint_left.mp (hdisj_Parts (mem_union_left _ hK1) hP₀ hKP₀) hxK hxP₀
    have hsum_le : ∑ K ∈ Comps', K.card ≤ (U \ P₀).card := by
      have h1 := card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hdisj' hK₁ hK₂ hne)
      simp only [id_eq] at h1
      rw [← h1]
      exact card_le_card hsub_rem
    have hge1 : Comps'.card ≤ ∑ K ∈ Comps', K.card := by
      simpa using sum_le_sum (f := fun _ ↦ 1) (g := Finset.card) fun K hK ↦
        (hCbasic K (mem_of_mem_erase (mem_of_mem_erase hK))).1.card_pos
    have hc1 : (Comps.erase C₁).card = Comps.card - 1 := card_erase_of_mem hC₁
    have hc2 : (Comps.erase C₁).card - 1 ≤ Comps'.card := Finset.pred_card_le_card_erase
    omega
  have hU_card : U.card + A.card + C₁.card = S.card := by
    have hAC₁_sub : A ∪ C₁ ⊆ S := union_subset (H.gallaiEdmondsA_subset S)
      ((hCbasic C₁ hC₁).2.1.trans (H.gallaiEdmondsD_subset S))
    have hAC₁_disj : Disjoint A C₁ :=
      (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S).symm.mono_right (hCbasic C₁ hC₁).2.1
    have h1 := card_sdiff_add_card_eq_card hAC₁_sub
    rw [card_union_of_disjoint hAC₁_disj] at h1
    dsimp only [U]
    omega
  exact ⟨hdisj_Parts, hbi_Parts, hadj_Parts, hnb_C₁, hrem_card, hU_card⟩

private lemma exists_indepSet_card_eq_comps (H : SimpleGraph W) (S : Finset W) :
    ∃ I : Finset W, H.IsIndepSet (I : Set W) ∧ I.card = (H.gallaiEdmondsComps S).card := by
  classical
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := H.gallaiEdmondsComps_props S
  have haux : ∀ T ⊆ H.gallaiEdmondsComps S,
      ∃ I ⊆ T.biUnion id, H.IsIndepSet (I : Set W) ∧ I.card = T.card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      exact ⟨∅, Subset.rfl, by simp, rfl⟩
    | @insert K T' hKT' ih =>
      intro hTsub
      have hK : K ∈ H.gallaiEdmondsComps S := hTsub (mem_insert_self K T')
      obtain ⟨I', hI'sub, hI'ind, hI'c⟩ := ih (fun P hP ↦ hTsub (mem_insert_of_mem hP))
      obtain ⟨x, hxK⟩ := (hCbasic K hK).1
      have hx_not : x ∉ I' := fun hxI ↦ by
        obtain ⟨P, hP, hxP⟩ := mem_biUnion.mp (hI'sub hxI)
        have hKP : K ≠ P := fun h ↦ hKT' (h ▸ hP)
        exact Finset.disjoint_left.mp (hCdisj hK (hTsub (mem_insert_of_mem hP)) hKP) hxK hxP
      refine ⟨insert x I', ?_, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hzI
        · exact mem_biUnion.mpr ⟨K, mem_insert_self K T', hxK⟩
        · exact biUnion_subset_biUnion_of_subset_left id (subset_insert K T') (hI'sub hzI)
      · rw [← H.isClique_compl]
        push_cast
        refine (H.isClique_compl.mpr hI'ind).insert fun y hy hxy ↦ ?_
        obtain ⟨P, hP, hyP⟩ := mem_biUnion.mp (hI'sub hy)
        have hKP : K ≠ P := fun h ↦ hKT' (h ▸ hP)
        refine (compl_adj _ _ _).mpr ⟨hxy, fun hadj ↦ ?_⟩
        have hyK := hCclosed K hK x hxK y ((hCbasic P (hTsub (mem_insert_of_mem hP))).2.1 hyP) hadj
        exact Finset.disjoint_left.mp (hCdisj hK (hTsub (mem_insert_of_mem hP)) hKP) hyK hyP
      · rw [card_insert_of_notMem hx_not, hI'c, card_insert_of_notMem hKT']
  obtain ⟨I, _, hIind, hIc⟩ := haux (H.gallaiEdmondsComps S) Subset.rfl
  exact ⟨I, hIind, hIc⟩

/-- **Lin–Li Theorem** ($R(n K_2, F_n) \le 3n$): every graph `H` on at least `3 * n` vertices
either contains `n` independent edges `n K_2` or has complement `Hᶜ` containing the friendship
graph `F_n`. -/
theorem linLi_matching_or_friendship [Fintype W] (H : SimpleGraph W) {n : ℕ}
    (hcard : 3 * n ≤ Fintype.card W) :
    cliqueUnion (fun _ : Fin n ↦ 2) ⊑ H ∨ friendshipGraph n ⊑ Hᶜ := by
  classical
  let S : Finset W := Finset.univ
  have hScard : 3 * n ≤ S.card := by simpa [S] using hcard
  obtain ⟨hodd, hform⟩ := H.gallai_edmonds_structure S
  obtain ⟨m, hm⟩ := H.even_maxMatchedOn S
  by_cases hmn : n ≤ m
  · obtain ⟨M, hM, hMc⟩ := H.exists_isMatchOn_maxMatchedOn S
    have hle : 2 * n ≤ matchedOn S M := by omega
    exact Or.inl ((cliqueUnion_two_isContained_of_isMatchOn hM hle).trans
      (Copy.induce H (S : Set W)).isContained)
  · right
    have hmn_lt : m < n := by omega
    have hA_le : (H.gallaiEdmondsA S).card ≤ m := gallaiEdmonds_A_card_le (by omega)
    have hComps_ge : n + (H.gallaiEdmondsA S).card + 2 ≤ (H.gallaiEdmondsComps S).card := by
      omega
    have hComps_ne : (H.gallaiEdmondsComps S).Nonempty := card_pos.mp (by omega)
    obtain ⟨C₁, hC₁, hC₁min⟩ :=
      Finset.exists_min_image (H.gallaiEdmondsComps S) Finset.card hComps_ne
    have hC₁_eq1 : C₁.card = 1 := by
      obtain ⟨r, hr⟩ := hodd C₁ hC₁
      by_contra hne1
      have hge3 : 3 ≤ C₁.card := by omega
      have hsum_ge : 3 * (H.gallaiEdmondsComps S).card ≤
          ∑ K ∈ H.gallaiEdmondsComps S, K.card := by
        simpa [mul_comm] using sum_le_sum (f := fun _ ↦ 3) (g := Finset.card) fun K hK ↦
          hge3.trans (hC₁min K hK)
      have hsum_le := gallaiEdmonds_comps_card_le_sdiff H S
      omega
    obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hC₁_eq1
    have hv₀C₁ : v₀ ∈ C₁ := hv₀ ▸ mem_singleton_self v₀
    obtain ⟨hdisj_Parts, hbi_Parts, hadj_Parts, hnb_C₁, hrem_card, hU_card⟩ :=
      gallaiEdmonds_compl_multipartite_props hC₁
    set U := S \ (H.gallaiEdmondsA S ∪ C₁)
    set Parts := (H.gallaiEdmondsComps S).erase C₁ ∪
      if (S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S)).Nonempty then
        {S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S)} else ∅
    change Parts.biUnion id = U at hbi_Parts
    change ∀ P₀ ∈ Parts, (H.gallaiEdmondsComps S).card - 2 ≤ (U \ P₀).card at hrem_card
    change U.card + (H.gallaiEdmondsA S).card + C₁.card = S.card at hU_card
    have h2n_le_U : 2 * n ≤ U.card := by omega
    have hpart_ge : ∀ P ∈ Parts, n ≤ U.card - P.card := fun P hP ↦ by
      have hPsub : P ⊆ U := by
        rw [← hbi_Parts]
        exact subset_biUnion_of_mem id hP
      have hdiff := card_sdiff_of_subset hPsub
      have hrem := hrem_card P hP
      omega
    obtain ⟨M, hM, hMc⟩ := complete_multipartite_matching hdisj_Parts hbi_Parts.symm hadj_Parts
      h2n_le_U hpart_ge
    exact friendshipGraph_isContained_of_isMatchOn_neighborsIn (hnb_C₁ v₀ hv₀C₁) hM hMc

/-- In a finite graph `G` such that neither `G` nor `Gᶜ` contains the friendship graph `F_n`,
every vertex has fewer than `3 * n` neighbors in `G` and in `Gᶜ`. -/
theorem card_neighborsIn_lt_three_mul_of_not_friendshipGraph [Fintype W] {G : SimpleGraph W}
    {n : ℕ} (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ) (v : W) :
    (G.neighborsIn Finset.univ {v}).card < 3 * n ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card < 3 * n := by
  have haux : ∀ (H : SimpleGraph W), ¬ friendshipGraph n ⊑ H → ¬ friendshipGraph n ⊑ Hᶜ →
      (H.neighborsIn Finset.univ {v}).card < 3 * n := by
    intro H hNoH hNoHc
    by_contra! hge
    let S := H.neighborsIn Finset.univ {v}
    have hcard : 3 * n ≤ Fintype.card (S : Set W) := by simpa using hge
    rcases linLi_matching_or_friendship (H.induce (S : Set W)) hcard with hM | hF
    · have hsub : (S : Set W) ⊆ H.neighborSet v := fun u hu ↦ by
        obtain ⟨_, x, hx, hxu⟩ := mem_neighborsIn.mp hu
        rwa [mem_singleton.mp hx] at hxu
      exact hNoH (friendshipGraph_isContained_iff.mpr
        ⟨v, cliqueUnion_two_isContained_induce_mono hsub hM⟩)
    · have hcompl : (H.induce (S : Set W))ᶜ = Hᶜ.induce (S : Set W) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp [compl_adj]
      rw [hcompl] at hF
      exact hNoHc (hF.trans (Copy.induce Hᶜ (S : Set W)).isContained)
  exact ⟨haux G hNoG hNoGc, haux Gᶜ hNoGc (by simpa using hNoG)⟩

/-- In a finite graph `G` such that neither `G` nor `Gᶜ` contains the friendship graph `F_n`,
every vertex has at most `3 * n` neighbors in `G` and in `Gᶜ`. -/
theorem card_neighborsIn_le_three_mul_of_not_friendshipGraph [Fintype W] {G : SimpleGraph W}
    {n : ℕ} (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ) (v : W) :
    (G.neighborsIn Finset.univ {v}).card ≤ 3 * n ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ 3 * n :=
  let h := card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoG hNoGc v
  ⟨h.1.le, h.2.le⟩

/-! ### 4. Crucial Lemma -/

private lemma crucial_lemma_large_part_matching [DecidableEq W] {H : SimpleGraph W}
    {U P₀ : Finset W} {n c a c₁ : ℕ} (hP₀sub : P₀ ⊆ U)
    (hRP₀_adj : ∀ u ∈ U \ P₀, ∀ q ∈ P₀, Hᶜ.Adj u q)
    (hNoClique : ¬ (⊤ : SimpleGraph (Fin (2 * n - 2 * c))) ⊑ H)
    (hU_eq : U.card + a + c₁ = 3 * n - c + 4) (hc₁_le : c₁ ≤ 7)
    (hU_ge : 2 * n + 4 ≤ U.card) (hR_lt : (U \ P₀).card < n)
    (hR_ge : n - c + 4 + a ≤ (U \ P₀).card) :
    ∃ M_U : W → Option W, Hᶜ.IsMatchOn U M_U ∧ 2 * n ≤ matchedOn U M_U := by
  classical
  set R := U \ P₀
  have hRcard : R.card = U.card - P₀.card := card_sdiff_of_subset hP₀sub
  obtain ⟨M_in, hM_in, hM_in_max⟩ := Hᶜ.exists_isMatchOn_maxMatchedOn P₀
  obtain ⟨k, hk⟩ := even_matchedOn hM_in
  let Q := P₀.filter fun x ↦ M_in x = none
  have hQ_clique : H.IsClique (Q : Set W) := by
    intro x hx y hy hxy
    by_contra hnot
    have hxP₀ : x ∈ P₀ := (mem_filter.mp hx).1
    have hyP₀ : y ∈ P₀ := (mem_filter.mp hy).1
    have hMx : M_in x = none := (mem_filter.mp hx).2
    have hMy : M_in y = none := (mem_filter.mp hy).2
    have hadd := isMatchOn_addMatchEdge hM_in hxP₀ hyP₀ ((compl_adj _ _ _).mpr ⟨hxy, hnot⟩)
      hMx hMy
    have hle := matchedOn_le_maxMatchedOn hadd
    rw [matchedOn_addMatchEdge hxP₀ hyP₀ hxy hMx hMy] at hle
    omega
  have hQ_lt : Q.card < 2 * n - 2 * c := by
    by_contra! hge
    obtain ⟨Q', hQ'sub, hQ'c⟩ := exists_subset_card_eq hge
    have hN : H.IsNClique (2 * n - 2 * c) Q' := ⟨hQ_clique.subset hQ'sub, hQ'c⟩
    exact hNoClique ((not_cliqueFree_iff_top_isContained _).mp hN.not_cliqueFree)
  have hP₀_split : matchedOn P₀ M_in + Q.card = P₀.card :=
    matchedOn_add_unmatchedOn P₀ M_in
  by_cases hRQ : R.card ≤ Q.card
  · have hQsub : Q ⊆ P₀ := filter_subset _ P₀
    have hdisj_RQ : Disjoint R Q := disjoint_sdiff_self_left.mono_right hQsub
    obtain ⟨f, hinj, hf⟩ := exists_injOn_of_card_le hRQ
    have hf_adj : ∀ u ∈ R, f u ∈ Q ∧ Hᶜ.Adj u (f u) := fun u hu ↦
      ⟨hf u hu, hRP₀_adj u hu (f u) (hQsub (hf u hu))⟩
    obtain ⟨M_RQ, hM_RQ, hMc_RQ, _, _⟩ := isMatchOn_of_bipartite_injOn_aux
      hdisj_RQ Subset.rfl hinj hf_adj
    let P_in := P₀.filter fun x ↦ (M_in x).isSome
    obtain ⟨hM_in_P, hMc_in_P⟩ := isMatchOn_filter_isSome hM_in
    change matchedOn P_in M_in = matchedOn P₀ M_in at hMc_in_P
    have hP_in_eq : P_in = P₀ \ Q := by
      ext x
      simp only [P_in, Q, mem_filter, mem_sdiff]
      cases hmx : M_in x <;> simp
    have hdisj_all : Disjoint (R ∪ Q) P_in := by
      rw [hP_in_eq]
      exact disjoint_union_left.mpr ⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
        disjoint_sdiff_self_right⟩
    have hunion_all : (R ∪ Q) ∪ P_in = U := by
      rw [hP_in_eq, union_assoc, union_sdiff_of_subset hQsub]
      exact sdiff_union_of_subset hP₀sub
    obtain ⟨M_U, hM_U, hMc_U⟩ := isMatchOn_union_disjoint hdisj_all hM_RQ hM_in_P
    rw [hunion_all] at hM_U hMc_U
    exact ⟨M_U, hM_U, by omega⟩
  · push Not at hRQ
    let t := (R.card - Q.card) / 2
    obtain ⟨M_keep, hM_keep, hMc_keep⟩ := isMatchOn_truncate hM_in
      (show 2 * (k - t) ≤ matchedOn P₀ M_in by omega)
    let P_keep := P₀.filter fun x ↦ (M_keep x).isSome
    let P_free := P₀ \ P_keep
    have hP_keep_sub : P_keep ⊆ P₀ := filter_subset _ P₀
    obtain ⟨hM_keep_sub, hMc_keep_sub⟩ := isMatchOn_filter_isSome hM_keep
    rw [hMc_keep] at hMc_keep_sub
    change matchedOn P_keep M_keep = 2 * (k - t) at hMc_keep_sub
    have hP_free_card : P_free.card = Q.card + 2 * t := by
      have h1 := card_sdiff_add_card_eq_card hP_keep_sub
      have h2 : P_keep.card = matchedOn P₀ M_keep := rfl
      dsimp only [P_free]
      omega
    have hfree_le_R : P_free.card ≤ R.card := by omega
    have hdisj_R_free : Disjoint R P_free := disjoint_sdiff_self_left.mono_right sdiff_subset
    obtain ⟨f, hinj, hf⟩ := exists_injOn_of_card_le hfree_le_R
    have hf_adj : ∀ x ∈ P_free, f x ∈ R ∧ Hᶜ.Adj x (f x) := fun x hx ↦
      ⟨hf x hx, (hRP₀_adj (f x) (hf x hx) x (sdiff_subset hx)).symm⟩
    obtain ⟨M_cross, hM_cross, hMc_cross, _, _⟩ := isMatchOn_of_bipartite_injOn_aux
      hdisj_R_free.symm Subset.rfl hinj hf_adj
    have hdisj_U : Disjoint (P_free ∪ R) P_keep :=
      disjoint_union_left.mpr ⟨disjoint_sdiff_self_left,
        disjoint_sdiff_self_left.mono_right hP_keep_sub⟩
    have hunion_U : (P_free ∪ R) ∪ P_keep = U := by
      rw [union_right_comm, sdiff_union_of_subset hP_keep_sub, union_comm]
      exact sdiff_union_of_subset hP₀sub
    obtain ⟨M_U, hM_U, hMc_U⟩ := isMatchOn_union_disjoint hdisj_U hM_cross hM_keep_sub
    rw [hunion_U] at hM_U hMc_U
    exact ⟨M_U, hM_U, by omega⟩

/-- **Crucial Lemma**: any graph `H` on `3 * n - c + 4` vertices with `8 * c < 5 * n`
contains `n K_2`, or its complement `Hᶜ` contains `F_n`, or one of `H` and `Hᶜ` contains a clique
of order `2 * n - 2 * c`. -/
theorem crucial_lemma [Fintype W] (H : SimpleGraph W) {n c : ℕ}
    (h8c : 8 * c < 5 * n) (hW : Fintype.card W = 3 * n - c + 4) :
    cliqueUnion (fun _ : Fin n ↦ 2) ⊑ H ∨ friendshipGraph n ⊑ Hᶜ ∨
      (⊤ : SimpleGraph (Fin (2 * n - 2 * c))) ⊑ H ∨
      (⊤ : SimpleGraph (Fin (2 * n - 2 * c))) ⊑ Hᶜ := by
  classical
  by_contra hcontra
  simp only [not_or] at hcontra
  rcases hcontra with ⟨hNoMatch, hNoFan, hNoClique, hNoIndep⟩
  let S : Finset W := Finset.univ
  have hScard : S.card = 3 * n - c + 4 := by simpa [S] using hW
  obtain ⟨hodd, hform⟩ := H.gallai_edmonds_structure S
  obtain ⟨m, hm⟩ := H.even_maxMatchedOn S
  have hmn : m < n := by
    by_contra! hle
    obtain ⟨M, hM, hMc⟩ := H.exists_isMatchOn_maxMatchedOn S
    have h2n : 2 * n ≤ matchedOn S M := by omega
    exact hNoMatch ((cliqueUnion_two_isContained_of_isMatchOn hM h2n).trans
      (Copy.induce H (S : Set W)).isContained)
  obtain ⟨I, hIind, hIc⟩ := exists_indepSet_card_eq_comps H S
  have hComps_lt : (H.gallaiEdmondsComps S).card < 2 * n - 2 * c := by
    by_contra! hge
    obtain ⟨I', hI'sub, hI'c⟩ := exists_subset_card_eq (hge.trans hIc.symm.le)
    have hI'ind : Hᶜ.IsClique (I' : Set W) := (H.isClique_compl.mpr hIind).subset hI'sub
    have hN : Hᶜ.IsNClique (2 * n - 2 * c) I' := ⟨hI'ind, hI'c⟩
    exact hNoIndep ((not_cliqueFree_iff_top_isContained _).mp hN.not_cliqueFree)
  have hA_le : (H.gallaiEdmondsA S).card + 7 ≤ n - c := by omega
  have hComps_ne : (H.gallaiEdmondsComps S).Nonempty := card_pos.mp (by omega)
  obtain ⟨C₁, hC₁, hC₁min⟩ :=
    Finset.exists_min_image (H.gallaiEdmondsComps S) Finset.card hComps_ne
  have hC₁_le7 : C₁.card ≤ 7 := by
    obtain ⟨r, hr⟩ := hodd C₁ hC₁
    by_contra! hgt
    have hge9 : 9 ≤ C₁.card := by omega
    have hsum_ge : 9 * (H.gallaiEdmondsComps S).card ≤
        ∑ K ∈ H.gallaiEdmondsComps S, K.card := by
      simpa [mul_comm] using sum_le_sum (f := fun _ ↦ 9) (g := Finset.card) fun K hK ↦
        hge9.trans (hC₁min K hK)
    have hsum_le := gallaiEdmonds_comps_card_le_sdiff H S
    omega
  obtain ⟨v₀, hv₀C₁⟩ := (H.gallaiEdmondsComps_props S).1 C₁ hC₁ |>.1
  obtain ⟨hdisj_Parts, hbi_Parts, hadj_Parts, hnb_C₁, hrem_card, hU_card⟩ :=
    gallaiEdmonds_compl_multipartite_props hC₁
  set U := S \ (H.gallaiEdmondsA S ∪ C₁)
  set Parts := (H.gallaiEdmondsComps S).erase C₁ ∪
    if (S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S)).Nonempty then
      {S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S)} else ∅
  change Parts.biUnion id = U at hbi_Parts
  change ∀ P₀ ∈ Parts, (H.gallaiEdmondsComps S).card - 2 ≤ (U \ P₀).card at hrem_card
  change U.card + (H.gallaiEdmondsA S).card + C₁.card = S.card at hU_card
  have hU_ge : 2 * n + 4 ≤ U.card := by omega
  by_cases hpart : ∀ P ∈ Parts, n ≤ U.card - P.card
  · obtain ⟨M, hM, hMc⟩ := complete_multipartite_matching hdisj_Parts hbi_Parts.symm hadj_Parts
      (by omega) hpart
    exact hNoFan (friendshipGraph_isContained_of_isMatchOn_neighborsIn (hnb_C₁ v₀ hv₀C₁) hM hMc)
  · push Not at hpart
    obtain ⟨P₀, hP₀, hRlt⟩ := hpart
    have hP₀sub : P₀ ⊆ U := by
      rw [← hbi_Parts]
      exact subset_biUnion_of_mem id hP₀
    have hRcard : (U \ P₀).card = U.card - P₀.card := card_sdiff_of_subset hP₀sub
    have hR_ge : n - c + 4 + (H.gallaiEdmondsA S).card ≤ (U \ P₀).card := by
      have hrem := hrem_card P₀ hP₀
      omega
    have hRP₀_adj : ∀ u ∈ U \ P₀, ∀ q ∈ P₀, Hᶜ.Adj u q := fun u hu q hq ↦ by
      obtain ⟨huU, huP₀⟩ := mem_sdiff.mp hu
      rw [← hbi_Parts] at huU
      obtain ⟨P₁, hP₁, huP₁⟩ := mem_biUnion.mp huU
      have hne : P₁ ≠ P₀ := fun h ↦ huP₀ (h ▸ huP₁)
      exact hadj_Parts P₁ hP₁ P₀ hP₀ hne u huP₁ q hq
    obtain ⟨M_U, hM_U, h2n_le⟩ := crucial_lemma_large_part_matching hP₀sub hRP₀_adj hNoClique
      (hU_card.trans hScard) hC₁_le7 hU_ge (by omega) hR_ge
    exact hNoFan (friendshipGraph_isContained_of_isMatchOn_neighborsIn
      (hnb_C₁ v₀ hv₀C₁) hM_U h2n_le)

/-- Corollary of `crucial_lemma` for vertex neighborhoods: if neither `G` nor `Gᶜ`
contains `F_n` and some vertex has at least `d` neighbors in `G` or in `Gᶜ` with
`8 * (3 * n - d + 4) < 5 * n`, then `G` contains a monochromatic clique of order at least
`2 * d - 4 * n - 8`. -/
theorem exists_monochromatic_clique_of_not_friendshipGraph [Fintype W] {G : SimpleGraph W}
    {n d : ℕ} (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hcond : 8 * (3 * n - d + 4) < 5 * n)
    (hdeg : ∃ v : W,
      d ≤ (G.neighborsIn Finset.univ {v}).card ∨
        d ≤ (Gᶜ.neighborsIn Finset.univ {v}).card) :
    ∃ B : Finset W, 2 * d - 4 * n - 8 ≤ B.card ∧
      (G.IsClique (B : Set W) ∨ Gᶜ.IsClique (B : Set W)) := by
  have haux : ∀ (H : SimpleGraph W) (v : W), ¬ friendshipGraph n ⊑ H → ¬ friendshipGraph n ⊑ Hᶜ →
      d ≤ (H.neighborsIn Finset.univ {v}).card →
      ∃ B : Finset W, 2 * d - 4 * n - 8 ≤ B.card ∧
        (H.IsClique (B : Set W) ∨ Hᶜ.IsClique (B : Set W)) := by
    intro H v hNoH hNoHc hd_le
    have hd_lt := (card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoH hNoHc v).1
    have hd_3n : d ≤ 3 * n := by omega
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq hd_le
    let c := 3 * n - d + 4
    have h8c : 8 * c < 5 * n := hcond
    have hW : Fintype.card (S₀ : Set W) = 3 * n - c + 4 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe, hS₀card]
      dsimp only [c]
      omega
    have hEq_size : 2 * n - 2 * c = 2 * d - 4 * n - 8 := by
      dsimp only [c]
      omega
    rcases crucial_lemma (H.induce (S₀ : Set W)) h8c hW with hM | hF | hK | hKc
    · have hsub : (S₀ : Set W) ⊆ H.neighborSet v := fun u hu ↦ by
        obtain ⟨_, x, hx, hxu⟩ := mem_neighborsIn.mp (hS₀sub hu)
        rwa [mem_singleton.mp hx] at hxu
      exact False.elim (hNoH (friendshipGraph_isContained_iff.mpr
        ⟨v, cliqueUnion_two_isContained_induce_mono hsub hM⟩))
    · have hcompl : (H.induce (S₀ : Set W))ᶜ = Hᶜ.induce (S₀ : Set W) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp [compl_adj]
      rw [hcompl] at hF
      exact False.elim (hNoHc (hF.trans (Copy.induce Hᶜ (S₀ : Set W)).isContained))
    · obtain ⟨cK⟩ := hK.trans (Copy.induce H (S₀ : Set W)).isContained
      have hB := isNClique_map_copy_top cK
      rw [Fintype.card_fin] at hB
      exact ⟨_, by rw [hB.card_eq, hEq_size], Or.inl hB.isClique⟩
    · have hcompl : (H.induce (S₀ : Set W))ᶜ = Hᶜ.induce (S₀ : Set W) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp [compl_adj]
      rw [hcompl] at hKc
      obtain ⟨cK⟩ := hKc.trans (Copy.induce Hᶜ (S₀ : Set W)).isContained
      have hB := isNClique_map_copy_top cK
      rw [Fintype.card_fin] at hB
      exact ⟨_, by rw [hB.card_eq, hEq_size], Or.inr hB.isClique⟩
  obtain ⟨v, hv | hv⟩ := hdeg
  · exact haux G v hNoG hNoGc hv
  · obtain ⟨B, hBc, hBcl | hBcl⟩ := haux Gᶜ v hNoGc (by simpa using hNoG) hv
    · exact ⟨B, hBc, Or.inr hBcl⟩
    · exact ⟨B, hBc, Or.inl (by simpa using hBcl)⟩

end LinLiAndCrucial

end Papers.arxiv_2109_07935
