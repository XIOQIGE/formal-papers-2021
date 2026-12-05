module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Osumi, "Ramsey Numbers of
   Trails", arXiv:2109.00734 (v1), https://arxiv.org/abs/2109.00734, DOI:
   https://doi.org/10.1587/transfun.2021DMP0003. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EulerianTrails
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2109_00734.TrailClass

import Papers.arxiv_2109_00734.LowerBound
import Papers.arxiv_2109_00734.Preliminaries

/-!
# Upper Bound and Conclusion for Diagonal Trail Ramsey Numbers

Formalization of Sections 4 and 5 of Masatoshi Osumi, *Ramsey Numbers of Trails*
(`arXiv:2109.00734v1`), proving the upper bound $R(\mathcal{T}_k, \mathcal{T}_k) \le k$ for all
$k \ge 2$ together with the small exact evaluations and asymptotic bounds.

## Main declarations

- `Papers.arxiv_2109_00734.lemma_four_bipartite_trail`: bipartite Eulerian trail extraction
  between a 3-vertex part $A$ and a degree-2 part $B$ of length $2|B|$.
- `Papers.arxiv_2109_00734.figure_five_cycle_in_bipartite`: existence of a bipartite $C_4$ or
  $C_6$ cycle when three vertices on one side each have at least two neighbors in a 3-vertex set.
- `Papers.arxiv_2109_00734.theorem_two_upper_bound`: upper bound
  $R(\mathcal{T}_k, \mathcal{T}_k) \le k$ for all $k \ge 2$.
- `Papers.arxiv_2109_00734.section_five_exact_small`,
  `Papers.arxiv_2109_00734.section_five_asymptotic_bounds`, and
  `Papers.arxiv_2109_00734.section_five_sqrt_lower_bound`: exact values for $1 \le k \le 6$ and
  combined lower/upper bounds for $k \ge 7$.

## Source correspondence

Corresponds to Sections 4 and 5 of `main.tex` (`arXiv:2109.00734v1`,
lines 558–897):
- ``: `lemma_four_bipartite_trail`.
- ``: `figure_five_cycle_in_bipartite`.
- ``: `theorem_two_upper_bound`.
- `\section{Conclusion}`: `section_five_exact_small`, `section_five_asymptotic_bounds`,
  `section_five_sqrt_lower_bound`.

## Formalization Notes

None in the stated theorems.
-/

public section

namespace Papers.arxiv_2109_00734

open SimpleGraph

/-! ### 1. Bipartite Trail Extraction and Small Cycle Lemma -/

section BipartiteAndCycle

private lemma sym2_eq_of_mem_of_ne' {α : Type*} {e : Sym2 α} {a b : α}
    (hne : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hne, rfl, Sym2.eq_swap, absurd rfl hne]

private lemma card_edgeFinset_bipartite_deg_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB_disj : Disjoint A B)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hB : ∀ b ∈ B, G.degree b = 2) :
    G.edgeFinset.card = 2 * B.card := by
  classical
  have hdisj : (B : Set V).PairwiseDisjoint fun b ↦ G.incidenceFinset b := by
    intro b₁ hb₁ b₂ hb₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset] at he₁ he₂
      have he_eq := sym2_eq_of_mem_of_ne' hne he₁.2 he₂.2
      have hadj : G.Adj b₁ b₂ := G.mem_edgeSet.mp (he_eq ▸ he₁.1)
      rcases hbip hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hAB_disj h1 hb₁
      · exact Finset.disjoint_left.mp hAB_disj h2 hb₂
  have hbi : B.biUnion (fun b ↦ G.incidenceFinset b) = G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨b, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ x y =>
      rcases hbip he with ⟨_, hyB⟩ | ⟨hxB, _⟩
      · exact ⟨y, hyB, he, by simp⟩
      · exact ⟨x, hxB, he, by simp⟩
  rw [← hbi, Finset.card_biUnion hdisj]
  calc ∑ b ∈ B, (G.incidenceFinset b).card
      = ∑ b ∈ B, G.degree b := Finset.sum_congr rfl fun b _ ↦ G.card_incidenceFinset_eq_degree b
    _ = ∑ _b ∈ B, 2 := Finset.sum_congr rfl hB
    _ = 2 * B.card := by simp [mul_comm]

private lemma isEulerian_length_eq_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsEulerian) :
    p.length = G.edgeFinset.card := by
  rw [← hp.edgesFinset_eq]
  change p.length = Multiset.card (Multiset.ofList p.edges)
  simp

private lemma bipartite_deg_two_activeConnected_of_nonempty {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB_union : A ∪ B = Finset.univ) (hAB_disj : Disjoint A B)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : A.card = 3) (hB : ∀ b ∈ B, G.degree b = 2) (hBne : B.Nonempty) :
    G.IsActiveConnected ∧ ∃ a₁ ∈ A, ¬ G.IsIsolated a₁ := by
  obtain ⟨b₀, hb₀⟩ := hBne
  by_cases hiso : ∃ a₃ ∈ A, G.degree a₃ = 0
  · obtain ⟨a₃, ha₃, hdeg₃⟩ := hiso
    have hAer_card : (A.erase a₃).card = 2 := by rw [Finset.card_erase_of_mem ha₃, hA]
    obtain ⟨a₁, ha₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₃).card)
    have ha₁A : a₁ ∈ A := Finset.mem_of_mem_erase ha₁_er
    have hnbr_eq : ∀ b ∈ B, G.neighborFinset b = A.erase a₃ := fun b hb ↦ by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rw [SimpleGraph.mem_neighborFinset] at hx
        rcases hbip hx with ⟨hxA, _⟩ | ⟨_, hxA⟩
        · exact False.elim (Finset.disjoint_left.mp hAB_disj hxA hb)
        · have hx_ne : x ≠ a₃ := fun h ↦ by
            subst h
            have hp : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨b, hx.symm⟩
            omega
          exact Finset.mem_erase.mpr ⟨hx_ne, hxA⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hB b hb, hAer_card]
    have hba₁ : ∀ b ∈ B, G.Adj b a₁ := fun b hb ↦
      (SimpleGraph.mem_neighborFinset G b a₁).mp (hnbr_eq b hb ▸ ha₁_er)
    have hreach_a1 : ∀ v : V, ¬ G.IsIsolated v → G.Reachable v a₁ := fun v hv ↦ by
      rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ v) with hvA | hvB
      · have hv_ne : v ≠ a₃ := fun h ↦ by
          subst h
          obtain ⟨w, hvw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr hv
          have hp : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩
          omega
        have hv_er : v ∈ A.erase a₃ := Finset.mem_erase.mpr ⟨hv_ne, hvA⟩
        have hb0v : G.Adj b₀ v :=
          (SimpleGraph.mem_neighborFinset G b₀ v).mp (hnbr_eq b₀ hb₀ ▸ hv_er)
        exact hb0v.symm.reachable.trans (hba₁ b₀ hb₀).reachable
      · exact (hba₁ v hvB).reachable
    refine ⟨?_, a₁, ha₁A, fun h ↦ h b₀ (hba₁ b₀ hb₀).symm⟩
    rw [SimpleGraph.isActiveConnected_iff]
    exact fun u v hu hv ↦ (hreach_a1 u hu).trans (hreach_a1 v hv).symm
  · push Not at hiso
    have hdeg_pos : ∀ a ∈ A, 0 < G.degree a := fun a ha ↦ Nat.pos_of_ne_zero (hiso a ha)
    have hnbr0_card : (G.neighborFinset b₀).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hB b₀ hb₀]
    obtain ⟨a₁, a₂, ha₁₂, hnbr0⟩ := Finset.card_eq_two.mp hnbr0_card
    have ha₁_nbr : a₁ ∈ G.neighborFinset b₀ := hnbr0 ▸ Finset.mem_insert_self a₁ {a₂}
    have ha₂_nbr : a₂ ∈ G.neighborFinset b₀ :=
      hnbr0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have hb₀a₁ : G.Adj b₀ a₁ := (SimpleGraph.mem_neighborFinset G b₀ a₁).mp ha₁_nbr
    have hb₀a₂ : G.Adj b₀ a₂ := (SimpleGraph.mem_neighborFinset G b₀ a₂).mp ha₂_nbr
    have ha₁A : a₁ ∈ A := by
      rcases hbip hb₀a₁ with ⟨hb₀A, _⟩ | ⟨_, ha₁A⟩
      · exact False.elim (Finset.disjoint_left.mp hAB_disj hb₀A hb₀)
      · exact ha₁A
    have ha₂A : a₂ ∈ A := by
      rcases hbip hb₀a₂ with ⟨hb₀A, _⟩ | ⟨_, ha₂A⟩
      · exact False.elim (Finset.disjoint_left.mp hAB_disj hb₀A hb₀)
      · exact ha₂A
    have hpair_sub : ({a₁, a₂} : Finset V) ⊆ A :=
      Finset.insert_subset_iff.mpr ⟨ha₁A, Finset.singleton_subset_iff.mpr ha₂A⟩
    have hsdiff_card : (A \ {a₁, a₂}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, hA, Finset.card_pair ha₁₂]
    obtain ⟨a₃, ha₃_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have ha₃_mem : a₃ ∈ A \ {a₁, a₂} := ha₃_eq ▸ Finset.mem_singleton_self a₃
    have ha₃A : a₃ ∈ A := (Finset.mem_sdiff.mp ha₃_mem).1
    have ha₃_not : a₃ ∉ ({a₁, a₂} : Finset V) := (Finset.mem_sdiff.mp ha₃_mem).2
    have hA_eq : ({a₁, a₂, a₃} : Finset V) = A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.insert_subset_iff.mpr ⟨ha₁A, Finset.insert_subset_iff.mpr
          ⟨ha₂A, Finset.singleton_subset_iff.mpr ha₃A⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₃_not
        rw [Finset.card_insert_of_notMem (by simp [ha₁₂, Ne.symm ha₃_not.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm ha₃_not.2]), Finset.card_singleton, hA]
    obtain ⟨b', ha₃b'⟩ := (G.degree_pos_iff_exists_adj a₃).mp (hdeg_pos a₃ ha₃A)
    have hb'B : b' ∈ B := by
      rcases hbip ha₃b' with ⟨_, hb'B⟩ | ⟨ha₃B, _⟩
      · exact hb'B
      · exact False.elim (Finset.disjoint_left.mp hAB_disj ha₃A ha₃B)
    have ha₃_nbr' : a₃ ∈ G.neighborFinset b' :=
      (SimpleGraph.mem_neighborFinset G b' a₃).mpr ha₃b'.symm
    have her_card : ((G.neighborFinset b').erase a₃).card = 1 := by
      rw [Finset.card_erase_of_mem ha₃_nbr', SimpleGraph.card_neighborFinset_eq_degree, hB b' hb'B]
    obtain ⟨a', ha'_eq⟩ := Finset.card_eq_one.mp her_card
    have ha'_mem : a' ∈ (G.neighborFinset b').erase a₃ := ha'_eq ▸ Finset.mem_singleton_self a'
    have ha'_ne : a' ≠ a₃ := (Finset.mem_erase.mp ha'_mem).1
    have hb'a' : G.Adj b' a' :=
      (SimpleGraph.mem_neighborFinset G b' a').mp (Finset.mem_of_mem_erase ha'_mem)
    have ha'A : a' ∈ A := by
      rcases hbip hb'a' with ⟨hb'A, _⟩ | ⟨_, ha'A⟩
      · exact False.elim (Finset.disjoint_left.mp hAB_disj hb'A hb'B)
      · exact ha'A
    have ha'12 : a' = a₁ ∨ a' = a₂ := by
      have hm : a' ∈ ({a₁, a₂, a₃} : Finset V) := hA_eq ▸ ha'A
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, absurd rfl ha'_ne]
    have hr12 : G.Reachable a₁ a₂ := hb₀a₁.symm.reachable.trans hb₀a₂.reachable
    have hr31 : G.Reachable a₃ a₁ := by
      have hr3' : G.Reachable a₃ a' := ha₃b'.reachable.trans hb'a'.reachable
      rcases ha'12 with rfl | rfl
      · exact hr3'
      · exact hr3'.trans hr12.symm
    have hreachA : ∀ a ∈ A, G.Reachable a a₁ := fun a ha ↦ by
      have hm : a ∈ ({a₁, a₂, a₃} : Finset V) := hA_eq ▸ ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [SimpleGraph.Reachable.rfl, hr12.symm, hr31]
    have hreach_all : ∀ v : V, G.Reachable v a₁ := fun v ↦ by
      rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ v) with hvA | hvB
      · exact hreachA v hvA
      · have hp : 0 < G.degree v := by rw [hB v hvB]; decide
        obtain ⟨a, hva⟩ := (G.degree_pos_iff_exists_adj v).mp hp
        have haA : a ∈ A := by
          rcases hbip hva with ⟨hvA, _⟩ | ⟨_, haA⟩
          · exact False.elim (Finset.disjoint_left.mp hAB_disj hvA hvB)
          · exact haA
        exact hva.reachable.trans (hreachA a haA)
    refine ⟨?_, a₁, ha₁A, fun h ↦ h b₀ hb₀a₁.symm⟩
    rw [SimpleGraph.isActiveConnected_iff]
    exact fun u v _ _ ↦ (hreach_all u).trans (hreach_all v).symm

/-- In a bipartite graph $G$ with parts $A$ and $B$ where $|A| = 3$ and every vertex of $B$ has
degree $2$, $G$ contains a trail of length $2|B|$ whose both endpoints belong to $A$. -/
theorem lemma_four_bipartite_trail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB_union : A ∪ B = Finset.univ) (hAB_disj : Disjoint A B)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : A.card = 3) (hB : ∀ b ∈ B, G.degree b = 2) :
    ∃ (s t : V) (p : G.Walk s t), s ∈ A ∧ t ∈ A ∧ p.IsTrail ∧ p.length = 2 * B.card := by
  by_cases hBne : B.Nonempty
  · have hedge := card_edgeFinset_bipartite_deg_two hAB_disj hbip hB
    have hodd_sub : G.oddDegreeFinset ⊆ A := fun v hv ↦ by
      rw [SimpleGraph.mem_oddDegreeFinset] at hv
      rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ v) with hvA | hvB
      · exact hvA
      · rw [hB v hvB] at hv; exact False.elim (Nat.not_even_iff_odd.mpr hv ⟨1, rfl⟩)
    have hodd_le3 : G.oddDegreeFinset.card ≤ 3 :=
      (Finset.card_le_card hodd_sub).trans_eq hA
    have hodd_ev : Even G.oddDegreeFinset.card := G.even_card_oddDegreeFinset
    have hodd_cases : G.oddDegreeFinset.card = 0 ∨ G.oddDegreeFinset.card = 2 := by
      obtain ⟨m, hm⟩ := hodd_ev; omega
    obtain ⟨hact, a₁, ha₁A, ha₁_act⟩ :=
      bipartite_deg_two_activeConnected_of_nonempty hAB_union hAB_disj hbip hA hB hBne
    rcases hodd_cases with h0 | h2
    · have heven : ∀ w : V, Even (G.degree w) := fun w ↦ by
        rw [← Nat.not_odd_iff_even, ← SimpleGraph.mem_oddDegreeFinset G w]
        rw [Finset.card_eq_zero] at h0
        simp [h0]
      obtain ⟨p, hp⟩ := (SimpleGraph.exists_closed_isEulerian_iff (G := G) (u := a₁)).mpr
        ⟨hact, heven, Or.inr ha₁_act⟩
      exact ⟨a₁, a₁, p, ha₁A, ha₁A, hp.isTrail,
        (isEulerian_length_eq_card_edgeFinset hp).trans hedge⟩
    · obtain ⟨s, t, hne, hpair⟩ := Finset.card_eq_two.mp h2
      have hsA : s ∈ A := hodd_sub (hpair ▸ Finset.mem_insert_self s {t})
      have htA : t ∈ A := hodd_sub (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
      have hset : {w : V | Odd (G.degree w)} = {s, t} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← SimpleGraph.mem_oddDegreeFinset G w, hpair, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨p, hp⟩ := (SimpleGraph.exists_open_isEulerian_iff (G := G) hne).mpr ⟨hact, hset⟩
      exact ⟨s, t, p, hsA, htA, hp.isTrail,
        (isEulerian_length_eq_card_edgeFinset hp).trans hedge⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    obtain ⟨a₁, ha₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨a₁, a₁, Walk.nil, ha₁A, ha₁A, Walk.IsTrail.nil, by simp [hBne]⟩

private lemma exists_bipartite_trail_of_two_le {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Finset V}
    (hAB_disj : Disjoint A B) (hA : A.card = 3)
    (hadj : ∀ b ∈ B, 2 ≤ (A.filter (fun a ↦ H.Adj b a)).card) :
    ∃ (s t : V) (p : H.Walk s t),
      s ∈ A ∧ t ∈ A ∧ p.IsTrail ∧ p.length = 2 * B.card ∧
      (∀ e ∈ p.edges, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)) := by
  classical
  let V' : Type _ := ↥((A ∪ B : Finset V) : Set V)
  let N : V → Finset V := fun b ↦
    if hb : b ∈ B then (Finset.exists_subset_card_eq (hadj b hb)).choose else ∅
  have hN_sub : ∀ b ∈ B, N b ⊆ A.filter (fun a ↦ H.Adj b a) := fun b hb ↦ by
    dsimp only [N]
    split_ifs
    exact (Finset.exists_subset_card_eq (hadj b hb)).choose_spec.1
  have hN_card : ∀ b ∈ B, (N b).card = 2 := fun b hb ↦ by
    dsimp only [N]
    split_ifs
    exact (Finset.exists_subset_card_eq (hadj b hb)).choose_spec.2
  let G' : SimpleGraph V' :=
    { Adj := fun x y ↦ (x.1 ∈ A ∧ y.1 ∈ B ∧ x.1 ∈ N y.1) ∨ (x.1 ∈ B ∧ y.1 ∈ A ∧ y.1 ∈ N x.1)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
        (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hA', hB', _⟩ | ⟨hB', hA', _⟩
        · exact Finset.disjoint_left.mp hAB_disj hA' hB'
        · exact Finset.disjoint_left.mp hAB_disj hA' hB'⟩ }
  let A' : Finset V' := Finset.univ.filter fun x ↦ x.1 ∈ A
  let B' : Finset V' := Finset.univ.filter fun x ↦ x.1 ∈ B
  have hA'B'_union : A' ∪ B' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩)
  have hA'B'_disj : Disjoint A' B' := Finset.disjoint_filter.mpr fun x _ hxA hxB ↦
    Finset.disjoint_left.mp hAB_disj hxA hxB
  have hA'_card : A'.card = 3 := by
    rw [← hA]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦ ?_
    exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hB'_card : B'.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun b hb ↦ ?_
    exact ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hB'_deg : ∀ b ∈ B', G'.degree b = 2 := fun b hb ↦ by
    have hbB : b.1 ∈ B := (Finset.mem_filter.mp hb).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hN_card b.1 hbB]
    refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun a ha ↦ ?_
    · rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨hbA, _, _⟩ | ⟨_, _, hyN⟩
      · exact False.elim (Finset.disjoint_left.mp hAB_disj hbA hbB)
      · exact hyN
    · have haA : a ∈ A := (Finset.mem_filter.mp (hN_sub b.1 hbB ha)).1
      exact ⟨⟨a, Finset.mem_union_left B haA⟩,
        (SimpleGraph.mem_neighborFinset G' b ⟨a, Finset.mem_union_left B haA⟩).mpr
          (Or.inr ⟨hbB, haA, ha⟩), rfl⟩
  have hbip' : ∀ ⦃u v : V'⦄, G'.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A') :=
    fun u v h ↦ by
      rcases h with ⟨huA, hvB, _⟩ | ⟨huB, hvA, _⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩
  obtain ⟨s', t', p', hs', ht', hp'_tr, hp'_len⟩ :=
    lemma_four_bipartite_trail hA'B'_union hA'B'_disj hbip' hA'_card hB'_deg
  let f : G' →g H :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y h
        rcases h with ⟨_, hyB, hxN⟩ | ⟨hxB, _, hyN⟩
        · exact ((Finset.mem_filter.mp (hN_sub y.1 hyB hxN)).2).symm
        · exact (Finset.mem_filter.mp (hN_sub x.1 hxB hyN)).2 }
  refine ⟨s'.1, t'.1, p'.map f, (Finset.mem_filter.mp hs').2, (Finset.mem_filter.mp ht').2,
    hp'_tr.map Subtype.val_injective, by simpa [hB'_card] using hp'_len, fun e he ↦ ?_⟩
  rw [Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  induction e' using Sym2.ind with | _ u' v' =>
    have hadj' : G'.Adj u' v' := p'.adj_of_mem_edges he'
    rcases hadj' with ⟨huA, hvB, _⟩ | ⟨huB, hvA, _⟩
    · exact ⟨u'.1, huA, v'.1, hvB, rfl⟩
    · exact ⟨v'.1, hvA, u'.1, huB, Sym2.eq_swap⟩

private lemma bipartite_two_trail {V : Type*}
    {H : SimpleGraph V} {a₁ a₂ : V} (hne : a₁ ≠ a₂) {B : Finset V}
    (ha₁ : a₁ ∉ B) (ha₂ : a₂ ∉ B) (hadj : ∀ b ∈ B, H.Adj a₁ b ∧ H.Adj a₂ b) :
    ∃ (t : V) (p : H.Walk a₁ t),
      (t = a₁ ∨ t = a₂) ∧ p.IsTrail ∧ p.length = 2 * B.card ∧
      (∀ e ∈ p.edges, ∃ b ∈ B, e = s(a₁, b) ∨ e = s(a₂, b)) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨a₁, Walk.nil, Or.inl rfl, Walk.IsTrail.nil, by simp, by simp⟩
  | @insert b B' hb ih =>
    have hb_mem : b ∈ insert b B' := Finset.mem_insert_self b B'
    have hsub : B' ⊆ insert b B' := Finset.subset_insert b B'
    obtain ⟨t, p, ht, hp, hlen, hedges⟩ :=
      ih (fun h ↦ ha₁ (hsub h)) (fun h ↦ ha₂ (hsub h)) (fun x hx ↦ hadj x (hsub hx))
    obtain ⟨h1b, h2b⟩ := hadj b hb_mem
    have hnot1 : s(a₁, b) ∉ p.edges := fun hm ↦ by
      obtain ⟨b', hb'B, hEq⟩ := hedges _ hm
      rcases hEq with hEq | hEq
      · rcases Sym2.eq_iff.mp hEq with ⟨_, hbb'⟩ | ⟨h1b', _⟩
        · exact hb (hbb' ▸ hb'B)
        · exact ha₁ (hsub (h1b'.symm ▸ hb'B))
      · rcases Sym2.eq_iff.mp hEq with ⟨h12, _⟩ | ⟨h1b', _⟩
        · exact hne h12
        · exact ha₁ (hsub (h1b'.symm ▸ hb'B))
    have hnot2 : s(a₂, b) ∉ p.edges := fun hm ↦ by
      obtain ⟨b', hb'B, hEq⟩ := hedges _ hm
      rcases hEq with hEq | hEq
      · rcases Sym2.eq_iff.mp hEq with ⟨h21, _⟩ | ⟨h2b', _⟩
        · exact hne h21.symm
        · exact ha₂ (hsub (h2b'.symm ▸ hb'B))
      · rcases Sym2.eq_iff.mp hEq with ⟨_, hbb'⟩ | ⟨h2b', _⟩
        · exact hb (hbb' ▸ hb'B)
        · exact ha₂ (hsub (h2b'.symm ▸ hb'B))
    have h1_ne : a₁ ≠ b := fun h ↦ ha₁ (h ▸ hb_mem)
    have h2_ne : a₂ ≠ b := fun h ↦ ha₂ (h ▸ hb_mem)
    rcases ht with ht1 | ht2
    · let p₁ : H.Walk a₁ a₁ := p.copy rfl ht1
      let q : H.Walk a₁ a₂ := Walk.cons h1b (Walk.cons h2b.symm Walk.nil)
      have hq : q.IsTrail := by simp [q, h1_ne, hne]
      have hdisj : p₁.edges.Disjoint q.edges := by
        intro e hep heq
        rw [Walk.edges_copy] at hep
        simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with rfl | rfl
        · exact hnot1 hep
        · rw [Sym2.eq_swap] at hep; exact hnot2 hep
      refine ⟨a₂, p₁.append q, Or.inr rfl, (Walk.isTrail_append _ _).mpr ⟨by simpa [p₁], hq, hdisj⟩,
        ?_, fun e he ↦ ?_⟩
      · rw [Walk.length_append, Walk.length_copy, hlen, Finset.card_insert_of_notMem hb]
        simp [q]; omega
      · rw [Walk.edges_append, Walk.edges_copy, List.mem_append] at he
        rcases he with hep | heq
        · obtain ⟨b', hb', hEq⟩ := hedges e hep
          exact ⟨b', hsub hb', hEq⟩
        · simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at heq
          rcases heq with rfl | rfl
          · exact ⟨b, hb_mem, Or.inl rfl⟩
          · exact ⟨b, hb_mem, Or.inr Sym2.eq_swap⟩
    · let p₂ : H.Walk a₁ a₂ := p.copy rfl ht2
      let q : H.Walk a₂ a₁ := Walk.cons h2b (Walk.cons h1b.symm Walk.nil)
      have hq : q.IsTrail := by simp [q, h2_ne, hne.symm]
      have hdisj : p₂.edges.Disjoint q.edges := by
        intro e hep heq
        rw [Walk.edges_copy] at hep
        simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with rfl | rfl
        · exact hnot2 hep
        · rw [Sym2.eq_swap] at hep; exact hnot1 hep
      refine ⟨a₁, p₂.append q, Or.inl rfl, (Walk.isTrail_append _ _).mpr ⟨by simpa [p₂], hq, hdisj⟩,
        ?_, fun e he ↦ ?_⟩
      · rw [Walk.length_append, Walk.length_copy, hlen, Finset.card_insert_of_notMem hb]
        simp [q]; omega
      · rw [Walk.edges_append, Walk.edges_copy, List.mem_append] at he
        rcases he with hep | heq
        · obtain ⟨b', hb', hEq⟩ := hedges e hep
          exact ⟨b', hsub hb', hEq⟩
        · simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at heq
          rcases heq with rfl | rfl
          · exact ⟨b, hb_mem, Or.inr rfl⟩
          · exact ⟨b, hb_mem, Or.inl Sym2.eq_swap⟩

private lemma finset_card_eq_three {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, s', has', hs_eq, hs'_card⟩ := Finset.card_eq_succ.mp hs
  obtain ⟨b, c, hbc, hs'_eq⟩ := Finset.card_eq_two.mp hs'_card
  have hab : a ≠ b := fun h ↦ has' (h ▸ hs'_eq ▸ Finset.mem_insert_self b {c})
  have hac : a ≠ c :=
    fun h ↦ has' (h ▸ hs'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  exact ⟨a, b, c, hab, hac, hbc, by rw [← hs_eq, hs'_eq]⟩

private lemma cycle_four_of_subset_two {V : Type*}
    {G : SimpleGraph V} {A B S : Finset V} (hAB_disj : Disjoint A B)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hbne : b₁ ≠ b₂)
    (hSA : S ⊆ A) (hS2 : S.card = 2)
    (h1 : ∀ a ∈ S, G.Adj b₁ a) (h2 : ∀ a ∈ S, G.Adj b₂ a) :
    ∃ (u₀ : V) (c : G.Walk u₀ u₀),
      u₀ ∈ B ∧ c.IsCycle ∧
        (∀ e ∈ c.edges, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)) ∧
        (c.length = 4 ∨ c.length = 6) := by
  classical
  obtain ⟨x, y, hxy, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hxS : x ∈ S := hS_eq ▸ Finset.mem_insert_self x {y}
  have hyS : y ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hxA : x ∈ A := hSA hxS
  have hyA : y ∈ A := hSA hyS
  have hxb1 : x ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hAB_disj hxA (h ▸ hb₁)
  have hxb2 : x ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hAB_disj hxA (h ▸ hb₂)
  have hyb1 : y ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hAB_disj hyA (h ▸ hb₁)
  have hyb2 : y ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hAB_disj hyA (h ▸ hb₂)
  let q : G.Walk x b₁ :=
    Walk.cons (h2 x hxS).symm (Walk.cons (h2 y hyS) (Walk.cons (h1 y hyS).symm Walk.nil))
  let c : G.Walk b₁ b₁ := Walk.cons (h1 x hxS) q
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_self, and_true]
    exact ⟨⟨hxb2, hxy, hxb1⟩, ⟨hyb2.symm, hbne.symm⟩, hyb1⟩
  have hc_cyc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [c] using hq_path, by simp [c, q]⟩
  refine ⟨b₁, c, hb₁, hc_cyc, fun e he ↦ ?_, Or.inl rfl⟩
  simp only [c, q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨x, hxA, b₁, hb₁, Sym2.eq_swap⟩
  · exact ⟨x, hxA, b₂, hb₂, rfl⟩
  · exact ⟨y, hyA, b₂, hb₂, Sym2.eq_swap⟩
  · exact ⟨y, hyA, b₁, hb₁, rfl⟩

/-- If $A$ and $B$ are disjoint 3-element vertex sets and every $b \in B$ is adjacent to at least
two vertices in $A$, then $G$ contains a 4-cycle or 6-cycle whose edges all join $A$ and $B$. -/
theorem figure_five_cycle_in_bipartite {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB_disj : Disjoint A B) (hA : A.card = 3) (hB : B.card = 3)
    (hadj : ∀ b ∈ B, 2 ≤ (A.filter (fun a ↦ G.Adj b a)).card) :
    ∃ (u₀ : V) (c : G.Walk u₀ u₀),
      u₀ ∈ B ∧ c.IsCycle ∧
        (∀ e ∈ c.edges, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)) ∧
        (c.length = 4 ∨ c.length = 6) := by
  classical
  obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hB_eq⟩ := finset_card_eq_three hB
  have hb1 : b₁ ∈ B := hB_eq ▸ Finset.mem_insert_self b₁ {b₂, b₃}
  have hb2 : b₂ ∈ B := hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b₂ {b₃})
  have hb3 : b₃ ∈ B :=
    hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₃))
  obtain ⟨S₁, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (hadj b₁ hb1)
  obtain ⟨S₂, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (hadj b₂ hb2)
  obtain ⟨S₃, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (hadj b₃ hb3)
  have hS1A : S₁ ⊆ A := hS1_sub.trans (Finset.filter_subset _ _)
  have hS2A : S₂ ⊆ A := hS2_sub.trans (Finset.filter_subset _ _)
  have hS3A : S₃ ⊆ A := hS3_sub.trans (Finset.filter_subset _ _)
  have hS1_adj : ∀ a ∈ S₁, G.Adj b₁ a := fun a ha ↦ (Finset.mem_filter.mp (hS1_sub ha)).2
  have hS2_adj : ∀ a ∈ S₂, G.Adj b₂ a := fun a ha ↦ (Finset.mem_filter.mp (hS2_sub ha)).2
  have hS3_adj : ∀ a ∈ S₃, G.Adj b₃ a := fun a ha ↦ (Finset.mem_filter.mp (hS3_sub ha)).2
  by_cases h12 : S₁ = S₂
  · exact cycle_four_of_subset_two hAB_disj hb1 hb2 hb12 hS1A hS1_card hS1_adj (h12 ▸ hS2_adj)
  · by_cases h13 : S₁ = S₃
    · exact cycle_four_of_subset_two hAB_disj hb1 hb3 hb13 hS1A hS1_card hS1_adj (h13 ▸ hS3_adj)
    · by_cases h23 : S₂ = S₃
      · exact cycle_four_of_subset_two hAB_disj hb2 hb3 hb23 hS2A hS2_card hS2_adj (h23 ▸ hS3_adj)
      · obtain ⟨c₁, hc1_eq⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hS1A, hA, hS1_card])
        obtain ⟨c₂, hc2_eq⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hS2A, hA, hS2_card])
        obtain ⟨c₃, hc3_eq⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hS3A, hA, hS3_card])
        have hc1A : c₁ ∈ A := (Finset.mem_sdiff.mp (hc1_eq ▸ Finset.mem_singleton_self c₁)).1
        have hc2A : c₂ ∈ A := (Finset.mem_sdiff.mp (hc2_eq ▸ Finset.mem_singleton_self c₂)).1
        have hc3A : c₃ ∈ A := (Finset.mem_sdiff.mp (hc3_eq ▸ Finset.mem_singleton_self c₃)).1
        have hc1_mem : ∀ a ∈ A, a ≠ c₁ → a ∈ S₁ := fun a ha hne ↦ by
          by_contra hnot
          have hs := Finset.mem_sdiff.mpr ⟨ha, hnot⟩
          rw [hc1_eq, Finset.mem_singleton] at hs; exact hne hs
        have hc2_mem : ∀ a ∈ A, a ≠ c₂ → a ∈ S₂ := fun a ha hne ↦ by
          by_contra hnot
          have hs := Finset.mem_sdiff.mpr ⟨ha, hnot⟩
          rw [hc2_eq, Finset.mem_singleton] at hs; exact hne hs
        have hc3_mem : ∀ a ∈ A, a ≠ c₃ → a ∈ S₃ := fun a ha hne ↦ by
          by_contra hnot
          have hs := Finset.mem_sdiff.mpr ⟨ha, hnot⟩
          rw [hc3_eq, Finset.mem_singleton] at hs; exact hne hs
        have hc1_not : c₁ ∉ S₁ := (Finset.mem_sdiff.mp (hc1_eq ▸ Finset.mem_singleton_self c₁)).2
        have hc2_not : c₂ ∉ S₂ := (Finset.mem_sdiff.mp (hc2_eq ▸ Finset.mem_singleton_self c₂)).2
        have hc3_not : c₃ ∉ S₃ := (Finset.mem_sdiff.mp (hc3_eq ▸ Finset.mem_singleton_self c₃)).2
        have hc12 : c₁ ≠ c₂ := fun h ↦ h12 (Finset.ext fun a ↦ by
          by_cases ha : a ∈ A
          · by_cases hac : a = c₁
            · subst hac; simp [hc1_not, h ▸ hc2_not]
            · simp [hc1_mem a ha hac, hc2_mem a ha (h ▸ hac)]
          · exact iff_of_false (fun hm ↦ ha (hS1A hm)) (fun hm ↦ ha (hS2A hm)))
        have hc13 : c₁ ≠ c₃ := fun h ↦ h13 (Finset.ext fun a ↦ by
          by_cases ha : a ∈ A
          · by_cases hac : a = c₁
            · subst hac; simp [hc1_not, h ▸ hc3_not]
            · simp [hc1_mem a ha hac, hc3_mem a ha (h ▸ hac)]
          · exact iff_of_false (fun hm ↦ ha (hS1A hm)) (fun hm ↦ ha (hS3A hm)))
        have hc23 : c₂ ≠ c₃ := fun h ↦ h23 (Finset.ext fun a ↦ by
          by_cases ha : a ∈ A
          · by_cases hac : a = c₂
            · subst hac; simp [hc2_not, h ▸ hc3_not]
            · simp [hc2_mem a ha hac, hc3_mem a ha (h ▸ hac)]
          · exact iff_of_false (fun hm ↦ ha (hS2A hm)) (fun hm ↦ ha (hS3A hm)))
        have h12' : G.Adj b₁ c₂ := hS1_adj c₂ (hc1_mem c₂ hc2A hc12.symm)
        have h32' : G.Adj c₂ b₃ := (hS3_adj c₂ (hc3_mem c₂ hc2A hc23)).symm
        have h31' : G.Adj b₃ c₁ := hS3_adj c₁ (hc3_mem c₁ hc1A hc13)
        have h21' : G.Adj c₁ b₂ := (hS2_adj c₁ (hc2_mem c₁ hc1A hc12)).symm
        have h23' : G.Adj b₂ c₃ := hS2_adj c₃ (hc2_mem c₃ hc3A hc23.symm)
        have h13' : G.Adj c₃ b₁ := (hS1_adj c₃ (hc1_mem c₃ hc3A hc13.symm)).symm
        have hdisj_pt : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
          fun a ha b hb h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
        let q : G.Walk c₂ b₁ := Walk.cons h32'
          (Walk.cons h31' (Walk.cons h21' (Walk.cons h23' (Walk.cons h13' Walk.nil))))
        let c : G.Walk b₁ b₁ := Walk.cons h12' q
        have hq_path : q.IsPath := by
          rw [Walk.isPath_def]
          simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_self,
            and_true]
          refine ⟨⟨hdisj_pt c₂ hc2A b₃ hb3, hc12.symm, hdisj_pt c₂ hc2A b₂ hb2, hc23,
              hdisj_pt c₂ hc2A b₁ hb1⟩,
            ⟨(hdisj_pt c₁ hc1A b₃ hb3).symm, hb23.symm, (hdisj_pt c₃ hc3A b₃ hb3).symm, hb13.symm⟩,
            ⟨hdisj_pt c₁ hc1A b₂ hb2, hc13, hdisj_pt c₁ hc1A b₁ hb1⟩,
            ⟨(hdisj_pt c₃ hc3A b₂ hb2).symm, hb12.symm⟩,
            hdisj_pt c₃ hc3A b₁ hb1⟩
        have hc_cyc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          ⟨by simpa [c] using hq_path, by simp [c, q]⟩
        refine ⟨b₁, c, hb1, hc_cyc, fun e he ↦ ?_, Or.inr rfl⟩
        simp only [c, q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨c₂, hc2A, b₁, hb1, Sym2.eq_swap⟩
        · exact ⟨c₂, hc2A, b₃, hb3, rfl⟩
        · exact ⟨c₁, hc1A, b₃, hb3, Sym2.eq_swap⟩
        · exact ⟨c₁, hc1A, b₂, hb2, rfl⟩
        · exact ⟨c₃, hc3A, b₂, hb2, Sym2.eq_swap⟩
        · exact ⟨c₃, hc3A, b₁, hb1, rfl⟩

end BipartiteAndCycle

/-! ### 2. Inductive Step Helpers for the Upper Bound -/

section UpperBoundHelpers

private lemma sum_toFinset_count {α : Type*} [DecidableEq α] (l : List α) :
    ∑ x ∈ l.toFinset, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · have hto : (a :: t).toFinset = t.toFinset := by ext x; simp [ha]
      rw [hto, ← Finset.add_sum_erase t.toFinset _ (List.mem_toFinset.mpr ha)]
      have hsum1 : ∑ x ∈ t.toFinset.erase a, (a :: t).count x =
          ∑ x ∈ t.toFinset.erase a, t.count x :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [Ne.symm (Finset.mem_erase.mp hx).1]
      have hsum2 := Finset.add_sum_erase t.toFinset (fun x ↦ t.count x)
        (List.mem_toFinset.mpr ha)
      rw [List.count_cons_self, hsum1]
      simp only [List.length_cons]
      omega
    · have hto : (a :: t).toFinset = insert a t.toFinset := by ext x; simp
      rw [hto, Finset.sum_insert (mt List.mem_toFinset.mp ha)]
      have hsum1 : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : a ≠ x := fun h ↦ ha (h ▸ List.mem_toFinset.mp hx)
          simp [hne]
      have h0 : t.count a = 0 := List.count_eq_zero.mpr ha
      rw [List.count_cons_self, h0, hsum1, ih, List.length_cons]
      omega

private lemma card_toFinset_filter_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = l.countP (fun x ↦ decide (p x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hto : (a :: t).toFinset = insert a t.toFinset := by ext x; simp
    rw [hto, Finset.filter_insert, List.countP_cons]
    by_cases hp : p a
    · simp [hp, Finset.card_insert_of_notMem
        (fun h ↦ hl.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)), ih hl.2]
    · simp [hp, ih hl.2]

private lemma subwalk_between_of_mem_support {V : Type*}
    {G : SimpleGraph V} {u v : V} (T : G.Walk u v) {a b : V}
    (ha : a ∈ T.support) (hb : b ∈ T.support) (hab : a ≠ b) :
    ∃ (a' b' : V) (Q : G.Walk a' b'),
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧ Q.IsSubwalk T := by
  classical
  have aux : ∀ {x y : V} (hx : x ∈ T.support) (hy : y ∈ T.support),
      T.support.idxOf x < T.support.idxOf y →
      ∃ Q : G.Walk x y, Q.IsSubwalk T := fun {x y} hx hy hlt ↦ by
    have hidx_y : T.support.idxOf y < T.support.length := List.idxOf_lt_length_of_mem hy
    have hy_drop : y ∈ (T.dropUntil x hx).support := by
      rw [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min,
        Nat.min_eq_left (by rw [Walk.length_support] at hidx_y; omega)]
      refine List.mem_iff_getElem.mpr ⟨T.support.idxOf y - T.support.idxOf x, ?_, ?_⟩
      · rw [List.length_drop]; omega
      · rw [List.getElem_drop]
        convert List.getElem_idxOf hidx_y using 2
        omega
    exact ⟨(T.dropUntil x hx).takeUntil y hy_drop,
      (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)⟩
  rcases Nat.lt_trichotomy (T.support.idxOf a) (T.support.idxOf b) with hlt | heq | hgt
  · obtain ⟨Q, hQ⟩ := aux ha hb hlt
    exact ⟨a, b, Q, Or.inl ⟨rfl, rfl⟩, hQ⟩
  · have hia : T.support.idxOf a < T.support.length := List.idxOf_lt_length_of_mem ha
    have hib : T.support.idxOf b < T.support.length := List.idxOf_lt_length_of_mem hb
    have hEq : a = b := by
      rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]; congr 1
    exact False.elim (hab hEq)
  · obtain ⟨Q, hQ⟩ := aux hb ha hgt
    exact ⟨b, a, Q, Or.inr ⟨rfl, rfl⟩, hQ⟩

private lemma upper_bound_cond_reduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    {u₁ ulast : V} {S : G.Walk u₁ ulast} (hS_tr : S.IsTrail) (hS_len : S.support.length = k)
    (hnot : ¬ G.HasTrailOfVertices (k + 1)) :
    (∀ w ∈ (Finset.univ \ S.support.toFinset), Gᶜ.Adj u₁ w ∧ Gᶜ.Adj ulast w) ∧
      (∀ u ∈ S.support.toFinset,
        (s(u₁, u) ∉ S.edges → u ≠ u₁ → Gᶜ.Adj u₁ u) ∧
        (s(ulast, u) ∉ S.edges → u ≠ ulast → Gᶜ.Adj ulast u)) := by
  classical
  let U : Finset V := S.support.toFinset
  let W : Finset V := Finset.univ \ U
  have h1 : ∀ w ∈ W, Gᶜ.Adj u₁ w ∧ Gᶜ.Adj ulast w := fun w hw ↦ by
    have hw_notU : w ∉ U := (Finset.mem_sdiff.mp hw).2
    have hwu1 : w ≠ u₁ := fun h ↦ hw_notU (List.mem_toFinset.mpr (h ▸ S.start_mem_support))
    have hwul : w ≠ ulast := fun h ↦ hw_notU (List.mem_toFinset.mpr (h ▸ S.end_mem_support))
    refine ⟨(G.compl_adj u₁ w).mpr ⟨hwu1.symm, fun hadj ↦ hnot ?_⟩,
      (G.compl_adj ulast w).mpr ⟨hwul.symm, fun hadj ↦ hnot ?_⟩⟩
    · have hnot_e : s(w, u₁) ∉ S.edges := fun he ↦
        hw_notU (List.mem_toFinset.mpr (S.fst_mem_support_of_mem_edges he))
      exact (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨w, ulast, Walk.cons hadj.symm S, hS_tr.cons hadj.symm hnot_e, by simp [hS_len]⟩
    · have hnot_e : s(ulast, w) ∉ S.edges := fun he ↦
        hw_notU (List.mem_toFinset.mpr (S.snd_mem_support_of_mem_edges he))
      exact (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨u₁, w, S.concat hadj, hS_tr.concat hadj hnot_e, by simp [hS_len]⟩
  have h2 : ∀ u ∈ U, (s(u₁, u) ∉ S.edges → u ≠ u₁ → Gᶜ.Adj u₁ u) ∧
      (s(ulast, u) ∉ S.edges → u ≠ ulast → Gᶜ.Adj ulast u) := fun u _ ↦
    ⟨fun hnot_e hne ↦ (G.compl_adj u₁ u).mpr ⟨hne.symm, fun hadj ↦ hnot (by
      have hnot_e' : s(u, u₁) ∉ S.edges := by rwa [Sym2.eq_swap]
      exact (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨u, ulast, Walk.cons hadj.symm S, hS_tr.cons hadj.symm hnot_e', by simp [hS_len]⟩)⟩,
     fun hnot_e hne ↦ (G.compl_adj ulast u).mpr ⟨hne.symm, fun hadj ↦ hnot (by
      exact (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨u₁, u, S.concat hadj, hS_tr.concat hadj hnot_e, by simp [hS_len]⟩)⟩⟩
  exact ⟨h1, h2⟩

private lemma upper_bound_case_path {k : ℕ} (hk : 11 ≤ k)
    {G : SimpleGraph (Fin k)}
    {u₁ ulast : Fin k} {S : G.Walk u₁ ulast} (hS_path : S.IsPath)
    (hS_len : S.support.length = k - 1)
    (hCond1 : ∀ w ∈ (Finset.univ \ S.support.toFinset), Gᶜ.Adj u₁ w ∧ Gᶜ.Adj ulast w)
    (hCond2 : ∀ u ∈ S.support.toFinset,
      (s(u₁, u) ∉ S.edges → u ≠ u₁ → Gᶜ.Adj u₁ u) ∧
      (s(ulast, u) ∉ S.edges → u ≠ ulast → Gᶜ.Adj ulast u)) :
    Gᶜ.HasTrailOfVertices k := by
  classical
  have hS_tr : S.IsTrail := hS_path.isTrail
  have hlen : S.length = k - 2 := by rw [Walk.length_support] at hS_len; omega
  have hnot_nil : ¬ S.Nil := by
    cases S with
    | nil => simp at hlen; omega
    | cons _ _ => exact Walk.not_nil_cons
  let U : Finset (Fin k) := S.support.toFinset
  let W : Finset (Fin k) := Finset.univ \ U
  have hne_u : u₁ ≠ ulast := by
    intro h; subst h
    exact hnot_nil (Walk.isPath_iff_nil.mp hS_path)
  let x₂ : Fin k := S.snd
  let xpen : Fin k := S.penultimate
  have hx2_eq : x₂ = S.getVert 1 := rfl
  have hxpen_eq : xpen = S.getVert (k - 3) := by
    dsimp only [xpen, Walk.penultimate]; congr 1; omega
  have hne_x2_u1 : x₂ ≠ u₁ := by
    rw [hx2_eq]
    intro h
    have h0 := h.trans S.getVert_zero.symm
    have := hS_path.getVert_injOn (by simp; omega) (by simp) h0
    omega
  have hne_x2_ulast : x₂ ≠ ulast := by
    rw [hx2_eq]
    intro h
    have hl := h.trans S.getVert_length.symm
    rw [hlen] at hl
    have := hS_path.getVert_injOn (by simp; omega) (by simp [hlen]) hl
    omega
  have hne_xpen_u1 : xpen ≠ u₁ := by
    rw [hxpen_eq]
    intro h
    have h0 := h.trans S.getVert_zero.symm
    have := hS_path.getVert_injOn (by simp; omega) (by simp) h0
    omega
  have hne_xpen_ulast : xpen ≠ ulast := by
    rw [hxpen_eq]
    intro h
    have hl := h.trans S.getVert_length.symm
    rw [hlen] at hl
    have := hS_path.getVert_injOn (by simp; omega) (by simp [hlen]) hl
    omega
  have hne_x2_xpen : x₂ ≠ xpen := by
    rw [hx2_eq, hxpen_eq]
    intro h
    have := hS_path.getVert_injOn (by simp; omega) (by simp; omega) h
    omega
  let Excl : Finset (Fin k) := {u₁, ulast, x₂, xpen}
  have hExcl_card : Excl.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_u, hne_x2_u1.symm, hne_xpen_u1.symm]),
      Finset.card_insert_of_notMem (by simp [hne_x2_ulast.symm, hne_xpen_ulast.symm]),
      Finset.card_pair hne_x2_xpen]
  let B : Finset (Fin k) := Finset.univ \ Excl
  have hB_card : B.card = k - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Excl), Finset.card_univ, Fintype.card_fin,
      hExcl_card]
  have hu1_notB : u₁ ∉ B := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [Excl])
  have hulast_notB : ulast ∉ B := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [Excl])
  have hadjB : ∀ b ∈ B, Gᶜ.Adj u₁ b ∧ Gᶜ.Adj ulast b := fun b hb ↦ by
    have hb_not : b ∉ Excl := (Finset.mem_sdiff.mp hb).2
    simp only [Excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
    rcases hb_not with ⟨hbu1, hbulast, hbx2, hbxpen⟩
    by_cases hbU : b ∈ U
    · have hnot1 : s(u₁, b) ∉ S.edges := fun hm ↦
        hbx2 (hS_path.mk_start_mem_edges_iff.mp hm).1
      have hnot2 : s(ulast, b) ∉ S.edges := fun hm ↦
        hbxpen (hS_path.mk_end_mem_edges_iff.mp hm).1
      exact ⟨(hCond2 b hbU).1 hnot1 hbu1, (hCond2 b hbU).2 hnot2 hbulast⟩
    · exact hCond1 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbU⟩)
  have hu1_ulast : Gᶜ.Adj u₁ ulast := by
    have hnot_e : s(u₁, ulast) ∉ S.edges := fun hm ↦
      hne_x2_ulast (hS_path.mk_start_mem_edges_iff.mp hm).1.symm
    exact (hCond2 ulast (List.mem_toFinset.mpr S.end_mem_support)).1 hnot_e hne_u.symm
  obtain ⟨t, p, ht, hp_tr, hp_len, hp_edges⟩ :=
    bipartite_two_trail hne_u hu1_notB hulast_notB hadjB
  have hnot_edge : s(u₁, ulast) ∉ p.edges := fun hm ↦ by
    obtain ⟨b, hbB, hEq⟩ := hp_edges _ hm
    rcases hEq with hEq | hEq
    · rcases Sym2.eq_iff.mp hEq with ⟨_, hub⟩ | ⟨h1b, _⟩
      · exact hulast_notB (hub ▸ hbB)
      · exact hu1_notB (h1b ▸ hbB)
    · rcases Sym2.eq_iff.mp hEq with ⟨_, hub⟩ | ⟨h1b, _⟩
      · exact hulast_notB (hub ▸ hbB)
      · exact hu1_notB (h1b ▸ hbB)
  have hex_big : Gᶜ.HasTrailOfVertices (2 * k - 6) := by
    rcases ht with ht1 | ht2
    · let p₁ : Gᶜ.Walk u₁ u₁ := p.copy rfl ht1
      have hp1_tr : p₁.IsTrail := by simpa [p₁] using hp_tr
      have hp1_not : s(ulast, u₁) ∉ p₁.edges := by
        simpa [p₁, Sym2.eq_swap] using hnot_edge
      refine (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨ulast, u₁, Walk.cons hu1_ulast.symm p₁, hp1_tr.cons hu1_ulast.symm hp1_not, ?_⟩
      rw [Walk.length_support, Walk.length_cons, Walk.length_copy, hp_len, hB_card]; omega
    · let p₂ : Gᶜ.Walk u₁ ulast := p.copy rfl ht2
      have hp2_tr : p₂.IsTrail := by simpa [p₂] using hp_tr
      have hp2_not : s(ulast, u₁) ∉ p₂.edges := by
        simpa [p₂, Sym2.eq_swap] using hnot_edge
      refine (SimpleGraph.hasTrailOfVertices_iff).mpr
        ⟨u₁, u₁, p₂.concat hu1_ulast.symm, hp2_tr.concat hu1_ulast.symm hp2_not, ?_⟩
      rw [Walk.length_support, Walk.length_concat, Walk.length_copy, hp_len, hB_card]; omega
  exact hex_big.mono_length (by omega) (by omega)

private lemma upper_bound_case_circuit {k : ℕ} (hk : 11 ≤ k)
    {G : SimpleGraph (Fin k)}
    {u₁ : Fin k} {S : G.Walk u₁ u₁} (hS_tr : S.IsTrail) (hS_len : S.support.length = k - 1) :
    G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k := by
  classical
  have hlen : S.length = k - 2 := by rw [Walk.length_support] at hS_len; omega
  have hnot_nil : ¬ S.Nil := by
    cases S with
    | nil => simp at hlen; omega
    | cons _ _ => exact Walk.not_nil_cons
  let U : Finset (Fin k) := S.support.toFinset
  let W : Finset (Fin k) := Finset.univ \ U
  have hUW : U.card + W.card = k := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have hU_le : U.card ≤ k - 2 := by
    have hsub : U ⊆ S.dropLast.support.toFinset := fun v hv ↦ by
      rw [List.mem_toFinset] at hv ⊢
      rw [← S.dropLast_support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv_dl | rfl
      · rw [Walk.support_dropLast hnot_nil]; exact hv_dl
      · exact S.dropLast.start_mem_support
    have hcard_dl : S.dropLast.support.toFinset.card ≤ k - 2 := by
      refine (List.toFinset_card_le _).trans ?_
      rw [Walk.length_support, Walk.length_dropLast, hlen]; omega
    exact (Finset.card_le_card hsub).trans hcard_dl
  have hU2 : 2 ≤ U.card := by
    have hne : u₁ ≠ S.snd := G.ne_of_adj (S.adj_snd hnot_nil)
    have hsub : {u₁, S.snd} ⊆ U := Finset.insert_subset_iff.mpr
      ⟨List.mem_toFinset.mpr S.start_mem_support,
       Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (S.getVert_mem_support 1))⟩
    exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
  have hW2 : 2 ≤ W.card := by omega
  by_cases hex : ∃ w ∈ W, ∃ u ∈ U, G.Adj w u
  · obtain ⟨w, hwW, u, huU, hwu⟩ := hex
    have hu_supp : u ∈ S.support := List.mem_toFinset.mp huU
    let R := S.rotate u hu_supp
    have hR_tr : R.IsTrail := (Walk.isTrail_rotate hu_supp).mpr hS_tr
    have hR_len : R.length = k - 2 := (Walk.length_rotate S u hu_supp).trans hlen
    have hnot_e : s(w, u) ∉ R.edges := fun he ↦ by
      rw [(S.rotate_edges u hu_supp).mem_iff] at he
      exact (Finset.mem_sdiff.mp hwW).2 (List.mem_toFinset.mpr (S.fst_mem_support_of_mem_edges he))
    refine Or.inl ((SimpleGraph.hasTrailOfVertices_iff).mpr
      ⟨w, u, Walk.cons hwu R, hR_tr.cons hwu hnot_e, ?_⟩)
    rw [Walk.length_support, Walk.length_cons, hR_len]; omega
  · push Not at hex
    have hcompl_adj : ∀ w ∈ W, ∀ u ∈ U, Gᶜ.Adj w u := fun w hw u hu ↦
      (G.compl_adj w u).mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hu), hex w hw u hu⟩
    rcases le_total W.card U.card with hWU | hUW_le
    · obtain ⟨P, hPW, hP2⟩ := Finset.exists_subset_card_eq hW2
      obtain ⟨w₁, w₂, hne, hP_eq⟩ := Finset.card_eq_two.mp hP2
      have hw1 : w₁ ∈ W := hPW (hP_eq ▸ Finset.mem_insert_self w₁ {w₂})
      have hw2 : w₂ ∈ W := hPW (hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
      obtain ⟨_, p, _, hp_tr, hp_len, _⟩ := bipartite_two_trail hne
        (Finset.disjoint_right.mp Finset.disjoint_sdiff hw1)
        (Finset.disjoint_right.mp Finset.disjoint_sdiff hw2)
        (fun u hu ↦ ⟨hcompl_adj w₁ hw1 u hu, hcompl_adj w₂ hw2 u hu⟩)
      have htrail : Gᶜ.HasTrailOfVertices (2 * U.card + 1) :=
        (SimpleGraph.hasTrailOfVertices_iff).mpr
          ⟨w₁, _, p, hp_tr, by rw [Walk.length_support, hp_len]⟩
      exact Or.inr (htrail.mono_length (by omega) (by omega))
    · obtain ⟨P, hPU, hP2⟩ := Finset.exists_subset_card_eq hU2
      obtain ⟨a, b, hne, hP_eq⟩ := Finset.card_eq_two.mp hP2
      have ha : a ∈ U := hPU (hP_eq ▸ Finset.mem_insert_self a {b})
      have hb : b ∈ U := hPU (hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨_, p, _, hp_tr, hp_len, _⟩ := bipartite_two_trail hne
        (fun h ↦ (Finset.mem_sdiff.mp h).2 ha) (fun h ↦ (Finset.mem_sdiff.mp h).2 hb)
        (fun w hw ↦ ⟨(hcompl_adj w hw a ha).symm, (hcompl_adj w hw b hb).symm⟩)
      have htrail : Gᶜ.HasTrailOfVertices (2 * W.card + 1) :=
        (SimpleGraph.hasTrailOfVertices_iff).mpr
          ⟨a, _, p, hp_tr, by rw [Walk.length_support, hp_len]⟩
      exact Or.inr (htrail.mono_length (by omega) (by omega))

private lemma upper_bound_case_km2 {k : ℕ} (hk : 11 ≤ k)
    {G : SimpleGraph (Fin k)}
    {u₁ ulast : Fin k} (hne_u : u₁ ≠ ulast) {S : G.Walk u₁ ulast}
    (hS_tr : S.IsTrail) (hS_len : S.support.length = k - 1)
    (hU_km2 : S.support.toFinset.card = k - 2)
    (hCond1 : ∀ w ∈ (Finset.univ \ S.support.toFinset), Gᶜ.Adj u₁ w ∧ Gᶜ.Adj ulast w)
    (hCond2 : ∀ u ∈ S.support.toFinset,
      (s(u₁, u) ∉ S.edges → u ≠ u₁ → Gᶜ.Adj u₁ u) ∧
      (s(ulast, u) ∉ S.edges → u ≠ ulast → Gᶜ.Adj ulast u)) :
    Gᶜ.HasTrailOfVertices k := by
  classical
  let U : Finset (Fin k) := S.support.toFinset
  let W : Finset (Fin k) := Finset.univ \ U
  have hU_card : U.card = k - 2 := hU_km2
  have hUW : U.card + W.card = k := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have hW2 : W.card = 2 := by omega
  have hu1U : u₁ ∈ U := List.mem_toFinset.mpr S.start_mem_support
  have hulastU : ulast ∈ U := List.mem_toFinset.mpr S.end_mem_support
  have hsum_cnt : ∑ u ∈ U, S.support.count u = k - 1 :=
    (sum_toFinset_count S.support).trans hS_len
  have hcnt_pos : ∀ u ∈ U, 1 ≤ S.support.count u := fun u hu ↦
    List.count_pos_iff.mpr (List.mem_toFinset.mp hu)
  have hpair_sub : ({u₁, ulast} : Finset (Fin k)) ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hu1U, Finset.singleton_subset_iff.mpr hulastU⟩
  have hsum_rest : (U \ {u₁, ulast}).card ≤ ∑ u ∈ U \ {u₁, ulast}, S.support.count u := by
    calc (U \ {u₁, ulast}).card = ∑ _u ∈ U \ {u₁, ulast}, 1 := by simp
      _ ≤ ∑ u ∈ U \ {u₁, ulast}, S.support.count u :=
          Finset.sum_le_sum fun u hu ↦ hcnt_pos u (Finset.mem_sdiff.mp hu).1
  have hsplit : ∑ u ∈ U \ {u₁, ulast}, S.support.count u +
      (S.support.count u₁ + S.support.count ulast) = k - 1 := by
    have hdisj : Disjoint (U \ {u₁, ulast}) {u₁, ulast} := disjoint_sdiff_self_left
    have hunion : (U \ {u₁, ulast}) ∪ {u₁, ulast} = U := Finset.sdiff_union_of_subset hpair_sub
    have hs := Finset.sum_union hdisj (f := fun u ↦ S.support.count u)
    rw [hunion, hsum_cnt, Finset.sum_pair hne_u] at hs
    exact hs.symm
  have hrest_card : (U \ {u₁, ulast}).card = k - 4 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, hU_card, Finset.card_pair hne_u]; omega
  have hcnt_sum3 : S.support.count u₁ + S.support.count ulast ≤ 3 := by omega
  have hinc1 := Walk.edges_countP_mem_add_endpoints S u₁
  have hinc2 := Walk.edges_countP_mem_add_endpoints S ulast
  simp only [↓reduceIte, hne_u, hne_u.symm] at hinc1 hinc2
  let E₁ : Finset (Sym2 (Fin k)) := S.edges.toFinset.filter (u₁ ∈ ·)
  let E₂ : Finset (Sym2 (Fin k)) := S.edges.toFinset.filter (ulast ∈ ·)
  have hE1_card : E₁.card = S.edges.countP (fun e ↦ u₁ ∈ e) := by
    simpa [E₁] using card_toFinset_filter_of_nodup hS_tr.edges_nodup (u₁ ∈ ·)
  have hE2_card : E₂.card = S.edges.countP (fun e ↦ ulast ∈ e) := by
    simpa [E₂] using card_toFinset_filter_of_nodup hS_tr.edges_nodup (ulast ∈ ·)
  have hE_union_le : (E₁ ∪ E₂).card ≤ 4 := by
    have hu := Finset.card_union_le E₁ E₂
    omega
  let Bad : Finset (Fin k) := (U \ {u₁, ulast}).filter (fun u ↦ G.Adj u₁ u ∨ G.Adj ulast u)
  let f : Fin k → Sym2 (Fin k) := fun u ↦ if G.Adj u₁ u then s(u₁, u) else s(ulast, u)
  have hBad_le : Bad.card ≤ (E₁ ∪ E₂).card := by
    refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun u hu v hv hEq ↦ ?_)
    · dsimp only [Bad] at hu
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu
      rcases hu with ⟨⟨huU, hu1, hu2⟩, hadj⟩
      dsimp only [f]
      split_ifs with h1
      · refine Finset.mem_union_left E₂ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, by simp⟩)
        by_contra hnot
        exact ((G.compl_adj u₁ u).mp ((hCond2 u huU).1 hnot hu1)).2 h1
      · have h2 : G.Adj ulast u := hadj.resolve_left h1
        refine Finset.mem_union_right E₁ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, by simp⟩)
        by_contra hnot
        exact ((G.compl_adj ulast u).mp ((hCond2 u huU).2 hnot hu2)).2 h2
    · dsimp only [Bad] at hu hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu hv
      have hu_mem : u ∈ f u := by dsimp only [f]; split_ifs <;> simp
      rw [hEq] at hu_mem
      dsimp only [f] at hu_mem
      split_ifs at hu_mem
      · rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        exacts [absurd rfl hu.1.2.1, rfl]
      · rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        exacts [absurd rfl hu.1.2.2, rfl]
  have hBad_le4 : Bad.card ≤ 4 := hBad_le.trans hE_union_le
  let U' : Finset (Fin k) := (U \ {u₁, ulast}) \ Bad
  have hU'_card : k - 8 ≤ U'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hrest_card]
    change k - 8 ≤ k - 4 - Bad.card
    omega
  let B : Finset (Fin k) := U' ∪ W
  have hUW_disj' : Disjoint U' W :=
    Finset.disjoint_left.mpr fun x hxU' hxW ↦
      (Finset.mem_sdiff.mp hxW).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU').1).1
  have hB_card : k - 6 ≤ B.card := by
    rw [Finset.card_union_of_disjoint hUW_disj']; omega
  have hu1_notB : u₁ ∉ B := fun h ↦ by
    rcases Finset.mem_union.mp h with hU' | hW
    · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hU').1).2) (by simp)
    · exact (Finset.mem_sdiff.mp hW).2 hu1U
  have hulast_notB : ulast ∉ B := fun h ↦ by
    rcases Finset.mem_union.mp h with hU' | hW
    · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hU').1).2) (by simp)
    · exact (Finset.mem_sdiff.mp hW).2 hulastU
  have hadjB : ∀ b ∈ B, Gᶜ.Adj u₁ b ∧ Gᶜ.Adj ulast b := fun b hb ↦ by
    rcases Finset.mem_union.mp hb with hbU' | hbW
    · have hb_s := Finset.mem_sdiff.mp hbU'
      have hb_notBad : ¬ (G.Adj u₁ b ∨ G.Adj ulast b) := fun hadj ↦
        hb_s.2 (Finset.mem_filter.mpr ⟨hb_s.1, hadj⟩)
      push Not at hb_notBad
      have hb_ne := Finset.mem_sdiff.mp hb_s.1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_ne
      exact ⟨(G.compl_adj u₁ b).mpr ⟨fun h ↦ hb_ne.2.1 h.symm, hb_notBad.1⟩,
        (G.compl_adj ulast b).mpr ⟨fun h ↦ hb_ne.2.2 h.symm, hb_notBad.2⟩⟩
    · exact hCond1 b hbW
  obtain ⟨_, p, _, hp_tr, hp_len, _⟩ := bipartite_two_trail hne_u hu1_notB hulast_notB hadjB
  have htrail : Gᶜ.HasTrailOfVertices (2 * B.card + 1) :=
    (SimpleGraph.hasTrailOfVertices_iff).mpr ⟨u₁, _, p, hp_tr, by rw [Walk.length_support, hp_len]⟩
  exact htrail.mono_length (by omega) (by omega)

private lemma three_le_card_support_toFinset {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {u v : V} {T : H.Walk u v} (hT_tr : T.IsTrail) (hT_len : 2 ≤ T.length) :
    3 ≤ T.support.toFinset.card := by
  cases T with
  | nil => simp at hT_len
  | @cons _ b _ hab T' =>
    cases T' with
    | nil => simp at hT_len
    | @cons _ c _ hbc T'' =>
      have hab_ne : u ≠ b := H.ne_of_adj hab
      have hbc_ne : b ≠ c := H.ne_of_adj hbc
      have hac_ne : u ≠ c := fun h ↦ by
        subst h
        rw [Walk.isTrail_cons, Walk.edges_cons, List.mem_cons] at hT_tr
        exact hT_tr.2 (Or.inl Sym2.eq_swap)
      have hsub : ({u, b, c} : Finset V) ⊆
          (Walk.cons hab (Walk.cons hbc T'')).support.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl <;> simp
      have hcard3 : ({u, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
      exact hcard3 ▸ Finset.card_le_card hsub

private lemma upper_bound_case_3_3_1 {k : ℕ} (hk : 11 ≤ k)
    {G : SimpleGraph (Fin k)}
    {u₁ ulast : Fin k} {S : G.Walk u₁ ulast} (hS_tr : S.IsTrail)
    (hS_len : S.support.length = k - 1) (hU_gt : k / 2 < S.support.toFinset.card)
    {w₁ wlast : Fin k} {T : G.Walk w₁ wlast} (hT_tr : T.IsTrail)
    (hT_len : 2 ≤ T.length) (hT_W : ∀ x ∈ T.support, x ∉ S.support.toFinset) :
    G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k := by
  classical
  let U : Finset (Fin k) := S.support.toFinset
  let W' : Finset (Fin k) := T.support.toFinset
  have hU_gt' : k / 2 < U.card := hU_gt
  have hW'_disj : Disjoint U W' := Finset.disjoint_left.mpr fun x hxU hxW' ↦
    hT_W x (List.mem_toFinset.mp hxW') hxU
  by_cases hex : ∃ u ∈ U, ∃ w_x ∈ W', ∃ w_y ∈ W', w_x ≠ w_y ∧ G.Adj u w_x ∧ G.Adj u w_y
  · obtain ⟨u, huU, wx, hwx, wy, hwy, hxy, hux, huy⟩ := hex
    obtain ⟨a, b, Q, hab_eq, hQ_sub⟩ := subwalk_between_of_mem_support T
      (List.mem_toFinset.mp hwx) (List.mem_toFinset.mp hwy) hxy
    have hQ_tr : Q.IsTrail := Walk.isTrail_of_isSubwalk hQ_sub hT_tr
    have hua : G.Adj u a := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hbu : G.Adj b u := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huy.symm, hux.symm]
    have hab_ne : a ≠ b := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxy, hxy.symm]
    have hQ_supp : ∀ z ∈ Q.support, z ∈ W' := fun z hz ↦
      List.mem_toFinset.mpr (hQ_sub.support_subset hz)
    have hQ_edges_W : ∀ e ∈ Q.edges, ∀ z ∈ e, z ∉ U := fun e he z hz zU ↦
      Finset.disjoint_left.mp hW'_disj zU (hQ_supp z (Q.mem_support_of_mem_edges he hz))
    have ha_W' : a ∈ W' := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb_W' : b ∈ W' := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have ha_notU : a ∉ U := Finset.disjoint_right.mp hW'_disj ha_W'
    have hb_notU : b ∉ U := Finset.disjoint_right.mp hW'_disj hb_W'
    have hnot_ua : s(u, a) ∉ Q.edges := fun hm ↦ hQ_edges_W s(u, a) hm u (by simp) huU
    have hnot_bu : s(b, u) ∉ Q.edges := fun hm ↦ hQ_edges_W s(b, u) hm u (by simp) huU
    have hne_uab : s(u, a) ≠ s(b, u) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨hub, _⟩ | ⟨_, hab⟩
      · exact hb_notU (hub ▸ huU)
      · exact hab_ne hab
    let B : G.Walk u u := Walk.cons hua (Q.concat hbu)
    have hB_tr : B.IsTrail := by
      refine (hQ_tr.concat hbu hnot_bu).cons hua ?_
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (h | h)
      exacts [hnot_ua h, hne_uab h]
    have hu_supp : u ∈ S.support := List.mem_toFinset.mp huU
    let S₁ := S.takeUntil u hu_supp
    let S₂ := S.dropUntil u hu_supp
    have hS1_tr : S₁.IsTrail := hS_tr.takeUntil hu_supp
    have hS2_tr : S₂.IsTrail := hS_tr.dropUntil hu_supp
    have hS12_disj : S₁.edges.Disjoint S₂.edges := hS_tr.disjoint_edges_takeUntil_dropUntil hu_supp
    have hB_disj_S : ∀ e ∈ B.edges, e ∉ S.edges := fun e heB heS ↦ by
      have he_inU : ∀ z ∈ e, z ∈ U := fun z hz ↦
        List.mem_toFinset.mpr (S.mem_support_of_mem_edges heS hz)
      simp only [B, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at heB
      rcases heB with rfl | (heQ | rfl)
      · exact ha_notU (he_inU a (by simp))
      · induction e using Sym2.ind with | _ x y =>
          exact hQ_edges_W s(x, y) heQ x (by simp) (he_inU x (by simp))
      · exact hb_notU (he_inU b (by simp))
    have hB_disj1 : S₁.edges.Disjoint B.edges := fun e h1 hB ↦
      hB_disj_S e hB (S.edges_takeUntil_subset_edges hu_supp h1)
    have hB_disj2 : (S₁.append B).edges.Disjoint S₂.edges := fun e h1B h2 ↦ by
      rw [Walk.edges_append, List.mem_append] at h1B
      rcases h1B with h1 | hB
      · exact hS12_disj h1 h2
      · exact hB_disj_S e hB (S.edges_dropUntil_subset_edges hu_supp h2)
    let S' := (S₁.append B).append S₂
    have hS'_tr : S'.IsTrail := (Walk.isTrail_append _ _).mpr
      ⟨(Walk.isTrail_append _ _).mpr ⟨hS1_tr, hB_tr, hB_disj1⟩, hS2_tr, hB_disj2⟩
    have hS12_len : S₁.length + S₂.length = k - 2 := by
      rw [← Walk.length_append, Walk.take_spec S hu_supp, Walk.length_support] at *
      omega
    have hB_len : 2 ≤ B.length := by simp [B]
    have hS'_len : k ≤ S'.support.length := by
      rw [Walk.length_support, Walk.length_append, Walk.length_append]; omega
    exact Or.inl (((SimpleGraph.hasTrailOfVertices_iff).mpr
      ⟨u₁, ulast, S', hS'_tr, rfl⟩).mono_length (by omega) hS'_len)
  · push Not at hex
    have hW'_card : 3 ≤ W'.card := three_le_card_support_toFinset hT_tr hT_len
    obtain ⟨A, hAW', hA3⟩ := Finset.exists_subset_card_eq hW'_card
    have hAU_disj : Disjoint A U := hW'_disj.symm.mono_left hAW'
    have hadj : ∀ u ∈ U, 2 ≤ (A.filter (fun a ↦ Gᶜ.Adj u a)).card := fun u huU ↦ by
      have hle1 : (A.filter (fun a ↦ G.Adj u a)).card ≤ 1 := by
        by_contra! h2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter] at hx hy
        exact hex u huU x (hAW' hx.1) y (hAW' hy.1) hxy hx.2 hy.2
      have hsplit : (A.filter (fun a ↦ G.Adj u a)).card +
          (A.filter (fun a ↦ Gᶜ.Adj u a)).card = A.card := by
        have heq : A.filter (fun a ↦ Gᶜ.Adj u a) = A.filter (fun a ↦ ¬ G.Adj u a) := by
          ext a; simp only [Finset.mem_filter, G.compl_adj]
          refine ⟨fun ⟨ha, _, hn⟩ ↦ ⟨ha, hn⟩, fun ⟨ha, hn⟩ ↦
            ⟨ha, fun h ↦ Finset.disjoint_left.mp hAU_disj ha (h ▸ huU), hn⟩⟩
        rw [heq]
        exact Finset.card_filter_add_card_filter_not (s := A) (p := fun a ↦ G.Adj u a)
      omega
    obtain ⟨s, t, p, _, _, hp_tr, hp_len, _⟩ :=
      exists_bipartite_trail_of_two_le Gᶜ hAU_disj hA3 hadj
    have htrail : Gᶜ.HasTrailOfVertices (2 * U.card + 1) :=
      (SimpleGraph.hasTrailOfVertices_iff).mpr ⟨s, t, p, hp_tr, by rw [Walk.length_support, hp_len]⟩
    exact Or.inr (htrail.mono_length (by omega) (by omega))

private lemma exists_avoid_start_trail {V : Type*} {H : SimpleGraph V} {W : Finset V}
    {w₁ wlast : V} (t : V) {T : H.Walk w₁ wlast} (hT_tr : T.IsTrail) (hT_len : 2 ≤ T.length)
    (hT_W : ∀ v ∈ T.support, v ∈ W) :
    ∃ (w x : V) (T' : H.Walk w x),
      w ≠ t ∧ T'.IsTrail ∧ T'.length = T.length ∧ (∀ v ∈ T'.support, v ∈ W) := by
  classical
  by_cases hw1_t : w₁ ≠ t
  · exact ⟨w₁, wlast, T, hw1_t, hT_tr, rfl, hT_W⟩
  · have hw1_eq_t : w₁ = t := not_ne_iff.mp hw1_t
    by_cases hcirc : w₁ = wlast
    · subst hcirc
      have hT_nil : ¬ T.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have hsnd_ne : T.snd ≠ w₁ := (H.ne_of_adj (T.adj_snd hT_nil)).symm
      have hsnd_supp : T.snd ∈ T.support := T.getVert_mem_support 1
      refine ⟨T.snd, T.snd, T.rotate T.snd hsnd_supp, hw1_eq_t ▸ hsnd_ne,
        (Walk.isTrail_rotate hsnd_supp).mpr hT_tr, Walk.length_rotate T T.snd hsnd_supp,
        fun v hv ↦ hT_W v ((Walk.mem_support_rotate_iff T T.snd hsnd_supp).mp hv)⟩
    · exact ⟨wlast, w₁, T.reverse, hw1_eq_t ▸ Ne.symm hcirc, hT_tr.reverse,
        T.length_reverse, fun v hv ↦ hT_W v (by simpa using hv)⟩

private lemma upper_bound_case_3_3_2 {k : ℕ} (hk : 11 ≤ k)
    {G : SimpleGraph (Fin k)}
    {u₁ ulast : Fin k} (hne_u : u₁ ≠ ulast) {S : G.Walk u₁ ulast} (hS_tr : S.IsTrail)
    (hS_len : S.support.length = k - 1) (hU_gt : k / 2 < S.support.toFinset.card)
    (hU_le : S.support.toFinset.card ≤ k - 3)
    (hCond1 : ∀ w ∈ (Finset.univ \ S.support.toFinset), Gᶜ.Adj u₁ w ∧ Gᶜ.Adj ulast w)
    {w₁ wlast : Fin k} {T : Gᶜ.Walk w₁ wlast} (hT_tr : T.IsTrail)
    (hT_supp_len : T.support.length = (Finset.univ \ S.support.toFinset).card)
    (hT_W : ∀ x ∈ T.support, x ∈ Finset.univ \ S.support.toFinset) :
    G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k := by
  classical
  let U : Finset (Fin k) := S.support.toFinset
  let W : Finset (Fin k) := Finset.univ \ U
  have hU_gt' : k / 2 < U.card := hU_gt
  have hU_le' : U.card ≤ k - 3 := hU_le
  have hUW : U.card + W.card = k := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have hW_ge3 : 3 ≤ W.card := by omega
  have hT_len : T.length = W.card - 1 := by
    change T.support.length = W.card at hT_supp_len
    rw [Walk.length_support] at hT_supp_len
    omega
  have hT_len2 : 2 ≤ T.length := by omega
  let W' : Finset (Fin k) := T.support.toFinset
  have hW'_sub : W' ⊆ W := fun x hx ↦ hT_W x (List.mem_toFinset.mp hx)
  have hW'_ge3 : 3 ≤ W'.card := three_le_card_support_toFinset hT_tr hT_len2
  obtain ⟨A, hAW', hA3⟩ := Finset.exists_subset_card_eq hW'_ge3
  have hAW : A ⊆ W := hAW'.trans hW'_sub
  have hAU_disj : Disjoint A U := Finset.disjoint_left.mpr fun a haA haU ↦
    (Finset.mem_sdiff.mp (hAW haA)).2 haU
  have hu1U : u₁ ∈ U := List.mem_toFinset.mpr S.start_mem_support
  have hulastU : ulast ∈ U := List.mem_toFinset.mpr S.end_mem_support
  let Umid : Finset (Fin k) := U \ {u₁, ulast}
  have hpair_sub : ({u₁, ulast} : Finset (Fin k)) ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hu1U, Finset.singleton_subset_iff.mpr hulastU⟩
  have hUmid_card : Umid.card = U.card - 2 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne_u]
  let Bad : Finset (Fin k) := Umid.filter (fun u ↦ 2 ≤ (A.filter (fun a ↦ G.Adj u a)).card)
  by_cases hBad3 : 3 ≤ Bad.card
  · obtain ⟨B₀, hB0_sub, hB03⟩ := Finset.exists_subset_card_eq hBad3
    have hB0_Umid : B₀ ⊆ Umid := hB0_sub.trans (Finset.filter_subset _ _)
    have hB0_U : B₀ ⊆ U := hB0_Umid.trans Finset.sdiff_subset
    have hAB0_disj : Disjoint A B₀ := hAU_disj.mono_right hB0_U
    have hadj_B0 : ∀ b ∈ B₀, 2 ≤ (A.filter (fun a ↦ G.Adj b a)).card := fun b hb ↦
      (Finset.mem_filter.mp (hB0_sub hb)).2
    obtain ⟨u₀, c, hu0_B0, hc_cyc, hc_edges, hc_len⟩ :=
      figure_five_cycle_in_bipartite hAB0_disj hA3 hB03 hadj_B0
    have hu0_supp : u₀ ∈ S.support := List.mem_toFinset.mp (hB0_U hu0_B0)
    let S₁ := S.takeUntil u₀ hu0_supp
    let S₂ := S.dropUntil u₀ hu0_supp
    have hc_disj_S : ∀ e ∈ c.edges, e ∉ S.edges := fun e hec heS ↦ by
      obtain ⟨a, haA, _, _, rfl⟩ := hc_edges e hec
      exact (Finset.mem_sdiff.mp (hAW haA)).2
        (List.mem_toFinset.mpr (S.fst_mem_support_of_mem_edges heS))
    have hc_disj1 : S₁.edges.Disjoint c.edges := fun e h1 hc ↦
      hc_disj_S e hc (S.edges_takeUntil_subset_edges hu0_supp h1)
    have hc_disj2 : (S₁.append c).edges.Disjoint S₂.edges := fun e h1c h2 ↦ by
      rw [Walk.edges_append, List.mem_append] at h1c
      rcases h1c with h1 | hc
      · exact hS_tr.disjoint_edges_takeUntil_dropUntil hu0_supp h1 h2
      · exact hc_disj_S e hc (S.edges_dropUntil_subset_edges hu0_supp h2)
    let S' := (S₁.append c).append S₂
    have hS'_tr : S'.IsTrail := (Walk.isTrail_append _ _).mpr
      ⟨(Walk.isTrail_append _ _).mpr ⟨hS_tr.takeUntil hu0_supp, hc_cyc.isTrail, hc_disj1⟩,
       hS_tr.dropUntil hu0_supp, hc_disj2⟩
    have hS12_len : S₁.length + S₂.length = k - 2 := by
      rw [← Walk.length_append, Walk.take_spec S hu0_supp, Walk.length_support] at *
      omega
    have hc_ge4 : 4 ≤ c.length := by rcases hc_len with h4 | h6 <;> omega
    have hS'_len : k ≤ S'.support.length := by
      rw [Walk.length_support, Walk.length_append, Walk.length_append]; omega
    exact Or.inl (((SimpleGraph.hasTrailOfVertices_iff).mpr
      ⟨u₁, ulast, S', hS'_tr, rfl⟩).mono_length (by omega) hS'_len)
  · push Not at hBad3
    let B : Finset (Fin k) := Umid \ Bad
    have hB_card : U.card - 4 ≤ B.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hUmid_card]
      change U.card - 4 ≤ U.card - 2 - Bad.card; omega
    have hB_Umid : B ⊆ Umid := Finset.sdiff_subset
    have hB_U : B ⊆ U := hB_Umid.trans Finset.sdiff_subset
    have hAB_disj : Disjoint A B := hAU_disj.mono_right hB_U
    have hadj_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a ↦ Gᶜ.Adj b a)).card := fun b hbB ↦ by
      have hb_s := Finset.mem_sdiff.mp hbB
      have hle1 : (A.filter (fun a ↦ G.Adj b a)).card ≤ 1 := by
        by_contra! h2; exact hb_s.2 (Finset.mem_filter.mpr ⟨hb_s.1, h2⟩)
      have heq : A.filter (fun a ↦ Gᶜ.Adj b a) = A.filter (fun a ↦ ¬ G.Adj b a) := by
        ext a; simp only [Finset.mem_filter, G.compl_adj]
        refine ⟨fun ⟨ha, _, hn⟩ ↦ ⟨ha, hn⟩, fun ⟨ha, hn⟩ ↦
          ⟨ha, fun h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hbB), hn⟩⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun a ↦ G.Adj b a)
      rw [← heq, hA3] at hsplit; omega
    obtain ⟨s, t, X, _, htA, hX_tr, hX_len, hX_edges⟩ :=
      exists_bipartite_trail_of_two_le Gᶜ hAB_disj hA3 hadj_B
    obtain ⟨w, x, T', hwt, hT'_tr, hT'_len, hT'_W⟩ :=
      exists_avoid_start_trail t hT_tr hT_len2 hT_W
    have ht_W : t ∈ W := hAW htA
    have hw_W : w ∈ W := hT'_W w T'.start_mem_support
    have hx_W : x ∈ W := hT'_W x T'.end_mem_support
    have ht_u1 : Gᶜ.Adj t u₁ := (hCond1 t ht_W).1.symm
    have hu1_w : Gᶜ.Adj u₁ w := (hCond1 w hw_W).1
    have hx_ulast : Gᶜ.Adj x ulast := (hCond1 x hx_W).2.symm
    have hu1_notW : u₁ ∉ W := fun h ↦ (Finset.mem_sdiff.mp h).2 hu1U
    have hulast_notW : ulast ∉ W := fun h ↦ (Finset.mem_sdiff.mp h).2 hulastU
    have hnot_xu : s(x, ulast) ∉ T'.edges := fun hm ↦
      hulast_notW (hT'_W ulast (T'.snd_mem_support_of_mem_edges hm))
    have hnot_u1w : s(u₁, w) ∉ (T'.concat hx_ulast).edges := fun hm ↦ by
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
      rcases hm with hmT | hEq
      · exact hu1_notW (hT'_W u₁ (T'.fst_mem_support_of_mem_edges hmT))
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [hu1_notW hx_W, hne_u rfl]
    have hnot_tu1 : s(t, u₁) ∉ (Walk.cons hu1_w (T'.concat hx_ulast)).edges := fun hm ↦ by
      rw [Walk.edges_cons, List.mem_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hm
      rcases hm with hEq | (hmT | hEq)
      · rcases Sym2.eq_iff.mp hEq with ⟨ht1, _⟩ | ⟨htw, _⟩
        exacts [hu1_notW (ht1 ▸ ht_W), hwt htw.symm]
      · exact hu1_notW (hT'_W u₁ (T'.snd_mem_support_of_mem_edges hmT))
      · rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨htl, _⟩
        exacts [hne_u h1, hulast_notW (htl ▸ ht_W)]
    let bridge : Gᶜ.Walk t ulast := Walk.cons ht_u1 (Walk.cons hu1_w (T'.concat hx_ulast))
    have hbridge_tr : bridge.IsTrail :=
      ((hT'_tr.concat hx_ulast hnot_xu).cons hu1_w hnot_u1w).cons ht_u1 hnot_tu1
    have hu1_notAB : u₁ ∉ A ∧ u₁ ∉ B := ⟨fun h ↦ hu1_notW (hAW h),
      fun h ↦ (Finset.mem_sdiff.mp (hB_Umid h)).2 (by simp)⟩
    have hulast_notAB : ulast ∉ A ∧ ulast ∉ B := ⟨fun h ↦ hulast_notW (hAW h),
      fun h ↦ (Finset.mem_sdiff.mp (hB_Umid h)).2 (by simp)⟩
    have hdisj_XB : X.edges.Disjoint bridge.edges := fun e heX heB ↦ by
      obtain ⟨a, haA, b, hbB, rfl⟩ := hX_edges e heX
      have hb_notW : b ∉ W := fun h ↦ (Finset.mem_sdiff.mp h).2 (hB_U hbB)
      simp only [bridge, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at heB
      rcases heB with hEq | hEq | (heT | hEq)
      · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        exacts [hu1_notAB.2 hbB, hu1_notAB.1 haA]
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        exacts [hu1_notAB.1 haA, hu1_notAB.2 hbB]
      · exact hb_notW (hT'_W b (T'.snd_mem_support_of_mem_edges heT))
      · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        exacts [hulast_notAB.2 hbB, hulast_notAB.1 haA]
    let Y : Gᶜ.Walk s ulast := X.append bridge
    have hY_tr : Y.IsTrail := (Walk.isTrail_append _ _).mpr ⟨hX_tr, hbridge_tr, hdisj_XB⟩
    have hY_len : k ≤ Y.support.length := by
      rw [Walk.length_support, Walk.length_append, hX_len]
      simp only [bridge, Walk.length_cons, Walk.length_concat]; omega
    exact Or.inr (((SimpleGraph.hasTrailOfVertices_iff).mpr
      ⟨s, ulast, Y, hY_tr, rfl⟩).mono_length (by omega) hY_len)

private lemma upper_bound_step {k : ℕ} (hk : 11 ≤ k)
    (ih : ∀ m, 2 ≤ m → m < k → trailRamseyNumber m m ≤ m)
    (G : SimpleGraph (Fin k)) (hS : G.HasTrailOfVertices (k - 1)) :
    G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k := by
  classical
  by_cases hG : G.HasTrailOfVertices k
  · exact Or.inl hG
  · obtain ⟨u₁, ulast, S, hS_tr, hS_len⟩ := (SimpleGraph.hasTrailOfVertices_iff).mp hS
    have hS_len' : S.support.length = k - 1 := hS_len
    have hnot' : ¬ G.HasTrailOfVertices ((k - 1) + 1) := by
      rwa [show (k - 1) + 1 = k by omega]
    obtain ⟨hCond1, hCond2⟩ := upper_bound_cond_reduction hS_tr hS_len' hnot'
    by_cases hpath : S.IsPath
    · exact Or.inr (upper_bound_case_path hk hpath hS_len' hCond1 hCond2)
    · by_cases hcirc : u₁ = ulast
      · subst hcirc
        exact upper_bound_case_circuit hk hS_tr hS_len'
      · let U : Finset (Fin k) := S.support.toFinset
        let W : Finset (Fin k) := Finset.univ \ U
        have hUW : U.card + W.card = k := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
        have hU_le : U.card ≤ k - 2 := by
          have hle : U.card ≤ S.support.length := List.toFinset_card_le S.support
          have hne_len : U.card ≠ S.support.length := fun heq ↦ by
            have hcard : S.support.dedup.length = S.support.length := by
              rw [← List.toFinset_card_of_nodup (List.nodup_dedup S.support),
                List.toFinset_dedup, heq]
            exact hpath (Walk.IsPath.mk'
              (((List.dedup_sublist S.support).eq_of_length hcard) ▸ List.nodup_dedup S.support))
          omega
        by_cases hkm2 : U.card = k - 2
        · exact Or.inr (upper_bound_case_km2 hk hcirc hS_tr hS_len' hkm2 hCond1 hCond2)
        · have hU_le3 : U.card ≤ k - 3 := by omega
          by_cases hU_half : U.card ≤ k / 2
          · have hW_ge : k - k / 2 ≤ W.card := by omega
            have hu1_notW : u₁ ∉ W := fun h ↦
              (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr S.start_mem_support)
            have hulast_notW : ulast ∉ W := fun h ↦
              (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr S.end_mem_support)
            obtain ⟨_, p, _, hp_tr, hp_len, _⟩ :=
              bipartite_two_trail hcirc hu1_notW hulast_notW hCond1
            have htrail : Gᶜ.HasTrailOfVertices (2 * W.card + 1) :=
              (SimpleGraph.hasTrailOfVertices_iff).mpr
                ⟨u₁, _, p, hp_tr, by rw [Walk.length_support, hp_len]⟩
            exact Or.inr (htrail.mono_length (by omega) (by omega))
          · push Not at hU_half
            have hW_ge3 : 3 ≤ W.card := by omega
            have hW_lt : W.card < k := by omega
            let GW := G.induce (W : Set (Fin k))
            have hcard_W : Nat.card (W : Set (Fin k)) = W.card := by simp
            have hIH :
                trailRamseyNumber W.card W.card ≤ Nat.card (W : Set (Fin k)) := by
              rw [hcard_W]; exact ih W.card (by omega) hW_lt
            have hGW := hasTrailOfVertices_or_compl_of_trailRamseyNumber_le
              (G := GW) (by omega) (by omega) hIH
            rcases hGW with hGW_T | hGWc_T
            · obtain ⟨w₁, wlast, T₀, hT₀_tr, hT₀_len⟩ :=
                (SimpleGraph.hasTrailOfVertices_iff).mp hGW_T
              let T := T₀.map (SimpleGraph.Embedding.induce (W : Set (Fin k))).toHom
              have hT_tr : T.IsTrail := hT₀_tr.map Subtype.val_injective
              have hT_supp : T.support.length = W.card := by
                rw [Walk.length_support, Walk.length_map, ← Walk.length_support]; exact hT₀_len
              have hT_len : 2 ≤ T.length := by rw [Walk.length_support] at hT_supp; omega
              have hT_W : ∀ x ∈ T.support, x ∉ U := fun x hx hxU ↦ by
                rw [Walk.support_map, List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact (Finset.mem_sdiff.mp y.2).2 hxU
              exact upper_bound_case_3_3_1 hk hS_tr hS_len' hU_half hT_tr hT_len hT_W
            · have heq_ind : GWᶜ = Gᶜ.induce (W : Set (Fin k)) := by
                ext x y
                simp only [GW, SimpleGraph.compl_adj, SimpleGraph.induce_adj, ne_eq,
                  Subtype.ext_iff]
              rw [heq_ind] at hGWc_T
              obtain ⟨w₁, wlast, T₀, hT₀_tr, hT₀_len⟩ :=
                (SimpleGraph.hasTrailOfVertices_iff).mp hGWc_T
              let T := T₀.map (SimpleGraph.Embedding.induce (W : Set (Fin k))).toHom
              have hT_supp : T.support.length = W.card := by
                rw [Walk.length_support, Walk.length_map, ← Walk.length_support]; exact hT₀_len
              have hT_W : ∀ x ∈ T.support, x ∈ W := fun x hx ↦ by
                rw [Walk.support_map, List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact y.2
              exact upper_bound_case_3_3_2 hk hcirc hS_tr hS_len' hU_half hU_le3 hCond1
                (hT₀_tr.map Subtype.val_injective) hT_supp hT_W

end UpperBoundHelpers

/-! ### 3. Main Upper Bound Theorem and Section 5 Conclusions -/

section MainUpperBound

/-- Upper bound for diagonal trail Ramsey numbers: for every integer $k \ge 2$,
$R(\mathcal{T}_k, \mathcal{T}_k) \le k$. -/
theorem theorem_two_upper_bound {k : ℕ} (hk : 2 ≤ k) :
    trailRamseyNumber k k ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk10 : k ≤ 10
    · obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := table_one_values
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have hk11 : 11 ≤ k := by omega
      have : NeZero k := ⟨by omega⟩
      rw [trailRamseyNumber_le_iff_forall (by omega) (by omega)]
      intro G
      let V' : Set (Fin k) := (Finset.univ.erase (0 : Fin k) : Set (Fin k))
      have hV'_card : Nat.card V' = k - 1 := by simp [V']
      have hIH : trailRamseyNumber (k - 1) (k - 1) ≤ Nat.card V' := by
        rw [hV'_card]; exact ih (k - 1) (by omega) (by omega)
      have hG' := hasTrailOfVertices_or_compl_of_trailRamseyNumber_le
        (G := G.induce V') (by omega) (by omega) hIH
      have hS_or : G.HasTrailOfVertices (k - 1) ∨ Gᶜ.HasTrailOfVertices (k - 1) := by
        rcases hG' with h1 | h2
        · exact Or.inl (h1.mono_graph (SimpleGraph.Copy.induce G V').isContained)
        · have heq : (G.induce V')ᶜ = Gᶜ.induce V' := by
            ext x y
            simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]
          rw [heq] at h2
          exact Or.inr (h2.mono_graph (SimpleGraph.Copy.induce Gᶜ V').isContained)
      rcases hS_or with hS | hSc
      · exact upper_bound_step hk11 (fun m hm2 hmk ↦ ih m hmk hm2) G hS
      · have hres := upper_bound_step hk11 (fun m hm2 hmk ↦ ih m hmk hm2) Gᶜ hSc
        rw [compl_compl] at hres
        exact hres.symm

/-- Exact diagonal trail Ramsey numbers for small orders: for $1 \le k \le 6$,
$R(\mathcal{T}_k, \mathcal{T}_k) = k$. -/
theorem section_five_exact_small {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    trailRamseyNumber k k = k := by
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    exact trailRamseyNumber_one_left le_rfl
  · exact le_antisymm (theorem_two_upper_bound (by omega))
      (theorem_one_lower_bound_le_six hk1 hk6)

/-- Asymptotic bounds for diagonal trail Ramsey numbers when $k \ge 7$:
$\lceil (1 + \sqrt{16k - 7}) / 2 \rceil \le R(\mathcal{T}_k, \mathcal{T}_k) \le k$. -/
theorem section_five_asymptotic_bounds {k : ℕ} (hk : 7 ≤ k) :
    Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) ≤ trailRamseyNumber k k ∧
      trailRamseyNumber k k ≤ k :=
  ⟨theorem_one_lower_bound_ge_seven hk, theorem_two_upper_bound (by omega)⟩

/-- Square-root asymptotic lower bound for diagonal trail Ramsey numbers when $k \ge 7$:
$2\sqrt{k} - 1 \le R(\mathcal{T}_k, \mathcal{T}_k)$. -/
theorem section_five_sqrt_lower_bound {k : ℕ} (hk : 7 ≤ k) :
    2 * Real.sqrt (k : ℝ) - 1 ≤ (trailRamseyNumber k k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hk1
  have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
  have hsqrt_le : 4 * Real.sqrt (k : ℝ) - 3 ≤ Real.sqrt (16 * (k : ℝ) - 7) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hceil : (1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2 ≤
      (Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) : ℝ) := Nat.le_ceil _
  have hlb : (Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) : ℝ) ≤
      (trailRamseyNumber k k : ℝ) := by
    exact_mod_cast theorem_one_lower_bound_ge_seven hk
  linarith

end MainUpperBound

end Papers.arxiv_2109_00734
