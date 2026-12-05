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

public import Papers.arxiv_2109_00734.TrailClass

/-!
# Preliminaries: Trail Ramsey Definitions, Trivial Bound, and Small Values

Formalization of Section 2 (Preliminaries) of Masatoshi Osumi, *Ramsey Numbers of Trails*,
`arXiv:2109.00734v1`.

## Main declarations

- `Papers.arxiv_2109_00734.trail_figure_one`: membership of $P_4$ and $C_3$ in $\mathcal{T}_4$.
- `Papers.arxiv_2109_00734.lemma_one_gerencser_gyarfas`: Gerencsér–Gyárfás path Ramsey theorem
  for $2 \le \ell \le k$.
- `Papers.arxiv_2109_00734.trivial_upper_bound`,
  `Papers.arxiv_2109_00734.trivial_upper_bound_add_div`: trivial upper bound
  $R(\mathcal{T}_k, \mathcal{T}_k) \le \lfloor 3k / 2 \rfloor - 1 = k + \lfloor k / 2 \rfloor - 1$
  for $k \ge 2$.
- `Papers.arxiv_2109_00734.maxTrailOrder`, `Papers.arxiv_2109_00734.minMaxTrailOrder`, and
  `Papers.arxiv_2109_00734.trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le`: maximum trail order
  $t(G)$ in $G$ or $\overline{G}$, minimum $\mathrm{value}(n)$ over $n$-vertex graphs, and
  reduction of $R(\mathcal{T}_k, \mathcal{T}_k)$ to consecutive $\mathrm{value}(n)$ bounds.
- `Papers.arxiv_2109_00734.minMaxTrailOrder_one` through
  `Papers.arxiv_2109_00734.minMaxTrailOrder_seven`: exact evaluations of $\mathrm{value}(n)$ for
  $1 \le n \le 7$ ($1, 2, 3, 4, 5, 8, 10$).
- `Papers.arxiv_2109_00734.table_one_values` and
  `Papers.arxiv_2109_00734.trailRamseyNumber_eight_eq_six`: exact values of
  $R(\mathcal{T}_k, \mathcal{T}_k)$ for $2 \le k \le 10$ ($2, 3, 4, 5, 6, 6, 6, 7, 7$).

## Source correspondence

Corresponds to Section 2 (`\section{Preliminaries}`) of `main.tex`
(lines 85–225):
- ``: `trail_figure_one`.
- Gerencsér–Gyárfás lemma and trivial bound: `lemma_one_gerencser_gyarfas`, `trivial_upper_bound`,
  `trivial_upper_bound_add_div`.
- Search invariants $\mathrm{t}(G)$ and $\mathrm{value}(n)$: `maxTrailOrder`, `minMaxTrailOrder`,
  and `trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le`.
- ``: `minMaxTrailOrder_one`–`minMaxTrailOrder_seven` and `table_one_values`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2109_00734

open SimpleGraph

/-! ### 1. Trail Class Examples, Gerencsér–Gyárfás Lemma, and Trivial Upper Bound -/

section BasicResults

/-- Both the four-vertex path graph and the three-vertex cycle graph belong to the Eulerian
four-vertex trail class $\mathcal{T}_4$. -/
theorem trail_figure_one :
    trailGraphClass 4 (SimpleGraph.pathGraph 4) ∧
      trailGraphClass 4 (SimpleGraph.cycleGraph 3) :=
  ⟨trailGraphClass_pathGraph (by decide),
    trailGraphClass_cycleGraph (by decide)⟩

/-- Gerencsér–Gyárfás two-color path Ramsey theorem: for $2 \le \ell \le k$,
$R(P_k, P_\ell) = k + \lfloor \ell / 2 \rfloor - 1$. -/
theorem lemma_one_gerencser_gyarfas {k l : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k) :
    SimpleGraph.edgeRamseyNumber₂ (SimpleGraph.pathGraph k) (SimpleGraph.pathGraph l) =
      k + l / 2 - 1 := by
  rw [SimpleGraph.edgeRamseyNumber₂_comm]
  exact SimpleGraph.edgeRamseyNumber₂_pathGraph hl hlk

/-- Trivial Gerencsér–Gyárfás upper bound on diagonal trail Ramsey numbers in floor-quotient form:
$R(\mathcal{T}_k, \mathcal{T}_k) \le k + \lfloor k / 2 \rfloor - 1$ for $k \ge 2$. -/
theorem trivial_upper_bound_add_div {k : ℕ} (hk : 2 ≤ k) :
    trailRamseyNumber k k ≤ k + k / 2 - 1 :=
  (trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph (by omega) (by omega)).trans_eq
    (lemma_one_gerencser_gyarfas hk le_rfl)

/-- Trivial Gerencsér–Gyárfás upper bound on diagonal trail Ramsey numbers:
$R(\mathcal{T}_k, \mathcal{T}_k) \le \lfloor 3k / 2 \rfloor - 1$ for $k \ge 2$. -/
theorem trivial_upper_bound {k : ℕ} (hk : 2 ≤ k) :
    trailRamseyNumber k k ≤ 3 * k / 2 - 1 := by
  have h := trivial_upper_bound_add_div hk
  omega

end BasicResults

/-! ### 2. Search Invariants `t(G)` and `value(n)` -/

section SearchInvariants

private lemma bddAbove_trailOrders {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k} := by
  cases nonempty_fintype V
  classical
  refine ⟨max G.edgeFinset.card Gᶜ.edgeFinset.card + 1, fun k hk ↦ ?_⟩
  rcases hk with hG | hGc
  · by_contra! hgt
    exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt (by omega) hG
  · by_contra! hgt
    exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt (by omega) hGc

/-- Maximum number of vertices in a trail contained in `G` or its complement `Gᶜ` (denoted
$\mathrm{t}(G)$). -/
noncomputable def maxTrailOrder {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k}

/-- Definitional unfolding of `maxTrailOrder`. -/
lemma maxTrailOrder_def {V : Type*} (G : SimpleGraph V) :
    maxTrailOrder G = sSup {k : ℕ | G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k} := by
  rfl

/-- Every graph on a nonempty finite vertex set has `1 ≤ maxTrailOrder G`. -/
theorem one_le_maxTrailOrder {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ maxTrailOrder G := by
  rw [maxTrailOrder_def]
  refine le_csSup (bddAbove_trailOrders G) ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Or.inl ((SimpleGraph.hasTrailOfVertices_iff).mpr
    ⟨v₀, v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsTrail.nil, rfl⟩)

/-- On any nonempty finite vertex type, either `G` or `Gᶜ` contains a trail of vertex-sequence
length `maxTrailOrder G`. -/
theorem hasTrailOfVertices_or_compl_maxTrailOrder {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.HasTrailOfVertices (maxTrailOrder G) ∨ Gᶜ.HasTrailOfVertices (maxTrailOrder G) := by
  rw [maxTrailOrder_def]
  refine Nat.sSup_mem ?_ (bddAbove_trailOrders G)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨1, Or.inl ((SimpleGraph.hasTrailOfVertices_iff).mpr
    ⟨v₀, v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsTrail.nil, rfl⟩)⟩

/-- Threshold characterization of `maxTrailOrder`: for `1 ≤ k`, `k ≤ maxTrailOrder G` holds if
and only if `G` or `Gᶜ` has a `k`-vertex trail. -/
theorem le_maxTrailOrder_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ maxTrailOrder G ↔ G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices k := by
  refine ⟨fun hle ↦ ?_, fun h ↦ le_csSup (bddAbove_trailOrders G) h⟩
  have hne : ({m : ℕ | G.HasTrailOfVertices m ∨ Gᶜ.HasTrailOfVertices m}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hz : maxTrailOrder G = 0 := by rw [maxTrailOrder_def, hempty, csSup_empty]; rfl
    omega
  have hmem : G.HasTrailOfVertices (maxTrailOrder G) ∨ Gᶜ.HasTrailOfVertices (maxTrailOrder G) :=
    Nat.sSup_mem hne (bddAbove_trailOrders G)
  rcases hmem with hG | hGc
  · exact Or.inl (hG.mono_length hk hle)
  · exact Or.inr (hGc.mono_length hk hle)

/-- Minimum value of `maxTrailOrder G` across all simple graphs `G` on `n` vertices (denoted
$\mathrm{value}(n)$). -/
noncomputable def minMaxTrailOrder (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), maxTrailOrder G = m}

/-- Definitional unfolding of `minMaxTrailOrder`. -/
lemma minMaxTrailOrder_def (n : ℕ) :
    minMaxTrailOrder n = sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), maxTrailOrder G = m} := by
  rfl

/-- Attainment of `minMaxTrailOrder n` by some `n`-vertex simple graph. -/
theorem exists_maxTrailOrder_eq_minMaxTrailOrder (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), maxTrailOrder G = minMaxTrailOrder n := by
  rw [minMaxTrailOrder_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), maxTrailOrder G = m})
    ⟨maxTrailOrder (⊥ : SimpleGraph (Fin n)), ⊥, rfl⟩

/-- Upper bound on `minMaxTrailOrder n` from any concrete `n`-vertex graph `G`. -/
theorem minMaxTrailOrder_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    minMaxTrailOrder n ≤ maxTrailOrder G := by
  rw [minMaxTrailOrder_def]
  exact Nat.sInf_le ⟨G, rfl⟩

/-- Lower bound characterization of `minMaxTrailOrder n`. -/
theorem le_minMaxTrailOrder_iff {n m : ℕ} :
    m ≤ minMaxTrailOrder n ↔ ∀ G : SimpleGraph (Fin n), m ≤ maxTrailOrder G := by
  refine ⟨fun h G ↦ h.trans (minMaxTrailOrder_le G), fun h ↦ ?_⟩
  obtain ⟨G, hG⟩ := exists_maxTrailOrder_eq_minMaxTrailOrder n
  exact hG ▸ h G

/-- Exact evaluation $\mathrm{value}(0) = 0$. -/
theorem minMaxTrailOrder_zero : minMaxTrailOrder 0 = 0 := by
  refine le_antisymm ((minMaxTrailOrder_le (⊥ : SimpleGraph (Fin 0))).trans_eq ?_) (Nat.zero_le _)
  rw [maxTrailOrder_def]
  have hempty : {k : ℕ | (⊥ : SimpleGraph (Fin 0)).HasTrailOfVertices k ∨
      (⊥ : SimpleGraph (Fin 0))ᶜ.HasTrailOfVertices k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      SimpleGraph.hasTrailOfVertices_iff]
    rintro (⟨u, -⟩ | ⟨u, -⟩) <;> exact Fin.elim0 u
  rw [hempty, csSup_empty]; rfl

/-- Exact determination of `trailRamseyNumber k k` from consecutive `minMaxTrailOrder`
bounds `minMaxTrailOrder (n - 1) < k ≤ minMaxTrailOrder n`. -/
theorem trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le {n k : ℕ}
    (hlt : minMaxTrailOrder (n - 1) < k) (hle : k ≤ minMaxTrailOrder n) :
    trailRamseyNumber k k = n := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by
    by_contra hn0
    have hz : n = 0 := by omega
    subst hz; rw [minMaxTrailOrder_zero] at hle; omega
  apply le_antisymm
  · rw [trailRamseyNumber_le_iff_forall hk hk]
    exact fun G ↦ (le_maxTrailOrder_iff hk).mp (le_minMaxTrailOrder_iff.mp hle G)
  · obtain ⟨G, hG⟩ := exists_maxTrailOrder_eq_minMaxTrailOrder (n - 1)
    have hltG : maxTrailOrder G < k := hG ▸ hlt
    have hG₀ : ¬ G.HasTrailOfVertices k := fun h ↦ by
      have hle' := (le_maxTrailOrder_iff hk).mpr (Or.inl h); omega
    have hG₁ : ¬ Gᶜ.HasTrailOfVertices k := fun h ↦ by
      have hle' := (le_maxTrailOrder_iff hk).mpr (Or.inr h); omega
    have hlt_R := lt_trailRamseyNumber_of_avoid hk hk hG₀ hG₁
    rw [Nat.card_fin] at hlt_R; omega

end SearchInvariants

/-! ### 3. General Graph Edge, Degree, Deletion, and Component-Split Helpers -/

section StructuralHelpers

private lemma card_top_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] :
    2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (⊤ : SimpleGraph V).edgeFinset.card := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heGc
    induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG heGc
      exact ((G.compl_adj a b).mp heGc).2 heG
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases hab : G.Adj a b
      · simp [hab, G.ne_of_adj hab]
      · simp [hab]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma degree_add_compl_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwG hwGc
    rw [SimpleGraph.mem_neighborFinset] at hwG hwGc
    exact ((G.compl_adj v w).mp hwGc).2 hwG
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw, Ne.symm hvw, em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma oddDegreeFinset_compl_of_odd_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hodd : Odd (Fintype.card V)) : Gᶜ.oddDegreeFinset = G.oddDegreeFinset := by
  classical
  ext v
  rw [SimpleGraph.mem_oddDegreeFinset, SimpleGraph.mem_oddDegreeFinset, Nat.odd_iff, Nat.odd_iff]
  have hd := degree_add_compl_degree G v
  obtain ⟨m, hm⟩ := hodd
  omega

private lemma eq_of_sum_le_of_forall_le {α : Type*} {S : Finset α}
    {f : α → ℕ} {k : ℕ} (hle : ∀ x ∈ S, f x ≤ k) (hsum : S.card * k ≤ ∑ x ∈ S, f x) :
    ∀ x ∈ S, f x = k := by
  classical
  intro x hx
  by_contra hne
  have hlt : f x < k := lt_of_le_of_ne (hle x hx) hne
  have h1 : ∑ y ∈ S.erase x, f y ≤ (S.erase x).card * k := by
    calc ∑ y ∈ S.erase x, f y ≤ ∑ _y ∈ S.erase x, k :=
          Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
      _ = (S.erase x).card * k := by simp [Finset.sum_const, smul_eq_mul]
  have h2 := Finset.add_sum_erase S f hx
  have h3 := Finset.card_erase_add_one hx
  have hmul : (S.erase x).card * k + k = S.card * k := by rw [← h3]; ring
  omega

private lemma exists_active_component_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnot : ¬ G.IsActiveConnected) :
    ∃ A B : Finset V,
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card ≤ B.card ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧ (∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂) ∧
      (∀ x ∈ A, G.degree x ≤ A.card - 1) ∧ (∀ y ∈ B, G.degree y ≤ B.card - 1) ∧
      2 * G.edgeFinset.card = ∑ x ∈ A, G.degree x + ∑ y ∈ B, G.degree y := by
  classical
  rw [SimpleGraph.isActiveConnected_iff] at hnot
  push Not at hnot
  obtain ⟨u, v, hu, hv, hnot_reach⟩ := hnot
  obtain ⟨u', huu'⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr hu
  obtain ⟨v', hvv'⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr hv
  let S : Finset V := Finset.univ.filter fun x ↦ G.Reachable u x
  let T : Finset V := Finset.univ \ S
  have hST_disj : Disjoint S T := Finset.disjoint_sdiff
  have hST_union : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.rfl⟩
  have hu'S : u' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u', huu'.reachable⟩
  have hS2 : 2 ≤ S.card := (Finset.card_pair (G.ne_of_adj huu')).symm ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hu'S⟩)
  have hvT : v ∈ T :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ hnot_reach (Finset.mem_filter.mp h).2⟩
  have hv'T : v' ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v', fun h ↦
    hnot_reach ((Finset.mem_filter.mp h).2.trans hvv'.symm.reachable)⟩
  have hT2 : 2 ≤ T.card := (Finset.card_pair (G.ne_of_adj hvv')).symm ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hvT, Finset.singleton_subset_iff.mpr hv'T⟩)
  have hnoST : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy hxy ↦
    (Finset.mem_sdiff.mp hy).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩)
  have build : ∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → A.card ≤ B.card →
      2 ≤ A.card → 2 ≤ B.card → (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
      (∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂) → ∃ A' B' : Finset V,
        Disjoint A' B' ∧ A' ∪ B' = Finset.univ ∧ A'.card ≤ B'.card ∧ 2 ≤ A'.card ∧
        2 ≤ B'.card ∧ (∀ x ∈ A', ∀ y ∈ B', ¬ G.Adj x y) ∧ (∃ a₁ ∈ A', ∃ a₂ ∈ A', G.Adj a₁ a₂) ∧
        (∀ x ∈ A', G.degree x ≤ A'.card - 1) ∧ (∀ y ∈ B', G.degree y ≤ B'.card - 1) ∧
        2 * G.edgeFinset.card = ∑ x ∈ A', G.degree x + ∑ y ∈ B', G.degree y := by
    intro A B hdisj hunion hle hA2 hB2 hno hAe
    have hdegA : ∀ x ∈ A, G.degree x ≤ A.card - 1 := fun x hx ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun z hz ↦ ?_).trans_eq (Finset.card_erase_of_mem hx)
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ z) with hzA | hzB
      exacts [Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, hzA⟩, absurd hz (hno x hx z hzB)]
    have hdegB : ∀ y ∈ B, G.degree y ≤ B.card - 1 := fun y hy ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun z hz ↦ ?_).trans_eq (Finset.card_erase_of_mem hy)
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ z) with hzA | hzB
      exacts [absurd hz.symm (hno z hzA y hy), Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, hzB⟩]
    exact ⟨A, B, hdisj, hunion, hle, hA2, hB2, hno, hAe, hdegA, hdegB,
      by have hs := G.sum_degrees_eq_twice_card_edges; rw [← Finset.sum_union hdisj, hunion]
         exact hs.symm⟩
  rcases le_total S.card T.card with hST | hTS
  · exact build S T hST_disj hST_union hST hS2 hT2 hnoST ⟨u, huS, u', hu'S, huu'⟩
  · exact build T S hST_disj.symm (Finset.union_comm S T ▸ hST_union) hTS hT2 hS2
      (fun x hx y hy hxy ↦ hnoST y hy x hx hxy.symm) ⟨v, hvT, v', hv'T, hvv'⟩

private lemma sym2_eq_of_mem_of_ne {α : Type*} {e : Sym2 α} {a b : α}
    (hne : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hne, rfl, Sym2.eq_swap, absurd rfl hne]

private lemma edgeFinset_deleteEdges_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).Adj] (hadj : G.Adj u v) :
    (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).edgeFinset.card = G.edgeFinset.card - 1 := by
  classical
  convert congrArg Finset.card (G.edgeFinset_deleteEdges ({s(u, v)} : Finset (Sym2 V))) |>.trans
    (by rw [Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hadj)])

private lemma degree_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).Adj] (hadj : G.Adj u v) (w : V) :
    (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).degree w =
      if w = u ∨ w = v then G.degree w - 1 else G.degree w := by
  let G' := G.deleteEdges ({s(u, v)} : Finset (Sym2 V))
  have hinc : G'.incidenceFinset w = (G.incidenceFinset w).erase s(u, v) := by
    ext e; simp only [G', SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.edgeFinset_deleteEdges,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]; tauto
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree,
    hinc]
  split_ifs with hw
  · exact Finset.card_erase_of_mem (by
      rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hadj, by rcases hw with rfl | rfl <;> simp⟩)
  · have hnot : s(u, v) ∉ G.incidenceFinset w := fun hmem ↦ by
      rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter] at hmem
      simp only [Sym2.mem_iff] at hmem; exact hw hmem.2
    rw [Finset.erase_eq_self.mpr hnot]

private lemma oddDegreeFinset_deleteEdges_singleton_of_odd_odd {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).Adj]
    (hadj : G.Adj u v) (hu : u ∈ G.oddDegreeFinset) (hv : v ∈ G.oddDegreeFinset) :
    (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).oddDegreeFinset =
      (G.oddDegreeFinset.erase u).erase v := by
  ext w
  rw [SimpleGraph.mem_oddDegreeFinset, Finset.mem_erase, Finset.mem_erase,
    SimpleGraph.mem_oddDegreeFinset, degree_deleteEdges_singleton hadj w]
  by_cases hwv : w = v
  · subst hwv
    simp only [or_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    obtain ⟨m, hm⟩ := (SimpleGraph.mem_oddDegreeFinset G w).mp hv
    rw [hm, Nat.not_odd_iff_even]; exact ⟨m, by omega⟩
  · by_cases hwu : w = u
    · subst hwu
      simp only [true_or, ↓reduceIte, ne_eq, not_true_eq_false, false_and, and_false, iff_false]
      obtain ⟨m, hm⟩ := (SimpleGraph.mem_oddDegreeFinset G w).mp hu
      rw [hm, Nat.not_odd_iff_even]; exact ⟨m, by omega⟩
    · simp [hwu, hwv]

private lemma oddDegreeFinset_deleteEdges_singleton_of_odd_even {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).Adj]
    (hadj : G.Adj u v) (hu : u ∈ G.oddDegreeFinset) (hv : v ∉ G.oddDegreeFinset) :
    (G.deleteEdges ({s(u, v)} : Finset (Sym2 V))).oddDegreeFinset =
      insert v (G.oddDegreeFinset.erase u) := by
  ext w
  rw [SimpleGraph.mem_oddDegreeFinset, Finset.mem_insert, Finset.mem_erase,
    SimpleGraph.mem_oddDegreeFinset, degree_deleteEdges_singleton hadj w]
  by_cases hwv : w = v
  · subst hwv
    simp only [or_true, ↓reduceIte, true_or, iff_true]
    rw [SimpleGraph.mem_oddDegreeFinset, Nat.not_odd_iff_even] at hv
    have hpos : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).mpr ⟨u, hadj.symm⟩
    obtain ⟨m, hm⟩ := hv; exact ⟨m - 1, by omega⟩
  · by_cases hwu : w = u
    · subst hwu
      simp only [true_or, ↓reduceIte, hwv, ne_eq, not_true_eq_false, false_and, or_self, iff_false]
      obtain ⟨m, hm⟩ := (SimpleGraph.mem_oddDegreeFinset G w).mp hu
      rw [hm, Nat.not_odd_iff_even]; exact ⟨m, by omega⟩
    · simp [hwu, hwv]

private lemma exists_deleteEdges_two_disjoint_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (haO : a ∈ G.oddDegreeFinset) (hbO : b ∈ G.oddDegreeFinset)
    (hcO : c ∈ G.oddDegreeFinset) (hdO : d ∈ G.oddDegreeFinset)
    (hac : c ≠ a) (hbc : c ≠ b) (had : d ≠ a) (hbd : d ≠ b)
    (hab : G.Adj a b) (hcd : G.Adj c d) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ [DecidableRel H.Adj], H.edgeFinset.card = G.edgeFinset.card - 2 ∧
        H.oddDegreeFinset.card = G.oddDegreeFinset.card - 4) := by
  classical
  let G₁ := G.deleteEdges ({s(a, b)} : Finset (Sym2 V))
  have hcd₁ : G₁.Adj c d := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hcd, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_singleton]
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [hac h1, hbc h1]
  let G₂ := G₁.deleteEdges ({s(c, d)} : Finset (Sym2 V))
  have hle : G₂ ≤ G := (G₁.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hG₁_odd : G₁.oddDegreeFinset = (G.oddDegreeFinset.erase a).erase b :=
    oddDegreeFinset_deleteEdges_singleton_of_odd_odd hab haO hbO
  have hcO₁ : c ∈ G₁.oddDegreeFinset := by
    rw [hG₁_odd]; exact Finset.mem_erase.mpr ⟨hbc, Finset.mem_erase.mpr ⟨hac, hcO⟩⟩
  have hdO₁ : d ∈ G₁.oddDegreeFinset := by
    rw [hG₁_odd]; exact Finset.mem_erase.mpr ⟨hbd, Finset.mem_erase.mpr ⟨had, hdO⟩⟩
  have hG₂_edges : G₂.edgeFinset.card = G.edgeFinset.card - 2 := by
    rw [edgeFinset_deleteEdges_singleton hcd₁, edgeFinset_deleteEdges_singleton hab]
    omega
  have hG₂_odd : G₂.oddDegreeFinset.card = G.oddDegreeFinset.card - 4 := by
    rw [oddDegreeFinset_deleteEdges_singleton_of_odd_odd hcd₁ hcO₁ hdO₁]
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_cd : c ≠ d := G.ne_of_adj hcd
    have hb_er : b ∈ G.oddDegreeFinset.erase a := Finset.mem_erase.mpr ⟨hne_ab.symm, hbO⟩
    have hd_er : d ∈ G₁.oddDegreeFinset.erase c := Finset.mem_erase.mpr ⟨hne_cd.symm, hdO₁⟩
    rw [Finset.card_erase_of_mem hd_er, Finset.card_erase_of_mem hcO₁, hG₁_odd,
      Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haO]
    omega
  refine ⟨G₂, hle, fun {inst} ↦ ?_⟩
  convert And.intro hG₂_edges hG₂_odd

private lemma card_edgeFinset_le_one_add_of_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hno : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hS_odd : ∀ u ∈ S, Odd (G.degree u)) (hc2 : (Finset.univ \ S).card = 2) :
    G.edgeFinset.card ≤ 1 + S.card := by
  obtain ⟨a, b, -, hab_eq⟩ := Finset.card_eq_two.mp hc2
  have hdeg1 : ∀ u ∈ S, G.degree u = 1 := fun u hu ↦ by
    have hnbr : G.neighborFinset u ⊆ Finset.univ \ S := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwS ↦ hno u hu w hwS hw⟩
    have hle2 : G.degree u ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hnbr).trans_eq hc2
    obtain ⟨m, hm⟩ := hS_odd u hu
    omega
  let inc : V → Finset (Sym2 V) := fun u ↦ G.incidenceFinset u
  have hsub : G.edgeFinset ⊆ insert s(a, b) (S.biUnion inc) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      by_cases hxS : x ∈ S
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxS, by
          simp only [inc, SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨he, by simp⟩⟩)
      · by_cases hyS : y ∈ S
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hyS, by
            simp only [inc, SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
            exact ⟨he, by simp⟩⟩)
        · have hx_s : x ∈ ({a, b} : Finset V) :=
            hab_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
          have hy_s : y ∈ ({a, b} : Finset V) :=
            hab_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_s hy_s
          rcases hx_s with rfl | rfl <;> rcases hy_s with rfl | rfl
          · exact absurd rfl (G.ne_of_adj hxy)
          · exact Finset.mem_insert_self _ _
          · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · exact absurd rfl (G.ne_of_adj hxy)
  have hbi_le : (S.biUnion inc).card ≤ S.card := by
    calc (S.biUnion inc).card ≤ ∑ u ∈ S, (inc u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ S, G.degree u :=
            Finset.sum_congr rfl fun u _ ↦ G.card_incidenceFinset_eq_degree u
      _ = ∑ _u ∈ S, 1 := Finset.sum_congr rfl hdeg1
      _ = S.card := by simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private lemma not_hasTrailOfVertices_of_card_edgeFinset_eq_of_four_lt_odd
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (heq : G.edgeFinset.card = k) (hodd : 4 < G.oddDegreeFinset.card) :
    ¬ G.HasTrailOfVertices k := by
  classical
  rw [SimpleGraph.hasTrailOfVertices_iff]
  rintro ⟨u, v, p, hp, hlen⟩
  have hlen_p : p.length = k - 1 := by
    rw [SimpleGraph.Walk.length_support] at hlen; omega
  have hp_sub : hp.edgesFinset ⊆ G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr
      (p.edges_subset_edgeSet (by simpa [SimpleGraph.Walk.IsTrail.edgesFinset] using he))
  have hp_card : hp.edgesFinset.card = k - 1 := by
    change Multiset.card (Multiset.ofList p.edges) = k - 1; simp [hlen_p]
  have hdiff_card : (G.edgeFinset \ hp.edgesFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hp_sub, heq, hp_card]; omega
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  induction e₀ using Sym2.ind with | _ a b =>
    have hsub_odd : G.oddDegreeFinset ⊆ ({u, v, a, b} : Finset V) := by
      intro w hw
      rw [SimpleGraph.mem_oddDegreeFinset] at hw
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases hnot with ⟨hwu, hwv, hwa, hwb⟩
      have hw_not_e₀ : w ∉ s(a, b) := by simp [Sym2.mem_iff, hwa, hwb]
      have hinc_eq : hp.edgesFinset.filter (w ∈ ·) = G.incidenceFinset w := by
        ext e
        simp only [Finset.mem_filter, SimpleGraph.incidenceFinset_eq_filter]
        refine ⟨fun ⟨he, hwe⟩ ↦ ⟨hp_sub he, hwe⟩, fun ⟨heG, hwe⟩ ↦ ⟨?_, hwe⟩⟩
        by_contra he_not
        have hmem : e ∈ G.edgeFinset \ hp.edgesFinset := Finset.mem_sdiff.mpr ⟨heG, he_not⟩
        rw [he₀_eq, Finset.mem_singleton] at hmem
        exact hw_not_e₀ (hmem ▸ hwe)
      have hcnt : p.edges.countP (fun e ↦ w ∈ e) = G.degree w := by
        rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← hinc_eq, Finset.card_def,
          Finset.filter_val, ← Multiset.countP_eq_card_filter]
        exact (Multiset.coe_countP _ _).symm
      have hid := SimpleGraph.Walk.edges_countP_mem_add_endpoints p w
      simp only [hcnt, hwu, hwv, ↓reduceIte] at hid
      exact Nat.not_even_iff_odd.mpr hw ⟨p.support.count w, by omega⟩
    have h4 : ({u, v, a, b} : Finset V).card ≤ 4 := by
      have h1 := Finset.card_insert_le u {v, a, b}
      have h2 := Finset.card_insert_le v {a, b}
      have h3 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    have hle := (Finset.card_le_card hsub_odd).trans h4
    omega

private lemma forall_even_degree_and_card_edgeFinset_le_two_imp_eq_bot
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) (hle : G.edgeFinset.card ≤ 2) : G = ⊥ := by
  classical
  by_contra hne
  have hex : ∃ a b : V, G.Adj a b := by
    by_contra! hno
    exact hne (SimpleGraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ (hno a b h).elim, False.elim⟩))
  obtain ⟨a, b, hab⟩ := hex
  have ha_pos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
  obtain ⟨ka, hka⟩ := heven a
  have ha2 : 2 ≤ G.degree a := by omega
  have ha2_nbr : 2 ≤ (G.neighborFinset a).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hb_mem : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hab
  have hpos_erase : 0 < ((G.neighborFinset a).erase b).card := by
    have := Finset.card_erase_add_one hb_mem; omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hpos_erase
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc_mem
  rcases hc_mem with ⟨hcb, hac⟩
  have hb2 : 2 ≤ G.degree b := by
    have hp : 0 < G.degree b := (G.degree_pos_iff_exists_adj b).mpr ⟨a, hab.symm⟩
    obtain ⟨kb, hkb⟩ := heven b; omega
  have hc2 : 2 ≤ G.degree c := by
    have hp : 0 < G.degree c := (G.degree_pos_iff_exists_adj c).mpr ⟨a, hac.symm⟩
    obtain ⟨kc, hkc⟩ := heven c; omega
  have hsum_sub : ∑ v ∈ ({a, b, c} : Finset V), G.degree v ≤ 2 * G.edgeFinset.card := by
    calc ∑ v ∈ ({a, b, c} : Finset V), G.degree v
        ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_insert (by simp [G.ne_of_adj hab, G.ne_of_adj hac]),
    Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton] at hsum_sub
  omega

end StructuralHelpers

/-! ### 4. Exact `minMaxTrailOrder n` Evaluations for `1 ≤ n ≤ 7` -/

section ExactEvaluations

private lemma minMaxTrailOrder_le_of_card_edges_lt {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (h1 : G.edgeFinset.card < k) (h2 : Gᶜ.edgeFinset.card < k) :
    minMaxTrailOrder n ≤ k := by
  refine (minMaxTrailOrder_le G).trans ?_
  by_contra! hlt
  have h := (le_maxTrailOrder_iff (by omega : 1 ≤ k + 1)).mp hlt
  rcases h with hG | hGc
  · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt (by omega) hG
  · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt (by omega) hGc

/-- Exact evaluation $\mathrm{value}(1) = 1$. -/
theorem minMaxTrailOrder_one : minMaxTrailOrder 1 = 1 := by
  classical
  refine le_antisymm ?_ (le_minMaxTrailOrder_iff.mpr fun G ↦ one_le_maxTrailOrder G)
  have hbot : (⊥ : SimpleGraph (Fin 1)).edgeFinset.card = 0 :=
    Finset.card_eq_zero.mpr (by ext e; induction e using Sym2.ind; simp)
  have htop := card_top_edgeFinset (V := Fin 1)
  have hsum := card_edgeFinset_add_compl (⊥ : SimpleGraph (Fin 1))
  simp only [Fintype.card_fin, Nat.sub_self, mul_zero] at htop
  exact minMaxTrailOrder_le_of_card_edges_lt (by decide) (⊥ : SimpleGraph (Fin 1))
    (by omega) (by omega)

/-- Exact evaluation $\mathrm{value}(2) = 2$. -/
theorem minMaxTrailOrder_two : minMaxTrailOrder 2 = 2 := by
  classical
  apply le_antisymm
  · have hbot : (⊥ : SimpleGraph (Fin 2)).edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (by ext e; induction e using Sym2.ind; simp)
    have htop := card_top_edgeFinset (V := Fin 2)
    have hsum := card_edgeFinset_add_compl (⊥ : SimpleGraph (Fin 2))
    simp only [Fintype.card_fin, Nat.add_one_sub_one, mul_one] at htop
    exact minMaxTrailOrder_le_of_card_edges_lt (by decide) (⊥ : SimpleGraph (Fin 2))
      (by omega) (by omega)
  · exact le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr
      ((trailRamseyNumber_le_iff_forall (by decide) (by decide)).mp
        trailRamseyNumber_two_two.le G)

/-- Exact evaluation $\mathrm{value}(3) = 3$. -/
theorem minMaxTrailOrder_three : minMaxTrailOrder 3 = 3 := by
  classical
  apply le_antisymm
  · have hp3 : (SimpleGraph.pathGraph 3).edgeFinset.card = 2 :=
      (SimpleGraph.isTrailGraph_pathGraph (by decide)).card_edgeFinset
    have htop := card_top_edgeFinset (V := Fin 3)
    have hsum := card_edgeFinset_add_compl (SimpleGraph.pathGraph 3)
    simp only [Fintype.card_fin] at htop
    exact minMaxTrailOrder_le_of_card_edges_lt (by decide) (SimpleGraph.pathGraph 3)
      (by omega) (by omega)
  · exact le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr
      ((trailRamseyNumber_le_iff_forall (by decide) (by decide)).mp
        trailRamseyNumber_three_three.le G)

/-- Exact evaluation $\mathrm{value}(4) = 4$. -/
theorem minMaxTrailOrder_four : minMaxTrailOrder 4 = 4 := by
  classical
  apply le_antisymm
  · have hp4 : (SimpleGraph.pathGraph 4).edgeFinset.card = 3 :=
      (SimpleGraph.isTrailGraph_pathGraph (by decide)).card_edgeFinset
    have htop := card_top_edgeFinset (V := Fin 4)
    have hsum := card_edgeFinset_add_compl (SimpleGraph.pathGraph 4)
    simp only [Fintype.card_fin] at htop
    exact minMaxTrailOrder_le_of_card_edges_lt (by decide) (SimpleGraph.pathGraph 4)
      (by omega) (by omega)
  · exact le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr
      ((trailRamseyNumber_le_iff_forall (by decide) (by decide)).mp
        trailRamseyNumber_four_four.le G)

/-! #### Exact evaluation `value(5) = 5` -/

private def finFiveWitnessAdjB (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 0 && b == 3) || (a == 1 && b == 4)

private def finFiveWitness : SimpleGraph (Fin 5) where
  Adj u v := finFiveWitnessAdjB u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [finFiveWitnessAdjB, min_comm, max_comm] using h⟩
  loopless := ⟨fun x h ↦ by
    fin_cases x <;> simp [finFiveWitnessAdjB] at h⟩

private instance instDecidableRelFinFiveWitnessAdj : DecidableRel finFiveWitness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (finFiveWitnessAdjB u v = true))

private lemma finFiveWitness_degrees :
    finFiveWitness.degree 0 = 3 ∧ finFiveWitness.degree 1 = 3 ∧
      finFiveWitness.degree 2 = 2 ∧ finFiveWitness.degree 3 = 1 ∧
      finFiveWitness.degree 4 = 1 := by
  have hd : ∀ v : Fin 5, finFiveWitness.degree v =
      (Finset.univ.filter (fun w : Fin 5 ↦ finFiveWitnessAdjB v w = true)).card := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp [finFiveWitness]
  simp only [hd]
  decide

private lemma isActiveConnected_of_five_le_card_edgeFinset_fin_five
    {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj] (h5 : 5 ≤ H.edgeFinset.card) :
    H.IsActiveConnected := by
  by_contra hnot
  obtain ⟨A, B, hdisj, hunion, hle, hA2, hB2, -, -, hdegA, hdegB, hsum⟩ :=
    exists_active_component_split hnot
  have hcard_sum : A.card + B.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_eq : A.card = 2 := by omega
  have hB_eq : B.card = 3 := by omega
  have hsA : ∑ x ∈ A, H.degree x ≤ 2 :=
    (Finset.sum_le_sum fun x hx ↦ by have := hdegA x hx; omega :
      ∑ x ∈ A, H.degree x ≤ ∑ _x ∈ A, 1).trans_eq (by simp [hA_eq])
  have hsB : ∑ y ∈ B, H.degree y ≤ 6 :=
    (Finset.sum_le_sum fun y hy ↦ by have := hdegB y hy; omega :
      ∑ y ∈ B, H.degree y ≤ ∑ _y ∈ B, 2).trans_eq (by simp [hB_eq, Finset.sum_const, smul_eq_mul])
  omega

private lemma hasTrail_five_of_five_le_card_edgeFinset_fin_five
    (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj] (h5 : 5 ≤ H.edgeFinset.card) :
    H.HasTrailOfVertices 5 := by
  classical
  by_cases hodd : H.oddDegreeFinset.card ≤ 2
  · exact SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
      ⟨0⟩ (isActiveConnected_of_five_le_card_edgeFinset_fin_five h5) hodd (by decide) (by omega)
  · push Not at hodd
    have hev_odd : Even H.oddDegreeFinset.card := H.even_card_oddDegreeFinset
    have hle5 : H.oddDegreeFinset.card ≤ 5 := (Finset.card_le_univ _).trans_eq (by simp)
    have hodd4 : H.oddDegreeFinset.card = 4 := by obtain ⟨r, hr⟩ := hev_odd; omega
    let O := H.oddDegreeFinset
    have hO_card : O.card = 4 := hodd4
    have hex_edge : ∃ u ∈ O, ∃ v ∈ O, H.Adj u v := by
      by_contra hno; push Not at hno
      have hOc_card : (Finset.univ \ O).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ O), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hOc_card
      have hsub_edges : H.edgeFinset ⊆ H.incidenceFinset w₀ := by
        intro e he
        induction e using Sym2.ind with | _ x y =>
          have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]; refine ⟨he, ?_⟩
          by_contra hw_not; simp only [Sym2.mem_iff, not_or] at hw_not
          have hxO : x ∈ O := by
            by_contra hx_not
            have hx_s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
            rw [hw₀, Finset.mem_singleton] at hx_s; exact hw_not.1 hx_s.symm
          have hyO : y ∈ O := by
            by_contra hy_not
            have hy_s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩
            rw [hw₀, Finset.mem_singleton] at hy_s; exact hw_not.2 hy_s.symm
          exact hno x hxO y hyO hxy
      have hw₀_lt : H.degree w₀ < 5 := by simpa using H.degree_lt_card_verts w₀
      have hinc_eq : (H.incidenceFinset w₀).card = H.degree w₀ := by
        convert H.card_incidenceFinset_eq_degree w₀
      have hle_deg := Finset.card_le_card hsub_edges; omega
    obtain ⟨u, huO, v, hvO, huv⟩ := hex_edge
    let H' := H.deleteEdges ({s(u, v)} : Finset (Sym2 (Fin 5)))
    have hH'_edges : H'.edgeFinset.card = H.edgeFinset.card - 1 :=
      edgeFinset_deleteEdges_singleton huv
    have hH'_odd : H'.oddDegreeFinset = (O.erase u).erase v :=
      oddDegreeFinset_deleteEdges_singleton_of_odd_odd huv huO hvO
    have hne_uv : u ≠ v := H.ne_of_adj huv
    have hv_erase : v ∈ O.erase u := Finset.mem_erase.mpr ⟨hne_uv.symm, hvO⟩
    have hH'_odd_card : H'.oddDegreeFinset.card = 2 := by
      rw [hH'_odd, Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem huO]; omega
    have hH'_act : H'.IsActiveConnected := by
      by_contra hnot
      obtain ⟨A, B, hdisj, hunion, hle, hA2, hB2, hno, -, hdegA, hdegB, hsum⟩ :=
        exists_active_component_split hnot
      have hcard_sum : A.card + B.card = 5 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hA_eq : A.card = 2 := by omega
      have hB_eq : B.card = 3 := by omega
      have hsA : ∑ x ∈ A, H'.degree x ≤ 2 :=
        (Finset.sum_le_sum fun x hx ↦ by have := hdegA x hx; omega :
          ∑ x ∈ A, H'.degree x ≤ ∑ _x ∈ A, 1).trans_eq (by simp [hA_eq])
      have hsB : ∑ y ∈ B, H'.degree y ≤ 6 :=
        (Finset.sum_le_sum fun y hy ↦ by have := hdegB y hy; omega :
          ∑ y ∈ B, H'.degree y ≤ ∑ _y ∈ B, 2).trans_eq
          (by simp [hB_eq, Finset.sum_const, smul_eq_mul])
      have hdegA_1 : ∀ x ∈ A, H'.degree x = 1 :=
        eq_of_sum_le_of_forall_le (fun x hx ↦ by have := hdegA x hx; omega) (by omega)
      have hdegB_2 : ∀ y ∈ B, H'.degree y = 2 :=
        eq_of_sum_le_of_forall_le (fun y hy ↦ by have := hdegB y hy; omega) (by omega)
      have hA_eq_odd : A = H'.oddDegreeFinset := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (SimpleGraph.mem_oddDegreeFinset H' x).mpr
          (by rw [hdegA_1 x hx]; exact odd_one))
        (by omega)
      have huB : u ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left
        (by rw [hA_eq_odd, hH'_odd]; simp)
      have hvB : v ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left
        (by rw [hA_eq_odd, hH'_odd]; simp)
      have hnbr_u : H'.neighborFinset u = B.erase u := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · rw [SimpleGraph.mem_neighborFinset] at hz
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ z) with hzA | hzB
          · exact absurd hz.symm (hno z hzA u huB)
          · exact Finset.mem_erase.mpr ⟨(H'.ne_of_adj hz).symm, hzB⟩
        · rw [Finset.card_erase_of_mem huB, SimpleGraph.card_neighborFinset_eq_degree,
            hdegB_2 u huB, hB_eq]
      have hH'_adj : H'.Adj u v := (SimpleGraph.mem_neighborFinset H' u v).mp
        (hnbr_u ▸ Finset.mem_erase.mpr ⟨hne_uv.symm, hvB⟩)
      rw [SimpleGraph.deleteEdges_adj] at hH'_adj
      exact hH'_adj.2 (Finset.mem_singleton_self _)
    exact (SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
      ⟨0⟩ hH'_act (by omega) (by decide) (by omega)).mono_graph
      (SimpleGraph.Copy.ofLE H' H (H.deleteEdges_le _)).isContained

/-- Exact evaluation $\mathrm{value}(5) = 5$. -/
theorem minMaxTrailOrder_five : minMaxTrailOrder 5 = 5 := by
  apply le_antisymm
  · refine (minMaxTrailOrder_le finFiveWitness).trans ?_
    by_contra! hlt
    have h := (le_maxTrailOrder_iff (by decide)).mp hlt
    obtain ⟨d0, d1, d2, d3, d4⟩ := finFiveWitness_degrees
    have hedge : finFiveWitness.edgeFinset.card = 5 := by
      have hsum := finFiveWitness.sum_degrees_eq_twice_card_edges
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
      change finFiveWitness.degree 0 + (finFiveWitness.degree 1 + (finFiveWitness.degree 2 +
        (finFiveWitness.degree 3 + (finFiveWitness.degree 4 + 0)))) =
        2 * finFiveWitness.edgeFinset.card at hsum
      rw [d0, d1, d2, d3, d4] at hsum; omega
    have hodd_set : finFiveWitness.oddDegreeFinset = {0, 1, 3, 4} := by
      ext v; rw [SimpleGraph.mem_oddDegreeFinset]
      fin_cases v <;> simp [d0, d1, d2, d3, d4, Nat.odd_iff]
    have hodd_card : finFiveWitness.oddDegreeFinset.card = 4 := by rw [hodd_set]; decide
    have hedge_c : finFiveWitnessᶜ.edgeFinset.card = 5 := by
      have hsum := card_edgeFinset_add_compl finFiveWitness
      have htop := card_top_edgeFinset (V := Fin 5)
      simp only [Fintype.card_fin] at htop; omega
    have hodd_c_card : finFiveWitnessᶜ.oddDegreeFinset.card = 4 := by
      rw [oddDegreeFinset_compl_of_odd_card finFiveWitness
        (by rw [Fintype.card_fin]; exact ⟨2, rfl⟩), hodd_card]
    rcases h with hG | hGc
    · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd
        (by decide) hedge (by omega) hG
    · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd
        (by decide) hedge_c (by omega) hGc
  · refine le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr ?_
    classical
    have htop := card_top_edgeFinset (V := Fin 5)
    have hsum := card_edgeFinset_add_compl G
    simp only [Fintype.card_fin] at htop
    rcases le_or_gt 5 G.edgeFinset.card with hG | hGlt
    · exact Or.inl (hasTrail_five_of_five_le_card_edgeFinset_fin_five G hG)
    · exact Or.inr (hasTrail_five_of_five_le_card_edgeFinset_fin_five Gᶜ (by omega))

/-! #### Exact evaluation `value(6) = 8` -/

private def finSixWitnessAdjB (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && 1 <= b) || (a == 1 && b == 2) || (a == 1 && b == 3) || (a == 2 && b == 3)

private def finSixWitness : SimpleGraph (Fin 6) where
  Adj u v := finSixWitnessAdjB u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [finSixWitnessAdjB, min_comm, max_comm] using h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp [finSixWitnessAdjB] at h⟩

private instance instDecidableRelFinSixWitnessAdj : DecidableRel finSixWitness.Adj := fun u v ↦
  inferInstanceAs (Decidable (finSixWitnessAdjB u v = true))

private lemma finSixWitness_degrees :
    finSixWitness.degree 0 = 5 ∧ finSixWitness.degree 1 = 3 ∧
      finSixWitness.degree 2 = 3 ∧ finSixWitness.degree 3 = 3 ∧
      finSixWitness.degree 4 = 1 ∧ finSixWitness.degree 5 = 1 := by
  have hd : ∀ v : Fin 6, finSixWitness.degree v =
      (Finset.univ.filter (fun w : Fin 6 ↦ finSixWitnessAdjB v w = true)).card := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp [finSixWitness]
  simp only [hd]; decide

private lemma fin_six_hasTrail_eight_of_seven_le_of_odd_le_two
    {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (h7 : 7 ≤ H.edgeFinset.card) (hodd : H.oddDegreeFinset.card ≤ 2) :
    H.HasTrailOfVertices 8 := by
  have hact : H.IsActiveConnected := by
    by_contra hnot
    obtain ⟨A, B, hdisj, hunion, hle, hA2, hB2, -, -, hdegA, hdegB, hsum⟩ :=
      exists_active_component_split hnot
    have hcard_sum : A.card + B.card = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsumA_le : ∑ x ∈ A, H.degree x ≤ A.card * (A.card - 1) :=
      (Finset.sum_le_sum fun x hx ↦ hdegA x hx).trans_eq
        (by simp [Finset.sum_const, smul_eq_mul])
    have hsumB_le : ∑ y ∈ B, H.degree y ≤ B.card * (B.card - 1) :=
      (Finset.sum_le_sum fun y hy ↦ hdegB y hy).trans_eq
        (by simp [Finset.sum_const, smul_eq_mul])
    rcases Nat.eq_or_lt_of_le hA2 with hA2_eq | hA_gt
    · have hB4 : B.card = 4 := by omega
      have hA_eq : A.card = 2 := hA2_eq.symm
      rw [hA_eq] at hsumA_le; rw [hB4] at hsumB_le
      have hdegB_3 : ∀ y ∈ B, H.degree y = 3 :=
        eq_of_sum_le_of_forall_le (fun y hy ↦ by have := hdegB y hy; omega) (by omega)
      have hB_sub : B ⊆ H.oddDegreeFinset := fun y hy ↦
        (SimpleGraph.mem_oddDegreeFinset H y).mpr (by rw [hdegB_3 y hy]; exact ⟨1, rfl⟩)
      have h4le : 4 ≤ H.oddDegreeFinset.card := hB4 ▸ Finset.card_le_card hB_sub
      omega
    · have hA3 : A.card = 3 := by omega
      have hB3 : B.card = 3 := by omega
      rw [hA3] at hsumA_le; rw [hB3] at hsumB_le; omega
  exact SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
    ⟨0⟩ hact hodd (by decide) (by omega)

private lemma hasTrail_eight_or_compl_of_eight_le_card_edgeFinset_fin_six
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (h8 : 8 ≤ G.edgeFinset.card) :
    G.HasTrailOfVertices 8 ∨ Gᶜ.HasTrailOfVertices 8 := by
  classical
  have hev_odd : Even G.oddDegreeFinset.card := G.even_card_oddDegreeFinset
  have hle6 : G.oddDegreeFinset.card ≤ 6 := (Finset.card_le_univ _).trans_eq (by simp)
  rcases le_or_gt G.oddDegreeFinset.card 2 with hle2 | hgt2
  · exact Or.inl (fin_six_hasTrail_eight_of_seven_le_of_odd_le_two (by omega) hle2)
  · by_cases hodd4 : G.oddDegreeFinset.card = 4
    · let O := G.oddDegreeFinset
      have hO_card : O.card = 4 := hodd4
      have hex_edge : ∃ u ∈ O, ∃ v ∈ O, G.Adj u v := by
        by_contra hno; push Not at hno
        have hOc_card : (Finset.univ \ O).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ O),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hle5 := card_edgeFinset_le_one_add_of_indep hno
          (fun u hu ↦ (SimpleGraph.mem_oddDegreeFinset G u).mp hu) hOc_card
        omega
      obtain ⟨u, huO, v, hvO, huv⟩ := hex_edge
      let G' := G.deleteEdges ({s(u, v)} : Finset (Sym2 (Fin 6)))
      have hG'_edges : 7 ≤ G'.edgeFinset.card := by
        rw [edgeFinset_deleteEdges_singleton huv]; omega
      have hG'_odd : G'.oddDegreeFinset.card ≤ 2 := by
        rw [oddDegreeFinset_deleteEdges_singleton_of_odd_odd huv huO hvO]
        have hv_er : v ∈ O.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hvO⟩
        rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huO]; omega
      exact Or.inl ((fin_six_hasTrail_eight_of_seven_le_of_odd_le_two hG'_edges hG'_odd).mono_graph
        (SimpleGraph.Copy.ofLE G' G (G.deleteEdges_le _)).isContained)
    · have hodd6 : G.oddDegreeFinset.card = 6 := by obtain ⟨r, hr⟩ := hev_odd; omega
      have hodd_univ : G.oddDegreeFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hodd6)
      by_cases hedge8 : G.edgeFinset.card = 8
      · have htop := card_top_edgeFinset (V := Fin 6)
        have hsum := card_edgeFinset_add_compl G
        simp only [Fintype.card_fin] at htop
        have hGc_odd : Gᶜ.oddDegreeFinset.card ≤ 2 := by
          have hempty : Gᶜ.oddDegreeFinset = ∅ := by
            ext v
            simp only [SimpleGraph.mem_oddDegreeFinset, Finset.notMem_empty, iff_false, Nat.odd_iff]
            have hd := degree_add_compl_degree G v
            simp only [Fintype.card_fin] at hd
            have hv_odd : Odd (G.degree v) :=
              (SimpleGraph.mem_oddDegreeFinset G v).mp (hodd_univ ▸ Finset.mem_univ v)
            rw [Nat.odd_iff] at hv_odd; omega
          rw [hempty, Finset.card_empty]; omega
        exact Or.inr (fin_six_hasTrail_eight_of_seven_le_of_odd_le_two (by omega) hGc_odd)
      · have h9 : 9 ≤ G.edgeFinset.card := by omega
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
        induction e₁ using Sym2.ind with | _ a b =>
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₁
          let S : Finset (Fin 6) := Finset.univ \ {a, b}
          have hS_card : S.card = 4 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, Finset.card_pair (G.ne_of_adj hab)]
          have hex_S : ∃ c ∈ S, ∃ d ∈ S, G.Adj c d := by
            by_contra hno; push Not at hno
            have hSc_card : (Finset.univ \ S).card = 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
              omega
            have hle5 := card_edgeFinset_le_one_add_of_indep hno
              (fun c _ ↦ (SimpleGraph.mem_oddDegreeFinset G c).mp
                (hodd_univ ▸ Finset.mem_univ c))
              hSc_card
            omega
          obtain ⟨c, hcS, d, hdS, hcd⟩ := hex_S
          have hca : c ≠ a := fun h ↦ (Finset.mem_sdiff.mp hcS).2 (by simp [h])
          have hcb : c ≠ b := fun h ↦ (Finset.mem_sdiff.mp hcS).2 (by simp [h])
          have hda : d ≠ a := fun h ↦ (Finset.mem_sdiff.mp hdS).2 (by simp [h])
          have hdb : d ≠ b := fun h ↦ (Finset.mem_sdiff.mp hdS).2 (by simp [h])
          obtain ⟨G₂, hle_G, hG₂⟩ := exists_deleteEdges_two_disjoint_odd
            (hodd_univ ▸ Finset.mem_univ a) (hodd_univ ▸ Finset.mem_univ b)
            (hodd_univ ▸ Finset.mem_univ c) (hodd_univ ▸ Finset.mem_univ d)
            hca hcb hda hdb hab hcd
          obtain ⟨hG₂_edges, hG₂_odd⟩ := hG₂
          exact Or.inl ((fin_six_hasTrail_eight_of_seven_le_of_odd_le_two
            (by omega) (by omega)).mono_graph (SimpleGraph.Copy.ofLE G₂ G hle_G).isContained)

/-- Exact evaluation $\mathrm{value}(6) = 8$. -/
theorem minMaxTrailOrder_six : minMaxTrailOrder 6 = 8 := by
  apply le_antisymm
  · refine (minMaxTrailOrder_le finSixWitness).trans ?_
    by_contra! hlt
    have h := (le_maxTrailOrder_iff (by decide)).mp hlt
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := finSixWitness_degrees
    have hedge : finSixWitness.edgeFinset.card = 8 := by
      have hsum := finSixWitness.sum_degrees_eq_twice_card_edges
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
      change finSixWitness.degree 0 + (finSixWitness.degree 1 + (finSixWitness.degree 2 +
        (finSixWitness.degree 3 + (finSixWitness.degree 4 + (finSixWitness.degree 5 + 0))))) =
        2 * finSixWitness.edgeFinset.card at hsum
      rw [d0, d1, d2, d3, d4, d5] at hsum; omega
    have hodd_univ : finSixWitness.oddDegreeFinset = Finset.univ := by
      ext v; rw [SimpleGraph.mem_oddDegreeFinset]
      fin_cases v <;> simp [d0, d1, d2, d3, d4, d5, Nat.odd_iff]
    have hodd_card : finSixWitness.oddDegreeFinset.card = 6 := by
      rw [hodd_univ, Finset.card_univ, Fintype.card_fin]
    have hedge_c : finSixWitnessᶜ.edgeFinset.card < 9 - 1 := by
      have hsum := card_edgeFinset_add_compl finSixWitness
      have htop := card_top_edgeFinset (V := Fin 6)
      simp only [Fintype.card_fin] at htop; omega
    rcases h with hG | hGc
    · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd
        (by decide) hedge (by omega) hG
    · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_lt hedge_c hGc
  · refine le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr ?_
    classical
    have htop := card_top_edgeFinset (V := Fin 6)
    have hsum := card_edgeFinset_add_compl G
    simp only [Fintype.card_fin] at htop
    rcases le_or_gt 8 G.edgeFinset.card with hG | hGlt
    · exact hasTrail_eight_or_compl_of_eight_le_card_edgeFinset_fin_six G hG
    · have hGc := hasTrail_eight_or_compl_of_eight_le_card_edgeFinset_fin_six Gᶜ (by omega)
      rw [compl_compl] at hGc
      exact hGc.symm

/-! #### Exact evaluation `value(7) = 10` -/

private def finSevenWitnessAdjB (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (1 <= a && b == 6 && a < 6) || (a == 1 && b == 3) || (a == 1 && b == 4) ||
  (a == 2 && b == 4) || (a == 2 && b == 5) || (a == 3 && b == 5)

private def finSevenWitness : SimpleGraph (Fin 7) where
  Adj u v := finSevenWitnessAdjB u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [finSevenWitnessAdjB, min_comm, max_comm] using h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp [finSevenWitnessAdjB] at h⟩

private instance instDecidableRelFinSevenWitnessAdj : DecidableRel finSevenWitness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (finSevenWitnessAdjB u v = true))

private lemma finSevenWitness_degrees :
    finSevenWitness.degree 0 = 0 ∧ finSevenWitness.degree 1 = 3 ∧
      finSevenWitness.degree 2 = 3 ∧ finSevenWitness.degree 3 = 3 ∧
      finSevenWitness.degree 4 = 3 ∧ finSevenWitness.degree 5 = 3 ∧
      finSevenWitness.degree 6 = 5 := by
  have hd : ∀ v : Fin 7, finSevenWitness.degree v =
      (Finset.univ.filter (fun w : Fin 7 ↦ finSevenWitnessAdjB v w = true)).card := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp [finSevenWitness]
  simp only [hd]; decide

private lemma fin_seven_hasTrail_ten_of_nine_le_of_odd_le_two
    {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (h9 : 9 ≤ H.edgeFinset.card) (hodd : H.oddDegreeFinset.card ≤ 2) :
    H.HasTrailOfVertices 10 := by
  classical
  by_cases hact : H.IsActiveConnected
  · exact SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
      ⟨0⟩ hact hodd (by decide) (by omega)
  · obtain ⟨A, B, hdisj, hunion, hle, hA2, hB2, hno, ⟨a₁, ha₁A, a₂, ha₂A, ha₁₂⟩,
        hdegA, hdegB, hsum⟩ := exists_active_component_split hact
    have hcard_sum : A.card + B.card = 7 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rcases Nat.eq_or_lt_of_le hA2 with hA2_eq | hA_gt
    · have hA_eq : A.card = 2 := hA2_eq.symm
      have hB5 : B.card = 5 := by omega
      have hne12 : a₁ ≠ a₂ := H.ne_of_adj ha₁₂
      have hA_pair : ({a₁, a₂} : Finset (Fin 7)) = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨ha₁A, Finset.singleton_subset_iff.mpr ha₂A⟩)
        (by rw [Finset.card_pair hne12, hA_eq])
      have hdeg_a1 : H.degree a₁ = 1 := by
        have hp : 0 < H.degree a₁ := (H.degree_pos_iff_exists_adj a₁).mpr ⟨a₂, ha₁₂⟩
        have hl := hdegA a₁ ha₁A; omega
      have hdeg_a2 : H.degree a₂ = 1 := by
        have hp : 0 < H.degree a₂ := (H.degree_pos_iff_exists_adj a₂).mpr ⟨a₁, ha₁₂.symm⟩
        have hl := hdegA a₂ ha₂A; omega
      have hA_eq_odd : A = H.oddDegreeFinset := Finset.eq_of_subset_of_card_le
        (hA_pair ▸ Finset.insert_subset_iff.mpr
          ⟨(SimpleGraph.mem_oddDegreeFinset H a₁).mpr (by rw [hdeg_a1]; exact odd_one),
           Finset.singleton_subset_iff.mpr
             ((SimpleGraph.mem_oddDegreeFinset H a₂).mpr (by rw [hdeg_a2]; exact odd_one))⟩)
        (by omega)
      have hB_even : ∀ y ∈ B, Even (H.degree y) := fun y hyB ↦ by
        have hy_notA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
        rwa [hA_eq_odd, SimpleGraph.mem_oddDegreeFinset, Nat.not_odd_iff_even] at hy_notA
      have hsA : ∑ x ∈ A, H.degree x = 2 := by
        rw [← hA_pair, Finset.sum_pair hne12, hdeg_a1, hdeg_a2]
      let BS : Set (Fin 7) := (B : Set (Fin 7))
      let HB := H.induce BS
      have hB_card : Fintype.card BS = 5 := by simp [BS, hB5]
      have hHB_deg : ∀ y : BS, HB.degree y = H.degree y.1 := fun y ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz
        · rw [SimpleGraph.mem_neighborFinset] at hw
          have hwB : w ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ w)).resolve_left
            fun hwA ↦ hno w hwA y.1 y.2 hw.symm
          exact ⟨⟨w, hwB⟩, (SimpleGraph.mem_neighborFinset HB y ⟨w, hwB⟩).mpr hw, rfl⟩
      have hHBc_even : ∀ y : BS, Even (HBᶜ.degree y) := fun y ↦ by
        have hd := degree_add_compl_degree HB y; rw [hB_card] at hd
        obtain ⟨m, hm⟩ := (hHB_deg y) ▸ hB_even y.1 y.2; exact ⟨2 - m, by omega⟩
      have hHB_sum : ∑ y : BS, HB.degree y = ∑ y ∈ B, H.degree y :=
        (Finset.sum_congr rfl fun y _ ↦ hHB_deg y).trans (Finset.sum_coe_sort B fun y ↦ H.degree y)
      have hHBc_sum : ∑ y : BS, HBᶜ.degree y ≤ 4 := by
        have h1 : ∀ y : BS, HB.degree y + HBᶜ.degree y = 4 := fun y ↦ by
          have hd := degree_add_compl_degree HB y; rwa [hB_card] at hd
        have h2 : ∑ y : BS, (HB.degree y + HBᶜ.degree y) = 20 := by
          simp only [h1, Finset.sum_const, Finset.card_univ, hB_card, smul_eq_mul]
        rw [Finset.sum_add_distrib, hHB_sum] at h2; omega
      have hHBc_edges : HBᶜ.edgeFinset.card ≤ 2 := by
        have hs : ∑ y : BS, HBᶜ.degree y = 2 * HBᶜ.edgeFinset.card := by
          convert HBᶜ.sum_degrees_eq_twice_card_edges
        omega
      have hHB_top : HB = ⊤ := by
        rw [← compl_compl HB,
          forall_even_degree_and_card_edgeFinset_le_two_imp_eq_bot hHBc_even hHBc_edges, compl_bot]
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hHB_top_edges : (⊤ : SimpleGraph BS).edgeFinset.card = 10 := by
        have ht := card_top_edgeFinset (V := BS); rw [hB_card] at ht; omega
      have hHB_odd : (⊤ : SimpleGraph BS).oddDegreeFinset.card ≤ 2 := by
        have hempty : (⊤ : SimpleGraph BS).oddDegreeFinset = ∅ := by
          ext y; simp only [SimpleGraph.mem_oddDegreeFinset, Finset.notMem_empty, iff_false]
          have hdeg4 : (⊤ : SimpleGraph BS).degree y = 4 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hnbr : (⊤ : SimpleGraph BS).neighborFinset y = Finset.univ.erase y := by
              ext z; simp [ne_comm]
            rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hB_card]
          rw [hdeg4, Nat.not_odd_iff_even]; exact ⟨2, rfl⟩
        rw [hempty, Finset.card_empty]; omega
      exact (by
        rw [hHB_top]
        exact SimpleGraph.hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
          ⟨⟨b₀, hb₀⟩⟩ SimpleGraph.isActiveConnected_top hHB_odd (by decide)
          (by omega) : HB.HasTrailOfVertices 10).mono_graph
        (SimpleGraph.Copy.induce H BS).isContained
    · have hA3 : A.card = 3 := by omega
      have hB4 : B.card = 4 := by omega
      have hsumA_le : ∑ x ∈ A, H.degree x ≤ 6 :=
        (Finset.sum_le_sum fun x hx ↦ by have := hdegA x hx; omega :
          ∑ x ∈ A, H.degree x ≤ ∑ _x ∈ A, 2).trans_eq
          (by simp [hA3, Finset.sum_const, smul_eq_mul])
      have hdegB_3 : ∀ y ∈ B, H.degree y = 3 :=
        eq_of_sum_le_of_forall_le (fun y hy ↦ by have := hdegB y hy; omega) (by omega)
      have h4le : 4 ≤ H.oddDegreeFinset.card := hB4 ▸ Finset.card_le_card fun y hy ↦
        (SimpleGraph.mem_oddDegreeFinset H y).mpr (by rw [hdegB_3 y hy]; exact ⟨1, rfl⟩)
      omega

private lemma exists_star_of_all_edges_intersect {V : Type*} {E : Finset (Sym2 V)}
    (hE_loopless : ∀ e ∈ E, ¬ e.IsDiag) (hE4 : 4 ≤ E.card)
    (hint : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∃ z : V, z ∈ e₁ ∧ z ∈ e₂) :
    ∃ v : V, (∃ e ∈ E, v ∈ e) ∧ ∀ e ∈ E, v ∈ e := by
  classical
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  induction e₁ using Sym2.ind with | _ a b =>
    have hne_ab : a ≠ b := fun h ↦ hE_loopless s(a, b) he₁ (by simp [h])
    by_cases ha_all : ∀ e ∈ E, a ∈ e
    · exact ⟨a, ⟨s(a, b), he₁, by simp⟩, ha_all⟩
    · push Not at ha_all; obtain ⟨e₂, he₂, ha_not⟩ := ha_all
      obtain ⟨z, hz1, hz2⟩ := hint s(a, b) he₁ e₂ he₂
      have hb2 : b ∈ e₂ := by
        simp only [Sym2.mem_iff] at hz1
        rcases hz1 with rfl | rfl
        exacts [absurd hz2 ha_not, hz2]
      induction e₂ using Sym2.ind with | _ x y =>
        have hne_xy : x ≠ y := fun h ↦ hE_loopless s(x, y) he₂ (by simp [h])
        obtain ⟨c, hbc, he₂_eq⟩ : ∃ c, b ≠ c ∧ s(x, y) = s(b, c) := by
          simp only [Sym2.mem_iff] at hb2
          rcases hb2 with rfl | rfl
          exacts [⟨y, hne_xy, rfl⟩, ⟨x, hne_xy.symm, Sym2.eq_swap⟩]
        rw [he₂_eq] at he₂ ha_not
        have hca : c ≠ a := fun h ↦ ha_not (h ▸ by simp)
        by_cases hb_all : ∀ e ∈ E, b ∈ e
        · exact ⟨b, ⟨s(a, b), he₁, by simp⟩, hb_all⟩
        · push Not at hb_all; obtain ⟨e₃, he₃, hb_not⟩ := hb_all
          obtain ⟨u1, hu1_ab, hu1_e3⟩ := hint s(a, b) he₁ e₃ he₃
          have ha3 : a ∈ e₃ := by
            simp only [Sym2.mem_iff] at hu1_ab
            rcases hu1_ab with rfl | rfl; exacts [hu1_e3, absurd hu1_e3 hb_not]
          obtain ⟨u2, hu2_bc, hu2_e3⟩ := hint s(b, c) he₂ e₃ he₃
          have hc3 : c ∈ e₃ := by
            simp only [Sym2.mem_iff] at hu2_bc
            rcases hu2_bc with rfl | rfl; exacts [absurd hu2_e3 hb_not, hu2_e3]
          have he₃_eq : e₃ = s(a, c) := sym2_eq_of_mem_of_ne hca.symm ha3 hc3
          have hsub3 : E ⊆ {s(a, b), s(b, c), s(a, c)} := by
            intro e he; obtain ⟨z₁, hz₁_ab, hz₁_e⟩ := hint s(a, b) he₁ e he
            simp only [Finset.mem_insert, Finset.mem_singleton]
            simp only [Sym2.mem_iff] at hz₁_ab
            rcases hz₁_ab with rfl | rfl
            · by_cases hb_e : b ∈ e
              · exact Or.inl (sym2_eq_of_mem_of_ne hne_ab hz₁_e hb_e)
              · obtain ⟨z₂, hz₂_bc, hz₂_e⟩ := hint s(b, c) he₂ e he
                simp only [Sym2.mem_iff] at hz₂_bc
                rcases hz₂_bc with rfl | rfl
                · exact absurd hz₂_e hb_e
                · exact Or.inr (Or.inr (sym2_eq_of_mem_of_ne hca.symm hz₁_e hz₂_e))
            · by_cases ha_e : a ∈ e
              · exact Or.inl (sym2_eq_of_mem_of_ne hne_ab ha_e hz₁_e)
              · obtain ⟨z₂, hz₂_ac, hz₂_e⟩ := hint s(a, c) (he₃_eq ▸ he₃) e he
                simp only [Sym2.mem_iff] at hz₂_ac
                rcases hz₂_ac with rfl | rfl
                exacts [absurd hz₂_e ha_e, Or.inr (Or.inl (sym2_eq_of_mem_of_ne hbc hz₁_e hz₂_e))]
          have h3 : E.card ≤ 3 :=
            (Finset.card_le_card hsub3).trans ((Finset.card_insert_le _ _).trans
              (by have := Finset.card_insert_le s(b, c) {s(a, c)}; simp at this ⊢; omega))
          omega

private lemma hasTrail_ten_of_eleven_le_card_edgeFinset_fin_seven
    (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (h11 : 11 ≤ G.edgeFinset.card) :
    G.HasTrailOfVertices 10 := by
  classical
  have hev_odd : Even G.oddDegreeFinset.card := G.even_card_oddDegreeFinset
  have hle7 : G.oddDegreeFinset.card ≤ 7 := (Finset.card_le_univ _).trans_eq (by simp)
  rcases le_or_gt G.oddDegreeFinset.card 2 with hle2 | hgt2
  · exact fin_seven_hasTrail_ten_of_nine_le_of_odd_le_two (by omega) hle2
  · by_cases hodd4 : G.oddDegreeFinset.card = 4
    · let O := G.oddDegreeFinset
      have hO_card : O.card = 4 := hodd4
      by_cases hex_in : ∃ u ∈ O, ∃ v ∈ O, G.Adj u v
      · obtain ⟨u, huO, v, hvO, huv⟩ := hex_in
        let G' := G.deleteEdges ({s(u, v)} : Finset (Sym2 (Fin 7)))
        have hG'_edges : 9 ≤ G'.edgeFinset.card := by
          rw [edgeFinset_deleteEdges_singleton huv]; omega
        have hG'_odd : G'.oddDegreeFinset.card ≤ 2 := by
          rw [oddDegreeFinset_deleteEdges_singleton_of_odd_odd huv huO hvO]
          have hv_er : v ∈ O.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hvO⟩
          rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huO]; omega
        exact (fin_seven_hasTrail_ten_of_nine_le_of_odd_le_two hG'_edges hG'_odd).mono_graph
          (SimpleGraph.Copy.ofLE G' G (G.deleteEdges_le _)).isContained
      · push Not at hex_in
        have hOc_card : (Finset.univ \ O).card = 3 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ O),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hnbr_Oc : ∀ u ∈ O, ∃ w ∈ Finset.univ \ O, G.Adj u w := fun u huO ↦ by
          have hu_odd : Odd (G.degree u) := (SimpleGraph.mem_oddDegreeFinset G u).mp huO
          have hpos : 0 < G.degree u := by obtain ⟨m, hm⟩ := hu_odd; omega
          obtain ⟨w, huw⟩ := (G.degree_pos_iff_exists_adj u).mp hpos
          exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwO ↦ hex_in u huO w hwO huw⟩, huw⟩
        let f : O → (Finset.univ \ O : Finset (Fin 7)) :=
          fun u ↦ ⟨(hnbr_Oc u.1 u.2).choose, (hnbr_Oc u.1 u.2).choose_spec.1⟩
        have hcard_lt : Fintype.card (Finset.univ \ O : Finset (Fin 7)) < Fintype.card O := by
          rw [Fintype.card_coe, Fintype.card_coe]; omega
        obtain ⟨u, v, huv_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
        let w : Fin 7 := (f u).1
        have hw_notO : w ∉ O := (Finset.mem_sdiff.mp (f u).2).2
        have huw : G.Adj u.1 w := (hnbr_Oc u.1 u.2).choose_spec.2
        have hvw : G.Adj v.1 w := by
          have hw' : w = (f v).1 := congrArg Subtype.val hf_eq
          rw [hw']; exact (hnbr_Oc v.1 v.2).choose_spec.2
        have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv_ne
        let G₁ := G.deleteEdges ({s(u.1, w)} : Finset (Sym2 (Fin 7)))
        have hvw₁ : G₁.Adj v.1 w := by
          rw [SimpleGraph.deleteEdges_adj]; refine ⟨hvw, ?_⟩
          simp only [Finset.mem_coe, Finset.mem_singleton]; intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          exacts [huv_val h1.symm, (G.ne_of_adj huw) h2.symm]
        let G₂ := G₁.deleteEdges ({s(v.1, w)} : Finset (Sym2 (Fin 7)))
        have hG₂_edges : 9 ≤ G₂.edgeFinset.card := by
          rw [edgeFinset_deleteEdges_singleton hvw₁, edgeFinset_deleteEdges_singleton huw]; omega
        have hG₁_odd : G₁.oddDegreeFinset = insert w (O.erase u.1) :=
          oddDegreeFinset_deleteEdges_singleton_of_odd_even huw u.2 hw_notO
        have hvO₁ : v.1 ∈ G₁.oddDegreeFinset := by
          rw [hG₁_odd]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv_val.symm, v.2⟩)
        have hwO₁ : w ∈ G₁.oddDegreeFinset := by rw [hG₁_odd]; exact Finset.mem_insert_self w _
        have hG₂_odd : G₂.oddDegreeFinset.card ≤ 2 := by
          rw [oddDegreeFinset_deleteEdges_singleton_of_odd_odd hvw₁ hvO₁ hwO₁]
          have hG₁_card : G₁.oddDegreeFinset.card = 4 := by
            rw [hG₁_odd, Finset.card_insert_of_notMem fun h ↦ hw_notO (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem u.2]
            omega
          have hw_er : w ∈ G₁.oddDegreeFinset.erase v.1 :=
            Finset.mem_erase.mpr ⟨(G₁.ne_of_adj hvw₁).symm, hwO₁⟩
          rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hvO₁, hG₁_card]
        exact (fin_seven_hasTrail_ten_of_nine_le_of_odd_le_two hG₂_edges hG₂_odd).mono_graph
          (SimpleGraph.Copy.ofLE G₂ G
            ((G₁.deleteEdges_le _).trans (G.deleteEdges_le _))).isContained
    · have hodd6 : G.oddDegreeFinset.card = 6 := by obtain ⟨r, hr⟩ := hev_odd; omega
      let O := G.oddDegreeFinset
      have hO_card : O.card = 6 := hodd6
      have hOc_card : (Finset.univ \ O).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ O),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hOc_card
      have hmem_O : ∀ x : Fin 7, x ≠ w₀ → x ∈ O := fun x hxw ↦ by
        by_contra hx_not
        have hx_s : x ∈ Finset.univ \ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
        rw [hw₀_eq, Finset.mem_singleton] at hx_s; exact hxw hx_s
      let EO : Finset (Sym2 (Fin 7)) := G.edgeFinset \ G.incidenceFinset w₀
      have hinc_sub : G.incidenceFinset w₀ ⊆ G.edgeFinset := fun e he ↦ by
        rw [SimpleGraph.incidenceFinset_eq_filter] at he; exact (Finset.mem_filter.mp he).1
      have hEO_add : EO.card + G.degree w₀ = G.edgeFinset.card := by
        rw [← G.card_incidenceFinset_eq_degree w₀]
        exact Finset.card_sdiff_add_card_eq_card hinc_sub
      have hw₀_deg_le : G.degree w₀ ≤ 6 := by
        have := G.degree_lt_card_verts w₀; simp only [Fintype.card_fin] at this; omega
      have hEO_ge5 : 5 ≤ EO.card := by omega
      have hw₀_not_EO : ∀ e ∈ EO, w₀ ∉ e := fun e he hw ↦
        (Finset.mem_sdiff.mp he).2 (by
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨(Finset.mem_sdiff.mp he).1, hw⟩)
      by_cases hex_disj : ∃ e₁ ∈ EO, ∃ e₂ ∈ EO, ∀ z : Fin 7, ¬ (z ∈ e₁ ∧ z ∈ e₂)
      · obtain ⟨e₁, he₁, e₂, he₂, hdisj_e⟩ := hex_disj
        induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₁).1
            have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₂).1
            obtain ⟨G₂, hle_G, hG₂⟩ := exists_deleteEdges_two_disjoint_odd
              (hmem_O a fun h ↦ hw₀_not_EO s(a, b) he₁ (h ▸ by simp))
              (hmem_O b fun h ↦ hw₀_not_EO s(a, b) he₁ (h ▸ by simp))
              (hmem_O c fun h ↦ hw₀_not_EO s(c, d) he₂ (h ▸ by simp))
              (hmem_O d fun h ↦ hw₀_not_EO s(c, d) he₂ (h ▸ by simp))
              (fun h ↦ hdisj_e a ⟨by simp, h ▸ by simp⟩)
              (fun h ↦ hdisj_e b ⟨by simp, h ▸ by simp⟩)
              (fun h ↦ hdisj_e a ⟨by simp, h ▸ by simp⟩)
              (fun h ↦ hdisj_e b ⟨by simp, h ▸ by simp⟩) hab hcd
            obtain ⟨hG₂_edges, hG₂_odd⟩ := hG₂
            exact (fin_seven_hasTrail_ten_of_nine_le_of_odd_le_two
              (by omega) (by omega)).mono_graph (SimpleGraph.Copy.ofLE G₂ G hle_G).isContained
      · push Not at hex_disj
        obtain ⟨v, ⟨e₀, he₀, hv_e₀⟩, hv_all⟩ := exists_star_of_all_edges_intersect
          (fun e he ↦ by
            induction e using Sym2.ind with | _ x y =>
              simp [G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)])
          (Nat.le_of_succ_le hEO_ge5) hex_disj
        have hvw₀ : v ≠ w₀ := fun h ↦ hw₀_not_EO e₀ he₀ (h ▸ hv_e₀)
        have hEO_sub : EO ⊆ G.incidenceFinset v := fun e he ↦ by
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
          exact ⟨(Finset.mem_sdiff.mp he).1, hv_all e he⟩
        have hv_deg_le : G.degree v ≤ 6 := by
          have := G.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
        have hv_deg6 : G.degree v = 6 := by
          rcases le_or_gt (G.degree w₀) 5 with hw5 | hw6
          · have hle := (Finset.card_le_card hEO_sub).trans_eq (G.card_incidenceFinset_eq_degree v)
            omega
          · have hw_eq6 : G.degree w₀ = 6 := by omega
            have hnbr_w₀ : G.neighborFinset w₀ = Finset.univ.erase w₀ := by
              refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
              · rw [SimpleGraph.mem_neighborFinset] at hz
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, Finset.mem_univ z⟩
              · rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
                  Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, hw_eq6]
            have hvw_adj : G.Adj v w₀ := ((SimpleGraph.mem_neighborFinset G w₀ v).mp
              (hnbr_w₀ ▸ Finset.mem_erase.mpr ⟨hvw₀, Finset.mem_univ v⟩)).symm
            have hsv_mem : s(v, w₀) ∈ G.incidenceFinset v := by
              rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter,
                SimpleGraph.mem_edgeFinset]
              exact ⟨hvw_adj, by simp⟩
            have hcard_ins : (insert s(v, w₀) EO).card = EO.card + 1 :=
              Finset.card_insert_of_notMem fun h ↦ hw₀_not_EO s(v, w₀) h (by simp)
            have hle := (Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨hsv_mem, hEO_sub⟩)).trans_eq (G.card_incidenceFinset_eq_degree v)
            omega
        have hv_odd : Odd (G.degree v) := (SimpleGraph.mem_oddDegreeFinset G v).mp (hmem_O v hvw₀)
        rw [hv_deg6] at hv_odd
        exact False.elim (Nat.not_even_iff_odd.mpr hv_odd ⟨3, rfl⟩)

/-- Exact evaluation $\mathrm{value}(7) = 10$. -/
theorem minMaxTrailOrder_seven : minMaxTrailOrder 7 = 10 := by
  apply le_antisymm
  · refine (minMaxTrailOrder_le finSevenWitness).trans ?_
    by_contra! hlt
    have h := (le_maxTrailOrder_iff (by decide)).mp hlt
    obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := finSevenWitness_degrees
    have hedge : finSevenWitness.edgeFinset.card = 10 := by
      have hsum := finSevenWitness.sum_degrees_eq_twice_card_edges
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
      change finSevenWitness.degree 0 + (finSevenWitness.degree 1 + (finSevenWitness.degree 2 +
        (finSevenWitness.degree 3 + (finSevenWitness.degree 4 + (finSevenWitness.degree 5 +
        (finSevenWitness.degree 6 + 0)))))) = 2 * finSevenWitness.edgeFinset.card at hsum
      rw [d0, d1, d2, d3, d4, d5, d6] at hsum; omega
    have hodd_set : finSevenWitness.oddDegreeFinset = {1, 2, 3, 4, 5, 6} := by
      ext v; rw [SimpleGraph.mem_oddDegreeFinset]
      fin_cases v <;> simp [d0, d1, d2, d3, d4, d5, d6, Nat.odd_iff]
    have hodd_card : finSevenWitness.oddDegreeFinset.card = 6 := by rw [hodd_set]; decide
    have hedge_c : finSevenWitnessᶜ.edgeFinset.card = 11 := by
      have hsum := card_edgeFinset_add_compl finSevenWitness
      have htop := card_top_edgeFinset (V := Fin 7)
      simp only [Fintype.card_fin] at htop; omega
    have hodd_c_card : finSevenWitnessᶜ.oddDegreeFinset.card = 6 := by
      rw [oddDegreeFinset_compl_of_odd_card finSevenWitness
        (by rw [Fintype.card_fin]; exact ⟨3, rfl⟩), hodd_card]
    rcases h with hG | hGc
    · exact SimpleGraph.not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd
        (by decide) hedge (by omega) hG
    · exact not_hasTrailOfVertices_of_card_edgeFinset_eq_of_four_lt_odd
        (by decide) hedge_c (by omega) hGc
  · refine le_minMaxTrailOrder_iff.mpr fun G ↦ (le_maxTrailOrder_iff (by decide)).mpr ?_
    classical
    have htop := card_top_edgeFinset (V := Fin 7)
    have hsum := card_edgeFinset_add_compl G
    simp only [Fintype.card_fin] at htop
    rcases le_or_gt 11 G.edgeFinset.card with hG | hGlt
    · exact Or.inl (hasTrail_ten_of_eleven_le_card_edgeFinset_fin_seven G hG)
    · exact Or.inr (hasTrail_ten_of_eleven_le_card_edgeFinset_fin_seven Gᶜ (by omega))

end ExactEvaluations

/-! ### 5. Exact Table of Small Trail Ramsey Numbers (`2 ≤ k ≤ 10`) -/

section SmallTable

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_2, \mathcal{T}_2) = 2$. -/
theorem trailRamseyNumber_two_eq_two : trailRamseyNumber 2 2 = 2 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_one]; decide)
    (by rw [minMaxTrailOrder_two])

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_3, \mathcal{T}_3) = 3$. -/
theorem trailRamseyNumber_three_eq_three : trailRamseyNumber 3 3 = 3 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_two]; decide)
    (by rw [minMaxTrailOrder_three])

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_4, \mathcal{T}_4) = 4$. -/
theorem trailRamseyNumber_four_eq_four : trailRamseyNumber 4 4 = 4 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_three]; decide)
    (by rw [minMaxTrailOrder_four])

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_5, \mathcal{T}_5) = 5$. -/
theorem trailRamseyNumber_five_eq_five : trailRamseyNumber 5 5 = 5 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_four]; decide)
    (by rw [minMaxTrailOrder_five])

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_6, \mathcal{T}_6) = 6$. -/
theorem trailRamseyNumber_six_eq_six : trailRamseyNumber 6 6 = 6 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_five]; decide)
    (by rw [minMaxTrailOrder_six]; decide)

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_7, \mathcal{T}_7) = 6$. -/
theorem trailRamseyNumber_seven_eq_six : trailRamseyNumber 7 7 = 6 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_five]; decide)
    (by rw [minMaxTrailOrder_six]; decide)

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_8, \mathcal{T}_8) = 6$. -/
theorem trailRamseyNumber_eight_eq_six : trailRamseyNumber 8 8 = 6 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_five]; decide)
    (by rw [minMaxTrailOrder_six])

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_9, \mathcal{T}_9) = 7$. -/
theorem trailRamseyNumber_nine_eq_seven : trailRamseyNumber 9 9 = 7 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_six]; decide)
    (by rw [minMaxTrailOrder_seven]; decide)

/-- Exact trail Ramsey evaluation $R(\mathcal{T}_{10}, \mathcal{T}_{10}) = 7$. -/
theorem trailRamseyNumber_ten_eq_seven : trailRamseyNumber 10 10 = 7 :=
  trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le (by rw [minMaxTrailOrder_six]; decide)
    (by rw [minMaxTrailOrder_seven])

/-- Exact values of diagonal trail Ramsey numbers $R(\mathcal{T}_k, \mathcal{T}_k)$ for
$2 \le k \le 10$ ($2, 3, 4, 5, 6, 6, 6, 7, 7$). -/
theorem table_one_values :
    trailRamseyNumber 2 2 = 2 ∧ trailRamseyNumber 3 3 = 3 ∧
      trailRamseyNumber 4 4 = 4 ∧ trailRamseyNumber 5 5 = 5 ∧
      trailRamseyNumber 6 6 = 6 ∧ trailRamseyNumber 7 7 = 6 ∧
      trailRamseyNumber 8 8 = 6 ∧ trailRamseyNumber 9 9 = 7 ∧
      trailRamseyNumber 10 10 = 7 :=
  ⟨trailRamseyNumber_two_eq_two, trailRamseyNumber_three_eq_three,
    trailRamseyNumber_four_eq_four, trailRamseyNumber_five_eq_five,
    trailRamseyNumber_six_eq_six, trailRamseyNumber_seven_eq_six,
    trailRamseyNumber_eight_eq_six, trailRamseyNumber_nine_eq_seven,
    trailRamseyNumber_ten_eq_seven⟩

end SmallTable

end Papers.arxiv_2109_00734
