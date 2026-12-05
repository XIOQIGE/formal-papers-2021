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

public import PaperLib.Combinatorics.Ramsey.ClassRamsey
public import PaperLib.Combinatorics.SimpleGraph.EulerianTrails
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2109_00734.TrailClass

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lower Bound for Diagonal Trail Ramsey Numbers

Formalization of Section 3 of Masatoshi Osumi, *Ramsey Numbers of Trails* (`arXiv:2109.00734v1`),
establishing the lower bound on $R(\mathcal{T}_k, \mathcal{T}_k)$ for all $k \ge 1$.

## Main declarations

- **Small-parameter avoidance witnesses (`k = 4, 5, 6`)**: `figTwoGraph`,
  `k4_figure_two_witness`, `figThreeGraph`, `k5_figure_three_witness`, `figFourGraph`,
  `k6_figure_four_witness`.
- **Complete-graph vertex count**: `lemma_two_vertices_of_completeGraph`.
- **Constructive Eulerian subgraphs (`n ≥ 7`) and avoidance**: `antipodalMatching`,
  `baseEulerianGraph`, `baseEulerianGraph_connected`, `baseEulerianGraph_isActiveConnected`,
  `exists_avoid_graph_of_seven_le`, `lemma_three_avoid_subgraph`.
- **Main lower bound theorems**: `theorem_one_lower_bound_le_six`,
  `theorem_one_lower_bound_ge_seven`, `theorem_one_lower_bound`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2109.00734v1`):
- `` (Figure 2): `figTwoGraph`, `k4_figure_two_witness`.
- `` (Figure 3): `figThreeGraph`, `k5_figure_three_witness`.
- `` (Figure 4): `figFourGraph`, `k6_figure_four_witness`.
- ``: `lemma_two_vertices_of_completeGraph`.
- ``: `lemma_three_avoid_subgraph` (with `n6k9AvoidGraph` for $n = 6, k = 9$ and
  `baseEulerianGraph` / `exists_avoid_graph_of_seven_le` for $n \ge 7$).
- ``: `theorem_one_lower_bound`, `theorem_one_lower_bound_le_six`,
  `theorem_one_lower_bound_ge_seven`.

## Formalization Notes

None in the stated theorems; intermediate proof gaps in the $n = 6$ case of the even-$n$
construction and the $2k - 2$ vs. $2k - 1$ edge bound in the $k \ge 7$ reduction are addressed
here and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_00734

open SimpleGraph

/-! ### 1. Small Complementary Witnesses -/

section SmallWitnesses

/-- The 3-vertex graph $P_2 \sqcup K_1$ with a single edge $\{0, 1\}$, whose complement is $P_3$
on $\{0, 1, 2\}$. -/
def figTwoGraph : SimpleGraph (Fin 3) where
  Adj a b := s(a, b) = s(0, 1)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> exact absurd h (by decide)⟩

/-- Decidable adjacency instance for `figTwoGraph`. -/
instance instDecidableRelFigTwoGraphAdj : DecidableRel figTwoGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable (s(a, b) = s((0 : Fin 3), 1)))

/-- Adjacency characterization for `figTwoGraph`. -/
@[simp, grind =]
theorem figTwoGraph_adj (a b : Fin 3) : figTwoGraph.Adj a b ↔ s(a, b) = s(0, 1) := Iff.rfl

private lemma figTwoGraph_card_edgeFinset : figTwoGraph.edgeFinset.card = 1 := by
  have h : figTwoGraph.edgeFinset = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp
  rw [h, Finset.card_singleton]

private lemma figTwoGraph_compl_card_edgeFinset : figTwoGraphᶜ.edgeFinset.card = 2 := by
  have h : figTwoGraphᶜ.edgeFinset = {s(0, 2), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h, Finset.card_pair (by decide)]

/-- Complementary 3-vertex witness showing neither $P_2 \sqcup K_1$ nor its complement $P_3$
contains a 4-vertex trail. -/
theorem k4_figure_two_witness :
    ¬ ClassContains (trailGraphClass 4) figTwoGraph ∧
      ¬ ClassContains (trailGraphClass 4) figTwoGraphᶜ := by
  simp only [classContains_trailGraphClass_iff]
  refine ⟨not_hasTrailOfVertices_of_card_edgeFinset_lt ?_,
    not_hasTrailOfVertices_of_card_edgeFinset_lt ?_⟩
  · rw [figTwoGraph_card_edgeFinset]; decide
  · rw [figTwoGraph_compl_card_edgeFinset]; decide

/-- The 4-vertex star graph $K_{1,3}$ centered at `0`, whose complement is $C_3 \sqcup K_1$. -/
def figThreeGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Decidable adjacency instance for `figThreeGraph`. -/
instance instDecidableRelFigThreeGraphAdj : DecidableRel figThreeGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = (0 : Fin 4) ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))

/-- Adjacency characterization for `figThreeGraph`. -/
@[simp, grind =]
theorem figThreeGraph_adj (a b : Fin 4) :
    figThreeGraph.Adj a b ↔ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) := Iff.rfl

private lemma figThreeGraph_card_edgeFinset : figThreeGraph.edgeFinset.card = 3 := by
  have h : figThreeGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]

private lemma figThreeGraph_compl_card_edgeFinset : figThreeGraphᶜ.edgeFinset.card = 3 := by
  have h : figThreeGraphᶜ.edgeFinset = {s(1, 2), s(1, 3), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]

/-- Complementary 4-vertex witness showing neither $K_{1,3}$ nor its complement $C_3 \sqcup K_1$
contains a 5-vertex trail. -/
theorem k5_figure_three_witness :
    ¬ ClassContains (trailGraphClass 5) figThreeGraph ∧
      ¬ ClassContains (trailGraphClass 5) figThreeGraphᶜ := by
  simp only [classContains_trailGraphClass_iff]
  refine ⟨not_hasTrailOfVertices_of_card_edgeFinset_lt ?_,
    not_hasTrailOfVertices_of_card_edgeFinset_lt ?_⟩
  · rw [figThreeGraph_card_edgeFinset]; decide
  · rw [figThreeGraph_compl_card_edgeFinset]; decide

/-- The 5-vertex bull graph consisting of triangle `0-1-2-0` with pendant edges `0-3` and `1-4`.
Its complement is a self-complementary bull graph on `Fin 5` with 5 edges and 4 odd-degree
vertices. -/
def figFourGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(0, 2) ∨
      s(a, b) = s(0, 3) ∨ s(a, b) = s(1, 4)
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> exact absurd h (by decide)⟩

/-- Decidable adjacency instance for `figFourGraph`. -/
instance instDecidableRelFigFourGraphAdj : DecidableRel figFourGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable (s(a, b) = s((0 : Fin 5), 1) ∨ s(a, b) = s(1, 2) ∨
    s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(1, 4)))

/-- Adjacency characterization for `figFourGraph`. -/
@[simp, grind =]
theorem figFourGraph_adj (a b : Fin 5) :
    figFourGraph.Adj a b ↔
      s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(0, 2) ∨
        s(a, b) = s(0, 3) ∨ s(a, b) = s(1, 4) := Iff.rfl

private lemma figFourGraph_card_edgeFinset : figFourGraph.edgeFinset.card = 5 := by
  have h : figFourGraph.edgeFinset =
      {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h]
  decide

private lemma figFourGraph_compl_card_edgeFinset : figFourGraphᶜ.edgeFinset.card = 5 := by
  have h : figFourGraphᶜ.edgeFinset =
      {s(0, 4), s(1, 3), s(2, 3), s(2, 4), s(3, 4)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h]
  decide

private lemma figFourGraph_oddDegreeFinset :
    figFourGraph.oddDegreeFinset = {0, 1, 3, 4} := by
  ext v
  rw [mem_oddDegreeFinset, ← card_neighborFinset_eq_degree]
  have hdeg : ∀ w : Fin 5,
      figFourGraph.neighborFinset w = Finset.univ.filter (figFourGraph.Adj w) := fun w ↦ by
    ext u; simp [mem_neighborFinset]
  rw [hdeg]
  fin_cases v <;> decide

private lemma figFourGraph_compl_oddDegreeFinset :
    figFourGraphᶜ.oddDegreeFinset = {0, 1, 3, 4} := by
  ext v
  rw [mem_oddDegreeFinset, ← card_neighborFinset_eq_degree]
  have hdeg : ∀ w : Fin 5,
      figFourGraphᶜ.neighborFinset w = Finset.univ.filter (figFourGraphᶜ.Adj w) := fun w ↦ by
    ext u; simp [mem_neighborFinset]
  rw [hdeg]
  fin_cases v <;> decide

/-- Complementary 5-vertex witness showing neither the bull graph nor its complement contains a
6-vertex trail, since both have 5 edges and 4 odd-degree vertices. -/
theorem k6_figure_four_witness :
    ¬ ClassContains (trailGraphClass 6) figFourGraph ∧
      ¬ ClassContains (trailGraphClass 6) figFourGraphᶜ := by
  simp only [classContains_trailGraphClass_iff]
  refine ⟨not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd (by decide)
    figFourGraph_card_edgeFinset ?_,
    not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd (by decide)
    figFourGraph_compl_card_edgeFinset ?_⟩
  · rw [figFourGraph_oddDegreeFinset]; decide
  · rw [figFourGraph_compl_oddDegreeFinset]; decide

end SmallWitnesses

/-! ### 2. Complete-Graph Vertex Count Formula -/

section CompleteVertices

/-- A nonempty complete graph on `n` vertices with `m` edges satisfies
`n = (1 + √(1 + 8m)) / 2`. -/
theorem lemma_two_vertices_of_completeGraph {n m : ℕ} (hn : 1 ≤ n)
    (hm : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = m) :
    (n : ℝ) = (1 + Real.sqrt (1 + 8 * (m : ℝ))) / 2 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right] at hm
  have h2m : 2 * m = n * (n - 1) := by
    rw [← hm, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self n |>.two_dvd
  have h2mR : (2 : ℝ) * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * m : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2m
    push_cast [hn] at hcast
    exact hcast
  have hsq : 1 + 8 * (m : ℝ) = (2 * (n : ℝ) - 1) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ 2 * (n : ℝ) - 1 := by
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  rw [hsq, Real.sqrt_sq hnn]
  ring

end CompleteVertices

/-! ### 3. Constructive Eulerian Subgraphs and Avoidance for `k ≥ 7` -/

section AvoidanceConstruction

private lemma card_edgeFinset_add_compl {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] [Fintype Gᶜ.edgeSet] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heGc
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at heG heGc
      exact ((G.compl_adj a b).mp heGc).2 heG
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      by_cases hab : G.Adj a b
      · simp [hab, G.ne_of_adj hab]
      · simp [hab]
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma oddDegreeFinset_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.oddDegreeFinset = G₂.oddDegreeFinset := by
  subst h
  congr!

private def n6k9AvoidGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) ∨
      s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(1, 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap]))))⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> exact absurd h (by decide)⟩

private instance instDecidableRelN6k9AvoidGraphAdj : DecidableRel n6k9AvoidGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = (0 : Fin 6) ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) ∨
    s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(1, 3)))

@[simp]
private lemma n6k9AvoidGraph_adj (a b : Fin 6) :
    n6k9AvoidGraph.Adj a b ↔
      (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) ∨
        s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(1, 3) := Iff.rfl

private lemma n6k9AvoidGraph_card_edgeFinset : n6k9AvoidGraph.edgeFinset.card = 8 := by
  have h : n6k9AvoidGraph.edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(2, 3), s(1, 3)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [h]
  decide

private lemma n6k9AvoidGraph_oddDegreeFinset : n6k9AvoidGraph.oddDegreeFinset = Finset.univ := by
  ext v
  simp only [mem_oddDegreeFinset, Finset.mem_univ, iff_true, ← card_neighborFinset_eq_degree]
  have hdeg : ∀ w : Fin 6,
      n6k9AvoidGraph.neighborFinset w = Finset.univ.filter (n6k9AvoidGraph.Adj w) := fun w ↦ by
    ext u; simp [mem_neighborFinset]
  rw [hdeg]
  fin_cases v <;> decide

private lemma n6k9AvoidGraph_avoid :
    ¬ ClassContains (trailGraphClass 9) n6k9AvoidGraph ∧
      ¬ ClassContains (trailGraphClass 9) n6k9AvoidGraphᶜ := by
  simp only [classContains_trailGraphClass_iff]
  have h15 : Nat.choose 6 2 = 15 := by decide
  have hsum := card_edgeFinset_add_compl n6k9AvoidGraph
  rw [n6k9AvoidGraph_card_edgeFinset, h15] at hsum
  have hc_lt : n6k9AvoidGraphᶜ.edgeFinset.card < 9 - 1 := by omega
  refine ⟨not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd (by decide)
    n6k9AvoidGraph_card_edgeFinset ?_,
    not_hasTrailOfVertices_of_card_edgeFinset_lt hc_lt⟩
  rw [n6k9AvoidGraph_oddDegreeFinset, Finset.card_univ, Fintype.card_fin]
  decide

/-- Perfect antipodal matching on `Fin n` joining `i` and `(i + n / 2) mod n` symmetrically. When
`n` is even and `2 ≤ n`, this is a 1-regular graph on `Fin n` edge-disjoint from `cycleGraph n`
for `4 ≤ n`. -/
def antipodalMatching (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ j.1 = (i.1 + n / 2) % n ∧ i.1 = (j.1 + n / 2) % n
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `antipodalMatching n`. -/
instance instDecidableRelAntipodalMatchingAdj (n : ℕ) :
    DecidableRel (antipodalMatching n).Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ j.1 = (i.1 + n / 2) % n ∧ i.1 = (j.1 + n / 2) % n))

/-- Adjacency characterization for `antipodalMatching n`. -/
@[simp, grind =]
theorem antipodalMatching_adj {n : ℕ} (i j : Fin n) :
    (antipodalMatching n).Adj i j ↔
      i ≠ j ∧ j.1 = (i.1 + n / 2) % n ∧ i.1 = (j.1 + n / 2) % n := Iff.rfl

private lemma antipodalMatching_mate_adj {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (v : Fin n) :
    (antipodalMatching n).Adj v ⟨(v.1 + n / 2) % n, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨q, rfl⟩ := heven
  have hq : 1 ≤ q := by omega
  have hhalf : (q + q) / 2 = q := by omega
  have hvlt : v.1 < q + q := v.2
  rw [antipodalMatching_adj, hhalf]
  refine ⟨?_, rfl, ?_⟩
  · intro h
    have hval : v.1 = (v.1 + q) % (q + q) := congrArg Fin.val h
    by_cases hlt : v.1 < q
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have hmod : (v.1 + q) % (q + q) = v.1 - q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod] at hval; omega
  · dsimp only
    by_cases hlt : v.1 < q
    · have hmod1 : (v.1 + q) % (q + q) = v.1 + q := Nat.mod_eq_of_lt (by omega)
      rw [hmod1, add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
    · have hmod : (v.1 + q) % (q + q) = v.1 - q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod, show v.1 - q + q = v.1 by omega, Nat.mod_eq_of_lt hvlt]

/-- In `antipodalMatching n` for even `n ≥ 2`, every vertex has degree `1`. -/
theorem antipodalMatching_degree_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (v : Fin n) :
    (antipodalMatching n).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree]
  let w : Fin n := ⟨(v.1 + n / 2) % n, Nat.mod_lt _ (by omega)⟩
  have hw : (antipodalMatching n).neighborFinset v = {w} := by
    ext u
    rw [mem_neighborFinset, Finset.mem_singleton, antipodalMatching_adj]
    refine ⟨fun ⟨_, hu1, _⟩ ↦ Fin.ext hu1, fun hu ↦ ?_⟩
    subst hu
    exact antipodalMatching_mate_adj hn heven v
  rw [hw, Finset.card_singleton]

/-- For `n ≥ 4`, `cycleGraph n` and `antipodalMatching n` are edge-disjoint. -/
theorem disjoint_cycleGraph_antipodalMatching {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (cycleGraph n) (antipodalMatching n) := by
  rw [disjoint_left]
  intro u v hcyc hant
  have : NeZero n := ⟨by omega⟩
  rw [antipodalMatching_adj] at hant
  have h1 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc
  have hv_eq : v = u + ⟨n / 2, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add]
    exact hant.2.1
  have hval1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rcases h1 with hvu | huv
  · have hadd : u + ⟨n / 2, by omega⟩ = u + 1 := hv_eq.symm.trans hvu
    have hval := congrArg Fin.val (add_left_cancel hadd)
    change n / 2 = (1 : Fin n).val at hval
    rw [hval1] at hval
    omega
  · have hadd : u + (⟨n / 2, by omega⟩ + 1) = u + 0 := by
      rw [← add_assoc, ← hv_eq, ← huv, add_zero]
    have hval := congrArg Fin.val (add_left_cancel hadd)
    change (n / 2 + (1 : Fin n).val) % n = 0 at hval
    rw [hval1, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- Complementary base Eulerian graph on `Fin n`: `(cycleGraph n)ᶜ` when `n` is odd, and
`(cycleGraph n ⊔ antipodalMatching n)ᶜ` when `n` is even. -/
def baseEulerianGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if n % 2 = 0 then (cycleGraph n ⊔ antipodalMatching n)ᶜ else (cycleGraph n)ᶜ

/-- Definitional unfolding of `baseEulerianGraph n`. -/
theorem baseEulerianGraph_def (n : ℕ) :
    baseEulerianGraph n =
      if n % 2 = 0 then (cycleGraph n ⊔ antipodalMatching n)ᶜ else (cycleGraph n)ᶜ := by rfl

/-- Decidable adjacency instance for `baseEulerianGraph n`. -/
instance instDecidableRelBaseEulerianGraphAdj (n : ℕ) :
    DecidableRel (baseEulerianGraph n).Adj := by
  rw [baseEulerianGraph_def]
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
    infer_instance
  · simp only [h, ↓reduceIte]
    infer_instance

/-- When `n` is even, `baseEulerianGraph n` equals `(cycleGraph n ⊔ antipodalMatching n)ᶜ`. -/
theorem baseEulerianGraph_of_even {n : ℕ} (heven : Even n) :
    baseEulerianGraph n = (cycleGraph n ⊔ antipodalMatching n)ᶜ := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp heven
  rw [baseEulerianGraph_def, ite_eq_left_iff]
  exact fun h ↦ absurd hmod h

/-- When `n` is odd, `baseEulerianGraph n` equals `(cycleGraph n)ᶜ`. -/
theorem baseEulerianGraph_of_odd {n : ℕ} (hodd : Odd n) :
    baseEulerianGraph n = (cycleGraph n)ᶜ := by
  have hmod : n % 2 ≠ 0 := by rw [Nat.odd_iff.mp hodd]; decide
  rw [baseEulerianGraph_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hmod

/-- `baseEulerianGraph n` is edge-disjoint from `cycleGraph n`. -/
theorem baseEulerianGraph_disjoint_cycleGraph (n : ℕ) :
    Disjoint (baseEulerianGraph n) (cycleGraph n) := by
  rw [disjoint_left]
  intro u v hB hC
  rcases Nat.even_or_odd n with heven | hodd
  · rw [baseEulerianGraph_of_even heven, compl_adj, sup_adj] at hB
    exact hB.2 (Or.inl hC)
  · rw [baseEulerianGraph_of_odd hodd, compl_adj] at hB
    exact hB.2 hC

private lemma degree_eq_of_graph_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst h
  congr!

/-- For odd `n ≥ 3`, `baseEulerianGraph n` is `(n - 3)`-regular. -/
theorem baseEulerianGraph_degree_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (v : Fin n) :
    (baseEulerianGraph n).degree v = n - 3 := by
  classical
  have hdeg_cyc : (cycleGraph n).degree v = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le
  rw [degree_eq_of_graph_eq (baseEulerianGraph_of_odd hodd) v, degree_compl, Fintype.card_fin,
    hdeg_cyc]
  omega

/-- For even `n ≥ 4`, `baseEulerianGraph n` is `(n - 4)`-regular. -/
theorem baseEulerianGraph_degree_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (v : Fin n) :
    (baseEulerianGraph n).degree v = n - 4 := by
  classical
  have hdeg_cyc : (cycleGraph n).degree v = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le
  have hdeg_ant : (antipodalMatching n).degree v = 1 :=
    antipodalMatching_degree_of_even (by omega) heven v
  have hdisj := disjoint_cycleGraph_antipodalMatching hn
  have hdeg_sup : (cycleGraph n ⊔ antipodalMatching n).degree v = 3 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint v hdisj,
      Finset.card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      hdeg_cyc, hdeg_ant]
  rw [degree_eq_of_graph_eq (baseEulerianGraph_of_even heven) v, degree_compl, Fintype.card_fin,
    hdeg_sup]
  omega

/-- For `n ≥ 7`, every vertex of `baseEulerianGraph n` has even degree. -/
theorem even_baseEulerianGraph_degree {n : ℕ} (hn : 7 ≤ n) (v : Fin n) :
    Even ((baseEulerianGraph n).degree v) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [baseEulerianGraph_degree_of_even (by omega) heven v]
    obtain ⟨q, rfl⟩ := heven
    exact ⟨q - 2, by omega⟩
  · rw [baseEulerianGraph_degree_of_odd (by omega) hodd v]
    obtain ⟨q, rfl⟩ := hodd
    exact ⟨q - 1, by omega⟩

/-- For `n ≥ 7`, `baseEulerianGraph n` is connected (note that for even `n ≥ 7`, we automatically
have `n ≥ 8`, so every vertex has degree `n - 4 ≥ n / 2`). -/
theorem baseEulerianGraph_connected {n : ℕ} (hn : 7 ≤ n) : (baseEulerianGraph n).Connected := by
  classical
  have hdeg_ge : ∀ v : Fin n, n - 4 ≤ (baseEulerianGraph n).degree v := fun v ↦ by
    rcases Nat.even_or_odd n with heven | hodd
    · rw [baseEulerianGraph_degree_of_even (by omega) heven v]
    · rw [baseEulerianGraph_degree_of_odd (by omega) hodd v]; omega
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
  by_cases huv : u = v
  · subst huv; exact Reachable.rfl
  · by_cases hadj : (baseEulerianGraph n).Adj u v
    · exact hadj.reachable
    · have hsub :
          (baseEulerianGraph n).neighborFinset u ∪ (baseEulerianGraph n).neighborFinset v ⊆
            (Finset.univ \ {u, v} : Finset (Fin n)) := by
        intro w hw
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ w, fun hwuv ↦ ?_⟩
        rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at hw
        rcases hwuv with rfl | rfl
        · rcases hw with h | h
          · exact (baseEulerianGraph n).loopless.irrefl w h
          · exact hadj h.symm
        · rcases hw with h | h
          · exact hadj h
          · exact (baseEulerianGraph n).loopless.irrefl w h
      have hcard_sdiff : (Finset.univ \ {u, v} : Finset (Fin n)).card = n - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair huv]
      have hunion_le :
          ((baseEulerianGraph n).neighborFinset u ∪
            (baseEulerianGraph n).neighborFinset v).card ≤ n - 2 :=
        (Finset.card_le_card hsub).trans_eq hcard_sdiff
      have hsum_deg :
          ((baseEulerianGraph n).neighborFinset u).card +
            ((baseEulerianGraph n).neighborFinset v).card > n - 2 := by
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
        rcases Nat.even_or_odd n with heven | hodd
        · have hn8 : 8 ≤ n := by obtain ⟨q, rfl⟩ := heven; omega
          have hu := baseEulerianGraph_degree_of_even (by omega) heven u
          have hv := baseEulerianGraph_degree_of_even (by omega) heven v
          omega
        · have hu := hdeg_ge u
          have hv := hdeg_ge v
          have huo := baseEulerianGraph_degree_of_odd (by omega) hodd u
          have hvo := baseEulerianGraph_degree_of_odd (by omega) hodd v
          omega
      have hinter :
          ((baseEulerianGraph n).neighborFinset u ∩
            (baseEulerianGraph n).neighborFinset v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hci := Finset.card_union_add_card_inter
          ((baseEulerianGraph n).neighborFinset u) ((baseEulerianGraph n).neighborFinset v)
        rw [hempty, Finset.card_empty, add_zero] at hci
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact hw.1.reachable.trans hw.2.symm.reachable

/-- For `n ≥ 7`, `baseEulerianGraph n` is actively connected. -/
theorem baseEulerianGraph_isActiveConnected {n : ℕ} (hn : 7 ≤ n) :
    (baseEulerianGraph n).IsActiveConnected :=
  (baseEulerianGraph_connected hn).isActiveConnected

/-- Edge count of `baseEulerianGraph n` for odd `n ≥ 3`:
`2 * |E(baseEulerianGraph n)| = n * (n - 3)`. -/
theorem two_mul_card_edgeFinset_baseEulerianGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    2 * (baseEulerianGraph n).edgeFinset.card = n * (n - 3) := by
  classical
  have hsum := (baseEulerianGraph n).sum_degrees_eq_twice_card_edges
  have hreg : ∑ v : Fin n, (baseEulerianGraph n).degree v = n * (n - 3) := by
    simp [baseEulerianGraph_degree_of_odd hn hodd]
  omega

/-- Edge count of `baseEulerianGraph n` for even `n ≥ 4`:
`2 * |E(baseEulerianGraph n)| = n * (n - 4)`. -/
theorem two_mul_card_edgeFinset_baseEulerianGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    2 * (baseEulerianGraph n).edgeFinset.card = n * (n - 4) := by
  classical
  have hsum := (baseEulerianGraph n).sum_degrees_eq_twice_card_edges
  have hreg : ∑ v : Fin n, (baseEulerianGraph n).degree v = n * (n - 4) := by
    simp [baseEulerianGraph_degree_of_even hn heven]
  omega

private def walkGraph {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    SimpleGraph V where
  Adj x y := s(x, y) ∈ p.edges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x hx ↦ G.loopless.irrefl x (p.edges_subset_edgeSet hx)⟩

private lemma walkGraph_le {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkGraph p ≤ G := fun _ _ h ↦ G.mem_edgeSet.mp (p.edges_subset_edgeSet h)

private lemma walkGraph_edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) [Fintype (walkGraph p).edgeSet] :
    (walkGraph p).edgeFinset = p.edges.toFinset := by
  ext e
  induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, List.mem_toFinset]
    rfl

private lemma walkGraph_card_edgeFinset {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) [Fintype (walkGraph p).edgeSet] :
    (walkGraph p).edgeFinset.card = p.length := by
  classical
  have heq : (walkGraph p).edgeFinset = p.edges.toFinset := walkGraph_edgeFinset p
  rw [heq, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

private lemma walkGraph_degree_eq_countP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    [DecidableRel (walkGraph p).Adj] (w : V) :
    (walkGraph p).degree w = p.edges.countP (fun e ↦ w ∈ e) := by
  classical
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, walkGraph_edgeFinset]
  have hfin : p.edges.toFinset = hp.edgesFinset := by
    ext e; simp [Walk.IsTrail.edgesFinset]
  rw [hfin, Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
  exact Multiset.coe_countP _ _

private lemma walkGraph_odd_degree_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    [DecidableRel (walkGraph p).Adj] (w : V) :
    Odd ((walkGraph p).degree w) ↔ (u ≠ v ∧ (w = u ∨ w = v)) := by
  classical
  have hid := Walk.edges_countP_mem_add_endpoints p w
  rw [← walkGraph_degree_eq_countP hp w] at hid
  by_cases huv : u = v
  · subst huv
    have hev : Even ((walkGraph p).degree w) := by
      by_cases hwu : w = u
      · rw [hwu] at hid ⊢
        simp only [↓reduceIte] at hid
        exact ⟨p.support.count u - 1, by omega⟩
      · simp only [hwu, ↓reduceIte, add_zero] at hid
        exact ⟨p.support.count w, by omega⟩
    exact iff_of_false (Nat.not_odd_iff_even.mpr hev) fun ⟨h, _⟩ ↦ h rfl
  · by_cases hwu : w = u
    · subst hwu
      have hne : w ≠ v := huv
      simp only [↓reduceIte, hne, add_zero] at hid
      exact iff_of_true ⟨p.support.count w - 1, by omega⟩ ⟨huv, Or.inl rfl⟩
    · by_cases hwv : w = v
      · subst hwv
        simp only [hwu, ↓reduceIte, add_zero] at hid
        exact iff_of_true ⟨p.support.count w - 1, by omega⟩ ⟨huv, Or.inr rfl⟩
      · simp only [hwu, hwv, ↓reduceIte, add_zero] at hid
        have hev : Even ((walkGraph p).degree w) := ⟨p.support.count w, by omega⟩
        exact iff_of_false (Nat.not_odd_iff_even.mpr hev) fun ⟨_, h⟩ ↦ h.elim hwu hwv

private lemma oddDegreeFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    ∀ v : V,
      v ∈ (G.deleteEdges (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V))).oddDegreeFinset ↔
        ((v = x ∨ v = y) ↔ v ∉ G.oddDegreeFinset) := by
  let s : Finset (Sym2 V) := {s(x, y)}
  have hs_mem : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr hxy
  have hinc : ∀ v : V, (G.deleteEdges (s : Set (Sym2 V))).incidenceFinset v =
      G.incidenceFinset v \ s := fun v ↦ by
    ext e
    simp only [incidenceFinset_eq_filter, edgeFinset_deleteEdges, Finset.mem_filter,
      Finset.mem_sdiff]
    tauto
  intro v
  rw [mem_oddDegreeFinset, mem_oddDegreeFinset]
  by_cases hv : v = x ∨ v = y
  · have hv_mem : v ∈ s(x, y) := by rcases hv with rfl | rfl <;> simp
    have hs_sub : s ⊆ G.incidenceFinset v := by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      rw [incidenceFinset_eq_filter, Finset.mem_filter]
      exact ⟨hs_mem, hv_mem⟩
    have hdeg : (G.deleteEdges (s : Set (Sym2 V))).degree v + 1 = G.degree v := by
      rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc v,
        Finset.card_sdiff_of_subset hs_sub, Finset.card_singleton]
      have h1 : 1 ≤ (G.incidenceFinset v).card :=
        Finset.card_pos.mpr ⟨s(x, y), hs_sub (Finset.mem_singleton_self _)⟩
      omega
    have hflip : Odd ((G.deleteEdges (s : Set (Sym2 V))).degree v) ↔ ¬ Odd (G.degree v) := by
      rcases Nat.even_or_odd (G.degree v) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : 1 ≤ m := by omega
        exact iff_of_true ⟨m - 1, by omega⟩ (Nat.not_odd_iff_even.mpr ⟨m, hm⟩)
      · exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩) (not_not.mpr ⟨m, hm⟩)
    have hflip' : Odd ((G.deleteEdges (s : Set (Sym2 V))).degree v) ↔
        ((v = x ∨ v = y) ↔ ¬ Odd (G.degree v)) := by
      simpa [hv] using hflip
    exact hflip'
  · have hv_not : v ∉ s(x, y) := by
      intro hmem
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hv (Or.inl rfl)
      · exact hv (Or.inr rfl)
    have hdisj : Disjoint (G.incidenceFinset v) s := by
      rw [Finset.disjoint_singleton_right, incidenceFinset_eq_filter, Finset.mem_filter]
      exact fun ⟨_, h⟩ ↦ hv_not h
    have hdeg : (G.deleteEdges (s : Set (Sym2 V))).degree v = G.degree v := by
      rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc v,
        Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    have hstay : Odd ((G.deleteEdges (s : Set (Sym2 V))).degree v) ↔
        ((v = x ∨ v = y) ↔ ¬ Odd (G.degree v)) := by
      rw [hdeg]
      simp [hv]
    exact hstay

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  classical
  have hsum := (cycleGraph n).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (cycleGraph n).degree v = 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma exists_deleteTwo_four_odd_empty {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (S : SimpleGraph (Fin n)) [DecidableRel S.Adj] (hcyc : cycleGraph n ≤ S)
    (hempty : S.oddDegreeFinset = ∅) :
    ∃ (e₁ e₂ : Sym2 (Fin n)),
      e₁ ∈ S.edgeFinset ∧ e₂ ∈ S.edgeFinset ∧ e₁ ≠ e₂ ∧
      (S.deleteEdges (({e₁, e₂} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).oddDegreeFinset.card
        = 4 := by
  have hv1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hv2 : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have hv3 : (3 : Fin n).val = 3 := by change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  have h01 : (cycleGraph n).Adj 0 1 := by
    simpa using TauCeti.cycleGraph_adj_add_one (by omega) (0 : Fin n)
  have h23 : (cycleGraph n).Adj 2 3 := by
    have h := TauCeti.cycleGraph_adj_add_one (by omega) (2 : Fin n)
    have h3 : (2 : Fin n) + 1 = 3 := by
      apply Fin.ext
      rw [Fin.val_add, hv1, hv2, hv3, Nat.mod_eq_of_lt (by omega)]
    rwa [h3] at h
  have h01_S : S.Adj 0 1 := hcyc h01
  have h23_S : S.Adj 2 3 := hcyc h23
  have h01_ne : (0 : Fin n) ≠ 1 := S.ne_of_adj h01_S
  have h23_ne : (2 : Fin n) ≠ 3 := S.ne_of_adj h23_S
  have h02 : (0 : Fin n) ≠ 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, hv2] at this; omega
  have h03 : (0 : Fin n) ≠ 3 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, hv3] at this; omega
  have h12 : (1 : Fin n) ≠ 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [hv1, hv2] at this; omega
  have h13 : (1 : Fin n) ≠ 3 := fun h ↦ by
    have := congrArg Fin.val h; rw [hv1, hv3] at this; omega
  have he_ne : s((0 : Fin n), 1) ≠ s(2, 3) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    exacts [h02 h, h03 h]
  let S₁ := S.deleteEdges (({s((0 : Fin n), 1)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hS1_odd : S₁.oddDegreeFinset = {0, 1} := by
    ext v
    rw [oddDegreeFinset_deleteEdges_singleton h01_S v, hempty]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have h23_S1 : S₁.Adj 2 3 := deleteEdges_adj.mpr ⟨h23_S, by simpa using he_ne.symm⟩
  let S₂ := S₁.deleteEdges (({s((2 : Fin n), 3)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hS2_eq : S₂ = S.deleteEdges (({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin n))) :
      Set (Sym2 (Fin n))) := by
    dsimp only [S₂, S₁]
    rw [deleteEdges_deleteEdges]
    congr 1
    ext e
    simp [or_comm]
  have hS2_odd : S₂.oddDegreeFinset = {0, 1, 2, 3} := by
    ext v
    rw [oddDegreeFinset_deleteEdges_singleton h23_S1 v, hS1_odd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hv0 : v = 0 <;> by_cases hv1' : v = 1 <;>
      by_cases hv2' : v = 2 <;> by_cases hv3' : v = 3 <;> simp_all
  refine ⟨s(0, 1), s(2, 3), mem_edgeFinset.mpr h01_S, mem_edgeFinset.mpr h23_S, he_ne, ?_⟩
  rw [← oddDegreeFinset_eq_of_eq hS2_eq, hS2_odd]
  rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23_ne]

private lemma exists_deleteTwo_four_odd {n : ℕ} [NeZero n] (hn : 7 ≤ n) (S : SimpleGraph (Fin n))
    [DecidableRel S.Adj] (hcyc : cycleGraph n ≤ S)
    (hodd : S.oddDegreeFinset = ∅ ∨
      ∃ b : Fin n, b ≠ (0 : Fin n) ∧ S.oddDegreeFinset = {0, b}) :
    ∃ (e₁ e₂ : Sym2 (Fin n)),
      e₁ ∈ S.edgeFinset ∧ e₂ ∈ S.edgeFinset ∧ e₁ ≠ e₂ ∧
      (S.deleteEdges (({e₁, e₂} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).oddDegreeFinset.card
        = 4 := by
  rcases hodd with hempty | ⟨b, hb0, hpair⟩
  · exact exists_deleteTwo_four_odd_empty hn S hcyc hempty
  · have hv1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hcyc_0_1 : (cycleGraph n).Adj 0 1 := by
      simpa using TauCeti.cycleGraph_adj_add_one (by omega) (0 : Fin n)
    have hcyc_neg1_0 : (cycleGraph n).Adj (-1) 0 := by
      have h := TauCeti.cycleGraph_adj_add_one (by omega) (-1 : Fin n)
      simpa using h
    have hcyc_0_neg1 : (cycleGraph n).Adj 0 (-1) := hcyc_neg1_0.symm
    have h1_ne_neg1 : (1 : Fin n) ≠ -1 := by
      intro heq
      have hval := congrArg Fin.val heq
      have hvneg : (-1 : Fin n).val = n - 1 := by
        rw [Fin.val_neg, hv1]
        simp [show n ≠ 1 by omega]
      rw [hv1, hvneg] at hval
      omega
    obtain ⟨a', ha'_adj, ha'_ne_b⟩ :
        ∃ a' : Fin n, (cycleGraph n).Adj 0 a' ∧ a' ≠ b := by
      by_cases h1b : (1 : Fin n) = b
      · exact ⟨-1, hcyc_0_neg1, fun h ↦ h1_ne_neg1 (h1b.trans h.symm)⟩
      · exact ⟨1, hcyc_0_1, h1b⟩
    have ha'_ne_0 : a' ≠ 0 := ((cycleGraph n).ne_of_adj ha'_adj).symm
    have h0a_S : S.Adj 0 a' := hcyc ha'_adj
    let S₁ := S.deleteEdges (({s(0, a')} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    have hS1_odd : S₁.oddDegreeFinset = {a', b} := by
      ext v
      rw [oddDegreeFinset_deleteEdges_singleton h0a_S v, hpair]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hv0 : v = 0
      · subst hv0
        have h0a : (0 : Fin n) ≠ a' := ha'_ne_0.symm
        have h0b : (0 : Fin n) ≠ b := hb0.symm
        simp [h0a, h0b]
      · by_cases hva : v = a'
        · subst hva; simp [hv0, ha'_ne_b]
        · by_cases hvb : v = b
          · subst hvb; simp [hv0, hva]
          · simp [hv0, hva, hvb]
    have hcyc_card : (cycleGraph n).edgeFinset.card = n := card_edgeFinset_cycleGraph (by omega)
    have hinc_a' : ((cycleGraph n).incidenceFinset a').card = 2 := by
      rw [card_incidenceFinset_eq_degree]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le
    have hinc_b : ((cycleGraph n).incidenceFinset b).card = 2 := by
      rw [card_incidenceFinset_eq_degree]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le
    have hinc_lt :
        ((cycleGraph n).incidenceFinset a' ∪ (cycleGraph n).incidenceFinset b).card <
          (cycleGraph n).edgeFinset.card := by
      have hu := Finset.card_union_le
        ((cycleGraph n).incidenceFinset a') ((cycleGraph n).incidenceFinset b)
      omega
    obtain ⟨e₂, he₂_cyc, he₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hinc_lt
    rw [Finset.mem_union, mem_incidenceFinset, mem_incidenceFinset, not_or] at he₂_not
    have ha'_not_e2 : a' ∉ e₂ := fun ha_mem ↦ he₂_not.1 ⟨mem_edgeFinset.mp he₂_cyc, ha_mem⟩
    have hb_not_e2 : b ∉ e₂ := fun hb_mem ↦ he₂_not.2 ⟨mem_edgeFinset.mp he₂_cyc, hb_mem⟩
    induction e₂ using Sym2.ind with | _ x y =>
      have hxy_cyc : (cycleGraph n).Adj x y := mem_edgeFinset.mp he₂_cyc
      have hxy_ne : x ≠ y := (cycleGraph n).ne_of_adj hxy_cyc
      have hxy_S : S.Adj x y := hcyc hxy_cyc
      have hxa' : x ≠ a' := fun h ↦ ha'_not_e2 (h ▸ Sym2.mem_mk_left _ _)
      have hya' : y ≠ a' := fun h ↦ ha'_not_e2 (h ▸ Sym2.mem_mk_right _ _)
      have hxb : x ≠ b := fun h ↦ hb_not_e2 (h ▸ Sym2.mem_mk_left _ _)
      have hyb : y ≠ b := fun h ↦ hb_not_e2 (h ▸ Sym2.mem_mk_right _ _)
      have he_ne : s(0, a') ≠ s(x, y) := fun heq ↦
        ha'_not_e2 (heq ▸ Sym2.mem_mk_right _ _)
      have hxy_S1 : S₁.Adj x y :=
        deleteEdges_adj.mpr ⟨hxy_S, by simpa using he_ne.symm⟩
      let S₂ := S₁.deleteEdges (({s(x, y)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
      have hS2_eq : S₂ = S.deleteEdges (({s(0, a'), s(x, y)} : Finset (Sym2 (Fin n))) :
          Set (Sym2 (Fin n))) := by
        dsimp only [S₂, S₁]
        rw [deleteEdges_deleteEdges]
        congr 1
        ext e
        simp [or_comm]
      have hS2_odd : S₂.oddDegreeFinset = {x, y, a', b} := by
        ext v
        rw [oddDegreeFinset_deleteEdges_singleton hxy_S1 v, hS1_odd]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hvx : v = x
        · subst hvx; simp [hxa', hxb]
        · by_cases hvy : v = y
          · subst hvy; simp [hya', hyb]
          · by_cases hva : v = a'
            · subst hva; simp [hvx, hvy]
            · by_cases hvb : v = b
              · subst hvb; simp [hvx, hvy]
              · simp [hvx, hvy, hva, hvb]
      refine ⟨s(0, a'), s(x, y), mem_edgeFinset.mpr h0a_S, mem_edgeFinset.mpr hxy_S, he_ne, ?_⟩
      rw [← oddDegreeFinset_eq_of_eq hS2_eq, hS2_odd]
      rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxa', hxb]),
        Finset.card_insert_of_notMem (by simp [hya', hyb]),
        Finset.card_pair ha'_ne_b]

/-- Constructive avoidance for $k \ge 7$ and $n \ge 7$ in the boundary regime
$2k - 3 \le \binom{n}{2} \le 2k - 2$: using a closed Eulerian trail of `baseEulerianGraph n`,
joining its prefix of length $k + 1 - n$ with `cycleGraph n`, and deleting two edges from
`cycleGraph n` produces a graph $S'$ on `Fin n` with $k - 1$ edges and $4$ odd-degree vertices
such that neither $S'$ nor $(S')^c$ contains a $k$-vertex trail. -/
theorem exists_avoid_graph_of_seven_le {k n : ℕ} (hk : 7 ≤ k) (hn : 7 ≤ n)
    (hm_lo : 2 * k - 3 ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card)
    (hm_hi : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ 2 * k - 2) :
    ∃ G : SimpleGraph (Fin n),
      ¬ ClassContains (trailGraphClass k) G ∧
        ¬ ClassContains (trailGraphClass k) Gᶜ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hm_eq : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h6n : 6 * n ≤ n * (n - 1) := by
    rw [Nat.mul_comm n (n - 1)]
    exact Nat.mul_le_mul_right n (by omega : 6 ≤ n - 1)
  have hn_lt_k : n < k := by omega
  let t : ℕ := k + 1 - n
  have ht_pos : 1 ≤ t := by omega
  let B := baseEulerianGraph n
  have hB_card_ge : t ≤ B.edgeFinset.card := by
    rcases Nat.even_or_odd n with heven | hodd
    · have hn8 : 8 ≤ n := by obtain ⟨q, rfl⟩ := heven; omega
      have hB2 := two_mul_card_edgeFinset_baseEulerianGraph_of_even (by omega) heven
      have hid : n * (n - 1) = n * (n - 4) + 3 * n := by
        rw [show n - 1 = (n - 4) + 3 by omega, mul_add, Nat.mul_comm n 3]
      have h7n : 7 * n ≤ n * (n - 1) := by
        rw [Nat.mul_comm n (n - 1)]
        exact Nat.mul_le_mul_right n (by omega : 7 ≤ n - 1)
      have hB_eq :
          2 * B.edgeFinset.card + 3 * n = 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
        change 2 * (baseEulerianGraph n).edgeFinset.card + 3 * n = _
        linarith
      have h7n' : 7 * n ≤ 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by linarith
      dsimp only [t]
      omega
    · have hB2 := two_mul_card_edgeFinset_baseEulerianGraph_of_odd (by omega) hodd
      have hid : n * (n - 1) = n * (n - 3) + 2 * n := by
        rw [show n - 1 = (n - 3) + 2 by omega, mul_add, Nat.mul_comm n 2]
      have hB_eq :
          2 * B.edgeFinset.card + 2 * n = 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
        change 2 * (baseEulerianGraph n).edgeFinset.card + 2 * n = _
        linarith
      dsimp only [t]
      omega
  have h0_not_iso : ¬ B.IsIsolated (0 : Fin n) := fun hiso ↦ by
    have hdeg0 : B.degree 0 = 0 := hiso.degree_eq_zero
    rcases Nat.even_or_odd n with heven | hodd
    · have h : B.degree 0 = n - 4 := by convert baseEulerianGraph_degree_of_even (by omega) heven 0
      omega
    · have h : B.degree 0 = n - 3 := by convert baseEulerianGraph_degree_of_odd (by omega) hodd 0
      omega
  obtain ⟨p, hp⟩ := (exists_closed_isEulerian_iff (G := B) (u := (0 : Fin n))).mpr
    ⟨baseEulerianGraph_isActiveConnected hn, even_baseEulerianGraph_degree hn, Or.inr h0_not_iso⟩
  have hp_len : p.length = B.edgeFinset.card := by
    rw [← hp.edgesFinset_eq]
    change p.length = Multiset.card (Multiset.ofList p.edges)
    simp
  let b : Fin n := p.getVert t
  let T : B.Walk 0 b := p.take t
  have hT_trail : T.IsTrail := hp.isTrail.take t
  have hT_len : T.length = t := by
    dsimp only [T]
    rw [Walk.take_length, hp_len, Nat.min_eq_left hB_card_ge]
  let H : SimpleGraph (Fin n) := walkGraph T
  have hH_le_B : H ≤ B := walkGraph_le T
  have hdisj : Disjoint (cycleGraph n) H :=
    ((baseEulerianGraph_disjoint_cycleGraph n).symm).mono_right hH_le_B
  let S : SimpleGraph (Fin n) := cycleGraph n ⊔ H
  have hS_card : S.edgeFinset.card = k + 1 := by
    rw [edgeFinset_sup, Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr hdisj),
      card_edgeFinset_cycleGraph (by omega), walkGraph_card_edgeFinset hT_trail, hT_len]
    omega
  have hS_deg : ∀ v : Fin n, S.degree v = 2 + H.degree v := fun v ↦ by
    have hcyc2 : (cycleGraph n).degree v = 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le
    dsimp only [S]
    rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint v hdisj,
      Finset.card_disjUnion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hcyc2]
  have hH_odd : ∀ v : Fin n, Odd (H.degree v) ↔ ((0 : Fin n) ≠ b ∧ (v = 0 ∨ v = b)) := fun v ↦ by
    convert walkGraph_odd_degree_iff hT_trail v
  have hS_odd :
      S.oddDegreeFinset = ∅ ∨ ∃ b' : Fin n, b' ≠ (0 : Fin n) ∧ S.oddDegreeFinset = {0, b'} := by
    have hiff : ∀ v : Fin n, Odd (S.degree v) ↔ ((0 : Fin n) ≠ b ∧ (v = 0 ∨ v = b)) := fun v ↦ by
      rw [hS_deg v, show 2 + H.degree v = H.degree v + 2 by omega, Nat.odd_add, ← hH_odd v]
      simp [even_two]
    by_cases h0b : b = 0
    · refine Or.inl ?_
      ext v
      simp [mem_oddDegreeFinset, hiff v, h0b]
    · refine Or.inr ⟨b, h0b, ?_⟩
      ext v
      simp [mem_oddDegreeFinset, hiff v, Ne.symm h0b]
  obtain ⟨e₁, e₂, he₁, he₂, he_ne, hS'_odd⟩ :=
    exists_deleteTwo_four_odd hn S le_sup_left hS_odd
  let S' := S.deleteEdges (({e₁, e₂} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have he₁' : e₁ ∈ S.edgeFinset := by convert he₁
  have he₂' : e₂ ∈ S.edgeFinset := by convert he₂
  have hS'_odd_card : S'.oddDegreeFinset.card = 4 := by convert hS'_odd
  have hpair_sub : ({e₁, e₂} : Finset (Sym2 (Fin n))) ⊆ S.edgeFinset := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [he₁', he₂']
  have hS'_card : S'.edgeFinset.card = k - 1 := by
    dsimp only [S']
    rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hpair_sub, hS_card,
      Finset.card_pair he_ne]
    omega
  have hS'_avoid : ¬ ClassContains (trailGraphClass k) S' := by
    rw [classContains_trailGraphClass_iff]
    exact not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd (by omega) hS'_card
      (by omega)
  have htop_choose : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hsum_top := card_edgeFinset_add_compl S'
  rw [← htop_choose] at hsum_top
  have hS'c_avoid : ¬ ClassContains (trailGraphClass k) S'ᶜ := by
    rw [classContains_trailGraphClass_iff]
    by_cases hm_eq1 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = 2 * k - 3
    · have hc_lt : S'ᶜ.edgeFinset.card < k - 1 := by omega
      exact not_hasTrailOfVertices_of_card_edgeFinset_lt hc_lt
    · have hm_eq2 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = 2 * k - 2 := by omega
      have hc_eq : S'ᶜ.edgeFinset.card = k - 1 := by omega
      refine not_hasTrailOfVertices_of_card_edgeFinset_eq_of_two_lt_odd (by omega) hc_eq ?_
      rcases Nat.even_or_odd n with heven | hodd
      · have hn8 : 8 ≤ n := by obtain ⟨q, rfl⟩ := heven; omega
        have hodd_c : S'ᶜ.oddDegreeFinset = S'.evenDegreeFinset := by
          ext v
          rw [mem_oddDegreeFinset, mem_evenDegreeFinset, degree_compl, Fintype.card_fin]
          have hlt : S'.degree v < n := by simpa using S'.degree_lt_card_verts v
          rw [Nat.odd_iff, Nat.even_iff]
          obtain ⟨q, rfl⟩ := heven
          omega
        rw [hodd_c, card_evenDegreeFinset_eq_sub, Fintype.card_fin, hS'_odd_card]
        omega
      · have hodd_c : S'ᶜ.oddDegreeFinset = S'.oddDegreeFinset := by
          ext v
          rw [mem_oddDegreeFinset, mem_oddDegreeFinset, degree_compl, Fintype.card_fin]
          have hlt : S'.degree v < n := by simpa using S'.degree_lt_card_verts v
          rw [Nat.odd_iff, Nat.odd_iff]
          obtain ⟨q, rfl⟩ := hodd
          omega
        rw [hodd_c, hS'_odd_card]
        decide
  exact ⟨S', hS'_avoid, hS'c_avoid⟩

/-- For `k ≥ 7`, any `n` such that the complete graph on `Fin n` has at most `2 * k - 2` edges
admits a graph `G` on `Fin n` such that neither `G` nor `Gᶜ` class-contains
`trailGraphClass k`. -/
theorem lemma_three_avoid_subgraph {k n : ℕ} (hk : 7 ≤ k)
    (hm : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ 2 * k - 2) :
    ∃ G : SimpleGraph (Fin n),
      ¬ ClassContains (trailGraphClass k) G ∧
        ¬ ClassContains (trailGraphClass k) Gᶜ := by
  classical
  set m := (⊤ : SimpleGraph (Fin n)).edgeFinset.card
  have hm_choose : m = n.choose 2 := by
    dsimp only [m]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  by_cases hm1 : m ≤ 2 * k - 4
  · let r : ℕ := (m + 1) / 2
    have hr_le_m : r ≤ m := by dsimp only [r]; omega
    obtain ⟨E₁, hE₁_sub, hE₁_card⟩ :=
      Finset.exists_subset_card_eq (s := (⊤ : SimpleGraph (Fin n)).edgeFinset) hr_le_m
    let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))
    have hG_edgeSet : G.edgeSet = (E₁ : Set (Sym2 (Fin n))) := by
      dsimp only [G]
      rw [edgeSet_fromEdgeSet, sdiff_eq_left]
      rw [Set.disjoint_left]
      intro e he hdiag
      exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet
        (mem_edgeFinset.mp (hE₁_sub he)) hdiag
    have hG_edgeFinset : G.edgeFinset = E₁ := by
      apply Finset.coe_injective
      rw [coe_edgeFinset, hG_edgeSet]
    have hG_card : G.edgeFinset.card = r := by rw [hG_edgeFinset, hE₁_card]
    have hsum := card_edgeFinset_add_compl G
    rw [← hm_choose, hG_card] at hsum
    have hG_lt : G.edgeFinset.card < k - 1 := by
      rw [hG_card]
      dsimp only [r]
      omega
    have hGc_lt : Gᶜ.edgeFinset.card < k - 1 := by
      dsimp only [r] at hsum
      omega
    refine ⟨G, ?_, ?_⟩ <;> rw [classContains_trailGraphClass_iff]
    · exact not_hasTrailOfVertices_of_card_edgeFinset_lt hG_lt
    · exact not_hasTrailOfVertices_of_card_edgeFinset_lt hGc_lt
  · have hm_lo : 2 * k - 3 ≤ m := by omega
    have hm_ge11 : 11 ≤ m := by omega
    have hn_ge6 : 6 ≤ n := by
      by_contra! hlt
      have h10 : n.choose 2 ≤ 10 := by
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      omega
    by_cases hn6 : n = 6
    · subst hn6
      have hm15 : m = 15 := by
        rw [hm_choose]
        decide
      have hk9 : k = 9 := by omega
      subst hk9
      exact ⟨n6k9AvoidGraph, n6k9AvoidGraph_avoid⟩
    · have hn7 : 7 ≤ n := by omega
      exact exists_avoid_graph_of_seven_le hk hn7 hm_lo hm

end AvoidanceConstruction

/-! ### 4. Main Lower Bound Theorem -/

section MainTheorem

/-- Lower bound for diagonal trail Ramsey numbers when `1 ≤ k ≤ 6`:
`k ≤ trailRamseyNumber k k`. -/
theorem theorem_one_lower_bound_le_six {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    k ≤ trailRamseyNumber k k := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [trailRamseyNumber_one_left le_rfl]
  · rw [trailRamseyNumber_two_two]
  · rw [trailRamseyNumber_three_three]
  · obtain ⟨h1, h2⟩ := k4_figure_two_witness
    rw [classContains_trailGraphClass_iff] at h1 h2
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide) h1 h2
    rw [Nat.card_fin] at hlt
    omega
  · obtain ⟨h1, h2⟩ := k5_figure_three_witness
    rw [classContains_trailGraphClass_iff] at h1 h2
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide) h1 h2
    rw [Nat.card_fin] at hlt
    omega
  · obtain ⟨h1, h2⟩ := k6_figure_four_witness
    rw [classContains_trailGraphClass_iff] at h1 h2
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide) h1 h2
    rw [Nat.card_fin] at hlt
    omega

/-- Lower bound for diagonal trail Ramsey numbers when `k ≥ 7`:
`⌈(1 + √(16k - 7)) / 2⌉ ≤ trailRamseyNumber k k`. -/
theorem theorem_one_lower_bound_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2) ≤ trailRamseyNumber k k := by
  set x : ℝ := (1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2
  set N : ℕ := Nat.ceil x
  have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hrad_gt : (10 : ℝ) ^ 2 < 16 * (k : ℝ) - 7 := by linarith
  have hsqrt_gt : (10 : ℝ) < Real.sqrt (16 * (k : ℝ) - 7) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt
  have hx_gt : (5 : ℝ) < x := by
    dsimp only [x]
    linarith
  have hN_gt : (5 : ℝ) < N := hx_gt.trans_le (Nat.le_ceil x)
  have hN_ge6 : 6 ≤ N := by
    have : (5 : ℕ) < N := by exact_mod_cast hN_gt
    omega
  let n : ℕ := N - 1
  have hn_ge5 : 5 ≤ n := by omega
  have hx_nonneg : 0 ≤ x := by linarith
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hn_lt : (n : ℝ) < x := by
    have hcast : (n : ℝ) = (N : ℝ) - 1 := by
      dsimp only [n]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hlin : 2 * (n : ℝ) - 1 < Real.sqrt (16 * (k : ℝ) - 7) := by
    dsimp only [x] at hn_lt
    linarith
  have h2n1_nn : 0 ≤ 2 * (n : ℝ) - 1 := by
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn_ge5
    linarith
  have hrad_nn : 0 ≤ 16 * (k : ℝ) - 7 := by linarith
  have hsq_lt : (2 * (n : ℝ) - 1) ^ 2 < 16 * (k : ℝ) - 7 := (Real.lt_sqrt h2n1_nn).mp hlin
  set m : ℕ := (⊤ : SimpleGraph (Fin n)).edgeFinset.card
  have h2m : 2 * m = n * (n - 1) := by
    dsimp only [m]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h2mR : (2 : ℝ) * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * m : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2m
    push_cast [show 1 ≤ n by omega] at hcast
    exact hcast
  have hm_ltR : (m : ℝ) < 2 * (k : ℝ) - 1 := by nlinarith
  have hm_lt : m < 2 * k - 1 := by
    have hcast : (m : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      push_cast [show 1 ≤ 2 * k by omega]
      exact hm_ltR
    exact_mod_cast hcast
  have hm_le : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ 2 * k - 2 := by
    change m ≤ 2 * k - 2
    omega
  obtain ⟨G, hG1, hG2⟩ := lemma_three_avoid_subgraph hk hm_le
  rw [classContains_trailGraphClass_iff] at hG1 hG2
  have hlt := lt_trailRamseyNumber_of_avoid (by omega) (by omega) hG1 hG2
  rw [Nat.card_fin] at hlt
  omega

/-- Lower bound on diagonal trail Ramsey numbers for all $k \ge 1$:
$R(\mathcal{T}_k, \mathcal{T}_k) \ge k$ for $k \le 6$, and
$R(\mathcal{T}_k, \mathcal{T}_k) \ge \lceil (1 + \sqrt{16k - 7}) / 2 \rceil$ for $k \ge 7$. -/
theorem theorem_one_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    (if k ≤ 6 then k else Nat.ceil ((1 + Real.sqrt (16 * (k : ℝ) - 7)) / 2)) ≤
      trailRamseyNumber k k := by
  split_ifs with h
  · exact theorem_one_lower_bound_le_six hk h
  · exact theorem_one_lower_bound_ge_seven (by omega)

end MainTheorem

end Papers.arxiv_2109_00734
