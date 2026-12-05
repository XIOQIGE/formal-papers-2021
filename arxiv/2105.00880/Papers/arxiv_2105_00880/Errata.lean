module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntRadonNikodym
public import Papers.arxiv_2105_00880.ReinforcementExamples
public import Papers.arxiv_2105_00880.StoppingDigraph
public import Papers.arxiv_2105_00880.ZeroRangePhaseTransition
import Mathlib.Analysis.PSeries

/-!
# Counterexamples for Statement Discrepancies and Boundary Hypotheses

This module formalizes compiling counterexamples on canonical carriers for the mathematical
statement discrepancies and omitted boundary hypotheses in `ER_Polynomial_Reinforcement_RW-R2.tex`
(`arXiv:2105.00880`, *Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), supporting
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2105_00880.erratum_K4_induced_digraph_vs_crossed_arcs`,
  `erratum_K4_undirected_induced_vs_crossed_edges`, `erratum_K4_stopDigraph_locTrapp`: $K_4$
  witness where $\mathcal{D}^\infty$ / $G^\infty$ include unused chords and fail disjoint
  circuit decomposition on $\mathcal{A}^\uparrow(D) \cap \mathcal{C}^\uparrow(D) \cap
  \mathrm{LocTrapp}$.
- `Papers.arxiv_2105_00880.erratum_C3_satisfiesA2_not_summable_inv`: degree-2 counterexample
  on $C_3$ to `(4.5) ⟹ Σ(W₁⁻¹) < ∞`.
- `Papers.arxiv_2105_00880.erratum_nczr_m0_depends_on_initial_count`,
  `erratum_ant_m0_depends_on_initial_flow`: non-uniformity of $m_0$ in $H(0)$ and $F_0^+$.
- `Papers.arxiv_2105_00880.erratum_nczr_single_vertex_creat_eq_one`,
  `erratum_nczr_negative_exponent_rnRatio_lower_bound`,
  `erratum_ant_negative_exponent_not_memPLe`: single-vertex $|V| = 1$ boundary and negative-power
  degeneracy under $0^p = 1$.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Theorem 1.1, Theorem 1.2, Lemma 3.1, Theorem 4.3,
  Section 5 (`\label{def:Dinfty}`, `LocTrapp`), and Lemma 5.3.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. Induced Infinite Graphs $G^\infty$ and $\mathcal{D}^\infty$ vs. Infinitely Crossed Arcs
(`K_4` Counterexample) -/

section K4InducedVsCrossed

/-- Explicit 5-arc oriented subgraph of $K_4$ consisting of `0 → 1 → 2 → 3 → 0` plus `0 → 2`. -/
def k4ChordDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 2)

/-- Membership equivalence for arcs of `k4ChordDigraph`. -/
theorem k4ChordDigraph_adj (u v : Fin 4) :
    k4ChordDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by rfl

/-- Single-walker periodic trajectory cycling around `[0, 1, 2, 3]` in `Fin 4`. -/
def k4CycleTraj : ℕ → Fin 1 → Fin 4 :=
  fun n _ ↦ ⟨n % 4, Nat.mod_lt n (by decide)⟩

/-- Defining formula for `k4CycleTraj`. -/
theorem k4CycleTraj_def (n : ℕ) (i : Fin 1) :
    k4CycleTraj n i = ⟨n % 4, Nat.mod_lt n (by decide)⟩ := by rfl

private lemma k4CycleTraj_step (n : ℕ) :
    (k4CycleTraj n 0 = 0 ∧ k4CycleTraj (n + 1) 0 = 1) ∨
    (k4CycleTraj n 0 = 1 ∧ k4CycleTraj (n + 1) 0 = 2) ∨
    (k4CycleTraj n 0 = 2 ∧ k4CycleTraj (n + 1) 0 = 3) ∨
    (k4CycleTraj n 0 = 3 ∧ k4CycleTraj (n + 1) 0 = 0) := by
  rw [k4CycleTraj_def, k4CycleTraj_def]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · left; exact ⟨Fin.ext (by simpa using h), Fin.ext (by simp; omega)⟩
  · right; left; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  · right; right; left; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  · right; right; right; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

private theorem k4CycleList_arcSet_eq :
    cycleListArcSet ([0, 1, 2, 3] : List (Fin 4)) = {(0, 1), (1, 2), (2, 3), (3, 0)} := by
  ext ⟨u, v⟩; rw [mem_cycleListArcSet_iff]; fin_cases u <;> fin_cases v <;> decide

private theorem k4CycleTraj_infVertices : antInfVertices k4CycleTraj = Set.univ := by
  ext v; simp only [mem_antInfVertices_iff, Set.mem_univ, iff_true]
  refine ⟨0, fun m ↦ ⟨4 * m + v.1, by omega, Fin.ext ?_⟩⟩
  simp [k4CycleTraj_def, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt v.2]

private theorem k4CycleTraj_infArcDigraph_arcSet :
    (antInfArcDigraph k4CycleTraj).arcSet =
      cycleListArcSet ([0, 1, 2, 3] : List (Fin 4)) := by
  rw [k4CycleList_arcSet_eq]; ext ⟨u, v⟩
  rw [Digraph.mem_arcSet_iff, antInfArcDigraph_adj]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨n, _, j, hnu, hnv⟩ := hall 0
    dsimp only at hnu hnv; rw [Fin.eq_zero j] at hnu hnv
    rcases k4CycleTraj_step n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [← hnu, ← hnv, h1, h2]; simp
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    refine ⟨?_, fun m ↦ ⟨4 * m + u.1, by omega, 0, ?_, ?_⟩⟩
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact Fin.ext (by
        simp [k4CycleTraj_def, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt u.2])
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Fin.ext (by
          simp [k4CycleTraj_def, Nat.add_assoc, Nat.mul_add_mod_self_left])

private theorem cycleListArcSet_right_unique_of_disjoint {V : Type*} {K : ℕ}
    {C : Fin K → List V} (hnd : ∀ i, (C i).Nodup)
    (hdisj : ∀ i j, i ≠ j → List.Disjoint (C i) (C j))
    {v w₁ w₂ : V} (h₁ : (v, w₁) ∈ ⋃ i, cycleListArcSet (C i))
    (h₂ : (v, w₂) ∈ ⋃ i, cycleListArcSet (C i)) : w₁ = w₂ := by
  rw [Set.mem_iUnion] at h₁ h₂
  rcases h₁ with ⟨i₁, hi₁⟩; rcases h₂ with ⟨i₂, hi₂⟩
  rw [mem_cycleListArcSet_iff, List.mem_iff_getElem] at hi₁ hi₂
  rcases hi₁ with ⟨k₁, hk₁, hget₁⟩; rcases hi₂ with ⟨k₂, hk₂, hget₂⟩
  have hk₁' : k₁ < (C i₁).length := by simpa using hk₁
  have hk₂' : k₂ < (C i₂).length := by simpa using hk₂
  rw [List.getElem_zip] at hget₁ hget₂
  have hv₁ : (C i₁)[k₁]'hk₁' = v := congrArg Prod.fst hget₁
  have hv₂ : (C i₂)[k₂]'hk₂' = v := congrArg Prod.fst hget₂
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    exact hdisj i₁ i₂ hne (hv₁ ▸ List.getElem_mem hk₁') (hv₂ ▸ List.getElem_mem hk₂')
  subst hi_eq
  have hk_fin : (⟨k₁, hk₁'⟩ : Fin (C i₁).length) = ⟨k₂, hk₂'⟩ :=
    (List.nodup_iff_injective_getElem.mp (hnd i₁)) (hv₁.trans hv₂.symm)
  have hk_eq : k₁ = k₂ := congrArg Fin.val hk_fin
  have hw₁ : ((C i₁).rotate 1)[k₁]'(by simpa using hk₁') = w₁ := congrArg Prod.snd hget₁
  have hw₂ : ((C i₁).rotate 1)[k₂]'(by simpa using hk₂') = w₂ := congrArg Prod.snd hget₂
  subst hk_eq; exact hw₁.symm.trans hw₂

/-- **Erratum (`\label{def:Dinfty}`, `LocTrapp`, lines 1146 & 1155--1158)**: on $K_4$ with the
oriented subgraph `k4ChordDigraph` (`0 → 1 → 2 → 3 → 0` plus chord `0 → 2`), `k4CycleTraj` lies
in $\mathcal{A}^\uparrow(D)$ and $\mathcal{C}^\uparrow(D)$, yet `antInfInducedDigraph D π`
contains the unused chord `(0, 2)` and cannot equal any vertex-disjoint union of directed
cycles. -/
theorem erratum_K4_induced_digraph_vs_crossed_arcs :
    k4ChordDigraph.IsLoopless ∧
    k4ChordDigraph.IsOriented ∧
    k4ChordDigraph ≤ (⊤ : SimpleGraph (Fin 4)).toDigraph ∧
    k4CycleTraj ∈ antAuxGoodTrajSet k4ChordDigraph 1 ∧
    antInfVertices k4CycleTraj = Set.univ ∧
    (antInfArcDigraph k4CycleTraj).arcSet =
      cycleListArcSet ([0, 1, 2, 3] : List (Fin 4)) ∧
    k4CycleTraj ∈ antAuxTrapSet k4ChordDigraph 1 ∧
    ((0 : Fin 4), (2 : Fin 4)) ∈ (antInfInducedDigraph k4ChordDigraph k4CycleTraj).arcSet ∧
    ((0 : Fin 4), (2 : Fin 4)) ∉ (antInfArcDigraph k4CycleTraj).arcSet ∧
    ¬ ∃ (K : ℕ) (C : Fin K → List (Fin 4)),
      (∀ i, k4ChordDigraph.IsDirectedCycle (C i)) ∧
      (∀ i j, i ≠ j → List.Disjoint (C i) (C j)) ∧
      (antInfInducedDigraph k4ChordDigraph k4CycleTraj).arcSet =
        ⋃ i, cycleListArcSet (C i) := by
  have hloop : k4ChordDigraph.IsLoopless := by
    rw [Digraph.isLoopless_iff]; intro v hv; rw [k4ChordDigraph_adj] at hv
    fin_cases v <;> simp at hv
  have hori : k4ChordDigraph.IsOriented := by
    rw [Digraph.isOriented_iff]; intro u v huv hvu; rw [k4ChordDigraph_adj] at huv hvu
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp at hvu
  have hle : k4ChordDigraph ≤ (⊤ : SimpleGraph (Fin 4)).toDigraph := by
    intro u v huv; rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    rw [k4ChordDigraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hgood : k4CycleTraj ∈ antAuxGoodTrajSet k4ChordDigraph 1 := by
    rw [mem_antAuxGoodTrajSet_iff]; intro n; rw [latticeDigraph_adj]
    refine ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi, ?_⟩
    rw [k4ChordDigraph_adj]
    rcases k4CycleTraj_step n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine ⟨hloop, hori, hle, hgood, k4CycleTraj_infVertices, k4CycleTraj_infArcDigraph_arcSet,
    ?_, ?_, ?_, ?_⟩
  · rw [antAuxTrapSet_def]
    refine ⟨hgood, 1, fun _ ↦ [0, 1, 2, 3], le_rfl, le_rfl, ?_,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_, ?_⟩
    · intro i; rw [Fin.eq_zero i]
      exact ⟨by decide, by decide, by simp [k4ChordDigraph_adj], by simp [k4ChordDigraph_adj]⟩
    · rw [k4CycleTraj_infVertices]; ext v
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨0, by fin_cases v <;> decide⟩
    · rw [k4CycleTraj_infArcDigraph_arcSet]; ext p; simp
  · rw [Digraph.mem_arcSet_iff, antInfInducedDigraph_adj, k4CycleTraj_infVertices]
    exact ⟨Set.mem_univ _, Set.mem_univ _, by simp [k4ChordDigraph_adj]⟩
  · rw [k4CycleTraj_infArcDigraph_arcSet, k4CycleList_arcSet_eq]; decide
  · rintro ⟨K, C, hcyc, hdisj, harc⟩
    have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ ⋃ i, cycleListArcSet (C i) := by
      rw [← harc, Digraph.mem_arcSet_iff, antInfInducedDigraph_adj, k4CycleTraj_infVertices]
      exact ⟨Set.mem_univ _, Set.mem_univ _, by simp [k4ChordDigraph_adj]⟩
    have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ ⋃ i, cycleListArcSet (C i) := by
      rw [← harc, Digraph.mem_arcSet_iff, antInfInducedDigraph_adj, k4CycleTraj_infVertices]
      exact ⟨Set.mem_univ _, Set.mem_univ _, by simp [k4ChordDigraph_adj]⟩
    exact (by decide : (1 : Fin 4) ≠ 2)
      (cycleListArcSet_right_unique_of_disjoint (fun i ↦ (hcyc i).nodup) hdisj h01 h02)

private theorem undirectedCircuit_fin4_card_bounds
    (C : UndirectedCircuit (⊤ : SimpleGraph (Fin 4))) :
    3 ≤ C.vertexSet.ncard ∧ C.edgeSet.ncard ≤ 4 := by
  classical
  rcases C.exists_walk with ⟨u, c, hc, hce⟩
  have hcw : UndirectedCircuit.ofWalk c hc = C :=
    UndirectedCircuit.ext (by rw [UndirectedCircuit.edgeSet_ofWalk]; exact hce)
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]; simp
  have htail_sub : (c.support.tail.toFinset : Set (Fin 4)) ⊆ C.vertexSet := by
    intro v hv; rw [← hcw, UndirectedCircuit.vertexSet_ofWalk]
    exact List.mem_of_mem_tail (List.mem_toFinset.mp (Finset.mem_coe.mp hv))
  have htail_card : c.length ≤ 4 :=
    htail_len ▸ (hc.support_nodup.length_le_card).trans (by simp)
  refine ⟨?_, ?_⟩
  · calc 3 ≤ c.length := hc.three_le_length
      _ = c.support.tail.length := htail_len.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
      _ = (c.support.tail.toFinset : Set (Fin 4)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ C.vertexSet.ncard := Set.ncard_le_ncard htail_sub (Set.toFinite _)
  · have heq : C.edgeSet = (c.edges.toFinset : Set (Sym2 (Fin 4))) := by
      rw [← hce]; ext e; simp
    rw [heq, Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans (c.length_edges.symm ▸ htail_card)

/-- Undirected simple-graph companion to `erratum_K4_induced_digraph_vs_crossed_arcs`
(`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 896 & 911--913): on $K_4$, `s(0, 2)` belongs to
the vertex-induced subgraph $G^\infty$ on `antInfVertices k4CycleTraj = Set.univ`, does not
belong to the edges crossed infinitely often, and $E^\infty$ cannot equal the edge set of any
collection of vertex-disjoint undirected circuits. -/
theorem erratum_K4_undirected_induced_vs_crossed_edges :
    s((0 : Fin 4), (2 : Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet ∧
    (0 : Fin 4) ∈ antInfVertices k4CycleTraj ∧
    (2 : Fin 4) ∈ antInfVertices k4CycleTraj ∧
    s((0 : Fin 4), (2 : Fin 4)) ∉
      {e : Sym2 (Fin 4) | ∃ u v, (u, v) ∈ cycleListArcSet ([0, 1, 2, 3] : List (Fin 4)) ∧
        e = s(u, v)} ∧
    ¬ ∃ (K : ℕ) (C : Fin K → UndirectedCircuit (⊤ : SimpleGraph (Fin 4))),
      (∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet) ∧
      {e : Sym2 (Fin 4) | ∃ u v, u ∈ antInfVertices k4CycleTraj ∧
        v ∈ antInfVertices k4CycleTraj ∧ (⊤ : SimpleGraph (Fin 4)).Adj u v ∧ e = s(u, v)} =
        ⋃ i, (C i).edgeSet := by
  classical
  refine ⟨by decide, by rw [k4CycleTraj_infVertices]; exact Set.mem_univ _,
    by rw [k4CycleTraj_infVertices]; exact Set.mem_univ _, ?_, ?_⟩
  · rw [k4CycleList_arcSet_eq]
    rintro ⟨u, v, huv, heq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at heq
  · rintro ⟨K, C, hdisj, hedge⟩
    have hind : {e : Sym2 (Fin 4) | ∃ u v, u ∈ antInfVertices k4CycleTraj ∧
        v ∈ antInfVertices k4CycleTraj ∧ (⊤ : SimpleGraph (Fin 4)).Adj u v ∧ e = s(u, v)} =
        (⊤ : SimpleGraph (Fin 4)).edgeSet := by
      rw [k4CycleTraj_infVertices]; ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, SimpleGraph.mem_edgeSet]
        refine ⟨fun ⟨u, v, huv, heq⟩ ↦ ?_, fun hxy ↦ ⟨x, y, hxy, rfl⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
    rw [hind] at hedge
    rcases Nat.lt_trichotomy K 1 with hK0 | hK1 | hK2
    · have h0 : K = 0 := by omega
      subst h0
      have h02 : s((0 : Fin 4), (2 : Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
      rw [hedge] at h02; simp at h02
    · subst hK1
      have huni : (⋃ i : Fin 1, (C i).edgeSet) = (C 0).edgeSet := by ext e; simp
      rw [huni] at hedge
      have hcard_le := (undirectedCircuit_fin4_card_bounds (C 0)).2
      have htop_card : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
        rw [← (⊤ : SimpleGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset]; decide
      rw [← hedge, htop_card] at hcard_le; omega
    · have hd := hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      have hc0 := (undirectedCircuit_fin4_card_bounds (C ⟨0, by omega⟩)).1
      have hc1 := (undirectedCircuit_fin4_card_bounds (C ⟨1, by omega⟩)).1
      have hunion_le :
          ((C ⟨0, by omega⟩).vertexSet ∪ (C ⟨1, by omega⟩).vertexSet).ncard ≤ 4 :=
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)] at hunion_le; omega

/-- Genuine stopping crossing matrix on $K_4$ whose stopping digraph at `x₀ = fun _ ↦ 0`
coincides with `k4ChordDigraph` and satisfies flow conservation relative to `x_init = fun _ ↦ 1`.
-/
def k4StopCross (u v : Fin 4) : ℤ :=
  if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then 1
  else if (v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) then -1
  else if u = 1 ∧ v = 2 then 2
  else if v = 1 ∧ u = 2 then -2
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 3
  else if (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 0) then -3
  else 0

/-- Crossing-number field obtained by advancing `k4StopCross` along `k4CycleTraj`. -/
noncomputable def k4LiftCross : ℕ → Fin 4 → Fin 4 → ℤ
  | 0 => k4StopCross
  | n + 1 => antCrossUpdate (k4LiftCross n) (k4CycleTraj n 0) (k4CycleTraj (n + 1) 0)

private lemma antCrossUpdate_le_add_one (c : Fin 4 → Fin 4 → ℤ) (a b u v : Fin 4)
    (h : ¬ (u = b ∧ v = a)) : c u v ≤ antCrossUpdate c a b u v := by
  rw [antCrossUpdate_def]; split_ifs <;> omega

private lemma antCrossUpdate_sub_one_le (c : Fin 4 → Fin 4 → ℤ) (a b u v : Fin 4)
    (h : ¬ (u = a ∧ v = b)) : antCrossUpdate c a b u v ≤ c u v := by
  rw [antCrossUpdate_def]; split_ifs <;> omega

private lemma k4LiftCross_dir (u v : Fin 4) :
    (∀ n : ℕ, k4LiftCross n u v ≤ k4LiftCross (n + 1) u v) ∨
      (∀ n : ℕ, k4LiftCross (n + 1) u v ≤ k4LiftCross n u v) := by
  by_cases hdec : (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 0 ∧ v = 3)
  · right; intro n; dsimp only [k4LiftCross]
    refine antCrossUpdate_sub_one_le _ _ _ _ _ fun ⟨ha, hb⟩ ↦ ?_
    rcases k4CycleTraj_step n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1] at ha; rw [h2] at hb; subst ha hb; exact absurd hdec (by decide)
  · left; intro n; dsimp only [k4LiftCross]
    refine antCrossUpdate_le_add_one _ _ _ _ _ fun ⟨ha, hb⟩ ↦ hdec ?_
    rcases k4CycleTraj_step n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h2] at ha; rw [h1] at hb; subst ha hb; decide

private theorem k4CycleList_isDirectedCycle_top :
    (⊤ : SimpleGraph (Fin 4)).toDigraph.IsDirectedCycle [0, 1, 2, 3] := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp [SimpleGraph.toDigraph_adj]

/-- Full Ant RW realization on $K_4$: `(x₀, k4StopCross)` satisfies `HasAntFlowInvariant`,
`antEndSet x₀ ⊆ antStrongSet 1 k4StopCross`, and `antStopDigraph K_4 x₀ k4StopCross =
k4ChordDigraph`, while the lifted periodic trajectory lies in
`antMonotEvent (Fin 4) 1 ∩ antLocTrappEvent K_4 1`. -/
theorem erratum_K4_stopDigraph_locTrapp :
    let G := (⊤ : SimpleGraph (Fin 4))
    let x_init : Fin 1 → Fin 4 := fun _ ↦ 1
    let x₀ : Fin 1 → Fin 4 := fun _ ↦ 0
    let ω : ℕ → (Fin 1 → Fin 4) × (Fin 4 → Fin 4 → ℤ) := fun n ↦ (k4CycleTraj n, k4LiftCross n)
    HasAntFlowInvariant G 1 x_init x₀ k4StopCross ∧
    antEndSet x₀ ⊆ antStrongSet 1 k4StopCross ∧
    antStopDigraph G x₀ k4StopCross = k4ChordDigraph ∧
    ω ∈ antMonotEvent (Fin 4) 1 ∧
    ω ∈ antLocTrappEvent G 1 := by
  classical
  intro G x_init x₀ ω
  have hanti : IsAntisymmCross k4StopCross := by
    rw [isAntisymmCross_def]; intro u v; fin_cases u <;> fin_cases v <;> simp [k4StopCross]
  have hsupp : IsSupportedOnGraph G k4StopCross := by
    rw [isSupportedOnGraph_def]; intro u v hnot
    rw [SimpleGraph.top_adj, not_not] at hnot; subst hnot
    fin_cases u <;> simp [k4StopCross]
  have hneigh : ∀ x : Fin 4, G.neighborFinset x = Finset.univ.filter (· ≠ x) := fun x ↦ by
    ext y; simp [G, ne_comm]
  have hinv : HasAntFlowInvariant G 1 x_init x₀ k4StopCross := by
    rw [hasAntFlowInvariant_def]; refine ⟨hanti, hsupp, fun v ↦ ?_⟩
    rw [antTotalFlow_def, hneigh v, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_one]
    fin_cases v <;> simp [x_init, x₀, k4StopCross]
  have htau : antEndSet x₀ ⊆ antStrongSet 1 k4StopCross := by
    intro v hv; rw [mem_antEndSet_iff] at hv; obtain ⟨i, rfl⟩ := hv
    rw [mem_antStrongSet_iff]; exact ⟨3, by simp [x₀, k4StopCross]⟩
  have hD_eq : antStopDigraph G x₀ k4StopCross = k4ChordDigraph := by
    have hverts : antStopVerts G x₀ k4StopCross = Set.univ := by
      ext v
      simp only [antStopVerts_eq_union, Set.mem_union, mem_antEndSet_iff, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      fin_cases v
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, by decide, by simp [k4StopCross]⟩
      · exact Or.inr ⟨0, by decide, by simp [k4StopCross]⟩
      · exact Or.inr ⟨0, by decide, by simp [k4StopCross]⟩
    ext u v; rw [antStopDigraph_adj, hverts, k4ChordDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [G, k4StopCross]
  have hmonot : ω ∈ antMonotEvent (Fin 4) 1 := by
    rw [antMonotEvent_def]; refine ⟨0, fun u v ↦ ?_⟩
    rcases k4LiftCross_dir u v with hinc | hdec
    · exact Or.inl fun n₁ n₂ _ hle ↦ monotone_nat_of_le_succ hinc hle
    · exact Or.inr fun n₁ n₂ _ hle ↦
        (antitone_nat_of_succ_le (f := fun n ↦ k4LiftCross n u v) hdec) hle
  refine ⟨hinv, htau, hD_eq, hmonot, ?_⟩
  rw [antLocTrappEvent_def]
  refine ⟨hmonot, 1, fun _ ↦ [0, 1, 2, 3], le_rfl, le_rfl,
    fun i ↦ (Fin.eq_zero i).symm ▸ k4CycleList_isDirectedCycle_top,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_, ?_⟩
  · change antInfVertices k4CycleTraj = ⋃ i : Fin 1, {v : Fin 4 | v ∈ [0, 1, 2, 3]}
    rw [k4CycleTraj_infVertices]; ext v
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨0, by fin_cases v <;> decide⟩
  · change (antInfArcDigraph k4CycleTraj).arcSet = ⋃ i : Fin 1, cycleListArcSet [0, 1, 2, 3]
    rw [k4CycleTraj_infArcDigraph_arcSet]; ext p; simp

end K4InducedVsCrossed

/-! ### 2. Degree-2 Counterexample to `(4.5) ⟹ Σ(W₁⁻¹) < ∞` on $C_3$
(`ER_Polynomial_Reinforcement_RW-R2.tex`, Theorem 4.3) -/

section TriangleDegreeTwo

/-- **Erratum (Theorem 4.3, line 1004)**: on the finite connected
triangle $C_3 = (\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,3))$, $C_3$ contains an undirected
circuit and has `maxDegree = 2`, and positive weights $W_1 \equiv 1$, $W_2(k) = (1/2)^k$ satisfy
`SatisfiesA2 C₃.maxDegree N W₁ W₂` for every $N \in \mathbb{N}$ while $\Sigma(W_1^{-1}) = \infty$.
-/
theorem erratum_C3_satisfiesA2_not_summable_inv :
    let C₃ := (⊤ : SimpleGraph (Fin 3))
    C₃.Connected ∧ ¬ C₃.IsAcyclic ∧ C₃.maxDegree = 2 ∧
      ∃ W₁ W₂ : ℕ → ℝ, (∀ k, 0 < W₁ k) ∧ (∀ k, 0 < W₂ k) ∧
        (∀ N : ℕ, SatisfiesA2 C₃.maxDegree N W₁ W₂) ∧ ¬ Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
  classical
  intro C₃
  have hnonacyc : ¬ C₃.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]; push Not
    let c : C₃.Walk 0 0 :=
      .cons (by decide : C₃.Adj 0 1)
        (.cons (by decide : C₃.Adj 1 2) (.cons (by decide : C₃.Adj 2 0) .nil))
    refine ⟨0, c, ?_⟩
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, by decide, by decide⟩
  have hdeg : C₃.maxDegree = 2 := by rw [SimpleGraph.maxDegree_top, Fintype.card_fin]
  obtain ⟨W₁, W₂, hW₁, hW₂, hA2, hnsum⟩ := exists_satisfiesA2_dim_two_not_summable_inv
  exact ⟨SimpleGraph.connected_top, hnonacyc, hdeg, W₁, W₂, hW₁, hW₂,
    fun N ↦ hdeg.symm ▸ hA2 N, hnsum⟩

end TriangleDegreeTwo

/-! ### 3. Non-Uniformity of $m_0$ in Initial Particle Count $N_{\eta_0}$ and Flow $F_0^+$
(`ER_Polynomial_Reinforcement_RW-R2.tex`, `\label{eq:supdHK}` & `\label{eq:upperboundXYeps}`) -/

section InitialStateDependence

private lemma one_sub_pow_gt_half {m : ℕ} {c : ℝ} (hc1 : c ≤ 1) (hmc : (m : ℝ) * c < 1 / 2) :
    (1 / 2 : ℝ) < (1 - c) ^ m := by
  have hbern : ∀ n : ℕ, 1 - (n : ℝ) * c ≤ (1 - c) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hmul : (1 - (k : ℝ) * c) * (1 - c) ≤ (1 - c) ^ k * (1 - c) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hrem : 1 - ((k + 1 : ℕ) : ℝ) * c ≤ (1 - (k : ℝ) * c) * (1 - c) := by
        push_cast; nlinarith [sq_nonneg c]
      exact hrem.trans hmul
  linarith [hbern m]

/-- Constant-`m` pure-creation prefix on $K_2$ placing all particles on vertex `0` starting from
`M` initial particles. -/
def k2CreatePrefix (M m : ℕ) : Fin (m + 1) → Fin 2 → ℕ :=
  fun k v ↦ if v = 0 then M + k.1 else 0

/-- Defining formula for `k2CreatePrefix`. -/
theorem k2CreatePrefix_def (M m : ℕ) (k : Fin (m + 1)) (v : Fin 2) :
    k2CreatePrefix M m k v = if v = 0 then M + k.1 else 0 := by rfl

private lemma k2CreatePrefix_props (M m : ℕ) (hM : 1 ≤ M) (p q r : ℝ) :
    let K₂ := (⊤ : SimpleGraph (Fin 2))
    let η₀ : Fin 2 → ℕ := fun v ↦ if v = 0 then M else 0
    nczrPureCreatePrefix η₀ m (k2CreatePrefix M m) ∧
      nczrRnRatio K₂ p q r η₀ m (k2CreatePrefix M m) =
        ∏ k : Fin m, ((1 + (M + k.1 : ℝ) ^ p) /
          (1 + (M + k.1 : ℝ) ^ p + (M + k.1 : ℝ) ^ q + (M + k.1 : ℝ) ^ r)) := by
  intro K₂ η₀
  have hpre : nczrPureCreatePrefix η₀ m (k2CreatePrefix M m) := by
    rw [nczrPureCreatePrefix_def]
    refine ⟨by ext v; simp [k2CreatePrefix_def, η₀], fun k ↦ ⟨0, by
      ext v; fin_cases v <;> simp [k2CreatePrefix_def]; omega⟩⟩
  refine ⟨hpre, ?_⟩
  rw [nczrRnRatio_eq_prod K₂ p q r η₀ m hpre]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos_k : 0 < k2CreatePrefix M m k.castSucc 0 := by
    simp [k2CreatePrefix_def]; omega
  have h0_val : (k2CreatePrefix M m k.castSucc 0 : ℝ) = (M + k.1 : ℝ) := by
    simp [k2CreatePrefix_def]
  have h1_val : k2CreatePrefix M m k.castSucc 1 = 0 := by simp [k2CreatePrefix_def]
  have hd0 : K₂.degree 0 = 1 := by decide
  have hd1 : K₂.degree 1 = 1 := by decide
  have hcs : nczrCreateSum p (k2CreatePrefix M m k.castSucc) = 1 + (M + k.1 : ℝ) ^ p := by
    rw [nczrCreateSum_def, Fin.sum_univ_two, nczrCreateWeight_of_pos p hpos_k, h1_val,
      nczrCreateWeight_zero, h0_val, add_comm]
  have htot : nczrTotalWeight K₂ p q r (k2CreatePrefix M m k.castSucc) =
      1 + (M + k.1 : ℝ) ^ p + (M + k.1 : ℝ) ^ q + (M + k.1 : ℝ) ^ r := by
    rw [nczrTotalWeight_eq_sum_degree, Fin.sum_univ_two]
    simp only [nczrCreateWeight_of_pos _ hpos_k, nczrOtherWeight_of_pos _ hpos_k, h1_val,
      nczrCreateWeight_zero, nczrOtherWeight_zero, hd0, hd1, h0_val]
    ring
  rw [hcs, htot]

/-- **Erratum (Lemma 3.1(2), line 696)**: for $K_2$, $p = 1$, $q = r = 0$
(satisfying $p \le 1 + \max\{q, r\}$), no horizon threshold $m_0$ independent of $\eta_0$ can
guarantee $\frac{dH}{dK}(\eta_0^m) < 1/2$ across all $\eta_0^m \in \mathcal{A}^+$. -/
theorem erratum_nczr_m0_depends_on_initial_count :
    ¬ ∃ m₀ : ℕ, ∀ (η₀ : Fin 2 → ℕ), ∀ m ≥ m₀, ∀ η : Fin (m + 1) → Fin 2 → ℕ,
      nczrPureCreatePrefix η₀ m η →
        nczrRnRatio (⊤ : SimpleGraph (Fin 2)) 1 0 0 η₀ m η < 1 / 2 := by
  classical
  rintro ⟨m₀, hm₀⟩
  let M : ℕ := 4 * m₀ + 1
  let η₀ : Fin 2 → ℕ := fun v ↦ if v = 0 then M else 0
  obtain ⟨hpre, hratio⟩ := k2CreatePrefix_props M m₀ (by omega) 1 0 0
  have hlt := hm₀ η₀ m₀ le_rfl (k2CreatePrefix M m₀) hpre
  have hc1 : (2 : ℝ) / ((M : ℝ) + 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show (1 : ℝ) ≤ M from by exact_mod_cast (by omega : 1 ≤ M)]
  have hpow_lb : (1 - (2 : ℝ) / ((M : ℝ) + 3)) ^ m₀ ≤
      nczrRnRatio (⊤ : SimpleGraph (Fin 2)) 1 0 0 η₀ m₀ (k2CreatePrefix M m₀) := by
    rw [hratio]
    calc (1 - (2 : ℝ) / ((M : ℝ) + 3)) ^ m₀
        = ∏ _k : Fin m₀, (1 - (2 : ℝ) / ((M : ℝ) + 3)) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun k _ ↦ by
          have hden1 : (0 : ℝ) < (M + k.1 : ℝ) + 3 := by positivity
          have h1 : (1 + (M + k.1 : ℝ) ^ (1 : ℝ)) /
              (1 + (M + k.1 : ℝ) ^ (1 : ℝ) + (M + k.1 : ℝ) ^ (0 : ℝ) +
                (M + k.1 : ℝ) ^ (0 : ℝ)) = 1 - (2 : ℝ) / ((M + k.1 : ℝ) + 3) := by
            simp only [Real.rpow_one, Real.rpow_zero]; field_simp [hden1.ne']; ring
          have h2 : (2 : ℝ) / ((M + k.1 : ℝ) + 3) ≤ (2 : ℝ) / ((M : ℝ) + 3) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _])
          linarith
  have hhalf : (1 / 2 : ℝ) < (1 - (2 : ℝ) / ((M : ℝ) + 3)) ^ m₀ := by
    refine one_sub_pow_gt_half hc1 ?_
    have hMeq : (M : ℝ) + 3 = 4 * (m₀ : ℝ) + 4 := by dsimp only [M]; push_cast; ring
    rw [hMeq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Balanced cyclic crossing matrix on `C₃ = (⊤ : SimpleGraph (Fin 3))` with positive crossings
of strength `M` along `0 → 1 → 2 → 0` and zero net flow at every vertex. -/
def c3BalancedCross (M : ℕ) (u v : Fin 3) : ℤ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then (M : ℤ)
  else if (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 0) then -(M : ℤ)
  else 0

/-- Finite prefix of the single-walker periodic cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def c3CyclePrefix (m : ℕ) : Fin (m + 1) → Fin 1 → Fin 3 :=
  fun k _ ↦ ⟨k.1 % 3, Nat.mod_lt k.1 (by decide)⟩

private theorem c3BalancedCross_props {M : ℕ} (hM : 2 ≤ M) :
    let C₃ := (⊤ : SimpleGraph (Fin 3))
    let x₀ : Fin 1 → Fin 3 := fun _ ↦ 0
    IsAntisymmCross (c3BalancedCross M) ∧
    IsSupportedOnGraph C₃ (c3BalancedCross M) ∧
    HasAntFlowInvariant C₃ 1 x₀ x₀ (c3BalancedCross M) ∧
    antEndSet x₀ ⊆ antStrongSet 1 (c3BalancedCross M) ∧
    (∀ v ∈ antStopVerts C₃ x₀ (c3BalancedCross M),
      ∃ w, (antStopDigraph C₃ x₀ (c3BalancedCross M)).Adj v w) := by
  classical
  intro C₃ x₀
  have hanti : IsAntisymmCross (c3BalancedCross M) := by
    rw [isAntisymmCross_def]; intro u v; fin_cases u <;> fin_cases v <;> simp [c3BalancedCross]
  have hsupp : IsSupportedOnGraph C₃ (c3BalancedCross M) := by
    rw [isSupportedOnGraph_def]; intro u v hnot
    rw [SimpleGraph.top_adj, not_not] at hnot; subst hnot
    fin_cases u <;> simp [c3BalancedCross]
  have hneigh : ∀ x : Fin 3, C₃.neighborFinset x = Finset.univ.filter (· ≠ x) := fun x ↦ by
    ext y; simp [C₃, ne_comm]
  have hinv : HasAntFlowInvariant C₃ 1 x₀ x₀ (c3BalancedCross M) := by
    rw [hasAntFlowInvariant_def]; refine ⟨hanti, hsupp, fun v ↦ ?_⟩
    rw [antTotalFlow_def, hneigh v, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_one]
    fin_cases v <;> simp [c3BalancedCross]
  have htau : antEndSet x₀ ⊆ antStrongSet 1 (c3BalancedCross M) := by
    intro v hv; rw [mem_antEndSet_iff] at hv; obtain ⟨i, rfl⟩ := hv
    rw [mem_antStrongSet_iff]; exact ⟨1, by simp [x₀, c3BalancedCross]; omega⟩
  refine ⟨hanti, hsupp, hinv, htau, fun v hv ↦ ?_⟩
  exact antStopDigraph_exists_adj C₃ x₀ (c3BalancedCross M) hanti hsupp htau
    (fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩) hv

private lemma c3StopDigraph_step (M : ℕ) (v w₀ : Fin 3)
    (hadj : (antStopDigraph (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 1 ↦ (0 : Fin 3))
      (c3BalancedCross M)).Adj v w₀) :
    c3BalancedCross M v w₀ = (M : ℤ) ∧
      ∃ u : Fin 3, u ≠ w₀ ∧ (⊤ : SimpleGraph (Fin 3)).neighborFinset v = {w₀, u} ∧
        c3BalancedCross M v u = -(M : ℤ) := by
  classical
  rw [antStopDigraph_adj] at hadj
  rcases hadj with ⟨_, _, _, hpos⟩
  have hvw : (v = 0 ∧ w₀ = 1) ∨ (v = 1 ∧ w₀ = 2) ∨ (v = 2 ∧ w₀ = 0) := by
    by_contra hnot
    dsimp only [c3BalancedCross] at hpos
    simp only [hnot, ↓reduceIte] at hpos
    split_ifs at hpos <;> omega
  rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by simp [c3BalancedCross], 2, by decide,
      by ext z; fin_cases z <;> simp, by simp [c3BalancedCross]⟩
  · exact ⟨by simp [c3BalancedCross], 0, by decide,
      by ext z; fin_cases z <;> simp, by simp [c3BalancedCross]⟩
  · exact ⟨by simp [c3BalancedCross], 1, by decide,
      by ext z; fin_cases z <;> simp, by simp [c3BalancedCross]⟩

/-- **Erratum (Lemma 5.3(1), line 1129)**: on $C_3$ with $N = 1$
walker and admissible weights $W_1(k) = k + 1 \in \mathcal{P}_{\le}$,
$W_2(k) = 1 \in \mathcal{P}_{\ge}$ ($\Sigma(W_2/W_1) = \infty$), no horizon threshold $m_0$
independent of the initial positive flow $F_0^+$ can ensure $\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m) <
1/2$ uniformly across stopping-digraph starting states `(x₀, c₀)` (compare the fixed-`F₀` bound in
`antRnRatio_eventually_lt_of_bound`). -/
theorem erratum_ant_m0_depends_on_initial_flow :
    let C₃ := (⊤ : SimpleGraph (Fin 3))
    let hdeg : ∀ v : Fin 3, (C₃.neighborSet v).Nonempty := fun v ↦
      nonempty_neighborSet_of_connected SimpleGraph.connected_top v
    let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let W₂ : ℕ → ℝ := fun _ ↦ 1
    let hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by positivity
    let hW₂ : ∀ k, 0 < W₂ k := fun _ ↦ zero_lt_one
    MemPLe W₁ ∧ MemPGe W₂ ∧ ShiftBounded W₂ 1 ∧
      seriesSum (fun k ↦ W₂ k / W₁ k) = ⊤ ∧
      ¬ ∃ m₀ : ℕ, ∀ (x_init x₀ : Fin 1 → Fin 3) (c₀ : Fin 3 → Fin 3 → ℤ),
        HasAntFlowInvariant C₃ 1 x_init x₀ c₀ →
        antEndSet x₀ ⊆ antStrongSet 1 c₀ →
        (∀ v ∈ antStopVerts C₃ x₀ c₀, ∃ w, (antStopDigraph C₃ x₀ c₀).Adj v w) →
        ∀ m ≥ m₀, ∀ π : Fin (m + 1) → Fin 1 → Fin 3,
          antAuxGoodPrefix (antStopDigraph C₃ x₀ c₀) x₀ m π →
          antRnRatio C₃ hdeg (antStopDigraph C₃ x₀ c₀) 1 W₁ W₂ hW₁ hW₂ (x₀, c₀) m π < 1 / 2 := by
  classical
  intro C₃ hdeg W₁ W₂ hW₁ hW₂
  have h1 : MemPLe W₁ := by simpa [W₁] using memPLe_rpow_add_one (p := (1 : ℝ)) zero_le_one
  have h2 : MemPGe W₂ := by
    rw [memPGe_def]; refine ⟨hW₂, fun i hi ↦ ⟨1, zero_lt_one, fun _ ↦ ?_⟩⟩
    simp only [W₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hi
  have hsh : ShiftBounded W₂ 1 := by
    rw [shiftBounded_def]; exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp [W₂]⟩
  have hdiv : seriesSum (fun k ↦ W₂ k / W₁ k) = ⊤ := by
    by_contra hne
    have hs := (seriesSum_lt_top_iff (fun k ↦ div_nonneg (hW₂ k).le (hW₁ k).le)).mp
      (lt_top_iff_ne_top.mpr hne)
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
      (hs.congr fun k ↦ by simp [W₁, W₂, one_div]))
  refine ⟨h1, h2, hsh, hdiv, ?_⟩
  rintro ⟨m₀, hm₀⟩
  let M : ℕ := 2 * m₀ + 2
  let x₀ : Fin 1 → Fin 3 := fun _ ↦ 0
  let c₀ := c3BalancedCross M
  obtain ⟨hanti, hsupp, hinv, htau, hout⟩ := c3BalancedCross_props (M := M) (by omega)
  let D := antStopDigraph C₃ x₀ c₀
  let π := c3CyclePrefix m₀
  have hπ : antAuxGoodPrefix D x₀ m₀ π := by
    rw [antAuxGoodPrefix_def]
    refine ⟨by ext i; simp [π, c3CyclePrefix, x₀], fun k ↦ ?_⟩
    rw [latticeDigraph_adj]
    refine ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi, ?_⟩
    rw [antStopDigraph_adj]
    have hvs : ∀ z : Fin 3, z ∈ antStopVerts C₃ x₀ c₀ := fun z ↦ by
      rw [antStopVerts_eq_union]
      fin_cases z
      · exact Or.inl (mem_antEndSet_iff.mpr ⟨0, rfl⟩)
      · exact Or.inr ⟨0, by decide, by simp [c₀, c3BalancedCross]⟩
      · exact Or.inr ⟨0, by decide, by simp [c₀, c3BalancedCross]⟩
    refine ⟨hvs _, hvs _, ?_, ?_⟩
    · dsimp only [π, c3CyclePrefix, C₃]; rw [SimpleGraph.top_adj, Fin.ne_iff_vne]
      simp; omega
    · dsimp only [π, c3CyclePrefix, c₀, c3BalancedCross]
      rcases (by omega : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2) with h | h | h
      · have h1 : (k.1 + 1) % 3 = 1 := by omega
        simp [Fin.ext_iff, h, h1, M]; omega
      · have h1 : (k.1 + 1) % 3 = 2 := by omega
        simp [Fin.ext_iff, h, h1, M]; omega
      · have h1 : (k.1 + 1) % 3 = 0 := by omega
        simp [Fin.ext_iff, h, h1, M]; omega
  have hlt := hm₀ x₀ x₀ c₀ hinv htau hout m₀ le_rfl π hπ
  have hprod := antRnRatio_eq_prod C₃ hdeg 1 W₁ W₂ hW₁ hW₂ hanti hsupp hout m₀ hπ
  have hstep_lb : ∀ k : Fin m₀,
      1 - (1 : ℝ) / ((M : ℝ) + 2) ≤
        (∑ w ∈ C₃.neighborFinset (π k.castSucc (antStepMover D π k)),
          if 0 < (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k)) w
          then W₁ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k)) w).toNat
          else 0) /
        (∑ w ∈ C₃.neighborFinset (π k.castSucc (antStepMover D π k)),
          antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k)) w)) := fun k ↦ by
    set v := π k.castSucc (antStepMover D π k)
    set w₀ := π k.succ (antStepMover D π k)
    set cX := (antLiftPrefix c₀ π k.castSucc).2
    have hadjD : D.Adj v w₀ := (antStepMover_spec hπ k).2
    obtain ⟨hc₀_eq, u, huw, hneigh, hc₀_u_eq⟩ := c3StopDigraph_step M v w₀ hadjD
    have hc₀_pos : 0 < c₀ v w₀ := by change 0 < c3BalancedCross M v w₀; omega
    have hc₀_u : c₀ v u ≤ 0 := by change c3BalancedCross M v u ≤ 0; omega
    have hcross := antLiftPrefix_cross_properties hanti hsupp hπ k.castSucc
    have hM_le_w₀ : (M : ℤ) ≤ cX v w₀ := hc₀_eq ▸ (hcross.2.2.1 v w₀ hc₀_pos).2
    have hX_pos : 0 < cX v w₀ := by omega
    have hX_nonpos : cX v u ≤ 0 := (hcross.2.2.2 v u hc₀_u).1.trans hc₀_u
    have hnum_eq :
        (∑ w ∈ C₃.neighborFinset v,
          if 0 < cX v w then W₁ (cX v w).toNat else 0) = W₁ (cX v w₀).toNat := by
      rw [hneigh, Finset.sum_pair huw.symm, ite_eq_left hX_pos,
        ite_eq_right (not_lt.mpr hX_nonpos), add_zero]
    have hden_eq :
        (∑ w ∈ C₃.neighborFinset v, antSignedWeight W₁ W₂ (cX v w)) =
          W₁ (cX v w₀).toNat + 1 := by
      rw [hneigh, Finset.sum_pair huw.symm, antSignedWeight_of_pos _ _ hX_pos,
        antSignedWeight_of_nonpos _ _ hX_nonpos]
    rw [hnum_eq, hden_eq]
    have hW_ge : (M : ℝ) + 1 ≤ W₁ (cX v w₀).toNat :=
      add_le_add (by exact_mod_cast (by omega : M ≤ (cX v w₀).toNat)) le_rfl
    have hden_pos : (0 : ℝ) < W₁ (cX v w₀).toNat + 1 := by positivity
    have heq1 : W₁ (cX v w₀).toNat / (W₁ (cX v w₀).toNat + 1) =
        1 - 1 / (W₁ (cX v w₀).toNat + 1) := by field_simp [hden_pos.ne']; ring
    have hle1 : 1 / (W₁ (cX v w₀).toNat + 1) ≤ 1 / ((M : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hc1 : (1 : ℝ) / ((M : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
  have hpow_le : (1 - (1 : ℝ) / ((M : ℝ) + 2)) ^ m₀ ≤
      antRnRatio C₃ hdeg D 1 W₁ W₂ hW₁ hW₂ (x₀, c₀) m₀ π := by
    rw [hprod]
    calc (1 - (1 : ℝ) / ((M : ℝ) + 2)) ^ m₀
        = ∏ _k : Fin m₀, (1 - (1 : ℝ) / ((M : ℝ) + 2)) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun k _ ↦ hstep_lb k
  have hhalf : (1 / 2 : ℝ) < (1 - (1 : ℝ) / ((M : ℝ) + 2)) ^ m₀ := by
    refine one_sub_pow_gt_half hc1 ?_
    have hMeq : (M : ℝ) + 2 = 2 * (m₀ : ℝ) + 4 := by dsimp only [M]; push_cast; ring
    rw [hMeq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

end InitialStateDependence

/-! ### 4. Boundary Regimes for NCZR Theorem 1.1(1), Lemma 3.1(2), and Ant RW Theorem 1.2(1) -/

section BoundaryRegimes

private lemma nczrKernel_fin1_eq_total_one (r : ℝ) (η : Fin 1 → ℕ) :
    let G₁ := (⊥ : SimpleGraph (Fin 1))
    (η 0 = 0 → nczrKernel G₁ 2 0 r η {nczrCreate η 0} = 1) ∧
    (1 ≤ η 0 → nczrKernel G₁ 2 0 r η {nczrCreate η 0, nczrAnnihilate η 0} = 1) := by
  intro G₁
  have htot : ∀ s : Fin 1 → ℕ, nczrTotalWeight G₁ 2 0 r s =
      nczrCreateWeight 2 (s 0) + nczrOtherWeight 0 (s 0) := fun s ↦ by
    rw [nczrTotalWeight_eq_sum_degree]; simp
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · rw [nczrKernel_apply_create, htot η]; simp [h0]
  · have hdisj : Disjoint ({nczrCreate η 0} : Set (Fin 1 → ℕ)) {nczrAnnihilate η 0} :=
      Set.disjoint_singleton.mpr (nczrCreate_ne_nczrAnnihilate η 0 0)
    rw [Set.insert_eq, measure_union hdisj (measurableSet_singleton _),
      nczrKernel_apply_create, nczrKernel_apply_annihilate G₁ 2 0 r η hpos, htot η]
    have htot_pos : 0 < nczrCreateWeight 2 (η 0) + nczrOtherWeight 0 (η 0) :=
      add_pos_of_pos_of_nonneg (nczrCreateWeight_pos 2 _) (nczrOtherWeight_nonneg 0 _)
    rw [← ENNReal.ofReal_add (div_nonneg (nczrCreateWeight_pos 2 _).le htot_pos.le)
        (div_nonneg (nczrOtherWeight_nonneg 0 _) htot_pos.le), ← add_div,
      div_self htot_pos.ne', ENNReal.ofReal_one]

/-- **Erratum (Theorem 1.1, Case 1, line 197)**: on the single-vertex
connected graph `G₁ = (⊥ : SimpleGraph (Fin 1))` ($|V| = 1$), the jump exponent $r$ has no
effect since every vertex has degree `0`. Thus for $p = 2, q = 0, r = 100$ (where
$p \le 1 + \max\{q, r\}$ holds), $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ and
$\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$ for every initial configuration $\eta_0$. -/
theorem erratum_nczr_single_vertex_creat_eq_one (η₀ : Fin 1 → ℕ) :
    let G₁ := (⊥ : SimpleGraph (Fin 1))
    G₁.Connected ∧ Fintype.card (Fin 1) = 1 ∧ (2 : ℝ) ≤ 1 + max (0 : ℝ) 100 ∧
      nczrLaw G₁ 2 0 100 η₀ (nczrCreatEvent (Fin 1)) = 1 ∧
      nczrLaw G₁ 2 0 100 η₀ (nczrMonEvent (Fin 1)) = 1 := by
  classical
  intro G₁
  have hconn : G₁.Connected := SimpleGraph.Connected.mk fun u v ↦ by rw [Subsingleton.elim u v]
  have htot_eq : ∀ η : Fin 1 → ℕ,
      nczrTotalWeight G₁ 2 0 100 η = nczrTotalWeight G₁ 2 0 0 η := fun η ↦ by
    simp [nczrTotalWeight_eq_sum_degree]
  have hker_eq : nczrKernel G₁ 2 0 100 = nczrKernel G₁ 2 0 0 := by
    refine Kernel.ext fun η ↦ Measure.ext_of_singleton fun η' ↦ ?_
    have hcr : nczrKernel G₁ 2 0 100 η {nczrCreate η 0} =
        nczrKernel G₁ 2 0 0 η {nczrCreate η 0} := by
      simp [nczrKernel_apply_create, htot_eq η]
    by_cases h0 : η 0 = 0
    · by_cases heq : η' = nczrCreate η 0
      · exact heq ▸ hcr
      · have hs1 := (prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr
          ((nczrKernel_fin1_eq_total_one 100 η).1 h0)
        have hs0 := (prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr
          ((nczrKernel_fin1_eq_total_one 0 η).1 h0)
        have hsub : ({η'} : Set (Fin 1 → ℕ)) ⊆ ({nczrCreate η 0}ᶜ) := by
          intro x hx hmem; rw [Set.mem_singleton_iff] at hx hmem; exact heq (hx.symm.trans hmem)
        exact (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hs1)).trans
          (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hs0)).symm
    · have hpos : 1 ≤ η 0 := Nat.pos_of_ne_zero h0
      by_cases heq1 : η' = nczrCreate η 0
      · exact heq1 ▸ hcr
      · by_cases heq2 : η' = nczrAnnihilate η 0
        · exact heq2 ▸ by simp [nczrKernel_apply_annihilate G₁ 2 0 _ η hpos, htot_eq η]
        · have hmeas : MeasurableSet ({nczrCreate η 0, nczrAnnihilate η 0} : Set (Fin 1 → ℕ)) :=
            (measurableSet_singleton _).insert _
          have hs1 := (prob_compl_eq_zero_iff hmeas).mpr
            ((nczrKernel_fin1_eq_total_one 100 η).2 hpos)
          have hs0 := (prob_compl_eq_zero_iff hmeas).mpr
            ((nczrKernel_fin1_eq_total_one 0 η).2 hpos)
          have hsub : ({η'} : Set (Fin 1 → ℕ)) ⊆
              ({nczrCreate η 0, nczrAnnihilate η 0} : Set (Fin 1 → ℕ))ᶜ := by
            intro x hx hmem; rw [Set.mem_singleton_iff] at hx; subst hx
            rcases hmem with rfl | rfl <;> contradiction
          exact (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hs1)).trans
            (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hs0)).symm
  have hlaw_eq : nczrLaw G₁ 2 0 100 η₀ = nczrLaw G₁ 2 0 0 η₀ := by
    simp only [nczrLaw_def]; congr 1
  have hp_sup : 1 + max (0 : ℝ) (max 0 0) < 2 := by norm_num
  exact ⟨hconn, Fintype.card_fin 1, by norm_num,
    hlaw_eq ▸ nczr_supercritical_creat_eq_one G₁ hp_sup η₀,
    hlaw_eq ▸ nczr_supercritical_mon_eq_one G₁ hp_sup η₀⟩

/-- **Erratum (Lemma 3.1(2), line 696)**: under $0^p = 1$, when $p < 0$ and
$\max\{q, r\} < -1$ ($p = -1/2$, $q = r = -3/2$, where $p \le 1 + \max\{q, r\}$ holds with
equality), on $K_2$ starting at $\eta_0 = (1, 0)$ the Radon--Nikodym ratio $\frac{dH}{dK}$ along
`k2CreatePrefix 1 m` stays bounded below by $\delta > 0$ for all $m \in \mathbb{N}$. -/
theorem erratum_nczr_negative_exponent_rnRatio_lower_bound :
    let K₂ := (⊤ : SimpleGraph (Fin 2))
    let p : ℝ := -1 / 2
    let q : ℝ := -3 / 2
    let r : ℝ := -3 / 2
    let η₀ : Fin 2 → ℕ := fun v ↦ if v = 0 then 1 else 0
    K₂.Connected ∧ Nontrivial (Fin 2) ∧ p ≤ 1 + max q r ∧
      ∃ δ > 0, (∀ m : ℕ, nczrPureCreatePrefix η₀ m (k2CreatePrefix 1 m) ∧
        δ ≤ nczrRnRatio K₂ p q r η₀ m (k2CreatePrefix 1 m)) ∧
      ¬ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ η : Fin (m + 1) → Fin 2 → ℕ,
        nczrPureCreatePrefix η₀ m η → nczrRnRatio K₂ p q r η₀ m η < δ := by
  classical
  intro K₂ p q r η₀
  have hsum : Summable (fun k : ℕ ↦ 2 * ((k + 1 : ℝ) ^ (-3 / 2 : ℝ))) := by
    have hs1 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (((summable_nat_add_iff 1).mpr hs1).mul_left 2).congr fun k ↦ ?_
    rw [one_div, ← Real.rpow_neg (by positivity)]; push_cast; ring_nf
  set B : ℝ := ∑' k : ℕ, 2 * ((k + 1 : ℝ) ^ (-3 / 2 : ℝ))
  set δ : ℝ := Real.exp (-B)
  have hlb : ∀ m : ℕ, nczrPureCreatePrefix η₀ m (k2CreatePrefix 1 m) ∧
      δ ≤ nczrRnRatio K₂ p q r η₀ m (k2CreatePrefix 1 m) := fun m ↦ by
    obtain ⟨hpre, hratio⟩ := k2CreatePrefix_props 1 m le_rfl p q r
    refine ⟨hpre, ?_⟩
    rw [hratio]
    have hstep : ∀ k : Fin m,
        Real.exp (-(2 * ((k.1 + 1 : ℝ) ^ (-3 / 2 : ℝ)))) ≤
          (1 + (1 + k.1 : ℝ) ^ p) /
            (1 + (1 + k.1 : ℝ) ^ p + (1 + k.1 : ℝ) ^ q + (1 + k.1 : ℝ) ^ r) := fun k ↦ by
      set a : ℝ := (k.1 + 1 : ℝ) ^ p
      set b : ℝ := 2 * ((k.1 + 1 : ℝ) ^ (-3 / 2 : ℝ))
      have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
      have hb_nn : 0 ≤ b := by positivity
      have hexp_le : Real.exp (-b) ≤ (1 + b)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp b])
      have hinv_le : (1 + b)⁻¹ ≤ (1 + a) / (1 + a + b) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg ha_nn hb_nn]
      have ha_eq : (1 + (k.1 : ℝ)) ^ p = a := by simp only [a, add_comm]
      have hb_eq : (1 + (k.1 : ℝ)) ^ q + (1 + (k.1 : ℝ)) ^ r = b := by
        simp only [b, q, r, add_comm]; ring
      rw [show (1 : ℝ) + k.1 = 1 + (k.1 : ℝ) from rfl, ha_eq]
      have hden_eq : 1 + a + (1 + (k.1 : ℝ)) ^ q + (1 + (k.1 : ℝ)) ^ r = 1 + a + b := by
        linarith
      rw [hden_eq]
      exact hexp_le.trans hinv_le
    have hsum_le : ∑ k : Fin m, (2 * ((k.1 + 1 : ℝ) ^ (-3 / 2 : ℝ))) ≤ B := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 2 * ((k + 1 : ℝ) ^ (-3 / 2 : ℝ)))]
      exact hsum.sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity)
    calc δ = Real.exp (-B) := rfl
      _ ≤ Real.exp (-∑ k : Fin m, 2 * ((k.1 + 1 : ℝ) ^ (-3 / 2 : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_le)
      _ = ∏ k : Fin m, Real.exp (-(2 * ((k.1 + 1 : ℝ) ^ (-3 / 2 : ℝ)))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ by
          simpa [Nat.cast_one] using hstep k
  refine ⟨SimpleGraph.connected_top, inferInstance, by norm_num [p, q, r], δ, Real.exp_pos (-B),
    hlb, ?_⟩
  rintro ⟨m₀, hm₀⟩
  exact not_lt.mpr (hlb m₀).2 (hm₀ m₀ le_rfl (k2CreatePrefix 1 m₀) (hlb m₀).1)

/-- **Erratum (Theorem 1.2, Case 1, line 258)**: under $0^p = 1$,
`nczrCreateWeight p` violates `MemPLe` whenever $p < 0$. -/
theorem erratum_ant_negative_exponent_not_memPLe {p : ℝ} (hp : p < 0) :
    ¬ MemPLe (nczrCreateWeight p) := by
  rw [memPLe_def]; rintro ⟨_, hle⟩
  obtain ⟨C, _, h⟩ := hle 2 (by norm_num)
  have htend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p) Filter.atTop (nhds 0) := by
    have hp_eq : (fun k : ℕ ↦ (k : ℝ) ^ p) = (fun x : ℝ ↦ x ^ (-(-p))) ∘ Nat.cast := by
      ext k; simp
    rw [hp_eq]
    exact (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, C * ((k : ℝ) ^ p) < 1 := by
    have hmul := htend.const_mul C
    rw [mul_zero] at hmul
    exact hmul.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨k, hk1, hk0⟩ := (h1.and (Filter.eventually_ge_atTop 1)).exists
  have hk_val := h (fun j : Fin 2 ↦ if j = 0 then 0 else k)
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_add,
    nczrCreateWeight_zero, nczrCreateWeight_of_pos p hk0] at hk_val
  have hpos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos (by exact_mod_cast hk0) p
  linarith

end BoundaryRegimes

end Papers.arxiv_2105_00880
