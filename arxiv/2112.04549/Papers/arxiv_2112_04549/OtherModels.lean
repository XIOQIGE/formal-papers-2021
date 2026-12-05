module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Betweenness
public import Papers.arxiv_2112_04549.Defs
public import Papers.arxiv_2112_04549.RandomRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_04549.DispensableSeq

/-!
# Sections 4.2–4.4: All-Distances, Betweenness, and Parallel Reconstruction

Formalizes Corollaries 3, 4, and 5 (`\label{cor:all-distances}`, `main.tex:182-199, 745-764`) of
Mathieu and Zhou (`arXiv:2112.04549`)
unconditionally on all connected `Δ`-regular graphs (`Δ ≥ 2`) under standard Lean axioms:

* **Corollary 3**: `allDistancesAlgo` reconstructs every connected
  `Δ`-regular graph deterministically using `O((log₂ n)^2)` expected all-distances queries on
  uniformly random connected `Δ`-regular graphs (with Remark 1 improvement
  `corollary_all_distances_remark`).
* **Corollary 4**: `betweennessReconAlgo` simulates `allDistancesAlgo`
  via `betweennessAllDistAlgo` (Abrahamsen et al. Lemma 16), reconstructing every connected
  `Δ`-regular graph deterministically using `Õ(n)` expected betweenness queries.
* **Corollary 5**: `parallelModifiedAlgo` reconstructs every connected
  `Δ`-regular graph deterministically in `1 + o(1)` expected parallel rounds and `Õ(n)` expected
  distance queries.

## Main definitions

* `excessDegVerts`, `filterCandByDistTable`, `allDistancesAlgo`, `expectedAllDistancesQueries`:
  2-stage all-distances reconstruction algorithm.
* `betweennessReconAlgo`, `expectedBetweennessReconQueries`: betweenness reconstruction algorithm.
* `parallelModifiedAlgo`, `expectedParallelModifiedRounds`, `expectedParallelModifiedQueries`:
  early-exit parallel distance-query reconstruction algorithm.

## Main results

* `allDistancesAlgo_eval_eq`, `allDistancesAlgo_countQueries_le`, `corollary_all_distances`,
  `corollary_all_distances_remark`: `\label{cor:all-distances}`.
* `betweennessReconAlgo_eval_eq`, `betweennessReconAlgo_expected_queries_for_graph_sample`,
  `corollary_betweenness`: `\label{cor:betweenness}`.
* `parallelModifiedAlgo_spec`, `corollary_parallel`: `\label{cor:parallel}`.
-/

public section

open Finset Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2112_04549

section UniformAux

private theorem sum_uniform_toReal (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal = 1 := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem expect_prod_uniform' {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → ℝ) :
    ∑ p : α × β,
      (Cslib.Probability.PMF.uniformOfFintype (α × β) p).toReal * f p.1 p.2 =
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal *
      ∑ b : β, (Cslib.Probability.PMF.uniformOfFintype β b).toReal * f a b := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_prod, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv_rev,
    ← Finset.mul_sum, Fintype.sum_prod_type]
  ring

private theorem avg_coord_fin {k : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (i : Fin k) (f : α → ℝ) :
    ∑ ω : Fin k → α,
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → α) ω).toReal * f (ω i) =
    (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  classical
  let Rest := {j : Fin k // j ≠ i} → α
  let e : (Fin k → α) ≃ α × Rest :=
    { toFun := fun ω ↦ (ω i, fun j ↦ ω j.1)
      invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ω ↦ by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, r⟩ ↦ by
        ext1
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  have hsum : ∑ ω : Fin k → α, f (ω i) = (Fintype.card Rest : ℝ) * ∑ a : α, f a := by
    rw [Fintype.sum_equiv e (fun ω ↦ f (ω i)) (fun p ↦ f p.1) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : Fintype.card (Fin k → α) = Fintype.card α * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ← Finset.mul_sum, hsum, hcard, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    div_eq_inv_mul]
  field_simp [hRest_pos.ne', (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α)))]

end UniformAux

/-! ### Corollary 3 (`\label{cor:all-distances}`, `main.tex:182-186, 745-752`) -/

section AllDistancesModel

/-- Vertices whose candidate degree in `cand` strictly exceeds `Δ`. -/
def excessDegVerts (n Δ : ℕ) (cand : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun a ↦ decide (Δ < (cand.filter fun p ↦ p.1 = a ∨ p.2 = a).length)

theorem mem_excessDegVerts {n Δ : ℕ} {cand : List (Fin n × Fin n)} {a : Fin n} :
    a ∈ excessDegVerts n Δ cand ↔ Δ < (cand.filter fun p ↦ p.1 = a ∨ p.2 = a).length := by
  simp [excessDegVerts]

theorem nodup_excessDegVerts (n Δ : ℕ) (cand : List (Fin n × Fin n)) :
    (excessDegVerts n Δ cand).Nodup :=
  (List.nodup_finRange n).filter _

theorem length_excessDegVerts_le (n Δ : ℕ) (cand : List (Fin n × Fin n)) :
    (excessDegVerts n Δ cand).length ≤ n := by
  calc (excessDegVerts n Δ cand).length
      ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

/-- Filter `cand` using an association table of `(vertex, distVector)` pairs: keep `(a, b)` iff
whenever `a` appears in `table` with vector `da`, `da b = 1`. -/
def filterCandByDistTable {n : ℕ} (cand : List (Fin n × Fin n))
    (table : List (Fin n × (Fin n → ℕ))) : Finset (Sym2 (Fin n)) :=
  pairsToSym2Finset (cand.filter fun p ↦
    match table.find? fun x ↦ x.1 == p.1 with
    | none => true
    | some x => decide (x.2 p.2 = 1))

private theorem find?_zip_map_of_nodup {α β : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → β) (a : α) :
    (l.zip (l.map f)).find? (fun x ↦ x.1 == a) = if a ∈ l then some (a, f a) else none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [hbeq]
      simp only [ih hnd.2, Ne.symm hxa, false_or]

private theorem count_incident_candidatePairList {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (S : Fin s → Fin n) (a : Fin n) :
    ((candidatePairList n s fun i v ↦ G.dist (S i) v).filter
      fun p ↦ p.1 = a ∨ p.2 = a).length =
    ((candidateEdges G S).filter fun e ↦ a ∈ e).card := by
  classical
  let l := candidatePairList n s fun i v ↦ G.dist (S i) v
  let lf := l.filter fun p ↦ p.1 = a ∨ p.2 = a
  have hnd : (lf.map fun p ↦ s(p.1, p.2)).Nodup := by
    have hnd_l : l.Nodup := nodup_candidatePairList n s _
    refine (hnd_l.filter _).map_on fun p hp q hq hEq ↦ ?_
    have hp1 : p.1 < p.2 := (mem_candidatePairList.mp (List.mem_filter.mp hp).1).1
    have hq1 : q.1 < q.2 := (mem_candidatePairList.mp (List.mem_filter.mp hq).1).1
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hp1; exact lt_asymm hp1 hq1
  have hfin : (lf.map fun p ↦ s(p.1, p.2)).toFinset =
      (candidateEdges G S).filter fun e ↦ a ∈ e := by
    ext e
    rw [List.mem_toFinset, Finset.mem_filter, ← pairsToSym2Finset_candidatePairList_eq hconn S,
      mem_pairsToSym2Finset]
    simp only [List.mem_map, lf, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, hinc⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rcases hinc with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    · rintro ⟨⟨p, hp, rfl⟩, hmem⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [← hfin, List.toFinset_card_of_nodup hnd, List.length_map]

private theorem card_incident_edgeFinset {n Δ : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (a : Fin n) :
    (G.graph.edgeFinset.filter fun e ↦ a ∈ e).card = Δ := by
  have hbij : (G.graph.edgeFinset.filter fun e ↦ a ∈ e).card =
      (G.graph.neighborFinset a).card := by
    refine Finset.card_bij (fun e he ↦ ?_) ?_ ?_ ?_
    · refine (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2).choose
    · intro e he
      have hspec := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2).choose_spec
      have hadj := (Finset.mem_filter.mp he).1
      rw [SimpleGraph.mem_edgeFinset] at hadj
      rw [hspec, SimpleGraph.mem_edgeSet] at hadj
      exact (G.graph.mem_neighborFinset a _).mpr hadj
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2).choose_spec
      have h2 := (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2).choose_spec
      rw [h1, h2, hEq]
    · intro b hb
      have hadj : G.graph.Adj a b := (G.graph.mem_neighborFinset a b).mp hb
      refine ⟨s(a, b), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
        Sym2.mem_mk_left a b⟩, ?_⟩
      have hspec := (Sym2.mem_iff_exists.mp (Sym2.mem_mk_left a b)).choose_spec
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm
      · exact absurd h2 hadj.ne'
  rw [hbij, G.graph.card_neighborFinset_eq_degree, G.isRegularOfDegree.degree_eq a]

private theorem filterCandByDistTable_eval_eq {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    let cand := candidatePairList n s fun i v ↦ G.graph.dist (S i) v
    let W := excessDegVerts n Δ cand
    filterCandByDistTable cand (W.zip (W.map G.graph.dist)) = G.graph.edgeFinset := by
  intro cand W
  have hndW : W.Nodup := nodup_excessDegVerts n Δ cand
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [filterCandByDistTable, mem_pairsToSym2Finset, List.mem_filter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hxy_cand, hkeep⟩, hEq⟩
      rw [find?_zip_map_of_nodup hndW G.graph.dist x] at hkeep
      have hadj : G.graph.Adj x y := by
        by_cases hxW : x ∈ W
        · simp only [hxW, ↓reduceIte, decide_eq_true_eq] at hkeep
          exact SimpleGraph.dist_eq_one_iff_adj.mp hkeep
        · by_contra hna
          have hmem_c : s(x, y) ∈ candidateEdges G.graph S := by
            rw [← pairsToSym2Finset_candidatePairList_eq G.connected S, mem_pairsToSym2Finset]
            exact ⟨(x, y), hxy_cand, rfl⟩
          have hssub : (G.graph.edgeFinset.filter fun e' ↦ x ∈ e') ⊂
              ((candidateEdges G.graph S).filter fun e' ↦ x ∈ e') := by
            refine (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _
              (edgeFinset_subset_candidateEdges G.graph S))).mpr ⟨s(x, y),
              Finset.mem_filter.mpr ⟨hmem_c, Sym2.mem_mk_left x y⟩, ?_⟩
            simp [SimpleGraph.mem_edgeFinset, hna]
          have hdeg_gt : Δ < ((candidateEdges G.graph S).filter fun e' ↦ x ∈ e').card := by
            have hdegE := card_incident_edgeFinset G x
            have hlt := Finset.card_lt_card hssub
            omega
          rw [← count_incident_candidatePairList G.connected S x] at hdeg_gt
          exact hxW (mem_excessDegVerts.mpr hdeg_gt)
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have hnd : ∀ i : Fin s,
          Int.natAbs ((G.graph.dist (S i) a : ℤ) - (G.graph.dist (S i) b : ℤ)) ≤ 1 := by
        intro i
        have h := not_distinguishes_of_adj hadj (S i)
        rw [distinguishes_iff_dist_of_connected G.connected] at h
        omega
      have hkeep_adj : ∀ {u v : Fin n}, G.graph.Adj u v →
          (match (W.zip (W.map G.graph.dist)).find? fun x ↦ x.1 == u with
          | none => true
          | some x => decide (x.2 v = 1)) = true := by
        intro u v huv
        rw [find?_zip_map_of_nodup hndW G.graph.dist u]
        split_ifs
        · exact decide_eq_true (SimpleGraph.dist_eq_one_iff_adj.mpr huv)
        · rfl
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact ⟨a, b, ⟨mem_candidatePairList.mpr ⟨hlt, hnd⟩, hkeep_adj hadj⟩, rfl⟩
      · refine ⟨b, a, ⟨mem_candidatePairList.mpr ⟨hgt, fun i ↦ ?_⟩, hkeep_adj hadj.symm⟩,
          Sym2.eq_swap⟩
        rw [← Int.natAbs_neg, neg_sub]
        exact hnd i

private theorem length_excessDegVerts_le_two_mul_falsePositives {n Δ s : ℕ}
    (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    (excessDegVerts n Δ (candidatePairList n s fun i v ↦ G.graph.dist (S i) v)).length ≤
      2 * (candidateEdges G.graph S \ G.graph.edgeFinset).card := by
  classical
  let cand := candidatePairList n s fun i v ↦ G.graph.dist (S i) v
  let W := excessDegVerts n Δ cand
  let F := candidateEdges G.graph S \ G.graph.edgeFinset
  have hW_card : W.length = W.toFinset.card :=
    (List.toFinset_card_of_nodup (nodup_excessDegVerts n Δ cand)).symm
  rw [hW_card]
  have hex : ∀ a ∈ W.toFinset, ∃ e ∈ F, a ∈ e := by
    intro a ha
    have hgt := mem_excessDegVerts.mp (List.mem_toFinset.mp ha)
    rw [count_incident_candidatePairList G.connected S a] at hgt
    have hdegE := card_incident_edgeFinset G a
    have hsub : (G.graph.edgeFinset.filter fun e ↦ a ∈ e) ⊆
        ((candidateEdges G.graph S).filter fun e ↦ a ∈ e) :=
      Finset.filter_subset_filter _ (edgeFinset_subset_candidateEdges G.graph S)
    have hne : (((candidateEdges G.graph S).filter fun e ↦ a ∈ e) \
        (G.graph.edgeFinset.filter fun e ↦ a ∈ e)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub' := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub'
      omega
    obtain ⟨e, he⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at he
    exact ⟨e, Finset.mem_sdiff.mpr ⟨he.1.1, fun hE ↦ he.2 ⟨hE, he.1.2⟩⟩, he.1.2⟩
  let pick : Fin n → Sym2 (Fin n) := fun a ↦
    if h : a ∈ W.toFinset then (hex a h).choose else s(a, a)
  have hmaps : ∀ a ∈ W.toFinset, pick a ∈ F := fun a ha ↦ by
    simp only [pick, ha, ↓reduceDIte]
    exact (hex a ha).choose_spec.1
  have hfib : ∀ e ∈ F, (W.toFinset.filter fun a ↦ pick a = e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ x y =>
      have hsub : (W.toFinset.filter fun a ↦ pick a = s(x, y)) ⊆ ({x, y} : Finset (Fin n)) := by
        intro a ha
        obtain ⟨haW, hpeq⟩ := Finset.mem_filter.mp ha
        have hmem : a ∈ pick a := by
          simp only [pick, haW, ↓reduceDIte]
          exact (hex a haW).choose_spec.2
        rw [hpeq, Sym2.mem_iff] at hmem
        simpa using hmem
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  calc W.toFinset.card
      = ∑ e ∈ F, (W.toFinset.filter fun a ↦ pick a = e).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum hfib
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **All-distances reconstruction algorithm (`\label{cor:all-distances}`,
`main.tex:182-186, 745-752`)**:
Stage 1 issues `s` all-distances queries at `S 0, …, S (s - 1)` to form `\hat E`.
Stage 2 issues an all-distances query at every vertex whose candidate degree in `\hat E` exceeds
`Δ` and removes every false-positive pair `{a, b}` with `δ(a, b) ≠ 1`. -/
def allDistancesAlgo (n Δ s : ℕ) (S : Fin s → Fin n) :
    Cslib.FreeM (AllDistancesQuery (Fin n)) (Finset (Sym2 (Fin n))) := do
  let d ← Cslib.FreeM.tabulate s fun i ↦ AllDistancesQuery.ask (S i)
  let cand := candidatePairList n s d
  let W := excessDegVerts n Δ cand
  let d2 ← W.mapM fun a ↦ AllDistancesQuery.ask a
  return filterCandByDistTable cand (W.zip d2)

/-- Exact deterministic correctness of `allDistancesAlgo` on every connected `Δ`-regular graph. -/
theorem allDistancesAlgo_eval_eq {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    (allDistancesAlgo n Δ s S).eval (AllDistancesQuery.oracleOf G.graph) = G.graph.edgeFinset := by
  simp only [allDistancesAlgo, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_tabulate,
    AllDistancesQuery.eval_ask, AllDistancesQuery.oracleOf_allDist, Cslib.FreeM.eval_mapM,
    Cslib.FreeM.eval_pure]
  exact filterCandByDistTable_eval_eq G S

/-- Query-count bound for `allDistancesAlgo`: at most `s + 2 * |\hat E \ E|` all-distances
queries. -/
theorem allDistancesAlgo_countQueries_le {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    (allDistancesAlgo n Δ s S).countQueries (AllDistancesQuery.oracleOf G.graph) ≤
      s + 2 * (candidateEdges G.graph S \ G.graph.edgeFinset).card := by
  simp only [allDistancesAlgo, Cslib.FreeM.countQueries_eq_cost_one, Cslib.FreeM.cost_bind,
    Cslib.FreeM.eval_tabulate, Cslib.FreeM.cost_tabulate, Cslib.FreeM.cost_mapM,
    Cslib.FreeM.cost_pure, add_zero, AllDistancesQuery.eval_ask,
    AllDistancesQuery.oracleOf_allDist]
  have h1 : ∀ u : Fin n,
      (AllDistancesQuery.ask u).cost (AllDistancesQuery.oracleOf G.graph) (fun _ ↦ 1) = 1 :=
    fun u ↦ Cslib.FreeM.countQueries_lift _ _
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    List.map_const', List.sum_replicate]
  exact Nat.add_le_add_left (length_excessDegVerts_le_two_mul_falsePositives G S) s

/-- Expected all-distances query count of `allDistancesAlgo` over uniformly random connected
`Δ`-regular graphs and i.i.d. uniform samples `S`. -/
noncomputable def expectedAllDistancesQueries (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n then
    have : Nonempty (ConnectedRegularGraph n Δ) := h.1
    have : Nonempty (Fin n) := ⟨⟨0, h.2⟩⟩
    ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((allDistancesAlgo n Δ (s n) p.2).countQueries
          (AllDistancesQuery.oracleOf p.1.graph) : ℝ)
  else 0

/-- **Corollary 3 (`\label{cor:all-distances}`, `main.tex:182-186, 745-752`)**:
for every `Δ ≥ 2`, `allDistancesAlgo` reconstructs every connected `Δ`-regular graph exactly in
the all-distances query model, using `(1 + o(1)) · (log₂ n)^2 = O((log₂ n)^2)` expected queries
on uniformly random connected `Δ`-regular graphs. -/
theorem corollary_all_distances {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (∀ {n s : ℕ} (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj] (S : Fin s → Fin n),
      (allDistancesAlgo n Δ s S).eval (AllDistancesQuery.oracleOf G.graph) = G.graph.edgeFinset) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((allDistancesAlgo n Δ (paperSampleSize n) p.2).countQueries
              (AllDistancesQuery.oracleOf p.1.graph) : ℝ) ≤
          (log2 (n : ℝ)) ^ 2 + ε) ∧
    (expectedAllDistancesQueries Δ paperSampleSize =O[atTop] fun n ↦ (log2 (n : ℝ)) ^ 2) := by
  classical
  refine ⟨fun G _ S ↦ allDistancesAlgo_eval_eq G S, ?_, ?_⟩
  · intro ε hε
    filter_upwards [lemma_random hΔ (ε := ε / 2) (by linarith)] with n hrand heven _ _
    have hrand' := hrand heven
    simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset] at hrand'
    have hstep : ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ((allDistancesAlgo n Δ (paperSampleSize n) p.2).countQueries
            (AllDistancesQuery.oracleOf p.1.graph) : ℝ) ≤
        (paperSampleSize n : ℝ) + 2 * ∑ p : ConnectedRegularGraph n Δ ×
            (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ) := by
      calc _ ≤ ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
              (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
                ((paperSampleSize n : ℝ) + 2 *
                  ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ)) := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact_mod_cast allDistancesAlgo_countQueries_le p.1 p.2
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal,
              one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
    linarith [paperSampleSize_le_log2_sq n]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [lemma_random hΔ (show (0 : ℝ) < 1 / 2 by norm_num),
        tendsto_log2_nat.eventually (eventually_ge_atTop (1 : ℝ))] with n hrand hlog
    have hnn : 0 ≤ expectedAllDistancesQueries Δ paperSampleSize n := by
      unfold expectedAllDistancesQueries
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      · exact le_rfl
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hne : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n
    · have : Nonempty (ConnectedRegularGraph n Δ) := hne.1
      have : Nonempty (Fin n) := ⟨⟨0, hne.2⟩⟩
      have heven : Even (Δ * n) := by
        obtain ⟨G⟩ := hne.1
        exact ⟨G.graph.edgeFinset.card, by have := G.two_mul_card_edgeFinset; omega⟩
      have hrand' := hrand heven
      simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset] at hrand'
      simp only [expectedAllDistancesQueries, hne, and_self, ↓reduceDIte]
      have hstep : ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((allDistancesAlgo n Δ (paperSampleSize n) p.2).countQueries
              (AllDistancesQuery.oracleOf p.1.graph) : ℝ) ≤
          (paperSampleSize n : ℝ) + 2 * ∑ p : ConnectedRegularGraph n Δ ×
              (Fin (paperSampleSize n) → Fin n),
            (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
              ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ) := by
        calc _ ≤ ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
                (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
                  ((paperSampleSize n : ℝ) + 2 *
                    ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ)) := by
              refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact_mod_cast allDistancesAlgo_countQueries_le p.1 p.2
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal,
                one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
      have hsq : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := by nlinarith
      linarith [paperSampleSize_le_log2_sq n]
    · simp only [expectedAllDistancesQueries, hne, ↓reduceDIte]; positivity

/-- **Remark 1 Corollary 3 (`main.tex:210`)**: for every `ε > 0`, `allDistancesAlgo` with
`s = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋` uses `O(log₂ n · (log₂ log₂ n)^(2 + ε))` expected
all-distances queries. -/
theorem corollary_all_distances_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((allDistancesAlgo n Δ (remarkSampleSize ε n) p.2).countQueries
              (AllDistancesQuery.oracleOf p.1.graph) : ℝ) ≤
          log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε) + δ := by
  classical
  filter_upwards [lemma_random_remark hΔ hε (δ := δ / 2) (by linarith),
      eventually_ge_atTop (4 : ℕ)] with n hrand hn4 heven _ _
  have hrand' := hrand heven
  simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset] at hrand'
  have hstep : ∑ p : ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((allDistancesAlgo n Δ (remarkSampleSize ε n) p.2).countQueries
          (AllDistancesQuery.oracleOf p.1.graph) : ℝ) ≤
      (remarkSampleSize ε n : ℝ) + 2 * ∑ p : ConnectedRegularGraph n Δ ×
          (Fin (remarkSampleSize ε n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ) := by
    calc _ ≤ ∑ p : ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n),
            (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
              ((remarkSampleSize ε n : ℝ) + 2 *
                ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast allDistancesAlgo_countQueries_le p.1 p.2
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal,
            one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
  linarith [remarkSampleSize_le (ε := ε) hn4]

end AllDistancesModel

/-! ### Corollary 4 (`\label{cor:betweenness}`, `main.tex:189-193, 754-756`) -/

section BetweennessModel

/-- **Betweenness reconstruction algorithm**:
simulates `allDistancesAlgo` by replacing each `allDist u` call with the Las Vegas betweenness
subroutine `betweennessAllDistAlgo Δ u` (Abrahamsen et al. Lemma 16), using disjoint independent
randomness slots from `Ω : Fin (s + n) → BetTape n (betSampleCount Δ n)`. -/
noncomputable def betweennessReconAlgo (n Δ s : ℕ) (S : Fin s → Fin n)
    (Ω : Fin (s + n) → BetTape n (betSampleCount Δ n)) :
    Cslib.FreeM (BetweennessQuery (Fin n)) (Finset (Sym2 (Fin n))) := do
  let d ← Cslib.FreeM.tabulate s fun i ↦
    betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)
  let cand := candidatePairList n s d
  let W := excessDegVerts n Δ cand
  have hWle : W.length ≤ n := length_excessDegVerts_le n Δ cand
  let d2 ← (List.finRange W.length).mapM fun j ↦
    betweennessAllDistAlgo Δ (W.get j) (Ω ⟨s + j.1, by omega⟩)
  return filterCandByDistTable cand (W.zip d2)

/-- Exact deterministic correctness of `betweennessReconAlgo` for EVERY connected `Δ`-regular
graph, EVERY sample `S`, and EVERY tape `Ω`. -/
theorem betweennessReconAlgo_eval_eq {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n)
    (Ω : Fin (s + n) → BetTape n (betSampleCount Δ n)) :
    (betweennessReconAlgo n Δ s S Ω).eval (BetweennessQuery.oracleOf G.graph) =
      G.graph.edgeFinset := by
  have htab : (Cslib.FreeM.tabulate s fun i ↦
      betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).eval
        (BetweennessQuery.oracleOf G.graph) =
      fun i ↦ G.graph.dist (S i) := by
    rw [Cslib.FreeM.eval_tabulate]
    funext i
    exact betweennessAllDistAlgo_eval G.connected Δ (S i) (Ω ⟨i.1, by omega⟩)
  simp only [betweennessReconAlgo, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_mapM,
    Cslib.FreeM.eval_pure]
  revert htab
  generalize (Cslib.FreeM.tabulate s fun i ↦
      betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).eval
        (BetweennessQuery.oracleOf G.graph) = d
  rintro rfl
  set cand := candidatePairList n s fun i v ↦ G.graph.dist (S i) v
  set W := excessDegVerts n Δ cand
  have hWle : W.length ≤ n := length_excessDegVerts_le n Δ cand
  have hd2 : ((List.finRange W.length).map fun j ↦
      (betweennessAllDistAlgo Δ (W.get j) (Ω ⟨s + j.1, by omega⟩)).eval
        (BetweennessQuery.oracleOf G.graph)) =
      W.map G.graph.dist := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hkW : k < W.length := by simpa using hk2
    simp only [List.getElem_map, List.getElem_finRange]
    simpa [List.get_eq_getElem] using betweennessAllDistAlgo_eval G.connected Δ (W[k]'hkW)
      (Ω ⟨s + k, by omega⟩)
  rw [hd2]
  exact filterCandByDistTable_eval_eq G S

/-- For any fixed connected `Δ`-regular graph `G` (`Δ ≥ 1`, `n ≥ 2`) and sample `S`, the expected
betweenness query count of `betweennessReconAlgo` over uniform tapes `Ω` is at most
`(s + 2 * |\hat E \ E|) * (12000 * Δ² * n * (log₂ n)²)`. -/
theorem betweennessReconAlgo_expected_queries_for_graph_sample {n Δ s : ℕ}
    (hΔ : 1 ≤ Δ) (hn : 2 ≤ n) (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj]
    (S : Fin s → Fin n) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ∑ Ω : Fin (s + n) → BetTape n (betSampleCount Δ n),
      (Cslib.Probability.PMF.uniformOfFintype _ Ω).toReal *
        ((betweennessReconAlgo n Δ s S Ω).countQueries
          (BetweennessQuery.oracleOf G.graph) : ℝ) ≤
      ((s : ℝ) + 2 * ((candidateEdges G.graph S \ G.graph.edgeFinset).card : ℝ)) *
        (12000 * (Δ : ℝ) ^ 2 * (n : ℝ) * (log2 (n : ℝ)) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set cand := candidatePairList n s fun i v ↦ G.graph.dist (S i) v
  set W := excessDegVerts n Δ cand
  have hWle : W.length ≤ n := length_excessDegVerts_le n Δ cand
  set B : ℝ := 12000 * (Δ : ℝ) ^ 2 * (n : ℝ) * (log2 (n : ℝ)) ^ 2
  have hdeg : ∀ v : Fin n, G.graph.degree v ≤ Δ := fun v ↦ (G.isRegularOfDegree.degree_eq v).le
  have hcount : ∀ Ω : Fin (s + n) → BetTape n (betSampleCount Δ n),
      ((betweennessReconAlgo n Δ s S Ω).countQueries
        (BetweennessQuery.oracleOf G.graph) : ℝ) =
      (∑ i : Fin s,
        ((betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).countQueries
          (BetweennessQuery.oracleOf G.graph) : ℝ)) +
      (∑ j : Fin W.length,
        ((betweennessAllDistAlgo Δ (W.get j) (Ω ⟨s + j.1, by omega⟩)).countQueries
            (BetweennessQuery.oracleOf G.graph) : ℝ)) := by
    intro Ω
    have htab : (Cslib.FreeM.tabulate s fun i ↦
        betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).eval
          (BetweennessQuery.oracleOf G.graph) =
        fun i ↦ G.graph.dist (S i) := by
      rw [Cslib.FreeM.eval_tabulate]
      funext i
      exact betweennessAllDistAlgo_eval G.connected Δ (S i) (Ω ⟨i.1, by omega⟩)
    simp only [betweennessReconAlgo, Cslib.FreeM.countQueries_eq_cost_one, Cslib.FreeM.cost_bind,
      Cslib.FreeM.cost_tabulate, Cslib.FreeM.cost_mapM, Cslib.FreeM.cost_pure, add_zero]
    revert htab
    generalize (Cslib.FreeM.tabulate s fun i ↦
        betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).eval
          (BetweennessQuery.oracleOf G.graph) = d
    rintro rfl
    rw [← Fin.sum_univ_def]
    simp only [Nat.cast_add, Nat.cast_sum]
    rfl
  simp_rw [hcount, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin s))),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin W.length)))]
  have h1 : ∑ i : Fin s, ∑ Ω : Fin (s + n) → BetTape n (betSampleCount Δ n),
      (Cslib.Probability.PMF.uniformOfFintype _ Ω).toReal *
        ((betweennessAllDistAlgo Δ (S i) (Ω ⟨i.1, by omega⟩)).countQueries
          (BetweennessQuery.oracleOf G.graph) : ℝ) ≤ (s : ℝ) * B := by
    calc _ ≤ ∑ _i : Fin s, B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [avg_coord_fin ⟨i.1, by omega⟩ (fun ω ↦
            ((betweennessAllDistAlgo Δ (S i) ω).countQueries
              (BetweennessQuery.oracleOf G.graph) : ℝ))]
          exact betweennessAllDistAlgo_expected_queries_le_log2 G.connected hΔ hdeg hn (S i)
      _ = (s : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j : Fin W.length, ∑ Ω : Fin (s + n) → BetTape n (betSampleCount Δ n),
      (Cslib.Probability.PMF.uniformOfFintype _ Ω).toReal *
        ((betweennessAllDistAlgo Δ (W.get j) (Ω ⟨s + j.1, by omega⟩)).countQueries
            (BetweennessQuery.oracleOf G.graph) : ℝ) ≤ (W.length : ℝ) * B := by
    calc _ ≤ ∑ _j : Fin W.length, B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [avg_coord_fin ⟨s + j.1, by omega⟩
            (fun ω ↦ ((betweennessAllDistAlgo Δ (W.get j) ω).countQueries
              (BetweennessQuery.oracleOf G.graph) : ℝ))]
          exact betweennessAllDistAlgo_expected_queries_le_log2 G.connected hΔ hdeg hn (W.get j)
      _ = (W.length : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_le : (W.length : ℝ) ≤
      2 * ((candidateEdges G.graph S \ G.graph.edgeFinset).card : ℝ) := by
    exact_mod_cast length_excessDegVerts_le_two_mul_falsePositives G S
  have hB_nn : 0 ≤ B := by positivity
  have h2' : (W.length : ℝ) * B ≤
      2 * ((candidateEdges G.graph S \ G.graph.edgeFinset).card : ℝ) * B :=
    mul_le_mul_of_nonneg_right hW_le hB_nn
  linarith

/-- Expected betweenness query count of `betweennessReconAlgo` over uniformly random `(G, S, Ω)`. -/
noncomputable def expectedBetweennessReconQueries (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n then
    have : Nonempty (ConnectedRegularGraph n Δ) := h.1
    have : Nonempty (Fin n) := ⟨⟨0, h.2⟩⟩
    ∑ p : (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n)) ×
        (Fin (s n + n) → BetTape n (betSampleCount Δ n)),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((betweennessReconAlgo n Δ (s n) p.1.2 p.2).countQueries
          (BetweennessQuery.oracleOf p.1.1.graph) : ℝ)
  else 0

/-- **Corollary 4 (`\label{cor:betweenness}`, `main.tex:189-193, 754-756`)**:
for every `Δ ≥ 2`, `betweennessReconAlgo` reconstructs every connected `Δ`-regular graph exactly
in the betweenness query model, using `Õ(n)` expected betweenness queries on uniformly random
connected `Δ`-regular graphs (specifically `O(Δ² · n · (log₂ n)⁴)`). -/
theorem corollary_betweenness {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (∀ {n s : ℕ} (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj]
      (S : Fin s → Fin n) (Ω : Fin (s + n) → BetTape n (betSampleCount Δ n)),
      (betweennessReconAlgo n Δ s S Ω).eval (BetweennessQuery.oracleOf G.graph) =
        G.graph.edgeFinset) ∧
    IsTildeO (expectedBetweennessReconQueries Δ paperSampleSize) (fun n ↦ (n : ℝ)) := by
  classical
  refine ⟨fun G _ S Ω ↦ betweennessReconAlgo_eval_eq G S Ω, ?_⟩
  rw [isTildeO_iff]
  refine ⟨4, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨24000 * (Δ : ℝ) ^ 2, ?_⟩
  filter_upwards [lemma_random hΔ (show (0 : ℝ) < 1 / 2 by norm_num),
      tendsto_log2_nat.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n hrand hlog hn2
  have hnn : 0 ≤ expectedBetweennessReconQueries Δ paperSampleSize n := by
    unfold expectedBetweennessReconQueries
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    · exact le_rfl
  have hRHS_nn : 0 ≤ (n : ℝ) * (log2 (n : ℝ)) ^ 4 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hRHS_nn]
  by_cases hne : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n
  · have : Nonempty (ConnectedRegularGraph n Δ) := hne.1
    have : Nonempty (Fin n) := ⟨⟨0, hne.2⟩⟩
    have heven : Even (Δ * n) := by
      obtain ⟨G⟩ := hne.1
      exact ⟨G.graph.edgeFinset.card, by have := G.two_mul_card_edgeFinset; omega⟩
    simp only [expectedBetweennessReconQueries, hne, and_self, ↓reduceDIte]
    rw [expect_prod_uniform'
      (f := fun (p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))
        (Ω : Fin (paperSampleSize n + n) → BetTape n (betSampleCount Δ n)) ↦
        ((betweennessReconAlgo n Δ (paperSampleSize n) p.2 Ω).countQueries
          (BetweennessQuery.oracleOf p.1.graph) : ℝ))]
    set B : ℝ := 12000 * (Δ : ℝ) ^ 2 * (n : ℝ) * (log2 (n : ℝ)) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hstep : ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ∑ Ω : Fin (paperSampleSize n + n) → BetTape n (betSampleCount Δ n),
            (Cslib.Probability.PMF.uniformOfFintype _ Ω).toReal *
              ((betweennessReconAlgo n Δ (paperSampleSize n) p.2 Ω).countQueries
                (BetweennessQuery.oracleOf p.1.graph) : ℝ) ≤
        ((paperSampleSize n : ℝ) + 2 * ∑ p : ConnectedRegularGraph n Δ ×
            (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ)) * B := by
      calc _ ≤ ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
              (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
                (((paperSampleSize n : ℝ) +
                  2 * ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ)) * B) := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact betweennessReconAlgo_expected_queries_for_graph_sample (by omega) hn2 p.1 p.2
        _ = _ := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
            congr 1
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal,
              one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
    have hfactor : (paperSampleSize n : ℝ) + 2 * ∑ p : ConnectedRegularGraph n Δ ×
        (Fin (paperSampleSize n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ) ≤
        2 * (log2 (n : ℝ)) ^ 2 := by
      have hrand' := hrand heven
      simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset] at hrand'
      have hsq : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := by nlinarith
      linarith [paperSampleSize_le_log2_sq n]
    calc _ ≤ (2 * (log2 (n : ℝ)) ^ 2) * B :=
          hstep.trans (mul_le_mul_of_nonneg_right hfactor hB_nn)
      _ = 24000 * (Δ : ℝ) ^ 2 * ((n : ℝ) * (log2 (n : ℝ)) ^ 4) := by dsimp only [B]; ring
  · simp only [expectedBetweennessReconQueries, hne, ↓reduceDIte]; positivity

end BetweennessModel

/-! ### Corollary 5 (`\label{cor:parallel}`, `main.tex:195-199, 758-764`) -/

section ParallelModel

/-- **Early-exit parallel reconstruction algorithm**:
Round 1 queries all pairs `(S i, v)` in parallel (`n * s` queries) and computes `\hat E`.
If `|\hat E| = Δ n / 2`, it halts immediately in `1` round returning `\hat E`; otherwise Round 2
queries all pairs in `\hat E` in parallel (`2` rounds total) and returns
`{e ∈ \hat E | δ(e) = 1}`. -/
def parallelModifiedAlgo (n Δ s : ℕ) (S : Fin s → Fin n) :
    ParallelDistAlgo (Fin n) (Finset (Sym2 (Fin n))) :=
  let stage1 := (List.finRange s).flatMap fun i ↦ (List.finRange n).map fun v ↦ (S i, v)
  .round stage1 fun ans1 ↦
    let d : Fin s → Fin n → ℕ := fun i v ↦ ans1.getD (i.1 * n + v.1) 0
    let cand := candidatePairList n s d
    if cand.length = Δ * n / 2 then
      .done (pairsToSym2Finset cand)
    else
      .round cand fun ans2 ↦
        .done (pairsToSym2Finset
          ((cand.zip ans2).filterMap fun pd ↦ if pd.2 = 1 then some pd.1 else none))

/-- Deterministic correctness, round count, and query count of `parallelModifiedAlgo` on every
connected `Δ`-regular graph `G` and sample `S`. -/
theorem parallelModifiedAlgo_spec {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    (parallelModifiedAlgo n Δ s S).eval G.graph.dist = G.graph.edgeFinset ∧
    (parallelModifiedAlgo n Δ s S).rounds G.graph.dist =
      (if (candidateEdges G.graph S).card = Δ * n / 2 then 1 else 2) ∧
    (parallelModifiedAlgo n Δ s S).totalQueries G.graph.dist ≤
      n * s + (candidateEdges G.graph S).card := by
  have hd : (fun (i : Fin s) (v : Fin n) ↦
      (((List.finRange s).flatMap fun j ↦ (List.finRange n).map fun u ↦ (S j, u)).map
        fun p ↦ G.graph.dist p.1 p.2).getD (i.1 * n + v.1) 0) =
      fun i v ↦ G.graph.dist (S i) v := by
    funext i v
    exact getD_stage1_map S G.graph.dist i v
  have hlen1 : ((List.finRange s).flatMap fun i ↦
      (List.finRange n).map fun v ↦ (S i, v)).length = n * s := by
    rw [List.length_flatMap]; simp [List.map_const', mul_comm]
  have hclen : (candidatePairList n s fun i v ↦ G.graph.dist (S i) v).length =
      (candidateEdges G.graph S).card :=
    card_candidatePairList_eq_card_candidateEdges G.connected S
  refine ⟨?_, ?_, ?_⟩
  · simp only [parallelModifiedAlgo, ParallelDistAlgo.eval_round]
    rw [hd, hclen]
    split_ifs with hc
    · rw [ParallelDistAlgo.eval_done, pairsToSym2Finset_candidatePairList_eq G.connected S]
      exact (candidateEdges_eq_edgeFinset_iff_card_eq G S).mpr hc
    · rw [ParallelDistAlgo.eval_round, ParallelDistAlgo.eval_done]
      let cand := candidatePairList n s fun i v ↦ G.graph.dist (S i) v
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_pairsToSym2Finset, List.mem_filterMap, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨p, ⟨⟨q, d⟩, hmem, hsome⟩, hEq⟩
          have hpair : q ∈ cand ∧ d = G.graph.dist q.1 q.2 := by
            have hzip := List.of_mem_zip hmem
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
            simp only [List.getElem_zip, List.getElem_map] at hget
            exact ⟨hzip.1, by cases hget; rfl⟩
          by_cases hd1 : d = 1
          · simp only [hd1, ↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            rw [hd1] at hpair
            have hadj_q : G.graph.Adj q.1 q.2 := SimpleGraph.dist_eq_one_iff_adj.mp hpair.2.symm
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj_q
            · exact hadj_q.symm
          · simp [hd1] at hsome
        · intro hadj
          have hnd : ∀ i : Fin s,
              Int.natAbs ((G.graph.dist (S i) a : ℤ) - (G.graph.dist (S i) b : ℤ)) ≤ 1 := by
            intro i
            have h := not_distinguishes_of_adj hadj (S i)
            rw [distinguishes_iff_dist_of_connected G.connected] at h
            omega
          have hmem_zip : ∀ {u v : Fin n}, (u, v) ∈ cand → G.graph.Adj u v →
              ((u, v), 1) ∈ cand.zip (cand.map fun p ↦ G.graph.dist p.1 p.2) := by
            intro u v huv hadjuv
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp huv
            refine List.mem_iff_getElem.mpr ⟨i, by simp [hi], ?_⟩
            simp only [List.getElem_zip, List.getElem_map, hget,
              SimpleGraph.dist_eq_one_iff_adj.mpr hadjuv]
          rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
          · have hcand : (a, b) ∈ cand := mem_candidatePairList.mpr ⟨hlt, hnd⟩
            exact ⟨(a, b), ⟨((a, b), 1), hmem_zip hcand hadj, by simp⟩, rfl⟩
          · have hcand : (b, a) ∈ cand := mem_candidatePairList.mpr ⟨hgt, fun i ↦ by
              rw [← Int.natAbs_neg, neg_sub]; exact hnd i⟩
            exact ⟨(b, a), ⟨((b, a), 1), hmem_zip hcand hadj.symm, by simp⟩, Sym2.eq_swap⟩
  · simp only [parallelModifiedAlgo, ParallelDistAlgo.rounds_round]
    rw [hd, hclen]
    split_ifs <;> simp [ParallelDistAlgo.rounds_done, ParallelDistAlgo.rounds_round]
  · simp only [parallelModifiedAlgo, ParallelDistAlgo.totalQueries_round]
    rw [hd, hlen1, hclen]
    split_ifs
    · simp [ParallelDistAlgo.totalQueries_done]
    · simp [ParallelDistAlgo.totalQueries_round, ParallelDistAlgo.totalQueries_done, hclen]

/-- Expected round count of `parallelModifiedAlgo` on uniformly random connected `Δ`-regular
graphs. -/
noncomputable def expectedParallelModifiedRounds (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n then
    have : Nonempty (ConnectedRegularGraph n Δ) := h.1
    have : Nonempty (Fin n) := ⟨⟨0, h.2⟩⟩
    ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((parallelModifiedAlgo n Δ (s n) p.2).rounds p.1.graph.dist : ℝ)
  else 0

/-- Expected total distance-query count of `parallelModifiedAlgo` on uniformly random connected
`Δ`-regular graphs. -/
noncomputable def expectedParallelModifiedQueries (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n then
    have : Nonempty (ConnectedRegularGraph n Δ) := h.1
    have : Nonempty (Fin n) := ⟨⟨0, h.2⟩⟩
    ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((parallelModifiedAlgo n Δ (s n) p.2).totalQueries p.1.graph.dist : ℝ)
  else 0

/-- **Corollary 5 (`\label{cor:parallel}`, `main.tex:195-199, 758-764`)**:
for every `Δ ≥ 2`, `parallelModifiedAlgo` reconstructs every connected `Δ`-regular graph exactly
in the parallel distance query model, using `1 + o(1)` rounds and `Õ(n)` total distance queries
in expectation on uniformly random connected `Δ`-regular graphs. -/
theorem corollary_parallel {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (∀ {n s : ℕ} (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj] (S : Fin s → Fin n),
      (parallelModifiedAlgo n Δ s S).eval G.graph.dist = G.graph.edgeFinset) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((parallelModifiedAlgo n Δ (paperSampleSize n) p.2).rounds p.1.graph.dist : ℝ) ≤
          1 + ε) ∧
    IsTildeO (expectedParallelModifiedQueries Δ paperSampleSize) (fun n ↦ (n : ℝ)) := by
  classical
  refine ⟨fun G _ S ↦ (parallelModifiedAlgo_spec G S).1, ?_, ?_⟩
  · intro ε hε
    filter_upwards [lemma_single_iteration hΔ hε] with n hsing heven _ _
    have hr : ∀ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
        ((parallelModifiedAlgo n Δ (paperSampleSize n) p.2).rounds p.1.graph.dist : ℝ) =
          1 + if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (0 : ℝ) else 1 := by
      intro p
      rw [(parallelModifiedAlgo_spec p.1 p.2).2.1]
      split_ifs <;> norm_num
    simp_rw [hr, mul_add, mul_one, Finset.sum_add_distrib, sum_uniform_toReal]
    have hbad : ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          (if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (0 : ℝ) else 1) =
        1 - ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
      have hite : ∀ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (0 : ℝ) else 1) =
          1 - (if (candidateEdges p.1.graph p.2).card = Δ * n / 2 then (1 : ℝ) else 0) := by
        intro p; split_ifs <;> norm_num
      simp_rw [hite, mul_sub, mul_one, Finset.sum_sub_distrib, sum_uniform_toReal]
      congr 1
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_boole, Set.mem_ofPred_eq]
    rw [hbad]
    linarith [hsing heven]
  · obtain ⟨_, _, htilde⟩ := simpleAlgo_randomRegular_queryComplexity hΔ
    rw [isTildeO_iff] at htilde ⊢
    obtain ⟨k, hbigO⟩ := htilde
    refine ⟨k, ?_⟩
    rw [Asymptotics.isBigO_iff] at hbigO ⊢
    obtain ⟨C, hC⟩ := hbigO
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hCn
    have hnn : 0 ≤ expectedParallelModifiedQueries Δ paperSampleSize n := by
      unfold expectedParallelModifiedQueries
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      · exact le_rfl
    have hnn_s : 0 ≤ expectedRandomRegularQueries Δ paperSampleSize n :=
      expectedRandomRegularQueries_nonneg Δ paperSampleSize n
    have hle : expectedParallelModifiedQueries Δ paperSampleSize n ≤
        expectedRandomRegularQueries Δ paperSampleSize n := by
      by_cases hne : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n
      · have : Nonempty (ConnectedRegularGraph n Δ) := hne.1
        have : Nonempty (Fin n) := ⟨⟨0, hne.2⟩⟩
        simp only [expectedParallelModifiedQueries, hne, and_self, ↓reduceDIte]
        rw [expectedRandomRegularQueries_eq_of_nonempty hne.2]
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [simpleAlgo_countQueries_eq p.1.connected p.2]
        exact_mod_cast (parallelModifiedAlgo_spec p.1 p.2).2.2
      · simp only [expectedParallelModifiedQueries, hne, ↓reduceDIte]
        rw [expectedRandomRegularQueries_eq_zero_of_not hne]
    rw [Real.norm_of_nonneg hnn]
    rw [Real.norm_of_nonneg hnn_s] at hCn
    exact hle.trans hCn

end ParallelModel

end Papers.arxiv_2112_04549
