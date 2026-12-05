module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02683.TwoConnectedBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polychromatic Coloring Bounds for Cliques

Extremal vertex-count function `b^\star` (`minVertsForEdges`), subadditivity of
`b \mapsto b^\star` under edge-transfer steps, total vertex-count lower bounds across nontrivial
edge partitions of a clique `K_k`, and sharper polychromatic coloring bounds
`h_{K_k} = o(n^{1/\alpha - k})` in superpositions of Bernoulli random graphs.

All results are proved under standard Lean axioms.

## Main declarations

- `minVertsForEdges`, `minVertsForEdges_le_iff`, `two_le_minVertsForEdges`,
  `minVertsForEdges_choose_add_one`, `hatEdgeCount_le_of_minVertsForEdges_eq`,
  `classEdgeCount_le_choose_two_classVertCount`, `minVertsForEdges_le_classVertCount`
- `minVertsForEdges_add_sub_one_add_two_le`
- `sum_minVertsForEdges_ge`
- `tendsto_expectedPolyColorings_completeGraph`,
  `isLittleO_expectedPolyColorings_completeGraph`,
  `tendsto_expectedPolyColorings_completeGraph_normal`,
  `isLittleO_expectedPolyColorings_completeGraph_normal`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 1.2
(`Remark \ref{remark-clique_normal}`, `\eqref{2021-06-22+11}`,
`Remark \ref{remark-clique_stable}`, `\eqref{2021-06-23+3}`) and Section 2.2
(`Lemma \ref{obs4}`, `\eqref{2021-03-16+10}`, `Lemma \ref{E-H}`, `\eqref{2021-03-18}`, and
`Lemma \ref{h_complete}`, `\eqref{2021-06-30+11}`, `\eqref{2021-06-30+10}`).
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Extremal Vertex Function `b^\star` (`minVertsForEdges`) -/

section MinVertsForEdges

private lemma le_succ_choose_two (b : ℕ) : b ≤ (b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.choose_succ_succ (b + 1) 1, Nat.choose_one_right]
    omega

/-- Minimal number of vertices `b^\star` required for a simple graph to accommodate at least `b`
edges, normalized by `minVertsForEdges 0 = 0`. -/
def minVertsForEdges (b : ℕ) : ℕ :=
  if b = 0 then 0 else Nat.find (⟨b + 1, le_succ_choose_two b⟩ : ∃ v : ℕ, b ≤ v.choose 2)

@[simp]
theorem minVertsForEdges_zero : minVertsForEdges 0 = 0 := by
  simp [minVertsForEdges]

/-- For `1 ≤ b`, a simple graph on `v` vertices can have `b` edges (`b ≤ v.choose 2`) if and only
if `minVertsForEdges b ≤ v`. -/
theorem minVertsForEdges_le_iff {b v : ℕ} (hb : 1 ≤ b) :
    minVertsForEdges b ≤ v ↔ b ≤ v.choose 2 := by
  have hb0 : b ≠ 0 := Nat.one_le_iff_ne_zero.mp hb
  let hex : ∃ u : ℕ, b ≤ u.choose 2 := ⟨b + 1, le_succ_choose_two b⟩
  have hdef : minVertsForEdges b = Nat.find hex :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hb0
  rw [hdef]
  exact ⟨fun h ↦ (Nat.find_spec hex).trans (Nat.choose_le_choose 2 h),
    fun h ↦ Nat.find_min' hex h⟩

/-- Every `b : ℕ` satisfies `b ≤ (minVertsForEdges b).choose 2`. -/
theorem le_choose_two_minVertsForEdges (b : ℕ) :
    b ≤ (minVertsForEdges b).choose 2 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact (minVertsForEdges_le_iff hb).mp le_rfl

/-- The extremal vertex count `minVertsForEdges` is monotone in the edge count. -/
theorem minVertsForEdges_mono : Monotone minVertsForEdges := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (minVertsForEdges_le_iff ha).mpr (hab.trans (le_choose_two_minVertsForEdges b))

/-- Any nonempty edge set (`1 ≤ b`) requires at least `2` vertices. -/
theorem two_le_minVertsForEdges {b : ℕ} (hb : 1 ≤ b) : 2 ≤ minVertsForEdges b := by
  by_contra hlt
  have hle : minVertsForEdges b ≤ 1 := by omega
  have hb0 : b ≤ (1 : ℕ).choose 2 := (minVertsForEdges_le_iff hb).mp hle
  simp at hb0
  omega

@[simp]
theorem minVertsForEdges_one : minVertsForEdges 1 = 2 :=
  le_antisymm ((minVertsForEdges_le_iff le_rfl).mpr (by decide)) (two_le_minVertsForEdges le_rfl)

/-- For `2 ≤ r`, the threshold edge count `\hat r = (r - 1).choose 2 + 1` requires exactly `r`
vertices. -/
theorem minVertsForEdges_choose_add_one {r : ℕ} (hr : 2 ≤ r) :
    minVertsForEdges ((r - 1).choose 2 + 1) = r := by
  have hb : 1 ≤ (r - 1).choose 2 + 1 := Nat.succ_pos _
  have hr_eq : (r - 1) + 1 = r := by omega
  have hchoose : r.choose 2 = (r - 1).choose 2 + (r - 1) := by
    calc r.choose 2 = ((r - 1) + 1).choose 2 := by rw [hr_eq]
      _ = (r - 1).choose 2 + (r - 1) := by
        rw [Nat.choose_succ_succ (r - 1) 1, Nat.choose_one_right, add_comm]
  apply le_antisymm
  · exact (minVertsForEdges_le_iff hb).mpr (by omega)
  · by_contra hlt
    have hle : minVertsForEdges ((r - 1).choose 2 + 1) ≤ r - 1 := by omega
    have hcontra := (minVertsForEdges_le_iff hb).mp hle
    omega

/-- For `2 ≤ r`, `\hat r = (r - 1).choose 2 + 1` is the minimal integer `b` satisfying
`minVertsForEdges b = r`. -/
theorem hatEdgeCount_le_of_minVertsForEdges_eq {b r : ℕ} (hr : 2 ≤ r)
    (h : minVertsForEdges b = r) :
    (r - 1).choose 2 + 1 ≤ b := by
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp at h; omega
    · exact hb0
  by_contra hlt
  have hle : b ≤ (r - 1).choose 2 := by omega
  have hcontra := (minVertsForEdges_le_iff hb).mpr hle
  omega

/-- Each color class `q` of an edge partition `s` of `H` has at most
`(classVertCount s q).choose 2` edges. -/
theorem classEdgeCount_le_choose_two_classVertCount {n : ℕ}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (s : Setoid H.edgeSet) (q : Quotient s) :
    classEdgeCount s q ≤ (classVertCount s q).choose 2 := by
  classical
  let Vq := {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}
  let G := classGraph s q
  let f : G.edgeSet → {e : H.edgeSet // Quotient.mk s e = q} := fun x ↦
    ⟨⟨Sym2.map Subtype.val x.1, by
      rcases x with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨e', _, he'⟩ := (classGraph_adj s q a b).mp he
      simp [he']⟩, by
      rcases x with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨e', hq', he'⟩ := (classGraph_adj s q a b).mp he
      have hsub : (⟨s(a.1, b.1), he' ▸ e'.2⟩ : H.edgeSet) = e' := Subtype.ext he'
      rwa [← hsub] at hq'⟩
  have hf : Function.Surjective f := fun ⟨⟨e, heH⟩, hq⟩ ↦ by
    induction e using Sym2.ind with | _ a b =>
    let ua : Vq := ⟨a, ⟨s(a, b), heH⟩, hq, Sym2.mem_mk_left a b⟩
    let ub : Vq := ⟨b, ⟨s(a, b), heH⟩, hq, Sym2.mem_mk_right a b⟩
    have hadj : s(ua, ub) ∈ G.edgeSet :=
      G.mem_edgeSet.mpr ((classGraph_adj s q ua ub).mpr ⟨⟨s(a, b), heH⟩, hq, rfl⟩)
    exact ⟨⟨s(ua, ub), hadj⟩, Subtype.ext rfl⟩
  have h1 : classEdgeCount s q ≤ Nat.card G.edgeSet := by
    rw [classEdgeCount_def]
    exact Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card G.edgeSet = #G.edgeFinset := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  have h3 : Fintype.card Vq = classVertCount s q := by
    rw [classVertCount_def, Nat.card_eq_fintype_card]
  exact (h1.trans_eq h2).trans (h3 ▸ G.card_edgeFinset_le_card_choose_two)

/-- In any subgraph `H` of `K_n` and edge partition `s`, the number of vertices incident to class
`q` is at least `minVertsForEdges (classEdgeCount s q)`. -/
theorem minVertsForEdges_le_classVertCount {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    minVertsForEdges (classEdgeCount s q) ≤ classVertCount s q := by
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep q
  have hb1 : 1 ≤ classEdgeCount s q := by
    rw [classEdgeCount_def]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨e₀, he₀⟩⟩, inferInstance⟩
  exact (minVertsForEdges_le_iff hb1).mpr (classEdgeCount_le_choose_two_classVertCount s q)

end MinVertsForEdges

/-! ### 2. Subadditivity and Clique Partition Vertex Bounds -/

section CliquePartitionBounds

private lemma choose_two_add_add_two (u v : ℕ) :
    (u + 2).choose 2 + (v + 2).choose 2 + u * v = (u + v + 2).choose 2 + 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : (v + 1 + 2).choose 2 = (v + 2).choose 2 + (v + 2) := by
      rw [show v + 1 + 2 = (v + 2) + 1 by omega, Nat.choose_succ_succ (v + 2) 1,
        Nat.choose_one_right, add_comm]
    have h2 : (u + (v + 1) + 2).choose 2 = (u + v + 2).choose 2 + (u + v + 2) := by
      rw [show u + (v + 1) + 2 = (u + v + 2) + 1 by omega, Nat.choose_succ_succ (u + v + 2) 1,
        Nat.choose_one_right, add_comm]
    rw [h1, h2, Nat.mul_succ]
    omega

/-- Pairwise extremal vertex inequality: for positive edge counts `1 ≤ s` and `1 ≤ t`,
`(s + t - 1)^\star + 2 ≤ s^\star + t^\star`. -/
theorem minVertsForEdges_add_sub_one_add_two_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    minVertsForEdges (s + t - 1) + 2 ≤ minVertsForEdges s + minVertsForEdges t := by
  let a := minVertsForEdges s
  let b := minVertsForEdges t
  have ha : 2 ≤ a := two_le_minVertsForEdges hs
  have hb : 2 ≤ b := two_le_minVertsForEdges ht
  have hs_le : s ≤ a.choose 2 := (minVertsForEdges_le_iff hs).mp le_rfl
  have ht_le : t ≤ b.choose 2 := (minVertsForEdges_le_iff ht).mp le_rfl
  have ha_eq : (a - 2) + 2 = a := by omega
  have hb_eq : (b - 2) + 2 = b := by omega
  have hid := choose_two_add_add_two (a - 2) (b - 2)
  rw [ha_eq, hb_eq] at hid
  have hst1 : 1 ≤ s + t - 1 := by omega
  have hle : minVertsForEdges (s + t - 1) ≤ (a - 2) + (b - 2) + 2 :=
    (minVertsForEdges_le_iff hst1).mpr (by omega)
  omega

private lemma list_length_le_sum : ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum
  | [], _ => by simp
  | x :: tl, h => by
    have hx : 1 ≤ x := h x List.mem_cons_self
    have htl : tl.length ≤ tl.sum := list_length_le_sum fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma list_sum_minVertsForEdges_ge :
    ∀ (L : List ℕ), L ≠ [] → (∀ x ∈ L, 1 ≤ x) →
      minVertsForEdges (L.sum - (L.length - 1)) + 2 * (L.length - 1) ≤
        (L.map minVertsForEdges).sum
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by simp
  | x :: y :: tl, _, hpos => by
    let rest := y :: tl
    have hrest_ne : rest ≠ [] := List.cons_ne_nil y tl
    have hrest_pos : ∀ z ∈ rest, 1 ≤ z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    have hx : 1 ≤ x := hpos x List.mem_cons_self
    have ih := list_sum_minVertsForEdges_ge rest hrest_ne hrest_pos
    have hlen_le : rest.length ≤ rest.sum := list_length_le_sum hrest_pos
    have hlen_pos : 1 ≤ rest.length := by simp [rest]
    let t := rest.sum - (rest.length - 1)
    have ht : 1 ≤ t := by dsimp only [t]; omega
    have hstep := minVertsForEdges_add_sub_one_add_two_le hx ht
    have harg : x + t - 1 = (x :: rest).sum - ((x :: rest).length - 1) := by
      simp only [List.sum_cons, List.length_cons, t]
      omega
    rw [harg] at hstep
    have h2mul : 2 * ((x :: rest).length - 1) = 2 * (rest.length - 1) + 2 := by
      simp only [List.length_cons]
      omega
    have hmap_step : ((x :: rest).map minVertsForEdges).sum =
        minVertsForEdges x + (rest.map minVertsForEdges).sum := rfl
    change minVertsForEdges ((x :: rest).sum - ((x :: rest).length - 1)) +
        2 * ((x :: rest).length - 1) ≤ ((x :: rest).map minVertsForEdges).sum
    rw [h2mul, hmap_step]
    have ht_def : minVertsForEdges (rest.sum - (rest.length - 1)) = minVertsForEdges t := rfl
    rw [ht_def] at ih
    omega

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

private lemma ncard_edgeSet_completeGraph_fin (k : ℕ) :
    (completeGraph (Fin k)).edgeSet.ncard = k.choose 2 := by
  classical
  rw [completeGraph_eq_top, ← (⊤ : SimpleGraph (Fin k)).coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Total extremal vertex bound across any nontrivial `r`-class edge partition `s` of the clique
`K_k` (`3 ≤ k`, `2 ≤ r`):
`k + r ≤ (k.choose 2 - (r - 1))^\star + 2 (r - 1) ≤ ∑_q b_q^\star`. -/
theorem sum_minVertsForEdges_ge {k : ℕ} (hk : 3 ≤ k)
    (s : Setoid (canonicalCopy (completeGraph (Fin k)) (Fintype.card (Fin k)) le_rfl).edgeSet)
    (hs : s ∈ nontrivialEdgePartitions
      (canonicalCopy (completeGraph (Fin k)) (Fintype.card (Fin k)) le_rfl).edgeSet) :
    k + quotientCard s ≤
        minVertsForEdges (k.choose 2 - (quotientCard s - 1)) + 2 * (quotientCard s - 1) ∧
      minVertsForEdges (k.choose 2 - (quotientCard s - 1)) + 2 * (quotientCard s - 1) ≤
        ∑ q ∈ quotientClasses s, minVertsForEdges (classEdgeCount s q) := by
  classical
  let r := quotientCard s
  have h2r : 2 ≤ r := (mem_nontrivialEdgePartitions_iff s).mp hs
  have hr_card : #(quotientClasses s) = r := by
    rw [quotientClasses_def]
    exact (@Finset.card_univ _ (Fintype.ofFinite (Quotient s))).trans
      (@Nat.card_eq_fintype_card _ (Fintype.ofFinite (Quotient s))).symm
  have hb_pos : ∀ q : Quotient s, 1 ≤ classEdgeCount s q := fun q ↦ by
    obtain ⟨e₀, he₀⟩ := Quotient.exists_rep q
    rw [classEdgeCount_def]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨e₀, he₀⟩⟩, inferInstance⟩
  have hsum_b : ∑ q ∈ quotientClasses s, classEdgeCount s q = k.choose 2 := by
    have h0 := sum_classEdgeCount_eq_ncard (W := Fin k) (F := completeGraph (Fin k)) s
    rwa [ncard_edgeSet_completeGraph_fin] at h0
  have hr_le_choose : r ≤ k.choose 2 := by
    calc r = ∑ _q ∈ quotientClasses s, 1 := by simp [hr_card]
      _ ≤ ∑ q ∈ quotientClasses s, classEdgeCount s q := Finset.sum_le_sum fun q _ ↦ hb_pos q
      _ = k.choose 2 := hsum_b
  let L : List ℕ := (quotientClasses s).toList.map (classEdgeCount s)
  have hL_len : L.length = r := by simp [L, hr_card]
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_pos : ∀ x ∈ L, 1 ≤ x := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact hb_pos q
  have hL_sum : L.sum = k.choose 2 := by
    simpa [L, Finset.sum_toList] using hsum_b
  have hL_map : (L.map minVertsForEdges).sum =
      ∑ q ∈ quotientClasses s, minVertsForEdges (classEdgeCount s q) := by
    simp [L, List.map_map, Function.comp_def]
  have hsecond : minVertsForEdges (k.choose 2 - (r - 1)) + 2 * (r - 1) ≤
      ∑ q ∈ quotientClasses s, minVertsForEdges (classEdgeCount s q) := by
    have h := list_sum_minVertsForEdges_ge L hL_ne hL_pos
    rwa [hL_sum, hL_len, hL_map] at h
  refine ⟨?_, hsecond⟩
  change k + r ≤ minVertsForEdges (k.choose 2 - (r - 1)) + 2 * (r - 1)
  by_cases hrk : k ≤ r
  · have harg_pos : 1 ≤ k.choose 2 - (r - 1) := by omega
    have h2 : 2 ≤ minVertsForEdges (k.choose 2 - (r - 1)) := two_le_minVertsForEdges harg_pos
    omega
  · have hr_le : r ≤ k - 1 := by omega
    have hk_eq : (k - 1) + 1 = k := by omega
    have hchoose_k : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
      calc k.choose 2 = ((k - 1) + 1).choose 2 := by rw [hk_eq]
        _ = (k - 1).choose 2 + (k - 1) := by
          rw [Nat.choose_succ_succ (k - 1) 1, Nat.choose_one_right, add_comm]
    have hge_hat : (k - 1).choose 2 + 1 ≤ k.choose 2 - (r - 1) := by omega
    have hk_min : k ≤ minVertsForEdges (k.choose 2 - (r - 1)) := by
      calc k = minVertsForEdges ((k - 1).choose 2 + 1) :=
            (minVertsForEdges_choose_add_one (by omega)).symm
        _ ≤ minVertsForEdges (k.choose 2 - (r - 1)) := minVertsForEdges_mono hge_hat
    omega

end CliquePartitionBounds

/-! ### 3. Polychromatic Expectation Decay for Cliques -/

section CliquePolyBounds

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∑ i ∈ S, f i j) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_finset_prod_zero {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∏ i ∈ S, f i j) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    by_cases hS' : S.Nonempty
    · have h2 := ih hS' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.prod_insert ha] using h1.mul h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      simpa using h1

private lemma integrable_clique_edge_moment {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) *
              (2 / (α * (k : ℝ) * ((k : ℝ) - 1)))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀)
    {b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k.choose 2)
    (hs_nn : 0 ≤ (minVertsForEdges b : ℝ) - (b : ℝ) / (α * (k.choose 2 : ℝ))) :
    Integrable (fun ω₀ ↦
      (X ω₀ : ℝ) ^ ((minVertsForEdges b : ℝ) - (b : ℝ) / (α * (k.choose 2 : ℝ))) *
        (Q ω₀ : ℝ) ^ b) P₀ := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  let r := minVertsForEdges b
  have hr2 : 2 ≤ r := two_le_minVertsForEdges hb1
  have hrk : r ≤ k := (minVertsForEdges_le_iff hb1).mpr hbk
  let rHat := (r - 1).choose 2 + 1
  have hrHat_le : rHat ≤ b := hatEdgeCount_le_of_minVertsForEdges_eq hr2 rfl
  have h2choose : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat := two_mul_choose_two k
    have hcast : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hk_choose_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by
    have h3 : 3 ≤ k.choose 2 := by
      have := Nat.choose_le_choose 2 hk
      simpa using this
    exact Nat.cast_pos.mpr (by omega)
  have hcoeff : 2 / (α * (k : ℝ) * ((k : ℝ) - 1)) = 1 / (α * (k.choose 2 : ℝ)) := by
    rw [mul_assoc, ← h2choose]
    field_simp [hα.ne', hk_choose_pos.ne']
  let p : ℝ := (r : ℝ) - (b : ℝ) / (α * (k.choose 2 : ℝ))
  let pHat : ℝ := (r : ℝ) - (rHat : ℝ) / (α * (k.choose 2 : ℝ))
  have hMom_r : Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ pHat * (Q ω₀ : ℝ) ^ rHat) P₀ := by
    have h0 := hMom r (Finset.mem_Icc.mpr ⟨hr2, hrk⟩)
    refine h0.congr (ae_of_all _ fun ω₀ ↦ ?_)
    dsimp only [pHat, rHat]
    rw [hcoeff, mul_one_div]
  have hp_le : p ≤ pHat := by
    dsimp only [p, pHat]
    have hdiv : (rHat : ℝ) / (α * (k.choose 2 : ℝ)) ≤ (b : ℝ) / (α * (k.choose 2 : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hrHat_le) (mul_pos hα hk_choose_pos).le
    linarith
  have hmeas : Measurable (fun ω₀ ↦ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ b) :=
    (((measurable_of_countable _).comp hX).pow_const p).mul ((hQ.subtype_coe).pow_const b)
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hMom_r) hmeas.aestronglyMeasurable
    (ae_of_all _ fun ω₀ ↦ ?_)
  change ‖(X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ b‖ ≤ 1 + (X ω₀ : ℝ) ^ pHat * (Q ω₀ : ℝ) ^ rHat
  have hnn : 0 ≤ (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ b :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _)
  rw [Real.norm_of_nonneg hnn]
  have hhat_nn : 0 ≤ (X ω₀ : ℝ) ^ pHat * (Q ω₀ : ℝ) ^ rHat :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _)
  rcases Nat.eq_zero_or_pos (X ω₀) with hx0 | hx_pos
  · rw [hx0, Nat.cast_zero]
    have h0p : (0 : ℝ) ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hs_nn with hp0 | hp_pos
      · rw [show p = 0 from hp0.symm, Real.rpow_zero]
      · rw [Real.zero_rpow hp_pos.ne']; exact zero_le_one
    have hqb : (Q ω₀ : ℝ) ^ b ≤ 1 := pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2
    have hle1 : (0 : ℝ) ^ p * (Q ω₀ : ℝ) ^ b ≤ 1 :=
      (mul_le_of_le_one_right (Real.rpow_nonneg le_rfl _) hqb).trans h0p
    have h0hat : 0 ≤ (0 : ℝ) ^ pHat * (Q ω₀ : ℝ) ^ rHat :=
      mul_nonneg (Real.rpow_nonneg le_rfl _) (pow_nonneg (Q ω₀).2.1 _)
    linarith
  · have hx1 : (1 : ℝ) ≤ (X ω₀ : ℝ) := Nat.one_le_cast.mpr hx_pos
    have hrpow : (X ω₀ : ℝ) ^ p ≤ (X ω₀ : ℝ) ^ pHat :=
      Real.rpow_le_rpow_of_exponent_le hx1 hp_le
    have hqpow : (Q ω₀ : ℝ) ^ b ≤ (Q ω₀ : ℝ) ^ rHat :=
      pow_le_pow_of_le_one (Q ω₀).2.1 (Q ω₀).2.2 hrHat_le
    have hmul : (X ω₀ : ℝ) ^ p * (Q ω₀ : ℝ) ^ b ≤ (X ω₀ : ℝ) ^ pHat * (Q ω₀ : ℝ) ^ rHat :=
      mul_le_mul hrpow hqpow (pow_nonneg (Q ω₀).2.1 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith

private lemma tendsto_cliquePartitionTerm_zero {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {C : ℝ} (hC : 0 < C) (hm_le : ∀ᶠ j in atTop, (m j : ℝ) ≤ C * (n j : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) *
              (2 / (α * (k : ℝ) * ((k : ℝ) - 1)))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀)
    (s : Setoid (canonicalCopy (completeGraph (Fin k)) (Fintype.card (Fin k)) le_rfl).edgeSet)
    (hs : s ∈ nontrivialEdgePartitions
      (canonicalCopy (completeGraph (Fin k)) (Fintype.card (Fin k)) le_rfl).edgeSet) :
    Tendsto (fun j : ℕ ↦
      (n j : ℝ) ^ ((k : ℝ) - 1 / α) *
        ((m j).descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            ((n j).descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q)) ∂P₀)
      atTop (𝓝 0) := by
  classical
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hk_choose_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by
    have h3 : 3 ≤ k.choose 2 := by
      have := Nat.choose_le_choose 2 hk
      simpa using this
    exact Nat.cast_pos.mpr (by omega)
  let r : ℕ := quotientCard s
  let v : Quotient s → ℕ := fun q ↦ classVertCount s q
  let b : Quotient s → ℕ := fun q ↦ classEdgeCount s q
  let bStar : Quotient s → ℕ := fun q ↦ minVertsForEdges (b q)
  have h2r : 2 ≤ r := (mem_nontrivialEdgePartitions_iff s).mp hs
  have hr_card : #(quotientClasses s) = r := by
    rw [quotientClasses_def]
    exact (@Finset.card_univ _ (Fintype.ofFinite (Quotient s))).trans
      (@Nat.card_eq_fintype_card _ (Fintype.ofFinite (Quotient s))).symm
  have hq_ne : (quotientClasses s).Nonempty := by
    rw [← Finset.card_pos, hr_card]; omega
  have hsum_b : ∑ q ∈ quotientClasses s, b q = k.choose 2 := by
    have h0 := sum_classEdgeCount_eq_ncard (W := Fin k) (F := completeGraph (Fin k)) s
    rwa [ncard_edgeSet_completeGraph_fin] at h0
  have hsum_bStar : k + r ≤ ∑ q ∈ quotientClasses s, bStar q := by
    have h := sum_minVertsForEdges_ge hk s hs
    exact h.1.trans h.2
  let g : Quotient s → ℕ → ℝ := fun q j ↦
    (∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q) ∂P₀) /
      (n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ)))
  have hfactor_le : ∀ q ∈ quotientClasses s, ∀ N : ℕ, k ≤ N →
      (N.descFactorial (v q) : ℝ)⁻¹ *
          (∫ ω₀, (((min (X ω₀) N).descFactorial (v q) : ℝ) * (Q ω₀ : ℝ) ^ (b q)) ∂P₀) ≤
        ((N : ℝ) ^ (bStar q))⁻¹ *
          ∫ ω₀, ((min (X ω₀) N : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q) ∂P₀ := by
    intro q _ N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_le_k : v q ≤ k := by
      simpa [v] using classVertCount_le_card (W := Fin k) (F := completeGraph (Fin k)) s q
    have hv_le_N : v q ≤ N := hv_le_k.trans hN
    have hbStar_le_v : bStar q ≤ v q := minVertsForEdges_le_classVertCount s q
    have hmeas_min : Measurable (fun ω₀ ↦ ((min (X ω₀) N : ℕ) : ℝ)) :=
      (measurable_of_countable _).comp (hX.min measurable_const)
    have hmeas_desc : Measurable (fun ω₀ ↦ (((min (X ω₀) N).descFactorial (v q) : ℝ))) :=
      (measurable_of_countable (fun x : ℕ ↦ (x.descFactorial (v q) : ℝ))).comp
        (hX.min measurable_const)
    have hint_lhs : Integrable (fun ω₀ ↦
        (((min (X ω₀) N).descFactorial (v q) : ℝ) * (Q ω₀ : ℝ) ^ (b q))) P₀ :=
      Integrable.of_bound
        (hmeas_desc.mul ((hQ.subtype_coe).pow_const (b q))).aestronglyMeasurable
        ((N.descFactorial (v q) : ℝ))
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))]
          exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans (by
              exact_mod_cast Nat.descFactorial_le (v q) (Nat.min_le_right (X ω₀) N)))
    have hint_rhs : Integrable (fun ω₀ ↦
        ((min (X ω₀) N : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q)) P₀ :=
      Integrable.of_bound
        ((hmeas_min.pow_const (bStar q : ℝ)).mul
          ((hQ.subtype_coe).pow_const (b q))).aestronglyMeasurable
        ((N : ℝ) ^ (bStar q : ℝ))
        (ae_of_all _ fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (Q ω₀).2.1 _))]
          exact (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.cast_nonneg _)))
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hint_lhs.const_mul _) (hint_rhs.const_mul _) fun ω₀ ↦ ?_
    have hratio := descFactorial_div_descFactorial_le_rpow_div
      (Nat.min_le_right (X ω₀) N) hv_le_N
    have hy_le : (((min (X ω₀) N : ℕ) : ℝ) / (N : ℝ)) ^ (v q) ≤
        (((min (X ω₀) N : ℕ) : ℝ) / (N : ℝ)) ^ (bStar q) :=
      pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.min_le_right _ _))) hbStar_le_v
    have hpow_step : ((min (X ω₀) N : ℕ) : ℝ) ^ (v q) / (N : ℝ) ^ (v q) ≤
        ((N : ℝ) ^ (bStar q))⁻¹ * ((min (X ω₀) N : ℕ) : ℝ) ^ (bStar q : ℝ) := by
      rw [← div_pow]
      refine hy_le.trans_eq ?_
      rw [div_pow, Real.rpow_natCast, div_eq_inv_mul]
    calc (N.descFactorial (v q) : ℝ)⁻¹ *
            (((min (X ω₀) N).descFactorial (v q) : ℝ) * (Q ω₀ : ℝ) ^ (b q))
        = (((min (X ω₀) N).descFactorial (v q) : ℝ) / (N.descFactorial (v q) : ℝ)) *
            (Q ω₀ : ℝ) ^ (b q) := by ring
      _ ≤ (((N : ℝ) ^ (bStar q))⁻¹ * ((min (X ω₀) N : ℕ) : ℝ) ^ (bStar q : ℝ)) *
            (Q ω₀ : ℝ) ^ (b q) :=
          mul_le_mul_of_nonneg_right (hratio.trans hpow_step) (pow_nonneg (Q ω₀).2.1 _)
      _ = ((N : ℝ) ^ (bStar q))⁻¹ *
            (((min (X ω₀) N : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q)) := by ring
  have hdom : ∀ᶠ j in atTop,
      ‖(n j : ℝ) ^ ((k : ℝ) - 1 / α) *
        ((m j).descFactorial r : ℝ) *
          ∏ q ∈ quotientClasses s,
            ((n j).descFactorial (v q) : ℝ)⁻¹ *
              ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (v q) : ℝ) *
                (Q ω₀ : ℝ) ^ (b q)) ∂P₀‖ ≤
        C ^ r * ∏ q ∈ quotientClasses s, g q j := by
    filter_upwards [hn.eventually_ge_atTop k, hm_le] with j hnj hmj
    have hnj_pos : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnj_ge1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast (by omega : 1 ≤ n j)
    have hprod_nn : 0 ≤ ∏ q ∈ quotientClasses s,
        ((n j).descFactorial (v q) : ℝ)⁻¹ *
          ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (v q) : ℝ) *
            (Q ω₀ : ℝ) ^ (b q)) ∂P₀ :=
      Finset.prod_nonneg fun q _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (integral_nonneg fun ω₀ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hnj_pos.le _) (Nat.cast_nonneg _)) hprod_nn)]
    have hm_bound : ((m j).descFactorial r : ℝ) ≤ C ^ r * (n j : ℝ) ^ r := by
      have h1 : ((m j).descFactorial r : ℝ) ≤ (m j : ℝ) ^ r := by
        exact_mod_cast Nat.descFactorial_le_pow (m j) r
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hmj r).trans_eq (mul_pow C _ r))
    have hprod_le : (∏ q ∈ quotientClasses s,
          ((n j).descFactorial (v q) : ℝ)⁻¹ *
            ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (v q) : ℝ) *
              (Q ω₀ : ℝ) ^ (b q)) ∂P₀) ≤
        (∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) *
          ∏ q ∈ quotientClasses s,
            ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q) ∂P₀ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro q _
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (integral_nonneg fun ω₀ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q ω₀).2.1 _))
      · intro q hq
        exact hfactor_le q hq (n j) hnj
    have hsum_b_real : (∑ q ∈ quotientClasses s, (b q : ℝ)) / (α * (k.choose 2 : ℝ)) =
        1 / α := by
      have hcast : ∑ q ∈ quotientClasses s, (b q : ℝ) = (k.choose 2 : ℝ) := by
        exact_mod_cast hsum_b
      rw [hcast]
      field_simp [hα.ne', hk_choose_pos.ne']
    have hpow_collect : (n j : ℝ) ^ ((k : ℝ) - 1 / α) * (n j : ℝ) ^ r *
          (∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) ≤
        ∏ q ∈ quotientClasses s,
          ((n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹ := by
      have hprod_inv : (∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) =
          (n j : ℝ) ^ (- ((∑ q ∈ quotientClasses s, bStar q : ℕ) : ℝ)) := by
        have h1 : (∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) =
            (∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q : ℝ))⁻¹) :=
          Finset.prod_congr rfl fun q _ ↦ by rw [Real.rpow_natCast]
        rw [h1, Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos hnj_pos, ← Nat.cast_sum,
          ← Real.rpow_neg hnj_pos.le]
      have hrhs_eq : (∏ q ∈ quotientClasses s,
            ((n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹) =
          (n j : ℝ) ^ (-(1 / α)) := by
        have h1 : (∏ q ∈ quotientClasses s,
              ((n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹) =
            ((n j : ℝ) ^ (∑ q ∈ quotientClasses s, (b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹ := by
          rw [Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos hnj_pos]
        rw [h1, ← Finset.sum_div, hsum_b_real, ← Real.rpow_neg hnj_pos.le]
      rw [hprod_inv, hrhs_eq, ← Real.rpow_natCast (n j : ℝ) r, ← Real.rpow_add hnj_pos,
        ← Real.rpow_add hnj_pos]
      refine Real.rpow_le_rpow_of_exponent_le hnj_ge1 ?_
      have hkr_le : (k : ℝ) + (r : ℝ) ≤ ((∑ q ∈ quotientClasses s, bStar q : ℕ) : ℝ) := by
        exact_mod_cast hsum_bStar
      linarith
    have hint_prod_nn : 0 ≤ ∏ q ∈ quotientClasses s,
        ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q) ∂P₀ :=
      Finset.prod_nonneg fun q _ ↦ integral_nonneg fun ω₀ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _)
    have hg_eq : (∏ q ∈ quotientClasses s,
          ((n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹) *
        (∏ q ∈ quotientClasses s,
          ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) * (Q ω₀ : ℝ) ^ (b q) ∂P₀) =
        ∏ q ∈ quotientClasses s, g q j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      exact (div_eq_inv_mul _ _).symm
    calc (n j : ℝ) ^ ((k : ℝ) - 1 / α) * ((m j).descFactorial r : ℝ) *
            ∏ q ∈ quotientClasses s,
              ((n j).descFactorial (v q) : ℝ)⁻¹ *
                ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (v q) : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q)) ∂P₀
        ≤ (n j : ℝ) ^ ((k : ℝ) - 1 / α) * (C ^ r * (n j : ℝ) ^ r) *
            ((∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) *
              ∏ q ∈ quotientClasses s,
                ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q) ∂P₀) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hm_bound (Real.rpow_nonneg hnj_pos.le _))
            hprod_le hprod_nn
            (mul_nonneg (Real.rpow_nonneg hnj_pos.le _)
              (mul_nonneg (pow_nonneg hC.le r) (pow_nonneg hnj_pos.le r)))
      _ = C ^ r *
            (((n j : ℝ) ^ ((k : ℝ) - 1 / α) * (n j : ℝ) ^ r *
                ∏ q ∈ quotientClasses s, ((n j : ℝ) ^ (bStar q))⁻¹) *
              ∏ q ∈ quotientClasses s,
                ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q) ∂P₀) := by ring
      _ ≤ C ^ r *
            ((∏ q ∈ quotientClasses s,
                ((n j : ℝ) ^ ((b q : ℝ) / (α * (k.choose 2 : ℝ))))⁻¹) *
              ∏ q ∈ quotientClasses s,
                ∫ ω₀, ((min (X ω₀) (n j) : ℕ) : ℝ) ^ (bStar q : ℝ) *
                  (Q ω₀ : ℝ) ^ (b q) ∂P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_collect hint_prod_nn)
            (pow_nonneg hC.le r)
      _ = C ^ r * ∏ q ∈ quotientClasses s, g q j := by rw [hg_eq]
  have hg_tendsto : ∀ q ∈ quotientClasses s, Tendsto (g q) atTop (𝓝 0) := by
    intro q hq
    have hb1 : 1 ≤ b q := by
      obtain ⟨e₀, he₀⟩ := Quotient.exists_rep q
      rw [show b q = classEdgeCount s q from rfl, classEdgeCount_def]
      exact Nat.card_pos_iff.mpr ⟨⟨⟨e₀, he₀⟩⟩, inferInstance⟩
    have hbk : b q ≤ k.choose 2 := by
      rw [← hsum_b]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq
    let τ : ℝ := (b q : ℝ) / (α * (k.choose 2 : ℝ))
    let sExp : ℝ := (bStar q : ℝ) - τ
    have hτ_pos : 0 < τ :=
      div_pos (Nat.cast_pos.mpr hb1) (mul_pos hα hk_choose_pos)
    have hsτ_eq : sExp + τ = (bStar q : ℝ) := sub_add_cancel _ _
    have hsτ_nn : 0 ≤ sExp + τ := by rw [hsτ_eq]; exact Nat.cast_nonneg _
    have hlim := tendsto_integral_min_rpow_mul_div_rpow_zero_nat P₀ hXQ (b q) hτ_pos hsτ_nn
      (fun hs_nn ↦ integrable_clique_edge_moment hk P₀ hXQ hα hMom hb1 hbk hs_nn)
    rw [hsτ_eq] at hlim
    exact hlim.comp hn
  have hprod_tendsto : Tendsto (fun j ↦ ∏ q ∈ quotientClasses s, g q j) atTop (𝓝 0) :=
    tendsto_finset_prod_zero (quotientClasses s) hq_ne hg_tendsto
  have hCr_tendsto : Tendsto (fun j ↦ C ^ r * ∏ q ∈ quotientClasses s, g q j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hprod_tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr_tendsto
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom)

/-- Polychromatic coloring bound for cliques (convergence form): for `3 ≤ k`, `m_j = O(n_j)`,
`n_j → ∞`, `0 < α`, and finite threshold mixed moments
`E[X^{r - \hat r · 2 / (α k (k - 1))} Q^{\hat r}] < ∞` (`2 ≤ r ≤ k`,
`\hat r = (r - 1).choose 2 + 1`), one has `n_j^{k - 1/α} h_{K_k}(n_j, m_j) → 0`. -/
theorem tendsto_expectedPolyColorings_completeGraph {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun j ↦ (m j : ℝ)) =O[atTop] fun j ↦ (n j : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) *
              (2 / (α * (k : ℝ) * ((k : ℝ) - 1)))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀) :
    Tendsto (fun j ↦
      (n j : ℝ) ^ ((k : ℝ) - 1 / α) *
        expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀)
      atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hmn
  let C : ℝ := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hm_le : ∀ᶠ j in atTop, (m j : ℝ) ≤ C * (n j : ℝ) := by
    filter_upwards [hc] with j hj
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (Nat.cast_nonneg _))
  let H₀ := canonicalCopy (completeGraph (Fin k)) (Fintype.card (Fin k)) le_rfl
  have hsum_tendsto :
      Tendsto (fun j : ℕ ↦
        ∑ s ∈ nontrivialEdgePartitions H₀.edgeSet,
          (n j : ℝ) ^ ((k : ℝ) - 1 / α) *
            ((m j).descFactorial (quotientCard s) : ℝ) *
              ∏ q ∈ quotientClasses s,
                ((n j).descFactorial (classVertCount s q) : ℝ)⁻¹ *
                  ∫ ω₀, (((min (X ω₀) (n j)).descFactorial (classVertCount s q) : ℝ) *
                    (Q ω₀ : ℝ) ^ (classEdgeCount s q)) ∂P₀)
        atTop (𝓝 0) :=
    tendsto_finset_sum_zero (nontrivialEdgePartitions H₀.edgeSet) fun s hs ↦
      tendsto_cliquePartitionTerm_zero hk P₀ hXQ hn hC hm_le hα hMom s hs
  refine hsum_tendsto.congr' ?_
  filter_upwards [hn.eventually_ge_atTop k] with j hnj
  have hcard_le : Fintype.card (Fin k) ≤ n j := (Fintype.card_fin k).le.trans hnj
  rw [expectedPolyColorings_eq_sum_canonicalCopy P₀ (completeGraph (Fin k)) hXQ hcard_le (m j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Polychromatic coloring bound for cliques (Landau `=o` form):
`h_{K_k}(n_j, m_j) = o(n_j^{1/α - k})`. -/
theorem isLittleO_expectedPolyColorings_completeGraph {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun j ↦ (m j : ℝ)) =O[atTop] fun j ↦ (n j : ℝ))
    {α : ℝ} (hα : 0 < α)
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) *
              (2 / (α * (k : ℝ) * ((k : ℝ) - 1)))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀) :
    (fun j ↦ expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀) =o[atTop]
      fun j ↦ (n j : ℝ) ^ (1 / α - (k : ℝ)) := by
  have htend := tendsto_expectedPolyColorings_completeGraph hk P₀ hXQ hn hmn hα hMom
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with j hnj h0
    exact False.elim ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnj) _).ne' h0)
  · refine htend.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hnj
    have hnj_pos : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Real.rpow_neg hnj_pos.le, neg_sub]

/-- Normal-regime specialization (`α = 2`) of `tendsto_expectedPolyColorings_completeGraph`: under
`E[X^{r - \hat r / (k (k - 1))} Q^{\hat r}] < ∞` for `2 ≤ r ≤ k`, one has
`n_j^{k - 1/2} h_{K_k}(n_j, m_j) → 0`. -/
theorem tendsto_expectedPolyColorings_completeGraph_normal {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun j ↦ (m j : ℝ)) =O[atTop] fun j ↦ (n j : ℝ))
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀) :
    Tendsto (fun j ↦
      (n j : ℝ) ^ ((k : ℝ) - (1 : ℝ) / 2) *
        expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀)
      atTop (𝓝 0) := by
  have h2 : 2 / ((2 : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [mul_assoc (2 : ℝ), div_mul_eq_div_div, div_self two_ne_zero]
  refine tendsto_expectedPolyColorings_completeGraph hk P₀ hXQ hn hmn two_pos fun r hr ↦ ?_
  refine (hMom r hr).congr (ae_of_all _ fun ω₀ ↦ ?_)
  rw [h2, mul_one_div]

/-- Normal-regime specialization (`α = 2`) of `isLittleO_expectedPolyColorings_completeGraph`:
under `E[X^{r - \hat r / (k (k - 1))} Q^{\hat r}] < ∞` for `2 ≤ r ≤ k`, one has
`h_{K_k}(n_j, m_j) = o(n_j^{1/2 - k})`. -/
theorem isLittleO_expectedPolyColorings_completeGraph_normal {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun j ↦ (m j : ℝ)) =O[atTop] fun j ↦ (n j : ℝ))
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀) :
    (fun j ↦ expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀) =o[atTop]
      fun j ↦ (n j : ℝ) ^ ((1 : ℝ) / 2 - (k : ℝ)) := by
  have h2 : 2 / ((2 : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [mul_assoc (2 : ℝ), div_mul_eq_div_div, div_self two_ne_zero]
  refine isLittleO_expectedPolyColorings_completeGraph hk P₀ hXQ hn hmn two_pos fun r hr ↦ ?_
  refine (hMom r hr).congr (ae_of_all _ fun ω₀ ↦ ?_)
  rw [h2, mul_one_div]

end CliquePolyBounds

end Papers.arxiv_2107_02683
