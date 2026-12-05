module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07705.Defs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Extremal Unicyclic Graphs $C_n$ and $U_n^3$

Unicyclicity, explicit sorted degree sequences, index evaluations, and graph-isomorphism
characterizations by sorted degree sequence (under standard Lean axioms) for the cycle graph $C_n$
(`SimpleGraph.cycleGraph n`) and the unicyclic star $U_n^3$
(`Papers.arxiv_2103_07705.unicyclicStar n`).

## Main declarations

* `Papers.arxiv_2103_07705.cycleGraph_isUnicyclic`,
  `Papers.arxiv_2103_07705.sortedDegSeq_cycleGraph`,
  `Papers.arxiv_2103_07705.addVertexIndex_cycleGraph`,
  `Papers.arxiv_2103_07705.mulVertexIndex_cycleGraph`,
  `Papers.arxiv_2103_07705.iso_cycleGraph_iff_sortedDegSeq_eq`
* `Papers.arxiv_2103_07705.unicyclicStar`,
  `Papers.arxiv_2103_07705.unicyclicStar_def`,
  `Papers.arxiv_2103_07705.card_unicyclicStar`,
  `Papers.arxiv_2103_07705.unicyclicStar_isUnicyclic`,
  `Papers.arxiv_2103_07705.addVertexIndex_unicyclicStar`,
  `Papers.arxiv_2103_07705.mulVertexIndex_unicyclicStar`,
  `Papers.arxiv_2103_07705.sortedDegSeq_unicyclicStar`,
  `Papers.arxiv_2103_07705.iso_unicyclicStar_iff_sortedDegSeq_eq`,
  `Papers.arxiv_2103_07705.iso_unicyclicStar_iff_sortedDegSeq_eq_card`

## Source correspondence

Corresponds to the extremal graph families $C_n$ and $U_n^3$ in Section 3 of
Martínez-Pérez and Rodríguez (`arXiv:2103.07705v1`, lines 491–492).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

private lemma congr_degree_ext {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : u = v) : G.degree u = G.degree v := by
  subst h; rfl

/-- For `n ≥ 3`, `SimpleGraph.cycleGraph n` is unicyclic. -/
theorem cycleGraph_isUnicyclic {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, ?_⟩
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Fintype.card_fin]
  omega

/-- For `n ≥ 3`, `sortedDegSeq (SimpleGraph.cycleGraph n)` is identically `2`. -/
theorem sortedDegSeq_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    sortedDegSeq (SimpleGraph.cycleGraph n) = fun _ ↦ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [sortedDegSeq_def]
  have hfun : (fun i : Fin (Fintype.card (Fin (m + 3))) ↦
      ((SimpleGraph.cycleGraph (m + 3)).degree ((Fintype.equivFin (Fin (m + 3))).symm i) : ℝ)) =
      fun _ ↦ (2 : ℝ) := by
    ext i
    simp [SimpleGraph.cycleGraph_degree_three_le]
  rw [hfun]
  exact TauCeti.decSort_eq_self_of_antitone antitone_const

/-- Evaluation of `addVertexIndex` on `SimpleGraph.cycleGraph n` for `n ≥ 3`. -/
theorem addVertexIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) :
    addVertexIndex (SimpleGraph.cycleGraph n) f = (n : ℝ) * f 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [addVertexIndex_eq_sum]
  have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le
  simp [hdeg]

/-- Evaluation of `mulVertexIndex` on `SimpleGraph.cycleGraph n` for `n ≥ 3`. -/
theorem mulVertexIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) :
    mulVertexIndex (SimpleGraph.cycleGraph n) f = f 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [mulVertexIndex_def]
  have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le
  simp [hdeg]

/-- A unicyclic graph is isomorphic to `SimpleGraph.cycleGraph n` iff its sorted degree sequence
is identically `2`. -/
theorem iso_cycleGraph_iff_sortedDegSeq_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) ↔ sortedDegSeq G = fun _ ↦ 2 := by
  constructor
  · rintro ⟨e⟩
    rw [Iso.sortedDegSeq_eq e, sortedDegSeq_cycleGraph (IsUnicyclic.three_le_card hG)]
    rfl
  · intro hseq
    let x : Fin (Fintype.card V) → ℝ :=
      fun i ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ)
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
    have hdeg : ∀ v : V, 2 ≤ G.degree v := by
      intro v
      let i := σ.symm (Fintype.equivFin V v)
      have hi : sortedDegSeq G i = 2 := congrFun hseq i
      rw [sortedDegSeq_def] at hi
      change TauCeti.decSort x i = 2 at hi
      rw [hσ] at hi
      dsimp only [x, i, Function.comp_apply] at hi
      rw [Equiv.apply_symm_apply] at hi
      rw [congr_degree_ext G (Equiv.symm_apply_apply (Fintype.equivFin V) v)] at hi
      have hv_nat : G.degree v = 2 := by exact_mod_cast hi
      omega
    have hedges : G.edgeSet.ncard ≤ Fintype.card V := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hG.2]
    exact
      (SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_two_le_degree_of_ncard_edgeSet_le
        hG.1 hdeg hedges).2

/-- The extremal unicyclic graph `U_n^3`, obtained from `cycleGraph 3` by attaching `n - 3`
pendant vertices to vertex `0`. -/
def unicyclicStar (n : ℕ) :
    SimpleGraph (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) :=
  (SimpleGraph.cycleGraph 3).attachPendants (fun w ↦ if w = 0 then n - 3 else 0)

/-- Definitional unfolding of `unicyclicStar`. -/
theorem unicyclicStar_def (n : ℕ) :
    unicyclicStar n =
      (SimpleGraph.cycleGraph 3).attachPendants (fun w ↦ if w = 0 then n - 3 else 0) :=
  rfl

/-- Decidable adjacency on `unicyclicStar n`. -/
instance instDecidableRelUnicyclicStar (n : ℕ) : DecidableRel (unicyclicStar n).Adj :=
  inferInstanceAs
    (DecidableRel ((SimpleGraph.cycleGraph 3).attachPendants
      (fun w ↦ if w = 0 then n - 3 else 0)).Adj)

/-- For `n ≥ 3`, `unicyclicStar n` has `n` vertices. -/
theorem card_unicyclicStar {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) = n := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Fintype.card_fin, add_zero]
  omega

/-- `unicyclicStar n` is unicyclic for every `n : ℕ`. -/
theorem unicyclicStar_isUnicyclic {n : ℕ} : (unicyclicStar n).IsUnicyclic := by
  change
    ((SimpleGraph.cycleGraph 3).attachPendants
      (fun w ↦ if w = 0 then n - 3 else 0)).IsUnicyclic
  rw [SimpleGraph.isUnicyclic_attachPendants_iff]
  exact cycleGraph_isUnicyclic (by decide)

private lemma unicyclicStar_adj_inl_inl (n : ℕ) (u v : Fin 3) :
    (unicyclicStar n).Adj (Sum.inl u) (Sum.inl v) ↔ (SimpleGraph.cycleGraph 3).Adj u v :=
  Iff.rfl

private lemma unicyclicStar_adj_inl_inr (n : ℕ) (u : Fin 3)
    (p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) :
    (unicyclicStar n).Adj (Sum.inl u) (Sum.inr p) ↔ u = p.1 :=
  Iff.rfl

private lemma unicyclicStar_adj_inr_inl (n : ℕ)
    (p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) (u : Fin 3) :
    (unicyclicStar n).Adj (Sum.inr p) (Sum.inl u) ↔ u = p.1 :=
  Iff.rfl

private lemma unicyclicStar_adj_inr_inr (n : ℕ)
    (p q : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) :
    ¬(unicyclicStar n).Adj (Sum.inr p) (Sum.inr q) :=
  id

private def unicyclicStarEquivFin (n : ℕ) (hn : 3 ≤ n) :
    (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) ≃ Fin n where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr ⟨w, j⟩ =>
      if hw : w = 0 then
        ⟨3 + j.val, by
          subst hw
          have hj : j.val < (if (0 : Fin 3) = 0 then n - 3 else 0) := j.isLt
          simp only [↓reduceIte] at hj
          omega⟩
      else Fin.elim0 (cast (by simp [hw]) j)
  invFun i :=
    if h0 : i.val = 0 then Sum.inl 0
    else if h1 : i.val = 1 then Sum.inl 1
    else if h2 : i.val = 2 then Sum.inl 2
    else Sum.inr ⟨0, ⟨i.val - 3, by simp only [↓reduceIte]; omega⟩⟩
  left_inv := by
    rintro (k | ⟨w, j⟩)
    · fin_cases k <;> simp
    · by_cases hw : w = 0
      · subst hw
        dsimp only
        rw [dite_eq_left rfl]
        have h1 : 3 + j.val ≠ 0 := by omega
        have h2 : 3 + j.val ≠ 1 := by omega
        have h3 : 3 + j.val ≠ 2 := by omega
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        congr 1
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only
        omega
      · exact Fin.elim0 (cast (by simp [hw]) j)
  right_inv i := by
    dsimp only
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      exact Fin.ext h0.symm
    · by_cases h1 : i.val = 1
      · rw [dite_eq_right h0, dite_eq_left h1]
        exact Fin.ext h1.symm
      · by_cases h2 : i.val = 2
        · rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
          exact Fin.ext h2.symm
        · rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
          dsimp only
          rw [dite_eq_left rfl]
          exact Fin.ext (by dsimp only; omega)

private lemma unicyclicStarEquivFin_inl {n : ℕ} (hn : 3 ≤ n) (k : Fin 3) :
    unicyclicStarEquivFin n hn (Sum.inl k) = ⟨k.val, by omega⟩ := rfl

private lemma unicyclicStarEquivFin_inr {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 3)) :
    unicyclicStarEquivFin n hn (Sum.inr ⟨0, Fin.cast (by simp) j⟩) =
      ⟨3 + j.val, by omega⟩ := by
  simp only [unicyclicStarEquivFin, Equiv.coe_fn_mk, ↓reduceDIte]
  rfl

private lemma unicyclicStarEquivFin_symm_eq_inl_zero {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (h0 : i.val = 0) : (unicyclicStarEquivFin n hn).symm i = Sum.inl 0 := by
  change (if h : i.val = 0 then _ else _) = _
  rw [dite_eq_left h0]

private lemma unicyclicStarEquivFin_symm_eq_inl_one {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (h1 : i.val = 1) : (unicyclicStarEquivFin n hn).symm i = Sum.inl 1 := by
  change (if h0 : i.val = 0 then _ else if h1' : i.val = 1 then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_left h1]

private lemma unicyclicStarEquivFin_symm_eq_inl_two {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (h2 : i.val = 2) : (unicyclicStarEquivFin n hn).symm i = Sum.inl 2 := by
  change
    (if h0 : i.val = 0 then _ else if h1 : i.val = 1 then _ else if h2' : i.val = 2 then _ else _) =
    _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]

private lemma unicyclicStarEquivFin_symm_eq_inr {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (h3 : 3 ≤ i.val) :
    (unicyclicStarEquivFin n hn).symm i =
      Sum.inr ⟨0, (Fin.cast (by simp) (⟨i.val - 3, by omega⟩ : Fin (n - 3)) :
        Fin (if (0 : Fin 3) = 0 then n - 3 else 0))⟩ := by
  change
    (if h0 : i.val = 0 then _ else if h1 : i.val = 1 then _ else if h2 : i.val = 2 then _ else _) =
    _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

private lemma unicyclicStar_degree_inl_zero {n : ℕ} (hn : 3 ≤ n) :
    (unicyclicStar n).degree (Sum.inl 0) = n - 1 := by
  change ((SimpleGraph.cycleGraph 3).attachPendants
      (fun w ↦ if w = 0 then n - 3 else 0)).degree (Sum.inl 0) = n - 1
  rw [SimpleGraph.degree_attachPendants_inl, SimpleGraph.cycleGraph_degree_three_le]
  simp only [↓reduceIte]
  omega

private lemma unicyclicStar_degree_inl_one (n : ℕ) :
    (unicyclicStar n).degree (Sum.inl 1) = 2 := by
  change ((SimpleGraph.cycleGraph 3).attachPendants
      (fun w ↦ if w = 0 then n - 3 else 0)).degree (Sum.inl 1) = 2
  rw [SimpleGraph.degree_attachPendants_inl, SimpleGraph.cycleGraph_degree_three_le]
  simp

private lemma unicyclicStar_degree_inl_two (n : ℕ) :
    (unicyclicStar n).degree (Sum.inl 2) = 2 := by
  change ((SimpleGraph.cycleGraph 3).attachPendants
      (fun w ↦ if w = 0 then n - 3 else 0)).degree (Sum.inl 2) = 2
  rw [SimpleGraph.degree_attachPendants_inl, SimpleGraph.cycleGraph_degree_three_le]
  simp

private lemma unicyclicStar_degree_inr (n : ℕ)
    (p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) :
    (unicyclicStar n).degree (Sum.inr p) = 1 :=
  SimpleGraph.degree_attachPendants_inr _ _ p

/-- Evaluation of `addVertexIndex` on `unicyclicStar n` for `n ≥ 3`. -/
theorem addVertexIndex_unicyclicStar {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) :
    addVertexIndex (unicyclicStar n) f = f ((n : ℝ) - 1) + 2 * f 2 + ((n : ℝ) - 3) * f 1 := by
  rw [addVertexIndex_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_three,
    unicyclicStar_degree_inl_zero hn, unicyclicStar_degree_inl_one, unicyclicStar_degree_inl_two]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; norm_num
  have hsum_inr :
      ∑ p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0),
          f ((unicyclicStar n).degree (Sum.inr p) : ℝ) = ((n : ℝ) - 3) * f 1 := by
    calc ∑ p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0),
            f ((unicyclicStar n).degree (Sum.inr p) : ℝ)
        = ∑ _p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0), f 1 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [unicyclicStar_degree_inr, Nat.cast_one]
      _ = ((Fintype.card (Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) : ℕ) : ℝ) * f 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((n : ℝ) - 3) * f 1 := by
          rw [Fintype.card_sigma, Fin.sum_univ_three]
          simp [hcast3]
  rw [hcast1, hsum_inr]
  simp only [Nat.cast_ofNat]
  ring

/-- Evaluation of `mulVertexIndex` on `unicyclicStar n` for `n ≥ 3`. -/
theorem mulVertexIndex_unicyclicStar {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) :
    mulVertexIndex (unicyclicStar n) f = f ((n : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (n - 3) := by
  rw [mulVertexIndex_def, Fintype.prod_sum_type, Fin.prod_univ_three,
    unicyclicStar_degree_inl_zero hn, unicyclicStar_degree_inl_one, unicyclicStar_degree_inl_two]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hprod_inr :
      ∏ p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0),
          f ((unicyclicStar n).degree (Sum.inr p) : ℝ) = f 1 ^ (n - 3) := by
    calc ∏ p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0),
            f ((unicyclicStar n).degree (Sum.inr p) : ℝ)
        = ∏ _p : Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0), f 1 := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [unicyclicStar_degree_inr, Nat.cast_one]
      _ = f 1 ^ (Fintype.card (Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0))) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = f 1 ^ (n - 3) := by
          rw [Fintype.card_sigma, Fin.sum_univ_three]
          simp
  rw [hcast1, hprod_inr]
  simp only [Nat.cast_ofNat]
  ring

/-- For `n ≥ 4`, the sorted degree sequence of `unicyclicStar n` is `(n - 1, 2, 2, 1, ..., 1)`. -/
theorem sortedDegSeq_unicyclicStar {n : ℕ} (hn : 4 ≤ n) :
    sortedDegSeq (unicyclicStar n) = fun i ↦
      if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1 := by
  let V := Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)
  have hcard : n = Fintype.card V := (card_unicyclicStar (by omega)).symm
  let eV : V ≃ Fin (Fintype.card V) :=
    (unicyclicStarEquivFin n (by omega)).trans (finCongr hcard)
  rw [← sortedDegSeq_eq_decSort_of_equiv (unicyclicStar n) eV]
  have hfun : (fun i : Fin (Fintype.card V) ↦
      ((unicyclicStar n).degree (eV.symm i) : ℝ)) =
      fun i ↦ if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1 := by
    ext i
    let j : Fin n := (finCongr hcard).symm i
    have hij : j.val = i.val := rfl
    have hinv : eV.symm i = (unicyclicStarEquivFin n (by omega)).symm j := rfl
    rw [hinv]
    by_cases h0 : i.val = 0
    · rw [unicyclicStarEquivFin_symm_eq_inl_zero (by omega) (hij.trans h0),
        unicyclicStar_degree_inl_zero (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      simp [h0]
    · by_cases h1 : i.val = 1
      · rw [unicyclicStarEquivFin_symm_eq_inl_one (by omega) (hij.trans h1),
          unicyclicStar_degree_inl_one]
        simp [h1]
      · by_cases h2 : i.val = 2
        · rw [unicyclicStarEquivFin_symm_eq_inl_two (by omega) (hij.trans h2),
            unicyclicStar_degree_inl_two]
          simp [h2]
        · have h3 : 3 ≤ j.val := by omega
          have hi3 : ¬i.val < 3 := by omega
          rw [unicyclicStarEquivFin_symm_eq_inr (by omega) h3, unicyclicStar_degree_inr]
          simp [h0, hi3]
  have hanti : Antitone (fun i : Fin (Fintype.card V) ↦
      if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1) := by
    intro i j hij
    dsimp only
    have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    split_ifs <;> try exact le_rfl
    all_goals first | omega | linarith
  rw [hfun]
  exact TauCeti.decSort_eq_self_of_antitone hanti

/-- Characterization of `unicyclicStar n` up to graph isomorphism among all finite graphs on `n ≥ 4`
vertices by its sorted degree sequence `(n - 1, 2, 2, 1, ..., 1)`. -/
theorem iso_unicyclicStar_iff_sortedDegSeq_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) :
    Nonempty (G ≃g unicyclicStar n) ↔
      sortedDegSeq G = fun i : Fin (Fintype.card V) ↦
        if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1 := by
  constructor
  · rintro ⟨e⟩
    rw [Iso.sortedDegSeq_eq e, sortedDegSeq_unicyclicStar hn]
    ext i
    rfl
  · intro hseq
    classical
    let x : Fin (Fintype.card V) → ℝ :=
      fun i ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ)
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
    let b : Fin n ≃ V :=
      (finCongr hV.symm).trans (σ.trans (Fintype.equivFin V).symm)
    have hdeg_b : ∀ i : Fin n,
        G.degree (b i) = if i.val = 0 then n - 1 else if i.val < 3 then 2 else 1 := by
      intro i
      have hi := congrFun hseq (finCongr hV.symm i)
      rw [sortedDegSeq_def] at hi
      change TauCeti.decSort x (finCongr hV.symm i) = _ at hi
      rw [hσ] at hi
      have hreal : (G.degree (b i) : ℝ) =
          if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1 := by
        dsimp only [b, x, Function.comp_apply, Equiv.trans_apply] at hi ⊢
        exact hi
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte] at hreal ⊢
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast] at hreal
        exact_mod_cast hreal
      · by_cases h3 : i.val < 3
        · simp only [h0, ↓reduceIte, h3] at hreal ⊢
          exact_mod_cast hreal
        · simp only [h0, ↓reduceIte, h3] at hreal ⊢
          exact_mod_cast hreal
    let v₀ : V := b ⟨0, by omega⟩
    let v₁ : V := b ⟨1, by omega⟩
    let v₂ : V := b ⟨2, by omega⟩
    have hv₀_deg : G.degree v₀ = n - 1 := by simpa [v₀] using hdeg_b ⟨0, by omega⟩
    have hv₁_deg : G.degree v₁ = 2 := by simpa [v₁] using hdeg_b ⟨1, by omega⟩
    have hv₂_deg : G.degree v₂ = 2 := by simpa [v₂] using hdeg_b ⟨2, by omega⟩
    have hpend_deg : ∀ i : Fin n, 3 ≤ i.val → G.degree (b i) = 1 := fun i hi ↦ by
      have h0 : i.val ≠ 0 := by omega
      have h3 : ¬i.val < 3 := by omega
      simpa [h0, h3] using hdeg_b i
    have hNv₀ : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
      refine Finset.eq_of_subset_of_card_le
        (fun u hu ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩) ?_
      · rintro rfl
        exact G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp hu)
      · rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hV,
          G.card_neighborFinset_eq_degree, hv₀_deg]
    have hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ := fun u ↦ by
      rw [← G.mem_neighborFinset, hNv₀, Finset.mem_erase]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ u⟩⟩
    have hadj_pend : ∀ (i : Fin n) (hi : 3 ≤ i.val) (u : V), G.Adj (b i) u ↔ u = v₀ := by
      intro i hi u
      have hne0 : b i ≠ v₀ := fun h ↦ by
        have := congrArg Fin.val (b.injective h)
        dsimp only at this
        omega
      have hv₀_mem : v₀ ∈ G.neighborFinset (b i) :=
        (G.mem_neighborFinset _ _).mpr ((hadj_v₀ (b i)).mpr hne0).symm
      have hcard1 : (G.neighborFinset (b i)).card = 1 := by
        rw [G.card_neighborFinset_eq_degree, hpend_deg i hi]
      have hsing : G.neighborFinset (b i) = {v₀} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv₀_mem)
          (by rw [Finset.card_singleton, hcard1])).symm
      rw [← G.mem_neighborFinset, hsing, Finset.mem_singleton]
    have hv₀v₁ : G.Adj v₀ v₁ := (hadj_v₀ v₁).mpr fun h ↦ by
      have := congrArg Fin.val (b.injective h); dsimp only at this; omega
    have hv₀v₂ : G.Adj v₀ v₂ := (hadj_v₀ v₂).mpr fun h ↦ by
      have := congrArg Fin.val (b.injective h); dsimp only at this; omega
    have hv₁v₂ : G.Adj v₁ v₂ := by
      have hv₀_mem : v₀ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₀).mpr hv₀v₁.symm
      have hcard_er : ((G.neighborFinset v₁).erase v₀).card = 1 := by
        rw [Finset.card_erase_of_mem hv₀_mem, G.card_neighborFinset_eq_degree, hv₁_deg]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v₁).erase v₀).card)
      have hw_ne0 : w ≠ v₀ := (Finset.mem_erase.mp hw).1
      have hw_adj : G.Adj v₁ w := (G.mem_neighborFinset v₁ w).mp (Finset.mem_erase.mp hw).2
      have hw_ne1 : w ≠ v₁ := fun h ↦ G.loopless.irrefl v₁ (h ▸ hw_adj)
      let idx := b.symm w
      have hidx0 : idx.val ≠ 0 := fun h ↦ hw_ne0 (by
        have : idx = ⟨0, by omega⟩ := Fin.ext h
        simpa [idx, v₀] using congrArg b this)
      have hidx1 : idx.val ≠ 1 := fun h ↦ hw_ne1 (by
        have : idx = ⟨1, by omega⟩ := Fin.ext h
        simpa [idx, v₁] using congrArg b this)
      have hidx_lt3 : idx.val < 3 := by
        by_contra hge
        have h3 : 3 ≤ idx.val := by omega
        have hbi : b idx = w := b.apply_symm_apply w
        have hv1_eq : v₁ = v₀ := (hadj_pend idx h3 v₁).mp (by rw [hbi]; exact hw_adj.symm)
        have := congrArg Fin.val (b.injective hv1_eq); dsimp only at this; omega
      have hidx2 : idx = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hw2 : w = v₂ := by
        have hbw : b idx = w := b.apply_symm_apply w
        rw [← hbw, hidx2]
      exact hw2 ▸ hw_adj
    let f : (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then n - 3 else 0)) → V :=
      fun x ↦ b (unicyclicStarEquivFin n (by omega) x)
    have hf_bij : Function.Bijective f :=
      b.bijective.comp (unicyclicStarEquivFin n (by omega)).bijective
    let iso : unicyclicStar n ≃g G :=
      { toEquiv := Equiv.ofBijective f hf_bij
        map_rel_iff' := by
          intro x y
          change G.Adj (f x) (f y) ↔ (unicyclicStar n).Adj x y
          rcases x with kx | ⟨wx, jx⟩ <;> rcases y with ky | ⟨wy, jy⟩
          · rw [unicyclicStar_adj_inl_inl]
            fin_cases kx <;> fin_cases ky
            · exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀v₁⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀v₂⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀v₁.symm⟩
            · exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₁v₂⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₀v₂.symm⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hv₁v₂.symm⟩
            · exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
          · by_cases hwy : wy = 0
            · subst hwy
              rw [unicyclicStar_adj_inl_inr]
              have hjy : jy.val < n - 3 := by
                have := jy.isLt; simp only [↓reduceIte] at this; exact this
              let jy' : Fin (n - 3) := ⟨jy.val, hjy⟩
              have hjy_eq : jy = Fin.cast (by simp) jy' := Fin.ext rfl
              rw [hjy_eq]
              dsimp only [f]
              rw [unicyclicStarEquivFin_inl, unicyclicStarEquivFin_inr]
              fin_cases kx
              · change G.Adj v₀ (b ⟨3 + jy'.val, _⟩) ↔ (0 : Fin 3) = 0
                rw [hadj_v₀]
                exact ⟨fun _ ↦ rfl, fun _ h ↦ by
                  have := congrArg Fin.val (b.injective h); dsimp only [v₀] at this; omega⟩
              · change G.Adj v₁ (b ⟨3 + jy'.val, _⟩) ↔ (1 : Fin 3) = 0
                refine ⟨fun hadj ↦ ?_, fun h ↦ by cases h⟩
                have hv1_eq := (hadj_pend ⟨3 + jy'.val, by omega⟩ (by dsimp only; omega) v₁).mp
                  hadj.symm
                have := congrArg Fin.val (b.injective hv1_eq); dsimp only [v₁] at this; omega
              · change G.Adj v₂ (b ⟨3 + jy'.val, _⟩) ↔ (2 : Fin 3) = 0
                refine ⟨fun hadj ↦ ?_, fun h ↦ by cases h⟩
                have hv2_eq := (hadj_pend ⟨3 + jy'.val, by omega⟩ (by dsimp only; omega) v₂).mp
                  hadj.symm
                have := congrArg Fin.val (b.injective hv2_eq); dsimp only [v₂] at this; omega
            · exact Fin.elim0 (cast (by simp [hwy]) jy)
          · by_cases hwx : wx = 0
            · subst hwx
              rw [unicyclicStar_adj_inr_inl]
              have hjx : jx.val < n - 3 := by
                have := jx.isLt; simp only [↓reduceIte] at this; exact this
              let jx' : Fin (n - 3) := ⟨jx.val, hjx⟩
              have hjx_eq : jx = Fin.cast (by simp) jx' := Fin.ext rfl
              rw [hjx_eq]
              dsimp only [f]
              rw [unicyclicStarEquivFin_inr, unicyclicStarEquivFin_inl]
              fin_cases ky
              · change G.Adj (b ⟨3 + jx'.val, _⟩) v₀ ↔ (0 : Fin 3) = 0
                rw [G.adj_comm, hadj_v₀]
                exact ⟨fun _ ↦ rfl, fun _ h ↦ by
                  have := congrArg Fin.val (b.injective h); dsimp only [v₀] at this; omega⟩
              · change G.Adj (b ⟨3 + jx'.val, _⟩) v₁ ↔ (1 : Fin 3) = 0
                refine ⟨fun hadj ↦ ?_, fun h ↦ by cases h⟩
                have hv1_eq := (hadj_pend ⟨3 + jx'.val, by omega⟩ (by dsimp only; omega) v₁).mp
                  hadj
                have := congrArg Fin.val (b.injective hv1_eq); dsimp only [v₁] at this; omega
              · change G.Adj (b ⟨3 + jx'.val, _⟩) v₂ ↔ (2 : Fin 3) = 0
                refine ⟨fun hadj ↦ ?_, fun h ↦ by cases h⟩
                have hv2_eq := (hadj_pend ⟨3 + jx'.val, by omega⟩ (by dsimp only; omega) v₂).mp
                  hadj
                have := congrArg Fin.val (b.injective hv2_eq); dsimp only [v₂] at this; omega
            · exact Fin.elim0 (cast (by simp [hwx]) jx)
          · by_cases hwx : wx = 0
            · by_cases hwy : wy = 0
              · subst hwx hwy
                have hjx : jx.val < n - 3 := by
                  have := jx.isLt; simp only [↓reduceIte] at this; exact this
                have hjy : jy.val < n - 3 := by
                  have := jy.isLt; simp only [↓reduceIte] at this; exact this
                let jx' : Fin (n - 3) := ⟨jx.val, hjx⟩
                let jy' : Fin (n - 3) := ⟨jy.val, hjy⟩
                have hjx_eq : jx = Fin.cast (by simp) jx' := Fin.ext rfl
                have hjy_eq : jy = Fin.cast (by simp) jy' := Fin.ext rfl
                rw [hjx_eq, hjy_eq]
                refine ⟨fun hadj ↦ ?_, fun h ↦ absurd h (unicyclicStar_adj_inr_inr n _ _)⟩
                dsimp only [f] at hadj
                rw [unicyclicStarEquivFin_inr, unicyclicStarEquivFin_inr] at hadj
                have heq := (hadj_pend ⟨3 + jx'.val, by omega⟩ (by dsimp only; omega)
                  (b ⟨3 + jy'.val, by omega⟩)).mp hadj
                have := congrArg Fin.val (b.injective heq); dsimp only [v₀] at this; omega
              · exact Fin.elim0 (cast (by simp [hwy]) jy)
            · exact Fin.elim0 (cast (by simp [hwx]) jx) }
    exact ⟨iso.symm⟩

/-- Cardinality-specialized isomorphism characterization of `unicyclicStar (Fintype.card V)`. -/
theorem iso_unicyclicStar_iff_sortedDegSeq_eq_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) :
    Nonempty (G ≃g unicyclicStar (Fintype.card V)) ↔
      sortedDegSeq G = fun i : Fin (Fintype.card V) ↦
        if i.val = 0 then (Fintype.card V : ℝ) - 1 else if i.val < 3 then 2 else 1 :=
  iso_unicyclicStar_iff_sortedDegSeq_eq rfl hn

end Papers.arxiv_2103_07705
