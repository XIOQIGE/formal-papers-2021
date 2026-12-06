module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11851.DenseVoting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutations of Everywhere-Dense Voting Claims (`arXiv:2110.11851`, Section 3.5 & App. B)

This module constructs the balanced complete tripartite counterexample family
`tripartiteCounterexample t` on `K_{t,t,t}` (`n = 3t`, `δ = 1/3 < 1/2`, `q = 2`, zero voting
ties) and formally disproves under standard Lean axioms:

- **Claim B.4** (`\label{L:chargesdense}`, `main.tex:1245–1248`): `refute_dense_charges`.
- **Claim B.5** (`main.tex:1303–1306`) & **Lemma B.1** (`\label{L:mainlemmadense}`,
  `main.tex:1144–1149`): `refute_dense_main_lemma`.
- **Theorem 3.9** (`\label{T:maindense}`, `main.tex:859–865`): `refute_dense_main_theorem`,
  refuting the bound for EVERY function `c` with a finite right limit at `0` (in particular `16`)
  and EVERY plurality tie-breaking rule.
- Standing-hypothesis non-vacuity witness: `tripartite_nonvacuity`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Filter Topology

section TripartiteCounterexample

/-- The balanced complete tripartite graph `K_{t, t, t}` on `Fin 3 × Fin t`: two vertices are
adjacent iff they lie in distinct parts. Every vertex has degree `2 * t`. -/
def tripartiteGraph (t : ℕ) : SimpleGraph (Fin 3 × Fin t) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelTripartiteGraph (t : ℕ) : DecidableRel (tripartiteGraph t).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1))

theorem tripartiteGraph_adj_iff (t : ℕ) (u v : Fin 3 × Fin t) :
    (tripartiteGraph t).Adj u v ↔ u.1 ≠ v.1 := by
  rfl

theorem tripartite_degree (t : ℕ) (v : Fin 3 × Fin t) :
    (tripartiteGraph t).degree v = 2 * t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (tripartiteGraph t).neighborFinset v =
      (Finset.univ.erase v.1) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext ⟨i, b⟩
    simp only [SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff, Finset.mem_product,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
  rw [hset, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ v.1),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

theorem tripartite_card_edges (t : ℕ) :
    (tripartiteGraph t).edgeFinset.card = 3 * t ^ 2 := by
  have h := (tripartiteGraph t).sum_degrees_eq_twice_card_edges
  simp only [tripartite_degree, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at h
  nlinarith

/-- For every `t`, `K_{t, t, t}` is everywhere `(1 - 1/3)`-dense (`δ = 1/3 < 1/2`). -/
theorem tripartite_isEverywhereDense (t : ℕ) :
    IsEverywhereDense (tripartiteGraph t) (1 / 3) := by
  rw [isEverywhereDense_iff]
  intro v
  rw [tripartite_degree, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  linarith

/-- Parameter `s = t / 2 + 2`: number of red edges incident to each special vertex `(i, 0)`. -/
def redBlockSize (t : ℕ) : ℕ := t / 2 + 2

/-- Directed red-edge predicate on `K_{t, t, t}`: special vertex `(i, 0)` has red edges to
`((i + 1) mod 3, b)` for `1 ≤ b ≤ redBlockSize t` (symmetric in `u, v`). -/
def isTripartiteRed (t : ℕ) (u v : Fin 3 × Fin t) : Prop :=
  (u.2.val = 0 ∧ v.1 = u.1 + 1 ∧ 1 ≤ v.2.val ∧ v.2.val ≤ redBlockSize t) ∨
  (v.2.val = 0 ∧ u.1 = v.1 + 1 ∧ 1 ≤ u.2.val ∧ u.2.val ≤ redBlockSize t)

theorem isTripartiteRed_iff (t : ℕ) (u v : Fin 3 × Fin t) :
    isTripartiteRed t u v ↔
      (u.2.val = 0 ∧ v.1 = u.1 + 1 ∧ 1 ≤ v.2.val ∧ v.2.val ≤ redBlockSize t) ∨
      (v.2.val = 0 ∧ u.1 = v.1 + 1 ∧ 1 ≤ u.2.val ∧ u.2.val ≤ redBlockSize t) := by
  rfl

instance instDecidableIsTripartiteRed (t : ℕ) (u v : Fin 3 × Fin t) :
    Decidable (isTripartiteRed t u v) :=
  decidable_of_iff _ (isTripartiteRed_iff t u v).symm

/-- **Counterexample instance** on `K_{t, t, t}` (`q = 2`): red edges carry `c = 1` and all
other edges carry `c = 0`. -/
def tripartiteCounterexample (t : ℕ) :
    LinearEqInstance (Fin 3 × Fin t) (tripartiteGraph t) 2 where
  c u v := if isTripartiteRed t u v then 1 else 0
  c_skew u v := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [hneg]
    have hsym : isTripartiteRed t v u ↔ isTripartiteRed t u v := by
      simp only [isTripartiteRed_iff, or_comm]
    simp [hsym]
  c_diag u := by
    have hno : ¬ isTripartiteRed t u u := by
      rw [isTripartiteRed_iff]
      rintro (⟨_, h, _, _⟩ | ⟨_, h, _, _⟩)
      · have : (1 : Fin 3) = 0 := by
          have := congrArg (· - u.1) h
          simpa using this.symm
        exact absurd this (by decide)
      · have : (1 : Fin 3) = 0 := by
          have := congrArg (· - u.1) h
          simpa using this.symm
        exact absurd this (by decide)
    simp [hno]

private theorem fin3_add_one_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private theorem fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 :=
  (fin3_add_one_ne i).symm

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem card_red_interval {t : ℕ} (ht : 6 ≤ t) :
    (Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).card =
      redBlockSize t := by
  have hs_lt : redBlockSize t < t := by dsimp only [redBlockSize]; omega
  refine Finset.card_bij (fun b _ => b.val - 1) ?_ ?_ ?_ |>.trans (Finset.card_range _)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Finset.mem_range]; omega
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨k + 1, by omega⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private theorem tripartite_unsatDeg_zero {t : ℕ} (ht : 6 ≤ t) (v : Fin 3 × Fin t) :
    (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v =
      if v.2.val = 0 then redBlockSize t
      else if v.2.val ≤ redBlockSize t then 1 else 0 := by
  rw [UniqueGamesInstance.unsatDeg_eq_card]
  have hfilt : ((tripartiteGraph t).neighborFinset v).filter
      (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u) =
      Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t v u := by
    ext u
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
      Finset.mem_univ, true_and, UniqueGamesInstance.satisfiesEdge_iff,
      LinearEqInstance.toUG_π_apply, tripartiteCounterexample]
    constructor
    · rintro ⟨_, hns⟩
      by_contra hnr
      simp [hnr] at hns
    · intro hr
      refine ⟨?_, ?_⟩
      · rw [isTripartiteRed_iff] at hr
        rcases hr with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
        · rw [h1]; exact fin3_ne_add_one v.1
        · rw [h1]; exact fin3_add_one_ne u.1
      · simp [hr]
  rw [hfilt]
  by_cases hv0 : v.2.val = 0
  · simp only [hv0, ↓reduceIte]
    have hbij : (Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t v u).card =
        (Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).card := by
      refine Finset.card_bij (fun u _ => u.2) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTripartiteRed_iff] at hu ⊢
        rcases hu with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩
        · exact ⟨h1, h2⟩
        · omega
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTripartiteRed_iff] at hu₁ hu₂
        rcases hu₁ with ⟨_, h1, _, _⟩ | ⟨_, _, h1, _⟩
        · rcases hu₂ with ⟨_, h2, _, _⟩ | ⟨_, _, h2, _⟩
          · exact Prod.ext (h1.trans h2.symm) heq
          · omega
        · omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨(v.1 + 1, b), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (isTripartiteRed_iff t v (v.1 + 1, b)).mpr
          (Or.inl ⟨hv0, rfl, hb.1, hb.2⟩)⟩
    rw [hbij, card_red_interval ht]
  · simp only [hv0, ↓reduceIte]
    by_cases hvs : v.2.val ≤ redBlockSize t
    · simp only [hvs, ↓reduceIte]
      have hsing : (Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t v u) =
          {(v.1 - 1, ⟨0, by omega⟩)} := by
        ext ⟨j, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, isTripartiteRed_iff]
        constructor
        · rintro (⟨h0, _, _, _⟩ | ⟨hb0, hvj, _, _⟩)
          · exact (hv0 h0).elim
          · refine ⟨?_, Fin.ext hb0⟩
            rw [hvj]; abel
        · rintro ⟨rfl, rfl⟩
          right
          refine ⟨rfl, by abel, by omega, hvs⟩
      rw [hsing, Finset.card_singleton]
    · simp only [hvs, ↓reduceIte]
      have hemp : (Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t v u) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTripartiteRed_iff] at hu
        rcases hu with ⟨h0, _, _, _⟩ | ⟨_, _, _, hle⟩
        · exact hv0 h0
        · exact hvs hle
      rw [hemp, Finset.card_empty]

/-- Exact red-edge count under `OPT ≡ 0` in `tripartiteCounterexample t`: `3 * redBlockSize t`. -/
theorem tripartite_unsatCount_zero {t : ℕ} (ht : 6 ≤ t) :
    (tripartiteCounterexample t).toUG.unsatCount (fun _ => 0) = 3 * redBlockSize t := by
  have h2 := (tripartiteCounterexample t).toUG.sum_unsatDeg (fun _ => 0)
  simp_rw [tripartite_unsatDeg_zero ht] at h2
  rw [Fintype.sum_prod_type] at h2
  have hpart : ∀ i : Fin 3,
      ∑ b : Fin t, (if b.val = 0 then redBlockSize t
        else if b.val ≤ redBlockSize t then 1 else 0) = 2 * redBlockSize t := by
    intro i
    have hsplit : ∑ b : Fin t, (if b.val = 0 then redBlockSize t
        else if b.val ≤ redBlockSize t then 1 else 0) =
        redBlockSize t + (Finset.univ.filter fun b : Fin t =>
          1 ≤ b.val ∧ b.val ≤ redBlockSize t).card := by
      have h0 : (⟨0, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.card_filter, ← Finset.add_sum_erase _ _ h0]
      have h0f : ¬ (1 ≤ (0 : ℕ) ∧ 0 ≤ redBlockSize t) := by omega
      simp only [h0f, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hb1 : 1 ≤ b.val := by omega
      simp [hb0, hb1]
    rw [hsplit, card_red_interval ht]
    ring
  have h2' : ∑ i : Fin 3, ∑ b : Fin t,
      (if b.val = 0 then redBlockSize t else if b.val ≤ redBlockSize t then 1 else 0) =
      2 * (tripartiteCounterexample t).toUG.unsatCount (fun _ => 0) := h2
  rw [Finset.sum_congr rfl fun i _ => hpart i] at h2'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2'
  omega

/-- Lower bound on the cut size of a coloring `x : Fin 3 × Fin t → ZMod 2` on `K_{t,t,t}`. -/
private theorem tripartite_crossAll_ge {t : ℕ} (x : Fin 3 × Fin t → ZMod 2) :
    let S1 := Finset.univ.filter fun v : Fin 3 × Fin t => x v = 1
    let crossAll := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
      p.1.1 ≠ p.2.1 ∧ x p.1 ≠ x p.2
    4 * S1.card * (3 * t - S1.card) ≤ 3 * crossAll.card := by
  intro S1 crossAll
  let a0 := (Finset.univ.filter fun b : Fin t => x (0, b) = 1).card
  let a1 := (Finset.univ.filter fun b : Fin t => x (1, b) = 1).card
  let a2 := (Finset.univ.filter fun b : Fin t => x (2, b) = 1).card
  have ha_sum : a0 + a1 + a2 = S1.card := by
    have hsplit : S1.card =
        ∑ i : Fin 3, (Finset.univ.filter fun b : Fin t => x (i, b) = 1).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun v _ => ⟨v.1, v.2⟩) ?_ ?_ ?_
      · intro ⟨i, b⟩ hv; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [hv]
      · intro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨i, b⟩ hv; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hv
        exact ⟨(i, b), by simp [S1, hv], rfl⟩
    rw [hsplit, Fin.sum_univ_three]
  have ha_le : a0 ≤ t ∧ a1 ≤ t ∧ a2 ≤ t := by
    refine ⟨?_, ?_, ?_⟩ <;> exact (Finset.card_filter_le _ _).trans (by simp)
  have hcross_exact : crossAll.card =
      2 * (a0 * (t - a1) + a1 * (t - a0) + a1 * (t - a2) + a2 * (t - a1) +
        a2 * (t - a0) + a0 * (t - a2)) := by
    have hcard_part : ∀ i j : Fin 3, i ≠ j →
        (Finset.univ.filter fun q : Fin t × Fin t => x (i, q.1) ≠ x (j, q.2)).card =
          (Finset.univ.filter fun b : Fin t => x (i, b) = 1).card *
            (t - (Finset.univ.filter fun b : Fin t => x (j, b) = 1).card) +
          (t - (Finset.univ.filter fun b : Fin t => x (i, b) = 1).card) *
            (Finset.univ.filter fun b : Fin t => x (j, b) = 1).card := by
      intro i j _
      let Ai := Finset.univ.filter fun b : Fin t => x (i, b) = 1
      let Aj := Finset.univ.filter fun b : Fin t => x (j, b) = 1
      have hsplit : (Finset.univ.filter fun q : Fin t × Fin t => x (i, q.1) ≠ x (j, q.2)) =
          (Ai ×ˢ Ajᶜ) ∪ (Aiᶜ ×ˢ Aj) := by
        ext ⟨b₁, b₂⟩
        simp only [Ai, Aj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_compl]
        rcases zmod2_cases (x (i, b₁)) with h1 | h1 <;>
          rcases zmod2_cases (x (j, b₂)) with h2 | h2 <;> simp [h1, h2]
      have hdisj : Disjoint (Ai ×ˢ Ajᶜ) (Aiᶜ ×ˢ Aj) := by
        rw [Finset.disjoint_left]
        rintro ⟨b₁, b₂⟩ h1 h2
        rw [Finset.mem_product] at h1 h2
        exact (Finset.mem_compl.mp h2.1) h1.1
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        Finset.card_compl, Finset.card_compl, Fintype.card_fin]
    have hsum : crossAll.card =
        ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
          (Finset.univ.filter fun q : Fin t × Fin t => x (i, q.1) ≠ x (j, q.2)).card else 0 := by
      rw [← Finset.sum_product']
      have h1 : crossAll.card =
          ∑ ij : Fin 3 × Fin 3, (crossAll.filter fun p => p.1.1 = ij.1 ∧ p.2.1 = ij.2).card := by
        rw [Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (s := crossAll)
            (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
            (g := fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) => (p.1.1, p.2.1))
            (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
        rw [Finset.card_eq_sum_ones]
        congr 1
      rw [h1]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      split_ifs with hij
      · refine Finset.card_bij (fun p _ => (p.1.2, p.2.2)) ?_ ?_ ?_
        · intro p hp
          simp only [crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨_, hne⟩, rfl, rfl⟩
          exact hne
        · intro ⟨⟨i₁, b₁⟩, ⟨j₁, c₁⟩⟩ hp₁ ⟨⟨i₂, b₂⟩, ⟨j₂, c₂⟩⟩ hp₂ heq
          simp only [crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          simp only [Prod.mk.injEq] at heq
          rcases hp₁ with ⟨_, rfl, rfl⟩; rcases hp₂ with ⟨_, rfl, rfl⟩
          rcases heq with ⟨rfl, rfl⟩; rfl
        · intro ⟨b₁, b₂⟩ hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨((i, b₁), (j, b₂)), by simp [crossAll, hij, hq], rfl⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.1.1 (hp.2.1.trans ((not_ne_iff.mp hij).trans hp.2.2.symm))
    rw [hsum]
    have hbij : (∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
          (Finset.univ.filter fun q : Fin t × Fin t => x (i, q.1) ≠ x (j, q.2)).card else 0) =
        ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then
          ((Finset.univ.filter fun b : Fin t => x (i, b) = 1).card *
            (t - (Finset.univ.filter fun b : Fin t => x (j, b) = 1).card) +
           (t - (Finset.univ.filter fun b : Fin t => x (i, b) = 1).card) *
            (Finset.univ.filter fun b : Fin t => x (j, b) = 1).card) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · exact hcard_part i j hij
      · rfl
    rw [hbij]
    simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
      Fin.reduceEq, not_false_eq_true, zero_add, add_zero]
    change (a0 * (t - a1) + (t - a0) * a1 + (a0 * (t - a2) + (t - a0) * a2)) +
        ((a1 * (t - a0) + (t - a1) * a0) + (a1 * (t - a2) + (t - a1) * a2)) +
        ((a2 * (t - a0) + (t - a2) * a0) + (a2 * (t - a1) + (t - a2) * a1)) = _
    ring
  have hZ : 4 * (S1.card : ℤ) * (3 * (t : ℤ) - (S1.card : ℤ)) ≤ 3 * (crossAll.card : ℤ) := by
    have ha_sumZ : (a0 : ℤ) + a1 + a2 = S1.card := by exact_mod_cast ha_sum
    have hcrossZ : (crossAll.card : ℤ) =
        2 * ((a0 : ℤ) * (t - a1) + a1 * (t - a0) + a1 * (t - a2) + a2 * (t - a1) +
          a2 * (t - a0) + a0 * (t - a2)) := by
      zify [ha_le.1, ha_le.2.1, ha_le.2.2] at hcross_exact
      exact hcross_exact
    have hsq : 0 ≤ ((a0 : ℤ) - a1) ^ 2 + ((a1 : ℤ) - a2) ^ 2 + ((a2 : ℤ) - a0) ^ 2 := by
      positivity
    nlinarith
  have hle : S1.card ≤ 3 * t := by omega
  zify [hle]
  exact hZ

/-- **Optimal value of `tripartiteCounterexample t`**: for every `t ≥ 16`, `OPT ≡ 0` is optimal
with `OPT_val = 3 * redBlockSize t = 3 * (t / 2 + 2)`. -/
theorem tripartite_optVal {t : ℕ} (ht : 16 ≤ t) :
    (tripartiteCounterexample t).toUG.optVal = 3 * redBlockSize t := by
  have ht6 : 6 ≤ t := by omega
  refine le_antisymm
    (((tripartiteCounterexample t).toUG.optVal_le (fun _ => 0)).trans_eq
      (tripartite_unsatCount_zero ht6)) ?_
  rw [(tripartiteCounterexample t).toUG.le_optVal_iff]
  intro x
  let S1 := Finset.univ.filter fun v : Fin 3 × Fin t => x v = 1
  wlog hS1 : 2 * S1.card ≤ 3 * t generalizing x with H
  · have hcomp := H (fun v => x v + 1) ?_
    · rwa [(tripartiteCounterexample t).unsatCount_add_const x 1] at hcomp
    · have hcard : (Finset.univ.filter fun v : Fin 3 × Fin t => x v + 1 = 1).card + S1.card =
          3 * t := by
        have hdisj : Disjoint (Finset.univ.filter fun v : Fin 3 × Fin t => x v + 1 = 1) S1 := by
          rw [Finset.disjoint_filter]
          intro v _ h1 h2
          rw [h2] at h1
          exact absurd h1 (by decide)
        rw [← Finset.card_union_of_disjoint hdisj]
        have hu : (Finset.univ.filter fun v : Fin 3 × Fin t => x v + 1 = 1) ∪ S1 = Finset.univ := by
          ext v
          simp only [S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_cases (x v) with h | h <;> simp [h]
        rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
  let crossAll := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
    p.1.1 ≠ p.2.1 ∧ x p.1 ≠ x p.2
  let redCross := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
    isTripartiteRed t p.1 p.2 ∧ x p.1 ≠ x p.2
  let redSame := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
    isTripartiteRed t p.1 p.2 ∧ x p.1 = x p.2
  have hred_sub_adj : ∀ u v : Fin 3 × Fin t, isTripartiteRed t u v → u.1 ≠ v.1 := by
    intro u v h
    rw [isTripartiteRed_iff] at h
    rcases h with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
    · rw [h1]; exact fin3_ne_add_one u.1
    · rw [h1]; exact fin3_add_one_ne v.1
  have hred_tot : redCross.card + redSame.card = 6 * redBlockSize t := by
    have hdisj : Disjoint redCross redSame := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have h20 := (tripartiteCounterexample t).toUG.sum_unsatDeg (fun _ => 0)
    rw [tripartite_unsatCount_zero ht6] at h20
    simp_rw [UniqueGamesInstance.unsatDeg_eq_card] at h20
    rw [← Finset.card_sigma] at h20
    have hbij : (redCross ∪ redSame).card =
        (Finset.univ.sigma fun v : Fin 3 × Fin t =>
          ((tripartiteGraph t).neighborFinset v).filter fun u =>
            ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [redCross, redSame, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        have hr : isTripartiteRed t u v := by rcases hp with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
          UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
          tripartiteCounterexample, hr, ↓reduceIte]
        exact ⟨hred_sub_adj u v hr, by decide⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
          UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
          tripartiteCounterexample] at hp
        have hr : isTripartiteRed t u v := by
          by_contra hnr; simp [hnr] at hp
        refine ⟨(u, v), ?_, rfl⟩
        simp only [redCross, redSame, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases heq : x u = x v
        · right; exact ⟨hr, heq⟩
        · left; exact ⟨hr, heq⟩
    rw [hbij, h20]
    ring
  have hredCross_sub : redCross ⊆ crossAll := by
    intro p hp
    simp only [redCross, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hred_sub_adj p.1 p.2 hp.1, hp.2⟩
  have hunsat_eq : 2 * (tripartiteCounterexample t).toUG.unsatCount x =
      redSame.card + (crossAll.card - redCross.card) := by
    rw [← (tripartiteCounterexample t).toUG.sum_unsatDeg x]
    simp_rw [UniqueGamesInstance.unsatDeg_eq_card]
    rw [← Finset.card_sigma, ← Finset.card_sdiff_of_subset hredCross_sub]
    have hdisj : Disjoint redSame (crossAll \ redCross) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_sdiff] at h2
      simp only [redSame, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ ha
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
        UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
        tripartiteCounterexample] at ha
      simp only [Finset.mem_union, Finset.mem_sdiff, redSame, crossAll, redCross, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases zmod2_cases (x u) with hu | hu <;> rcases zmod2_cases (x v) with hv | hv <;>
        by_cases hr : isTripartiteRed t u v <;> simp [hu, hv, hr, ha.1] at ha ⊢
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_union, Finset.mem_sdiff, redSame, crossAll, redCross, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      refine ⟨⟨u, v⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
        UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
        tripartiteCounterexample]
      rcases hp with ⟨hr, heq⟩ | ⟨⟨huv, hne⟩, hnr⟩
      · refine ⟨hred_sub_adj u v hr, ?_⟩
        rw [← heq]
        rcases zmod2_cases (x u) with hu | hu <;> simp [hr, hu]
      · have hnr' : ¬ isTripartiteRed t u v := fun hr => hnr ⟨hr, hne⟩
        refine ⟨huv, ?_⟩
        rcases zmod2_cases (x u) with hu | hu <;> rcases zmod2_cases (x v) with hv | hv <;>
          simp [hnr', hu, hv] at hne ⊢
  have hcross_ge : 4 * S1.card * (3 * t - S1.card) ≤ 3 * crossAll.card :=
    tripartite_crossAll_ge x
  have h2red_le_cross : 2 * redCross.card ≤ crossAll.card := by
    by_cases ha4 : 4 ≤ S1.card
    · have hrc_le : redCross.card ≤ 6 * redBlockSize t := by omega
      have hs_eq : redBlockSize t = t / 2 + 2 := rfl
      have hmin : 4 * 4 * (3 * t - 4) ≤ 4 * S1.card * (3 * t - S1.card) := by
        have h1 : 4 * (3 * t - 4) ≤ S1.card * (3 * t - S1.card) := by
          have hsub : 4 * (3 * t - 4) + (S1.card - 4) * (3 * t - 4 - S1.card) =
              S1.card * (3 * t - S1.card) := by
            have hle1 : 4 ≤ 3 * t := by omega
            have hle2 : S1.card ≤ 3 * t - 4 := by omega
            zify [ha4, hle1, hle2, show S1.card ≤ 3 * t by omega]
            ring
          omega
        have h4 := Nat.mul_le_mul_left 4 h1
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h4
        exact h4
      omega
    · have hrc_small : redCross.card ≤ 2 * S1.card * redBlockSize t := by
        let L := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
          isTripartiteRed t p.1 p.2 ∧ p.1 ∈ S1
        let R := Finset.univ.filter fun p : (Fin 3 × Fin t) × (Fin 3 × Fin t) =>
          isTripartiteRed t p.1 p.2 ∧ p.2 ∈ S1
        have hsub : redCross ⊆ L ∪ R := by
          intro ⟨u, v⟩ hp
          simp only [redCross, L, R, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp ⊢
          rcases zmod2_cases (x u) with hu | hu <;> rcases zmod2_cases (x v) with hv | hv
          · exact (hp.2 (hu.trans hv.symm)).elim
          · right; exact ⟨hp.1, hv⟩
          · left; exact ⟨hp.1, hu⟩
          · exact (hp.2 (hu.trans hv.symm)).elim
        have hdeg_le_s : ∀ u : Fin 3 × Fin t,
            (Finset.univ.filter fun v : Fin 3 × Fin t => isTripartiteRed t u v).card ≤
              redBlockSize t := by
          intro u
          have h := tripartite_unsatDeg_zero ht6 u
          have heq : (Finset.univ.filter fun v : Fin 3 × Fin t => isTripartiteRed t u v).card =
              (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) u := by
            rw [UniqueGamesInstance.unsatDeg_eq_card]
            congr 1
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
              tripartiteGraph_adj_iff, UniqueGamesInstance.satisfiesEdge_iff,
              LinearEqInstance.toUG_π_apply, tripartiteCounterexample]
            constructor
            · intro hr; exact ⟨hred_sub_adj u v hr, by simp [hr]⟩
            · rintro ⟨_, hns⟩; by_contra hnr; simp [hnr] at hns
          rw [heq, h]
          split_ifs <;> dsimp only [redBlockSize] <;> omega
        have hL : L.card ≤ S1.card * redBlockSize t := by
          have hbij : L.card = (S1.sigma fun u =>
              Finset.univ.filter fun v : Fin 3 × Fin t => isTripartiteRed t u v).card := by
            refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
            · intro ⟨u, v⟩ hp; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp [hp.1, hp.2]
            · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
            · intro ⟨u, v⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hp
              exact ⟨(u, v), by simp [L, hp.1, hp.2], rfl⟩
          rw [hbij, Finset.card_sigma]
          exact (Finset.sum_le_sum fun u _ => hdeg_le_s u).trans
            (by rw [Finset.sum_const, smul_eq_mul])
        have hR : R.card ≤ S1.card * redBlockSize t := by
          have hbij : R.card = (S1.sigma fun v =>
              Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t v u).card := by
            refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
            · intro ⟨u, v⟩ hp; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp [hp.2, (isTripartiteRed_iff t v u).mpr
                (Or.symm ((isTripartiteRed_iff t u v).mp hp.1))]
            · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
            · intro ⟨v, u⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hp
              exact ⟨(u, v), by
                simp [R, hp.1, (isTripartiteRed_iff t u v).mpr
                  (Or.symm ((isTripartiteRed_iff t v u).mp hp.2))], rfl⟩
          rw [hbij, Finset.card_sigma]
          exact (Finset.sum_le_sum fun v _ => hdeg_le_s v).trans
            (by rw [Finset.sum_const, smul_eq_mul])
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
        have h2 : L.card + R.card ≤ 2 * S1.card * redBlockSize t := by
          have : S1.card * redBlockSize t + S1.card * redBlockSize t =
              2 * S1.card * redBlockSize t := by ring
          omega
        exact h1.trans h2
      have hs_eq : redBlockSize t = t / 2 + 2 := rfl
      have hcases : S1.card = 0 ∨ S1.card = 1 ∨ S1.card = 2 ∨ S1.card = 3 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hrc_small hcross_ge; omega)
  have hcr_le : redCross.card ≤ crossAll.card := Finset.card_le_card hredCross_sub
  omega

private theorem tripartite_pivot_tmp {t : ℕ} (p : Fin 3 × Fin t) (ℓ : ZMod 2) (u : Fin 3 × Fin t) :
    (tripartiteCounterexample t).toUG.pivotAssign p ℓ u =
      ℓ + if isTripartiteRed t p u then 1 else 0 := by
  rw [UniqueGamesInstance.pivotAssign_apply, LinearEqInstance.toUG_π_apply]
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  rw [sub_eq_add_neg, hneg]
  rfl

private theorem tripartite_castVote {t : ℕ} (p : Fin 3 × Fin t) (ℓ : ZMod 2)
    (u v : Fin 3 × Fin t) :
    (tripartiteCounterexample t).toUG.castVote
        ((tripartiteCounterexample t).toUG.pivotAssign p ℓ) u v =
      ℓ + (if isTripartiteRed t p u then 1 else 0) + (if isTripartiteRed t u v then 1 else 0) := by
  rw [UniqueGamesInstance.castVote_apply, LinearEqInstance.toUG_π_apply, tripartite_pivot_tmp]
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  rw [sub_eq_add_neg, hneg]
  rfl

/-- Unsatisfied edges when ONLY vertex `v₁ = (i + 1, 0)` takes value `ℓ + 1` and all other
vertices take value `ℓ`: equals `2 * t + redBlockSize t`. -/
private theorem tripartite_unsatCount_single_flip {t : ℕ} (ht : 6 ≤ t) (i : Fin 3) (ℓ : ZMod 2) :
    let v1 : Fin 3 × Fin t := (i + 1, ⟨0, by omega⟩)
    (tripartiteCounterexample t).toUG.unsatCount (fun w => if w = v1 then ℓ + 1 else ℓ) =
      2 * t + redBlockSize t := by
  intro v1
  have hshift : (fun w : Fin 3 × Fin t => if w = v1 then ℓ + 1 else ℓ) =
      fun w => (if w = v1 then (1 : ZMod 2) else 0) + ℓ := by
    ext w; split_ifs <;> ring
  rw [hshift, (tripartiteCounterexample t).unsatCount_add_const]
  let x : Fin 3 × Fin t → ZMod 2 := fun w => if w = v1 then 1 else 0
  have hdiff : ∀ v : Fin 3 × Fin t,
      (tripartiteCounterexample t).toUG.unsatDeg x v =
        if v = v1 then 2 * t - redBlockSize t
        else if v.1 = v1.1 then (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v
        else if isTripartiteRed t v1 v then
          (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v - 1
        else (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v + 1 := by
    intro v
    have hsat_iff : ∀ u : Fin 3 × Fin t, (tripartiteGraph t).Adj v u →
        ((tripartiteCounterexample t).toUG.SatisfiesEdge x v u ↔
          if v = v1 ∨ u = v1 then ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u
          else (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u) := by
      intro u huv
      have hne : v ≠ u := (tripartiteGraph t).ne_of_adj huv
      simp only [UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
        tripartiteCounterexample, x]
      by_cases hv : v = v1
      · subst hv
        have hu : u ≠ v1 := hne.symm
        by_cases hr : isTripartiteRed t v1 u <;> simp [hu, hr]
      · by_cases hu : u = v1
        · subst hu
          by_cases hr : isTripartiteRed t v v1 <;> simp [hv, hr]
        · by_cases hr : isTripartiteRed t v u <;> simp [hv, hu, hr]
    by_cases hv : v = v1
    · subst hv
      simp only [↓reduceIte]
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      have hcomp : ((tripartiteGraph t).neighborFinset v1).filter
            (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge x v1 u) =
          (tripartiteGraph t).neighborFinset v1 \
            ((tripartiteGraph t).neighborFinset v1).filter
              (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v1 u) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hu, hns⟩
          refine ⟨hu, fun h => hns ?_⟩
          rw [hsat_iff u hu]; simp [h.2]
        · rintro ⟨hu, hnot⟩
          refine ⟨hu, fun hs => hnot ⟨hu, ?_⟩⟩
          rw [hsat_iff u hu] at hs; simp only [true_or, ↓reduceIte] at hs; exact hs
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        SimpleGraph.card_neighborFinset_eq_degree, tripartite_degree,
        ← UniqueGamesInstance.unsatDeg_eq_card, tripartite_unsatDeg_zero ht]
      simp [v1]
    · simp only [hv, ↓reduceIte]
      by_cases hpart : v.1 = v1.1
      · simp only [hpart, ↓reduceIte]
        rw [UniqueGamesInstance.unsatDeg_eq_card, UniqueGamesInstance.unsatDeg_eq_card]
        congr 1
        refine Finset.filter_congr fun u hu => ?_
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hu1 : u ≠ v1 := fun h => hu (hpart.trans (congrArg Prod.fst h.symm))
        rw [hsat_iff u hu]; simp [hv, hu1]
      · simp only [hpart, ↓reduceIte]
        have hv1_adj : (tripartiteGraph t).Adj v v1 := hpart
        have hv1_mem : v1 ∈ (tripartiteGraph t).neighborFinset v :=
          (SimpleGraph.mem_neighborFinset (tripartiteGraph t) v v1).mpr hv1_adj
        have hred_sym : isTripartiteRed t v v1 ↔ isTripartiteRed t v1 v := by
          simp only [isTripartiteRed_iff, or_comm]
        rw [UniqueGamesInstance.unsatDeg_eq_card, UniqueGamesInstance.unsatDeg_eq_card]
        have hagree : ((tripartiteGraph t).neighborFinset v \ {v1}).filter
              (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge x v u) =
            ((tripartiteGraph t).neighborFinset v \ {v1}).filter
              (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u) := by
          refine Finset.filter_congr fun u hu => ?_
          rw [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hu
          rw [hsat_iff u hu.1]; simp [hv, hu.2]
        have hsplit : ∀ P : Fin 3 × Fin t → Prop, [DecidablePred P] →
            ((tripartiteGraph t).neighborFinset v).filter P =
            (if P v1 then insert v1 (((tripartiteGraph t).neighborFinset v \ {v1}).filter P)
             else ((tripartiteGraph t).neighborFinset v \ {v1}).filter P) := by
          intro P _; ext u
          by_cases hu : u = v1
          · subst hu; split_ifs with hP <;> simp [hv1_mem, hP]
          · split_ifs <;> simp [hu]
        have hnotmem : ∀ P : Fin 3 × Fin t → Prop, [DecidablePred P] →
            v1 ∉ ((tripartiteGraph t).neighborFinset v \ {v1}).filter P := by
          intro P _ h
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_singleton_self _)
        have hsat0 : (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v v1 ↔
            ¬ isTripartiteRed t v1 v := by
          simp only [UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
            tripartiteCounterexample, hred_sym]
          by_cases hr : isTripartiteRed t v1 v <;> simp [hr]
        have hsatx : (tripartiteCounterexample t).toUG.SatisfiesEdge x v v1 ↔
            isTripartiteRed t v1 v := by
          rw [hsat_iff v1 hv1_adj]; simp [hsat0]
        rw [hsplit (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge x v u),
          hsplit (fun u => ¬ (tripartiteCounterexample t).toUG.SatisfiesEdge (fun _ => 0) v u)]
        by_cases hr : isTripartiteRed t v1 v
        · simp only [hr, hsatx, hsat0, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            Finset.card_insert_of_notMem (hnotmem _), hagree]
          omega
        · simp only [hr, hsatx, hsat0, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            Finset.card_insert_of_notMem (hnotmem _), hagree]
  have hsum := (tripartiteCounterexample t).toUG.sum_unsatDeg x
  have hsum0 := (tripartiteCounterexample t).toUG.sum_unsatDeg (fun _ => 0)
  rw [tripartite_unsatCount_zero ht] at hsum0
  have hsum_eq : ∑ v : Fin 3 × Fin t, (tripartiteCounterexample t).toUG.unsatDeg x v =
      2 * (2 * t + redBlockSize t) := by
    have hs_lt : redBlockSize t < t := by dsimp only [redBlockSize]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1), hdiff v1]
    simp only [↓reduceIte]
    have hsum_er0 : ∑ v ∈ Finset.univ.erase v1,
        (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v = 5 * redBlockSize t := by
      have h1 := Finset.add_sum_erase (s := Finset.univ)
        (f := fun v => (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v)
        (Finset.mem_univ v1)
      have hv1_0 : (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v1 = redBlockSize t := by
        rw [tripartite_unsatDeg_zero ht]; simp [v1]
      omega
    have hsplit_er : ∑ v ∈ Finset.univ.erase v1,
        (tripartiteCounterexample t).toUG.unsatDeg x v + redBlockSize t =
        (∑ v ∈ Finset.univ.erase v1,
          (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v) +
        (2 * t - redBlockSize t) := by
      let redNb := (tripartiteGraph t).neighborFinset v1 |>.filter fun v => isTripartiteRed t v1 v
      let grnNb := (tripartiteGraph t).neighborFinset v1 |>.filter fun v => ¬ isTripartiteRed t v1 v
      have hred_card : redNb.card = redBlockSize t := by
        have hbij : redNb.card =
            (Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).card := by
          refine Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
          · intro v hv
            simp only [redNb, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
              tripartiteGraph_adj_iff, isTripartiteRed_iff, v1] at hv
            rcases hv.2 with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩
            · simp [h1, h2]
            · omega
          · intro u₁ hu₁ u₂ hu₂ heq
            simp only [redNb, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
              tripartiteGraph_adj_iff, isTripartiteRed_iff, v1] at hu₁ hu₂
            rcases hu₁.2 with ⟨_, h1, _, _⟩ | ⟨_, _, h1, _⟩
            · rcases hu₂.2 with ⟨_, h2, _, _⟩ | ⟨_, _, h2, _⟩
              · exact Prod.ext (h1.trans h2.symm) heq
              · omega
            · omega
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            refine ⟨(v1.1 + 1, b), ?_, rfl⟩
            rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff,
              isTripartiteRed_iff]
            exact ⟨fin3_ne_add_one _, Or.inl ⟨rfl, rfl, hb.1, hb.2⟩⟩
        rw [hbij, card_red_interval ht]
      have hgrn_card : grnNb.card = 2 * t - redBlockSize t := by
        have hdisj : Disjoint redNb grnNb := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
        have hu : redNb ∪ grnNb = (tripartiteGraph t).neighborFinset v1 := by
          ext v; simp only [redNb, grnNb, Finset.mem_union, Finset.mem_filter]; tauto
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hu, SimpleGraph.card_neighborFinset_eq_degree, tripartite_degree, hred_card] at hcard
        omega
      have hpt : ∀ v ∈ Finset.univ.erase v1,
          (tripartiteCounterexample t).toUG.unsatDeg x v + (if v ∈ redNb then 1 else 0) =
            (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v +
              (if v ∈ grnNb then 1 else 0) := by
        intro v hv
        have hne : v ≠ v1 := (Finset.mem_erase.mp hv).1
        rw [hdiff v]
        simp only [hne, ↓reduceIte]
        by_cases hpart : v.1 = v1.1
        · have hnr : v ∉ redNb := by
            simp [redNb, SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff, hpart]
          have hng : v ∉ grnNb := by
            simp [grnNb, SimpleGraph.mem_neighborFinset, tripartiteGraph_adj_iff, hpart]
          simp [hpart, hnr, hng]
        · simp only [hpart, ↓reduceIte]
          have hadj : (tripartiteGraph t).Adj v1 v := Ne.symm hpart
          by_cases hr : isTripartiteRed t v1 v
          · have hmemr : v ∈ redNb :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj, hr⟩
            have hnotg : v ∉ grnNb := by simp [grnNb, hr]
            have hpos : 1 ≤ (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) v := by
              rw [tripartite_unsatDeg_zero ht]
              rw [isTripartiteRed_iff] at hr
              rcases hr with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩
              · have hv0 : v.2.val ≠ 0 := by omega
                simp [hv0, h2]
              · simp [v1] at h1
            simp only [hr, ↓reduceIte, hmemr, hnotg, add_zero]
            omega
          · have hnotr : v ∉ redNb := by simp [redNb, hr]
            have hmemg : v ∈ grnNb :=
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj, hr⟩
            simp [hr, hnotr, hmemg]
      have hsum_pt := Finset.sum_congr rfl hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
      have hsr : ∑ v ∈ Finset.univ.erase v1, (if v ∈ redNb then 1 else 0) = redBlockSize t := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (fun v hv => Finset.mem_erase.mpr
            ⟨fun h => by
              subst h
              exact (tripartiteGraph t).loopless.irrefl v1
                ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_filter.mp hv).1),
              Finset.mem_univ v⟩), hred_card]
      have hsg : ∑ v ∈ Finset.univ.erase v1, (if v ∈ grnNb then 1 else 0) =
          2 * t - redBlockSize t := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (fun v hv => Finset.mem_erase.mpr
            ⟨fun h => by
              subst h
              exact (tripartiteGraph t).loopless.irrefl v1
                ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_filter.mp hv).1),
              Finset.mem_univ v⟩), hgrn_card]
      rw [hsr, hsg] at hsum_pt
      exact hsum_pt
    omega
  change (tripartiteCounterexample t).toUG.unsatCount x = 2 * t + redBlockSize t
  omega

/-- For any non-special pivot `p = (i, b₀)` (`b₀ ≥ 1`), any initial label `ℓ : ZMod 2`, and
any plurality rule `tie`, `denseVotingFin` flips ONLY `v₁ = (i + 1, 0)` (zero ties anywhere!),
so `unsatCount = 2 * t + redBlockSize t`. -/
theorem tripartite_denseVotingFin_nonspecial {t : ℕ} (ht : 16 ≤ t)
    {tie : (ZMod 2 → ℕ) → ZMod 2} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {p : Fin 3 × Fin t} (hp0 : p.2.val ≠ 0) (ℓ : ZMod 2) :
    (tripartiteCounterexample t).toUG.denseVotingFin tie p ℓ =
      fun w => if w = (p.1 + 1, ⟨0, by omega⟩) then ℓ + 1 else ℓ := by
  rcases p with ⟨i0, pb⟩
  have ht6 : 6 ≤ t := by omega
  let v1 : Fin 3 × Fin t := (i0 + 1, ⟨0, by omega⟩)
  let v2 : Fin 3 × Fin t := (i0 + 2, ⟨0, by omega⟩)
  have hp_red_only : ∀ u : Fin 3 × Fin t, isTripartiteRed t (i0, pb) u → u = v2 := by
    intro u hr
    rw [isTripartiteRed_iff] at hr
    rcases hr with ⟨h0, _, _, _⟩ | ⟨hu0, hp1, _, _⟩
    · exact (hp0 h0).elim
    · refine Prod.ext ?_ (Fin.ext hu0)
      have h3 : (1 : Fin 3) + 2 = 0 := by decide
      have := congrArg (· + 2) hp1
      simpa [add_assoc, h3] using this.symm
  ext w
  rw [UniqueGamesInstance.denseVotingFin_apply]
  apply (tripartiteCounterexample t).toUG.plurality_eq_of_strict_majority htie
  set voters := UniqueGamesInstance.denseVoters (tripartiteGraph t) (i0, pb) w
  have hvot_eq : voters =
      if w.1 = i0 then (Finset.univ.erase i0) ×ˢ (Finset.univ : Finset (Fin t))
      else insert (i0, pb) ({i0 + 1 + (if w.1 = i0 + 1 then 1 else 0)} ×ˢ
          (Finset.univ : Finset (Fin t))) := by
    rcases w with ⟨wi, wb⟩
    ext ⟨j, b⟩
    simp only [voters, UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff]
    split_ifs with hwp hw1
    · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, hwp]
      exact ⟨fun ⟨h1, _⟩ => Ne.symm h1, fun h1 => ⟨Ne.symm h1, Or.inr (Ne.symm h1)⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, Prod.mk.injEq, hw1]
      constructor
      · rintro ⟨h1, ⟨rfl, rfl⟩ | h2⟩
        · left; exact ⟨rfl, rfl⟩
        · right; fin_cases i0 <;> fin_cases j <;> simp_all
      · rintro (⟨hj, hb⟩ | hj)
        · rw [hj, hb]; exact ⟨fin3_add_one_ne i0, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hj]; refine ⟨?_, Or.inr ?_⟩ <;> (fin_cases i0 <;> decide)
    · have hw2 : wi = i0 + 2 := by fin_cases i0 <;> fin_cases wi <;> simp_all
      simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, Prod.mk.injEq, add_zero, hw2]
      constructor
      · rintro ⟨h1, ⟨rfl, rfl⟩ | h2⟩
        · left; exact ⟨rfl, rfl⟩
        · right; fin_cases i0 <;> fin_cases j <;> simp_all
      · rintro (⟨hj, hb⟩ | hj)
        · rw [hj, hb]; exact ⟨by fin_cases i0 <;> decide, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hj]; refine ⟨?_, Or.inr ?_⟩ <;> (fin_cases i0 <;> decide)
  by_cases hwv1 : w = v1
  · subst hwv1
    simp only [v1, ↓reduceIte]
    have hcard_v : voters.card = t + 1 := by
      have hne : i0 + 1 ≠ i0 := fin3_add_one_ne i0
      rw [hvot_eq]
      simp only [v1, hne, ↓reduceIte]
      have hpnot : (i0, pb) ∉ ({i0 + 1 + 1} ×ˢ (Finset.univ : Finset (Fin t))) := by
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        fin_cases i0 <;> decide
      rw [Finset.card_insert_of_notMem hpnot, Finset.card_product, Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin, one_mul]
    have hsub : (Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).image
        (fun b => (i0 + 2, b)) ⊆
        voters.filter fun u =>
          (tripartiteCounterexample t).toUG.castVote
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u (i0 + 1, ⟨0, by omega⟩) =
            ℓ + 1 := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff, tripartiteGraph_adj_iff]
        exact ⟨by change i0 + 1 ≠ i0 + 2; fin_cases i0 <;> decide,
          Or.inr (by change i0 ≠ i0 + 2; fin_cases i0 <;> decide)⟩
      · rw [tripartite_castVote]
        have hnp : ¬ isTripartiteRed t (i0, pb) (i0 + 2, b) := by
          intro h
          have heq := congrArg (fun x => x.2.val) (hp_red_only _ h)
          dsimp only [v2] at heq; omega
        have hr : isTripartiteRed t (i0 + 2, b) (i0 + 1, ⟨0, by omega⟩) := by
          rw [isTripartiteRed_iff]; right
          exact ⟨rfl, by dsimp only; fin_cases i0 <;> decide, hb.1, hb.2⟩
        simp [hnp, hr]
    have hvc : redBlockSize t ≤
        (tripartiteCounterexample t).toUG.voteCount voters
          ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ)
          (i0 + 1, ⟨0, by omega⟩) (ℓ + 1) := by
      rw [UniqueGamesInstance.voteCount_eq_card]
      have hinj : Function.Injective (fun b : Fin t => (i0 + 2, b)) :=
        fun _ _ h => (Prod.mk.inj h).2
      calc redBlockSize t
          = (Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).card :=
            (card_red_interval ht6).symm
        _ = ((Finset.univ.filter fun b : Fin t => 1 ≤ b.val ∧ b.val ≤ redBlockSize t).image
              (fun b => (i0 + 2, b))).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    rw [hcard_v]; dsimp only [redBlockSize] at hvc; omega
  · dsimp only [v1] at hwv1
    simp only [hwv1, ↓reduceIte]
    have hbad_sub : voters.filter (fun u =>
        (tripartiteCounterexample t).toUG.castVote
          ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u w ≠ ℓ) ⊆
        insert v2 (Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t w u) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hpu : isTripartiteRed t (i0, pb) u
      · left; exact hp_red_only u hpu
      · right
        by_contra hwu
        have huw : ¬ isTripartiteRed t u w := fun h =>
          hwu ((isTripartiteRed_iff t w u).mpr (Or.symm ((isTripartiteRed_iff t u w).mp h)))
        apply hu.2
        rw [tripartite_castVote]
        simp only [hpu, huw, ↓reduceIte]
        ring
    have hred_w : (Finset.univ.filter fun u : Fin 3 × Fin t => isTripartiteRed t w u).card =
        (tripartiteCounterexample t).toUG.unsatDeg (fun _ => 0) w := by
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
        tripartiteGraph_adj_iff, UniqueGamesInstance.satisfiesEdge_iff,
        LinearEqInstance.toUG_π_apply, tripartiteCounterexample]
      constructor
      · intro hr
        have hadj : w.1 ≠ u.1 := by
          rw [isTripartiteRed_iff] at hr
          rcases hr with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
          · rw [h1]; exact fin3_ne_add_one w.1
          · rw [h1]; exact fin3_add_one_ne u.1
        exact ⟨hadj, by simp [hr]⟩
      · rintro ⟨_, hns⟩; by_contra hnr; simp [hnr] at hns
    have hgood_plus_bad :
        (tripartiteCounterexample t).toUG.voteCount voters
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) w ℓ +
          (voters.filter fun u =>
            (tripartiteCounterexample t).toUG.castVote
              ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u w ≠ ℓ).card =
          voters.card := by
      rw [UniqueGamesInstance.voteCount_eq_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2 h1
    by_cases hwp : w.1 = i0
    · have hcard_v : voters.card = 2 * t := by
        rw [hvot_eq]; simp only [hwp, ↓reduceIte]
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      have hbad_le : (voters.filter fun u =>
          (tripartiteCounterexample t).toUG.castVote
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u w ≠ ℓ).card ≤
          redBlockSize t + 1 := by
        have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_insert_le _ _)
        rw [hred_w, tripartite_unsatDeg_zero ht6] at h1
        split_ifs at h1 <;> dsimp only [redBlockSize] at h1 ⊢ <;> omega
      dsimp only [redBlockSize] at hbad_le
      omega
    · have hcard_v : voters.card = t + 1 := by
        rw [hvot_eq]; simp only [hwp, ↓reduceIte]
        split_ifs with hw1
        · have hpnot : (i0, pb) ∉ ({i0 + 1 + 1} ×ˢ (Finset.univ : Finset (Fin t))) := by
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
            fin_cases i0 <;> decide
          rw [Finset.card_insert_of_notMem hpnot, Finset.card_product, Finset.card_singleton,
            Finset.card_univ, Fintype.card_fin, one_mul]
        · have hpnot : (i0, pb) ∉ ({i0 + 1 + 0} ×ˢ (Finset.univ : Finset (Fin t))) := by
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
            fin_cases i0 <;> decide
          rw [Finset.card_insert_of_notMem hpnot, Finset.card_product, Finset.card_singleton,
            Finset.card_univ, Fintype.card_fin, one_mul]
      have hbad_le2 : (voters.filter fun u =>
          (tripartiteCounterexample t).toUG.castVote
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u w ≠ ℓ).card ≤ 2 := by
        by_cases hwv2 : w = v2
        · subst hwv2
          have hsub2 : voters.filter (fun u =>
              (tripartiteCounterexample t).toUG.castVote
                ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u v2 ≠ ℓ) ⊆
              {(i0, pb)} := by
            intro ⟨ui, ub⟩ hu
            simp only [Finset.mem_filter, Finset.mem_singleton] at hu ⊢
            by_contra hup
            have hu_v := (UniqueGamesInstance.mem_denseVoters (tripartiteGraph t)).mp hu.1
            have hu1 : ui = i0 + 1 := by
              have hne1 : ui ≠ i0 := by
                rcases hu_v.2 with heq | hpadj
                · exact (hup heq).elim
                · exact Ne.symm hpadj
              have hne2 : ui ≠ i0 + 2 := Ne.symm hu_v.1
              fin_cases i0 <;> fin_cases ui <;> simp_all
            have hnp : ¬ isTripartiteRed t (i0, pb) (ui, ub) := fun h => by
              have := congrArg Prod.fst (hp_red_only (ui, ub) h)
              rw [hu1] at this; dsimp only [v2] at this
              fin_cases i0 <;> simp at this
            have hnw : ¬ isTripartiteRed t (ui, ub) v2 := by
              rw [isTripartiteRed_iff]
              rintro (⟨_, _, h1, _⟩ | ⟨_, h1, _, _⟩)
              · dsimp only [v2] at h1; omega
              · rw [hu1] at h1; dsimp only [v2] at h1
                fin_cases i0 <;> simp at h1
            apply hu.2
            rw [tripartite_castVote]; simp only [hnp, hnw, ↓reduceIte]; ring
          exact (Finset.card_le_card hsub2).trans (by simp)
        · have hw0 : w.2.val ≠ 0 := by
            intro h0
            rcases w with ⟨wi, wb⟩
            have hpart : wi = i0 + 1 ∨ wi = i0 + 2 := by
              fin_cases i0 <;> fin_cases wi <;> simp_all
            rcases hpart with h1 | h2
            · exact hwv1 (Prod.ext h1 (Fin.ext h0))
            · exact hwv2 (Prod.ext h2 (Fin.ext h0))
          have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_insert_le _ _)
          rw [hred_w, tripartite_unsatDeg_zero ht6] at h1
          simp only [hw0, ↓reduceIte] at h1
          split_ifs at h1 <;> omega
      omega

/-- For any special pivot `p = (i, 0)`, `denseVotingFin` flips all `t - 1` non-special vertices
of part `i + 2` while keeping all `t - 1` non-special vertices of part `i + 1` unflipped, so
`unsatCount ≥ (t - 1)^2`. -/
theorem tripartite_denseVotingFin_special_ge {t : ℕ} (ht : 16 ≤ t)
    {tie : (ZMod 2 → ℕ) → ZMod 2} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {p : Fin 3 × Fin t} (hp0 : p.2.val = 0) (ℓ : ZMod 2) :
    (t - 1) ^ 2 ≤
      (tripartiteCounterexample t).toUG.unsatCount
        ((tripartiteCounterexample t).toUG.denseVotingFin tie p ℓ) := by
  rcases p with ⟨i0, pb⟩
  have ht6 : 6 ≤ t := by omega
  let fin := (tripartiteCounterexample t).toUG.denseVotingFin tie (i0, pb) ℓ
  have hpart2 : ∀ b : Fin t, 1 ≤ b.val → fin (i0 + 2, b) = ℓ + 1 := by
    intro b hb
    dsimp only [fin]
    rw [UniqueGamesInstance.denseVotingFin_apply]
    apply (tripartiteCounterexample t).toUG.plurality_eq_of_strict_majority htie
    set voters := UniqueGamesInstance.denseVoters (tripartiteGraph t) (i0, pb) (i0 + 2, b)
    have hcard_v : voters.card = t + 1 := by
      have hvot : voters = insert (i0, pb) ({i0 + 1} ×ˢ (Finset.univ : Finset (Fin t))) := by
        ext ⟨j, c⟩
        simp only [voters, UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff,
          Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, ⟨rfl, rfl⟩ | h2⟩
          · left; exact ⟨rfl, rfl⟩
          · right; fin_cases i0 <;> fin_cases j <;> simp_all
        · rintro (⟨hj, hc⟩ | hj)
          · rw [hj, hc]; exact ⟨by fin_cases i0 <;> decide, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hj]; exact ⟨by fin_cases i0 <;> decide, Or.inr (by fin_cases i0 <;> decide)⟩
      have hpnot : (i0, pb) ∉ ({i0 + 1} ×ˢ (Finset.univ : Finset (Fin t))) := by
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        exact fin3_ne_add_one i0
      rw [hvot, Finset.card_insert_of_notMem hpnot, Finset.card_product, Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin, one_mul]
    have hsub : (Finset.univ.filter fun c : Fin t => 1 ≤ c.val ∧ c.val ≤ redBlockSize t).image
        (fun c => (i0 + 1, c)) ⊆
        voters.filter fun u =>
          (tripartiteCounterexample t).toUG.castVote
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u (i0 + 2, b) = ℓ + 1 := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff, tripartiteGraph_adj_iff]
        exact ⟨by change i0 + 2 ≠ i0 + 1; fin_cases i0 <;> decide,
          Or.inr (by change i0 ≠ i0 + 1; fin_cases i0 <;> decide)⟩
      · rw [tripartite_castVote]
        have hpu : isTripartiteRed t (i0, pb) (i0 + 1, c) := by
          rw [isTripartiteRed_iff]; left; exact ⟨hp0, rfl, hc.1, hc.2⟩
        have hnw : ¬ isTripartiteRed t (i0 + 1, c) (i0 + 2, b) := by
          rw [isTripartiteRed_iff]
          rintro (⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩) <;> (dsimp only at h0; omega)
        simp [hpu, hnw]
    have hvc : redBlockSize t ≤
        (tripartiteCounterexample t).toUG.voteCount voters
          ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) (i0 + 2, b) (ℓ + 1) := by
      rw [UniqueGamesInstance.voteCount_eq_card]
      have hinj : Function.Injective (fun c : Fin t => (i0 + 1, c)) :=
        fun _ _ h => (Prod.mk.inj h).2
      calc redBlockSize t
          = (Finset.univ.filter fun c : Fin t => 1 ≤ c.val ∧ c.val ≤ redBlockSize t).card :=
            (card_red_interval ht6).symm
        _ = _ := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    rw [hcard_v]; dsimp only [redBlockSize] at hvc; omega
  have hpart1 : ∀ c : Fin t, 1 ≤ c.val → fin (i0 + 1, c) = ℓ := by
    intro c hc
    dsimp only [fin]
    rw [UniqueGamesInstance.denseVotingFin_apply]
    apply (tripartiteCounterexample t).toUG.plurality_eq_of_strict_majority htie
    set voters := UniqueGamesInstance.denseVoters (tripartiteGraph t) (i0, pb) (i0 + 1, c)
    have hcard_v : voters.card = t + 1 := by
      have hvot : voters = insert (i0, pb) ({i0 + 2} ×ˢ (Finset.univ : Finset (Fin t))) := by
        ext ⟨j, d⟩
        simp only [voters, UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff,
          Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, ⟨rfl, rfl⟩ | h2⟩
          · left; exact ⟨rfl, rfl⟩
          · right; fin_cases i0 <;> fin_cases j <;> simp_all
        · rintro (⟨hj, hd⟩ | hj)
          · rw [hj, hd]; exact ⟨by fin_cases i0 <;> decide, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hj]; exact ⟨by fin_cases i0 <;> decide, Or.inr (by fin_cases i0 <;> decide)⟩
      have hpnot : (i0, pb) ∉ ({i0 + 2} ×ˢ (Finset.univ : Finset (Fin t))) := by
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        fin_cases i0 <;> decide
      rw [hvot, Finset.card_insert_of_notMem hpnot, Finset.card_product, Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin, one_mul]
    have hsub : (Finset.univ : Finset (Fin t)).image (fun d => (i0 + 2, d)) ⊆
        voters.filter fun u =>
          (tripartiteCounterexample t).toUG.castVote
            ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) u (i0 + 1, c) = ℓ := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨d, _, rfl⟩ := hu
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [UniqueGamesInstance.mem_denseVoters, tripartiteGraph_adj_iff, tripartiteGraph_adj_iff]
        exact ⟨by change i0 + 1 ≠ i0 + 2; fin_cases i0 <;> decide,
          Or.inr (by change i0 ≠ i0 + 2; fin_cases i0 <;> decide)⟩
      · rw [tripartite_castVote]
        have hnp : ¬ isTripartiteRed t (i0, pb) (i0 + 2, d) := by
          rw [isTripartiteRed_iff]
          rintro (⟨_, h1, _, _⟩ | ⟨_, _, h1, _⟩)
          · dsimp only at h1; fin_cases i0 <;> simp at h1
          · dsimp only at hp0 h1; omega
        have hnu : ¬ isTripartiteRed t (i0 + 2, d) (i0 + 1, c) := by
          rw [isTripartiteRed_iff]
          rintro (⟨_, h1, _, _⟩ | ⟨h0, _, _, _⟩)
          · fin_cases i0 <;> simp at h1
          · dsimp only at h0; omega
        simp [hnp, hnu]
    have hvc : t ≤
        (tripartiteCounterexample t).toUG.voteCount voters
          ((tripartiteCounterexample t).toUG.pivotAssign (i0, pb) ℓ) (i0 + 1, c) ℓ := by
      rw [UniqueGamesInstance.voteCount_eq_card]
      have hinj : Function.Injective (fun d : Fin t => (i0 + 2, d)) :=
        fun _ _ h => (Prod.mk.inj h).2
      calc t = (Finset.univ : Finset (Fin t)).card := by simp
        _ = ((Finset.univ : Finset (Fin t)).image (fun d => (i0 + 2, d))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    rw [hcard_v]; omega
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  let nz := Finset.univ.filter fun b : Fin t => 1 ≤ b.val
  have hnz_card : nz.card = t - 1 := by
    have h0 : (⟨0, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
    have heq : nz = Finset.univ.erase ⟨0, by omega⟩ := by
      ext b
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      constructor <;> intro h <;> omega
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
  have hle : (nz ×ˢ nz).card ≤ ((tripartiteCounterexample t).toUG.unsatEdges fin).card := by
    refine Finset.card_le_card_of_injOn
      (fun cb : Fin t × Fin t => s((i0 + 1, cb.1), (i0 + 2, cb.2)))
      (fun cb hcb => ?_) (fun cb₁ _ cb₂ _ heq => ?_)
    · simp only [Finset.mem_coe, Finset.mem_product, nz, Finset.mem_filter, Finset.mem_univ,
        true_and] at hcb
      simp only [Finset.mem_coe, UniqueGamesInstance.mem_unsatEdges, mem_edgeFinset,
        UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
        tripartiteCounterexample]
      have hnr : ¬ isTripartiteRed t (i0 + 1, cb.1) (i0 + 2, cb.2) := by
        rw [isTripartiteRed_iff]
        rintro (⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩) <;> (dsimp only at h0; omega)
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, tripartiteGraph_adj_iff]; dsimp only; fin_cases i0 <;> decide
      · simp only [hnr, ↓reduceIte]
        rw [hpart2 cb.2 hcb.2, hpart1 cb.1 hcb.1, sub_zero]
        intro h
        have : (1 : ZMod 2) = 0 := by
          have := congrArg (· - ℓ) h
          simp at this
        exact absurd this (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
      · have := (Prod.mk.inj h1).1
        fin_cases i0 <;> simp at this
  rw [Finset.card_product, hnz_card, ← sq] at hle
  exact hle

/-- **Exact output value of the Everywhere-Dense Voting Algorithm on `tripartiteCounterexample t`**:
for every `t ≥ 16` and every plurality rule `tie`, `denseVotingBestVal = 2 * t + redBlockSize t`. -/
theorem tripartite_denseVotingBestVal {t : ℕ} (ht : 16 ≤ t)
    {tie : (ZMod 2 → ℕ) → ZMod 2} (htie : UniqueGamesInstance.IsPluralityRule tie) :
    (tripartiteCounterexample t).toUG.denseVotingBestVal tie = 2 * t + redBlockSize t := by
  have ht6 : 6 ≤ t := by omega
  let p0 : Fin 3 × Fin t := (0, ⟨1, by omega⟩)
  have hle : (tripartiteCounterexample t).toUG.denseVotingBestVal tie ≤ 2 * t + redBlockSize t := by
    refine ((tripartiteCounterexample t).toUG.denseVotingBestVal_le tie p0 0).trans_eq ?_
    rw [tripartite_denseVotingFin_nonspecial ht htie (by simp [p0] : p0.2.val ≠ 0) 0]
    exact tripartite_unsatCount_single_flip ht6 p0.1 0
  have hge : 2 * t + redBlockSize t ≤ (tripartiteCounterexample t).toUG.denseVotingBestVal tie := by
    have : Nonempty (Fin 3 × Fin t) := ⟨p0⟩
    obtain ⟨p, ℓ, hp⟩ := (tripartiteCounterexample t).toUG.exists_denseVotingBestVal tie
    rw [← hp]
    by_cases hp0 : p.2.val = 0
    · have hsp := tripartite_denseVotingFin_special_ge ht htie hp0 ℓ
      have hquad : 2 * t + redBlockSize t ≤ (t - 1) ^ 2 := by
        dsimp only [redBlockSize]
        have h1 : t = (t - 1) + 1 := by omega
        have h2 : 2 * (t / 2) ≤ t := by omega
        nlinarith
      exact hquad.trans hsp
    · rw [tripartite_denseVotingFin_nonspecial ht htie hp0 ℓ,
        tripartite_unsatCount_single_flip ht6 p.1 ℓ]
  exact le_antisymm hle hge

/-- **Standing-hypothesis non-vacuity witness** for Section 3.5 / Appendix B:
on `tripartiteCounterexample 200` (`n = 600`, `q = 2`, `δ = 1/3`), all standing hypotheses of
Theorem 3.9 and Appendix B hold simultaneously (`δ ∈ (0, 1/2)`, `0 < ε < 1/2`, `ε + δ < 1/2`,
`(1 - ε)`-satisfiable, `(1 - δ)`-everywhere-dense, and a plurality rule exists). -/
theorem tripartite_nonvacuity :
    let I := (tripartiteCounterexample 200).toUG
    let m := (tripartiteGraph 200).edgeFinset.card
    let ε : ℝ := (I.optVal : ℝ) / (m : ℝ)
    let δ : ℝ := 1 / 3
    0 < δ ∧ δ < 1 / 2 ∧ 0 < ε ∧ ε < 1 / 2 ∧ ε + δ < 1 / 2 ∧
    IsEverywhereDense (tripartiteGraph 200) δ ∧
    I.IsEpsSatisfiable ε ∧
    ∃ tie : (ZMod 2 → ℕ) → ZMod 2, UniqueGamesInstance.IsPluralityRule tie := by
  dsimp only
  have hopt : (tripartiteCounterexample 200).toUG.optVal = 306 := by
    rw [tripartite_optVal (by omega)]; rfl
  have hm : (tripartiteGraph 200).edgeFinset.card = 120000 := by
    rw [tripartite_card_edges]; norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, tripartite_isEverywhereDense 200, ?_,
    UniqueGamesInstance.exists_pluralityRule⟩
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm]; norm_num
  · rw [UniqueGamesInstance.isEpsSatisfiable_iff, hopt, hm]; norm_num

/-- **Case-2 Refutation of Claim B.4** (`\label{L:chargesdense}`, `main.tex:1245–1248`):
on `tripartiteCounterexample 40` (`n = 120`, `δ = 1/3`, `OPT ≡ 0`, pivot `p = (0, 39)` with
`r = 0 ≤ ε * d(p)`), vertex `v₁ = (1, 0)` is flipped under every plurality rule `tie`, and its
exact net charge is `36`, violating BOTH `charge(v₁) ≤ 2 * r + f` (where `2 * r + f = 2`) AND
`charge(v₁) ≤ 2 * ε * (n - 1) + ε * ν * n` (which is `< 15`). -/
theorem refute_dense_charges {tie : (ZMod 2 → ℕ) → ZMod 2}
    (htie : UniqueGamesInstance.IsPluralityRule tie) :
    let t := 40
    let I := (tripartiteCounterexample t).toUG
    let G := tripartiteGraph t
    let opt : Fin 3 × Fin t → ZMod 2 := fun _ => 0
    let p : Fin 3 × Fin t := (0, ⟨39, by omega⟩)
    let v1 : Fin 3 × Fin t := (1, ⟨0, by omega⟩)
    let ε : ℝ := (I.optVal : ℝ) / (G.edgeFinset.card : ℝ)
    let δ : ℝ := 1 / 3
    let ν : ℝ := 2 / (1 - 2 * ε - 2 * δ)
    let fin := I.denseVotingFin tie p 0
    IsEverywhereDense G δ ∧
    I.unsatCount opt = I.optVal ∧
    (I.unsatDeg opt p : ℝ) ≤ ε * (G.degree p : ℝ) ∧
    fin v1 ≠ opt v1 ∧
    2 * ε * ((Fintype.card (Fin 3 × Fin t) : ℝ) - 1) +
      ε * ν * (Fintype.card (Fin 3 × Fin t) : ℝ) <
      (densePosCharge I opt fin v1 : ℝ) - (denseNegChargeUnique I opt fin v1 : ℝ) := by
  dsimp only
  let p : Fin 3 × Fin 40 := (0, ⟨39, by omega⟩)
  let v1 : Fin 3 × Fin 40 := (1, ⟨0, by omega⟩)
  have hopt : (tripartiteCounterexample 40).toUG.optVal = 66 := by
    rw [tripartite_optVal (by omega)]; rfl
  have hopt0 : (tripartiteCounterexample 40).toUG.unsatCount (fun _ => 0) = 66 := by
    rw [tripartite_unsatCount_zero (by omega)]; rfl
  have hm : (tripartiteGraph 40).edgeFinset.card = 4800 := by
    rw [tripartite_card_edges]; norm_num
  have hdegp : (tripartiteCounterexample 40).toUG.unsatDeg (fun _ => 0) p = 0 := by
    rw [tripartite_unsatDeg_zero (by omega)]; decide
  have hfin : (tripartiteCounterexample 40).toUG.denseVotingFin tie p 0 =
      fun w => if w = v1 then 1 else 0 := by
    simpa [p, v1] using tripartite_denseVotingFin_nonspecial (t := 40) (by omega) htie
      (p := p) (by decide) 0
  have hval : (tripartiteCounterexample 40).toUG.unsatCount
      ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0) = 102 := by
    rw [hfin]
    have h := tripartite_unsatCount_single_flip (t := 40) (by omega) 0 0
    simpa [v1, redBlockSize] using h
  have hchg : (densePosCharge (tripartiteCounterexample 40).toUG (fun _ => 0)
      ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0) v1 : ℤ) -
      (denseNegChargeUnique (tripartiteCounterexample 40).toUG (fun _ => 0)
      ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0) v1 : ℤ) ≥ 36 := by
    have hsum := dense_unsatCount_sub_le_sum_charges (tripartiteCounterexample 40).toUG
      (fun _ => 0) ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0)
    dsimp only at hsum
    have hfl_eq : (Finset.univ.filter fun w : Fin 3 × Fin 40 =>
        (tripartiteCounterexample 40).toUG.denseVotingFin tie p 0 w ≠ 0) = {v1} := by
      ext w
      rw [hfin, Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      by_cases hw : w = v1 <;> simp [hw]
    rw [hfl_eq, Finset.sum_singleton, hval, hopt0] at hsum
    omega
  refine ⟨tripartite_isEverywhereDense 40, hopt0.trans hopt.symm, ?_, ?_, ?_⟩
  · rw [hdegp, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [hfin]; simp [v1]
  · have hchgR : (36 : ℝ) ≤
        (densePosCharge (tripartiteCounterexample 40).toUG (fun _ => 0)
          ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0) v1 : ℝ) -
        (denseNegChargeUnique (tripartiteCounterexample 40).toUG (fun _ => 0)
          ((tripartiteCounterexample 40).toUG.denseVotingFin tie p 0) v1 : ℝ) := by
      exact_mod_cast hchg
    rw [hopt, hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith [show 2 * ((66 : ℝ) / 4800) * ((3 * 40 : ℝ) - 1) +
      ((66 : ℝ) / 4800) * (2 / (1 - 2 * ((66 : ℝ) / 4800) - 2 * (1 / 3))) * (3 * 40 : ℝ) < 36 by
      norm_num]

/-- **Case-2 Refutation of Claim B.5** (`main.tex:1303–1306`) and **Lemma B.1**
(`\label{L:mainlemmadense}`, `main.tex:1144–1149`): on `tripartiteCounterexample 200`
(`n = 600`, `δ = 1/3`, `ε = 306 / 120000`, `ε + δ < 1/2`), for every plurality rule `tie`,
the Everywhere-Dense Voting Algorithm outputs `VAL = 502`, violating both Claim B.5 and
Lemma B.1. -/
theorem refute_dense_main_lemma {tie : (ZMod 2 → ℕ) → ZMod 2}
    (htie : UniqueGamesInstance.IsPluralityRule tie) :
    let t := 200
    let I := (tripartiteCounterexample t).toUG
    let G := tripartiteGraph t
    let ε : ℝ := (I.optVal : ℝ) / (G.edgeFinset.card : ℝ)
    let δ : ℝ := 1 / 3
    let ν : ℝ := 2 / (1 - 2 * ε - 2 * δ)
    IsEverywhereDense G δ ∧
    0 < ε ∧ ε + δ < 1 / 2 ∧
    (I.optVal : ℝ) * (1 + 2 * ν * (2 + ν) * ε / (1 - δ)) < (I.denseVotingBestVal tie : ℝ) ∧
    (I.optVal : ℝ) * (2 * ε * ν * (2 + ν) / (1 - δ)) +
      ε ^ 2 * ν ^ 2 * (Fintype.card (Fin 3 × Fin t) : ℝ) <
      (I.denseVotingBestVal tie : ℝ) - (I.optVal : ℝ) := by
  dsimp only
  have hopt : (tripartiteCounterexample 200).toUG.optVal = 306 := by
    rw [tripartite_optVal (by omega)]; rfl
  have hm : (tripartiteGraph 200).edgeFinset.card = 120000 := by
    rw [tripartite_card_edges]; norm_num
  have hval : (tripartiteCounterexample 200).toUG.denseVotingBestVal tie = 502 := by
    rw [tripartite_denseVotingBestVal (by omega) htie]; rfl
  refine ⟨tripartite_isEverywhereDense 200, ?_, ?_, ?_, ?_⟩
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm, hval]; norm_num
  · rw [hopt, hm, hval, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- **Case-2 Refutation of Theorem 3.9** (`\label{T:maindense}`, `main.tex:859–865`):
no function `c : ℝ → ℝ` with any finite right limit `L` at `0` (in particular `L = 16`) can make
the claimed bound `VAL ≤ m * (ε + c ε * ε^2) / (1 - δ)` hold across all `(1 - ε)`-satisfiable,
`(1 - δ)`-everywhere-dense instances of `\UG` (`0 ≤ ε < 1/2`, even restricted to `δ = 1/3 < 1/2`,
`q = 2`, cyclic linear constraints, and every plurality tie-breaking rule). -/
theorem refute_dense_main_theorem (c : ℝ → ℝ) (L : ℝ) (hc : Tendsto c (𝓝[≥] 0) (𝓝 L)) :
    ∃ (t : ℕ) (ε : ℝ),
      16 ≤ t ∧ 0 < ε ∧ ε < 1 / 2 ∧
      IsEverywhereDense (tripartiteGraph t) (1 / 3) ∧
      (tripartiteCounterexample t).toUG.IsEpsSatisfiable ε ∧
      ∀ (tie : (ZMod 2 → ℕ) → ZMod 2), UniqueGamesInstance.IsPluralityRule tie →
        ((tripartiteGraph t).edgeFinset.card : ℝ) * (ε + c ε * ε ^ 2) / (1 - (1 / 3 : ℝ)) <
          ((tripartiteCounterexample t).toUG.denseVotingBestVal tie : ℝ) := by
  have hnear : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), c ε < |L| + 1 := by
    have hlt : L < |L| + 1 := by linarith [le_abs_self L]
    exact hc.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨η, hη_pos, hη⟩ := hnear
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max 10 (1 / η)) (16 + 10 * (|L| + 1)))
  let t : ℕ := 2 * k
  have hk10 : (10 : ℝ) < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_nat : 11 ≤ k := by
    by_contra hlt
    have : (k : ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
    linarith
  have ht16 : 16 ≤ t := by dsimp only [t]; omega
  let m : ℕ := (tripartiteGraph t).edgeFinset.card
  let opt : ℕ := (tripartiteCounterexample t).toUG.optVal
  let ε : ℝ := (opt : ℝ) / (m : ℝ)
  have hm_eq : m = 3 * t ^ 2 := tripartite_card_edges t
  have hopt_eq : opt = 3 * (k + 2) := by
    have h := tripartite_optVal ht16
    have hs : redBlockSize t = k + 2 := by dsimp only [redBlockSize, t]; omega
    rw [show opt = (tripartiteCounterexample t).toUG.optVal from rfl, h, hs]
  have hε_eq : ε = ((k : ℝ) + 2) / (4 * (k : ℝ) ^ 2) := by
    dsimp only [ε]
    rw [hopt_eq, hm_eq]
    dsimp only [t]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_lt_half : ε < 1 / 2 := by
    rw [hε_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  have hε_lt_η : ε < η := by
    have h1 : 1 / η < (k : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have h2 : ε < 1 / (k : ℝ) := by
      rw [hε_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / (k : ℝ) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith
    exact h2.trans h3
  have hc_bd : c ε < |L| + 1 := by
    apply hη
    · rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt_η
    · exact hε_pos.le
  refine ⟨t, ε, ht16, hε_pos, hε_lt_half, tripartite_isEverywhereDense t, ?_, ?_⟩
  · rw [UniqueGamesInstance.isEpsSatisfiable_iff]
    dsimp only [ε, opt, m]
    have hm_pos : (0 : ℝ) < ((tripartiteGraph t).edgeFinset.card : ℝ) := by
      rw [tripartite_card_edges]; positivity
    rw [div_mul_cancel₀ _ hm_pos.ne']
  · intro tie htie
    have hval : (tripartiteCounterexample t).toUG.denseVotingBestVal tie = 5 * k + 2 := by
      rw [tripartite_denseVotingBestVal ht16 htie]
      have hs : redBlockSize t = k + 2 := by dsimp only [redBlockSize, t]; omega
      rw [hs]; dsimp only [t]; omega
    rw [hval, show (tripartiteGraph t).edgeFinset.card = 12 * k ^ 2 by
      rw [tripartite_card_edges]; dsimp only [t]; ring]
    have hbound1 : 12 * (k : ℝ) ^ 2 * (ε + c ε * ε ^ 2) / (1 - (1 / 3 : ℝ)) ≤
        (9 / 2 : ℝ) * ((k : ℝ) + 2) +
          (9 / 2 : ℝ) * (|L| + 1) * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2)) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hpart1 : 12 * (k : ℝ) ^ 2 * ε / (1 - (1 / 3 : ℝ)) = (9 / 2 : ℝ) * ((k : ℝ) + 2) := by
        rw [hε_eq]; field_simp; ring
      have hpart2 : 12 * (k : ℝ) ^ 2 * (c ε * ε ^ 2) / (1 - (1 / 3 : ℝ)) =
          (9 / 2 : ℝ) * c ε * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2)) := by
        have hsq : 12 * (k : ℝ) ^ 2 * ε ^ 2 / (1 - (1 / 3 : ℝ)) =
            (9 / 2 : ℝ) * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2)) := by
          rw [hε_eq]; field_simp; ring
        calc 12 * (k : ℝ) ^ 2 * (c ε * ε ^ 2) / (1 - (1 / 3 : ℝ))
            = c ε * (12 * (k : ℝ) ^ 2 * ε ^ 2 / (1 - (1 / 3 : ℝ))) := by ring
          _ = c ε * ((9 / 2 : ℝ) * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2))) := by rw [hsq]
          _ = (9 / 2 : ℝ) * c ε * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2)) := by ring
      rw [mul_add, add_div, hpart1, hpart2]
      have hfac_nn : 0 ≤ (9 / 2 : ℝ) * (((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2)) := by positivity
      nlinarith
    have hfrac_le1 : ((k : ℝ) + 2) ^ 2 / (4 * (k : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hk_big : 16 + 10 * (|L| + 1) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hL_nn : 0 ≤ |L| + 1 := by positivity
    push_cast
    nlinarith

end TripartiteCounterexample

end Papers.arxiv_2110_11851
