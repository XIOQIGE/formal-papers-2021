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

public import Papers.arxiv_2110_11851.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Everywhere-Dense Voting Analysis (`arXiv:2110.11851`, Section 3.5 & Sound Appendix B Claims)

This module formalizes the sound definitions, upstream claims, and repaired bounds of
Section 3.5 and Appendix B of Méot, de Mesmay, Mühlenthaler, and Newman,
*Voting algorithms for unique games on complete graphs* (`arXiv:2110.11851`, `main.tex:809–865,
1094–1324`):

- **Sound upstream claims (proved unconditionally)**:
  - `IsEverywhereDense`: every vertex has degree `≥ (1 - δ) * (n - 1)` (`main.tex:812–814`).
  - **Claim B.2** (`\label{L:flipsdense}`, `main.tex:1193–1206`):
    `dense_not_flipped_of_not_flippable` and `dense_pivot_not_flipped`.
  - **Claim B.3** (`\label{L:countdense}`, `main.tex:1209–1232`): `dense_card_flippable_le`.
- **Repaired dense charge & output bounds** (accounting for green edges to abstaining neighbors,
  whose omission at `main.tex:1278–1279` invalidates Theorem 3.9, Lemma B.1, Claim B.4, and
  Claim B.5; see `DenseCounterexample.lean` for the Case-2 refutations):
  - `dense_charge_le_repaired`: `charge(v) ≤ 2r + f + (n - 1 - d(p))`.
  - `dense_val_sub_opt_le_repaired`:
    `VAL - OPT_val ≤ OPT_val * (2ν(δ + (2 + ν)ε) / (1 - δ)) + ε²ν²n`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph

/-! ### Everywhere-Dense Graphs and Sound Appendix B Claims (B.2 & B.3) -/

section DenseBasics

variable {V : Type*} [Fintype V]

/-- A graph `G` is everywhere `(1 - δ)`-dense (`main.tex:812–814`) if every vertex has degree
at least `(1 - δ) * (n - 1)`. -/
def IsEverywhereDense (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ) : Prop :=
  ∀ v : V, (1 - δ) * ((Fintype.card V : ℝ) - 1) ≤ (G.degree v : ℝ)

variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Q : Type*} [DecidableEq Q]

theorem isEverywhereDense_iff (δ : ℝ) :
    IsEverywhereDense G δ ↔ ∀ v : V, (1 - δ) * ((Fintype.card V : ℝ) - 1) ≤ (G.degree v : ℝ) := by
  rfl

/-- In an everywhere `(1 - δ)`-dense graph, the number of edges satisfies
`m ≥ (1 - δ) * n * (n - 1) / 2` (`main.tex:1323`). -/
theorem card_edges_ge_of_everywhereDense {δ : ℝ} (hdense : IsEverywhereDense G δ) :
    (1 - δ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ≤
      (G.edgeFinset.card : ℝ) := by
  have hsum : ∑ _v : V, (1 - δ) * ((Fintype.card V : ℝ) - 1) ≤ ∑ v : V, (G.degree v : ℝ) :=
    Finset.sum_le_sum fun v _ => hdense v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges] at hsum
  push_cast at hsum
  linarith

/-- Positive charges assigned to a flipped vertex `v` in graph `G`: incident green edges in `G`
that become unsatisfied in `fin`. -/
def densePosCharge (I : UniqueGamesInstance V G Q) (opt fin : V → Q) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u =>
    I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u).card

/-- Negative charges uniquely assigned to a flipped vertex `v` in graph `G`: incident red edges
in `G` whose other endpoint `u` is NOT flipped and that become satisfied in `fin`. -/
def denseNegChargeUnique (I : UniqueGamesInstance V G Q) (opt fin : V → Q) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u =>
    fin u = opt u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.SatisfiesEdge fin v u).card

/-- Exact net-change charging inequality on any simple graph `G`. -/
theorem dense_unsatCount_sub_le_sum_charges (I : UniqueGamesInstance V G Q) (opt fin : V → Q) :
    let flipped := Finset.univ.filter fun v : V => fin v ≠ opt v
    (I.unsatCount fin : ℤ) - (I.unsatCount opt : ℤ) ≤
      ∑ v ∈ flipped,
        ((densePosCharge I opt fin v : ℤ) - (denseNegChargeUnique I opt fin v : ℤ)) := by
  classical
  intro flipped
  let greenBad := (I.satEdges opt).filter fun e => ¬ I.SatisfiesSym2 fin e
  let redGood := (I.unsatEdges opt).filter fun e => I.SatisfiesSym2 fin e
  have hdiff : (I.unsatCount fin : ℤ) - (I.unsatCount opt : ℤ) =
      (greenBad.card : ℤ) - (redGood.card : ℤ) := by
    have h1 : I.unsatEdges fin = (I.unsatEdges opt \ redGood) ∪ greenBad := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, greenBad, redGood, Finset.mem_filter,
        UniqueGamesInstance.mem_unsatEdges, UniqueGamesInstance.mem_satEdges]
      tauto
    have hdisj1 : Disjoint (I.unsatEdges opt \ redGood) greenBad := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_sdiff, UniqueGamesInstance.mem_unsatEdges] at he1
      simp only [greenBad, Finset.mem_filter, UniqueGamesInstance.mem_satEdges] at he2
      exact he1.1.2 he2.1.2
    have hsub : redGood ⊆ I.unsatEdges opt := Finset.filter_subset _ _
    have hcard : I.unsatCount fin = (I.unsatCount opt - redGood.card) + greenBad.card := by
      rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, h1,
        Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hsub,
        ← UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    have hle : redGood.card ≤ I.unsatCount opt := by
      rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
      exact Finset.card_le_card hsub
    omega
  have hgreen : greenBad.card ≤ ∑ v ∈ flipped, densePosCharge I opt fin v := by
    simp_rw [densePosCharge]
    rw [← Finset.card_sigma]
    have hsub : greenBad ⊆ (flipped.sigma fun v =>
        (G.neighborFinset v).filter fun u =>
          I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u).image (fun a => s(a.1, a.2)) := by
      intro e he
      rw [Finset.mem_image]
      induction e using Sym2.ind with
      | _ u w =>
        simp only [greenBad, Finset.mem_filter, UniqueGamesInstance.mem_satEdges, mem_edgeFinset,
          UniqueGamesInstance.satisfiesSym2_mk] at he
        obtain ⟨⟨huw, hsat⟩, hnsat⟩ := he
        have hsatE : I.SatisfiesEdge opt u w := (UniqueGamesInstance.satisfiesEdge_iff ..).mpr hsat
        have hnsatE : ¬ I.SatisfiesEdge fin u w := fun h =>
          hnsat ((UniqueGamesInstance.satisfiesEdge_iff ..).mp h)
        have hfl : fin u ≠ opt u ∨ fin w ≠ opt w := by
          by_contra h
          push Not at h
          apply hnsat
          rw [h.1, h.2]
          exact hsat
        rcases hfl with hu | hw
        · refine ⟨⟨u, w⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ, true_and,
            SimpleGraph.mem_neighborFinset]
          exact ⟨hu, huw, hsatE, hnsatE⟩
        · refine ⟨⟨w, u⟩, ?_, Sym2.eq_swap⟩
          simp only [Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ, true_and,
            SimpleGraph.mem_neighborFinset]
          exact ⟨hw, huw.symm, (I.satisfiesEdge_comm opt u w).mp hsatE,
            fun h => hnsatE ((I.satisfiesEdge_comm fin w u).mp h)⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hred : ∑ v ∈ flipped, denseNegChargeUnique I opt fin v ≤ redGood.card := by
    simp_rw [denseNegChargeUnique]
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun a => s(a.1, a.2)) (fun a ha => ?_)
      (fun a₁ ha₁ a₂ ha₂ heq => ?_)
    · simp only [Finset.mem_coe, Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.mem_neighborFinset, UniqueGamesInstance.satisfiesEdge_iff] at ha
      simp only [Finset.mem_coe, redGood, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        mem_edgeFinset, UniqueGamesInstance.satisfiesSym2_mk]
      exact ⟨⟨ha.2.1, ha.2.2.2.1⟩, ha.2.2.2.2⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.mem_neighborFinset] at ha₁ ha₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact (ha₁.1 (h1 ▸ ha₂.2.2.1)).elim
  rw [hdiff, Finset.sum_sub_distrib]
  have hgreenZ : (greenBad.card : ℤ) ≤ ∑ v ∈ flipped, (densePosCharge I opt fin v : ℤ) := by
    exact_mod_cast hgreen
  have hredZ : ∑ v ∈ flipped, (denseNegChargeUnique I opt fin v : ℤ) ≤ (redGood.card : ℤ) := by
    exact_mod_cast hred
  linarith

end DenseBasics

section DenseSound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Q : Type*} [DecidableEq Q]

/-- The pivot `p` is never flipped in the Everywhere-Dense Voting Algorithm as long as
`0 < G.degree p` (`main.tex:1167`). -/
theorem dense_pivot_not_flipped (I : UniqueGamesInstance V G Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {p : V} (hdeg : 0 < G.degree p) (ℓ : Q) :
    I.denseVotingFin tie p ℓ p = ℓ := by
  rw [UniqueGamesInstance.denseVotingFin_apply]
  apply I.plurality_eq_of_strict_majority htie
  have hvot : UniqueGamesInstance.denseVoters G p p = G.neighborFinset p := by
    ext u
    simp only [UniqueGamesInstance.mem_denseVoters, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr h⟩⟩
  have hall : (UniqueGamesInstance.denseVoters G p p).filter
      (fun u => I.castVote (I.pivotAssign p ℓ) u p = ℓ) =
      UniqueGamesInstance.denseVoters G p p := by
    rw [Finset.filter_eq_self]
    intro u _
    rw [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply,
      I.π_symm p u, Equiv.symm_apply_apply]
  rw [UniqueGamesInstance.voteCount_eq_card, hall, hvot, SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- **Claim B.2** (`\label{L:flipsdense}`, `main.tex:1193–1206`): if `v` is not flippable
(i.e. `unsatDeg opt v < (denseVoters G p v).card / 2 - unsatDeg opt p`), then `v` is not
flipped (`denseVotingFin I tie p (opt p) v = opt v`). -/
theorem dense_not_flipped_of_not_flippable (I : UniqueGamesInstance V G Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) (p v : V)
    (hnot : (I.unsatDeg opt v : ℝ) <
      ((UniqueGamesInstance.denseVoters G p v).card : ℝ) / 2 - (I.unsatDeg opt p : ℝ)) :
    I.denseVotingFin tie p (opt p) v = opt v := by
  rw [UniqueGamesInstance.denseVotingFin_apply]
  apply I.plurality_eq_of_strict_majority htie
  set voters := UniqueGamesInstance.denseVoters G p v
  let W_GG := voters.filter fun u => I.SatisfiesEdge opt p u ∧ I.SatisfiesEdge opt v u
  let badRed := (G.neighborFinset v).filter fun u => ¬ I.SatisfiesEdge opt v u
  let badRogue := (G.neighborFinset p).filter fun u => ¬ I.SatisfiesEdge opt p u
  have hcov : voters ⊆ W_GG ∪ (badRed ∪ badRogue) := by
    intro u hu
    have hu' := (UniqueGamesInstance.mem_denseVoters G).mp hu
    simp only [Finset.mem_union, W_GG, badRed, badRogue, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    by_cases hvu : I.SatisfiesEdge opt v u
    · by_cases hpu : I.SatisfiesEdge opt p u
      · left; exact ⟨hu, hpu, hvu⟩
      · right; right
        rcases hu'.2 with rfl | hp_adj
        · exact (hpu (I.satisfiesEdge_self opt u)).elim
        · exact ⟨hp_adj, hpu⟩
    · right; left; exact ⟨hu'.1, hvu⟩
  have hcard : voters.card ≤ W_GG.card + I.unsatDeg opt v + I.unsatDeg opt p := by
    have h1 := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [← UniqueGamesInstance.unsatDeg_eq_card, ← UniqueGamesInstance.unsatDeg_eq_card] at h1
    omega
  have hvote_ge : W_GG.card ≤ I.voteCount voters (I.pivotAssign p (opt p)) v (opt v) := by
    rw [UniqueGamesInstance.voteCount_eq_card]
    refine Finset.card_le_card fun u hu => ?_
    simp only [W_GG, Finset.mem_filter] at hu
    refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
    rw [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply]
    have h1 := (I.satisfiesEdge_iff opt p u).mp hu.2.1
    have h2 := (I.satisfiesEdge_iff opt u v).mp ((I.satisfiesEdge_comm opt v u).mp hu.2.2)
    rw [← h1, ← h2]
  have h2lt : 2 * (I.unsatDeg opt v + I.unsatDeg opt p) < voters.card := by
    have hR : ((2 * (I.unsatDeg opt v + I.unsatDeg opt p) : ℕ) : ℝ) < (voters.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  omega

/-- Lower bound on the voter count `d̄(v) = (denseVoters G p v).card ≥ (1 - 2δ)(n - 1)`
(`main.tex:1216`). -/
theorem card_denseVoters_ge {δ : ℝ} (hdense : IsEverywhereDense G δ) (p v : V) :
    (1 - 2 * δ) * ((Fintype.card V : ℝ) - 1) ≤
      ((UniqueGamesInstance.denseVoters G p v).card : ℝ) := by
  have hdisj_bound : (G.neighborFinset v).card +
      (UniqueGamesInstance.denseNonAbstaining G p \ {v}).card ≤
      (Fintype.card V - 1) + (UniqueGamesInstance.denseVoters G p v).card := by
    have hu : G.neighborFinset v ∪ (UniqueGamesInstance.denseNonAbstaining G p \ {v}) ⊆
        Finset.univ.erase v := by
      intro u hu
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      rcases hu with huv | ⟨_, hne⟩
      · exact (G.ne_of_adj huv).symm
      · exact hne
    have hinter : G.neighborFinset v ∩ (UniqueGamesInstance.denseNonAbstaining G p \ {v}) =
        UniqueGamesInstance.denseVoters G p v := by
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_singleton, UniqueGamesInstance.mem_denseVoters,
        UniqueGamesInstance.mem_denseNonAbstaining]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (G.ne_of_adj h1).symm⟩⟩
    have hcard_u := Finset.card_union_add_card_inter (G.neighborFinset v)
      (UniqueGamesInstance.denseNonAbstaining G p \ {v})
    rw [hinter] at hcard_u
    have hle := Finset.card_le_card hu
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
    omega
  have hna_card : G.degree p ≤ (UniqueGamesInstance.denseNonAbstaining G p \ {v}).card := by
    have hp_not : p ∉ G.neighborFinset p := by simp
    have hcard_na : (UniqueGamesInstance.denseNonAbstaining G p).card = G.degree p + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : UniqueGamesInstance.denseNonAbstaining G p = insert p (G.neighborFinset p) := by
        ext u; simp [UniqueGamesInstance.mem_denseNonAbstaining]
      rw [hset, Finset.card_insert_of_notMem hp_not]
    have hsdiff : (UniqueGamesInstance.denseNonAbstaining G p).card - 1 ≤
        (UniqueGamesInstance.denseNonAbstaining G p \ {v}).card := by
      have h := Finset.le_card_sdiff ({v} : Finset V) (UniqueGamesInstance.denseNonAbstaining G p)
      simpa using h
    omega
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hdisj_bound
  have hv := hdense v
  have hp := hdense p
  by_cases hn0 : Fintype.card V = 0
  · exact ((Fintype.card_eq_zero_iff.mp hn0).false v).elim
  · have hcast : (G.degree v : ℝ) + (G.degree p : ℝ) ≤
        ((Fintype.card V : ℝ) - 1) + ((UniqueGamesInstance.denseVoters G p v).card : ℝ) := by
      have hnat : G.degree v + G.degree p ≤
          (Fintype.card V - 1) + (UniqueGamesInstance.denseVoters G p v).card := by omega
      have hR : ((G.degree v + G.degree p : ℕ) : ℝ) ≤
          (((Fintype.card V - 1) + (UniqueGamesInstance.denseVoters G p v).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)] at hR
      push_cast at hR
      exact hR
    linarith

/-- **Claim B.3** (`\label{L:countdense}`, `main.tex:1209–1232`): in a `(1 - δ)`-everywhere-dense
graph (`n ≥ 2`, `ε + δ < 1/2`), if `unsatCount opt ≤ ε * m` and `unsatDeg opt p ≤ ε * d(p)`,
there are at most `ε * ν * n` flippable vertices, where `ν = 2 / (1 - 2ε - 2δ)`. -/
theorem dense_card_flippable_le (I : UniqueGamesInstance V G Q) (opt : V → Q)
    {p : V} {ε δ : ℝ} (hε0 : 0 ≤ ε) (hsum : ε + δ < 1 / 2)
    (hn : 2 ≤ Fintype.card V) (hdense : IsEverywhereDense G δ)
    (hopt : (I.unsatCount opt : ℝ) ≤ ε * (G.edgeFinset.card : ℝ))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * (G.degree p : ℝ)) :
    let ν : ℝ := 2 / (1 - 2 * ε - 2 * δ)
    let flippable := Finset.univ.filter fun v : V =>
      ((UniqueGamesInstance.denseVoters G p v).card : ℝ) / 2 - (I.unsatDeg opt p : ℝ) ≤
        (I.unsatDeg opt v : ℝ)
    (flippable.card : ℝ) ≤ ε * ν * (Fintype.card V : ℝ) := by
  intro ν flippable
  set n : ℕ := Fintype.card V
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < 1 - 2 * ε - 2 * δ := by linarith
  have hdeg_le : (G.degree p : ℝ) ≤ (n : ℝ) - 1 := by
    have hnat : G.degree p ≤ n - 1 := by
      have hsub : G.neighborFinset p ⊆ Finset.univ.erase p := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, Finset.mem_univ u⟩
      have h := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at h
      exact h
    have hR : (G.degree p : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at hR
    simpa using hR
  have hr_le : (I.unsatDeg opt p : ℝ) ≤ ε * ((n : ℝ) - 1) :=
    hr.trans (mul_le_mul_of_nonneg_left hdeg_le hε0)
  have hm_le : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset] at he ⊢
        exact G.ne_of_adj he
    have h1 : 2 * (⊤ : SimpleGraph V).edgeFinset.card = n * (n - 1) :=
      UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h2 := Finset.card_le_card hsub
    have hR : (2 * G.edgeFinset.card : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * G.edgeFinset.card ≤ n * (n - 1) by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hR
    push_cast at hR ⊢
    linarith
  have hsum_deg : (flippable.card : ℝ) * (((1 - 2 * δ) * ((n : ℝ) - 1)) / 2 - ε * ((n : ℝ) - 1)) ≤
      2 * (I.unsatCount opt : ℝ) := by
    calc (flippable.card : ℝ) * (((1 - 2 * δ) * ((n : ℝ) - 1)) / 2 - ε * ((n : ℝ) - 1))
        = ∑ _v ∈ flippable, (((1 - 2 * δ) * ((n : ℝ) - 1)) / 2 - ε * ((n : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ flippable, (I.unsatDeg opt v : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hfl : ((UniqueGamesInstance.denseVoters G p v).card : ℝ) / 2 -
              (I.unsatDeg opt p : ℝ) ≤ (I.unsatDeg opt v : ℝ) := (Finset.mem_filter.mp hv).2
          have hdv := card_denseVoters_ge hdense p v
          linarith
      _ ≤ ∑ v : V, (I.unsatDeg opt v : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = 2 * (I.unsatCount opt : ℝ) := by
          have h := I.sum_unsatDeg opt
          exact_mod_cast h
  have hbound : (flippable.card : ℝ) * (((n : ℝ) - 1) * (1 - 2 * ε - 2 * δ) / 2) ≤
      ε * (n : ℝ) * ((n : ℝ) - 1) := by
    have hmul : 2 * (I.unsatCount opt : ℝ) ≤ ε * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    linarith [show ((1 - 2 * δ) * ((n : ℝ) - 1)) / 2 - ε * ((n : ℝ) - 1) =
      ((n : ℝ) - 1) * (1 - 2 * ε - 2 * δ) / 2 by ring]
  have hpos : 0 < ((n : ℝ) - 1) * (1 - 2 * ε - 2 * δ) / 2 := by positivity
  rw [show ε * ν * (n : ℝ) = (ε * (n : ℝ) * ((n : ℝ) - 1)) /
      (((n : ℝ) - 1) * (1 - 2 * ε - 2 * δ) / 2) by
    dsimp only [ν]; field_simp]
  exact (le_div_iff₀ hpos).mpr hbound

/-! ### Repaired Dense Charge and Output Bounds (Accounting for Abstaining Neighbors) -/

/-- **Repaired Claim B.4**: when abstaining green neighbors of `v` are included, the net charge
on a flipped vertex `v` satisfies
`densePosCharge v - denseNegChargeUnique v ≤ 2 * r + |flipped| + (n - 1 - d(p))`
(and hence `≤ (2ε + δ)(n - 1) + ενn` under `(1 - δ)`-everywhere-density). -/
theorem dense_charge_le_repaired (I : UniqueGamesInstance V G Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) (p : V) {v : V}
    (hflip : I.denseVotingFin tie p (opt p) v ≠ opt v) :
    let fin := I.denseVotingFin tie p (opt p)
    let flipped := Finset.univ.filter fun u : V => fin u ≠ opt u
    (densePosCharge I opt fin v : ℤ) - (denseNegChargeUnique I opt fin v : ℤ) ≤
      2 * (I.unsatDeg opt p : ℤ) + (flipped.card : ℤ) +
        ((Fintype.card V - 1 - G.degree p : ℕ) : ℤ) := by
  intro fin flipped
  set tmp := I.pivotAssign p (opt p)
  set voters := UniqueGamesInstance.denseVoters G p v
  let W_GG := voters.filter fun u => I.SatisfiesEdge opt p u ∧ I.SatisfiesEdge opt v u
  let W_RG := voters.filter fun u => ¬ I.SatisfiesEdge opt p u ∧ I.SatisfiesEdge opt v u
  let W_GR := voters.filter fun u =>
    I.SatisfiesEdge opt p u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.castVote tmp u v = fin v
  let W_rogue := voters.filter fun u => ¬ I.SatisfiesEdge opt p u ∧ I.castVote tmp u v = fin v
  let abst := Finset.univ \ UniqueGamesInstance.denseNonAbstaining G p
  have habst_card : abst.card = Fintype.card V - 1 - G.degree p := by
    have hna : (UniqueGamesInstance.denseNonAbstaining G p).card = G.degree p + 1 := by
      have hp_not : p ∉ G.neighborFinset p := by simp
      have hset : UniqueGamesInstance.denseNonAbstaining G p = insert p (G.neighborFinset p) := by
        ext u; simp [UniqueGamesInstance.mem_denseNonAbstaining]
      rw [hset, Finset.card_insert_of_notMem hp_not, SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hna]
    omega
  have hGG_le_opt : W_GG.card ≤ I.voteCount voters tmp v (opt v) := by
    rw [UniqueGamesInstance.voteCount_eq_card]
    refine Finset.card_le_card fun u hu => ?_
    simp only [W_GG, Finset.mem_filter] at hu
    refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
    dsimp only [tmp]
    rw [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply]
    have h1 := (I.satisfiesEdge_iff opt p u).mp hu.2.1
    have h2 := (I.satisfiesEdge_iff opt u v).mp ((I.satisfiesEdge_comm opt v u).mp hu.2.2)
    rw [← h1, ← h2]
  have hopt_le_win : I.voteCount voters tmp v (opt v) ≤ I.voteCount voters tmp v (fin v) := by
    change I.voteCount voters tmp v (opt v) ≤
      I.voteCount voters tmp v (I.denseVotingFin tie p (opt p) v)
    rw [UniqueGamesInstance.denseVotingFin_apply]
    exact htie.le _ (opt v)
  have hwin_sub : voters.filter (fun u => I.castVote tmp u v = fin v) ⊆ W_GR ∪ W_rogue := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    simp only [Finset.mem_union, W_GR, W_rogue, Finset.mem_filter]
    by_cases hpu : I.SatisfiesEdge opt p u
    · left
      refine ⟨hu.1, hpu, ?_, hu.2⟩
      intro hvu
      have h1 := (I.satisfiesEdge_iff opt p u).mp hpu
      have h2 := (I.satisfiesEdge_iff opt u v).mp ((I.satisfiesEdge_comm opt v u).mp hvu)
      have hvote : I.castVote tmp u v = opt v := by
        dsimp only [tmp]
        rw [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply, ← h1, ← h2]
      exact hflip (hu.2.symm.trans hvote)
    · right; exact ⟨hu.1, hpu, hu.2⟩
  have hrog_sub : ∀ S : Finset V, (∀ u ∈ S, u ∈ voters ∧ ¬ I.SatisfiesEdge opt p u) →
      S.card ≤ I.unsatDeg opt p := by
    intro S hS
    rw [UniqueGamesInstance.unsatDeg_eq_card]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨huv, hnpu⟩ := hS u hu
    have huv' := (UniqueGamesInstance.mem_denseVoters G).mp huv
    rcases huv'.2 with rfl | hpadj
    · exact (hnpu (I.satisfiesEdge_self opt u)).elim
    · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G p u).mpr hpadj, hnpu⟩
  have hW_rogue_le : W_rogue.card ≤ I.unsatDeg opt p :=
    hrog_sub W_rogue fun u hu => ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
  have hRG_le : W_RG.card ≤ I.unsatDeg opt p :=
    hrog_sub W_RG fun u hu => ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
  have hGG_bound : W_GG.card ≤ W_GR.card + I.unsatDeg opt p := by
    have hwin_eq := I.voteCount_eq_card voters tmp v (fin v)
    have hwin_le := (Finset.card_le_card hwin_sub).trans (Finset.card_union_le _ _)
    omega
  have hpos_le : densePosCharge I opt fin v ≤ W_GG.card + W_RG.card + abst.card := by
    unfold densePosCharge
    have hsub : ((G.neighborFinset v).filter fun u =>
        I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u) ⊆ (W_GG ∪ W_RG) ∪ abst := by
      intro u hu
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
      simp only [Finset.mem_union, W_GG, W_RG, abst, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, voters, UniqueGamesInstance.mem_denseVoters,
        UniqueGamesInstance.mem_denseNonAbstaining]
      by_cases hna : u = p ∨ G.Adj p u
      · left
        by_cases hpu : I.SatisfiesEdge opt p u
        · left; exact ⟨⟨hu.1, hna⟩, hpu, hu.2.1⟩
        · right; exact ⟨⟨hu.1, hna⟩, hpu, hu.2.1⟩
      · right; exact hna
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le W_GG W_RG
    omega
  have hneg_ge : W_GR.card ≤ denseNegChargeUnique I opt fin v + flipped.card := by
    unfold denseNegChargeUnique
    have hsub : W_GR ⊆ ((G.neighborFinset v).filter fun u =>
        fin u = opt u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.SatisfiesEdge fin v u) ∪ flipped := by
      intro u hu
      simp only [W_GR, Finset.mem_filter, voters, UniqueGamesInstance.mem_denseVoters] at hu
      obtain ⟨⟨hvu, _⟩, hpu, hred, hvote⟩ := hu
      by_cases hfu : fin u = opt u
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨hvu, hfu, hred, ?_⟩
        rw [I.satisfiesEdge_comm, UniqueGamesInstance.satisfiesEdge_iff]
        have h1 := (I.satisfiesEdge_iff opt p u).mp hpu
        dsimp only [tmp] at hvote
        rw [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply] at hvote
        rw [hfu, h1, hvote]
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Repaired Claim B.5**: combining `dense_card_flippable_le`, `dense_charge_le_repaired`, and
`dense_unsatCount_sub_le_sum_charges`, the true error bound of the Everywhere-Dense Voting
Algorithm includes an extra `O(δ) * OPT_val` term from abstaining neighbors. -/
theorem dense_val_sub_opt_le_repaired [Nonempty V] (I : UniqueGamesInstance V G Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p : V} {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hsum : ε + δ < 1 / 2)
    (hn : 2 ≤ Fintype.card V) (hdense : IsEverywhereDense G δ)
    (hopt : (I.unsatCount opt : ℝ) = ε * (G.edgeFinset.card : ℝ))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * (G.degree p : ℝ)) :
    let fin := I.denseVotingFin tie p (opt p)
    let ν : ℝ := 2 / (1 - 2 * ε - 2 * δ)
    (I.unsatCount fin : ℝ) - (I.unsatCount opt : ℝ) ≤
      (I.unsatCount opt : ℝ) * (2 * ν * (δ + (2 + ν) * ε) / (1 - δ)) +
        ε ^ 2 * ν ^ 2 * (Fintype.card V : ℝ) := by
  intro fin ν
  set n : ℕ := Fintype.card V
  set flipped := Finset.univ.filter fun u : V => fin u ≠ opt u
  set flippable := Finset.univ.filter fun u : V =>
    ((UniqueGamesInstance.denseVoters G p u).card : ℝ) / 2 - (I.unsatDeg opt p : ℝ) ≤
      (I.unsatDeg opt u : ℝ)
  have h1d : 0 < 1 - δ := by linarith
  have h12 : 0 < 1 - 2 * ε - 2 * δ := by linarith
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hflip_sub : flipped ⊆ flippable := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    by_contra hlt
    push Not at hlt
    exact (Finset.mem_filter.mp hv).2 (dense_not_flipped_of_not_flippable I htie opt p v hlt)
  have hf_le : (flipped.card : ℝ) ≤ ε * ν * (n : ℝ) := by
    have h1 : (flipped.card : ℝ) ≤ (flippable.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hflip_sub
    exact h1.trans (dense_card_flippable_le I opt hε0 hsum hn hdense hopt.le hr)
  have habst_le : ((n - 1 - G.degree p : ℕ) : ℝ) ≤ δ * ((n : ℝ) - 1) := by
    have hdeg_le : G.degree p ≤ n - 1 := by
      have hsub : G.neighborFinset p ⊆ Finset.univ.erase p := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, Finset.mem_univ u⟩
      have h := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at h
      exact h
    rw [Nat.cast_sub hdeg_le, Nat.cast_sub (by omega)]
    push_cast
    linarith [hdense p]
  have hr_le : (I.unsatDeg opt p : ℝ) ≤ ε * ((n : ℝ) - 1) := by
    have hdeg_le : (G.degree p : ℝ) ≤ (n : ℝ) - 1 := by
      have hsub : G.neighborFinset p ⊆ Finset.univ.erase p := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, Finset.mem_univ u⟩
      have h := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at h
      have hR : (G.degree p : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega)] at hR; simpa using hR
    exact hr.trans (mul_le_mul_of_nonneg_left hdeg_le hε0)
  have hchg := dense_unsatCount_sub_le_sum_charges I opt fin
  have hchgR : (I.unsatCount fin : ℝ) - (I.unsatCount opt : ℝ) ≤
      ∑ v ∈ flipped,
        ((densePosCharge I opt fin v : ℝ) - (denseNegChargeUnique I opt fin v : ℝ)) := by
    have hcast : ((I.unsatCount fin : ℤ) - (I.unsatCount opt : ℤ) : ℝ) ≤
        ((∑ v ∈ flipped, ((densePosCharge I opt fin v : ℤ) -
          (denseNegChargeUnique I opt fin v : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hchg
    push_cast at hcast
    exact hcast
  have hper : ∀ v ∈ flipped,
      (densePosCharge I opt fin v : ℝ) - (denseNegChargeUnique I opt fin v : ℝ) ≤
        (2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ) := by
    intro v hv
    have h1 := dense_charge_le_repaired I htie opt p (Finset.mem_filter.mp hv).2
    have h1R : (densePosCharge I opt fin v : ℝ) - (denseNegChargeUnique I opt fin v : ℝ) ≤
        2 * (I.unsatDeg opt p : ℝ) + (flipped.card : ℝ) + ((n - 1 - G.degree p : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsum_le : ∑ v ∈ flipped, ((densePosCharge I opt fin v : ℝ) -
      (denseNegChargeUnique I opt fin v : ℝ)) ≤
      (ε * ν * (n : ℝ)) * ((2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
    have h1 : ∑ v ∈ flipped, ((densePosCharge I opt fin v : ℝ) -
        (denseNegChargeUnique I opt fin v : ℝ)) ≤
        (flipped.card : ℝ) * ((2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
      calc _ ≤ ∑ _v ∈ flipped, ((2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) :=
            Finset.sum_le_sum hper
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right hf_le (by positivity))
  have hopt_ge : (1 - δ) * ε * (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (I.unsatCount opt : ℝ) := by
    rw [hopt]
    have hm := card_edges_ge_of_everywhereDense hdense
    nlinarith
  have halg : (ε * ν * (n : ℝ)) * ((2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) ≤
      (I.unsatCount opt : ℝ) * (2 * ν * (δ + (2 + ν) * ε) / (1 - δ)) +
        ε ^ 2 * ν ^ 2 * (n : ℝ) := by
    have hexpand : (ε * ν * (n : ℝ)) * ((2 * ε + δ) * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) =
        (ε * (n : ℝ) * ((n : ℝ) - 1) / 2) * (2 * ν * (δ + (2 + ν) * ε)) +
          ε ^ 2 * ν ^ 2 * (n : ℝ) := by ring
    rw [hexpand]
    have hdiv : ε * (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (I.unsatCount opt : ℝ) / (1 - δ) := by
      rw [le_div_iff₀ h1d]
      linarith
    have hmul : (ε * (n : ℝ) * ((n : ℝ) - 1) / 2) * (2 * ν * (δ + (2 + ν) * ε)) ≤
        (I.unsatCount opt : ℝ) * (2 * ν * (δ + (2 + ν) * ε) / (1 - δ)) := by
      calc (ε * (n : ℝ) * ((n : ℝ) - 1) / 2) * (2 * ν * (δ + (2 + ν) * ε))
          ≤ ((I.unsatCount opt : ℝ) / (1 - δ)) * (2 * ν * (δ + (2 + ν) * ε)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (I.unsatCount opt : ℝ) * (2 * ν * (δ + (2 + ν) * ε) / (1 - δ)) := by ring
    linarith
  linarith

end DenseSound

end Papers.arxiv_2110_11851
