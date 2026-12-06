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
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
# The Voting Algorithm on Complete Graphs (`arXiv:2110.11851`, Sections 3.1 & 3.4)

This module formalizes the deterministic Voting Algorithm for `Min-Lin-Eq(q)-Full` and
`Min-Unique-Games(q)-Full` on complete graphs (`main.tex:485–738, 780–807`):

- **Formalization note & Case-1 counterexample to literal Lemma 3.3**:
  `matchingSixInstance` on `K_6` (`q = 2`, 3-edge red matching, `OPT_val = 3`, `ε = 1/5`)
  shows that on even `n`, the literal threshold `d_R(v) ≥ (n - 1)/2 - ε(n - 1)` admits a
  non-flippable vertex `v = 1` with a 2–2 tie that flips under `tieBreakToOne`.
- **Repaired Lemma 3.3**: `not_flipped_of_not_sharpFlippable` (strict
  majority under `2 * (d'_R(v) + r'(v)) < n - 2`, plus `not_flipped_of_not_flippable_odd`
  showing literal Lemma 3.3 holds for odd `n`).
- **Lemma 3.4**: `card_flippable_le` (literal flippable count) and
  `card_flipped_le` (`|F| ≤ ε ν n` for all `n ≥ 3`, `0 ≤ ε < 1/2`, `ν = 2/(1 - 2ε)`).
- **Lemma 3.5**: exact charging scheme and `charge_le`
  (`≤ 2r + |F| ≤ 2ε(n - 1) + ενn`, using the exact cancellation between edge `pv` and `v ∈ F`).
- **Lemma 3.6**: `voting_val_sub_opt_le`.
- **Lemma 3.2**: `voting_main_lemma`.
- **Theorem 3.1 & Theorem 3.8**: `voting_minLinEq_main`
  and `voting_ugc_main`, with explicit `votingConst` tending to `16` as `ε → 0⁺`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Filter Topology

/-! ### Case-1 Counterexample to Literal Lemma 3.3 (`\label{L:flips}`, `main.tex:599–612`) -/

section LiteralFlipsCounterexample

/-- Helper predicate for the 3-edge matching `{0, 2}, {1, 3}, {4, 5}` on `Fin 6`. -/
def isMatchingSixEdge (u v : Fin 6) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 4 && v == 5) || (u == 5 && v == 4)

/-- Concrete `Min-Lin-Eq(2)-Full` instance on `K_6` whose unsatisfied edges under `OPT ≡ 0`
form the 3-edge matching `{0, 2}, {1, 3}, {4, 5}`. -/
def matchingSixInstance : LinearEqInstance (Fin 6) (⊤ : SimpleGraph (Fin 6)) 2 where
  c u v := if isMatchingSixEdge u v then 1 else 0
  c_skew u v := by
    revert u v
    decide
  c_diag u := by
    revert u
    decide

/-- A valid plurality rule on `ZMod 2` breaking ties in favor of `1`. -/
def tieBreakToOne : (ZMod 2 → ℕ) → ZMod 2 :=
  fun votes => if votes 0 ≤ votes 1 then 1 else 0

theorem isPluralityRule_tieBreakToOne :
    UniqueGamesInstance.IsPluralityRule tieBreakToOne := by
  rw [UniqueGamesInstance.isPluralityRule_iff]
  intro votes b
  dsimp only [tieBreakToOne]
  split_ifs with h
  · fin_cases b
    · exact h
    · exact le_rfl
  · fin_cases b
    · exact le_rfl
    · change votes 1 ≤ votes 0
      omega

theorem matchingSix_card_edges :
    (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := by
  have h := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin 6)
  simp only [Fintype.card_fin] at h
  omega

private theorem matchingSix_unsatDeg_eq (x : Fin 6 → ZMod 2) (v : Fin 6) :
    matchingSixInstance.toUG.unsatDeg x v =
      (Finset.univ.filter fun u : Fin 6 =>
        v ≠ u ∧ x v - (if isMatchingSixEdge v u then 1 else 0) ≠ x u).card := by
  rw [UniqueGamesInstance.unsatDeg_eq_card]
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
    Finset.mem_univ, true_and, UniqueGamesInstance.satisfiesEdge_iff,
    LinearEqInstance.toUG_π_apply, matchingSixInstance]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun h => h2 h.symm⟩

theorem matchingSix_unsatDeg_zero (v : Fin 6) :
    matchingSixInstance.toUG.unsatDeg (fun _ => 0) v = 1 := by
  rw [matchingSix_unsatDeg_eq]
  revert v
  decide

theorem matchingSix_unsatCount_zero :
    matchingSixInstance.toUG.unsatCount (fun _ => 0) = 3 := by
  have h := matchingSixInstance.toUG.sum_unsatDeg (fun _ => 0)
  simp only [matchingSix_unsatDeg_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  omega

theorem matchingSix_optVal : matchingSixInstance.toUG.optVal = 3 := by
  refine le_antisymm
    ((matchingSixInstance.toUG.optVal_le (fun _ => 0)).trans_eq matchingSix_unsatCount_zero) ?_
  rw [matchingSixInstance.toUG.le_optVal_iff]
  intro x
  have hsum : 6 ≤ ∑ v : Fin 6, matchingSixInstance.toUG.unsatDeg x v := by
    simp_rw [matchingSix_unsatDeg_eq]
    revert x
    decide
  have h2 := matchingSixInstance.toUG.sum_unsatDeg x
  omega

private theorem matchingSix_votingFin_one :
    matchingSixInstance.toUG.votingFin tieBreakToOne 0 0 1 = 1 := by
  rw [UniqueGamesInstance.votingFin_apply]
  dsimp only [tieBreakToOne]
  have hvoters : UniqueGamesInstance.completeVoters (0 : Fin 6) 1 = {2, 3, 4, 5} := by
    ext u
    simp only [UniqueGamesInstance.mem_completeVoters, Finset.mem_insert, Finset.mem_singleton]
    revert u
    decide
  have hvc : ∀ a : ZMod 2,
      matchingSixInstance.toUG.voteCount (UniqueGamesInstance.completeVoters (0 : Fin 6) 1)
        (matchingSixInstance.toUG.pivotAssign 0 0) 1 a =
      (({2, 3, 4, 5} : Finset (Fin 6)).filter fun u =>
        (if isMatchingSixEdge 1 u then (1 : ZMod 2) else 0) +
          (if isMatchingSixEdge u 0 then 1 else 0) = a).card := by
    intro a
    rw [UniqueGamesInstance.voteCount_eq_card, hvoters]
    congr 1
    ext u
    simp only [Finset.mem_filter, UniqueGamesInstance.castVote_linearEq,
      UniqueGamesInstance.pivotAssign_linearEq_zero, matchingSixInstance]
  rw [hvc 0, hvc 1]
  decide

/-- **Counterexample to literal Lemma 3.3 (`\label{L:flips}`, `main.tex:599–612`)**:
On `matchingSixInstance` (`K_6`, `q = 2`), `OPT ≡ 0` is optimal with `OPT_val = 3`, `m = 15`,
`ε = 1/5 < 1/2`. Pivot `p = 0` has red degree `1 ≤ ε(n - 1) = 1`. Vertex `v = 1` has red
degree `1 < (6 - 1)/2 - (1/5)(6 - 1) = 3/2` (so `v = 1` is NOT flippable under the literal
definition of `main.tex:596–597`), yet receives a 2–2 tie and is flipped (`FIN(1) = 1 ≠ 0`)
under the valid plurality rule `tieBreakToOne`. -/
theorem lemma_flips_literal_counterexample :
    let I := matchingSixInstance.toUG
    let opt : Fin 6 → ZMod 2 := fun _ => 0
    let ε : ℝ := (I.optVal : ℝ) / ((⊤ : SimpleGraph (Fin 6)).edgeFinset.card : ℝ)
    0 ≤ ε ∧ ε < 1 / 2 ∧
    I.unsatCount opt = I.optVal ∧
    opt 0 = 0 ∧
    (I.unsatDeg opt 0 : ℝ) ≤ ε * ((Fintype.card (Fin 6) : ℝ) - 1) ∧
    (I.unsatDeg opt 1 : ℝ) < ((Fintype.card (Fin 6) : ℝ) - 1) / 2 -
      ε * ((Fintype.card (Fin 6) : ℝ) - 1) ∧
    UniqueGamesInstance.IsPluralityRule tieBreakToOne ∧
    I.votingFin tieBreakToOne 0 0 1 ≠ opt 1 := by
  dsimp only
  have hopt : matchingSixInstance.toUG.optVal = 3 := matchingSix_optVal
  have hm : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := matchingSix_card_edges
  have hdeg0 : matchingSixInstance.toUG.unsatDeg (fun _ => 0) 0 = 1 :=
    matchingSix_unsatDeg_zero 0
  have hdeg1 : matchingSixInstance.toUG.unsatDeg (fun _ => 0) 1 = 1 :=
    matchingSix_unsatDeg_zero 1
  have hfin : matchingSixInstance.toUG.votingFin tieBreakToOne 0 0 1 = 1 :=
    matchingSix_votingFin_one
  refine ⟨?_, ?_, matchingSix_unsatCount_zero.trans hopt.symm, rfl, ?_, ?_,
    isPluralityRule_tieBreakToOne, ?_⟩
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm]; norm_num
  · rw [hopt, hm, hdeg0]; norm_num
  · rw [hopt, hm, hdeg1]; norm_num
  · rw [hfin]; decide

end LiteralFlipsCounterexample

/-! ### Core Voting Algorithm Analysis on Complete Graphs (Sections 3.1 & 3.4) -/

section CompleteVotingCore

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Type*} [DecidableEq Q]

/-- The pivot `p` itself is never flipped when `|V| ≥ 2`: all `|V| - 1 ≥ 1` other vertices
vote unanimously for `ℓ`. -/
theorem pivot_not_flipped (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (hn : 2 ≤ Fintype.card V) (p : V) (ℓ : Q) :
    I.votingFin tie p ℓ p = ℓ := by
  rw [UniqueGamesInstance.votingFin_apply]
  apply I.plurality_eq_of_strict_majority htie
  have hall : (UniqueGamesInstance.completeVoters p p).filter
      (fun u => I.castVote (I.pivotAssign p ℓ) u p = ℓ) =
      UniqueGamesInstance.completeVoters p p := by
    rw [Finset.filter_eq_self]
    intro u _
    simp [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply, I.π_symm p u]
  rw [UniqueGamesInstance.voteCount_eq_card, hall, UniqueGamesInstance.card_completeVoters_self]
  omega

/-- Red neighbors of `v` among `completeVoters p v` (vertices other than `p` and `v`). -/
def redVoters (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q) (opt : V → Q) (p v : V) :
    Finset V :=
  (UniqueGamesInstance.completeVoters p v).filter fun u => ¬ I.SatisfiesEdge opt v u

/-- Rogue vertices among `completeVoters p v` (those `u ∉ {p, v}` with `pu` red). -/
def rogueVoters (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q) (opt : V → Q) (p v : V) :
    Finset V :=
  (UniqueGamesInstance.completeVoters p v).filter fun u => ¬ I.SatisfiesEdge opt p u

/-- Good vertices incident to green edges at `v` among `completeVoters p v` (set `GG` in
`main.tex:658–659`). -/
def goodGreenVoters (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q) (opt : V → Q) (p v : V) :
    Finset V :=
  (UniqueGamesInstance.completeVoters p v).filter fun u =>
    I.SatisfiesEdge opt p u ∧ I.SatisfiesEdge opt v u

private theorem goodGreenVoters_vote_opt (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) (p v : V) {u : V} (hu : u ∈ goodGreenVoters I opt p v) :
    I.castVote (I.pivotAssign p (opt p)) u v = opt v := by
  simp only [goodGreenVoters, Finset.mem_filter] at hu
  obtain ⟨_, hpu, hvu⟩ := hu
  rw [UniqueGamesInstance.satisfiesEdge_iff] at hpu
  rw [I.satisfiesEdge_comm, UniqueGamesInstance.satisfiesEdge_iff] at hvu
  simp only [UniqueGamesInstance.castVote_apply, UniqueGamesInstance.pivotAssign_apply]
  rw [← hpu, ← hvu]

private theorem card_goodGreenVoters_ge (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) {p v : V} (hvp : v ≠ p) :
    (Fintype.card V - 2) ≤
      (goodGreenVoters I opt p v).card + (redVoters I opt p v).card +
        (rogueVoters I opt p v).card := by
  have hcov : UniqueGamesInstance.completeVoters p v ⊆
      goodGreenVoters I opt p v ∪ (redVoters I opt p v ∪ rogueVoters I opt p v) := by
    intro u hu
    simp only [Finset.mem_union, goodGreenVoters, redVoters, rogueVoters, Finset.mem_filter]
    by_cases h1 : I.SatisfiesEdge opt p u <;> by_cases h2 : I.SatisfiesEdge opt v u <;>
      simp [hu, h1, h2]
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [UniqueGamesInstance.card_completeVoters_ne hvp] at hle
  omega

private theorem card_redVoters_eq (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) {p v : V} (hvp : v ≠ p) :
    (redVoters I opt p v).card + (if I.SatisfiesEdge opt p v then 0 else 1) =
      I.unsatDeg opt v := by
  have hnb : (⊤ : SimpleGraph V).neighborFinset v =
      insert p (UniqueGamesInstance.completeVoters p v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_insert,
      UniqueGamesInstance.mem_completeVoters]
    by_cases hup : u = p
    · subst hup; simp [hvp]
    · simp [hup, ne_comm]
  have hpnot : p ∉ UniqueGamesInstance.completeVoters p v := by simp
  rw [UniqueGamesInstance.unsatDeg_eq_card, hnb, Finset.filter_insert]
  have hcomm : I.SatisfiesEdge opt v p ↔ I.SatisfiesEdge opt p v := I.satisfiesEdge_comm opt v p
  by_cases hsat : I.SatisfiesEdge opt p v
  · have hsat' : I.SatisfiesEdge opt v p := hcomm.mpr hsat
    simp [hsat, hsat', redVoters]
  · have hsat' : ¬ I.SatisfiesEdge opt v p := fun h => hsat (hcomm.mp h)
    have hnotmem : p ∉ (UniqueGamesInstance.completeVoters p v).filter
        (fun u => ¬ I.SatisfiesEdge opt v u) := fun h => hpnot (Finset.mem_filter.mp h).1
    simp only [hsat, hsat', not_false_eq_true, ↓reduceIte,
      Finset.card_insert_of_notMem hnotmem, redVoters]

private theorem card_rogueVoters_eq (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) {p v : V} (hvp : v ≠ p) :
    (rogueVoters I opt p v).card + (if I.SatisfiesEdge opt p v then 0 else 1) =
      I.unsatDeg opt p := by
  have hnb : (⊤ : SimpleGraph V).neighborFinset p =
      insert v (UniqueGamesInstance.completeVoters p v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_insert,
      UniqueGamesInstance.mem_completeVoters]
    by_cases huv : u = v
    · subst huv; simp [hvp.symm]
    · simp [huv, ne_comm]
  have hvnot : v ∉ UniqueGamesInstance.completeVoters p v := by simp
  rw [UniqueGamesInstance.unsatDeg_eq_card, hnb, Finset.filter_insert]
  by_cases hsat : I.SatisfiesEdge opt p v
  · simp [hsat, rogueVoters]
  · have hnotmem : v ∉ (UniqueGamesInstance.completeVoters p v).filter
        (fun u => ¬ I.SatisfiesEdge opt p u) := fun h => hvnot (Finset.mem_filter.mp h).1
    simp only [hsat, not_false_eq_true, ↓reduceIte,
      Finset.card_insert_of_notMem hnotmem, rogueVoters]

theorem card_rogueVoters_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) {p v : V} (hvp : v ≠ p) :
    (rogueVoters I opt p v).card ≤ I.unsatDeg opt p := by
  have h := card_rogueVoters_eq I opt hvp
  omega

/-- **Repaired Lemma 3.3 (`\label{L:flips}`, `main.tex:599–612`)**: if `v ≠ p` satisfies
`2 * (redVoters.card + rogueVoters.card) < n - 2`, then `v` is not flipped
(`FINAL(v) = OPT(v)`). -/
theorem not_flipped_of_not_sharpFlippable (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p v : V} (hvp : v ≠ p)
    (hsharp : 2 * ((redVoters I opt p v).card + (rogueVoters I opt p v).card) <
      Fintype.card V - 2) :
    I.votingFin tie p (opt p) v = opt v := by
  rw [UniqueGamesInstance.votingFin_apply]
  apply I.plurality_eq_of_strict_majority htie
  have hsub : goodGreenVoters I opt p v ⊆
      (UniqueGamesInstance.completeVoters p v).filter
        (fun u => I.castVote (I.pivotAssign p (opt p)) u v = opt v) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
      goodGreenVoters_vote_opt I opt p v hu⟩
  have hvc : (goodGreenVoters I opt p v).card ≤
      I.voteCount (UniqueGamesInstance.completeVoters p v) (I.pivotAssign p (opt p)) v (opt v) := by
    rw [UniqueGamesInstance.voteCount_eq_card]
    exact Finset.card_le_card hsub
  have hgg := card_goodGreenVoters_ge I opt hvp
  rw [UniqueGamesInstance.card_completeVoters_ne hvp]
  omega

/-- **Literal Lemma 3.3 holds for odd `n`**: when `Fintype.card V` is odd, any vertex with
`unsatDeg opt v < (n - 1)/2 - ε(n - 1)` is not flipped. -/
theorem not_flipped_of_not_flippable_odd (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p : V} {ε : ℝ}
    (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * ((Fintype.card V : ℝ) - 1))
    (v : V) (hnot : (I.unsatDeg opt v : ℝ) <
      ((Fintype.card V : ℝ) - 1) / 2 - ε * ((Fintype.card V : ℝ) - 1)) :
    I.votingFin tie p (opt p) v = opt v := by
  by_cases hvp : v = p
  · subst hvp
    exact pivot_not_flipped I htie (by omega) v (opt v)
  · apply not_flipped_of_not_sharpFlippable I htie opt hvp
    have h1 := card_redVoters_eq I opt hvp
    have h2 := card_rogueVoters_eq I opt hvp
    have hsumR : ((I.unsatDeg opt v + I.unsatDeg opt p : ℕ) : ℝ) <
        ((Fintype.card V : ℝ) - 1) / 2 := by
      push_cast; linarith
    have h2sum : 2 * (I.unsatDeg opt v + I.unsatDeg opt p) < Fintype.card V - 1 := by
      have hcast : ((2 * (I.unsatDeg opt v + I.unsatDeg opt p) : ℕ) : ℝ) <
          ((Fintype.card V - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast at hsumR ⊢
        linarith
      exact_mod_cast hcast
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Contrapositive of repaired Lemma 3.3: every flipped vertex `v` satisfies `v ≠ p` and
`n - 2 ≤ 2 * (redVoters.card + rogueVoters.card)`. -/
theorem flipped_redVoters_bound (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) (hn : 2 ≤ Fintype.card V) {p v : V}
    (hflip : I.votingFin tie p (opt p) v ≠ opt v) :
    v ≠ p ∧
      Fintype.card V - 2 ≤
        2 * ((redVoters I opt p v).card + (rogueVoters I opt p v).card) := by
  have hvp : v ≠ p := by
    rintro rfl
    exact hflip (pivot_not_flipped I htie hn v (opt v))
  refine ⟨hvp, ?_⟩
  by_contra hlt
  push Not at hlt
  exact hflip (not_flipped_of_not_sharpFlippable I htie opt hvp hlt)

/-- **Lemma 3.4 (Literal flippable count)** (`\label{L:count}`, `main.tex:615–624`):
for `0 ≤ ε < 1/2` and `unsatCount opt ≤ ε * m`, there are at most `ε * ν * n` vertices with
`unsatDeg opt v ≥ (n - 1)/2 - ε(n - 1)`, where `ν = 2 / (1 - 2 * ε)`. -/
theorem card_flippable_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 2 ≤ Fintype.card V)
    (hopt : (I.unsatCount opt : ℝ) ≤ ε * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)) :
    let ν : ℝ := 2 / (1 - 2 * ε)
    let flippable := Finset.univ.filter fun v : V =>
      ((Fintype.card V : ℝ) - 1) / 2 - ε * ((Fintype.card V : ℝ) - 1) ≤ (I.unsatDeg opt v : ℝ)
    (flippable.card : ℝ) ≤ ε * ν * (Fintype.card V : ℝ) := by
  intro ν flippable
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hm : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h' : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    linarith
  have hsum : (flippable.card : ℝ) * (((Fintype.card V : ℝ) - 1) / 2 -
      ε * ((Fintype.card V : ℝ) - 1)) ≤ 2 * (I.unsatCount opt : ℝ) := by
    calc (flippable.card : ℝ) * (((Fintype.card V : ℝ) - 1) / 2 -
          ε * ((Fintype.card V : ℝ) - 1))
        = ∑ _v ∈ flippable, (((Fintype.card V : ℝ) - 1) / 2 -
          ε * ((Fintype.card V : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ flippable, (I.unsatDeg opt v : ℝ) :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, (I.unsatDeg opt v : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _
      _ = 2 * (I.unsatCount opt : ℝ) := by
          have h := I.sum_unsatDeg opt
          exact_mod_cast h
  have hbound : (flippable.card : ℝ) * (((Fintype.card V : ℝ) - 1) * (1 - 2 * ε) / 2) ≤
      ε * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hmul : 2 * (I.unsatCount opt : ℝ) ≤
        ε * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      nlinarith
    linarith [show (((Fintype.card V : ℝ) - 1) / 2 - ε * ((Fintype.card V : ℝ) - 1)) =
      ((Fintype.card V : ℝ) - 1) * (1 - 2 * ε) / 2 by ring]
  have hpos : 0 < ((Fintype.card V : ℝ) - 1) * (1 - 2 * ε) / 2 := by positivity
  rw [show ε * ν * (Fintype.card V : ℝ) =
      (ε * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) /
        (((Fintype.card V : ℝ) - 1) * (1 - 2 * ε) / 2) by
    dsimp only [ν]; field_simp]
  exact (le_div_iff₀ hpos).mpr hbound

/-- Sum of `redVoters` over `v ≠ p` equals `2 * (unsatCount opt - unsatDeg opt p)`. -/
private theorem sum_redVoters_erase (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) (p : V) :
    ∑ v ∈ Finset.univ.erase p, (redVoters I opt p v).card + 2 * I.unsatDeg opt p =
      2 * I.unsatCount opt := by
  have hsplit : ∑ v ∈ Finset.univ.erase p, I.unsatDeg opt v + I.unsatDeg opt p =
      2 * I.unsatCount opt := by
    rw [← I.sum_unsatDeg opt, Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have hpoint : ∑ v ∈ Finset.univ.erase p, I.unsatDeg opt v =
      ∑ v ∈ Finset.univ.erase p, (redVoters I opt p v).card + I.unsatDeg opt p := by
    have h1 : ∑ v ∈ Finset.univ.erase p, I.unsatDeg opt v =
        ∑ v ∈ Finset.univ.erase p,
          ((redVoters I opt p v).card + (if I.SatisfiesEdge opt p v then 0 else 1)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      exact (card_redVoters_eq I opt (Finset.mem_erase.mp hv).1).symm
    rw [h1, Finset.sum_add_distrib]
    congr 1
    have hnb : (⊤ : SimpleGraph V).neighborFinset p = Finset.univ.erase p := by
      ext u; simp [ne_comm]
    rw [UniqueGamesInstance.unsatDeg_eq_card, hnb, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  omega

theorem sum_redVoters_erase_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt : V → Q) (p : V) :
    ∑ v ∈ Finset.univ.erase p, (redVoters I opt p v).card ≤ 2 * I.unsatCount opt := by
  have h := sum_redVoters_erase I opt p
  omega

/-- **Lemma 3.4 (Flipped-vertex count)** (`\label{L:count}`, `main.tex:615–624`):
for every `n ≥ 3`, `0 ≤ ε < 1/2`, `unsatCount opt ≤ ε * m`, and pivot `p` with
`unsatDeg opt p ≤ ε * (n - 1)`, the number of flipped vertices is at most `ε * ν * n`, where
`ν = 2 / (1 - 2 * ε)`. This holds unconditionally for all `n ≥ 3` despite the even-`n` tie
phenomenon of literal Lemma 3.3. -/
theorem card_flipped_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p : V} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V)
    (hopt : (I.unsatCount opt : ℝ) ≤ ε * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * ((Fintype.card V : ℝ) - 1)) :
    let ν : ℝ := 2 / (1 - 2 * ε)
    let flipped := Finset.univ.filter fun v : V => I.votingFin tie p (opt p) v ≠ opt v
    (flipped.card : ℝ) ≤ ε * ν * (Fintype.card V : ℝ) := by
  intro ν flipped
  set n : ℕ := Fintype.card V
  set r : ℕ := I.unsatDeg opt p
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hm : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h' : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    linarith
  have h2opt : 2 * (I.unsatCount opt : ℝ) ≤ ε * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hp_not_flip : p ∉ flipped := by
    simp only [flipped, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact pivot_not_flipped I htie (by omega) p (opt p)
  have hflip_sub : flipped ⊆ Finset.univ.erase p := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => hp_not_flip (h ▸ hv), Finset.mem_univ v⟩
  have hk_le_n1 : flipped.card ≤ n - 1 := by
    calc flipped.card ≤ (Finset.univ.erase p).card := Finset.card_le_card hflip_sub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
  -- Case 1: `1/4 ≤ ε`, where `ε * ν ≥ 1`, so `flipped.card ≤ n - 1 < n ≤ ε * ν * n`.
  by_cases hε_quarter : 1 / 4 ≤ ε
  · have hεν : 1 ≤ ε * ν := by
      dsimp only [ν]
      rw [mul_div_assoc', one_le_div h12]
      linarith
    have hkn : (flipped.card : ℝ) ≤ (n : ℝ) := by
      have : flipped.card ≤ n := by omega
      exact_mod_cast this
    nlinarith
  push Not at hε_quarter
  -- Case 2: `ε < 1 / (n + 2)` ⇒ `r = 0` and `flipped = ∅`.
  by_cases hε_tiny : ε < 1 / ((n : ℝ) + 2)
  · have hr_zero : r = 0 := by
      have hr1 : (r : ℝ) < 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        have hmul : ε * ((n : ℝ) - 1) < ((n : ℝ) - 1) / ((n : ℝ) + 2) := by
          have := mul_lt_mul_of_pos_right hε_tiny (show (0 : ℝ) < (n : ℝ) - 1 by linarith)
          rwa [one_div_mul_eq_div] at this
        have hlt1 : ((n : ℝ) - 1) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos]; linarith
        linarith
      have hr_nat : r < 1 := by exact_mod_cast hr1
      omega
    have hflip_empty : flipped = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hfl : I.votingFin tie p (opt p) v ≠ opt v := (Finset.mem_filter.mp hv).2
      obtain ⟨hvp, hbd⟩ := flipped_redVoters_bound I htie opt (by omega) hfl
      have hrog : (rogueVoters I opt p v).card = 0 := by
        have h2 := card_rogueVoters_eq I opt hvp
        omega
      have hred_le : (redVoters I opt p v).card ≤ I.unsatCount opt := by
        have hdeg_le : I.unsatDeg opt v ≤ I.unsatCount opt := by
          rw [UniqueGamesInstance.unsatDeg_eq_card,
            UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
          refine Finset.card_le_card_of_injOn (fun u => s(v, u)) (fun u hu => ?_)
            (fun u₁ _ u₂ _ heq => ?_)
          · simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
              SimpleGraph.top_adj, UniqueGamesInstance.satisfiesEdge_iff] at hu
            simp only [Finset.mem_coe, UniqueGamesInstance.mem_unsatEdges, mem_edgeFinset,
              UniqueGamesInstance.satisfiesSym2_mk]
            exact ⟨hu.1, hu.2⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
        have h1 := card_redVoters_eq I opt hvp
        omega
      have hopt_small : 2 * (I.unsatCount opt : ℝ) < (n : ℝ) - 2 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        by_cases hn3 : n = 3
        · have hopt_lt1 : (I.unsatCount opt : ℝ) < 1 := by
            have hn_eq : (n : ℝ) = 3 := by exact_mod_cast hn3
            have h1 : ε < 1 / 5 := by
              rw [hn_eq] at hε_tiny
              norm_num at hε_tiny
              exact hε_tiny
            nlinarith
          have hopt_nat : I.unsatCount opt < 1 := by exact_mod_cast hopt_lt1
          have hopt_zero : I.unsatCount opt = 0 := by omega
          rw [hopt_zero, show (n : ℝ) = 3 by exact_mod_cast hn3]
          norm_num
        · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
          have hmul : ε * (n : ℝ) * ((n : ℝ) - 1) <
              (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2) := by
            have hnn1_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
            have := mul_lt_mul_of_pos_right hε_tiny hnn1_pos
            rw [one_div_mul_eq_div] at this
            linarith
          have hfrac : (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2) ≤ (n : ℝ) - 2 := by
            rw [div_le_iff₀ hpos]; nlinarith
          linarith
      have hopt_nat : 2 * I.unsatCount opt < n - 2 := by
        have : ((2 * I.unsatCount opt : ℕ) : ℝ) < ((n - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          linarith
        exact_mod_cast this
      omega
    rw [hflip_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  push Not at hε_tiny
  -- Case 3: `1 / (n + 2) ≤ ε < 1/4`.
  have hpoint_red : ∀ v ∈ flipped,
      ((n : ℝ) - 2 - 2 * (r : ℝ)) ≤ 2 * ((redVoters I opt p v).card : ℝ) := by
    intro v hv
    obtain ⟨hvp, hbd⟩ := flipped_redVoters_bound I htie opt (by omega) (Finset.mem_filter.mp hv).2
    have h2 := card_rogueVoters_eq I opt hvp
    have hnat : n - 2 ≤ 2 * (redVoters I opt p v).card + 2 * r := by omega
    have hreal : ((n - 2 : ℕ) : ℝ) ≤ ((2 * (redVoters I opt p v).card + 2 * r : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at hreal
    push_cast at hreal
    linarith
  have hsum_red : (flipped.card : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) ≤
      2 * (ε * (n : ℝ) * ((n : ℝ) - 1) - 2 * (r : ℝ)) := by
    have hsum1 : (flipped.card : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) ≤
        ∑ v ∈ flipped, (2 * ((redVoters I opt p v).card : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hpoint_red
    have hsum2 : ∑ v ∈ flipped, (2 * ((redVoters I opt p v).card : ℝ)) ≤
        ∑ v ∈ Finset.univ.erase p, (2 * ((redVoters I opt p v).card : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hflip_sub fun _ _ _ => by positivity
    have hsum3 : ∑ v ∈ Finset.univ.erase p, (2 * ((redVoters I opt p v).card : ℝ)) =
        4 * (I.unsatCount opt : ℝ) - 4 * (r : ℝ) := by
      rw [← Finset.mul_sum]
      have h := sum_redVoters_erase I opt p
      have h' : ((∑ v ∈ Finset.univ.erase p, (redVoters I opt p v).card + 2 * r : ℕ) : ℝ) =
          ((2 * I.unsatCount opt : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    linarith
  -- Subcase 3a: `4 * ε * (n - 1) ≤ n - 2`.
  by_cases hsub3a : 4 * ε * ((n : ℝ) - 1) ≤ (n : ℝ) - 2
  · have hdenom_pos : 0 < (n : ℝ) - 2 - 2 * (r : ℝ) := by
      by_cases hn3 : n = 3
      · have hr_lt1 : (r : ℝ) < 1 := by
          have : (n : ℝ) = 3 := by exact_mod_cast hn3
          nlinarith
        have hr_nat : r < 1 := by exact_mod_cast hr_lt1
        have hr0 : r = 0 := by omega
        rw [hr0, show (n : ℝ) = 3 by exact_mod_cast hn3]
        norm_num
      · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        nlinarith
    have hkey : (ε * (n : ℝ) * ((n : ℝ) - 1) - 2 * (r : ℝ)) * (1 - 2 * ε) ≤
        ε * (n : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) := by
      have hcoeff : 1 - 2 * ε - ε * (n : ℝ) ≤ 0 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        have hmul : 1 ≤ ε * ((n : ℝ) + 2) := (div_le_iff₀ hpos).mp hε_tiny |>.trans_eq (by ring)
        linarith
      have hr_term : 2 * (ε * ((n : ℝ) - 1)) * (1 - 2 * ε - ε * (n : ℝ)) ≤
          2 * (r : ℝ) * (1 - 2 * ε - ε * (n : ℝ)) := by
        nlinarith
      nlinarith
    have hfinal : (flipped.card : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) * (1 - 2 * ε) ≤
        2 * ε * (n : ℝ) * ((n : ℝ) - 2 - 2 * (r : ℝ)) := by
      nlinarith
    have hfinal' : (flipped.card : ℝ) * (1 - 2 * ε) ≤ 2 * ε * (n : ℝ) := by
      nlinarith
    rw [show ε * ν * (n : ℝ) = (2 * ε * (n : ℝ)) / (1 - 2 * ε) by dsimp only [ν]; ring]
    exact (le_div_iff₀ h12).mpr hfinal'
  -- Subcase 3b: `n - 2 < 4 * ε * (n - 1)` with `ε < 1/4` ⇒ `flipped.card ≤ n - 2 < ε * ν * n`.
  · push Not at hsub3a
    have hgt_n2 : (n : ℝ) - 2 < ε * ν * (n : ℝ) := by
      rw [show ε * ν * (n : ℝ) = (2 * ε * (n : ℝ)) / (1 - 2 * ε) by dsimp only [ν]; ring,
        lt_div_iff₀ h12]
      nlinarith
    have hk_le_n2 : flipped.card ≤ n - 2 := by
      by_contra hnot
      have hk_eq : flipped.card = n - 1 := by omega
      have hflip_eq : flipped = Finset.univ.erase p :=
        Finset.eq_of_subset_of_card_le hflip_sub (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega)
      by_cases hn3 : n = 3
      · have hopt_lt1 : (I.unsatCount opt : ℝ) < 1 := by
          have : (n : ℝ) = 3 := by exact_mod_cast hn3
          nlinarith
        have hopt_nat : I.unsatCount opt < 1 := by exact_mod_cast hopt_lt1
        have hopt0 : I.unsatCount opt = 0 := by omega
        have hr0 : r = 0 := by
          have h := sum_redVoters_erase I opt p
          omega
        have hsum_all := sum_redVoters_erase I opt p
        have h2 : ∑ v ∈ flipped, (redVoters I opt p v).card = 0 := by
          rw [hflip_eq]; omega
        obtain ⟨v, hv⟩ : flipped.Nonempty :=
          Finset.card_pos.mp (by omega)
        have h3 := hpoint_red v hv
        have hred0 : (redVoters I opt p v).card = 0 := by
          have hle : (redVoters I opt p v).card ≤ ∑ u ∈ flipped, (redVoters I opt p u).card :=
            Finset.single_le_sum (f := fun u => (redVoters I opt p u).card)
              (fun _ _ => Nat.zero_le _) hv
          omega
        rw [hred0, hr0, show (n : ℝ) = 3 by exact_mod_cast hn3] at h3
        norm_num at h3
      · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        have hpoint_sharp : ∀ v ∈ Finset.univ.erase p,
            ((n : ℝ) - 2 - 2 * (r : ℝ)) + (if I.SatisfiesEdge opt p v then 0 else 2) ≤
              2 * ((redVoters I opt p v).card : ℝ) := by
          intro v hv
          have hfv : v ∈ flipped := hflip_eq.symm ▸ hv
          obtain ⟨hvp, hbd⟩ := flipped_redVoters_bound I htie opt (by omega)
            (Finset.mem_filter.mp hfv).2
          have h2 := card_rogueVoters_eq I opt hvp
          by_cases hsat : I.SatisfiesEdge opt p v
          · simp only [hsat, ↓reduceIte, add_zero]
            exact hpoint_red v hfv
          · simp only [hsat, ↓reduceIte] at h2 ⊢
            have hnat : n ≤ 2 * (redVoters I opt p v).card + 2 * r := by omega
            have hreal : (n : ℝ) ≤ ((2 * (redVoters I opt p v).card + 2 * r : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hreal
            linarith
        have hsum_sharp : ((n : ℝ) - 1) * ((n : ℝ) - 2 - 2 * (r : ℝ)) + 2 * (r : ℝ) ≤
            4 * (I.unsatCount opt : ℝ) - 4 * (r : ℝ) := by
          have h1 := Finset.sum_le_sum hpoint_sharp
          rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ p),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega)] at h1
          have h2 : ∑ v ∈ Finset.univ.erase p, (if I.SatisfiesEdge opt p v then (0 : ℝ) else 2) =
              2 * (r : ℝ) := by
            have hnb : (⊤ : SimpleGraph V).neighborFinset p = Finset.univ.erase p := by
              ext u; simp [ne_comm]
            have hcard : r =
                ((Finset.univ.erase p).filter fun v => ¬ I.SatisfiesEdge opt p v).card := by
              rw [show r = I.unsatDeg opt p from rfl, UniqueGamesInstance.unsatDeg_eq_card, hnb]
            rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> norm_num
          have h3 : ∑ v ∈ Finset.univ.erase p, (2 * ((redVoters I opt p v).card : ℝ)) =
              4 * (I.unsatCount opt : ℝ) - 4 * (r : ℝ) := by
            rw [← Finset.mul_sum]
            have h := sum_redVoters_erase I opt p
            have h' : ((∑ v ∈ Finset.univ.erase p, (redVoters I opt p v).card + 2 * r : ℕ) : ℝ) =
                ((2 * I.unsatCount opt : ℕ) : ℝ) := by exact_mod_cast h
            push_cast at h'
            linarith
          push_cast at h1
          linarith
        have hr_lt : (r : ℝ) < ((n : ℝ) - 1) / 4 := by nlinarith
        have hr_prod : 2 * (r : ℝ) * ((n : ℝ) - 4) ≤ ((n : ℝ) - 1) / 2 * ((n : ℝ) - 4) := by
          have h4nn : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
          have h2r : 2 * (r : ℝ) ≤ ((n : ℝ) - 1) / 2 := by linarith
          exact mul_le_mul_of_nonneg_right h2r h4nn
        have h4opt_lt : 4 * (I.unsatCount opt : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          have hnn1_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
          nlinarith
        linarith
    have hk_real : (flipped.card : ℝ) ≤ (n : ℝ) - 2 := by
      have : (flipped.card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hk_le_n2
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    linarith

/-- Positive charges assigned to a flipped vertex `v`: incident green edges that become
unsatisfied in `fin`. -/
def posCharge (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q) (opt fin : V → Q) (v : V) : ℕ :=
  ((Finset.univ.erase v).filter fun u =>
    I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u).card

/-- Negative charges uniquely assigned to a flipped vertex `v`: incident red edges whose other
endpoint `u` is NOT flipped and that become satisfied in `fin`. -/
def negChargeUnique (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q) (opt fin : V → Q)
    (v : V) : ℕ :=
  ((Finset.univ.erase v).filter fun u =>
    fin u = opt u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.SatisfiesEdge fin v u).card

/-- **Charging identity** (`main.tex:627–634, 716–719`): the net change in unsatisfied edges
`VAL - OPT_val` is upper bounded by `∑_{v ∈ flipped} (posCharge v - negChargeUnique v)`. -/
theorem unsatCount_sub_le_sum_charges (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    (opt fin : V → Q) :
    let flipped := Finset.univ.filter fun v : V => fin v ≠ opt v
    (I.unsatCount fin : ℤ) - (I.unsatCount opt : ℤ) ≤
      ∑ v ∈ flipped, ((posCharge I opt fin v : ℤ) - (negChargeUnique I opt fin v : ℤ)) := by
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
  have hgreen : greenBad.card ≤ ∑ v ∈ flipped, posCharge I opt fin v := by
    simp_rw [posCharge]
    rw [← Finset.card_sigma]
    have hsurj : ∀ e ∈ greenBad, ∃ a ∈ flipped.sigma (fun v =>
        (Finset.univ.erase v).filter fun u =>
          I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u), s(a.1, a.2) = e := by
      intro e he
      induction e using Sym2.ind with
      | _ u w =>
        simp only [greenBad, Finset.mem_filter, UniqueGamesInstance.mem_satEdges, mem_edgeFinset,
          UniqueGamesInstance.satisfiesSym2_mk] at he
        obtain ⟨⟨huw, hsat⟩, hnsat⟩ := he
        have huw' : u ≠ w := by simpa using huw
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
            Finset.mem_erase]
          exact ⟨hu, ⟨huw'.symm, trivial⟩, hsatE, hnsatE⟩
        · refine ⟨⟨w, u⟩, ?_, Sym2.eq_swap⟩
          simp only [Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          exact ⟨hw, ⟨huw', trivial⟩,
            (I.satisfiesEdge_comm opt u w).mp hsatE,
            fun h => hnsatE ((I.satisfiesEdge_comm fin w u).mp h)⟩
    have hsub : greenBad ⊆ (flipped.sigma fun v =>
        (Finset.univ.erase v).filter fun u =>
          I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u).image (fun a => s(a.1, a.2)) := by
      intro e he
      rw [Finset.mem_image]
      exact hsurj e he
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hred : ∑ v ∈ flipped, negChargeUnique I opt fin v ≤ redGood.card := by
    simp_rw [negChargeUnique]
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun a => s(a.1, a.2)) (fun a ha => ?_)
      (fun a₁ ha₁ a₂ ha₂ heq => ?_)
    · simp only [Finset.mem_coe, Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, UniqueGamesInstance.satisfiesEdge_iff] at ha
      simp only [Finset.mem_coe, redGood, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        mem_edgeFinset, UniqueGamesInstance.satisfiesSym2_mk]
      exact ⟨⟨by simpa using ha.2.1.1.symm, ha.2.2.2.1⟩, ha.2.2.2.2⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, flipped, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase] at ha₁ ha₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exfalso
        exact ha₁.1 (h1 ▸ ha₂.2.2.1)
  rw [hdiff, Finset.sum_sub_distrib]
  have hgreenZ : (greenBad.card : ℤ) ≤ ∑ v ∈ flipped, (posCharge I opt fin v : ℤ) := by
    exact_mod_cast hgreen
  have hredZ : ∑ v ∈ flipped, (negChargeUnique I opt fin v : ℤ) ≤ (redGood.card : ℤ) := by
    exact_mod_cast hred
  linarith

/-- **Lemma 3.5 (Exact per-vertex charge bound)** (`\label{L:charges}`, `main.tex:637–707`):
for any flipped vertex `v`, `posCharge v - negChargeUnique v ≤ 2 * r + |flipped|`.
Note the exact `+1 / -1` cancellation between edge `pv` (excluded from `completeVoters`) and
`v ∈ flipped` (excluded from `W_{GR}`). -/
theorem charge_le_two_r_add_flipped (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) (hn : 2 ≤ Fintype.card V) (p : V) {v : V}
    (hflip : I.votingFin tie p (opt p) v ≠ opt v) :
    let fin := I.votingFin tie p (opt p)
    let flipped := Finset.univ.filter fun u : V => fin u ≠ opt u
    (posCharge I opt fin v : ℤ) - (negChargeUnique I opt fin v : ℤ) ≤
      2 * (I.unsatDeg opt p : ℤ) + (flipped.card : ℤ) := by
  intro fin flipped
  set tmp := I.pivotAssign p (opt p)
  set voters := UniqueGamesInstance.completeVoters p v
  have hvp : v ≠ p := (flipped_redVoters_bound I htie opt hn hflip).1
  let GG := goodGreenVoters I opt p v
  let RG := voters.filter fun u => ¬ I.SatisfiesEdge opt p u ∧ I.SatisfiesEdge opt v u
  let W_GR := voters.filter fun u =>
    I.SatisfiesEdge opt p u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.castVote tmp u v = fin v
  let W_rogue := voters.filter fun u =>
    ¬ I.SatisfiesEdge opt p u ∧ I.castVote tmp u v = fin v
  -- Step 1: `|GG| ≤ |W_GR| + |W_rogue| ≤ |W_GR| + r`.
  have hGG_le_opt : GG.card ≤ I.voteCount voters tmp v (opt v) := by
    rw [UniqueGamesInstance.voteCount_eq_card]
    refine Finset.card_le_card fun u hu => ?_
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
      goodGreenVoters_vote_opt I opt p v hu⟩
  have hopt_le_win : I.voteCount voters tmp v (opt v) ≤ I.voteCount voters tmp v (fin v) := by
    change I.voteCount voters tmp v (opt v) ≤ I.voteCount voters tmp v (I.votingFin tie p (opt p) v)
    rw [UniqueGamesInstance.votingFin_apply]
    exact htie.le _ (opt v)
  have hwin_sub : voters.filter (fun u => I.castVote tmp u v = fin v) ⊆ W_GR ∪ W_rogue := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    simp only [Finset.mem_union, W_GR, W_rogue, Finset.mem_filter]
    by_cases hpu : I.SatisfiesEdge opt p u
    · left
      refine ⟨hu.1, hpu, ?_, hu.2⟩
      intro hvu
      have hgg : u ∈ GG := Finset.mem_filter.mpr ⟨hu.1, hpu, hvu⟩
      have hvote_opt := goodGreenVoters_vote_opt I opt p v hgg
      exact hflip (hu.2.symm.trans hvote_opt)
    · right
      exact ⟨hu.1, hpu, hu.2⟩
  have hW_rogue_le : W_rogue.card ≤ I.unsatDeg opt p := by
    have hsub : W_rogue ⊆ rogueVoters I opt p v := by
      intro u hu
      simp only [W_rogue, rogueVoters, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    have h1 := card_rogueVoters_eq I opt hvp
    have h2 := Finset.card_le_card hsub
    omega
  have hRG_le : RG.card ≤ I.unsatDeg opt p := by
    have hsub : RG ⊆ rogueVoters I opt p v := by
      intro u hu
      simp only [RG, rogueVoters, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    have h1 := card_rogueVoters_eq I opt hvp
    have h2 := Finset.card_le_card hsub
    omega
  have hGG_bound : GG.card ≤ W_GR.card + I.unsatDeg opt p := by
    have hwin_eq : I.voteCount voters tmp v (fin v) =
        (voters.filter fun u => I.castVote tmp u v = fin v).card := I.voteCount_eq_card _ _ _ _
    have hwin_le := (Finset.card_le_card hwin_sub).trans (Finset.card_union_le _ _)
    omega
  -- Step 2: `posCharge v ≤ GG.card + RG.card + 1` (accounting for edge `pv`).
  have hpos_le : posCharge I opt fin v ≤ GG.card + RG.card + 1 := by
    unfold posCharge
    have hsub : ((Finset.univ.erase v).filter fun u =>
        I.SatisfiesEdge opt v u ∧ ¬ I.SatisfiesEdge fin v u) ⊆
        insert p (GG ∪ RG) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      simp only [Finset.mem_insert, Finset.mem_union, GG, RG, goodGreenVoters, Finset.mem_filter,
        voters, UniqueGamesInstance.mem_completeVoters]
      by_cases hup : u = p
      · left; exact hup
      · right
        by_cases hpu : I.SatisfiesEdge opt p u
        · left; exact ⟨⟨hu.1, hup⟩, hpu, hu.2.1⟩
        · right; exact ⟨⟨hu.1, hup⟩, hpu, hu.2.1⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hu := Finset.card_union_le GG RG
    omega
  -- Step 3: `negChargeUnique v ≥ W_GR.card - (flipped.card - 1)` (since `v ∈ flipped \ W_GR`).
  have hneg_ge : W_GR.card ≤ negChargeUnique I opt fin v + (flipped.card - 1) := by
    unfold negChargeUnique
    have hsub : W_GR ⊆ ((Finset.univ.erase v).filter fun u =>
        fin u = opt u ∧ ¬ I.SatisfiesEdge opt v u ∧ I.SatisfiesEdge fin v u) ∪
        (flipped.erase v) := by
      intro u hu
      simp only [W_GR, Finset.mem_filter, voters, UniqueGamesInstance.mem_completeVoters] at hu
      obtain ⟨⟨huv, _⟩, hpu, hred, hvote⟩ := hu
      by_cases hfu : fin u = opt u
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨huv, hfu, hred, ?_⟩
        rw [I.satisfiesEdge_comm, UniqueGamesInstance.satisfiesEdge_iff]
        rw [UniqueGamesInstance.satisfiesEdge_iff] at hpu
        simp only [UniqueGamesInstance.castVote_apply, tmp,
          UniqueGamesInstance.pivotAssign_apply] at hvote
        rw [hfu, hpu, hvote]
      · apply Finset.mem_union_right
        exact Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩⟩
    have hvmem : v ∈ flipped := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hflip⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hvmem] at hle
    exact hle
  have hv_pos : 1 ≤ flipped.card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hflip⟩⟩
  omega

/-- **Lemma 3.5** (`\label{L:charges}`, `main.tex:637–640`): under the hypotheses of Section 3.1,
the net charge on every flipped vertex `v` is at most `2ε(n - 1) + ενn`. -/
theorem charge_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p : V} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V)
    (hopt : (I.unsatCount opt : ℝ) ≤ ε * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * ((Fintype.card V : ℝ) - 1))
    {v : V} (hflip : I.votingFin tie p (opt p) v ≠ opt v) :
    let fin := I.votingFin tie p (opt p)
    let ν : ℝ := 2 / (1 - 2 * ε)
    (posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ) ≤
      2 * ε * ((Fintype.card V : ℝ) - 1) + ε * ν * (Fintype.card V : ℝ) := by
  intro fin ν
  have h1 := charge_le_two_r_add_flipped I htie opt (by omega) p hflip
  have h1R : (posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ) ≤
      2 * (I.unsatDeg opt p : ℝ) +
        ((Finset.univ.filter fun u : V => fin u ≠ opt u).card : ℝ) := by
    exact_mod_cast h1
  have h2 := card_flipped_le I htie opt hε0 hε hn hopt hr
  linarith

/-- **Lemma 3.6** (`\label{lem:last}`, `main.tex:711–734`):
`VAL - OPT_val ≤ OPT_val * 2 * ε * ν * (2 + ν) * (1 + 1 / (n - 1))` for a good pivot `p`,
where `ε = OPT_val / m` and `ν = 2 / (1 - 2 * ε)`. -/
theorem voting_val_sub_opt_le (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    (opt : V → Q) {p : V} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V)
    (hopt : (I.unsatCount opt : ℝ) = ε * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ))
    (hr : (I.unsatDeg opt p : ℝ) ≤ ε * ((Fintype.card V : ℝ) - 1)) :
    let fin := I.votingFin tie p (opt p)
    let ν : ℝ := 2 / (1 - 2 * ε)
    (I.unsatCount fin : ℝ) - (I.unsatCount opt : ℝ) ≤
      (I.unsatCount opt : ℝ) * (2 * ε * ν * (2 + ν) * (1 + 1 / ((Fintype.card V : ℝ) - 1))) := by
  intro fin ν
  set n : ℕ := Fintype.card V
  set flipped := Finset.univ.filter fun u : V => fin u ≠ opt u
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hm : ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h' : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    linarith
  have hchg := unsatCount_sub_le_sum_charges I opt fin
  have hchgR : (I.unsatCount fin : ℝ) - (I.unsatCount opt : ℝ) ≤
      ∑ v ∈ flipped, ((posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ)) := by
    have hcast : ((I.unsatCount fin : ℤ) - (I.unsatCount opt : ℤ) : ℝ) ≤
        ((∑ v ∈ flipped, ((posCharge I opt fin v : ℤ) - (negChargeUnique I opt fin v : ℤ)) : ℤ) :
          ℝ) := by
      exact_mod_cast hchg
    push_cast at hcast
    exact hcast
  have hper : ∀ v ∈ flipped,
      (posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ) ≤
        2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ) := fun v hv =>
    charge_le I htie opt hε0 hε hn hopt.le hr (Finset.mem_filter.mp hv).2
  have hsum_le : ∑ v ∈ flipped, ((posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ)) ≤
      (flipped.card : ℝ) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
    calc ∑ v ∈ flipped, ((posCharge I opt fin v : ℝ) - (negChargeUnique I opt fin v : ℝ))
        ≤ ∑ _v ∈ flipped, (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := Finset.sum_le_sum hper
      _ = (flipped.card : ℝ) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hf := card_flipped_le I htie opt hε0 hε hn hopt.le hr
  have hterm_nn : 0 ≤ 2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ) := by positivity
  have hprod : (flipped.card : ℝ) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) ≤
      (ε * ν * (n : ℝ)) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hf hterm_nn
  have halg : (ε * ν * (n : ℝ)) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) ≤
      (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) *
        (2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) := by
    have hstep : (ε * ν * (n : ℝ)) * (2 * ε * ((n : ℝ) - 1) + ε * ν * (n : ℝ)) =
        (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) *
          (2 * ε * ν * (2 + ν * (1 + 1 / ((n : ℝ) - 1)))) := by
      field_simp
      ring
    rw [hstep]
    have hcoeff : 0 ≤ (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (2 * ε * ν) := by positivity
    have hinner : 2 + ν * (1 + 1 / ((n : ℝ) - 1)) ≤ (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by
      have : 0 ≤ 2 * (1 / ((n : ℝ) - 1)) := by positivity
      linarith
    calc (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) *
          (2 * ε * ν * (2 + ν * (1 + 1 / ((n : ℝ) - 1))))
        = ((ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (2 * ε * ν)) *
          (2 + ν * (1 + 1 / ((n : ℝ) - 1))) := by ring
      _ ≤ ((ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * (2 * ε * ν)) *
          ((2 + ν) * (1 + 1 / ((n : ℝ) - 1))) := mul_le_mul_of_nonneg_left hinner hcoeff
      _ = (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) *
          (2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) := by ring
  have hchain : (I.unsatCount fin : ℝ) - (I.unsatCount opt : ℝ) ≤
      (ε * ((n : ℝ) * ((n : ℝ) - 1) / 2)) *
        (2 * ε * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) :=
    hchgR.trans (hsum_le.trans (hprod.trans halg))
  rwa [← hm, ← hopt] at hchain

/-- **Lemma 3.2** (`\label{L:mainlemma}`, `main.tex:548–552`) for general `\UGC`:
on a `(1 - ε)`-satisfiable instance on `K_n` (`n ≥ 3`, `0 ≤ ε < 1/2`), the Voting Algorithm
returns a solution with at most `(ε + 2 ε² ν (2 + ν) (1 + 1/(n - 1))) m` unsatisfied
constraints, where `ν = 2 / (1 - 2ε)`. -/
theorem voting_main_lemma [Nonempty V] [Nonempty Q]
    (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V) (hsat : I.IsEpsSatisfiable ε) :
    let ν : ℝ := 2 / (1 - 2 * ε)
    (I.votingBestVal tie : ℝ) ≤
      (ε + 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((Fintype.card V : ℝ) - 1))) *
        ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
  intro ν
  set m : ℕ := (⊤ : SimpleGraph V).edgeFinset.card
  set n : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have : 0 < m := by
      have h1 : 2 ≤ n - 1 := by omega
      have : 6 ≤ n * (n - 1) := by nlinarith
      omega
    exact_mod_cast this
  obtain ⟨opt, hopt_eq⟩ := I.exists_optimal
  set ε₀ : ℝ := (I.optVal : ℝ) / (m : ℝ)
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hε₀_le : ε₀ ≤ ε := by
    dsimp only [ε₀]
    rw [div_le_iff₀ hm_pos]
    exact (I.isEpsSatisfiable_iff ε).mp hsat
  have hε₀_lt : ε₀ < 1 / 2 := hε₀_le.trans_lt hε
  obtain ⟨p, hp⟩ := I.exists_vertex_unsatDeg_le opt
  have hr : (I.unsatDeg opt p : ℝ) ≤ ε₀ * ((n : ℝ) - 1) := by
    have h2m : 2 * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
      have h' : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
      push_cast at h' ⊢
      linarith
    have hpR : (n : ℝ) * (I.unsatDeg opt p : ℝ) ≤ 2 * (I.unsatCount opt : ℝ) := by exact_mod_cast hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [hopt_eq] at hpR
    dsimp only [ε₀]
    have hmul : (n : ℝ) * (I.unsatDeg opt p : ℝ) ≤
        (n : ℝ) * ((I.optVal : ℝ) / (m : ℝ) * ((n : ℝ) - 1)) := by
      have : (n : ℝ) * ((I.optVal : ℝ) / (m : ℝ) * ((n : ℝ) - 1)) = 2 * (I.optVal : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
        nlinarith [h2m]
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hopt_eq_mul : (I.unsatCount opt : ℝ) = ε₀ * (m : ℝ) := by
    rw [hopt_eq]
    dsimp only [ε₀]
    field_simp
  have hlast := voting_val_sub_opt_le I htie opt hε₀_nn hε₀_lt hn hopt_eq_mul hr
  have hbest : (I.votingBestVal tie : ℝ) ≤ (I.unsatCount (I.votingFin tie p (opt p)) : ℝ) := by
    exact_mod_cast I.votingBestVal_le tie p (opt p)
  set ν₀ : ℝ := 2 / (1 - 2 * ε₀)
  have h12₀ : 0 < 1 - 2 * ε₀ := by linarith
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hν_le : ν₀ ≤ ν := by
    dsimp only [ν₀, ν]
    exact div_le_div_of_nonneg_left (by norm_num) h12 (by linarith)
  have hν₀_pos : 0 < ν₀ := by dsimp only [ν₀]; positivity
  have h1n_pos : 0 < 1 + 1 / ((n : ℝ) - 1) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    positivity
  have hmono : ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1)) ≤
      ε + 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by
    have hsq : ε₀ ^ 2 ≤ ε ^ 2 := by nlinarith
    have hprod1 : ν₀ * (2 + ν₀) ≤ ν * (2 + ν) := by nlinarith
    have hprod2 : ε₀ ^ 2 * (ν₀ * (2 + ν₀)) ≤ ε ^ 2 * (ν * (2 + ν)) :=
      mul_le_mul hsq hprod1 (by positivity) (by positivity)
    have hprod3 : 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1)) ≤
        2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by
      calc 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))
          = 2 * (ε₀ ^ 2 * (ν₀ * (2 + ν₀))) * (1 + 1 / ((n : ℝ) - 1)) := by ring
        _ ≤ 2 * (ε ^ 2 * (ν * (2 + ν))) * (1 + 1 / ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod2 (by norm_num)) h1n_pos.le
        _ = 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by ring
    linarith
  have hstep : (I.unsatCount (I.votingFin tie p (opt p)) : ℝ) ≤
      (ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) * (m : ℝ) := by
    have hcalc : (I.unsatCount opt : ℝ) +
        (I.unsatCount opt : ℝ) * (2 * ε₀ * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) =
        (ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) * (m : ℝ) := by
      rw [hopt_eq_mul]; ring
    linarith
  exact hbest.trans (hstep.trans (mul_le_mul_of_nonneg_right hmono hm_pos.le))

/-- Explicit constant function `c_ε` for Theorems 3.1 and 3.8 (`main.tex:540–541, 792–793`),
satisfying `lim_{ε → 0⁺} c_ε = 16`. -/
noncomputable def votingConst (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 16
  else if ε < 1 / 8 then
    let ν := 2 / (1 - 2 * ε)
    2 * ν * (2 + ν) * (1 + 1 / (Real.sqrt (2 / ε) - 1))
  else
    let ν := 2 / (1 - 2 * ε)
    2 * ν * (2 + ν) * (3 / 2)

/-- `votingConst ε → 16` as `ε → 0⁺` (and as `ε → 0` inside `[0, ∞)`). -/
theorem tendsto_votingConst : Tendsto votingConst (𝓝[≥] 0) (𝓝 16) := by
  have hright : Tendsto votingConst (𝓝[>] 0) (𝓝 16) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hν : Tendsto (fun ε : ℝ => 2 / (1 - 2 * ε)) (𝓝[>] 0) (𝓝 2) := by
      have h1 : Tendsto (fun ε : ℝ => 1 - 2 * ε) (𝓝[>] 0) (𝓝 (1 - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div h1 (by norm_num : (1 - 2 * (0 : ℝ)) ≠ 0)
      convert h using 1
      norm_num
    have hdiv : Tendsto (fun ε : ℝ => 2 / ε) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_inv_nhdsGT_zero
    have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (2 / ε)) (𝓝[>] 0) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (max M 0) ^ 2 ≤ 2 / ε :=
        (Filter.tendsto_atTop.mp hdiv) ((max M 0) ^ 2)
      filter_upwards [hmem] with ε hε
      calc M ≤ max M 0 := le_max_left _ _
        _ = Real.sqrt ((max M 0) ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
        _ ≤ Real.sqrt (2 / ε) := Real.sqrt_le_sqrt hε
    have hsub1 : Tendsto (fun ε : ℝ => Real.sqrt (2 / ε) - 1) (𝓝[>] 0) atTop :=
      Filter.Tendsto.atTop_add hsqrt tendsto_const_nhds
    have hinv : Tendsto (fun ε : ℝ => 1 / (Real.sqrt (2 / ε) - 1)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub1
    have hmain : Tendsto (fun ε : ℝ =>
        2 * (2 / (1 - 2 * ε)) * (2 + 2 / (1 - 2 * ε)) *
          (1 + 1 / (Real.sqrt (2 / ε) - 1))) (𝓝[>] 0) (𝓝 16) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hν).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).add hν)
      have h2 := h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)
      convert h2 using 1
      norm_num
    refine hmain.congr' ?_
    have hIoo : Set.Ioo (0 : ℝ) (1 / 8) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [hIoo] with ε hε
    have h1 : ¬ ε ≤ 0 := not_le.mpr hε.1
    simp only [votingConst, h1, hε.2, ↓reduceIte]
  have hnhds : (𝓝[≥] (0 : ℝ)) = pure 0 ⊔ 𝓝[>] 0 := by
    have hset : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [show (𝓝[≥] (0 : ℝ)) = 𝓝[Set.Ici 0] 0 from rfl, hset, nhdsWithin_insert]
  rw [hnhds, Filter.tendsto_sup]
  refine ⟨?_, hright⟩
  rw [Filter.tendsto_pure_left]
  intro s hs
  simpa [votingConst] using mem_of_mem_nhds hs

private theorem voting_const_le_of_n {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε : ε < 1 / 2) (hnn1 : 2 / ε ≤ (n : ℝ) * ((n : ℝ) - 1)) :
    let ν : ℝ := 2 / (1 - 2 * ε)
    2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) ≤ votingConst ε := by
  intro ν
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hnot0 : ¬ ε ≤ 0 := not_le.mpr hε_pos
  unfold votingConst
  simp only [hnot0, ↓reduceIte]
  split_ifs with h8
  · have hsq_lt : Real.sqrt (2 / ε) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hsqrt_gt : 1 < Real.sqrt (2 / ε) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hε_pos]
      linarith
    have hinv_le : 1 / ((n : ℝ) - 1) ≤ 1 / (Real.sqrt (2 / ε) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hfac : 0 ≤ 2 * ν * (2 + ν) := by positivity
    nlinarith
  · have hn1_ge2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hinv_le : 1 / ((n : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn1_ge2
    have hfac : 0 ≤ 2 * ν * (2 + ν) := by positivity
    nlinarith

private theorem votingConst_nonneg {ε : ℝ} (hε : ε < 1 / 2) : 0 ≤ votingConst ε := by
  unfold votingConst
  split_ifs with h1 h2
  · norm_num
  · have h12 : 0 < 1 - 2 * ε := by linarith
    have hgt1 : 1 < Real.sqrt (2 / ε) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hpos : 0 < ε := lt_of_not_ge h1
      rw [lt_div_iff₀ hpos]; linarith
    have : 0 < Real.sqrt (2 / ε) - 1 := by linarith
    positivity
  · have h12 : 0 < 1 - 2 * ε := by linarith
    positivity

/-- **Theorem 3.8** (`\label{T:main:ugc}`, `main.tex:789–795`): on any `(1 - ε)`-satisfiable
instance of `\UGC` on `K_n` (`n ≥ 3`, `0 ≤ ε < 1/2`), the Voting Algorithm returns a solution
with at most `(ε + votingConst ε * ε^2) * m` unsatisfied constraints, where
`lim_{ε → 0⁺} votingConst ε = 16`. -/
theorem voting_ugc_main [Nonempty V] [Nonempty Q]
    (I : UniqueGamesInstance V (⊤ : SimpleGraph V) Q)
    {tie : (Q → ℕ) → Q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V) (hsat : I.IsEpsSatisfiable ε) :
    (I.votingBestVal tie : ℝ) ≤
      (ε + votingConst ε * ε ^ 2) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
  set m : ℕ := (⊤ : SimpleGraph V).edgeFinset.card
  set n : ℕ := Fintype.card V
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hlem := voting_main_lemma I htie hε0 hε hn hsat
  by_cases hopt0 : I.optVal = 0
  · have hsat0 : I.IsEpsSatisfiable 0 := by
      rw [UniqueGamesInstance.isEpsSatisfiable_iff, hopt0]; simp
    have h0 := voting_main_lemma I htie le_rfl (by norm_num) hn hsat0
    have hval0 : (I.votingBestVal tie : ℝ) = 0 := by
      have hnn : (0 : ℝ) ≤ (I.votingBestVal tie : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hval0]
    have hc_nn : 0 ≤ votingConst ε := votingConst_nonneg hε
    positivity
  · have hopt_pos : (1 : ℝ) ≤ (I.optVal : ℝ) := by
      have : 1 ≤ I.optVal := Nat.pos_of_ne_zero hopt0
      exact_mod_cast this
    have hsatR : (I.optVal : ℝ) ≤ ε * (m : ℝ) := (I.isEpsSatisfiable_iff ε).mp hsat
    have h2m : 2 * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
      have h' : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
      push_cast at h' ⊢
      linarith
    have hε_pos : 0 < ε := by
      by_contra hle; push Not at hle
      have hε_eq : ε = 0 := le_antisymm hle hε0
      rw [hε_eq, zero_mul] at hsatR
      linarith
    have hnn1 : 2 / ε ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rw [div_le_iff₀ hε_pos]
      nlinarith [h2m, hopt_pos, hsatR]
    set ν : ℝ := 2 / (1 - 2 * ε)
    have hbound_c := voting_const_le_of_n hn hε_pos hε hnn1
    have hstep : ε + 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) ≤
        ε + votingConst ε * ε ^ 2 := by
      have hprod : 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) ≤ votingConst ε * ε ^ 2 := by
        calc 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))
            = (2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) * ε ^ 2 := by ring
          _ ≤ votingConst ε * ε ^ 2 := mul_le_mul_of_nonneg_right hbound_c (sq_nonneg ε)
      linarith
    exact hlem.trans (mul_le_mul_of_nonneg_right hstep hm_nn)

/-- **Theorem 3.1** (`\label{T:main}`, `main.tex:537–542`): on any `(1 - ε)`-satisfiable
instance of `\minLinEqQcomp` on `K_n` (`n ≥ 3`, `0 ≤ ε < 1/2`), the Voting Algorithm (which
fixes pivot label `0` and tries all `n` pivots) returns a solution with at most
`(ε + votingConst ε * ε^2) * m` unsatisfied constraints, where `lim_{ε → 0⁺} votingConst ε = 16`. -/
theorem voting_minLinEq_main [Nonempty V] {q : ℕ}
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {tie : (ZMod q → ℕ) → ZMod q} (htie : UniqueGamesInstance.IsPluralityRule tie)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hn : 3 ≤ Fintype.card V) (hsat : I.toUG.IsEpsSatisfiable ε) :
    (UniqueGamesInstance.linEqVotingBestVal I tie : ℝ) ≤
      (ε + votingConst ε * ε ^ 2) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
  set m : ℕ := (⊤ : SimpleGraph V).edgeFinset.card
  set n : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have : 0 < m := by
      have h1 : 2 ≤ n - 1 := by omega
      have : 6 ≤ n * (n - 1) := by nlinarith
      omega
    exact_mod_cast this
  obtain ⟨opt0, hopt0_eq⟩ := I.toUG.exists_optimal
  obtain ⟨p, hp⟩ := I.toUG.exists_vertex_unsatDeg_le opt0
  let opt : V → ZMod q := fun v => opt0 v + (-opt0 p)
  have hopt_p : opt p = 0 := by simp [opt]
  have hopt_cnt : I.toUG.unsatCount opt = I.toUG.optVal := by
    rw [I.unsatCount_add_const, hopt0_eq]
  have hopt_deg : I.toUG.unsatDeg opt p = I.toUG.unsatDeg opt0 p := by
    rw [UniqueGamesInstance.unsatDeg_eq_card, UniqueGamesInstance.unsatDeg_eq_card]
    congr 1; ext u
    simp only [Finset.mem_filter, opt, I.satisfiesEdge_add_const]
  have hsatR : (I.toUG.optVal : ℝ) ≤ ε * (m : ℝ) := (I.toUG.isEpsSatisfiable_iff ε).mp hsat
  set ε₀ : ℝ := (I.toUG.optVal : ℝ) / (m : ℝ)
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hε₀_le : ε₀ ≤ ε := by
    dsimp only [ε₀]; rw [div_le_iff₀ hm_pos]; exact hsatR
  have hε₀_lt : ε₀ < 1 / 2 := hε₀_le.trans_lt hε
  have h2m : 2 * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h : 2 * m = n * (n - 1) := UniqueGamesInstance.twice_card_edgeFinset_top (V := V)
    have h' : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢; linarith
  have hr : (I.toUG.unsatDeg opt p : ℝ) ≤ ε₀ * ((n : ℝ) - 1) := by
    have hpR : (n : ℝ) * (I.toUG.unsatDeg opt p : ℝ) ≤ 2 * (I.toUG.optVal : ℝ) := by
      rw [hopt_deg, ← hopt0_eq]; exact_mod_cast hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp only [ε₀]
    have hmul : (n : ℝ) * (I.toUG.unsatDeg opt p : ℝ) ≤
        (n : ℝ) * ((I.toUG.optVal : ℝ) / (m : ℝ) * ((n : ℝ) - 1)) := by
      have : (n : ℝ) * ((I.toUG.optVal : ℝ) / (m : ℝ) * ((n : ℝ) - 1)) =
          2 * (I.toUG.optVal : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp; nlinarith [h2m]
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hopt_eq_mul : (I.toUG.unsatCount opt : ℝ) = ε₀ * (m : ℝ) := by
    rw [hopt_cnt]; dsimp only [ε₀]; field_simp
  have hlast := voting_val_sub_opt_le I.toUG htie opt hε₀_nn hε₀_lt hn hopt_eq_mul hr
  rw [hopt_p] at hlast
  have hbest : (UniqueGamesInstance.linEqVotingBestVal I tie : ℝ) ≤
      (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) := by
    exact_mod_cast UniqueGamesInstance.linEqVotingBestVal_le I tie p
  by_cases hopt_zero : I.toUG.optVal = 0
  · have hε₀_zero : ε₀ = 0 := by simp [ε₀, hopt_zero]
    rw [hopt_cnt, hopt_zero, hε₀_zero] at hlast
    have h0 : (UniqueGamesInstance.linEqVotingBestVal I tie : ℝ) ≤ 0 := by
      simp only [Nat.cast_zero, sub_zero, zero_mul] at hlast; linarith
    have hc_nn : 0 ≤ votingConst ε := votingConst_nonneg hε
    linarith [mul_nonneg (add_nonneg hε0 (mul_nonneg hc_nn (sq_nonneg ε))) hm_pos.le]
  · have hopt_pos : (1 : ℝ) ≤ (I.toUG.optVal : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hopt_zero
    have hε_pos : 0 < ε := by
      by_contra hle; push Not at hle
      have hε_eq : ε = 0 := le_antisymm hle hε0
      rw [hε_eq, zero_mul] at hsatR; linarith
    have hnn1 : 2 / ε ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rw [div_le_iff₀ hε_pos]; nlinarith [h2m, hopt_pos, hsatR]
    set ν₀ : ℝ := 2 / (1 - 2 * ε₀)
    set ν : ℝ := 2 / (1 - 2 * ε)
    have h12₀ : 0 < 1 - 2 * ε₀ := by linarith
    have h12 : 0 < 1 - 2 * ε := by linarith
    have hν_le : ν₀ ≤ ν := div_le_div_of_nonneg_left (by norm_num) h12 (by linarith)
    have hν₀_pos : 0 < ν₀ := by dsimp only [ν₀]; positivity
    have h1n_pos : 0 < 1 + 1 / ((n : ℝ) - 1) := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      positivity
    have hbound_c := voting_const_le_of_n hn hε_pos hε hnn1
    have hstep1 : (I.toUG.unsatCount (I.toUG.votingFin tie p 0) : ℝ) ≤
        (ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) * (m : ℝ) := by
      have hcalc : (I.toUG.unsatCount opt : ℝ) +
          (I.toUG.unsatCount opt : ℝ) * (2 * ε₀ * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) =
          (ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))) * (m : ℝ) := by
        rw [hopt_eq_mul]; ring
      linarith
    have hsq : ε₀ ^ 2 ≤ ε ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hε₀_nn hε₀_le
    have hprod1 : ν₀ * (2 + ν₀) ≤ ν * (2 + ν) :=
      mul_le_mul hν_le (by linarith) (by linarith) (by linarith)
    have hprod2 : ε₀ ^ 2 * (ν₀ * (2 + ν₀)) ≤ ε ^ 2 * (ν * (2 + ν)) :=
      mul_le_mul hsq hprod1 (mul_nonneg hν₀_pos.le (by linarith)) (sq_nonneg ε)
    have hprod3 : 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1)) ≤
        2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by
      calc 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1))
          = 2 * (ε₀ ^ 2 * (ν₀ * (2 + ν₀))) * (1 + 1 / ((n : ℝ) - 1)) := by ring
        _ ≤ 2 * (ε ^ 2 * (ν * (2 + ν))) * (1 + 1 / ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod2 (by norm_num)) h1n_pos.le
        _ = 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) := by ring
    have hprod4 : 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1)) ≤
        votingConst ε * ε ^ 2 := by
      calc 2 * ε ^ 2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))
          = (2 * ν * (2 + ν) * (1 + 1 / ((n : ℝ) - 1))) * ε ^ 2 := by ring
        _ ≤ votingConst ε * ε ^ 2 := mul_le_mul_of_nonneg_right hbound_c (sq_nonneg ε)
    have hmono : ε₀ + 2 * ε₀ ^ 2 * ν₀ * (2 + ν₀) * (1 + 1 / ((n : ℝ) - 1)) ≤
        ε + votingConst ε * ε ^ 2 := by linarith [hε₀_le, hprod3, hprod4]
    exact hbest.trans (hstep1.trans (mul_le_mul_of_nonneg_right hmono hm_pos.le))

end CompleteVotingCore

end Papers.arxiv_2110_11851
