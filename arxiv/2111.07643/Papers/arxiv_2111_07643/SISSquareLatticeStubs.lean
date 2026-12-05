module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.SISSquareLattice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2111_07643.SISMFOneTwo

/-!
# Square-Lattice Non-Uniform Stub Extensions, Combined Conservation, and ER Heterogeneity

Formalization of the stub-conservation failure and repairs on periodic square lattices and
degree-heterogeneous graphs in Sections `\ref{sec:alg:iv}`, `\ref{sec:Comparison}` (line 1732),
and Appendix `\ref{sec:Conservation-equations}` (`\eqref{eq:alginv2}`) of Bert Wuyts and Jan
Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`):

1. **Non-uniform `P₃ → P₄` and `P₄ → P₅` stub extensions**: on `torusGrid L`, straight
   `3`-paths (`5 ≤ L`) and `4`-paths (`6 ≤ L`) have `3` induced path extensions at their tip,
   whereas bent `3`-paths and `4`-paths have `2`.
2. **Deterministic failure of literal `\eqref{eq:alginv2}` on `torusGrid 6`**: even on the
   connected `4`-regular triangle-free vertex-transitive lattice `torusGrid 6`, a horizontal-line
   configuration `X (x, y) := if y = 0 then 0 else 1` breaks single-motif stub conservation for
   `P₄ → P₃` (`36 / 1008 = 1 / 28 ≠ 12 / 432 = 1 / 36`).
3. **Combined `P₄ + C₄` stub conservation**: on any `κ`-regular triangle-free finite graph,
   `∑ k, ([x^{P₄}_{3 ↦ k}] + [x^{C₄}_{3 ↦ k}]) = (κ - 1) [(x₀, x₁, x₂)^{P₃}]`.
4. **Degree heterogeneity (`line 1732`)**: on `pathGraph 3`, heterogeneous link conservation
   `[SS] + [II] + 2[IS] = [K₂]` holds unconditionally, whereas homogeneous conservation
   `[II] + [IS] = κ [I]` and `[IS] + [SS] = κ [S]` fail for every scalar `κ : ℝ`.

## Main declarations

* `Papers.arxiv_2111_07643.torusGrid_straightP3_extCount`, `torusGrid_bentP3_extCount`,
  `torusGrid_straightP4_extCount`, `torusGrid_bentP4_extCount`
* `Papers.arxiv_2111_07643.counterexample_torusGrid_path4_stub`
* `Papers.arxiv_2111_07643.sum_motifCount_path4_add_cycle4_regular_triangleFree`
* `Papers.arxiv_2111_07643.counterexample_path3_heterogeneous_missing_conservation`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:alg:iv}` (`\eqref{eq:cons2}`), Appendix `\ref{sec:Conservation-equations}`
    (`\eqref{eq:alginv2}`), and Section `\ref{sec:Comparison}` (ER missing conservation, line
    1732): all theorems in this module.

## Formalization Notes

- Literal `\eqref{eq:alginv2}` fails deterministically on `torusGrid 6` because `P₃ → P₄` has
  non-uniform extension multiplicities `{2, 3}` (`counterexample_torusGrid_path4_stub`); it holds
  only in expectation under spatial homogeneity or after summing `P₄` and `C₄`
  (`sum_motifCount_path4_add_cycle4_regular_triangleFree`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open SimpleGraph

/-! ### 1. General Path-Extension Formula and Square-Lattice Neighbor Set -/

section Helpers

private lemma graphExtCount_pathGraph_last {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ι' : Fin (k + 2) ↪ V)
    (hocc : graphOccursAt G (SimpleGraph.pathGraph (k + 2)) ι') :
    graphExtCount G (SimpleGraph.pathGraph (k + 3)) (Fin.last (k + 2)) ι' =
      ((G.neighborFinset (ι' (Fin.last (k + 1)))).filter fun w : V ↦
        w ≠ ι' (Fin.castSucc (Fin.last k)) ∧
        ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → ¬ G.Adj (ι' i) w).card := by
  let _ := Classical.decPred fun ι : Fin (k + 3) ↪ V ↦
    graphOccursAt G (SimpleGraph.pathGraph (k + 3)) ι ∧
      ι' = (Fin.last (k + 2)).succAboveEmb.trans ι
  rw [graphExtCount_def]
  have hpath_cast : ∀ i j : Fin (k + 2),
      (SimpleGraph.pathGraph (k + 3)).Adj i.castSucc j.castSucc ↔
        (SimpleGraph.pathGraph (k + 2)).Adj i j := by
    intro i j; simp [SimpleGraph.pathGraph_adj]
  have hpath_last : ∀ i : Fin (k + 2),
      (SimpleGraph.pathGraph (k + 3)).Adj i.castSucc (Fin.last (k + 2)) ↔
        i = Fin.last (k + 1) := by
    intro i; simp only [SimpleGraph.pathGraph_adj, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
    omega
  refine Finset.card_bij (fun ι _ ↦ ι (Fin.last (k + 2))) ?_ ?_ ?_
  · intro ι hι
    rcases (Finset.mem_filter.mp hι).2 with ⟨ha, heq⟩
    have hcom := (graphOccursAt_iff _ _ _).mp ha
    have hcast : ∀ i : Fin (k + 2), ι i.castSucc = ι' i := fun i ↦ by
      have h := DFunLike.congr_fun heq i
      simpa using h.symm
    have hadj_last : G.Adj (ι' (Fin.last (k + 1))) (ι (Fin.last (k + 2))) := by
      rw [← hcast (Fin.last (k + 1))]
      exact (hcom _ _).mpr ((hpath_last (Fin.last (k + 1))).mpr rfl)
    have hne_prev : ι (Fin.last (k + 2)) ≠ ι' (Fin.castSucc (Fin.last k)) := by
      rw [← hcast (Fin.castSucc (Fin.last k))]
      exact ι.injective.ne (Fin.ne_of_val_ne (by simp))
    have hna : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) →
        ¬ G.Adj (ι' i) (ι (Fin.last (k + 2))) := by
      intro i hi hadj
      rw [← hcast i] at hadj
      have hp := (hcom i.castSucc (Fin.last (k + 2))).mp hadj
      exact hi ((hpath_last i).mp hp)
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj_last, hne_prev, hna⟩
  · intro ι₁ h₁ ι₂ h₂ hlast
    have e1 := (Finset.mem_filter.mp h₁).2.2
    have e2 := (Finset.mem_filter.mp h₂).2.2
    ext q
    induction q using Fin.lastCases with
    | last => exact hlast
    | cast i =>
      have hi1 : ι₁ i.castSucc = ι' i := by simpa using (DFunLike.congr_fun e1 i).symm
      have hi2 : ι₂ i.castSucc = ι' i := by simpa using (DFunLike.congr_fun e2 i).symm
      exact hi1.trans hi2.symm
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_nbr, hne_prev, hna⟩
    have hadj_last : G.Adj (ι' (Fin.last (k + 1))) w := (G.mem_neighborFinset _ _).mp hw_nbr
    have hw_not_mem : ∀ i : Fin (k + 2), ι' i ≠ w := by
      intro i hiw
      by_cases hi : i = Fin.last (k + 1)
      · subst hi; exact G.loopless.irrefl _ (hiw ▸ hadj_last)
      · by_cases hip : i = Fin.castSucc (Fin.last k)
        · subst hip; exact hne_prev hiw.symm
        · have hadj_i : G.Adj (ι' (Fin.last (k + 1))) (ι' i) := hiw ▸ hadj_last
          have hp := (((graphOccursAt_iff _ _ _).mp hocc) (Fin.last (k + 1)) i).mp hadj_i
          rw [SimpleGraph.pathGraph_adj, Fin.val_last] at hp
          have hval : i.1 = k := by omega
          exact hip (Fin.ext hval)
    let f : Fin (k + 3) → V := Fin.lastCases w ι'
    have hf_last : f (Fin.last (k + 2)) = w := Fin.lastCases_last
    have hf_cast : ∀ i : Fin (k + 2), f i.castSucc = ι' i := fun i ↦ Fin.lastCases_castSucc i
    have hfinj : Function.Injective f := by
      intro p q hpq
      induction p using Fin.lastCases <;> induction q using Fin.lastCases
      · rfl
      · rename_i j
        exact absurd ((hf_cast j).symm.trans (hpq.symm.trans hf_last)) (hw_not_mem j)
      · rename_i i
        exact absurd ((hf_cast i).symm.trans (hpq.trans hf_last)) (hw_not_mem i)
      · rename_i i j
        rw [hf_cast i, hf_cast j] at hpq
        exact congrArg Fin.castSucc (ι'.injective hpq)
    refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (graphOccursAt_iff _ _ _).mpr ?_, ?_⟩, hf_last⟩
    · intro p q
      induction p using Fin.lastCases <;> induction q using Fin.lastCases
      · change G.Adj (f (Fin.last (k + 2))) (f (Fin.last (k + 2))) ↔
          (SimpleGraph.pathGraph (k + 3)).Adj (Fin.last (k + 2)) (Fin.last (k + 2))
        simp
      · rename_i j
        change G.Adj (f (Fin.last (k + 2))) (f j.castSucc) ↔
          (SimpleGraph.pathGraph (k + 3)).Adj (Fin.last (k + 2)) j.castSucc
        rw [hf_last, hf_cast j]
        constructor
        · intro hadj
          by_cases hj : j = Fin.last (k + 1)
          · subst hj; exact ((hpath_last _).mpr rfl).symm
          · exact absurd hadj.symm (hna j hj)
        · intro hp
          have hj : j = Fin.last (k + 1) := (hpath_last j).mp hp.symm
          subst hj; exact hadj_last.symm
      · rename_i i
        change G.Adj (f i.castSucc) (f (Fin.last (k + 2))) ↔
          (SimpleGraph.pathGraph (k + 3)).Adj i.castSucc (Fin.last (k + 2))
        rw [hf_cast i, hf_last]
        constructor
        · intro hadj
          by_cases hi : i = Fin.last (k + 1)
          · subst hi; exact (hpath_last _).mpr rfl
          · exact absurd hadj (hna i hi)
        · intro hp
          have hi : i = Fin.last (k + 1) := (hpath_last i).mp hp
          subst hi; exact hadj_last
      · rename_i i j
        change G.Adj (f i.castSucc) (f j.castSucc) ↔
          (SimpleGraph.pathGraph (k + 3)).Adj i.castSucc j.castSucc
        rw [hf_cast i, hf_cast j, ((graphOccursAt_iff _ _ _).mp hocc) i j, hpath_cast]
    · exact DFunLike.ext _ _ fun i ↦ by simpa [Fin.succAbove_last] using (hf_cast i).symm

private lemma fin_cycle_adj_iff_add_sub {L' : ℕ} (a b : Fin (L' + 3)) :
    (SimpleGraph.cycleGraph (L' + 3)).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (eq_sub_of_add_eq h1.symm)
  · rcases h with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one (by omega) a
    · exact (by simpa [sub_add_cancel] using
        (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ L' + 3) (a - 1)).symm)

private lemma fin_neg_one_eq_mk {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    (-1 : Fin M) = ⟨M - 1, by omega⟩ := by
  symm; apply eq_neg_of_add_eq_zero_left
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
    Nat.sub_add_cancel (by omega : 1 ≤ M)]

private lemma cycleGraph_adj_mk_iff {M a b : ℕ} (hM : 3 ≤ M) (ha : a < M) (hb : b < M) :
    (SimpleGraph.cycleGraph M).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
      b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = M) ∨ (b = 0 ∧ a + 1 = M) := by
  have : NeZero M := ⟨by omega⟩
  have heq : ∀ x y : ℕ, (hx : x < M) → (hy : y < M) →
      ((⟨x, hx⟩ : Fin M) = ⟨y, hy⟩ + 1 ↔ x = y + 1 ∨ (x = 0 ∧ y + 1 = M)) := fun x y hx hy ↦ by
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
    by_cases hy1 : y + 1 < M
    · rw [Nat.mod_eq_of_lt hy1]; omega
    · rw [show y + 1 = M by omega, Nat.mod_self]; omega
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1' | h1'
    · rcases (heq b a hb ha).mp h1' with hba | ⟨hb0, haM⟩
      · exact Or.inl hba
      · exact Or.inr (Or.inr (Or.inr ⟨hb0, haM⟩))
    · rcases (heq a b ha hb).mp h1' with hab | ⟨ha0, hbM⟩
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inr (Or.inl ⟨ha0, hbM⟩))
  · rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have := (heq (a + 1) a hb ha).mpr (Or.inl rfl)
      rw [this]; exact TauCeti.cycleGraph_adj_add_one hM ⟨a, ha⟩
    · have := (heq (b + 1) b ha hb).mpr (Or.inl rfl)
      rw [this]; exact (TauCeti.cycleGraph_adj_add_one hM ⟨b, hb⟩).symm
    · have := (heq 0 b ha hb).mpr (Or.inr ⟨rfl, rfl⟩)
      rw [this]; exact (TauCeti.cycleGraph_adj_add_one hM ⟨b, hb⟩).symm
    · have := (heq 0 a hb ha).mpr (Or.inr ⟨rfl, rfl⟩)
      rw [this]; exact TauCeti.cycleGraph_adj_add_one hM ⟨a, ha⟩

private lemma torusGrid_adj_mk_iff {M a1 a2 b1 b2 : ℕ} (hM : 3 ≤ M)
    (ha1 : a1 < M) (ha2 : a2 < M) (hb1 : b1 < M) (hb2 : b2 < M) :
    (torusGrid M).Adj (⟨a1, ha1⟩, ⟨a2, ha2⟩) (⟨b1, hb1⟩, ⟨b2, hb2⟩) ↔
      ((b1 = a1 + 1 ∨ a1 = b1 + 1 ∨ (a1 = 0 ∧ b1 + 1 = M) ∨ (b1 = 0 ∧ a1 + 1 = M)) ∧
        a2 = b2) ∨
      ((b2 = a2 + 1 ∨ a2 = b2 + 1 ∨ (a2 = 0 ∧ b2 + 1 = M) ∨ (b2 = 0 ∧ a2 + 1 = M)) ∧
        a1 = b1) := by
  rw [torusGrid_adj, cycleGraph_adj_mk_iff hM ha1 hb1, cycleGraph_adj_mk_iff hM ha2 hb2,
    Fin.ext_iff, Fin.ext_iff]

private lemma torusGrid_neighborFinset_eq {L' : ℕ} (x : Fin (L' + 3) × Fin (L' + 3)) :
    (torusGrid (L' + 3)).neighborFinset x =
      {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, torusGrid_adj, fin_cycle_adj_iff_add_sub,
    fin_cycle_adj_iff_add_sub]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨Or.inl h1, h2.symm⟩
    · exact Or.inl ⟨Or.inr h1, h2.symm⟩
    · exact Or.inr ⟨Or.inl h2, h1.symm⟩
    · exact Or.inr ⟨Or.inr h2, h1.symm⟩

end Helpers

/-! ### 2. Non-Uniform `P₃ → P₄` and `P₄ → P₅` Extensions on `torusGrid L` -/

section NonUniformExtensions

private def straightP3Emb (L' : ℕ) : Fin 3 ↪ Fin (L' + 5) × Fin (L' + 5) :=
  ⟨fun i ↦ (⟨i.1, by omega⟩, ⟨0, by omega⟩), fun _ _ h ↦
    Fin.ext (congrArg (fun x : Fin (L' + 5) × Fin (L' + 5) ↦ x.1.1) h)⟩

private def bentP3Emb (L' : ℕ) : Fin 3 ↪ Fin (L' + 5) × Fin (L' + 5) :=
  ⟨![(⟨1, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩),
      (⟨0, by omega⟩, ⟨1, by omega⟩)],
    fun p q h ↦ by
      fin_cases p <;> fin_cases q <;> first | rfl | (simp [Prod.ext_iff] at h)⟩

private def straightP4Emb (L' : ℕ) : Fin 4 ↪ Fin (L' + 6) × Fin (L' + 6) :=
  ⟨fun i ↦ (⟨i.1, by omega⟩, ⟨0, by omega⟩), fun _ _ h ↦
    Fin.ext (congrArg (fun x : Fin (L' + 6) × Fin (L' + 6) ↦ x.1.1) h)⟩

private def bentP4Emb (L' : ℕ) : Fin 4 ↪ Fin (L' + 6) × Fin (L' + 6) :=
  ⟨![(⟨2, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩),
      (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩)],
    fun p q h ↦ by
      fin_cases p <;> fin_cases q <;> first | rfl | (simp [Prod.ext_iff] at h)⟩

private lemma fin_mk_add_one_eq {M a : ℕ} [NeZero M] {ha0 : a < M} (ha : a + 1 < M) :
    (⟨a, ha0⟩ : Fin M) + 1 = ⟨a + 1, ha⟩ := by
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
    Nat.mod_eq_of_lt ha]

private lemma fin_mk_sub_one_eq {M a : ℕ} [NeZero M] {ha : a + 1 < M} (ha0 : a < M) :
    (⟨a + 1, ha⟩ : Fin M) - 1 = ⟨a, ha0⟩ := by
  apply add_right_cancel (b := (1 : Fin M))
  rw [sub_add_eq_add_sub, add_sub_cancel_right, fin_mk_add_one_eq ha]

/-- For `5 ≤ L`, straight `P₃` `(0,0)-(1,0)-(2,0)` in `torusGrid L` has `3` extensions to `P₄` at
the tip (`line 678` / `\eqref{eq:alginv2}`). -/
theorem torusGrid_straightP3_extCount {L : ℕ} (hL : 5 ≤ L) :
    ∃ ι' : Fin 3 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) (SimpleGraph.pathGraph 3) ι' ∧
      graphExtCount (torusGrid L) (SimpleGraph.pathGraph 4) 3 ι' = 3 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  let ι' := straightP3Emb L'
  have hocc : graphOccursAt (torusGrid (L' + 5)) (SimpleGraph.pathGraph 3) ι' := by
    rw [graphOccursAt_iff]; intro p q
    fin_cases p <;> fin_cases q <;>
      dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk] <;>
      rw [SimpleGraph.pathGraph_adj, torusGrid_adj_mk_iff (by omega)] <;> simp
  refine ⟨ι', hocc, ?_⟩
  change graphExtCount (torusGrid (L' + 5)) (SimpleGraph.pathGraph (1 + 3))
    (Fin.last (1 + 2)) ι' = 3
  rw [graphExtCount_pathGraph_last (torusGrid (L' + 5)) 1 ι' hocc,
    show (Fin.last (1 + 1) : Fin 3) = 2 from rfl,
    show (Fin.castSucc (Fin.last 1) : Fin 3) = 1 from rfl,
    torusGrid_neighborFinset_eq (L' := L' + 2) (ι' 2)]
  have hx : (ι' 2).1 = ⟨2, by omega⟩ := rfl
  have hy : (ι' 2).2 = ⟨0, by omega⟩ := rfl
  have hp1 : (⟨2, by omega⟩ : Fin (L' + 5)) + 1 = ⟨3, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hm1 : (⟨2, by omega⟩ : Fin (L' + 5)) - 1 = ⟨1, by omega⟩ := fin_mk_sub_one_eq (by omega)
  have hy1 : (⟨0, by omega⟩ : Fin (L' + 5)) + 1 = ⟨1, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hym1 : (⟨0, by omega⟩ : Fin (L' + 5)) - 1 = ⟨L' + 4, by omega⟩ := by
    change (0 : Fin (L' + 5)) - 1 = ⟨(L' + 5) - 1, by omega⟩
    rw [zero_sub, fin_neg_one_eq_mk (by omega)]
  rw [hx, hy, hp1, hm1, hy1, hym1]
  have hkeep3 : (⟨3, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨3, by omega⟩, ⟨0, by omega⟩) := by
    refine ⟨by simp [ι', straightP3Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hdrop1 : ¬ ((⟨1, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨1, by omega⟩, ⟨0, by omega⟩)) := by
    rintro ⟨hne, _⟩; exact hne rfl
  have hkeepU : (⟨2, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨2, by omega⟩, ⟨1, by omega⟩) := by
    refine ⟨by simp [ι', straightP3Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hkeepD : (⟨2, by omega⟩, (⟨L' + 4, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 →
        ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨2, by omega⟩, ⟨L' + 4, by omega⟩) := by
    refine ⟨by simp [ι', straightP3Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP3Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  rw [Finset.filter_insert, ite_eq_left hkeep3, Finset.filter_insert, ite_eq_right hdrop1,
    Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_left hkeepD]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h; simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h; omega
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h
    omega

/-- For `5 ≤ L`, bent `P₃` `(1,0)-(0,0)-(0,1)` in `torusGrid L` has `2` extensions to `P₄` at
the tip (`(1,1)` closes a `C₄`). -/
theorem torusGrid_bentP3_extCount {L : ℕ} (hL : 5 ≤ L) :
    ∃ ι' : Fin 3 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) (SimpleGraph.pathGraph 3) ι' ∧
      graphExtCount (torusGrid L) (SimpleGraph.pathGraph 4) 3 ι' = 2 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  let ι' := bentP3Emb L'
  have hocc : graphOccursAt (torusGrid (L' + 5)) (SimpleGraph.pathGraph 3) ι' := by
    rw [graphOccursAt_iff]; intro p q
    fin_cases p <;> fin_cases q <;>
      dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      rw [SimpleGraph.pathGraph_adj, torusGrid_adj_mk_iff (by omega)] <;> simp
  refine ⟨ι', hocc, ?_⟩
  change graphExtCount (torusGrid (L' + 5)) (SimpleGraph.pathGraph (1 + 3))
    (Fin.last (1 + 2)) ι' = 2
  rw [graphExtCount_pathGraph_last (torusGrid (L' + 5)) 1 ι' hocc,
    show (Fin.last (1 + 1) : Fin 3) = 2 from rfl,
    show (Fin.castSucc (Fin.last 1) : Fin 3) = 1 from rfl,
    torusGrid_neighborFinset_eq (L' := L' + 2) (ι' 2)]
  have hx : (ι' 2).1 = ⟨0, by omega⟩ := rfl
  have hy : (ι' 2).2 = ⟨1, by omega⟩ := rfl
  have hxp1 : (⟨0, by omega⟩ : Fin (L' + 5)) + 1 = ⟨1, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hxm1 : (⟨0, by omega⟩ : Fin (L' + 5)) - 1 = ⟨L' + 4, by omega⟩ := by
    change (0 : Fin (L' + 5)) - 1 = ⟨(L' + 5) - 1, by omega⟩
    rw [zero_sub, fin_neg_one_eq_mk (by omega)]
  have hyp1 : (⟨1, by omega⟩ : Fin (L' + 5)) + 1 = ⟨2, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hym1 : (⟨1, by omega⟩ : Fin (L' + 5)) - 1 = ⟨0, by omega⟩ := fin_mk_sub_one_eq (by omega)
  rw [hx, hy, hxp1, hxm1, hyp1, hym1]
  have hdropR : ¬ ((⟨1, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨1, by omega⟩, ⟨1, by omega⟩)) := by
    rintro ⟨_, h⟩
    apply h 0 (by decide)
    dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]
    rw [torusGrid_adj_mk_iff (by omega)]; simp
  have hkeepL : (⟨L' + 4, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 →
        ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨L' + 4, by omega⟩, ⟨1, by omega⟩) := by
    refine ⟨by simp [ι', bentP3Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_one]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hkeepU : (⟨0, by omega⟩, (⟨2, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨0, by omega⟩, ⟨2, by omega⟩) := by
    refine ⟨by simp [ι', bentP3Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP3Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_one]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hdropD : ¬ ((⟨0, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 5))) ≠ ι' 1 ∧
      ∀ i : Fin 3, i ≠ 2 → ¬ (torusGrid (L' + 5)).Adj (ι' i) (⟨0, by omega⟩, ⟨0, by omega⟩)) := by
    rintro ⟨hne, _⟩; exact hne rfl
  rw [Finset.filter_insert, ite_eq_right hdropR, Finset.filter_insert, ite_eq_left hkeepL,
    Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_right hdropD,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_empty]
  · exact Finset.notMem_empty _
  · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Prod.ext_iff, Fin.ext_iff]
    omega

/-- For `6 ≤ L`, straight `P₄` `(0,0)-(1,0)-(2,0)-(3,0)` in `torusGrid L` has `3` extensions to
`P₅` at the tip. -/
theorem torusGrid_straightP4_extCount {L : ℕ} (hL : 6 ≤ L) :
    ∃ ι' : Fin 4 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) (SimpleGraph.pathGraph 4) ι' ∧
      graphExtCount (torusGrid L) (SimpleGraph.pathGraph 5) 4 ι' = 3 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  let ι' := straightP4Emb L'
  have hocc : graphOccursAt (torusGrid (L' + 6)) (SimpleGraph.pathGraph 4) ι' := by
    rw [graphOccursAt_iff]; intro p q
    fin_cases p <;> fin_cases q <;>
      dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk] <;>
      rw [SimpleGraph.pathGraph_adj, torusGrid_adj_mk_iff (by omega)] <;> simp
  refine ⟨ι', hocc, ?_⟩
  change graphExtCount (torusGrid (L' + 6)) (SimpleGraph.pathGraph (2 + 3))
    (Fin.last (2 + 2)) ι' = 3
  rw [graphExtCount_pathGraph_last (torusGrid (L' + 6)) 2 ι' hocc,
    show (Fin.last (2 + 1) : Fin 4) = 3 from rfl,
    show (Fin.castSucc (Fin.last 2) : Fin 4) = 2 from rfl,
    torusGrid_neighborFinset_eq (L' := L' + 3) (ι' 3)]
  have hx : (ι' 3).1 = ⟨3, by omega⟩ := rfl
  have hy : (ι' 3).2 = ⟨0, by omega⟩ := rfl
  have hxp1 : (⟨3, by omega⟩ : Fin (L' + 6)) + 1 = ⟨4, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hxm1 : (⟨3, by omega⟩ : Fin (L' + 6)) - 1 = ⟨2, by omega⟩ := fin_mk_sub_one_eq (by omega)
  have hyp1 : (⟨0, by omega⟩ : Fin (L' + 6)) + 1 = ⟨1, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hym1 : (⟨0, by omega⟩ : Fin (L' + 6)) - 1 = ⟨L' + 5, by omega⟩ := by
    change (0 : Fin (L' + 6)) - 1 = ⟨(L' + 6) - 1, by omega⟩
    rw [zero_sub, fin_neg_one_eq_mk (by omega)]
  rw [hx, hy, hxp1, hxm1, hyp1, hym1]
  have hkeep4 : (⟨4, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨4, by omega⟩, ⟨0, by omega⟩) := by
    refine ⟨by simp [ι', straightP4Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hdrop2 : ¬ ((⟨2, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨2, by omega⟩, ⟨0, by omega⟩)) := by
    rintro ⟨hne, _⟩; exact hne rfl
  have hkeepU : (⟨3, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨3, by omega⟩, ⟨1, by omega⟩) := by
    refine ⟨by simp [ι', straightP4Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hkeepD : (⟨3, by omega⟩, (⟨L' + 5, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 →
        ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨3, by omega⟩, ⟨L' + 5, by omega⟩) := by
    refine ⟨by simp [ι', straightP4Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', straightP4Emb, Function.Embedding.coeFn_mk]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  rw [Finset.filter_insert, ite_eq_left hkeep4, Finset.filter_insert, ite_eq_right hdrop2,
    Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_left hkeepD]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h; simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h; omega
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h
    omega

/-- For `6 ≤ L`, bent `P₄` `(2,0)-(1,0)-(0,0)-(0,1)` in `torusGrid L` has `2` extensions to `P₅`
at the tip. -/
theorem torusGrid_bentP4_extCount {L : ℕ} (hL : 6 ≤ L) :
    ∃ ι' : Fin 4 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) (SimpleGraph.pathGraph 4) ι' ∧
      graphExtCount (torusGrid L) (SimpleGraph.pathGraph 5) 4 ι' = 2 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  let ι' := bentP4Emb L'
  have hocc : graphOccursAt (torusGrid (L' + 6)) (SimpleGraph.pathGraph 4) ι' := by
    rw [graphOccursAt_iff]; intro p q
    fin_cases p <;> fin_cases q <;>
      dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      rw [SimpleGraph.pathGraph_adj, torusGrid_adj_mk_iff (by omega)] <;> simp
  refine ⟨ι', hocc, ?_⟩
  change graphExtCount (torusGrid (L' + 6)) (SimpleGraph.pathGraph (2 + 3))
    (Fin.last (2 + 2)) ι' = 2
  rw [graphExtCount_pathGraph_last (torusGrid (L' + 6)) 2 ι' hocc,
    show (Fin.last (2 + 1) : Fin 4) = 3 from rfl,
    show (Fin.castSucc (Fin.last 2) : Fin 4) = 2 from rfl,
    torusGrid_neighborFinset_eq (L' := L' + 3) (ι' 3)]
  have hx : (ι' 3).1 = ⟨0, by omega⟩ := rfl
  have hy : (ι' 3).2 = ⟨1, by omega⟩ := rfl
  have hxp1 : (⟨0, by omega⟩ : Fin (L' + 6)) + 1 = ⟨1, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hxm1 : (⟨0, by omega⟩ : Fin (L' + 6)) - 1 = ⟨L' + 5, by omega⟩ := by
    change (0 : Fin (L' + 6)) - 1 = ⟨(L' + 6) - 1, by omega⟩
    rw [zero_sub, fin_neg_one_eq_mk (by omega)]
  have hyp1 : (⟨1, by omega⟩ : Fin (L' + 6)) + 1 = ⟨2, by omega⟩ := fin_mk_add_one_eq (by omega)
  have hym1 : (⟨1, by omega⟩ : Fin (L' + 6)) - 1 = ⟨0, by omega⟩ := fin_mk_sub_one_eq (by omega)
  rw [hx, hy, hxp1, hxm1, hyp1, hym1]
  have hdropR : ¬ ((⟨1, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨1, by omega⟩, ⟨1, by omega⟩)) := by
    rintro ⟨_, h⟩
    apply h 1 (by decide)
    dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [torusGrid_adj_mk_iff (by omega)]; simp
  have hkeepL : (⟨L' + 5, by omega⟩, (⟨1, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 →
        ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨L' + 5, by omega⟩, ⟨1, by omega⟩) := by
    refine ⟨by simp [ι', bentP4Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_one]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hkeepU : (⟨0, by omega⟩, (⟨2, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨0, by omega⟩, ⟨2, by omega⟩) := by
    refine ⟨by simp [ι', bentP4Emb, Fin.ext_iff], fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_zero]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val_one]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · dsimp only [ι', bentP4Emb, Function.Embedding.coeFn_mk, Matrix.cons_val]
      rw [torusGrid_adj_mk_iff (by omega)]; simp
    · exact absurd rfl hi
  have hdropD : ¬ ((⟨0, by omega⟩, (⟨0, by omega⟩ : Fin (L' + 6))) ≠ ι' 2 ∧
      ∀ i : Fin 4, i ≠ 3 → ¬ (torusGrid (L' + 6)).Adj (ι' i) (⟨0, by omega⟩, ⟨0, by omega⟩)) := by
    rintro ⟨hne, _⟩; exact hne rfl
  rw [Finset.filter_insert, ite_eq_right hdropR, Finset.filter_insert, ite_eq_left hkeepL,
    Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_right hdropD,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_empty]
  · exact Finset.notMem_empty _
  · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Prod.ext_iff, Fin.ext_iff]
    omega

end NonUniformExtensions

/-! ### 3. Square-Lattice `\eqref{eq:alginv2}` Failure, Combined `P₄ + C₄`, and ER Heterogeneity -/

section StubCounterexampleAndCombinedConservation

/-- **Deterministic counterexample to literal `\eqref{eq:alginv2}` on `torusGrid 6`**:
even though `torusGrid 6` is connected, `4`-regular, triangle-free, and vertex-transitive, the
configuration `X (x, y) := if y = 0 then 0 else 1` concentrates all `(0,0,0)^{P₃}` paths on the
horizontal axis (`12` paths, each with `3` extensions), so `∑ k, [000k^{P₄}] = 36` and
`∑ k, [[000k^{P₄}]] = 36 / 1008 = 1 / 28 ≠ 12 / 432 = 1 / 36 = [[000^{P₃}]]`. -/
theorem counterexample_torusGrid_path4_stub :
    let G := torusGrid 6
    let X : Fin 6 × Fin 6 → Fin 2 := fun p ↦ if p.2 = 0 then 0 else 1
    let M : Motif 4 2 := path4Motif 0 0 0 1
    G.Connected ∧ G.IsRegularOfDegree 4 ∧ G.CliqueFree 3 ∧
      unlabeledCount G (SimpleGraph.pathGraph 4) = 1008 ∧
      unlabeledCount G (SimpleGraph.pathGraph 3) = 432 ∧
      motifCount G X (M.deleteNode 3) = 12 ∧
      (∑ k : Fin 2, motifCount G X (M.replaceLabel 3 k)) = 36 ∧
      (∑ k : Fin 2, normMotifCount G X (M.replaceLabel 3 k)) ≠
        normMotifCount G X (M.deleteNode 3) := by
  classical
  let G := torusGrid 6
  let X : Fin 6 × Fin 6 → Fin 2 := fun p ↦ if p.2 = 0 then 0 else 1
  let M : Motif 4 2 := path4Motif 0 0 0 1
  have hconn : G.Connected := torusGrid_connected (by omega)
  have hreg : G.IsRegularOfDegree 4 := torusGrid_isRegularOfDegree_four (by omega)
  have htf : G.CliqueFree 3 := torusGrid_cliqueFree_three (by omega)
  have hP4 : unlabeledCount G (SimpleGraph.pathGraph 4) = 1008 := by
    rw [torusGrid_unlabeledCount_path4 (by omega)]; norm_num
  have hP3 : unlabeledCount G (SimpleGraph.pathGraph 3) = 432 := by
    rw [torusGrid_unlabeledCount_path3 (by omega)]; norm_num
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hdel : M.deleteNode 3 = chainThreeMotif 0 0 0 := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, M, path4Motif_a, chainThreeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> simp [M, hs0, hs1, hs2]
  have hocc_row0 : ∀ ι : Fin 3 ↪ Fin 6 × Fin 6,
      motifOccursAt G X (chainThreeMotif 0 0 0) ι →
        (∀ q : Fin 3, (ι q).2 = 0) ∧
        (SimpleGraph.cycleGraph 6).Adj (ι 0).1 (ι 1).1 ∧
        (SimpleGraph.cycleGraph 6).Adj (ι 1).1 (ι 2).1 ∧
        ¬ (SimpleGraph.cycleGraph 6).Adj (ι 0).1 (ι 2).1 := by
    intro ι hι
    rcases (motifOccursAt_iff G X (chainThreeMotif 0 0 0) ι).mp hι with ⟨ha, hx⟩
    have hy : ∀ q : Fin 3, (ι q).2 = 0 := fun q ↦ by
      have hq := hx q
      dsimp [X, chainThreeMotif_x] at hq
      split_ifs at hq with h0
      · exact h0
      · exact absurd hq (by fin_cases q <;> decide)
    have a01 := (ha 0 1).mpr (by rw [chainThreeMotif_a, SimpleGraph.pathGraph_adj]; decide)
    have a12 := (ha 1 2).mpr (by rw [chainThreeMotif_a, SimpleGraph.pathGraph_adj]; decide)
    have n02 : ¬ G.Adj (ι 0) (ι 2) := fun h ↦ by
      have := (ha 0 2).mp h; simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj] at this
    rw [torusGrid_adj, hy 0, hy 1] at a01
    rw [torusGrid_adj, hy 1, hy 2] at a12
    rw [torusGrid_adj, hy 0, hy 2] at n02
    exact ⟨hy,
      a01.elim And.left (fun ⟨h, _⟩ ↦ ((SimpleGraph.cycleGraph 6).loopless.irrefl 0 h).elim),
      a12.elim And.left (fun ⟨h, _⟩ ↦ ((SimpleGraph.cycleGraph 6).loopless.irrefl 0 h).elim),
      fun h ↦ n02 (Or.inl ⟨h, rfl⟩)⟩
  have hcount12 : motifCount G X (M.deleteNode 3) = 12 := by
    rw [hdel, motifCount_def]
    have hcycle : unlabeledCount (SimpleGraph.cycleGraph 6) (SimpleGraph.pathGraph 3) = 12 := by
      rw [path3_eq_regular_triangleFree (SimpleGraph.cycleGraph 6) 2
        (fun v ↦ SimpleGraph.cycleGraph_degree_three_le)
        (cycleGraph_cliqueFree_three (by omega)), Fintype.card_fin]
    rw [← hcycle, unlabeledCount_def]
    refine Finset.card_bij
      (fun ι hι ↦ ⟨fun q ↦ (ι q).1, fun p q heq ↦ by
        have hy := (hocc_row0 ι (Finset.mem_filter.mp hι).2).1
        exact ι.injective (Prod.ext heq ((hy p).trans (hy q).symm))⟩)
      ?_ ?_ ?_
    · intro ι hι
      rcases hocc_row0 ι (Finset.mem_filter.mp hι).2 with ⟨_, h01, h12, h02⟩
      have h10 : (SimpleGraph.cycleGraph 6).Adj (ι 1).1 (ι 0).1 := h01.symm
      have h21 : (SimpleGraph.cycleGraph 6).Adj (ι 2).1 (ι 1).1 := h12.symm
      have h20 : ¬ (SimpleGraph.cycleGraph 6).Adj (ι 2).1 (ι 0).1 := fun h ↦ h02 h.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (graphOccursAt_iff _ _ _).mpr fun p q ↦ ?_⟩
      change (SimpleGraph.cycleGraph 6).Adj (ι p).1 (ι q).1 ↔ (SimpleGraph.pathGraph 3).Adj p q
      fin_cases p <;> fin_cases q <;> simp_all [SimpleGraph.pathGraph_adj]
    · intro ι₁ h₁ ι₂ h₂ heq
      have hy1 := (hocc_row0 ι₁ (Finset.mem_filter.mp h₁).2).1
      have hy2 := (hocc_row0 ι₂ (Finset.mem_filter.mp h₂).2).1
      exact DFunLike.ext ι₁ ι₂ fun q ↦
        Prod.ext (DFunLike.congr_fun heq q) ((hy1 q).trans (hy2 q).symm)
    · intro ι₁ hι₁
      have ha1 := (graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hι₁).2
      let f : Fin 3 ↪ Fin 6 × Fin 6 :=
        ⟨fun q ↦ (ι₁ q, 0), fun p q heq ↦ ι₁.injective (congrArg Prod.fst heq)⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (motifOccursAt_iff _ _ _ _).mpr ⟨fun p q ↦ ?_, fun q ↦ ?_⟩⟩,
        DFunLike.ext _ _ fun q ↦ rfl⟩
      · change G.Adj (ι₁ p, 0) (ι₁ q, 0) ↔ (chainThreeMotif 0 0 0).a.Adj p q
        rw [chainThreeMotif_a, ← ha1 p q, torusGrid_adj]
        simp
      · change X (ι₁ q, 0) = (chainThreeMotif 0 0 0).x q
        fin_cases q <;> rfl
  have hext3 : ∀ ι' : Fin 3 ↪ Fin 6 × Fin 6,
      motifOccursAt G X (M.deleteNode 3) ι' →
        graphExtCount G M.a 3 ι' = 3 := by
    intro ι' hι'
    rw [hdel] at hι'
    rcases hocc_row0 ι' hι' with ⟨hy, h01, h12, h02⟩
    have hocc' : graphOccursAt G (SimpleGraph.pathGraph 3) ι' := hι'.1
    change graphExtCount G (SimpleGraph.pathGraph (1 + 3)) (Fin.last (1 + 2)) ι' = 3
    have hnb : G.neighborFinset (ι' 2) =
        {((ι' 2).1 + 1, (ι' 2).2), ((ι' 2).1 - 1, (ι' 2).2),
          ((ι' 2).1, (ι' 2).2 + 1), ((ι' 2).1, (ι' 2).2 - 1)} :=
      torusGrid_neighborFinset_eq (L' := 3) (ι' 2)
    rw [graphExtCount_pathGraph_last G 1 ι' hocc',
      show (Fin.last (1 + 1) : Fin 3) = 2 from rfl,
      show (Fin.castSucc (Fin.last 1) : Fin 3) = 1 from rfl, hnb, hy 2]
    have hkeep_vert : ∀ y : Fin 6, y = 1 ∨ y = -1 →
        ((ι' 2).1, y) ≠ ι' 1 ∧ ∀ i : Fin 3, i ≠ 2 → ¬ G.Adj (ι' i) ((ι' 2).1, y) := by
      intro y hy_pm
      have hy0 : y ≠ 0 := by rcases hy_pm with rfl | rfl <;> decide
      have hx02 : (ι' 0).1 ≠ (ι' 2).1 :=
        fun h ↦ ι'.injective.ne (by decide) (Prod.ext h ((hy 0).trans (hy 2).symm))
      have hx12 : (ι' 1).1 ≠ (ι' 2).1 :=
        fun h ↦ ι'.injective.ne (by decide) (Prod.ext h ((hy 1).trans (hy 2).symm))
      refine ⟨fun h ↦ hy0 ((congrArg Prod.snd h).trans (hy 1)), fun i hi hadj ↦ ?_⟩
      rw [torusGrid_adj] at hadj
      fin_cases i <;> dsimp at hadj ⊢
      · rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact hy0 ((hy 0).symm.trans h2).symm
        · exact hx02 h1
      · rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact hy0 ((hy 1).symm.trans h2).symm
        · exact hx12 h1
      · exact hi rfl
    have hkeepU := hkeep_vert 1 (Or.inl rfl)
    have hkeepD := hkeep_vert (-1) (Or.inr rfl)
    have hx02 : (ι' 0).1 ≠ (ι' 2).1 :=
      fun h ↦ ι'.injective.ne (by decide) (Prod.ext h ((hy 0).trans (hy 2).symm))
    have hx_sub : ∀ (x₀ x₁ x₂ : Fin 6), x₀ = x₁ - 1 → x₁ = x₂ - 1 → x₀ = x₂ - 2 := by
      rintro _ _ x₂ rfl rfl; fin_cases x₂ <;> decide
    have hx_add : ∀ (x₀ x₁ x₂ : Fin 6), x₀ = x₁ + 1 → x₁ = x₂ + 1 → x₀ = x₂ + 2 := by
      rintro _ _ x₂ rfl rfl; fin_cases x₂ <;> decide
    have hna_p2 : ∀ z : Fin 6, ¬ (SimpleGraph.cycleGraph 6).Adj (z - 1) (z + 1) := by
      intro z h
      rcases (fin_cycle_adj_iff_add_sub (L' := 3) (z - 1) (z + 1)).mp h with h1 | h1 <;>
        (revert h1; fin_cases z <;> decide)
    have hna_m2 : ∀ z : Fin 6, ¬ (SimpleGraph.cycleGraph 6).Adj (z + 1) (z - 1) :=
      fun z h ↦ hna_p2 z h.symm
    have hna_p3 : ∀ z : Fin 6, ¬ (SimpleGraph.cycleGraph 6).Adj (z - 2) (z + 1) := by
      intro z h
      rcases (fin_cycle_adj_iff_add_sub (L' := 3) (z - 2) (z + 1)).mp h with h1 | h1 <;>
        (revert h1; fin_cases z <;> decide)
    have hna_m3 : ∀ z : Fin 6, ¬ (SimpleGraph.cycleGraph 6).Adj (z + 2) (z - 1) := by
      intro z h
      rcases (fin_cycle_adj_iff_add_sub (L' := 3) (z + 2) (z - 1)).mp h with h1 | h1 <;>
        (revert h1; fin_cases z <;> decide)
    have hneq_pm : ∀ z : Fin 6, z + 1 ≠ z - 1 := by intro z; fin_cases z <;> decide
    have h10 : (1 : Fin 6) ≠ 0 := by decide
    have hn10 : (-1 : Fin 6) ≠ 0 := by decide
    have h1n1 : (1 : Fin 6) ≠ -1 := by decide
    rw [show (0 : Fin 6) + 1 = 1 from rfl, show (0 : Fin 6) - 1 = -1 from rfl]
    rcases (fin_cycle_adj_iff_add_sub (L' := 3) (ι' 2).1 (ι' 1).1).mp h12.symm with h21 | h21 <;>
      rcases (fin_cycle_adj_iff_add_sub (L' := 3) (ι' 1).1 (ι' 0).1).mp h01.symm with h10' | h10'
    · have hx0 : (ι' 0).1 = (ι' 2).1 + 2 := hx_add _ _ _ h10' h21
      have hdropP : ¬ (((ι' 2).1 + 1, (0 : Fin 6)) ≠ ι' 1 ∧
          ∀ i : Fin 3, i ≠ 2 → ¬ G.Adj (ι' i) ((ι' 2).1 + 1, 0)) := by
        rintro ⟨hne, _⟩; exact hne (Prod.ext h21.symm (hy 1).symm)
      have hkeepM : ((ι' 2).1 - 1, (0 : Fin 6)) ≠ ι' 1 ∧
          ∀ i : Fin 3, i ≠ 2 → ¬ G.Adj (ι' i) ((ι' 2).1 - 1, 0) := by
        refine ⟨fun h ↦ hneq_pm (ι' 2).1 (h21.symm.trans (congrArg Prod.fst h).symm),
          fun i hi hadj ↦ ?_⟩
        rw [torusGrid_adj] at hadj
        fin_cases i <;> dsimp at hadj ⊢
        · rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [hx0] at ha; exact hna_m3 (ι' 2).1 ha
          · exact absurd ha (by simp [hy 0])
        · rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [h21] at ha; exact hna_m2 (ι' 2).1 ha
          · exact absurd ha (by simp [hy 1])
        · exact hi rfl
      rw [Finset.filter_insert, ite_eq_right hdropP, Finset.filter_insert, ite_eq_left hkeepM,
        Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_left hkeepD]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h; simp only [Finset.mem_singleton, Prod.ext_iff] at h; exact h1n1 h.2
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h10 h.symm; exact hn10 h.symm]
    · exfalso; apply hx02; rw [h10', h21, add_sub_cancel_right]
    · exfalso; apply hx02; rw [h10', h21, sub_add_cancel]
    · have hx0 : (ι' 0).1 = (ι' 2).1 - 2 := hx_sub _ _ _ h10' h21
      have hdropM : ¬ (((ι' 2).1 - 1, (0 : Fin 6)) ≠ ι' 1 ∧
          ∀ i : Fin 3, i ≠ 2 → ¬ G.Adj (ι' i) ((ι' 2).1 - 1, 0)) := by
        rintro ⟨hne, _⟩; exact hne (Prod.ext h21.symm (hy 1).symm)
      have hkeepP : ((ι' 2).1 + 1, (0 : Fin 6)) ≠ ι' 1 ∧
          ∀ i : Fin 3, i ≠ 2 → ¬ G.Adj (ι' i) ((ι' 2).1 + 1, 0) := by
        refine ⟨fun h ↦ hneq_pm (ι' 2).1 ((congrArg Prod.fst h).trans h21), fun i hi hadj ↦ ?_⟩
        rw [torusGrid_adj] at hadj
        fin_cases i <;> dsimp at hadj ⊢
        · rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [hx0] at ha; exact hna_p3 (ι' 2).1 ha
          · exact absurd ha (by simp [hy 0])
        · rcases hadj with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [h21] at ha; exact hna_p2 (ι' 2).1 ha
          · exact absurd ha (by simp [hy 1])
        · exact hi rfl
      rw [Finset.filter_insert, ite_eq_left hkeepP, Finset.filter_insert, ite_eq_right hdropM,
        Finset.filter_insert, ite_eq_left hkeepU, Finset.filter_singleton, ite_eq_left hkeepD]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h; simp only [Finset.mem_singleton, Prod.ext_iff] at h; exact h1n1 h.2
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h10 h.symm; exact hn10 h.symm]
  have hsum36 : (∑ k : Fin 2, motifCount G X (M.replaceLabel 3 k)) = 36 := by
    rw [sum_motifCount_replaceLabel_eq_sum_extensions]
    have hcongr : (∑ ι' : Fin 3 ↪ Fin 6 × Fin 6,
        if motifOccursAt G X (M.deleteNode 3) ι' then graphExtCount G M.a 3 ι' else 0) =
        ∑ ι' : Fin 3 ↪ Fin 6 × Fin 6,
          if motifOccursAt G X (M.deleteNode 3) ι' then 3 else 0 := by
      refine Finset.sum_congr rfl fun ι' _ ↦ ?_
      split_ifs with h
      · exact hext3 ι' h
      · rfl
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      show (Finset.univ.filter (motifOccursAt G X (M.deleteNode 3))).card =
        motifCount G X (M.deleteNode 3) from (motifCount_def G X _).symm, hcount12]
  refine ⟨hconn, hreg, htf, hP4, hP3, hcount12, hsum36, ?_⟩
  simp_rw [normMotifCount_def, Motif.replaceLabel_a, ← Finset.sum_div]
  change ((∑ k : Fin 2, (motifCount G X (M.replaceLabel 3 k) : ℝ)) /
      (unlabeledCount G (SimpleGraph.pathGraph 4) : ℝ)) ≠
    ((motifCount G X (M.deleteNode 3) : ℝ) / (unlabeledCount G (M.deleteNode 3).a : ℝ))
  have hsum36_r : (∑ k : Fin 2, (motifCount G X (M.replaceLabel 3 k) : ℝ)) = 36 := by
    exact_mod_cast hsum36
  have hdel_a : (M.deleteNode 3).a = SimpleGraph.pathGraph 3 := by
    rw [hdel]; rfl
  rw [hsum36_r, hP4, hdel_a, hP3, hcount12]
  norm_num

/-- **Combined `P₄ + C₄` stub conservation on `κ`-regular triangle-free graphs**:
for any state labeling `X : V → Fin n` on a `κ`-regular triangle-free finite graph `G`,
summing over the tip label `k : Fin n` recovers `κ - 1` extensions per `3`-chain:
`∑ k, ([x^{P₄}_{3 ↦ k}] + [x^{C₄}_{3 ↦ k}]) = (κ - 1) [(x₀, x₁, x₂)^{P₃}]`. -/
theorem sum_motifCount_path4_add_cycle4_regular_triangleFree {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Fin n) (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) (x₀ x₁ x₂ : Fin n) :
    ∑ k : Fin n, (motifCount G X (path4Motif x₀ x₁ x₂ k) +
        motifCount G X (cycle4Motif x₀ x₁ x₂ k)) =
      (κ - 1) * motifCount G X (chainThreeMotif x₀ x₁ x₂) := by
  classical
  let M4 := path4Motif x₀ x₁ x₂ x₀
  let C4 := cycle4Motif x₀ x₁ x₂ x₀
  have hrepM4 : ∀ k : Fin n, M4.replaceLabel 3 k = path4Motif x₀ x₁ x₂ k := fun k ↦ by
    ext p q <;> [rfl; fin_cases p <;> simp [M4]]
  have hrepC4 : ∀ k : Fin n, C4.replaceLabel 3 k = cycle4Motif x₀ x₁ x₂ k := fun k ↦ by
    ext p q <;> [rfl; fin_cases p <;> simp [C4]]
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hdelM4 : M4.deleteNode 3 = chainThreeMotif x₀ x₁ x₂ := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, M4, path4Motif_a, chainThreeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> simp [M4, hs0, hs1, hs2]
  have hdelC4 : C4.deleteNode 3 = chainThreeMotif x₀ x₁ x₂ := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, C4, cycle4Motif_a, chainThreeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> simp [C4, hs0, hs1, hs2]
  simp_rw [← hrepM4, ← hrepC4, Finset.sum_add_distrib,
    sum_motifCount_replaceLabel_eq_sum_extensions, hdelM4, hdelC4, ← Finset.sum_add_distrib]
  have hext_sum : ∀ ι' : Fin 3 ↪ V, motifOccursAt G X (chainThreeMotif x₀ x₁ x₂) ι' →
      graphExtCount G M4.a 3 ι' + graphExtCount G C4.a 3 ι' = κ - 1 := by
    intro ι' hι'
    have hcom := ((graphOccursAt_iff _ _ _).mp hι'.1)
    have h01 : G.Adj (ι' 0) (ι' 1) := (hcom 0 1).mpr
      (by simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj])
    have h12 : G.Adj (ι' 1) (ι' 2) := (hcom 1 2).mpr
      (by simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj])
    have hna02 : ¬ G.Adj (ι' 0) (ι' 2) := fun h ↦ by
      have := (hcom 0 2).mp h; simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj] at this
    have hmem12 : ι' 1 ∈ G.neighborFinset (ι' 2) := (G.mem_neighborFinset _ _).mpr h12.symm
    let SP := Finset.univ.filter fun ι : Fin 4 ↪ V ↦
      graphOccursAt G M4.a ι ∧ ι' = (3 : Fin 4).succAboveEmb.trans ι
    let SC := Finset.univ.filter fun ι : Fin 4 ↪ V ↦
      graphOccursAt G C4.a ι ∧ ι' = (3 : Fin 4).succAboveEmb.trans ι
    have hdisj : Disjoint SP SC := by
      rw [Finset.disjoint_left]; intro ι hp hc
      have hp03 := ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2.1) 0 3
      have hc03 := ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2.1) 0 3
      have hna : ¬ M4.a.Adj 0 3 := by simp [M4, SimpleGraph.pathGraph_adj]
      have ha : C4.a.Adj 0 3 := by dsimp only [C4]; rw [cycle4Motif_a]; decide
      exact hna (hp03.mp (hc03.mpr ha))
    rw [graphExtCount_def, graphExtCount_def]
    change SP.card + SC.card = κ - 1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hbij : (SP ∪ SC).card = ((G.neighborFinset (ι' 2)).erase (ι' 1)).card := by
      refine Finset.card_bij (fun ι _ ↦ ι 3) ?_ ?_ ?_
      · intro ι hι
        have h1 : ι 1 = ι' 1 := by
          rcases Finset.mem_union.mp hι with hp | hc
          · exact (DFunLike.congr_fun (Finset.mem_filter.mp hp).2.2 1).symm
          · exact (DFunLike.congr_fun (Finset.mem_filter.mp hc).2.2 1).symm
        have h2 : ι 2 = ι' 2 := by
          rcases Finset.mem_union.mp hι with hp | hc
          · exact (DFunLike.congr_fun (Finset.mem_filter.mp hp).2.2 2).symm
          · exact (DFunLike.congr_fun (Finset.mem_filter.mp hc).2.2 2).symm
        have hadj23 : G.Adj (ι' 2) (ι 3) := by
          rw [← h2]
          rcases Finset.mem_union.mp hι with hp | hc
          · exact (((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hp).2.1) 2 3).mpr
              (by simp [M4, SimpleGraph.pathGraph_adj])
          · exact (((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hc).2.1) 2 3).mpr
              (by dsimp only [C4]; rw [cycle4Motif_a]; decide)
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ absurd (ι.injective (h.trans h1.symm)) (by decide),
            (G.mem_neighborFinset _ _).mpr hadj23⟩
      · intro ι₁ h₁ ι₂ h₂ h3
        have e1 : ι' = (3 : Fin 4).succAboveEmb.trans ι₁ :=
          (Finset.mem_union.mp h₁).elim (fun h ↦ (Finset.mem_filter.mp h).2.2)
            (fun h ↦ (Finset.mem_filter.mp h).2.2)
        have e2 : ι' = (3 : Fin 4).succAboveEmb.trans ι₂ :=
          (Finset.mem_union.mp h₂).elim (fun h ↦ (Finset.mem_filter.mp h).2.2)
            (fun h ↦ (Finset.mem_filter.mp h).2.2)
        exact DFunLike.ext ι₁ ι₂ fun q ↦ by
          fin_cases q
          · exact (DFunLike.congr_fun e1 0).symm.trans (DFunLike.congr_fun e2 0)
          · exact (DFunLike.congr_fun e1 1).symm.trans (DFunLike.congr_fun e2 1)
          · exact (DFunLike.congr_fun e1 2).symm.trans (DFunLike.congr_fun e2 2)
          · exact h3
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hw_ne1, hw_nbr⟩
        have h2w : G.Adj (ι' 2) w := (G.mem_neighborFinset _ _).mp hw_nbr
        have hna1w : ¬ G.Adj (ι' 1) w :=
          not_adj_of_common_neighbor_triangleFree htf h12 h2w
        have hna20 : ¬ G.Adj (ι' 2) (ι' 0) := fun h ↦ hna02 h.symm
        have hna21 : ¬ G.Adj w (ι' 1) := fun h ↦ hna1w h.symm
        have hw_ne0 : w ≠ ι' 0 := fun h ↦ hna02 (h ▸ h2w.symm)
        have hw_ne2 : w ≠ ι' 2 := h2w.ne'
        let f : Fin 4 → V := fun | 0 => ι' 0 | 1 => ι' 1 | 2 => ι' 2 | 3 => w
        have hfinj : Function.Injective f := by
          intro p q hpq
          fin_cases p <;> fin_cases q <;>
            simp only [f, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Fin.reduceEq] at hpq ⊢
          exacts [absurd hpq (ι'.injective.ne (by decide)),
            absurd hpq (ι'.injective.ne (by decide)), absurd hpq hw_ne0.symm,
            absurd hpq (ι'.injective.ne (by decide)),
            absurd hpq (ι'.injective.ne (by decide)), absurd hpq hw_ne1.symm,
            absurd hpq (ι'.injective.ne (by decide)),
            absurd hpq (ι'.injective.ne (by decide)), absurd hpq hw_ne2.symm,
            absurd hpq hw_ne0, absurd hpq hw_ne1, absurd hpq hw_ne2]
        refine ⟨⟨f, hfinj⟩, Finset.mem_union.mpr ?_, rfl⟩
        by_cases h0w : G.Adj (ι' 0) w
        · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (graphOccursAt_iff _ _ _).mpr ?_, DFunLike.ext _ _ fun r ↦ by fin_cases r <;> rfl⟩
          intro p q
          change G.Adj (f p) (f q) ↔ (SimpleGraph.cycleGraph 4).Adj p q
          fin_cases p <;> fin_cases q <;>
            simp only [f, h01, h01.symm, h12, h12.symm, h2w, h2w.symm, h0w, h0w.symm,
              hna02, hna20, hna1w, hna21, G.loopless.irrefl] <;> decide
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (graphOccursAt_iff _ _ _).mpr ?_, DFunLike.ext _ _ fun r ↦ by fin_cases r <;> rfl⟩
          have hw0 : ¬ G.Adj w (ι' 0) := fun h ↦ h0w h.symm
          intro p q
          change G.Adj (f p) (f q) ↔ (SimpleGraph.pathGraph 4).Adj p q
          fin_cases p <;> fin_cases q <;>
            simp only [f, h01, h01.symm, h12, h12.symm, h2w, h2w.symm,
              h0w, hw0, hna02, hna20, hna1w, hna21, G.loopless.irrefl] <;> decide
    rw [hbij, Finset.card_erase_of_mem hmem12, SimpleGraph.card_neighborFinset_eq_degree,
      hreg (ι' 2)]
  calc ∑ ι' : Fin 3 ↪ V,
        ((if motifOccursAt G X (chainThreeMotif x₀ x₁ x₂) ι' then
            graphExtCount G M4.a 3 ι' else 0) +
          if motifOccursAt G X (chainThreeMotif x₀ x₁ x₂) ι' then
            graphExtCount G C4.a 3 ι' else 0)
      = ∑ ι' : Fin 3 ↪ V,
          if motifOccursAt G X (chainThreeMotif x₀ x₁ x₂) ι' then κ - 1 else 0 := by
        refine Finset.sum_congr rfl fun ι' _ ↦ ?_
        split_ifs with h
        · exact hext_sum ι' h
        · simp
    _ = (κ - 1) * motifCount G X (chainThreeMotif x₀ x₁ x₂) := by
        rw [motifCount_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι' _ ↦ by split_ifs <;> ring

/-- **Degree-heterogeneous link conservation failure (`line 1732`)**: on `SimpleGraph.pathGraph 3`
(connected and triangle-free with mean degree `κ_mean = [K₂] / [K₁] = 4 / 3`), heterogeneous
conservation `[SS] + [II] + 2 [IS] = [K₂] = 4` holds for every labeling, whereas homogeneous
conservation `[II] + [IS] = κ [I]` and `[IS] + [SS] = κ [S]` fail for `κ_mean = 4 / 3` on
`![1, 0, 1]`, and no single constant `κ : ℝ` works simultaneously on `![1, 0, 1]` and `![0, 1, 0]`.
-/
theorem counterexample_path3_heterogeneous_missing_conservation :
    let G := SimpleGraph.pathGraph 3
    let X₁ : Fin 3 → Fin 2 := ![1, 0, 1]
    let X₂ : Fin 3 → Fin 2 := ![0, 1, 0]
    let κMean : ℝ := (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) /
      (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ)
    G.Connected ∧ G.CliqueFree 3 ∧
      unlabeledCount G (⊤ : SimpleGraph (Fin 1)) = 3 ∧
      unlabeledCount G (⊤ : SimpleGraph (Fin 2)) = 4 ∧ κMean = 4 / 3 ∧
      (∀ X : Fin 3 → Fin 2,
        motifCount G X (edgeMotif 0 0) + motifCount G X (edgeMotif 1 1) +
          2 * motifCount G X (edgeMotif 1 0) = 4) ∧
      ((motifCount G X₁ (edgeMotif 1 1) : ℝ) + (motifCount G X₁ (edgeMotif 1 0) : ℝ) ≠
        κMean * (motifCount G X₁ (nodeMotif 1) : ℝ)) ∧
      ((motifCount G X₁ (edgeMotif 1 0) : ℝ) + (motifCount G X₁ (edgeMotif 0 0) : ℝ) ≠
        κMean * (motifCount G X₁ (nodeMotif 0) : ℝ)) ∧
      (¬ ∃ κ : ℝ,
        (motifCount G X₁ (edgeMotif 1 1) : ℝ) + (motifCount G X₁ (edgeMotif 1 0) : ℝ) =
          κ * (motifCount G X₁ (nodeMotif 1) : ℝ) ∧
        (motifCount G X₂ (edgeMotif 1 1) : ℝ) + (motifCount G X₂ (edgeMotif 1 0) : ℝ) =
          κ * (motifCount G X₂ (nodeMotif 1) : ℝ)) := by
  classical
  let G := SimpleGraph.pathGraph 3
  let X₁ : Fin 3 → Fin 2 := ![1, 0, 1]
  let X₂ : Fin 3 → Fin 2 := ![0, 1, 0]
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have htf : G.CliqueFree 3 := by
    intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨u, v, w, huv, huw, hvw, rfl⟩
    have hcl := hs.isClique
    have h01 : G.Adj u v := hcl (by simp) (by simp) huv
    have h02 : G.Adj u w := hcl (by simp) (by simp) huw
    have h12 : G.Adj v w := hcl (by simp) (by simp) hvw
    rw [SimpleGraph.pathGraph_adj] at h01 h02 h12
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  have hK1 : unlabeledCount G (⊤ : SimpleGraph (Fin 1)) = 3 := by
    rw [unlabeledCount_complete_one, Fintype.card_fin]
  have hK2 : unlabeledCount G (⊤ : SimpleGraph (Fin 2)) = 4 := by
    rw [unlabeledCount_complete_two_eq_sum_degree, Fin.sum_univ_three]
    have d0 : G.degree 0 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : G.neighborFinset 0 = {1} := by
        ext v; fin_cases v <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [this, Finset.card_singleton]
    have d1 : G.degree 1 = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : G.neighborFinset 1 = {0, 2} := by
        ext v; fin_cases v <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [this, Finset.card_pair (by decide)]
    have d2 : G.degree 2 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : G.neighborFinset 2 = {1} := by
        ext v; fin_cases v <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [this, Finset.card_singleton]
    omega
  have hcount_node : ∀ (X : Fin 3 → Fin 2) (c : Fin 2),
      motifCount G X (nodeMotif c) = ∑ v : Fin 3, if X v = c then 1 else 0 := fun X c ↦ by
    rw [motifCount_def, ← Finset.card_filter]
    refine Finset.card_bij (fun ι _ ↦ ι 0) ?_ ?_ ?_
    · intro ι hι
      have hx := ((motifOccursAt_iff G X (nodeMotif c) ι).mp (Finset.mem_filter.mp hι).2).2 0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [nodeMotif_x] using hx⟩
    · intro ι₁ _ ι₂ _ h
      exact DFunLike.ext ι₁ ι₂ fun q ↦ by rw [Subsingleton.elim q 0]; exact h
    · intro v hv
      refine ⟨⟨fun _ ↦ v, fun p q _ ↦ Subsingleton.elim p q⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (motifOccursAt_iff _ _ _ _).mpr
          ⟨fun p q ↦ by rw [Subsingleton.elim p 0, Subsingleton.elim q 0]; simp [nodeMotif_a],
           fun q ↦ by rw [Subsingleton.elim q 0]; exact (Finset.mem_filter.mp hv).2⟩⟩, rfl⟩
  have hcount_edge : ∀ (X : Fin 3 → Fin 2) (a b : Fin 2),
      motifCount G X (edgeMotif a b) =
        ((({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)).filter
          fun p ↦ X p.1 = a ∧ X p.2 = b)).card := fun X a b ↦ by
    rw [motifCount_def]
    refine Finset.card_bij (fun ι _ ↦ (ι 0, ι 1)) ?_ ?_ ?_
    · intro ι hι
      rcases (motifOccursAt_iff G X (edgeMotif a b) ι).mp (Finset.mem_filter.mp hι).2 with
        ⟨ha, hx⟩
      have hadj : (SimpleGraph.pathGraph 3).Adj (ι 0) (ι 1) :=
        (ha 0 1).mpr (by rw [edgeMotif_a]; decide)
      rw [SimpleGraph.pathGraph_adj] at hadj
      have h0 := hx 0; have h1 := hx 1
      simp only [edgeMotif_x, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      refine Finset.mem_filter.mpr ⟨?_, h0, h1⟩
      generalize h0' : ι 0 = u at hadj ⊢
      generalize h1' : ι 1 = v at hadj ⊢
      fin_cases u <;> fin_cases v <;> simp_all
    · intro ι₁ _ ι₂ _ h
      exact DFunLike.ext ι₁ ι₂ fun q ↦ by
        fin_cases q <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, ha, hb⟩
      have hpair : p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 2) ∨ p = (2, 1) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hp_mem
      have hpne : p.1 ≠ p.2 := by rcases hpair with rfl | rfl | rfl | rfl <;> decide
      have hadj : (SimpleGraph.pathGraph 3).Adj p.1 p.2 := by
        rcases hpair with rfl | rfl | rfl | rfl <;> rw [SimpleGraph.pathGraph_adj] <;> decide
      let f : Fin 2 → Fin 3 := ![p.1, p.2]
      have hfinj : Function.Injective f := by
        intro q₁ q₂ hq
        fin_cases q₁ <;> fin_cases q₂ <;>
          first | rfl | exact absurd hq hpne | exact absurd hq hpne.symm
      refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (motifOccursAt_iff _ _ _ _).mpr ⟨fun q₁ q₂ ↦ ?_, fun q ↦ ?_⟩⟩, rfl⟩
      · fin_cases q₁ <;> fin_cases q₂ <;> simp [f, G, hadj, hadj.symm]
      · fin_cases q <;> [exact ha; exact hb]
  have hκMean : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) /
      (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) = 4 / 3 := by
    rw [hK1, hK2]; norm_num
  have hhet : ∀ X : Fin 3 → Fin 2, motifCount G X (edgeMotif 0 0) + motifCount G X (edgeMotif 1 1) +
      2 * motifCount G X (edgeMotif 1 0) = 4 := fun X ↦
    (sum_motifCount_edge_sis_het G X).trans hK2
  have hn1_X1 : motifCount G X₁ (nodeMotif 1) = 2 := by
    rw [hcount_node, Fin.sum_univ_three]; simp [X₁]
  have hn0_X1 : motifCount G X₁ (nodeMotif 0) = 1 := by
    rw [hcount_node, Fin.sum_univ_three]; simp [X₁]
  have hn1_X2 : motifCount G X₂ (nodeMotif 1) = 1 := by
    rw [hcount_node, Fin.sum_univ_three]; simp [X₂]
  have he11_X1 : motifCount G X₁ (edgeMotif 1 1) = 0 := by
    rw [hcount_edge]; decide
  have he10_X1 : motifCount G X₁ (edgeMotif 1 0) = 2 := by
    rw [hcount_edge]; decide
  have he00_X1 : motifCount G X₁ (edgeMotif 0 0) = 0 := by
    rw [hcount_edge]; decide
  have he11_X2 : motifCount G X₂ (edgeMotif 1 1) = 0 := by
    rw [hcount_edge]; decide
  have he10_X2 : motifCount G X₂ (edgeMotif 1 0) = 2 := by
    rw [hcount_edge]; decide
  refine ⟨hconn, htf, hK1, hK2, hκMean, hhet, ?_, ?_, ?_⟩
  · rw [hκMean, he11_X1, he10_X1, hn1_X1]; norm_num
  · rw [hκMean, he10_X1, he00_X1, hn0_X1]; norm_num
  · rintro ⟨κ, h1, h2⟩
    rw [he11_X1, he10_X1, hn1_X1] at h1
    rw [he11_X2, he10_X2, hn1_X2] at h2
    norm_num at h1 h2
    linarith

end StubCounterexampleAndCombinedConservation

end Papers.arxiv_2111_07643
