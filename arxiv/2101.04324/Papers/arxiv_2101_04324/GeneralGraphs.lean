/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Zhang, Huiqiu Lin, "Perfect matching
   and distance spectral radius in graphs and bipartite graphs", arXiv:2101.04324,
   https://arxiv.org/abs/2101.04324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04324.BarrierReduction
public import Papers.arxiv_2101_04324.ExtremalSpectra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Distance Spectral Radius and Perfect Matchings in General Graphs (`arXiv:2101.04324v1`)

This module proves Theorem 1.1 (``) of Zhang and Lin (`arXiv:2101.04324v1`) in its exact
repaired form for connected finite simple graphs of even order `n ≥ 4`:

1. `theorem_pm_small`: for even $4 \le n \le 8$, if
   $\lambda_1(D(G)) \le \lambda_1(D(S_{n, n/2 - 1}))$, then $G$ has a perfect matching unless
   $G \cong S_{n, n/2 - 1}$.
2. `theorem_pm_small_iff`: iff characterization for even $4 \le n \le 8$.
3. `theorem_pm_large`: for even $n \ge 10$, if
   $\lambda_1(D(G)) \le \lambda_1(D(G^*(n)))$, then $G$ has a perfect matching unless
   $G \cong G^*(n)$.
4. `theorem_pm_large_iff`: iff characterization for even $n \ge 10$.
5. `theorem_pm_twelve`: the paper's stated $n \ge 12$ specialization of Theorem 1.1(ii).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2101_04324.theorem_pm_small`
- `Papers.arxiv_2101_04324.theorem_pm_small_iff`
- `Papers.arxiv_2101_04324.theorem_pm_large`
- `Papers.arxiv_2101_04324.theorem_pm_large_iff`
- `Papers.arxiv_2101_04324.theorem_pm_twelve`
- `Papers.arxiv_2101_04324.not_theorem_pm_part_one`
- `Papers.arxiv_2101_04324.joint_nonvacuity_general_graphs`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04324v1`):
- Theorem 1.1(i) (``, lines 156–159) and conclusion (lines 406–407): `theorem_pm_small`,
  `theorem_pm_small_iff`.
- Theorem 1.1(ii) (``, lines 160–161) and conclusion (lines 406–407):
  `theorem_pm_large`, `theorem_pm_large_iff`, `theorem_pm_twelve`.

## Formalization notes

In `arXiv:2101.04324v1` (Theorem 1.1, lines 159–160, and Claim 5, lines 395–404), the boundary
value $n = 10$ is assigned to part (i) ($S_{n, n/2 - 1}$), whereas
`counterexample_theorem_pm_ten` (`Papers/arxiv_2101_04324/ExtremalSpectra.lean`) proves that
$G^*(10)$ has strictly smaller distance spectral radius than $S_{10,4}$ and admits no perfect
matching. Accordingly, `theorem_pm_small` covers $4 \le n \le 8$ and `theorem_pm_large` covers all
even $n \ge 10$ (including `theorem_pm_twelve` for $n \ge 12$). See
`Papers/arxiv_2101_04324/README.md` (`## Formalization Notes`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2101_04324

private lemma iso_tilde_of_not_hasPerfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching)
    (hmin : ∀ s : ℕ, 1 ≤ s → 2 * s + 2 ≤ n →
      (tildeGraph n s).distanceSpecRadius ≤ G.distanceSpecRadius →
      (tildeGraph n s).distanceSpecRadius = G.distanceSpecRadius) :
    ∃ s : ℕ, 1 ≤ s ∧ 2 * s + 2 ≤ n ∧ Nonempty (G ≃g tildeGraph n s) := by
  obtain ⟨s, q, m, H, ⟨φ⟩, hs, hq, _heven_qs, hodd, hsum, _hGH, hrad_G, hiff_G⟩ :=
    exists_joinCliqueUnion_supergraph_of_not_hasPerfectMatching hconn hcard heven hno
  have hm_pos : ∀ i : Fin q, 1 ≤ m i := fun i ↦ (hodd i).pos
  have hq_le_sum : q ≤ ∑ i : Fin q, m i := by
    calc q = ∑ _i : Fin q, 1 := by simp
      _ ≤ ∑ i : Fin q, m i := Finset.sum_le_sum fun i _ ↦ hm_pos i
  have hsq : s + q ≤ n := by omega
  have h2s2 : 2 * s + 2 ≤ n := by omega
  obtain ⟨hle₁, hiff₁⟩ := claim_pm_one hs hq hodd hsum
  obtain ⟨hle₂, hiff₂⟩ := claim_pm_two hs hq hsq
  have hle_tilde : (tildeGraph n s).distanceSpecRadius ≤ G.distanceSpecRadius :=
    hle₂.trans (hle₁.trans hrad_G)
  have heq_tilde : (tildeGraph n s).distanceSpecRadius = G.distanceSpecRadius :=
    hmin s hs h2s2 hle_tilde
  have heq_G : (joinCliqueUnion s m).distanceSpecRadius = G.distanceSpecRadius :=
    le_antisymm hrad_G (by linarith [hle₁, hle₂])
  have heq_one : (joinCliqueUnion s m).distanceSpecRadius =
      (doubleJoinGraph n s q).distanceSpecRadius :=
    le_antisymm (by linarith [hrad_G, hle₂]) hle₁
  have heq_two : (doubleJoinGraph n s q).distanceSpecRadius =
      (tildeGraph n s).distanceSpecRadius :=
    le_antisymm (by linarith [hle₁, hrad_G]) hle₂
  have hG_eq_H : G = H := hiff_G.mp heq_G
  obtain ⟨iso₁⟩ := hiff₁.mp heq_one
  obtain ⟨iso₂⟩ := hiff₂.mp heq_two
  refine ⟨s, hs, h2s2, ⟨?_⟩⟩
  rw [hG_eq_H]
  exact φ.trans (iso₁.trans iso₂)

/-- **Theorem 1.1 (repaired part (i), $4 \le n \le 8$)** (`main.tex`, lines 156–159, 382–407):
if $G$ is a connected finite graph of even order $n$ with $4 \le n \le 8$ and
$\lambda_1(D(G)) \le \lambda_1(D(S_{n, n/2 - 1}))$, then $G$ contains a perfect matching unless
$G \cong S_{n, n/2 - 1}$. -/
theorem theorem_pm_small {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n)
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (hspec : G.distanceSpecRadius ≤ (splitStarGraph n (n / 2 - 1)).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨ Nonempty (G ≃g splitStarGraph n (n / 2 - 1)) := by
  by_cases hPM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · exact Or.inl hPM
  · refine Or.inr ?_
    have hspec_tilde : ∀ s : ℕ, 1 ≤ s → 2 * s + 2 ≤ n →
        (tildeGraph n s).distanceSpecRadius ≤ G.distanceSpecRadius →
        (tildeGraph n s).distanceSpecRadius = G.distanceSpecRadius := by
      intro s hs h2s2 hle_G
      have hge_star : (splitStarGraph n (n / 2 - 1)).distanceSpecRadius ≤
          (tildeGraph n s).distanceSpecRadius := by
        by_cases h2s4 : 2 * s + 4 ≤ n
        · exact (claim_pm_five_repaired heven hn4 hn8).1.trans (claim_pm_three hs h2s4).1
        · obtain ⟨m, rfl⟩ := heven
          have hn_eq : m + m = 2 * s + 2 := by omega
          obtain ⟨e⟩ := tildeGraph_iso_splitStarGraph_half_sub_one hn_eq
          exact e.distanceSpecRadius_eq.symm.le
      linarith
    obtain ⟨s, hs, h2s2, ⟨isoT⟩⟩ :=
      iso_tilde_of_not_hasPerfectMatching hconn hcard heven hPM hspec_tilde
    by_cases h2s4 : 2 * s + 4 ≤ n
    · have h3 := claim_pm_three hs h2s4
      have h5 := claim_pm_five_repaired heven hn4 hn8
      have heq_Gstar_T : (tildeGraph n s).distanceSpecRadius =
          (generalExtremalGraph n).distanceSpecRadius := by
        have := isoT.distanceSpecRadius_eq
        linarith [h3.1, h5.1]
      have heq_star_Gstar : (splitStarGraph n (n / 2 - 1)).distanceSpecRadius =
          (generalExtremalGraph n).distanceSpecRadius := by
        have := isoT.distanceSpecRadius_eq
        linarith [h3.1, h5.1]
      obtain ⟨iso_TG⟩ := h3.2.mp heq_Gstar_T
      obtain ⟨iso_GS⟩ := h5.2.mp heq_star_Gstar
      exact ⟨isoT.trans (iso_TG.trans iso_GS)⟩
    · obtain ⟨m, rfl⟩ := heven
      have hn_eq : m + m = 2 * s + 2 := by omega
      obtain ⟨iso_TS⟩ := tildeGraph_iso_splitStarGraph_half_sub_one hn_eq
      exact ⟨isoT.trans iso_TS⟩

/-- **Theorem 1.1 (repaired part (i), iff characterization for $4 \le n \le 8$)**: under the
hypotheses of `theorem_pm_small`, $G$ has a perfect matching if and only if
$G \not\cong S_{n, n/2 - 1}$. -/
theorem theorem_pm_small_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n)
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (hspec : G.distanceSpecRadius ≤ (splitStarGraph n (n / 2 - 1)).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ¬ Nonempty (G ≃g splitStarGraph n (n / 2 - 1)) := by
  refine ⟨fun ⟨M, hM⟩ ⟨e⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · apply not_hasPerfectMatching_splitStarGraph_half_sub_one heven hn4
    exact (SimpleGraph.Iso.exists_isPerfectMatching_iff e).mp ⟨M, hM⟩
  · exact (theorem_pm_small hconn hcard heven hn4 hn8 hspec).resolve_right hnot

/-- **Theorem 1.1 (repaired part (ii), $n \ge 10$)** (`main.tex`, lines 160–161, 350–407):
if $G$ is a connected finite graph of even order $n \ge 10$ and
$\lambda_1(D(G)) \le \lambda_1(D(G^*(n)))$, then $G$ contains a perfect matching unless
$G \cong G^*(n)$. -/
theorem theorem_pm_large {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n) (hn10 : 10 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (generalExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨ Nonempty (G ≃g generalExtremalGraph n) := by
  by_cases hPM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · exact Or.inl hPM
  · refine Or.inr ?_
    have hspec_tilde : ∀ s : ℕ, 1 ≤ s → 2 * s + 2 ≤ n →
        (tildeGraph n s).distanceSpecRadius ≤ G.distanceSpecRadius →
        (tildeGraph n s).distanceSpecRadius = G.distanceSpecRadius := by
      intro s hs h2s2 hle_G
      have hge_star : (generalExtremalGraph n).distanceSpecRadius ≤
          (tildeGraph n s).distanceSpecRadius := by
        by_cases h2s4 : 2 * s + 4 ≤ n
        · exact (claim_pm_three hs h2s4).1
        · obtain ⟨m, hm⟩ := heven
          have hn_eq : n = 2 * s + 2 := by omega
          obtain ⟨e⟩ := tildeGraph_iso_splitStarGraph_half_sub_one hn_eq
          rw [e.distanceSpecRadius_eq]
          exact (claim_pm_four ⟨m, hm⟩ hn10).le
      linarith
    obtain ⟨s, hs, h2s2, ⟨isoT⟩⟩ :=
      iso_tilde_of_not_hasPerfectMatching hconn hcard heven hPM hspec_tilde
    by_cases h2s4 : 2 * s + 4 ≤ n
    · have h3 := claim_pm_three hs h2s4
      have heq_TG : (tildeGraph n s).distanceSpecRadius =
          (generalExtremalGraph n).distanceSpecRadius := by
        have := isoT.distanceSpecRadius_eq
        linarith [h3.1]
      obtain ⟨iso_TG⟩ := h3.2.mp heq_TG
      exact ⟨isoT.trans iso_TG⟩
    · exfalso
      obtain ⟨m, hm⟩ := heven
      have hn_eq : n = 2 * s + 2 := by omega
      obtain ⟨e⟩ := tildeGraph_iso_splitStarGraph_half_sub_one hn_eq
      have h4 := claim_pm_four ⟨m, hm⟩ hn10
      have heq1 := isoT.distanceSpecRadius_eq
      have heq2 := e.distanceSpecRadius_eq
      linarith

/-- **Theorem 1.1 (repaired part (ii), iff characterization for $n \ge 10$)**: under the
hypotheses of `theorem_pm_large`, $G$ has a perfect matching if and only if
$G \not\cong G^*(n)$. -/
theorem theorem_pm_large_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n) (hn10 : 10 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (generalExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ¬ Nonempty (G ≃g generalExtremalGraph n) := by
  refine ⟨fun ⟨M, hM⟩ ⟨e⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · apply not_hasPerfectMatching_generalExtremalGraph heven (by omega)
    exact (SimpleGraph.Iso.exists_isPerfectMatching_iff e).mp ⟨M, hM⟩
  · exact (theorem_pm_large hconn hcard heven hn10 hspec).resolve_right hnot

/-- **Theorem 1.1 (part (ii) as stated for $n \ge 12$)** (`main.tex`, line 160): for even
$n \ge 12$, if $G$ is connected of order $n$ and
$\lambda_1(D(G)) \le \lambda_1(D(G^*(n)))$, then $G$ contains a perfect matching unless
$G \cong G^*(n)$. -/
theorem theorem_pm_twelve {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hcard : Fintype.card V = n) (heven : Even n) (hn12 : 12 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (generalExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨ Nonempty (G ≃g generalExtremalGraph n) :=
  theorem_pm_large hconn hcard heven (by omega) hspec

/-- Disproof of the literal $4 \le n \le 10$ range in Theorem 1.1(i) (`main.tex`, lines 156–159):
at $n = 10$, `generalExtremalGraph 10` is a connected $10$-vertex graph with
$\lambda_1(D(G^*(10))) < \lambda_1(D(S_{10,4}))$ that neither admits a perfect matching nor is
isomorphic to $S_{10,4}$. -/
theorem not_theorem_pm_part_one :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → Even n → 4 ≤ n → n ≤ 10 →
      G.distanceSpecRadius ≤ (splitStarGraph n (n / 2 - 1)).distanceSpecRadius →
      (∃ M : G.Subgraph, M.IsPerfectMatching) ∨
        Nonempty (G ≃g splitStarGraph n (n / 2 - 1))) := by
  intro h
  obtain ⟨hconn, _hcard, heven, hlt, hno, hiso⟩ := counterexample_theorem_pm_ten
  let e : (Fin 1 ⊕ (Fin (10 - 3) ⊕ Fin 2)) ≃ Fin 10 :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by decide)))
  let G : SimpleGraph (Fin 10) := (generalExtremalGraph 10).comap e.symm
  let iso : G ≃g generalExtremalGraph 10 := {
    toEquiv := e.symm
    map_rel_iff' := Iff.rfl
  }
  have hG_conn : G.Connected := iso.connected_iff.mpr hconn
  have hG_spec : G.distanceSpecRadius ≤ (splitStarGraph 10 (10 / 2 - 1)).distanceSpecRadius := by
    rw [iso.distanceSpecRadius_eq]
    exact hlt.le
  rcases h 10 G hG_conn heven (by decide) (by decide) hG_spec with hpm | hiso'
  · exact hno ((SimpleGraph.Iso.exists_isPerfectMatching_iff iso).mp hpm)
  · obtain ⟨hiso''⟩ := hiso'
    exact hiso ⟨iso.symm.trans hiso''⟩

/-- Joint non-vacuity witness for `theorem_pm_small`, `theorem_pm_large`, and `theorem_pm_twelve`:
both matching-free extremal graphs (`splitStarGraph 6 2` and `generalExtremalGraph 10`) and
matching-admitting graphs (`splitStarGraph 6 3` and `⊤ : SimpleGraph (Fin 12)`) satisfy all
standing and spectral hypotheses simultaneously. -/
theorem joint_nonvacuity_general_graphs :
    ((splitStarGraph 6 2).Connected ∧
      Fintype.card (Fin 2 ⊕ Fin 4) = 6 ∧ Even 6 ∧ 4 ≤ 6 ∧ 6 ≤ 8 ∧
      (splitStarGraph 6 2).distanceSpecRadius ≤
        (splitStarGraph 6 (6 / 2 - 1)).distanceSpecRadius ∧
      ¬ ∃ M : (splitStarGraph 6 2).Subgraph, M.IsPerfectMatching) ∧
    ((splitStarGraph 6 3).Connected ∧
      Fintype.card (Fin 3 ⊕ Fin 3) = 6 ∧ Even 6 ∧ 4 ≤ 6 ∧ 6 ≤ 8 ∧
      (splitStarGraph 6 3).distanceSpecRadius ≤
        (splitStarGraph 6 (6 / 2 - 1)).distanceSpecRadius ∧
      ∃ M : (splitStarGraph 6 3).Subgraph, M.IsPerfectMatching) ∧
    ((generalExtremalGraph 10).Connected ∧
      Fintype.card (Fin 1 ⊕ (Fin (10 - 3) ⊕ Fin 2)) = 10 ∧ Even 10 ∧ 10 ≤ 10 ∧
      (generalExtremalGraph 10).distanceSpecRadius ≤
        (generalExtremalGraph 10).distanceSpecRadius ∧
      ¬ ∃ M : (generalExtremalGraph 10).Subgraph, M.IsPerfectMatching) ∧
    ((⊤ : SimpleGraph (Fin 12)).Connected ∧
      Fintype.card (Fin 12) = 12 ∧ Even 12 ∧ 12 ≤ 12 ∧
      (⊤ : SimpleGraph (Fin 12)).distanceSpecRadius ≤
        (generalExtremalGraph 12).distanceSpecRadius ∧
      ∃ M : (⊤ : SimpleGraph (Fin 12)).Subgraph, M.IsPerfectMatching) := by
  have hS62_pm := not_hasPerfectMatching_splitStarGraph_half_sub_one (n := 6) ⟨3, rfl⟩ (by decide)
  have hS62_spec : (splitStarGraph 6 2).distanceSpecRadius ≤
      (splitStarGraph 6 (6 / 2 - 1)).distanceSpecRadius := by
    change (splitStarGraph 6 2).distanceSpecRadius ≤ (splitStarGraph 6 2).distanceSpecRadius
    exact le_rfl
  have hS63_spec : (splitStarGraph 6 3).distanceSpecRadius ≤
      (splitStarGraph 6 (6 / 2 - 1)).distanceSpecRadius := by
    let toF : Fin 2 ⊕ Fin (6 - 2) → Fin 3 ⊕ Fin (6 - 3) := fun u ↦ match u with
      | .inl i => .inl ⟨i.1, by omega⟩
      | .inr j => if hj : j.1 = 0 then .inl ⟨2, by decide⟩ else .inr ⟨j.1 - 1, by omega⟩
    let invF : Fin 3 ⊕ Fin (6 - 3) → Fin 2 ⊕ Fin (6 - 2) := fun v ↦ match v with
      | .inl i => if hi : i.1 < 2 then .inl ⟨i.1, hi⟩ else .inr ⟨0, by decide⟩
      | .inr k => .inr ⟨k.1 + 1, by omega⟩
    let φ : (Fin 2 ⊕ Fin (6 - 2)) ≃ (Fin 3 ⊕ Fin (6 - 3)) := {
      toFun := toF
      invFun := invF
      left_inv := fun u ↦ by
        rcases u with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl
      right_inv := fun v ↦ by
        rcases v with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl
    }
    let H : SimpleGraph (Fin 2 ⊕ Fin (6 - 2)) := (splitStarGraph 6 3).comap φ
    let isoH : H ≃g splitStarGraph 6 3 := { toEquiv := φ, map_rel_iff' := Iff.rfl }
    have hle : splitStarGraph 6 2 ≤ H := by
      intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · rw [splitStarGraph_adj_inl_inl] at huv
        change (splitStarGraph 6 3).Adj (toF (.inl i)) (toF (.inl i'))
        dsimp only [toF]
        rw [splitStarGraph_adj_inl_inl]
        intro h
        exact huv (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
      · change (splitStarGraph 6 3).Adj (toF (.inl i)) (toF (.inr j'))
        dsimp only [toF]
        split_ifs with hj'
        · rw [splitStarGraph_adj_inl_inl]
          intro h
          have hv := congrArg (Fin.val : Fin 3 → ℕ) h
          dsimp at hv; omega
        · exact splitStarGraph_adj_inl_inr _ _
      · change (splitStarGraph 6 3).Adj (toF (.inr j)) (toF (.inl i'))
        dsimp only [toF]
        split_ifs with hj
        · rw [splitStarGraph_adj_inl_inl]
          intro h
          have hv := congrArg (Fin.val : Fin 3 → ℕ) h
          dsimp at hv; omega
        · exact splitStarGraph_adj_inr_inl _ _
      · exact absurd huv (not_splitStarGraph_adj_inr_inr j j')
    have hne : splitStarGraph 6 2 ≠ H := by
      intro heq
      have h0 : ¬ (splitStarGraph 6 2).Adj (.inr 0) (.inr 1) :=
        not_splitStarGraph_adj_inr_inr 0 1
      have h1 : H.Adj (.inr 0) (.inr 1) := by
        change (splitStarGraph 6 3).Adj (toF (.inr 0)) (toF (.inr 1))
        dsimp only [toF]
        split_ifs with h0z h1z
        · exact absurd h1z (by decide)
        · exact splitStarGraph_adj_inl_inr _ _
        · exact absurd (by decide : (0 : Fin (6 - 2)).1 = 0) h0z
        · exact absurd (by decide : (0 : Fin (6 - 2)).1 = 0) h0z
      exact h0 (heq ▸ h1)
    change (splitStarGraph 6 3).distanceSpecRadius ≤ (splitStarGraph 6 2).distanceSpecRadius
    rw [← isoH.distanceSpecRadius_eq]
    have hconn62 : (splitStarGraph 6 2).Connected :=
      connected_splitStarGraph (by decide) (by decide)
    exact (hconn62.distanceSpecRadius_lt_of_lt hle hne).le
  have hS63_pm : ∃ M : (splitStarGraph 6 3).Subgraph, M.IsPerfectMatching := by
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ match u, v with
        | .inl i, .inr j => i.1 = j.1
        | .inr i, .inl j => i.1 = j.1
        | _, _ => False
      adj_sub := by
        intro u v huv
        rcases u with i | i <;> rcases v with j | j
        · exact False.elim huv
        · exact splitStarGraph_adj_inl_inr i j
        · exact splitStarGraph_adj_inr_inl i j
        · exact False.elim huv
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by rcases u with i | i <;> rcases v with j | j <;> simp_all⟩
    }, ?_, fun _ ↦ Set.mem_univ _⟩
    intro v _
    rcases v with i | i
    · refine ⟨.inr ⟨i.1, by omega⟩, rfl, fun w hw ↦ ?_⟩
      rcases w with j | j
      · exact False.elim hw
      · exact congrArg Sum.inr (Fin.ext (by simpa using hw.symm))
    · refine ⟨.inl ⟨i.1, by omega⟩, rfl, fun w hw ↦ ?_⟩
      rcases w with j | j
      · exact congrArg Sum.inl (Fin.ext (by simpa using hw.symm))
      · exact False.elim hw
  have hK12_spec : (⊤ : SimpleGraph (Fin 12)).distanceSpecRadius ≤
      (generalExtremalGraph 12).distanceSpecRadius := by
    have htop : (⊤ : SimpleGraph (Fin 12)).distanceSpecRadius = 11 := by
      rw [SimpleGraph.distanceSpecRadius_top]
      norm_num
    have hge := add_one_le_distanceSpecRadius_generalExtremalGraph (n := 12) (by decide)
    norm_num at hge
    linarith
  have hK12_pm : ∃ M : (⊤ : SimpleGraph (Fin 12)).Subgraph, M.IsPerfectMatching := by
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ u.1 / 2 = v.1 / 2 ∧ u ≠ v
      adj_sub := fun {_ _} h ↦ h.2
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    }, ?_, fun _ ↦ Set.mem_univ _⟩
    intro u _
    have hu : u.1 < 12 := u.2
    by_cases hpar : u.1 % 2 = 0
    · refine ⟨⟨u.1 + 1, by omega⟩, ⟨by dsimp; omega, ?_⟩, fun w hw ↦ ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · have hwu : u.1 / 2 = w.1 / 2 := hw.1
        have hne : u.1 ≠ w.1 := fun h ↦ hw.2 (Fin.ext h)
        ext
        dsimp
        omega
    · refine ⟨⟨u.1 - 1, by omega⟩, ⟨by dsimp; omega, ?_⟩, fun w hw ↦ ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · have hwu : u.1 / 2 = w.1 / 2 := hw.1
        have hne : u.1 ≠ w.1 := fun h ↦ hw.2 (Fin.ext h)
        ext
        dsimp
        omega
  refine ⟨⟨connected_splitStarGraph (by decide) (by decide), by simp, ⟨3, rfl⟩,
      by decide, by decide, hS62_spec, hS62_pm⟩,
    ⟨connected_splitStarGraph (by decide) (by decide), by simp, ⟨3, rfl⟩,
      by decide, by decide, hS63_spec, hS63_pm⟩,
    ⟨connected_generalExtremalGraph 10, by simp, ⟨5, rfl⟩, le_rfl, le_rfl,
      not_hasPerfectMatching_generalExtremalGraph (n := 10) ⟨5, rfl⟩ (by decide)⟩,
    ⟨SimpleGraph.connected_top, by simp, ⟨6, rfl⟩, le_rfl, hK12_spec, hK12_pm⟩⟩

end Papers.arxiv_2101_04324
