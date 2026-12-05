module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Regular Graphs with *rna* Number One (`arXiv:2110.03264`, Section 6)

This module formalizes Section 6 and Figures 6–8 of `main.tex`
(`arXiv:2110.03264`), under standard Lean axioms:

1. **Cut-edge characterization, paw graph, even-regular graphs, and Problem 1**:
   - `Papers.arxiv_2110_03264.rnaNumber_eq_one_iff_cutEdge` (Theorem 13,
     ``): a finite connected graph has `rnaNumber = 1` if and only
     if it has a bridge whose sides differ in order by at most `1`.
   - `Papers.arxiv_2110_03264.pawGraph`, `pawGraph_has_isBridge`, `pawGraph_rnaNumber_eq_two`:
     a cut-edge alone does not guarantee `rnaNumber = 1` (the paw graph $K_3 + e$ has
     `rnaNumber = 2`).
   - `Papers.arxiv_2110_03264.two_le_rnaNumber_of_even_regular_connected`: every connected
     even-regular graph on at least two vertices has `2 ≤ rnaNumber`.
   - `Papers.arxiv_2110_03264.minOrderRegularRnaOne`: minimum order of a connected `k`-regular
     graph with `rnaNumber = 1` (Problem 1).
2. **$(4n-1)$-regular graphs with *rna* number one (Lemma 8) and Theorem 14**:
   - `Papers.arxiv_2110_03264.fourNMinusOneHalf`, `fourNMinusOneGraph`,
     `fourNMinusOneGraphFin`: bridge join of two copies of $C_{6n-1}^{2n-1}$ augmented by a
     matching on $\{1, \dots, 6n-2\}$, giving a connected `(4 * n - 1)`-regular graph on
     `12 * n - 2` vertices with `rnaNumber = 1` for `1 ≤ n`.
   - `Papers.arxiv_2110_03264.minOrder_fourNMinusOne_le`: `minOrderRegularRnaOne (4 * n - 1) ≤
     12 * n - 2` for `1 ≤ n`.
3. **Cubic graphs of orders 4, 6, 8, 10 (Lemmas 9–12, Figures 6–8) and Theorem 14 sharpness**:
   - `Papers.arxiv_2110_03264.cubic_order_four_ne_rnaNumber_one`,
     `cubic_order_six_ne_rnaNumber_one`, `cubic_order_eight_ne_rnaNumber_one`: no cubic graph of
     order `4`, `6`, or `8` has `rnaNumber = 1`, together with explicit bridge-free cubic graphs
     from Figure 6 (`cubicOrderSixA`, `cubicOrderSixB`) and Figure 7 (`cubicOrderEight_1`..`5`).
   - `Papers.arxiv_2110_03264.cubicOrderTenFig8`, `cubicOrderTenFig8_labeling`,
     `cubicOrderTenFig8_parity`, `cubicOrderTenFig8_rnaNumber_eq_one` (Lemma 12, Figure 8),
     together with isomorphism `fourNMinusOneGraph_one_iso_fig8` and sharpness
     `minOrder_cubic_eq_ten : minOrderRegularRnaOne 3 = 10`.
4. **$(4n+1)$-regular graphs with *rna* number one (Lemma 13) and Theorem 15**:
   - `Papers.arxiv_2110_03264.fourNPlusOneHalf`, `fourNPlusOneGraph`, `fourNPlusOneGraphFin`:
     bridge join of two copies of $C_{4n+3}^{2n}$ plus a matching on $\{1, \dots, 4n+2\}$,
     giving a connected `(4 * n + 1)`-regular graph on `8 * n + 6` vertices with `rnaNumber = 1`.
   - `Papers.arxiv_2110_03264.fourNPlusOne_regular_rnaNumber_one_le_order` and
     `minOrder_fourNPlusOne_eq`: for `1 ≤ n`, `minOrderRegularRnaOne (4 * n + 1) = 8 * n + 6`.

## Main declarations

* `Papers.arxiv_2110_03264.rnaNumber_eq_one_iff_cutEdge`,
  `Papers.arxiv_2110_03264.pawGraph`, `Papers.arxiv_2110_03264.pawGraph_rnaNumber_eq_two`,
  `Papers.arxiv_2110_03264.two_le_rnaNumber_of_even_regular_connected`,
  `Papers.arxiv_2110_03264.minOrderRegularRnaOne`.
* `Papers.arxiv_2110_03264.fourNMinusOneHalf`, `Papers.arxiv_2110_03264.fourNMinusOneGraph`,
  `Papers.arxiv_2110_03264.fourNMinusOneGraphFin`,
  `Papers.arxiv_2110_03264.fourNMinusOneGraph_rnaNumber_eq_one`.
* `Papers.arxiv_2110_03264.cubic_order_four_ne_rnaNumber_one`,
  `Papers.arxiv_2110_03264.cubicOrderSixA`, `Papers.arxiv_2110_03264.cubicOrderSixB`,
  `Papers.arxiv_2110_03264.cubic_order_six_ne_rnaNumber_one`,
  `Papers.arxiv_2110_03264.cubicOrderEight_1`..`cubicOrderEight_5`,
  `Papers.arxiv_2110_03264.cubic_order_eight_ne_rnaNumber_one`.
* `Papers.arxiv_2110_03264.cubicOrderTenFig8`,
  `Papers.arxiv_2110_03264.cubicOrderTenFig8_parity`,
  `Papers.arxiv_2110_03264.cubicOrderTenFig8_rnaNumber_eq_one`,
  `Papers.arxiv_2110_03264.minOrder_fourNMinusOne_le`,
  `Papers.arxiv_2110_03264.minOrder_cubic_eq_ten`.
* `Papers.arxiv_2110_03264.fourNPlusOneHalf`, `Papers.arxiv_2110_03264.fourNPlusOneGraph`,
  `Papers.arxiv_2110_03264.fourNPlusOneGraphFin`,
  `Papers.arxiv_2110_03264.fourNPlusOneGraph_rnaNumber_eq_one`,
  `Papers.arxiv_2110_03264.minOrder_fourNPlusOne_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`, L911–1203):

* Theorem 13 (``, L916–918) & Remarks (L920, L926):
  `rnaNumber_eq_one_iff_cutEdge`, `pawGraph`, `pawGraph_has_isBridge`,
  `pawGraph_rnaNumber_eq_two`, `two_le_rnaNumber_of_even_regular_connected`.
* Problem 1 (``, L928–930):
  `minOrderRegularRnaOne`.
* Lemma 8 (``, L934–939):
  `fourNMinusOneHalf`, `fourNMinusOneGraph`, `fourNMinusOneGraphFin`.
* Lemmas 9–11 (``, L943–1011) & Figures 6–7 (L958–1147):
  `cubic_order_four_ne_rnaNumber_one`, `cubicOrderSixA`, `cubicOrderSixB`,
  `cubic_order_six_ne_rnaNumber_one`, `cubicOrderEight_1`..`5`,
  `cubic_order_eight_ne_rnaNumber_one`.
* Lemma 12 (``, L1013–1018) & Figure 8 (L1149–1180):
  `cubicOrderTenFig8`, `cubicOrderTenFig8_labeling`, `cubicOrderTenFig8_parity`,
  `cubicOrderTenFig8_rnaNumber_eq_one`, `fourNMinusOneGraph_one_iso_fig8`.
* Theorem 14 (``, L1183–1188):
  `minOrder_fourNMinusOne_le`, `minOrder_cubic_eq_ten`.
* Lemma 13 (``, L1192–1197):
  `fourNPlusOneHalf`, `fourNPlusOneGraph`, `fourNPlusOneGraphFin`.
* Theorem 15 (``, L1201–1203):
  `fourNPlusOne_regular_rnaNumber_one_le_order`, `minOrder_fourNPlusOne_eq`.

## Formalization Notes

None in Section 6 (L911–1203).
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2110_03264

/-! ### 1. Cut-Edge Characterization, Paw Graph, Even-Regular Graphs, and Problem 1 -/

section CutEdgeAndProblem1

/-- A finite connected simple graph `G` has `G.rnaNumber = 1` if and only if `G` possesses a
bridge `s(u, v)` joining two sides whose cardinalities differ by at most `1`. -/
theorem rnaNumber_eq_one_iff_cutEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    G.rnaNumber = 1 ↔
      ∃ u v : V, G.IsBridge s(u, v) ∧
        Int.natAbs (((G.bridgeSide u v).card : ℤ) - ((G.bridgeSide v u).card : ℤ)) ≤ 1 :=
  SimpleGraph.rnaNumber_eq_one_iff_exists_isBridge hconn

/-- The 4-vertex paw graph `K_3 + e`: triangle on `{0, 1, 2}` plus pendant edge `2 ~ 3`. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v : Fin 4 ↦ (u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3)

/-- Definitional expansion of `pawGraph`. -/
theorem pawGraph_def :
    pawGraph = SimpleGraph.fromRel fun u v : Fin 4 ↦
      (u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3) :=
  rfl

/-- Decidability of adjacency in `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  inferInstanceAs (DecidableRel
    (SimpleGraph.fromRel fun u v : Fin 4 ↦ (u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3)).Adj)

/-- Adjacency characterization for `pawGraph`. -/
@[simp, grind =]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      u ≠ v ∧ (((u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3)) ∨
        ((v.val < 3 ∧ u.val < 3) ∨ (v = 2 ∧ u = 3))) :=
  Iff.rfl

/-- `pawGraph` is connected. -/
theorem pawGraph_connected : pawGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h01 : pawGraph.Adj 0 1 := by decide
  have h02 : pawGraph.Adj 0 2 := by decide
  have h23 : pawGraph.Adj 2 3 := by decide
  have h0 : ∀ x : Fin 4, pawGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
  exact (h0 u).symm.trans (h0 v)

/-- The pendant edge `s(2, 3)` is a bridge of `pawGraph`. -/
theorem pawGraph_has_isBridge : pawGraph.IsBridge s(2, 3) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, _, hd1, hd2⟩ :=
    p.reverse.exists_boundary_dart ({3} : Set (Fin 4)) (by simp) (by simp)
  have hadj := deleteEdges_adj.mp d.adj
  have hmem : d.fst = 3 := by simpa using hd1
  have hne : d.snd ≠ 3 := by simpa using hd2
  have h3_only : ∀ w : Fin 4, pawGraph.Adj 3 w → w = 2 := by
    intro w hw
    fin_cases w <;> revert hw <;> decide
  have hd_snd : d.snd = 2 := by
    rw [hmem] at hadj
    exact h3_only d.snd hadj.1
  exact hadj.2 (by rw [hmem, hd_snd, Set.mem_singleton_iff, Sym2.eq_swap])

/-- Although `pawGraph` has a cut-edge `s(2, 3)`, its *rna* number is `2` rather than `1`. -/
theorem pawGraph_rnaNumber_eq_two : pawGraph.rnaNumber = 2 := by
  have hup : pawGraph.rnaNumber ≤ 2 := by
    let S : Finset (Fin 4) := {0, 1}
    have hS : S.card = Fintype.card (Fin 4) / 2 := by decide
    have hcut : (pawGraph.edgeBoundaryFinset S).card = 2 := by
      rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
      decide
    exact (rnaNumber_le_card_edgeBoundaryFinset pawGraph hS).trans_eq hcut
  have hlo : 2 ≤ pawGraph.rnaNumber := by
    rw [le_rnaNumber_iff]
    intro S hS
    have hcard : S.card = 2 := by simpa using hS
    have hmem : ∀ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        2 ≤ ∑ v ∈ T, (pawGraph.neighborFinset v \ T).card := by
      decide
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    exact hmem S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩)
  omega

/-- Every finite connected even-regular simple graph on at least two vertices satisfies
`2 ≤ G.rnaNumber`. -/
theorem two_le_rnaNumber_of_even_regular_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : Even k)
    (hreg : G.IsRegularOfDegree k) :
    2 ≤ G.rnaNumber :=
  SimpleGraph.two_le_rnaNumber_of_even_regular hconn hk hreg

/-- The minimum order of a connected `k`-regular simple graph on `Fin m` having *rna* number `1`
(totalized to `0` when no such graph exists). -/
@[expose] noncomputable def minOrderRegularRnaOne (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (G : SimpleGraph (Fin m)),
    let decAdj := Classical.decRel G.Adj
    @SimpleGraph.Connected (Fin m) G ∧
      @SimpleGraph.IsRegularOfDegree (Fin m) G (fun _ ↦ inferInstance) k ∧
      @SimpleGraph.rnaNumber (Fin m) _ G decAdj = 1}

/-- Definitional expansion of `minOrderRegularRnaOne`. -/
theorem minOrderRegularRnaOne_def (k : ℕ) :
    minOrderRegularRnaOne k =
      sInf {m : ℕ | ∃ (G : SimpleGraph (Fin m)),
        let decAdj := Classical.decRel G.Adj
        @SimpleGraph.Connected (Fin m) G ∧
          @SimpleGraph.IsRegularOfDegree (Fin m) G (fun _ ↦ inferInstance) k ∧
          @SimpleGraph.rnaNumber (Fin m) _ G decAdj = 1} :=
  rfl

/-- Any connected `k`-regular graph on `Fin m` with `rnaNumber = 1` bounds
`minOrderRegularRnaOne k` above by `m`. -/
theorem minOrderRegularRnaOne_le {k m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hrna : G.rnaNumber = 1) :
    minOrderRegularRnaOne k ≤ m := by
  refine Nat.sInf_le ⟨G, ?_⟩
  let decAdj := Classical.decRel G.Adj
  refine ⟨hconn, ?_, ?_⟩
  · convert hreg
  · convert hrna

/-- A lower bound `b ≤ m` on all connected `k`-regular graphs with `rnaNumber = 1` gives
`b ≤ minOrderRegularRnaOne k`, provided the witness set is nonempty. -/
theorem le_minOrderRegularRnaOne {k b : ℕ}
    (hne : {m : ℕ | ∃ (G : SimpleGraph (Fin m)),
      let decAdj := Classical.decRel G.Adj
      @SimpleGraph.Connected (Fin m) G ∧
        @SimpleGraph.IsRegularOfDegree (Fin m) G (fun _ ↦ inferInstance) k ∧
        @SimpleGraph.rnaNumber (Fin m) _ G decAdj = 1}.Nonempty)
    (hb : ∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.Connected → G.IsRegularOfDegree k → G.rnaNumber = 1 → b ≤ m) :
    b ≤ minOrderRegularRnaOne k := by
  refine le_csInf hne ?_
  rintro m ⟨G, hconn, hreg, hrna⟩
  let _ := Classical.decRel G.Adj
  exact hb G hconn hreg hrna

end CutEdgeAndProblem1

/-! ### 2. Shared Cycle-Power-Plus-Matching Helper and Bridge-Join Utilities -/

section BridgeConstructionHelpers

private def cyclePowerMatch (m d : ℕ) : SimpleGraph (Fin (2 * m + 1)) :=
  (cycleGraph (2 * m + 1)).graphPower d ⊔
    SimpleGraph.fromRel fun a b : Fin (2 * m + 1) ↦
      1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m

private instance instDecidableRelCyclePowerMatchAdj (m d : ℕ) :
    DecidableRel (cyclePowerMatch m d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((cycleGraph (2 * m + 1)).graphPower d).Adj u v ∨
      (SimpleGraph.fromRel fun a b : Fin (2 * m + 1) ↦
        1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m).Adj u v))

private lemma cyclePowerMatch_connected {m d : ℕ} (hd : 1 ≤ d) :
    (cyclePowerMatch m d).Connected :=
  (connected_cycleGraph_graphPower (by omega) hd).mono le_sup_left

private lemma cyclePowerMatch_degree_zero {m d : ℕ} (hm : 1 ≤ m) (hd : d < m) :
    (cyclePowerMatch m d).degree 0 = 2 * d := by
  let H := (cycleGraph (2 * m + 1)).graphPower d
  let M := SimpleGraph.fromRel fun a b : Fin (2 * m + 1) ↦
    1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m
  have hM0 : ∀ w : Fin (2 * m + 1), ¬ M.Adj 0 w := by
    intro w hw
    rw [SimpleGraph.fromRel_adj] at hw
    rcases hw.2 with ⟨h1, _⟩ | ⟨h1, _, h2⟩
    · simp at h1
    · simp only [Fin.val_zero] at h2; omega
  have hnb : (cyclePowerMatch m d).neighborFinset 0 = H.neighborFinset 0 := by
    ext w
    simp only [mem_neighborFinset]
    change H.Adj 0 w ∨ M.Adj 0 w ↔ H.Adj 0 w
    exact ⟨fun h ↦ h.resolve_right (hM0 w), Or.inl⟩
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]
  exact degree_cycleGraph_graphPower (n := 2 * m + 1) (d := d) (by omega) 0

private lemma cyclePowerMatch_degree_ne_zero {m d : ℕ} (hm : 1 ≤ m) (hd : d < m)
    {v : Fin (2 * m + 1)} (hv : v ≠ 0) :
    (cyclePowerMatch m d).degree v = 2 * d + 1 := by
  let H := (cycleGraph (2 * m + 1)).graphPower d
  let M := SimpleGraph.fromRel fun a b : Fin (2 * m + 1) ↦
    1 ≤ a.val ∧ a.val ≤ m ∧ b.val = a.val + m
  have hv_pos : 1 ≤ v.val := Nat.pos_of_ne_zero (fun h ↦ hv (Fin.ext h))
  have hv_lt : v.val < 2 * m + 1 := v.isLt
  let p : Fin (2 * m + 1) :=
    if hle_v : v.val ≤ m then ⟨v.val + m, by omega⟩ else ⟨v.val - m, by omega⟩
  have hMp : ∀ w : Fin (2 * m + 1), M.Adj v w ↔ w = p := by
    intro w
    rw [SimpleGraph.fromRel_adj]
    by_cases hle : v.val ≤ m
    · have hp_val : p.val = v.val + m := by simp [p, hle]
      constructor
      · rintro ⟨_, ⟨_, _, hw⟩ | ⟨hw1, hwm, hv_eq⟩⟩
        · exact Fin.ext (by omega)
        · omega
      · rintro rfl
        refine ⟨Fin.ne_of_val_ne (by omega), Or.inl ⟨hv_pos, hle, hp_val⟩⟩
    · have hp_val : p.val = v.val - m := by simp [p, hle]
      constructor
      · rintro ⟨_, ⟨_, hvm, _⟩ | ⟨hw1, hwm, hv_eq⟩⟩
        · omega
        · exact Fin.ext (by omega)
      · rintro rfl
        refine ⟨Fin.ne_of_val_ne (by omega), Or.inr ⟨by omega, by omega, by omega⟩⟩
  have hnotH : ¬ H.Adj v p := by
    rw [cycleGraph_graphPower_adj_iff]
    rintro ⟨_, hdist⟩
    rw [cycleDist_def] at hdist
    by_cases hle : v.val ≤ m
    · have hp_val : p.val = v.val + m := by simp [p, hle]
      have hvp_lt : v < p := by change v.val < p.val; omega
      have h1 : (p - v).val = m := by rw [Fin.coe_sub_iff_le.mpr hvp_lt.le]; omega
      have h2 : (v - p).val = m + 1 := by rw [Fin.coe_sub_iff_lt.mpr hvp_lt]; omega
      omega
    · have hp_val : p.val = v.val - m := by simp [p, hle]
      have hpv_lt : p < v := by change p.val < v.val; omega
      have h1 : (v - p).val = m := by rw [Fin.coe_sub_iff_le.mpr hpv_lt.le]; omega
      have h2 : (p - v).val = m + 1 := by rw [Fin.coe_sub_iff_lt.mpr hpv_lt]; omega
      omega
  have hnb : (cyclePowerMatch m d).neighborFinset v = insert p (H.neighborFinset v) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert]
    change H.Adj v w ∨ M.Adj v w ↔ w = p ∨ H.Adj v w
    rw [hMp w]
    tauto
  have hp_notMem : p ∉ H.neighborFinset v := by simpa [mem_neighborFinset] using hnotH
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hp_notMem,
    card_neighborFinset_eq_degree]
  rw [degree_cycleGraph_graphPower (n := 2 * m + 1) (d := d) (by omega) v]

private lemma cycleGraph_graphPower_comap_finCongr {M N d : ℕ} (h : M = N) :
    (cycleGraph M).graphPower d = ((cycleGraph N).graphPower d).comap (finCongr h) := by
  subst h
  simp

private lemma degree_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) (v : V) :
    G.degree v = H.degree v := by
  subst h
  congr!

private lemma rnaNumber_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.rnaNumber = H.rnaNumber := by
  subst h
  congr!

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    G.degree v = H.degree (e v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

private lemma iso_isRegularOfDegree_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {k : ℕ} :
    G.IsRegularOfDegree k ↔ H.IsRegularOfDegree k := by
  constructor
  · intro hG w
    rw [← e.apply_symm_apply w, ← iso_degree_eq e (e.symm w)]
    exact hG (e.symm w)
  · intro hH v
    rw [iso_degree_eq e v]
    exact hH (e v)

private lemma bridgeJoin_isBridge_seam {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) :
    (bridgeJoin G H a b).IsBridge s(.inl a, .inr b) := by
  rw [bridgeJoin_def, isBridge_sup_edge]
  exact IsBridge.of_not_reachable (not_reachable_sum_inl_inr a b)

private lemma bridgeJoin_deleteEdges_seam {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) :
    (bridgeJoin G H a b).deleteEdges {s(.inl a, .inr b)} = G ⊕g H := by
  ext (u | w) (v | z)
  · simp [deleteEdges_adj]
  · simp [deleteEdges_adj]
  · simp [deleteEdges_adj, Sym2.eq_swap]
  · simp [deleteEdges_adj]

private lemma bridgeJoin_bridgeSide_inl_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (H : SimpleGraph W) (hG : G.Connected) (a : V) (b : W) :
    ((bridgeJoin G H a b).bridgeSide (.inl a) (.inr b)).card = Fintype.card V := by
  have hside : (bridgeJoin G H a b).bridgeSide (.inl a) (.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (u | w)
    · simp only [mem_bridgeSide_iff, bridgeJoin_deleteEdges_seam, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, iff_true]
      exact (hG a u).map Embedding.sumInl.toHom
    · simp only [mem_bridgeSide_iff, bridgeJoin_deleteEdges_seam, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        iff_false]
      exact not_reachable_sum_inl_inr a w
  rw [hside, Finset.card_map, Finset.card_univ]

private lemma bridgeJoin_bridgeSide_inr_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.Connected) (a : V) (b : W) :
    ((bridgeJoin G H a b).bridgeSide (.inr b) (.inl a)).card = Fintype.card W := by
  have hside : (bridgeJoin G H a b).bridgeSide (.inr b) (.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (u | w)
    · simp only [mem_bridgeSide_iff, Sym2.eq_swap, bridgeJoin_deleteEdges_seam, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        iff_false]
      intro hr
      exact not_reachable_sum_inl_inr u b hr.symm
    · simp only [mem_bridgeSide_iff, Sym2.eq_swap, bridgeJoin_deleteEdges_seam, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, iff_true]
      exact (hH b w).map Embedding.sumInr.toHom
  rw [hside, Finset.card_map, Finset.card_univ]

end BridgeConstructionHelpers

/-! ### 3. Construction of `(4n - 1)`-Regular Graphs with *rna* Number One (Lemma 8) -/

section FourNMinusOne

/-- The half-graph on `Fin (6 * n - 1)` formed from `cycleGraph (6 * n - 1) ^ (2 * n - 1)` by
adding matching edges `i ~ i + (3 * n - 1)` for `1 ≤ i ≤ 3 * n - 1`. -/
@[expose] def fourNMinusOneHalf (n : ℕ) : SimpleGraph (Fin (6 * n - 1)) :=
  (cycleGraph (6 * n - 1)).graphPower (2 * n - 1) ⊔
    SimpleGraph.fromRel fun a b : Fin (6 * n - 1) ↦
      1 ≤ a.val ∧ a.val ≤ 3 * n - 1 ∧ b.val = a.val + (3 * n - 1)

/-- Definitional expansion of `fourNMinusOneHalf`. -/
theorem fourNMinusOneHalf_def (n : ℕ) :
    fourNMinusOneHalf n =
      (cycleGraph (6 * n - 1)).graphPower (2 * n - 1) ⊔
        SimpleGraph.fromRel fun a b : Fin (6 * n - 1) ↦
          1 ≤ a.val ∧ a.val ≤ 3 * n - 1 ∧ b.val = a.val + (3 * n - 1) :=
  rfl

/-- Decidability of adjacency in `fourNMinusOneHalf n`. -/
instance instDecidableRelFourNMinusOneHalfAdj (n : ℕ) :
    DecidableRel (fourNMinusOneHalf n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((cycleGraph (6 * n - 1)).graphPower (2 * n - 1)).Adj u v ∨
      (SimpleGraph.fromRel fun a b : Fin (6 * n - 1) ↦
        1 ≤ a.val ∧ a.val ≤ 3 * n - 1 ∧ b.val = a.val + (3 * n - 1)).Adj u v))

private lemma fourNMinusOneHalf_eq_comap {n : ℕ} (hn : 1 ≤ n) :
    fourNMinusOneHalf n =
      (cyclePowerMatch (3 * n - 1) (2 * n - 1)).comap
        (finCongr (show 6 * n - 1 = 2 * (3 * n - 1) + 1 by omega)) := by
  have h6 : 6 * n - 1 = 2 * (3 * n - 1) + 1 := by omega
  ext a b
  rw [fourNMinusOneHalf_def, cyclePowerMatch, sup_adj, comap_adj, sup_adj,
    cycleGraph_graphPower_comap_finCongr h6]
  simp [comap_adj, fromRel_adj, Fin.ext_iff]

private def fourNMinusOneHalfIso {n : ℕ} (hn : 1 ≤ n) :
    fourNMinusOneHalf n ≃g cyclePowerMatch (3 * n - 1) (2 * n - 1) where
  toEquiv := finCongr (by omega)
  map_rel_iff' {a b} := by
    rw [fourNMinusOneHalf_eq_comap hn]
    simp

/-- For `1 ≤ n`, `fourNMinusOneHalf n` is connected. -/
theorem fourNMinusOneHalf_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneHalf n).Connected :=
  (fourNMinusOneHalfIso hn).connected_iff.mpr (cyclePowerMatch_connected (by omega))

/-- For `1 ≤ n`, vertex `⟨0, by omega⟩` of `fourNMinusOneHalf n` has degree `4 * n - 2`. -/
theorem fourNMinusOneHalf_degree_zero {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneHalf n).degree ⟨0, by omega⟩ = 4 * n - 2 := by
  let e := fourNMinusOneHalfIso hn
  have he0 : e ⟨0, by omega⟩ = 0 := Fin.ext rfl
  rw [iso_degree_eq e ⟨0, by omega⟩, he0, cyclePowerMatch_degree_zero (by omega) (by omega)]
  omega

/-- For `1 ≤ n`, every vertex `v ≠ ⟨0, by omega⟩` of `fourNMinusOneHalf n` has degree
`4 * n - 1`. -/
theorem fourNMinusOneHalf_degree_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (6 * n - 1)} (hv : v ≠ ⟨0, by omega⟩) :
    (fourNMinusOneHalf n).degree v = 4 * n - 1 := by
  let e := fourNMinusOneHalfIso hn
  have hev : e v ≠ 0 := fun h ↦ by
    have hval : (e v).val = (0 : Fin (2 * (3 * n - 1) + 1)).val := congrArg Fin.val h
    exact hv (Fin.ext hval)
  rw [iso_degree_eq e v, cyclePowerMatch_degree_ne_zero (by omega) (by omega) hev]
  omega

/-- The `(4 * n - 1)`-regular graph on `Fin (6 * n - 1) ⊕ Fin (6 * n - 1)` formed for `1 ≤ n`
by joining the zero-indexed vertices of two copies of `fourNMinusOneHalf n` with a bridge. -/
@[expose] def fourNMinusOneGraph (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph (Fin (6 * n - 1) ⊕ Fin (6 * n - 1)) :=
  SimpleGraph.bridgeJoin (fourNMinusOneHalf n) (fourNMinusOneHalf n) ⟨0, by omega⟩ ⟨0, by omega⟩

/-- Definitional expansion of `fourNMinusOneGraph`. -/
theorem fourNMinusOneGraph_def (n : ℕ) (hn : 1 ≤ n) :
    fourNMinusOneGraph n hn =
      SimpleGraph.bridgeJoin (fourNMinusOneHalf n) (fourNMinusOneHalf n)
        ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  rfl

/-- Decidability of adjacency in `fourNMinusOneGraph n hn`. -/
instance instDecidableRelFourNMinusOneGraphAdj (n : ℕ) (hn : 1 ≤ n) :
    DecidableRel (fourNMinusOneGraph n hn).Adj := by
  rw [fourNMinusOneGraph_def]
  exact instDecidableRelBridgeJoinAdj

/-- For `1 ≤ n`, `fourNMinusOneGraph n hn` is connected. -/
theorem fourNMinusOneGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraph n hn).Connected := by
  rw [fourNMinusOneGraph_def, bridgeJoin_def]
  exact (fourNMinusOneHalf_connected hn).sum_sup_edge (fourNMinusOneHalf_connected hn)

/-- For `1 ≤ n`, `fourNMinusOneGraph n hn` is `(4 * n - 1)`-regular. -/
theorem fourNMinusOneGraph_isRegularOfDegree {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraph n hn).IsRegularOfDegree (4 * n - 1) := by
  rintro (u | w)
  · rw [degree_congr_eq (fourNMinusOneGraph_def n hn), degree_bridgeJoin_inl]
    split_ifs with hu
    · rw [hu, fourNMinusOneHalf_degree_zero hn]
      omega
    · exact fourNMinusOneHalf_degree_ne_zero hn hu
  · rw [degree_congr_eq (fourNMinusOneGraph_def n hn), degree_bridgeJoin_inr]
    split_ifs with hw
    · rw [hw, fourNMinusOneHalf_degree_zero hn]
      omega
    · exact fourNMinusOneHalf_degree_ne_zero hn hw

/-- For `1 ≤ n`, the seam edge between the zero-indexed vertices of `fourNMinusOneGraph n hn` is
a bridge joining two sides of order `6 * n - 1` each. -/
theorem fourNMinusOneGraph_has_cutEdge_equal_sides {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraph n hn).IsBridge s(.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩) ∧
      ((fourNMinusOneGraph n hn).bridgeSide (.inl ⟨0, by omega⟩)
        (.inr ⟨0, by omega⟩)).card = 6 * n - 1 ∧
      ((fourNMinusOneGraph n hn).bridgeSide (.inr ⟨0, by omega⟩)
        (.inl ⟨0, by omega⟩)).card = 6 * n - 1 := by
  rw [fourNMinusOneGraph_def]
  refine ⟨bridgeJoin_isBridge_seam (fourNMinusOneHalf n) (fourNMinusOneHalf n)
    ⟨0, by omega⟩ ⟨0, by omega⟩, ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      bridgeJoin_bridgeSide_inl_card (fourNMinusOneHalf n) (fourNMinusOneHalf_connected hn)
        ⟨0, by omega⟩ ⟨0, by omega⟩
  · simpa [Fintype.card_fin] using
      bridgeJoin_bridgeSide_inr_card (fourNMinusOneHalf n) (fourNMinusOneHalf_connected hn)
        ⟨0, by omega⟩ ⟨0, by omega⟩

/-- For `1 ≤ n`, `(fourNMinusOneGraph n hn).rnaNumber = 1`. -/
theorem fourNMinusOneGraph_rnaNumber_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraph n hn).rnaNumber = 1 := by
  rw [rnaNumber_congr_eq (fourNMinusOneGraph_def n hn)]
  exact rnaNumber_bridgeJoin_eq_one (fourNMinusOneHalf_connected hn)
    (fourNMinusOneHalf_connected hn) ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp)

/-- Vertex-index equivalence `Fin (6 * n - 1) ⊕ Fin (6 * n - 1) ≃ Fin (12 * n - 2)`. -/
@[expose] def fourNMinusOneEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin (6 * n - 1) ⊕ Fin (6 * n - 1) ≃ Fin (12 * n - 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- `Fin (12 * n - 2)`-indexed model of `fourNMinusOneGraph n hn`. -/
@[expose] def fourNMinusOneGraphFin (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph (Fin (12 * n - 2)) :=
  (fourNMinusOneGraph n hn).comap (fourNMinusOneEquiv hn).symm

/-- Decidability of adjacency in `fourNMinusOneGraphFin n hn`. -/
instance instDecidableRelFourNMinusOneGraphFinAdj (n : ℕ) (hn : 1 ≤ n) :
    DecidableRel (fourNMinusOneGraphFin n hn).Adj :=
  inferInstanceAs (DecidableRel ((fourNMinusOneGraph n hn).comap (fourNMinusOneEquiv hn).symm).Adj)

/-- Canonical graph isomorphism `fourNMinusOneGraphFin n hn ≃g fourNMinusOneGraph n hn`. -/
@[expose] def fourNMinusOneGraphFinIso (n : ℕ) (hn : 1 ≤ n) :
    fourNMinusOneGraphFin n hn ≃g fourNMinusOneGraph n hn :=
  Iso.comap (fourNMinusOneEquiv hn).symm (fourNMinusOneGraph n hn)

/-- `fourNMinusOneGraphFin n hn` is connected for `1 ≤ n`. -/
theorem fourNMinusOneGraphFin_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraphFin n hn).Connected :=
  (fourNMinusOneGraphFinIso n hn).connected_iff.mpr (fourNMinusOneGraph_connected hn)

/-- `fourNMinusOneGraphFin n hn` is `(4 * n - 1)`-regular for `1 ≤ n`. -/
theorem fourNMinusOneGraphFin_isRegularOfDegree {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraphFin n hn).IsRegularOfDegree (4 * n - 1) :=
  (iso_isRegularOfDegree_iff (fourNMinusOneGraphFinIso n hn)).mpr
    (fourNMinusOneGraph_isRegularOfDegree hn)

/-- `(fourNMinusOneGraphFin n hn).rnaNumber = 1` for `1 ≤ n`. -/
theorem fourNMinusOneGraphFin_rnaNumber_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (fourNMinusOneGraphFin n hn).rnaNumber = 1 :=
  (fourNMinusOneGraphFinIso n hn).rnaNumber_eq.trans (fourNMinusOneGraph_rnaNumber_eq_one hn)

end FourNMinusOne

/-! ### 4. Cubic Graphs of Orders 4, 6, 8 (Lemmas 9–11 and Figures 6–7) -/

section SmallCubicGraphs

private lemma rnaNumber_ne_one_of_even_half {m : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (heven : Even (m / 2)) :
    G.rnaNumber ≠ 1 := by
  intro hrna
  obtain ⟨S, hS, hcut⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
  rw [hrna] at hcut
  have hsum := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset G S
  have hdeg : ∑ v ∈ S, G.degree v = S.card * 3 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  rw [hdeg, hcut, hS, Fintype.card_fin] at hsum
  obtain ⟨t, ht⟩ := heven
  omega

/-- No `3`-regular simple graph of order `4` has *rna* number `1`. -/
theorem cubic_order_four_ne_rnaNumber_one (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : G.rnaNumber ≠ 1 :=
  rnaNumber_ne_one_of_even_half hreg (by decide)

private lemma no_isBridge_of_hamiltonian_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (p : Fin n → Fin n)
    (hinj : Function.Injective p) (hcyc : ∀ i : Fin n, G.Adj (p i) (p (i + 1)))
    (e : Sym2 (Fin n)) :
    ¬ G.IsBridge e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro hbr
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun x ↦ (G.deleteEdges {s(u, v)}).Reachable u x
    have huS : u ∈ S := by simp [S]
    have hvS : v ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isBridge_iff.mp hbr
    have hbd_sub : G.edgeBoundaryFinset S ⊆ {s(u, v)} := by
      intro e' he'
      induction e' using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
        · by_contra hne
          have hadj : (G.deleteEdges {s(u, v)}).Adj x y :=
            deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
          have hxR : (G.deleteEdges {s(u, v)}).Reachable u x := (Finset.mem_filter.mp hx).2
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxR.trans hadj.reachable⟩)
        · by_contra hne
          have hadj : (G.deleteEdges {s(u, v)}).Adj y x :=
            deleteEdges_adj.mpr ⟨hxy.symm, fun h ↦
              hne (Finset.mem_singleton.mpr (Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h)))⟩
          have hyR : (G.deleteEdges {s(u, v)}).Reachable u y := (Finset.mem_filter.mp hy).2
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyR.trans hadj.reachable⟩)
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ p i ∈ S
    have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hinj
    obtain ⟨iu, hiu⟩ := hbij.surjective u
    obtain ⟨iv, hiv⟩ := hbij.surjective v
    have hT_ne : T.Nonempty := ⟨iu, by simp [T, hiu, huS]⟩
    have hTc_ne : Tᶜ.Nonempty := ⟨iv, by simp [T, hiv, hvS]⟩
    have h1_val : (1 : Fin n).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hstep_adj : ∀ a b : Fin n, (stepGraph n 1).Adj a b → G.Adj (p a) (p b) := by
      intro a b hab
      rw [stepGraph_adj_iff] at hab
      rcases hab.2 with hsub | hsub
      · have heq : a - b = 1 := Fin.ext (hsub.trans h1_val.symm)
        have ha : a = b + 1 := sub_eq_iff_eq_add'.mp heq
        rw [ha]
        exact (hcyc b).symm
      · have heq : b - a = 1 := Fin.ext (hsub.trans h1_val.symm)
        have hb : b = a + 1 := sub_eq_iff_eq_add'.mp heq
        rw [hb]
        exact hcyc a
    have hstep_le : ((stepGraph n 1).edgeBoundaryFinset T).card ≤
        (G.edgeBoundaryFinset S).card := by
      refine Finset.card_le_card_of_injOn (Sym2.map p) (fun e' he' ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      · induction e' using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨hab, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
          · change s(p a, p b) ∈ (G.edgeBoundaryFinset S : Set (Sym2 (Fin n)))
            simp only [Finset.mem_coe, sym2_mem_edgeBoundaryFinset_iff]
            exact ⟨hstep_adj a b hab, Or.inl ⟨(Finset.mem_filter.mp ha).2,
              fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)⟩⟩
          · change s(p a, p b) ∈ (G.edgeBoundaryFinset S : Set (Sym2 (Fin n)))
            simp only [Finset.mem_coe, sym2_mem_edgeBoundaryFinset_iff]
            exact ⟨hstep_adj a b hab, Or.inr ⟨(Finset.mem_filter.mp hb).2,
              fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)⟩⟩
      · exact Sym2.map.injective hinj h
    have h2 : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset T).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (n := n) (j := 1)
        le_rfl (by omega) (Nat.gcd_one_right n) hT_ne hTc_ne
    have h1 : (G.edgeBoundaryFinset S).card ≤ 1 :=
      (Finset.card_le_card hbd_sub).trans (Finset.card_singleton _).le
    omega

/-- Complete bipartite cubic graph `K_{3,3}` on `6` vertices (`0..2` joined to `3..5`). -/
@[expose] def cubicOrderSixA : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- Definitional expansion of `cubicOrderSixA`. -/
theorem cubicOrderSixA_def :
    cubicOrderSixA = SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u, v) ∈ [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] :=
  rfl

/-- Decidability of adjacency in `cubicOrderSixA`. -/
instance instDecidableRelCubicOrderSixAAdj : DecidableRel cubicOrderSixA.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]).Adj)

/-- `cubicOrderSixA` is `3`-regular. -/
theorem cubicOrderSixA_isRegularOfDegree : cubicOrderSixA.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderSixA` has no bridges. -/
theorem cubicOrderSixA_no_isBridge (e : Sym2 (Fin 6)) : ¬ cubicOrderSixA.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 3, 1, 4, 2, 5] (by decide) (by decide) e

/-- Triangular prism cubic graph on `6` vertices. -/
@[expose] def cubicOrderSixB : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)]

/-- Definitional expansion of `cubicOrderSixB`. -/
theorem cubicOrderSixB_def :
    cubicOrderSixB = SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)] :=
  rfl

/-- Decidability of adjacency in `cubicOrderSixB`. -/
instance instDecidableRelCubicOrderSixBAdj : DecidableRel cubicOrderSixB.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)]).Adj)

/-- `cubicOrderSixB` is `3`-regular. -/
theorem cubicOrderSixB_isRegularOfDegree : cubicOrderSixB.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderSixB` has no bridges. -/
theorem cubicOrderSixB_no_isBridge (e : Sym2 (Fin 6)) : ¬ cubicOrderSixB.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 1, 2, 3, 5, 4] (by decide) (by decide) e

/-- `cubicOrderSixA` and `cubicOrderSixB` are non-isomorphic (`cubicOrderSixB` contains a triangle
whereas `cubicOrderSixA` is triangle-free). -/
theorem cubicOrderSixA_not_iso_cubicOrderSixB : IsEmpty (cubicOrderSixA ≃g cubicOrderSixB) := by
  refine ⟨fun φ ↦ ?_⟩
  have htri : cubicOrderSixB.Adj 0 1 ∧ cubicOrderSixB.Adj 1 2 ∧ cubicOrderSixB.Adj 0 2 := by
    decide
  have hno : ∀ a b c : Fin 6,
      cubicOrderSixA.Adj a b → cubicOrderSixA.Adj b c → ¬ cubicOrderSixA.Adj a c := by
    decide
  exact hno (φ.symm 0) (φ.symm 1) (φ.symm 2)
    (φ.symm.map_rel_iff.mpr htri.1) (φ.symm.map_rel_iff.mpr htri.2.1)
    (φ.symm.map_rel_iff.mpr htri.2.2)

/-- No `3`-regular simple graph of order `6` has *rna* number `1`. -/
theorem cubic_order_six_ne_rnaNumber_one (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : G.rnaNumber ≠ 1 := by
  intro hrna
  obtain ⟨S, hS, hcut⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
  rw [hrna] at hcut
  have hS3 : S.card = 3 := by simpa using hS
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcut
  induction e using Sym2.inductionOn with
  | _ a b =>
    have he_mem : s(a, b) ∈ G.edgeBoundaryFinset S := by rw [heq]; simp
    obtain ⟨_, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he_mem
    have exists_other : ∀ u ∈ S, ∃ w ∈ S, w ≠ u := fun u hu ↦ by
      have hcard : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hS3]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u).card)
      exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
    have check_side : ∀ u v : Fin 6, u ∈ S → v ∉ S →
        G.edgeBoundaryFinset S = {s(u, v)} → False :=
      fun u v hu hv hbd ↦ by
        obtain ⟨w, hwS, hwu⟩ := exists_other u hu
        have hsub : G.neighborFinset w ⊆ S.erase w := by
          intro y hy
          rw [mem_neighborFinset] at hy
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hy).symm, ?_⟩
          by_contra hyS
          have hwy : s(w, y) ∈ G.edgeBoundaryFinset S :=
            sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hy, Or.inl ⟨hwS, hyS⟩⟩
          rw [hbd, Finset.mem_singleton] at hwy
          rcases Sym2.eq_iff.mp hwy with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwu rfl
          · exact hv hwS
        have hdeg := hreg w
        rw [← card_neighborFinset_eq_degree] at hdeg
        have hle := Finset.card_le_card hsub
        rw [hdeg, Finset.card_erase_of_mem hwS, hS3] at hle
        omega
    rcases hside with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact check_side a b ha hb heq
    · exact check_side b a hb ha (by rwa [Sym2.eq_swap])

/-- First explicit connected bridge-free `3`-regular simple graph on `8` vertices. -/
@[expose] def cubicOrderEight_1 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 3), (1, 2), (2, 3),
      (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]

/-- Decidability of adjacency in `cubicOrderEight_1`. -/
instance instDecidableRelCubicOrderEight1Adj : DecidableRel cubicOrderEight_1.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 3), (1, 2), (2, 3),
      (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]).Adj)

/-- `cubicOrderEight_1` is `3`-regular. -/
theorem cubicOrderEight_1_isRegularOfDegree : cubicOrderEight_1.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderEight_1` has no bridges. -/
theorem cubicOrderEight_1_no_isBridge (e : Sym2 (Fin 8)) : ¬ cubicOrderEight_1.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 1, 2, 3, 7, 5, 6, 4] (by decide) (by decide) e

/-- The `3`-cube `Q_3` represented as an explicit `3`-regular simple graph on `8` vertices. -/
@[expose] def cubicOrderEight_2 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 3), (1, 5), (2, 3),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]

/-- Decidability of adjacency in `cubicOrderEight_2`. -/
instance instDecidableRelCubicOrderEight2Adj : DecidableRel cubicOrderEight_2.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 1), (0, 4), (0, 2), (1, 3), (1, 5), (2, 3),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]).Adj)

/-- `cubicOrderEight_2` is `3`-regular. -/
theorem cubicOrderEight_2_isRegularOfDegree : cubicOrderEight_2.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderEight_2` has no bridges. -/
theorem cubicOrderEight_2_no_isBridge (e : Sym2 (Fin 8)) : ¬ cubicOrderEight_2.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 1, 3, 2, 6, 7, 5, 4] (by decide) (by decide) e

/-- Third explicit connected bridge-free `3`-regular simple graph on `8` vertices. -/
@[expose] def cubicOrderEight_3 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 2), (1, 3), (1, 5), (2, 1),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]

/-- Decidability of adjacency in `cubicOrderEight_3`. -/
instance instDecidableRelCubicOrderEight3Adj : DecidableRel cubicOrderEight_3.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 2), (1, 3), (1, 5), (2, 1),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]).Adj)

/-- `cubicOrderEight_3` is `3`-regular. -/
theorem cubicOrderEight_3_isRegularOfDegree : cubicOrderEight_3.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderEight_3` has no bridges. -/
theorem cubicOrderEight_3_no_isBridge (e : Sym2 (Fin 8)) : ¬ cubicOrderEight_3.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 3, 1, 2, 6, 7, 5, 4] (by decide) (by decide) e

/-- Fourth explicit connected bridge-free `3`-regular simple graph on `8` vertices. -/
@[expose] def cubicOrderEight_4 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 5), (0, 4), (0, 1), (1, 2), (1, 3), (2, 6),
      (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]

/-- Decidability of adjacency in `cubicOrderEight_4`. -/
instance instDecidableRelCubicOrderEight4Adj : DecidableRel cubicOrderEight_4.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 5), (0, 4), (0, 1), (1, 2), (1, 3), (2, 6),
      (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]).Adj)

/-- `cubicOrderEight_4` is `3`-regular. -/
theorem cubicOrderEight_4_isRegularOfDegree : cubicOrderEight_4.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderEight_4` has no bridges. -/
theorem cubicOrderEight_4_no_isBridge (e : Sym2 (Fin 8)) : ¬ cubicOrderEight_4.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 1, 2, 3, 7, 6, 4, 5] (by decide) (by decide) e

/-- Fifth explicit connected bridge-free `3`-regular simple graph on `8` vertices. -/
@[expose] def cubicOrderEight_5 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 1), (1, 3), (1, 2), (2, 5),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]

/-- Decidability of adjacency in `cubicOrderEight_5`. -/
instance instDecidableRelCubicOrderEight5Adj : DecidableRel cubicOrderEight_5.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 8 ↦
    (u, v) ∈ [(0, 3), (0, 4), (0, 1), (1, 3), (1, 2), (2, 5),
      (3, 7), (4, 5), (4, 6), (2, 6), (5, 7), (6, 7)]).Adj)

/-- `cubicOrderEight_5` is `3`-regular. -/
theorem cubicOrderEight_5_isRegularOfDegree : cubicOrderEight_5.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `cubicOrderEight_5` has no bridges. -/
theorem cubicOrderEight_5_no_isBridge (e : Sym2 (Fin 8)) : ¬ cubicOrderEight_5.IsBridge e :=
  no_isBridge_of_hamiltonian_cycle (by omega) ![0, 1, 2, 5, 4, 6, 7, 3] (by decide) (by decide) e

/-- No `3`-regular simple graph of order `8` has *rna* number `1`. -/
theorem cubic_order_eight_ne_rnaNumber_one (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : G.rnaNumber ≠ 1 :=
  rnaNumber_ne_one_of_even_half hreg (by decide)

end SmallCubicGraphs

/-! ### 5. Order-10 Cubic Witness (Lemma 12, Figure 8) and Theorem 14 -/

section CubicOrderTenAndTheorem14

/-- Explicit `10`-vertex `3`-regular simple graph built from two `5`-vertex halves joined by the
bridge `s(4, 5)`. -/
@[expose] def cubicOrderTenFig8 : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun u v : Fin 10 ↦
    (u, v) ∈ [(0, 1), (0, 3), (0, 2), (1, 4), (1, 2), (2, 3), (3, 4),
      (5, 6), (5, 8), (6, 7), (6, 9), (7, 8), (7, 9), (8, 9), (4, 5)]

/-- Definitional expansion of `cubicOrderTenFig8`. -/
theorem cubicOrderTenFig8_def :
    cubicOrderTenFig8 = SimpleGraph.fromRel fun u v : Fin 10 ↦
      (u, v) ∈ [(0, 1), (0, 3), (0, 2), (1, 4), (1, 2), (2, 3), (3, 4),
        (5, 6), (5, 8), (6, 7), (6, 9), (7, 8), (7, 9), (8, 9), (4, 5)] :=
  rfl

/-- Decidability of adjacency in `cubicOrderTenFig8`. -/
instance instDecidableRelCubicOrderTenFig8Adj : DecidableRel cubicOrderTenFig8.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v : Fin 10 ↦
    (u, v) ∈ [(0, 1), (0, 3), (0, 2), (1, 4), (1, 2), (2, 3), (3, 4),
      (5, 6), (5, 8), (6, 7), (6, 9), (7, 8), (7, 9), (8, 9), (4, 5)]).Adj)

/-- Explicit vertex bijection on `Fin 10` assigning `0`-based parity labels
`[0, 2, 4, 6, 8, 9, 3, 1, 7, 5]`. -/
@[expose] def cubicOrderTenFig8_labeling : Fin 10 ≃ Fin 10 where
  toFun := ![0, 2, 4, 6, 8, 9, 3, 1, 7, 5]
  invFun := ![0, 7, 1, 6, 2, 9, 3, 8, 4, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Explicit parity signature on `cubicOrderTenFig8` induced by `cubicOrderTenFig8_labeling`. -/
@[expose] def cubicOrderTenFig8_parity : cubicOrderTenFig8.EdgeLabeling ℤˣ :=
  SimpleGraph.paritySignature
    (cubicOrderTenFig8_labeling.trans (finCongr (Fintype.card_fin 10).symm))

/-- Definitional expansion of `cubicOrderTenFig8_parity`. -/
theorem cubicOrderTenFig8_parity_def :
    cubicOrderTenFig8_parity =
      SimpleGraph.paritySignature
        (cubicOrderTenFig8_labeling.trans (finCongr (Fintype.card_fin 10).symm)) :=
  rfl

/-- `cubicOrderTenFig8` is `3`-regular. -/
theorem cubicOrderTenFig8_isRegularOfDegree : cubicOrderTenFig8.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- Explicit graph isomorphism from `fourNMinusOneGraph 1 le_rfl` to `cubicOrderTenFig8`. -/
@[expose] def fourNMinusOneGraph_one_iso_fig8 :
    fourNMinusOneGraph 1 le_rfl ≃g cubicOrderTenFig8 where
  toFun := Sum.elim ![4, 1, 0, 2, 3] ![5, 6, 7, 9, 8]
  invFun := ![.inl 2, .inl 1, .inl 3, .inl 4, .inl 0,
    .inr 0, .inr 1, .inr 2, .inr 4, .inr 3]
  left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {x y} := by
    have hll : ∀ u v : Fin 5,
        cubicOrderTenFig8.Adj (![4, 1, 0, 2, 3] u) (![4, 1, 0, 2, 3] v) ↔
          (fourNMinusOneHalf 1).Adj u v := by decide
    have hrr : ∀ u v : Fin 5,
        cubicOrderTenFig8.Adj (![5, 6, 7, 9, 8] u) (![5, 6, 7, 9, 8] v) ↔
          (fourNMinusOneHalf 1).Adj u v := by decide
    have hlr : ∀ u v : Fin 5,
        cubicOrderTenFig8.Adj (![4, 1, 0, 2, 3] u) (![5, 6, 7, 9, 8] v) ↔
          (u = 0 ∧ v = 0) := by decide
    have hrl : ∀ u v : Fin 5,
        cubicOrderTenFig8.Adj (![5, 6, 7, 9, 8] u) (![4, 1, 0, 2, 3] v) ↔
          (v = 0 ∧ u = 0) := by decide
    rw [fourNMinusOneGraph_def]
    rcases x with u | u <;> rcases y with v | v
    · rw [bridgeJoin_adj_inl_inl]; exact hll u v
    · rw [bridgeJoin_adj_inl_inr]; exact hlr u v
    · rw [bridgeJoin_adj_inr_inl]; exact hrl u v
    · rw [bridgeJoin_adj_inr_inr]; exact hrr u v

/-- `cubicOrderTenFig8` is connected. -/
theorem cubicOrderTenFig8_connected : cubicOrderTenFig8.Connected :=
  fourNMinusOneGraph_one_iso_fig8.connected_iff.mp
    (fourNMinusOneGraph_connected (n := 1) le_rfl)

/-- `cubicOrderTenFig8_parity` is a valid parity signature. -/
theorem cubicOrderTenFig8_isParitySignature :
    SimpleGraph.IsParitySignature cubicOrderTenFig8_parity :=
  ⟨cubicOrderTenFig8_labeling.trans (finCongr (Fintype.card_fin 10).symm), rfl⟩

/-- `cubicOrderTenFig8_parity` has exactly one negative edge (`s(4, 5)`). -/
theorem cubicOrderTenFig8_negEdgeCount :
    SimpleGraph.negEdgeCount cubicOrderTenFig8_parity = 1 := by
  rw [cubicOrderTenFig8_parity_def, paritySignature_eq_switchSet_evenParitySet,
    negEdgeCount_switchSet_allPositive]
  have heven : evenParitySet (cubicOrderTenFig8_labeling.trans
      (finCongr (Fintype.card_fin 10).symm)) = {5, 6, 7, 8, 9} := by
    ext v; fin_cases v <;> decide
  rw [heven, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  decide

/-- `cubicOrderTenFig8` is a connected `3`-regular simple graph of order `10` with *rna* number
`1`. -/
theorem cubicOrderTenFig8_rnaNumber_eq_one : cubicOrderTenFig8.rnaNumber = 1 :=
  fourNMinusOneGraph_one_iso_fig8.rnaNumber_eq.symm.trans
    (fourNMinusOneGraph_rnaNumber_eq_one (n := 1) le_rfl)

/-- For every `1 ≤ n`, there exists a connected `(4 * n - 1)`-regular graph on `12 * n - 2`
vertices with `rnaNumber = 1`. -/
theorem exists_fourNMinusOne_regular_rnaOne {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : SimpleGraph (Fin (12 * n - 2))),
      let decAdj := Classical.decRel G.Adj
      @SimpleGraph.Connected (Fin (12 * n - 2)) G ∧
        @SimpleGraph.IsRegularOfDegree (Fin (12 * n - 2)) G
          (fun _ ↦ inferInstance) (4 * n - 1) ∧
        @SimpleGraph.rnaNumber (Fin (12 * n - 2)) _ G decAdj = 1 := by
  refine ⟨fourNMinusOneGraphFin n hn, fourNMinusOneGraphFin_connected hn, ?_, ?_⟩
  · convert fourNMinusOneGraphFin_isRegularOfDegree hn
  · convert fourNMinusOneGraphFin_rnaNumber_eq_one hn

/-- For every `1 ≤ n`, the minimum order `minOrderRegularRnaOne (4 * n - 1)` is at most
`12 * n - 2`. -/
theorem minOrder_fourNMinusOne_le {n : ℕ} (hn : 1 ≤ n) :
    minOrderRegularRnaOne (4 * n - 1) ≤ 12 * n - 2 :=
  minOrderRegularRnaOne_le (fourNMinusOneGraphFin n hn)
    (fourNMinusOneGraphFin_connected hn)
    (fourNMinusOneGraphFin_isRegularOfDegree hn)
    (fourNMinusOneGraphFin_rnaNumber_eq_one hn)

/-- The minimum order `minOrderRegularRnaOne 3` of a connected `3`-regular graph with
`rnaNumber = 1` is `10`. -/
theorem minOrder_cubic_eq_ten : minOrderRegularRnaOne 3 = 10 := by
  refine le_antisymm ?_ ?_
  · exact minOrderRegularRnaOne_le cubicOrderTenFig8 cubicOrderTenFig8_connected
      cubicOrderTenFig8_isRegularOfDegree cubicOrderTenFig8_rnaNumber_eq_one
  · refine le_minOrderRegularRnaOne ⟨10, cubicOrderTenFig8, ?_⟩ ?_
    · refine ⟨cubicOrderTenFig8_connected, ?_, ?_⟩
      · convert cubicOrderTenFig8_isRegularOfDegree
      · convert cubicOrderTenFig8_rnaNumber_eq_one
    · intro m G _ hconn hreg hrna
      have hm_pos : 0 < m := by
        have : Nonempty (Fin m) := hconn.nonempty
        simpa using Fintype.card_pos (α := Fin m)
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : Fin m, G.degree v = m * 3 := by
        rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hdeg] at hhs
      have hm_even : m % 2 = 0 := by omega
      have hm_ne2 : m ≠ 2 := by
        rintro rfl
        have hlt := G.degree_lt_card_verts (0 : Fin 2)
        have h3 := hreg 0
        simp at hlt
        omega
      have hm_ne4 : m ≠ 4 := by
        rintro rfl
        exact cubic_order_four_ne_rnaNumber_one G hreg hrna
      have hm_ne6 : m ≠ 6 := by
        rintro rfl
        exact cubic_order_six_ne_rnaNumber_one G hreg hrna
      have hm_ne8 : m ≠ 8 := by
        rintro rfl
        exact cubic_order_eight_ne_rnaNumber_one G hreg hrna
      omega

end CubicOrderTenAndTheorem14

/-! ### 6. `(4n + 1)`-Regular Graphs with *rna* Number One (Lemma 13 and Theorem 15) -/

section FourNPlusOne

/-- The half-graph on `Fin (4 * n + 3)` formed from `cycleGraph (4 * n + 3) ^ (2 * n)` by
adding matching edges `i ~ i + (2 * n + 1)` for `1 ≤ i ≤ 2 * n + 1`. -/
@[expose] def fourNPlusOneHalf (n : ℕ) : SimpleGraph (Fin (4 * n + 3)) :=
  (cycleGraph (4 * n + 3)).graphPower (2 * n) ⊔
    SimpleGraph.fromRel fun a b : Fin (4 * n + 3) ↦
      1 ≤ a.val ∧ a.val ≤ 2 * n + 1 ∧ b.val = a.val + (2 * n + 1)

/-- Definitional expansion of `fourNPlusOneHalf`. -/
theorem fourNPlusOneHalf_def (n : ℕ) :
    fourNPlusOneHalf n =
      (cycleGraph (4 * n + 3)).graphPower (2 * n) ⊔
        SimpleGraph.fromRel fun a b : Fin (4 * n + 3) ↦
          1 ≤ a.val ∧ a.val ≤ 2 * n + 1 ∧ b.val = a.val + (2 * n + 1) :=
  rfl

/-- Decidability of adjacency in `fourNPlusOneHalf n`. -/
instance instDecidableRelFourNPlusOneHalfAdj (n : ℕ) :
    DecidableRel (fourNPlusOneHalf n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((cycleGraph (4 * n + 3)).graphPower (2 * n)).Adj u v ∨
      (SimpleGraph.fromRel fun a b : Fin (4 * n + 3) ↦
        1 ≤ a.val ∧ a.val ≤ 2 * n + 1 ∧ b.val = a.val + (2 * n + 1)).Adj u v))

private lemma fourNPlusOneHalf_eq_comap (n : ℕ) :
    fourNPlusOneHalf n =
      (cyclePowerMatch (2 * n + 1) (2 * n)).comap
        (finCongr (show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega)) := by
  have h4 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
  ext a b
  rw [fourNPlusOneHalf_def, cyclePowerMatch, sup_adj, comap_adj, sup_adj,
    cycleGraph_graphPower_comap_finCongr h4]
  simp [comap_adj, fromRel_adj, Fin.ext_iff]

private def fourNPlusOneHalfIso (n : ℕ) :
    fourNPlusOneHalf n ≃g cyclePowerMatch (2 * n + 1) (2 * n) where
  toEquiv := finCongr (by omega)
  map_rel_iff' {a b} := by
    rw [fourNPlusOneHalf_eq_comap n]
    simp

/-- For `1 ≤ n`, `fourNPlusOneHalf n` is connected. -/
theorem fourNPlusOneHalf_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneHalf n).Connected :=
  (fourNPlusOneHalfIso n).connected_iff.mpr (cyclePowerMatch_connected (by omega))

/-- Vertex `0` of `fourNPlusOneHalf n` has degree `4 * n`. -/
theorem fourNPlusOneHalf_degree_zero (n : ℕ) :
    (fourNPlusOneHalf n).degree 0 = 4 * n := by
  let e := fourNPlusOneHalfIso n
  have he0 : e 0 = 0 := Fin.ext rfl
  rw [iso_degree_eq e 0, he0, cyclePowerMatch_degree_zero (by omega) (by omega)]
  omega

/-- Every vertex `v ≠ 0` of `fourNPlusOneHalf n` has degree `4 * n + 1`. -/
theorem fourNPlusOneHalf_degree_ne_zero (n : ℕ) {v : Fin (4 * n + 3)} (hv : v ≠ 0) :
    (fourNPlusOneHalf n).degree v = 4 * n + 1 := by
  let e := fourNPlusOneHalfIso n
  have hev : e v ≠ 0 := fun h ↦ by
    have hval : (e v).val = (0 : Fin (2 * (2 * n + 1) + 1)).val := congrArg Fin.val h
    exact hv (Fin.ext hval)
  rw [iso_degree_eq e v, cyclePowerMatch_degree_ne_zero (by omega) (by omega) hev]
  omega

/-- The `(4 * n + 1)`-regular graph on `Fin (4 * n + 3) ⊕ Fin (4 * n + 3)` formed by joining
the `0`-vertices of two copies of `fourNPlusOneHalf n` with a bridge. -/
@[expose] def fourNPlusOneGraph (n : ℕ) :
    SimpleGraph (Fin (4 * n + 3) ⊕ Fin (4 * n + 3)) :=
  SimpleGraph.bridgeJoin (fourNPlusOneHalf n) (fourNPlusOneHalf n) 0 0

/-- Definitional expansion of `fourNPlusOneGraph`. -/
theorem fourNPlusOneGraph_def (n : ℕ) :
    fourNPlusOneGraph n =
      SimpleGraph.bridgeJoin (fourNPlusOneHalf n) (fourNPlusOneHalf n) 0 0 :=
  rfl

/-- Decidability of adjacency in `fourNPlusOneGraph n`. -/
instance instDecidableRelFourNPlusOneGraphAdj (n : ℕ) :
    DecidableRel (fourNPlusOneGraph n).Adj := by
  rw [fourNPlusOneGraph_def]
  exact instDecidableRelBridgeJoinAdj

/-- For `1 ≤ n`, `fourNPlusOneGraph n` is connected. -/
theorem fourNPlusOneGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneGraph n).Connected := by
  rw [fourNPlusOneGraph_def, bridgeJoin_def]
  exact (fourNPlusOneHalf_connected hn).sum_sup_edge (fourNPlusOneHalf_connected hn)

/-- `fourNPlusOneGraph n` is `(4 * n + 1)`-regular. -/
theorem fourNPlusOneGraph_isRegularOfDegree (n : ℕ) :
    (fourNPlusOneGraph n).IsRegularOfDegree (4 * n + 1) := by
  rintro (u | w)
  · rw [degree_congr_eq (fourNPlusOneGraph_def n), degree_bridgeJoin_inl]
    split_ifs with hu
    · subst hu
      rw [fourNPlusOneHalf_degree_zero n]
    · exact fourNPlusOneHalf_degree_ne_zero n hu
  · rw [degree_congr_eq (fourNPlusOneGraph_def n), degree_bridgeJoin_inr]
    split_ifs with hw
    · subst hw
      rw [fourNPlusOneHalf_degree_zero n]
    · exact fourNPlusOneHalf_degree_ne_zero n hw

/-- For `1 ≤ n`, `s(.inl 0, .inr 0)` is a bridge of `fourNPlusOneGraph n` joining two sides of
order `4 * n + 3` each. -/
theorem fourNPlusOneGraph_has_cutEdge_equal_sides {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneGraph n).IsBridge s(.inl 0, .inr 0) ∧
      ((fourNPlusOneGraph n).bridgeSide (.inl 0) (.inr 0)).card = 4 * n + 3 ∧
      ((fourNPlusOneGraph n).bridgeSide (.inr 0) (.inl 0)).card = 4 * n + 3 := by
  rw [fourNPlusOneGraph_def]
  refine ⟨bridgeJoin_isBridge_seam _ _ 0 0, ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      bridgeJoin_bridgeSide_inl_card (fourNPlusOneHalf n) (fourNPlusOneHalf_connected hn) 0 0
  · simpa [Fintype.card_fin] using
      bridgeJoin_bridgeSide_inr_card (fourNPlusOneHalf n) (fourNPlusOneHalf_connected hn) 0 0

/-- For `1 ≤ n`, `(fourNPlusOneGraph n).rnaNumber = 1`. -/
theorem fourNPlusOneGraph_rnaNumber_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneGraph n).rnaNumber = 1 := by
  rw [rnaNumber_congr_eq (fourNPlusOneGraph_def n)]
  exact rnaNumber_bridgeJoin_eq_one (fourNPlusOneHalf_connected hn)
    (fourNPlusOneHalf_connected hn) 0 0 (by simp)

/-- Vertex-index equivalence `Fin (4 * n + 3) ⊕ Fin (4 * n + 3) ≃ Fin (8 * n + 6)`. -/
@[expose] def fourNPlusOneEquiv (n : ℕ) :
    Fin (4 * n + 3) ⊕ Fin (4 * n + 3) ≃ Fin (8 * n + 6) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- `Fin (8 * n + 6)`-indexed model of `fourNPlusOneGraph n`. -/
@[expose] def fourNPlusOneGraphFin (n : ℕ) : SimpleGraph (Fin (8 * n + 6)) :=
  (fourNPlusOneGraph n).comap (fourNPlusOneEquiv n).symm

/-- Decidability of adjacency in `fourNPlusOneGraphFin n`. -/
instance instDecidableRelFourNPlusOneGraphFinAdj (n : ℕ) :
    DecidableRel (fourNPlusOneGraphFin n).Adj :=
  inferInstanceAs (DecidableRel ((fourNPlusOneGraph n).comap (fourNPlusOneEquiv n).symm).Adj)

/-- Canonical graph isomorphism `fourNPlusOneGraphFin n ≃g fourNPlusOneGraph n`. -/
@[expose] def fourNPlusOneGraphFinIso (n : ℕ) :
    fourNPlusOneGraphFin n ≃g fourNPlusOneGraph n :=
  Iso.comap (fourNPlusOneEquiv n).symm (fourNPlusOneGraph n)

/-- `fourNPlusOneGraphFin n` is connected for `1 ≤ n`. -/
theorem fourNPlusOneGraphFin_connected {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneGraphFin n).Connected :=
  (fourNPlusOneGraphFinIso n).connected_iff.mpr (fourNPlusOneGraph_connected hn)

/-- `fourNPlusOneGraphFin n` is `(4 * n + 1)`-regular. -/
theorem fourNPlusOneGraphFin_isRegularOfDegree (n : ℕ) :
    (fourNPlusOneGraphFin n).IsRegularOfDegree (4 * n + 1) :=
  (iso_isRegularOfDegree_iff (fourNPlusOneGraphFinIso n)).mpr
    (fourNPlusOneGraph_isRegularOfDegree n)

/-- `(fourNPlusOneGraphFin n).rnaNumber = 1` for `1 ≤ n`. -/
theorem fourNPlusOneGraphFin_rnaNumber_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (fourNPlusOneGraphFin n).rnaNumber = 1 :=
  (fourNPlusOneGraphFinIso n).rnaNumber_eq.trans (fourNPlusOneGraph_rnaNumber_eq_one hn)

/-- For `1 ≤ n`, every `(4 * n + 1)`-regular simple graph on `Fin m` with `rnaNumber = 1` has at
least `8 * n + 6` vertices. -/
theorem fourNPlusOne_regular_rnaNumber_one_le_order {n m : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (4 * n + 1)) (hrna : G.rnaNumber = 1) :
    8 * n + 6 ≤ m := by
  have h4n1_mod : (4 * n + 1) % 2 = 1 := by omega
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hdeg_total : ∑ v : Fin m, G.degree v = m * (4 * n + 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hdeg_total] at hhs
  have hmod_m := congrArg (· % 2) hhs
  rw [Nat.mul_mod, h4n1_mod, mul_one, Nat.mod_mod] at hmod_m
  have hm_even : m % 2 = 0 := by omega
  obtain ⟨S, hS, hcut⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
  rw [hrna] at hcut
  have hS_half : S.card = m / 2 := by simpa using hS
  have hsum := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset G S
  have hdegS : ∑ v ∈ S, G.degree v = S.card * (4 * n + 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  rw [hdegS, hcut] at hsum
  have hmod_S := congrArg (· % 2) hsum
  rw [Nat.mul_mod, h4n1_mod, mul_one, Nat.mod_mod] at hmod_S
  have hS_odd : S.card % 2 = 1 := by omega
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcut
  induction e using Sym2.inductionOn with
  | _ a b =>
    have he_mem : s(a, b) ∈ G.edgeBoundaryFinset S := by rw [heq]; simp
    obtain ⟨_, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he_mem
    have check_side : ∀ u v : Fin m, u ∈ S → v ∉ S →
        G.edgeBoundaryFinset S = {s(u, v)} → 8 * n + 6 ≤ m :=
      fun u v hu hv hbd ↦ by
        have hu_sub : G.neighborFinset u ⊆ insert v (S.erase u) := by
          intro y hy
          rw [mem_neighborFinset] at hy
          by_cases hyS : y ∈ S
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj hy).symm, hyS⟩)
          · have huy : s(u, y) ∈ G.edgeBoundaryFinset S :=
              sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hy, Or.inl ⟨hu, hyS⟩⟩
            rw [hbd, Finset.mem_singleton] at huy
            rcases Sym2.eq_iff.mp huy with ⟨_, rfl⟩ | ⟨huv_eq, _⟩
            · exact Finset.mem_insert_self _ _
            · exact absurd (huv_eq ▸ hu) hv
        have hdeg_u := hreg u
        rw [← card_neighborFinset_eq_degree] at hdeg_u
        have hle_u := Finset.card_le_card hu_sub
        have hcard_ins : (insert v (S.erase u)).card ≤ S.card := by
          have h1 := Finset.card_insert_le v (S.erase u)
          rw [Finset.card_erase_of_mem hu] at h1
          have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
          omega
        have h4n1 : 4 * n + 1 ≤ S.card := by omega
        have herase_pos : 0 < (S.erase u).card := by
          rw [Finset.card_erase_of_mem hu]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw
        have hw_sub : G.neighborFinset w ⊆ S.erase w := by
          intro y hy
          rw [mem_neighborFinset] at hy
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hy).symm, ?_⟩
          by_contra hyS
          have hwy : s(w, y) ∈ G.edgeBoundaryFinset S :=
            sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hy, Or.inl ⟨hwS, hyS⟩⟩
          rw [hbd, Finset.mem_singleton] at hwy
          rcases Sym2.eq_iff.mp hwy with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwu rfl
          · exact hv hwS
        have hdeg_w := hreg w
        rw [← card_neighborFinset_eq_degree] at hdeg_w
        have hle_w := Finset.card_le_card hw_sub
        rw [hdeg_w, Finset.card_erase_of_mem hwS] at hle_w
        have h4n2 : 4 * n + 2 ≤ S.card := by omega
        omega
    rcases hside with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact check_side a b ha hb heq
    · exact check_side b a hb ha (by rwa [Sym2.eq_swap])

/-- For every `1 ≤ n`, `minOrderRegularRnaOne (4 * n + 1) = 8 * n + 6`. -/
theorem minOrder_fourNPlusOne_eq {n : ℕ} (hn : 1 ≤ n) :
    minOrderRegularRnaOne (4 * n + 1) = 8 * n + 6 := by
  refine le_antisymm ?_ ?_
  · exact minOrderRegularRnaOne_le (fourNPlusOneGraphFin n) (fourNPlusOneGraphFin_connected hn)
      (fourNPlusOneGraphFin_isRegularOfDegree n) (fourNPlusOneGraphFin_rnaNumber_eq_one hn)
  · refine le_minOrderRegularRnaOne ⟨8 * n + 6, fourNPlusOneGraphFin n, ?_⟩ ?_
    · refine ⟨fourNPlusOneGraphFin_connected hn, ?_, ?_⟩
      · convert fourNPlusOneGraphFin_isRegularOfDegree n
      · convert fourNPlusOneGraphFin_rnaNumber_eq_one hn
    · intro m G _ _ hreg hrna
      exact fourNPlusOne_regular_rnaNumber_one_le_order hn G hreg hrna

end FourNPlusOne

end Papers.arxiv_2110_03264
