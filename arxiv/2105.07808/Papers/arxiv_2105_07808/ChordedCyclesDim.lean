module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.ChordedCycles

import Papers.arxiv_2105_07808.PeriodicStrip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local Fractional Metric Dimension of Small Planar Chorded Cycles

Formalizes the local fractional metric dimension of all $25$ planar chorded cycles of order
$n \le 6$ (``) and the worked linear-programming example on $H_5$
(``) from Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood,
*"Local fractional metric dimension of rotationally symmetric planar graphs arisen from planar
chorded cycles"*, `arXiv:2105.07808v1`, in Lean with standard Lean axioms.

## Main declarations

- **Weight & bounded-diameter helpers**: `isLocalResolvingFn_of_natWeights`,
  `localFracMetricDim_le_of_natWeights`, `smallDiamDist`, `dist_eq_smallDiamDist`, `h3_of_le`.
- **Table of small chorded cycles**: `localFracMetricDim_quadChordedCycle`,
  `localFracMetricDim_pentChordedCycle`, `localFracMetricDim_hexChordedCycle1`,
  `localFracMetricDim_hexChordedCycle2`,
  `localFracMetricDim_hexChordedCycle_three_to_twelve`,
  `localFracMetricDim_hexChordedCycle_thirteen_to_seventeen`,
  `localFracMetricDim_hexChordedCycle`.
- **Example on $H_5$**: `localResolvingFinset_hexChordedCycle5_zero_one`,
  `localResolvingFinset_hexChordedCycle5_one_two`,
  `localResolvingFinset_hexChordedCycle5_one_two_ne_univ`,
  `localResolvingFinset_hexChordedCycle5_two_three`,
  `localResolvingFinset_hexChordedCycle5_zero_three`,
  `localResolvingFinset_hexChordedCycle5_zero_five`,
  `localResolvingFinset_hexChordedCycle5_three_four`,
  `localResolvingFinset_hexChordedCycle5_four_five`,
  `localResolvingFinset_hexChordedCycle5_zero_four`, `exampleH5Fn`, `exampleH5Fn_def`,
  `isLocalResolvingFn_exampleH5`, `localFracMetricDim_hexChordedCycle5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`):
- `` (`main.tex` lines 206, 483--496): exact values of $\mathrm{ldim}_{\mathrm{f}}$
  for $Q_1, Q_2$, $P_1, \dots, P_6$, and $H_1, \dots, H_{17}$.
- `` (`main.tex` lines 208--218): explicit resolving neighborhoods and optimal
  local resolving function on $H_5$.

## Formalization Notes

In `` (`main.tex` line 217, `arXiv:2105.07808v1`), the prose states
$\mathcal{R}\{v_2, v_3\} = V(H_5)$, whereas $d(v_2, v_5) = 2 = d(v_3, v_5)$ via paths
$v_2 v_1 v_5$ and $v_3 v_4 v_5$, so $\mathcal{R}\{v_2, v_3\} = \{v_1, v_2, v_3, v_4, v_6\} \ne
V(H_5)$ (`localResolvingFinset_hexChordedCycle5_one_two` and
`localResolvingFinset_hexChordedCycle5_one_two_ne_univ`). The resulting linear program and optimal
value $\mathrm{ldim}_{\mathrm{f}}(H_5) = 3/2$ are unaffected.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Generic Weight Helper and Table 1 -/

section SmallChordedCycles

/-- Build a `SimpleGraph.IsLocalResolvingFun` from integer weights `wt : α → ℕ` normalized by
`d > 0`, using a computable distance evaluator `fdist` matching `G.dist` at vertices of positive
weight. -/
theorem isLocalResolvingFn_of_natWeights {α : Type*} [Fintype α]
    {G : SimpleGraph α} (hconn : G.Connected) (fdist : α → α → ℕ) (d : ℕ) (hd : 0 < d)
    (wt : α → ℕ) (hle : ∀ x : α, wt x ≤ d)
    (hdist : ∀ w : α, wt w ≠ 0 → ∀ u : α, G.dist w u = fdist w u)
    (hres : ∀ u v : α, G.Adj u v →
      d ≤ ∑ w : α, if fdist w u ≠ fdist w v then wt w else 0) :
    G.IsLocalResolvingFun (fun x ↦ (wt x : ℝ) / (d : ℝ)) := by
  classical
  let ϑ : α → ℝ := fun x ↦ (wt x : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine (SimpleGraph.isLocalResolvingFun_iff G ϑ).mpr
    ⟨fun x ↦ ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (hle x)) hd_pos.le⟩,
      fun u v hadj ↦ ?_⟩
  have hsum_eq : ∑ w ∈ G.localResolvingFinset s(u, v), ϑ w =
      ((∑ w : α, if fdist w u ≠ fdist w v then wt w else 0 : ℕ) : ℝ) / (d : ℝ) := by
    simp only [ϑ, div_eq_mul_inv, ← Finset.sum_mul]
    congr 1; push_cast
    conv_lhs => rw [← Finset.univ_inter (G.localResolvingFinset s(u, v)), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwt : wt w = 0
    · simp [hwt]
    · have hmem : w ∈ G.localResolvingFinset s(u, v) ↔ fdist w u ≠ fdist w v := by
        rw [mem_localResolvingFinset_iff_dist hconn, SimpleGraph.dist_comm (u := u),
          SimpleGraph.dist_comm (u := v), hdist w hwt u, hdist w hwt v]
      by_cases h : w ∈ G.localResolvingFinset s(u, v) <;> simp [h, hmem.mp, mt hmem.mpr]
  rw [hsum_eq]
  exact (one_le_div hd_pos).mpr (Nat.cast_le.mpr (hres u v hadj))

/-- Upper bound `G.localFracMetricDim ≤ (∑ x, wt x : ℕ) / d` from a valid `natWeights`
witness. -/
theorem localFracMetricDim_le_of_natWeights {α : Type*} [Fintype α]
    {G : SimpleGraph α} (hconn : G.Connected) (fdist : α → α → ℕ) (d : ℕ) (hd : 0 < d)
    (wt : α → ℕ) (hle : ∀ x : α, wt x ≤ d)
    (hdist : ∀ w : α, wt w ≠ 0 → ∀ u : α, G.dist w u = fdist w u)
    (hres : ∀ u v : α, G.Adj u v →
      d ≤ ∑ w : α, if fdist w u ≠ fdist w v then wt w else 0) :
    G.localFracMetricDim ≤ ((∑ x : α, wt x : ℕ) : ℝ) / (d : ℝ) := by
  have hϑ := isLocalResolvingFn_of_natWeights hconn fdist d hd wt hle hdist hres
  have hsum : ∑ x : α, (wt x : ℝ) / (d : ℝ) = ((∑ x : α, wt x : ℕ) : ℝ) / (d : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]; push_cast; rfl
  exact (G.localFracMetricDim_le_of_isLocalResolvingFun hϑ).trans_eq hsum

/-- Computable distance evaluator on `Fin n` for connected graphs of diameter at most `3`. -/
@[expose] def smallDiamDist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : ℕ :=
  if u = v then 0
  else if G.Adj u v then 1
  else if (List.finRange n).any (fun w ↦ decide (G.Adj u w ∧ G.Adj w v)) then 2
  else 3

private lemma smallDiamDist_eq_zero_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} : smallDiamDist G u v = 0 ↔ u = v := by
  dsimp [smallDiamDist]; split_ifs with h1 <;> simp [h1]

private lemma smallDiamDist_eq_two_of_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hex : ∃ w : Fin n, G.Adj u w ∧ G.Adj w v) :
    smallDiamDist G u v = 2 := by
  simp [smallDiamDist, hne, hnadj, List.any_eq_true, hex]

/-- Soundness of `smallDiamDist` when every pair of vertices is joined by a walk of length `2` or
`3`. -/
theorem dist_eq_smallDiamDist {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h3 : ∀ u w : Fin n,
      (∃ a : Fin n, G.Adj u a ∧ G.Adj a w) ∨
      (∃ a b : Fin n, G.Adj u a ∧ G.Adj a b ∧ G.Adj b w))
    (u w : Fin n) : G.dist u w = smallDiamDist G u w := by
  refine dist_eq_of_bellman (G := G) (u := u) (f := smallDiamDist G u)
    (by simp [smallDiamDist]) ?_ ?_ w
  · intro x y hxy
    by_cases huy : u = y
    · subst huy; simp [smallDiamDist]
    · by_cases huay : G.Adj u y
      · have hy1 : smallDiamDist G u y = 1 := by simp [smallDiamDist, huy, huay]
        rw [hy1]; omega
      · have hux : u ≠ x := fun h ↦ huay (h ▸ hxy)
        by_cases hex2 : ∃ z : Fin n, G.Adj u z ∧ G.Adj z y
        · have hy2 : smallDiamDist G u y = 2 := smallDiamDist_eq_two_of_exists huy huay hex2
          have hx1 : 1 ≤ smallDiamDist G u x := by
            by_contra hlt
            have hx0 : smallDiamDist G u x = 0 := Nat.eq_zero_of_not_pos (by omega)
            exact hux (smallDiamDist_eq_zero_iff.mp hx0)
          rw [hy2]; omega
        · have hy3 : smallDiamDist G u y = 3 := by
            simp [smallDiamDist, huy, huay, List.any_eq_true, hex2]
          have hnuax : ¬ G.Adj u x := fun h ↦ hex2 ⟨x, h, hxy⟩
          have hx2 : 2 ≤ smallDiamDist G u x := by
            dsimp [smallDiamDist]; split_ifs <;> simp_all
          rw [hy3]; omega
  · intro v hv
    by_cases huv : G.Adj u v
    · exact ⟨u, huv, by simp [smallDiamDist, hv.symm, huv]⟩
    · by_cases hex2 : ∃ a : Fin n, G.Adj u a ∧ G.Adj a v
      · have hv2 : smallDiamDist G u v = 2 := smallDiamDist_eq_two_of_exists hv.symm huv hex2
        obtain ⟨a, ha1, ha2⟩ := hex2
        have ha_ne : u ≠ a := G.ne_of_adj ha1
        rw [hv2]; exact ⟨a, ha2, by simp [smallDiamDist, ha_ne, ha1]⟩
      · have hv3 : smallDiamDist G u v = 3 := by
          simp [smallDiamDist, hv.symm, huv, List.any_eq_true, hex2]
        rcases h3 u v with h2 | ⟨a, b, hua, hab, hbv⟩
        · exact (hex2 h2).elim
        · have hbu : u ≠ b := fun h ↦ huv (h ▸ hbv)
          have hnub : ¬ G.Adj u b := fun h ↦ hex2 ⟨b, h, hbv⟩
          have hb2 : smallDiamDist G u b = 2 :=
            smallDiamDist_eq_two_of_exists hbu hnub ⟨a, hua, hab⟩
          exact ⟨b, hbv, by rw [hv3, hb2]⟩

/-- Monotonicity of the length-`2`/`3` walk cover hypothesis under subgraph inclusion `H ≤ G`. -/
theorem h3_of_le {n : ℕ} {H G : SimpleGraph (Fin n)} (hle : H ≤ G)
    (h3 : ∀ u w : Fin n,
      (∃ a : Fin n, H.Adj u a ∧ H.Adj a w) ∨
      (∃ a b : Fin n, H.Adj u a ∧ H.Adj a b ∧ H.Adj b w)) :
    ∀ u w : Fin n,
      (∃ a : Fin n, G.Adj u a ∧ G.Adj a w) ∨
      (∃ a b : Fin n, G.Adj u a ∧ G.Adj a b ∧ G.Adj b w) := fun u w ↦
  (h3 u w).imp (fun ⟨a, h1, h2⟩ ↦ ⟨a, hle h1, hle h2⟩)
    fun ⟨a, b, h1, h2, h3'⟩ ↦ ⟨a, b, hle h1, hle h2, hle h3'⟩

private lemma cycleGraph_four_h3 : ∀ u w : Fin 4,
    (∃ a : Fin 4, (SimpleGraph.cycleGraph 4).Adj u a ∧ (SimpleGraph.cycleGraph 4).Adj a w) ∨
    (∃ a b : Fin 4, (SimpleGraph.cycleGraph 4).Adj u a ∧ (SimpleGraph.cycleGraph 4).Adj a b ∧
      (SimpleGraph.cycleGraph 4).Adj b w) := by
  decide

private lemma cycleGraph_five_h3 : ∀ u w : Fin 5,
    (∃ a : Fin 5, (SimpleGraph.cycleGraph 5).Adj u a ∧ (SimpleGraph.cycleGraph 5).Adj a w) ∨
    (∃ a b : Fin 5, (SimpleGraph.cycleGraph 5).Adj u a ∧ (SimpleGraph.cycleGraph 5).Adj a b ∧
      (SimpleGraph.cycleGraph 5).Adj b w) := by
  decide

private lemma cycleGraph_six_h3 : ∀ u w : Fin 6,
    (∃ a : Fin 6, (SimpleGraph.cycleGraph 6).Adj u a ∧ (SimpleGraph.cycleGraph 6).Adj a w) ∨
    (∃ a b : Fin 6, (SimpleGraph.cycleGraph 6).Adj u a ∧ (SimpleGraph.cycleGraph 6).Adj a b ∧
      (SimpleGraph.cycleGraph 6).Adj b w) := by
  decide

private lemma quadChordedCycle_dist (i : Fin 2) (u v : Fin 4) :
    (quadChordedCycle i).dist u v = smallDiamDist (quadChordedCycle i) u v :=
  dist_eq_smallDiamDist
    (h3_of_le (cycleGraph_le_chordedCycle 4 (quadChords i)) cycleGraph_four_h3) u v

private lemma pentChordedCycle_dist (i : Fin 6) (u v : Fin 5) :
    (pentChordedCycle i).dist u v = smallDiamDist (pentChordedCycle i) u v :=
  dist_eq_smallDiamDist
    (h3_of_le (cycleGraph_le_chordedCycle 5 (pentChords i)) cycleGraph_five_h3) u v

private lemma hexChordedCycle_dist (i : Fin 17) (u v : Fin 6) :
    (hexChordedCycle i).dist u v = smallDiamDist (hexChordedCycle i) u v :=
  dist_eq_smallDiamDist
    (h3_of_le (cycleGraph_le_chordedCycle 6 (hexChords i)) cycleGraph_six_h3) u v

private lemma localFracMetricDim_eq_three_div_two_of_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdist : ∀ u v : Fin n, G.dist u v = smallDiamDist G u v)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (S : Finset (Fin n)) (hcard : S.card = 3)
    (hres : ∀ u v : Fin n, G.Adj u v →
      2 ≤ ∑ w : Fin n, if smallDiamDist G w u ≠ smallDiamDist G w v
        then (if w ∈ S then 1 else 0) else 0) :
    G.localFracMetricDim = 3 / 2 := by
  refine le_antisymm ?_ (three_div_two_le_localFracMetricDim_of_triangle hab hbc hca)
  have hub := localFracMetricDim_le_of_natWeights hconn (smallDiamDist G) 2 (by decide)
    (fun w ↦ if w ∈ S then 1 else 0) (fun x ↦ by split_ifs <;> omega)
    (fun w _ u ↦ hdist w u) hres
  have hsum : (∑ x : Fin n, if x ∈ S then 1 else 0) = 3 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one, hcard]
  rw [hsum] at hub; simpa using hub

private lemma localFracMetricDim_eq_five_div_three_of_witness {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdist : ∀ u v : Fin 6, G.dist u v = smallDiamDist G u v)
    (S : Finset (Fin 6)) (hcard : S.card = 5)
    (hres : ∀ u v : Fin 6, G.Adj u v →
      3 ≤ ∑ w : Fin 6, if smallDiamDist G w u ≠ smallDiamDist G w v
        then (if w ∈ S then 1 else 0) else 0)
    (E : Fin 5 → Fin 6 × Fin 6) (hedges : ∀ k : Fin 5, G.Adj (E k).1 (E k).2)
    (hpack : ∀ w : Fin 6,
      (Finset.univ.filter fun k : Fin 5 ↦
        smallDiamDist G (E k).1 w ≠ smallDiamDist G (E k).2 w).card ≤ 3) :
    G.localFracMetricDim = 5 / 3 := by
  refine le_antisymm ?_ ?_
  · have hub := localFracMetricDim_le_of_natWeights hconn (smallDiamDist G) 3 (by decide)
      (fun w ↦ if w ∈ S then 1 else 0) (fun x ↦ by split_ifs <;> omega)
      (fun w _ u ↦ hdist w u) hres
    have hsum : (∑ x : Fin 6, if x ∈ S then 1 else 0) = 5 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_one, hcard]
    rw [hsum] at hub; simpa using hub
  · rw [← (by norm_num : (∑ _k ∈ (Finset.univ : Finset (Fin 5)), (1 / 3 : ℝ)) = 5 / 3)]
    refine localFracMetricDim_ge_of_edge_weights Finset.univ
      (fun k ↦ (E k).1) (fun k ↦ (E k).2) (fun _ ↦ 1 / 3)
      (fun k _ ↦ ⟨by norm_num, hedges k⟩) fun w ↦ ?_
    have heq : (Finset.univ.filter fun k : Fin 5 ↦
          w ∈ G.localResolvingFinset s((E k).1, (E k).2)) =
        Finset.univ.filter fun k : Fin 5 ↦
          smallDiamDist G (E k).1 w ≠ smallDiamDist G (E k).2 w := by
      ext k; simp [mem_localResolvingFinset_iff_dist hconn, hdist]
    rw [Finset.sum_filter, ← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun k : Fin 5 ↦
        smallDiamDist G (E k).1 w ≠ smallDiamDist G (E k).2 w).card : ℝ) ≤ 3 :=
      Nat.cast_le.mpr (hpack w)
    linarith

/-- Exact local fractional metric dimension `3 / 2` for both quadrilateral planar chorded cycles
`quadChordedCycle 0` and `quadChordedCycle 1`. -/
theorem localFracMetricDim_quadChordedCycle (i : Fin 2) :
    (quadChordedCycle i).localFracMetricDim = 3 / 2 := by
  fin_cases i
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_quadChordedCycle 0)
      (quadChordedCycle_dist 0) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {0, 1, 2} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_quadChordedCycle 1)
      (quadChordedCycle_dist 1) (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      {1, 2, 3} (by decide) (by decide)

/-- Exact local fractional metric dimension `3 / 2` for all six pentagonal planar chorded cycles
`pentChordedCycle 0` through `pentChordedCycle 5`. -/
theorem localFracMetricDim_pentChordedCycle (i : Fin 6) :
    (pentChordedCycle i).localFracMetricDim = 3 / 2 := by
  fin_cases i
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 0)
      (pentChordedCycle_dist 0) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {0, 1, 2} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 1)
      (pentChordedCycle_dist 1) (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
      {0, 1, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 2)
      (pentChordedCycle_dist 2) (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      {1, 2, 3} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 3)
      (pentChordedCycle_dist 3) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {0, 2, 3} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 4)
      (pentChordedCycle_dist 4) (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
      {0, 1, 3} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_pentChordedCycle 5)
      (pentChordedCycle_dist 5) (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      {1, 3, 4} (by decide) (by decide)

/-- Exact local fractional metric dimension `1` for the bipartite hexagonal chorded cycle
`hexChordedCycle1`. -/
theorem localFracMetricDim_hexChordedCycle1 :
    hexChordedCycle1.localFracMetricDim = 1 := by
  rw [← hexChordedCycle_zero,
    (connected_hexChordedCycle 0).localFracMetricDim_eq_one_iff_isBipartite (by decide)]
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩

/-- Exact local fractional metric dimension `1` for the bipartite hexagonal chorded cycle
`hexChordedCycle2`. -/
theorem localFracMetricDim_hexChordedCycle2 :
    hexChordedCycle2.localFracMetricDim = 1 := by
  rw [← hexChordedCycle_one,
    (connected_hexChordedCycle 1).localFracMetricDim_eq_one_iff_isBipartite (by decide)]
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩

/-- Exact local fractional metric dimension `3 / 2` for the hexagonal planar chorded cycles
`hexChordedCycle i` with `2 ≤ i.val ≤ 11`. -/
theorem localFracMetricDim_hexChordedCycle_three_to_twelve {i : Fin 17}
    (hlo : 2 ≤ i.val) (hhi : i.val ≤ 11) :
    (hexChordedCycle i).localFracMetricDim = 3 / 2 := by
  fin_cases i <;> simp at hlo hhi
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 2)
      (hexChordedCycle_dist 2) (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide)
      {0, 2, 3} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 3)
      (hexChordedCycle_dist 3) (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide)
      {0, 1, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 4)
      (hexChordedCycle_dist 4) (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide)
      {0, 2, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 5)
      (hexChordedCycle_dist 5) (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide)
      {0, 1, 3} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 6)
      (hexChordedCycle_dist 6) (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide)
      {0, 1, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 7)
      (hexChordedCycle_dist 7) (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide)
      {0, 2, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 8)
      (hexChordedCycle_dist 8) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {1, 3, 5} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 9)
      (hexChordedCycle_dist 9) (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide)
      {0, 1, 4} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 10)
      (hexChordedCycle_dist 10) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {0, 1, 2} (by decide) (by decide)
  · exact localFracMetricDim_eq_three_div_two_of_witness (connected_hexChordedCycle 11)
      (hexChordedCycle_dist 11) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      {0, 2, 4} (by decide) (by decide)

/-- Exact local fractional metric dimension `5 / 3` for the hexagonal planar chorded cycles
`hexChordedCycle i` with `12 ≤ i.val`. -/
theorem localFracMetricDim_hexChordedCycle_thirteen_to_seventeen {i : Fin 17} (hlo : 12 ≤ i.val) :
    (hexChordedCycle i).localFracMetricDim = 5 / 3 := by
  fin_cases i <;> simp at hlo
  · exact localFracMetricDim_eq_five_div_three_of_witness (connected_hexChordedCycle 12)
      (hexChordedCycle_dist 12) {0, 1, 2, 3, 5} (by decide) (by decide)
      ![(0, 2), (0, 3), (1, 2), (3, 5), (4, 5)] (by decide) (by decide)
  · exact localFracMetricDim_eq_five_div_three_of_witness (connected_hexChordedCycle 13)
      (hexChordedCycle_dist 13) {0, 1, 2, 3, 5} (by decide) (by decide)
      ![(0, 1), (0, 2), (2, 5), (3, 4), (3, 5)] (by decide) (by decide)
  · exact localFracMetricDim_eq_five_div_three_of_witness (connected_hexChordedCycle 14)
      (hexChordedCycle_dist 14) {0, 1, 2, 4, 5} (by decide) (by decide)
      ![(0, 1), (1, 5), (2, 4), (2, 5), (3, 4)] (by decide) (by decide)
  · exact localFracMetricDim_eq_five_div_three_of_witness (connected_hexChordedCycle 15)
      (hexChordedCycle_dist 15) {1, 2, 3, 4, 5} (by decide) (by decide)
      ![(0, 2), (0, 3), (0, 4), (1, 2), (4, 5)] (by decide) (by decide)
  · exact localFracMetricDim_eq_five_div_three_of_witness (connected_hexChordedCycle 16)
      (hexChordedCycle_dist 16) {0, 2, 3, 4, 5} (by decide) (by decide)
      ![(0, 5), (1, 3), (1, 4), (1, 5), (2, 3)] (by decide) (by decide)

/-- Unified local fractional metric dimension formula across all $17$ hexagonal planar chorded
cycles `hexChordedCycle i`. -/
theorem localFracMetricDim_hexChordedCycle (i : Fin 17) :
    (hexChordedCycle i).localFracMetricDim =
      if i.val ≤ 1 then 1 else if i.val ≤ 11 then 3 / 2 else 5 / 3 := by
  by_cases h1 : i.val ≤ 1
  · simp only [h1, ↓reduceIte]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
    · rw [show i = 0 from Fin.ext hi, hexChordedCycle_zero]
      exact localFracMetricDim_hexChordedCycle1
    · rw [show i = 1 from Fin.ext hi, hexChordedCycle_one]
      exact localFracMetricDim_hexChordedCycle2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.val ≤ 11
    · simp only [h2, ↓reduceIte]
      exact localFracMetricDim_hexChordedCycle_three_to_twelve (by omega) h2
    · simp only [h2, ↓reduceIte]
      exact localFracMetricDim_hexChordedCycle_thirteen_to_seventeen (by omega)

end SmallChordedCycles

/-! ### 2. Worked Example on $H_5$ -/

section ExampleH5

private lemma localResolvingFinset_hexChordedCycle5_eq (u v : Fin 6) :
    hexChordedCycle5.localResolvingFinset s(u, v) =
      Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) u w ≠ smallDiamDist (hexChordedCycle 4) v w := by
  ext w
  rw [← hexChordedCycle_four, mem_localResolvingFinset_iff_dist (connected_hexChordedCycle 4),
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hexChordedCycle_dist 4]

/-- Resolving neighborhood of edge `{0, 1}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_zero_one :
    hexChordedCycle5.localResolvingFinset s(0, 1) = Finset.univ := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 0 w ≠ smallDiamDist (hexChordedCycle 4) 1 w) ↔
      w ∈ (Finset.univ : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of edge `{1, 2}` in `hexChordedCycle5` (omitting vertex `4`, since
`d(1, 4) = 2 = d(2, 4)`). -/
theorem localResolvingFinset_hexChordedCycle5_one_two :
    hexChordedCycle5.localResolvingFinset s(1, 2) = {0, 1, 2, 3, 5} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 1 w ≠ smallDiamDist (hexChordedCycle 4) 2 w) ↔
      w ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by decide
  exact h w

/-- Vertex `4` witnesses that `hexChordedCycle5.localResolvingFinset s(1, 2) ≠ Finset.univ`. -/
theorem localResolvingFinset_hexChordedCycle5_one_two_ne_univ :
    hexChordedCycle5.localResolvingFinset s(1, 2) ≠ Finset.univ := by
  intro h
  have hmem : (4 : Fin 6) ∈ hexChordedCycle5.localResolvingFinset s(1, 2) := by
    rw [h]; exact Finset.mem_univ 4
  simp [localResolvingFinset_hexChordedCycle5_one_two] at hmem

/-- Resolving neighborhood of edge `{2, 3}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_two_three :
    hexChordedCycle5.localResolvingFinset s(2, 3) = Finset.univ := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 2 w ≠ smallDiamDist (hexChordedCycle 4) 3 w) ↔
      w ∈ (Finset.univ : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of chord `{0, 3}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_zero_three :
    hexChordedCycle5.localResolvingFinset s(0, 3) = {0, 1, 2, 3, 5} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 0 w ≠ smallDiamDist (hexChordedCycle 4) 3 w) ↔
      w ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of edge `{0, 5}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_zero_five :
    hexChordedCycle5.localResolvingFinset s(0, 5) = {0, 1, 2, 3, 5} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 0 w ≠ smallDiamDist (hexChordedCycle 4) 5 w) ↔
      w ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of edge `{3, 4}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_three_four :
    hexChordedCycle5.localResolvingFinset s(3, 4) = {2, 3, 4, 5} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 3 w ≠ smallDiamDist (hexChordedCycle 4) 4 w) ↔
      w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of edge `{4, 5}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_four_five :
    hexChordedCycle5.localResolvingFinset s(4, 5) = {2, 3, 4, 5} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 4 w ≠ smallDiamDist (hexChordedCycle 4) 5 w) ↔
      w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by decide
  exact h w

/-- Resolving neighborhood of chord `{0, 4}` in `hexChordedCycle5`. -/
theorem localResolvingFinset_hexChordedCycle5_zero_four :
    hexChordedCycle5.localResolvingFinset s(0, 4) = {0, 1, 4} := by
  rw [localResolvingFinset_hexChordedCycle5_eq]; ext w
  have h : ∀ w : Fin 6,
      (w ∈ Finset.univ.filter fun w ↦
        smallDiamDist (hexChordedCycle 4) 0 w ≠ smallDiamDist (hexChordedCycle 4) 4 w) ↔
      w ∈ ({0, 1, 4} : Finset (Fin 6)) := by decide
  exact h w

/-- Optimal local resolving function on `hexChordedCycle5`, assigning `1 / 2` to `{0, 2, 4}` and
`0` otherwise. -/
noncomputable def exampleH5Fn : Fin 6 → ℝ :=
  fun i ↦ if i ∈ ({0, 2, 4} : Finset (Fin 6)) then 1 / 2 else 0

/-- Evaluative formula for `exampleH5Fn`. -/
lemma exampleH5Fn_def (i : Fin 6) :
    exampleH5Fn i = if i ∈ ({0, 2, 4} : Finset (Fin 6)) then 1 / 2 else 0 := by rfl

/-- Verification that `exampleH5Fn` is a local resolving function of `hexChordedCycle5`. -/
theorem isLocalResolvingFn_exampleH5 : hexChordedCycle5.IsLocalResolvingFun exampleH5Fn := by
  rw [← hexChordedCycle_four]
  have hϑ := isLocalResolvingFn_of_natWeights (connected_hexChordedCycle 4)
    (smallDiamDist (hexChordedCycle 4)) 2 (by decide)
    (fun i ↦ if i ∈ ({0, 2, 4} : Finset (Fin 6)) then 1 else 0)
    (fun i ↦ by split_ifs <;> omega) (fun w _ u ↦ hexChordedCycle_dist 4 w u) (by decide)
  convert hϑ using 1
  ext i; simp only [exampleH5Fn_def]; split_ifs <;> norm_num

/-- Exact local fractional metric dimension `3 / 2` of `hexChordedCycle5`. -/
theorem localFracMetricDim_hexChordedCycle5 :
    hexChordedCycle5.localFracMetricDim = 3 / 2 := by
  rw [← hexChordedCycle_four]
  exact localFracMetricDim_hexChordedCycle_three_to_twelve (i := 4) (by decide) (by decide)

end ExampleH5

end Papers.arxiv_2105_07808
