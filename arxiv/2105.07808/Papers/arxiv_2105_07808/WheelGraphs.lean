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
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.ChordedCyclesDim
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local Fractional Metric Dimension of Wheel Graphs

Formalizes the exact local fractional metric dimension of the wheel graph family $W_n$ for all
$n \ge 4$ (``), together with shortest-path distance formulas on
`SimpleGraph.wheelGraph k` and reusable `Fin k` cycle adjacency helpers, from Shahbaz Ali,
Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally
symmetric planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, in Lean with
standard Lean axioms.

## Main declarations

- **Cycle and `Fin k` arithmetic helpers**: `fin_natCast_ne_zero`,
  `cycleGraph_adj_iff_eq_sub_or_add`, `cycleGraph_adj_self_add_one`,
  `cycleGraph_adj_sub_one_self`, `rim_four_window_card`.
- **Wheel connectedness, distances, and dimension**: `connected_wheelGraph`,
  `wheelGraph_dist_none`, `wheelGraph_dist_some`, `localFracMetricDim_wheelGraph_succ`,
  `localFracMetricDim_wheelGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`):
- `` (`main.tex` lines 222--245): exact value of
  $\mathrm{ldim}_{\mathrm{f}}(W_n)$ for all $n \ge 4$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Cycle Adjacency and `Fin k` Offset Helpers -/

section CycleHelpers

/-- Non-zero `Fin m` cast from `0 < c < m`. -/
lemma fin_natCast_ne_zero {m c : ℕ} [NeZero m] (hc0 : 0 < c) (hcm : c < m) :
    (Fin.ofNat m c : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hcm] at hv
  omega

/-- Exact neighbor characterization in `SimpleGraph.cycleGraph k` for `2 ≤ k`. -/
lemma cycleGraph_adj_iff_eq_sub_or_add {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := Set.ext_iff.mp (SimpleGraph.cycleGraph_neighborSet (n := m) (v := i)) j
  simpa [SimpleGraph.mem_neighborSet] using h

/-- Every vertex `i` in `SimpleGraph.cycleGraph k` (`2 ≤ k`) is adjacent to `i + 1`. -/
lemma cycleGraph_adj_self_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i (i + 1) :=
  (cycleGraph_adj_iff_eq_sub_or_add hk i (i + 1)).mpr (Or.inr rfl)

/-- Every vertex `i - 1` in `SimpleGraph.cycleGraph k` (`2 ≤ k`) is adjacent to `i`. -/
lemma cycleGraph_adj_sub_one_self {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    (SimpleGraph.cycleGraph k).Adj (i - 1) i :=
  ((cycleGraph_adj_iff_eq_sub_or_add hk i (i - 1)).mpr (Or.inl rfl)).symm

private lemma fin_sub_add_one {k : ℕ} [NeZero k] (i : Fin k) : i - 1 + 1 = i :=
  sub_add_cancel i 1

private lemma fin_add_one_add_one {k : ℕ} [NeZero k] (i : Fin k) :
    i + 1 + 1 = i + 2 := by
  open Fin.CommRing in ring

private lemma fin_sub_one_ne_self {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i - 1 ≠ i := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 1 : Fin k) = 0 := by change (1 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

private lemma fin_sub_one_ne_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i - 1 ≠ i + 1 := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 2 : Fin k) = 0 := by change (2 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

private lemma fin_sub_one_ne_add_two {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    i - 1 ≠ i + 2 := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 3 : Fin k) = 0 := by change (3 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

private lemma fin_self_ne_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 1 : Fin k) = 0 := by change (1 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

private lemma fin_self_ne_add_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 2 := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 2 : Fin k) = 0 := by change (2 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

private lemma fin_add_one_ne_add_two {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    i + 1 ≠ i + 2 := by
  open Fin.CommRing in
  intro h
  have h1 : (Fin.ofNat k 1 : Fin k) = 0 := by change (1 : Fin k) = 0; linear_combination -h
  exact fin_natCast_ne_zero (by omega) (by omega) h1

/-- Cardinality of the four-vertex cycle window `{i - 1, i, i + 1, i + 2}` when `4 ≤ k`. -/
lemma rim_four_window_card {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    ({i - 1, i, i + 1, i + 2} : Finset (Fin k)).card = 4 := by
  have ha : i - 1 ∉ ({i, i + 1, i + 2} : Finset (Fin k)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact fin_sub_one_ne_self (by omega) i h
    · exact fin_sub_one_ne_add_one (by omega) i h
    · exact fin_sub_one_ne_add_two hk i h
  have hb : i ∉ ({i + 1, i + 2} : Finset (Fin k)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact fin_self_ne_add_one (by omega) i h
    · exact fin_self_ne_add_two (by omega) i h
  have hc : i + 1 ≠ i + 2 := fin_add_one_ne_add_two (by omega) i
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_pair hc]

end CycleHelpers

/-! ### 2. Local Fractional Metric Dimension of Wheel Graphs -/

section WheelGraphs

/-- Every wheel graph `SimpleGraph.wheelGraph k` is connected. -/
theorem connected_wheelGraph (k : ℕ) : (SimpleGraph.wheelGraph k).Connected := by
  refine connected_of_bellman (G := SimpleGraph.wheelGraph k) none
    (f := fun y ↦ match y with | none => 0 | some _ => 1) ?_
  rintro (_ | w) hw
  · exact (hw rfl).elim
  · exact ⟨none, SimpleGraph.wheelGraph_adj_none_some k w, rfl⟩

/-- Exact shortest-path distance from the hub `none` in `SimpleGraph.wheelGraph k`. -/
theorem wheelGraph_dist_none (k : ℕ) (x : Option (Fin k)) :
    (SimpleGraph.wheelGraph k).dist none x = match x with | none => 0 | some _ => 1 := by
  refine dist_eq_of_bellman (G := SimpleGraph.wheelGraph k) (u := none)
    (f := fun y ↦ match y with | none => 0 | some _ => 1) rfl ?_ ?_ x
  · rintro (_ | a) (_ | b) hadj
    · exact (SimpleGraph.wheelGraph_adj_none_none k hadj).elim
    · simp
    · simp
    · simp
  · rintro (_ | w) hw
    · exact (hw rfl).elim
    · exact ⟨none, SimpleGraph.wheelGraph_adj_none_some k w, rfl⟩

/-- Exact shortest-path distance from any rim vertex `some i` in `SimpleGraph.wheelGraph k`. -/
theorem wheelGraph_dist_some (k : ℕ) (i : Fin k) (x : Option (Fin k)) :
    (SimpleGraph.wheelGraph k).dist (some i) x =
      match x with
      | none => 1
      | some j => if j = i then 0 else if (SimpleGraph.cycleGraph k).Adj i j then 1 else 2 := by
  let f : Option (Fin k) → ℕ := fun y ↦ match y with
    | none => 1
    | some j => if j = i then 0 else if (SimpleGraph.cycleGraph k).Adj i j then 1 else 2
  refine dist_eq_of_bellman (G := SimpleGraph.wheelGraph k) (u := some i) (f := f)
    (by simp [f]) ?_ ?_ x
  · rintro (_ | a) (_ | b) hadj <;> dsimp [f]
    · exact (SimpleGraph.wheelGraph_adj_none_none k hadj).elim
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [SimpleGraph.wheelGraph_adj_some_some] at hadj
      by_cases hbi : b = i
      · simp [hbi]
      · by_cases hai : a = i
        · subst hai; simp [hbi, hadj]
        · split_ifs <;> omega
  · rintro (_ | w) hw
    · exact ⟨some i, SimpleGraph.wheelGraph_adj_some_none k i, by simp [f]⟩
    · have hwi : w ≠ i := fun h ↦ hw (congrArg some h)
      by_cases hadj : (SimpleGraph.cycleGraph k).Adj i w
      · exact ⟨some i, (SimpleGraph.wheelGraph_adj_some_some k i w).mpr hadj,
          by simp [f, hwi, hadj]⟩
      · exact ⟨none, SimpleGraph.wheelGraph_adj_none_some k w, by simp [f, hwi, hadj]⟩

private def wheelDistFormula (k : ℕ) (u w : Option (Fin k)) : ℕ :=
  match u with
  | none => match w with | none => 0 | some _ => 1
  | some i => match w with
    | none => 1
    | some j => if j = i then 0 else if (SimpleGraph.cycleGraph k).Adj i j then 1 else 2

private lemma wheelGraph_dist_eq_formula (k : ℕ) (u w : Option (Fin k)) :
    (SimpleGraph.wheelGraph k).dist u w = wheelDistFormula k u w := by
  cases u with
  | none => exact wheelGraph_dist_none k w
  | some i => exact wheelGraph_dist_some k i w

private lemma wheelGraph_rim_edge_mem_iff {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i r : Fin k) :
    some r ∈ (SimpleGraph.wheelGraph k).localResolvingFinset s(some i, some (i + 1)) ↔
      r ∈ ({i - 1, i, i + 1, i + 2} : Finset (Fin k)) := by
  have hk2 : 2 ≤ k := by omega
  rw [mem_localResolvingFinset_iff_dist (connected_wheelGraph k), wheelGraph_dist_some,
    wheelGraph_dist_some]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hadj_i : ∀ x, (SimpleGraph.cycleGraph k).Adj i x ↔ x = i - 1 ∨ x = i + 1 :=
    cycleGraph_adj_iff_eq_sub_or_add hk2 i
  have hadj_i1 : ∀ x, (SimpleGraph.cycleGraph k).Adj (i + 1) x ↔ x = i ∨ x = i + 2 := fun x ↦ by
    rw [cycleGraph_adj_iff_eq_sub_or_add hk2 (i + 1) x, add_sub_cancel_right,
      fin_add_one_add_one]
  rcases eq_or_ne r i with hri_eq | hri
  · subst hri_eq
    have hne : r ≠ r + 1 := fin_self_ne_add_one hk2 r
    simp [hne, (hadj_i1 r).mpr (Or.inl rfl)]
  · rcases eq_or_ne r (i + 1) with rfl | hri1
    · simp [hri, (hadj_i (i + 1)).mpr (Or.inr rfl)]
    · rcases eq_or_ne r (i - 1) with rfl | hrim1
      · have hno : ¬ (SimpleGraph.cycleGraph k).Adj (i + 1) (i - 1) := by
          rw [hadj_i1]; rintro (h | h)
          · exact (fin_sub_one_ne_self hk2 i) h
          · exact (fin_sub_one_ne_add_two hk i) h
        simp [hri, hri1, (hadj_i (i - 1)).mpr (Or.inl rfl), hno]
      · rcases eq_or_ne r (i + 2) with rfl | hri2
        · have hno : ¬ (SimpleGraph.cycleGraph k).Adj i (i + 2) := by
            rw [hadj_i]; rintro (h | h)
            · exact (fin_sub_one_ne_add_two hk i) h.symm
            · exact (fin_add_one_ne_add_two hk2 i) h.symm
          simp [hri, hri1, hno, (hadj_i1 (i + 2)).mpr (Or.inr rfl)]
        · have hno1 : ¬ (SimpleGraph.cycleGraph k).Adj i r := by
            rw [hadj_i]; exact not_or.mpr ⟨hrim1, hri1⟩
          have hno2 : ¬ (SimpleGraph.cycleGraph k).Adj (i + 1) r := by
            rw [hadj_i1]; exact not_or.mpr ⟨hri, hri2⟩
          simp [hri, hri1, hrim1, hri2, hno1, hno2]

private lemma wheelGraph_spoke_mem_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i r : Fin k) :
    some r ∈ (SimpleGraph.wheelGraph k).localResolvingFinset s(none, some i) ↔
      r ∈ Finset.univ \ ({i - 1, i + 1} : Finset (Fin k)) := by
  rw [mem_localResolvingFinset_iff_dist (connected_wheelGraph k), wheelGraph_dist_none,
    wheelGraph_dist_some, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, ne_eq, cycleGraph_adj_iff_eq_sub_or_add hk i r]
  by_cases hri : r = i
  · subst hri
    simp [(fin_sub_one_ne_self hk r).symm, fin_self_ne_add_one hk r]
  · by_cases hnbr : r = i - 1 ∨ r = i + 1 <;> simp [hri, hnbr]

private lemma wheelGraph_isLocalResolving_ge_six {k : ℕ} [NeZero k] (hk : 6 ≤ k) :
    (SimpleGraph.wheelGraph k).IsLocalResolvingFun
      (fun x : Option (Fin k) ↦ match x with | none => 0 | some _ => 1 / 4) := by
  let ϑ : Option (Fin k) → ℝ := fun x ↦ match x with | none => 0 | some _ => 1 / 4
  have hk2 : 2 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  refine (SimpleGraph.isLocalResolvingFun_iff _ _).mpr
    ⟨fun x ↦ by cases x <;> dsimp [ϑ] <;> norm_num, fun u v hadj ↦ ?_⟩
  have sum_some_subset : ∀ T : Finset (Fin k), 4 ≤ T.card →
      (∀ r ∈ T, some r ∈ (SimpleGraph.wheelGraph k).localResolvingFinset s(u, v)) →
      1 ≤ ∑ x ∈ (SimpleGraph.wheelGraph k).localResolvingFinset s(u, v), ϑ x :=
    fun T hT hsub ↦ by
    have him : T.image some ⊆ (SimpleGraph.wheelGraph k).localResolvingFinset s(u, v) := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; exact hsub r hr
    have hle : ∑ x ∈ T.image some, ϑ x ≤
        ∑ x ∈ (SimpleGraph.wheelGraph k).localResolvingFinset s(u, v), ϑ x :=
      Finset.sum_le_sum_of_subset_of_nonneg him fun x _ _ ↦ by
        cases x <;> dsimp [ϑ] <;> norm_num
    have hsum_im : ∑ x ∈ T.image some, ϑ x = (T.card : ℝ) * (1 / 4) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp [ϑ]
    have hTc : (4 : ℝ) ≤ (T.card : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  rcases u with _ | i <;> rcases v with _ | j
  · exact (SimpleGraph.wheelGraph_adj_none_none k hadj).elim
  · refine sum_some_subset (Finset.univ \ {j - 1, j + 1}) ?_ fun r hr ↦
      (wheelGraph_spoke_mem_iff hk2 j r).mpr hr
    have hle2 : ({j - 1, j + 1} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    have hs : (Finset.univ \ ({j - 1, j + 1} : Finset (Fin k))).card =
        k - ({j - 1, j + 1} : Finset (Fin k)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · refine sum_some_subset (Finset.univ \ {i - 1, i + 1}) ?_ fun r hr ↦ by
      rw [localResolvingFinset_comm]; exact (wheelGraph_spoke_mem_iff hk2 i r).mpr hr
    have hle2 : ({i - 1, i + 1} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    have hs : (Finset.univ \ ({i - 1, i + 1} : Finset (Fin k))).card =
        k - ({i - 1, i + 1} : Finset (Fin k)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [SimpleGraph.wheelGraph_adj_some_some, cycleGraph_adj_iff_eq_sub_or_add hk2] at hadj
    rcases hadj with rfl | rfl
    · refine sum_some_subset {i - 1 - 1, i - 1, i - 1 + 1, i - 1 + 2}
        (rim_four_window_card hk4 (i - 1)).ge fun r hr ↦ ?_
      rw [localResolvingFinset_comm]
      simpa only [fin_sub_add_one] using (wheelGraph_rim_edge_mem_iff hk4 (i - 1) r).mpr hr
    · exact sum_some_subset {i - 1, i, i + 1, i + 2} (rim_four_window_card hk4 i).ge
        fun r hr ↦ (wheelGraph_rim_edge_mem_iff hk4 i r).mpr hr

/-- Exact local fractional metric dimension of `SimpleGraph.wheelGraph k` for `3 ≤ k`. -/
theorem localFracMetricDim_wheelGraph_succ {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.wheelGraph k).localFracMetricDim =
      if k = 3 then 2 else if k = 4 ∨ k = 5 then 3 / 2 else (k : ℝ) / 4 := by
  by_cases hk3 : k = 3
  · subst hk3; simp only [↓reduceIte]
    have htwin : ∀ u : Option (Fin 3), ∃ v : Option (Fin 3),
        SimpleGraph.IsTrueTwin (SimpleGraph.wheelGraph 3) u v := fun u ↦ by
      have htop := SimpleGraph.wheelGraph_three_eq_top
      have hpick : ∃ v : Option (Fin 3), v ≠ u := by
        cases u with
        | none => exact ⟨some 0, by decide⟩
        | some i => exact ⟨none, by simp⟩
      obtain ⟨v, hvu⟩ := hpick
      refine ⟨v, SimpleGraph.isTrueTwin_iff.mpr ⟨?_, fun w hwu hwv ↦ ?_⟩⟩
      · rw [htop]; exact hvu.symm
      · rw [htop]; simp [hwu.symm, hwv.symm]
    have h := (localFracMetricDim_eq_half_card_iff_forall_isTrueTwin
      (SimpleGraph.wheelGraph 3)).mpr htwin
    rw [Fintype.card_option, Fintype.card_fin] at h
    linarith
  · simp only [hk3, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ k)
    have htri : (3 : ℝ) / 2 ≤ (SimpleGraph.wheelGraph (m + 4)).localFracMetricDim :=
      three_div_two_le_localFracMetricDim_of_triangle
        (a := none) (b := some (0 : Fin (m + 4))) (c := some (1 : Fin (m + 4)))
        (SimpleGraph.wheelGraph_adj_none_some (m + 4) _)
        ((SimpleGraph.wheelGraph_adj_some_some (m + 4) _ _).mpr
          (by simpa using cycleGraph_adj_self_add_one (k := m + 4) (by omega) 0))
        (SimpleGraph.wheelGraph_adj_some_none (m + 4) _)
    by_cases hm1 : m = 0 ∨ m = 1
    · have hk45 : m + 4 = 4 ∨ m + 4 = 5 := by omega
      simp only [hk45, ↓reduceIte]
      refine le_antisymm ?_ htri
      rcases hm1 with rfl | rfl
      · have hub := localFracMetricDim_le_of_natWeights (connected_wheelGraph 4)
          (wheelDistFormula 4) 2 (by decide)
          (fun x ↦ if x = none ∨ x = some 0 ∨ x = some 1 then 1 else 0)
          (fun x ↦ by split_ifs <;> omega) (fun w _ u ↦ wheelGraph_dist_eq_formula 4 w u)
          (by decide)
        have hsum : (∑ x : Option (Fin 4),
            if x = none ∨ x = some 0 ∨ x = some 1 then 1 else 0) = 3 := by decide
        rw [hsum] at hub; simpa using hub
      · have hub := localFracMetricDim_le_of_natWeights (connected_wheelGraph 5)
          (wheelDistFormula 5) 4 (by decide)
          (fun _ ↦ 1) (fun _ ↦ by omega) (fun w _ u ↦ wheelGraph_dist_eq_formula 5 w u)
          (by decide)
        have hsum : (∑ _x : Option (Fin 5), 1) = 6 := by decide
        rw [hsum] at hub; norm_num at hub ⊢; exact hub
    · have hk45 : ¬ (m + 4 = 4 ∨ m + 4 = 5) := by omega
      simp only [hk45, ↓reduceIte]
      have hk6 : 6 ≤ m + 4 := by omega
      have hk4 : 4 ≤ m + 4 := by omega
      have hk2 : 2 ≤ m + 4 := by omega
      refine le_antisymm ?_ ?_
      · have hub := (SimpleGraph.wheelGraph (m + 4)).localFracMetricDim_le_of_isLocalResolvingFun
          (wheelGraph_isLocalResolving_ge_six hk6)
        rw [Fintype.sum_option] at hub
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          zero_add] at hub
        simpa [div_eq_mul_inv] using hub
      · rw [← (by simp [div_eq_mul_inv] :
          (∑ _i ∈ (Finset.univ : Finset (Fin (m + 4))), (1 / 4 : ℝ)) =
            ((m + 4 : ℕ) : ℝ) / 4)]
        refine localFracMetricDim_ge_of_edge_weights Finset.univ
          (fun i ↦ some i) (fun i ↦ some (i + 1)) (fun _ ↦ 1 / 4)
          (fun i _ ↦ ⟨by norm_num, (SimpleGraph.wheelGraph_adj_some_some (m + 4) i (i + 1)).mpr
            (cycleGraph_adj_self_add_one hk2 i)⟩)
          fun w ↦ ?_
        cases w with
        | none =>
          have hfilt : (Finset.univ.filter fun i : Fin (m + 4) ↦
              none ∈ (SimpleGraph.wheelGraph (m + 4)).localResolvingFinset
                s(some i, some (i + 1))) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _
            simp [mem_localResolvingFinset_iff_dist (connected_wheelGraph (m + 4)),
              wheelGraph_dist_some]
          rw [Finset.sum_filter, ← Finset.sum_filter, hfilt, Finset.sum_empty]
          norm_num
        | some j =>
          have hsub : (Finset.univ.filter fun i : Fin (m + 4) ↦
              some j ∈ (SimpleGraph.wheelGraph (m + 4)).localResolvingFinset
                s(some i, some (i + 1))) ⊆
              ({j - 2, j - 1, j, j + 1} : Finset (Fin (m + 4))) := by
            intro i hi
            have hm := (wheelGraph_rim_edge_mem_iff hk4 i j).mp (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h | h | h
            · exact Or.inr (Or.inr (Or.inr (eq_add_of_sub_eq h.symm)))
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inl (eq_sub_of_add_eq h.symm))
            · exact Or.inl (eq_sub_of_add_eq h.symm)
          have hcard : ((Finset.univ.filter fun i : Fin (m + 4) ↦
              some j ∈ (SimpleGraph.wheelGraph (m + 4)).localResolvingFinset
                s(some i, some (i + 1))).card : ℝ) ≤ 4 := by
            refine Nat.cast_le.mpr ((Finset.card_le_card hsub).trans ?_)
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
          rw [Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          linarith

/-- Exact local fractional metric dimension of the wheel graph `SimpleGraph.wheelGraph (n - 1)` of
order `n ≥ 4`. -/
theorem localFracMetricDim_wheelGraph {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.wheelGraph (n - 1)).localFracMetricDim =
      if n = 4 then 2 else if n = 5 ∨ n = 6 then 3 / 2 else ((n : ℝ) - 1) / 4 := by
  have hk : 3 ≤ n - 1 := by omega
  rw [localFracMetricDim_wheelGraph_succ hk]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  by_cases hn4 : n = 4
  · subst hn4; simp
  · by_cases hn56 : n = 5 ∨ n = 6
    · rcases hn56 with rfl | rfl <;> simp
    · have h1 : n - 1 ≠ 3 := by omega
      simp [hn4, hn56, h1]

end WheelGraphs

end Papers.arxiv_2105_07808
