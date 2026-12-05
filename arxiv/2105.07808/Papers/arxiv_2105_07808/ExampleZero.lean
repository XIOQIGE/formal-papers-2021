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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 24-Vertex Planar Benchmark Graph (``)

Formalizes `` (``) from Section 2 of Shahbaz Ali, Raúl M.
Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally symmetric
planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, on `Fin 24` in Lean with
standard Lean axioms.

## Main declarations

* `exampleZeroRot`, `exampleZeroBaseEdges`, `exampleZeroAdjBool`, `exampleZeroGraph`.
* `connected_exampleZeroGraph`.
* `nonResolvingFinset_exampleZeroGraph_zero_six`,
  `nonResolvingFinset_exampleZeroGraph_six_twelve`,
  `nonResolvingFinset_exampleZeroGraph_twelve_seventeen`,
  `nonResolvingFinset_exampleZeroGraph_twelve_twentyThree`.
* `minLocalResolvingCard_exampleZeroGraph`,
  `localFracMetricDim_exampleZeroGraph_le_twelve_div_seven`,
  `localFracMetricDim_exampleZeroGraph`.

## Source correspondence

* ``, `` (`main.tex` lines 131--144): 24-vertex $6$-fold
  rotationally symmetric planar graph $G$ (`exampleZeroGraph`) with $\ell(G) = 14$, upper bound
  $\mathrm{ldim}_{\mathrm{f}}(G) \le \frac{12}{7}$, and exact value
  $\mathrm{ldim}_{\mathrm{f}}(G) = \frac{3}{2}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

section ExampleZero

/-- Rotational shift of `Fin 24` by `s` steps within each 6-vertex ring. -/
def exampleZeroRot (s : ℕ) (u : Fin 24) : Fin 24 :=
  ⟨6 * (u.1 / 6) + (u.1 % 6 + s) % 6, by omega⟩

/-- The six base edge representatives generating `exampleZeroGraph`. -/
def exampleZeroBaseEdges : List (Fin 24 × Fin 24) :=
  [(0, 6), (6, 12), (12, 17), (12, 23), (0, 7), (12, 18)]

private lemma exampleZeroRot_add (s t : ℕ) (u : Fin 24) :
    exampleZeroRot t (exampleZeroRot s u) = exampleZeroRot (s + t) u := by
  apply Fin.ext; dsimp [exampleZeroRot]
  have h1 : (6 * (u.1 / 6) + (u.1 % 6 + s) % 6) / 6 = u.1 / 6 := by omega
  have h2 : (6 * (u.1 / 6) + (u.1 % 6 + s) % 6) % 6 = (u.1 % 6 + s) % 6 := by omega
  rw [h1, h2]; congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma exampleZeroRot_six (u : Fin 24) : exampleZeroRot 6 u = u := by
  apply Fin.ext; dsimp [exampleZeroRot]; omega

/-- Boolean adjacency test for `exampleZeroGraph`. -/
def exampleZeroAdjBool (u v : Fin 24) : Bool :=
  exampleZeroBaseEdges.any fun e ↦ (List.finRange 6).any fun s ↦
    (u == exampleZeroRot s.1 e.1 && v == exampleZeroRot s.1 e.2) ||
    (u == exampleZeroRot s.1 e.2 && v == exampleZeroRot s.1 e.1)

private lemma exampleZeroAdjBool_symm (u v : Fin 24) :
    exampleZeroAdjBool u v = exampleZeroAdjBool v u := by
  dsimp [exampleZeroAdjBool]; congr 1; funext e; congr 1; funext s
  cases (u == exampleZeroRot s.1 e.1) <;> cases (v == exampleZeroRot s.1 e.2) <;>
    cases (u == exampleZeroRot s.1 e.2) <;> cases (v == exampleZeroRot s.1 e.1) <;> rfl

private lemma exampleZeroAdjBool_irrefl (u : Fin 24) : exampleZeroAdjBool u u = false := by
  have h : ∀ x : Fin 24, exampleZeroAdjBool x x = false := by decide
  exact h u

/-- The 24-vertex 6-fold rotationally symmetric planar graph on `Fin 24` (`0..23` corresponding
to $v_1, \dots, v_{24}$) with base edges `(0, 6), (6, 12), (12, 17), (12, 23), (0, 7), (12, 18)`
and their 6 rotational shifts. -/
def exampleZeroGraph : SimpleGraph (Fin 24) where
  Adj u v := exampleZeroAdjBool u v = true
  symm := ⟨fun _ _ h ↦ by rwa [exampleZeroAdjBool_symm] at h⟩
  loopless := ⟨fun u h ↦ by rw [exampleZeroAdjBool_irrefl] at h; cases h⟩

/-- Decidability of adjacency in `exampleZeroGraph`. -/
instance instDecidableRelExampleZeroGraphAdj : DecidableRel exampleZeroGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exampleZeroAdjBool u v = true))

private lemma exampleZeroGraph_adj_iff (u v : Fin 24) :
    exampleZeroGraph.Adj u v ↔ ∃ e ∈ exampleZeroBaseEdges, ∃ s : Fin 6,
      (u = exampleZeroRot s.1 e.1 ∧ v = exampleZeroRot s.1 e.2) ∨
      (u = exampleZeroRot s.1 e.2 ∧ v = exampleZeroRot s.1 e.1) := by
  change exampleZeroAdjBool u v = true ↔ _; simp [exampleZeroAdjBool]

private lemma exampleZeroRot_adj {x y : Fin 24} (r : ℕ) (hadj : exampleZeroGraph.Adj x y) :
    exampleZeroGraph.Adj (exampleZeroRot r x) (exampleZeroRot r y) := by
  rw [exampleZeroGraph_adj_iff] at hadj ⊢
  obtain ⟨e, he, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
  · refine ⟨e, he, ⟨(s.1 + r) % 6, Nat.mod_lt _ (by decide)⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
    · rw [exampleZeroRot_add]; apply Fin.ext; dsimp [exampleZeroRot]; omega
  · refine ⟨e, he, ⟨(s.1 + r) % 6, Nat.mod_lt _ (by decide)⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
    · rw [exampleZeroRot_add]; apply Fin.ext; dsimp [exampleZeroRot]; omega

private def exampleZeroRotIso (t : Fin 6) : exampleZeroGraph ≃g exampleZeroGraph where
  toFun := exampleZeroRot t.1
  invFun := exampleZeroRot (6 - t.1)
  left_inv u := by rw [exampleZeroRot_add, show t.1 + (6 - t.1) = 6 by omega, exampleZeroRot_six]
  right_inv u := by rw [exampleZeroRot_add, show 6 - t.1 + t.1 = 6 by omega, exampleZeroRot_six]
  map_rel_iff' {a b} := ⟨fun h ↦ by
      have h' := exampleZeroRot_adj (6 - t.1) (x := exampleZeroRot t.1 a)
        (y := exampleZeroRot t.1 b) h
      rwa [exampleZeroRot_add, exampleZeroRot_add, show t.1 + (6 - t.1) = 6 by omega,
        exampleZeroRot_six, exampleZeroRot_six] at h',
    exampleZeroRot_adj t.1⟩

private def exampleZeroBaseDist (r : Fin 4) (v : Fin 24) : ℕ :=
  match r with
  | 0 => #v[0, 2, 4, 6, 4, 2, 1, 1, 3, 5, 5, 3, 2, 2, 3, 4, 4, 3, 3, 3, 4, 5, 4, 3][v.1]
  | 1 => #v[1, 3, 5, 5, 3, 1, 0, 2, 4, 5, 4, 2, 1, 2, 3, 4, 3, 2, 2, 3, 4, 4, 3, 2][v.1]
  | 2 => #v[2, 3, 4, 4, 3, 2, 1, 2, 3, 4, 3, 2, 0, 1, 2, 3, 2, 1, 1, 2, 3, 3, 2, 1][v.1]
  | 3 => #v[3, 3, 4, 5, 4, 3, 2, 2, 3, 4, 4, 3, 1, 1, 2, 3, 3, 2, 0, 2, 3, 4, 3, 2][v.1]

private def exampleZeroDist (u v : Fin 24) : ℕ :=
  exampleZeroBaseDist ⟨u.1 / 6, by omega⟩ (exampleZeroRot (6 - u.1 % 6) v)

private lemma exampleZeroDist_rot (t : Fin 6) (u v : Fin 24) :
    exampleZeroDist (exampleZeroRot t.1 u) (exampleZeroRot t.1 v) = exampleZeroDist u v := by
  dsimp [exampleZeroDist]
  have hdiv : (exampleZeroRot t.1 u).1 / 6 = u.1 / 6 := by dsimp [exampleZeroRot]; omega
  have hmod : (exampleZeroRot t.1 u).1 % 6 = (u.1 % 6 + t.1) % 6 := by
    dsimp [exampleZeroRot]; omega
  have hrot : exampleZeroRot (6 - (exampleZeroRot t.1 u).1 % 6) (exampleZeroRot t.1 v) =
      exampleZeroRot (6 - u.1 % 6) v := by
    rw [hmod, exampleZeroRot_add]; apply Fin.ext; dsimp [exampleZeroRot]; omega
  simp only [hdiv, hrot]

private lemma exampleZeroDist_base_zero (r : Fin 4) :
    ∀ v : Fin 24, exampleZeroDist ⟨6 * r.1, by omega⟩ v = 0 ↔ v = ⟨6 * r.1, by omega⟩ := by
  fin_cases r <;> decide

private def exampleZeroBaseNbrs (r : Fin 4) : List (Fin 24) :=
  match r with | 0 => [6, 7] | 1 => [0, 5, 12] | 2 => [6, 13, 17, 18, 23] | 3 => [12, 13]

private lemma exampleZeroBaseNbrs_adj (r : Fin 4) :
    ∀ w ∈ exampleZeroBaseNbrs r, exampleZeroGraph.Adj ⟨6 * r.1, by omega⟩ w := by
  fin_cases r <;> decide

private lemma exampleZeroDist_base_step (r : Fin 4) :
    ∀ v : Fin 24, exampleZeroDist ⟨6 * r.1, by omega⟩ v ≠ 0 →
      ∃ w ∈ exampleZeroBaseNbrs r,
        exampleZeroDist ⟨6 * r.1, by omega⟩ v = exampleZeroDist w v + 1 := by
  fin_cases r <;> decide

private lemma exampleZeroDist_base_lip :
    ∀ e ∈ exampleZeroBaseEdges, ∀ v : Fin 24,
      exampleZeroDist e.1 v ≤ exampleZeroDist e.2 v + 1 ∧
      exampleZeroDist e.2 v ≤ exampleZeroDist e.1 v + 1 := by
  intro e he; fin_cases he <;> decide

private lemma exampleZeroDist_zero (u v : Fin 24) : exampleZeroDist u v = 0 ↔ u = v := by
  let r : Fin 4 := ⟨u.1 / 6, by omega⟩; let s : Fin 6 := ⟨u.1 % 6, by omega⟩
  have hu : u = exampleZeroRot s.1 ⟨6 * r.1, by omega⟩ := by
    apply Fin.ext; dsimp [exampleZeroRot, r, s]; omega
  let v' := exampleZeroRot (6 - s.1) v
  have hv : v = exampleZeroRot s.1 v' := by
    dsimp [v']; rw [exampleZeroRot_add, show 6 - s.1 + s.1 = 6 by omega, exampleZeroRot_six]
  rw [hu, hv, exampleZeroDist_rot s, exampleZeroDist_base_zero r]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h' := congrArg (exampleZeroRot (6 - s.1)) h
  rw [exampleZeroRot_add, exampleZeroRot_add, show s.1 + (6 - s.1) = 6 by omega,
    exampleZeroRot_six, exampleZeroRot_six] at h'
  exact h'.symm

private lemma exampleZeroDist_step (u v : Fin 24) (h : exampleZeroDist u v ≠ 0) :
    ∃ w : Fin 24, exampleZeroGraph.Adj u w ∧ exampleZeroDist u v = exampleZeroDist w v + 1 := by
  let r : Fin 4 := ⟨u.1 / 6, by omega⟩; let s : Fin 6 := ⟨u.1 % 6, by omega⟩
  have hu : u = exampleZeroRot s.1 ⟨6 * r.1, by omega⟩ := by
    apply Fin.ext; dsimp [exampleZeroRot, r, s]; omega
  let v' := exampleZeroRot (6 - s.1) v
  have hv : v = exampleZeroRot s.1 v' := by
    dsimp [v']; rw [exampleZeroRot_add, show 6 - s.1 + s.1 = 6 by omega, exampleZeroRot_six]
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ :=
    exampleZeroDist_base_step r v' (by rwa [hu, hv, exampleZeroDist_rot s] at h)
  exact ⟨exampleZeroRot s.1 w₀, hu ▸ exampleZeroRot_adj s.1 (exampleZeroBaseNbrs_adj r w₀ hw₀_mem),
    by rw [hu, hv, exampleZeroDist_rot s, exampleZeroDist_rot s]; exact hw₀_eq⟩

private lemma exampleZeroDist_lip {u w : Fin 24} (hadj : exampleZeroGraph.Adj u w)
    (v : Fin 24) : exampleZeroDist u v ≤ exampleZeroDist w v + 1 := by
  obtain ⟨e, he, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (exampleZeroGraph_adj_iff u w).mp hadj <;>
  · let v' := exampleZeroRot (6 - s.1) v
    have hv : v = exampleZeroRot s.1 v' := by
      dsimp [v']; rw [exampleZeroRot_add, show 6 - s.1 + s.1 = 6 by omega, exampleZeroRot_six]
    rw [hv, exampleZeroDist_rot s, exampleZeroDist_rot s]
    first | exact (exampleZeroDist_base_lip e he v').1 | exact (exampleZeroDist_base_lip e he v').2

private lemma exists_walk_exampleZeroDist :
    ∀ (k : ℕ) (u v : Fin 24), exampleZeroDist u v = k →
      ∃ p : exampleZeroGraph.Walk u v, p.length = k
  | 0, u, v, hk => by obtain rfl := (exampleZeroDist_zero u v).mp hk; exact ⟨.nil, rfl⟩
  | k + 1, u, v, hk => by
    obtain ⟨w, hadj, hw⟩ := exampleZeroDist_step u v (by omega)
    obtain ⟨p, hp⟩ := exists_walk_exampleZeroDist k w v (by omega)
    exact ⟨.cons hadj p, by simp [hp]⟩

private lemma exampleZeroDist_le_walk_length :
    ∀ {u v : Fin 24} (p : exampleZeroGraph.Walk u v), exampleZeroDist u v ≤ p.length
  | u, _, .nil => by rw [(exampleZeroDist_zero u u).mpr rfl]; exact Nat.zero_le _
  | _, v, .cons hadj q =>
    (exampleZeroDist_lip hadj v).trans (Nat.add_le_add_right (exampleZeroDist_le_walk_length q) 1)

/-- The 24-vertex planar graph `exampleZeroGraph` is connected. -/
theorem connected_exampleZeroGraph : exampleZeroGraph.Connected :=
  ⟨fun u v ↦ let ⟨p, _⟩ := exists_walk_exampleZeroDist _ u v rfl; ⟨p⟩⟩

private lemma exampleZeroGraph_dist_eq (u v : Fin 24) :
    exampleZeroGraph.dist u v = exampleZeroDist u v := by
  obtain ⟨p, hp⟩ := exists_walk_exampleZeroDist _ u v rfl
  obtain ⟨q, hq⟩ := (connected_exampleZeroGraph u v).exists_walk_length_eq_dist
  exact le_antisymm ((SimpleGraph.dist_le p).trans_eq hp)
    ((exampleZeroDist_le_walk_length q).trans_eq hq)

private lemma nonResolvingFinset_exampleZeroGraph_eq (u v : Fin 24) :
    nonResolvingFinset exampleZeroGraph u v =
      Finset.univ.filter fun w ↦ exampleZeroDist u w = exampleZeroDist v w := by
  ext w
  rw [mem_nonResolvingFinset_iff_dist connected_exampleZeroGraph, Finset.mem_filter,
    exampleZeroGraph_dist_eq, exampleZeroGraph_dist_eq]
  exact (and_iff_right (Finset.mem_univ w)).symm

private lemma card_toFinset_filter_eq_countP {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (P : α → Prop) [DecidablePred P] :
    (l.toFinset.filter P).card = l.countP fun x ↦ decide (P x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hat, hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons, ← ih hnd]
    by_cases hP : P a
    · have hnot : a ∉ t.toFinset.filter P := fun h ↦ hat (List.mem_toFinset.mp
        (Finset.mem_of_mem_filter a h))
      simp [hP, Finset.card_insert_of_notMem hnot]
    · simp [hP]

private lemma card_resolvingFinset_exampleZeroGraph_eq (u v : Fin 24) :
    (exampleZeroGraph.localResolvingFinset s(u, v)).card =
      (List.finRange 24).countP fun w ↦ decide (exampleZeroDist u w ≠ exampleZeroDist v w) := by
  have hfilt : exampleZeroGraph.localResolvingFinset s(u, v) =
      (List.finRange 24).toFinset.filter fun w ↦ exampleZeroDist u w ≠ exampleZeroDist v w := by
    ext w
    rw [mem_localResolvingFinset_iff_dist connected_exampleZeroGraph, Finset.mem_filter,
      List.mem_toFinset, exampleZeroGraph_dist_eq, exampleZeroGraph_dist_eq]
    exact (and_iff_right (List.mem_finRange w)).symm
  rw [hfilt, card_toFinset_filter_eq_countP _ (List.nodup_finRange 24)]

/-- Complementary resolving neighborhood $\overline{\mathcal{R}}\{v_1, v_7\}$ (`0` and `6`) in
`exampleZeroGraph`. -/
theorem nonResolvingFinset_exampleZeroGraph_zero_six :
    nonResolvingFinset exampleZeroGraph 0 6 = {9, 13, 14, 15, 19, 20} := by
  rw [nonResolvingFinset_exampleZeroGraph_eq]
  ext w; fin_cases w <;> decide

/-- Complementary resolving neighborhood $\overline{\mathcal{R}}\{v_7, v_{13}\}$ (`6` and `12`) in
`exampleZeroGraph`. -/
theorem nonResolvingFinset_exampleZeroGraph_six_twelve :
    nonResolvingFinset exampleZeroGraph 6 12 = {1, 4, 7, 11} := by
  rw [nonResolvingFinset_exampleZeroGraph_eq]
  ext w; fin_cases w <;> decide

/-- Complementary resolving neighborhood $\overline{\mathcal{R}}\{v_{13}, v_{18}\}$ (`12` and
`17`) in `exampleZeroGraph`. -/
theorem nonResolvingFinset_exampleZeroGraph_twelve_seventeen :
    nonResolvingFinset exampleZeroGraph 12 17 = {2, 5, 20, 23} := by
  rw [nonResolvingFinset_exampleZeroGraph_eq]
  ext w; fin_cases w <;> decide

/-- Complementary resolving neighborhood $\overline{\mathcal{R}}\{v_{13}, v_{24}\}$ (`12` and
`23`) in `exampleZeroGraph`. -/
theorem nonResolvingFinset_exampleZeroGraph_twelve_twentyThree :
    nonResolvingFinset exampleZeroGraph 12 23 = {3, 4, 9, 10, 11, 15, 16, 17, 21, 22} := by
  rw [nonResolvingFinset_exampleZeroGraph_eq]
  ext w; fin_cases w <;> decide

private lemma base_edges_card_ge_fourteen :
    ∀ e ∈ exampleZeroBaseEdges,
      14 ≤ (List.finRange 24).countP fun w ↦
        decide (exampleZeroDist e.1 w ≠ exampleZeroDist e.2 w) := by
  intro e he; fin_cases he <;> decide

/-- The minimum local resolving neighborhood cardinality of `exampleZeroGraph` equals `14`. -/
theorem minLocalResolvingCard_exampleZeroGraph :
    exampleZeroGraph.minLocalResolvingCard = 14 := by
  have hadj_12_23 : exampleZeroGraph.Adj 12 23 := by decide
  have hcard_12_23 : (exampleZeroGraph.localResolvingFinset s(12, 23)).card = 14 := by
    rw [card_resolvingFinset_exampleZeroGraph_eq]; decide
  refine le_antisymm
    ((minLocalResolvingCard_le_of_adj hadj_12_23).trans_eq hcard_12_23)
    (le_minLocalResolvingCard_of_forall ⟨12, 23, hadj_12_23⟩ ?_)
  intro u v hadj
  obtain ⟨e, he, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (exampleZeroGraph_adj_iff u v).mp hadj
  · change 14 ≤ (exampleZeroGraph.localResolvingFinset
      s(exampleZeroRotIso s e.1, exampleZeroRotIso s e.2)).card
    rw [Iso.card_localResolvingFinset_eq (exampleZeroRotIso s),
      card_resolvingFinset_exampleZeroGraph_eq]
    exact base_edges_card_ge_fourteen e he
  · rw [localResolvingFinset_comm]
    change 14 ≤ (exampleZeroGraph.localResolvingFinset
      s(exampleZeroRotIso s e.1, exampleZeroRotIso s e.2)).card
    rw [Iso.card_localResolvingFinset_eq (exampleZeroRotIso s),
      card_resolvingFinset_exampleZeroGraph_eq]
    exact base_edges_card_ge_fourteen e he

/-- General upper bound `exampleZeroGraph.localFracMetricDim ≤ 12 / 7`. -/
theorem localFracMetricDim_exampleZeroGraph_le_twelve_div_seven :
    exampleZeroGraph.localFracMetricDim ≤ 12 / 7 := by
  have hle := exampleZeroGraph.localFracMetricDim_le_card_div_minLocalResolvingCard
    ⟨12, 23, by decide⟩
  rw [minLocalResolvingCard_exampleZeroGraph, Fintype.card_fin] at hle; linarith

private lemma base_shifts_resolved_twice :
    ∀ e ∈ exampleZeroBaseEdges, ∀ s : Fin 6,
      2 ≤ ([0, 2, 4] : List (Fin 24)).countP fun w ↦
        decide (exampleZeroDist (exampleZeroRot s.1 e.1) w ≠
          exampleZeroDist (exampleZeroRot s.1 e.2) w) := by
  intro e he s; fin_cases he <;> fin_cases s <;> decide

/-- Exact value $\mathrm{ldim}_{\mathrm{f}}(G) = \frac{3}{2}$ for `exampleZeroGraph`. -/
theorem localFracMetricDim_exampleZeroGraph :
    exampleZeroGraph.localFracMetricDim = 3 / 2 := by
  refine le_antisymm ?_
    (three_div_two_le_localFracMetricDim_of_triangle
      (G := exampleZeroGraph) (a := 12) (b := 17) (c := 23) (by decide) (by decide) (by decide))
  let S₀ : Finset (Fin 24) := {0, 2, 4}
  let ϑ₀ : Fin 24 → ℝ := fun x ↦ if x ∈ S₀ then 1 / 2 else 0
  have hS₀_count : ∀ u v : Fin 24,
      (S₀.filter fun w ↦ exampleZeroDist u w ≠ exampleZeroDist v w).card =
        ([0, 2, 4] : List (Fin 24)).countP fun w ↦
          decide (exampleZeroDist u w ≠ exampleZeroDist v w) := by
    intro u v
    have hto : ([0, 2, 4] : List (Fin 24)).toFinset = S₀ := by decide
    have hnd : ([0, 2, 4] : List (Fin 24)).Nodup := by decide
    rw [← hto, card_toFinset_filter_eq_countP _ hnd]
  have hres : exampleZeroGraph.IsLocalResolvingFun ϑ₀ := by
    refine (SimpleGraph.isLocalResolvingFun_iff exampleZeroGraph ϑ₀).mpr
      ⟨fun x ↦ by dsimp [ϑ₀]; split_ifs <;> norm_num, fun u v hadj ↦ ?_⟩
    let F : Finset (Fin 24) := S₀.filter fun w ↦
      exampleZeroGraph.dist u w ≠ exampleZeroGraph.dist v w
    have hcard_ge : 2 ≤ F.card := by
      dsimp [F]; simp_rw [exampleZeroGraph_dist_eq, hS₀_count]
      obtain ⟨e, he, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (exampleZeroGraph_adj_iff u v).mp hadj
      · exact base_shifts_resolved_twice e he s
      · have hcomm : (([0, 2, 4] : List (Fin 24)).countP fun w ↦
            decide (exampleZeroDist (exampleZeroRot s.1 e.2) w ≠
              exampleZeroDist (exampleZeroRot s.1 e.1) w)) =
          (([0, 2, 4] : List (Fin 24)).countP fun w ↦
            decide (exampleZeroDist (exampleZeroRot s.1 e.1) w ≠
              exampleZeroDist (exampleZeroRot s.1 e.2) w)) := by
          congr 1; funext w; simp [ne_comm]
        rw [hcomm]; exact base_shifts_resolved_twice e he s
    have hsum_eq :
        ∑ w ∈ exampleZeroGraph.localResolvingFinset s(u, v), ϑ₀ w = (F.card : ℝ) * (1 / 2) := by
      have hF : (exampleZeroGraph.localResolvingFinset s(u, v)).filter (· ∈ S₀) = F := by
        ext w
        simp [F, mem_localResolvingFinset_iff_dist connected_exampleZeroGraph, and_comm]
      dsimp [ϑ₀]
      rw [← Finset.sum_filter, hF, Finset.sum_const, nsmul_eq_mul]
    have : (2 : ℝ) ≤ (F.card : ℝ) := Nat.ofNat_le_cast.mpr hcard_ge
    linarith
  have hsum_ϑ₀ : ∑ x : Fin 24, ϑ₀ x = 3 / 2 := by
    have hcard_S₀ : S₀.card = 3 := by decide
    have heq : (∑ x : Fin 24, ϑ₀ x) = ∑ _x ∈ S₀, (1 / 2 : ℝ) := by
      dsimp [ϑ₀]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [heq, Finset.sum_const, hcard_S₀, nsmul_eq_mul]; norm_num
  exact (exampleZeroGraph.localFracMetricDim_le_of_isLocalResolvingFun hres).trans_eq hsum_ϑ₀

end ExampleZero

end Papers.arxiv_2105_07808
