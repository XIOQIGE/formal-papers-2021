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
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.ChordedCyclesDim
public import Papers.arxiv_2105_07808.WheelGraphs
public import Papers.arxiv_2105_07808.Quadrilateral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Fractional Metric Dimension and Asymptotics of $\mathcal{G}^m(Q_2)$

Formalizes shortest-path distances on `quadTwoGraph m`, the exact local fractional metric
dimension of $\mathcal{G}^m(Q_2)$ for `m ≥ 2` (``), the $m = 5$ refutation
$\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^5(Q_2)) = 3/2 \ne 5/4$, and Table 8 unboundedness
(``) for $\mathcal{G}^m(Q_1)$ and $\mathcal{G}^m(Q_2)$, from Shahbaz Ali, Raúl M.
Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally symmetric
planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, in Lean with standard
Lean axioms.

## Main declarations

- **Distances & dimension ($\mathcal{G}^m(Q_2)$)**: `quadTwoGraph_dist_none`,
  `quadTwoGraph_dist_true`, `quadTwoDistFormula`, `localFracMetricDim_rotSymm_quad2_five`,
  `localFracMetricDim_rotSymm_quad2_five_ne`, `localFracMetricDim_rotSymm_quad2`,
  `localFracMetricDim_rotSymm_quad2_of_ge_six`.
- **Table 8 (``)**: `localFracMetricDim_rotSymm_quad1_tendsto_atTop`,
  `localFracMetricDim_rotSymm_quad2_tendsto_atTop`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`):
- `` (`main.tex` lines 249--271):
  $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2))$ for all `m ≥ 2`.
- `` (`main.tex` lines 757--771, Table 8): unboundedness of $\mathcal{G}^m(Q_1)$ and
  $\mathcal{G}^m(Q_2)$.

## Formalization Notes

In `` (`main.tex` lines 254--258, 261--271, `arXiv:2105.07808v1`), the
source claims $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2)) = m/4$ for $m \ge 5$ via
$\vartheta(v_4^i) = 1/4$, but at $m = 5$, $\mathcal{R}\{v_1^i, v_4^i\}$ omits
$v_1^{i+1}, v_1^{i+2}, v_4^{i+1}, v_4^{i+2}$, summing to $3/4 < 1$. Using $\vartheta(v_3^1) =
\vartheta(v_1^i) = 1/4$ yields $3/2$, matching the triangle bound
(`localFracMetricDim_rotSymm_quad2_five`, `localFracMetricDim_rotSymm_quad2`).
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Distances and Local Fractional Metric Dimension of $\mathcal{G}^m(Q_2)$ -/

section QuadrilateralDimension

/-- Exact distance from `none` in `quadTwoGraph m`. -/
theorem quadTwoGraph_dist_none (m : ℕ) (x : Option (Fin m × Bool)) :
    (quadTwoGraph m).dist none x = match x with
      | none => 0 | some (_, true) => 1 | some (_, false) => 2 := by
  let f : Option (Fin m × Bool) → ℕ := fun y ↦ match y with
    | none => 0 | some (_, true) => 1 | some (_, false) => 2
  refine dist_eq_of_bellman (G := quadTwoGraph m) (u := none) (f := f) rfl ?_ ?_ x
  · rintro (_ | ⟨a, _ | _⟩) (_ | ⟨b, _ | _⟩) hadj <;> simp_all [f]
  · rintro (_ | ⟨j, _ | _⟩) hw
    · exact (hw rfl).elim
    · exact ⟨some (j, true), (quadTwoGraph_adj_false_true m j j).mpr (Or.inl rfl), rfl⟩
    · exact ⟨none, (quadTwoGraph_adj_none_some m j true).mpr rfl, rfl⟩

/-- Exact distance from `some (i, true)` in `quadTwoGraph m` for `m ≥ 2`. -/
theorem quadTwoGraph_dist_true {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (x : Option (Fin m × Bool)) :
    (quadTwoGraph m).dist (some (i, true)) x = match x with
      | none => 1
      | some (j, true) =>
          if j = i then 0 else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 2
      | some (j, false) => if i = j ∨ i = finSuccPub j then 1
          else if (SimpleGraph.cycleGraph m).Adj i j ∨
              (SimpleGraph.cycleGraph m).Adj i (finSuccPub j)
            then 2 else 3 := by
  let _ : NeZero m := ⟨by omega⟩
  let f : Option (Fin m × Bool) → ℕ := fun y ↦ match y with
    | none => 1
    | some (j, true) => if j = i then 0 else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 2
    | some (j, false) => if i = j ∨ i = finSuccPub j then 1
        else if (SimpleGraph.cycleGraph m).Adj i j ∨ (SimpleGraph.cycleGraph m).Adj i (finSuccPub j)
          then 2 else 3
  refine dist_eq_of_bellman (G := quadTwoGraph m) (u := some (i, true)) (f := f) (by simp [f])
    ?_ ?_ x
  · rintro (_ | ⟨a, _ | _⟩) (_ | ⟨b, _ | _⟩) hadj <;> dsimp [f]
    · exact (quadTwoGraph_adj_none_none m hadj).elim
    · simp_all
    · simp_all; split_ifs <;> omega
    · simp_all
    · exact (quadTwoGraph_adj_false_false m a b hadj).elim
    · rw [quadTwoGraph_adj_false_true, finSuccPub_eq_add_one hm] at hadj
      by_cases hbi : b = i
      · simp [hbi]
      · by_cases hadj_ib : (SimpleGraph.cycleGraph m).Adj i b
        · split_ifs <;> omega
        · have hno : ¬ (i = a ∨ i = finSuccPub a) := by
            rw [finSuccPub_eq_add_one hm]; rintro (rfl | rfl) <;>
              rcases hadj with rfl | rfl <;> first | exact hbi rfl |
                exact hadj_ib (cycleGraph_adj_self_add_one hm i) |
                exact hadj_ib (cycleGraph_adj_self_add_one hm b).symm
          split_ifs <;> omega
    · simp_all
    · rw [quadTwoGraph_adj_true_false] at hadj
      by_cases hai : a = i
      · subst hai; simp [hadj]
      · by_cases h1 : i = b ∨ i = finSuccPub b
        · simp only [h1, ↓reduceIte]; split_ifs <;> omega
        · by_cases h2 : (SimpleGraph.cycleGraph m).Adj i b ∨
              (SimpleGraph.cycleGraph m).Adj i (finSuccPub b)
          · simp only [h1, ↓reduceIte, h2]; split_ifs <;> omega
          · have hna : ¬ (SimpleGraph.cycleGraph m).Adj i a := fun hc ↦ by
              rcases hadj with rfl | rfl <;> exact h2 (by simp [hc])
            simp [hai, h1, h2, hna]
    · rw [quadTwoGraph_adj_true_true] at hadj
      by_cases hbi : b = i
      · simp [hbi]
      · by_cases hai : a = i
        · subst hai; simp [hbi, hadj]
        · split_ifs <;> omega
  · rintro (_ | ⟨j, _ | _⟩) hw
    · exact ⟨some (i, true), (quadTwoGraph_adj_some_none m i true).mpr rfl, by simp [f]⟩
    · by_cases h1 : i = j ∨ i = finSuccPub j
      · exact ⟨some (i, true), (quadTwoGraph_adj_true_false m i j).mpr h1, by simp [f, h1]⟩
      · have hji : j ≠ i := fun h ↦ h1 (Or.inl h.symm)
        have hj1i : finSuccPub j ≠ i := fun h ↦ h1 (Or.inr h.symm)
        by_cases h2a : (SimpleGraph.cycleGraph m).Adj i j
        · exact ⟨some (j, true), (quadTwoGraph_adj_true_false m j j).mpr (Or.inl rfl),
            by simp [f, h1, hji, h2a]⟩
        · by_cases h2b : (SimpleGraph.cycleGraph m).Adj i (finSuccPub j)
          · exact ⟨some (finSuccPub j, true),
              (quadTwoGraph_adj_true_false m (finSuccPub j) j).mpr (Or.inr rfl),
              by simp [f, h1, hj1i, h2a, h2b]⟩
          · exact ⟨some (j, true), (quadTwoGraph_adj_true_false m j j).mpr (Or.inl rfl),
              by simp [f, h1, hji, h2a, h2b]⟩
    · have hji : j ≠ i := fun h ↦ hw (congrArg some (Prod.ext h rfl))
      by_cases hadj : (SimpleGraph.cycleGraph m).Adj i j
      · exact ⟨some (i, true), (quadTwoGraph_adj_true_true m i j).mpr hadj, by simp [f, hji, hadj]⟩
      · exact ⟨none, (quadTwoGraph_adj_none_some m j true).mpr rfl, by simp [f, hji, hadj]⟩

/-- Computable shortest-path distance formula for `quadTwoGraph m`. -/
@[expose] def quadTwoDistFormula (m : ℕ) (u w : Option (Fin m × Bool)) : ℕ :=
  match u with
  | none => match w with | none => 0 | some (_, true) => 1 | some (_, false) => 2
  | some (i, true) => match w with
    | none => 1
    | some (j, true) => if j = i then 0 else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 2
    | some (j, false) => if i = j ∨ i = finSuccPub j then 1
        else if (SimpleGraph.cycleGraph m).Adj i j ∨
            (SimpleGraph.cycleGraph m).Adj i (finSuccPub j)
          then 2 else 3
  | some (i, false) => match w with
    | none => 2
    | some (j, true) => if j = i ∨ j = finSuccPub i then 1
        else if (SimpleGraph.cycleGraph m).Adj j i ∨
            (SimpleGraph.cycleGraph m).Adj j (finSuccPub i)
          then 2 else 3
    | some (j, false) => if j = i then 0
        else if (SimpleGraph.cycleGraph m).Adj i j then 2 else 3

private lemma quadTwoGraph_dist_false_small {m : ℕ} (h : m = 3 ∨ m = 5)
    (i : Fin m) (x : Option (Fin m × Bool)) :
    (quadTwoGraph m).dist (some (i, false)) x = quadTwoDistFormula m (some (i, false)) x := by
  rcases h with rfl | rfl
  · have h3 : ∀ j : Fin 3, (∀ a b, (quadTwoGraph 3).Adj a b →
        quadTwoDistFormula 3 (some (j, false)) b ≤
          quadTwoDistFormula 3 (some (j, false)) a + 1) ∧
        (∀ w ≠ some (j, false), ∃ w', (quadTwoGraph 3).Adj w' w ∧
          quadTwoDistFormula 3 (some (j, false)) w =
            quadTwoDistFormula 3 (some (j, false)) w' + 1) := by decide
    exact dist_eq_of_bellman (by simp [quadTwoDistFormula])
      (fun a b hab ↦ (h3 i).1 a b hab) (h3 i).2 x
  · have h5 : ∀ j : Fin 5, (∀ a b, (quadTwoGraph 5).Adj a b →
        quadTwoDistFormula 5 (some (j, false)) b ≤
          quadTwoDistFormula 5 (some (j, false)) a + 1) ∧
        (∀ w ≠ some (j, false), ∃ w', (quadTwoGraph 5).Adj w' w ∧
          quadTwoDistFormula 5 (some (j, false)) w =
            quadTwoDistFormula 5 (some (j, false)) w' + 1) := by decide
    exact dist_eq_of_bellman (by simp [quadTwoDistFormula])
      (fun a b hab ↦ (h5 i).1 a b hab) (h5 i).2 x

private lemma quadTwoGraph_dist_eq_of_ne_false {m : ℕ} (hm : 2 ≤ m)
    (w : Option (Fin m × Bool)) (hw : ∀ i : Fin m, w ≠ some (i, false))
    (u : Option (Fin m × Bool)) :
    (quadTwoGraph m).dist w u = quadTwoDistFormula m w u := by
  rcases w with _ | ⟨j, _ | _⟩
  · exact quadTwoGraph_dist_none m u
  · exact absurd rfl (hw j)
  · exact quadTwoGraph_dist_true hm j u

private lemma quadTwoGraph_dist_eq_small {m : ℕ} (h : m = 3 ∨ m = 5)
    (u w : Option (Fin m × Bool)) :
    (quadTwoGraph m).dist u w = quadTwoDistFormula m u w := by
  rcases u with _ | ⟨i, _ | _⟩
  · exact quadTwoGraph_dist_none m w
  · exact quadTwoGraph_dist_false_small h i w
  · exact quadTwoGraph_dist_true (by rcases h with rfl | rfl <;> omega) i w

private lemma quadTwoGraph_three_div_two_of_weights {m : ℕ} (hm : 2 ≤ m)
    (wt : Option (Fin m × Bool) → ℕ) (d : ℕ) (hd : 0 < d) (hle : ∀ x, wt x ≤ d)
    (hdist : ∀ w, wt w ≠ 0 → ∀ u, (quadTwoGraph m).dist w u = quadTwoDistFormula m w u)
    (hres : ∀ u v, (quadTwoGraph m).Adj u v →
      d ≤ ∑ w, if quadTwoDistFormula m w u ≠ quadTwoDistFormula m w v then wt w else 0)
    (hsum : 2 * ∑ x, wt x = 3 * d) : (quadTwoGraph m).localFracMetricDim = 3 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have htri : (3 : ℝ) / 2 ≤ (quadTwoGraph (k + 2)).localFracMetricDim :=
    three_div_two_le_localFracMetricDim_of_triangle
      (a := none) (b := some ((0 : Fin (k + 2)), true)) (c := some ((1 : Fin (k + 2)), true))
      ((quadTwoGraph_adj_none_some (k + 2) _ true).mpr rfl)
      ((quadTwoGraph_adj_true_true (k + 2) _ _).mpr
        (by simpa using cycleGraph_adj_self_add_one (k := k + 2) (by omega) 0))
      ((quadTwoGraph_adj_some_none (k + 2) _ true).mpr rfl)
  have hub := localFracMetricDim_le_of_natWeights (connected_quadTwoGraph (k + 2))
    (quadTwoDistFormula (k + 2)) d hd wt hle hdist hres
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : (2 : ℝ) * ((∑ x, wt x : ℕ) : ℝ) = 3 * (d : ℝ) := by exact_mod_cast hsum
  exact le_antisymm (hub.trans ((div_le_iff₀ hd0).mpr (by linarith))) htri

private lemma quadTwoGraph_five_dim : (quadTwoGraph 5).localFracMetricDim = 3 / 2 :=
  quadTwoGraph_three_div_two_of_weights (by omega)
    (fun | none | some (_, false) => 1 | some (_, true) => 0) 4 (by decide)
    (by rintro (_ | ⟨_, _ | _⟩) <;> dsimp <;> omega)
    (fun w _ u ↦ quadTwoGraph_dist_eq_small (Or.inr rfl) w u) (by decide) (by decide)

/-- At `m = 5`, `(rotSymmGraph quadChordedCycle2 5).localFracMetricDim` equals `3 / 2` (rather
than the value `5 / 4` stated in the source preprint). -/
theorem localFracMetricDim_rotSymm_quad2_five :
    (rotSymmGraph quadChordedCycle2 5).localFracMetricDim = 3 / 2 := by
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmQuadTwoIsoGraph (by decide))]
  exact quadTwoGraph_five_dim

/-- Explicit refutation witnessing that `(rotSymmGraph quadChordedCycle2 5).localFracMetricDim`
is not equal to `5 / 4`. -/
theorem localFracMetricDim_rotSymm_quad2_five_ne :
    (rotSymmGraph quadChordedCycle2 5).localFracMetricDim ≠ (5 : ℝ) / 4 := by
  rw [localFracMetricDim_rotSymm_quad2_five]; norm_num

private lemma fin_sub_add_ne_zero {m a b : ℕ} [NeZero m] (h0 : 0 < a + b) (hm : a + b < m)
    (x : Fin m) : x - (Fin.ofNat m a : Fin m) ≠ x + (Fin.ofNat m b : Fin m) := by
  open Fin.CommRing in
  intro h
  have hc : (Fin.ofNat m (a + b) : Fin m) = (Fin.ofNat m a : Fin m) + (Fin.ofNat m b : Fin m) :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : a < m),
      Nat.mod_eq_of_lt (by omega : b < m), Nat.mod_eq_of_lt hm])
  have h1 := congrArg (· + (Fin.ofNat m a : Fin m) - x) h
  rw [show x - (Fin.ofNat m a : Fin m) + (Fin.ofNat m a : Fin m) - x = 0 by ring,
    show x + (Fin.ofNat m b : Fin m) + (Fin.ofNat m a : Fin m) - x =
      (Fin.ofNat m a : Fin m) + (Fin.ofNat m b : Fin m) by ring, ← hc] at h1
  exact fin_natCast_ne_zero h0 hm h1.symm

private lemma fin_sub_one_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) : x - 1 ≠ x :=
  fun h ↦ fin_sub_add_ne_zero (m := m) (a := 1) (b := 0) (by omega) (by omega) x
    (h.trans (add_zero x).symm)
private lemma fin_sub_one_ne_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m) :
    x - 1 ≠ x + 1 := fin_sub_add_ne_zero (m := m) (a := 1) (b := 1) (by omega) (by omega) x
private lemma fin_sub_one_ne_add_two {m : ℕ} [NeZero m] (hm : 4 ≤ m) (x : Fin m) :
    x - 1 ≠ x + 2 := fin_sub_add_ne_zero (m := m) (a := 1) (b := 2) (by omega) (by omega) x
private lemma fin_self_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) : x ≠ x + 1 :=
  fun h ↦ fin_sub_add_ne_zero (m := m) (a := 0) (b := 1) (by omega) (by omega) x
    ((sub_zero x).trans h)
private lemma fin_self_ne_add_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m) : x ≠ x + 2 :=
  fun h ↦ fin_sub_add_ne_zero (m := m) (a := 0) (b := 2) (by omega) (by omega) x
    ((sub_zero x).trans h)
private lemma fin_add_two_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) :
    x + 2 ≠ x + 1 := fun h ↦ fin_self_ne_add_one hm (x + 1) (h.symm.trans (Fin.ext (by
  simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.mod_eq_of_lt (by omega : 1 < m)])))

private lemma cycleGraph_not_adj {m : ℕ} [NeZero m] (hm : 2 ≤ m) {a b : Fin m}
    (h1 : b ≠ a - 1) (h2 : b ≠ a + 1) : ¬ (SimpleGraph.cycleGraph m).Adj a b := by
  rw [cycleGraph_adj_iff_eq_sub_or_add hm]; exact not_or.mpr ⟨h1, h2⟩

private lemma quadTwoGraph_isLocalResolving_ge_six {m : ℕ} [NeZero m] (hm : 6 ≤ m) :
    (quadTwoGraph m).IsLocalResolvingFun
      (fun x : Option (Fin m × Bool) ↦ match x with
        | none => 0 | some (_, false) => 0 | some (_, true) => 1 / 4) := by
  let ϑ : Option (Fin m × Bool) → ℝ := fun x ↦ match x with
    | none => 0 | some (_, false) => 0 | some (_, true) => 1 / 4
  have hm2 : 2 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  refine (SimpleGraph.isLocalResolvingFun_iff _ _).mpr
    ⟨fun x ↦ by rcases x with _ | ⟨_, _ | _⟩ <;> dsimp [ϑ] <;> norm_num, fun u v hadj ↦ ?_⟩
  have sum_true_subset : ∀ T : Finset (Fin m), 4 ≤ T.card →
      (∀ r ∈ T, some (r, true) ∈ (quadTwoGraph m).localResolvingFinset s(u, v)) →
      1 ≤ ∑ x ∈ (quadTwoGraph m).localResolvingFinset s(u, v), ϑ x := fun T hT hsub ↦ by
    let f : Fin m → Option (Fin m × Bool) := fun r ↦ some (r, true)
    have him : T.image f ⊆ (quadTwoGraph m).localResolvingFinset s(u, v) :=
      Finset.image_subset_iff.mpr hsub
    have hle : ∑ x ∈ T.image f, ϑ x ≤
        ∑ x ∈ (quadTwoGraph m).localResolvingFinset s(u, v), ϑ x :=
      Finset.sum_le_sum_of_subset_of_nonneg him fun x _ _ ↦ by
        rcases x with _ | ⟨_, _ | _⟩ <;> dsimp [ϑ] <;> norm_num
    have hsum_im : ∑ x ∈ T.image f, ϑ x = (T.card : ℝ) * (1 / 4) := by
      rw [Finset.sum_image fun a _ b _ h ↦ (Prod.mk.inj (Option.some.inj h)).1]; simp [ϑ]
    have hTc : (4 : ℝ) ≤ (T.card : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  have card_compl_pair : ∀ a b : Fin m, 4 ≤ (Finset.univ \ ({a, b} : Finset (Fin m))).card :=
    fun a b ↦ by
      have := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  open Fin.CommRing in
  have rim_mem : ∀ i r : Fin m, r ∈ ({i - 1, i, i + 1, i + 2} : Finset (Fin m)) →
      some (r, true) ∈
        (quadTwoGraph m).localResolvingFinset s(some (i, true), some (i + 1, true)) := by
    intro i r hr
    rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph m),
      quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2]
    dsimp only; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have hno : ¬ (SimpleGraph.cycleGraph m).Adj (i + 1) (i - 1) :=
        cycleGraph_not_adj hm2 (by rw [add_sub_cancel_right]; exact fin_sub_one_ne_self hm2 i)
          (by rw [add_assoc, one_add_one_eq_two]; exact fin_sub_one_ne_add_two hm4 i)
      simp [fin_sub_one_ne_self hm2 i, fin_sub_one_ne_add_one (by omega) i,
        (cycleGraph_adj_sub_one_self hm2 i).symm, hno]
    · simp [fin_self_ne_add_one hm2 r, (cycleGraph_adj_self_add_one hm2 r).symm]
    · simp [(fin_self_ne_add_one hm2 i).symm, cycleGraph_adj_self_add_one hm2 i]
    · have hno : ¬ (SimpleGraph.cycleGraph m).Adj i (i + 2) :=
        cycleGraph_not_adj hm2 (fin_sub_one_ne_add_two hm4 i).symm
          (fin_add_two_ne_add_one hm2 i)
      simp [(fin_self_ne_add_two (by omega) i).symm, fin_add_two_ne_add_one hm2 i, hno,
        (by rw [add_assoc, one_add_one_eq_two] : i + 1 + 1 = i + 2) ▸
          cycleGraph_adj_self_add_one hm2 (i + 1)]
  have spoke_mem : ∀ i r : Fin m, r ∈ Finset.univ \ ({i - 1, i + 1} : Finset (Fin m)) →
      some (r, true) ∈ (quadTwoGraph m).localResolvingFinset s(none, some (i, true)) := by
    intro i r hr
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr
    rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph m),
      quadTwoGraph_dist_none, quadTwoGraph_dist_true hm2]; dsimp only
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri, cycleGraph_not_adj hm2 (not_or.mp hr.2).1 (not_or.mp hr.2).2]
  have ft_self_mem : ∀ i r : Fin m, r ∈ Finset.univ \ ({i + 1, i + 2} : Finset (Fin m)) →
      some (r, true) ∈
        (quadTwoGraph m).localResolvingFinset s(some (i, false), some (i, true)) := by
    open Fin.CommRing in intro i r hr
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr
    have hr' := not_or.mp hr.2
    rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph m),
      SimpleGraph.dist_comm (u := some (i, false)),
      quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2]
    dsimp only; rw [finSuccPub_eq_add_one hm2]
    rcases eq_or_ne r i with rfl | hri
    · simp
    · rcases eq_or_ne r (i - 1) with rfl | hrim1
      · simp [fin_sub_one_ne_self hm2 i, fin_sub_one_ne_add_one (by omega) i,
          cycleGraph_adj_sub_one_self hm2 i, (cycleGraph_adj_sub_one_self hm2 i).symm]
      · have hno1 : ¬ (SimpleGraph.cycleGraph m).Adj r i :=
          cycleGraph_not_adj hm2 (fun h ↦ hr'.1 (eq_add_of_sub_eq h.symm))
            (fun h ↦ hrim1 (eq_sub_of_add_eq h.symm))
        have hno2 : ¬ (SimpleGraph.cycleGraph m).Adj r (i + 1) :=
          cycleGraph_not_adj hm2 (fun h ↦ hr'.2 ((eq_add_of_sub_eq h.symm).trans
            (by rw [add_assoc, one_add_one_eq_two]))) (fun h ↦ hri (add_right_cancel h.symm))
        have hno1' : ¬ (SimpleGraph.cycleGraph m).Adj i r := fun h ↦ hno1 h.symm
        simp [hri, hr'.1, hno1, hno2, hno1']
  have ft_succ_mem : ∀ i r : Fin m, r ∈ Finset.univ \ ({i - 1, i} : Finset (Fin m)) →
      some (r, true) ∈
        (quadTwoGraph m).localResolvingFinset s(some (i, false), some (i + 1, true)) := by
    open Fin.CommRing in intro i r hr
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr
    have hr' := not_or.mp hr.2
    rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph m),
      SimpleGraph.dist_comm (u := some (i, false)),
      quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2]
    dsimp only; rw [finSuccPub_eq_add_one hm2]
    rcases eq_or_ne r (i + 1) with rfl | hri1
    · simp
    · rcases eq_or_ne r (i + 2) with rfl | hri2
      · have hadj : (SimpleGraph.cycleGraph m).Adj (i + 2) (i + 1) :=
          (by rw [add_assoc, one_add_one_eq_two] : i + 1 + 1 = i + 2) ▸
            (cycleGraph_adj_self_add_one hm2 (i + 1)).symm
        simp [(fin_self_ne_add_two (by omega) i).symm, fin_add_two_ne_add_one hm2 i,
          hadj, hadj.symm]
      · have hno1 : ¬ (SimpleGraph.cycleGraph m).Adj r i :=
          cycleGraph_not_adj hm2 (fun h ↦ hri1 (eq_add_of_sub_eq h.symm))
            (fun h ↦ hr'.1 (eq_sub_of_add_eq h.symm))
        have hno2 : ¬ (SimpleGraph.cycleGraph m).Adj r (i + 1) :=
          cycleGraph_not_adj hm2 (fun h ↦ hri2 ((eq_add_of_sub_eq h.symm).trans
            (by rw [add_assoc, one_add_one_eq_two]))) (fun h ↦ hr'.2 (add_right_cancel h.symm))
        have hno2' : ¬ (SimpleGraph.cycleGraph m).Adj (i + 1) r := fun h ↦ hno2 h.symm
        simp [hr'.2, hri1, hno1, hno2, hno2']
  rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩
  · exact (quadTwoGraph_adj_none_none m hadj).elim
  · simp only [quadTwoGraph_adj_none_some, Bool.false_eq_true] at hadj
  · exact sum_true_subset _ (card_compl_pair (j - 1) (j + 1)) (spoke_mem j)
  · simp only [quadTwoGraph_adj_some_none, Bool.false_eq_true] at hadj
  · exact (quadTwoGraph_adj_false_false m i j hadj).elim
  · rw [quadTwoGraph_adj_false_true, finSuccPub_eq_add_one hm2] at hadj
    rcases hadj with rfl | rfl
    · exact sum_true_subset _ (card_compl_pair (j + 1) (j + 2)) (ft_self_mem j)
    · exact sum_true_subset _ (card_compl_pair (i - 1) i) (ft_succ_mem i)
  · exact sum_true_subset _ (card_compl_pair (i - 1) (i + 1)) fun r hr ↦
      localResolvingFinset_comm (quadTwoGraph m) _ _ ▸ spoke_mem i r hr
  · rw [quadTwoGraph_adj_true_false, finSuccPub_eq_add_one hm2] at hadj
    rcases hadj with rfl | rfl
    · exact sum_true_subset _ (card_compl_pair (i + 1) (i + 2)) fun r hr ↦
        localResolvingFinset_comm (quadTwoGraph m) _ _ ▸ ft_self_mem i r hr
    · exact sum_true_subset _ (card_compl_pair (j - 1) j) fun r hr ↦
        localResolvingFinset_comm (quadTwoGraph m) _ _ ▸ ft_succ_mem j r hr
  · rw [quadTwoGraph_adj_true_true, cycleGraph_adj_iff_eq_sub_or_add hm2] at hadj
    rcases hadj with rfl | rfl
    · refine sum_true_subset _ (rim_four_window_card hm4 (i - 1)).ge fun r hr ↦ ?_
      rw [localResolvingFinset_comm]; have hrm := rim_mem (i - 1) r hr; rwa [sub_add_cancel] at hrm
    · exact sum_true_subset _ (rim_four_window_card hm4 i).ge (rim_mem i)

private lemma quadTwoGraph_dim_ge_six {m : ℕ} (hm : 6 ≤ m) :
    (quadTwoGraph m).localFracMetricDim = (m : ℝ) / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hm2 : 2 ≤ k + 6 := by omega
  refine le_antisymm ?_ ?_
  · have hub := (quadTwoGraph (k + 6)).localFracMetricDim_le_of_isLocalResolvingFun
      (quadTwoGraph_isLocalResolving_ge_six (m := k + 6) (by omega))
    rw [Fintype.sum_option, Fintype.sum_prod_type] at hub
    simp only [Fintype.sum_bool, zero_add, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hub
    linarith
  · rw [← (by simp [div_eq_mul_inv] :
        (∑ _i ∈ (Finset.univ : Finset (Fin (k + 6))), (1 / 4 : ℝ)) = ((k + 6 : ℕ) : ℝ) / 4)]
    refine localFracMetricDim_ge_of_edge_weights Finset.univ
      (fun i ↦ some (i, true)) (fun i ↦ some (i + 1, true)) (fun _ ↦ 1 / 4)
      (fun i _ ↦ ⟨by norm_num, (quadTwoGraph_adj_true_true (k + 6) i (i + 1)).mpr
        (cycleGraph_adj_self_add_one hm2 i)⟩)
      fun w ↦ ?_
    have pack_of_subset : ∀ T : Finset (Fin (k + 6)), T.card ≤ 4 →
        (∀ i, w ∈ (quadTwoGraph (k + 6)).localResolvingFinset
          s(some (i, true), some (i + 1, true)) → i ∈ T) →
        (∑ i ∈ Finset.univ with w ∈ (quadTwoGraph (k + 6)).localResolvingFinset
          s(some (i, true), some (i + 1, true)), (1 / 4 : ℝ)) ≤ 1 := fun T hT hsub ↦ by
      rw [Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun i : Fin (k + 6) ↦ w ∈ (quadTwoGraph
          (k + 6)).localResolvingFinset s(some (i, true), some (i + 1, true))).card : ℝ) ≤ 4 :=
        Nat.cast_le.mpr ((Finset.card_le_card fun i hi ↦
          hsub i (Finset.mem_filter.mp hi).2).trans hT)
      linarith
    have card4 : ∀ a b c d : Fin (k + 6), ({a, b, c, d} : Finset (Fin (k + 6))).card ≤ 4 :=
      fun a b c d ↦ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    open Fin.CommRing in
    rcases w with _ | ⟨j, _ | _⟩
    · refine pack_of_subset ∅ (by simp) fun i hi ↦ ?_
      rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph (k + 6)),
        quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2] at hi
      exact (hi rfl).elim
    · refine pack_of_subset {j - 2, j - 1, j + 1, j + 2} (card4 _ _ _ _) fun i hi ↦ ?_
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph (k + 6)),
        quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2] at hi
      dsimp only at hi; rw [finSuccPub_eq_add_one hm2] at hi
      by_cases hij : i = j
      · subst hij; simp at hi
      · have hnot0 : i ≠ j + 1 := hnot.2.2.1
        have hi1_j : i + 1 ≠ j := fun h ↦ hnot.2.1 (by rw [← h]; ring)
        have hi1_j1 : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
        have ha1 : ¬ ((SimpleGraph.cycleGraph (k + 6)).Adj i j ∨
            (SimpleGraph.cycleGraph (k + 6)).Adj i (j + 1)) := not_or.mpr
          ⟨cycleGraph_not_adj hm2 (fun e ↦ hnot0 (eq_add_of_sub_eq e.symm))
            (fun e ↦ hnot.2.1 (eq_sub_of_add_eq e.symm)),
          cycleGraph_not_adj hm2 (fun e ↦ hnot.2.2.2 (by rw [eq_add_of_sub_eq e.symm]; ring))
            (fun e ↦ hij (add_right_cancel e.symm))⟩
        have ha2 : ¬ ((SimpleGraph.cycleGraph (k + 6)).Adj (i + 1) j ∨
            (SimpleGraph.cycleGraph (k + 6)).Adj (i + 1) (j + 1)) := not_or.mpr
          ⟨cycleGraph_not_adj hm2 (fun e ↦ hij (by rw [e]; ring))
            (fun e ↦ hnot.1 (by rw [e]; ring)),
          cycleGraph_not_adj hm2 (fun e ↦ hnot0 (by rw [← add_sub_cancel_right i 1, ← e]))
            (fun e ↦ hi1_j (add_right_cancel e).symm)⟩
        simp [hij, hnot0, hi1_j, hi1_j1, ha1, ha2] at hi
    · refine pack_of_subset {j - 2, j - 1, j, j + 1} (card4 _ _ _ _) fun i hi ↦ ?_
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [mem_localResolvingFinset_iff_dist (connected_quadTwoGraph (k + 6)),
        quadTwoGraph_dist_true hm2, quadTwoGraph_dist_true hm2] at hi
      dsimp only at hi
      have hji : j ≠ i := fun h ↦ hnot.2.2.1 h.symm
      have hji1 : j ≠ i + 1 := fun h ↦ hnot.2.1 (by rw [h]; ring)
      have ha1 : ¬ (SimpleGraph.cycleGraph (k + 6)).Adj i j :=
        cycleGraph_not_adj hm2 (fun e ↦ hnot.2.2.2 (eq_add_of_sub_eq e.symm))
          (fun e ↦ hnot.2.1 (eq_sub_of_add_eq e.symm))
      have ha2 : ¬ (SimpleGraph.cycleGraph (k + 6)).Adj (i + 1) j :=
        cycleGraph_not_adj hm2 (fun e ↦ hji (by rw [e]; ring)) (fun e ↦ hnot.1 (by rw [e]; ring))
      simp [hji, hji1, ha1, ha2] at hi

/-- Sharp repaired local fractional metric dimension formula for $\mathcal{G}^m(Q_2)$ for all
`m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_quad2 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph quadChordedCycle2 m).localFracMetricDim =
      if m ≤ 5 then 3 / 2 else (m : ℝ) / 4 := by
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmQuadTwoIsoGraph hm)]
  by_cases hm5 : m ≤ 5
  · simp only [hm5, ↓reduceIte]
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl
    · exact quadTwoGraph_three_div_two_of_weights (by omega)
        (fun | none | some (_, true) => 1 | some (_, false) => 0) 2 (by decide)
        (by rintro (_ | ⟨_, _ | _⟩) <;> dsimp <;> omega)
        (fun w hwt u ↦ quadTwoGraph_dist_eq_of_ne_false (by omega) w
          (fun i hi ↦ by subst hi; simp at hwt) u) (by decide) (by decide)
    · exact quadTwoGraph_three_div_two_of_weights (by omega)
        (fun | some (_, false) => 1 | _ => 0) 2 (by decide)
        (by rintro (_ | ⟨_, _ | _⟩) <;> dsimp <;> omega)
        (fun w _ u ↦ quadTwoGraph_dist_eq_small (Or.inl rfl) w u) (by decide) (by decide)
    · exact quadTwoGraph_three_div_two_of_weights (by omega)
        (fun | none => 2 | some (_, true) => 1 | some (_, false) => 0) 4 (by decide)
        (by rintro (_ | ⟨_, _ | _⟩) <;> dsimp <;> omega)
        (fun w hwt u ↦ quadTwoGraph_dist_eq_of_ne_false (by omega) w
          (fun i hi ↦ by subst hi; simp at hwt) u) (by decide) (by decide)
    · exact quadTwoGraph_five_dim
  · simp only [hm5, ↓reduceIte]; exact quadTwoGraph_dim_ge_six (by omega)

/-- Asymptotic formula $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2)) = m / 4$ for all
`m ≥ 6`. -/
theorem localFracMetricDim_rotSymm_quad2_of_ge_six {m : ℕ} (hm : 6 ≤ m) :
    (rotSymmGraph quadChordedCycle2 m).localFracMetricDim = (m : ℝ) / 4 := by
  rw [localFracMetricDim_rotSymm_quad2 (by omega)]; simp [show ¬ m ≤ 5 by omega]

end QuadrilateralDimension

/-! ### 2. Table 8 Quadrilateral Unboundedness (``) -/

section QuadrilateralAsymptotics

/-- Unbounded asymptotic growth $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_1)) \to \infty$ as
$m \to \infty$. -/
theorem localFracMetricDim_rotSymm_quad1_tendsto_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (rotSymmGraph quadChordedCycle1 m).localFracMetricDim)
      Filter.atTop Filter.atTop := by
  refine (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  rw [localFracMetricDim_rotSymm_quad1 (by omega)]
  simp [show m ≠ 2 by omega]

/-- Unbounded asymptotic growth $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2)) \to \infty$ as
$m \to \infty$. -/
theorem localFracMetricDim_rotSymm_quad2_tendsto_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (rotSymmGraph quadChordedCycle2 m).localFracMetricDim)
      Filter.atTop Filter.atTop := by
  refine (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 6] with m hm
  exact (localFracMetricDim_rotSymm_quad2_of_ge_six hm).symm

end QuadrilateralAsymptotics

end Papers.arxiv_2105_07808
