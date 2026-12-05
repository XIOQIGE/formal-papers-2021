module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Yakun Zhao, Yijun Cui,
   "Freiman $t$-spread principal Borel ideals", arXiv:2107.05435,
   https://arxiv.org/abs/2107.05435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Guangjun Zhu, Yakun Zhao, and Yijun Cui
- Title: "Freiman t-spread principal Borel ideals"
- Source: arXiv:2107.05435 (v1), https://arxiv.org/abs/2107.05435
- Copyright (c) 2021 Guangjun Zhu, Yakun Zhao, and Yijun Cui. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted/modified from the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original authors/licensor.
-/

public import PaperLib.RingTheory.SortableIdeal.Freiman
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting
public import PaperLib.RingTheory.SortableIdeal.TSpread
public import Papers.arxiv_2107_05435.ShiftMap

import Papers.arxiv_2107_05435.BorelSortedGraph
import Papers.arxiv_2107_05435.ZeroStartChordal

/-!
# Complete Classification of Freiman `t`-Spread Principal Borel Ideals

For a `t`-spread variable tuple `idx : Fin d → Fin n` (`1 ≤ d`, `1 ≤ t`) and its monic monomial
`u = tupleMonomial K idx` in `MvPolynomial (Fin n) K` over a field `K`, this module establishes the
complete ideal-level `MvPolynomial.IsFreimanIdeal` classification of `t`-spread principal Borel
ideals `B_t(u)` from Guangjun Zhu, Yakun Zhao, and Yijun Cui, *"Freiman `t`-spread principal Borel
ideals"* (`arXiv:2107.05435v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph`: Herzog–Zhu
  chordality equivalence specialized to positive-degree `t`-spread principal Borel ideals over `K`.
- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_X`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_fin_one`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_one`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_eq_mul`: degree-`1` and
  minimal-prefix Freiman sufficiency theorems.
- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_one_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_of_two_le_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff`,
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_intro_degTwo_counterexample`,
  `Papers.arxiv_2107_05435.not_forall_intro_degTwo_unrepaired`: degree-`2` Freiman
  classifications (`t = 1`, `2 ≤ t`, and unified `1 ≤ t`) and counterexample witnesses for the
  `t = 1` boundary case.
- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_eq_mul_add_one`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_add_one_last_add_two`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff`,
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_of_two_le_zero`: degree `d ≥ 3`
  Freiman theorems for initial index `(idx 0).val = 1` and `(idx 0).val ≥ 2`.
- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_shiftTSpreadTuple_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tSpreadShiftAlgHom_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`:
  variable-shift Freiman invariance (`2 ≤ d`) and degree `d ≥ 3` Freiman classifications for
  `(idx 0).val = 0`.
- `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tupleMonomial_iff`: unified master
  classification of Freiman `t`-spread principal Borel ideals across all `1 ≤ d` and `1 ≤ t`,
  accompanied by concrete intended-domain witnesses over `ℚ`.

## Source correspondence

Cites `main.tex` (`arXiv:2107.05435v1`; 1-based paper indices
`i_{k+1} ∈ {1, …, n}` correspond to 0-based `(idx k).val + 1` in `Fin n`):

- `` (combined with Ene–Herzog–Qureshi sortability):
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph`.
- Introduction classification summary (``, lines 345–366):
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_one`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff`,
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_of_two_le_zero`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tupleMonomial_iff`.
- Degree-`1` discussion (`main.tex`, lines 348, 426):
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_X`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_fin_one`.
- ``: `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_eq_mul`.
- `` (Section 2):
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_one_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_of_two_le_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_iff`.
- ``: `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_eq_mul_add_one`.
- ``:
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_add_one_last_add_two`.
- ``: `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff`,
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_of_two_le_zero`.
- ``: `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_shiftTSpreadTuple_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tSpreadShiftAlgHom_iff`.
- ``:
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`.

## Formalization Notes

- Statement discrepancy in the Introduction summary (``, item `(2)`): item `(2)`
  writes that for `d = 2`, `B_t(u)` is Freiman iff `i_1 ≤ 2`, or `i_1 = 3` and `i_2 = t + 3`,
  omitting the condition `t ≥ 2` on the second disjunct that is stated and proved in Section 2's
  degree-`2` theorem (`(a)` and `(b)`). For `t = 1` and `u = x_3 x_4` (`idx = ![2, 3]`), `B_1(u)` is
  not Freiman, as formalized in
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_intro_degTwo_counterexample` and
  `Papers.arxiv_2107_05435.not_forall_intro_degTwo_unrepaired`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05435

open MvPolynomial

/-! ### 1. Ideal-level Freiman characterizations over an arbitrary field -/

section FreimanClassification

variable {K : Type*} [Field K]

/-- **Herzog–Zhu chordality equivalence for `t`-spread principal Borel ideals.** Over any field `K`,
for `1 ≤ d`, any `t : ℕ`, and any `t`-spread variable tuple `idx : Fin d → Fin n`, the `t`-spread
principal Borel ideal `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if its
sorted graph is chordal. -/
theorem isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph
    {d n t : ℕ} (hd : 1 ≤ d) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (sortedGraph (tSpreadBorel t (tupleMonomial K idx))).IsChordal :=
  (isSortableIdeal_tSpreadBorel_tupleMonomial hd hidx).isFreimanIdeal_iff_isChordal_sortedGraph

/-- Over any field `K`, for every `t : ℕ` and every degree-`1` tuple `idx : Fin 1 → Fin n`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_fin_one {n : ℕ} (t : ℕ) (idx : Fin 1 → Fin n) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph le_rfl
    (Fin.isTSpreadTuple_fin_one t idx)).mpr (isChordal_sortedGraph_tSpreadBorel_fin_one t idx)

/-- Over any field `K`, for every `t : ℕ` and every variable index `i : Fin n`, the linear
principal Borel ideal `tSpreadBorel t (X i)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_X {n : ℕ} (t : ℕ) (i : Fin n) :
    IsFreimanIdeal (tSpreadBorel t (X i : MvPolynomial (Fin n) K)) := by
  have hu : tupleMonomial K (fun _ : Fin 1 ↦ i) = (X i : MvPolynomial (Fin n) K) := by
    rw [tupleMonomial_def, Fin.prod_univ_one]
  rw [← hu]
  exact isFreimanIdeal_tSpreadBorel_fin_one t _

/-- Over any field `K`, if `d = 1`, then `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal
for every `t : ℕ` and `t`-spread tuple `idx : Fin d → Fin n`. -/
theorem isFreimanIdeal_tSpreadBorel_of_deg_eq_one {d n t : ℕ} (hd : d = 1)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) := by
  rw [isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx]
  subst hd
  exact isChordal_sortedGraph_tSpreadBorel_fin_one t idx

/-- Over any field `K`, if `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` matches
the minimal `t`-spread prefix `(idx k).val = k.val * t` for all `k.val < d - 1`, then
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_of_init_eq_mul {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph hd hidx).mpr
    (isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul hd ht hidx hinit)

/-- **Degree-`2` Freiman classification for `t = 1`.** Over any field `K`, for `t = 1` and a
`t`-spread tuple `idx : Fin 2 → Fin n`, `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal
if and only if `(idx 0).val ≤ 1`. -/
theorem isFreimanIdeal_tSpreadBorel_degTwo_one_iff {n t : ℕ} (ht : t = 1)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔ (idx 0).val ≤ 1 :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_degTwo_one_iff ht hidx)

/-- **Degree-`2` Freiman classification for `2 ≤ t`.** Over any field `K`, for `2 ≤ t` and a
`t`-spread tuple `idx : Fin 2 → Fin n`, `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal
if and only if `(idx 0).val ≤ 1`, or `(idx 0).val = 2` and `(idx 1).val = t + 2`. -/
theorem isFreimanIdeal_tSpreadBorel_degTwo_of_two_le_iff {n t : ℕ} (ht : 2 ≤ t)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (idx 0).val ≤ 1 ∨ ((idx 0).val = 2 ∧ (idx 1).val = t + 2) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_degTwo_of_two_le_iff ht hidx)

/-- **Unified degree-`2` Freiman classification (`1 ≤ t`).** Over any field `K`, for `1 ≤ t` and a
`t`-spread tuple `idx : Fin 2 → Fin n`, `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal
if and only if `(idx 0).val ≤ 1`, or `2 ≤ t`, `(idx 0).val = 2`, and `(idx 1).val = t + 2`. -/
theorem isFreimanIdeal_tSpreadBorel_degTwo_iff {n t : ℕ} (ht : 1 ≤ t)
    {idx : Fin 2 → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (idx 0).val ≤ 1 ∨ (2 ≤ t ∧ (idx 0).val = 2 ∧ (idx 1).val = t + 2) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_degTwo_iff ht hidx)

/-- Degree-`2` Freiman classification stated for arbitrary `d` under `hd : d = 2` and `1 ≤ t`. -/
theorem isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff {d n t : ℕ} (hd : d = 2) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (idx ⟨0, by omega⟩).val ≤ 1 ∨
        (2 ≤ t ∧ (idx ⟨0, by omega⟩).val = 2 ∧ (idx ⟨1, by omega⟩).val = t + 2) := by
  subst hd
  exact isFreimanIdeal_tSpreadBorel_degTwo_iff ht hidx

end FreimanClassification

/-! ### 2. Boundary counterexample for Introduction item `(2)` -/

section DegreeTwoErratum

/-- **Boundary counterexample at `d = 2`, `t = 1`.** Over any field `K`, the tuple
`![2, 3] : Fin 2 → Fin 4` (`u = x_3 x_4` in 1-based indexing) is `1`-spread with initial index `2`
and second index `1 + 2`, yet `tSpreadBorel 1 (tupleMonomial K ![2, 3])` is not a Freiman ideal. -/
theorem not_isFreimanIdeal_tSpreadBorel_intro_degTwo_counterexample (K : Type*) [Field K] :
    Fin.IsTSpreadTuple 1 (![2, 3] : Fin 2 → Fin 4) ∧
      ((![2, 3] : Fin 2 → Fin 4) 0).val = 2 ∧
      ((![2, 3] : Fin 2 → Fin 4) 1).val = 1 + 2 ∧
      ¬ IsFreimanIdeal (tSpreadBorel 1 (tupleMonomial K (![2, 3] : Fin 2 → Fin 4))) := by
  have hsp : Fin.IsTSpreadTuple 1 (![2, 3] : Fin 2 → Fin 4) :=
    Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
  refine ⟨hsp, rfl, rfl, ?_⟩
  rw [isFreimanIdeal_tSpreadBorel_degTwo_one_iff rfl hsp]
  decide

/-- Refutation over any field `K` of the unqualified degree-`2` equivalence omitting `2 ≤ t` on the
`(idx 0).val = 2 ∧ (idx 1).val = t + 2` branch. -/
theorem not_forall_intro_degTwo_unrepaired (K : Type*) [Field K] :
    ¬ (∀ (t : ℕ), 1 ≤ t → ∀ (idx : Fin 2 → Fin 4), Fin.IsTSpreadTuple t idx →
      (IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
        (idx 0).val ≤ 1 ∨ ((idx 0).val = 2 ∧ (idx 1).val = t + 2))) := by
  intro hall
  obtain ⟨hsp, h0, h1, hnot⟩ := not_isFreimanIdeal_tSpreadBorel_intro_degTwo_counterexample K
  exact hnot ((hall 1 le_rfl (![2, 3] : Fin 2 → Fin 4) hsp).mpr (Or.inr ⟨h0, h1⟩))

end DegreeTwoErratum

/-! ### 3. Higher-degree classifications and unified master theorem -/

section HigherDegreeFreiman

variable {K : Type*} [Field K]

/-- Over any field `K`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` satisfies
`(idx k).val = k.val * t + 1` for every `k : Fin d`, then `tSpreadBorel t (tupleMonomial K idx)` is
a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_of_eq_mul_add_one {d n t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hu : ∀ k : Fin d, (idx k).val = k.val * t + 1) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).mpr
    (isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one hd ht hidx hu)

/-- Over any field `K`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` satisfies
`(idx k).val = k.val * t + 1` for `k.val < d - 1` and `(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`,
then `tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_of_init_add_one_last_add_two {d n t : ℕ} (hd : 3 ≤ d)
    (ht : 1 ≤ t) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (hinit : ∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1)
    (hlast : (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).mpr
    (isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two hd ht hidx hinit hlast)

/-- **Freiman classification for `3 ≤ d` and `(idx 0).val = 1`.** Over any field `K`, for `3 ≤ d`,
`1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` with `(idx ⟨0, _⟩).val = 1`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if `(idx k).val =
k.val * t + 1` for all `k : Fin d`, or `(idx k).val = k.val * t + 1` for `k.val < d - 1` and
`(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`. -/
theorem isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff {d n t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 1) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (∀ k : Fin d, (idx k).val = k.val * t + 1) ∨
      ((∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff hd ht hidx h0)

/-- Over any field `K`, if `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` satisfies
`2 ≤ (idx ⟨0, _⟩).val`, then `tSpreadBorel t (tupleMonomial K idx)` is not a Freiman ideal. -/
theorem not_isFreimanIdeal_tSpreadBorel_of_two_le_zero {d n t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : 2 ≤ (idx ⟨0, by omega⟩).val) :
    ¬ IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) :=
  mt (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).mp
    (not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero hd ht hidx h0)

/-- **Variable-shift Freiman invariance on tuples (`2 ≤ d`).** Over any field `K`, for `2 ≤ d`,
`1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin (n + t)` with `(idx ⟨0, _⟩).val = 0`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if
`tSpreadBorel t (tupleMonomial K (shiftTSpreadTuple _ ht hidx h0))` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_shiftTSpreadTuple_iff {d n t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      IsFreimanIdeal
        (tSpreadBorel t (tupleMonomial K (shiftTSpreadTuple (by omega) ht hidx h0))) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans <|
    (isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff (by omega) ht hidx h0).trans <|
      (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega)
        (isTSpreadTuple_shiftTSpreadTuple (by omega) ht hidx h0)).symm

/-- **Variable-shift Freiman invariance under `φ_t` (`2 ≤ d`).** Over any field `K`, for `2 ≤ d`,
`1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin (n + t)` with `(idx ⟨0, _⟩).val = 0`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if
`tSpreadBorel t (tSpreadShiftAlgHom K n t (tupleMonomial K idx))` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_tSpreadShiftAlgHom_iff {d n t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      IsFreimanIdeal (tSpreadBorel t (tSpreadShiftAlgHom K n t (tupleMonomial K idx))) := by
  rw [tSpreadShiftAlgHom_tupleMonomial (by omega) ht hidx h0]
  exact isFreimanIdeal_tSpreadBorel_shiftTSpreadTuple_iff hd ht hidx h0

/-- **Unified Freiman classification for `3 ≤ d` and `(idx 0).val = 0` (`1 ≤ t`).** Over any field
`K`, for `3 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` with `(idx ⟨0, _⟩).val = 0`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if the recursive arithmetic
conditions of `isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff` hold. -/
theorem isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_iff {d n t : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
            (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
        (2 ≤ t ∧ (∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
        (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff hd ht hidx h0)

/-- **Freiman classification for `3 ≤ d`, `(idx 0).val = 0`, and `t = 1`.** Over any field `K`, for
`3 ≤ d`, `t = 1`, and a `t`-spread tuple `idx : Fin d → Fin n` with `(idx ⟨0, _⟩).val = 0`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if either `(idx k).val =
k.val * t` for `k.val < d - 2` with `(idx ⟨d - 2, _⟩).val ∈ {(d - 2) * t, (d - 2) * t + 1}`, or
there exists `1 ≤ p ≤ d - 3` splitting the `k.val * t` prefix from the `k.val * t + 1` middle
segment with `(idx ⟨d - 1, _⟩).val ∈ {(d - 1) * t + 1, (d - 1) * t + 2}`. -/
theorem isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff {d n t : ℕ} (hd : 3 ≤ d)
    (ht : t = 1) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      ((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
        ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
        (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff hd ht hidx h0)

/-- **Freiman classification for `3 ≤ d`, `(idx 0).val = 0`, and `2 ≤ t`.** Over any field `K`, for
`3 ≤ d`, `2 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin n` with `(idx ⟨0, _⟩).val = 0`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if either `(idx k).val =
k.val * t` for `k.val < d - 2` with `(idx ⟨d - 2, _⟩).val ∈ {(d - 2) * t, (d - 2) * t + 1}` or with
`(idx ⟨d - 2, _⟩).val = (d - 2) * t + 2` and `(idx ⟨d - 1, _⟩).val = (d - 1) * t + 2`, or there
exists `1 ≤ q ≤ d - 3` splitting the `k.val * t` prefix from the `k.val * t + 1` middle segment with
`(idx ⟨d - 1, _⟩).val ∈ {(d - 1) * t + 1, (d - 1) * t + 2}`. -/
theorem isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff {d n t : ℕ} (hd : 3 ≤ d)
    (ht : 2 ≤ t) {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (h0 : (idx ⟨0, by omega⟩).val = 0) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
            (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
        ((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
          (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
      (∃ q : ℕ, 1 ≤ q ∧ q ≤ d - 3 ∧
        (∀ k : Fin d, k.val < q → (idx k).val = k.val * t) ∧
        (∀ k : Fin d, q ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
        ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
          (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) :=
  (isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph (by omega) hidx).trans
    (isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_of_two_le_iff hd ht hidx h0)

/-- **Complete classification of Freiman `t`-spread principal Borel ideals (`1 ≤ d`, `1 ≤ t`).**
Over any field `K`, for `1 ≤ d`, `1 ≤ t`, and any `t`-spread variable tuple `idx : Fin d → Fin n`,
`tSpreadBorel t (tupleMonomial K idx)` is a Freiman ideal if and only if one of the five mutually
exclusive positive regimes `(d = 1)`, `(d = 2)`, `(3 ≤ d, (idx 0).val = 0, t = 1)`,
`(3 ≤ d, (idx 0).val = 0, 2 ≤ t)`, or `(3 ≤ d, (idx 0).val = 1)` holds (with all `3 ≤ d`,
`(idx 0).val ≥ 2` ideals excluded). -/
theorem isFreimanIdeal_tSpreadBorel_tupleMonomial_iff {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsFreimanIdeal (tSpreadBorel t (tupleMonomial K idx)) ↔
      d = 1 ∨
      (d = 2 ∧ ((idx ⟨0, hd⟩).val ≤ 1 ∨
        (2 ≤ t ∧ (idx ⟨0, hd⟩).val = 2 ∧ (idx ⟨d - 1, by omega⟩).val = t + 2))) ∨
      (3 ≤ d ∧ (idx ⟨0, hd⟩).val = 0 ∧ t = 1 ∧
        (((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
            ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
              (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
          (∃ p : ℕ, 1 ≤ p ∧ p ≤ d - 3 ∧
            (∀ k : Fin d, k.val < p → (idx k).val = k.val * t) ∧
            (∀ k : Fin d, p ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
            ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
              (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)))) ∨
      (3 ≤ d ∧ (idx ⟨0, hd⟩).val = 0 ∧ 2 ≤ t ∧
        ((((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
              ((idx ⟨d - 2, by omega⟩).val = (d - 2) * t ∨
                (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 1)) ∨
            ((∀ k : Fin d, k.val < d - 2 → (idx k).val = k.val * t) ∧
              (idx ⟨d - 2, by omega⟩).val = (d - 2) * t + 2 ∧
              (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)) ∨
          (∃ q : ℕ, 1 ≤ q ∧ q ≤ d - 3 ∧
            (∀ k : Fin d, k.val < q → (idx k).val = k.val * t) ∧
            (∀ k : Fin d, q ≤ k.val → k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
            ((idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 1 ∨
              (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2)))) ∨
      (3 ≤ d ∧ (idx ⟨0, hd⟩).val = 1 ∧
        ((∀ k : Fin d, (idx k).val = k.val * t + 1) ∨
          ((∀ k : Fin d, k.val < d - 1 → (idx k).val = k.val * t + 1) ∧
            (idx ⟨d - 1, by omega⟩).val = (d - 1) * t + 2))) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with hd1 | hd2 | hd3
  · refine iff_of_true (isFreimanIdeal_tSpreadBorel_of_deg_eq_one hd1 hidx) (Or.inl hd1)
  · subst hd2
    rw [isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff rfl ht hidx]
    simp
  · have hd_ne1 : d ≠ 1 := by omega
    have hd_ne2 : d ≠ 2 := by omega
    rcases (by omega : (idx ⟨0, hd⟩).val = 0 ∨ (idx ⟨0, hd⟩).val = 1 ∨
        2 ≤ (idx ⟨0, hd⟩).val) with h0 | h1 | h2
    · rcases eq_or_lt_of_le ht with rfl | ht2
      · rw [isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff hd3 rfl hidx h0]
        simp [hd3, hd_ne1, hd_ne2, h0]
      · have ht2' : 2 ≤ t := ht2
        have ht_ne1 : t ≠ 1 := by omega
        rw [isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff hd3 ht2' hidx h0]
        simp [hd3, hd_ne1, hd_ne2, h0, ht2', ht_ne1]
    · rw [isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff hd3 ht hidx h1]
      simp [hd3, hd_ne1, hd_ne2, h1]
    · refine iff_of_false (not_isFreimanIdeal_tSpreadBorel_of_two_le_zero hd3 ht hidx h2) ?_
      have hne0 : (idx ⟨0, hd⟩).val ≠ 0 := by omega
      have hne1 : (idx ⟨0, hd⟩).val ≠ 1 := by omega
      simp [hd_ne1, hd_ne2, hne0, hne1]

end HigherDegreeFreiman

/-! ### 4. Concrete intended-domain witnesses over `ℚ` -/

section RationalWitnesses

/-- Concrete degree-`2`, `2`-spread positive witness over `ℚ`: for `idx = ![2, 4] : Fin 2 → Fin 5`
(`u = x_3 x_5` in 1-based indexing), `tSpreadBorel 2 (tupleMonomial ℚ idx)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_degTwo_two_witness :
    IsFreimanIdeal (tSpreadBorel 2 (tupleMonomial ℚ (![2, 4] : Fin 2 → Fin 5))) := by
  have hsp : Fin.IsTSpreadTuple 2 (![2, 4] : Fin 2 → Fin 5) :=
    Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
  exact (isFreimanIdeal_tSpreadBorel_degTwo_of_two_le_iff le_rfl hsp).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Concrete degree-`3`, `2`-spread positive witness over `ℚ` exercising the `2 ≤ t` special branch
`(idx 1).val = 4 = t + 2`, `(idx 2).val = 6 = 2t + 2` (`idx = ![0, 4, 6] : Fin 3 → Fin 7`,
`u = x_1 x_5 x_7`). -/
theorem isFreimanIdeal_tSpreadBorel_degThree_two_special_witness :
    IsFreimanIdeal (tSpreadBorel 2 (tupleMonomial ℚ (![0, 4, 6] : Fin 3 → Fin 7))) := by
  have hsp : Fin.IsTSpreadTuple 2 (![0, 4, 6] : Fin 3 → Fin 7) :=
    Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
  refine (isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff le_rfl le_rfl hsp rfl).mpr
    (Or.inl (Or.inr ⟨fun k hk ↦ ?_, rfl, rfl⟩))
  have hk0 : k = 0 := Fin.ext (by dsimp; omega)
  subst hk0
  rfl

/-- Concrete degree-`4`, `2`-spread positive witness over `ℚ` exercising the split-prefix chain
branch at `q = 1` (`idx = ![0, 3, 5, 8] : Fin 4 → Fin 9`, `u = x_1 x_4 x_6 x_9`). -/
theorem isFreimanIdeal_tSpreadBorel_degFour_two_chain_witness :
    IsFreimanIdeal (tSpreadBorel 2 (tupleMonomial ℚ (![0, 3, 5, 8] : Fin 4 → Fin 9))) := by
  have hsp : Fin.IsTSpreadTuple 2 (![0, 3, 5, 8] : Fin 4 → Fin 9) :=
    Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
  refine (isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff (by omega) le_rfl hsp rfl).mpr
    (Or.inr ⟨1, le_rfl, le_rfl, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_, Or.inr rfl⟩)
  · have hk0 : k = 0 := Fin.ext (by dsimp; omega)
    subst hk0
    rfl
  · fin_cases k <;> simp at hk1 hk2 ⊢

/-- Concrete degree-`4`, `2`-spread negative witness over `ℚ`: for
`idx = ![2, 4, 6, 8] : Fin 4 → Fin 10` (`u = x_3 x_5 x_7 x_9`),
`tSpreadBorel 2 (tupleMonomial ℚ idx)` is not a Freiman ideal. -/
theorem not_isFreimanIdeal_tSpreadBorel_degFour_two_witness :
    ¬ IsFreimanIdeal (tSpreadBorel 2 (tupleMonomial ℚ (![2, 4, 6, 8] : Fin 4 → Fin 10))) := by
  have hsp : Fin.IsTSpreadTuple 2 (![2, 4, 6, 8] : Fin 4 → Fin 10) :=
    Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
  exact not_isFreimanIdeal_tSpreadBorel_of_two_le_zero (by omega) (by omega) hsp (by decide)

end RationalWitnesses

end Papers.arxiv_2107_05435
