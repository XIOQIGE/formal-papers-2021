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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting

/-!
# Variable-Shift Homomorphism and Sorted-Graph Isomorphism for `t`-Spread Principal Borel Ideals

For `1 ≤ d`, `1 ≤ t`, and a `t`-spread variable tuple `idx : Fin d → Fin (n + t)` whose initial
entry satisfies `(idx ⟨0, hd⟩).val = 0` (corresponding to `x_1 x_{i_2} ⋯ x_{i_d}` in 1-based paper
indexing), every minimal monomial generator of the `t`-spread principal Borel ideal
`B_t(tupleMonomial R idx)` in `MvPolynomial (Fin (n + t)) R` begins with `X 0` and has all
subsequent variable indices at least `t`. Dropping `X 0` and shifting all remaining indices down by
`t` defines both:

1. the tuple shift `shiftTSpreadTuple : Fin (d - 1) → Fin n`, which preserves `t`-spreadness, and
2. the `R`-algebra homomorphism `tSpreadShiftAlgHom R n t` from `MvPolynomial (Fin (n + t)) R` to
   `MvPolynomial (Fin n) R` sending `X m` to `1` for `m.val < t` and to `X ⟨m.val - t, _⟩` for
   `t ≤ m.val`, which maps `tupleMonomial R idx` to
   `tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)`.

Over any nontrivial commutative semiring `R`, this variable shift induces canonical simple-graph
isomorphisms `tSpreadBorelSortedGraphShiftTupleIso` and `tSpreadBorelSortedGraphShiftIso` between
the sorted graph of `tSpreadBorel t (tupleMonomial R idx)` and the sorted graphs of
`tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0))` and
`tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx))`, and therefore preserves and
reflects chordality (`SimpleGraph.IsChordal`).

## Main declarations

- `Papers.arxiv_2107_05435.val_succ_sub_lt_of_isTSpreadTuple`,
  `Papers.arxiv_2107_05435.shiftTSpreadTuple`,
  `Papers.arxiv_2107_05435.val_shiftTSpreadTuple`,
  `Papers.arxiv_2107_05435.val_shiftTSpreadTuple_add`,
  `Papers.arxiv_2107_05435.isTSpreadTuple_shiftTSpreadTuple`: variable-index shift
  `Fin (d - 1) → Fin n` on `t`-spread tuples starting at `0` and preservation of
  `Fin.IsTSpreadTuple`.
- `Papers.arxiv_2107_05435.tSpreadShiftAlgHom`,
  `Papers.arxiv_2107_05435.tSpreadShiftAlgHom_X_of_lt`,
  `Papers.arxiv_2107_05435.tSpreadShiftAlgHom_X_of_le`,
  `Papers.arxiv_2107_05435.tSpreadShiftAlgHom_tupleMonomial`: the variable-shift `R`-algebra
  homomorphism `φ_t` and its action on `MvPolynomial.tupleMonomial`.
- `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphShiftTupleIso`,
  `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphShiftIso`: canonical sorted-graph isomorphisms
  induced by `shiftTSpreadTuple` and `tSpreadShiftAlgHom`.
- `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_tSpreadShiftAlgHom_iff`: chordality
  invariance of sorted graphs under `shiftTSpreadTuple` and `tSpreadShiftAlgHom`, together with
  concrete degree-`3` and degree-`1` benchmark evaluations.

## Source correspondence

Cites `main.tex` (`arXiv:2107.05435v1`, Section 2; 1-based paper
indices `i_{k+1} ∈ {1, …, n + t}` correspond to 0-based `(idx k).val + 1` in `Fin (n + t)`):

- ``: `Papers.arxiv_2107_05435.shiftTSpreadTuple`,
  `Papers.arxiv_2107_05435.isTSpreadTuple_shiftTSpreadTuple`,
  `Papers.arxiv_2107_05435.tSpreadShiftAlgHom`,
  `Papers.arxiv_2107_05435.tSpreadShiftAlgHom_tupleMonomial`,
  `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphShiftTupleIso`,
  `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphShiftIso`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_tSpreadShiftAlgHom_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_05435

open MvPolynomial

/-! ### 1. Variable-index shift on `t`-spread tuples -/

/-- Every positive-position entry `idx ⟨k.val + 1, _⟩` (`k : Fin (d - 1)`) of a `t`-spread tuple
`idx : Fin d → Fin (n + t)` (`1 ≤ d`, `1 ≤ t`, `(idx ⟨0, hd⟩).val = 0`) satisfies
`(idx ⟨k.val + 1, _⟩).val - t < n`. -/
theorem val_succ_sub_lt_of_isTSpreadTuple {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (k : Fin (d - 1)) :
    (idx ⟨k.val + 1, by omega⟩).val - t < n := by
  have hk : k.val < d - 1 := k.isLt
  let j₁ : Fin d := ⟨1, by omega⟩
  let j : Fin d := ⟨k.val + 1, by omega⟩
  have hgap : (idx ⟨0, hd⟩).val + t ≤ (idx j₁).val := hidx.add_le_of_succ rfl
  have hmono : (idx j₁).val ≤ (idx j).val :=
    Fin.le_def.mp ((hidx.strictMono ht).monotone (Fin.le_def.mpr (by dsimp [j₁, j]; omega)))
  have hlt : (idx j).val < n + t := (idx j).isLt
  change (idx j).val - t < n
  omega

/-- For `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple `idx : Fin d → Fin (n + t)` with
`(idx ⟨0, hd⟩).val = 0`, `shiftTSpreadTuple` drops the initial `0` entry and subtracts `t` from
each remaining coordinate to form a tuple `Fin (d - 1) → Fin n`. -/
@[expose]
def shiftTSpreadTuple {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) : Fin (d - 1) → Fin n :=
  fun k ↦ ⟨(idx ⟨k.val + 1, by omega⟩).val - t, val_succ_sub_lt_of_isTSpreadTuple hd ht hidx h0 k⟩

/-- Definitional unfolding of `shiftTSpreadTuple`. -/
lemma shiftTSpreadTuple_def {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    shiftTSpreadTuple hd ht hidx h0 =
      fun k ↦ ⟨(idx ⟨k.val + 1, by omega⟩).val - t,
        val_succ_sub_lt_of_isTSpreadTuple hd ht hidx h0 k⟩ := by rfl

@[simp, grind =]
theorem val_shiftTSpreadTuple {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) (k : Fin (d - 1)) :
    (shiftTSpreadTuple hd ht hidx h0 k).val = (idx ⟨k.val + 1, by omega⟩).val - t := by rfl

/-- Adding `t` to `(shiftTSpreadTuple hd ht hidx h0 k).val` recovers
`(idx ⟨k.val + 1, _⟩).val`. -/
theorem val_shiftTSpreadTuple_add {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (k : Fin (d - 1)) :
    (shiftTSpreadTuple hd ht hidx h0 k).val + t = (idx ⟨k.val + 1, by omega⟩).val := by
  have hle : (k.val + 1) * t ≤ (idx ⟨k.val + 1, by omega⟩).val :=
    hidx.mul_le_val ⟨k.val + 1, by omega⟩
  have ht_le : t ≤ (k.val + 1) * t := Nat.le_mul_of_pos_left t (by omega)
  rw [val_shiftTSpreadTuple]
  omega

/-- Shifting a `t`-spread tuple `idx : Fin d → Fin (n + t)` (`1 ≤ d`, `1 ≤ t`) with
`(idx ⟨0, hd⟩).val = 0` produces a `t`-spread tuple `Fin (d - 1) → Fin n`. -/
theorem isTSpreadTuple_shiftTSpreadTuple {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    Fin.IsTSpreadTuple t (shiftTSpreadTuple hd ht hidx h0) := by
  refine Fin.isTSpreadTuple_iff_forall_succ.mpr fun k₁ k₂ hk ↦ ?_
  let j₁ : Fin d := ⟨k₁.val + 1, by omega⟩
  let j₂ : Fin d := ⟨k₂.val + 1, by omega⟩
  have hgap : (idx j₁).val + t ≤ (idx j₂).val := hidx.add_le_of_succ (by dsimp [j₁, j₂]; omega)
  have ht_le : t ≤ (idx j₁).val :=
    le_trans (Nat.le_mul_of_pos_left t (by dsimp [j₁]; omega)) (hidx.mul_le_val j₁)
  rw [val_shiftTSpreadTuple, val_shiftTSpreadTuple]
  change (idx j₁).val - t + t ≤ (idx j₂).val - t
  omega

private def unshiftTSpreadTuple {n t : ℕ} (d : ℕ) (ht : 1 ≤ t)
    (w' : Fin (d - 1) → Fin n) (j : Fin d) : Fin (n + t) :=
  if hj : j.val = 0 then ⟨0, by omega⟩
  else ⟨(w' ⟨j.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj) j.isLt⟩).val + t,
    by omega⟩

private lemma val_unshiftTSpreadTuple_of_eq_zero {d n t : ℕ} (ht : 1 ≤ t)
    (w' : Fin (d - 1) → Fin n) {j : Fin d} (hj0 : j.val = 0) :
    (unshiftTSpreadTuple d ht w' j).val = 0 := by
  simp [unshiftTSpreadTuple, hj0]

private lemma val_unshiftTSpreadTuple_of_ne_zero {d n t : ℕ} (ht : 1 ≤ t)
    (w' : Fin (d - 1) → Fin n) {j : Fin d} (hj0 : j.val ≠ 0) :
    (unshiftTSpreadTuple d ht w' j).val =
      (w' ⟨j.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj0) j.isLt⟩).val + t := by
  simp [unshiftTSpreadTuple, hj0]

private lemma val_unshiftTSpreadTuple_succ {d n t : ℕ} (ht : 1 ≤ t)
    (w' : Fin (d - 1) → Fin n) (k : Fin (d - 1)) :
    (unshiftTSpreadTuple d ht w' ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val = (w' k).val + t :=
  by simp [unshiftTSpreadTuple]

private lemma isTSpreadTuple_unshiftTSpreadTuple {d n t : ℕ} (ht : 1 ≤ t)
    {w' : Fin (d - 1) → Fin n} (hw' : Fin.IsTSpreadTuple t w') :
    Fin.IsTSpreadTuple t (unshiftTSpreadTuple d ht w') := by
  refine Fin.isTSpreadTuple_iff_forall_succ.mpr fun j₁ j₂ hj ↦ ?_
  have hj₂_ne : j₂.val ≠ 0 := by omega
  by_cases hj₁ : j₁.val = 0
  · rw [val_unshiftTSpreadTuple_of_eq_zero ht w' hj₁,
      val_unshiftTSpreadTuple_of_ne_zero ht w' hj₂_ne]
    omega
  · rw [val_unshiftTSpreadTuple_of_ne_zero ht w' hj₁,
      val_unshiftTSpreadTuple_of_ne_zero ht w' hj₂_ne]
    have hgap := hw'.add_le_of_succ
      (j₁ := ⟨j₁.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj₁) j₁.isLt⟩)
      (j₂ := ⟨j₂.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj₂_ne) j₂.isLt⟩)
      (by dsimp; omega)
    omega

private lemma unshiftTSpreadTuple_shiftTSpreadTuple {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {w : Fin d → Fin (n + t)} (hw : Fin.IsTSpreadTuple t w) (hw0 : (w ⟨0, hd⟩).val = 0) :
    unshiftTSpreadTuple d ht (shiftTSpreadTuple hd ht hw hw0) = w := by
  ext j
  by_cases hj0 : j.val = 0
  · have hj : j = ⟨0, hd⟩ := Fin.ext hj0
    rw [val_unshiftTSpreadTuple_of_eq_zero ht _ hj0, hj, hw0]
  · rw [val_unshiftTSpreadTuple_of_ne_zero ht _ hj0, val_shiftTSpreadTuple_add]
    exact congrArg Fin.val (congrArg w (Fin.ext (by dsimp; omega)))

private lemma unshiftTSpreadTuple_le_iff {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (w' : Fin (d - 1) → Fin n) :
    (∀ j : Fin d, unshiftTSpreadTuple d ht w' j ≤ idx j) ↔
      ∀ k : Fin (d - 1), w' k ≤ shiftTSpreadTuple hd ht hidx h0 k := by
  constructor
  · intro hle k
    have hk := Fin.le_def.mp (hle ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)
    rw [val_unshiftTSpreadTuple_succ] at hk
    rw [Fin.le_def, val_shiftTSpreadTuple]
    omega
  · intro hle j
    rw [Fin.le_def]
    by_cases hj0 : j.val = 0
    · rw [val_unshiftTSpreadTuple_of_eq_zero ht w' hj0]
      exact Nat.zero_le _
    · let k : Fin (d - 1) :=
        ⟨j.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj0) j.isLt⟩
      have hk := Fin.le_def.mp (hle k)
      rw [val_shiftTSpreadTuple] at hk
      have hj_eq : (⟨k.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp [k]; omega)
      rw [hj_eq] at hk
      have ht_le : t ≤ (idx j).val :=
        le_trans (Nat.le_mul_of_pos_left t (Nat.one_le_iff_ne_zero.mpr hj0)) (hidx.mul_le_val j)
      rw [val_unshiftTSpreadTuple_of_ne_zero ht w' hj0]
      change (w' k).val + t ≤ (idx j).val
      omega

private lemma forall_unshiftTSpreadTuple_le_iff {d n t : ℕ} (ht : 1 ≤ t)
    (a' b' : Fin (d - 1) → Fin n) :
    (∀ j : Fin d, unshiftTSpreadTuple d ht a' j ≤ unshiftTSpreadTuple d ht b' j) ↔
      ∀ k : Fin (d - 1), a' k ≤ b' k := by
  constructor
  · intro h k
    have hk := Fin.le_def.mp (h ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)
    rw [val_unshiftTSpreadTuple_succ, val_unshiftTSpreadTuple_succ] at hk
    exact Fin.le_def.mpr (by omega)
  · intro h j
    rw [Fin.le_def]
    by_cases hj0 : j.val = 0
    · rw [val_unshiftTSpreadTuple_of_eq_zero ht a' hj0]
      exact Nat.zero_le _
    · rw [val_unshiftTSpreadTuple_of_ne_zero ht a' hj0,
        val_unshiftTSpreadTuple_of_ne_zero ht b' hj0]
      have hk := Fin.le_def.mp
        (h ⟨j.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj0) j.isLt⟩)
      omega

private lemma forall_succ_unshiftTSpreadTuple_le_iff {d n t : ℕ} (ht : 1 ≤ t)
    (a' b' : Fin (d - 1) → Fin n) :
    (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val →
        unshiftTSpreadTuple d ht b' j₁ ≤ unshiftTSpreadTuple d ht a' j₂) ↔
      ∀ k₁ k₂ : Fin (d - 1), k₁.val + 1 = k₂.val → b' k₁ ≤ a' k₂ := by
  constructor
  · intro h k₁ k₂ hk
    have hstep := Fin.le_def.mp
      (h ⟨k₁.val + 1, Nat.add_lt_of_lt_sub k₁.isLt⟩
        ⟨k₂.val + 1, Nat.add_lt_of_lt_sub k₂.isLt⟩ (by simp [hk]))
    rw [val_unshiftTSpreadTuple_succ, val_unshiftTSpreadTuple_succ] at hstep
    exact Fin.le_def.mpr (by omega)
  · intro h j₁ j₂ hj
    rw [Fin.le_def]
    have hj₂_ne : j₂.val ≠ 0 := by omega
    by_cases hj₁ : j₁.val = 0
    · rw [val_unshiftTSpreadTuple_of_eq_zero ht b' hj₁]
      exact Nat.zero_le _
    · rw [val_unshiftTSpreadTuple_of_ne_zero ht b' hj₁,
        val_unshiftTSpreadTuple_of_ne_zero ht a' hj₂_ne]
      have hstep := Fin.le_def.mp (h
        ⟨j₁.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj₁) j₁.isLt⟩
        ⟨j₂.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj₂_ne) j₂.isLt⟩
        (by dsimp; omega))
      omega

private lemma isSortedExpPair_unshiftTSpreadTuple_iff {d n t : ℕ} (ht : 1 ≤ t)
    {u' v' : Fin (d - 1) → Fin n}
    (hu' : Fin.IsTSpreadTuple t u') (hv' : Fin.IsTSpreadTuple t v') :
    Finsupp.IsSortedExpPair (Finsupp.tupleToExp (unshiftTSpreadTuple d ht u'))
      (Finsupp.tupleToExp (unshiftTSpreadTuple d ht v')) ↔
      Finsupp.IsSortedExpPair (Finsupp.tupleToExp u') (Finsupp.tupleToExp v') := by
  rw [Finsupp.isSortedExpPair_iff_interleaving
      (isTSpreadTuple_unshiftTSpreadTuple ht hu').monotone
      (isTSpreadTuple_unshiftTSpreadTuple ht hv').monotone
      (Finsupp.tupleToExp_def _) (Finsupp.tupleToExp_def _),
    Finsupp.isSortedExpPair_iff_interleaving hu'.monotone hv'.monotone
      (Finsupp.tupleToExp_def _) (Finsupp.tupleToExp_def _),
    forall_unshiftTSpreadTuple_le_iff ht u' v',
    forall_unshiftTSpreadTuple_le_iff ht v' u',
    forall_succ_unshiftTSpreadTuple_le_iff ht u' v',
    forall_succ_unshiftTSpreadTuple_le_iff ht v' u']

/-! ### 2. The variable-shift `R`-algebra homomorphism `φ_t` -/

/-- The variable-shift `R`-algebra homomorphism
`φ_t : MvPolynomial (Fin (n + t)) R →ₐ[R] MvPolynomial (Fin n) R` sending `X m` to `1` when
`m.val < t` and to `X ⟨m.val - t, _⟩` when `t ≤ m.val`. -/
@[expose]
noncomputable def tSpreadShiftAlgHom (R : Type*) [CommSemiring R] (n t : ℕ) :
    MvPolynomial (Fin (n + t)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun m : Fin (n + t) ↦ if hm : t ≤ m.val then X ⟨m.val - t, by omega⟩ else 1

/-- Definitional unfolding of `tSpreadShiftAlgHom`. -/
lemma tSpreadShiftAlgHom_def (R : Type*) [CommSemiring R] (n t : ℕ) :
    tSpreadShiftAlgHom R n t =
      aeval fun m : Fin (n + t) ↦ if hm : t ≤ m.val then X ⟨m.val - t, by omega⟩ else 1 := by rfl

@[simp, grind =]
theorem tSpreadShiftAlgHom_X_of_lt {R : Type*} [CommSemiring R] {n t : ℕ}
    {m : Fin (n + t)} (hm : m.val < t) :
    tSpreadShiftAlgHom R n t (X m) = 1 := by
  rw [tSpreadShiftAlgHom_def, aeval_X, dite_eq_right (not_le_of_gt hm)]

@[simp, grind =]
theorem tSpreadShiftAlgHom_X_of_le {R : Type*} [CommSemiring R] {n t : ℕ}
    {m : Fin (n + t)} (hm : t ≤ m.val) :
    tSpreadShiftAlgHom R n t (X m) = X ⟨m.val - t, by omega⟩ := by
  rw [tSpreadShiftAlgHom_def, aeval_X, dite_eq_left hm]

/-- On a `t`-spread tuple monomial `tupleMonomial R idx` (`1 ≤ d`, `1 ≤ t`,
`(idx ⟨0, hd⟩).val = 0`), `tSpreadShiftAlgHom R n t` evaluates to
`tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)`. -/
theorem tSpreadShiftAlgHom_tupleMonomial {R : Type*} [CommSemiring R] {d n t : ℕ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    tSpreadShiftAlgHom R n t (tupleMonomial R idx) =
      tupleMonomial R (shiftTSpreadTuple hd ht hidx h0) := by
  rcases d with _ | d'
  · omega
  · rw [tupleMonomial_def, tupleMonomial_def, map_prod, Fin.prod_univ_succ]
    have h0' : (idx 0).val < t := by
      have heq0 : (0 : Fin (d' + 1)) = ⟨0, hd⟩ := rfl
      rw [heq0, h0]
      exact ht
    rw [tSpreadShiftAlgHom_X_of_lt h0', one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have ht_le : t ≤ (idx k.succ).val :=
      le_trans (Nat.le_mul_of_pos_left t (by simp)) (hidx.mul_le_val k.succ)
    rw [tSpreadShiftAlgHom_X_of_le ht_le]
    rfl

/-! ### 3. Canonical isomorphism of sorted graphs and chordality invariance -/

section SortedGraphShift

private lemma finsupp_sum_apply {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) (x : σ) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x :=
  map_sum (Finsupp.lapply x : (σ →₀ ℕ) →ₗ[ℕ] ℕ) f s

private noncomputable def shiftExp (n t : ℕ) (α : Fin (n + t) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i : Fin n ↦ α ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩)
    (fun _ _ ↦ Finset.mem_univ _)

private lemma shiftExp_apply (n t : ℕ) (α : Fin (n + t) →₀ ℕ) (i : Fin n) :
    shiftExp n t α i = α ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ :=
  Finsupp.onFinset_apply

private noncomputable def unshiftExp (n t : ℕ) (β : Fin n →₀ ℕ) :
    Fin (n + t) →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun m : Fin (n + t) ↦
      if m.val = 0 then 1 else if hm : t ≤ m.val then β ⟨m.val - t, by omega⟩ else 0)
    (fun _ _ ↦ Finset.mem_univ _)

private lemma unshiftExp_apply (n t : ℕ) (β : Fin n →₀ ℕ) (m : Fin (n + t)) :
    unshiftExp n t β m =
      if m.val = 0 then 1 else if hm : t ≤ m.val then β ⟨m.val - t, by omega⟩ else 0 :=
  Finsupp.onFinset_apply

private lemma shiftExp_tupleToExp {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {w : Fin d → Fin (n + t)} (hw : Fin.IsTSpreadTuple t w) (hw0 : (w ⟨0, hd⟩).val = 0) :
    shiftExp n t (Finsupp.tupleToExp w) =
      Finsupp.tupleToExp (shiftTSpreadTuple hd ht hw hw0) := by
  ext i
  rw [shiftExp_apply]
  rcases d with _ | d'
  · omega
  · rw [Finsupp.tupleToExp_def, Finsupp.tupleToExp_def, Fin.sum_univ_succ, Finsupp.add_apply]
    have hw0_ne : w 0 ≠ ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ := by
      intro h
      have hval := congrArg Fin.val h
      have heq0 : (0 : Fin (d' + 1)) = ⟨0, hd⟩ := rfl
      rw [heq0, hw0] at hval
      dsimp at hval
      omega
    rw [Finsupp.single_eq_of_ne (Ne.symm hw0_ne), zero_add, finsupp_sum_apply, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ht_le : t ≤ (w k.succ).val :=
      le_trans (Nat.le_mul_of_pos_left t (by simp)) (hw.mul_le_val k.succ)
    by_cases hki : shiftTSpreadTuple hd ht hw hw0 k = i
    · have hwk : w k.succ = ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ := by
        apply Fin.ext
        have hkval := congrArg Fin.val hki
        rw [val_shiftTSpreadTuple] at hkval
        change (w k.succ).val - t = i.val at hkval
        dsimp
        omega
      rw [hwk, hki, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hwk : w k.succ ≠ ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ := by
        intro h
        apply hki
        apply Fin.ext
        have hval := congrArg Fin.val h
        dsimp at hval
        rw [val_shiftTSpreadTuple]
        change (w k.succ).val - t = i.val
        omega
      rw [Finsupp.single_eq_of_ne (Ne.symm hwk), Finsupp.single_eq_of_ne (Ne.symm hki)]

private lemma unshiftExp_tupleToExp {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (w' : Fin (d - 1) → Fin n) :
    unshiftExp n t (Finsupp.tupleToExp w') =
      Finsupp.tupleToExp (unshiftTSpreadTuple d ht w') := by
  ext m
  rw [unshiftExp_apply]
  rcases d with _ | d'
  · omega
  · rw [Finsupp.tupleToExp_def (unshiftTSpreadTuple (d' + 1) ht w'), Fin.sum_univ_succ,
      Finsupp.add_apply, finsupp_sum_apply]
    have h0_eq : unshiftTSpreadTuple (d' + 1) ht w' 0 = ⟨0, by omega⟩ :=
      Fin.ext (val_unshiftTSpreadTuple_of_eq_zero ht w' rfl)
    have hsucc_val : ∀ k : Fin d',
        (unshiftTSpreadTuple (d' + 1) ht w' k.succ).val = (w' k).val + t := fun k ↦ by
      rw [val_unshiftTSpreadTuple_of_ne_zero ht w' (by simp)]
      rfl
    rw [h0_eq]
    by_cases hm0 : m.val = 0
    · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [ite_eq_left hm0, hm_eq, Finsupp.single_eq_same]
      suffices hsum : (∑ k : Fin d',
          (Finsupp.single (unshiftTSpreadTuple (d' + 1) ht w' k.succ) 1 :
            Fin (n + t) →₀ ℕ) ⟨0, by omega⟩) = 0 by omega
      refine Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne (Ne.symm fun hk ↦ ?_)
      have hval := congrArg Fin.val hk
      rw [hsucc_val k] at hval
      dsimp at hval
      omega
    · have hm_ne : (⟨0, by omega⟩ : Fin (n + t)) ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
      rw [ite_eq_right hm0, Finsupp.single_eq_of_ne hm_ne.symm, zero_add]
      by_cases hmt : t ≤ m.val
      · rw [dite_eq_left hmt, Finsupp.tupleToExp_def, finsupp_sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkm : w' k = ⟨m.val - t, by omega⟩
        · have hsucc_eq : unshiftTSpreadTuple (d' + 1) ht w' k.succ = m := by
            apply Fin.ext
            have hkval := congrArg Fin.val hkm
            dsimp at hkval
            rw [hsucc_val k]
            omega
          rw [hkm, hsucc_eq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · have hsucc_ne : unshiftTSpreadTuple (d' + 1) ht w' k.succ ≠ m := by
            intro h
            apply hkm
            apply Fin.ext
            have hval := congrArg Fin.val h
            rw [hsucc_val k] at hval
            dsimp
            omega
          rw [Finsupp.single_eq_of_ne (Ne.symm hkm), Finsupp.single_eq_of_ne (Ne.symm hsucc_ne)]
      · rw [dite_eq_right hmt]
        refine Eq.symm (Finset.sum_eq_zero fun k _ ↦
          Finsupp.single_eq_of_ne (Ne.symm fun hk ↦ hmt ?_))
        have hval := congrArg Fin.val hk
        rw [hsucc_val k] at hval
        omega

private lemma shiftExp_mem_minimalMonomialFinset {R : Type*} [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    {α : Fin (n + t) →₀ ℕ}
    (hα : α ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx))) :
    shiftExp n t α ∈ minimalMonomialFinset
      (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0))) := by
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx, Fin.mem_tSpreadBorelFinset_iff] at hα
  obtain ⟨w, hw, hle, rfl⟩ := hα
  have hw0 : (w ⟨0, hd⟩).val = 0 := by
    have hle0 := Fin.le_def.mp (hle ⟨0, hd⟩)
    omega
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial
      (isTSpreadTuple_shiftTSpreadTuple hd ht hidx h0),
    Fin.mem_tSpreadBorelFinset_iff]
  refine ⟨shiftTSpreadTuple hd ht hw hw0, isTSpreadTuple_shiftTSpreadTuple hd ht hw hw0,
    fun k ↦ ?_, (shiftExp_tupleToExp hd ht hw hw0).symm⟩
  have hle_succ := Fin.le_def.mp (hle ⟨k.val + 1, by omega⟩)
  rw [Fin.le_def, val_shiftTSpreadTuple, val_shiftTSpreadTuple]
  omega

private lemma unshiftExp_mem_minimalMonomialFinset {R : Type*} [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    {β : Fin n →₀ ℕ}
    (hβ : β ∈ minimalMonomialFinset
      (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))) :
    unshiftExp n t β ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) := by
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial
      (isTSpreadTuple_shiftTSpreadTuple hd ht hidx h0),
    Fin.mem_tSpreadBorelFinset_iff] at hβ
  obtain ⟨w', hw', hle', rfl⟩ := hβ
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx, Fin.mem_tSpreadBorelFinset_iff]
  exact ⟨unshiftTSpreadTuple d ht w', isTSpreadTuple_unshiftTSpreadTuple ht hw',
    (unshiftTSpreadTuple_le_iff hd ht hidx h0 w').mpr hle',
    (unshiftExp_tupleToExp hd ht w').symm⟩

private lemma unshiftExp_shiftExp_of_mem {R : Type*} [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    {α : Fin (n + t) →₀ ℕ}
    (hα : α ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx))) :
    unshiftExp n t (shiftExp n t α) = α := by
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx, Fin.mem_tSpreadBorelFinset_iff] at hα
  obtain ⟨w, hw, hle, rfl⟩ := hα
  have hw0 : (w ⟨0, hd⟩).val = 0 := by
    have hle0 := Fin.le_def.mp (hle ⟨0, hd⟩)
    omega
  rw [shiftExp_tupleToExp hd ht hw hw0, unshiftExp_tupleToExp hd ht,
    unshiftTSpreadTuple_shiftTSpreadTuple hd ht hw hw0]

private lemma shiftExp_unshiftExp {n t : ℕ} (ht : 1 ≤ t) (β : Fin n →₀ ℕ) :
    shiftExp n t (unshiftExp n t β) = β := by
  ext i
  rw [shiftExp_apply, unshiftExp_apply]
  dsimp
  have hne0 : i.val + t ≠ 0 := by omega
  have hge : t ≤ i.val + t := by omega
  rw [ite_eq_right hne0, dite_eq_left hge]
  congr 1
  ext
  simp

/-- Canonical graph isomorphism between the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` and the sorted graph of
`tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0))` over a nontrivial
commutative semiring `R` (`1 ≤ d`, `1 ≤ t`, `(idx ⟨0, hd⟩).val = 0`). -/
noncomputable def tSpreadBorelSortedGraphShiftTupleIso (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) ≃g
      sortedGraph (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0))) where
  toFun u := ⟨shiftExp n t u.1, shiftExp_mem_minimalMonomialFinset hd ht hidx h0 u.2⟩
  invFun v := ⟨unshiftExp n t v.1, unshiftExp_mem_minimalMonomialFinset hd ht hidx h0 v.2⟩
  left_inv u := Subtype.ext (unshiftExp_shiftExp_of_mem hd ht hidx h0 u.2)
  right_inv v := Subtype.ext (shiftExp_unshiftExp ht v.1)
  map_rel_iff' {u v} := by
    let e : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx))) ≃
        ↥(minimalMonomialFinset
          (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))) :=
      { toFun := fun x ↦ ⟨shiftExp n t x.1, shiftExp_mem_minimalMonomialFinset hd ht hidx h0 x.2⟩
        invFun := fun y ↦
          ⟨unshiftExp n t y.1, unshiftExp_mem_minimalMonomialFinset hd ht hidx h0 y.2⟩
        left_inv := fun x ↦ Subtype.ext (unshiftExp_shiftExp_of_mem hd ht hidx h0 x.2)
        right_inv := fun y ↦ Subtype.ext (shiftExp_unshiftExp ht y.1) }
    change (sortedGraph _).Adj (e u) (e v) ↔ (sortedGraph _).Adj u v
    rw [sortedGraph_adj, sortedGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    let α₁ : Fin (n + t) →₀ ℕ := u.1
    let α₂ : Fin (n + t) →₀ ℕ := v.1
    have hu : α₁ ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) := u.2
    have hv : α₂ ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) := v.2
    rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx,
      Fin.mem_tSpreadBorelFinset_iff] at hu hv
    obtain ⟨w₁, hw₁, hle₁, hw₁_eq⟩ := hu
    obtain ⟨w₂, hw₂, hle₂, hw₂_eq⟩ := hv
    have hw₁0 : (w₁ ⟨0, hd⟩).val = 0 := by have := Fin.le_def.mp (hle₁ ⟨0, hd⟩); omega
    have hw₂0 : (w₂ ⟨0, hd⟩).val = 0 := by have := Fin.le_def.mp (hle₂ ⟨0, hd⟩); omega
    have heu : (e u).1 = Finsupp.tupleToExp (shiftTSpreadTuple hd ht hw₁ hw₁0) := by
      change shiftExp n t α₁ = _
      rw [← hw₁_eq, shiftExp_tupleToExp hd ht hw₁ hw₁0]
    have hev : (e v).1 = Finsupp.tupleToExp (shiftTSpreadTuple hd ht hw₂ hw₂0) := by
      change shiftExp n t α₂ = _
      rw [← hw₂_eq, shiftExp_tupleToExp hd ht hw₂ hw₂0]
    have hu_un : u.1 =
        Finsupp.tupleToExp (unshiftTSpreadTuple d ht (shiftTSpreadTuple hd ht hw₁ hw₁0)) :=
      by rw [unshiftTSpreadTuple_shiftTSpreadTuple hd ht hw₁ hw₁0]; exact hw₁_eq.symm
    have hv_un : v.1 =
        Finsupp.tupleToExp (unshiftTSpreadTuple d ht (shiftTSpreadTuple hd ht hw₂ hw₂0)) :=
      by rw [unshiftTSpreadTuple_shiftTSpreadTuple hd ht hw₂ hw₂0]; exact hw₂_eq.symm
    rw [heu, hev, hu_un, hv_un,
      isSortedExpPair_unshiftTSpreadTuple_iff ht
        (isTSpreadTuple_shiftTSpreadTuple hd ht hw₁ hw₁0)
        (isTSpreadTuple_shiftTSpreadTuple hd ht hw₂ hw₂0)]

/-- Coordinate evaluation formula for `tSpreadBorelSortedGraphShiftTupleIso`. -/
lemma tSpreadBorelSortedGraphShiftTupleIso_def (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) (i : Fin n) :
    (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) i =
      (u : Fin (n + t) →₀ ℕ) ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ := by
  exact shiftExp_apply n t u.1 i

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftTupleIso_apply (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) (i : Fin n) :
    (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) i =
      (u : Fin (n + t) →₀ ℕ) ⟨i.val + t, Nat.add_lt_add_right i.isLt t⟩ := by
  exact shiftExp_apply n t u.1 i

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_eq_zero (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))))
    {m : Fin (n + t)} (hm : m.val = 0) :
    ((tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m = 1 := by
  change unshiftExp n t v.1 m = 1
  rw [unshiftExp_apply, ite_eq_left hm]

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_lt (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))))
    {m : Fin (n + t)} (hm0 : m.val ≠ 0) (hmt : m.val < t) :
    ((tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m = 0 := by
  change unshiftExp n t v.1 m = 0
  rw [unshiftExp_apply, ite_eq_right hm0, dite_eq_right (not_le_of_gt hmt)]

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_le (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))))
    {m : Fin (n + t)} (hm : t ≤ m.val) :
    ((tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m =
      (v : Fin n →₀ ℕ) ⟨m.val - t, by omega⟩ := by
  change unshiftExp n t v.1 m = _
  have hm0 : m.val ≠ 0 := by omega
  rw [unshiftExp_apply, ite_eq_right hm0, dite_eq_left hm]

/-- On minimal monomial generators of `tSpreadBorel t (tupleMonomial R idx)`,
`tSpreadBorelSortedGraphShiftTupleIso` corresponds to applying `tSpreadShiftAlgHom R n t` to the
corresponding monic monomial. -/
@[simp, grind =]
theorem monomial_coe_tSpreadBorelSortedGraphShiftTupleIso (R : Type*) [CommSemiring R]
    [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) :
    monomial (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) (1 : R) =
      tSpreadShiftAlgHom R n t (monomial (u : Fin (n + t) →₀ ℕ) 1) := by
  let α : Fin (n + t) →₀ ℕ := u.1
  have hu : α ∈ minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) := u.2
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx, Fin.mem_tSpreadBorelFinset_iff] at hu
  obtain ⟨w, hw, hle, hw_eq⟩ := hu
  have hw0 : (w ⟨0, hd⟩).val = 0 := by have := Fin.le_def.mp (hle ⟨0, hd⟩); omega
  have himg : (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) =
      Finsupp.tupleToExp (shiftTSpreadTuple hd ht hw hw0) := by
    change shiftExp n t α = _
    rw [← hw_eq, shiftExp_tupleToExp hd ht hw hw0]
  change monomial (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) (1 : R) =
    tSpreadShiftAlgHom R n t (monomial α 1)
  rw [himg, ← hw_eq, ← tupleMonomial_eq_monomial, ← tupleMonomial_eq_monomial,
    tSpreadShiftAlgHom_tupleMonomial hd ht hw hw0]

/-- Canonical graph isomorphism between the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` and the sorted graph of
`tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx))` over a nontrivial commutative
semiring `R` (`1 ≤ d`, `1 ≤ t`, `(idx ⟨0, hd⟩).val = 0`). -/
noncomputable def tSpreadBorelSortedGraphShiftIso (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) ≃g
      sortedGraph (tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx))) where
  toFun u := ⟨(tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u).1,
    (tSpreadShiftAlgHom_tupleMonomial (R := R) hd ht hidx h0).symm ▸
      (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u).2⟩
  invFun v := (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).symm
    ⟨v.1, (tSpreadShiftAlgHom_tupleMonomial (R := R) hd ht hidx h0) ▸ v.2⟩
  left_inv u := (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).symm_apply_apply u
  right_inv v := by
    apply Subtype.ext
    exact shiftExp_unshiftExp ht v.1
  map_rel_iff' {u v} := by
    have hiff := (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).map_rel_iff (a := u)
      (b := v)
    simpa only [Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, sortedGraph_adj, ne_eq,
      Subtype.ext_iff] using hiff

/-- Definitional relation between `tSpreadBorelSortedGraphShiftIso` and
`tSpreadBorelSortedGraphShiftTupleIso` on underlying exponent vectors. -/
lemma tSpreadBorelSortedGraphShiftIso_def (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) :
    (tSpreadBorelSortedGraphShiftIso R hd ht hidx h0 u : Fin n →₀ ℕ) =
      (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) := by rfl

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftIso (R : Type*) [CommSemiring R] [Nontrivial R]
    {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {idx : Fin d → Fin (n + t)}
    (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) :
    (tSpreadBorelSortedGraphShiftIso R hd ht hidx h0 u : Fin n →₀ ℕ) =
      (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0 u : Fin n →₀ ℕ) := by rfl

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftIso_symm_apply_of_eq_zero (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx)))))
    {m : Fin (n + t)} (hm : m.val = 0) :
    ((tSpreadBorelSortedGraphShiftIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m = 1 :=
  coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_eq_zero R hd ht hidx h0
    ⟨v.1, (tSpreadShiftAlgHom_tupleMonomial (R := R) hd ht hidx h0) ▸ v.2⟩ hm

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftIso_symm_apply_of_lt (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx)))))
    {m : Fin (n + t)} (hm0 : m.val ≠ 0) (hmt : m.val < t) :
    ((tSpreadBorelSortedGraphShiftIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m = 0 :=
  coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_lt R hd ht hidx h0
    ⟨v.1, (tSpreadShiftAlgHom_tupleMonomial (R := R) hd ht hidx h0) ▸ v.2⟩ hm0 hmt

@[simp, grind =]
theorem coe_tSpreadBorelSortedGraphShiftIso_symm_apply_of_le (R : Type*)
    [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0)
    (v : ↥(minimalMonomialFinset
      (tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx)))))
    {m : Fin (n + t)} (hm : t ≤ m.val) :
    ((tSpreadBorelSortedGraphShiftIso R hd ht hidx h0).symm v : Fin (n + t) →₀ ℕ) m =
      (v : Fin n →₀ ℕ) ⟨m.val - t, by omega⟩ :=
  coe_tSpreadBorelSortedGraphShiftTupleIso_symm_apply_of_le R hd ht hidx h0
    ⟨v.1, (tSpreadShiftAlgHom_tupleMonomial (R := R) hd ht hidx h0) ▸ v.2⟩ hm

/-- Over a nontrivial commutative semiring `R`, for `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin (n + t)` with `(idx ⟨0, hd⟩).val = 0`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if the sorted graph of
`tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0))` is chordal. -/
@[grind =]
theorem isChordal_sortedGraph_tSpreadBorel_shiftTSpreadTuple_iff
    {R : Type*} [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (sortedGraph
        (tSpreadBorel t (tupleMonomial R (shiftTSpreadTuple hd ht hidx h0)))).IsChordal :=
  (tSpreadBorelSortedGraphShiftTupleIso R hd ht hidx h0).isChordal_iff

/-- Over a nontrivial commutative semiring `R`, for `1 ≤ d`, `1 ≤ t`, and a `t`-spread tuple
`idx : Fin d → Fin (n + t)` with `(idx ⟨0, hd⟩).val = 0`, the sorted graph of
`tSpreadBorel t (tupleMonomial R idx)` is chordal if and only if the sorted graph of
`tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx))` is chordal. -/
@[grind =]
theorem isChordal_sortedGraph_tSpreadBorel_tSpreadShiftAlgHom_iff
    {R : Type*} [CommSemiring R] [Nontrivial R] {d n t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    {idx : Fin d → Fin (n + t)} (hidx : Fin.IsTSpreadTuple t idx) (h0 : (idx ⟨0, hd⟩).val = 0) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (sortedGraph
        (tSpreadBorel t (tSpreadShiftAlgHom R n t (tupleMonomial R idx)))).IsChordal :=
  (tSpreadBorelSortedGraphShiftIso R hd ht hidx h0).isChordal_iff

end SortedGraphShift

/-! ### 4. Concrete benchmark evaluations -/

section Benchmarks

/-- Concrete degree-`3`, `2`-spread benchmark: `tSpreadShiftAlgHom R 4 2` maps `X 0 * X 2 * X 5` in
`MvPolynomial (Fin (4 + 2)) R` to `X 0 * X 3` in `MvPolynomial (Fin 4) R`. -/
theorem tSpreadShiftAlgHom_bench_deg_three (R : Type*) [CommSemiring R] :
    tSpreadShiftAlgHom R 4 2
      (X (0 : Fin (4 + 2)) * X (2 : Fin (4 + 2)) * X (5 : Fin (4 + 2))) =
      X (0 : Fin 4) * X (3 : Fin 4) := by
  simp only [map_mul]
  rw [tSpreadShiftAlgHom_X_of_lt (by decide), tSpreadShiftAlgHom_X_of_le (by decide),
    tSpreadShiftAlgHom_X_of_le (by decide), one_mul]
  rfl

/-- Concrete degree-`1` boundary check: `tSpreadShiftAlgHom R n t` maps the initial variable
`X ⟨0, _⟩` (`1 ≤ t`) to `1`. -/
theorem tSpreadShiftAlgHom_bench_deg_one (R : Type*) [CommSemiring R] (n : ℕ) {t : ℕ}
    (ht : 1 ≤ t) :
    tSpreadShiftAlgHom R n t (X ⟨0, by omega⟩) = 1 :=
  tSpreadShiftAlgHom_X_of_lt ht

end Benchmarks

end Papers.arxiv_2107_05435
