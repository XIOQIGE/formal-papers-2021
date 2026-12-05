module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.GraphAndMatrices

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extended Difference Rows, Symmetries, and Even-Order Properties

Lean 4 formalization of Section 3.1 (and the row symmetries of Sections 2.2 and 3.2) of Omar
Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`):

- Reconstruction maps `diffRowOfExt` and `fromExtDiffRow` inverting `extDiffRow` on normal rows
  (`extDiffRow_fromExtDiffRow`, `fromExtDiffRow_extDiffRow`).
- Exact characterization of even-order normal maximum-inner-distance rows and extended difference
  rows (`isNormalMiDRow_even_iff`, `isExtDiffRowMiD_iff_spec`).
- Full formalization of the basic properties of extended difference rows: zero modular sum
  (`sum_extDiffRow_modEq_zero`), inner distance formula `k = n / 2 - max |ε_j|`
  (`extDiffRow_abs_le`, `rowInnerDist_eq_half_sub_max`), determination of the final entry from `h`
  (`extDiffTail_inj_last`), and the repaired cyclicity criterion (`isCyclicRow_iff_extDiffTail_le`).
- Compiling `n = 6` counterexamples for the two errata in Lemma 3.1
  (`lemma_extDiffRow_sum_counterexample`, `lemma_extDiffTail_cyclic_counterexample`).
- Row and extended-difference symmetries preserving `IsNormalMiDRow`, `IsExtDiffRowMiD`,
  `IsCyclicRow`, and `AreNeighbors`: negation (`rowNeg`, `extDiffNeg`), difference-row reversal
  (`rowRev`, `extDiffRev`), and cyclic rotation (`rowCyclicShift`, `extDiffRotate`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `diffRowOfExt`, `fromExtDiffRow`, `diffRow_fromExtDiffRow`, `fromExtDiffRow_extDiffRow`,
  `extDiffRow_fromExtDiffRow`, `extDiffRow_rowAddShift`.
- `cyclicDist_eq_half_sub_abs`, `sum_extDiffRow_modEq_zero`,
  `lemma_extDiffRow_sum_counterexample`, `extDiffRow_abs_le`, `rowInnerDist_eq_half_sub_max`,
  `extDiffTail_inj_last`, `isCyclicRow_iff_extDiffTail_le`,
  `lemma_extDiffTail_cyclic_counterexample`.
- `isNormalMiDRow_even_iff`, `isExtDiffRowMiD_iff_spec`, `normalMiDRowEquivExtDiffRow`.
- `rowNeg`, `extDiffRow_rowNeg`, `isExtDiffRowMiD_extDiffNeg`, `rowRev`, `extDiffRev`,
  `extDiffRow_rowRev`, `isExtDiffRowMiD_extDiffRev`, `rowCyclicShift`, `extDiffRow_rowCyclicShift`,
  `isExtDiffRowMiD_extDiffRotate`, `areNeighbors_symm`, `areNeighbors_extDiffNeg`,
  `areNeighbors_extDiffRev`.

## Source correspondence

- Section 2.2 (`main.tex`, lines 346–352) and Section 3.1
  (lines 490–587, Lemma 3.1 `\label{diff row properties}`): `fromExtDiffRow`,
  `sum_extDiffRow_modEq_zero`, `extDiffRow_abs_le`, `rowInnerDist_eq_half_sub_max`,
  `extDiffTail_inj_last`, `isCyclicRow_iff_extDiffTail_le`, `rowNeg`, `extDiffRev`.
- Section 3.2 (lines 590–641, rotation symmetry): `rowCyclicShift`, `extDiffRow_rowCyclicShift`,
  `isExtDiffRowMiD_extDiffRotate`.

## Formalization Notes

- Lemma 3.1 item 1 (`\label{diff row properties}`, `main.tex:542`, `arXiv:2112.13912v1`) writes
  `h + ∑_{j=1}^n ε_j ≡ 0 (mod n)`, which double-counts `ε_n = h` (repaired upper limit `n - 1`,
  i.e. `∑_{j=0}^{n-1} d_* j ≡ 0 (mod n)`); `n = 6` counterexample formalized in
  `lemma_extDiffRow_sum_counterexample`.
- Lemma 3.1 item 3 (`\label{diff row properties}`, `main.tex:544`, `arXiv:2112.13912v1`) states
  that `r` is a Hamiltonian cycle iff `|h| ≤ k` (whereas `dist(h_n, 0) = n / 2 - |h| ≥ k` gives
  `|h| ≤ n / 2 - k`); both directions of `|h| ≤ k` fail at `n = 6` (`k = 2` and `k = 1`),
  formalized in `lemma_extDiffTail_cyclic_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Reconstruction from Extended Difference Rows -/

section Reconstruction

/-- Converts an extended difference row `d : Fin n → ℤ` back to a modular difference row
`Fin (n - 1) → Fin n` via `j ↦ (d j + n / 2) mod n`. -/
def diffRowOfExt {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) : Fin (n - 1) → Fin n :=
  fun j ↦
    ⟨Int.toNat ((d ⟨j.val, by omega⟩ + (n / 2 : ℤ)) % (n : ℤ)), by
      have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
      have hnn : 0 ≤ (d ⟨j.val, by omega⟩ + (n / 2 : ℤ)) % (n : ℤ) :=
        Int.emod_nonneg _ hpos.ne'
      have hlt : (d ⟨j.val, by omega⟩ + (n / 2 : ℤ)) % (n : ℤ) < n :=
        Int.emod_lt_of_pos _ hpos
      omega⟩

/-- Integer value of `diffRowOfExt`. -/
@[simp, grind =] lemma diffRowOfExt_val_coe {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ)
    (j : Fin (n - 1)) :
    ((diffRowOfExt hn d j).val : ℤ) = (d ⟨j.val, by omega⟩ + (n / 2 : ℤ)) % (n : ℤ) := by
  have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')

/-- Reconstructs the normal row starting at `0` induced by an extended difference row `d`. -/
def fromExtDiffRow {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) : Fin n → Fin n :=
  fromDiffRow hn ⟨0, hn⟩ (diffRowOfExt hn d)

/-- Definitional unfolding of `fromExtDiffRow`. -/
lemma fromExtDiffRow_def {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) :
    fromExtDiffRow hn d = fromDiffRow hn ⟨0, hn⟩ (diffRowOfExt hn d) := rfl

/-- Evaluating `fromExtDiffRow` at index `0` gives `0`. -/
@[simp] lemma fromExtDiffRow_zero {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) :
    fromExtDiffRow hn d ⟨0, hn⟩ = ⟨0, hn⟩ :=
  fromDiffRow_zero hn ⟨0, hn⟩ (diffRowOfExt hn d)

/-- Recovering `diffRow (fromExtDiffRow hn d) = diffRowOfExt hn d`. -/
@[simp] lemma diffRow_fromExtDiffRow {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) :
    diffRow (fromExtDiffRow hn d) = diffRowOfExt hn d :=
  diffRow_fromDiffRow hn ⟨0, hn⟩ (diffRowOfExt hn d)

/-- Addition shifts leave `extDiffRow` unchanged. -/
@[simp] lemma extDiffRow_rowAddShift {n : ℕ} (r : Fin n → Fin n) (c : Fin n) :
    extDiffRow (rowAddShift r c) = extDiffRow r := by
  ext j
  by_cases hj : j.val < n - 1
  · simp [extDiffRow_of_lt _ _ hj, diffRow_apply, rowAddShift_apply]
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hj_eq]
    simp [extDiffRow_last hn, rowAddShift_apply]

/-- For even `n = 2 * m > 0`, `diffRowOfExt hn (extDiffRow r)` recovers `diffRow r`. -/
@[simp] lemma diffRowOfExt_extDiffRow {m : ℕ} (hm : 0 < m) (r : Fin (2 * m) → Fin (2 * m)) :
    diffRowOfExt (by omega) (extDiffRow r) = diffRow r := by
  ext j
  have hlt : j.val < 2 * m - 1 := j.isLt
  have hj_lt : (diffRow r j).val < 2 * m := (diffRow r j).isLt
  have h1 := diffRowOfExt_val_coe (by omega : 0 < 2 * m) (extDiffRow r) j
  rw [extDiffRow_of_lt r ⟨j.val, by omega⟩ hlt, Fin.eta] at h1
  have hsum : (((diffRow r j).val : ℤ) - ((2 * m : ℕ) : ℤ) / 2 + ((2 * m : ℕ) : ℤ) / 2) =
      ((diffRow r j).val : ℤ) := by omega
  rw [hsum] at h1
  have hmod : (((diffRow r j).val : ℤ) % ((2 * m : ℕ) : ℤ)) = ((diffRow r j).val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  omega

/-- Reconstructing a normal row of even order from its extended difference row recovers the row.
-/
@[simp] lemma fromExtDiffRow_extDiffRow {m : ℕ} (hm : 0 < m) {r : Fin (2 * m) → Fin (2 * m)}
    (hr0 : r ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    fromExtDiffRow (by omega : 0 < 2 * m) (extDiffRow r) = r := by
  rw [fromExtDiffRow_def, diffRowOfExt_extDiffRow hm, ← hr0, fromDiffRow_diffRow]

private lemma sum_fin_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    ∑ j : Fin n, f j =
      (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have h1 := (Finset.add_sum_erase (s := Finset.univ) f (Finset.mem_univ ⟨n - 1, by omega⟩)).symm
  have hbij : ∑ j : Fin (n - 1), f ⟨j.val, by omega⟩ =
      ∑ j ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), f j := by
    refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin n))
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨Fin.ext_iff.not.mpr (by dsimp; have := j.isLt; omega), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val n) h))
      (fun b hb ↦ by
        have hne : b.val ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hb).1 (Fin.ext hv)
        exact ⟨⟨b.val, by have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, ← hbij, add_comm]

private lemma diffRow_sum_lt_zmod {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k < n),
      ((∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < k),
        ((diffRow r j).val : ℤ)) : ℤ) ≡
        ((r ⟨k, hk⟩).val : ℤ) - ((r ⟨0, hn⟩).val : ℤ) [ZMOD (n : ℤ)] := by
  intro k hk
  induction k with
  | zero =>
    have hflt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [Finset.mem_filter] at hx; omega
    rw [hflt, Finset.sum_empty]
    simp [Int.ModEq]
  | succ t ih =>
    have ht : t < n - 1 := by omega
    have hflt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < t)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hflt, Finset.sum_insert (by simp)]
    have iht' := ih (by omega)
    have hstep : ((diffRow r ⟨t, ht⟩).val : ℤ) ≡
        ((r ⟨t + 1, hk⟩).val : ℤ) - ((r ⟨t, by omega⟩).val : ℤ) [ZMOD (n : ℤ)] := by
      simp only [diffRow_apply, finSubMod_val]
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
      have hz : (((r ⟨t + 1, hk⟩).val + n - (r ⟨t, by omega⟩).val : ℕ) : ℤ) =
          ((r ⟨t + 1, hk⟩).val : ℤ) + (n : ℤ) - ((r ⟨t, by omega⟩).val : ℤ) := by
        have := (r ⟨t, by omega⟩).isLt; omega
      rw [hz, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (n : ℤ), ← Int.add_assoc,
        Int.add_emod_right, ← Int.sub_eq_add_neg]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hstep.add iht'

/-- For even order `n = 2 * m > 0`, the sum of all `n` entries of `extDiffRow r` is divisible by
`n`. -/
theorem sum_extDiffRow_modEq_zero {m : ℕ} (hm : 0 < m) (r : Fin (2 * m) → Fin (2 * m)) :
    (∑ j : Fin (2 * m), extDiffRow r j) % ((2 * m : ℕ) : ℤ) = 0 := by
  have hn : 0 < 2 * m := by omega
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have hsplit := sum_fin_split_last hn (extDiffRow r)
  have hfront : (∑ j : Fin (2 * m - 1), extDiffRow r ⟨j.val, by omega⟩) =
      (∑ j : Fin (2 * m - 1), ((diffRow r j).val : ℤ)) - ((2 * m - 1 : ℕ) : ℤ) * (m : ℤ) := by
    have heach : ∀ j : Fin (2 * m - 1),
        extDiffRow r ⟨j.val, by omega⟩ = ((diffRow r j).val : ℤ) - (m : ℤ) := fun j ↦ by
      rw [extDiffRow_of_lt r ⟨j.val, by omega⟩ j.isLt, Fin.eta, hhalf]
    simp_rw [heach, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hlast : extDiffRow r ⟨2 * m - 1, by omega⟩ =
      ((finSubMod (2 * m) (r ⟨0, hn⟩) (r ⟨2 * m - 1, by omega⟩)).val : ℤ) - (m : ℤ) := by
    rw [extDiffRow_last hn, hhalf]
  have hsum_pre : ∑ j : Fin (2 * m - 1), ((diffRow r j).val : ℤ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < 2 * m - 1),
        ((diffRow r j).val : ℤ) := by
    congr 1; ext x; simp
  have hmod1 := diffRow_sum_lt_zmod hn r (2 * m - 1) (by omega)
  rw [← hsum_pre] at hmod1
  have hmod2 : ((finSubMod (2 * m) (r ⟨0, hn⟩) (r ⟨2 * m - 1, by omega⟩)).val : ℤ) ≡
      ((r ⟨0, hn⟩).val : ℤ) - ((r ⟨2 * m - 1, by omega⟩).val : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := by
    simp only [finSubMod_val, Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have hr := (r ⟨2 * m - 1, by omega⟩).isLt
    have hz : (((r ⟨0, hn⟩).val + 2 * m - (r ⟨2 * m - 1, by omega⟩).val : ℕ) : ℤ) =
        ((r ⟨0, hn⟩).val : ℤ) + ((2 * m : ℕ) : ℤ) - ((r ⟨2 * m - 1, by omega⟩).val : ℤ) := by
      omega
    rw [hz, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm ((2 * m : ℕ) : ℤ), ← Int.add_assoc,
      Int.add_emod_right, ← Int.sub_eq_add_neg]
  have htot := hmod1.add hmod2
  have h0 : ((r ⟨2 * m - 1, by omega⟩).val : ℤ) - ((r ⟨0, hn⟩).val : ℤ) +
      (((r ⟨0, hn⟩).val : ℤ) - ((r ⟨2 * m - 1, by omega⟩).val : ℤ)) = 0 := by ring
  rw [h0] at htot
  have h2m : ((2 * m - 1 : ℕ) : ℤ) * (m : ℤ) + (m : ℤ) = ((2 * m : ℕ) : ℤ) * (m : ℤ) := by
    have h1 : ((2 * m - 1 : ℕ) : ℤ) + 1 = ((2 * m : ℕ) : ℤ) := by omega
    rw [← h1, add_mul, one_mul]
  have hmul : (∑ j : Fin (2 * m - 1), ((diffRow r j).val : ℤ)) - ((2 * m - 1 : ℕ) : ℤ) * (m : ℤ) +
      (((finSubMod (2 * m) (r ⟨0, hn⟩) (r ⟨2 * m - 1, by omega⟩)).val : ℤ) - (m : ℤ)) =
      ((∑ j : Fin (2 * m - 1), ((diffRow r j).val : ℤ)) +
        ((finSubMod (2 * m) (r ⟨0, hn⟩) (r ⟨2 * m - 1, by omega⟩)).val : ℤ)) -
        ((2 * m : ℕ) : ℤ) * (m : ℤ) := by
    rw [← h2m]; ring
  rw [hsplit, hfront, hlast, hmul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
  exact htot

/-- Reconstructing `fromExtDiffRow` from a bounded zero-sum extended difference row recovers `d`.
-/
theorem extDiffRow_fromExtDiffRow {m : ℕ} (hm : 0 < m) {d : Fin (2 * m) → ℤ}
    (hbnd : ∀ j : Fin (2 * m), -(m : ℤ) ≤ d j ∧ d j < (m : ℤ))
    (hsum : (∑ j : Fin (2 * m), d j) % ((2 * m : ℕ) : ℤ) = 0) :
    extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) = d := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have hsum_r := sum_extDiffRow_modEq_zero hm (fromExtDiffRow (by omega : 0 < 2 * m) d)
  have hlt_eq : ∀ j : Fin (2 * m - 1),
      extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨j.val, by omega⟩ =
        d ⟨j.val, by omega⟩ := by
    intro j
    rw [extDiffRow_of_lt _ ⟨j.val, by omega⟩ j.isLt, Fin.eta, diffRow_fromExtDiffRow]
    have hv := diffRowOfExt_val_coe (by omega : 0 < 2 * m) d j
    have hdj := hbnd ⟨j.val, by omega⟩
    rw [hhalf] at hv ⊢
    have he : (d ⟨j.val, by omega⟩ + (m : ℤ)) % ((2 * m : ℕ) : ℤ) =
        d ⟨j.val, by omega⟩ + (m : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hsum_eq : (∑ j : Fin (2 * m - 1),
      extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨j.val, by omega⟩) =
      ∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ := Finset.sum_congr rfl fun j _ ↦ hlt_eq j
  rw [sum_fin_split_last (by omega), hsum_eq] at hsum_r
  rw [sum_fin_split_last (by omega)] at hsum
  have hlast_e : extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨2 * m - 1, by omega⟩ =
      d ⟨2 * m - 1, by omega⟩ := by
    have hb_last := hbnd ⟨2 * m - 1, by omega⟩
    have hr_last : -(m : ℤ) ≤
        extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨2 * m - 1, by omega⟩ ∧
        extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨2 * m - 1, by omega⟩ < (m : ℤ) := by
      rw [extDiffRow_last (by omega), hhalf]
      have hv := (finSubMod (2 * m) (fromExtDiffRow (by omega : 0 < 2 * m) d ⟨0, by omega⟩)
        (fromExtDiffRow (by omega : 0 < 2 * m) d ⟨2 * m - 1, by omega⟩)).isLt
      omega
    have hdiff_mod : (extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d) ⟨2 * m - 1, by omega⟩ -
        d ⟨2 * m - 1, by omega⟩) % ((2 * m : ℕ) : ℤ) = 0 := by
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hsum_r.trans hsum.symm)
      simpa using hsub
    rcases Int.dvd_of_emod_eq_zero hdiff_mod with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have : ((2 * m : ℕ) : ℤ) * k ≤ -((2 * m : ℕ) : ℤ) :=
          (Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -1)
            (by omega : (0 : ℤ) ≤ 2 * m)).trans_eq (Int.mul_neg_one _)
        omega
      · have : ((2 * m : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) * k :=
          (Int.mul_one _).symm.trans_le
            (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (by omega : (0 : ℤ) ≤ 2 * m))
        omega
    subst hk0; omega
  ext j
  by_cases hj : j.val < 2 * m - 1
  · exact hlt_eq ⟨j.val, hj⟩
  · have heq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [heq]; exact hlast_e

end Reconstruction

/-! ### Lemma 3.1: Properties of Extended Difference Rows -/

section Lemma31

/-- Exact formula for cyclic distance of even order `2 * m`:
`dist(a, b) = m - |((a - b) mod 2m) - m|`. -/
theorem cyclicDist_eq_half_sub_abs {m : ℕ} (a b : Fin (2 * m)) :
    (cyclicDist (2 * m) a b : ℤ) =
      (m : ℤ) - |((finSubMod (2 * m) a b).val : ℤ) - (m : ℤ)| := by
  by_cases hab : a = b
  · subst hab; simp
  · have hsum := finSubMod_add_swap_eq hab
    have ha := (finSubMod (2 * m) a b).isLt
    have hb := (finSubMod (2 * m) b a).isLt
    rw [cyclicDist_def]
    rcases le_total (finSubMod (2 * m) a b).val m with hle | hge <;>
      rcases le_total (finSubMod (2 * m) a b).val (finSubMod (2 * m) b a).val with hmin | hmin
    · rw [min_eq_left hmin, abs_of_nonpos (by omega)]; omega
    · rw [min_eq_right hmin, abs_of_nonpos (by omega)]; omega
    · rw [min_eq_left hmin, abs_of_nonneg (by omega)]; omega
    · rw [min_eq_right hmin, abs_of_nonneg (by omega)]; omega

/-- Each interior entry of `extDiffRow r` has absolute value at most `n / 2 - rowInnerDist r`. -/
theorem extDiffRow_abs_le {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m) → Fin (2 * m))
    (j : Fin (2 * m - 1)) :
    |extDiffRow r ⟨j.val, by omega⟩| ≤ (m : ℤ) - (rowInnerDist r : ℤ) := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have hed : extDiffRow r ⟨j.val, by omega⟩ = ((diffRow r j).val : ℤ) - (m : ℤ) := by
    rw [extDiffRow_of_lt _ ⟨j.val, by omega⟩ j.isLt, Fin.eta, hhalf]
  have hle : rowInnerDist r ≤
      cyclicDist (2 * m) (r ⟨j.val + 1, by omega⟩) (r ⟨j.val, by omega⟩) := by
    rw [cyclicDist_comm]
    exact (le_rowInnerDist_iff (by omega) r).mp le_rfl j
  have hcd := cyclicDist_eq_half_sub_abs (r ⟨j.val + 1, by omega⟩) (r ⟨j.val, by omega⟩)
  rw [← diffRow_apply] at hcd
  rw [hed]
  omega

/-- For even order `n = 2 * m ≥ 2`, `rowInnerDist r = m - max_{j < n - 1} |ε_j|`. -/
theorem rowInnerDist_eq_half_sub_max {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m) → Fin (2 * m)) :
    (rowInnerDist r : ℤ) =
      (m : ℤ) - (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun j : Fin (2 * m - 1) ↦ |extDiffRow r ⟨j.val, by omega⟩|) := by
  let hne : (Finset.univ : Finset (Fin (2 * m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let mx := Finset.univ.sup' hne fun j : Fin (2 * m - 1) ↦ |extDiffRow r ⟨j.val, by omega⟩|
  change (rowInnerDist r : ℤ) = (m : ℤ) - mx
  have hle_mx : (rowInnerDist r : ℤ) ≤ (m : ℤ) - mx := by
    have h1 : mx ≤ (m : ℤ) - (rowInnerDist r : ℤ) :=
      Finset.sup'_le _ _ fun j _ ↦ extDiffRow_abs_le hm r j
    dsimp only [mx] at h1 ⊢
    omega
  have hmx_le : (m : ℤ) - mx ≤ (rowInnerDist r : ℤ) := by
    obtain ⟨_, j₀, hj₀⟩ := (rowInnerDist_eq_iff (by omega : 2 ≤ 2 * m) r).mp rfl
    have hcd := cyclicDist_eq_half_sub_abs (r ⟨j₀.val + 1, by omega⟩) (r ⟨j₀.val, by omega⟩)
    rw [← diffRow_apply, cyclicDist_comm, hj₀] at hcd
    have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
    have hed : extDiffRow r ⟨j₀.val, by omega⟩ = ((diffRow r j₀).val : ℤ) - (m : ℤ) := by
      rw [extDiffRow_of_lt _ ⟨j₀.val, by omega⟩ j₀.isLt, Fin.eta, hhalf]
    have hle : |((diffRow r j₀).val : ℤ) - (m : ℤ)| ≤ mx :=
      hed ▸ Finset.le_sup' (fun j : Fin (2 * m - 1) ↦ |extDiffRow r ⟨j.val, by omega⟩|)
        (Finset.mem_univ j₀)
    dsimp only [mx] at hle ⊢
    omega
  exact le_antisymm hle_mx hmx_le

/-- On normal rows of even order, `extDiffTail` uniquely determines the final entry `r (n - 1)`. -/
theorem extDiffTail_inj_last {m : ℕ} (hm : 0 < m) {r₁ r₂ : Fin (2 * m) → Fin (2 * m)}
    (hr₁ : r₁ ⟨0, by omega⟩ = ⟨0, by omega⟩) (hr₂ : r₂ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (htail : extDiffTail (by omega) r₁ = extDiffTail (by omega) r₂) :
    r₁ ⟨2 * m - 1, by omega⟩ = r₂ ⟨2 * m - 1, by omega⟩ := by
  simp only [extDiffTail_def, extDiffRow_last (by omega : 0 < 2 * m), hr₁, hr₂] at htail
  have hval : (finSubMod (2 * m) ⟨0, by omega⟩ (r₁ ⟨2 * m - 1, by omega⟩)).val =
      (finSubMod (2 * m) ⟨0, by omega⟩ (r₂ ⟨2 * m - 1, by omega⟩)).val := by omega
  have heq := Fin.ext hval
  have h1 := congrArg (finNegMod (2 * m)) heq
  simpa [finNegMod_finSubMod, finSubMod_zero] using h1

/-- Repaired cyclicity criterion: for even order `2 * m` (`m ≥ 1`), a normal row `r` is a
cyclic row of distance `≥ k` iff `k ≤ rowInnerDist r` and `|extDiffTail hn r| ≤ m - k`. -/
theorem isCyclicRow_iff_extDiffTail_le {m k : ℕ} (hm : 1 ≤ m)
    {r : Fin (2 * m) → Fin (2 * m)} (hr : IsNormalRow (by omega) r) :
    IsCyclicRow r k ↔
      k ≤ rowInnerDist r ∧ |extDiffTail (by omega) r| ≤ (m : ℤ) - (k : ℤ) := by
  rw [isCyclicRow_iff, ← le_rowInnerDist_iff (by omega)]
  have hcd := cyclicDist_eq_half_sub_abs (r ⟨0, by omega⟩) (r ⟨2 * m - 1, by omega⟩)
  have htail : extDiffTail (by omega) r =
      ((finSubMod (2 * m) (r ⟨0, by omega⟩) (r ⟨2 * m - 1, by omega⟩)).val : ℤ) - (m : ℤ) := by
    rw [extDiffTail_def, extDiffRow_last (by omega)]
    have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
    rw [hhalf]
  rw [← htail, cyclicDist_comm] at hcd
  constructor
  · rintro ⟨_, hdist, hwrap⟩
    refine ⟨hdist, ?_⟩
    have hw := hwrap (by omega)
    omega
  · rintro ⟨hdist, hle⟩
    refine ⟨hr.1, hdist, fun _ ↦ ?_⟩
    omega

/-- Counterexample showing that including `ε_n = h` inside the sum `h + ∑_{j=1}^n ε_j` fails
the modular zero-sum identity `h + ∑_{j=1}^n ε_j ≡ 0 (mod n)` at `n = 6`. -/
theorem lemma_extDiffRow_sum_counterexample :
    let r : Fin 6 → Fin 6 := ![0, 2, 4, 1, 3, 5]
    IsNormalMiDRow (by omega : 0 < 6) r ∧
    (extDiffTail (by omega : 0 < 6) r + ∑ j : Fin 6, extDiffRow r j) % (6 : ℤ) ≠ 0 ∧
    (∑ j : Fin 6, extDiffRow r j) % (6 : ℤ) = 0 := by
  intro r
  have hlat : IsLatinRow r := by
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    exact ⟨by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [r], rfl⟩
  have hdist : rowInnerDist r = 2 := by
    rw [rowInnerDist_eq_iff (by omega), le_rowInnerDist_iff (by omega)]
    refine ⟨?_, ⟨0, by omega⟩, ?_⟩
    · intro j; fin_cases j <;> decide
    · decide
  refine ⟨⟨⟨hlat, rfl⟩, hdist⟩, ?_, ?_⟩
  · decide
  · exact sum_extDiffRow_modEq_zero (by omega : 0 < 3) r

/-- Counterexample showing that both directions of the naive cyclicity bound `|h| ≤ k` fail at
`n = 6`: for `k = 2`, `r₁ = ![0, 2, 4, 1, 3, 5]` satisfies `|h| = 2 ≤ 2` yet is not cyclic
(`cyclicDist 6 5 0 = 1 < 2`); for `k = 1`, `r₂ = ![0, 1, 2, 4, 3, 5]` is cyclic of distance `1`
yet has `|h| = 2 > 1`. -/
theorem lemma_extDiffTail_cyclic_counterexample :
    let r₁ : Fin 6 → Fin 6 := ![0, 2, 4, 1, 3, 5]
    let r₂ : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
    (IsNormalMiDRow (by omega : 0 < 6) r₁ ∧ |extDiffTail (by omega) r₁| ≤ (2 : ℤ) ∧
      ¬ IsCyclicRow r₁ 2) ∧
    (IsNormalRow (by omega : 0 < 6) r₂ ∧ rowInnerDist r₂ = 1 ∧ IsCyclicRow r₂ 1 ∧
      ¬ (|extDiffTail (by omega) r₂| ≤ (1 : ℤ))) := by
  intro r₁ r₂
  have hlat₁ : IsLatinRow r₁ := by
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    exact ⟨by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [r₁], rfl⟩
  have hdist₁ : rowInnerDist r₁ = 2 := by
    rw [rowInnerDist_eq_iff (by omega), le_rowInnerDist_iff (by omega)]
    exact ⟨fun j ↦ by fin_cases j <;> decide, ⟨0, by omega⟩, by decide⟩
  have hlat₂ : IsLatinRow r₂ := by
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    exact ⟨by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [r₂], rfl⟩
  have hdist₂ : rowInnerDist r₂ = 1 := by
    rw [rowInnerDist_eq_iff (by omega), le_rowInnerDist_iff (by omega)]
    exact ⟨fun j ↦ by fin_cases j <;> decide, ⟨0, by omega⟩, by decide⟩
  refine ⟨⟨⟨⟨hlat₁, rfl⟩, hdist₁⟩, by decide, fun hcyc ↦ ?_⟩,
    ⟨⟨hlat₂, rfl⟩, hdist₂, ⟨hlat₂, fun j ↦ by fin_cases j <;> decide, fun _ ↦ ?_⟩,
      by decide⟩⟩
  · have hwrap := hcyc.2.2 (by omega)
    have hbad : ¬ 2 ≤ cyclicDist 6 (r₁ 5) (r₁ 0) := by decide
    exact hbad hwrap
  · change 1 ≤ cyclicDist 6 (r₂ 5) (r₂ 0)
    decide

end Lemma31

/-! ### Even-Order MiD Extended Difference Row Characterization -/

section EvenMiDChar

/-- For even order `n = 2 * m ≥ 4`, a normal row has maximum inner distance `m - 1` iff every
interior extended difference entry has absolute value at most `1`. -/
theorem isNormalMiDRow_even_iff {m : ℕ} (hm : 2 ≤ m) {r : Fin (2 * m) → Fin (2 * m)} :
    IsNormalMiDRow (by omega) r ↔
      IsNormalRow (by omega) r ∧ ∀ j : Fin (2 * m - 1), |extDiffRow r ⟨j.val, by omega⟩| ≤ 1 := by
  rw [isNormalMiDRow_iff, show (2 * m - 1) / 2 = m - 1 by omega]
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  constructor
  · rintro ⟨hr, hdist⟩
    refine ⟨hr, fun j ↦ ?_⟩
    have hle := extDiffRow_abs_le (by omega) r j
    rw [hdist] at hle
    omega
  · rintro ⟨hr, hbd⟩
    refine ⟨hr, le_antisymm ?_ ?_⟩
    · simpa [show (2 * m - 1) / 2 = m - 1 by omega] using rowInnerDist_le_max (by omega) hr.1
    · rw [le_rowInnerDist_iff (by omega)]
      intro j
      have hcd := cyclicDist_eq_half_sub_abs (r ⟨j.val + 1, by omega⟩) (r ⟨j.val, by omega⟩)
      rw [← diffRow_apply, cyclicDist_comm] at hcd
      have hj : |((diffRow r j).val : ℤ) - (m : ℤ)| ≤ 1 := by
        simpa [extDiffRow_of_lt _ ⟨j.val, by omega⟩ j.isLt, Fin.eta, hhalf] using hbd j
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      omega

/-- Every entry of `extDiffRow r` for a Latin row `r` of even order `2 * m` lies in
`[1 - m, m - 1]`. -/
theorem extDiffRow_bounds_of_isLatinRow {m : ℕ} (hm : 1 ≤ m)
    {r : Fin (2 * m) → Fin (2 * m)} (hr : IsLatinRow r) (j : Fin (2 * m)) :
    1 - (m : ℤ) ≤ extDiffRow r j ∧ extDiffRow r j ≤ (m : ℤ) - 1 := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffRow_of_lt r j hj, hhalf]
    have hne : r ⟨j.val + 1, by omega⟩ ≠ r ⟨j.val, by omega⟩ := by
      intro h; have := congrArg Fin.val (hr.injective h); dsimp only at this; omega
    have hpos : (diffRow r ⟨j.val, hj⟩).val ≠ 0 := by
      rw [diffRow_apply]; exact mt (finSubMod_val_eq_zero_iff _ _ _).mp hne
    have hlt := (diffRow r ⟨j.val, hj⟩).isLt
    omega
  · have hj_eq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hj_eq, extDiffRow_last (by omega), hhalf]
    have hne : r ⟨0, by omega⟩ ≠ r ⟨2 * m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val (hr.injective h); dsimp only at this; omega
    have hpos : (finSubMod (2 * m) (r ⟨0, by omega⟩) (r ⟨2 * m - 1, by omega⟩)).val ≠ 0 :=
      mt (finSubMod_val_eq_zero_iff _ _ _).mp hne
    have hlt := (finSubMod (2 * m) (r ⟨0, by omega⟩) (r ⟨2 * m - 1, by omega⟩)).isLt
    omega

private lemma extDiff_bounds_aux {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hint : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1)
    (htail : 1 - (m : ℤ) ≤ d ⟨2 * m - 1, by omega⟩ ∧ d ⟨2 * m - 1, by omega⟩ ≤ (m : ℤ) - 1) :
    ∀ j : Fin (2 * m), -(m : ℤ) ≤ d j ∧ d j < (m : ℤ) := by
  intro j
  by_cases hj : j.val < 2 * m - 1
  · have h := hint ⟨j.val, hj⟩
    have hj_eta : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j :=
      Fin.ext rfl
    rw [hj_eta, abs_le] at h
    omega
  · have heq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [heq]; omega

/-- Characterization of extended difference rows of maximum inner distance for even `n = 2 * m ≥ 4`.
-/
theorem isExtDiffRowMiD_iff_spec {m : ℕ} (hm : 2 ≤ m) (d : Fin (2 * m) → ℤ) :
    IsExtDiffRowMiD d ↔
      (∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) ∧
      (1 - (m : ℤ) ≤ d ⟨2 * m - 1, by omega⟩ ∧ d ⟨2 * m - 1, by omega⟩ ≤ (m : ℤ) - 1) ∧
      (∑ j : Fin (2 * m), d j) % ((2 * m : ℕ) : ℤ) = 0 ∧
      IsValidDiffRow (diffRowOfExt (by omega) d) := by
  constructor
  · rintro ⟨_, r, ⟨hr, hdist⟩, rfl⟩
    have hmid := (isNormalMiDRow_even_iff hm).mp ⟨hr, hdist⟩
    have hbnd := extDiffRow_bounds_of_isLatinRow (by omega) hr.1 ⟨2 * m - 1, by omega⟩
    have hsum := sum_extDiffRow_modEq_zero (by omega) r
    have hval : IsValidDiffRow (diffRowOfExt (by omega) (extDiffRow r)) := by
      rw [diffRowOfExt_extDiffRow (by omega)]
      exact (isLatinRow_iff_isValidDiffRow (by omega) r).mp hr.1
    exact ⟨hmid.2, hbnd, hsum, hval⟩
  · rintro ⟨hint, htail, hsum, hval⟩
    set r := fromExtDiffRow (by omega : 0 < 2 * m) d
    have hbnd := extDiff_bounds_aux hm hint htail
    have hed : extDiffRow r = d := extDiffRow_fromExtDiffRow (by omega) hbnd hsum
    have hlat : IsLatinRow r := (isLatinRow_fromDiffRow_iff (by omega) ⟨0, by omega⟩ _).mpr hval
    have hnorm : IsNormalRow (by omega) r := ⟨hlat, fromExtDiffRow_zero (by omega) d⟩
    have hmid : IsNormalMiDRow (by omega) r := by
      rw [isNormalMiDRow_even_iff hm]
      exact ⟨hnorm, fun j ↦ by rw [hed]; exact hint j⟩
    exact ⟨by omega, r, hmid, hed⟩

/-- Bijection between normal maximum-inner-distance rows and valid extended difference rows for
even order `2 * m` (`m ≥ 2`). -/
def normalMiDRowEquivExtDiffRow {m : ℕ} (hm : 2 ≤ m) :
    {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r} ≃
      {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d} where
  toFun r := ⟨extDiffRow r.1, ⟨by omega, r.1, r.2, rfl⟩⟩
  invFun d :=
    ⟨fromExtDiffRow (by omega) d.1, by
      have hspec := (isExtDiffRowMiD_iff_spec hm d.1).mp d.2
      have hbnd := extDiff_bounds_aux hm hspec.1 hspec.2.1
      have hed : extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) d.1) = d.1 :=
        extDiffRow_fromExtDiffRow (by omega) hbnd hspec.2.2.1
      rw [isNormalMiDRow_even_iff hm]
      refine ⟨⟨(isLatinRow_fromDiffRow_iff (by omega) ⟨0, by omega⟩ _).mpr hspec.2.2.2,
        fromExtDiffRow_zero (by omega) d.1⟩, fun j ↦ ?_⟩
      rw [hed]; exact hspec.1 j⟩
  left_inv r := Subtype.ext (fromExtDiffRow_extDiffRow (by omega) r.2.1.2)
  right_inv d := by
    apply Subtype.ext
    dsimp only
    have hspec := (isExtDiffRowMiD_iff_spec hm d.1).mp d.2
    exact extDiffRow_fromExtDiffRow (by omega)
      (extDiff_bounds_aux hm hspec.1 hspec.2.1) hspec.2.2.1

end EvenMiDChar

/-! ### Row Symmetries: Negation, Reversal, and Rotation -/

section Symmetries

/-- Negation of a row modulo `n`: `j ↦ (- r j) mod n`. -/
def rowNeg {n : ℕ} (r : Fin n → Fin n) : Fin n → Fin n :=
  fun j ↦ finNegMod n (r j)

/-- Evaluating `rowNeg r` at `j`. -/
@[simp, grind =] lemma rowNeg_apply {n : ℕ} (r : Fin n → Fin n) (j : Fin n) :
    rowNeg r j = finNegMod n (r j) := rfl

private lemma finNegMod_bijective {n : ℕ} : Function.Bijective (finNegMod n) :=
  ⟨fun x y h ↦ by have h1 := congrArg (finNegMod n) h; simpa using h1,
    fun y ↦ ⟨finNegMod n y, finNegMod_finNegMod n y⟩⟩

private lemma finNegMod_finAddMod {n : ℕ} (a b : Fin n) :
    finNegMod n (finAddMod n a b) = finAddMod n (finNegMod n a) (finNegMod n b) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hz : ∀ x : Fin n, finAddMod n (finNegMod n x) x = ⟨0, hn⟩ := fun x ↦ by
    rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]; exact Fin.ext (finSubMod_self _)
  apply finAddMod_right_cancel (c := finAddMod n a b)
  rw [hz, finAddMod_assoc, finAddMod_comm _ (finNegMod n b), finAddMod_assoc,
    finAddMod_comm _ b (finNegMod n b), hz, finAddMod_zero, hz]

/-- Negating a row preserves `IsLatinRow`. -/
lemma isLatinRow_rowNeg {n : ℕ} {r : Fin n → Fin n} (hr : IsLatinRow r) :
    IsLatinRow (rowNeg r) :=
  finNegMod_bijective.comp hr

/-- Negating a row preserves `rowInnerDist`. -/
@[simp] lemma rowInnerDist_rowNeg {n : ℕ} (r : Fin n → Fin n) :
    rowInnerDist (rowNeg r) = rowInnerDist r := by
  simp only [rowInnerDist_def, rectInnerDist_def]
  split_ifs with h
  · congr 1; ext pq; exact cyclicDist_finNegMod n _ _
  · rfl

private lemma extDiffNeg_sub_step {m : ℕ} (a b : Fin (2 * m)) (hab : a ≠ b) :
    ((finSubMod (2 * m) (finNegMod (2 * m) a) (finNegMod (2 * m) b)).val : ℤ) - (m : ℤ) =
      -(((finSubMod (2 * m) a b).val : ℤ) - (m : ℤ)) := by
  have hsub : finSubMod (2 * m) (finNegMod (2 * m) a) (finNegMod (2 * m) b) =
      finNegMod (2 * m) (finSubMod (2 * m) a b) := by
    rw [finSubMod_eq_finAddMod_finNegMod, finNegMod_finNegMod, finNegMod_finSubMod,
      finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]
  rw [hsub, finNegMod_val]
  have hnz : (finSubMod (2 * m) a b).val ≠ 0 := mt (finSubMod_val_eq_zero_iff _ _ _).mp hab
  have hlt := (finSubMod (2 * m) a b).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Negating a normal row of even order negates its extended difference row. -/
lemma extDiffRow_rowNeg {m : ℕ} (hm : 0 < m) {r : Fin (2 * m) → Fin (2 * m)}
    (hr : IsLatinRow r) :
    extDiffRow (rowNeg r) = extDiffNeg (extDiffRow r) := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  ext j
  simp only [extDiffNeg_apply]
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffRow_of_lt _ _ hj, extDiffRow_of_lt _ _ hj, hhalf]
    have hne : r ⟨j.val + 1, by omega⟩ ≠ r ⟨j.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hr.injective h); dsimp only at this; omega
    exact extDiffNeg_sub_step _ _ hne
  · have heq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [heq, extDiffRow_last (by omega), extDiffRow_last (by omega), hhalf]
    have hne : r ⟨0, by omega⟩ ≠ r ⟨2 * m - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hr.injective h); dsimp only at this; omega
    exact extDiffNeg_sub_step _ _ hne

/-- Pointwise negation preserves `IsExtDiffRowMiD` for even order. -/
theorem isExtDiffRowMiD_extDiffNeg {m : ℕ} (hm : 1 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) : IsExtDiffRowMiD (extDiffNeg d) := by
  obtain ⟨_, r, ⟨⟨hr, hr0⟩, hdist⟩, rfl⟩ := hd
  refine ⟨by omega, rowNeg r, ⟨⟨isLatinRow_rowNeg hr, ?_⟩, ?_⟩, extDiffRow_rowNeg (by omega) hr⟩
  · ext; simp [rowNeg_apply, hr0]
  · rw [rowInnerDist_rowNeg, hdist]

/-- Reversal of the first `n - 1` entries of an extended difference row, preserving `h`. -/
def extDiffRev {n : ℕ} (d : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ if hj : j.val < n - 1 then d ⟨n - 2 - j.val, by omega⟩ else d j

/-- Evaluating `extDiffRev d` at an interior index `j < n - 1`. -/
@[simp, grind =] lemma extDiffRev_of_lt {n : ℕ} (d : Fin n → ℤ) (j : Fin n)
    (hj : j.val < n - 1) :
    extDiffRev d j = d ⟨n - 2 - j.val, by omega⟩ := by
  simp [extDiffRev, hj]

/-- Evaluating `extDiffRev d` at the final index `n - 1`. -/
@[simp, grind =] lemma extDiffRev_last {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) :
    extDiffRev d ⟨n - 1, by omega⟩ = d ⟨n - 1, by omega⟩ := by
  simp [extDiffRev]

/-- `extDiffRev` is an involution. -/
@[simp] lemma extDiffRev_extDiffRev {n : ℕ} (d : Fin n → ℤ) :
    extDiffRev (extDiffRev d) = d := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRev_of_lt _ _ hj, extDiffRev_of_lt _ _ (by dsimp; omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hj_eq, extDiffRev_last hn, extDiffRev_last hn]

/-- Reversed normalized row `j ↦ r (n - 1) - r (n - 1 - j) (mod n)`. -/
def rowRev {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) : Fin n → Fin n :=
  fun j ↦ finSubMod n (r ⟨n - 1, by omega⟩) (r ⟨n - 1 - j.val, by omega⟩)

/-- Evaluating `rowRev` at `j`. -/
@[simp, grind =] lemma rowRev_apply {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) (j : Fin n) :
    rowRev hn r j = finSubMod n (r ⟨n - 1, by omega⟩) (r ⟨n - 1 - j.val, by omega⟩) := rfl

/-- Reversing a row preserves `IsNormalRow`. -/
lemma isNormalRow_rowRev {n : ℕ} (hn : 0 < n) {r : Fin n → Fin n} (hr : IsLatinRow r) :
    IsNormalRow hn (rowRev hn r) := by
  refine ⟨?_, ?_⟩
  · have hbij1 : Function.Bijective (fun j : Fin n ↦ (⟨n - 1 - j.val, by omega⟩ : Fin n)) :=
      ⟨fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
        fun b ↦ ⟨⟨n - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
    have hbij2 : Function.Bijective (finSubMod n (r ⟨n - 1, by omega⟩)) :=
      ⟨fun a b h ↦ by
        have h1 := congrArg (finSubMod n (r ⟨n - 1, by omega⟩)) h
        simpa [finSubMod_involutive] using h1,
      fun y ↦ ⟨finSubMod n (r ⟨n - 1, by omega⟩) y, finSubMod_involutive _ y⟩⟩
    exact hbij2.comp (hr.comp hbij1)
  · simp only [rowRev_apply, Nat.sub_zero]
    exact Fin.ext (finSubMod_self _)

/-- Reversing a row preserves `rowInnerDist`. -/
@[simp] lemma rowInnerDist_rowRev {n : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) :
    rowInnerDist (rowRev (by omega) r) = rowInnerDist r := by
  refine le_antisymm ?_ ?_
  · rw [le_rowInnerDist_iff hn]
    intro j
    have h := (le_rowInnerDist_iff hn (rowRev (by omega) r)).mp le_rfl ⟨n - 2 - j.val, by omega⟩
    simp only [rowRev_apply] at h
    have heq1 : (⟨n - 1 - (⟨n - 2 - j.val, by omega⟩ : Fin (n - 1)).val, by omega⟩ : Fin n) =
        ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨n - 1 - ((⟨n - 2 - j.val, by omega⟩ : Fin (n - 1)).val + 1), by omega⟩ : Fin n) =
        ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq1, heq2, finSubMod_eq_finAddMod_finNegMod, finSubMod_eq_finAddMod_finNegMod,
      cyclicDist_finAddMod_left, cyclicDist_finNegMod, cyclicDist_comm] at h
    exact h
  · rw [le_rowInnerDist_iff hn]
    intro j
    have h := (le_rowInnerDist_iff hn r).mp le_rfl ⟨n - 2 - j.val, by omega⟩
    simp only [rowRev_apply]
    have heq1 : (⟨n - 1 - (j.val + 1), by omega⟩ : Fin n) =
        ⟨(⟨n - 2 - j.val, by omega⟩ : Fin (n - 1)).val, by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨n - 1 - j.val, by omega⟩ : Fin n) =
        ⟨(⟨n - 2 - j.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq1, heq2, finSubMod_eq_finAddMod_finNegMod, finSubMod_eq_finAddMod_finNegMod,
      cyclicDist_finAddMod_left, cyclicDist_finNegMod, cyclicDist_comm]
    exact h

private lemma finSubMod_const_left_cancel {n : ℕ} (c a b : Fin n) :
    finSubMod n (finSubMod n c a) (finSubMod n c b) = finSubMod n b a := by
  apply finAddMod_right_cancel (c := a)
  rw [finAddMod_finSubMod_cancel]
  apply finAddMod_left_cancel (c := finSubMod n c b)
  rw [← finAddMod_assoc, finAddMod_comm n (finSubMod n c b), finAddMod_finSubMod_cancel,
    finAddMod_finSubMod_cancel, finAddMod_finSubMod_cancel]

/-- Taking `extDiffRow` of a reversed normal row yields `extDiffRev (extDiffRow r)`. -/
@[simp] lemma extDiffRow_rowRev {n : ℕ} (hn : 0 < n) {r : Fin n → Fin n}
    (hr0 : r ⟨0, hn⟩ = ⟨0, hn⟩) :
    extDiffRow (rowRev hn r) = extDiffRev (extDiffRow r) := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRow_of_lt _ _ hj, extDiffRev_of_lt _ _ hj,
      extDiffRow_of_lt _ ⟨n - 2 - j.val, by omega⟩ (by dsimp; omega)]
    congr 1
    simp only [diffRow_apply, rowRev_apply]
    have heq1 : (⟨n - 1 - (j.val + 1), by omega⟩ : Fin n) = ⟨n - 2 - j.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have heq2 : (⟨n - 1 - j.val, by omega⟩ : Fin n) = ⟨(n - 2 - j.val) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq1, heq2, finSubMod_const_left_cancel]
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hj_eq, extDiffRow_last hn, extDiffRev_last hn, extDiffRow_last hn]
    simp only [rowRev_apply, Nat.sub_zero]
    have h0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    have hself0 : finSubMod n (r ⟨n - 1, by omega⟩) (r ⟨n - 1, by omega⟩) = ⟨0, hn⟩ :=
      Fin.ext (finSubMod_self _)
    rw [h0, hr0, finSubMod_zero, hself0]

/-- Reversal of the first `n - 1` entries preserves `IsExtDiffRowMiD`. -/
theorem isExtDiffRowMiD_extDiffRev {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℤ}
    (hd : IsExtDiffRowMiD d) : IsExtDiffRowMiD (extDiffRev d) := by
  obtain ⟨_, r, ⟨hr, hdist⟩, rfl⟩ := hd
  refine ⟨by omega, rowRev (by omega) r, ⟨isNormalRow_rowRev (by omega) hr.1, ?_⟩,
    extDiffRow_rowRev (by omega) hr.2⟩
  rw [rowInnerDist_rowRev hn, hdist]

/-- Reversal preserves cyclicity of a reconstructed row. -/
theorem isCyclicRow_rowRev {n k : ℕ} (hn : 2 ≤ n) {r : Fin n → Fin n}
    (hr : IsCyclicRow r k) (hr0 : r ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    IsCyclicRow (rowRev (by omega) r) k := by
  refine ⟨(isNormalRow_rowRev (by omega) hr.1).1, ?_, fun _ ↦ ?_⟩
  · exact (le_rowInnerDist_iff hn _).mp (by
      rw [rowInnerDist_rowRev hn, le_rowInnerDist_iff hn]
      exact hr.2.1)
  · simp only [rowRev_apply, Nat.sub_zero]
    have hself : finSubMod n (r ⟨n - 1, by omega⟩) (r ⟨n - 1, by omega⟩) = ⟨0, by omega⟩ :=
      Fin.ext (finSubMod_self _)
    have h0' : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h0', hr0, finSubMod_zero, hself, ← hr0]
    exact hr.2.2 (by omega)

/-- Cyclic right shift of a normal row, normalized so index `0` equals `0`. -/
def rowCyclicShift {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) (k : ℕ) : Fin n → Fin n :=
  fun j ↦ finSubMod n (r ⟨(j.val + n - k % n) % n, Nat.mod_lt _ hn⟩)
    (r ⟨(n - k % n) % n, Nat.mod_lt _ hn⟩)

/-- Evaluating `rowCyclicShift` at `j`. -/
@[simp, grind =] lemma rowCyclicShift_apply {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) (k : ℕ)
    (j : Fin n) :
    rowCyclicShift hn r k j =
      finSubMod n (r ⟨(j.val + n - k % n) % n, Nat.mod_lt _ hn⟩)
        (r ⟨(n - k % n) % n, Nat.mod_lt _ hn⟩) := rfl

private lemma cyclicShift_index_bijective {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Function.Bijective (fun j : Fin n ↦
      (⟨(j.val + n - k % n) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h ↦ ?_, rfl⟩
  have heq : finSubMod n a ⟨k % n, Nat.mod_lt k hn⟩ = finSubMod n b ⟨k % n, Nat.mod_lt k hn⟩ :=
    Fin.ext (congrArg Fin.val h)
  have ha := congrArg (fun x ↦ finAddMod n x ⟨k % n, Nat.mod_lt k hn⟩) heq
  simpa [finAddMod_finSubMod_cancel] using ha

private lemma cyclicShift_idx_succ {n : ℕ} (hn : 0 < n) (j : Fin n) (k : ℕ) :
    (⟨((j.val + 1) % n + n - k % n) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨((j.val + n - k % n) % n + 1) % n, Nat.mod_lt _ hn⟩ := by
  ext; dsimp only
  have hk : k % n < n := Nat.mod_lt k hn
  have hj := j.isLt
  rw [show (j.val + 1) % n + n - k % n = (j.val + 1) % n + (n - k % n) by omega,
    show j.val + n - k % n = j.val + (n - k % n) by omega, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

/-- Shifting a cyclic row cyclically preserves `IsNormalRow` and `IsCyclicRow`. -/
theorem isCyclicRow_rowCyclicShift {n c : ℕ} (hn : 2 ≤ n) {r : Fin n → Fin n}
    (hr : IsCyclicRow r c) (k : ℕ) :
    IsNormalRow (by omega) (rowCyclicShift (by omega) r k) ∧
      IsCyclicRow (rowCyclicShift (by omega) r k) c := by
  have h0_eq : rowCyclicShift (by omega) r k ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by simp only [rowCyclicShift_apply, zero_add]; exact finSubMod_self _)
  have hlat : IsLatinRow (rowCyclicShift (by omega) r k) := by
    have hsub : Function.Bijective (fun x ↦
        finSubMod n x (r ⟨(n - k % n) % n, Nat.mod_lt _ (by omega)⟩)) :=
      ⟨fun a b h ↦ by
        have h1 := congrArg (fun x ↦
          finAddMod n x (r ⟨(n - k % n) % n, Nat.mod_lt _ (by omega)⟩)) h
        simpa [finAddMod_finSubMod_cancel] using h1,
      fun y ↦ ⟨finAddMod n y _, finSubMod_finAddMod_cancel n y _⟩⟩
    exact hsub.comp (hr.1.comp (cyclicShift_index_bijective (by omega) k))
  have hstep : ∀ a : Fin n, c ≤ cyclicDist n (r a)
      (r ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro a
    by_cases ha : a.val < n - 1
    · have ha1 : (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      rw [ha1]
      exact hr.2.1 ⟨a.val, ha⟩
    · have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := a.isLt; omega)
      have h0' : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      rw [ha_eq, h0']
      exact hr.2.2 (by omega)
  have hshift_cd : ∀ j : Fin n,
      cyclicDist n (rowCyclicShift (by omega) r k j)
        (rowCyclicShift (by omega) r k ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) =
      cyclicDist n (r ⟨(j.val + n - k % n) % n, Nat.mod_lt _ (by omega)⟩)
        (r ⟨(((j.val + n - k % n) % n) + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun j ↦ by
    simp only [rowCyclicShift_apply, finSubMod_eq_finAddMod_finNegMod, cyclicDist_finAddMod_right]
    rw [cyclicShift_idx_succ (by omega) j k]
  refine ⟨⟨hlat, h0_eq⟩, hlat, fun j ↦ ?_, fun _ ↦ ?_⟩
  · have h1 := hshift_cd ⟨j.val, by omega⟩
    have hj1 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
    rw [hj1] at h1
    rw [h1]
    exact hstep _
  · have h1 := hshift_cd ⟨n - 1, by omega⟩
    have hj1 : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
    rw [hj1] at h1
    rw [h1]
    exact hstep _

/-- Taking `extDiffRow` of `rowCyclicShift` rotates `extDiffRow` right by `k`. -/
@[simp] lemma extDiffRow_rowCyclicShift {n : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) (k : ℕ) :
    extDiffRow (rowCyclicShift (by omega) r k) = extDiffRotate (extDiffRow r) k := by
  have hshift_sub : ∀ j : Fin n,
      finSubMod n (rowCyclicShift (by omega) r k ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
        (rowCyclicShift (by omega) r k j) =
      finSubMod n (r ⟨(((j.val + n - k % n) % n) + 1) % n, Nat.mod_lt _ (by omega)⟩)
        (r ⟨(j.val + n - k % n) % n, Nat.mod_lt _ (by omega)⟩) := fun j ↦ by
    simp only [rowCyclicShift_apply]
    rw [finSubMod_eq_finAddMod_finNegMod n (r _), finSubMod_eq_finAddMod_finNegMod n (r _),
      finSubMod_finAddMod_right, cyclicShift_idx_succ (by omega) j k]
  have hed_idx : ∀ a : Fin n,
      ((finSubMod n (r ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (r a)).val : ℤ) -
          (n / 2 : ℤ) = extDiffRow r a := fun a ↦ by
    by_cases ha : a.val < n - 1
    · have heq : (⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      rw [extDiffRow_of_lt _ _ ha, diffRow_apply, heq]
    · have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := a.isLt; omega)
      have heq : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      rw [ha_eq, extDiffRow_last (by omega), heq]
  ext j
  rw [extDiffRotate_apply, ← hed_idx _]
  by_cases hj : j.val < n - 1
  · rw [extDiffRow_of_lt _ _ hj, diffRow_apply]
    have h1 := hshift_sub j
    have heq : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
    rw [heq] at h1
    rw [h1]
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hj_eq, extDiffRow_last (by omega)]
    have h1 := hshift_sub ⟨n - 1, by omega⟩
    have heq : (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
    rw [heq] at h1
    rw [h1]

/-- Rotating a cyclic MiD extended difference row preserves `IsExtDiffRowMiD` and cyclicity. -/
theorem isExtDiffRowMiD_extDiffRotate {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1) (k : ℕ) :
    IsExtDiffRowMiD (extDiffRotate d k) ∧
      IsCyclicRow (fromExtDiffRow (by omega) (extDiffRotate d k)) (m - 1) := by
  obtain ⟨_, r, ⟨hr, hdist⟩, rfl⟩ := hd
  have hcyc_r : IsCyclicRow r (m - 1) := by
    rw [isCyclicRow_iff_extDiffTail_le (by omega) hr, extDiffTail_def]
    exact ⟨by omega, by omega⟩
  obtain ⟨hnorm', hcyc'⟩ := isCyclicRow_rowCyclicShift (by omega) hcyc_r k
  have hmid' : IsNormalMiDRow (by omega) (rowCyclicShift (by omega) r k) := by
    refine ⟨hnorm', le_antisymm ?_ ?_⟩
    · simpa [show (2 * m - 1) / 2 = m - 1 by omega] using rowInnerDist_le_max (by omega) hnorm'.1
    · rw [show (2 * m - 1) / 2 = m - 1 by omega, le_rowInnerDist_iff (by omega)]
      exact hcyc'.2.1
  have hed : extDiffRow (rowCyclicShift (by omega) r k) = extDiffRotate (extDiffRow r) k :=
    extDiffRow_rowCyclicShift (by omega) r k
  have hrec : fromExtDiffRow (by omega : 0 < 2 * m) (extDiffRotate (extDiffRow r) k) =
      rowCyclicShift (by omega) r k := by
    rw [← hed]
    exact fromExtDiffRow_extDiffRow (by omega) hnorm'.2
  exact ⟨⟨by omega, rowCyclicShift (by omega) r k, hmid', hed⟩, hrec ▸ hcyc'⟩

private lemma twoRow_row0 {n : ℕ} (f g : Fin n → Fin n) :
    (fun j ↦ if (0 : Fin 2).val = 0 then f j else g j) = f := rfl

private lemma twoRow_row1 {n : ℕ} (f g : Fin n → Fin n) :
    (fun j ↦ if (1 : Fin 2).val = 0 then f j else g j) = g := by
  ext j; simp

private lemma finAddMod_right_comm (n : ℕ) (a b c : Fin n) :
    finAddMod n (finAddMod n a b) c = finAddMod n (finAddMod n a c) b := by
  ext; simp only [finAddMod_val]; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

/-- `AreNeighbors` is symmetric. -/
theorem areNeighbors_symm {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (h : AreNeighbors d₁ d₂) : AreNeighbors d₂ d₁ := by
  obtain ⟨hn, r₁, r₂, s, hr₁, hr₂, rfl, rfl, hrect, hdist⟩ := h
  refine ⟨hn, r₂, r₁, finNegMod n s, hr₂, hr₁, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
    · fin_cases i
      · exact hr₂.1.1.injective
      · intro a b hab; exact hr₁.1.1.injective (finAddMod_right_cancel hab)
    · have ha' : finAddMod n (if a₁.val = 0 then r₂ j else rowAddShift r₁ (finNegMod n s) j) s =
          finAddMod n (if a₂.val = 0 then r₂ j else rowAddShift r₁ (finNegMod n s) j) s :=
        congrArg (fun x ↦ finAddMod n x s) ha
      have hl : ∀ a : Fin 2, finAddMod n
          (if a.val = 0 then r₂ j else rowAddShift r₁ (finNegMod n s) j) s =
          if (1 - a).val = 0 then r₁ j else rowAddShift r₂ s j := by
        intro a; fin_cases a <;> simp only [↓reduceIte, one_ne_zero, rowAddShift_apply]
        · rw [Fin.sub_def]; simp
        · rw [finAddMod_assoc, finAddMod_comm n (finNegMod n s) s,
            ← finSubMod_eq_finAddMod_finNegMod]
          have h0 : finSubMod n s s = ⟨0, hn⟩ := Fin.ext (finSubMod_self _)
          rw [h0, finAddMod_zero]; rfl
      rw [hl a₁, hl a₂] at ha'
      have hv := congrArg Fin.val (hrect.2 j ha')
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all
  · by_cases hn2 : 2 ≤ n
    · rw [le_rectInnerDist_two_iff hn2, twoRow_row0, twoRow_row1, rowInnerDist_rowAddShift]
        at hdist ⊢
      refine ⟨hdist.2.1, hdist.1, fun j ↦ ?_⟩
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, rowAddShift_apply]
      have hj := hdist.2.2 j
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, rowAddShift_apply] at hj
      rw [← cyclicDist_finAddMod_right n (r₁ j) (finAddMod n (r₂ j) s) (finNegMod n s),
        finAddMod_assoc] at hj
      have hs0 : finAddMod n s (finNegMod n s) = ⟨0, hn⟩ := by
        rw [← finSubMod_eq_finAddMod_finNegMod]; exact Fin.ext (finSubMod_self _)
      rw [hs0, finAddMod_zero, cyclicDist_comm] at hj
      exact hj
    · have hn1 : n = 1 := by omega
      subst hn1; simp

/-- Pointwise negation preserves `AreNeighbors` for even order. -/
theorem areNeighbors_extDiffNeg {m : ℕ} (hm : 2 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) : AreNeighbors (extDiffNeg d₁) (extDiffNeg d₂) := by
  obtain ⟨_, r₁, r₂, s, hr₁, hr₂, rfl, rfl, hrect, hdist⟩ := h
  have hrow_neg : ∀ j, rowAddShift (rowNeg r₂) (finNegMod (2 * m) s) j =
      finNegMod (2 * m) (rowAddShift r₂ s j) := fun j ↦ by
    simp only [rowAddShift_apply, rowNeg_apply, finNegMod_finAddMod]
  refine ⟨by omega, rowNeg r₁, rowNeg r₂, finNegMod (2 * m) s,
    ⟨⟨isLatinRow_rowNeg hr₁.1.1, by ext; simp [rowNeg_apply, hr₁.1.2]⟩,
      by rw [rowInnerDist_rowNeg]; exact hr₁.2⟩,
    ⟨⟨isLatinRow_rowNeg hr₂.1.1, by ext; simp [rowNeg_apply, hr₂.1.2]⟩,
      by rw [rowInnerDist_rowNeg]; exact hr₂.2⟩,
    extDiffRow_rowNeg (by omega) hr₁.1.1, extDiffRow_rowNeg (by omega) hr₂.1.1, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
    · fin_cases i
      · exact (isLatinRow_rowNeg hr₁.1.1).injective
      · intro a b hab
        simp only [one_ne_zero, ↓reduceIte, hrow_neg] at hab
        exact hrect.1 1 (finNegMod_bijective.injective hab)
    · have ha_eq : ∀ a : Fin 2,
          (if a.val = 0 then rowNeg r₁ j else rowAddShift (rowNeg r₂) (finNegMod (2 * m) s) j) =
          finNegMod (2 * m) (if a.val = 0 then r₁ j else rowAddShift r₂ s j) := fun a ↦ by
        fin_cases a <;> simp only [↓reduceIte, one_ne_zero, hrow_neg, rowNeg_apply]
      dsimp only at ha
      rw [ha_eq a₁, ha_eq a₂] at ha
      exact hrect.2 j (finNegMod_bijective.injective ha)
  · rw [le_rectInnerDist_two_iff (by omega), twoRow_row0, twoRow_row1,
      rowInnerDist_rowAddShift] at hdist
    rw [le_rectInnerDist_two_iff (by omega), twoRow_row0, twoRow_row1,
      rowInnerDist_rowAddShift, rowInnerDist_rowNeg, rowInnerDist_rowNeg]
    refine ⟨hdist.1, hdist.2.1, fun j ↦ ?_⟩
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hrow_neg, rowNeg_apply,
      cyclicDist_finNegMod]
    simpa only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using hdist.2.2 j

/-- Reversal of the first `n - 1` entries preserves `AreNeighbors`. -/
theorem areNeighbors_extDiffRev {m : ℕ} (hm : 2 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) : AreNeighbors (extDiffRev d₁) (extDiffRev d₂) := by
  obtain ⟨_, r₁, r₂, s, hr₁, hr₂, rfl, rfl, hrect, hdist⟩ := h
  set s' : Fin (2 * m) :=
    finSubMod (2 * m) (r₁ ⟨2 * m - 1, by omega⟩) (finAddMod (2 * m) (r₂ ⟨2 * m - 1, by omega⟩) s)
  have hrev2 : ∀ j : Fin (2 * m),
      rowAddShift (rowRev (by omega) r₂) s' j =
        finSubMod (2 * m) (r₁ ⟨2 * m - 1, by omega⟩)
          (rowAddShift r₂ s ⟨2 * m - 1 - j.val, by omega⟩) := fun j ↦ by
    simp only [rowAddShift_apply, rowRev_apply, s', finSubMod_eq_finAddMod_finNegMod,
      finNegMod_finAddMod]
    have hc : finAddMod (2 * m) (r₂ ⟨2 * m - 1, by omega⟩)
        (finNegMod (2 * m) (r₂ ⟨2 * m - 1, by omega⟩)) = ⟨0, by omega⟩ := by
      rw [← finSubMod_eq_finAddMod_finNegMod]; exact Fin.ext (finSubMod_self _)
    rw [← finAddMod_assoc, finAddMod_comm (2 * m) _ (r₁ ⟨2 * m - 1, by omega⟩),
      finAddMod_assoc (2 * m) (r₁ ⟨2 * m - 1, by omega⟩)]
    congr 1
    rw [← finAddMod_assoc (2 * m) _ (finNegMod (2 * m) (r₂ ⟨2 * m - 1, by omega⟩)),
      finAddMod_right_comm (2 * m) (r₂ ⟨2 * m - 1, by omega⟩)
        (finNegMod (2 * m) (r₂ ⟨2 * m - 1 - j.val, by omega⟩))
        (finNegMod (2 * m) (r₂ ⟨2 * m - 1, by omega⟩)),
      hc, zero_finAddMod]
  refine ⟨by omega, rowRev (by omega) r₁, rowRev (by omega) r₂, s',
    ⟨isNormalRow_rowRev (by omega) hr₁.1.1, by rw [rowInnerDist_rowRev (by omega)]; exact hr₁.2⟩,
    ⟨isNormalRow_rowRev (by omega) hr₂.1.1, by rw [rowInnerDist_rowRev (by omega)]; exact hr₂.2⟩,
    extDiffRow_rowRev (by omega) hr₁.1.2, extDiffRow_rowRev (by omega) hr₂.1.2, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
    · fin_cases i
      · exact (isNormalRow_rowRev (by omega) hr₁.1.1).1.injective
      · intro a b hab
        simp only [one_ne_zero, ↓reduceIte, hrev2] at hab
        have h1 := congrArg (finSubMod (2 * m) (r₁ ⟨2 * m - 1, by omega⟩)) hab
        simp only [finSubMod_involutive] at h1
        have hv := congrArg Fin.val (hrect.1 1 h1)
        dsimp only at hv
        exact Fin.ext (by omega)
    · have ha_eq : ∀ a : Fin 2,
          (if a.val = 0 then rowRev (by omega) r₁ j else rowAddShift (rowRev (by omega) r₂) s' j) =
          finSubMod (2 * m) (r₁ ⟨2 * m - 1, by omega⟩)
            (if a.val = 0 then r₁ ⟨2 * m - 1 - j.val, by omega⟩ else
              rowAddShift r₂ s ⟨2 * m - 1 - j.val, by omega⟩) := fun a ↦ by
        fin_cases a <;> simp only [↓reduceIte, one_ne_zero, rowRev_apply, hrev2]
      dsimp only at ha
      rw [ha_eq a₁, ha_eq a₂] at ha
      have h1 := congrArg (finSubMod (2 * m) (r₁ ⟨2 * m - 1, by omega⟩)) ha
      simp only [finSubMod_involutive] at h1
      exact hrect.2 ⟨2 * m - 1 - j.val, by omega⟩ h1
  · rw [le_rectInnerDist_two_iff (by omega), twoRow_row0, twoRow_row1,
      rowInnerDist_rowAddShift] at hdist
    rw [le_rectInnerDist_two_iff (by omega), twoRow_row0, twoRow_row1,
      rowInnerDist_rowAddShift, rowInnerDist_rowRev (by omega), rowInnerDist_rowRev (by omega)]
    refine ⟨hdist.1, hdist.2.1, fun j ↦ ?_⟩
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, rowRev_apply, hrev2,
      finSubMod_eq_finAddMod_finNegMod, cyclicDist_finAddMod_left, cyclicDist_finNegMod]
    simpa only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using
      hdist.2.2 ⟨2 * m - 1 - j.val, by omega⟩

end Symmetries

end Papers.arxiv_2112_13912
