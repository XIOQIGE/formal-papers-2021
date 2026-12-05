module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayukh Ghosh, Alex Kuiper, Roshan Mahes,
   Donato Maragno, "Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile
   Routing", arXiv:2112.01937, https://arxiv.org/abs/2112.01937. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Route Prediction Metrics (Section 4.1)

This module formalizes the route prediction evaluation metrics from Section 4.1 of Ghosh, Kuiper,
Mahes, and Maragno (*Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile
Routing*, `arXiv:2112.01937`) under standard Lean axioms.

## Main declarations

- `sdStop`, `sdSeq`, `sdZone`: stop-level and list-level sequence deviation, with nonnegativity,
  exact vanishing characterization (`sdStop a = 0 ↔ a = 1 ∨ a = Fin.revPerm`), and an explicit
  witness on `Fin 4` showing `sdStop` can exceed `1`.
- `erpEdit`, `erpEditLevenshtein`: insertion-deletion edit count via longest common subsequence
  (`PaperLib.Combinatorics.Words.EditDistance`) and Levenshtein edit distance, with metric
  properties, parity on permutations, and the bound `List.editDist u v ≤ erpEdit u v`.
- `travelMean`, `travelStd`, `yNorm`, `minTravelTime`, `minYNorm`, `timeNorm`, `erpNorm`:
  standardized and shifted normalized travel times and the stopwise `ERP_norm` discrepancy,
  including algebraic cancellation of the sample mean in `timeNorm`.
- `erpRatio`, `routeScore`, `performance`: the composite route score and multi-route average
  performance metric, together with the reversal degeneracy theorem (`routeScore_reverse_eq_zero`).

## Source correspondence

- `main.tex`, Section 4.1 (lines 488–536):
  - Sequence deviation (`SD_stop`, `SD_zone`): `sdStop`, `sdSeq`, `sdZone`.
  - Edit count (`ERP_edit`): `erpEdit`, `erpEditLevenshtein`.
  - Normalized travel time (`time_norm`, `ERP_norm`): `travelMean`, `travelStd`, `yNorm`,
    `minYNorm`, `timeNorm`, `erpNorm`.
  - Composite score (`ERP_ratio`, `route_score`, `Performance`, Eq. (4) ):
    `erpRatio`, `routeScore`, `performance`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2): Section 4.1 (line 535) states that
`route_score = 0` means the predicted and realized sequences are identical, whereas
`routeScore t A A.reverse = 0` for any duplicate-free route of length `≥ 3`
(`routeScore_reverse_eq_zero`), and `A = B` hits `0 / 0` (`routeScore_self`).
-/

@[expose] public section

namespace Papers.arxiv_2112_01937

section SequenceDeviation

/-- Stop-level sequence deviation $\mathrm{SD}_{\mathrm{stop}}$ for a permutation
`a : Equiv.Perm (Fin (n + 1))` tracing the realized visit indices $(0, 1, \dots, n)$ along the
predicted route. -/
noncomputable def sdStop {n : ℕ} (a : Equiv.Perm (Fin (n + 1))) : ℝ :=
  (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
    ∑ i : Fin n, (|((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| - 1)

/-- Definitional unfolding of `sdStop`. -/
@[grind =]
lemma sdStop_def {n : ℕ} (a : Equiv.Perm (Fin (n + 1))) :
    sdStop a = (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
      ∑ i : Fin n, (|((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| - 1) := rfl

private lemma abs_sub_fin_one_le {n : ℕ} (a : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    1 ≤ |((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| := by
  have hne : a i.succ ≠ a i.castSucc :=
    a.injective.ne (Fin.ne_of_gt Fin.castSucc_lt_succ)
  have hval : (a i.succ : ℕ) ≠ (a i.castSucc : ℕ) := Fin.val_ne_of_ne hne
  have hdiff : ((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ) ≠ 0 := by omega
  have habs : (1 : ℤ) ≤ |((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| :=
    Int.one_le_abs hdiff
  have habsR : (1 : ℝ) ≤ ((|((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| : ℤ) : ℝ) := by
    exact_mod_cast habs
  simpa [Int.cast_abs] using habsR

/-- The sequence deviation of the identity permutation is `0`. -/
@[simp, grind =]
theorem sdStop_one {n : ℕ} : sdStop (1 : Equiv.Perm (Fin (n + 1))) = 0 := by
  rw [sdStop_def]
  have hsum : (∑ i : Fin n,
      (|(((1 : Equiv.Perm (Fin (n + 1))) i.succ : ℕ) : ℝ) -
        (((1 : Equiv.Perm (Fin (n + 1))) i.castSucc : ℕ) : ℝ)| - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Fin.val_succ, Fin.val_castSucc]
  rw [hsum, mul_zero]

/-- The sequence deviation of the full reversal permutation `Fin.revPerm` is `0`. -/
@[simp, grind =]
theorem sdStop_revPerm {n : ℕ} : sdStop (Fin.revPerm : Equiv.Perm (Fin (n + 1))) = 0 := by
  rw [sdStop_def]
  have hsum : (∑ i : Fin n,
      (|((Fin.revPerm i.succ : ℕ) : ℝ) - ((Fin.revPerm i.castSucc : ℕ) : ℝ)| - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i.1 < n := i.isLt
    have h1 : (Fin.revPerm i.succ : ℕ) = n - (i.1 + 1) := by
      simp [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ]
    have h2 : (Fin.revPerm i.castSucc : ℕ) = n - i.1 := by
      simp [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc]
    rw [h1, h2]
    have hsub : ((n - (i.1 + 1) : ℕ) : ℝ) - ((n - i.1 : ℕ) : ℝ) = -1 := by
      have hle1 : i.1 + 1 ≤ n := hi
      have hle2 : i.1 ≤ n := Nat.le_of_lt hi
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
      push_cast
      ring
    rw [hsub]
    norm_num
  rw [hsum, mul_zero]

/-- Sequence deviation `sdStop` is always nonnegative. -/
theorem sdStop_nonneg {n : ℕ} (a : Equiv.Perm (Fin (n + 1))) : 0 ≤ sdStop a := by
  rw [sdStop_def]
  by_cases hn : 2 ≤ n
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpref : 0 ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    refine mul_nonneg hpref (Finset.sum_nonneg fun i _ ↦ ?_)
    linarith [abs_sub_fin_one_le a i]
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> simp

private lemma step_pos_of_first_pos {n : ℕ} (hn : 0 < n) (a : Equiv.Perm (Fin (n + 1)))
    (hstep : ∀ i : Fin n, |((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| = 1)
    (h0 : ((a ⟨1, Nat.succ_lt_succ hn⟩ : ℕ) : ℤ) -
      ((a ⟨0, Nat.succ_pos n⟩ : ℕ) : ℤ) = 1) :
    ∀ k : ℕ, (hk : k < n) →
      ((a ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℕ) : ℤ) -
        ((a ⟨k, Nat.lt_succ_of_lt hk⟩ : ℕ) : ℤ) = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hprev := ih hk'
    have hs := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (hstep ⟨k + 1, hk⟩)
    have hcast1 : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, Nat.succ_lt_succ hk⟩ := rfl
    have hcast2 : (⟨k + 1, hk⟩ : Fin n).castSucc = ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := rfl
    rw [hcast1, hcast2] at hs
    rcases hs with hup | hdn
    · exact hup
    · have hval_eq : (a ⟨k + 2, Nat.succ_lt_succ hk⟩ : ℕ) =
          (a ⟨k, Nat.lt_succ_of_lt hk'⟩ : ℕ) := by omega
      have hfin_eq : (⟨k + 2, Nat.succ_lt_succ hk⟩ : Fin (n + 1)) =
          ⟨k, Nat.lt_succ_of_lt hk'⟩ := a.injective (Fin.ext hval_eq)
      have : k + 2 = k := congrArg Fin.val hfin_eq
      omega

private lemma step_neg_of_first_neg {n : ℕ} (hn : 0 < n) (a : Equiv.Perm (Fin (n + 1)))
    (hstep : ∀ i : Fin n, |((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| = 1)
    (h0 : ((a ⟨1, Nat.succ_lt_succ hn⟩ : ℕ) : ℤ) -
      ((a ⟨0, Nat.succ_pos n⟩ : ℕ) : ℤ) = -1) :
    ∀ k : ℕ, (hk : k < n) →
      ((a ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℕ) : ℤ) -
        ((a ⟨k, Nat.lt_succ_of_lt hk⟩ : ℕ) : ℤ) = -1 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hprev := ih hk'
    have hs := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (hstep ⟨k + 1, hk⟩)
    have hcast1 : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, Nat.succ_lt_succ hk⟩ := rfl
    have hcast2 : (⟨k + 1, hk⟩ : Fin n).castSucc = ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := rfl
    rw [hcast1, hcast2] at hs
    rcases hs with hup | hdn
    · have hval_eq : (a ⟨k + 2, Nat.succ_lt_succ hk⟩ : ℕ) =
          (a ⟨k, Nat.lt_succ_of_lt hk'⟩ : ℕ) := by omega
      have hfin_eq : (⟨k + 2, Nat.succ_lt_succ hk⟩ : Fin (n + 1)) =
          ⟨k, Nat.lt_succ_of_lt hk'⟩ := a.injective (Fin.ext hval_eq)
      have : k + 2 = k := congrArg Fin.val hfin_eq
      omega
    · exact hdn

private lemma perm_fin_of_abs_step_one {n : ℕ} (a : Equiv.Perm (Fin (n + 1)))
    (hstep : ∀ i : Fin n, |((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| = 1) :
    a = 1 ∨ a = Fin.revPerm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    ext i
    have hi : i.1 < 1 := i.isLt
    have hai : (a i).1 < 1 := (a i).isLt
    change (a i).1 = i.1
    omega
  · have h0' := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (hstep ⟨0, hn⟩)
    have hcast1 : (⟨0, hn⟩ : Fin n).succ = ⟨1, Nat.succ_lt_succ hn⟩ := rfl
    have hcast2 : (⟨0, hn⟩ : Fin n).castSucc = ⟨0, Nat.succ_pos n⟩ := rfl
    rw [hcast1, hcast2] at h0'
    rcases h0' with hpos | hneg
    · left
      have hall := step_pos_of_first_pos hn a hstep hpos
      have hwalk : ∀ k : ℕ, (hk : k ≤ n) →
          ((a ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) : ℤ) =
            ((a ⟨0, Nat.succ_pos n⟩ : ℕ) : ℤ) + k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk_lt : k < n := hk
          have hk_le : k ≤ n := Nat.le_of_lt hk_lt
          have ihk := ih hk_le
          have hsk := hall k hk_lt
          omega
      have hnwalk := hwalk n le_rfl
      have hlt : (a ⟨n, Nat.lt_succ_self n⟩ : ℕ) ≤ n :=
        Nat.lt_succ_iff.mp (a ⟨n, Nat.lt_succ_self n⟩).isLt
      have ha0 : (a ⟨0, Nat.succ_pos n⟩ : ℕ) = 0 := by omega
      ext i
      have hi := hwalk i.1 (Nat.lt_succ_iff.mp i.isLt)
      have hfin : (⟨i.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.isLt)⟩ : Fin (n + 1)) = i :=
        Fin.ext rfl
      rw [hfin, ha0] at hi
      change (a i).1 = i.1
      omega
    · right
      have hall := step_neg_of_first_neg hn a hstep hneg
      have hwalk : ∀ k : ℕ, (hk : k ≤ n) →
          ((a ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) : ℤ) =
            ((a ⟨0, Nat.succ_pos n⟩ : ℕ) : ℤ) - k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk_lt : k < n := hk
          have hk_le : k ≤ n := Nat.le_of_lt hk_lt
          have ihk := ih hk_le
          have hsk := hall k hk_lt
          omega
      have hnwalk := hwalk n le_rfl
      have ha0_le : (a ⟨0, Nat.succ_pos n⟩ : ℕ) ≤ n :=
        Nat.lt_succ_iff.mp (a ⟨0, Nat.succ_pos n⟩).isLt
      have ha0 : (a ⟨0, Nat.succ_pos n⟩ : ℕ) = n := by omega
      ext i
      have hi := hwalk i.1 (Nat.lt_succ_iff.mp i.isLt)
      have hfin : (⟨i.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.isLt)⟩ : Fin (n + 1)) = i :=
        Fin.ext rfl
      rw [hfin, ha0] at hi
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega

/-- Exact characterization of vanishing sequence deviation for `2 ≤ n`: `sdStop a = 0` if and
only if `a` is the identity permutation or the full reversal `Fin.revPerm`. -/
theorem sdStop_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (a : Equiv.Perm (Fin (n + 1))) :
    sdStop a = 0 ↔ a = 1 ∨ a = Fin.revPerm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sdStop_def] at h
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpref : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by positivity
    have hsum : (∑ i : Fin n, (|((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| - 1)) = 0 :=
      (mul_eq_zero.mp h).resolve_left hpref
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        |((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by linarith [abs_sub_fin_one_le a i]).mp hsum
    refine perm_fin_of_abs_step_one a fun i ↦ ?_
    have hi := hterms i (Finset.mem_univ i)
    have habsR : |((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| = 1 := by linarith
    have habsZ : ((|((a i.succ : ℕ) : ℤ) - ((a i.castSucc : ℕ) : ℤ)| : ℤ) : ℝ) = (1 : ℤ) := by
      simpa [Int.cast_abs] using habsR
    exact_mod_cast habsZ
  · rcases h with rfl | rfl
    · exact sdStop_one
    · exact sdStop_revPerm

/-- Concrete permutation `(0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2)` on `Fin 4`, witnessing that `sdStop`
is not bounded above by `1`. -/
noncomputable def perm1302 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (![1, 3, 0, 2] : Fin 4 → Fin 4) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ?_, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all)

private lemma perm1302_val_0 : (perm1302 0 : ℕ) = 1 := rfl
private lemma perm1302_val_1 : (perm1302 1 : ℕ) = 3 := rfl
private lemma perm1302_val_2 : (perm1302 2 : ℕ) = 0 := rfl
private lemma perm1302_val_3 : (perm1302 3 : ℕ) = 2 := rfl

/-- On `perm1302 : Equiv.Perm (Fin 4)`, `sdStop` evaluates to `4 / 3`. -/
theorem sdStop_perm1302 : sdStop perm1302 = 4 / 3 := by
  rw [sdStop_def, Fin.sum_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]
  have h2s : (2 : Fin 3).succ = 3 := rfl
  have h2c : (2 : Fin 3).castSucc = 2 := rfl
  rw [h2s, h2c, perm1302_val_0, perm1302_val_1, perm1302_val_2, perm1302_val_3]
  norm_num

/-- Sequence deviation `sdStop` is not bounded above by `1`: `1 < sdStop perm1302`. -/
theorem one_lt_sdStop_perm1302 : 1 < sdStop perm1302 := by
  rw [sdStop_perm1302]
  norm_num

/-- List-level sequence deviation `sdSeq A B` (covering both `SD_stop` and `SD_zone`), computed by
tracing each consecutive pair of elements in `B` back to their positions `A.idxOf` in `A`. -/
noncomputable def sdSeq {α : Type*} [DecidableEq α] (A B : List α) : ℝ :=
  let n : ℕ := B.length - 1
  (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
    ∑ i : Fin n,
      (|((A.idxOf B[i.1 + 1] : ℕ) : ℝ) - ((A.idxOf B[i.1] : ℕ) : ℝ)| - 1)

/-- Definitional unfolding of `sdSeq`. -/
@[grind =]
lemma sdSeq_def {α : Type*} [DecidableEq α] (A B : List α) :
    sdSeq A B =
      (2 : ℝ) / (((B.length - 1 : ℕ) : ℝ) * (((B.length - 1 : ℕ) : ℝ) - 1)) *
        ∑ i : Fin (B.length - 1),
          (|((A.idxOf B[i.1 + 1] : ℕ) : ℝ) - ((A.idxOf B[i.1] : ℕ) : ℝ)| - 1) := rfl

/-- Zone-level sequence deviation `SD_zone(A, B)`, defined by applying `sdSeq` to zone sequences. -/
noncomputable def sdZone {α : Type*} [DecidableEq α] (A B : List α) : ℝ := sdSeq A B

/-- Definitional unfolding of `sdZone`. -/
@[simp, grind =]
lemma sdZone_def {α : Type*} [DecidableEq α] (A B : List α) : sdZone A B = sdSeq A B := rfl

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {A : List α} (hA : A.Nodup)
    {k : ℕ} (hk : k < A.length) : A.idxOf A[k] = k := by
  have hk' : A.idxOf A[k] < A.length := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  have heq : A[A.idxOf A[k]] = A[k] := List.getElem_idxOf hk'
  exact (List.Nodup.getElem_inj_iff hA).mp heq

/-- For `A = (0, 1, ..., n)` and `B = List.ofFn a`, `sdSeq A B` agrees with `sdStop a`. -/
theorem sdSeq_ofFn_perm {n : ℕ} (a : Equiv.Perm (Fin (n + 1))) :
    sdSeq (List.finRange (n + 1)) (List.ofFn a) = sdStop a := by
  rw [sdSeq_def, sdStop_def]
  have hlen : (List.ofFn a).length - 1 = n := by simp
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin n ↦
      (|((a i.succ : ℕ) : ℝ) - ((a i.castSucc : ℕ) : ℝ)| - 1)) fun i ↦ ?_]
  · rw [hlen]
  · have h1 : (List.ofFn a)[i.1 + 1]'(by have := i.isLt; omega) =
        a (finCongr hlen i).succ := by
      rw [List.getElem_ofFn]
      rfl
    have h2 : (List.ofFn a)[i.1]'(by have := i.isLt; omega) =
        a (finCongr hlen i).castSucc := by
      rw [List.getElem_ofFn]
      rfl
    rw [h1, h2, List.idxOf_finRange, List.idxOf_finRange]

/-- Permutation on `Fin (n + 1)` induced by tracing a list permutation `B.Perm A` (with `A.Nodup`
and `A.length = n + 1`) back to positions in `A`. -/
noncomputable def permOfListPerm {α : Type*} [DecidableEq α] {n : ℕ} {A B : List α}
    (hA : A.Nodup) (hlen : A.length = n + 1) (hperm : B.Perm A) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (n + 1) ↦
      have hiB : i.1 < B.length := by simpa [hperm.length_eq, hlen] using i.isLt
      ⟨A.idxOf B[i.1],
        by
          have hmem : B[i.1] ∈ A := hperm.mem_iff.mp (List.getElem_mem hiB)
          simpa [hlen] using List.idxOf_lt_length_of_mem hmem⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ ?_, rfl⟩
      have hiB : i.1 < B.length := by simpa [hperm.length_eq, hlen] using i.isLt
      have hjB : j.1 < B.length := by simpa [hperm.length_eq, hlen] using j.isLt
      have hiA : A.idxOf B[i.1] < A.length :=
        List.idxOf_lt_length_of_mem (hperm.mem_iff.mp (List.getElem_mem hiB))
      have hjA : A.idxOf B[j.1] < A.length :=
        List.idxOf_lt_length_of_mem (hperm.mem_iff.mp (List.getElem_mem hjB))
      have hidx : A.idxOf B[i.1] = A.idxOf B[j.1] := congrArg Fin.val hij
      have hB_eq : B[i.1] = B[j.1] := by
        rw [← List.getElem_idxOf hiA, ← List.getElem_idxOf hjA]
        congr 1
      have hB_nodup : B.Nodup := hperm.nodup_iff.mpr hA
      exact Fin.ext ((List.Nodup.getElem_inj_iff hB_nodup).mp hB_eq))

/-- Value of `permOfListPerm` at index `i` is `A.idxOf B[i]`. -/
lemma permOfListPerm_apply {α : Type*} [DecidableEq α] {n : ℕ} {A B : List α} (hA : A.Nodup)
    (hlen : A.length = n + 1) (hperm : B.Perm A) (i : Fin (n + 1)) :
    (permOfListPerm hA hlen hperm i : ℕ) =
      have hiB : i.1 < B.length := by simpa [hperm.length_eq, hlen] using i.isLt
      A.idxOf B[i.1] := rfl

/-- On duplicate-free lists of length `n + 1` with `B.Perm A`, `sdSeq A B` coincides with
`sdStop (permOfListPerm hA hlen hperm)`. -/
theorem sdSeq_eq_sdStop {α : Type*} [DecidableEq α] {n : ℕ} {A B : List α} (hA : A.Nodup)
    (hlen : A.length = n + 1) (hperm : B.Perm A) :
    sdSeq A B = sdStop (permOfListPerm hA hlen hperm) := by
  rw [sdSeq_def, sdStop_def]
  have hlenB : B.length - 1 = n := by rw [hperm.length_eq, hlen]; simp
  rw [Fintype.sum_equiv (finCongr hlenB) _ (fun i : Fin n ↦
      (|((permOfListPerm hA hlen hperm i.succ : ℕ) : ℝ) -
        ((permOfListPerm hA hlen hperm i.castSucc : ℕ) : ℝ)| - 1)) fun i ↦ ?_]
  · rw [hlenB]
  · rw [permOfListPerm_apply, permOfListPerm_apply]
    have hs : ((finCongr hlenB i).succ : ℕ) = i.1 + 1 := rfl
    have hc : ((finCongr hlenB i).castSucc : ℕ) = i.1 := rfl
    simp_rw [hs, hc]

/-- Sequence deviation `sdSeq A B` is nonnegative whenever `A` has no duplicates and `B.Perm A`. -/
theorem sdSeq_nonneg {α : Type*} [DecidableEq α] {A B : List α} (hA : A.Nodup)
    (hperm : B.Perm A) : 0 ≤ sdSeq A B := by
  rcases Nat.eq_zero_or_pos A.length with hzero | hpos
  · have hBnil : B = [] := List.length_eq_zero_iff.mp (hperm.length_eq.trans hzero)
    simp [sdSeq_def, hBnil]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [sdSeq_eq_sdStop hA hn hperm]
    exact sdStop_nonneg _

/-- The sequence deviation of a duplicate-free sequence with itself is `0`. -/
@[simp]
theorem sdSeq_self {α : Type*} [DecidableEq α] {A : List α} (hA : A.Nodup) :
    sdSeq A A = 0 := by
  rcases Nat.eq_zero_or_pos A.length with hzero | hpos
  · have hAnil : A = [] := List.length_eq_zero_iff.mp hzero
    simp [sdSeq_def, hAnil]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [sdSeq_eq_sdStop hA hn List.Perm.rfl]
    have hperm1 : permOfListPerm hA hn List.Perm.rfl = 1 := by
      ext i
      rw [permOfListPerm_apply]
      exact idxOf_getElem_of_nodup hA (by simpa [hn] using i.isLt)
    rw [hperm1, sdStop_one]

/-- The sequence deviation between a duplicate-free sequence `A` and its reversal `A.reverse`
is `0`. -/
theorem sdSeq_reverse {α : Type*} [DecidableEq α] {A : List α} (hA : A.Nodup) :
    sdSeq A A.reverse = 0 := by
  rcases Nat.eq_zero_or_pos A.length with hzero | hpos
  · have hAnil : A = [] := List.length_eq_zero_iff.mp hzero
    simp [hAnil]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [sdSeq_eq_sdStop hA hn (List.reverse_perm A)]
    have hpermRev : permOfListPerm hA hn (List.reverse_perm A) = Fin.revPerm := by
      ext i
      rw [permOfListPerm_apply]
      have hiA : i.1 < A.length := by simpa [hn] using i.isLt
      have hiRev : i.1 < A.reverse.length := by simpa using hiA
      have hget : A.reverse[i.1]'hiRev = A[A.length - 1 - i.1]'(by omega) :=
        List.getElem_reverse hiRev
      simp_rw [hget]
      rw [idxOf_getElem_of_nodup hA (by omega)]
      simp [Fin.revPerm_apply, Fin.val_rev, hn]
    rw [hpermRev, sdStop_revPerm]

/-- For a duplicate-free list `A` of length at least `3` and a permutation `B.Perm A`,
`sdSeq A B = 0` if and only if `B = A` or `B = A.reverse`. -/
theorem sdSeq_eq_zero_iff {α : Type*} [DecidableEq α] {A B : List α} (hA : A.Nodup)
    (hlen : 3 ≤ A.length) (hperm : B.Perm A) :
    sdSeq A B = 0 ↔ B = A ∨ B = A.reverse := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.length ≠ 0)
  have hn' : A.length = n + 1 := hn
  have hn2 : 2 ≤ n := by omega
  rw [sdSeq_eq_sdStop hA hn hperm, sdStop_eq_zero_iff hn2]
  constructor
  · rintro (h1 | hrev)
    · left
      refine List.ext_getElem (hperm.length_eq) fun i hiB hiA ↦ ?_
      have hi : i < n + 1 := by omega
      have hidx : A.idxOf B[i] = i := by
        have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) ↦ (p ⟨i, hi⟩ : ℕ)) h1
        rw [permOfListPerm_apply] at h
        simpa using h
      have hiidx : A.idxOf B[i] < A.length :=
        List.idxOf_lt_length_of_mem (hperm.mem_iff.mp (List.getElem_mem hiB))
      rw [← List.getElem_idxOf hiidx]
      simp [hidx]
    · right
      refine List.ext_getElem (by simpa using hperm.length_eq) fun i hiB hiR ↦ ?_
      have hlenB : B.length = n + 1 := hperm.length_eq.trans hn'
      have hi : i < n + 1 := by omega
      have hidx : A.idxOf B[i] = n - i := by
        have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) ↦ (p ⟨i, hi⟩ : ℕ)) hrev
        rw [permOfListPerm_apply] at h
        simpa [Fin.revPerm_apply, Fin.val_rev] using h
      have hiidx : A.idxOf B[i] < A.length :=
        List.idxOf_lt_length_of_mem (hperm.mem_iff.mp (List.getElem_mem hiB))
      rw [← List.getElem_idxOf hiidx, List.getElem_reverse hiR]
      simp [hidx, hn]
  · rintro (rfl | rfl)
    · left
      ext i
      rw [permOfListPerm_apply]
      exact idxOf_getElem_of_nodup hA (by simpa [hn] using i.isLt)
    · right
      ext i
      rw [permOfListPerm_apply]
      have hiA : i.1 < A.length := by simpa [hn] using i.isLt
      have hiRev : i.1 < A.reverse.length := by simpa using hiA
      have hget : A.reverse[i.1]'hiRev = A[A.length - 1 - i.1]'(by omega) :=
        List.getElem_reverse hiRev
      simp_rw [hget]
      rw [idxOf_getElem_of_nodup hA (by omega)]
      simp [Fin.revPerm_apply, Fin.val_rev, hn]

end SequenceDeviation

section EditCount

open scoped List

/-- Insertion-and-deletion edit count $\mathrm{ERP}_{\mathrm{edit}}(u, v)$, defined via the
longest common subsequence length as $|u| + |v| - 2\,\mathrm{LCS}(u, v)$. -/
def erpEdit {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  u.length + v.length - 2 * List.lcsLength u v

/-- Definitional unfolding of `erpEdit`. -/
@[grind =]
lemma erpEdit_def {α : Type*} [DecidableEq α] (u v : List α) :
    erpEdit u v = u.length + v.length - 2 * List.lcsLength u v := rfl

/-- Levenshtein edit distance $\mathrm{ED}(u, v)$ (allowing deletions, insertions, and
substitutions), re-exported from `PaperLib.Combinatorics.Words.EditDistance`. -/
def erpEditLevenshtein {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  List.editDist u v

/-- Definitional unfolding of `erpEditLevenshtein`. -/
@[simp, grind =]
lemma erpEditLevenshtein_def {α : Type*} [DecidableEq α] (u v : List α) :
    erpEditLevenshtein u v = List.editDist u v := rfl

/-- The insertion-deletion edit count from a word to itself is `0`. -/
@[simp, grind =]
theorem erpEdit_self {α : Type*} [DecidableEq α] (u : List α) : erpEdit u u = 0 := by
  rw [erpEdit_def, List.lcsLength_self]
  omega

/-- The insertion-deletion edit count is symmetric: `erpEdit u v = erpEdit v u`. -/
theorem erpEdit_comm {α : Type*} [DecidableEq α] (u v : List α) :
    erpEdit u v = erpEdit v u := by
  rw [erpEdit_def, erpEdit_def, List.lcsLength_comm]
  omega

/-- The insertion-deletion edit count vanishes if and only if the two words are equal. -/
@[simp, grind =]
theorem erpEdit_eq_zero_iff {α : Type*} [DecidableEq α] {u v : List α} :
    erpEdit u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ erpEdit_self u⟩
  rw [erpEdit_def] at h
  have h1 : List.lcsLength u v ≤ u.length := List.lcsLength_le_length_left u v
  have h2 : List.lcsLength u v ≤ v.length := List.lcsLength_le_length_right u v
  have hlen1 : (List.lcs u v).length = u.length := by
    rw [List.length_lcs]
    omega
  have hlen2 : (List.lcs u v).length = v.length := by
    rw [List.length_lcs]
    omega
  have hu : List.lcs u v = u := (List.lcs_sublist_left u v).eq_of_length hlen1
  have hv : List.lcs u v = v := (List.lcs_sublist_right u v).eq_of_length hlen2
  exact hu.symm.trans hv

/-- The insertion-deletion edit count is strictly positive if and only if the two words are
distinct. -/
theorem erpEdit_pos_iff {α : Type*} [DecidableEq α] {u v : List α} :
    0 < erpEdit u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (not_congr erpEdit_eq_zero_iff)

private lemma editDist_le_length_sub_of_sublist {α : Type*} [DecidableEq α] {w u : List α}
    (h : w <+ u) : List.editDist u w ≤ u.length - w.length := by
  induction h with
  | slnil => simp
  | @cons w u a h ih =>
    have hlen : w.length ≤ u.length := h.length_le
    have hstep := List.editDist_cons_left_le a u w
    simp only [List.length_cons]
    omega
  | @cons_cons w u a h ih =>
    have hlen : w.length ≤ u.length := h.length_le
    have hstep := List.editDist_cons_same_le a u w
    simp only [List.length_cons]
    omega

/-- Levenshtein edit distance is bounded above by the insertion-deletion edit count:
`List.editDist u v ≤ erpEdit u v`. -/
theorem editDist_le_erpEdit {α : Type*} [DecidableEq α] (u v : List α) :
    List.editDist u v ≤ erpEdit u v := by
  obtain ⟨w, hwu, hwv, hlen⟩ := List.exists_sublist_length_eq_lcsLength u v
  have h1 : List.editDist u w ≤ u.length - w.length := editDist_le_length_sub_of_sublist hwu
  have h2 : List.editDist w v ≤ v.length - w.length := by
    rw [List.editDist_comm]
    exact editDist_le_length_sub_of_sublist hwv
  have htri := List.editDist_triangle u w v
  have hle1 : w.length ≤ u.length := hwu.length_le
  have hle2 : w.length ≤ v.length := hwv.length_le
  rw [erpEdit_def, ← hlen]
  omega

/-- For any two lists that are permutations of each other, `erpEdit u v` is even. -/
theorem erpEdit_perm_even {α : Type*} [DecidableEq α] {u v : List α} (h : u.Perm v) :
    ∃ k : ℕ, erpEdit u v = 2 * k := by
  refine ⟨u.length - List.lcsLength u v, ?_⟩
  have hle : List.lcsLength u v ≤ u.length := List.lcsLength_le_length_left u v
  rw [erpEdit_def, ← h.length_eq]
  omega

private lemma exists_sublist_length_add_le {α : Type*} {v s₁ s₂ : List α}
    (h₁ : s₁ <+ v) (h₂ : s₂ <+ v) :
    ∃ s : List α, s <+ s₁ ∧ s <+ s₂ ∧ s₁.length + s₂.length ≤ v.length + s.length := by
  induction v generalizing s₁ s₂ with
  | nil =>
    cases List.sublist_nil.mp h₁
    cases List.sublist_nil.mp h₂
    exact ⟨[], .slnil, .slnil, by simp⟩
  | cons a v ih =>
    rcases List.sublist_cons_iff.mp h₁ with h₁' | ⟨r₁, rfl, hr₁⟩ <;>
      rcases List.sublist_cons_iff.mp h₂ with h₂' | ⟨r₂, rfl, hr₂⟩
    · obtain ⟨s, hs₁, hs₂, hlen⟩ := ih h₁' h₂'
      exact ⟨s, hs₁, hs₂, by simp only [List.length_cons]; omega⟩
    · obtain ⟨s, hs₁, hs₂, hlen⟩ := ih h₁' hr₂
      exact ⟨s, hs₁, hs₂.cons a, by simp only [List.length_cons]; omega⟩
    · obtain ⟨s, hs₁, hs₂, hlen⟩ := ih hr₁ h₂'
      exact ⟨s, hs₁.cons a, hs₂, by simp only [List.length_cons]; omega⟩
    · obtain ⟨s, hs₁, hs₂, hlen⟩ := ih hr₁ hr₂
      exact ⟨a :: s, hs₁.cons_cons a, hs₂.cons_cons a, by simp only [List.length_cons]; omega⟩

/-- The insertion-deletion edit count satisfies the triangle inequality:
`erpEdit u w ≤ erpEdit u v + erpEdit v w`. -/
theorem erpEdit_triangle {α : Type*} [DecidableEq α] (u v w : List α) :
    erpEdit u w ≤ erpEdit u v + erpEdit v w := by
  obtain ⟨s₁, hs₁u, hs₁v, hlen₁⟩ := List.exists_sublist_length_eq_lcsLength u v
  obtain ⟨s₂, hs₂v, hs₂w, hlen₂⟩ := List.exists_sublist_length_eq_lcsLength v w
  obtain ⟨s, hss₁, hss₂, hsum⟩ := exists_sublist_length_add_le hs₁v hs₂v
  have hsuw : s.length ≤ List.lcsLength u w :=
    List.length_le_lcsLength_of_sublist (hss₁.trans hs₁u) (hss₂.trans hs₂w)
  have hu1 : List.lcsLength u v ≤ u.length := List.lcsLength_le_length_left u v
  have hv1 : List.lcsLength u v ≤ v.length := List.lcsLength_le_length_right u v
  have hv2 : List.lcsLength v w ≤ v.length := List.lcsLength_le_length_left v w
  have hw2 : List.lcsLength v w ≤ w.length := List.lcsLength_le_length_right v w
  have huw1 : List.lcsLength u w ≤ u.length := List.lcsLength_le_length_left u w
  have huw2 : List.lcsLength u w ≤ w.length := List.lcsLength_le_length_right u w
  rw [erpEdit_def, erpEdit_def, erpEdit_def]
  omega

end EditCount

section NormalizedTravelTime

/-- Mean travel time $\bar{t}$ over all pairs of stops in a travel-time matrix
`t : Fin m → Fin m → ℝ`. -/
noncomputable def travelMean {m : ℕ} (t : Fin m → Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, t i j) / ((m : ℝ) ^ 2)

/-- Definitional unfolding of `travelMean`. -/
@[grind =]
lemma travelMean_def {m : ℕ} (t : Fin m → Fin m → ℝ) :
    travelMean t = (∑ i : Fin m, ∑ j : Fin m, t i j) / ((m : ℝ) ^ 2) := rfl

/-- Standard deviation $\mathrm{std}(t)$ over all pairs of stops in a travel-time matrix
`t : Fin m → Fin m → ℝ`. -/
noncomputable def travelStd {m : ℕ} (t : Fin m → Fin m → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin m, ∑ j : Fin m, (t i j - travelMean t) ^ 2) / ((m : ℝ) ^ 2))

/-- Definitional unfolding of `travelStd`. -/
@[grind =]
lemma travelStd_def {m : ℕ} (t : Fin m → Fin m → ℝ) :
    travelStd t =
      Real.sqrt ((∑ i : Fin m, ∑ j : Fin m, (t i j - travelMean t) ^ 2) / ((m : ℝ) ^ 2)) := rfl

/-- The standard deviation `travelStd t` is nonnegative. -/
theorem travelStd_nonneg {m : ℕ} (t : Fin m → Fin m → ℝ) : 0 ≤ travelStd t :=
  Real.sqrt_nonneg _

/-- Standardized travel time $Y_{i, j} := (t_{i, j} - \bar{t}) / \mathrm{std}(t)$. -/
noncomputable def yNorm {m : ℕ} (t : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  (t i j - travelMean t) / travelStd t

/-- Definitional unfolding of `yNorm`. -/
@[grind =]
lemma yNorm_def {m : ℕ} (t : Fin m → Fin m → ℝ) (i j : Fin m) :
    yNorm t i j = (t i j - travelMean t) / travelStd t := rfl

/-- Minimum travel time $\min_{i, j} t_{i, j}$ over all stop pairs `(i, j) : Fin m × Fin m`. -/
noncomputable def minTravelTime {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ t p.1 p.2).min'
    (Finset.univ_nonempty.image _)

/-- Every entry `t i j` is at least `minTravelTime t`. -/
lemma minTravelTime_le {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (i j : Fin m) :
    minTravelTime t ≤ t i j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))

/-- If `t i j` is a global minimum of `t`, then `minTravelTime t = t i j`. -/
lemma minTravelTime_eq_of_forall_le {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ} {i j : Fin m}
    (h : ∀ a b, t i j ≤ t a b) : minTravelTime t = t i j := by
  refine le_antisymm (minTravelTime_le t i j) ?_
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, _, rfl⟩
  exact h a b

/-- Minimum standardized travel time $\min_{i, j} Y_{i, j}$ over all stop pairs
`(i, j) : Fin m × Fin m`. -/
noncomputable def minYNorm {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ yNorm t p.1 p.2).min'
    (Finset.univ_nonempty.image _)

/-- Every standardized entry `yNorm t i j` is at least `minYNorm t`. -/
lemma minYNorm_le {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (i j : Fin m) :
    minYNorm t ≤ yNorm t i j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))

/-- Shifted normalized travel time $\mathrm{time}_{\mathrm{norm}}(i, j) := Y_{i, j} - \min_{a, b}
Y_{a, b}$. -/
noncomputable def timeNorm {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  yNorm t i j - minYNorm t

/-- Definitional unfolding of `timeNorm`. -/
@[grind =]
lemma timeNorm_def {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (i j : Fin m) :
    timeNorm t i j = yNorm t i j - minYNorm t := rfl

/-- The normalized travel time `timeNorm t i j` is always nonnegative. -/
theorem timeNorm_nonneg {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (i j : Fin m) :
    0 ≤ timeNorm t i j :=
  sub_nonneg.mpr (minYNorm_le t i j)

private lemma minYNorm_eq_sub_mean_div_std {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ}
    (hstd : 0 < travelStd t) :
    minYNorm t = (minTravelTime t - travelMean t) / travelStd t := by
  obtain ⟨⟨a₀, b₀⟩, _, hab₀⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ t p.1 p.2)
    (Finset.univ_nonempty.image _))
  have hmin_t : minTravelTime t = t a₀ b₀ := hab₀.symm
  refine le_antisymm ?_ ?_
  · rw [hmin_t]
    exact minYNorm_le t a₀ b₀
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, _, rfl⟩
    rw [yNorm_def]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (minTravelTime_le t a b) _) hstd.le

/-- Algebraic cancellation of the sample mean in `timeNorm`: whenever `0 < travelStd t`,
`timeNorm t i j = (t i j - minTravelTime t) / travelStd t`. -/
theorem timeNorm_eq_sub_min_div_std {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ}
    (hstd : 0 < travelStd t) (i j : Fin m) :
    timeNorm t i j = (t i j - minTravelTime t) / travelStd t := by
  rw [timeNorm_def, yNorm_def, minYNorm_eq_sub_mean_div_std hstd]
  ring

/-- If `(i, j)` minimizes `t`, then `timeNorm t i j = 0`. -/
theorem timeNorm_eq_zero_of_isMin {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ} {i j : Fin m}
    (h : ∀ a b, t i j ≤ t a b) : timeNorm t i j = 0 := by
  rw [timeNorm_def, sub_eq_zero]
  refine le_antisymm ?_ (minYNorm_le t i j)
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, _, rfl⟩
  rw [yNorm_def, yNorm_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (h a b) _) (travelStd_nonneg t)

/-- Stopwise normalized travel-time discrepancy $\mathrm{ERP}_{\mathrm{norm}}(A, B)$, summing
`timeNorm t A[k] B[k]` over aligned stop indices. -/
noncomputable def erpNorm {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) : ℝ :=
  (List.zipWith (timeNorm t) A B).sum

/-- Definitional unfolding of `erpNorm`. -/
@[grind =]
lemma erpNorm_def {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) :
    erpNorm t A B = (List.zipWith (timeNorm t) A B).sum := rfl

private lemma sum_zipWith_eq_sum_fin {α β : Type*} (f : α → β → ℝ) :
    ∀ (A : List α) (B : List β),
      (List.zipWith f A B).sum =
        ∑ k : Fin (min A.length B.length), f A[k.1] B[k.1]
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_eq_sum_fin f A B]
    have hmin : min (a :: A).length (b :: B).length = min A.length B.length + 1 := by
      simp only [List.length_cons]
      omega
    symm
    rw [Fintype.sum_equiv (finCongr hmin) _ (fun k : Fin (min A.length B.length + 1) ↦
      f (a :: A)[k.1] (b :: B)[k.1]) fun k ↦ by simp [finCongr_apply]]
    rw [Fin.sum_univ_succ]
    rfl

/-- Indexed-sum form of `erpNorm`: `erpNorm t A B = ∑ k : Fin (min A.length B.length),
timeNorm t A[k] B[k]`. -/
theorem erpNorm_eq_sum_fin {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) :
    erpNorm t A B = ∑ k : Fin (min A.length B.length), timeNorm t A[k.1] B[k.1] :=
  sum_zipWith_eq_sum_fin (timeNorm t) A B

/-- The discrepancy `erpNorm t A B` is always nonnegative. -/
theorem erpNorm_nonneg {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) :
    0 ≤ erpNorm t A B := by
  rw [erpNorm_eq_sum_fin]
  exact Finset.sum_nonneg fun k _ ↦ timeNorm_nonneg t _ _

/-- If every diagonal entry `t i i` is a global minimum of `t`, then `erpNorm t A A = 0`. -/
theorem erpNorm_self_eq_zero_of_diag_min {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ}
    (hdiag : ∀ i a b, t i i ≤ t a b) (A : List (Fin m)) : erpNorm t A A = 0 := by
  rw [erpNorm_eq_sum_fin]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact timeNorm_eq_zero_of_isMin (hdiag A[k.1])

end NormalizedTravelTime

section RouteScoreAndPerformance

/-- Average normalized travel-time discrepancy per edit $\mathrm{ERP}_{\mathrm{ratio}}(A, B) :=
\mathrm{ERP}_{\mathrm{norm}}(A, B) / \mathrm{ERP}_{\mathrm{edit}}(A, B)$. -/
noncomputable def erpRatio {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) : ℝ :=
  erpNorm t A B / (erpEdit A B : ℝ)

/-- Definitional unfolding of `erpRatio`. -/
@[grind =]
lemma erpRatio_def {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) :
    erpRatio t A B = erpNorm t A B / (erpEdit A B : ℝ) := rfl

/-- For distinct routes `A ≠ B`, `erpRatio t A B` is nonnegative (with `0 < erpEdit A B`). -/
theorem erpRatio_nonneg {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) {A B : List (Fin m)}
    (hAB : A ≠ B) : 0 ≤ erpRatio t A B :=
  div_nonneg (erpNorm_nonneg t A B)
    (Nat.cast_pos.mpr (erpEdit_pos_iff.mpr hAB)).le

/-- Composite route score $\mathrm{route\_score}(A, B) := \frac{\mathrm{SD}_{\mathrm{stop}}(A, B)
\cdot \mathrm{ERP}_{\mathrm{norm}}(A, B)}{\mathrm{ERP}_{\mathrm{edit}}(A, B)}$. -/
noncomputable def routeScore {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ)
    (A B : List (Fin m)) : ℝ :=
  sdSeq A B * erpNorm t A B / (erpEdit A B : ℝ)

/-- Definitional unfolding of `routeScore`. -/
@[grind =]
lemma routeScore_def {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) (A B : List (Fin m)) :
    routeScore t A B = sdSeq A B * erpNorm t A B / (erpEdit A B : ℝ) := rfl

/-- Equivalence `routeScore t A B = sdSeq A B * erpRatio t A B`. -/
theorem routeScore_eq_sdSeq_mul_erpRatio {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ)
    (A B : List (Fin m)) : routeScore t A B = sdSeq A B * erpRatio t A B := by
  rw [routeScore_def, erpRatio_def, mul_div_assoc]

/-- The route score is nonnegative whenever `A` has no duplicates and `B` is a permutation of
`A`. -/
theorem routeScore_nonneg {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ) {A B : List (Fin m)}
    (hA : A.Nodup) (hperm : B.Perm A) : 0 ≤ routeScore t A B := by
  by_cases hAB : A = B
  · subst hAB
    rw [routeScore_def, sdSeq_self hA, zero_mul, zero_div]
  · rw [routeScore_eq_sdSeq_mul_erpRatio]
    exact mul_nonneg (sdSeq_nonneg hA hperm) (erpRatio_nonneg t hAB)

/-- On identical duplicate-free routes `A = B` under a diagonal-minimal travel-time matrix `t`,
both `sdSeq A A` and `erpNorm t A A` vanish, so `routeScore t A A = 0` (under the `0 / 0 = 0`
convention at `erpEdit A A = 0`). -/
theorem routeScore_self {m : ℕ} [NeZero m] {t : Fin m → Fin m → ℝ}
    (hdiag : ∀ i a b, t i i ≤ t a b) {A : List (Fin m)} (hA : A.Nodup) :
    routeScore t A A = 0 := by
  rw [routeScore_def, sdSeq_self hA, erpNorm_self_eq_zero_of_diag_min hdiag A, mul_zero,
    zero_div]

/-- Reversal degeneracy: for any duplicate-free route `A` of length at least `3`, its reversal
`A.reverse` is distinct from `A` and has strictly positive edit count `0 < erpEdit A A.reverse`,
yet `routeScore t A A.reverse = 0` because `sdSeq A A.reverse = 0`. -/
theorem routeScore_reverse_eq_zero {m : ℕ} [NeZero m] (t : Fin m → Fin m → ℝ)
    {A : List (Fin m)} (hA : A.Nodup) (hlen : 3 ≤ A.length) :
    A.reverse ≠ A ∧ 0 < erpEdit A A.reverse ∧ routeScore t A A.reverse = 0 := by
  have hne : A.reverse ≠ A := by
    intro hrev
    have h0 : (A.reverse)[0]'(by simpa using by omega : 0 < A.reverse.length) =
        A[0]'(by omega) := by
      simp_rw [hrev]
    have hget : (A.reverse)[0]'(by simpa using by omega : 0 < A.reverse.length) =
        A[A.length - 1]'(by omega) := List.getElem_reverse (by simpa using by omega)
    have heq : A[A.length - 1]'(by omega) = A[0]'(by omega) := hget.symm.trans h0
    have hidx : A.length - 1 = 0 := (List.Nodup.getElem_inj_iff hA).mp heq
    omega
  refine ⟨hne, erpEdit_pos_iff.mpr hne.symm, ?_⟩
  rw [routeScore_def, sdSeq_reverse hA, zero_mul, zero_div]

/-- Overall evaluation performance $\mathrm{Performance} := \frac{1}{I} \sum_{i=1}^I
\mathrm{route\_score}_i$, averaging route scores over `I` test routes. -/
noncomputable def performance {I : ℕ} (scores : Fin I → ℝ) : ℝ :=
  (∑ i : Fin I, scores i) / (I : ℝ)

/-- Definitional unfolding of `performance`. -/
@[grind =]
lemma performance_def {I : ℕ} (scores : Fin I → ℝ) :
    performance scores = (∑ i : Fin I, scores i) / (I : ℝ) := rfl

/-- Overall `performance` is nonnegative when all individual route scores are nonnegative. -/
theorem performance_nonneg {I : ℕ} {scores : Fin I → ℝ} (h : ∀ i, 0 ≤ scores i) :
    0 ≤ performance scores :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg I)

/-- Overall `performance` is `0` when all individual route scores are `0`. -/
theorem performance_eq_zero_of_forall_zero {I : ℕ} {scores : Fin I → ℝ} (h : ∀ i, scores i = 0) :
    performance scores = 0 := by
  rw [performance_def, Finset.sum_eq_zero (fun i _ ↦ h i), zero_div]

/-- For `NeZero I` and nonnegative scores, `performance scores = 0` if and only if every route
score is `0`. -/
theorem performance_eq_zero_iff {I : ℕ} [NeZero I] {scores : Fin I → ℝ}
    (h : ∀ i, 0 ≤ scores i) : performance scores = 0 ↔ ∀ i, scores i = 0 := by
  have hI : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  rw [performance_def, div_eq_zero_iff, or_iff_left hI, Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · intro i _
    exact h i

end RouteScoreAndPerformance

end Papers.arxiv_2112_01937
