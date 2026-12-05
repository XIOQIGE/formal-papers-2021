module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiyun Guo and Yuqin Zhang, "Optimal conditions for (L_1;L_2) to be forcibly bigraphic",
arXiv:2104.13068 (2021), https://arxiv.org/abs/2104.13068. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_13068.Basic

/-!
# Counterexample Witnesses and Proof-Gap Analysis for `arXiv:2104.13068`

This module formalizes concrete witnesses illustrating statement discrepancies in Theorem 1.4
and a proof gap in Section 3 (Subcase 1.3) of `main.tex`
(`arXiv:2104.13068`).

1. **Missing sum-compatibility hypotheses for the necessary bounds**:
   when `∑ j, d j < ∑ i, a i` or `∑ i, b i < ∑ j, c j`, no proper pair `(p, q)` exists inside
   the prescribed degree intervals `[a_i, b_i]` and `[c_j, d_j]`, so `(a, b; c, d)` is vacuously
   forcibly bigraphic (`theorem_1_4_counterexample_five`, `theorem_1_4_counterexample_four`,
   `theorem_1_4_counterexample_four_of_sum_cb_le`). Even when `a i < b i`, `c j < d j`, `b` and
   `d` are antitone, and one sum-compatibility bound holds, the opposite necessary prefix bound
   can still fail.
2. **Improper reduction sequence in Section 3, Subcase 1.3**:
   a forcibly bigraphic degree-interval pair with `a i < b i`, `c j ≤ d j`, antitone `b` and `d`,
   `∑ i, a i ≤ ∑ j, d j`, `∑ j, c j ≤ ∑ i, b i`, and `n < ∑ j, d j - ∑ i, a i`, for which
   every `d j > 0` yet `Q₁ j := d j - 1` immediately drops below `c 0` (and in fact no balanced
   pair with `p = a` satisfies `c j ≤ q j ≤ d j`) (`section_3_improper_Qj_witness`).

## Main declarations

* `Papers.arxiv_2104_13068.theorem_1_4_counterexample_five`
* `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four`
* `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four_of_sum_cb_le`
* `Papers.arxiv_2104_13068.section_3_improper_Qj_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.13068`):
* Theorem 1.4, inequality (5) (lines 130–145):
  `Papers.arxiv_2104_13068.theorem_1_4_counterexample_five`.
* Theorem 1.4, inequality (4) (lines 130–145):
  `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four`,
  `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four_of_sum_cb_le`.
* Section 3, Subcase 1.3 (lines 311–325):
  `Papers.arxiv_2104_13068.section_3_improper_Qj_witness`.

## Formalization Notes

* Theorem 1.4 (`main.tex`, lines 130–145) states inequalities (4) and (5) without the
  sum-compatibility hypotheses `∑ i, a i ≤ ∑ j, d j` and `∑ j, c j ≤ ∑ i, b i`; without these
  hypotheses, vacuous forcible bigraphicity yields counterexamples to (5) and (4) even when the
  other sum bound holds (`theorem_1_4_counterexample_five`, `theorem_1_4_counterexample_four`,
  `theorem_1_4_counterexample_four_of_sum_cb_le`).
* Section 3, Subcase 1.3 (`main.tex`, lines 311–325, especially line 324) states that the proof
  of (5) is complete if `(P₁; Q_j)` is improper; `section_3_improper_Qj_witness` gives a forcibly
  bigraphic instance entering Subcase 1.3 where `Q₁` is already improper (`Q₁ 0 < c 0`) and no
  choice of `q` balancing `a` lies inside `[c_j, d_j]`.
-/

public section

namespace Papers.arxiv_2104_13068

open Finset PaperLib.SimpleGraph

private lemma antitone_fin2 {x y : ℕ} (h : y ≤ x) : Antitone (![x, y] : Fin 2 → ℕ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma not_prefixSum_bound_fin2_at_one {u v : Fin 2 → ℕ}
    (hfail : ¬ (((TauCeti.prefixSum 1 v : ℕ) : ℤ) ≤
      (∑ j, (min (u j) 1 : ℤ)) + |(∑ i, (v i : ℤ)) - ∑ j, (u j : ℤ)|)) :
    ¬ (∀ k, 1 ≤ k → k ≤ 2 →
      ((TauCeti.prefixSum k v : ℕ) : ℤ) ≤
        (∑ j, (min (u j) k : ℤ)) + |(∑ i, (v i : ℤ)) - ∑ j, (u j : ℤ)|) :=
  fun h ↦ hfail (h 1 (by omega) (by omega))

/-- Concrete counterexample on `Fin 2 × Fin 2` to the unconstrained upper-bound prefix inequality
on the right part: `a := ![4, 4]`, `b := ![5, 5]`, `c := ![1, 1]`, `d := ![5, 2]` satisfy
`a i < b i`, `c j < d j`, `Antitone b`, `Antitone d`, and `IsForciblyBigraphic a b c d` (vacuously,
since `∑ j, d j = 7 < 8 = ∑ i, a i`), yet fail the prefix inequality at `l = 1` (`5 > 3`). -/
theorem theorem_1_4_counterexample_five :
    let a : Fin 2 → ℕ := ![4, 4]
    let b : Fin 2 → ℕ := ![5, 5]
    let c : Fin 2 → ℕ := ![1, 1]
    let d : Fin 2 → ℕ := ![5, 2]
    (∀ i, a i < b i) ∧ (∀ j, c j < d j) ∧
      Antitone b ∧ Antitone d ∧
      IsForciblyBigraphic a b c d ∧
      ¬ (∀ l, 1 ≤ l → l ≤ 2 →
          ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
            (∑ i, (min (a i) l : ℤ)) + |(∑ j, (d j : ℤ)) - ∑ i, (a i : ℤ)|) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    antitone_fin2 (by omega), antitone_fin2 (by omega),
    isForciblyBigraphic_of_sum_lt_left (by simp [Fin.sum_univ_two]),
    not_prefixSum_bound_fin2_at_one ?_⟩
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]

/-- Concrete counterexample on `Fin 2 × Fin 2` to the unconstrained upper-bound prefix inequality
on the left part even when `∑ i, a i ≤ ∑ j, d j`: `a := ![1, 1]`, `b := ![5, 2]`, `c := ![4, 4]`,
`d := ![5, 5]` satisfy `a i < b i`, `c j < d j`, `Antitone b`, `Antitone d`,
`∑ i, a i ≤ ∑ j, d j`, and `IsForciblyBigraphic a b c d` (vacuously, since
`∑ i, b i = 7 < 8 = ∑ j, c j`), yet fail the prefix inequality at `k = 1` (`5 > 3`). -/
theorem theorem_1_4_counterexample_four :
    let a : Fin 2 → ℕ := ![1, 1]
    let b : Fin 2 → ℕ := ![5, 2]
    let c : Fin 2 → ℕ := ![4, 4]
    let d : Fin 2 → ℕ := ![5, 5]
    (∀ i, a i < b i) ∧ (∀ j, c j < d j) ∧
      Antitone b ∧ Antitone d ∧
      ∑ i, a i ≤ ∑ j, d j ∧
      IsForciblyBigraphic a b c d ∧
      ¬ (∀ k, 1 ≤ k → k ≤ 2 →
          ((TauCeti.prefixSum k b : ℕ) : ℤ) ≤
            (∑ j, (min (c j) k : ℤ)) + |(∑ i, (b i : ℤ)) - ∑ j, (c j : ℤ)|) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    antitone_fin2 (by omega), antitone_fin2 (by omega), by simp [Fin.sum_univ_two],
    isForciblyBigraphic_of_sum_lt_right (by simp [Fin.sum_univ_two]),
    not_prefixSum_bound_fin2_at_one ?_⟩
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]

/-- Concrete counterexample on `Fin 2 × Fin 2` showing that `∑ j, c j ≤ ∑ i, b i` alone does not
suffice without `∑ i, a i ≤ ∑ j, d j` for the upper-bound prefix inequality on the left part:
`a := ![5, 5]`, `b := ![6, 5]`, `c := ![4, 4]`, `d := ![5, 4]` satisfy `a i ≤ b i`, `c j ≤ d j`,
`Antitone b`, `Antitone d`, `∑ j, c j ≤ ∑ i, b i`, and `IsForciblyBigraphic a b c d` (vacuously,
since `∑ j, d j = 9 < 10 = ∑ i, a i`), yet fail the prefix inequality at `k = 1` (`6 > 5`). -/
theorem theorem_1_4_counterexample_four_of_sum_cb_le :
    let a : Fin 2 → ℕ := ![5, 5]
    let b : Fin 2 → ℕ := ![6, 5]
    let c : Fin 2 → ℕ := ![4, 4]
    let d : Fin 2 → ℕ := ![5, 4]
    (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧
      Antitone b ∧ Antitone d ∧
      ∑ j, c j ≤ ∑ i, b i ∧
      IsForciblyBigraphic a b c d ∧
      ¬ (∀ k, 1 ≤ k → k ≤ 2 →
          ((TauCeti.prefixSum k b : ℕ) : ℤ) ≤
            (∑ j, (min (c j) k : ℤ)) + |(∑ i, (b i : ℤ)) - ∑ j, (c j : ℤ)|) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    antitone_fin2 (by omega), antitone_fin2 (by omega), by simp [Fin.sum_univ_two],
    isForciblyBigraphic_of_sum_lt_left (by simp [Fin.sum_univ_two]),
    not_prefixSum_bound_fin2_at_one ?_⟩
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]

/-- Concrete forcibly bigraphic witness on `Fin 4 × Fin 3` (`a := ![0, 0, 0, 0]`,
`b := ![1, 1, 1, 1]`, `c := ![4, 0, 0]`, `d := ![4, 1, 1]`) satisfying `a i < b i`, `c j ≤ d j`,
`Antitone b`, `Antitone d`, both sum-compatibility bounds `∑ i, a i ≤ ∑ j, d j` and
`∑ j, c j ≤ ∑ i, b i`, and `3 < ∑ j, d j - ∑ i, a i`, such that `0 < d j` for all `j` yet
`Q₁ j := d j - 1` immediately fails `c 0 ≤ Q₁ 0` (and in fact no `q : Fin 3 → ℕ` with
`∑ i, a i = ∑ j, q j` satisfies `c j ≤ q j ≤ d j` for all `j`). -/
theorem section_3_improper_Qj_witness :
    let a : Fin 4 → ℕ := ![0, 0, 0, 0]
    let b : Fin 4 → ℕ := ![1, 1, 1, 1]
    let c : Fin 3 → ℕ := ![4, 0, 0]
    let d : Fin 3 → ℕ := ![4, 1, 1]
    let Q₁ : Fin 3 → ℕ := fun j ↦ d j - 1
    (∀ i, a i < b i) ∧ (∀ j, c j ≤ d j) ∧
      Antitone b ∧ Antitone d ∧
      ∑ i, a i ≤ ∑ j, d j ∧ ∑ j, c j ≤ ∑ i, b i ∧
      3 < ∑ j, d j - ∑ i, a i ∧
      IsForciblyBigraphic a b c d ∧
      (∀ j, 0 < d j) ∧ ¬ (c 0 ≤ Q₁ 0) ∧
      (∀ q : Fin 3 → ℕ, ∑ i, a i = ∑ j, q j → ¬ (∀ j, c j ≤ q j ∧ q j ≤ d j)) := by
  dsimp only
  have hb : Antitone (![1, 1, 1, 1] : Fin 4 → ℕ) :=
    fun i₁ i₂ h ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  have hd : Antitone (![4, 1, 1] : Fin 3 → ℕ) :=
    fun j₁ j₂ h ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    hb, hd, by simp [Fin.sum_univ_four, Fin.sum_univ_three],
    by simp [Fin.sum_univ_three, Fin.sum_univ_four],
    by simp [Fin.sum_univ_three, Fin.sum_univ_four], ?_,
    fun j ↦ by fin_cases j <;> simp, by simp, ?_⟩
  · rw [isForciblyBigraphic_iff]
    intro p q hp hq hsum
    have hp0 : p 0 ≤ 1 := (hp 0).2
    have hp1 : p 1 ≤ 1 := (hp 1).2
    have hp2 : p 2 ≤ 1 := (hp 2).2
    have hp3 : p 3 ≤ 1 := (hp 3).2
    have hq0 : 4 ≤ q 0 := (hq 0).1
    have hsum' : p 0 + p 1 + p 2 + p 3 = q 0 + q 1 + q 2 := by
      simpa [Fin.sum_univ_four, Fin.sum_univ_three, add_assoc] using hsum
    have hp_eq : p = ![1, 1, 1, 1] := by
      ext i
      fin_cases i <;> simp <;> omega
    have hq_eq : q = ![4, 0, 0] := by
      ext j
      fin_cases j <;> simp <;> omega
    have hq_anti : Antitone q := by
      rw [hq_eq]
      intro j₁ j₂ h
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    rw [isBigraphic_iff_prefixSum_le_sum_min hq_anti]
    refine ⟨hsum, fun r hr ↦ ?_⟩
    interval_cases r <;>
      simp [hp_eq, hq_eq, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three, Fin.sum_univ_four]
  · intro q hqsum hq
    have hq0 : 4 ≤ q 0 := (hq 0).1
    have hqsum' : q 0 + q 1 + q 2 = 0 := by
      simpa [Fin.sum_univ_four, Fin.sum_univ_three, add_assoc] using hqsum.symm
    omega

end Papers.arxiv_2104_13068
