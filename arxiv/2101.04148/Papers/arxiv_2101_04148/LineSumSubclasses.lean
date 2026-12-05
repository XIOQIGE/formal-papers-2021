module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases

/-!
# Line-Sum Subclasses and Nonemptiness Characterizations

Formalization of the ordering example (`\ref{ex:order}`) from Section 1 and the constant-row-sum
line-sum characterizations from Section 3 of Richard A. Brualdi and Geir Dahl,
*Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`):

1. Ordering dependence of $R$ and $S$ for $\mathcal{C}_{3,3}(R, S)$ (`\ref{ex:order}`);
2. All-ones row-sum and column-sum characterizations $\mathcal{C}_{m,n}(e, S)$ and
   $\mathcal{C}_{m,n}(R, e)$ (`\ref{lem:convex-e}`);
3. Permuting column sums for constant row sums `k · e` (`\ref{ex:rowconstant}`);
4. Equivalence between convex and row-convex realizability for constant row sums
   (`\ref{lem:2-row-conv}`);
5. Repaired alternating-sum characterization for `R = 2 · e` (`\ref{thm:2-S-char}` and
   `\ref{eq:S-char}`), compiling counterexamples to the unamended statement, and the concrete
   `3 × 3` realization example.

## Main declarations

* `Papers.arxiv_2101_04148.ex_order_221`, `Papers.arxiv_2101_04148.ex_order_212_empty`:
  `\ref{ex:order}`.
* `Papers.arxiv_2101_04148.exists_convexClass_allOnesRow_iff`,
  `Papers.arxiv_2101_04148.exists_convexClass_allOnesCol_iff`: `\ref{lem:convex-e}`.
* `Papers.arxiv_2101_04148.ex_rowconstant_two_empty`,
  `Papers.arxiv_2101_04148.ex_rowconstant_two_perm_nonempty`,
  `Papers.arxiv_2101_04148.ex_rowconstant_three_perm_empty`: `\ref{ex:rowconstant}`.
* `Papers.arxiv_2101_04148.exists_convexClass_constRow_iff_rowConvex`: `\ref{lem:2-row-conv}`.
* `Papers.arxiv_2101_04148.altSumPrefix`,
  `Papers.arxiv_2101_04148.exists_convexClass_twoRow_iff`,
  `Papers.arxiv_2101_04148.thm_2_S_char_counterexample`,
  `Papers.arxiv_2101_04148.thm_2_S_char_counterexample_oneCol`: repaired `\ref{thm:2-S-char}`
  and counterexamples.
* `Papers.arxiv_2101_04148.ex_twoRow_empty`, `Papers.arxiv_2101_04148.ex_twoRow_nonempty`:
  Section 3 concrete example following `\ref{thm:2-S-char}`.

## Source correspondence

Corresponds to `\ref{ex:order}` in Section 1 and `\ref{lem:convex-e}` through the example
following `\ref{thm:2-S-char}` in Section 3 of `main.tex`
(`arXiv:2101.04148v1`).

## Formalization notes

`\ref{thm:2-S-char}` omits the terminal vanishing condition
$\sum_{i=1}^n (-1)^{n-i} s_i = 0$ (`altSumPrefix S n = 0`) when $n \ge 1$; without it,
`m = 2, n = 3, S = ![1, 1, 2]` (and `m = 1, n = 1, S = ![2]`) satisfy all stated hypotheses
yet $\mathcal{C}_{m,n}(2e, S) = \emptyset$ (`thm_2_S_char_counterexample`,
`thm_2_S_char_counterexample_oneCol`). See `Papers/arxiv_2101_04148/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 0. Shared prefix-sum, interval-cardinality, and row-convexity helpers -/

private def prefixNat {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ t : Fin n, if t.1 < k then f t else 0

private lemma prefixNat_zero {n : ℕ} (f : Fin n → ℕ) : prefixNat f 0 = 0 := by
  simp [prefixNat]

private lemma prefixNat_mono {n : ℕ} (f : Fin n → ℕ) : Monotone (prefixNat f) := by
  intro a b hab
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs <;> omega

private lemma prefixNat_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    prefixNat f n = ∑ t : Fin n, f t := by
  simp [prefixNat]

private lemma prefixNat_succ {n : ℕ} (f : Fin n → ℕ) (c : Fin n) :
    prefixNat f (c.1 + 1) = prefixNat f c.1 + f c := by
  dsimp [prefixNat]
  have hfn : ∀ t : Fin n, (if t.1 < c.1 + 1 then f t else 0) =
      (if t.1 < c.1 then f t else 0) + (if t = c then f t else 0) := by
    intro t
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · have hne : t ≠ c := hlt.ne
      simp [Fin.lt_def.mp hlt, Nat.lt_succ_of_lt (Fin.lt_def.mp hlt), hne]
    · simp
    · have h1 : ¬ t.1 < c.1 := not_lt.mpr hgt.le
      have h2 : ¬ t.1 < c.1 + 1 := by rw [Fin.lt_def] at hgt; omega
      simp [h1, h2, hgt.ne']
  simp_rw [hfn, sum_add_distrib]
  simp

private lemma existsUnique_prefixNat_interval {n : ℕ} (f : Fin n → ℕ) {i : ℕ}
    (hi : i < prefixNat f n) :
    ∃! c : Fin n, prefixNat f c.1 ≤ i ∧ i < prefixNat f (c.1 + 1) := by
  have aux : ∀ k : ℕ, k ≤ n → i < prefixNat f k →
      ∃ c : Fin n, c.1 < k ∧ prefixNat f c.1 ≤ i ∧ i < prefixNat f (c.1 + 1) := by
    intro k
    induction k with
    | zero => intro _ h0; simp [prefixNat_zero] at h0
    | succ k ih =>
      intro hkn hlt
      by_cases hprev : i < prefixNat f k
      · obtain ⟨c, hc1, hc2⟩ := ih (Nat.le_of_succ_le hkn) hprev
        exact ⟨c, Nat.lt_succ_of_lt hc1, hc2⟩
      · exact ⟨⟨k, hkn⟩, Nat.lt_succ_self k, not_lt.mp hprev, hlt⟩
  obtain ⟨c, _, hlo, hhi⟩ := aux n le_rfl hi
  refine ⟨c, ⟨hlo, hhi⟩, fun c' ⟨hlo', hhi'⟩ ↦ ?_⟩
  rcases lt_trichotomy c' c with hlt | heq | hgt
  · have hle : prefixNat f (c'.1 + 1) ≤ prefixNat f c.1 := prefixNat_mono f hlt
    omega
  · exact heq
  · have hle : prefixNat f (c.1 + 1) ≤ prefixNat f c'.1 := prefixNat_mono f hgt
    omega

private lemma card_filter_Ico_fin {m a b : ℕ} (hbm : b ≤ m) :
    (univ.filter fun i : Fin m ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  have hbij : (univ.filter fun i : Fin m ↦ a ≤ i.1 ∧ i.1 < b).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_Ico] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro x hx
      rw [mem_Ico] at hx
      exact ⟨⟨x, lt_of_lt_of_le hx.2 hbm⟩, by simp [hx], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma entry_eq_one_of_isRowConvex_of_lt_rowSum
    {A : Matrix (Fin m) (Fin n) ℕ} (hRC : IsRowConvex A) (i : Fin m) (j : Fin n)
    (hleft : j.1 < A.rowSum i) (hright : n - 1 - j.1 < A.rowSum i) : A i j = 1 := by
  by_contra hne
  have hdisj : (∀ j₁ < j, A i j₁ ≠ 1) ∨ (∀ j₃ > j, A i j₃ ≠ 1) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨j₁, hj₁lt, hj₁⟩, ⟨j₃, hj₃gt, hj₃⟩⟩ := hboth
    exact hne (hRC.eq_one_of_le_of_le i hj₁lt.le hj₃gt.le hj₁ hj₃)
  rw [rowSum_eq_card_filter hRC.isZeroOneValued] at hleft hright
  rcases hdisj with hnoL | hnoR
  · have hsub : univ.filter (fun j' : Fin n ↦ A i j' = 1) ⊆
        univ.filter (fun j' : Fin n ↦ j.1 + 1 ≤ j'.1 ∧ j'.1 < n) := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and] at hj' ⊢
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · exact absurd hj' (hnoL j' hlt)
      · exact absurd hj' hne
      · exact ⟨by rw [Fin.lt_def] at hgt; omega, j'.2⟩
    have hcard := (card_le_card hsub).trans_eq (card_filter_Ico_fin le_rfl)
    omega
  · have hsub : univ.filter (fun j' : Fin n ↦ A i j' = 1) ⊆
        univ.filter (fun j' : Fin n ↦ 0 ≤ j'.1 ∧ j'.1 < j.1) := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and] at hj' ⊢
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · exact ⟨Nat.zero_le _, hlt⟩
      · exact absurd hj' hne
      · exact absurd hj' (hnoR j' hgt)
    have hcard := (card_le_card hsub).trans_eq (card_filter_Ico_fin j.2.le)
    omega

private lemma exists_rowLeftOne_of_isRowConvex {A : Matrix (Fin m) (Fin n) ℕ}
    (hRC : IsRowConvex A) (hpos : ∀ i : Fin m, 0 < A.rowSum i) :
    ∃ l : Fin m → Fin n, ∀ i : Fin m, (l i).1 + A.rowSum i ≤ n ∧
      ∀ j : Fin n, A i j = 1 ↔ (l i).1 ≤ j.1 ∧ j.1 < (l i).1 + A.rowSum i := by
  have hrow : ∀ i : Fin m, ∃ l : Fin n, l.1 + A.rowSum i ≤ n ∧
      ∀ j : Fin n, A i j = 1 ↔ l.1 ≤ j.1 ∧ j.1 < l.1 + A.rowSum i := by
    intro i
    let S := univ.filter fun j : Fin n ↦ A i j = 1
    have hcard : S.card = A.rowSum i := (rowSum_eq_card_filter hRC.isZeroOneValued i).symm
    have hne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hpos i)
    let mn := S.min' hne
    let mx := S.max' hne
    have hmn_mem : A i mn = 1 := (mem_filter.mp (min'_mem S hne)).2
    have hmx_mem : A i mx = 1 := (mem_filter.mp (max'_mem S hne)).2
    have hmn_le_mx : mn ≤ mx := min'_le S mx (max'_mem S hne)
    have hS_eq : S = Finset.Icc mn mx := by
      ext j
      simp only [S, mem_filter, mem_univ, true_and, mem_Icc]
      exact ⟨fun hj ↦ ⟨min'_le S j (mem_filter.mpr ⟨mem_univ j, hj⟩),
          le_max' S j (mem_filter.mpr ⟨mem_univ j, hj⟩)⟩,
        fun ⟨ha, hb⟩ ↦ hRC.eq_one_of_le_of_le i ha hb hmn_mem hmx_mem⟩
    have hcard_icc : A.rowSum i = mx.1 + 1 - mn.1 := by
      rw [← hcard, hS_eq, Fin.card_Icc]
    refine ⟨mn, by omega, fun j ↦ ?_⟩
    have hmem : A i j = 1 ↔ j ∈ Finset.Icc mn mx := by
      have : j ∈ S ↔ j ∈ Finset.Icc mn mx := by rw [hS_eq]
      simpa [S] using this
    rw [hmem, mem_Icc, Fin.le_def, Fin.le_def]
    omega
  choose l hl using hrow
  exact ⟨l, hl⟩

private lemma sum_shift_eq_sum {n : ℕ} (f : ℕ → ℕ) (hlast : 0 < n → f (n - 1) = 0) :
    (∑ j : Fin n, if j.1 = 0 then 0 else f (j.1 - 1)) = ∑ c : Fin n, f c.1 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (if (0 : Fin (k + 1)).1 = 0 then 0 else f ((0 : Fin (k + 1)).1 - 1)) = 0 := rfl
    have htail : (∑ j : Fin k, if j.succ.1 = 0 then 0 else f (j.succ.1 - 1)) =
        ∑ j : Fin k, f j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_succ]
    have hcast : (∑ c : Fin k, f c.castSucc.1) = ∑ c : Fin k, f c.1 := rfl
    have hlast' : f (Fin.last k).1 = 0 := by simpa using hlast (Nat.succ_pos k)
    rw [h0, zero_add, htail, hcast, hlast', add_zero]

/-! ### 1. Ordering dependence example (`\ref{ex:order}`) -/

/-- **Example (`\ref{ex:order}`):** For $R = S = (2, 2, 1)$, $\mathcal{C}_{3,3}(R, S)$ contains
two distinct convex matrices while $\mathcal{A}_{3,3}(R, S) \setminus \mathcal{C}_{3,3}(R, S)$
is nonempty. -/
theorem ex_order_221 :
    Matrix.of ![ ![1, 1, 0], ![1, 1, 0], ![0, 0, 1] ] ≠
      Matrix.of ![ ![0, 1, 1], ![1, 1, 0], ![1, 0, 0] ] ∧
    Matrix.of ![ ![1, 1, 0], ![1, 1, 0], ![0, 0, 1] ] ∈ convexClass ![2, 2, 1] ![2, 2, 1] ∧
    Matrix.of ![ ![0, 1, 1], ![1, 1, 0], ![1, 0, 0] ] ∈ convexClass ![2, 2, 1] ![2, 2, 1] ∧
    Matrix.of ![ ![1, 0, 1], ![1, 1, 0], ![0, 1, 0] ] ∈
      zeroOneClass ![2, 2, 1] ![2, 2, 1] \ convexClass ![2, 2, 1] ![2, 2, 1] := by
  refine ⟨by decide, ⟨by decide, funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩,
    ⟨by decide, funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩,
    ⟨⟨by decide, funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩, ?_⟩⟩
  rintro ⟨hC, _⟩
  exact absurd hC (by decide)

/-- **Example (`\ref{ex:order}`):** Reordering $R = S = (2, 2, 1)$ to $R = S = (2, 1, 2)$ makes
$\mathcal{C}_{3,3}(R, S)$ empty. -/
theorem ex_order_212_empty :
    convexClass (![2, 1, 2] : Fin 3 → ℕ) ![2, 1, 2] = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hC, hR, hS⟩
  have h0 : A 0 1 = 1 :=
    entry_eq_one_of_isRowConvex_of_lt_rowSum hC.1 0 1
      (by rw [congrFun hR 0]; decide) (by rw [congrFun hR 0]; decide)
  have h2 : A 2 1 = 1 :=
    entry_eq_one_of_isRowConvex_of_lt_rowSum hC.1 2 1
      (by rw [congrFun hR 2]; decide) (by rw [congrFun hR 2]; decide)
  have h1 : A 1 1 = 1 := hC.col_eq_one_of_le_of_le 1 (by decide) (by decide) h0 h2
  have hcol1 : A.colSum 1 = 1 := congrFun hS 1
  rw [Matrix.colSum_apply, Fin.sum_univ_three, h0, h1, h2] at hcol1
  omega

/-! ### 2. All-ones row sums or column sums (`\ref{lem:convex-e}`) -/

/-- **Lemma (`\ref{lem:convex-e}`):** For $R = (1, \dots, 1)$ of length `m` and any
`S : Fin n → ℕ`, $\mathcal{C}_{m,n}(e, S)$ is nonempty if and only if $\sum_{j} S_j = m$. -/
theorem exists_convexClass_allOnesRow_iff (m : ℕ) (S : Fin n → ℕ) :
    (convexClass (fun _ : Fin m ↦ 1) S).Nonempty ↔ ∑ j : Fin n, S j = m := by
  constructor
  · rintro ⟨A, _, hR, hS⟩
    have hsum := Matrix.sum_rowSum_eq_sum_colSum A
    rw [hR, hS] at hsum
    simpa using hsum.symm
  · intro hsum
    let A : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦
      if prefixNat S j.1 ≤ i.1 ∧ i.1 < prefixNat S (j.1 + 1) then 1 else 0
    have hzo : A.IsZeroOneValued := by
      intro i j
      simp only [A, Matrix.of_apply]
      split_ifs <;> simp
    have hA_iff : ∀ i : Fin m, ∀ j : Fin n,
        A i j = 1 ↔ prefixNat S j.1 ≤ i.1 ∧ i.1 < prefixNat S (j.1 + 1) := by
      intro i j
      simp only [A, Matrix.of_apply]
      split_ifs with h <;> simp [h]
    have hconv : IsConvex A := by
      refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
        (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
      · rw [hA_iff] at h1 h3
        have hlt : i.1 < prefixNat S n := by rw [prefixNat_eq_sum, hsum]; exact i.2
        obtain ⟨_, _, huniq⟩ := existsUnique_prefixNat_interval S hlt
        have hj13 : j₁ = j₃ := (huniq j₁ h1).trans (huniq j₃ h3).symm
        have heq : j₁ = j₂ := le_antisymm h12 (h23.trans hj13.symm.le)
        rw [hA_iff]
        exact heq ▸ h1
      · rw [hA_iff] at h1 h3 ⊢
        exact ⟨h1.1.trans h12, lt_of_le_of_lt h23 h3.2⟩
    have hrow : A.rowSum = fun _ : Fin m ↦ 1 := by
      ext i
      rw [rowSum_eq_card_filter hzo]
      have hlt : i.1 < prefixNat S n := by rw [prefixNat_eq_sum, hsum]; exact i.2
      obtain ⟨j, hj, huniq⟩ := existsUnique_prefixNat_interval S hlt
      have hsing : univ.filter (fun j' : Fin n ↦ A i j' = 1) = {j} := by
        ext j'
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hA_iff]
        exact ⟨fun hj' ↦ huniq j' hj', fun heq ↦ heq ▸ hj⟩
      rw [hsing, card_singleton]
    have hcol : A.colSum = S := by
      ext j
      rw [colSum_eq_card_filter hzo]
      have hsub : prefixNat S (j.1 + 1) ≤ m := by
        rw [← hsum, ← prefixNat_eq_sum]
        exact prefixNat_mono S j.2
      simp_rw [hA_iff]
      rw [card_filter_Ico_fin hsub, prefixNat_succ, Nat.add_sub_cancel_left]
    exact ⟨A, hconv, hrow, hcol⟩

/-- **Lemma (`\ref{lem:convex-e}`, transposed):** For $S = (1, \dots, 1)$ of length `n` and any
`R : Fin m → ℕ`, $\mathcal{C}_{m,n}(R, e)$ is nonempty if and only if $\sum_{i} R_i = n$. -/
theorem exists_convexClass_allOnesCol_iff (R : Fin m → ℕ) (n : ℕ) :
    (convexClass R (fun _ : Fin n ↦ 1)).Nonempty ↔ ∑ i : Fin m, R i = n := by
  have h : (convexClass R (fun _ : Fin n ↦ 1)).Nonempty ↔
      (convexClass (fun _ : Fin n ↦ 1) R).Nonempty := by
    constructor <;> rintro ⟨A, hC, hR, hS⟩ <;>
      exact ⟨Aᵀ, (isConvex_transpose_iff A).mpr hC, hS, hR⟩
  exact h.trans (exists_convexClass_allOnesRow_iff n R)

/-! ### 3. Constant row-sum example (`\ref{ex:rowconstant}`) -/

/-- **Example (`\ref{ex:rowconstant}`):** For $R = (2, 2, 2)$ and $S = (3, 2, 1)$,
$\mathcal{C}_{3,3}(R, S) = \emptyset$. -/
theorem ex_rowconstant_two_empty :
    convexClass (fun _ : Fin 3 ↦ 2) ![3, 2, 1] = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hC, hR, hS⟩
  have hmid : ∀ i : Fin 3, A i 1 = 1 := fun i ↦
    entry_eq_one_of_isRowConvex_of_lt_rowSum hC.1 i 1
      (by rw [congrFun hR i]; decide) (by rw [congrFun hR i]; decide)
  have hcol1 : A.colSum 1 = 2 := congrFun hS 1
  rw [Matrix.colSum_apply, Fin.sum_univ_three, hmid 0, hmid 1, hmid 2] at hcol1
  omega

/-- **Example (`\ref{ex:rowconstant}`):** Permuting $S = (3, 2, 1)$ to $(1, 3, 2)$ makes
$\mathcal{C}_{3,3}((2, 2, 2), (1, 3, 2))$ nonempty. -/
theorem ex_rowconstant_two_perm_nonempty :
    Matrix.of ![ ![1, 1, 0], ![0, 1, 1], ![0, 1, 1] ] ∈
      convexClass (fun _ : Fin 3 ↦ 2) ![1, 3, 2] :=
  ⟨by decide, funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩

/-- **Example (`\ref{ex:rowconstant}`):** For $R = (3, 3, 3, 3, 3)$ and $S = (4, 4, 3, 3, 1)$,
every row-convex `{0, 1}`-matrix with row sums `3` has column `2` sum equal to `5`, so
$\mathcal{C}_{5,5}(R, S \circ \sigma) = \emptyset$ for every permutation $\sigma$ of `Fin 5`. -/
theorem ex_rowconstant_three_perm_empty (σ : Equiv.Perm (Fin 5)) :
    convexClass (fun _ : Fin 5 ↦ 3) (![4, 4, 3, 3, 1] ∘ σ) = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hC, hR, hS⟩
  have hmid : ∀ i : Fin 5, A i 2 = 1 := fun i ↦
    entry_eq_one_of_isRowConvex_of_lt_rowSum hC.1 i 2
      (by rw [congrFun hR i]; decide) (by rw [congrFun hR i]; decide)
  have hcol2 : A.colSum 2 = 5 := by
    simp [Matrix.colSum_apply, hmid]
  have hS2 : (![4, 4, 3, 3, 1] : Fin 5 → ℕ) (σ 2) = 5 := by
    simpa [Function.comp_apply, hcol2] using (congrFun hS 2).symm
  have hlt : ∀ j : Fin 5, (![4, 4, 3, 3, 1] : Fin 5 → ℕ) j < 5 := by decide
  exact (hlt (σ 2)).ne hS2

/-! ### 4. Constant row sums via row convexity (`\ref{lem:2-row-conv}`) -/

/-- **Lemma (`\ref{lem:2-row-conv}`):** For a constant row-sum vector $R = k e$ and any
column-sum vector $S$, $\mathcal{C}_{m,n}(ke, S)$ is nonempty if and only if
$\mathcal{A}_{m,n}(ke, S)$ contains a row-convex matrix. -/
theorem exists_convexClass_constRow_iff_rowConvex (m n k : ℕ) (S : Fin n → ℕ) :
    (convexClass (fun _ : Fin m ↦ k) S).Nonempty ↔
      ∃ A : Matrix (Fin m) (Fin n) ℕ, IsRowConvex A ∧ A.rowSum = (fun _ ↦ k) ∧ A.colSum = S := by
  constructor
  · rintro ⟨A, hC, hR, hS⟩
    exact ⟨A, hC.1, hR, hS⟩
  · rintro ⟨A, hRC, hR, hS⟩
    by_cases hk : k = 0
    · subst hk
      have hA0 : A = 0 := by
        ext i j
        have hi : A.rowSum i = 0 := congrFun hR i
        rw [Matrix.rowSum_apply] at hi
        exact Finset.sum_eq_zero_iff.mp hi j (mem_univ j)
      refine ⟨0, isConvex_zero, by ext i; simp [Matrix.rowSum_apply], ?_⟩
      simpa [hA0] using hS
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hpos : ∀ i : Fin m, 0 < A.rowSum i := fun i ↦ by rw [congrFun hR i]; exact hkpos
      obtain ⟨leftOne, hleft⟩ := exists_rowLeftOne_of_isRowConvex hRC hpos
      have hrow_ones : ∀ i : Fin m, ∀ j : Fin n,
          A i j = 1 ↔ (leftOne i).1 ≤ j.1 ∧ j.1 < (leftOne i).1 + k := by
        intro i j
        simpa [congrFun hR i] using (hleft i).2 j
      let σ : Equiv.Perm (Fin m) := Tuple.sort leftOne
      let B : Matrix (Fin m) (Fin n) ℕ := A.submatrix σ id
      have hBzo : B.IsZeroOneValued := hRC.isZeroOneValued.submatrix σ id
      have hB_iff : ∀ i : Fin m, ∀ j : Fin n,
          B i j = 1 ↔ (leftOne (σ i)).1 ≤ j.1 ∧ j.1 < (leftOne (σ i)).1 + k :=
        fun i j ↦ hrow_ones (σ i) j
      have hmono : Monotone (leftOne ∘ σ) := Tuple.monotone_sort leftOne
      have hBconv : IsConvex B := by
        refine isConvex_mk hBzo
          (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ hRC.eq_one_of_le_of_le (σ i) h12 h23 h1 h3)
          (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
        rw [hB_iff] at h1 h3 ⊢
        have hm1 : leftOne (σ i₁) ≤ leftOne (σ i₂) := hmono h12
        have hm2 : leftOne (σ i₂) ≤ leftOne (σ i₃) := hmono h23
        omega
      have hBrow : B.rowSum = fun _ ↦ k := by
        ext i
        change (∑ j : Fin n, A (σ i) j) = k
        exact congrFun hR (σ i)
      have hBcol : B.colSum = S := by
        ext j
        calc B.colSum j = ∑ i : Fin m, A (σ i) j := rfl
          _ = ∑ i : Fin m, A i j := Equiv.sum_comp σ (fun i ↦ A i j)
          _ = S j := congrFun hS j
      exact ⟨B, hBconv, hBrow, hBcol⟩

/-! ### 5. Exact characterization for `R = 2 · e` (`\ref{thm:2-S-char}`, repaired) -/

/-- Alternating prefix sum $\sum_{i=0}^{j-1} (-1)^{j - 1 - i} s_i$ used in Theorem
`\ref{thm:2-S-char}`. Satisfies `altSumPrefix S 0 = 0` and
`altSumPrefix S (j + 1) = S j - altSumPrefix S j` over `ℤ`. -/
@[expose] def altSumPrefix (S : Fin n → ℕ) (j : ℕ) : ℤ :=
  ∑ i : Fin n, if i.1 < j then (-1 : ℤ) ^ (j - 1 - i.1) * (S i : ℤ) else 0

lemma altSumPrefix_def (S : Fin n → ℕ) (j : ℕ) :
    altSumPrefix S j =
      ∑ i : Fin n, if i.1 < j then (-1 : ℤ) ^ (j - 1 - i.1) * (S i : ℤ) else 0 := rfl

@[simp] lemma altSumPrefix_zero (S : Fin n → ℕ) : altSumPrefix S 0 = 0 := by
  simp [altSumPrefix_def]

lemma altSumPrefix_succ (S : Fin n → ℕ) {j : ℕ} (hj : j < n) :
    altSumPrefix S (j + 1) = (S ⟨j, hj⟩ : ℤ) - altSumPrefix S j := by
  rw [altSumPrefix_def, altSumPrefix_def]
  have hsplit : ∀ i : Fin n,
      (if i.1 < j + 1 then (-1 : ℤ) ^ (j + 1 - 1 - i.1) * (S i : ℤ) else 0) =
      (if i = ⟨j, hj⟩ then (S i : ℤ) else 0) -
        (if i.1 < j then (-1 : ℤ) ^ (j - 1 - i.1) * (S i : ℤ) else 0) := by
    intro i
    rw [Nat.add_sub_cancel]
    by_cases hi : i.1 < j
    · have hne : i ≠ ⟨j, hj⟩ := fun h ↦ by simp [h] at hi
      have hpow : (-1 : ℤ) ^ (j - i.1) = -((-1 : ℤ) ^ (j - 1 - i.1)) := by
        have hsub : j - i.1 = (j - 1 - i.1) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      simp [hi, hne, Nat.lt_succ_of_lt hi, hpow]
    · by_cases heq : i = ⟨j, hj⟩
      · subst heq; simp
      · have hnot : ¬ i.1 < j + 1 := by
          intro hlt
          apply heq
          ext
          change i.1 = j
          omega
        simp [hi, heq, hnot]
  simp_rw [hsplit, sum_sub_distrib]
  simp

/-- **Theorem (`\ref{thm:2-S-char}`, repaired):** For `S : Fin n → ℕ`, $\mathcal{C}_{m,n}(2e, S)$
is nonempty if and only if $\sum_{j} S_j = 2m$, all alternating prefix sums
`altSumPrefix S (j + 1)` are nonnegative for `j < n`, and `altSumPrefix S n = 0`. -/
theorem exists_convexClass_twoRow_iff (m n : ℕ) (S : Fin n → ℕ) :
    (convexClass (fun _ : Fin m ↦ 2) S).Nonempty ↔
      ∑ j : Fin n, S j = 2 * m ∧
      (∀ j : ℕ, j < n → 0 ≤ altSumPrefix S (j + 1)) ∧
      altSumPrefix S n = 0 := by
  constructor
  · rintro ⟨A, hC, hR, hS⟩
    have hsum : ∑ j : Fin n, S j = 2 * m := by
      have h := Matrix.sum_rowSum_eq_sum_colSum A
      rw [hR, hS] at h
      simpa [mul_comm] using h.symm
    have hpos : ∀ i : Fin m, 0 < A.rowSum i := fun i ↦ by rw [congrFun hR i]; decide
    obtain ⟨leftOne, hleft⟩ := exists_rowLeftOne_of_isRowConvex hC.1 hpos
    have hrow_pair : ∀ i : Fin m, (leftOne i).1 + 1 < n ∧
        ∀ j : Fin n, A i j = 1 ↔ j.1 = (leftOne i).1 ∨ j.1 = (leftOne i).1 + 1 := by
      intro i
      obtain ⟨hle, hiff⟩ := hleft i
      rw [congrFun hR i] at hle hiff
      exact ⟨by omega, fun j ↦ by rw [hiff j]; omega⟩
    let kcount (c : ℕ) : ℕ := (univ.filter fun i : Fin m ↦ (leftOne i).1 = c).card
    have hs_eq : ∀ j : Fin n, S j = kcount j.1 + (if j.1 = 0 then 0 else kcount (j.1 - 1)) := by
      intro j
      rw [← congrFun hS j, colSum_eq_card_filter hC.isZeroOneValued]
      have hpart : univ.filter (fun i : Fin m ↦ A i j = 1) =
          univ.filter (fun i : Fin m ↦ (leftOne i).1 = j.1) ∪
          (if j.1 = 0 then ∅ else univ.filter (fun i : Fin m ↦ (leftOne i).1 = j.1 - 1)) := by
        ext i
        obtain ⟨_, hi⟩ := hrow_pair i
        simp only [mem_filter, mem_univ, true_and, mem_union, hi]
        split_ifs with hj0
        · simp only [notMem_empty, or_false]; omega
        · simp only [mem_filter, mem_univ, true_and]; omega
      rw [hpart, card_union_of_disjoint]
      · split_ifs with hj0 <;> simp [kcount, hj0]
      · split_ifs with hj0
        · simp
        · rw [disjoint_left]
          intro i hi1 hi2
          simp only [mem_filter, mem_univ, true_and] at hi1 hi2
          omega
    have hkn : kcount (n - 1) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hlt
      obtain ⟨hi_lt, _⟩ := hrow_pair i
      omega
    have halt_eq : ∀ j : ℕ, j ≤ n →
        altSumPrefix S j =
          if j = 0 then 0 else if j = n then 0 else (kcount (j - 1) : ℤ) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hjlt : j < n := Nat.lt_of_succ_le hj
        rw [altSumPrefix_succ S hjlt, ih (Nat.le_of_succ_le hj)]
        have hsj := hs_eq ⟨j, hjlt⟩
        simp only at hsj
        by_cases hj0 : j = 0
        · subst hj0
          rw [hsj]
          simp only [↓reduceIte, Int.sub_zero, add_zero, Nat.zero_add, Nat.one_ne_zero,
            Nat.sub_self]
          split_ifs with h1n
          · have h0n : 0 = n - 1 := by omega
            rw [h0n, hkn]
            rfl
          · rfl
        · have hjne : j ≠ n := Nat.ne_of_lt hjlt
          have hjp1_ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hj0, ↓reduceIte, hjne, hjp1_ne, Nat.add_sub_cancel]
          rw [hsj]
          simp only [hj0, ↓reduceIte]
          split_ifs with hjn
          · have hjeq : j = n - 1 := by omega
            rw [hjeq, hkn]
            omega
          · omega
    refine ⟨hsum, fun j hj ↦ ?_, ?_⟩
    · rw [halt_eq (j + 1) hj]; split_ifs <;> omega
    · rw [halt_eq n le_rfl]; split_ifs with hn0 hnn <;> [rfl; rfl; exact absurd rfl hnn]
  · rintro ⟨hsum, hnonneg, hlast⟩
    let kcount (j : ℕ) : ℕ :=
      if hj : j + 1 < n then (altSumPrefix S (j + 1)).toNat else 0
    have hk_cast : ∀ j : ℕ, j + 1 < n → (kcount j : ℤ) = altSumPrefix S (j + 1) := by
      intro j hj
      simp only [kcount, hj, ↓reduceDIte]
      exact Int.toNat_of_nonneg (hnonneg j (Nat.lt_trans (Nat.lt_succ_self j) hj))
    have hs_eq : ∀ j : Fin n, S j = kcount j.1 + (if j.1 = 0 then 0 else kcount (j.1 - 1)) := by
      intro j
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, add_zero]
        zify
        have h0lt : 0 < n := Fin.pos j
        have h1 : altSumPrefix S 1 = (S ⟨0, h0lt⟩ : ℤ) := by
          have := altSumPrefix_succ S h0lt
          rwa [altSumPrefix_zero, sub_zero] at this
        have hj_eq : j = ⟨0, h0lt⟩ := Fin.ext hj0
        by_cases h1n : 1 < n
        · rw [hk_cast 0 h1n, hj_eq]; exact h1.symm
        · have hn1 : n = 1 := by omega
          have halt1 : altSumPrefix S 1 = 0 := hn1 ▸ hlast
          have hS0 : (S ⟨0, h0lt⟩ : ℤ) = 0 := by linarith [h1, halt1]
          have hkj0 : kcount 0 = 0 := by simp [kcount, h1n]
          rw [hj_eq, hkj0]; simpa using hS0
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hprev : (j.1 - 1) + 1 < n := by omega
        have hprev_eq : (j.1 - 1) + 1 = j.1 := Nat.sub_add_cancel hjpos
        simp only [hj0, ↓reduceIte]
        zify
        rw [hk_cast (j.1 - 1) hprev, hprev_eq]
        have hrec' := altSumPrefix_succ S j.2
        have hj_eq : (⟨j.1, j.2⟩ : Fin n) = j := rfl
        rw [hj_eq] at hrec'
        by_cases hjn : j.1 + 1 < n
        · rw [hk_cast j.1 hjn]; linarith
        · have hjeq : j.1 + 1 = n := by omega
          have hlast' : altSumPrefix S (j.1 + 1) = 0 := by rw [hjeq]; exact hlast
          have hkj : kcount j.1 = 0 := by simp [kcount, hjn]
          rw [hlast'] at hrec'
          rw [hkj]
          simp only [Nat.cast_zero, zero_add]
          linarith
    have hk_sum : ∑ c : Fin n, kcount c.1 = m := by
      have h2 : 2 * ∑ c : Fin n, kcount c.1 = ∑ j : Fin n, S j := by
        simp_rw [hs_eq]
        rw [Finset.sum_add_distrib]
        have hkn1 : 0 < n → kcount (n - 1) = 0 := fun _ ↦ by
          simp only [kcount]; split_ifs with h <;> [omega; rfl]
        rw [sum_shift_eq_sum kcount hkn1, two_mul]
      omega
    let kfun : Fin n → ℕ := fun t ↦ kcount t.1
    have hpref_n : prefixNat kfun n = m := by
      simpa [kfun, prefixNat_eq_sum] using hk_sum
    let A : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦
      if prefixNat kfun (j.1 - 1) ≤ i.1 ∧ i.1 < prefixNat kfun (j.1 + 1) then 1 else 0
    have hzo : A.IsZeroOneValued := by
      intro i j; simp only [A, Matrix.of_apply]; split_ifs <;> simp
    have hA_iff : ∀ i : Fin m, ∀ j : Fin n, A i j = 1 ↔
        ∃ c : Fin n, c.1 + 1 < n ∧ prefixNat kfun c.1 ≤ i.1 ∧
          i.1 < prefixNat kfun (c.1 + 1) ∧ (j.1 = c.1 ∨ j.1 = c.1 + 1) := by
      intro i j
      simp only [A, Matrix.of_apply]
      split_ifs with hcond
      · simp only [true_iff]
        by_cases hlt : i.1 < prefixNat kfun j.1
        · have hjpos : 0 < j.1 := by
            by_contra hj0
            have hj0' : j.1 = 0 := by omega
            rw [hj0', prefixNat_zero] at hlt
            omega
          let c0 : Fin n := ⟨j.1 - 1, by omega⟩
          have hc0 : c0.1 + 1 = j.1 := Nat.sub_add_cancel hjpos
          exact ⟨c0, hc0.symm ▸ j.2, hcond.1, hc0.symm ▸ hlt, Or.inr hc0.symm⟩
        · have hjn : j.1 + 1 < n := by
            by_contra hnot
            have hkc : kfun j = 0 := by simp [kfun, kcount, hnot]
            have hps := prefixNat_succ kfun j
            omega
          exact ⟨j, hjn, not_lt.mp hlt, hcond.2, Or.inl rfl⟩
      · simp only [false_iff]
        rintro ⟨c, _, hlo, hhi, hjc | hjc⟩
        · apply hcond
          have hle : prefixNat kfun (j.1 - 1) ≤ prefixNat kfun c.1 := prefixNat_mono _ (by omega)
          exact ⟨hle.trans hlo, hjc.symm ▸ hhi⟩
        · apply hcond
          have hle : prefixNat kfun (c.1 + 1) ≤ prefixNat kfun (j.1 + 1) :=
            prefixNat_mono _ (by omega)
          exact ⟨(by omega : j.1 - 1 = c.1) ▸ hlo, lt_of_lt_of_le hhi hle⟩
    have hrow_unique_c : ∀ i : Fin m, ∃! c : Fin n,
        c.1 + 1 < n ∧ prefixNat kfun c.1 ≤ i.1 ∧ i.1 < prefixNat kfun (c.1 + 1) := by
      intro i
      have hi_lt : i.1 < prefixNat kfun n := by rw [hpref_n]; exact i.2
      obtain ⟨c, ⟨hlo, hhi⟩, huniq⟩ := existsUnique_prefixNat_interval kfun hi_lt
      have hcn : c.1 + 1 < n := by
        by_contra hnot
        have hkc : kfun c = 0 := by simp [kfun, kcount, hnot]
        have hps := prefixNat_succ kfun c
        omega
      exact ⟨c, ⟨hcn, hlo, hhi⟩, fun c' ⟨_, hlo', hhi'⟩ ↦ huniq c' ⟨hlo', hhi'⟩⟩
    have hconv : IsConvex A := by
      refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
        (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
      · rw [hA_iff] at h1 h3 ⊢
        obtain ⟨c₁, hc₁n, hlo₁, hhi₁, hj₁⟩ := h1
        obtain ⟨c₃, hc₃n, hlo₃, hhi₃, hj₃⟩ := h3
        obtain ⟨c₀, _, huniq⟩ := hrow_unique_c i
        have heq1 : c₁ = c₀ := huniq c₁ ⟨hc₁n, hlo₁, hhi₁⟩
        have heq3 : c₃ = c₀ := huniq c₃ ⟨hc₃n, hlo₃, hhi₃⟩
        refine ⟨c₀, heq1 ▸ hc₁n, heq1 ▸ hlo₁, heq1 ▸ hhi₁, ?_⟩
        rw [heq1] at hj₁
        rw [heq3] at hj₃
        rw [Fin.le_def] at h12 h23
        omega
      · simp only [A, Matrix.of_apply] at h1 h3 ⊢
        split_ifs at h1 with hc1
        · split_ifs at h3 with hc3
          · have hmid : prefixNat kfun (j.1 - 1) ≤ i₂.1 ∧ i₂.1 < prefixNat kfun (j.1 + 1) :=
              ⟨hc1.1.trans h12, lt_of_le_of_lt h23 hc3.2⟩
            simp [hmid]
    have hrow : A.rowSum = fun _ ↦ 2 := by
      ext i
      rw [rowSum_eq_card_filter hzo]
      obtain ⟨c₀, ⟨hcn, hlo, hhi⟩, huniq⟩ := hrow_unique_c i
      have hset : univ.filter (fun j : Fin n ↦ A i j = 1) = {c₀, ⟨c₀.1 + 1, hcn⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hA_iff]
        constructor
        · rintro ⟨c', hc'n, hlo', hhi', hjc'⟩
          rw [huniq c' ⟨hc'n, hlo', hhi'⟩] at hjc'
          rcases hjc' with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        · intro hj
          rcases hj with hj | hj <;> rw [hj]
          · exact ⟨c₀, hcn, hlo, hhi, Or.inl rfl⟩
          · exact ⟨c₀, hcn, hlo, hhi, Or.inr rfl⟩
      rw [hset, card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have hcol : A.colSum = S := by
      ext j
      rw [colSum_eq_card_filter hzo, hs_eq j]
      have hle_m : prefixNat kfun (j.1 + 1) ≤ m := by
        rw [← hpref_n]
        exact prefixNat_mono _ j.2
      have hcol_iff : ∀ i : Fin m, A i j = 1 ↔
          prefixNat kfun (j.1 - 1) ≤ i.1 ∧ i.1 < prefixNat kfun (j.1 + 1) := by
        intro i; simp [A]
      simp_rw [hcol_iff]
      rw [card_filter_Ico_fin hle_m]
      have hsucc : prefixNat kfun (j.1 + 1) = prefixNat kfun j.1 + kcount j.1 :=
        prefixNat_succ kfun j
      by_cases hj0 : j.1 = 0
      · have hjm1 : j.1 - 1 = 0 := by omega
        have hjp1 : j.1 + 1 = 1 := by omega
        rw [hj0, zero_add, prefixNat_zero] at hsucc
        rw [hjm1, hjp1, prefixNat_zero]
        simp only [hj0, ↓reduceIte, add_zero]
        omega
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hlt : j.1 - 1 < n := by omega
        have hprev := prefixNat_succ kfun ⟨j.1 - 1, hlt⟩
        have heq : (⟨j.1 - 1, hlt⟩ : Fin n).1 + 1 = j.1 := Nat.sub_add_cancel hjpos
        rw [heq] at hprev
        change prefixNat kfun j.1 = prefixNat kfun (j.1 - 1) + kcount (j.1 - 1) at hprev
        simp only [hj0, ↓reduceIte]
        omega
    exact ⟨A, hconv, hrow, hcol⟩

/-- Counterexample to the unamended form of `\ref{thm:2-S-char}`: for `m = 2`, `n = 3`, and
$S = (1, 1, 2)$, we have $\sum S_j = 2m$ and `altSumPrefix S (j + 1) ≥ 0` for all `j < n - 1`,
yet $\mathcal{C}_{2,3}(2e, S) = \emptyset$ because `altSumPrefix S 3 = 2 ≠ 0`. -/
theorem thm_2_S_char_counterexample :
    ∑ j : Fin 3, (![1, 1, 2] : Fin 3 → ℕ) j = 2 * 2 ∧
      (∀ j : ℕ, j < 2 → 0 ≤ altSumPrefix (![1, 1, 2] : Fin 3 → ℕ) (j + 1)) ∧
      convexClass (fun _ : Fin 2 ↦ 2) ![1, 1, 2] = ∅ := by
  refine ⟨by decide, fun j hj ↦ ?_, ?_⟩
  · interval_cases j <;> decide
  · ext A
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hA
    have h0 := ((exists_convexClass_twoRow_iff 2 3 ![1, 1, 2]).mp ⟨A, hA⟩).2.2
    have h2 : altSumPrefix (![1, 1, 2] : Fin 3 → ℕ) 3 = 2 := by decide
    omega

/-- Single-column counterexample to the unamended form of `\ref{thm:2-S-char}`: for `m = 1`,
`n = 1`, and $S = (2)$, the condition `∀ j < n - 1, 0 ≤ altSumPrefix S (j + 1)` holds vacuously
and $\sum S_j = 2m$, yet $\mathcal{C}_{1,1}(2e, S) = \emptyset$. -/
theorem thm_2_S_char_counterexample_oneCol :
    ∑ j : Fin 1, (![2] : Fin 1 → ℕ) j = 2 * 1 ∧
      (∀ j : ℕ, j < 0 → 0 ≤ altSumPrefix (![2] : Fin 1 → ℕ) (j + 1)) ∧
      convexClass (fun _ : Fin 1 ↦ 2) ![2] = ∅ := by
  refine ⟨by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hA
  have h0 := ((exists_convexClass_twoRow_iff 1 1 ![2]).mp ⟨A, hA⟩).2.2
  have h2 : altSumPrefix (![2] : Fin 1 → ℕ) 1 = 2 := by decide
  omega

/-- Concrete emptiness example following `\ref{thm:2-S-char}`: for $S = (3, 2, 1)$,
$k_1 = 3$ and $k_2 = 2 - 3 = -1 < 0$, so $\mathcal{C}_{3,3}(2e, S) = \emptyset$. -/
theorem ex_twoRow_empty :
    altSumPrefix (![3, 2, 1] : Fin 3 → ℕ) 1 = 3 ∧
      altSumPrefix (![3, 2, 1] : Fin 3 → ℕ) 2 = -1 ∧
      convexClass (fun _ : Fin 3 ↦ 2) ![3, 2, 1] = ∅ := by
  refine ⟨by decide, by decide, ?_⟩
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hA
  have hne := ((exists_convexClass_twoRow_iff 3 3 ![3, 2, 1]).mp ⟨A, hA⟩).2.1 1 (by decide)
  have hm1 : altSumPrefix (![3, 2, 1] : Fin 3 → ℕ) (1 + 1) = -1 := by decide
  omega

/-- Concrete realizability example following `\ref{thm:2-S-char}`: for $S = (1, 3, 2)$,
$k_1 = 1$, $k_2 = 2$, $k_3 = 0$, and the explicit staircase matrix lies in
$\mathcal{C}_{3,3}(2e, (1, 3, 2))$. -/
theorem ex_twoRow_nonempty :
    altSumPrefix (![1, 3, 2] : Fin 3 → ℕ) 1 = 1 ∧
      altSumPrefix (![1, 3, 2] : Fin 3 → ℕ) 2 = 2 ∧
      altSumPrefix (![1, 3, 2] : Fin 3 → ℕ) 3 = 0 ∧
      Matrix.of ![ ![1, 1, 0], ![0, 1, 1], ![0, 1, 1] ] ∈
        convexClass (fun _ : Fin 3 ↦ 2) ![1, 3, 2] :=
  ⟨by decide, by decide, by decide,
    ⟨by decide, funext_iff.mpr (by decide), funext_iff.mpr (by decide)⟩⟩

end Papers.arxiv_2101_04148
