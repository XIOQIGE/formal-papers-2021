module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.Genericity
public import Papers.arxiv_2102_09661.Step1Sylvester

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Step 1 Equation/Unknown Counts, Table 1, Part 2 Disproof, and Sharp Repairs

This module formalizes the remaining claims of Section `\ref{sec:details1}` and Appendix
`\ref{sec:proof_lemma_count}` (`draft.tex:264-292, 426-434, 647-736`):

1. Fast exact formulas `unkCountFast = unkCount` and `eqCountFast = eqCount`, verifying every column
   of Table `\ref{table:unknown_percentage}` (`draft.tex:288`) at `m = 7` together with its exact
   minimality.
2. Case-2 refutation of `\ref{lemma:count}` Part 2 (`draft.tex:426-434`) and the lower bound
   `\eqref{eq:main_bounds}` (`draft.tex:266`):
   - At `b = 1`, the radicand `1419 * b^2 - 2704 * b + 921 = -364 < 0`.
   - At `(b = 0, m = 5, n = 6, r = 6)` (so `n = 6 <= 7 = max(12*0+7, ...)` and `r > 4*0+1`), we
     exhibit rational orthonormal factors `(A₀, B₀, C₀)` whose Step 1 matrix `sylvesterMatrix 0 M₀`
     has full column rank via an explicit `50 × 50` inverse modulo `17`, lifting to generic
     injectivity on `StiefelFactorSet 6 6`.
   - Off-by-one counts at `draft.tex:654` (`n₁` gives `8` vs actual `10`) and `draft.tex:684`
     (binomial term gives `10` vs actual `6` at `b = 0, n = 6`).
3. Sharp repaired Part 2 (`sylvesterMatrix_not_injective_of_eqCount_lt_unkCount` and
   `sylvesterMatrix_not_injective_of_rank_le` when `r ≤ 4 * b + 1`).
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

/-! ### 1. Fast Exact Step 1 Equation/Unknown Counts and Table 1 -/

section FastCounts

/-- Tail-recursive helper for prefix sum on `[0, n)`. -/
@[expose] def sumRangeAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sumRangeAux f n (acc + f n)

/-- Prefix sum of a `ℕ → ℕ` function on `[0, n)`. -/
@[expose] def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ := sumRangeAux f n 0

private lemma sumRangeAux_eq (n acc : ℕ) (f : ℕ → ℕ) :
    sumRangeAux f n acc = acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp [sumRangeAux]
  | succ k ih =>
    rw [sumRangeAux, ih, Finset.sum_range_succ]
    omega

private lemma sumRange_eq (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  simpa [sumRange] using sumRangeAux_eq n 0 f

/-- Count of `x : Fin n` satisfying `a ≤ x ≤ b`. -/
@[expose] def rangeIccCount (n a b : ℕ) : ℕ := min n (b + 1) - min n a

private lemma rangeIccCount_eq_card (n a b : ℕ) :
    rangeIccCount n a b = (Finset.univ.filter fun x : Fin n ↦ a ≤ x.1 ∧ x.1 ≤ b).card := by
  have hmap : (Finset.univ.filter fun x : Fin n ↦ a ≤ x.1 ∧ x.1 ≤ b).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (min n a) (min n (b + 1)) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨hay, hyb⟩, rfl⟩; omega
    · intro ⟨h1, h2⟩
      simp only [lt_min_iff, min_le_iff] at h1 h2
      refine ⟨⟨x, h2.1⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only <;> omega
  rw [← Finset.card_map (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ), hmap, Nat.card_Ico,
    rangeIccCount]

/-- Count of `x : Fin n` in `[a₁, b₁] ∪ [a₂, b₂]`. -/
@[expose] def unionIccCount (n a₁ b₁ a₂ b₂ : ℕ) : ℕ :=
  rangeIccCount n a₁ b₁ + rangeIccCount n a₂ b₂ - rangeIccCount n (max a₁ a₂) (min b₁ b₂)

private lemma unionIccCount_eq_card (n a₁ b₁ a₂ b₂ : ℕ) :
    unionIccCount n a₁ b₁ a₂ b₂ =
      (Finset.univ.filter fun x : Fin n ↦ (a₁ ≤ x.1 ∧ x.1 ≤ b₁) ∨ (a₂ ≤ x.1 ∧ x.1 ≤ b₂)).card := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ a₁ ≤ x.1 ∧ x.1 ≤ b₁
  let S₂ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ a₂ ≤ x.1 ∧ x.1 ≤ b₂
  have hu : (Finset.univ.filter fun x : Fin n ↦ (a₁ ≤ x.1 ∧ x.1 ≤ b₁) ∨ (a₂ ≤ x.1 ∧ x.1 ≤ b₂)) =
      S₁ ∪ S₂ := by ext x; simp [S₁, S₂]
  have hi : S₁ ∩ S₂ = Finset.univ.filter fun x : Fin n ↦ max a₁ a₂ ≤ x.1 ∧ x.1 ≤ min b₁ b₂ := by
    ext x; simp [S₁, S₂, le_min_iff, max_le_iff]; omega
  rw [hu, Finset.card_union, hi, ← rangeIccCount_eq_card n a₁ b₁, ← rangeIccCount_eq_card n a₂ b₂,
    ← rangeIccCount_eq_card n (max a₁ a₂) (min b₁ b₂), unionIccCount]

/-- Fast `O(m n)` evaluator for `unkCount n b m`. -/
@[expose] def unkCountFast (n b m : ℕ) : ℕ :=
  sumRange m fun i ↦
    let ki := (2 * b + 1) * i
    sumRange n fun r ↦
      if (r - ki) + (ki - r) ≤ 2 * b then 0
      else unionIccCount n (r - b) (r + b) (ki - b) (ki + b)

/-- Fast `O(m² n)` evaluator for `eqCount n b m`. -/
@[expose] def eqCountFast (n b m : ℕ) : ℕ :=
  sumRange m fun i ↦
    let ki := (2 * b + 1) * i
    sumRange m fun j ↦
      if i < j then
        let kj := (2 * b + 1) * j
        sumRange n fun p ↦
          if (p - ki) + (ki - p) ≤ 2 * b ∨ (p - kj) + (kj - p) ≤ 2 * b then 0
          else
            let lo := p + 2 * b + 1
            rangeIccCount n lo n -
              unionIccCount n (max lo (ki - 2 * b)) (ki + 2 * b)
                (max lo (kj - 2 * b)) (kj + 2 * b)
      else 0

theorem unkCountFast_eq (n b m : ℕ) : unkCountFast n b m = unkCount n b m := by
  classical
  let q : Fin m × Fin n × Fin n → Prop := fun v ↦
    v.2.1 ∉ intervalSet n (sliceIndex b v.1) (2 * b) ∧
      (v.2.1, v.2.2) ∈ unknownSliceSupport n b (sliceIndex b v.1)
  have hcard : unkCount n b m = ∑ i : Fin m, ∑ r : Fin n,
      (Finset.univ.filter fun c : Fin n ↦ q (i, r, c)).card := by
    rw [unkCount_def, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
  rw [hcard, unkCountFast, sumRange_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hri : natDist r.1 (sliceIndex b i.1) ≤ 2 * b
  · have hri' : (r.1 - (2 * b + 1) * i.1) + ((2 * b + 1) * i.1 - r.1) ≤ 2 * b := by
      rw [sliceIndex_def, natDist_def] at hri; omega
    have hq0 : (Finset.univ.filter fun c : Fin n ↦ q (i, r, c)) = ∅ := by
      ext c; simp [q, mem_intervalSet_iff, hri]
    simp [hq0, hri']
  · have hri' : ¬ ((r.1 - (2 * b + 1) * i.1) + ((2 * b + 1) * i.1 - r.1) ≤ 2 * b) := by
      rw [sliceIndex_def, natDist_def] at hri; omega
    simp only [hri', ↓reduceIte]
    rw [unionIccCount_eq_card]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, mem_intervalSet_iff,
      mem_unknownSliceSupport_iff, natDist_def, sliceIndex_def]
    rw [natDist_def, sliceIndex_def] at hri
    omega

theorem eqCountFast_eq (n b m : ℕ) : eqCountFast n b m = eqCount n b m := by
  classical
  let q : Fin m × Fin m × Fin n × Fin n → Prop := fun e ↦
    e.1 < e.2.1 ∧ e.2.2.1 < e.2.2.2 ∧
      (e.2.2.1, e.2.2.2) ∉ quadSuppSet n b (sliceIndex b e.1) (sliceIndex b e.2.1)
  have hcard : eqCount n b m = ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin n,
      (Finset.univ.filter fun q' : Fin n ↦ q (i, j, p, q')).card := by
    rw [eqCount_def, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
  rw [hcard, eqCountFast, sumRange_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    simp only [hij', ↓reduceIte, sumRange_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : natDist p.1 (sliceIndex b i.1) ≤ 2 * b ∨ natDist p.1 (sliceIndex b j.1) ≤ 2 * b
    · have hp' : (p.1 - (2 * b + 1) * i.1) + ((2 * b + 1) * i.1 - p.1) ≤ 2 * b ∨
          (p.1 - (2 * b + 1) * j.1) + ((2 * b + 1) * j.1 - p.1) ≤ 2 * b := by
        rw [sliceIndex_def, sliceIndex_def, natDist_def, natDist_def] at hp; omega
      have h0 : (Finset.univ.filter fun q' : Fin n ↦ q (i, j, p, q')) = ∅ := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, q, mem_quadSuppSet_iff]
        intro ⟨_, _, hnot⟩; exact hnot (by rcases hp with h | h <;> tauto)
      simp [hp', h0]
    · have hp' : ¬ ((p.1 - (2 * b + 1) * i.1) + ((2 * b + 1) * i.1 - p.1) ≤ 2 * b ∨
          (p.1 - (2 * b + 1) * j.1) + ((2 * b + 1) * j.1 - p.1) ≤ 2 * b) := by
        rw [sliceIndex_def, sliceIndex_def, natDist_def, natDist_def] at hp; omega
      simp only [hp', ↓reduceIte]
      let lo := p.1 + 2 * b + 1
      let A : Finset (Fin n) := Finset.univ.filter fun q' : Fin n ↦ lo ≤ q'.1 ∧ q'.1 ≤ n
      let B : Finset (Fin n) := Finset.univ.filter fun q' : Fin n ↦
        (max lo ((2 * b + 1) * i.1 - 2 * b) ≤ q'.1 ∧ q'.1 ≤ (2 * b + 1) * i.1 + 2 * b) ∨
        (max lo ((2 * b + 1) * j.1 - 2 * b) ≤ q'.1 ∧ q'.1 ≤ (2 * b + 1) * j.1 + 2 * b)
      have hBA : B ⊆ A := fun q' hq' ↦ by
        simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
        rcases hq' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨(le_max_left _ _).trans h1, q'.2.le⟩
      have hsdiff : A \ B = Finset.univ.filter fun q' : Fin n ↦ q (i, j, p, q') := by
        ext q'
        simp only [Finset.mem_sdiff, A, B, Finset.mem_filter, Finset.mem_univ, true_and, q, hij,
          mem_quadSuppSet_iff, natDist_def, sliceIndex_def, lo]
        rw [natDist_def, natDist_def, sliceIndex_def, sliceIndex_def] at hp
        push Not at hp ⊢
        omega
      rw [← hsdiff, Finset.card_sdiff_of_subset hBA, ← rangeIccCount_eq_card,
        ← unionIccCount_eq_card]
  · have h0 : ∑ p : Fin n, (Finset.univ.filter fun q' : Fin n ↦ q (i, j, p, q')).card = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hf : (Finset.univ.filter fun q' : Fin n ↦ q (i, j, p, q')) = ∅ := by
          ext q'; simp [q, hij]
        simp [hf]
    have hij' : ¬ i.1 < j.1 := fun h ↦ hij (Fin.lt_def.mpr h)
    simp [hij', h0]

/-- Table 1 (`draft.tex:288`): at `m = 7`, every `(b, n)` entry has disjoint slice centers
`sliceIndex b i < n` and satisfies `unkCount n b 7 ≤ eqCount n b 7`. -/
theorem table1_admissible :
    ∀ p ∈ ([(1, 19), (3, 43), (5, 68), (7, 94), (10, 134)] : List (ℕ × ℕ)),
      (∀ i : Fin 7, sliceIndex p.1 i.1 < p.2) ∧ unkCount p.2 p.1 7 ≤ eqCount p.2 p.1 7 := by
  intro p hp
  simp only [← unkCountFast_eq, ← eqCountFast_eq, sliceIndex_def]
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨fun i ↦ by fin_cases i <;> decide, by decide +kernel⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fun i ↦ by fin_cases i <;> decide, by decide +kernel⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨fun i ↦ by fin_cases i <;> decide, by decide +kernel⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨fun i ↦ by fin_cases i <;> decide, by decide +kernel⟩
        · rcases List.mem_singleton.mp hp with rfl
          exact ⟨fun i ↦ by fin_cases i <;> decide, by decide +kernel⟩

/-- Minimality of Table 1 (`draft.tex:288`): for `n - 1`, either the slice-disjointness bound
`(2b+1)(m-1)+1 ≤ n` fails (`b = 1, 3`) or `eqCount < unkCount` (`b = 5, 7, 10`). -/
theorem table1_minimal :
    (∀ b ∈ ([1, 3] : List ℕ), ¬ (∀ i : Fin 7, sliceIndex b i.1 < (2 * b + 1) * 6)) ∧
    (∀ p ∈ ([(5, 68), (7, 94), (10, 134)] : List (ℕ × ℕ)),
      eqCount (p.2 - 1) p.1 7 < unkCount (p.2 - 1) p.1 7) := by
  refine ⟨fun b hb h ↦ ?_, fun p hp ↦ ?_⟩
  · have h6 := h 6
    simp only [sliceIndex_def] at h6
    rcases List.mem_cons.mp hb with rfl | hb
    · revert h6; decide
    · rcases List.mem_singleton.mp hb with rfl; revert h6; decide
  · simp only [← unkCountFast_eq, ← eqCountFast_eq]
    rcases List.mem_cons.mp hp with rfl | hp
    · decide +kernel
    · rcases List.mem_cons.mp hp with rfl | hp
      · decide +kernel
      · rcases List.mem_singleton.mp hp with rfl; decide +kernel

/-- Exact Step 1 counts for `(n=6, b=0, m=5)` (`50 ≤ 60`) and `(n=7, b=0, m=7)` (`84 ≤ 210`). -/
theorem step1_counts_b0_examples :
    (unkCount 6 0 5 = 50 ∧ eqCount 6 0 5 = 60) ∧
    (unkCount 7 0 7 = 84 ∧ eqCount 7 0 7 = 210) := by
  simp only [← unkCountFast_eq, ← eqCountFast_eq]
  decide

end FastCounts

/-! ### 2. Case-2 Disproofs of `\ref{lemma:count}` Part 2 and Appendix Off-By-One Formulas -/

section DisproofAndErrata

/-- At `b = 1`, the radicand `1419*b² - 2704*b + 921` in `\eqref{eq:cond_lemma_converse}` and
`\eqref{eq:main_bounds}` (`draft.tex:266, 429`) is `-364 < 0`. -/
theorem lemma_count_part2_radicand_neg_at_one :
    (1419 : ℝ) * (1 : ℝ) ^ 2 - 2704 * 1 + 921 = -364 ∧
      (1419 : ℝ) * (1 : ℝ) ^ 2 - 2704 * 1 + 921 < 0 := by
  constructor <;> norm_num

/-- At `b = 0`, the right-hand side of `\eqref{eq:cond_lemma_converse}` (`draft.tex:429`) equals
`7`. -/
theorem lemma_count_part2_bound_at_zero :
    max (12 * (0 : ℝ) + 7)
      ((93 * 0 + Real.sqrt (1419 * 0 ^ 2 - 2704 * 0 + 921) - 69) / 10) = 7 := by
  have hsqrt : Real.sqrt 921 < 69 :=
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 69) |>.mpr (by norm_num)
  rw [show (1419 : ℝ) * 0 ^ 2 - 2704 * 0 + 921 = 921 by norm_num,
    show 12 * (0 : ℝ) + 7 = 7 by norm_num]
  have hneg : (93 * (0 : ℝ) + Real.sqrt 921 - 69) / 10 < 7 := by linarith
  exact max_eq_left hneg.le

private def varList50 : List (ℕ × ℕ × ℕ) :=
  [ (0,1,0), (0,1,1), (0,2,0), (0,2,2), (0,3,0), (0,3,3), (0,4,0), (0,4,4), (0,5,0), (0,5,5),
    (1,0,0), (1,0,1), (1,2,1), (1,2,2), (1,3,1), (1,3,3), (1,4,1), (1,4,4), (1,5,1), (1,5,5),
    (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,3,2), (2,3,3), (2,4,2), (2,4,4), (2,5,2), (2,5,5),
    (3,0,0), (3,0,3), (3,1,1), (3,1,3), (3,2,2), (3,2,3), (3,4,3), (3,4,4), (3,5,3), (3,5,5),
    (4,0,0), (4,0,4), (4,1,1), (4,1,4), (4,2,2), (4,2,4), (4,3,3), (4,3,4), (4,5,4), (4,5,5) ]

private def eqList50 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (0,2,1,3), (0,2,1,4), (0,1,2,3), (0,1,2,5), (0,1,3,4), (0,1,3,5), (0,1,4,5), (0,2,3,4),
    (0,2,3,5), (0,2,1,5), (1,2,0,3), (1,2,0,4), (0,3,1,2), (0,1,2,4), (0,2,4,5), (0,3,1,4),
    (0,3,1,5), (1,2,3,4), (0,3,2,4), (1,2,0,5), (1,3,0,2), (1,3,0,4), (0,3,2,5), (0,3,4,5),
    (0,4,1,3), (0,4,1,5), (0,4,2,3), (0,4,2,5), (1,2,4,5), (1,2,3,5), (1,3,0,5), (1,3,2,4),
    (0,4,1,2), (0,4,3,5), (1,3,2,5), (1,3,4,5), (1,4,0,2), (1,4,0,3), (1,4,0,5), (1,4,2,3),
    (1,4,2,5), (1,4,3,5), (2,3,0,1), (2,3,0,4), (2,3,0,5), (2,3,1,4), (2,3,1,5), (2,3,4,5),
    (2,4,0,1), (2,4,0,3) ]

private def invSTList50 : List (List ℕ) :=
  [ [1,7,7,14,13,15,7,0,7,7,9,13,10,5,9,1,4,1,4,15,4,14,8,0,16,
     0,13,10,13,13,7,10,4,8,11,8,13,14,13,7,16,8,3,3,7,9,2,0,5,7],
    [15,8,16,2,10,0,12,1,14,6,9,2,4,14,2,7,2,15,10,12,3,8,3,1,11,
     6,5,2,6,7,6,8,15,3,11,4,5,4,11,13,1,4,5,14,6,3,9,13,9,8],
    [6,0,8,9,1,16,11,0,11,6,16,15,7,9,9,15,1,3,1,15,11,7,15,8,6,
     7,11,16,11,4,13,8,11,4,16,10,12,13,12,7,12,2,5,3,9,8,9,16,13,7],
    [14,11,8,14,4,0,11,6,7,0,5,14,12,12,11,13,5,0,13,0,5,1,14,1,5,
     12,8,0,10,16,14,15,5,5,13,14,8,3,13,1,16,1,10,14,7,1,14,11,0,13],
    [14,6,0,2,15,9,9,11,7,10,5,11,15,16,8,1,6,10,10,8,13,9,5,1,11,
     5,9,13,10,0,3,3,7,3,4,15,16,15,10,6,12,6,11,15,13,0,7,13,10,5],
    [5,14,16,16,10,3,10,8,12,13,15,16,11,14,5,8,1,13,14,6,11,11,8,1,7,
     4,13,9,12,14,7,0,10,4,10,9,5,5,11,10,10,10,2,5,14,16,10,2,16,2],
    [4,5,10,9,0,4,4,11,4,11,7,11,5,9,16,2,11,6,0,0,13,1,8,4,7,
     14,13,0,10,3,5,15,5,16,0,8,7,1,11,11,2,6,6,13,14,4,5,6,3,6],
    [11,1,12,16,13,6,14,6,12,4,4,12,2,4,12,11,6,3,10,16,13,15,6,8,3,
     7,7,14,8,3,9,11,14,11,9,10,8,13,2,5,4,11,9,6,15,6,6,4,3,12],
    [11,1,10,10,9,5,13,9,15,7,13,7,13,16,1,4,16,13,12,9,9,6,4,16,10,
     5,10,10,9,12,2,16,9,8,4,3,0,8,6,3,7,6,4,6,2,5,9,1,0,16],
    [8,6,15,16,1,12,6,0,4,15,0,6,11,9,12,3,15,14,7,6,6,5,1,4,7,
     2,12,15,11,4,9,14,8,13,14,9,8,4,2,9,4,6,6,1,4,9,16,0,15,16],
    [5,13,7,8,3,11,6,2,6,1,3,8,11,10,1,11,2,7,2,5,16,16,8,2,11,
     5,10,1,10,3,7,16,14,15,16,1,2,2,2,3,9,15,13,11,15,7,11,10,14,10],
    [1,2,10,1,1,6,4,10,1,1,10,0,5,12,14,11,7,13,4,9,9,6,0,1,5,
     0,1,1,11,5,10,14,6,9,4,7,15,5,6,13,1,14,7,7,7,9,4,13,0,10],
    [3,13,4,7,5,10,4,6,4,8,11,5,8,3,3,13,6,1,6,5,15,1,6,0,14,
     15,5,1,5,14,1,10,8,15,14,10,0,6,0,4,9,15,14,8,4,6,12,1,5,1],
    [2,12,10,12,5,3,0,13,4,7,0,2,4,14,1,5,5,12,14,5,7,11,15,13,9,
     13,2,11,0,2,5,4,4,8,9,5,2,2,14,16,3,12,8,1,8,3,14,8,4,3],
    [4,14,11,10,1,11,9,12,2,3,10,14,4,3,9,1,9,7,15,4,9,5,12,10,4,
     7,16,16,15,10,10,10,4,11,4,1,10,10,12,8,0,0,7,16,13,14,13,2,1,3],
    [9,8,7,12,1,11,16,14,12,11,9,16,7,1,11,1,3,8,4,11,0,5,2,0,5,
     8,0,3,15,13,16,15,10,13,16,13,15,1,3,10,12,15,2,0,15,1,1,15,13,12],
    [4,4,14,6,1,1,0,3,4,3,12,4,4,15,8,4,6,8,5,16,10,5,16,9,8,
     5,10,5,12,1,0,13,13,3,11,8,2,3,14,14,8,10,7,0,9,5,3,4,9,2],
    [8,4,3,13,1,2,5,10,6,11,6,4,0,2,1,0,8,3,6,5,13,0,9,14,11,
     5,0,3,8,0,11,1,13,15,13,6,2,7,5,11,2,14,7,3,8,5,3,12,16,9],
    [9,12,16,11,3,6,12,1,3,9,14,12,3,3,3,8,14,0,15,9,3,0,7,10,11,
     0,16,6,12,16,16,16,7,11,10,10,10,8,0,16,12,9,9,9,3,11,14,0,10,4],
    [6,16,4,12,16,13,0,7,3,9,9,9,14,16,8,0,11,3,14,10,9,1,3,15,0,
     12,7,15,14,8,16,4,11,15,4,4,11,14,3,13,14,1,5,7,4,4,8,1,10,1],
    [14,13,2,15,11,16,13,15,13,8,9,5,0,11,4,12,1,11,1,14,10,8,10,0,4,
     9,12,8,12,5,3,6,3,2,8,4,0,4,0,11,12,0,14,0,12,16,3,14,7,2],
    [9,8,8,13,6,11,11,1,0,11,12,10,2,3,16,12,4,15,10,7,3,2,15,2,5,
     6,14,10,11,1,5,7,15,7,16,10,10,13,11,5,2,1,13,5,7,10,8,9,7,2],
    [0,14,1,6,11,10,13,11,5,16,3,2,0,1,8,3,4,10,3,10,16,8,6,2,11,
     5,9,11,13,9,5,10,3,8,11,7,2,1,12,14,2,2,9,5,15,13,12,5,11,4],
    [6,0,4,15,7,16,3,7,0,2,14,16,16,9,6,11,7,15,7,14,5,2,7,7,6,
     6,0,4,13,0,10,8,15,3,16,9,15,11,2,7,14,16,9,14,2,12,11,0,15,12],
    [6,7,1,4,9,0,11,16,11,9,0,6,11,9,8,5,15,14,15,0,6,7,1,8,15,
     5,11,1,11,15,15,7,12,8,10,15,1,2,1,9,4,10,8,13,2,6,9,6,11,10],
    [5,12,14,14,3,1,16,15,16,6,1,14,15,9,16,16,12,8,12,7,5,2,11,6,4,
     4,2,4,2,5,6,4,15,0,10,12,5,4,5,13,15,3,14,12,1,9,11,15,8,4],
    [12,14,10,0,8,16,9,5,9,9,7,1,15,11,0,14,3,11,3,2,16,13,16,4,10,
     5,12,3,12,12,10,9,1,5,14,0,11,14,11,10,6,3,11,3,4,14,6,12,9,7],
    [1,7,5,0,7,5,10,14,10,9,13,10,10,12,13,5,15,3,15,10,5,14,10,8,8,
     9,14,6,14,16,3,5,9,7,0,12,3,13,3,1,12,7,15,7,16,15,10,11,8,2],
    [3,16,8,12,16,16,10,2,7,16,16,0,5,12,1,14,6,2,9,8,14,1,15,8,6,
     7,3,5,6,4,13,12,9,0,11,16,14,16,3,13,4,13,3,7,1,14,8,12,9,10],
    [13,13,5,11,13,10,2,10,1,13,15,10,0,5,7,15,3,16,5,5,9,7,14,15,5,
     12,11,16,3,11,14,8,7,2,13,3,2,0,16,9,2,16,8,11,14,9,15,15,11,14],
    [0,4,12,6,14,0,14,14,8,8,12,4,4,15,5,3,6,8,0,7,7,1,9,10,11,
     2,11,1,14,2,14,6,0,13,3,14,12,1,11,5,11,13,13,6,0,11,3,7,1,9],
    [3,16,7,11,0,10,15,1,11,16,8,15,12,4,16,3,15,8,6,16,5,2,3,13,9,
     10,11,4,13,12,0,10,15,10,12,3,13,16,1,10,1,14,14,0,8,15,6,12,3,11],
    [8,2,16,0,10,8,7,12,7,0,8,12,16,7,6,5,16,12,16,5,8,7,9,11,3,
     11,14,4,14,11,2,6,5,14,4,16,12,10,12,5,8,16,7,6,3,6,6,3,11,7],
    [14,4,1,14,3,14,16,7,16,15,5,2,7,11,1,9,9,6,9,5,1,6,13,8,15,
     7,13,14,13,15,11,15,12,4,14,6,3,10,3,2,1,7,7,2,15,10,12,16,7,3],
    [8,5,13,10,5,16,7,2,11,2,8,1,10,16,4,2,14,9,6,14,15,10,13,16,12,
     12,6,0,4,13,3,16,0,2,15,9,16,7,11,15,6,5,13,16,6,1,9,3,5,12],
    [8,14,11,12,9,4,12,11,1,15,12,6,2,1,3,1,11,7,16,14,16,5,9,12,15,
     6,15,10,12,13,7,9,16,4,6,16,13,0,14,15,0,5,10,4,2,13,3,2,14,13],
    [5,10,10,1,1,16,16,3,16,10,9,2,3,12,2,6,2,4,2,1,0,8,15,6,6,
     8,2,11,2,14,8,3,1,8,9,7,0,7,0,0,15,7,7,6,11,4,16,0,5,1],
    [15,16,9,0,4,4,13,3,13,5,16,14,8,16,2,0,7,12,7,16,4,2,10,4,16,
     14,0,3,0,16,10,7,6,15,11,11,12,13,12,11,6,16,2,12,11,9,5,8,7,4],
    [14,2,13,3,11,9,4,13,4,12,8,6,5,15,10,11,1,15,1,13,5,9,9,10,12,
     14,9,8,9,10,0,6,3,14,7,12,1,5,1,6,9,1,7,3,14,15,2,13,12,4],
    [6,12,11,0,7,16,10,2,10,14,2,9,15,15,16,3,2,0,2,7,16,3,13,11,16,
     5,5,4,5,14,2,13,13,13,6,3,0,5,0,10,8,12,7,5,3,7,4,7,0,4],
    [7,1,8,0,10,16,7,11,7,16,0,2,15,3,2,2,5,16,5,9,16,16,5,7,15,
     5,9,1,9,8,9,1,11,6,13,11,16,15,16,10,2,16,1,2,4,7,13,16,6,15],
    [3,11,3,0,15,16,2,9,2,8,8,13,15,0,7,6,10,3,10,1,16,15,3,6,2,
     5,10,13,10,15,15,15,2,0,2,13,3,9,3,10,9,0,8,10,0,12,11,1,10,5],
    [12,12,8,10,12,16,10,0,10,15,5,16,10,15,2,12,10,16,10,12,10,0,15,1,7,
     14,1,4,1,8,15,8,12,14,9,10,16,1,16,3,6,4,4,12,10,16,10,10,13,1],
    [11,7,1,6,14,9,15,3,4,10,11,5,8,3,11,8,6,1,12,4,5,16,9,15,11,
     8,14,14,11,11,7,7,11,14,1,15,14,7,15,2,3,2,2,5,12,15,9,5,1,16],
    [13,12,12,5,5,10,3,15,14,9,12,13,12,3,2,6,3,12,14,11,14,6,7,10,6,
     11,10,10,13,11,16,15,10,10,7,5,12,6,11,10,7,13,13,4,15,3,11,5,13,10],
    [1,4,3,15,13,12,10,4,8,16,1,0,12,5,15,9,11,15,3,1,5,2,4,14,0,
     14,3,6,2,1,5,4,2,8,8,14,2,3,13,11,9,5,16,11,1,9,7,11,16,11],
    [13,13,7,13,1,6,8,12,10,12,11,7,6,6,8,1,11,0,2,4,8,5,0,10,8,
     11,7,8,8,6,12,12,9,1,10,8,0,15,6,12,6,1,11,9,8,15,9,2,16,15],
    [16,15,0,5,10,10,16,12,12,0,13,16,4,4,2,14,13,0,1,5,9,1,11,11,14,
     1,4,11,16,5,9,1,16,15,12,0,10,0,13,1,14,9,9,9,4,14,0,7,11,13],
    [13,6,12,2,0,10,10,6,10,13,10,1,0,9,3,13,2,5,2,2,13,8,16,5,7,
     12,6,14,6,0,10,11,8,13,10,2,7,5,7,15,12,8,1,14,9,2,12,11,15,1],
    [13,9,14,7,14,15,4,6,4,12,6,10,11,11,9,3,6,0,6,12,0,1,6,6,4,
     6,4,0,4,5,2,12,15,13,14,3,7,12,7,6,11,9,2,6,2,13,0,7,9,9] ]

private def h9Int (x y : ℕ) : ℤ := if x = y then 2 else -1

private def b9Int (x y : ℕ) : ℤ :=
  h9Int ([3, 0, 1, 2, 5, 4].getD x 0) y

private def cValInt (l k : ℕ) : ℤ :=
  ↑(((l + 1) * (k + 1) + k / 2) % 5)

private def m9Int (sl r' c' : ℕ) : ℤ :=
  let t (k : ℕ) := h9Int r' k * cValInt sl k * b9Int c' k
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5

private def sylv9Int (i j p q iv r c : ℕ) : ℤ :=
  (if iv = i then (if r = p then m9Int j q c else 0) - (if r = q then m9Int j p c else 0) else 0) +
  (if iv = j then (if r = q then m9Int i p c else 0) - (if r = p then m9Int i q c else 0) else 0)

private def dotListMod17Aux : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc % 17
  | _, [], acc => acc % 17
  | a :: as, b :: bs, acc => dotListMod17Aux as bs (acc + a * b)

private lemma dotListMod17Aux_eq (l₁ l₂ : List ℕ) (hlen1 : l₁.length = 50)
    (hlen2 : l₂.length = 50) (acc : ℕ) :
    ((dotListMod17Aux l₁ l₂ acc : ℕ) : ZMod 17) =
      (acc : ZMod 17) + ∑ k : Fin 50, (l₁[k.1] : ZMod 17) * (l₂[k.1] : ZMod 17) := by
  have hgen : ∀ (n : ℕ) (xs ys : List ℕ) (hx : xs.length = n) (hy : ys.length = n) (a : ℕ),
      ((dotListMod17Aux xs ys a : ℕ) : ZMod 17) =
        (a : ZMod 17) + ∑ k : Fin n, (xs[k.1]'(hx ▸ k.2) : ZMod 17) *
          (ys[k.1]'(hy ▸ k.2) : ZMod 17) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hx hy a
      obtain rfl := List.length_eq_zero_iff.mp hx
      obtain rfl := List.length_eq_zero_iff.mp hy
      simp [dotListMod17Aux, ZMod.natCast_mod]
    | succ k ih =>
      intro xs ys hx hy a
      rcases xs with _ | ⟨x, xs'⟩; · simp at hx
      rcases ys with _ | ⟨y, ys'⟩; · simp at hy
      have hx' : xs'.length = k := Nat.succ.inj hx
      have hy' : ys'.length = k := Nat.succ.inj hy
      rw [dotListMod17Aux, ih xs' ys' hx' hy' (a + x * y), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      push_cast
      ring
  exact hgen 50 l₁ l₂ hlen1 hlen2 acc

private def sylv9List50 : List (List ℕ) :=
  eqList50.map fun e ↦
    varList50.map fun v ↦
      (sylv9Int e.1 e.2.1 e.2.2.1 e.2.2.2 v.1 v.2.1 v.2.2).emod 17 |>.toNat

private def checkProdMod17 : Bool :=
  let s := sylv9List50
  s.length == 50 && invSTList50.length == 50 &&
    (List.range 50).all fun i ↦
      let row := s.getD i []
      row.length == 50 &&
      (List.range 50).all fun j ↦
        let col := invSTList50.getD j []
        col.length == 50 && dotListMod17Aux row col 0 == (if i = j then 1 else 0)

private lemma h_checkProdMod17 : checkProdMod17 = true := by decide

private lemma h_varList50_valid :
    varList50.length = 50 ∧ varList50.Nodup ∧
      ∀ v ∈ varList50, v.1 < 5 ∧ v.2.1 < 6 ∧ v.2.2 < 6 ∧
        v.2.1 ≠ v.1 ∧
        (v.2.1 = v.2.2 ∨ v.2.1 = v.1 ∨ v.2.2 = v.1) := by
  decide

private lemma h_eqList50_valid :
    eqList50.length = 50 ∧ eqList50.Nodup ∧
      ∀ e ∈ eqList50, e.1 < e.2.1 ∧ e.2.1 < 5 ∧ e.2.2.1 < e.2.2.2 ∧ e.2.2.2 < 6 ∧
        (e.2.2.1 ≠ e.2.2.2 ∧ e.2.2.1 ≠ e.1 ∧ e.2.2.2 ≠ e.1 ∧
          e.2.2.1 ≠ e.2.1 ∧ e.2.2.2 ≠ e.2.1) := by
  decide

private lemma h_H9_orth :
    (Matrix.of fun i j : Fin 6 ↦ h9Int i.1 j.1)ᵀ *
      (Matrix.of fun i j : Fin 6 ↦ h9Int i.1 j.1) = 9 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma h_perm6_bij : Function.Bijective (![3, 0, 1, 2, 5, 4] : Fin 6 → Fin 6) :=
  (Fintype.bijective_iff_injective_and_card (![3, 0, 1, 2, 5, 4] : Fin 6 → Fin 6)).mpr
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all, rfl⟩

private lemma list_getD_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

/-- At `(b = 0, m = 5, n = 6, r = 6)`, explicit rational orthonormal factors `(A₀, B₀, C₀)` give
an injective Step 1 matrix `sylvesterMatrix 0 M₀`. -/
theorem lemma_count_part2_counterexample_witness :
    ∃ A₀ B₀ C₀ : Matrix (Fin 6) (Fin 6) ℝ, AssumpON A₀ B₀ ∧
      Function.Injective (sylvesterMatrix 0
        (fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
          ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩)).mulVec := by
  let H9 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ h9Int i.1 j.1
  let A₀ : Matrix (Fin 6) (Fin 6) ℝ := (1 / 3 : ℝ) • H9.map Int.cast
  let perm : Fin 6 → Fin 6 := ![3, 0, 1, 2, 5, 4]
  let B₀ : Matrix (Fin 6) (Fin 6) ℝ := A₀.submatrix perm id
  let C₀ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun l k ↦ (cValInt l.1 k.1 : ℝ)
  have hA₀ : A₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hH9 :
        (H9.map Int.cast)ᵀ * (H9.map Int.cast) = (9 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ ↦ (M i j : ℝ)) h_H9_orth
      simpa [H9, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply] using hij
    simp only [A₀, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hH9, smul_smul]
    norm_num
  have hB₀ : B₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := Fintype.sum_bijective perm h_perm6_bij _
      (fun i ↦ A₀ i k₁ * A₀ i k₂) (fun _ ↦ rfl)
    have hA1 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M k₁ k₂)
      (Matrix.isOrthonormalCols_iff.mp hA₀)
    rw [Matrix.mul_apply, Matrix.one_apply] at hA1
    simpa [B₀, Matrix.submatrix_apply, Matrix.transpose_apply, hsum] using hA1
  refine ⟨A₀, B₀, C₀, assumpON_iff.mpr ⟨hA₀, hB₀⟩, ?_⟩
  have he_lt : ∀ k : Fin 50, k.1 < eqList50.length := fun k ↦ by
    rw [h_eqList50_valid.1]; exact k.2
  have hv_lt : ∀ k : Fin 50, k.1 < varList50.length := fun k ↦ by
    rw [h_varList50_valid.1]; exact k.2
  have he_inj : Function.Injective (fun k : Fin 50 ↦
      let e := eqList50[k.1]'(he_lt k)
      let hi : e.1 < 5 := Nat.lt_trans (h_eqList50_valid.2.2 e (List.getElem_mem _)).1
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.1
      let hj : e.2.1 < 5 := (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.1
      let hp : e.2.2.1 < 6 := Nat.lt_trans (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.1
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.1
      let hq : e.2.2.2 < 6 := (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.1
      (⟨((⟨e.1, hi⟩, ⟨e.2.1, hj⟩, ⟨e.2.2.1, hp⟩, ⟨e.2.2.2, hq⟩)),
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).1,
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.1,
        by
          have hs := (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.2
          simp only [mem_quadSuppSet_iff, sliceIndex_def, natDist_def]
          omega⟩ : SylvesterEqIdx 6 0 5)) := by
    intro a b hab
    have hval := congrArg (fun x : SylvesterEqIdx 6 0 5 ↦
      (x.1.1.1, x.1.2.1.1, x.1.2.2.1.1, x.1.2.2.2.1)) hab
    dsimp only at hval
    exact Fin.ext (List.Nodup.getElem_inj_iff h_eqList50_valid.2.1 |>.mp hval)
  let eRow : Fin 50 → SylvesterEqIdx 6 0 5 := fun k ↦
    let e := eqList50[k.1]'(he_lt k)
    ⟨(⟨e.1, Nat.lt_trans (h_eqList50_valid.2.2 e (List.getElem_mem _)).1
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.1⟩,
      ⟨e.2.1, (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.1⟩,
      ⟨e.2.2.1, Nat.lt_trans (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.1
        (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.1⟩,
      ⟨e.2.2.2, (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.1⟩),
      (h_eqList50_valid.2.2 e (List.getElem_mem _)).1,
      (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.1,
      by
        have hs := (h_eqList50_valid.2.2 e (List.getElem_mem _)).2.2.2.2
        simp only [mem_quadSuppSet_iff, sliceIndex_def, natDist_def]
        omega⟩
  let eVarFun : Fin 50 → SylvesterVarIdx 6 0 5 := fun k ↦
    let v := varList50[k.1]'(hv_lt k)
    ⟨(⟨v.1, (h_varList50_valid.2.2 v (List.getElem_mem _)).1⟩,
      ⟨v.2.1, (h_varList50_valid.2.2 v (List.getElem_mem _)).2.1⟩,
      ⟨v.2.2, (h_varList50_valid.2.2 v (List.getElem_mem _)).2.2.1⟩),
      by
        have hs := (h_varList50_valid.2.2 v (List.getElem_mem _)).2.2.2.1
        simp only [mem_intervalSet_iff, sliceIndex_def, natDist_def]
        omega,
      by
        have hs := (h_varList50_valid.2.2 v (List.getElem_mem _)).2.2.2.2
        simp only [mem_unknownSliceSupport_iff, sliceIndex_def, natDist_def]
        rcases hs with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))⟩
  have heVar_inj : Function.Injective eVarFun := by
    intro a b hab
    have hval := congrArg (fun x : SylvesterVarIdx 6 0 5 ↦ (x.1.1.1, x.1.2.1.1, x.1.2.2.1)) hab
    dsimp only [eVarFun] at hval
    exact Fin.ext (List.Nodup.getElem_inj_iff h_varList50_valid.2.1 |>.mp hval)
  have hcard_var : Fintype.card (Fin 50) = Fintype.card (SylvesterVarIdx 6 0 5) := by
    rw [Fintype.card_fin, ← unkCount_def, step1_counts_b0_examples.1.1]
  let eVar : Fin 50 ≃ SylvesterVarIdx 6 0 5 :=
    Equiv.ofBijective eVarFun ((Fintype.bijective_iff_injective_and_card eVarFun).mpr
      ⟨heVar_inj, hcard_var⟩)
  let S_int : Matrix (Fin 50) (Fin 50) ℤ := Matrix.of fun a b ↦
    let e := eqList50[a.1]'(he_lt a)
    let v := varList50[b.1]'(hv_lt b)
    sylv9Int e.1 e.2.1 e.2.2.1 e.2.2.2 v.1 v.2.1 v.2.2
  have hS_zmod_det : (S_int.map (Int.cast : ℤ → ZMod 17)).det ≠ 0 := by
    let invM : Matrix (Fin 50) (Fin 50) (ZMod 17) := Matrix.of fun a b ↦
      ((invSTList50.getD b.1 []).getD a.1 0 : ZMod 17)
    have hcheck := h_checkProdMod17
    simp only [checkProdMod17, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hcheck
    rcases hcheck with ⟨⟨hs_len, hinv_len⟩, hrows⟩
    have hprod1 : S_int.map (Int.cast : ℤ → ZMod 17) * invM = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      obtain ⟨hrow_len, hrow_ok⟩ := hrows a.1 a.2
      have hab_ok := hrow_ok b.1 b.2
      have hcol_len := hab_ok.1
      have hdot := hab_ok.2
      have hs_lt : a.1 < sylv9List50.length := by rw [hs_len]; exact a.2
      have hinv_lt : b.1 < invSTList50.length := by rw [hinv_len]; exact b.2
      have hrow_eq : sylv9List50.getD a.1 [] = sylv9List50[a.1]'hs_lt :=
        list_getD_eq sylv9List50 hs_lt []
      have hcol_eq : invSTList50.getD b.1 [] = invSTList50[b.1]'hinv_lt :=
        list_getD_eq invSTList50 hinv_lt []
      have hcast := congrArg (Nat.cast : ℕ → ZMod 17) hdot
      rw [hrow_eq, hcol_eq] at hcast
      have hlen1 : (sylv9List50[a.1]'hs_lt).length = 50 := by rwa [← hrow_eq]
      have hlen2 : (invSTList50[b.1]'hinv_lt).length = 50 := by rwa [← hcol_eq]
      rw [dotListMod17Aux_eq _ _ hlen1 hlen2 0, Nat.cast_zero, zero_add] at hcast
      have hsum_eq : (∑ k : Fin 50,
          (S_int.map (Int.cast : ℤ → ZMod 17) a k) * invM k b) =
          ∑ k : Fin 50, ((sylv9List50[a.1]'hs_lt)[k.1] : ZMod 17) *
            ((invSTList50[b.1]'hinv_lt)[k.1] : ZMod 17) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcol_lt : k.1 < (invSTList50[b.1]'hinv_lt).length := by rw [hlen2]; exact k.2
        have hright : invM k b = ((invSTList50[b.1]'hinv_lt)[k.1] : ZMod 17) := by
          simp only [invM, Matrix.of_apply, hcol_eq, list_getD_eq _ hcol_lt 0]
        have hleft : (S_int.map (Int.cast : ℤ → ZMod 17) a k) =
            ((sylv9List50[a.1]'hs_lt)[k.1] : ZMod 17) := by
          simp only [Matrix.map_apply, sylv9List50, List.getElem_map, S_int, Matrix.of_apply]
          let e := eqList50[a.1]'(he_lt a)
          let v := varList50[k.1]'(hv_lt k)
          let x : ℤ := sylv9Int e.1 e.2.1 e.2.2.1 e.2.2.2 v.1 v.2.1 v.2.2
          have he17 : (x : ZMod 17) = (((x.emod 17).toNat : ℕ) : ZMod 17) := by
            have hnn : 0 ≤ x.emod 17 := Int.emod_nonneg _ (by decide)
            have h17 : (17 : ZMod 17) = 0 := by decide
            have hmod : (x : ZMod 17) = ((x.emod 17 : ℤ) : ZMod 17) := by
              have hdef : x.emod 17 = x % 17 := rfl
              rw [hdef, Int.emod_def]; push_cast; simp [h17]
            rw [hmod]
            conv_lhs => rw [← Int.toNat_of_nonneg hnn]
            rw [Int.cast_natCast]
          exact he17
        rw [hleft, hright]
      rw [hsum_eq, hcast]
      by_cases hab : a = b
      · subst hab; simp
      · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        simp [hab, hab']
    intro h0
    have h1 := congrArg Matrix.det hprod1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact absurd h1 (by decide)
  have hS_int_det : S_int.det ≠ 0 := by
    intro h0
    apply hS_zmod_det
    have hd := RingHom.map_det (Int.castRingHom (ZMod 17)) S_int
    simpa [RingHom.mapMatrix_apply, h0] using hd.symm
  have hM9 : ∀ (i : Fin 5) (p q : Fin 6),
      cpSliceMatrix A₀ B₀ C₀ ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩ p q =
        (1 / 9 : ℝ) * (m9Int i.1 p.1 q.1 : ℝ) := by
    intro i p q
    simp only [cpSliceMatrix_apply, A₀, B₀, C₀, H9, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.submatrix_apply, id_eq, Matrix.of_apply, m9Int]
    have hb_eq : ∀ (c : Fin 6) (k : ℕ), h9Int (perm c).1 k = b9Int c.1 k := by
      intro c k; fin_cases c <;> rfl
    have hsi : sliceIndex 0 i.1 = i.1 := by simp [sliceIndex_def]
    have hv : (0 : Fin 6).1 = 0 ∧ (1 : Fin 6).1 = 1 ∧ (2 : Fin 6).1 = 2 ∧
        (3 : Fin 6).1 = 3 ∧ (4 : Fin 6).1 = 4 ∧ (5 : Fin 6).1 = 5 := by decide
    rw [Fin.sum_univ_six]
    simp only [hsi, hv, hb_eq]
    push_cast
    ring
  have hsub_eq : ((sylvesterMatrix 0 fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
        ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩).submatrix eRow eVar) =
      (1 / 9 : ℝ) • S_int.map (Int.cast : ℤ → ℝ) := by
    ext a b
    simp only [Matrix.submatrix_apply, sylvesterMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, S_int, Matrix.of_apply, sylv9Int]
    simp only [hM9, Fin.ext_iff]
    have he1 : (eRow a).1.1.1 = (eqList50[a.1]'(he_lt a)).1 := rfl
    have he2 : (eRow a).1.2.1.1 = (eqList50[a.1]'(he_lt a)).2.1 := rfl
    have he3 : (eRow a).1.2.2.1.1 = (eqList50[a.1]'(he_lt a)).2.2.1 := rfl
    have he4 : (eRow a).1.2.2.2.1 = (eqList50[a.1]'(he_lt a)).2.2.2 := rfl
    have hv1 : (eVar b).1.1.1 = (varList50[b.1]'(hv_lt b)).1 := rfl
    have hv2 : (eVar b).1.2.1.1 = (varList50[b.1]'(hv_lt b)).2.1 := rfl
    have hv3 : (eVar b).1.2.2.1 = (varList50[b.1]'(hv_lt b)).2.2 := rfl
    simp only [he1, he2, he3, he4, hv1, hv2, hv3]
    push_cast
    simp only [mul_add, mul_ite, mul_zero, mul_sub]
  have hdet_ne : ((sylvesterMatrix 0 fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
        ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩).submatrix eRow eVar).det ≠ 0 := by
    have hd := RingHom.map_det (Int.castRingHom ℝ) S_int
    simp only [RingHom.mapMatrix_apply] at hd
    rw [hsub_eq, Matrix.det_smul, Fintype.card_fin]
    change (1 / 9 : ℝ) ^ 50 * (S_int.map (Int.castRingHom ℝ)).det ≠ 0
    rw [← hd]
    exact mul_ne_zero (pow_ne_zero 50 (by norm_num)) (Int.cast_ne_zero.mpr hS_int_det)
  intro x y hxy
  have hsub_inj : Function.Injective ((sylvesterMatrix 0 fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
        ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩).submatrix eRow eVar).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet_ne))
  have hcomp : ((sylvesterMatrix 0 fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
        ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩).submatrix eRow eVar) *ᵥ (x ∘ eVar) =
      ((sylvesterMatrix 0 fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀
        ⟨sliceIndex 0 i.1, by simp [sliceIndex_def]; omega⟩).submatrix eRow eVar) *ᵥ
        (y ∘ eVar) := by
    ext a
    have ha := congrFun hxy (eRow a)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ← eVar.sum_comp] using ha
  have hxy_comp := hsub_inj hcomp
  ext v
  simpa using congrFun hxy_comp (eVar.symm v)

private def flipCol0CB {n r : ℕ} (fA fB : Bool) (C : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  let s : ℝ := (if fA then -1 else 1) * (if fB then -1 else 1)
  Matrix.of fun l k ↦ if k.1 = 0 then s * C l k else C l k

private lemma cpSliceMatrix_flipCol0B {n r : ℕ} (fA fB : Bool)
    (A B C : Matrix (Fin n) (Fin r) ℝ) (l : Fin n) :
    cpSliceMatrix (if fA then colFlip0 A else A) (if fB then colFlip0 B else B)
      (flipCol0CB fA fB C) l = cpSliceMatrix A B C l := by
  ext a b'
  simp only [cpSliceMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 = 0 <;> by_cases hA : fA <;> by_cases hB : fB <;>
    simp [colFlip0_apply, flipCol0CB, hk, hA, hB]

private noncomputable def cpSlicePolyB {n r : ℕ} (l p q : Fin n) :
    MvPolynomial (FactorVar n r) ℝ :=
  ∑ k : Fin r, varA p k * varC l k * varB q k

private lemma evalFactorPoly_cpSlicePolyB {n r : ℕ} (l p q : Fin n) (x : FactorTriple n r) :
    evalFactorPoly (cpSlicePolyB l p q) x = cpSliceMatrix x.1 x.2.1 x.2.2 l p q := by
  simp only [cpSlicePolyB, evalFactorPoly_sum, evalFactorPoly_mul, evalFactorPoly_varA,
    evalFactorPoly_varC, evalFactorPoly_varB, cpSliceMatrix_apply]

private noncomputable def sylvesterPolyMatB {n r b m : ℕ}
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) :
    Matrix (SylvesterEqIdx n b m) (SylvesterVarIdx n b m) (MvPolynomial (FactorVar n r) ℝ) :=
  Matrix.of fun e v ↦
    let i := e.1.1; let j := e.1.2.1; let p := e.1.2.2.1; let q := e.1.2.2.2
    let iv := v.1.1; let rv := v.1.2.1; let c := v.1.2.2
    let kj : Fin n := ⟨sliceIndex b j.1, hi_lt j⟩
    let ki : Fin n := ⟨sliceIndex b i.1, hi_lt i⟩
    (if iv = i then (if rv = p then cpSlicePolyB kj q c else 0) -
      (if rv = q then cpSlicePolyB kj p c else 0) else 0) +
    (if iv = j then (if rv = q then cpSlicePolyB ki p c else 0) -
      (if rv = p then cpSlicePolyB ki q c else 0) else 0)

private lemma sylvesterPolyMatB_map_eval {n r b m : ℕ}
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) (x : FactorTriple n r) :
    (sylvesterPolyMatB hi_lt).map (fun q ↦ evalFactorPoly q x) =
      sylvesterMatrix b (fun i ↦ cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩) := by
  ext e v
  simp only [Matrix.map_apply, sylvesterPolyMatB, Matrix.of_apply, sylvesterMatrix_apply]
  rw [evalFactorPoly_def, map_add]
  simp only [apply_ite (MvPolynomial.eval _), map_sub, map_zero, ← evalFactorPoly_def,
    evalFactorPoly_cpSlicePolyB]

/-- **Case-2 Refutation of Lemma `\ref{lemma:count}` Part 2 (`draft.tex:426-434`)**:
at `(b = 0, m = 5, n = 6, r = 6)`, all standing hypotheses (`5 ≤ m`, `sliceIndex 0 i < 6`,
`n ≤ max(12*0+7, ...)`, `¬ (r ≤ 4*0+1)`) hold, yet `sylvesterMatrix 0` generically has trivial
kernel on `StiefelFactorSet 6 6`. -/
theorem lemma_count_part2_counterexample_generic :
    let hi_lt : ∀ i : Fin 5, sliceIndex 0 i.1 < 6 := fun i ↦ by simp [sliceIndex_def]; omega
    (6 : ℝ) ≤ max (12 * (0 : ℝ) + 7)
      ((93 * 0 + Real.sqrt (1419 * 0 ^ 2 - 2704 * 0 + 921) - 69) / 10) ∧
    ¬ (6 ≤ 4 * 0 + 1) ∧
    IsGenericOnStiefel 6 6 fun x ↦
      Function.Injective
        (sylvesterMatrix 0 fun i : Fin 5 ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex 0 i.1, hi_lt i⟩).mulVec := by
  classical
  refine ⟨by rw [lemma_count_part2_bound_at_zero]; norm_num, by omega, ?_⟩
  let hi_lt : ∀ i : Fin 5, sliceIndex 0 i.1 < 6 := fun i ↦ by simp [sliceIndex_def]; omega
  obtain ⟨A₀, B₀, C₀, hON₀, hinj₀⟩ := lemma_count_part2_counterexample_witness
  obtain ⟨e, he_inj, he_det⟩ := (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mp hinj₀
  let eV := Fintype.equivFin (SylvesterVarIdx 6 0 5)
  let detPoly : MvPolynomial (FactorVar 6 6) ℝ :=
    (Matrix.reindex eV eV ((sylvesterPolyMatB hi_lt).submatrix e id)).det
  have hP_eval : ∀ x : FactorTriple 6 6,
      evalFactorPoly detPoly x =
        ((sylvesterMatrix 0 fun i : Fin 5 ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex 0 i.1, hi_lt i⟩).submatrix e id).det := by
    intro x
    dsimp only [detPoly]
    rw [← evalFactorPoly_matrix_det]
    have hmap : (Matrix.reindex eV eV ((sylvesterPolyMatB hi_lt).submatrix e id)).map
          (fun q ↦ evalFactorPoly q x) =
        Matrix.reindex eV eV ((sylvesterMatrix 0 fun i : Fin 5 ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex 0 i.1, hi_lt i⟩).submatrix e id) := by
      ext a b'
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
      exact congrArg (fun M : Matrix (SylvesterEqIdx 6 0 5) (SylvesterVarIdx 6 0 5) ℝ ↦
        M (e (eV.symm a)) (eV.symm b')) (sylvesterPolyMatB_map_eval hi_lt x)
    rw [hmap, Matrix.det_reindex_self]
  have hflip : ∀ fA fB : Bool, ∃ C₁ : Matrix (Fin 6) (Fin 6) ℝ,
      evalFactorPoly detPoly
        (if fA then colFlip0 A₀ else A₀, if fB then colFlip0 B₀ else B₀, C₁) ≠ 0 := by
    intro fA fB
    refine ⟨flipCol0CB fA fB C₀, ?_⟩
    rw [hP_eval]
    have hM_eq : (fun i : Fin 5 ↦ cpSliceMatrix (if fA then colFlip0 A₀ else A₀)
          (if fB then colFlip0 B₀ else B₀) (flipCol0CB fA fB C₀) ⟨sliceIndex 0 i.1, hi_lt i⟩) =
        fun i : Fin 5 ↦ cpSliceMatrix A₀ B₀ C₀ ⟨sliceIndex 0 i.1, hi_lt i⟩ := by
      funext i; exact cpSliceMatrix_flipCol0B fA fB A₀ B₀ C₀ _
    rwa [hM_eq]
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip le_rfl hON₀ hflip).mono fun x _ hx ↦ ?_
  rw [hP_eval] at hx
  exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨e, he_inj, hx⟩

/-- Appendix off-by-one erratum (`draft.tex:654`): at `b = 0, n = 6, m = 5`, the true count `n₁`
of outer-row unknown entries on slice `0` is `10`, whereas `(n - 2*(b+1))*(3*b+2) - b*(b+1)/2`
evaluates to `8`. -/
theorem erratum_appendix_n1_off_by_one :
    Fintype.card {v : SylvesterVarIdx 6 0 5 // v.1.1 = 0} = 10 ∧
      (6 - 2 * (0 + 1)) * (3 * 0 + 2) - 0 * (0 + 1) / 2 = 8 := by
  have eqv : {v : SylvesterVarIdx 6 0 5 // v.1.1 = 0} ≃
      {p : Fin 6 × Fin 6 // p.1.1 ≠ 0 ∧ (p.1.1 = p.2.1 ∨ p.2.1 = 0)} :=
    { toFun := fun v ↦ ⟨(v.1.1.2.1, v.1.1.2.2), by
        rcases v with ⟨⟨⟨i, r, c⟩, hv1, hv2⟩, hi⟩
        dsimp only at hi hv1 hv2 ⊢
        subst hi
        simp only [mem_intervalSet_iff, sliceIndex_def, natDist_def, Fin.val_zero,
          mul_zero] at hv1
        simp only [mem_unknownSliceSupport_iff, sliceIndex_def, natDist_def, Fin.val_zero,
          mul_zero] at hv2
        omega⟩
      invFun := fun p ↦ ⟨⟨(0, p.1.1, p.1.2), by
        rcases p with ⟨⟨r, c⟩, hp1, hp2⟩
        dsimp only at hp1 hp2 ⊢
        simp only [mem_intervalSet_iff, sliceIndex_def, natDist_def, Fin.val_zero, mul_zero]
        omega, by
        rcases p with ⟨⟨r, c⟩, hp1, hp2⟩
        dsimp only at hp1 hp2 ⊢
        simp only [mem_unknownSliceSupport_iff, sliceIndex_def, natDist_def, Fin.val_zero, mul_zero]
        omega⟩, rfl⟩
      left_inv := fun v ↦ by
        ext1; ext1
        rcases v with ⟨⟨⟨i, r, c⟩, _, _⟩, hi⟩
        dsimp at hi ⊢
        subst hi
        rfl
      right_inv := fun p ↦ rfl }
  refine ⟨?_, by decide⟩
  rw [Fintype.card_congr eqv]
  decide

/-- Appendix off-by-one erratum (`draft.tex:684`): at `b = 0, n = 6, m = 5`, pair `(0, 1)` has
`6` independent scalar equations (`4 * 3 / 2`), whereas `(n_hat - 2b)(n_hat - 2b + 1)/2` at
`n_hat = 4` evaluates to `10`. -/
theorem erratum_appendix_eq_count_off_by_one :
    Fintype.card {e : SylvesterEqIdx 6 0 5 // e.1.1 = 0 ∧ e.1.2.1 = 1} = 6 ∧
      (4 - 2 * 0) * (4 - 2 * 0 + 1) / 2 = 10 := by
  have eqv : {e : SylvesterEqIdx 6 0 5 // e.1.1 = 0 ∧ e.1.2.1 = 1} ≃
      {pq : Fin 6 × Fin 6 // pq.1.1 < pq.2.1 ∧ 2 ≤ pq.1.1 ∧ 2 ≤ pq.2.1} :=
    { toFun := fun e ↦ ⟨(e.1.1.2.2.1, e.1.1.2.2.2), by
        rcases e with ⟨⟨⟨i, j, p, q⟩, hij, hpq, hsupp⟩, hi, hj⟩
        dsimp only at hi hj hpq hsupp ⊢
        subst hi; subst hj
        rw [Fin.lt_def] at hpq
        simp only [mem_quadSuppSet_iff, sliceIndex_def, natDist_def, Fin.val_zero, Fin.val_one,
          mul_zero, mul_one] at hsupp
        omega⟩
      invFun := fun pq ↦ ⟨⟨(0, 1, pq.1.1, pq.1.2), (by decide : (0 : Fin 5) < 1),
        Fin.lt_def.mpr pq.2.1, by
        rcases pq with ⟨⟨p, q⟩, hpq, h2a, h2b⟩
        dsimp only at hpq h2a h2b ⊢
        simp only [mem_quadSuppSet_iff, sliceIndex_def, natDist_def, Fin.val_zero, Fin.val_one,
          mul_zero, mul_one]
        omega⟩, rfl, rfl⟩
      left_inv := fun e ↦ by
        ext1; ext1
        rcases e with ⟨⟨⟨i, j, p, q⟩, _, _, _⟩, hi, hj⟩
        dsimp at hi hj ⊢
        subst hi; subst hj
        rfl
      right_inv := fun pq ↦ rfl }
  refine ⟨?_, by decide⟩
  rw [Fintype.card_congr eqv]
  decide

end DisproofAndErrata

/-! ### 3. Sharp Repaired `\ref{lemma:count}` Part 2 -/

section RepairedPart2

private lemma exists_ne_zero_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (L : V →ₗ[ℝ] W) (h : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hnot : ¬ Function.Injective L := fun hinj ↦
    Nat.not_lt.mpr (LinearMap.finrank_le_finrank_of_injective hinj) h
  have hne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ hnot (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

/-- Repaired `\ref{lemma:count}` Part 2 (underdetermined counts): whenever
`eqCount n b m < unkCount n b m`, every Step 1 operator `sylvesterMatrix b M` has a nontrivial
kernel. -/
theorem sylvesterMatrix_not_injective_of_eqCount_lt_unkCount {n b m : ℕ}
    (h : eqCount n b m < unkCount n b m) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : SylvesterVarIdx n b m → ℝ, v ≠ 0 ∧ sylvesterMatrix b M *ᵥ v = 0 := by
  have hfin : Module.finrank ℝ (SylvesterEqIdx n b m → ℝ) <
      Module.finrank ℝ (SylvesterVarIdx n b m → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card, eqCount_def, unkCount_def] using h
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_of_finrank_lt (sylvesterMatrix b M).mulVecLin hfin
  exact ⟨v, hv_ne, by simpa using hv_ker⟩

/-- Repaired `\ref{lemma:count}` Part 2 (low-rank bound `r ≤ 4 * b + 1`): for `m ≥ 5`,
slice bounds `sliceIndex b i < n`, and `r ≤ 4 * b + 1`, the Step 1 operator on
`M i = cpSliceMatrix A B C k_i` always has a nontrivial kernel for EVERY `(A, B, C)`. -/
theorem sylvesterMatrix_not_injective_of_rank_le {n r b m : ℕ} (hm : 5 ≤ m)
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) (hr : r ≤ 4 * b + 1)
    (A B C : Matrix (Fin n) (Fin r) ℝ) :
    ∃ v : SylvesterVarIdx n b m → ℝ, v ≠ 0 ∧
      sylvesterMatrix b
        (fun i : Fin m ↦ cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩) *ᵥ v = 0 := by
  have h8n : 8 * b + 5 ≤ n := by
    have h4 := hi_lt ⟨4, by omega⟩
    dsimp only at h4
    rw [sliceIndex_def] at h4
    omega
  let q₀ : Fin n := ⟨4 * b + 2, by omega⟩
  let s1 : Fin m := ⟨1, by omega⟩
  have hq₀_out : q₀ ∉ intervalSet n (sliceIndex b s1.1) (2 * b) := by
    rw [mem_intervalSet_iff, sliceIndex_def, natDist_def]
    dsimp only [q₀, s1]
    omega
  let I1 := intervalSet n q₀.1 b
  let I2 := intervalSet n (sliceIndex b s1.1) b
  let S : Finset (Fin n) := I1 ∪ I2
  have hI1_card : I1.card = 2 * b + 1 := by
    have hsub : Finset.image Fin.val I1 = Finset.Icc (3 * b + 2) (5 * b + 2) := by
      ext x
      simp only [I1, Finset.mem_image, mem_intervalSet_iff, natDist_def, Finset.mem_Icc, q₀]
      constructor
      · rintro ⟨y, hy, rfl⟩; omega
      · intro hx; refine ⟨⟨x, by omega⟩, ?_, rfl⟩; dsimp only; omega
    rw [← Finset.card_image_of_injective I1 Fin.val_injective, hsub, Nat.card_Icc]
    omega
  have hI2_card : I2.card = 2 * b + 1 := by
    have hsub : Finset.image Fin.val I2 = Finset.Icc (b + 1) (3 * b + 1) := by
      ext x
      simp only [I2, Finset.mem_image, mem_intervalSet_iff, sliceIndex_def, natDist_def,
        Finset.mem_Icc, s1]
      constructor
      · rintro ⟨y, hy, rfl⟩; omega
      · intro hx; refine ⟨⟨x, by omega⟩, ?_, rfl⟩; dsimp only; omega
    rw [← Finset.card_image_of_injective I2 Fin.val_injective, hsub, Nat.card_Icc]
    omega
  have hdisj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    rw [mem_intervalSet_iff, natDist_def] at hc1 hc2
    simp only [sliceIndex_def, q₀, s1] at hc1 hc2
    omega
  have hS_card : S.card = 4 * b + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hI1_card, hI2_card]; omega
  let L : (↥S → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    (Matrix.of fun (k : Fin r) (c : ↥S) ↦ B c.1 k).mulVecLin
  have hfin : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (↥S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe, hS_card]
    omega
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_ne_zero_of_finrank_lt L hfin
  let X : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i ↦
    Matrix.of fun r' c' ↦
      if i = s1 ∧ r' = q₀ then (if hc : c' ∈ S then w ⟨c', hc⟩ else 0) else 0
  have hX_mem : ∀ i : Fin m, X i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i.1) := by
    intro i
    rw [mem_unknownOuterRowsSubmodule_iff, mem_unknownMatSubmodule_iff]
    refine ⟨fun r' c' hnot ↦ ?_, fun r' hr' c' ↦ ?_⟩
    · simp only [X, Matrix.of_apply]
      split_ifs with h1 hc
      · exfalso; apply hnot
        rw [h1.1, h1.2, mem_unknownSliceSupport_iff]
        rcases Finset.mem_union.mp hc with hc1 | hc2
        · rw [mem_intervalSet_iff, natDist_comm] at hc1; exact Or.inl hc1
        · rw [mem_intervalSet_iff] at hc2; exact Or.inr (Or.inr hc2)
      · rfl
      · rfl
    · by_cases h1 : i = s1 ∧ r' = q₀
      · exfalso; exact hq₀_out (h1.1 ▸ h1.2 ▸ hr')
      · simp [X, h1]
  let v := matricesToVarVec b X
  refine ⟨v, fun hv0 ↦ hw_ne (funext fun c ↦ ?_), ?_⟩
  · have hmem : (q₀, c.1) ∈ unknownSliceSupport n b (sliceIndex b s1.1) := by
      rw [mem_unknownSliceSupport_iff]
      rcases Finset.mem_union.mp c.2 with hc1 | hc2
      · rw [mem_intervalSet_iff, natDist_comm] at hc1; exact Or.inl hc1
      · rw [mem_intervalSet_iff] at hc2; exact Or.inr (Or.inr hc2)
    have h0 := congrFun hv0 ⟨(s1, q₀, c.1), hq₀_out, hmem⟩
    simpa [v, matricesToVarVec_apply, X, c.2] using h0
  · ext e
    rw [sylvesterMatrix_mulVec_apply, Pi.zero_apply, varVecToMatrices_matricesToVarVec hX_mem]
    have hker_sum : ∀ k : Fin r, (∑ c' : Fin n,
        (if hc : c' ∈ S then w ⟨c', hc⟩ else 0) * B c' k) = 0 := fun k ↦ by
      have hk := congrFun hw_ker k
      simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at hk
      let f : Fin n → ℝ := fun c' ↦ if hc : c' ∈ S then B c' k * w ⟨c', hc⟩ else 0
      have h1 : (∑ c' : Fin n, (if hc : c' ∈ S then w ⟨c', hc⟩ else 0) * B c' k) =
          ∑ c' ∈ S, f c' := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun c' hc ↦ ?_
          simp only [f, hc, ↓reduceDIte, mul_comm]
        · intro c' _ hc'; simp [hc']
      rw [h1, Finset.sum_subtype S (fun _ ↦ Iff.rfl) f]
      calc (∑ x : ↥S, f x.1)
          = ∑ x : ↥S, B x.1 k * w x := Finset.sum_congr rfl fun x _ ↦ by simp [f, x.2]
        _ = 0 := hk
    have hX_mul : ∀ (u v' : Fin m) (a₁ a₂ : Fin n),
        (X u * (cpSliceMatrix A B C ⟨sliceIndex b v'.1, hi_lt v'⟩)ᵀ) a₁ a₂ = 0 :=
      fun u v' a₁ a₂ ↦ by
        rw [Matrix.mul_apply]
        by_cases hu : u = s1 ∧ a₁ = q₀
        · have hzero : (∑ c' : Fin n, X u a₁ c' *
              (cpSliceMatrix A B C ⟨sliceIndex b v'.1, hi_lt v'⟩)ᵀ c' a₂) =
              ∑ k : Fin r, (A a₂ k * C ⟨sliceIndex b v'.1, hi_lt v'⟩ k) *
                (∑ c' : Fin n, (if hc : c' ∈ S then w ⟨c', hc⟩ else 0) * B c' k) := by
            simp only [X, Matrix.of_apply, hu.1, hu.2, and_self, ↓reduceIte, Matrix.transpose_apply,
              cpSliceMatrix_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hzero]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hker_sum k, mul_zero]
        · exact Finset.sum_eq_zero fun c' _ ↦ by simp [X, hu]
    have hM_mul : ∀ (u v' : Fin m) (a₁ a₂ : Fin n),
        (cpSliceMatrix A B C ⟨sliceIndex b u.1, hi_lt u⟩ * (X v')ᵀ) a₁ a₂ = 0 :=
      fun u v' a₁ a₂ ↦ by
        rw [Matrix.mul_apply]
        by_cases hu : v' = s1 ∧ a₂ = q₀
        · have hzero : (∑ c' : Fin n, cpSliceMatrix A B C ⟨sliceIndex b u.1, hi_lt u⟩ a₁ c' *
              (X v')ᵀ c' a₂) =
              ∑ k : Fin r, (A a₁ k * C ⟨sliceIndex b u.1, hi_lt u⟩ k) *
                (∑ c' : Fin n, (if hc : c' ∈ S then w ⟨c', hc⟩ else 0) * B c' k) := by
            simp only [Matrix.transpose_apply, X, Matrix.of_apply, hu.1, hu.2, and_self, ↓reduceIte,
              cpSliceMatrix_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hzero]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hker_sum k, mul_zero]
        · exact Finset.sum_eq_zero fun c' _ ↦ by simp [X, hu]
    rw [sylvesterPair_def, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply,
      hX_mul e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2,
      hM_mul e.1.2.1 e.1.1 e.1.2.2.1 e.1.2.2.2,
      hM_mul e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2,
      hX_mul e.1.2.1 e.1.1 e.1.2.2.1 e.1.2.2.2]
    ring

/-- Corrupted-slice version of `sylvesterMatrix_not_injective_of_rank_le`: for `r ≤ 4 * b + 1`,
the Step 1 operator on `M i = cpSliceMatrix A B C k_i + X i` (`X i ∈ unknownMatSubmodule`)
always has a nontrivial kernel. -/
theorem sylvesterMatrix_not_injective_of_rank_le_corrupted {n r b m : ℕ} (hm : 5 ≤ m)
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) (hr : r ≤ 4 * b + 1)
    (A B C : Matrix (Fin n) (Fin r) ℝ)
    {X M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i : Fin m, X i ∈ unknownMatSubmodule n b (sliceIndex b i))
    (hM : ∀ i : Fin m, M i = cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩ + X i) :
    ∃ v : SylvesterVarIdx n b m → ℝ, v ≠ 0 ∧ sylvesterMatrix b M *ᵥ v = 0 := by
  rw [sylvesterMatrix_add_unknownMatSubmodule hX hM]
  exact sylvesterMatrix_not_injective_of_rank_le hm hi_lt hr A B C

end RepairedPart2

end Papers.arxiv_2102_09661
