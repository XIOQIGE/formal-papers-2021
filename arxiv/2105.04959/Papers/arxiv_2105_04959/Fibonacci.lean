module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Michel Dekking, "Sumsets and fixed
   points of substitutions", arXiv:2105.04959 (v1), https://arxiv.org/abs/2105.04959, DOI:
   https://doi.org/10.1090/bproc/132. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciBeatty
public import Papers.arxiv_2105_04959.GeneralProduct

/-!
# Sumsets of the Infinite Fibonacci Word

This module formalizes the sumset determination `A + A = {n : ℕ | 1 ≤ n} \ {1, 3}` for the lower
golden-ratio Beatty sequence `A = {⌊m φ⌋₊ | m > 0}` from Section 3 (``) of
F. Michel Dekking, *Sumsets and fixed points of substitutions* (`arXiv:2105.04959v1`).

We bridge the canonical binary Fibonacci morphism `WordMorphism.fibonacci` (`0 ↦ 01`, `1 ↦ 0`)
to `List.fibonacciWord` and identify the golden-ratio Beatty sets `fibBeattyA` and `fibBeattyB`
with the 1-based letter-position fibers of `WordMorphism.fibonacci.fixedPoint`. After computing
the finite 2D Fibonacci iterates and initial antidiagonal words `d_2` through `d_6`, we analyze
the first five columns of the product array via the 3-step substitution
`WordMorphism.fibonacci.pow 3`: since `List.fibonacciWord` avoids adjacent `true` letters,
consecutive vertical blocks can only appear as `φ^3(a)` on `φ^3(a)`, `φ^3(a)` on `φ^3(b)`, or
`φ^3(b)` on `φ^3(a)`. Every antidiagonal `d_n` for `n ≥ 6` meets `symA = (false, false)` in one
of the leftmost columns `{0, 2, 3}`, proving `fibBeattyA + fibBeattyA = {n : ℕ | 1 ≤ n} \ {1, 3}`
together with the remark that every element of `fibBeattyA + fibBeattyA` has a summand in
`{1, 3, 4}`.

## Main declarations

- **Substitution-word bridge**: `Papers.arxiv_2105_04959.fibonacci_expand_eq`,
  `Papers.arxiv_2105_04959.fibonacci_iterWord_eq`,
  `Papers.arxiv_2105_04959.fibonacci_fixedPoint_eq`.
- **Golden-ratio Beatty sets**: `Papers.arxiv_2105_04959.fibBeattyA`,
  `Papers.arxiv_2105_04959.fibBeattyB`, `Papers.arxiv_2105_04959.fibBeattyA_def`,
  `Papers.arxiv_2105_04959.fibBeattyB_def`, `Papers.arxiv_2105_04959.fibBeattyA_eq_fiberPos₁`,
  `Papers.arxiv_2105_04959.fibBeattyB_eq_fiberPos₁`,
  `Papers.arxiv_2105_04959.one_three_four_subset_fibBeattyA`.
- **Finite 2D Fibonacci iterates and initial diagonals**:
  `Papers.arxiv_2105_04959.directProdIter_fib_symA_two`,
  `Papers.arxiv_2105_04959.directProdIter_fib_symA_three`,
  `Papers.arxiv_2105_04959.directProdIter_fib_symA_four`,
  `Papers.arxiv_2105_04959.directProdIter_fib_symB_two`,
  `Papers.arxiv_2105_04959.directProdIter_fib_symB_three`,
  `Papers.arxiv_2105_04959.diagWord₁_fibonacci_four`,
  `Papers.arxiv_2105_04959.diagWord₁_fibonacci_five`,
  `Papers.arxiv_2105_04959.diagWord₁_fibonacci_six`,
  `Papers.arxiv_2105_04959.fibonacci_initial_diags`.
- **Left-border 3-step block decomposition and sumset theorem**:
  `Papers.arxiv_2105_04959.fibonacci_leftBorder_block`,
  `Papers.arxiv_2105_04959.fibonacci_no_adj_true_blocks`,
  `Papers.arxiv_2105_04959.fibonacci_leftBorder_symA_of_ge_six`,
  `Papers.arxiv_2105_04959.symA_mem_diagWord₁_fibonacci_of_ge_six`,
  `Papers.arxiv_2105_04959.th_fib_sumset`, `Papers.arxiv_2105_04959.fib_sumset_remark`,
  `Papers.arxiv_2105_04959.fibBeattyA_add_self_eq_one_three_four_add`, and explicit
  membership/exclusion witnesses `Papers.arxiv_2105_04959.one_notMem_fibBeattyA_add`,
  `Papers.arxiv_2105_04959.three_notMem_fibBeattyA_add`,
  `Papers.arxiv_2105_04959.two_mem_fibBeattyA_add`,
  `Papers.arxiv_2105_04959.four_mem_fibBeattyA_add`,
  `Papers.arxiv_2105_04959.five_mem_fibBeattyA_add`,
  `Papers.arxiv_2105_04959.six_mem_fibBeattyA_add`.

## Source correspondence

Corresponds to `Sumsets-fixed-points.tex`, Section 3
(``, lines 193–337):
- Line 196 (`x_F`, fixed point of `0 ↦ 01, 1 ↦ 0`) — `fibonacci_expand_eq`,
  `fibonacci_iterWord_eq`, `fibonacci_fixedPoint_eq`.
- Lines 223–266 (2D iterates `\varphi^2(a)`, `\varphi^3(a)`, `\varphi^4(a)`, `\varphi^2(b)`,
  `\varphi^3(b)`) — `directProdIter_fib_symA_two`, `directProdIter_fib_symA_three`,
  `directProdIter_fib_symA_four`, `directProdIter_fib_symB_two`, `directProdIter_fib_symB_three`.
- Lines 270–273, Eq. `` (`d_2`–`d_6`) — `diagWord₁_fibonacci_four`,
  `diagWord₁_fibonacci_five`, `diagWord₁_fibonacci_six`, `fibonacci_initial_diags`
  (reusing `diagWord₁_fibonacci_two` and `diagWord₁_fibonacci_three`).
- Lines 277–331 (Kawsumarng's `A + A` theorem via left-border `\varphi^3` block decomposition) —
  `fibBeattyA`, `fibBeattyB`, `fibBeattyA_eq_fiberPos₁`, `fibBeattyB_eq_fiberPos₁`,
  `fibonacci_leftBorder_block`, `fibonacci_no_adj_true_blocks`,
  `fibonacci_leftBorder_symA_of_ge_six`, `symA_mem_diagWord₁_fibonacci_of_ge_six`,
  `th_fib_sumset`, and boundary witnesses (`1, 3 ∉`, `2, 4, 5, 6 ∈`).
- Line 333 (Remark on choosing `a ∈ {1, 3, 4}`) — `one_three_four_subset_fibBeattyA`,
  `fib_sumset_remark`, `fibBeattyA_add_self_eq_one_three_four_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_04959

open PaperLib

section FibonacciWordBridge

/-- Expanding a binary word under `WordMorphism.fibonacci` coincides with
`List.fibonacciSubst`. -/
theorem fibonacci_expand_eq (u : List Bool) :
    WordMorphism.fibonacci.expand u = List.fibonacciSubst u :=
  WordMorphism.expand_fibonacci u

/-- The `n`-th iterate `WordMorphism.fibonacci.iterWord false n` coincides with
`List.fibonacciWordIter n`. -/
theorem fibonacci_iterWord_eq (n : ℕ) :
    WordMorphism.fibonacci.iterWord false n = List.fibonacciWordIter n :=
  WordMorphism.iterWord_fibonacci n

/-- The infinite fixed point of `WordMorphism.fibonacci` at `false` coincides with
`List.fibonacciWord`. -/
theorem fibonacci_fixedPoint_eq :
    WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci =
      List.fibonacciWord :=
  WordMorphism.fixedPoint_fibonacci

end FibonacciWordBridge

section BeattySets

open scoped Pointwise

/-- The canonical lower golden-ratio Beatty set `{⌊m φ⌋₊ | m > 0}`. -/
noncomputable def fibBeattyA : Set ℕ := Beatty.natSeq Real.goldenRatio '' Set.Ioi 0

/-- The canonical upper golden-ratio Beatty set `{⌊m φ^2⌋₊ | m > 0}`. -/
noncomputable def fibBeattyB : Set ℕ := Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0

/-- Definitional unfolding of `fibBeattyA`. -/
lemma fibBeattyA_def : fibBeattyA = Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by rfl

/-- Definitional unfolding of `fibBeattyB`. -/
lemma fibBeattyB_def : fibBeattyB = Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by rfl

/-- The lower golden-ratio Beatty set `fibBeattyA` equals the 1-based fiber of `false` positions
in `WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci`. -/
theorem fibBeattyA_eq_fiberPos₁ :
    fibBeattyA =
      List.fiberPos₁ (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        false := by
  have hφ : 1 ≤ Real.goldenRatio :=
    (Beatty.fraenkelAlpha_one ▸ Beatty.one_lt_fraenkelAlpha 1).le
  rw [fibBeattyA_def, WordMorphism.fixedPoint_fibonacci]
  ext n
  simp only [Set.mem_image, Set.mem_Ioi, List.mem_fiberPos₁]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hn : 1 ≤ Beatty.natSeq Real.goldenRatio m := Beatty.natSeq_pos hφ hm
    refine ⟨hn, ?_⟩
    rw [List.fibonacciWord_eq_false_iff_exists_beatty, Nat.sub_add_cancel hn]
    exact ⟨m, hm, rfl⟩
  · rintro ⟨hn, hfib⟩
    rw [List.fibonacciWord_eq_false_iff_exists_beatty, Nat.sub_add_cancel hn] at hfib
    obtain ⟨m, hm, heq⟩ := hfib
    exact ⟨m, hm, heq.symm⟩

/-- The upper golden-ratio Beatty set `fibBeattyB` equals the 1-based fiber of `true` positions
in `WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci`. -/
theorem fibBeattyB_eq_fiberPos₁ :
    fibBeattyB =
      List.fiberPos₁ (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        true := by
  have hφ2 : 1 ≤ Real.goldenRatio ^ 2 :=
    (Beatty.fraenkelBeta_one ▸ Beatty.one_lt_fraenkelBeta 1).le
  rw [fibBeattyB_def, WordMorphism.fixedPoint_fibonacci]
  ext n
  simp only [Set.mem_image, Set.mem_Ioi, List.mem_fiberPos₁]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hn : 1 ≤ Beatty.natSeq (Real.goldenRatio ^ 2) m := Beatty.natSeq_pos hφ2 hm
    refine ⟨hn, ?_⟩
    rw [List.fibonacciWord_eq_true_iff_exists_beattySq, Nat.sub_add_cancel hn]
    exact ⟨m, hm, rfl⟩
  · rintro ⟨hn, hfib⟩
    rw [List.fibonacciWord_eq_true_iff_exists_beattySq, Nat.sub_add_cancel hn] at hfib
    obtain ⟨m, hm, heq⟩ := hfib
    exact ⟨m, hm, heq.symm⟩

/-- The initial positions `1`, `3`, and `4` belong to `fibBeattyA`. -/
theorem one_three_four_subset_fibBeattyA : ({1, 3, 4} : Set ℕ) ⊆ fibBeattyA := by
  intro a ha
  rw [fibBeattyA_eq_fiberPos₁]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact (List.succ_mem_fiberPos₁ _ _ 0).mpr
      (WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci)
  · exact (List.succ_mem_fiberPos₁ _ _ 2).mpr
      (by rw [WordMorphism.fixedPoint_fibonacci, List.fibonacciWord_two])
  · exact (List.succ_mem_fiberPos₁ _ _ 3).mpr
      (by rw [WordMorphism.fixedPoint_fibonacci, List.fibonacciWord_three])

end BeattySets

section FiniteIteratesAndDiagonals

/-- Explicit `3 × 3` grid for the 2nd direct-product Fibonacci iterate `φ^2(a)`. -/
theorem directProdIter_fib_symA_two :
    directProdIter WordMorphism.fibonacci WordMorphism.fibonacci symA.1 symA.2 2 =
      [[symA, symB, symA],
       [symC, symD, symC],
       [symA, symB, symA]] := by
  decide

/-- Explicit `5 × 5` grid for the 3rd direct-product Fibonacci iterate `φ^3(a)`. -/
theorem directProdIter_fib_symA_three :
    directProdIter WordMorphism.fibonacci WordMorphism.fibonacci symA.1 symA.2 3 =
      [[symA, symB, symA, symA, symB],
       [symC, symD, symC, symC, symD],
       [symA, symB, symA, symA, symB],
       [symA, symB, symA, symA, symB],
       [symC, symD, symC, symC, symD]] := by
  decide

/-- Explicit `8 × 8` grid for the 4th direct-product Fibonacci iterate `φ^4(a)`. -/
theorem directProdIter_fib_symA_four :
    directProdIter WordMorphism.fibonacci WordMorphism.fibonacci symA.1 symA.2 4 =
      [[symA, symB, symA, symA, symB, symA, symB, symA],
       [symC, symD, symC, symC, symD, symC, symD, symC],
       [symA, symB, symA, symA, symB, symA, symB, symA],
       [symA, symB, symA, symA, symB, symA, symB, symA],
       [symC, symD, symC, symC, symD, symC, symD, symC],
       [symA, symB, symA, symA, symB, symA, symB, symA],
       [symC, symD, symC, symC, symD, symC, symD, symC],
       [symA, symB, symA, symA, symB, symA, symB, symA]] := by
  decide

/-- Explicit `3 × 2` grid for the 2nd direct-product Fibonacci iterate `φ^2(b)`. -/
theorem directProdIter_fib_symB_two :
    directProdIter WordMorphism.fibonacci WordMorphism.fibonacci symB.1 symB.2 2 =
      [[symA, symB],
       [symC, symD],
       [symA, symB]] := by
  decide

/-- Explicit `5 × 3` grid for the 3rd direct-product Fibonacci iterate `φ^3(b)`. -/
theorem directProdIter_fib_symB_three :
    directProdIter WordMorphism.fibonacci WordMorphism.fibonacci symB.1 symB.2 3 =
      [[symA, symB, symA],
       [symC, symD, symC],
       [symA, symB, symA],
       [symA, symB, symA],
       [symC, symD, symC]] := by
  decide

/-- Concrete 1-based diagonal word `d_4 = [symA, symD, symA]` for the Fibonacci fixed point. -/
theorem diagWord₁_fibonacci_four :
    List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) 4 =
      [symA, symD, symA] := by
  rw [diagWord₁_eq_directProdIter_diag WordMorphism.isProlongable_fibonacci (k := 3) (by decide)]
  decide

/-- Concrete 1-based diagonal word `d_5 = [symA, symC, symB, symA]` for the Fibonacci fixed
point. -/
theorem diagWord₁_fibonacci_five :
    List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) 5 =
      [symA, symC, symB, symA] := by
  rw [diagWord₁_eq_directProdIter_diag WordMorphism.isProlongable_fibonacci (k := 3) (by decide)]
  decide

/-- Concrete 1-based diagonal word `d_6 = [symB, symC, symA, symB, symC]` for the Fibonacci
fixed point. -/
theorem diagWord₁_fibonacci_six :
    List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) 6 =
      [symB, symC, symA, symB, symC] := by
  rw [diagWord₁_eq_directProdIter_diag WordMorphism.isProlongable_fibonacci (k := 3) (by decide)]
  decide

/-- Initial 1-based diagonal words `d_2` through `d_6` of the Fibonacci product array. -/
theorem fibonacci_initial_diags :
    let M :=
      prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
    List.diagWord₁ M 2 = [symA] ∧
      List.diagWord₁ M 3 = [symB, symC] ∧
      List.diagWord₁ M 4 = [symA, symD, symA] ∧
      List.diagWord₁ M 5 = [symA, symC, symB, symA] ∧
      List.diagWord₁ M 6 = [symB, symC, symA, symB, symC] :=
  ⟨diagWord₁_fibonacci_two, diagWord₁_fibonacci_three, diagWord₁_fibonacci_four,
    diagWord₁_fibonacci_five, diagWord₁_fibonacci_six⟩

end FiniteIteratesAndDiagonals

section LeftBorderAndSumset

open scoped Pointwise

private lemma fibonacci_iterWord_false_three :
    WordMorphism.fibonacci.iterWord false 3 = [false, true, false, false, true] := by
  decide

private lemma fibonacci_iterWord_true_three :
    WordMorphism.fibonacci.iterWord true 3 = [false, true, false] := by
  decide

private lemma fibonacci_pow_three_expand_succ (m : ℕ) :
    ((WordMorphism.fibonacci.pow 3).expand
        (List.infPrefix
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
          (m + 1))).length =
      ((WordMorphism.fibonacci.pow 3).expand
          (List.infPrefix
            (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) m)).length +
        (WordMorphism.fibonacci.iterWord
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m)
          3).length := by
  rw [List.infPrefix_succ, WordMorphism.expand_append, WordMorphism.expand_singleton,
    ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append]

/-- Left-border 3-step block decomposition: across the first five columns `i < 5`, the `m`-th
vertical block of the Fibonacci product array equals
`directProdIter WordMorphism.fibonacci WordMorphism.fibonacci false (w m) 3`, which is `φ^3(a)`
(`5 × 5`) when `w m = false` and `φ^3(b)` (`5 × 3`) when `w m = true`. -/
theorem fibonacci_leftBorder_block (m i r : ℕ) (hi : i < 5)
    (hr : r < (WordMorphism.fibonacci.iterWord
      (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3).length) :
    prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
      (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) i
      (((WordMorphism.fibonacci.pow 3).expand
        (List.infPrefix
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) m)).length +
        r) =
      ((directProdIter WordMorphism.fibonacci WordMorphism.fibonacci false
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3)[i]'(
        by rw [length_directProdIter, fibonacci_iterWord_false_three]; exact hi))[r]'(
        by rw [length_getElem_directProdIter]; exact hr) := by
  have h0 :
      ((WordMorphism.fibonacci.pow 3).expand
        (List.infPrefix
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) 0)).length =
        0 := by
    simp only [List.infPrefix_zero, WordMorphism.expand_nil, List.length_nil]
  have hw0 :
      WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci 0 = false :=
    WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci
  have hi' :
      i < (WordMorphism.fibonacci.iterWord
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci 0) 3).length := by
    rw [hw0, fibonacci_iterWord_false_three]
    exact hi
  have hblk := prodArray_fixedPoint_pow_blockOffset WordMorphism.isProlongable_fibonacci
    (by decide : 0 < 3) 0 m i r hi' hr
  rw [h0, Nat.zero_add] at hblk
  rw [hblk, getElem_directProdIter]
  simp only [hw0]

/-- Consecutive 3-step vertical blocks on the left border cannot both start from `true`, leaving
only `(φ^3(a), φ^3(a))`, `(φ^3(b), φ^3(a))`, and `(φ^3(a), φ^3(b))`. -/
theorem fibonacci_no_adj_true_blocks (m : ℕ) :
    ¬ (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m = true ∧
      WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1) = true) := by
  rw [WordMorphism.fixedPoint_fibonacci]
  exact List.fibonacciWord_no_adj_true m

private lemma fibonacci_twoBlock_getElem (m t : ℕ)
    (ht : t < (WordMorphism.fibonacci.iterWord
      (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3 ++
      WordMorphism.fibonacci.iterWord
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1))
        3).length) :
    WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci
      (((WordMorphism.fibonacci.pow 3).expand
        (List.infPrefix
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) m)).length +
        t) =
      (WordMorphism.fibonacci.iterWord
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3 ++
        WordMorphism.fibonacci.iterWord
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1))
          3)[t] := by
  set u₀ := WordMorphism.fibonacci.iterWord
    (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3
  set u₁ := WordMorphism.fibonacci.iterWord
    (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1)) 3
  by_cases hlt : t < u₀.length
  · rw [WordMorphism.IsProlongable.fixedPoint_pow_blockOffset
      WordMorphism.isProlongable_fibonacci (by decide : 0 < 3) m t hlt,
      List.getElem_append_left hlt]
  · have hge : u₀.length ≤ t := Nat.le_of_not_lt hlt
    have hr : t - u₀.length < u₁.length := by
      simp only [List.length_append] at ht
      omega
    have hidx :
        ((WordMorphism.fibonacci.pow 3).expand
            (List.infPrefix
              (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
              m)).length + t =
          ((WordMorphism.fibonacci.pow 3).expand
            (List.infPrefix
              (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
              (m + 1))).length + (t - u₀.length) := by
      rw [fibonacci_pow_three_expand_succ, Nat.add_assoc]
      exact congrArg _ (Nat.add_sub_of_le hge).symm
    rw [hidx,
      WordMorphism.IsProlongable.fixedPoint_pow_blockOffset
        WordMorphism.isProlongable_fibonacci (by decide : 0 < 3) (m + 1) (t - u₀.length) hr,
      List.getElem_append_right hge]

private lemma stacked_block_bool_check :
    ∀ b₀ b₁ : Bool, ∀ r : Fin 5,
      ¬ (b₀ = true ∧ b₁ = true) →
      r.1 < (WordMorphism.fibonacci.iterWord b₁ 3).length →
      ∃ k : Fin 4, (k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 3) ∧
        (WordMorphism.fibonacci.iterWord false 3)[k.1]? = some false ∧
        (WordMorphism.fibonacci.iterWord b₀ 3 ++ WordMorphism.fibonacci.iterWord b₁ 3)[
          (WordMorphism.fibonacci.iterWord b₀ 3).length + r.1 - k.1]? = some false := by
  decide

private lemma fibonacci_leftBorder_symA_of_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    ∃ i : ℕ, i ≤ 3 ∧ i ∈ ({0, 2, 3} : Set ℕ) ∧ i < n - 1 ∧
      prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) i
        (n - 2 - i) = symA := by
  have h5 : 5 ≤ n - 2 := by omega
  obtain ⟨m₀, r, hr, hj⟩ :=
    WordMorphism.IsProlongable.exists_fixedPoint_pow_blockOffset
      WordMorphism.isProlongable_fibonacci (by decide : 0 < 3) (n - 2)
  cases m₀ with
  | zero =>
    have h0 :
        ((WordMorphism.fibonacci.pow 3).expand
          (List.infPrefix
            (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
            0)).length = 0 := by
      simp only [List.infPrefix_zero, WordMorphism.expand_nil, List.length_nil]
    have hlen0 :
        (WordMorphism.fibonacci.iterWord
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci 0) 3).length =
          5 := by
      rw [WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci,
        fibonacci_iterWord_false_three]
      rfl
    omega
  | succ m =>
    have hr5 : r < 5 := by
      cases hwm1 :
          WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1) <;>
        rw [hwm1] at hr <;>
        [rw [fibonacci_iterWord_false_three] at hr;
         rw [fibonacci_iterWord_true_three] at hr] <;>
        simp only [List.length_cons, List.length_nil] at hr <;> omega
    obtain ⟨k, hk_set, hk_col, hk_row⟩ :=
      stacked_block_bool_check
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1))
        ⟨r, hr5⟩ (fibonacci_no_adj_true_blocks m) hr
    have hk_col_len : k.1 < (WordMorphism.fibonacci.iterWord false 3).length := by
      rw [fibonacci_iterWord_false_three]
      simp only [List.length_cons, List.length_nil]
      omega
    have hcol_val :
        WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci k.1 = false := by
      have hget := (WordMorphism.getElem_iterWord_eq_fixedPoint
        WordMorphism.isProlongable_fibonacci 3 hk_col_len).symm
      rw [List.getElem?_eq_getElem hk_col_len, Option.some_inj] at hk_col
      exact hget.trans hk_col
    have hu0_ge3 :
        3 ≤ (WordMorphism.fibonacci.iterWord
          (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m)
          3).length := by
      cases hwm : WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m
      · rw [fibonacci_iterWord_false_three]; decide
      · rw [fibonacci_iterWord_true_three]; decide
    have hrow_len :
        (WordMorphism.fibonacci.iterWord
            (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3).length +
            r - k.1 <
          (WordMorphism.fibonacci.iterWord
              (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m) 3 ++
            WordMorphism.fibonacci.iterWord
              (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (m + 1))
              3).length := by
      rw [List.length_append]
      omega
    have hrow_idx :
        n - 2 - k.1 =
          ((WordMorphism.fibonacci.pow 3).expand
              (List.infPrefix
                (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
                m)).length +
            ((WordMorphism.fibonacci.iterWord
              (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci m)
              3).length + r - k.1) := by
      rw [hj, fibonacci_pow_three_expand_succ]
      omega
    have hrow_val :
        WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (n - 2 - k.1) =
          false := by
      rw [hrow_idx, fibonacci_twoBlock_getElem m _ hrow_len]
      rw [List.getElem?_eq_getElem hrow_len, Option.some_inj] at hk_row
      exact hk_row
    refine ⟨k.1, by omega, ?_, by omega, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hk_set
    · rw [prodArray_apply, hcol_val, hrow_val, symA_def]

/-- For every `n ≥ 6`, the antidiagonal `n` of the Fibonacci product array meets `symA` in one of
the leftmost columns `i ∈ {0, 2, 3}` (so in particular `i ≤ 3`). -/
theorem fibonacci_leftBorder_symA_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ∃ i : ℕ, i ≤ 3 ∧ i ∈ ({0, 2, 3} : Set ℕ) ∧ i < n - 1 ∧
      prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) i
        (n - 2 - i) = symA := by
  by_cases hn6 : n = 6
  · subst hn6
    refine ⟨2, by decide, by simp, by decide, ?_⟩
    rw [prodArray_apply, WordMorphism.fixedPoint_fibonacci, List.fibonacciWord_two, symA_def]
  · exact fibonacci_leftBorder_symA_of_ge_seven (by omega)

/-- For every `n ≥ 6`, the symbol `symA` occurs in the 1-based diagonal word
`List.diagWord₁ (prodArray w w) n` for `w = WordMorphism.fibonacci.fixedPoint`. -/
theorem symA_mem_diagWord₁_fibonacci_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    symA ∈ List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) n := by
  obtain ⟨i, _, _, hi_lt, hsym⟩ := fibonacci_leftBorder_symA_of_ge_six hn
  exact List.mem_diagWord₁.mpr ⟨i, hi_lt, hsym⟩

/-- **Sumset theorem for the golden-ratio Beatty set**:
`fibBeattyA + fibBeattyA = {n : ℕ | 1 ≤ n} \ {1, 3}`. -/
theorem th_fib_sumset : fibBeattyA + fibBeattyA = {n : ℕ | 1 ≤ n} \ {1, 3} := by
  rw [fibBeattyA_eq_fiberPos₁, th_diag WordMorphism.isProlongable_fibonacci]
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn2, hmem⟩
    refine ⟨by omega, ?_⟩
    rintro (rfl | rfl)
    · omega
    · rw [diagWord₁_fibonacci_three] at hmem
      revert hmem
      decide
  · rintro ⟨hn1, hne⟩
    have hcases : n = 2 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    rcases hcases with rfl | rfl | rfl | hn6
    · exact ⟨by decide, by rw [diagWord₁_fibonacci_two]; decide⟩
    · exact ⟨by decide, by rw [diagWord₁_fibonacci_four]; decide⟩
    · exact ⟨by decide, by rw [diagWord₁_fibonacci_five]; decide⟩
    · exact ⟨by omega, symA_mem_diagWord₁_fibonacci_of_ge_six hn6⟩

/-- Exclusion witness: `1 ∉ fibBeattyA + fibBeattyA`. -/
theorem one_notMem_fibBeattyA_add : 1 ∉ fibBeattyA + fibBeattyA := by
  rw [fibBeattyA_eq_fiberPos₁]
  exact List.one_notMem_fiberPos₁_add _ _ false false

/-- Exclusion witness: `3 ∉ fibBeattyA + fibBeattyA`. -/
theorem three_notMem_fibBeattyA_add : 3 ∉ fibBeattyA + fibBeattyA := by
  rw [fibBeattyA_eq_fiberPos₁]
  exact three_notMem_fiberPos₁_add_fibonacci

/-- Membership witness: `2 ∈ fibBeattyA + fibBeattyA`. -/
theorem two_mem_fibBeattyA_add : 2 ∈ fibBeattyA + fibBeattyA := by
  rw [th_fib_sumset]
  simp

/-- Membership witness: `4 ∈ fibBeattyA + fibBeattyA`. -/
theorem four_mem_fibBeattyA_add : 4 ∈ fibBeattyA + fibBeattyA := by
  rw [th_fib_sumset]
  simp

/-- Membership witness: `5 ∈ fibBeattyA + fibBeattyA`. -/
theorem five_mem_fibBeattyA_add : 5 ∈ fibBeattyA + fibBeattyA := by
  rw [th_fib_sumset]
  simp

/-- Membership witness: `6 ∈ fibBeattyA + fibBeattyA`. -/
theorem six_mem_fibBeattyA_add : 6 ∈ fibBeattyA + fibBeattyA := by
  rw [th_fib_sumset]
  simp

private lemma fibonacci_leftBorder_symA_of_mem_add {n : ℕ} (hn : n ∈ fibBeattyA + fibBeattyA) :
    ∃ i : ℕ, i ∈ ({0, 2, 3} : Set ℕ) ∧ i < n - 1 ∧
      prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) i
        (n - 2 - i) = symA := by
  rw [th_fib_sumset, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hn
  have hcases : n = 2 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
  rcases hcases with rfl | rfl | rfl | hn6
  · refine ⟨0, by simp, by decide, ?_⟩
    rw [prodArray_apply, WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci,
      symA_def]
  · refine ⟨0, by simp, by decide, ?_⟩
    rw [prodArray_apply, WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci,
      WordMorphism.fixedPoint_fibonacci, List.fibonacciWord_two, symA_def]
  · refine ⟨0, by simp, by decide, ?_⟩
    rw [prodArray_apply, WordMorphism.fixedPoint_zero WordMorphism.isProlongable_fibonacci,
      WordMorphism.fixedPoint_fibonacci, List.fibonacciWord_three, symA_def]
  · obtain ⟨i, _, hi_set, hi_lt, hsym⟩ := fibonacci_leftBorder_symA_of_ge_six hn6
    exact ⟨i, hi_set, hi_lt, hsym⟩

/-- Every element `n ∈ fibBeattyA + fibBeattyA` decomposes as `a + a'` with `a ∈ {1, 3, 4}` (all
in `fibBeattyA`) and `a' ∈ fibBeattyA`. -/
theorem fib_sumset_remark :
    ∀ n ∈ fibBeattyA + fibBeattyA,
      ∃ a ∈ ({1, 3, 4} : Set ℕ), a ∈ fibBeattyA ∧ ∃ a' ∈ fibBeattyA, a + a' = n := by
  intro n hn
  obtain ⟨i, hi_set, hi_lt, hsym⟩ := fibonacci_leftBorder_symA_of_mem_add hn
  have ha_mem_set : i + 1 ∈ ({1, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_set ⊢
    omega
  have ha_mem : i + 1 ∈ fibBeattyA := one_three_four_subset_fibBeattyA ha_mem_set
  have hrow :
      WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci (n - 2 - i) =
        false := by
    have hsnd := congrArg Prod.snd hsym
    simpa only [prodArray_apply, symA_snd] using hsnd
  have ha'_mem : n - 2 - i + 1 ∈ fibBeattyA := by
    rw [fibBeattyA_eq_fiberPos₁, List.succ_mem_fiberPos₁]
    exact hrow
  have h2 : 2 ≤ n := by omega
  exact ⟨i + 1, ha_mem_set, ha_mem, n - 2 - i + 1, ha'_mem, by omega⟩

/-- Set-sum form of the `{1, 3, 4}` remark: `fibBeattyA + fibBeattyA = {1, 3, 4} + fibBeattyA`. -/
theorem fibBeattyA_add_self_eq_one_three_four_add :
    fibBeattyA + fibBeattyA = ({1, 3, 4} : Set ℕ) + fibBeattyA := by
  apply Set.Subset.antisymm
  · intro n hn
    obtain ⟨a, ha_set, _, a', ha', rfl⟩ := fib_sumset_remark n hn
    exact Set.add_mem_add ha_set ha'
  · exact Set.add_subset_add_right one_three_four_subset_fibBeattyA

end LeftBorderAndSumset

end Papers.arxiv_2105_04959
