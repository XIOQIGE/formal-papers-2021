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

public import PaperLib.Combinatorics.Words.WordSubstitution

/-!
# General Direct Product Substitutions and Diagonal Sumsets

This module formalizes the general two-dimensional direct product substitution framework from
Section 2 (``) of F. Michel Dekking, *Sumsets and fixed points of substitutions*
(`arXiv:2105.04959v1`): coding of the binary product alphabet `Bool × Bool`, two-dimensional
product arrays and direct product grids on `WordMorphism`, two-dimensional block-offset equations,
the Fibonacci direct product example on `WordMorphism.fibonacci`, and the antidiagonal
characterization of sumsets `A + A`, `B + B`, and `A + B` (both 1-based and 0-based).

## Main declarations

- **Coded product alphabet**: `Papers.arxiv_2105_04959.symA`,
  `Papers.arxiv_2105_04959.symB`, `Papers.arxiv_2105_04959.symC`,
  `Papers.arxiv_2105_04959.symD`, component `simp` lemmas, and
  `Papers.arxiv_2105_04959.sym_cases`.
- **Product grids, iterates, and 2D block offsets**: `Papers.arxiv_2105_04959.prodArray`,
  `Papers.arxiv_2105_04959.directProdGrid`, `Papers.arxiv_2105_04959.directProdIter`,
  `Papers.arxiv_2105_04959.prodArray_fixedPoint_eq_directProdIter`,
  `Papers.arxiv_2105_04959.prodArray_fixedPoint_pow_blockOffset`,
  `Papers.arxiv_2105_04959.prodArray_fixedPoint_blockOffset`.
- **Fibonacci direct product example**: `Papers.arxiv_2105_04959.fibProdGrid`,
  `Papers.arxiv_2105_04959.fibProdGrid_symA`, `Papers.arxiv_2105_04959.fibProdGrid_symB`,
  `Papers.arxiv_2105_04959.fibProdGrid_symC`, `Papers.arxiv_2105_04959.fibProdGrid_symD`.
- **Diagonal words and sumset theorems**:
  `Papers.arxiv_2105_04959.symB_mem_diagWord₁_iff_symC_mem`,
  `Papers.arxiv_2105_04959.symB_mem_diagWord₀_iff_symC_mem`,
  `Papers.arxiv_2105_04959.mem_diagWord₁_fixedPoint_add`, `Papers.arxiv_2105_04959.th_diag`,
  `Papers.arxiv_2105_04959.th_diag_remark_BB`, `Papers.arxiv_2105_04959.th_diag_remark_AB`,
  `Papers.arxiv_2105_04959.th_diag_of_isProlongable`,
  `Papers.arxiv_2105_04959.diagWord₁_eq_directProdIter_diag`,
  `Papers.arxiv_2105_04959.diagWord₀_eq_directProdIter_diag`,
  `Papers.arxiv_2105_04959.fiberPos₀_add_self_eq_diagWord₀`,
  `Papers.arxiv_2105_04959.fiberPos₀_true_add_self_eq_diagWord₀`,
  `Papers.arxiv_2105_04959.fiberPos₀_false_add_true_eq_diagWord₀`, and witnesses
  `Papers.arxiv_2105_04959.two_mem_fiberPos₁_add_fibonacci`,
  `Papers.arxiv_2105_04959.three_notMem_fiberPos₁_add_fibonacci`.

## Source correspondence

Corresponds to `Sumsets-fixed-points.tex`, Section 2
(``, lines 137–191):
- Lines 142–149 (`\sigma \times \sigma`) — `directProdGrid`, `directProdIter`, `prodArray`.
- Line 153 Example (Fibonacci `2 × 2`, `2 × 1`, `1 × 2`, `1 × 1`) — `fibProdGrid` on
  `WordMorphism.fibonacci`, `fibProdGrid_symA`..`fibProdGrid_symD`.
- Lines 175–183, Eq. `` — `prodArray_fixedPoint_eq_directProdIter`,
  `mem_diagWord₁_fixedPoint_add`, `diagWord₁_eq_directProdIter_diag`.
- Theorem `` (lines 185–188) — `th_diag`, `th_diag_of_isProlongable`.
- Line 190 Remark (`B + B`, `A + B`) — `th_diag_remark_BB`, `th_diag_remark_AB`,
  `symB_mem_diagWord₁_iff_symC_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_04959

open PaperLib

section Alphabet

/-- Coded symbol `a = (0, 0) = (false, false)` in the binary product alphabet. -/
@[expose] def symA : Bool × Bool := (false, false)
/-- Coded symbol `b = (0, 1) = (false, true)` in the binary product alphabet. -/
@[expose] def symB : Bool × Bool := (false, true)
/-- Coded symbol `c = (1, 0) = (true, false)` in the binary product alphabet. -/
@[expose] def symC : Bool × Bool := (true, false)
/-- Coded symbol `d = (1, 1) = (true, true)` in the binary product alphabet. -/
@[expose] def symD : Bool × Bool := (true, true)

/-- Definitional unfolding of `symA`. -/
lemma symA_def : symA = (false, false) := by rfl
/-- Definitional unfolding of `symB`. -/
lemma symB_def : symB = (false, true) := by rfl
/-- Definitional unfolding of `symC`. -/
lemma symC_def : symC = (true, false) := by rfl
/-- Definitional unfolding of `symD`. -/
lemma symD_def : symD = (true, true) := by rfl

@[simp, grind =] lemma symA_fst : symA.1 = false := by rfl
@[simp, grind =] lemma symA_snd : symA.2 = false := by rfl
@[simp, grind =] lemma symB_fst : symB.1 = false := by rfl
@[simp, grind =] lemma symB_snd : symB.2 = true := by rfl
@[simp, grind =] lemma symC_fst : symC.1 = true := by rfl
@[simp, grind =] lemma symC_snd : symC.2 = false := by rfl
@[simp, grind =] lemma symD_fst : symD.1 = true := by rfl
@[simp, grind =] lemma symD_snd : symD.2 = true := by rfl

/-- Exhaustive case split on `Bool × Bool` into `symA`, `symB`, `symC`, and `symD`. -/
lemma sym_cases (p : Bool × Bool) : p = symA ∨ p = symB ∨ p = symC ∨ p = symD := by
  rcases p with ⟨_ | _, _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

end Alphabet

section ProductGrid

/-- The two-dimensional infinite product array `x × y : ℕ → ℕ → α × β` sending `(i, j)` to
`(x i, y j)`. -/
@[expose] def prodArray {α β : Type*} (x : ℕ → α) (y : ℕ → β) (i j : ℕ) : α × β := (x i, y j)

/-- Definitional unfolding of `prodArray`. -/
lemma prodArray_def {α β : Type*} (x : ℕ → α) (y : ℕ → β) :
    prodArray x y = fun i j ↦ (x i, y j) := by rfl

@[simp, grind =]
lemma prodArray_apply {α β : Type*} (x : ℕ → α) (y : ℕ → β) (i j : ℕ) :
    prodArray x y i j = (x i, y j) := by rfl

/-- The finite rectangular grid image of `p : α × β` under the direct product morphism
`σ₁ × σ₂`, indexed with outer coordinate `k < (σ₁.mapLetter p.1).length` (first coordinate) and
inner coordinate `ℓ < (σ₂.mapLetter p.2).length` (second coordinate). -/
@[expose] def directProdGrid {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (p : α × β) : List (List (α × β)) :=
  (σ₁.mapLetter p.1).map fun a ↦ (σ₂.mapLetter p.2).map (fun b ↦ (a, b))

/-- Definitional unfolding of `directProdGrid`. -/
lemma directProdGrid_def {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β) (p : α × β) :
    directProdGrid σ₁ σ₂ p =
      (σ₁.mapLetter p.1).map fun a ↦ (σ₂.mapLetter p.2).map (fun b ↦ (a, b)) := by rfl

@[simp, grind =]
lemma length_directProdGrid {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (p : α × β) : (directProdGrid σ₁ σ₂ p).length = (σ₁.mapLetter p.1).length := by
  simp only [directProdGrid_def, List.length_map]

@[simp, grind =]
lemma length_getElem_directProdGrid {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (p : α × β) {k : ℕ} (hk : k < (directProdGrid σ₁ σ₂ p).length) :
    (directProdGrid σ₁ σ₂ p)[k].length = (σ₂.mapLetter p.2).length := by
  simp only [directProdGrid_def, List.getElem_map, List.length_map]

@[simp, grind =]
lemma getElem_directProdGrid {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (p : α × β) {k ℓ : ℕ} (hk : k < (directProdGrid σ₁ σ₂ p).length)
    (hℓ : ℓ < (directProdGrid σ₁ σ₂ p)[k].length) :
    (directProdGrid σ₁ σ₂ p)[k][ℓ] =
      ((σ₁.mapLetter p.1)[k]'(length_directProdGrid σ₁ σ₂ p ▸ hk),
       (σ₂.mapLetter p.2)[ℓ]'(length_getElem_directProdGrid σ₁ σ₂ p hk ▸ hℓ)) := by
  simp only [directProdGrid_def, List.getElem_map]

/-- The `n`-th two-dimensional iterate `(σ₁ × σ₂)^n(a₀, b₀)` represented as a column-major
rectangular list `(σ₁.iterWord a₀ n) × (σ₂.iterWord b₀ n)`. -/
@[expose] def directProdIter {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) : List (List (α × β)) :=
  (σ₁.iterWord a₀ n).map fun a ↦ (σ₂.iterWord b₀ n).map (fun b ↦ (a, b))

/-- Definitional unfolding of `directProdIter`. -/
lemma directProdIter_def {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) :
    directProdIter σ₁ σ₂ a₀ b₀ n =
      (σ₁.iterWord a₀ n).map fun a ↦ (σ₂.iterWord b₀ n).map (fun b ↦ (a, b)) := by rfl

@[simp, grind =]
lemma directProdIter_zero {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) :
    directProdIter σ₁ σ₂ a₀ b₀ 0 = [[(a₀, b₀)]] := by
  simp only [directProdIter_def, WordMorphism.iterWord_zero, List.map_cons, List.map_nil]

/-- Expressing `directProdIter` as `directProdGrid` of the `n`-th power morphisms. -/
lemma directProdIter_eq_directProdGrid_pow {α β : Type*} (σ₁ : WordMorphism α)
    (σ₂ : WordMorphism β) (a₀ : α) (b₀ : β) (n : ℕ) :
    directProdIter σ₁ σ₂ a₀ b₀ n = directProdGrid (σ₁.pow n) (σ₂.pow n) (a₀, b₀) := by
  simp only [directProdIter_def, directProdGrid_def, WordMorphism.iterWord_eq_mapLetter_pow]

/-- Successor iterate identity for `directProdIter` via `pow (n + 1)`. -/
lemma directProdIter_succ_eq {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) :
    directProdIter σ₁ σ₂ a₀ b₀ (n + 1) =
      directProdGrid (σ₁.pow (n + 1)) (σ₂.pow (n + 1)) (a₀, b₀) :=
  directProdIter_eq_directProdGrid_pow σ₁ σ₂ a₀ b₀ (n + 1)

@[simp, grind =]
lemma length_directProdIter {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) :
    (directProdIter σ₁ σ₂ a₀ b₀ n).length = (σ₁.iterWord a₀ n).length := by
  simp only [directProdIter_def, List.length_map]

@[simp, grind =]
lemma length_getElem_directProdIter {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) {i : ℕ} (hi : i < (directProdIter σ₁ σ₂ a₀ b₀ n).length) :
    (directProdIter σ₁ σ₂ a₀ b₀ n)[i].length = (σ₂.iterWord b₀ n).length := by
  simp only [directProdIter_def, List.getElem_map, List.length_map]

@[simp, grind =]
lemma getElem_directProdIter {α β : Type*} (σ₁ : WordMorphism α) (σ₂ : WordMorphism β)
    (a₀ : α) (b₀ : β) (n : ℕ) {i j : ℕ} (hi : i < (directProdIter σ₁ σ₂ a₀ b₀ n).length)
    (hj : j < (directProdIter σ₁ σ₂ a₀ b₀ n)[i].length) :
    (directProdIter σ₁ σ₂ a₀ b₀ n)[i][j] =
      ((σ₁.iterWord a₀ n)[i]'(length_directProdIter σ₁ σ₂ a₀ b₀ n ▸ hi),
       (σ₂.iterWord b₀ n)[j]'(length_getElem_directProdIter σ₁ σ₂ a₀ b₀ n hi ▸ hj)) := by
  simp only [directProdIter_def, List.getElem_map]

/-- For prolongable morphisms `σ₁, σ₂`, the two-dimensional product array
`prodArray (σ₁.fixedPoint h₁) (σ₂.fixedPoint h₂)` agrees with every iterate
`directProdIter σ₁ σ₂ a₀ b₀ n` on all in-bounds coordinates. -/
theorem prodArray_fixedPoint_eq_directProdIter {α β : Type*}
    {σ₁ : WordMorphism α} {σ₂ : WordMorphism β} {a₀ : α} {b₀ : β}
    (h₁ : σ₁.IsProlongable a₀) (h₂ : σ₂.IsProlongable b₀) {n i j : ℕ}
    (hi : i < (σ₁.iterWord a₀ n).length) (hj : j < (σ₂.iterWord b₀ n).length) :
    prodArray (σ₁.fixedPoint h₁) (σ₂.fixedPoint h₂) i j =
      ((directProdIter σ₁ σ₂ a₀ b₀ n)[i]'((length_directProdIter σ₁ σ₂ a₀ b₀ n).symm ▸ hi))[j]'(
        (length_getElem_directProdIter σ₁ σ₂ a₀ b₀ n
          ((length_directProdIter σ₁ σ₂ a₀ b₀ n).symm ▸ hi)).symm ▸ hj) := by
  rw [prodArray_apply, getElem_directProdIter,
    ← WordMorphism.getElem_iterWord_eq_fixedPoint h₁ n hi,
    ← WordMorphism.getElem_iterWord_eq_fixedPoint h₂ n hj]

/-- Two-dimensional `K`-step block-offset identity on `prodArray w w` for `w := σ.fixedPoint hσ`
and `0 < K`. -/
theorem prodArray_fixedPoint_pow_blockOffset {α : Type*} {σ : WordMorphism α} {a₀ : α}
    (hσ : σ.IsProlongable a₀) {K : ℕ} (hK : 0 < K) (m₁ m₂ r₁ r₂ : ℕ)
    (hr₁ : r₁ < (σ.iterWord (σ.fixedPoint hσ m₁) K).length)
    (hr₂ : r₂ < (σ.iterWord (σ.fixedPoint hσ m₂) K).length) :
    prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)
      (((σ.pow K).expand (List.infPrefix (σ.fixedPoint hσ) m₁)).length + r₁)
      (((σ.pow K).expand (List.infPrefix (σ.fixedPoint hσ) m₂)).length + r₂) =
      ((σ.iterWord (σ.fixedPoint hσ m₁) K)[r₁], (σ.iterWord (σ.fixedPoint hσ m₂) K)[r₂]) := by
  rw [prodArray_apply, WordMorphism.IsProlongable.fixedPoint_pow_blockOffset hσ hK m₁ r₁ hr₁,
    WordMorphism.IsProlongable.fixedPoint_pow_blockOffset hσ hK m₂ r₂ hr₂]

/-- Two-dimensional `1`-step block-offset identity on `prodArray w w` for `w := σ.fixedPoint hσ`. -/
theorem prodArray_fixedPoint_blockOffset {α : Type*} {σ : WordMorphism α} {a₀ : α}
    (hσ : σ.IsProlongable a₀) (m₁ m₂ r₁ r₂ : ℕ)
    (hr₁ : r₁ < (σ.mapLetter (σ.fixedPoint hσ m₁)).length)
    (hr₂ : r₂ < (σ.mapLetter (σ.fixedPoint hσ m₂)).length) :
    prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)
      ((σ.expand (List.infPrefix (σ.fixedPoint hσ) m₁)).length + r₁)
      ((σ.expand (List.infPrefix (σ.fixedPoint hσ) m₂)).length + r₂) =
      ((σ.mapLetter (σ.fixedPoint hσ m₁))[r₁], (σ.mapLetter (σ.fixedPoint hσ m₂))[r₂]) := by
  rw [prodArray_apply, WordMorphism.IsProlongable.fixedPoint_blockOffset hσ m₁ r₁ hr₁,
    WordMorphism.IsProlongable.fixedPoint_blockOffset hσ m₂ r₂ hr₂]

end ProductGrid

section FibonacciExample

/-- The two-dimensional Fibonacci direct product substitution
`WordMorphism.fibonacci × WordMorphism.fibonacci`. -/
@[expose] def fibProdGrid (p : Bool × Bool) : List (List (Bool × Bool)) :=
  directProdGrid WordMorphism.fibonacci WordMorphism.fibonacci p

/-- Definitional unfolding of `fibProdGrid`. -/
lemma fibProdGrid_def (p : Bool × Bool) :
    fibProdGrid p = directProdGrid WordMorphism.fibonacci WordMorphism.fibonacci p := by rfl

/-- Value of `fibProdGrid` on `symA = (false, false)` (`2 × 2` grid). -/
theorem fibProdGrid_symA : fibProdGrid symA = [[symA, symB], [symC, symD]] := by rfl

/-- Value of `fibProdGrid` on `symB = (false, true)` (`2 × 1` grid). -/
theorem fibProdGrid_symB : fibProdGrid symB = [[symA], [symC]] := by rfl

/-- Value of `fibProdGrid` on `symC = (true, false)` (`1 × 2` grid). -/
theorem fibProdGrid_symC : fibProdGrid symC = [[symA, symB]] := by rfl

/-- Value of `fibProdGrid` on `symD = (true, true)` (`1 × 1` grid). -/
theorem fibProdGrid_symD : fibProdGrid symD = [[symA]] := by rfl

end FibonacciExample

section DiagonalAndSumsets

open scoped Pointwise

private lemma filterMap_eq_map_of_mem {α β : Type*} {l : List α}
    {f : α → Option β} {g : α → β} (h : ∀ a ∈ l, f a = some (g a)) :
    l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons,
      h a (List.mem_cons_self), ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

/-- Antidiagonal symmetry on a diagonal square array `prodArray x x`: `(a, b)` occurs in
`List.diagWord₁ (prodArray x x) n` iff `(b, a)` does. -/
lemma mem_diagWord₁_prodArray_swap_iff {α : Type*} (x : ℕ → α) (a b : α) (n : ℕ) :
    (a, b) ∈ List.diagWord₁ (prodArray x x) n ↔
      (b, a) ∈ List.diagWord₁ (prodArray x x) n := by
  simp only [List.mem_diagWord₁, prodArray_apply, Prod.mk.injEq]
  constructor <;> rintro ⟨i, hi, h1, h2⟩ <;> exact ⟨n - 2 - i, by omega,
    h2, by rw [show n - 2 - (n - 2 - i) = i by omega]; exact h1⟩

/-- Antidiagonal symmetry on a diagonal square array `prodArray x x` for 0-based diagonals:
`(a, b)` occurs in `List.diagWord₀ (prodArray x x) n` iff `(b, a)` does. -/
lemma mem_diagWord₀_prodArray_swap_iff {α : Type*} (x : ℕ → α) (a b : α) (n : ℕ) :
    (a, b) ∈ List.diagWord₀ (prodArray x x) n ↔
      (b, a) ∈ List.diagWord₀ (prodArray x x) n := by
  simp only [List.mem_diagWord₀, prodArray_apply, Prod.mk.injEq]
  constructor <;> rintro ⟨i, hi, h1, h2⟩ <;> exact ⟨n - 1 - i, by omega,
    h2, by rw [show n - 1 - (n - 1 - i) = i by omega]; exact h1⟩

/-- Symmetry of off-diagonal symbols `symB` and `symC` in `List.diagWord₁ (prodArray x x) n`. -/
theorem symB_mem_diagWord₁_iff_symC_mem (x : ℕ → Bool) (n : ℕ) :
    symB ∈ List.diagWord₁ (prodArray x x) n ↔ symC ∈ List.diagWord₁ (prodArray x x) n := by
  simpa only [symB_def, symC_def] using mem_diagWord₁_prodArray_swap_iff x false true n

/-- Symmetry of off-diagonal symbols `symB` and `symC` in `List.diagWord₀ (prodArray x x) n`. -/
theorem symB_mem_diagWord₀_iff_symC_mem (x : ℕ → Bool) (n : ℕ) :
    symB ∈ List.diagWord₀ (prodArray x x) n ↔ symC ∈ List.diagWord₀ (prodArray x x) n := by
  simpa only [symB_def, symC_def] using mem_diagWord₀_prodArray_swap_iff x false true n

/-- Pointwise sumset membership for 1-based letter fibers of `σ.fixedPoint hσ` in terms of
antidiagonals `List.diagWord₁` of `prodArray`. -/
theorem mem_diagWord₁_fixedPoint_add {σ : WordMorphism Bool} (hσ : σ.IsProlongable false)
    (c₁ c₂ : Bool) (n : ℕ) :
    n ∈ List.fiberPos₁ (σ.fixedPoint hσ) c₁ + List.fiberPos₁ (σ.fixedPoint hσ) c₂ ↔
      (c₁, c₂) ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n :=
  List.mem_fiberPos₁_add_iff (σ.fixedPoint hσ) (σ.fixedPoint hσ) c₁ c₂ n

/-- Antidiagonal characterization of the 1-based sumset `A + A` of `false`-positions of a binary
sequence `x : ℕ → Bool`. -/
theorem fiberPos₁_false_add_self_eq_diagWord₁ (x : ℕ → Bool) :
    List.fiberPos₁ x false + List.fiberPos₁ x false =
      {n : ℕ | 2 ≤ n ∧ symA ∈ List.diagWord₁ (prodArray x x) n} := by
  simpa only [symA_def, prodArray_def] using List.fiberPos₁_add_eq x x false false

/-- Antidiagonal characterization of the 1-based sumset `B + B` of `true`-positions of a binary
sequence `x : ℕ → Bool`. -/
theorem fiberPos₁_true_add_self_eq_diagWord₁ (x : ℕ → Bool) :
    List.fiberPos₁ x true + List.fiberPos₁ x true =
      {n : ℕ | 2 ≤ n ∧ symD ∈ List.diagWord₁ (prodArray x x) n} := by
  simpa only [symD_def, prodArray_def] using List.fiberPos₁_add_eq x x true true

/-- Antidiagonal characterization of the 1-based mixed sumset `A + B` of `false`- and
`true`-positions of a binary sequence `x : ℕ → Bool`. -/
theorem fiberPos₁_false_add_true_eq_diagWord₁ (x : ℕ → Bool) :
    List.fiberPos₁ x false + List.fiberPos₁ x true =
      {n : ℕ | 2 ≤ n ∧
        (symB ∈ List.diagWord₁ (prodArray x x) n ∨
          symC ∈ List.diagWord₁ (prodArray x x) n)} := by
  rw [List.fiberPos₁_add_eq x x false true]
  ext n
  simp only [Set.mem_ofPred_eq, prodArray_def]
  constructor
  · rintro ⟨hn, hmem⟩
    exact ⟨hn, Or.inl (by simpa only [symB_def] using hmem)⟩
  · rintro ⟨hn, hmem | hmem⟩
    · exact ⟨hn, by simpa only [symB_def] using hmem⟩
    · exact ⟨hn, by
        simpa only [symB_def, prodArray_def] using
          (symB_mem_diagWord₁_iff_symC_mem x n).mpr hmem⟩

/-- Antidiagonal characterization of `A + A` for the fixed point `σ.fixedPoint hσ` of a
binary morphism `σ` prolongable at `false`. -/
theorem th_diag {σ : WordMorphism Bool} (hσ : σ.IsProlongable false) :
    List.fiberPos₁ (σ.fixedPoint hσ) false + List.fiberPos₁ (σ.fixedPoint hσ) false =
      {n : ℕ | 2 ≤ n ∧
        symA ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n} :=
  fiberPos₁_false_add_self_eq_diagWord₁ (σ.fixedPoint hσ)

/-- Antidiagonal characterization of `B + B` for the fixed point `σ.fixedPoint hσ` of a
binary morphism `σ` prolongable at `false`. -/
theorem th_diag_remark_BB {σ : WordMorphism Bool} (hσ : σ.IsProlongable false) :
    List.fiberPos₁ (σ.fixedPoint hσ) true + List.fiberPos₁ (σ.fixedPoint hσ) true =
      {n : ℕ | 2 ≤ n ∧
        symD ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n} :=
  fiberPos₁_true_add_self_eq_diagWord₁ (σ.fixedPoint hσ)

/-- Antidiagonal characterization of `A + B` for the fixed point `σ.fixedPoint hσ` of a
binary morphism `σ` prolongable at `false`, detecting either `symB` or `symC` on the diagonal. -/
theorem th_diag_remark_AB {σ : WordMorphism Bool} (hσ : σ.IsProlongable false) :
    List.fiberPos₁ (σ.fixedPoint hσ) false + List.fiberPos₁ (σ.fixedPoint hσ) true =
      {n : ℕ | 2 ≤ n ∧
        (symB ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n ∨
          symC ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n)} :=
  fiberPos₁_false_add_true_eq_diagWord₁ (σ.fixedPoint hσ)

/-- Full prolongable fixed-point and diagonal sumset package for a binary morphism `σ` prolongable
at `false`: initial letter `false`, finite-prefix self-similarity, convergence of 2D iterates
`directProdIter` to `prodArray`, and the diagonal characterizations of `A + A`, `B + B`, and
`A + B`. -/
theorem th_diag_of_isProlongable (σ : WordMorphism Bool) (hσ : σ.IsProlongable false) :
    σ.fixedPoint hσ 0 = false ∧
      (∀ m : ℕ, σ.expand (List.infPrefix (σ.fixedPoint hσ) m) <+:
        List.infPrefix (σ.fixedPoint hσ)
          (σ.expand (List.infPrefix (σ.fixedPoint hσ) m)).length) ∧
      (∀ (n i j : ℕ) (hi : i < (σ.iterWord false n).length)
          (hj : j < (σ.iterWord false n).length),
        prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ) i j =
          ((directProdIter σ σ false false n)[i]'(
            (length_directProdIter σ σ false false n).symm ▸ hi))[j]'(
            (length_getElem_directProdIter σ σ false false n
              ((length_directProdIter σ σ false false n).symm ▸ hi)).symm ▸ hj)) ∧
      List.fiberPos₁ (σ.fixedPoint hσ) false + List.fiberPos₁ (σ.fixedPoint hσ) false =
        {n : ℕ | 2 ≤ n ∧
          symA ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n} ∧
      List.fiberPos₁ (σ.fixedPoint hσ) true + List.fiberPos₁ (σ.fixedPoint hσ) true =
        {n : ℕ | 2 ≤ n ∧
          symD ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n} ∧
      List.fiberPos₁ (σ.fixedPoint hσ) false + List.fiberPos₁ (σ.fixedPoint hσ) true =
        {n : ℕ | 2 ≤ n ∧
          (symB ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n ∨
            symC ∈ List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n)} :=
  ⟨WordMorphism.fixedPoint_zero hσ, WordMorphism.IsProlongable.expand_infPrefix_isPrefix hσ,
    fun _ _ _ hi hj ↦ prodArray_fixedPoint_eq_directProdIter hσ hσ hi hj,
    th_diag hσ, th_diag_remark_BB hσ, th_diag_remark_AB hσ⟩

/-- For `n ≤ (σ.iterWord a₀ k).length + 1`, the 1-based antidiagonal word
`List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n` is determined entirely by the
finite `k`-th 2D iterate `directProdIter σ σ a₀ a₀ k`. -/
theorem diagWord₁_eq_directProdIter_diag {α : Type*} {σ : WordMorphism α} {a₀ : α}
    (hσ : σ.IsProlongable a₀) {k n : ℕ} (hn : n ≤ (σ.iterWord a₀ k).length + 1) :
    List.diagWord₁ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n =
      (List.range (n - 1)).filterMap
        (fun i ↦ (directProdIter σ σ a₀ a₀ k)[i]?.bind (·[n - 2 - i]?)) := by
  rw [List.diagWord₁_def]
  symm
  refine filterMap_eq_map_of_mem fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have hi_len : i < (σ.iterWord a₀ k).length := by omega
  have hj_len : n - 2 - i < (σ.iterWord a₀ k).length := by omega
  have hi' : i < (directProdIter σ σ a₀ a₀ k).length := by rwa [length_directProdIter]
  have hj' : n - 2 - i < (directProdIter σ σ a₀ a₀ k)[i].length := by
    rwa [length_getElem_directProdIter]
  rw [List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_eq_getElem hj',
    ← prodArray_fixedPoint_eq_directProdIter hσ hσ hi_len hj_len]

/-- For `n ≤ (σ.iterWord a₀ k).length`, the 0-based antidiagonal word
`List.diagWord₀ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n` is determined entirely by the
finite `k`-th 2D iterate `directProdIter σ σ a₀ a₀ k`. -/
theorem diagWord₀_eq_directProdIter_diag {α : Type*} {σ : WordMorphism α} {a₀ : α}
    (hσ : σ.IsProlongable a₀) {k n : ℕ} (hn : n ≤ (σ.iterWord a₀ k).length) :
    List.diagWord₀ (prodArray (σ.fixedPoint hσ) (σ.fixedPoint hσ)) n =
      (List.range n).filterMap
        (fun i ↦ (directProdIter σ σ a₀ a₀ k)[i]?.bind (·[n - 1 - i]?)) := by
  rw [List.diagWord₀_def]
  symm
  refine filterMap_eq_map_of_mem fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have hi_len : i < (σ.iterWord a₀ k).length := by omega
  have hj_len : n - 1 - i < (σ.iterWord a₀ k).length := by omega
  have hi' : i < (directProdIter σ σ a₀ a₀ k).length := by rwa [length_directProdIter]
  have hj' : n - 1 - i < (directProdIter σ σ a₀ a₀ k)[i].length := by
    rwa [length_getElem_directProdIter]
  rw [List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_eq_getElem hj',
    ← prodArray_fixedPoint_eq_directProdIter hσ hσ hi_len hj_len]

/-- Zero-indexed antidiagonal characterization of `A + A` for the `false`-positions of a binary
sequence `x : ℕ → Bool`. -/
theorem fiberPos₀_add_self_eq_diagWord₀ (x : ℕ → Bool) :
    List.fiberPos₀ x false + List.fiberPos₀ x false =
      {s : ℕ | symA ∈ List.diagWord₀ (prodArray x x) (s + 1)} := by
  simpa only [symA_def, prodArray_def] using List.fiberPos₀_add_eq x x false false

/-- Zero-indexed antidiagonal characterization of `B + B` for the `true`-positions of a binary
sequence `x : ℕ → Bool`. -/
theorem fiberPos₀_true_add_self_eq_diagWord₀ (x : ℕ → Bool) :
    List.fiberPos₀ x true + List.fiberPos₀ x true =
      {s : ℕ | symD ∈ List.diagWord₀ (prodArray x x) (s + 1)} := by
  simpa only [symD_def, prodArray_def] using List.fiberPos₀_add_eq x x true true

/-- Zero-indexed antidiagonal characterization of `A + B` for a binary sequence `x : ℕ → Bool`,
detecting either `symB` or `symC` on the 0-based diagonal. -/
theorem fiberPos₀_false_add_true_eq_diagWord₀ (x : ℕ → Bool) :
    List.fiberPos₀ x false + List.fiberPos₀ x true =
      {s : ℕ | symB ∈ List.diagWord₀ (prodArray x x) (s + 1) ∨
        symC ∈ List.diagWord₀ (prodArray x x) (s + 1)} := by
  rw [List.fiberPos₀_add_eq x x false true]
  ext s
  simp only [Set.mem_ofPred_eq, prodArray_def]
  constructor
  · exact fun hmem ↦ Or.inl (by simpa only [symB_def] using hmem)
  · rintro (hmem | hmem)
    · simpa only [symB_def] using hmem
    · simpa only [symB_def, prodArray_def] using
        (symB_mem_diagWord₀_iff_symC_mem x (s + 1)).mpr hmem

/-- Concrete 1-based diagonal witness: `diagWord₁ (prodArray x x) 2 = [symA]` for the
Fibonacci fixed point `x = WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci`.
-/
theorem diagWord₁_fibonacci_two :
    List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) 2 = [symA] := by
  rw [diagWord₁_eq_directProdIter_diag WordMorphism.isProlongable_fibonacci (k := 1) (by decide)]
  decide

/-- Concrete 1-based diagonal witness: `diagWord₁ (prodArray x x) 3 = [symB, symC]` for the
Fibonacci fixed point `x = WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci`.
-/
theorem diagWord₁_fibonacci_three :
    List.diagWord₁
      (prodArray (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci)) 3 =
      [symB, symC] := by
  rw [diagWord₁_eq_directProdIter_diag WordMorphism.isProlongable_fibonacci (k := 1) (by decide)]
  decide

/-- Positive witness for `th_diag`: `2 ∈ A + A` for `WordMorphism.fibonacci.fixedPoint`. -/
theorem two_mem_fiberPos₁_add_fibonacci :
    2 ∈ List.fiberPos₁
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) false +
      List.fiberPos₁
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) false := by
  rw [th_diag WordMorphism.isProlongable_fibonacci, Set.mem_ofPred_eq, diagWord₁_fibonacci_two]
  exact ⟨by decide, List.mem_singleton.mpr rfl⟩

/-- Sharpness witness for `th_diag`: `3 ∉ A + A` for `WordMorphism.fibonacci.fixedPoint`. -/
theorem three_notMem_fiberPos₁_add_fibonacci :
    3 ∉ List.fiberPos₁
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) false +
      List.fiberPos₁
        (WordMorphism.fibonacci.fixedPoint WordMorphism.isProlongable_fibonacci) false := by
  rw [th_diag WordMorphism.isProlongable_fibonacci, Set.mem_ofPred_eq, diagWord₁_fibonacci_three]
  rintro ⟨_, hmem⟩
  revert hmem
  decide

end DiagonalAndSumsets

end Papers.arxiv_2105_04959
