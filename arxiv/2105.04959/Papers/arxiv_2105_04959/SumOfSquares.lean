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

public import Papers.arxiv_2105_04959.GeneralProduct

/-!
# The Sum of Two Squares and Morphic Sequences

This module formalizes Section 6 (``) and the morphic-sequence extension
(lines 134–135, 739–741) of F. Michel Dekking, *Sumsets and fixed points of substitutions*
(`arXiv:2105.04959v1`):
1. **Binary morphic sequences and diagonal sumset bridges**: For any prolongable word morphism
   `ρ : WordMorphism α` (`hρ : ρ.IsProlongable a₀`) and letter-to-letter coding `lam : α → Bool`,
   `morphicSeq hρ lam` maps the fixed point `ρ.fixedPoint hρ` to `{false, true}^ℕ`, satisfies
   `InfiniteWord.IsMorphic` when `α` is `Finite`, and its 0-based and 1-based fiber sumsets are
   characterized by coded pairs on the antidiagonals of `prodArray (ρ.fixedPoint hρ)
   (ρ.fixedPoint hρ)` (reducing to `(a₁, a₁)` membership when `lam ⁻¹' {c} = {a₁}`).
2. **Cobham's square substitution and non-primitivity**: The 3-letter morphism `sqSubst`
   (`0 ↦ 01`, `1 ↦ 221`, `2 ↦ 2`) with coding `sqCoding` (`0 ↦ false`, `1 ↦ true`, `2 ↦ false`) is
   prolongable at `0`, preserves the proper subalphabets `{2}` and `{1, 2}` (hence is reducible /
   non-primitive), and satisfies `(sqSubst.iterWord 0 n).length = n ^ 2 + 1` via the odd-number
   recursion `(n + 1) ^ 2 = n ^ 2 + (2 * n + 1)`.
3. **Square positions and 2D direct product `μ = sqSubst × sqSubst`**: We prove the exact letter
   trichotomy of `sqSubst.fixedPoint isProlongable_sqSubst` (`0` at `0`, `1` at positive squares
   `n ^ 2` for `n ≥ 1`, `2` elsewhere), deduce Cobham's theorem for `{n ^ 2 | n ≥ 1}` and
   `InfiniteWord.IsMorphic`, evaluate all nine blocks of `sqProdGrid`, prove
   `(n ^ 2 + 1) × (n ^ 2 + 1)` iterate convergence of `μ^n(00)` to `S`, characterize `(1, 1)`
   entries of `S` and of the `17 × 17` fourth iterate `μ^4(00)` (``), and establish
   the index-sum and antidiagonal characterizations of sums of two positive squares
   `{n ^ 2 + m ^ 2 | n ≥ 1, m ≥ 1}` with concrete witnesses.

## Main declarations

- **Morphic sequences and diagonal sumsets**: `Papers.arxiv_2105_04959.morphicSeq`,
  `Papers.arxiv_2105_04959.isMorphic_morphicSeq`,
  `Papers.arxiv_2105_04959.mem_fiberPos₀_morphicSeq_add_iff`,
  `Papers.arxiv_2105_04959.fiberPos₀_morphicSeq_add_eq`,
  `Papers.arxiv_2105_04959.mem_fiberPos₀_morphicSeq_add_iff_of_singleton`,
  `Papers.arxiv_2105_04959.fiberPos₀_morphicSeq_add_eq_of_singleton`,
  `Papers.arxiv_2105_04959.mem_fiberPos₁_morphicSeq_add_iff`,
  `Papers.arxiv_2105_04959.fiberPos₁_morphicSeq_add_eq`,
  `Papers.arxiv_2105_04959.mem_fiberPos₁_morphicSeq_add_iff_of_singleton`,
  `Papers.arxiv_2105_04959.fiberPos₁_morphicSeq_add_eq_of_singleton`.
- **Cobham's morphism, polynomial growth, and non-primitivity**:
  `Papers.arxiv_2105_04959.sqSubst`, `Papers.arxiv_2105_04959.sqCoding`,
  `Papers.arxiv_2105_04959.isProlongable_sqSubst`, `Papers.arxiv_2105_04959.sqSubst_iter_two`,
  `Papers.arxiv_2105_04959.sqSubst_iter_one`,
  `Papers.arxiv_2105_04959.sqSubst_iter_one_length`,
  `Papers.arxiv_2105_04959.sqSubst_iter_zero_succ`,
  `Papers.arxiv_2105_04959.sqSubst_iter_zero_length`,
  `Papers.arxiv_2105_04959.sqSubst_invariant_two`,
  `Papers.arxiv_2105_04959.sqSubst_invariant_one_two`,
  `Papers.arxiv_2105_04959.zero_notMem_sqSubst_iter_one`,
  `Papers.arxiv_2105_04959.zero_notMem_sqSubst_iter_two`,
  `Papers.arxiv_2105_04959.one_notMem_sqSubst_iter_two`,
  `Papers.arxiv_2105_04959.not_primitive_sqSubst`.
- **Fixed-point square characterization**:
  `Papers.arxiv_2105_04959.sqSubst_fixedPoint_zero`,
  `Papers.arxiv_2105_04959.sqSubst_fixedPoint_trichotomy`,
  `Papers.arxiv_2105_04959.sqSubst_fixedPoint_eq_zero_iff`,
  `Papers.arxiv_2105_04959.sqSubst_fixedPoint_eq_one_iff`,
  `Papers.arxiv_2105_04959.sqSubst_fixedPoint_eq_two_iff`,
  `Papers.arxiv_2105_04959.morphicSeq_sqSubst_eq_true_iff`,
  `Papers.arxiv_2105_04959.sqMorphic_fiberPos₀_true`,
  `Papers.arxiv_2105_04959.isMorphic_sqMorphic`.
- **2D square product `μ`, Figure 7 (`μ^4(00)`), and sums of two squares**:
  `Papers.arxiv_2105_04959.sqProdGrid`,
  `Papers.arxiv_2105_04959.sqProdGrid_zero_zero`..`Papers.arxiv_2105_04959.sqProdGrid_two_two`,
  `Papers.arxiv_2105_04959.length_directProdIter_sqSubst`,
  `Papers.arxiv_2105_04959.length_getElem_directProdIter_sqSubst`,
  `Papers.arxiv_2105_04959.prodArray_sqSubst_eq_directProdIter`,
  `Papers.arxiv_2105_04959.not_primitive_sqProd`,
  `Papers.arxiv_2105_04959.prodArray_sqSubst_eq_one_one_iff`,
  `Papers.arxiv_2105_04959.sumOfTwoSquares_eq_index_sum_one_one`,
  `Papers.arxiv_2105_04959.sumOfTwoSquares_eq_morphicSeq_add`,
  `Papers.arxiv_2105_04959.sumOfTwoSquares_eq_diagWord₀`,
  `Papers.arxiv_2105_04959.length_sqProdIter_four`,
  `Papers.arxiv_2105_04959.length_getElem_sqProdIter_four`,
  `Papers.arxiv_2105_04959.getElem_sqProdIter_four_eq_one_one_iff`, and concrete membership /
  exclusion witnesses (`2, 5, 25 ∈`, `0, 1, 3, 6, 7 ∉`).

## Source correspondence

Corresponds to `Sumsets-fixed-points.tex`, Section 1 (lines 134–135)
and Section 6 (``, lines 737–903):
- Lines 134–135, 739–741 (0-1-valued morphic sequences via letter-to-letter codings) —
  `morphicSeq`, `isMorphic_morphicSeq`, `mem_fiberPos₀_morphicSeq_add_iff`,
  `fiberPos₀_morphicSeq_add_eq`, `fiberPos₀_morphicSeq_add_eq_of_singleton`,
  `mem_fiberPos₁_morphicSeq_add_iff`, `fiberPos₁_morphicSeq_add_eq`,
  `fiberPos₁_morphicSeq_add_eq_of_singleton`.
- Lines 739–742 (Cobham's morphism `0 ↦ 01, 1 ↦ 221, 2 ↦ 2` and coding `λ(0)=0, λ(1)=1, λ(2)=0`
  for `A = {n^2 : n ≥ 1}`) — `sqSubst`, `sqCoding`, `isProlongable_sqSubst`,
  `sqSubst_fixedPoint_eq_zero_iff`, `sqSubst_fixedPoint_eq_one_iff`,
  `sqSubst_fixedPoint_eq_two_iff`, `morphicSeq_sqSubst_eq_true_iff`, `sqMorphic_fiberPos₀_true`,
  `isMorphic_sqMorphic`.
- Lines 745–794 (2D product morphism `μ` on `{0, 1, 2}^2`) — `sqProdGrid`,
  `sqProdGrid_zero_zero`..`sqProdGrid_two_two`.
- Line 798 (sums of two squares `s = n^2 + m^2` from `11`-positions `(n^2, m^2)` in `S = lim μ^n`)
  — `prodArray_sqSubst_eq_directProdIter`, `prodArray_sqSubst_eq_one_one_iff`,
  `sumOfTwoSquares_eq_index_sum_one_one`, `sumOfTwoSquares_eq_morphicSeq_add`,
  `sumOfTwoSquares_eq_diagWord₀`, and positive/negative sumset witnesses.
- Lines 802–805 (non-primitivity / reducible incidence structure and polynomial recursion
  `(n + 1)^2 = n^2 + (2n + 1)`) — `sqSubst_invariant_two`, `sqSubst_invariant_one_two`,
  `zero_notMem_sqSubst_iter_one`, `zero_notMem_sqSubst_iter_two`, `one_notMem_sqSubst_iter_two`,
  `not_primitive_sqSubst`, `not_primitive_sqProd`, `sqSubst_iter_one`, `sqSubst_iter_zero_succ`,
  `sqSubst_iter_zero_length`, `length_directProdIter_sqSubst`,
  `length_getElem_directProdIter_sqSubst`.
- Lines 807–902, Figure `` (`μ^4(00)`) — `length_sqProdIter_four`,
  `length_getElem_sqProdIter_four`, `getElem_sqProdIter_four_eq_one_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_04959

open PaperLib

section MorphicSequence

open scoped Pointwise

/-- The 0-1-valued morphic sequence obtained by applying a letter-to-letter coding `lam : α → Bool`
to the infinite fixed point `ρ.fixedPoint hρ` of a prolongable morphism `ρ : WordMorphism α`. -/
noncomputable def morphicSeq {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (k : ℕ) : Bool :=
  lam (ρ.fixedPoint hρ k)

/-- Definitional unfolding of `morphicSeq`. -/
lemma morphicSeq_def {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) :
    morphicSeq hρ lam = fun k ↦ lam (ρ.fixedPoint hρ k) := by rfl

@[simp, grind =]
lemma morphicSeq_apply {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (k : ℕ) :
    morphicSeq hρ lam k = lam (ρ.fixedPoint hρ k) := by rfl

/-- Initial value of `morphicSeq hρ lam` at `0`: `lam a₀`. -/
lemma morphicSeq_zero {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) :
    morphicSeq hρ lam 0 = lam a₀ := by
  rw [morphicSeq_apply, WordMorphism.fixedPoint_zero hρ]

/-- Any coded fixed point `morphicSeq hρ lam` over a finite alphabet satisfies
`InfiniteWord.IsMorphic`. -/
theorem isMorphic_morphicSeq {α : Type*} [Finite α] {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) :
    InfiniteWord.IsMorphic (morphicSeq hρ lam) := by
  rw [morphicSeq_def]
  exact InfiniteWord.IsMorphic.of_finite ρ hρ lam

/-- Zero-based antidiagonal characterization of sumsets for `morphicSeq hρ lam` in terms of coded
symbol pairs on `List.diagWord₀` of `prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)`. -/
theorem mem_fiberPos₀_morphicSeq_add_iff {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (c₁ c₂ : Bool) (s : ℕ) :
    s ∈ List.fiberPos₀ (morphicSeq hρ lam) c₁ + List.fiberPos₀ (morphicSeq hρ lam) c₂ ↔
      ∃ p ∈ List.diagWord₀ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) (s + 1),
        lam p.1 = c₁ ∧ lam p.2 = c₂ := by
  rw [List.mem_fiberPos₀_add_iff, List.mem_diagWord₀]
  simp only [morphicSeq_apply, Prod.mk.injEq, List.mem_diagWord₀, prodArray_apply]
  exact ⟨fun ⟨i, hi, h₁, h₂⟩ ↦ ⟨(_, _), ⟨i, hi, rfl⟩, h₁, h₂⟩,
    fun ⟨⟨_, _⟩, ⟨i, hi, hpair⟩, h₁, h₂⟩ ↦ by cases hpair; exact ⟨i, hi, h₁, h₂⟩⟩

/-- Set-equality form of the 0-based antidiagonal sumset characterization for `morphicSeq`. -/
theorem fiberPos₀_morphicSeq_add_eq {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (c₁ c₂ : Bool) :
    List.fiberPos₀ (morphicSeq hρ lam) c₁ + List.fiberPos₀ (morphicSeq hρ lam) c₂ =
      {s : ℕ | ∃ p ∈ List.diagWord₀ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) (s + 1),
        lam p.1 = c₁ ∧ lam p.2 = c₂} := by
  ext s; exact mem_fiberPos₀_morphicSeq_add_iff hρ lam c₁ c₂ s

/-- When the coding preimage `lam ⁻¹' {c}` is a singleton `{a₁}`, 0-based self-sumset membership
for `morphicSeq hρ lam` reduces to `(a₁, a₁)` appearing on the `(s + 1)`-th antidiagonal. -/
theorem mem_fiberPos₀_morphicSeq_add_iff_of_singleton {α : Type*} {ρ : WordMorphism α}
    {a₀ : α} (hρ : ρ.IsProlongable a₀) (a₁ : α) (lam : α → Bool) (c : Bool)
    (hlam : lam ⁻¹' {c} = {a₁}) (s : ℕ) :
    s ∈ List.fiberPos₀ (morphicSeq hρ lam) c + List.fiberPos₀ (morphicSeq hρ lam) c ↔
      (a₁, a₁) ∈ List.diagWord₀ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) (s + 1) := by
  have hiff : ∀ x : α, lam x = c ↔ x = a₁ := fun x ↦ by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Set.ext_iff.mp hlam x
  rw [mem_fiberPos₀_morphicSeq_add_iff]
  refine ⟨fun ⟨⟨x, y⟩, hmem, hx, hy⟩ ↦ ?_,
    fun hmem ↦ ⟨(a₁, a₁), hmem, (hiff a₁).mpr rfl, (hiff a₁).mpr rfl⟩⟩
  rcases (hiff x).mp hx with rfl; rcases (hiff y).mp hy with rfl; exact hmem

/-- Set-equality form of the singleton-preimage 0-based diagonal sumset theorem for
`morphicSeq`. -/
theorem fiberPos₀_morphicSeq_add_eq_of_singleton {α : Type*} {ρ : WordMorphism α}
    {a₀ : α} (hρ : ρ.IsProlongable a₀) (a₁ : α) (lam : α → Bool) (c : Bool)
    (hlam : lam ⁻¹' {c} = {a₁}) :
    List.fiberPos₀ (morphicSeq hρ lam) c + List.fiberPos₀ (morphicSeq hρ lam) c =
      {s : ℕ | (a₁, a₁) ∈
        List.diagWord₀ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) (s + 1)} := by
  ext s; exact mem_fiberPos₀_morphicSeq_add_iff_of_singleton hρ a₁ lam c hlam s

/-- One-based antidiagonal characterization of sumsets for `morphicSeq hρ lam` in terms of coded
symbol pairs on `List.diagWord₁` of `prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)`. -/
theorem mem_fiberPos₁_morphicSeq_add_iff {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (c₁ c₂ : Bool) (n : ℕ) :
    n ∈ List.fiberPos₁ (morphicSeq hρ lam) c₁ + List.fiberPos₁ (morphicSeq hρ lam) c₂ ↔
      ∃ p ∈ List.diagWord₁ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) n,
        lam p.1 = c₁ ∧ lam p.2 = c₂ := by
  rw [List.mem_fiberPos₁_add_iff, List.mem_diagWord₁]
  simp only [morphicSeq_apply, Prod.mk.injEq, List.mem_diagWord₁, prodArray_apply]
  exact ⟨fun ⟨i, hi, h₁, h₂⟩ ↦ ⟨(_, _), ⟨i, hi, rfl⟩, h₁, h₂⟩,
    fun ⟨⟨_, _⟩, ⟨i, hi, hpair⟩, h₁, h₂⟩ ↦ by cases hpair; exact ⟨i, hi, h₁, h₂⟩⟩

/-- Set-equality form of the 1-based antidiagonal sumset characterization for `morphicSeq`. -/
theorem fiberPos₁_morphicSeq_add_eq {α : Type*} {ρ : WordMorphism α} {a₀ : α}
    (hρ : ρ.IsProlongable a₀) (lam : α → Bool) (c₁ c₂ : Bool) :
    List.fiberPos₁ (morphicSeq hρ lam) c₁ + List.fiberPos₁ (morphicSeq hρ lam) c₂ =
      {n : ℕ | 2 ≤ n ∧
        ∃ p ∈ List.diagWord₁ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) n,
          lam p.1 = c₁ ∧ lam p.2 = c₂} := by
  ext n; simp only [Set.mem_ofPred_eq, mem_fiberPos₁_morphicSeq_add_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rcases h with ⟨_, hmem, _⟩; rcases List.mem_diagWord₁.mp hmem with ⟨i, hi, _⟩; omega

/-- When `lam ⁻¹' {c} = {a₁}`, 1-based self-sumset membership for `morphicSeq hρ lam` reduces to
`(a₁, a₁)` appearing on the `n`-th 1-based antidiagonal. -/
theorem mem_fiberPos₁_morphicSeq_add_iff_of_singleton {α : Type*} {ρ : WordMorphism α}
    {a₀ : α} (hρ : ρ.IsProlongable a₀) (a₁ : α) (lam : α → Bool) (c : Bool)
    (hlam : lam ⁻¹' {c} = {a₁}) (n : ℕ) :
    n ∈ List.fiberPos₁ (morphicSeq hρ lam) c + List.fiberPos₁ (morphicSeq hρ lam) c ↔
      (a₁, a₁) ∈ List.diagWord₁ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) n := by
  have hiff : ∀ x : α, lam x = c ↔ x = a₁ := fun x ↦ by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Set.ext_iff.mp hlam x
  rw [mem_fiberPos₁_morphicSeq_add_iff]
  refine ⟨fun ⟨⟨x, y⟩, hmem, hx, hy⟩ ↦ ?_,
    fun hmem ↦ ⟨(a₁, a₁), hmem, (hiff a₁).mpr rfl, (hiff a₁).mpr rfl⟩⟩
  rcases (hiff x).mp hx with rfl; rcases (hiff y).mp hy with rfl; exact hmem

/-- Set-equality form of the singleton-preimage 1-based diagonal sumset theorem for
`morphicSeq`. -/
theorem fiberPos₁_morphicSeq_add_eq_of_singleton {α : Type*} {ρ : WordMorphism α}
    {a₀ : α} (hρ : ρ.IsProlongable a₀) (a₁ : α) (lam : α → Bool) (c : Bool)
    (hlam : lam ⁻¹' {c} = {a₁}) :
    List.fiberPos₁ (morphicSeq hρ lam) c + List.fiberPos₁ (morphicSeq hρ lam) c =
      {n : ℕ | 2 ≤ n ∧ (a₁, a₁) ∈
        List.diagWord₁ (prodArray (ρ.fixedPoint hρ) (ρ.fixedPoint hρ)) n} := by
  ext n
  simp only [Set.mem_ofPred_eq, mem_fiberPos₁_morphicSeq_add_iff_of_singleton hρ a₁ lam c hlam]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rcases List.mem_diagWord₁.mp h with ⟨i, hi, _⟩; omega

end MorphicSequence

section CobhamSquareSubstitution

/-- Cobham's 3-letter morphism `0 ↦ 01`, `1 ↦ 221`, `2 ↦ 2` on `Fin 3` generating the
characteristic sequence of positive squares under `sqCoding`. -/
@[expose] def sqSubst : WordMorphism (Fin 3) :=
  ⟨fun a ↦ match a.val with | 0 => [0, 1] | 1 => [2, 2, 1] | _ => [2]⟩

/-- Definitional unfolding of `sqSubst`. -/
lemma sqSubst_def :
    sqSubst = ⟨fun a ↦ match a.val with | 0 => [0, 1] | 1 => [2, 2, 1] | _ => [2]⟩ := by rfl

@[simp, grind =] lemma sqSubst_mapLetter_zero : sqSubst.mapLetter 0 = [0, 1] := by rfl
@[simp, grind =] lemma sqSubst_mapLetter_one : sqSubst.mapLetter 1 = [2, 2, 1] := by rfl
@[simp, grind =] lemma sqSubst_mapLetter_two : sqSubst.mapLetter 2 = [2] := by rfl

/-- The letter-to-letter coding `λ : Fin 3 → Bool` sending `0 ↦ false`, `1 ↦ true`, `2 ↦ false`. -/
@[expose] def sqCoding (a : Fin 3) : Bool :=
  match a.val with | 1 => true | _ => false

/-- Definitional unfolding of `sqCoding`. -/
lemma sqCoding_def :
    sqCoding = fun a : Fin 3 ↦ match a.val with | 1 => true | _ => false := by rfl

lemma sqCoding_apply (a : Fin 3) :
    sqCoding a = match a.val with | 1 => true | _ => false := by rfl

@[simp, grind =] lemma sqCoding_zero : sqCoding 0 = false := by rfl
@[simp, grind =] lemma sqCoding_one : sqCoding 1 = true := by rfl
@[simp, grind =] lemma sqCoding_two : sqCoding 2 = false := by rfl

@[simp, grind =]
lemma sqCoding_eq_true_iff (a : Fin 3) : sqCoding a = true ↔ a = 1 := by
  rcases a with ⟨_ | _ | _ | n, hn⟩
  · simp only [sqCoding_apply, Bool.false_eq_true, Fin.ext_iff, Fin.val_one, false_iff]; omega
  · simp only [sqCoding_apply, Fin.ext_iff, Fin.val_one]
  · simp only [sqCoding_apply, Bool.false_eq_true, Fin.ext_iff, Fin.val_one, false_iff]; omega
  · omega

/-- The `true`-fiber of `sqCoding` is the singleton `{1}`. -/
theorem sqCoding_preimage_true : sqCoding ⁻¹' {true} = {(1 : Fin 3)} := by
  ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, sqCoding_eq_true_iff]

/-- Cobham's substitution `sqSubst` is prolongable at `0`. -/
theorem isProlongable_sqSubst : sqSubst.IsProlongable 0 := by
  refine WordMorphism.IsProlongable.of_nonerasing ⟨[1], rfl⟩ (by decide) fun a ↦ ?_
  rcases a with ⟨_ | _ | _ | n, hn⟩
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · omega

/-- Every iterate of `2` under `sqSubst` is the singleton `[2]`. -/
@[simp, grind =]
theorem sqSubst_iter_two (n : ℕ) : sqSubst.iterWord 2 n = [2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_singleton, sqSubst_mapLetter_two]

@[simp, grind =]
lemma sqSubst_expand_replicate_two (k : ℕ) :
    sqSubst.expand (List.replicate k 2) = List.replicate k 2 := by
  induction k with
  | zero => simp only [List.replicate_zero, WordMorphism.expand_nil]
  | succ k ih =>
    rw [List.replicate_succ, WordMorphism.expand_cons, sqSubst_mapLetter_two, ih,
      List.singleton_append]

/-- The `n`-th iterate of `1` under `sqSubst` consists of `2 * n` copies of `2` followed by `1`. -/
theorem sqSubst_iter_one (n : ℕ) : sqSubst.iterWord 1 n = List.replicate (2 * n) 2 ++ [1] := by
  induction n with
  | zero =>
    simp only [WordMorphism.iterWord_zero, Nat.mul_zero, List.replicate_zero, List.nil_append]
  | succ n ih =>
    rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_append, sqSubst_expand_replicate_two,
      WordMorphism.expand_singleton, sqSubst_mapLetter_one,
      show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_add, List.append_assoc]
    rfl

/-- The `n`-th iterate `sqSubst.iterWord 1 n` has odd length `2 * n + 1`. -/
@[simp, grind =]
theorem sqSubst_iter_one_length (n : ℕ) : (sqSubst.iterWord 1 n).length = 2 * n + 1 := by
  rw [sqSubst_iter_one, List.length_append, List.length_replicate, List.length_singleton]

/-- Step recursion for `sqSubst.iterWord 0`: passing from `n` to `n + 1` appends `2 * n` copies
of `2` followed by `1`. -/
theorem sqSubst_iter_zero_succ (n : ℕ) :
    sqSubst.iterWord 0 (n + 1) = sqSubst.iterWord 0 n ++ List.replicate (2 * n) 2 ++ [1] := by
  rw [WordMorphism.iterWord_succ_apply, sqSubst_mapLetter_zero, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, sqSubst_iter_one, List.append_assoc]

private lemma succ_sq_eq_add_odd (n : ℕ) : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- Polynomial growth of `sqSubst`: `(sqSubst.iterWord 0 n).length = n ^ 2 + 1` via the
odd-number square recursion `(n + 1) ^ 2 = n ^ 2 + (2 * n + 1)`. -/
@[simp, grind =]
theorem sqSubst_iter_zero_length (n : ℕ) : (sqSubst.iterWord 0 n).length = n ^ 2 + 1 := by
  induction n with
  | zero =>
    simp only [WordMorphism.iterWord_zero, List.length_singleton, Nat.pow_two, Nat.mul_zero]
  | succ n ih =>
    rw [sqSubst_iter_zero_succ, List.length_append, List.length_append, ih, List.length_replicate,
      List.length_singleton, succ_sq_eq_add_odd]
    omega

/-- The proper subalphabet `{2}` is `sqSubst`-invariant. -/
theorem sqSubst_invariant_two :
    ∀ a ∈ ({(2 : Fin 3)} : Set (Fin 3)), ∀ b ∈ sqSubst.mapLetter a,
      b ∈ ({(2 : Fin 3)} : Set (Fin 3)) := by
  rintro a rfl b hb
  simpa only [sqSubst_mapLetter_two, List.mem_singleton, Set.mem_singleton_iff] using hb

/-- The proper subalphabet `{1, 2}` avoiding `0` is `sqSubst`-invariant, witnessing reducibility of
the incidence structure of `sqSubst`. -/
theorem sqSubst_invariant_one_two :
    ∀ a ∈ ({(1 : Fin 3), 2} : Set (Fin 3)), ∀ b ∈ sqSubst.mapLetter a,
      b ∈ ({(1 : Fin 3), 2} : Set (Fin 3)) := by
  rintro a (rfl | rfl) b hb
  · rw [sqSubst_mapLetter_one] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr rfl
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr rfl
      · exact Or.inl (List.mem_singleton.mp hb)
  · rw [sqSubst_mapLetter_two, List.mem_singleton] at hb; exact Or.inr hb

/-- The seed letter `0` never occurs in any iterate `sqSubst.iterWord 2 n`. -/
theorem zero_notMem_sqSubst_iter_two (n : ℕ) : (0 : Fin 3) ∉ sqSubst.iterWord 2 n := by
  rw [sqSubst_iter_two, List.mem_singleton]; decide

/-- The letter `1` never occurs in any iterate `sqSubst.iterWord 2 n`. -/
theorem one_notMem_sqSubst_iter_two (n : ℕ) : (1 : Fin 3) ∉ sqSubst.iterWord 2 n := by
  rw [sqSubst_iter_two, List.mem_singleton]; decide

/-- The seed letter `0` never occurs in any iterate `sqSubst.iterWord 1 n`. -/
theorem zero_notMem_sqSubst_iter_one (n : ℕ) : (0 : Fin 3) ∉ sqSubst.iterWord 1 n := by
  rw [sqSubst_iter_one, List.mem_append, List.mem_replicate, List.mem_singleton]
  rintro (⟨_, h0⟩ | h1)
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

/-- Cobham's substitution `sqSubst` is not primitive: no iterate `n` contains every letter in the
image `sqSubst.iterWord a n` of every letter `a`. -/
theorem not_primitive_sqSubst : ¬ ∃ n : ℕ, ∀ a b : Fin 3, b ∈ sqSubst.iterWord a n := by
  rintro ⟨n, hn⟩; exact zero_notMem_sqSubst_iter_two n (hn 2 0)

end CobhamSquareSubstitution

section FixedPointSquares

private lemma not_exists_pos_sq_between {N k : ℕ} (h₁ : N ^ 2 < k) (h₂ : k < (N + 1) ^ 2) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2 := by
  rintro ⟨n, _, rfl⟩
  by_cases hn : n ≤ N
  · have := Nat.pow_le_pow_left hn 2; omega
  · have := Nat.pow_le_pow_left (by omega : N + 1 ≤ n) 2; omega

private lemma sqSubst_iter_zero_trichotomy (N : ℕ) {k : ℕ}
    (hk : k < (sqSubst.iterWord 0 N).length) :
    (k = 0 ∧ (sqSubst.iterWord 0 N)[k] = 0) ∨
      ((∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) ∧ (sqSubst.iterWord 0 N)[k] = 1) ∨
      (k ≠ 0 ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) ∧ (sqSubst.iterWord 0 N)[k] = 2) := by
  induction N with
  | zero =>
    have hk0 : k = 0 := by
      simp only [WordMorphism.iterWord_zero, List.length_singleton] at hk; omega
    subst hk0; exact Or.inl ⟨rfl, rfl⟩
  | succ N ih =>
    have hk_bound : k < (N + 1) ^ 2 + 1 := by simpa only [sqSubst_iter_zero_length] using hk
    have hlen_u : (sqSubst.iterWord 0 N).length = N ^ 2 + 1 := sqSubst_iter_zero_length N
    have hlen_uv : (sqSubst.iterWord 0 N ++ List.replicate (2 * N) 2).length = (N + 1) ^ 2 := by
      rw [List.length_append, hlen_u, List.length_replicate, succ_sq_eq_add_odd]; omega
    have hle_uv : (sqSubst.iterWord 0 N).length ≤
        (sqSubst.iterWord 0 N ++ List.replicate (2 * N) 2).length := by
      rw [List.length_append]; omega
    by_cases h₁ : k < (sqSubst.iterWord 0 N).length
    · have h₂ := lt_of_lt_of_le h₁ hle_uv
      have hget : (sqSubst.iterWord 0 (N + 1))[k] = (sqSubst.iterWord 0 N)[k] := by
        simp only [sqSubst_iter_zero_succ]
        rw [List.getElem_append_left h₂, List.getElem_append_left h₁]
      rw [hget]; exact ih h₁
    · by_cases h₂ : k < (sqSubst.iterWord 0 N ++ List.replicate (2 * N) 2).length
      · have hget : (sqSubst.iterWord 0 (N + 1))[k] = 2 := by
          simp only [sqSubst_iter_zero_succ]
          rw [List.getElem_append_left h₂, List.getElem_append_right (Nat.le_of_not_lt h₁),
            List.getElem_replicate]
        exact Or.inr (Or.inr
          ⟨by omega, not_exists_pos_sq_between (by omega : N ^ 2 < k) (by omega), hget⟩)
      · have hkeq : k = (N + 1) ^ 2 := by omega
        have hget : (sqSubst.iterWord 0 (N + 1))[k] = 1 := by
          simp only [sqSubst_iter_zero_succ]
          rw [List.getElem_append_right (Nat.le_of_not_lt h₂)]
          simp only [hlen_uv, hkeq, Nat.sub_self, List.getElem_cons_zero]
        exact Or.inr (Or.inl ⟨⟨N + 1, by omega, hkeq⟩, hget⟩)

/-- Initial symbol of Cobham's fixed point: `sqSubst.fixedPoint isProlongable_sqSubst 0 = 0`. -/
theorem sqSubst_fixedPoint_zero : sqSubst.fixedPoint isProlongable_sqSubst 0 = 0 :=
  WordMorphism.fixedPoint_zero isProlongable_sqSubst

/-- Complete 3-way classification of `sqSubst.fixedPoint isProlongable_sqSubst k` for every
`k : ℕ`: `0` at `k = 0`, `1` at positive squares `k = n ^ 2` (`n ≥ 1`), and `2` elsewhere. -/
theorem sqSubst_fixedPoint_trichotomy (k : ℕ) :
    (k = 0 ∧ sqSubst.fixedPoint isProlongable_sqSubst k = 0) ∨
      ((∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) ∧ sqSubst.fixedPoint isProlongable_sqSubst k = 1) ∨
      (k ≠ 0 ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) ∧
        sqSubst.fixedPoint isProlongable_sqSubst k = 2) := by
  have hk_le : k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self k
  have hk_lt : k < (sqSubst.iterWord 0 k).length := by rw [sqSubst_iter_zero_length]; omega
  rw [← WordMorphism.getElem_iterWord_eq_fixedPoint isProlongable_sqSubst k hk_lt]
  exact sqSubst_iter_zero_trichotomy k hk_lt

private lemma pos_sq_ne_zero {k : ℕ} (h : ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) : k ≠ 0 := by
  rcases h with ⟨n, hn, rfl⟩; have := Nat.pow_le_pow_left hn 2; omega

/-- `sqSubst.fixedPoint isProlongable_sqSubst k = 0` holds if and only if `k = 0`. -/
theorem sqSubst_fixedPoint_eq_zero_iff (k : ℕ) :
    sqSubst.fixedPoint isProlongable_sqSubst k = 0 ↔ k = 0 := by
  rcases sqSubst_fixedPoint_trichotomy k with ⟨rfl, h0⟩ | ⟨hsq, h1⟩ | ⟨hne, _, h2⟩
  · simp only [h0]
  · rw [h1]; exact ⟨fun h ↦ absurd h (by decide), fun hk0 ↦ absurd hk0 (pos_sq_ne_zero hsq)⟩
  · rw [h2]; exact ⟨fun h ↦ absurd h (by decide), fun hk0 ↦ absurd hk0 hne⟩

/-- `sqSubst.fixedPoint isProlongable_sqSubst k = 1` iff `k = n ^ 2` for some `n ≥ 1`. -/
theorem sqSubst_fixedPoint_eq_one_iff (k : ℕ) :
    sqSubst.fixedPoint isProlongable_sqSubst k = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2 := by
  rcases sqSubst_fixedPoint_trichotomy k with ⟨rfl, h0⟩ | ⟨hsq, h1⟩ | ⟨_, hnsq, h2⟩
  · rw [h0]; exact ⟨fun h ↦ absurd h (by decide), fun hsq ↦ absurd rfl (pos_sq_ne_zero hsq)⟩
  · rw [h1]; exact ⟨fun _ ↦ hsq, fun _ ↦ rfl⟩
  · rw [h2]; exact ⟨fun h ↦ absurd h (by decide), fun hsq ↦ absurd hsq hnsq⟩

/-- `sqSubst.fixedPoint isProlongable_sqSubst k = 2` iff `k ≠ 0` and `k` is not a positive
square. -/
theorem sqSubst_fixedPoint_eq_two_iff (k : ℕ) :
    sqSubst.fixedPoint isProlongable_sqSubst k = 2 ↔
      k ≠ 0 ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2 := by
  rcases sqSubst_fixedPoint_trichotomy k with ⟨rfl, h0⟩ | ⟨hsq, h1⟩ | ⟨hne, hnsq, h2⟩
  · rw [h0]; exact ⟨fun h ↦ absurd h (by decide), fun ⟨hne, _⟩ ↦ absurd rfl hne⟩
  · rw [h1]; exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hnsq⟩ ↦ absurd hsq hnsq⟩
  · rw [h2]; exact ⟨fun _ ↦ ⟨hne, hnsq⟩, fun _ ↦ rfl⟩

/-- Pointwise characteristic-function form of Cobham's theorem:
`morphicSeq isProlongable_sqSubst sqCoding k = true` iff `k = n ^ 2` for some `n ≥ 1`. -/
theorem morphicSeq_sqSubst_eq_true_iff (k : ℕ) :
    morphicSeq isProlongable_sqSubst sqCoding k = true ↔ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2 := by
  rw [morphicSeq_apply, sqCoding_eq_true_iff, sqSubst_fixedPoint_eq_one_iff]

/-- Cobham's theorem: the 0-based `true`-fiber of `morphicSeq isProlongable_sqSubst sqCoding`
is the set `{n ^ 2 | n ≥ 1}` of positive squares. -/
theorem sqMorphic_fiberPos₀_true :
    List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true =
      {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2} := by
  ext k; simp only [List.mem_fiberPos₀, morphicSeq_sqSubst_eq_true_iff, Set.mem_ofPred_eq]

/-- Cobham's square sequence `morphicSeq isProlongable_sqSubst sqCoding` satisfies
`InfiniteWord.IsMorphic`. -/
theorem isMorphic_sqMorphic :
    InfiniteWord.IsMorphic (morphicSeq isProlongable_sqSubst sqCoding) :=
  isMorphic_morphicSeq isProlongable_sqSubst sqCoding

end FixedPointSquares

section TwoDimensionalSquareProduct

open scoped Pointwise

/-- The two-dimensional direct product substitution `μ = sqSubst × sqSubst` on `Fin 3 × Fin 3`. -/
@[expose] def sqProdGrid (p : Fin 3 × Fin 3) : List (List (Fin 3 × Fin 3)) :=
  directProdGrid sqSubst sqSubst p

/-- Definitional unfolding of `sqProdGrid`. -/
lemma sqProdGrid_def : sqProdGrid = directProdGrid sqSubst sqSubst := by rfl

lemma sqProdGrid_apply (p : Fin 3 × Fin 3) :
    sqProdGrid p = directProdGrid sqSubst sqSubst p := by rfl

/-- Rectangular `2 × 2` image `μ(00)` of `(0, 0)` under `sqProdGrid`. -/
theorem sqProdGrid_zero_zero : sqProdGrid (0, 0) = [[(0, 0), (0, 1)], [(1, 0), (1, 1)]] := by rfl

/-- Rectangular `2 × 3` image `μ(01)` of `(0, 1)` under `sqProdGrid`. -/
theorem sqProdGrid_zero_one :
    sqProdGrid (0, 1) = [[(0, 2), (0, 2), (0, 1)], [(1, 2), (1, 2), (1, 1)]] := by rfl

/-- Rectangular `2 × 1` image `μ(02)` of `(0, 2)` under `sqProdGrid`. -/
theorem sqProdGrid_zero_two : sqProdGrid (0, 2) = [[(0, 2)], [(1, 2)]] := by rfl

/-- Rectangular `3 × 2` image `μ(10)` of `(1, 0)` under `sqProdGrid`. -/
theorem sqProdGrid_one_zero :
    sqProdGrid (1, 0) = [[(2, 0), (2, 1)], [(2, 0), (2, 1)], [(1, 0), (1, 1)]] := by rfl

/-- Rectangular `3 × 3` image `μ(11)` of `(1, 1)` under `sqProdGrid`. -/
theorem sqProdGrid_one_one :
    sqProdGrid (1, 1) =
      [[(2, 2), (2, 2), (2, 1)], [(2, 2), (2, 2), (2, 1)], [(1, 2), (1, 2), (1, 1)]] := by rfl

/-- Rectangular `3 × 1` image `μ(12)` of `(1, 2)` under `sqProdGrid`. -/
theorem sqProdGrid_one_two : sqProdGrid (1, 2) = [[(2, 2)], [(2, 2)], [(1, 2)]] := by rfl

/-- Rectangular `1 × 2` image `μ(20)` of `(2, 0)` under `sqProdGrid`. -/
theorem sqProdGrid_two_zero : sqProdGrid (2, 0) = [[(2, 0), (2, 1)]] := by rfl

/-- Rectangular `1 × 3` image `μ(21)` of `(2, 1)` under `sqProdGrid`. -/
theorem sqProdGrid_two_one : sqProdGrid (2, 1) = [[(2, 2), (2, 2), (2, 1)]] := by rfl

/-- Rectangular `1 × 1` image `μ(22)` of `(2, 2)` under `sqProdGrid`. -/
theorem sqProdGrid_two_two : sqProdGrid (2, 2) = [[(2, 2)]] := by rfl

/-- Polynomial outer dimension `n ^ 2 + 1` of the `n`-th 2D iterate `μ^n(00)`. -/
theorem length_directProdIter_sqSubst (n : ℕ) :
    (directProdIter sqSubst sqSubst 0 0 n).length = n ^ 2 + 1 := by
  rw [length_directProdIter, sqSubst_iter_zero_length]

/-- Polynomial inner dimension `n ^ 2 + 1` of every column of `μ^n(00)`. -/
theorem length_getElem_directProdIter_sqSubst (n : ℕ) {i : ℕ}
    (hi : i < (directProdIter sqSubst sqSubst 0 0 n).length) :
    (directProdIter sqSubst sqSubst 0 0 n)[i].length = n ^ 2 + 1 := by
  rw [length_getElem_directProdIter, sqSubst_iter_zero_length]

/-- Convergence of the finite 2D iterates `μ^n(00)` (`directProdIter sqSubst sqSubst 0 0 n`) to the
infinite 2D fixed point `S` on all coordinates `i, j < n ^ 2 + 1`. -/
theorem prodArray_sqSubst_eq_directProdIter {n i j : ℕ} (hi : i < n ^ 2 + 1)
    (hj : j < n ^ 2 + 1) :
    prodArray (sqSubst.fixedPoint isProlongable_sqSubst)
        (sqSubst.fixedPoint isProlongable_sqSubst) i j =
      ((directProdIter sqSubst sqSubst 0 0 n)[i]'(
        (length_directProdIter_sqSubst n).symm ▸ hi))[j]'(
        (length_getElem_directProdIter_sqSubst n
          ((length_directProdIter_sqSubst n).symm ▸ hi)).symm ▸ hj) :=
  prodArray_fixedPoint_eq_directProdIter isProlongable_sqSubst isProlongable_sqSubst
    ((sqSubst_iter_zero_length n).symm ▸ hi) ((sqSubst_iter_zero_length n).symm ▸ hj)

/-- Non-primitivity of the 2D substitution `μ = sqSubst × sqSubst`: `(0, 0)` never appears in any
iterate `directProdIter sqSubst sqSubst 2 2 n` starting from `(2, 2)`. -/
theorem not_primitive_sqProd :
    ¬ ∃ n : ℕ, ∀ p q : Fin 3 × Fin 3,
      ∃ row ∈ directProdIter sqSubst sqSubst p.1 p.2 n, q ∈ row := by
  rintro ⟨n, hn⟩
  obtain ⟨row, hrow, hmem⟩ := hn (2, 2) (0, 0)
  rw [directProdIter_def, sqSubst_iter_two, List.map_singleton, List.map_singleton,
    List.mem_singleton] at hrow
  subst hrow; rw [List.mem_singleton] at hmem; exact absurd hmem (by decide)

/-- In the 2D fixed point `S`, the symbol `(1, 1)` occurs at `(i, j)` if and only if
`i = n ^ 2` and `j = m ^ 2` for some `n, m ≥ 1`. -/
theorem prodArray_sqSubst_eq_one_one_iff (i j : ℕ) :
    prodArray (sqSubst.fixedPoint isProlongable_sqSubst)
        (sqSubst.fixedPoint isProlongable_sqSubst) i j = (1, 1) ↔
      (∃ n ≥ 1, i = n ^ 2) ∧ (∃ m ≥ 1, j = m ^ 2) := by
  rw [prodArray_apply, Prod.mk.injEq, sqSubst_fixedPoint_eq_one_iff,
    sqSubst_fixedPoint_eq_one_iff]

/-- Sums of two positive squares `s = n ^ 2 + m ^ 2` (`n, m ≥ 1`) occur precisely as coordinate
sums `i + j` of `(1, 1)` positions in the 2D fixed point `S`. -/
theorem sumOfTwoSquares_eq_index_sum_one_one :
    {s : ℕ | ∃ n ≥ 1, ∃ m ≥ 1, s = n ^ 2 + m ^ 2} =
      {s : ℕ | ∃ i j : ℕ, s = i + j ∧
        prodArray (sqSubst.fixedPoint isProlongable_sqSubst)
          (sqSubst.fixedPoint isProlongable_sqSubst) i j = (1, 1)} := by
  ext s; simp only [Set.mem_ofPred_eq, prodArray_sqSubst_eq_one_one_iff]
  constructor
  · rintro ⟨n, hn, m, hm, rfl⟩; exact ⟨n ^ 2, m ^ 2, rfl, ⟨n, hn, rfl⟩, ⟨m, hm, rfl⟩⟩
  · rintro ⟨_, _, rfl, ⟨n, hn, rfl⟩, ⟨m, hm, rfl⟩⟩; exact ⟨n, hn, m, hm, rfl⟩

/-- The set `{n ^ 2 + m ^ 2 | n ≥ 1, m ≥ 1}` of sums of two positive squares equals `A + A` for
Cobham's morphic sequence `A = List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true`. -/
theorem sumOfTwoSquares_eq_morphicSeq_add :
    {s : ℕ | ∃ n ≥ 1, ∃ m ≥ 1, s = n ^ 2 + m ^ 2} =
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
        List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true := by
  rw [sqMorphic_fiberPos₀_true]; ext s; simp only [Set.mem_ofPred_eq, Set.mem_add]
  exact ⟨fun ⟨n, hn, m, hm, h⟩ ↦ ⟨n ^ 2, ⟨n, hn, rfl⟩, m ^ 2, ⟨m, hm, rfl⟩, h.symm⟩,
    fun ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨n, hn, m, hm, h.symm⟩⟩

/-- Two-dimensional antidiagonal theorem for sums of two positive squares: `s = n ^ 2 + m ^ 2`
(`n, m ≥ 1`) holds if and only if `(1, 1)` occurs on the `(s + 1)`-th 0-based antidiagonal of the
2D fixed point `prodArray (sqSubst.fixedPoint h) (sqSubst.fixedPoint h)`. -/
theorem sumOfTwoSquares_eq_diagWord₀ :
    {s : ℕ | ∃ n ≥ 1, ∃ m ≥ 1, s = n ^ 2 + m ^ 2} =
      {s : ℕ | ((1 : Fin 3), (1 : Fin 3)) ∈
        List.diagWord₀
          (prodArray (sqSubst.fixedPoint isProlongable_sqSubst)
            (sqSubst.fixedPoint isProlongable_sqSubst)) (s + 1)} := by
  rw [sumOfTwoSquares_eq_morphicSeq_add,
    fiberPos₀_morphicSeq_add_eq_of_singleton isProlongable_sqSubst 1 sqCoding true
      sqCoding_preimage_true]

/-- Outer dimension of `μ^4(00)` (`directProdIter sqSubst sqSubst 0 0 4`): `4 ^ 2 + 1 = 17`. -/
theorem length_sqProdIter_four : (directProdIter sqSubst sqSubst 0 0 4).length = 17 := by
  rw [length_directProdIter_sqSubst]; rfl

/-- Inner dimension of every column of `μ^4(00)`: `4 ^ 2 + 1 = 17`. -/
theorem length_getElem_sqProdIter_four {i : ℕ}
    (hi : i < (directProdIter sqSubst sqSubst 0 0 4).length) :
    (directProdIter sqSubst sqSubst 0 0 4)[i].length = 17 := by
  rw [length_getElem_directProdIter_sqSubst]; rfl

private lemma pos_sq_lt_seventeen_iff {i : ℕ} (hi : i < 17) :
    (∃ n ≥ 1, i = n ^ 2) ↔ ∃ n ∈ ({1, 2, 3, 4} : Set ℕ), i = n ^ 2 := by
  refine ⟨?_, fun ⟨n, hn, h⟩ ↦ ?_⟩
  · rintro ⟨n, hn, rfl⟩
    have hn4 : n ≤ 4 := by
      by_contra hgt; have := Nat.pow_le_pow_left (by omega : 5 ≤ n) 2; omega
    exact ⟨n, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; exact ⟨n, by omega, h⟩

/-- Complete `(1, 1)` locus of the `17 × 17` fourth iterate `μ^4(00)`: `(1, 1)` appears at `(i, j)`
if and only if `i = n ^ 2` and `j = m ^ 2` with `n, m ∈ {1, 2, 3, 4}`. -/
theorem getElem_sqProdIter_four_eq_one_one_iff {i j : ℕ}
    (hi : i < (directProdIter sqSubst sqSubst 0 0 4).length)
    (hj : j < (directProdIter sqSubst sqSubst 0 0 4)[i].length) :
    (directProdIter sqSubst sqSubst 0 0 4)[i][j] = (1, 1) ↔
      (∃ n ∈ ({1, 2, 3, 4} : Set ℕ), i = n ^ 2) ∧
        (∃ m ∈ ({1, 2, 3, 4} : Set ℕ), j = m ^ 2) := by
  have hi17 : i < 17 := by rw [length_sqProdIter_four] at hi; exact hi
  have hj17 : j < 17 := by rw [length_getElem_sqProdIter_four hi] at hj; exact hj
  rw [← prodArray_sqSubst_eq_directProdIter hi17 hj17, prodArray_sqSubst_eq_one_one_iff,
    pos_sq_lt_seventeen_iff hi17, pos_sq_lt_seventeen_iff hj17]

/-- Positive witness: `2 = 1 ^ 2 + 1 ^ 2` belongs to `A + A` for Cobham's square sequence. -/
theorem two_mem_sqMorphic_add :
    2 ∈ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true := by
  rw [← sumOfTwoSquares_eq_morphicSeq_add, Set.mem_ofPred_eq]; exact ⟨1, le_rfl, 1, le_rfl, rfl⟩

/-- Positive witness: `5 = 1 ^ 2 + 2 ^ 2` belongs to `A + A` for Cobham's square sequence. -/
theorem five_mem_sqMorphic_add :
    5 ∈ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true := by
  rw [← sumOfTwoSquares_eq_morphicSeq_add, Set.mem_ofPred_eq]
  exact ⟨1, le_rfl, 2, by decide, rfl⟩

/-- Positive witness: `25 = 3 ^ 2 + 4 ^ 2` belongs to `A + A` for Cobham's square sequence. -/
theorem twenty_five_mem_sqMorphic_add :
    25 ∈ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true := by
  rw [← sumOfTwoSquares_eq_morphicSeq_add, Set.mem_ofPred_eq]
  exact ⟨3, by decide, 4, by decide, rfl⟩

private lemma notMem_sqMorphic_add_of_le_seven {s : ℕ} (hs : s ≤ 7) (hne2 : s ≠ 2)
    (hne5 : s ≠ 5) :
    s ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true := by
  rw [← sumOfTwoSquares_eq_morphicSeq_add, Set.mem_ofPred_eq]
  rintro ⟨n, hn, m, hm, rfl⟩
  have hn2 : n ≤ 2 := by
    by_contra hgt; have := Nat.pow_le_pow_left (by omega : 3 ≤ n) 2; omega
  have hm2 : m ≤ 2 := by
    by_contra hgt; have := Nat.pow_le_pow_left (by omega : 3 ≤ m) 2; omega
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;>
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> omega

/-- Exclusion witness: `0 ∉ A + A` since `A = {n ^ 2 | n ≥ 1}` consists of positive squares. -/
theorem zero_notMem_sqMorphic_add :
    0 ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true :=
  notMem_sqMorphic_add_of_le_seven (by decide) (by decide) (by decide)

/-- Exclusion witness: `1 ∉ A + A` for sums of two positive squares. -/
theorem one_notMem_sqMorphic_add :
    1 ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true :=
  notMem_sqMorphic_add_of_le_seven (by decide) (by decide) (by decide)

/-- Exclusion witness: `3 ∉ A + A` for sums of two positive squares. -/
theorem three_notMem_sqMorphic_add :
    3 ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true :=
  notMem_sqMorphic_add_of_le_seven (by decide) (by decide) (by decide)

/-- Exclusion witness: `6 ∉ A + A` for sums of two positive squares. -/
theorem six_notMem_sqMorphic_add :
    6 ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true :=
  notMem_sqMorphic_add_of_le_seven (by decide) (by decide) (by decide)

/-- Exclusion witness: `7 ∉ A + A` for sums of two positive squares. -/
theorem seven_notMem_sqMorphic_add :
    7 ∉ List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true +
      List.fiberPos₀ (morphicSeq isProlongable_sqSubst sqCoding) true :=
  notMem_sqMorphic_add_of_le_seven (by decide) (by decide) (by decide)

end TwoDimensionalSquareProduct

end Papers.arxiv_2105_04959
