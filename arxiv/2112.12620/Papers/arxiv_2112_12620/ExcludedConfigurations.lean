module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.SmallFields
public import Papers.arxiv_2112_12620.SolutionCounting
public import Papers.arxiv_2112_12620.TheoremA

import Mathlib.Tactic.Linarith

/-!
# Excluded Affine Configurations, Supersaturation Corollaries, and Domain Benchmarks

This module combines Theorem A (`TheoremA`), Theorem B (`SmallFields`), affine-copy duality
(`AffineCopies`), and quantitative supersaturation (`SolutionCounting`) to formalize Corollary C,
Corollary D, the Section 8 tame supersaturation corollary, the four-term arithmetic progression
system in relation to the Section 8 open problem, and intended-domain non-vacuity benchmarks over
`ZMod 5` for Dion Gijswijt, *Excluding affine configurations over a finite field*
(`arXiv:2112.12620`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12620.exists_exp_bound_avoiding_affineCopy_of_card_lt_four`,
  `Papers.arxiv_2112_12620.exists_exp_bound_avoiding_affineCopy_of_set_union_affineIndependent`,
  `Papers.arxiv_2112_12620.exists_exp_bound_avoiding_affineCopy_of_index_union`,
  `Papers.arxiv_2112_12620.cor_mainC`,
  `Papers.arxiv_2112_12620.cor_mainC_forall_nat`: Corollary C exponential density bounds for
  subsets `S ⊆ F^n` avoiding affine copies of a finite configuration `z`.
- `Papers.arxiv_2112_12620.exists_solutions_supersat_of_isTame`,
  `Papers.arxiv_2112_12620.cor_mainD`: Section 8 tame supersaturation corollary and Corollary D
  quantitative supersaturation under either tameness or `|F| < 4`.
- `Papers.arxiv_2112_12620.fourAPMatrix_isRowBalanced_rank_not_isTame`,
  `Papers.arxiv_2112_12620.fourAPMatrix_temperate_of_all_balanced_temperate`: properties of the
  `2 × 4` four-term arithmetic progression matrix over any field `F` and reduction of the Section 8
  open problem to four-term arithmetic progressions.
- `Papers.arxiv_2112_12620.parabolaConfigZMod5_excluded_and_supersat`,
  `Papers.arxiv_2112_12620.blockElimMatrix_parabolaSystemZMod5_temperate`: joint intended-domain
  instantiations on the `2 × 5` parabola system over `ZMod 5` and its `3 × 6` equality-eliminated
  extension.

## Source correspondence

- Section 1, Corollary C (lines 232–234) and Section 7, Proof of Corollary C
  (lines 1107–1111): `exists_exp_bound_avoiding_affineCopy_of_card_lt_four`,
  `exists_exp_bound_avoiding_affineCopy_of_set_union_affineIndependent`,
  `exists_exp_bound_avoiding_affineCopy_of_index_union`, `cor_mainC`, `cor_mainC_forall_nat`.
- Section 1, Corollary D (lines 226–228) and Section 8, Concluding corollary
  (lines 1117–1122): `exists_solutions_supersat_of_isTame`, `cor_mainD`.
- Section 8, Open problem and 4-AP remark (lines 1126–1129):
  `fourAPMatrix_isRowBalanced_rank_not_isTame`,
  `fourAPMatrix_temperate_of_all_balanced_temperate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Corollary C: Exponential Density Bounds for Excluded Affine Configurations -/

/-- When `|F| < 4`, every subset `S ⊆ F^n` avoiding affine copies of any tuple
`z : Fin k → (Fin d → F)` has exponentially small density `|S| = O(|F|^{(1 - δ) n})`. -/
theorem exists_exp_bound_avoiding_affineCopy_of_card_lt_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F < 4) {k d : ℕ} (z : Fin k → (Fin d → F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  obtain ⟨_, A, hA⟩ := exists_isRowBasisOfAnnBal z
  exact exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate hA
    (isTemperate_of_card_lt_four hq hA.isRowBalanced hA.rank_eq)

/-- Point-set union case of Corollary C: if `z : Fin k → (Fin d → F)` is injective and for every
`i : Fin k` the point set `Set.range z` is the union of two affinely independent subsets both
containing `z i`, then subsets `S ⊆ F^n` avoiding affine copies of `z` have exponentially small
density. -/
theorem exists_exp_bound_avoiding_affineCopy_of_set_union_affineIndependent
    {F : Type*} [Field F] [Fintype F] {k d : ℕ} {z : Fin k → (Fin d → F)}
    (hz : Function.Injective z)
    (hcov : ∀ i : Fin k, ∃ P₁ P₂ : Set (Fin d → F),
      P₁ ∪ P₂ = Set.range z ∧ z i ∈ P₁ ∧ z i ∈ P₂ ∧
        AffineIndependent F ((↑) : P₁ → (Fin d → F)) ∧
        AffineIndependent F ((↑) : P₂ → (Fin d → F))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  obtain ⟨_, A, hA⟩ := exists_isRowBasisOfAnnBal z
  have htame : IsTame A := isTame_of_isRowBasisOfAnnBal_of_set_union_affineIndependent hz hA hcov
  exact exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate hA
    (isTemperate_of_isTame htame hA.isRowBalanced)

/-- Index-finset union case of Corollary C: if `z : Fin k → (Fin d → F)` is injective and for every
`i : Fin k` the index set `Finset.univ` is the union of two subsets `I₁, I₂` containing `i` on
which `z` is affinely independent, then subsets `S ⊆ F^n` avoiding affine copies of `z` have
exponentially small density. -/
theorem exists_exp_bound_avoiding_affineCopy_of_index_union {F : Type*} [Field F] [Fintype F]
    {k d : ℕ} {z : Fin k → (Fin d → F)} (hz : Function.Injective z)
    (hcov : ∀ i : Fin k, ∃ I₁ I₂ : Finset (Fin k),
      i ∈ I₁ ∧ i ∈ I₂ ∧ I₁ ∪ I₂ = Finset.univ ∧
        AffineIndependent F (fun j : I₁ ↦ z j.1) ∧
        AffineIndependent F (fun j : I₂ ↦ z j.1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  obtain ⟨_, A, hA⟩ := exists_isRowBasisOfAnnBal z
  have htame : IsTame A := isTame_of_isRowBasisOfAnnBal_of_union_affineIndependent hz hA hcov
  exact exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate hA
    (isTemperate_of_isTame htame hA.isRowBalanced)

/-- **Corollary C** (`main.tex:232-234`): let `z₀, ..., z_{k-1} ∈ F^d` be
distinct (`Function.Injective z`). Suppose either `|F| < 4` or for every `i : Fin k` the point
set `Set.range z` is the union of two affinely independent subsets both containing `z i`. Then
every subset `S ⊆ F^n` containing no affine copy of `z` satisfies `|S| ≤ C · |F|^{(1 - δ) n}` for
all sufficiently large `n`. -/
theorem cor_mainC {F : Type*} [Field F] [Fintype F] {k d : ℕ} {z : Fin k → (Fin d → F)}
    (hz : Function.Injective z)
    (hcond : Fintype.card F < 4 ∨ ∀ i : Fin k, ∃ P₁ P₂ : Set (Fin d → F),
      P₁ ∪ P₂ = Set.range z ∧ z i ∈ P₁ ∧ z i ∈ P₂ ∧
        AffineIndependent F ((↑) : P₁ → (Fin d → F)) ∧
        AffineIndependent F ((↑) : P₂ → (Fin d → F))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  rcases hcond with hq | hcov
  · exact exists_exp_bound_avoiding_affineCopy_of_card_lt_four hq z
  · exact exists_exp_bound_avoiding_affineCopy_of_set_union_affineIndependent hz hcov

/-- Threshold-free `∀ n : ℕ` form of `cor_mainC` with `δ ∈ Set.Ioc (0 : ℝ) 1`. -/
theorem cor_mainC_forall_nat {F : Type*} [Field F] [Fintype F] {k d : ℕ}
    {z : Fin k → (Fin d → F)} (hz : Function.Injective z)
    (hcond : Fintype.card F < 4 ∨ ∀ i : Fin k, ∃ P₁ P₂ : Set (Fin d → F),
      P₁ ∪ P₂ = Set.range z ∧ z i ∈ P₁ ∧ z i ∈ P₂ ∧
        AffineIndependent F ((↑) : P₁ → (Fin d → F)) ∧
        AffineIndependent F ((↑) : P₂ → (Fin d → F))) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, n₀, hbound⟩ := cor_mainC hz hcond
  let δ : ℝ := min δ₀ 1
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let C : ℝ := max C₀ ((Fintype.card F : ℝ) ^ n₀)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨δ, ⟨lt_min hδ₀ zero_lt_one, min_le_right δ₀ 1⟩, C, hC_pos, fun n S hS ↦ ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · have hexp : (1 - δ₀) * (n : ℝ) ≤ (1 - δ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ₀ 1) 1) (Nat.cast_nonneg n)
    have hrpow : (Fintype.card F : ℝ) ^ ((1 - δ₀) * (n : ℝ)) ≤
        (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq1 hexp
    exact (hbound n hn S hS).trans (mul_le_mul (le_max_left _ _) hrpow
      (Real.rpow_nonneg (zero_le_one.trans hq1) _) hC_pos.le)
  · have hScard_nat : S.card ≤ Fintype.card F ^ n₀ := by
      calc S.card ≤ Fintype.card (Fin n → F) := S.card_le_univ
        _ = Fintype.card F ^ n := by simp
        _ ≤ Fintype.card F ^ n₀ := Nat.pow_le_pow_right Fintype.card_pos hn.le
    have hScard : (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n₀ := by
      rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hScard_nat
    have hone_le : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
      Real.one_le_rpow hq1 (mul_nonneg (sub_nonneg.mpr (min_le_right δ₀ 1)) (Nat.cast_nonneg n))
    calc (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n₀ := hScard
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hone_le hC_pos.le

/-! ### 2. Corollary D and Section 8 Supersaturation Corollary -/

/-- **Section 8 Corollary (`main.tex:1117-1122`)**: if `A : Matrix (Fin m) (Fin k) F` is tame and
row-balanced over a finite field `F`, then there exist `δ > 0` and `C > 0` such that for every
`δ' ∈ (0, δ)`, every sufficiently large `n` and subset `S ⊆ F^n` with `|S| ≥ |F|^{(1 - δ') n}`
contains `Ω(|F|^{(k - m - C δ') n})` generic-rank solutions and total solutions to `A xᵀ = 0`. -/
theorem exists_solutions_supersat_of_isTame {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hbal : IsRowBalanced A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ' ∈ Set.Ioo 0 δ,
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ) →
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsRankGeFinset A S (k - m)).card : ℝ) ∧
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsFinset A S).card : ℝ) :=
  (isTemperate_of_isTame htame hbal).exists_solutions_supersat hbal htame.rank_eq

/-- **Corollary D (`main.tex:226-228`)**: if a full-row-rank row-balanced
system `A : Matrix (Fin m) (Fin k) F` over a finite field `F` is either tame or satisfies
`|F| < 4`, then there exist `δ > 0` and `C > 0` such that for all `δ' ∈ (0, δ)`, any sufficiently
large `n` and subset `S ⊆ F^n` with `|S| ≥ |F|^{(1 - δ') n}` contains
`Ω(|F|^{(k - m - C δ') n})` generic-rank solutions and total solutions to `A xᵀ = 0`. -/
theorem cor_mainD {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m)
    (hcond : IsTame A ∨ Fintype.card F < 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ' ∈ Set.Ioo 0 δ,
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ) →
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsRankGeFinset A S (k - m)).card : ℝ) ∧
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsFinset A S).card : ℝ) := by
  have htemp : IsTemperate A := by
    rcases hcond with htame | hq
    · exact isTemperate_of_isTame htame hbal
    · exact isTemperate_of_card_lt_four hq hbal hrank
  exact htemp.exists_solutions_supersat hbal hrank

/-! ### 3. Section 8 Open Problem and Intended-Domain Non-Vacuity Benchmarks -/

/-- Over any field `F`, the `2 × 4` four-term arithmetic progression matrix `fourAPMatrix F` is
row-balanced and of full row rank `2`, yet never tame (as `4 < 2 · 2 + 1`). -/
theorem fourAPMatrix_isRowBalanced_rank_not_isTame (F : Type*) [Field F] :
    IsRowBalanced (fourAPMatrix F) ∧
      (fourAPMatrix F).rank = 2 ∧
      ¬ IsTame (fourAPMatrix F) := by
  have hbal : IsRowBalanced (fourAPMatrix F) := fun i ↦ by
    fin_cases i
    · simp only [Fin.sum_univ_four, fourAPMatrix_apply]
      norm_num
    · simp only [Fin.sum_univ_four, fourAPMatrix_apply]
      norm_num
  have hrank : (fourAPMatrix F).rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hli : LinearIndependent F (fourAPMatrix F).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hg 0
      have h1 : g 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hg 3
      intro i
      fin_cases i <;> assumption
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have hnot_tame : ¬ IsTame (fourAPMatrix F) := fun htame ↦ by
    have h := (htame.rank_eq_and_two_mul_add_one_le (by decide : 1 ≤ 2)).2
    omega
  exact ⟨hbal, hrank, hnot_tame⟩

/-- Over any finite field `F`, a positive answer to the Section 8 open problem (`IsTemperate` for
all full-row-rank balanced systems over `F`) implies that the non-tame four-term arithmetic
progression system `fourAPMatrix F` is temperate (and also moderate when `(2 : F) ≠ 0` and
`(3 : F) ≠ 0`, e.g. over `ZMod p` for prime `p ≥ 5`). -/
theorem fourAPMatrix_temperate_of_all_balanced_temperate (F : Type*) [Field F] [Fintype F]
    (hopen : ∀ {m k : ℕ} (A : Matrix (Fin m) (Fin k) F),
      IsRowBalanced A → A.rank = m → IsTemperate A) :
    IsTemperate (fourAPMatrix F) ∧
      ((2 : F) ≠ 0 → (3 : F) ≠ 0 → IsModerate (fourAPMatrix F)) := by
  obtain ⟨hbal, hrank, -⟩ := fourAPMatrix_isRowBalanced_rank_not_isTame F
  have htemp : IsTemperate (fourAPMatrix F) := hopen (fourAPMatrix F) hbal hrank
  refine ⟨htemp, fun h2 h3 ↦ htemp.isModerate fun j₁ j₂ hne hmem ↦ ?_⟩
  let z : Fin 4 → (Fin 1 → F) := fun j _ ↦ (j.1 : F)
  have hz_sol : IsSolution (fourAPMatrix F) z := fun i ↦ funext fun _ ↦ by
    fin_cases i <;> simp [Fin.sum_univ_four, z]; norm_num
  have hz_ann : Pi.single j₁ (1 : F) - Pi.single j₂ 1 ∈ annBal z :=
    (rowSpace_le_annBal_iff_isSolution hbal).mpr hz_sol hmem
  have hcomb := (mem_annBal_iff.mp hz_ann).1
  have heq : (j₁.1 : F) = (j₂.1 : F) := by
    have hcomb0 := congr_fun hcomb 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, z] at hcomb0
    exact sub_eq_zero.mp hcomb0
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp at heq
  all_goals
    first
    | exact absurd rfl hne
    | exact one_ne_zero (by linear_combination heq)
    | exact one_ne_zero (by linear_combination -heq)
    | exact h2 (by linear_combination heq)
    | exact h2 (by linear_combination -heq)
    | exact h3 (by linear_combination heq)
    | exact h3 (by linear_combination -heq)

/-- **Intended-domain joint non-vacuity benchmark (`q = 5 ≥ 4`, `m = 2`, `k = 5`)**: the five-point
parabola configuration `parabolaConfigZMod5` and its `2 × 5` tame row-balanced annihilator system
`parabolaSystemZMod5` over `ZMod 5` simultaneously satisfy Theorem A (`IsTemperate`, `IsModerate`),
Corollary C (exponential density decay avoiding affine copies of `parabolaConfigZMod5`), and
Corollary D (quantitative supersaturation realized on an explicit nonempty universe `Fin n → ZMod 5`
of dimension `n = max n₁ 1`). -/
theorem parabolaConfigZMod5_excluded_and_supersat :
    IsRowBalanced parabolaSystemZMod5 ∧
      parabolaSystemZMod5.rank = 2 ∧
      IsTame parabolaSystemZMod5 ∧
      IsTemperate parabolaSystemZMod5 ∧
      IsModerate parabolaSystemZMod5 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ S : Finset (Fin n → ZMod 5),
          ¬ HasAffineCopyIn parabolaConfigZMod5 S →
            (S.card : ℝ) ≤ C * (5 : ℝ) ^ ((1 - δ) * (n : ℝ))) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ' ∈ Set.Ioo 0 δ,
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n : ℕ, 1 ≤ n ∧
          c₀ * (5 : ℝ) ^ ((3 - C * δ') * (n : ℝ)) ≤
            ((solutionsRankGeFinset parabolaSystemZMod5
              (Finset.univ : Finset (Fin n → ZMod 5)) 3).card : ℝ)) := by
  have hbal := isRowBalanced_parabolaSystemZMod5
  have hrank := rank_parabolaSystemZMod5
  have htame := isTame_parabolaSystemZMod5
  have htemp : IsTemperate parabolaSystemZMod5 := isTemperate_of_isTame htame hbal
  have hmod : IsModerate parabolaSystemZMod5 := htame.isModerate hbal
  have hcorC : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ S : Finset (Fin n → ZMod 5), ¬ HasAffineCopyIn parabolaConfigZMod5 S →
        (S.card : ℝ) ≤ C * (5 : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
    simpa [ZMod.card 5] using cor_mainC parabolaConfigZMod5_injective
      (Or.inr parabolaConfigZMod5_union_affineIndependent)
  obtain ⟨δ, hδ, C, hC, hsat⟩ := cor_mainD hbal hrank (Or.inl htame)
  have hcorD_wit : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ' ∈ Set.Ioo 0 δ,
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n : ℕ, 1 ≤ n ∧
        c₀ * (5 : ℝ) ^ ((3 - C * δ') * (n : ℝ)) ≤
          ((solutionsRankGeFinset parabolaSystemZMod5
            (Finset.univ : Finset (Fin n → ZMod 5)) 3).card : ℝ) := by
    refine ⟨δ, hδ, C, hC, fun δ' hδ' ↦ ?_⟩
    obtain ⟨c₀, hc₀, n₁, hbound⟩ := hsat δ' hδ'
    let n : ℕ := max n₁ 1
    have huniv : (Fintype.card (ZMod 5) : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤
        ((Finset.univ : Finset (Fin n → ZMod 5)).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card 5, Nat.cast_pow, ← Real.rpow_natCast]
      have hpos : 0 ≤ δ' * (n : ℝ) := mul_nonneg hδ'.1.le (Nat.cast_nonneg n)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlow := (hbound n (le_max_left n₁ 1) Finset.univ huniv).1
    refine ⟨c₀, hc₀, n, le_max_right n₁ 1, ?_⟩
    rw [ZMod.card 5] at hlow
    have hsub : ((5 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - C * δ' = 3 - C * δ' := by norm_num
    rw [hsub] at hlow
    simpa using hlow
  exact ⟨hbal, hrank, htame, htemp, hmod, hcorC, hcorD_wit⟩

/-- Applying the Section 1 variable-equality block elimination (`blockElimMatrix`) to
`parabolaSystemZMod5` yields a concrete `3 × 6` row-balanced system over `ZMod 5` that is not
moderate (it implies `x₀ - x₁ = 0`) yet remains temperate (`IsTemperate`). -/
theorem blockElimMatrix_parabolaSystemZMod5_temperate :
    IsRowBalanced (blockElimMatrix parabolaSystemZMod5) ∧
      IsTemperate (blockElimMatrix parabolaSystemZMod5) ∧
      ¬ IsModerate (blockElimMatrix parabolaSystemZMod5) := by
  have hbal : IsRowBalanced (blockElimMatrix parabolaSystemZMod5) :=
    isRowBalanced_blockElimMatrix_iff.mpr isRowBalanced_parabolaSystemZMod5
  have htemp : IsTemperate (blockElimMatrix parabolaSystemZMod5) :=
    (isTemperate_blockElimMatrix_iff parabolaSystemZMod5).mpr
      (isTemperate_of_isTame isTame_parabolaSystemZMod5 isRowBalanced_parabolaSystemZMod5)
  have hnot_mod : ¬ IsModerate (blockElimMatrix parabolaSystemZMod5) := by
    rintro ⟨δ, hδ, C, hC, n₀, hbound⟩
    have hmem : Pi.single (0 : Fin 6) (1 : ZMod 5) - Pi.single 1 1 ∈
        rowSpace (blockElimMatrix parabolaSystemZMod5) := by
      rw [rowSpace_def]
      refine Submodule.subset_span ⟨0, ?_⟩
      decide
    have hno : ∀ n : ℕ, ¬ HasShapeSolutionIn (blockElimMatrix parabolaSystemZMod5)
        (Finset.univ : Finset (Fin n → ZMod 5)) := fun n ⟨x, _, hx_shape⟩ ↦
      not_isShapeSolution_of_single_sub_single_mem_rowSpace (by decide : (0 : Fin 6) ≠ 1) hmem x
        hx_shape
    have hgt1 : (1 : ℝ) < (5 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
    let η : ℝ := (5 : ℝ) ^ δ - 1
    have hη : 0 < η := sub_pos.mpr hgt1
    let N : ℕ := max n₀ (Nat.ceil (C / η) + 1)
    have hC_lt : C < (5 : ℝ) ^ (δ * (N : ℝ)) := by
      have hceil : C / η < (N : ℝ) := by
        have h1 : C / η ≤ (Nat.ceil (C / η) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (C / η) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right n₀ _
        linarith
      have hmul : C < (N : ℝ) * η := (div_lt_iff₀ hη).mp hceil
      have hpow : 1 + (N : ℝ) * η ≤ (5 : ℝ) ^ (δ * (N : ℝ)) := by
        have hind : ∀ t : ℕ, 1 + (t : ℝ) * η ≤ (1 + η) ^ t := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih =>
            have hm := mul_le_mul_of_nonneg_right ih (by linarith [hη] : (0 : ℝ) ≤ 1 + η)
            have hsq : 0 ≤ (t : ℝ) * (η * η) := by positivity
            push_cast
            rw [pow_succ]
            linarith [show (1 + (t : ℝ) * η) * (1 + η) =
              1 + ((t : ℝ) + 1) * η + (t : ℝ) * (η * η) by ring]
        calc 1 + (N : ℝ) * η ≤ (1 + η) ^ N := hind N
          _ = ((5 : ℝ) ^ δ) ^ N := by simp [η]
          _ = (5 : ℝ) ^ (δ * (N : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      linarith
    have hbd := hbound N (le_max_left _ _) (Finset.univ : Finset (Fin N → ZMod 5)) (hno N)
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card 5, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat] at hbd
    have hsplit : (5 : ℝ) ^ (N : ℝ) =
        (5 : ℝ) ^ (δ * (N : ℝ)) * (5 : ℝ) ^ ((1 - δ) * (N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hpos_rhs : 0 < (5 : ℝ) ^ ((1 - δ) * (N : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul_lt := mul_lt_mul_of_pos_right hC_lt hpos_rhs
    linarith
  exact ⟨hbal, htemp, hnot_mod⟩

end Papers.arxiv_2112_12620
