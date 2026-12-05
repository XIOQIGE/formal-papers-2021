module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automating John P. D'Angelo's method to study Complete Polynomial Sequences",
   arXiv:2111.02832, https://arxiv.org/abs/2111.02832. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.CompleteSequence.Multiplicity
public import PaperLib.NumberTheory.Additive.CompleteSequence.Polynomial
public import Mathlib.Order.Bounds.Defs

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for D'Angelo's Method on Complete Polynomial Sequences (`arXiv:2111.02832`)

Formalizes the foundational definitions and finiteness properties from Shalosh B. Ekhad and
Doron Zeilberger, *Automating John P. D'Angelo's method to study Complete Polynomial Sequences*
(`main.tex`, `arXiv:2111.02832`):

- `Papers.arxiv_2111_02832.distinctWaysFrom`: the number of distinct-value subset-sum
  representations of `n : ℕ` using values of an integer-valued polynomial `f` at indices `j ≥ j₀`.
- `Papers.arxiv_2111_02832.IsRepresentableAtLeast`: D'Angelo's inductive predicate `S(y)`
  stating that `y` is representable as a sum of distinct values of `f(j)` (`j ≥ j₀`) in at
  least `C` ways.
- `Papers.arxiv_2111_02832.exceptionalSet`,
  `Papers.arxiv_2111_02832.largestExceptionalValue`: the exceptional set
  `{n | ¬ IsRepresentableAtLeast f j₀ C n}` and the largest exceptional integer `λ_{j₀, C}(p)`,
  proved finite and bounded above under Graham's completeness conditions.
- `Papers.arxiv_2111_02832.monomialIntValued` and `Papers.arxiv_2111_02832.binomialSeqPoly`:
  the monomial family `j ↦ j ^ k` and binomial-coefficient family `j ↦ Nat.choose (j + k) k`
  studied in the paper.

## Main declarations

- `Papers.arxiv_2111_02832.distinctWaysFrom`, `Papers.arxiv_2111_02832.distinctWaysFrom_def`,
  `Papers.arxiv_2111_02832.distinctWaysFrom_eq_subsetSumCount`,
  `Papers.arxiv_2111_02832.distinctWaysFrom_eq_coeff_genFun`,
  `Papers.arxiv_2111_02832.distinctWaysFrom_zero_eq_one`,
  `Papers.arxiv_2111_02832.distinctWaysFrom_shift_zero_pos_iff`
- `Papers.arxiv_2111_02832.IsRepresentableAtLeast`,
  `Papers.arxiv_2111_02832.isRepresentableAtLeast_def`,
  `Papers.arxiv_2111_02832.isRepresentableAtLeast_iff`,
  `Papers.arxiv_2111_02832.isRepresentableAtLeast_iff_coeff_genFun`
- `Papers.arxiv_2111_02832.exceptionalSet`, `Papers.arxiv_2111_02832.bddAbove_exceptionalSet`,
  `Papers.arxiv_2111_02832.finite_exceptionalSet`,
  `Papers.arxiv_2111_02832.largestExceptionalValue`,
  `Papers.arxiv_2111_02832.largestExceptionalValue_eq_iff`
- `Papers.arxiv_2111_02832.monomialIntValued`, `Papers.arxiv_2111_02832.binomialSeqPoly`

## Source correspondence

- `main.tex` (Introduction, Inputs/Outputs, Step 1, `S(y)`):
  - Representation count & generating function `[q^n] ∏_{j=j₀}^∞ (1 + q^{p(j)})`:
    `distinctWaysFrom`, `distinctWaysFrom_eq_coeff_genFun`.
  - Predicate `S(y)` ("`y` is representable as a sum of distinct values of `p(j)` for `j ≥ j₀` in
    at least `C` different ways"): `IsRepresentableAtLeast`.
  - Largest exceptional value `λ_{j₀, C}(p)`: `largestExceptionalValue`,
    `largestExceptionalValue_eq_iff`.
  - Polynomial families `j^k` and `Nat.choose (j + k) k`: `monomialIntValued`, `binomialSeqPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02832

open Polynomial PaperLib PaperLib.Polynomial

/-! ### 1. Distinct-Value Representation Count and Generating Function -/

/-- The number of ways to represent `n : ℕ` as a sum of distinct values of `f(j)` for `j ≥ j₀`,
defined via `Nat.distinctValueSumCount (Polynomial.polyNatSeq f j₀) n`. -/
noncomputable def distinctWaysFrom (f : intValued ℤ ℚ) (j₀ n : ℕ) : ℕ :=
  Nat.distinctValueSumCount (polyNatSeq f j₀) n

/-- Definitional unfolding of `distinctWaysFrom`. -/
theorem distinctWaysFrom_def (f : intValued ℤ ℚ) (j₀ n : ℕ) :
    distinctWaysFrom f j₀ n = Nat.distinctValueSumCount (polyNatSeq f j₀) n :=
  rfl

private lemma polyNatSeq_injective_of_strictMonoOn {f : intValued ℤ ℚ} {j₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ))) :
    Function.Injective (polyNatSeq f j₀) := by
  intro i₁ i₂ heq
  have h1 : 0 ≤ evalInt f ((j₀ + i₁ : ℕ) : ℤ) := hnonneg (j₀ + i₁) (Nat.le_add_right j₀ i₁)
  have h2 : 0 ≤ evalInt f ((j₀ + i₂ : ℕ) : ℤ) := hnonneg (j₀ + i₂) (Nat.le_add_right j₀ i₂)
  have hcast : ((polyNatSeq f j₀ i₁ : ℕ) : ℤ) = ((polyNatSeq f j₀ i₂ : ℕ) : ℤ) :=
    congrArg Nat.cast heq
  simp only [polyNatSeq_apply, ← Nat.cast_add, Int.toNat_of_nonneg h1,
    Int.toNat_of_nonneg h2] at hcast
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (by omega : ((j₀ + i₁ : ℕ) : ℤ) < ((j₀ + i₂ : ℕ) : ℤ))).ne hcast
  · exact (hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (by omega : ((j₀ + i₂ : ℕ) : ℤ) < ((j₀ + i₁ : ℕ) : ℤ))).ne hcast.symm

/-- When `evalInt f` is nonnegative and strictly increasing on `{z : ℤ | j₀ ≤ z}`, distinct-value
multiplicity coincides with index-subset multiplicity `Nat.subsetSumCount (polyNatSeq f j₀) n`. -/
theorem distinctWaysFrom_eq_subsetSumCount {f : intValued ℤ ℚ} {j₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ))) (n : ℕ) :
    distinctWaysFrom f j₀ n = Nat.subsetSumCount (polyNatSeq f j₀) n :=
  (Nat.subsetSumCount_eq_distinctValueSumCount
    (polyNatSeq_injective_of_strictMonoOn hnonneg hmono) n).symm

/-- When `deg f ≥ 1`, `lc(f) > 0`, and `evalInt f` is nonnegative and strictly increasing on
`{z : ℤ | j₀ ≤ z}`, `distinctWaysFrom f j₀ n` equals the `n`-th coefficient of the formal
generating product `∏_{k=0}^∞ (1 + X^{f(j₀ + k)})` in `PowerSeries ℤ`. -/
theorem distinctWaysFrom_eq_coeff_genFun {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) {j₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ))) (n : ℕ) :
    (distinctWaysFrom f j₀ n : ℤ) =
      PowerSeries.coeff n (Nat.subsetSumGenFun (polyNatSeq f j₀)) := by
  have htend : Filter.Tendsto (polyNatSeq f j₀) Filter.atTop Filter.atTop := by
    have hcomp := tendsto_evalInt_atTop hd hlc
    rw [Filter.tendsto_atTop_atTop] at hcomp ⊢
    intro b
    obtain ⟨N, hN⟩ := hcomp (b : ℤ)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN (j₀ + k) (by omega)
    have h2 : 0 ≤ evalInt f ((j₀ + k : ℕ) : ℤ) := hnonneg (j₀ + k) (Nat.le_add_right j₀ k)
    have hcast : ((polyNatSeq f j₀ k : ℕ) : ℤ) = evalInt f ((j₀ + k : ℕ) : ℤ) := by
      simp only [polyNatSeq_apply, ← Nat.cast_add, Int.toNat_of_nonneg h2]
    exact_mod_cast (show (b : ℤ) ≤ ((polyNatSeq f j₀ k : ℕ) : ℤ) by rw [hcast]; exact h1)
  rw [distinctWaysFrom_eq_subsetSumCount hnonneg hmono n, Nat.coeff_subsetSumGenFun htend n]

/-- If `0 < evalInt f j` for all `j ≥ j₀`, then `0` has a unique representation (the empty sum),
so `distinctWaysFrom f j₀ 0 = 1`. -/
theorem distinctWaysFrom_zero_eq_one {f : intValued ℤ ℚ} {j₀ : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f j) :
    distinctWaysFrom f j₀ 0 = 1 := by
  have hpos_seq : ∀ k : ℕ, 0 < polyNatSeq f j₀ k := fun k ↦ by
    rw [polyNatSeq_apply, ← Nat.cast_add]
    exact Int.pos_iff_toNat_pos.mp (hpos (j₀ + k) (Nat.le_add_right j₀ k))
  have hfin : Finite (Nat.distinctValueSumSet (polyNatSeq f j₀) 0) :=
    (Nat.finite_distinctValueSumSet_of_pos hpos_seq 0).to_subtype
  rw [distinctWaysFrom_def, Nat.distinctValueSumCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨∅, by simp⟩, fun ⟨V, hV⟩ ↦ Subtype.ext ?_⟩
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨hVrange, hsum⟩ := Nat.mem_distinctValueSumSet_iff.mp hV
  have hle : v ≤ ∑ u ∈ V, u :=
    Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv
  obtain ⟨k, rfl⟩ := hVrange hv
  have hk := hpos_seq k
  omega

/-- If `evalInt f 0 = 0`, then `n` is representable as a sum of distinct values from `j ≥ 0` if and
only if `n` is representable as a sum of distinct values from `j ≥ 1`. -/
theorem distinctWaysFrom_shift_zero_pos_iff {f : intValued ℤ ℚ} (hf0 : evalInt f 0 = 0) (n : ℕ) :
    0 < distinctWaysFrom f 0 n ↔ 0 < distinctWaysFrom f 1 n := by
  have hfin : ∀ a : ℕ → ℕ, (Nat.distinctValueSumSet a n).Finite := fun a ↦
    ((Finset.Iic n).powerset.finite_toSet).subset fun V hV ↦ by
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro v hv
      exact Finset.mem_Iic.mpr ((Nat.mem_distinctValueSumSet_iff.mp hV).2 ▸
        Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv)
  have hpos_iff : ∀ a : ℕ → ℕ, 0 < Nat.distinctValueSumCount a n ↔ n ∈ Nat.distinctValueSums a :=
    fun a ↦ by
      have hfin_inst : Finite (Nat.distinctValueSumSet a n) := (hfin a).to_subtype
      rw [Nat.distinctValueSumCount_def, Nat.card_pos_iff, Nat.mem_distinctValueSums_iff,
        nonempty_subtype]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfin_inst⟩⟩
  rw [distinctWaysFrom_def, distinctWaysFrom_def, hpos_iff, hpos_iff,
    Nat.mem_distinctValueSums_iff, Nat.mem_distinctValueSums_iff]
  have hseq0 : polyNatSeq f 0 0 = 0 := by simp [polyNatSeq_apply, hf0]
  have hseq_succ : ∀ k : ℕ, polyNatSeq f 0 (k + 1) = polyNatSeq f 1 k := fun k ↦ by
    simp only [polyNatSeq_apply]; congr 2; omega
  constructor
  · rintro ⟨V, hVrange, hVsum⟩
    refine ⟨V.erase 0, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨hv0, hvV⟩ := Finset.mem_erase.mp hv
      obtain ⟨k, rfl⟩ := hVrange hvV
      rcases k with _ | k
      · exact False.elim (hv0 hseq0)
      · exact ⟨k, (hseq_succ k).symm⟩
    · by_cases h0V : 0 ∈ V
      · have h := Finset.add_sum_erase V (fun v ↦ v) h0V
        omega
      · rw [Finset.erase_eq_of_notMem h0V, hVsum]
  · rintro ⟨V, hVrange, hVsum⟩
    refine ⟨V, fun v hv ↦ ?_, hVsum⟩
    obtain ⟨k, rfl⟩ := hVrange hv
    exact ⟨k + 1, hseq_succ k⟩

/-! ### 2. D'Angelo's Inductive Predicate `S(y)` and Largest Exceptional Value `λ_{j₀, C}(p)` -/

/-- D'Angelo's inductive predicate `S(y)`: `y` can be written as a sum of distinct values of
`f(j)` (`j ≥ j₀`) in at least `C` different ways. -/
def IsRepresentableAtLeast (f : intValued ℤ ℚ) (j₀ C y : ℕ) : Prop :=
  C ≤ distinctWaysFrom f j₀ y

/-- Definitional unfolding of `IsRepresentableAtLeast`. -/
theorem isRepresentableAtLeast_def (f : intValued ℤ ℚ) (j₀ C y : ℕ) :
    IsRepresentableAtLeast f j₀ C y = (C ≤ distinctWaysFrom f j₀ y) :=
  rfl

/-- Characterization of `IsRepresentableAtLeast`. -/
@[simp, grind =]
theorem isRepresentableAtLeast_iff {f : intValued ℤ ℚ} {j₀ C y : ℕ} :
    IsRepresentableAtLeast f j₀ C y ↔ C ≤ distinctWaysFrom f j₀ y :=
  Iff.rfl

/-- Every natural number is representable in at least `0` ways. -/
theorem isRepresentableAtLeast_zero (f : intValued ℤ ℚ) (j₀ y : ℕ) :
    IsRepresentableAtLeast f j₀ 0 y :=
  Nat.zero_le _

/-- Monotonicity of `IsRepresentableAtLeast` in the multiplicity parameter `C`. -/
theorem IsRepresentableAtLeast.mono {f : intValued ℤ ℚ} {j₀ C₁ C₂ y : ℕ} (h : C₁ ≤ C₂)
    (hC₂ : IsRepresentableAtLeast f j₀ C₂ y) : IsRepresentableAtLeast f j₀ C₁ y :=
  h.trans hC₂

/-- Generating-function coefficient criterion for `IsRepresentableAtLeast`. -/
theorem isRepresentableAtLeast_iff_coeff_genFun {f : intValued ℤ ℚ}
    (hd : 1 ≤ (f : ℚ[X]).natDegree) (hlc : 0 < (f : ℚ[X]).leadingCoeff) {j₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ))) (C y : ℕ) :
    IsRepresentableAtLeast f j₀ C y ↔
      (C : ℤ) ≤ PowerSeries.coeff y (Nat.subsetSumGenFun (polyNatSeq f j₀)) := by
  rw [isRepresentableAtLeast_iff, ← distinctWaysFrom_eq_coeff_genFun hd hlc hnonneg hmono y]
  exact_mod_cast Iff.rfl

/-- The set of natural numbers not representable as a sum of distinct values of `f(j)` (`j ≥ j₀`)
in at least `C` ways. -/
def exceptionalSet (f : intValued ℤ ℚ) (j₀ C : ℕ) : Set ℕ :=
  {n : ℕ | ¬ IsRepresentableAtLeast f j₀ C n}

/-- Definitional unfolding of `exceptionalSet`. -/
theorem exceptionalSet_def (f : intValued ℤ ℚ) (j₀ C : ℕ) :
    exceptionalSet f j₀ C = {n : ℕ | ¬ IsRepresentableAtLeast f j₀ C n} :=
  rfl

/-- Membership characterization for `exceptionalSet`. -/
@[simp, grind =]
theorem mem_exceptionalSet_iff {f : intValued ℤ ℚ} {j₀ C n : ℕ} :
    n ∈ exceptionalSet f j₀ C ↔ distinctWaysFrom f j₀ n < C := by
  simp [exceptionalSet, IsRepresentableAtLeast]

private lemma distinctValueSumCount_shift_le (a : ℕ → ℕ) (m n : ℕ) :
    Nat.distinctValueSumCount (fun k ↦ a (k + m)) n ≤ Nat.distinctValueSumCount a n := by
  have hfin : (Nat.distinctValueSumSet a n).Finite :=
    ((Finset.Iic n).powerset.finite_toSet).subset fun V hV ↦ by
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro v hv
      exact Finset.mem_Iic.mpr ((Nat.mem_distinctValueSumSet_iff.mp hV).2 ▸
        Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv)
  have hfin_inst : Finite (Nat.distinctValueSumSet a n) := hfin.to_subtype
  refine Nat.card_le_card_of_injective
    (fun V : Nat.distinctValueSumSet (fun k ↦ a (k + m)) n ↦ ⟨V.1, ?_, V.2.2⟩)
    (fun V₁ V₂ hEq ↦
      Subtype.ext (congrArg (Subtype.val : Nat.distinctValueSumSet a n → Finset ℕ) hEq))
  refine V.2.1.trans ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k + m, rfl⟩

/-- **Graham's Existence Theorem for `λ_{j₀, C}(p)`**: whenever `f : intValued ℤ ℚ` satisfies
Graham's completeness conditions (`deg f ≥ 1`, `lc(f) > 0`, and `intValuedGcd f = 1`), the
exceptional set `exceptionalSet f j₀ C` is bounded above for every `j₀, C : ℕ`. -/
theorem bddAbove_exceptionalSet {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) (hgcd : intValuedGcd f = 1) (j₀ C : ℕ) :
    BddAbove (exceptionalSet f j₀ C) := by
  obtain ⟨M, hM_pos, hM_mono⟩ := exists_nat_strictMonoOn_evalInt hd hlc
  let j₁ : ℕ := max j₀ M
  have hj₁_nonneg : ∀ j : ℕ, j₁ ≤ j → 0 ≤ evalInt f (j : ℤ) := fun j hj ↦
    (hM_pos (j : ℤ) (by have := le_max_right j₀ M; omega)).le
  have hj₁_mono : StrictMonoOn (evalInt f) (Set.Ici (j₁ : ℤ)) :=
    hM_mono.mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast le_max_right j₀ M))
  have htend : Filter.Tendsto (polyNatSeq f j₁) Filter.atTop Filter.atTop := by
    have hcomp := tendsto_evalInt_atTop hd hlc
    rw [Filter.tendsto_atTop_atTop] at hcomp ⊢
    intro b
    obtain ⟨N, hN⟩ := hcomp (b : ℤ)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN (j₁ + k) (by omega)
    have h2 : 0 ≤ evalInt f ((j₁ + k : ℕ) : ℤ) := hj₁_nonneg (j₁ + k) (Nat.le_add_right j₁ k)
    have hcast : ((polyNatSeq f j₁ k : ℕ) : ℤ) = evalInt f ((j₁ + k : ℕ) : ℤ) := by
      simp only [polyNatSeq_apply, ← Nat.cast_add, Int.toNat_of_nonneg h2]
    exact_mod_cast (show (b : ℤ) ≤ ((polyNatSeq f j₁ k : ℕ) : ℤ) by rw [hcast]; exact h1)
  have hshift_comp : ∀ m : ℕ, Nat.IsCompleteSeq (fun k ↦ polyNatSeq f j₁ (k + m)) := fun m ↦ by
    have heq : (fun k ↦ polyNatSeq f j₁ (k + m)) = polyNatSeq f (j₁ + m) := by
      ext k; simp only [polyNatSeq_apply]; congr 2; omega
    rw [heq]
    exact (isCompleteSeq_polyNatSeq_iff hd (j₁ + m)).mpr ⟨hlc, hgcd⟩
  obtain ⟨N₀, hN₀⟩ := Nat.isMultiplicityCompleteSeq_iff.mp
    (Nat.isMultiplicityCompleteSeq_of_forall_shift htend hshift_comp C)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  by_contra! hgt
  have h1 : C ≤ distinctWaysFrom f j₁ n := by
    rw [distinctWaysFrom_eq_subsetSumCount hj₁_nonneg hj₁_mono n]
    exact hN₀ n hgt.le
  have hshift_seq : polyNatSeq f j₁ = fun k ↦ polyNatSeq f j₀ (k + (j₁ - j₀)) := by
    ext k; simp only [polyNatSeq_apply]; congr 2; have := le_max_left j₀ M; omega
  have h2 : distinctWaysFrom f j₁ n ≤ distinctWaysFrom f j₀ n := by
    rw [distinctWaysFrom_def, distinctWaysFrom_def, hshift_seq]
    exact distinctValueSumCount_shift_le (polyNatSeq f j₀) (j₁ - j₀) n
  have hn_lt := mem_exceptionalSet_iff.mp hn
  omega

/-- Under Graham's completeness conditions, `exceptionalSet f j₀ C` is finite. -/
theorem finite_exceptionalSet {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) (hgcd : intValuedGcd f = 1) (j₀ C : ℕ) :
    (exceptionalSet f j₀ C).Finite :=
  (bddAbove_exceptionalSet hd hlc hgcd j₀ C).finite

/-- The largest integer `λ_{j₀, C}(p)` that is not representable as a sum of distinct values of
`f(j)` (`j ≥ j₀`) in at least `C` different ways (`sSup (exceptionalSet f j₀ C)`). -/
noncomputable def largestExceptionalValue (f : intValued ℤ ℚ) (j₀ C : ℕ) : ℕ :=
  sSup (exceptionalSet f j₀ C)

/-- Definitional unfolding of `largestExceptionalValue`. -/
theorem largestExceptionalValue_def (f : intValued ℤ ℚ) (j₀ C : ℕ) :
    largestExceptionalValue f j₀ C = sSup (exceptionalSet f j₀ C) :=
  rfl

/-- Sufficient condition for `largestExceptionalValue f j₀ C = N₀`: if `N₀` is not representable
in at least `C` ways and every `y > N₀` is representable in at least `C` ways, then
`λ_{j₀, C}(p) = N₀`. -/
theorem largestExceptionalValue_eq_of_not_isRepresentableAtLeast_of_forall_gt
    {f : intValued ℤ ℚ} {j₀ C N₀ : ℕ} (hN₀ : ¬ IsRepresentableAtLeast f j₀ C N₀)
    (hall : ∀ y > N₀, IsRepresentableAtLeast f j₀ C y) :
    largestExceptionalValue f j₀ C = N₀ := by
  have hsub : exceptionalSet f j₀ C ⊆ Set.Iic N₀ := fun y hy ↦ by
    by_contra hgt
    rw [Set.mem_Iic, not_le] at hgt
    exact hy (hall y hgt)
  exact le_antisymm (csSup_le ⟨N₀, hN₀⟩ hsub) (le_csSup ⟨N₀, hsub⟩ hN₀)

/-- When `exceptionalSet f j₀ C` is bounded above, every `y > largestExceptionalValue f j₀ C` is
representable in at least `C` ways. -/
theorem isRepresentableAtLeast_of_gt_largestExceptionalValue {f : intValued ℤ ℚ} {j₀ C : ℕ}
    (hbdd : BddAbove (exceptionalSet f j₀ C)) {y : ℕ}
    (hy : largestExceptionalValue f j₀ C < y) :
    IsRepresentableAtLeast f j₀ C y := by
  by_contra hnot
  exact not_le_of_gt hy (le_csSup hbdd hnot)

/-- When `exceptionalSet f j₀ C` is nonempty and bounded above, `largestExceptionalValue f j₀ C`
itself is not representable in at least `C` ways. -/
theorem not_isRepresentableAtLeast_largestExceptionalValue {f : intValued ℤ ℚ} {j₀ C : ℕ}
    (hne : (exceptionalSet f j₀ C).Nonempty) (hbdd : BddAbove (exceptionalSet f j₀ C)) :
    ¬ IsRepresentableAtLeast f j₀ C (largestExceptionalValue f j₀ C) :=
  Nat.sSup_mem hne hbdd

/-- When `exceptionalSet f j₀ C` is nonempty and bounded above,
`largestExceptionalValue f j₀ C = N₀` if and only if `N₀` is not representable in at least `C`
ways and every `y > N₀` is representable in at least `C` ways. -/
theorem largestExceptionalValue_eq_iff {f : intValued ℤ ℚ} {j₀ C : ℕ}
    (hne : (exceptionalSet f j₀ C).Nonempty) (hbdd : BddAbove (exceptionalSet f j₀ C)) (N₀ : ℕ) :
    largestExceptionalValue f j₀ C = N₀ ↔
      ¬ IsRepresentableAtLeast f j₀ C N₀ ∧ ∀ y > N₀, IsRepresentableAtLeast f j₀ C y := by
  refine ⟨?_, fun ⟨hN₀, hall⟩ ↦
    largestExceptionalValue_eq_of_not_isRepresentableAtLeast_of_forall_gt hN₀ hall⟩
  rintro rfl
  exact ⟨not_isRepresentableAtLeast_largestExceptionalValue hne hbdd,
    fun _ hy ↦ isRepresentableAtLeast_of_gt_largestExceptionalValue hbdd hy⟩

/-! ### 3. Monomial and Binomial-Coefficient Polynomial Families -/

/-- The monomial `X ^ k` packaged as an integer-valued polynomial in `intValued ℤ ℚ`. -/
noncomputable def monomialIntValued (k : ℕ) : intValued ℤ ℚ :=
  ⟨X ^ k, (intValued ℤ ℚ).pow_mem X_mem_intValued k⟩

/-- Definitional unfolding of `monomialIntValued`. -/
theorem monomialIntValued_def (k : ℕ) :
    monomialIntValued k = ⟨X ^ k, (intValued ℤ ℚ).pow_mem X_mem_intValued k⟩ :=
  rfl

/-- Rational polynomial coercion of `monomialIntValued k`. -/
@[simp]
theorem coe_monomialIntValued (k : ℕ) :
    ((monomialIntValued k : intValued ℤ ℚ) : ℚ[X]) = X ^ k :=
  rfl

/-- Integer evaluation of `monomialIntValued k` at `z : ℤ` is `z ^ k`. -/
@[simp, grind =]
theorem evalInt_monomialIntValued (k : ℕ) (z : ℤ) :
    evalInt (monomialIntValued k) z = z ^ k := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_monomialIntValued, eval_pow, eval_X, Int.cast_pow]

/-- Degree of `monomialIntValued k` is `k`. -/
theorem natDegree_coe_monomialIntValued (k : ℕ) :
    ((monomialIntValued k : intValued ℤ ℚ) : ℚ[X]).natDegree = k := by
  rw [coe_monomialIntValued, natDegree_X_pow]

/-- Leading coefficient of `monomialIntValued k` is `1`. -/
theorem leadingCoeff_coe_monomialIntValued (k : ℕ) :
    ((monomialIntValued k : intValued ℤ ℚ) : ℚ[X]).leadingCoeff = 1 := by
  rw [coe_monomialIntValued, leadingCoeff_X_pow]

/-- Binomial content of `monomialIntValued k` is `1`. -/
@[simp]
theorem intValuedGcd_monomialIntValued (k : ℕ) :
    intValuedGcd (monomialIntValued k) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← Int.ofNat_dvd, Nat.cast_one]
  simpa using (dvd_intValuedGcd_iff (monomialIntValued k)
    (intValuedGcd (monomialIntValued k))).mp dvd_rfl 1

/-- For every `k ≥ 1` and `j₀, C : ℕ`, `exceptionalSet (monomialIntValued k) j₀ C` is bounded
above (hence `λ_{j₀, C}(j^k)` is well-defined and finite). -/
theorem bddAbove_exceptionalSet_monomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ C : ℕ) :
    BddAbove (exceptionalSet (monomialIntValued k) j₀ C) :=
  bddAbove_exceptionalSet (by simpa using hk) (by simp) (intValuedGcd_monomialIntValued k) j₀ C

/-- The binomial-coefficient polynomial `j ↦ Nat.choose (j + k) k` packaged in `intValued ℤ ℚ`. -/
noncomputable def binomialSeqPoly (k : ℕ) : intValued ℤ ℚ :=
  shiftedBinomialIntValued k

/-- Definitional unfolding of `binomialSeqPoly`. -/
theorem binomialSeqPoly_def (k : ℕ) :
    binomialSeqPoly k = shiftedBinomialIntValued k :=
  rfl

/-- Integer evaluation of `binomialSeqPoly k` at `j : ℕ` is `Nat.choose (j + k) k`. -/
@[simp, grind =]
theorem evalInt_binomialSeqPoly_natCast (k j : ℕ) :
    evalInt (binomialSeqPoly k) (j : ℤ) = (Nat.choose (j + k) k : ℤ) := by
  rw [binomialSeqPoly_def, evalInt_shiftedBinomialIntValued, ← Nat.cast_add,
    Ring.choose_natCast]

attribute [local instance] TauCeti.moduleNNRat

/-- Degree of `binomialSeqPoly k` is `k`. -/
@[simp]
theorem natDegree_coe_binomialSeqPoly (k : ℕ) :
    ((binomialSeqPoly k : intValued ℤ ℚ) : ℚ[X]).natDegree = k := by
  rw [binomialSeqPoly_def, shiftedBinomialIntValued_def]
  dsimp only
  have hcomp : (Ring.choose (X : ℚ[X]) k).comp (X + C (k : ℚ)) = Ring.choose (X + C (k : ℚ)) k := by
    simpa only [coe_compRingHom_apply, X_comp, add_comp, C_comp] using
      Ring.map_choose (compRingHom (X + C (k : ℚ))) (X : ℚ[X]) k
  rw [← hcomp, natDegree_comp, TauCeti.natDegree_ringChoose_X, natDegree_X_add_C, mul_one]

/-- Leading coefficient of `binomialSeqPoly k` is `(k.factorial : ℚ)⁻¹`. -/
@[simp]
theorem leadingCoeff_coe_binomialSeqPoly (k : ℕ) :
    ((binomialSeqPoly k : intValued ℤ ℚ) : ℚ[X]).leadingCoeff = (k.factorial : ℚ)⁻¹ := by
  rw [binomialSeqPoly_def, shiftedBinomialIntValued_def]
  dsimp only
  have hcomp : (Ring.choose (X : ℚ[X]) k).comp (X + C (k : ℚ)) = Ring.choose (X + C (k : ℚ)) k := by
    simpa only [coe_compRingHom_apply, X_comp, add_comp, C_comp] using
      Ring.map_choose (compRingHom (X + C (k : ℚ))) (X : ℚ[X]) k
  rw [← hcomp, leadingCoeff_comp (by rw [natDegree_X_add_C]; omega), leadingCoeff_X_add_C,
    one_pow, mul_one, TauCeti.leadingCoeff_ringChoose_X, Algebra.algebraMap_self, RingHom.id_apply]

/-- Binomial content of `binomialSeqPoly k` is `1`. -/
@[simp]
theorem intValuedGcd_binomialSeqPoly (k : ℕ) :
    intValuedGcd (binomialSeqPoly k) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← Int.ofNat_dvd, Nat.cast_one]
  have h := (dvd_intValuedGcd_iff (binomialSeqPoly k)
    (intValuedGcd (binomialSeqPoly k))).mp dvd_rfl (0 : ℕ)
  rw [evalInt_binomialSeqPoly_natCast, zero_add, Nat.choose_self, Nat.cast_one] at h
  exact h

/-- For every `k ≥ 1` and `j₀, C : ℕ`, `exceptionalSet (binomialSeqPoly k) j₀ C` is bounded
above (hence `λ_{j₀, C}(\binom{j+k}{k})` is well-defined and finite). -/
theorem bddAbove_exceptionalSet_binomialSeqPoly {k : ℕ} (hk : 1 ≤ k) (j₀ C : ℕ) :
    BddAbove (exceptionalSet (binomialSeqPoly k) j₀ C) :=
  bddAbove_exceptionalSet (by simpa using hk)
    (by rw [leadingCoeff_coe_binomialSeqPoly]
        exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
    (intValuedGcd_binomialSeqPoly k) j₀ C

end Papers.arxiv_2111_02832
