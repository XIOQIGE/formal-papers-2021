module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Arithmetic, Tuple Dominance, Norms, and `gH`-Convergence

This module formalizes Section 2.1 (``) and Appendix A (``) of
Debnath, Ghosh, Mesiar, and Chauhan (`arXiv:2104.07497v1`) on compact real intervals
`NonemptyInterval ℝ` and Euclidean spaces `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Moore subtraction, guarded division, and tuple operations**: `mooreSub`, `mooreDiv`,
   `IntervalVec`, `tupleMooreSub`, `tupleGHSub`, and vector-interval inner product `intervalDot`.
2. **Dominance relations and tuple dominance**: endpoint characterizations of `compStrictLe` and
   `markovSub` dominance bridges alongside componentwise `tupleCompLe`.
3. **Norm on `I(ℝ)^n` and `gH`-convergence**: `intervalVecNorm` with full norm axioms (Appendix A),
   `IsBoundedBelowSeq`, `IsBoundedAboveSeq`, `IsBoundedSeq`, and `ConvergesToGH` with coordinate
   and endpoint equivalences.

## Main declarations

* `Papers.arxiv_2104_07497.mooreSub`, `Papers.arxiv_2104_07497.mooreDiv`,
  `Papers.arxiv_2104_07497.IntervalVec`, `Papers.arxiv_2104_07497.tupleMooreSub`,
  `Papers.arxiv_2104_07497.tupleGHSub`, `Papers.arxiv_2104_07497.intervalDot`.
* `Papers.arxiv_2104_07497.compStrictLe_iff_lt_or_lt`,
  `Papers.arxiv_2104_07497.tupleCompLe`, `Papers.arxiv_2104_07497.intervalVecNorm`.
* `Papers.arxiv_2104_07497.IsBoundedBelowSeq`, `Papers.arxiv_2104_07497.IsBoundedAboveSeq`,
  `Papers.arxiv_2104_07497.IsBoundedSeq`, `Papers.arxiv_2104_07497.ConvergesToGH`.

## Source correspondence

* Section 2.1 (``): `mooreSub`, `mooreSub_eq_add_neg_one_smul` (``),
  `mooreDiv`, `tupleMooreSub`, `tupleGHSub`, `intervalDot` (``),
  `compStrictLe_iff_lt_or_lt`, `tupleCompLe`, `intervalVecNorm` (``,
  ``), `IsBoundedSeq`, `ConvergesToGH` (``).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### Section 2.1: Interval Arithmetic, Tuple Operations, Dominance, and Norms -/

/-- Moore subtraction of compact real intervals:
`mooreSub A B = A + (-B) = [A.fst - B.snd, A.snd - B.fst]`. -/
def mooreSub (A B : NonemptyInterval ℝ) : NonemptyInterval ℝ := A + (-B)

theorem mooreSub_def (A B : NonemptyInterval ℝ) : mooreSub A B = A + (-B) := rfl

@[simp, grind =]
theorem fst_mooreSub (A B : NonemptyInterval ℝ) : (mooreSub A B).fst = A.fst - B.snd := by
  simp [mooreSub_def, sub_eq_add_neg]

@[simp, grind =]
theorem snd_mooreSub (A B : NonemptyInterval ℝ) : (mooreSub A B).snd = A.snd - B.fst := by
  simp [mooreSub_def, sub_eq_add_neg]


/-- Moore subtraction equals Minkowski addition with `(-1 : ℝ) • B`. -/
theorem mooreSub_eq_add_neg_one_smul (A B : NonemptyInterval ℝ) :
    mooreSub A B = A + (-1 : ℝ) • B := by rw [mooreSub_def, NonemptyInterval.neg_one_smul]

/-- Guarded Moore division of compact real intervals `A` and `B` when `0 ∉ (B : Set ℝ)`, formed
from the minimum and maximum of the four endpoint quotients. -/
noncomputable def mooreDiv (A B : NonemptyInterval ℝ) (_hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    NonemptyInterval ℝ :=
  ⟨(min (min (A.fst / B.fst) (A.fst / B.snd)) (min (A.snd / B.fst) (A.snd / B.snd)),
    max (max (A.fst / B.fst) (A.fst / B.snd)) (max (A.snd / B.fst) (A.snd / B.snd))),
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))⟩

theorem mooreDiv_def (A B : NonemptyInterval ℝ) (hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    mooreDiv A B hB =
      ⟨(min (min (A.fst / B.fst) (A.fst / B.snd)) (min (A.snd / B.fst) (A.snd / B.snd)),
        max (max (A.fst / B.fst) (A.fst / B.snd)) (max (A.snd / B.fst) (A.snd / B.snd))),
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
          (le_trans (le_max_left _ _) (le_max_left _ _)))⟩ := rfl

@[simp, grind =]
theorem fst_mooreDiv (A B : NonemptyInterval ℝ) (hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    (mooreDiv A B hB).fst =
      min (min (A.fst / B.fst) (A.fst / B.snd)) (min (A.snd / B.fst) (A.snd / B.snd)) := rfl

@[simp, grind =]
theorem snd_mooreDiv (A B : NonemptyInterval ℝ) (hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    (mooreDiv A B hB).snd =
      max (max (A.fst / B.fst) (A.fst / B.snd)) (max (A.snd / B.fst) (A.snd / B.snd)) := rfl

private lemma inv_interval_cases {B : NonemptyInterval ℝ} (hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    0 < B.fst ∨ B.snd < 0 := by
  rw [coe_def, mem_Icc, not_and_or] at hB; exact hB.imp lt_of_not_ge lt_of_not_ge

/-- Every quotient `x / y` with `x ∈ A` and `y ∈ B` belongs to `mooreDiv A B hB` when
`0 ∉ (B : Set ℝ)`. -/
theorem mem_mooreDiv_of_mem {A B : NonemptyInterval ℝ} (hB : (0 : ℝ) ∉ (B : Set ℝ))
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) : x / y ∈ mooreDiv A B hB := by
  have hy_inv : B.snd⁻¹ ≤ y⁻¹ ∧ y⁻¹ ≤ B.fst⁻¹ := by
    rcases inv_interval_cases hB with hpos | hneg
    · exact ⟨inv_anti₀ (lt_of_lt_of_le hpos hy.1) hy.2, inv_anti₀ hpos hy.1⟩
    · have hy_neg : y < 0 := lt_of_le_of_lt hy.2 hneg
      exact ⟨(inv_le_inv_of_neg hneg hy_neg).mpr hy.2,
        (inv_le_inv_of_neg hy_neg (lt_of_le_of_lt B.fst_le_snd hneg)).mpr hy.1⟩
  let Binv : NonemptyInterval ℝ := ⟨(B.snd⁻¹, B.fst⁻¹), hy_inv.1.trans hy_inv.2⟩
  have hmem := mem_mul_of_mem hx (b := Binv) hy_inv
  have hfst_eq : (A * Binv).fst = (mooreDiv A B hB).fst := by
    simp only [fst_mul_eq, fst_mooreDiv, Binv, div_eq_mul_inv]; ac_rfl
  have hsnd_eq : (A * Binv).snd = (mooreDiv A B hB).snd := by
    simp only [snd_mul_eq, snd_mooreDiv, Binv, div_eq_mul_inv]; ac_rfl
  exact ⟨hfst_eq ▸ hmem.1, hsnd_eq ▸ hmem.2⟩

/-- As subsets of `ℝ`, `(mooreDiv A B hB : Set ℝ)` equals `(A : Set ℝ) / (B : Set ℝ)`. -/
theorem coe_mooreDiv {A B : NonemptyInterval ℝ} (hB : (0 : ℝ) ∉ (B : Set ℝ)) :
    ((mooreDiv A B hB : NonemptyInterval ℝ) : Set ℝ) = (A : Set ℝ) / (B : Set ℝ) := by
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z ⟨x, hx, y, hy, hxy⟩ ↦
    hxy ▸ mem_mooreDiv_of_mem hB hx hy)
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2) ((A : Set ℝ) ×ˢ (B : Set ℝ)) :=
    continuousOn_fst.div continuousOn_snd fun ⟨_, _⟩ ⟨_, hy⟩ hy0 ↦ hB (hy0 ▸ hy)
  have him : (A : Set ℝ) / (B : Set ℝ) =
      (fun p : ℝ × ℝ ↦ p.1 / p.2) '' ((A : Set ℝ) ×ˢ (B : Set ℝ)) := by ext w; simp [Set.mem_div]
  have hconn : IsPreconnected ((A : Set ℝ) / (B : Set ℝ)) :=
    him ▸ ((isConnected_Icc A.fst_le_snd).isPreconnected.prod
      (isConnected_Icc B.fst_le_snd).isPreconnected).image _ hcomp
  have h11 := Set.div_mem_div (left_mem_Icc.mpr A.fst_le_snd) (left_mem_Icc.mpr B.fst_le_snd)
  have h12 := Set.div_mem_div (left_mem_Icc.mpr A.fst_le_snd) (right_mem_Icc.mpr B.fst_le_snd)
  have h21 := Set.div_mem_div (right_mem_Icc.mpr A.fst_le_snd) (left_mem_Icc.mpr B.fst_le_snd)
  have h22 := Set.div_mem_div (right_mem_Icc.mpr A.fst_le_snd) (right_mem_Icc.mpr B.fst_le_snd)
  have hu : (mooreDiv A B hB).fst ∈ (A : Set ℝ) / (B : Set ℝ) := by
    rw [fst_mooreDiv]
    rcases min_cases (min (A.fst / B.fst) (A.fst / B.snd))
        (min (A.snd / B.fst) (A.snd / B.snd)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rcases min_cases (A.fst / B.fst) (A.fst / B.snd) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;> rwa [hm, hm1]
    · rcases min_cases (A.snd / B.fst) (A.snd / B.snd) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;> rwa [hm, hm2]
  have hv : (mooreDiv A B hB).snd ∈ (A : Set ℝ) / (B : Set ℝ) := by
    rw [snd_mooreDiv]
    rcases max_cases (max (A.fst / B.fst) (A.fst / B.snd))
        (max (A.snd / B.fst) (A.snd / B.snd)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rcases max_cases (A.fst / B.fst) (A.fst / B.snd) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;> rwa [hm, hm1]
    · rcases max_cases (A.snd / B.fst) (A.snd / B.snd) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;> rwa [hm, hm2]
  exact hconn.Icc_subset hu hv hz

/-- `n`-tuples of compact real intervals `I(ℝ)^n`. -/
abbrev IntervalVec (n : ℕ) : Type := Fin n → NonemptyInterval ℝ

/-- Componentwise Moore subtraction on `Fin n → NonemptyInterval ℝ`. -/
def tupleMooreSub {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ mooreSub (A i) (B i)

theorem tupleMooreSub_def {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) :
    tupleMooreSub A B = fun i ↦ mooreSub (A i) (B i) := rfl

@[simp, grind =]
theorem tupleMooreSub_apply {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    tupleMooreSub A B i = mooreSub (A i) (B i) := rfl

/-- Componentwise `gH`-difference (Markov difference) on `Fin n → NonemptyInterval ℝ`. -/
def tupleGHSub {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ markovSub (A i) (B i)

theorem tupleGHSub_def {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) :
    tupleGHSub A B = fun i ↦ markovSub (A i) (B i) := rfl

@[simp, grind =]
theorem tupleGHSub_apply {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    tupleGHSub A B i = markovSub (A i) (B i) := rfl

@[simp, grind =]
theorem tupleGHSub_self {n : ℕ} (A : Fin n → NonemptyInterval ℝ) : tupleGHSub A A = 0 := by
  ext i <;> simp

@[simp, grind =]
theorem tupleGHSub_zero {n : ℕ} (A : Fin n → NonemptyInterval ℝ) : tupleGHSub A 0 = A := by
  ext i <;> simp

/-- Vector-interval inner product `d^T ⊙ Â = ∑ i, d i • A i`. -/
def intervalDot {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) (A : Fin n → NonemptyInterval ℝ) :
    NonemptyInterval ℝ := ∑ i : Fin n, d i • A i

theorem intervalDot_def {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) (A : Fin n → NonemptyInterval ℝ) :
    intervalDot d A = ∑ i : Fin n, d i • A i := rfl

private lemma fst_sum_intervals {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_sum_intervals {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem fst_intervalDot {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) (A : Fin n → NonemptyInterval ℝ) :
    (intervalDot d A).fst = ∑ i : Fin n, min (d i * (A i).fst) (d i * (A i).snd) := by
  rw [intervalDot_def, fst_sum_intervals]; rfl

@[simp, grind =]
theorem snd_intervalDot {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) (A : Fin n → NonemptyInterval ℝ) :
    (intervalDot d A).snd = ∑ i : Fin n, max (d i * (A i).fst) (d i * (A i).snd) := by
  rw [intervalDot_def, snd_sum_intervals]; rfl

@[simp, grind =]
theorem intervalDot_zero_left {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    intervalDot 0 A = 0 := by simp [intervalDot_def]

@[simp, grind =]
theorem intervalDot_zero_right {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    intervalDot d 0 = 0 := by simp [intervalDot_def]

theorem intervalDot_smul_left {n : ℕ} (c : ℝ) (d : EuclideanSpace ℝ (Fin n))
    (A : Fin n → NonemptyInterval ℝ) : intervalDot (c • d) A = c • intervalDot d A := by
  rw [intervalDot_def, intervalDot_def, smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_smul_real]

@[simp, grind =]
theorem intervalDot_neg_left {n : ℕ} (d : EuclideanSpace ℝ (Fin n))
    (A : Fin n → NonemptyInterval ℝ) : intervalDot (-d) A = -intervalDot d A := by
  have h := intervalDot_smul_left (-1 : ℝ) d A
  rwa [_root_.neg_one_smul, NonemptyInterval.neg_one_smul] at h

@[simp, grind =]
theorem intervalDot_single_left {n : ℕ} (i : Fin n) (c : ℝ) (A : Fin n → NonemptyInterval ℝ) :
    intervalDot (EuclideanSpace.single i c) A = c • A i := by
  rw [intervalDot_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem intervalDot_add_right {n : ℕ} (d : EuclideanSpace ℝ (Fin n))
    (A B : Fin n → NonemptyInterval ℝ) :
    intervalDot d (A + B) = intervalDot d A + intervalDot d B := by
  rw [intervalDot_def, intervalDot_def, intervalDot_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, smul_add]

theorem intervalDot_smul_right {n : ℕ} (c : ℝ) (d : EuclideanSpace ℝ (Fin n))
    (A : Fin n → NonemptyInterval ℝ) : intervalDot d (c • A) = c • intervalDot d A := by
  rw [intervalDot_def, intervalDot_def, smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.smul_apply, ← mul_smul_real, mul_comm, mul_smul_real]

/-! ### Dominance Bridges and Componentwise Tuple Dominance -/

/-- Negation of strict interval dominance `compStrictLe`. -/
theorem not_compStrictLe_iff {A B : NonemptyInterval ℝ} :
    ¬ compStrictLe A B ↔ B.fst < A.fst ∨ B.snd < A.snd ∨ A = B := by
  rw [compStrictLe_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h1 : A.fst ≤ B.fst
    · by_cases h2 : A.snd ≤ B.snd
      · exact if h3 : A = B then .inr (.inr h3) else absurd ⟨h1, h2, h3⟩ h
      · exact .inr (.inl (lt_of_not_ge h2))
    · exact .inl (lt_of_not_ge h1)
  · rintro (h1 | h2 | rfl) ⟨ha1, ha2, hne⟩
    · exact not_le_of_gt h1 ha1
    · exact not_le_of_gt h2 ha2
    · exact hne rfl

/-- Characterization of strict dominance `A ≺ B` via endpoint inequalities: either
`A.fst ≤ B.fst ∧ A.snd < B.snd` or `A.fst < B.fst ∧ A.snd ≤ B.snd`. -/
theorem compStrictLe_iff_lt_or_lt {A B : NonemptyInterval ℝ} :
    compStrictLe A B ↔ (A.fst ≤ B.fst ∧ A.snd < B.snd) ∨ (A.fst < B.fst ∧ A.snd ≤ B.snd) := by
  rw [compStrictLe_def]
  refine ⟨fun ⟨h1, h2, hne⟩ ↦ ?_, ?_⟩
  · rcases h1.eq_or_lt with heq1 | hlt1
    · exact .inl ⟨h1, lt_of_le_of_ne h2 fun heq2 ↦ hne (by ext <;> assumption)⟩
    · exact .inr ⟨hlt1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.le, fun heq ↦ h2.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) heq)⟩
    · exact ⟨h1.le, h2, fun heq ↦ h1.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq)⟩

/-- `A` dominates `B` (`A ≼ B`) if and only if `0 ≼ B ⊖_{gH} A`. -/
theorem compLe_iff_zero_compLe_markovSub (A B : NonemptyInterval ℝ) :
    compLe A B ↔ compLe 0 (markovSub B A) := by
  rw [compLe_def, compLe_def, fst_markovSub, snd_markovSub]
  simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero, le_min_iff, le_max_iff, sub_nonneg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, .inl h1⟩, fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩⟩

private lemma compLe_iff_markovSub_compLe_zero (A B : NonemptyInterval ℝ) :
    compLe A B ↔ compLe (markovSub A B) 0 := by
  rw [compLe_def, compLe_def, fst_markovSub, snd_markovSub]
  simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero, min_le_iff, max_le_iff, sub_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨.inl h1, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- `A` strictly dominates `B` (`A ≺ B`) if and only if `A ⊖_{gH} B ≺ 0`. -/
theorem compStrictLe_iff_markovSub_compStrictLe_zero (A B : NonemptyInterval ℝ) :
    compStrictLe A B ↔ compStrictLe (markovSub A B) 0 := by
  have h1 : compStrictLe A B ↔ compLe A B ∧ A ≠ B := by rw [compStrictLe_def, compLe_def, and_assoc]
  have h2 : compStrictLe (markovSub A B) 0 ↔ compLe (markovSub A B) 0 ∧ markovSub A B ≠ 0 := by
    rw [compStrictLe_def, compLe_def, and_assoc]
  rw [h1, h2, compLe_iff_markovSub_compLe_zero, ne_eq, ne_eq, markovSub_eq_zero_iff]


/-- If `B ≼ A`, then `A ⊀ B`. -/
theorem not_compStrictLe_of_compLe {A B : NonemptyInterval ℝ} (h : compLe B A) :
    ¬ compStrictLe A B := by
  rw [compStrictLe_def]; exact fun ⟨h1, h2, hne⟩ ↦ hne (compLe_antisymm ⟨h1, h2⟩ h)

/-- Minkowski addition preserves `compLe`. -/
theorem compLe_add {A₁ B₁ A₂ B₂ : NonemptyInterval ℝ}
    (h₁ : compLe A₁ B₁) (h₂ : compLe A₂ B₂) : compLe (A₁ + A₂) (B₁ + B₂) := by
  rw [compLe_def] at h₁ h₂ ⊢; exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

/-- Nonnegative scalar multiplication preserves `compLe`. -/
theorem compLe_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {A B : NonemptyInterval ℝ}
    (h : compLe A B) : compLe (c • A) (c • B) := by
  rw [compLe_def] at h ⊢; rw [smul_of_nonneg hc, smul_of_nonneg hc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

/-- Nonpositive scalar multiplication reverses `compLe`. -/
theorem compLe_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) {A B : NonemptyInterval ℝ}
    (h : compLe A B) : compLe (c • B) (c • A) := by
  rw [compLe_def] at h ⊢; rw [smul_of_nonpos hc, smul_of_nonpos hc]
  exact ⟨mul_le_mul_of_nonpos_left h.2 hc, mul_le_mul_of_nonpos_left h.1 hc⟩

private lemma compLe_neg_one_smul_iff {A B : NonemptyInterval ℝ} :
    compLe ((-1 : ℝ) • A) ((-1 : ℝ) • B) ↔ compLe B A :=
  ⟨fun h ↦ by simpa [← mul_smul_real] using compLe_smul_of_nonpos (c := -1) (by norm_num) h,
    compLe_smul_of_nonpos (by norm_num)⟩

/-- Negation reverses `compLe`. -/
theorem compLe_neg_iff {A B : NonemptyInterval ℝ} : compLe (-A) (-B) ↔ compLe B A := by
  rw [← NonemptyInterval.neg_one_smul A, ← NonemptyInterval.neg_one_smul B,
    compLe_neg_one_smul_iff]

/-- Monotonicity of `markovSub` in the left argument. -/
theorem markovSub_compLe_markovSub_right {A B : NonemptyInterval ℝ} (h : compLe A B)
    (C : NonemptyInterval ℝ) : compLe (markovSub A C) (markovSub B C) := by
  rw [compLe_def] at h ⊢; rw [fst_markovSub, fst_markovSub, snd_markovSub, snd_markovSub]
  exact ⟨min_le_min (sub_le_sub_right h.1 _) (sub_le_sub_right h.2 _),
    max_le_max (sub_le_sub_right h.1 _) (sub_le_sub_right h.2 _)⟩

/-- Closedness of `compLe` under limits. -/
theorem compLe_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → NonemptyInterval ℝ} {A B : NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B))
    (hfg : ∀ᶠ x in l, compLe (f x) (g x)) : compLe A B := by
  rw [tendsto_iff_endpoints] at hf hg; rw [compLe_def]
  exact ⟨le_of_tendsto_of_tendsto hf.1 hg.1 (hfg.mono fun _ hx ↦ ((compLe_def _ _).mp hx).1),
    le_of_tendsto_of_tendsto hf.2 hg.2 (hfg.mono fun _ hx ↦ ((compLe_def _ _).mp hx).2)⟩

/-- Every interval `A` is dominated by `[‖A‖, ‖A‖]`. -/
theorem compLe_pure_norm (A : NonemptyInterval ℝ) : compLe A (pure ‖A‖) :=
  (compLe_def _ _).mpr ⟨(le_abs_self _).trans (abs_fst_le_norm A),
    (le_abs_self _).trans (abs_snd_le_norm A)⟩

/-- Componentwise dominance on `Fin n → NonemptyInterval ℝ`. -/
def tupleCompLe {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) : Prop := ∀ i : Fin n, compLe (A i) (B i)

theorem tupleCompLe_def {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) :
    tupleCompLe A B ↔ ∀ i : Fin n, compLe (A i) (B i) := Iff.rfl

@[simp]
theorem tupleCompLe_refl {n : ℕ} (A : Fin n → NonemptyInterval ℝ) : tupleCompLe A A :=
  fun i ↦ compLe_refl (A i)

theorem tupleCompLe_trans {n : ℕ} {A B C : Fin n → NonemptyInterval ℝ}
    (hAB : tupleCompLe A B) (hBC : tupleCompLe B C) : tupleCompLe A C :=
  fun i ↦ compLe_trans (hAB i) (hBC i)

theorem tupleCompLe_antisymm {n : ℕ} {A B : Fin n → NonemptyInterval ℝ}
    (hAB : tupleCompLe A B) (hBA : tupleCompLe B A) : A = B :=
  funext fun i ↦ compLe_antisymm (hAB i) (hBA i)

/-! ### Norm on `I(ℝ)^n` (Appendix A) and Sequences in `I(ℝ)^n` -/

/-- The Euclidean-interval norm on `Fin n → NonemptyInterval ℝ`:
`intervalVecNorm A = √(∑ i, ‖A i‖ ^ 2)`. -/
noncomputable def intervalVecNorm {n : ℕ} (A : Fin n → NonemptyInterval ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖A i‖ ^ 2)

theorem intervalVecNorm_def {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    intervalVecNorm A = Real.sqrt (∑ i : Fin n, ‖A i‖ ^ 2) := rfl

private lemma intervalVecNorm_eq_euclidean_norm {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    intervalVecNorm A = ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ ‖A i‖)‖ := by
  rw [intervalVecNorm_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem intervalVecNorm_nonneg {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    0 ≤ intervalVecNorm A := Real.sqrt_nonneg _

@[simp]
theorem intervalVecNorm_zero {n : ℕ} :
    intervalVecNorm (0 : Fin n → NonemptyInterval ℝ) = 0 := by simp [intervalVecNorm_def]

/-- Positivity/definiteness of `intervalVecNorm`: `intervalVecNorm A = 0 ↔ A = 0`. -/
@[simp]
theorem intervalVecNorm_eq_zero_iff {n : ℕ} {A : Fin n → NonemptyInterval ℝ} :
    intervalVecNorm A = 0 ↔ A = 0 := by
  rw [intervalVecNorm_eq_euclidean_norm, _root_.norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ NonemptyInterval.norm_eq_zero.mp
    (congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h) i),
    fun h ↦ by subst h; ext i; simp⟩

/-- Absolute homogeneity of `intervalVecNorm`:
`intervalVecNorm (fun i ↦ c • A i) = |c| * intervalVecNorm A`. -/
@[simp]
theorem intervalVecNorm_smul {n : ℕ} (c : ℝ) (A : Fin n → NonemptyInterval ℝ) :
    intervalVecNorm (fun i ↦ c • A i) = |c| * intervalVecNorm A := by
  rw [intervalVecNorm_def, intervalVecNorm_def]
  have hsum : ∑ i : Fin n, ‖c • A i‖ ^ 2 = c ^ 2 * ∑ i : Fin n, ‖A i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [NonemptyInterval.norm_smul, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm_interval_add_le (a b : NonemptyInterval ℝ) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  rw [norm_eq]
  exact max_le
    ((abs_add_le a.fst b.fst).trans (add_le_add (abs_fst_le_norm a) (abs_fst_le_norm b)))
    ((abs_add_le a.snd b.snd).trans (add_le_add (abs_snd_le_norm a) (abs_snd_le_norm b)))

/-- Triangle inequality for `intervalVecNorm` on `Fin n → NonemptyInterval ℝ`. -/
theorem intervalVecNorm_add_le {n : ℕ} (A B : Fin n → NonemptyInterval ℝ) :
    intervalVecNorm (A + B) ≤ intervalVecNorm A + intervalVecNorm B := by
  let u : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ ‖A i‖)
  let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ ‖B i‖)
  have hle_sum : ∑ i : Fin n, ‖(A + B) i‖ ^ 2 ≤ ∑ i : Fin n, (‖A i‖ + ‖B i‖) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (NonemptyInterval.norm_nonneg _) (norm_interval_add_le (A i) (B i)) 2
  have hsqrt : Real.sqrt (∑ i : Fin n, (‖A i‖ + ‖B i‖) ^ 2) = ‖u + v‖ := by
    rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnn := add_nonneg (NonemptyInterval.norm_nonneg (A i)) (NonemptyInterval.norm_nonneg (B i))
    simp [u, v, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc intervalVecNorm (A + B)
      ≤ Real.sqrt (∑ i : Fin n, (‖A i‖ + ‖B i‖) ^ 2) := Real.sqrt_le_sqrt hle_sum
    _ = ‖u + v‖ := hsqrt
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = intervalVecNorm A + intervalVecNorm B := by
        rw [intervalVecNorm_eq_euclidean_norm, intervalVecNorm_eq_euclidean_norm]

/-- Each coordinate norm is bounded by `intervalVecNorm`. -/
theorem norm_apply_le_intervalVecNorm {n : ℕ} (A : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    ‖A i‖ ≤ intervalVecNorm A := by
  rw [intervalVecNorm_def, ← Real.sqrt_sq (NonemptyInterval.norm_nonneg (A i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A j‖) (Finset.mem_univ i))

/-- `intervalVecNorm` is bounded above by the `ℓ¹` sum of coordinate norms. -/
theorem intervalVecNorm_le_sum_norm {n : ℕ} (A : Fin n → NonemptyInterval ℝ) :
    intervalVecNorm A ≤ ∑ i : Fin n, ‖A i‖ := by
  rw [intervalVecNorm_def,
    ← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ NonemptyInterval.norm_nonneg (A i))]
  refine Real.sqrt_le_sqrt ?_; classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, ‖A j‖ := Finset.sum_nonneg fun j _ ↦ NonemptyInterval.norm_nonneg (A j)
    nlinarith [NonemptyInterval.norm_nonneg (A i)]

/-- Cauchy--Schwarz bound for `intervalDot`: `‖intervalDot x A‖ ≤ ‖x‖ * intervalVecNorm A`. -/
theorem norm_intervalDot_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Fin n → NonemptyInterval ℝ) : ‖intervalDot x A‖ ≤ ‖x‖ * intervalVecNorm A := by
  have hsum_norm : ∀ s : Finset (Fin n), ‖∑ i ∈ s, x i • A i‖ ≤ ∑ i ∈ s, ‖x i • A i‖ := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (norm_interval_add_le _ _).trans (add_le_add_right ih _)
  let u : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ |x i|)
  let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ ‖A i‖)
  have hu_norm : ‖u‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
  calc ‖intervalDot x A‖ ≤ ∑ i : Fin n, ‖x i • A i‖ := hsum_norm Finset.univ
    _ = ∑ i : Fin n, |x i| * ‖A i‖ :=
        Finset.sum_congr rfl fun i _ ↦ NonemptyInterval.norm_smul (x i) (A i)
    _ = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ u v := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [u, v, mul_comm]
    _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ = ‖x‖ * intervalVecNorm A := by rw [hu_norm, intervalVecNorm_eq_euclidean_norm]

/-- A sequence in `Fin n → NonemptyInterval ℝ` is bounded from below wrt `tupleCompLe`. -/
def IsBoundedBelowSeq {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) : Prop :=
  ∃ A : Fin n → NonemptyInterval ℝ, ∀ k : ℕ, tupleCompLe A (G k)

/-- A sequence in `Fin n → NonemptyInterval ℝ` is bounded from above wrt `tupleCompLe`. -/
def IsBoundedAboveSeq {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) : Prop :=
  ∃ B : Fin n → NonemptyInterval ℝ, ∀ k : ℕ, tupleCompLe (G k) B

/-- A sequence in `Fin n → NonemptyInterval ℝ` is bounded if bounded below and above. -/
def IsBoundedSeq {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) : Prop :=
  IsBoundedBelowSeq G ∧ IsBoundedAboveSeq G

theorem isBoundedBelowSeq_def {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) :
    IsBoundedBelowSeq G ↔ ∃ A, ∀ k, tupleCompLe A (G k) := Iff.rfl

theorem isBoundedAboveSeq_def {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) :
    IsBoundedAboveSeq G ↔ ∃ B, ∀ k, tupleCompLe (G k) B := Iff.rfl

theorem isBoundedSeq_def {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ) :
    IsBoundedSeq G ↔ IsBoundedBelowSeq G ∧ IsBoundedAboveSeq G := Iff.rfl

/-- `gH`-convergence of a sequence `G : ℕ → Fin n → NonemptyInterval ℝ` to `L`:
`‖G k ⊖_{gH} L‖_{I(ℝ)^n} → 0` as `k → ∞`. -/
def ConvergesToGH {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ)
    (L : Fin n → NonemptyInterval ℝ) : Prop :=
  Tendsto (fun k ↦ intervalVecNorm (tupleGHSub (G k) L)) atTop (𝓝 0)

theorem convergesToGH_def {n : ℕ} (G : ℕ → Fin n → NonemptyInterval ℝ)
    (L : Fin n → NonemptyInterval ℝ) :
    ConvergesToGH G L ↔
      Tendsto (fun k ↦ intervalVecNorm (tupleGHSub (G k) L)) atTop (𝓝 0) := Iff.rfl

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `ConvergesToGH G L` is equivalent to coordinatewise convergence `G k i → L i` in
`NonemptyInterval ℝ` for every `i : Fin n`. -/
theorem convergesToGH_iff_coord {n : ℕ} {G : ℕ → Fin n → NonemptyInterval ℝ}
    {L : Fin n → NonemptyInterval ℝ} :
    ConvergesToGH G L ↔ ∀ i : Fin n, Tendsto (fun k ↦ G k i) atTop (𝓝 (L i)) := by
  rw [convergesToGH_def]
  refine ⟨fun h i ↦ tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
      simpa [tupleGHSub_apply, norm_markovSub] using
        norm_apply_le_intervalVecNorm (tupleGHSub (G k) L) i) h), fun h ↦ ?_⟩
  have hsum := tendsto_sum_zero Finset.univ (f := fun i k ↦ dist (G k i) (L i))
    fun i _ ↦ tendsto_iff_dist_tendsto_zero.mp (h i)
  refine squeeze_zero (fun _ ↦ intervalVecNorm_nonneg _) (fun k ↦ ?_) hsum
  exact (intervalVecNorm_le_sum_norm _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [tupleGHSub_apply, norm_markovSub])

/-- `ConvergesToGH G L` is equivalent to convergence of all lower and upper endpoint sequences
`(G k i).fst → (L i).fst` and `(G k i).snd → (L i).snd`. -/
theorem convergesToGH_iff_endpoints {n : ℕ} {G : ℕ → Fin n → NonemptyInterval ℝ}
    {L : Fin n → NonemptyInterval ℝ} :
    ConvergesToGH G L ↔
      ∀ i : Fin n, Tendsto (fun k ↦ (G k i).fst) atTop (𝓝 (L i).fst) ∧
        Tendsto (fun k ↦ (G k i).snd) atTop (𝓝 (L i).snd) :=
  convergesToGH_iff_coord.trans (forall_congr' fun _ ↦ tendsto_iff_endpoints)

/-- `ConvergesToGH G L` is equivalent to convergence in the product topology on
`Fin n → NonemptyInterval ℝ`. -/
theorem convergesToGH_iff_tendsto {n : ℕ} {G : ℕ → Fin n → NonemptyInterval ℝ}
    {L : Fin n → NonemptyInterval ℝ} : ConvergesToGH G L ↔ Tendsto G atTop (𝓝 L) := by
  rw [convergesToGH_iff_coord, tendsto_pi_nhds]


end Papers.arxiv_2104_07497
