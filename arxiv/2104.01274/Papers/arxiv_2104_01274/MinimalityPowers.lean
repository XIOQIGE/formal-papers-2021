module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.ContinuedFractions
public import Papers.arxiv_2104_01274.Presentation

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Powers of `M(±2)`, Surgery Equivalence, and Canonical Minimal Forms

Formalizes Sections 4.1–4.3 and Section 4.4 foundations of Streib (`arXiv:2104.01274v1`,
`01_ordner/06_Minimality.tex`): Example 4.1, Lemma 4.2, Corollary 4.3, Item 4.4, Theorem 4.5,
Corollary 4.6, Lemma 4.7, and Section 4.4 (`bla:min`, `sz:verylong`). Covers `M(±2)` powers and
`(±2, ±3, …, ±3, ±2)` reductions in `Matrix`/`SL`/`PSL`, `BasicSurgeryStep`/`SurgeryMove`/
`SurgeryEquiv`, `exists_surgery_to_isNCFNormalSeq`, `continuant_eq_iff_surgeryEquiv`,
`IsMinimalPresentation`, `IsMinimalSeq`, `IsCanonicalMinimalSeq`, and `shiftEndpoints`.

Source discrepancies: None.
-/

public section
open scoped MatrixGroups
namespace Papers.arxiv_2104_01274.Matrix
open _root_.Matrix

/-! ### Powers of `M(±2)` and `(±2, ±3, …, ±3, ±2)` Identities -/

@[simp, grind =] theorem continuant_replicate {R : Type*} [Ring R] (a : R) (k : ℕ) :
    continuant (List.replicate k a) = singleContinuant a ^ k := by rw [continuant_def]; simp

variable {R : Type*} [CommRing R]
private lemma singleContinuant_pm_two_pow (p : Bool) (k : ℕ) :
    let s : R := if p then 1 else -1
    singleContinuant (2 * s) ^ k = s ^ k •
      Matrix.of ![![(k : R) + 1, -(k : R) * s], ![(k : R) * s, -((k : R) - 1)]] := by
  intro s; induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ', ih, Matrix.mul_smul, singleContinuant_mul, pow_succ']
    ext i j; cases p <;> fin_cases i <;> fin_cases j <;> simp [s] <;> ring
/-- Closed-form matrix formula for `singleContinuant (2 : R) ^ k`. -/
theorem singleContinuant_two_pow (k : ℕ) : singleContinuant (2 : R) ^ k =
    Matrix.of ![![(k : R) + 1, -(k : R)], ![(k : R), -((k : R) - 1)]] := by
  simpa using singleContinuant_pm_two_pow (R := R) true k
/-- Closed-form matrix formula for `singleContinuant (-2 : R) ^ k`. -/
theorem singleContinuant_neg_two_pow (k : ℕ) : singleContinuant (-2 : R) ^ k =
    (-1 : R) ^ k • Matrix.of ![![(k : R) + 1, (k : R)], ![-(k : R), -((k : R) - 1)]] := by
  simpa using singleContinuant_pm_two_pow (R := R) false k
theorem continuant_replicate_two (k : ℕ) : continuant (List.replicate k (2 : R)) =
    Matrix.of ![![(k : R) + 1, -(k : R)], ![(k : R), -((k : R) - 1)]] := by
  rw [continuant_replicate, singleContinuant_two_pow]
theorem continuant_replicate_neg_two (k : ℕ) : continuant (List.replicate k (-2 : R)) =
    (-1 : R) ^ k • Matrix.of ![![(k : R) + 1, (k : R)], ![-(k : R), -((k : R) - 1)]] := by
  rw [continuant_replicate, singleContinuant_neg_two_pow]

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup
private lemma coe_neg_one_pow (k : ℕ) :
    (((-1 : SL(2, R)) ^ k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = (-1 : R) ^ k • 1 := by
  rw [coe_pow, coe_neg, coe_one, ← neg_one_smul R (1 : Matrix (Fin 2) (Fin 2) R), smul_pow, one_pow]
@[simp, grind =] theorem continuant_replicate (a : R) (k : ℕ) :
    continuant (List.replicate k a) = singleContinuant a ^ k := by rw [continuant_def]; simp
theorem coe_singleContinuant_two_pow (k : ℕ) :
    ((singleContinuant (2 : R) ^ k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(k : R) + 1, -(k : R)], ![(k : R), -((k : R) - 1)]] := by
  rw [coe_pow, coe_singleContinuant, Matrix.singleContinuant_two_pow]
theorem coe_singleContinuant_neg_two_pow (k : ℕ) :
    ((singleContinuant (-2 : R) ^ k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (-1 : R) ^ k • Matrix.of ![![(k : R) + 1, (k : R)], ![-(k : R), -((k : R) - 1)]] := by
  rw [coe_pow, coe_singleContinuant, Matrix.singleContinuant_neg_two_pow]
theorem coe_continuant_replicate_two (k : ℕ) :
    ((continuant (List.replicate k (2 : R)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(k : R) + 1, -(k : R)], ![(k : R), -((k : R) - 1)]] := by
  rw [continuant_replicate, coe_singleContinuant_two_pow]
theorem coe_continuant_replicate_neg_two (k : ℕ) :
    ((continuant (List.replicate k (-2 : R)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (-1 : R) ^ k • Matrix.of ![![(k : R) + 1, (k : R)], ![-(k : R), -((k : R) - 1)]] := by
  rw [continuant_replicate, coe_singleContinuant_neg_two_pow]
/-- Power-of-`2` collapse `M(a) M(2)^k M(b) = -M(a - 1, -(k + 1), b - 1)` in `SL(2, R)`. -/
theorem singleContinuant_mul_two_pow_mul (a b : R) (k : ℕ) :
    singleContinuant a * singleContinuant 2 ^ k * singleContinuant b =
      -continuant [a - 1, -((k : R) + 1), b - 1] := by
  ext i j; simp only [coe_mul, coe_neg, coe_singleContinuant_two_pow, coe_singleContinuant,
    coe_continuant, Matrix.continuant_cons, Matrix.continuant_nil, mul_one,
    Matrix.singleContinuant_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Power-of-`-2` collapse `M(a) M(-2)^k M(b) = (-1)^k M(a + 1, k + 1, b + 1)` in `SL(2, R)`. -/
theorem singleContinuant_mul_neg_two_pow_mul (a b : R) (k : ℕ) :
    singleContinuant a * singleContinuant (-2) ^ k * singleContinuant b =
      (-1 : SL(2, R)) ^ k * continuant [a + 1, (k : R) + 1, b + 1] := by
  ext i j; simp only [coe_mul, coe_neg_one_pow, coe_singleContinuant_neg_two_pow,
    coe_singleContinuant, coe_continuant, Matrix.continuant_cons, Matrix.continuant_nil, mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.singleContinuant_mul, one_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
/-- Trailing negative-entry expansion for `M(a, -(k + 1))` in `SL(2, R)`. -/
theorem continuant_pair_neg_succ (a : R) (k : ℕ) :
    continuant [a, -((k : R) + 1)] = -continuant [a, -((k : R) + 1), 0, 0] ∧
      continuant [a, -((k : R) + 1)] =
        singleContinuant (a + 1) * singleContinuant 2 ^ k * continuant [1, 0] := by
  have h1 : continuant [a, -((k : R) + 1), 0, 0] = -continuant [a, -((k : R) + 1)] := by
    simpa [continuant_zero_zero, -continuant_cons] using continuant_append [a, _] [0, 0]
  have h2 := congrArg (· * singleContinuant (0 : R)) (singleContinuant_mul_two_pow_mul (a + 1) 1 k)
  simp only [continuant_cons, continuant_nil, mul_one, mul_assoc, add_sub_cancel_right, sub_self,
    neg_mul] at h2
  refine ⟨by rw [h1, neg_neg], ?_⟩
  rw [← neg_neg (continuant _), ← h1]; simpa [mul_assoc] using h2.symm
private lemma continuant_run_232_sl (p : Bool) (a b : R) (l : ℕ) :
    let s : R := if p then 1 else -1
    continuant ([a, 2 * s] ++ List.replicate l (3 * s) ++ [2 * s, b]) =
      (-1 : SL(2, R)) ^ (if p then l + 1 else l) *
        continuant ([a - s] ++ List.replicate (l + 1) (-3 * s) ++ [b - s]) := by
  intro s; induction l generalizing a with
  | zero => ext i j; cases p <;> fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.singleContinuant_mul] <;> ring
  | succ l ih =>
    have h1 : singleContinuant a * singleContinuant (2 * s) * singleContinuant (3 * s) =
        -continuant [a - s, -2 * s, 2 * s] := by
      ext i j; cases p <;> fin_cases i <;> fin_cases j <;>
        simp [s, Matrix.singleContinuant_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    have hh : continuant ([a, 2 * s] ++ List.replicate (l + 1) (3 * s) ++ [2 * s, b]) =
        -singleContinuant (a - s) *
          continuant ([-2 * s, 2 * s] ++ List.replicate l (3 * s) ++ [2 * s, b]) := by
      simp only [List.replicate_succ, List.cons_append, List.nil_append, continuant_cons,
        continuant_append, ← mul_assoc] at h1 ⊢; rw [h1]; simp [continuant_nil, mul_assoc]
    rw [hh, ih (-2 * s), ← mul_assoc, neg_mul, (show Commute _ (-1 : SL(2, R)) by simp).pow_right _,
      ← neg_mul, ← neg_one_mul ((-1 : SL(2, R)) ^ _), ← pow_succ', mul_assoc,
      show (if p then l + 1 else l) + 1 = if p then l + 1 + 1 else l + 1 by cases p <;> rfl]
    congr 1; simp [List.replicate_succ]; congr 1; ring
/-- Reduction of `[a, 2, 3^l, 2, b]` to `[a - 1, (-3)^(l + 1), b - 1]` up to sign in `SL(2, R)`. -/
theorem continuant_two_threes_two (a b : R) (l : ℕ) :
    continuant ([a, 2] ++ List.replicate l 3 ++ [2, b]) = (-1 : SL(2, R)) ^ (l + 1) *
      continuant ([a - 1] ++ List.replicate (l + 1) (-3) ++ [b - 1]) := by
  simpa using continuant_run_232_sl true a b l
/-- Reduction of `[a, -2, (-3)^l, -2, b]` to `[a + 1, 3^(l + 1), b + 1]` up to sign. -/
theorem continuant_neg_two_neg_threes_neg_two (a b : R) (l : ℕ) :
    continuant ([a, -2] ++ List.replicate l (-3) ++ [-2, b]) = (-1 : SL(2, R)) ^ l *
      continuant ([a + 1] ++ List.replicate (l + 1) 3 ++ [b + 1]) := by
  simpa [sub_neg_eq_add] using continuant_run_232_sl false a b l
end SpecialLinearGroup

namespace ProjectiveSpecialLinearGroup
open _root_.Matrix.ProjectiveSpecialLinearGroup
private lemma mk_neg_one_pow_mul (k : ℕ) (A : SL(2, R)) :
    (((-1 : SL(2, R)) ^ k * A : SL(2, R)) : PSL(2, R)) = (A : PSL(2, R)) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ', mul_assoc, neg_one_mul, mk_neg, ih]
private lemma continuant_mid_sl {u v m₁ m₂ : List R} {k : ℕ}
    (h : SpecialLinearGroup.continuant m₁ =
      (-1 : SL(2, R)) ^ k * SpecialLinearGroup.continuant m₂) :
    continuant (u ++ m₁ ++ v) = continuant (u ++ m₂ ++ v) := by
  simp only [continuant_append]; congr 2; rw [← mk_continuant, h, mk_neg_one_pow_mul, mk_continuant]
@[simp, grind =] theorem continuant_replicate (a : R) (k : ℕ) :
    continuant (List.replicate k a) = singleContinuant a ^ k := by rw [continuant_def]; simp
/-- Closed-form power `singleContinuant (2 : R) ^ k` in `PSL(2, R)`. -/
theorem singleContinuant_two_pow (k : ℕ) :
    let B : SL(2, R) := ⟨Matrix.of ![![(k : R) + 1, -(k : R)], ![(k : R), -((k : R) - 1)]],
      by rw [Matrix.det_fin_two]; simp; ring⟩
    singleContinuant (2 : R) ^ k = (B : PSL(2, R)) := by
  intro B; rw [← mk_singleContinuant, ← QuotientGroup.mk_pow]
  exact congrArg QuotientGroup.mk (Subtype.ext (SpecialLinearGroup.coe_singleContinuant_two_pow k))
/-- Closed-form power `singleContinuant (-2 : R) ^ k` in `PSL(2, R)`, dropping `(-1)^k`. -/
theorem singleContinuant_neg_two_pow (k : ℕ) :
    let B : SL(2, R) := ⟨Matrix.of ![![(k : R) + 1, (k : R)], ![-(k : R), -((k : R) - 1)]],
      by rw [Matrix.det_fin_two]; simp; ring⟩
    singleContinuant (-2 : R) ^ k = (B : PSL(2, R)) := by
  intro B; have hsl : SpecialLinearGroup.singleContinuant (-2 : R) ^ k = (-1 : SL(2, R)) ^ k * B :=
    Subtype.ext (by rw [SpecialLinearGroup.coe_singleContinuant_neg_two_pow,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg_one_pow, Matrix.smul_mul, one_mul])
  rw [← mk_singleContinuant, ← QuotientGroup.mk_pow, hsl, mk_neg_one_pow_mul]
theorem singleContinuant_mul_two_pow_mul (a b : R) (k : ℕ) :
    singleContinuant a * singleContinuant 2 ^ k * singleContinuant b =
      continuant [a - 1, -((k : R) + 1), b - 1] := by
  simp only [← mk_singleContinuant, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
    SpecialLinearGroup.singleContinuant_mul_two_pow_mul, mk_neg, mk_continuant]
theorem singleContinuant_mul_neg_two_pow_mul (a b : R) (k : ℕ) :
    singleContinuant a * singleContinuant (-2) ^ k * singleContinuant b =
      continuant [a + 1, (k : R) + 1, b + 1] := by
  simp only [← mk_singleContinuant, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
    SpecialLinearGroup.singleContinuant_mul_neg_two_pow_mul, mk_neg_one_pow_mul, mk_continuant]
theorem continuant_append_replicate_two (u v : List R) (a b : R) (k : ℕ) :
    continuant (u ++ [a] ++ List.replicate k 2 ++ [b] ++ v) =
      continuant (u ++ [a - 1, -((k : R) + 1), b - 1] ++ v) := by
  simp only [continuant_append, continuant_singleton, continuant_replicate,
    ← singleContinuant_mul_two_pow_mul, mul_assoc]
theorem continuant_append_replicate_neg_two (u v : List R) (a b : R) (k : ℕ) :
    continuant (u ++ [a] ++ List.replicate k (-2) ++ [b] ++ v) =
      continuant (u ++ [a + 1, (k : R) + 1, b + 1] ++ v) := by
  simp only [continuant_append, continuant_singleton, continuant_replicate,
    ← singleContinuant_mul_neg_two_pow_mul, mul_assoc]
theorem continuant_pair_neg_succ (a : R) (k : ℕ) :
    continuant [a, -((k : R) + 1)] = continuant [a, -((k : R) + 1), 0, 0] ∧
      continuant [a, -((k : R) + 1)] =
        singleContinuant (a + 1) * singleContinuant 2 ^ k * continuant [1, 0] := by
  obtain ⟨h1, h2⟩ := SpecialLinearGroup.continuant_pair_neg_succ a k
  exact ⟨by rw [← mk_continuant, h1, mk_neg, mk_continuant], by
    rw [← mk_continuant, h2]; simp [QuotientGroup.mk_mul, QuotientGroup.mk_pow]⟩
theorem continuant_append_pair_neg_succ (u : List R) (a : R) (k : ℕ) :
    continuant (u ++ [a, -((k : R) + 1)]) =
      continuant (u ++ [a + 1] ++ List.replicate k 2 ++ [1, 0]) := by
  simp only [continuant_append, continuant_singleton, continuant_replicate, mul_assoc]
  rw [(continuant_pair_neg_succ a k).2, mul_assoc]
theorem continuant_append_two_threes_two (u v : List R) (a b : R) (l : ℕ) :
    continuant (u ++ [a, 2] ++ List.replicate l 3 ++ [2, b] ++ v) =
      continuant (u ++ [a - 1] ++ List.replicate (l + 1) (-3) ++ [b - 1] ++ v) := by
  simpa only [List.append_assoc] using continuant_mid_sl (u := u) (v := v)
    (SpecialLinearGroup.continuant_two_threes_two a b l)
theorem continuant_append_neg_two_neg_threes_neg_two (u v : List R) (a b : R) (l : ℕ) :
    continuant (u ++ [a, -2] ++ List.replicate l (-3) ++ [-2, b] ++ v) =
      continuant (u ++ [a + 1] ++ List.replicate (l + 1) 3 ++ [b + 1] ++ v) := by
  simpa only [List.append_assoc] using continuant_mid_sl (u := u) (v := v)
    (SpecialLinearGroup.continuant_neg_two_neg_threes_neg_two a b l)
/-- Explicit non-minimality example: `[[38, -17], [9, -4]] = M(5, 2, 2, 2, 3) = M(4, -4, 2)`. -/
theorem continuant_example_not_short :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![38, -17], ![9, -4]], by decide⟩
    (A : PSL(2, ℤ)) = continuant [5, 2, 2, 2, 3] ∧
      (A : PSL(2, ℤ)) = continuant [5, 2, 2, 2, 3, 0, 0] ∧
      (A : PSL(2, ℤ)) = continuant [4, -4, 2] := by
  intro A; have h1 : (A : PSL(2, ℤ)) = continuant [5, 2, 2, 2, 3] := by
    rw [← mk_continuant]; refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.singleContinuant_mul]
  exact ⟨h1, h1.trans (by simpa [continuant_zero_zero, -continuant_cons] using
      (continuant_append ([5, 2, 2, 2, 3] : List ℤ) [0, 0]).symm),
    h1.trans (by simpa using continuant_append_replicate_two ([] : List ℤ) [] 5 3 3)⟩

/-! ### Surgery Moves, Reachability to NCF Normal Form, and Surgery Completeness -/

/-- The six basic forward surgery operations on integer continuant sequences. -/
inductive BasicSurgeryStep : List ℤ → List ℤ → Prop
  | surgeryOne (u v) (a b) : BasicSurgeryStep (u ++ [a, 1, b] ++ v) (u ++ [a - 1, b - 1] ++ v)
  | surgeryNegOne (u v) (a b) : BasicSurgeryStep (u ++ [a, -1, b] ++ v) (u ++ [a + 1, b + 1] ++ v)
  | surgeryZero (u v) (a b) : BasicSurgeryStep (u ++ [a, 0, b] ++ v) (u ++ [a + b] ++ v)
  | surgeryNegEntry (u v : List ℤ) (a b : ℤ) {k : ℕ} (hk : 1 ≤ k) :
      BasicSurgeryStep (u ++ [a, -(k : ℤ), b] ++ v)
        (u ++ [a + 1] ++ List.replicate (k - 1) 2 ++ [b + 1] ++ v)
  | surgeryNegTwos (u v : List ℤ) (a b : ℤ) (k : ℕ) :
      BasicSurgeryStep (u ++ [a] ++ List.replicate k (-2) ++ [b] ++ v)
        (u ++ [a + 1, (k : ℤ) + 1, b + 1] ++ v)
  | surgeryLastNeg (u : List ℤ) (a : ℤ) {k : ℕ} (hk : 1 ≤ k) :
      BasicSurgeryStep (u ++ [a, -(k : ℤ)]) (u ++ [a + 1] ++ List.replicate (k - 1) 2 ++ [1, 0])
/-- Every basic surgery step preserves the represented element of `PSL(2, ℤ)`. -/
theorem BasicSurgeryStep.continuant_eq {c₁ c₂ : List ℤ} (h : BasicSurgeryStep c₁ c₂) :
    continuant c₁ = continuant c₂ := by cases h with
  | surgeryOne u v a b => simpa [sub_add_cancel] using
      (continuant_append_pair_eq_add_one u v (a - 1) (b - 1)).symm
  | surgeryNegOne u v a b => simpa [add_sub_cancel_right] using
      (continuant_append_pair_eq_sub_one u v (a + 1) (b + 1)).symm
  | surgeryZero u v a b => exact continuant_append_zero_collapse u v a b
  | @surgeryNegEntry u v a b k hk =>
    simpa [add_sub_cancel_right, show -(((k - 1 : ℕ) : ℤ) + 1) = -(k : ℤ) by omega] using
      (continuant_append_replicate_two u v (a + 1) (b + 1) (k - 1)).symm
  | surgeryNegTwos u v a b k => exact continuant_append_replicate_neg_two u v a b k
  | @surgeryLastNeg u a k hk => simpa [show -(((k - 1 : ℕ) : ℤ) + 1) = -(k : ℤ) by omega] using
      continuant_append_pair_neg_succ u a (k - 1)
theorem BasicSurgeryStep.ne_nil_left {c₁ c₂} (h : BasicSurgeryStep c₁ c₂) : c₁ ≠ [] := by
  cases h <;> simp
theorem BasicSurgeryStep.ne_nil_right {c₁ c₂} (h : BasicSurgeryStep c₁ c₂) : c₂ ≠ [] := by
  cases h <;> simp
/-- Symmetric single surgery move (a basic surgery step or its inverse). -/
def SurgeryMove (c₁ c₂ : List ℤ) : Prop := BasicSurgeryStep c₁ c₂ ∨ BasicSurgeryStep c₂ c₁
theorem surgeryMove_def (c₁ c₂ : List ℤ) :
    SurgeryMove c₁ c₂ ↔ BasicSurgeryStep c₁ c₂ ∨ BasicSurgeryStep c₂ c₁ := Iff.rfl
@[simp, grind =] theorem surgeryMove_iff (c₁ c₂ : List ℤ) :
    SurgeryMove c₁ c₂ ↔ BasicSurgeryStep c₁ c₂ ∨ BasicSurgeryStep c₂ c₁ := Iff.rfl
theorem SurgeryMove.symm {c₁ c₂} (h : SurgeryMove c₁ c₂) : SurgeryMove c₂ c₁ := h.elim .inr .inl
theorem SurgeryMove.continuant_eq {c₁ c₂} (h : SurgeryMove c₁ c₂) : continuant c₁ = continuant c₂ :=
  h.elim BasicSurgeryStep.continuant_eq (·.continuant_eq.symm)
/-- Appending `[0, 0]` to any nonempty sequence is a single inverse zero-surgery move. -/
theorem surgeryMove_append_zero_zero (c : List ℤ) (hc : c ≠ []) : SurgeryMove c (c ++ [0, 0]) :=
  .inr (by
    set u := c.dropLast; set a := c.getLast hc
    rw [← List.dropLast_append_getLast hc]
    simpa [List.append_assoc] using BasicSurgeryStep.surgeryZero u [] a 0)
/-- Reflexive-transitive closure of `SurgeryMove`. -/
def SurgeryEquiv : List ℤ → List ℤ → Prop := Relation.ReflTransGen SurgeryMove
theorem surgeryEquiv_def (c₁ c₂ : List ℤ) :
    SurgeryEquiv c₁ c₂ ↔ Relation.ReflTransGen SurgeryMove c₁ c₂ := Iff.rfl
@[simp] theorem SurgeryEquiv.refl (c : List ℤ) : SurgeryEquiv c c := Relation.ReflTransGen.refl
theorem SurgeryEquiv.trans {c₁ c₂ c₃} (h₁ : SurgeryEquiv c₁ c₂) (h₂ : SurgeryEquiv c₂ c₃) :
    SurgeryEquiv c₁ c₃ := Relation.ReflTransGen.trans h₁ h₂
theorem SurgeryEquiv.single {c₁ c₂} (h : SurgeryMove c₁ c₂) : SurgeryEquiv c₁ c₂ :=
  Relation.ReflTransGen.single h
theorem SurgeryEquiv.symm {c₁ c₂} (h : SurgeryEquiv c₁ c₂) : SurgeryEquiv c₂ c₁ :=
  h.rec (.refl _) fun _ hst ih ↦ (SurgeryEquiv.single hst.symm).trans ih
theorem SurgeryEquiv.of_basic {c₁ c₂} (h : BasicSurgeryStep c₁ c₂) : SurgeryEquiv c₁ c₂ :=
  .single (.inl h)
theorem SurgeryEquiv.of_basic_symm {c₁ c₂} (h : BasicSurgeryStep c₂ c₁) : SurgeryEquiv c₁ c₂ :=
  .single (.inr h)
theorem SurgeryEquiv.continuant_eq {c₁ c₂} (h : SurgeryEquiv c₁ c₂) :
    continuant c₁ = continuant c₂ := h.rec rfl fun _ hst ih ↦ ih.trans hst.continuant_eq
theorem SurgeryEquiv.ne_nil_iff {c₁ c₂} (h : SurgeryEquiv c₁ c₂) : c₁ ≠ [] ↔ c₂ ≠ [] :=
  h.rec Iff.rfl fun _ hst ih ↦ ih.trans
    ⟨fun _ ↦ hst.elim (·.ne_nil_right) (·.ne_nil_left),
      fun _ ↦ hst.elim (·.ne_nil_left) (·.ne_nil_right)⟩
private def interior (c : List ℤ) : List ℤ := (c.drop 1).dropLast
private def interiorNegSum (c : List ℤ) : ℕ := ((interior c).map fun x : ℤ ↦ (-x).toNat).sum
private lemma mem_interior_iff {c : List ℤ} {x : ℤ} :
    x ∈ interior c ↔ ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < c.length), c[i] = x := by
  rw [interior, List.mem_iff_getElem]; refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun ⟨i, h1, h2, h⟩ ↦ ?_⟩
  · simp only [List.length_dropLast, List.length_drop] at hj
    exact ⟨j + 1, by omega, by omega, by simpa [List.getElem_dropLast] using h⟩
  · exact ⟨i - 1, by simp [List.length_dropLast]; omega, by
      rw [List.getElem_dropLast, List.getElem_drop]; simpa [show 1 + (i - 1) = i by omega] using h⟩
private lemma split_interior_mem {c : List ℤ} {x : ℤ} (hx : x ∈ interior c) :
    ∃ u v : List ℤ, ∃ a b : ℤ, c = u ++ [a] ++ [x] ++ [b] ++ v := by
  obtain ⟨i, hi₁, hi₂, rfl⟩ := mem_interior_iff.mp hx
  have ht := (List.take_append_drop (i - 1) c).symm
  rw [List.drop_eq_getElem_cons (by omega), show i - 1 + 1 = i by omega,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at ht
  exact ⟨c.take (i - 1), c.drop (i + 2), c[i - 1], c[i + 1],
    ht.trans (by simp only [List.append_assoc, List.cons_append, List.nil_append])⟩
private lemma interior_splice (u w v : List ℤ) (a b : ℤ) : interior (u ++ [a] ++ w ++ [b] ++ v) =
    (if u = [] then [] else u.tail ++ [a]) ++ w ++ (if v = [] then [] else [b] ++ v.dropLast) := by
  rw [interior, show (u ++ [a] ++ w ++ [b] ++ v).drop 1 =
    (if u = [] then [] else u.tail ++ [a]) ++ w ++ [b] ++ v by cases u <;> simp [List.append_assoc]]
  rcases v with _ | ⟨_, _⟩ <;> simp [List.dropLast_append_of_ne_nil, List.append_assoc]
private lemma mem_interior_splice {u w v : List ℤ} {a b x : ℤ} :
    x ∈ interior (u ++ [a] ++ w ++ [b] ++ v) ↔
      (u ≠ [] ∧ (x ∈ u.tail ∨ x = a)) ∨ x ∈ w ∨ (v ≠ [] ∧ (x = b ∨ x ∈ v.dropLast)) := by
  rw [interior_splice]; by_cases hu : u = [] <;> by_cases hv : v = [] <;> simp [hu, hv, or_assoc]
private lemma exists_shorter_step_small {c : List ℤ} {x : ℤ} (hx : x ∈ interior c)
    (hsm : |x| < 2) : ∃ c' : List ℤ, BasicSurgeryStep c c' ∧ c'.length < c.length := by
  obtain ⟨u, v, a, b, hsp⟩ := split_interior_mem hx
  rw [hsp.trans (by simp [List.append_assoc] : u ++ [a] ++ [x] ++ [b] ++ v = u ++ [a, x, b] ++ v)]
  rcases (show x = 1 ∨ x = -1 ∨ x = 0 by rw [abs_lt] at hsm; omega) with rfl | rfl | rfl
  · exact ⟨_, .surgeryOne u v a b, by simp⟩
  · exact ⟨_, .surgeryNegOne u v a b, by simp⟩
  · exact ⟨_, .surgeryZero u v a b, by simp⟩
private lemma interiorNegSum_splice_lt {u w w' v : List ℤ} {a b : ℤ}
    (hw' : ∀ x ∈ w', 0 ≤ x) (hw : ∃ x ∈ w, x < 0) :
    interiorNegSum (u ++ [a + 1] ++ w' ++ [b + 1] ++ v) <
      interiorNegSum (u ++ [a] ++ w ++ [b] ++ v) := by
  simp only [interiorNegSum, interior_splice, List.map_append, List.sum_append]
  set f : ℤ → ℕ := fun x ↦ (-x).toNat
  have hu : ((if u = [] then [] else u.tail ++ [a + 1]).map f).sum ≤
      ((if u = [] then [] else u.tail ++ [a]).map f).sum := by split_ifs <;> simp [f]; omega
  have hv : ((if v = [] then [] else [b + 1] ++ v.dropLast).map f).sum ≤
      ((if v = [] then [] else [b] ++ v.dropLast).map f).sum := by split_ifs <;> simp [f]; omega
  have hw0 : (w'.map f).sum = 0 := List.sum_eq_zero_iff.mpr fun _ h ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; have := hw' x hx; simp only [f]; omega
  obtain ⟨x, hx, hxn⟩ := hw; have : 0 < f x := by simp only [f]; omega
  have := List.le_sum_of_mem (List.mem_map_of_mem hx (f := f)); omega

/-- Every nonempty integer sequence transforms by finitely many surgery moves into an NCF
normal-form sequence representing the same element of `PSL(2, ℤ)`. -/
theorem exists_surgery_to_isNCFNormalSeq {c : List ℤ} (hc : c ≠ []) :
    ∃ q : List ℤ, IsNCFNormalSeq q ∧ SurgeryEquiv c q ∧ continuant q = continuant c := by
  have h1 : ∀ s d, d ≠ [] → interiorNegSum d = s →
      ∃ d', d' ≠ [] ∧ SurgeryEquiv (d ++ [0]) (d' ++ [0]) ∧ ∀ x ∈ interior d', 0 ≤ x := fun s ↦ by
    induction s using Nat.strong_induction_on with | ind s ihs =>
      intro d hd hsum; by_cases hall : ∀ x ∈ interior d, 0 ≤ x; · exact ⟨d, hd, .refl _, hall⟩
      · push Not at hall; obtain ⟨x, hx, hxn⟩ := hall
        obtain ⟨u, v, a, b, hsp⟩ := split_interior_mem hx; set k : ℕ := (-x).toNat
        set d₁ := u ++ [a + 1] ++ List.replicate (k - 1) 2 ++ [b + 1] ++ v
        obtain ⟨d', hd', heq, hg⟩ := ihs _ (hsum ▸ hsp ▸ interiorNegSum_splice_lt
          (fun y hy ↦ by simp only [List.mem_replicate] at hy; omega) ⟨x, by simp, hxn⟩)
          d₁ (by simp [d₁]) rfl
        have hst : BasicSurgeryStep (d ++ [0]) (d₁ ++ [0]) := by
          rw [hsp, show x = -(k : ℤ) by omega]
          simpa [d₁, List.append_assoc] using
            BasicSurgeryStep.surgeryNegEntry u (v ++ [0]) a b (by omega)
        exact ⟨d', hd', (SurgeryEquiv.of_basic hst).trans heq, hg⟩
  have h2 : ∀ n d, d ≠ [] → (∀ x ∈ interior d, 0 ≤ x) → d.length = n →
      ∃ d', d' ≠ [] ∧ SurgeryEquiv (d ++ [0]) (d' ++ [0]) ∧ ∀ x ∈ interior d', 2 ≤ x := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ihn =>
      intro d hd hall hlen
      if h0 : (0 : ℤ) ∈ interior d then
        obtain ⟨u, v, a, b, hsp⟩ := split_interior_mem h0
        have h0' : ∀ y ∈ interior (u ++ [a + b] ++ v), 0 ≤ y := fun y hy ↦ by
          have hm : (u ≠ [] ∧ y ∈ u.tail) ∨ (u ≠ [] ∧ v ≠ [] ∧ y = a + b) ∨
              (v ≠ [] ∧ y ∈ v.dropLast) := by
            rw [interior] at hy; rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
              simp [List.dropLast_append_of_ne_nil, List.append_assoc] at hy ⊢ <;> tauto
          rcases hm with ⟨hu, hy⟩ | ⟨hu, hv, rfl⟩ | ⟨hv, hy⟩
          · exact hall y (hsp ▸ mem_interior_splice.mpr (.inl ⟨hu, .inl hy⟩))
          · have := hall a (hsp ▸ mem_interior_splice.mpr (.inl ⟨hu, .inr rfl⟩))
            have := hall b (hsp ▸ mem_interior_splice.mpr (.inr (.inr ⟨hv, .inl rfl⟩))); omega
          · exact hall y (hsp ▸ mem_interior_splice.mpr (.inr (.inr ⟨hv, .inr hy⟩)))
        have hst : BasicSurgeryStep (d ++ [0]) ((u ++ [a + b] ++ v) ++ [0]) := by
          rw [hsp]; simpa [List.append_assoc] using BasicSurgeryStep.surgeryZero u (v ++ [0]) a b
        obtain ⟨d', hd', heq, hg⟩ := ihn _ (by rw [← hlen, hsp]; simp) _ (by simp) h0' rfl
        exact ⟨d', hd', (SurgeryEquiv.of_basic hst).trans heq, hg⟩
      else
        have hpos : ∀ z ∈ interior d, 1 ≤ z := fun z hz ↦ by
          have := hall z hz; have : z ≠ 0 := fun h ↦ h0 (h ▸ hz); omega
        if h1 : (1 : ℤ) ∈ interior d then
          obtain ⟨u, v, a, b, hsp⟩ := split_interior_mem h1
          have h0' : ∀ y ∈ interior (u ++ [a - 1, b - 1] ++ v), 0 ≤ y := fun y hy ↦ by
            rw [show u ++ [a - 1, b - 1] ++ v = u ++ [a - 1] ++ [] ++ [b - 1] ++ v by simp] at hy
            rcases mem_interior_splice.mp hy with ⟨hu, hy | rfl⟩ | hy | ⟨hv, rfl | hy⟩
            · exact hall y (hsp ▸ mem_interior_splice.mpr (.inl ⟨hu, .inl hy⟩))
            · have := hpos a (hsp ▸ mem_interior_splice.mpr (.inl ⟨hu, .inr rfl⟩)); omega
            · simp at hy
            · have := hpos b (hsp ▸ mem_interior_splice.mpr (.inr (.inr ⟨hv, .inl rfl⟩))); omega
            · exact hall y (hsp ▸ mem_interior_splice.mpr (.inr (.inr ⟨hv, .inr hy⟩)))
          have hst : BasicSurgeryStep (d ++ [0]) ((u ++ [a - 1, b - 1] ++ v) ++ [0]) := by
            rw [hsp]; simpa [List.append_assoc] using BasicSurgeryStep.surgeryOne u (v ++ [0]) a b
          obtain ⟨d', hd', heq, hg⟩ := ihn _ (by rw [← hlen, hsp]; simp) _ (by simp) h0' rfl
          exact ⟨d', hd', (SurgeryEquiv.of_basic hst).trans heq, hg⟩
        else exact ⟨d, hd, .refl _, fun x hx ↦ by
            have := hpos x hx; have : x ≠ 1 := fun h ↦ h1 (h ▸ hx); omega⟩
  obtain ⟨d₁, hd₁, heq1, hall⟩ := h1 _ (c ++ [0]) (by simp) rfl
  obtain ⟨d₂, hd₂, heq2, hge⟩ := h2 _ d₁ hd₁ hall rfl
  have h0 : SurgeryMove c ((c ++ [0]) ++ [0]) := by
    simpa [List.append_assoc] using surgeryMove_append_zero_zero c hc
  have heq := (SurgeryEquiv.single h0).trans (heq1.trans heq2)
  refine ⟨d₂ ++ [0], (isNCFNormalSeq_iff _).mpr ⟨by
    have := List.length_pos_iff_ne_nil.mpr hd₂; simp; omega, by simp, fun i hi₁ hi₂ ↦ by
      simp only [List.length_append, List.length_singleton] at hi₁
      rw [List.getElem_append_left (by omega)]
      exact hge _ (mem_interior_iff.mpr ⟨i, hi₂, by omega, rfl⟩)⟩, heq, heq.continuant_eq.symm⟩

/-- Two nonempty integer sequences represent the same element of `PSL(2, ℤ)` if and only if they
are connected by finitely many surgery moves. -/
theorem continuant_eq_iff_surgeryEquiv {c₁ c₂ : List ℤ} (hc₁ : c₁ ≠ []) (hc₂ : c₂ ≠ []) :
    continuant c₁ = continuant c₂ ↔ SurgeryEquiv c₁ c₂ := by
  refine ⟨fun h ↦ ?_, SurgeryEquiv.continuant_eq⟩
  obtain ⟨q₁, hq₁, heq₁, hc1⟩ := exists_surgery_to_isNCFNormalSeq hc₁
  obtain ⟨q₂, hq₂, heq₂, hc2⟩ := exists_surgery_to_isNCFNormalSeq hc₂
  have h1 := eq_ncfPresentation_of_isNCFPresentation ((isNCFPresentation_iff _ _).mpr
    ⟨(isPresentation_iff _ _).mpr ⟨heq₁.ne_nil_iff.mp hc₁, hc1⟩, hq₁⟩)
  have h2 := eq_ncfPresentation_of_isNCFPresentation ((isNCFPresentation_iff _ _).mpr
    ⟨(isPresentation_iff _ _).mpr ⟨heq₂.ne_nil_iff.mp hc₂, hc2.trans h.symm⟩, hq₂⟩)
  exact heq₁.trans ((h1.trans h2.symm) ▸ heq₂.symm)

/-! ### Minimal Presentations, Canonical Minimal Sequences, and Endpoint Shifting -/

/-- A presentation `c` of `g ∈ PSL(2, ℤ)` is minimal if no presentation of `g` is shorter. -/
def IsMinimalPresentation (g : PSL(2, ℤ)) (c : List ℤ) : Prop :=
  IsPresentation g c ∧ ∀ c', IsPresentation g c' → c.length ≤ c'.length
theorem isMinimalPresentation_def (g : PSL(2, ℤ)) (c : List ℤ) : IsMinimalPresentation g c ↔
    IsPresentation g c ∧ ∀ c', IsPresentation g c' → c.length ≤ c'.length := Iff.rfl
@[simp, grind =] theorem isMinimalPresentation_iff (g : PSL(2, ℤ)) (c : List ℤ) :
    IsMinimalPresentation g c ↔
      IsPresentation g c ∧ ∀ c', IsPresentation g c' → c.length ≤ c'.length := Iff.rfl
/-- `c` contains an interior block `(2, 3, …, 3, 2)` with nonempty prefix and suffix. -/
def HasInterior232 (c : List ℤ) : Prop :=
  ∃ u v : List ℤ, u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v
theorem hasInterior232_def (c : List ℤ) : HasInterior232 c ↔ ∃ u v : List ℤ,
    u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl
@[simp, grind =] theorem hasInterior232_iff (c : List ℤ) : HasInterior232 c ↔ ∃ u v : List ℤ,
    u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl
/-- `c` contains an interior block `(-2, -3, …, -3, -2)` with nonempty prefix and suffix. -/
def HasInteriorNeg232 (c : List ℤ) : Prop :=
  ∃ u v : List ℤ, u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v
theorem hasInteriorNeg232_def (c : List ℤ) : HasInteriorNeg232 c ↔ ∃ u v : List ℤ,
    u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v := Iff.rfl
@[simp, grind =] theorem hasInteriorNeg232_iff (c : List ℤ) : HasInteriorNeg232 c ↔ ∃ u v : List ℤ,
    u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v := Iff.rfl
/-- Nonempty sequence with interior `|cᵢ| ≥ 2` and no interior `(±2, ±3, …, ±3, ±2)` block. -/
def IsMinimalSeq (c : List ℤ) : Prop :=
  c ≠ [] ∧ (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ |c[i]|) ∧
    ¬ HasInterior232 c ∧ ¬ HasInteriorNeg232 c
theorem isMinimalSeq_def (c : List ℤ) : IsMinimalSeq c ↔ c ≠ [] ∧
    (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ |c[i]|) ∧
      ¬ HasInterior232 c ∧ ¬ HasInteriorNeg232 c := Iff.rfl
@[simp, grind =] theorem isMinimalSeq_iff (c : List ℤ) : IsMinimalSeq c ↔ c ≠ [] ∧
    (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ |c[i]|) ∧
      ¬ HasInterior232 c ∧ ¬ HasInteriorNeg232 c := Iff.rfl
/-- Canonical minimal sequence: nonempty, no interior `{-2, -1, 0, 1}` or `(2, 3, …, 3, 2)`. -/
def IsCanonicalMinimalSeq (c : List ℤ) : Prop :=
  c ≠ [] ∧ (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ c[i] ∨ c[i] ≤ -3) ∧ ¬ HasInterior232 c
theorem isCanonicalMinimalSeq_def (c : List ℤ) : IsCanonicalMinimalSeq c ↔ c ≠ [] ∧
    (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ c[i] ∨ c[i] ≤ -3) ∧ ¬ HasInterior232 c := Iff.rfl
@[simp, grind =] theorem isCanonicalMinimalSeq_iff (c : List ℤ) : IsCanonicalMinimalSeq c ↔
    c ≠ [] ∧ (∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ c[i] ∨ c[i] ≤ -3) ∧
      ¬ HasInterior232 c := Iff.rfl

private lemma hasInteriorRun_iff (c : List ℤ) (e m : ℤ) :
    (∃ u v : List ℤ, u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ, c = u ++ [e] ++ List.replicate l m ++ [e] ++ v) ↔
      ∃ s t : ℕ, 0 < s ∧ s < t ∧ t + 1 < c.length ∧ c[s]? = some e ∧ c[t]? = some e ∧
        ∀ j, s < j → j < t → c[j]? = some m := by
  refine ⟨fun ⟨u, v, hu, hv, l, h⟩ ↦ ?_, fun ⟨s, t, hs, hst, ht, hcs, hct, hmid⟩ ↦ ?_⟩
  · subst h; have := List.length_pos_iff_ne_nil.mpr hu; have := List.length_pos_iff_ne_nil.mpr hv
    refine ⟨u.length, u.length + l + 1, by omega, by omega, by simp; omega, ?_, ?_, fun _ _ _ ↦ ?_⟩
    all_goals simp only [List.append_assoc, List.getElem?_append, List.getElem?_cons,
      List.getElem?_replicate, List.length_replicate, List.length_cons, List.length_nil]
    all_goals split_ifs <;> first | rfl | omega
  · refine ⟨c.take s, c.drop (t + 1), List.ne_nil_of_length_pos (by simp; omega),
      List.ne_nil_of_length_pos (by simp; omega), t - s - 1, List.ext_getElem? fun i ↦ ?_⟩
    simp only [List.append_assoc, List.singleton_append, List.getElem?_append, List.getElem?_cons,
      List.getElem?_replicate, List.getElem?_take, List.getElem?_drop, List.length_take,
      Nat.min_eq_left (by omega : s ≤ c.length), List.length_replicate, List.length_cons]
    split_ifs <;> first | rfl | omega | (exact (show i = s by omega) ▸ hcs) |
      (exact hmid i (by omega) (by omega)) | (exact (show i = t by omega) ▸ hct) | (congr 1; omega)
/-- Every canonical minimal sequence is a minimal sequence. -/
theorem IsCanonicalMinimalSeq.isMinimalSeq {c : List ℤ} (hc : IsCanonicalMinimalSeq c) :
    IsMinimalSeq c := by
  refine ⟨hc.1, fun i hi₁ hi₂ ↦ ?_, hc.2.2, fun hneg ↦ ?_⟩
  · rw [le_abs]; rcases hc.2.1 i hi₁ hi₂ with h | h <;> omega
  · obtain ⟨s, t, hs, _, ht, hcs, _, _⟩ := (hasInteriorRun_iff c (-2) (-3)).mp hneg
    have := (List.getElem?_eq_some_iff.mp hcs).2; rcases hc.2.1 s hs (by omega) with h | h <;> omega
private lemma exists_shorter_232_aux {c : List ℤ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : ∃ u v : List ℤ, u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ,
      c = u ++ [2 * s] ++ List.replicate l (3 * s) ++ [2 * s] ++ v) :
    ∃ c' : List ℤ, c' ≠ [] ∧ continuant c' = continuant c ∧ c'.length < c.length := by
  obtain ⟨u, v, hu, hv, l, rfl⟩ := h
  refine ⟨u.dropLast ++ [u.getLast hu - s] ++ List.replicate (l + 1) (-3 * s) ++
      [v.head hv - s] ++ v.tail, by simp, ?_, by
    have := List.length_pos_iff_ne_nil.mpr hu; have := List.length_pos_iff_ne_nil.mpr hv
    simp [List.length_dropLast, List.length_tail]; omega⟩
  rw [show u ++ [2 * s] ++ List.replicate l (3 * s) ++ [2 * s] ++ v = u.dropLast ++
    [u.getLast hu, 2 * s] ++ List.replicate l (3 * s) ++ [2 * s, v.head hv] ++ v.tail by
    conv_lhs => rw [← List.dropLast_append_getLast hu, ← List.cons_head_tail hv]
    simp [List.append_assoc]]
  rcases hs with rfl | rfl
  · simpa using (continuant_append_two_threes_two u.dropLast v.tail
      (u.getLast hu) (v.head hv) l).symm
  · simpa [sub_neg_eq_add] using (continuant_append_neg_two_neg_threes_neg_two u.dropLast v.tail
      (u.getLast hu) (v.head hv) l).symm
/-- Every minimal presentation of `g ∈ PSL(2, ℤ)` satisfies `IsMinimalSeq`. -/
theorem IsMinimalPresentation.isMinimalSeq {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsMinimalPresentation g c) : IsMinimalSeq c := by
  have hl : ∀ {c'}, c' ≠ [] → continuant c' = continuant c → c.length ≤ c'.length :=
    fun hn hc ↦ h.2 _ ((isPresentation_iff _ _).mpr ⟨hn, hc.trans h.1.continuant_eq⟩)
  refine ⟨h.1.ne_nil, fun i hi₁ hi₂ ↦ by_contra fun hlt ↦ ?_, fun h232 ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨_, hst, _⟩ := exists_shorter_step_small (mem_interior_iff.mpr ⟨i, hi₁, hi₂, rfl⟩)
      (not_le.mp hlt); have := hl hst.ne_nil_right hst.continuant_eq.symm; omega
  · obtain ⟨_, hne, hct, _⟩ := exists_shorter_232_aux (.inl rfl) (by simpa using h232)
    have := hl hne hct; omega
  · obtain ⟨_, hne, hct, _⟩ := exists_shorter_232_aux (.inr rfl) (by simpa using hneg)
    have := hl hne hct; omega
private lemma flip_interior_neg_two {c : List ℤ} (hmem : (-2 : ℤ) ∈ interior c) :
    ∃ u v : List ℤ, ∃ a b : ℤ, c = u ++ [a] ++ [-2] ++ [b] ++ v ∧
      let c' := u ++ [a + 1] ++ [2] ++ [b + 1] ++ v
      c' ≠ [] ∧ continuant c' = continuant c ∧ c'.length = c.length ∧
        interiorNegSum c' < interiorNegSum c ∧ (2 : ℤ) ∈ interior c' := by
  obtain ⟨u, v, a, b, hsp⟩ := split_interior_mem hmem
  exact ⟨u, v, a, b, hsp, by simp,
    hsp ▸ by simpa using (continuant_append_replicate_neg_two u v a b 1).symm, by simp [hsp],
    hsp ▸ interiorNegSum_splice_lt (by simp) ⟨-2, by simp⟩, by rw [interior_splice]; simp⟩
/-- Every nonempty sequence reduces to a canonical minimal sequence of no greater length. -/
theorem exists_isCanonicalMinimalSeq_le_length {c : List ℤ} (hc : c ≠ []) :
    ∃ c' : List ℤ, IsCanonicalMinimalSeq c' ∧ continuant c' = continuant c ∧
      c'.length ≤ c.length := by
  suffices ∀ n s d, d ≠ [] → d.length = n → interiorNegSum d = s →
      ∃ d', IsCanonicalMinimalSeq d' ∧ continuant d' = continuant d ∧ d'.length ≤ d.length from
    this c.length (interiorNegSum c) c hc rfl rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ihn =>
    intro s; induction s using Nat.strong_induction_on with | ind s ihs =>
      intro d hd hlen hsum
      if hsh : ∃ d₁, d₁ ≠ [] ∧ continuant d₁ = continuant d ∧ d₁.length < d.length then
        obtain ⟨d₁, hne, hct₁, h'⟩ := hsh
        obtain ⟨d', hc', hct, hle⟩ := ihn _ (hlen ▸ h') _ d₁ hne rfl rfl
        exact ⟨d', hc', hct.trans hct₁, hle.trans h'.le⟩
      else if hm2 : (-2 : ℤ) ∈ interior d then
        obtain ⟨_, _, _, _, _, hne, hct₁, hl₁, h', _⟩ := flip_interior_neg_two hm2
        obtain ⟨d', hc', hct, hle⟩ := ihs _ (hsum ▸ h') _ hne (hl₁.trans hlen) rfl
        exact ⟨d', hc', hct.trans hct₁, hl₁ ▸ hle⟩
      else exact ⟨d, ⟨hd, fun i hi₁ hi₂ ↦ by
          have hge : 2 ≤ |d[i]| := by_contra fun hlt ↦ by
            obtain ⟨_, hst, h'⟩ := exists_shorter_step_small
              (mem_interior_iff.mpr ⟨i, hi₁, hi₂, rfl⟩) (not_le.mp hlt)
            exact hsh ⟨_, hst.ne_nil_right, hst.continuant_eq.symm, h'⟩
          have : d[i] ≠ -2 := fun h ↦ hm2 (mem_interior_iff.mpr ⟨i, hi₁, hi₂, h⟩)
          rw [le_abs] at hge; omega,
        fun h232 ↦ hsh (exists_shorter_232_aux (.inl rfl) (by simpa using h232))⟩, rfl, le_rfl⟩
private lemma isMinimalSeq_flip_neg_two {u v : List ℤ} {a b : ℤ}
    (h : IsMinimalSeq (u ++ [a] ++ [-2] ++ [b] ++ v)) :
    IsMinimalSeq (u ++ [a + 1] ++ [2] ++ [b + 1] ++ v) := by
  set d := u ++ [a] ++ [-2] ++ [b] ++ v; set d' := u ++ [a + 1] ++ [2] ++ [b + 1] ++ v
  set p := u.length
  have hlen : d.length = p + v.length + 3 ∧ d'.length = d.length :=
    ⟨by simp [d, p]; omega, by simp [d, d']⟩
  have hq : d'[p]? = some (a + 1) ∧ d'[p + 1]? = some 2 ∧ d'[p + 2]? = some (b + 1) := by
    simp [d', p, List.append_assoc]
  have hc : d[p]? = some a ∧ d[p + 1]? = some (-2) ∧ d[p + 2]? = some b := by
    simp [d, p, List.append_assoc]
  have ho (j : ℕ) (hj : j < p ∨ p + 2 < j) : d'[j]? = d[j]? := by
    simp only [d, d', List.append_assoc, List.cons_append, List.nil_append, List.getElem?_append]
    split_ifs <;> try rfl
    rcases h' : j - p with _ | _ | _ | r <;> first | rfl | omega
  have hbad {j x} (h1 : 0 < j) (h2 : j + 1 < d.length) (hx : d[j]? = some x) (hne : x ≠ -2) :
      2 ≤ x ∨ x ≤ -3 := by
    have := h.2.1 j h1 h2; rw [(List.getElem?_eq_some_iff.mp hx).2, le_abs] at this; omega
  have ha (hu : 0 < p) : 2 ≤ a ∨ a ≤ -3 := hbad hu (by omega) hc.1 fun he ↦ h.2.2.2
    ⟨u, b :: v, List.ne_nil_of_length_pos hu, by simp, 0, by simp [d, he, List.append_assoc]⟩
  have hb (hv : 0 < v.length) : 2 ≤ b ∨ b ≤ -3 := hbad (by omega) (by omega) hc.2.2 fun he ↦
    h.2.2.2 ⟨u ++ [a], v, by simp, List.ne_nil_of_length_pos hv, 0, by simp [d, he]⟩
  have hne2 {j : ℕ} {x : ℤ} (hx : 2 ≤ x ∨ x ≤ -3) (h1 : d'[j]? = some (x + 1)) :
      d'[j]? ≠ some 2 := fun h2 ↦ by rw [h1] at h2; simp at h2; omega
  have hrun {e r s t} (hs : 0 < s) (hst : s < t) (ht : t + 1 < d'.length) (hlt : t < p ∨ p + 2 < s)
      (hcs : d'[s]? = some e) (hct : d'[t]? = some e) (hm : ∀ j, s < j → j < t → d'[j]? = some r) :=
    (hasInteriorRun_iff d e r).mpr ⟨_, _, hs, hst, by omega, (ho _ (by omega)).symm.trans hcs,
      (ho _ (by omega)).symm.trans hct, fun j h1 h2 ↦ (ho j (by omega)).symm.trans (hm j h1 h2)⟩
  refine ⟨by simp [d'], fun i hi₁ hi₂ ↦ ?_, fun h232 ↦ ?_, fun hneg' ↦ ?_⟩
  · by_cases hi : i < p ∨ p + 2 < i
    · exact (List.getElem?_eq_some_iff.mp ((ho i hi).trans
        (List.getElem?_eq_getElem (by omega)))).2 ▸ h.2.1 i hi₁ (by omega)
    · rcases (show i = p ∨ i = p + 1 ∨ i = p + 2 by omega) with rfl | rfl | rfl
      · rw [(List.getElem?_eq_some_iff.mp hq.1).2, le_abs]; have := ha hi₁; omega
      · rw [(List.getElem?_eq_some_iff.mp hq.2.1).2]; norm_num
      · rw [(List.getElem?_eq_some_iff.mp hq.2.2).2, le_abs]; have := hb (by omega); omega
  · obtain ⟨s, t, hs, hst, ht, hcs, hct, hm⟩ := (hasInteriorRun_iff d' 2 3).mp h232
    if hlt : t < p ∨ p + 2 < s then exact h.2.2.1 (hrun hs hst ht hlt hcs hct hm)
    else if hsk : s < p + 1 ∧ p + 1 < t then
      exact absurd ((hm _ hsk.1 hsk.2).symm.trans hq.2.1) (by decide)
    else if htk : t ≤ p + 1 then
      have hst' : s < p ∧ t = p + 1 := by_contra fun _ ↦
        hne2 (ha (by omega)) hq.1 ((show s = p ∨ t = p by omega).elim (· ▸ hcs) (· ▸ hct))
      have h3 : a + 1 = 3 := by simpa [hq.1] using hm p hst'.1 (by omega)
      exact h.2.2.1 <| (hasInteriorRun_iff d 2 3).mpr ⟨s, p, hs, hst'.1, by omega,
        (ho s (by omega)).symm.trans hcs, (show a = 2 by omega) ▸ hc.1,
        fun j h1 h2 ↦ (ho j (by omega)).symm.trans (hm j h1 (by omega))⟩
    else
      have hst' : s = p + 1 ∧ p + 2 < t := by_contra fun _ ↦
        hne2 (hb (by omega)) hq.2.2 ((show s = p + 2 ∨ t = p + 2 by omega).elim (· ▸ hcs) (· ▸ hct))
      have h3 : b + 1 = 3 := by simpa [hq.2.2] using hm (p + 2) (by omega) hst'.2
      exact h.2.2.1 <| (hasInteriorRun_iff d 2 3).mpr ⟨p + 2, t, by omega, hst'.2, by omega,
        (show b = 2 by omega) ▸ hc.2.2, (ho t (by omega)).symm.trans hct,
        fun j h1 h2 ↦ (ho j (by omega)).symm.trans (hm j (by omega) h2)⟩
  · obtain ⟨s, t, hs, hst, ht, hcs, hct, hm⟩ := (hasInteriorRun_iff d' (-2) (-3)).mp hneg'
    have hnk : ¬ (s ≤ p + 1 ∧ p + 1 ≤ t) := fun ⟨h1, h2⟩ ↦ by
      rcases eq_or_lt_of_le h1 with rfl | h1; · exact absurd (hcs.symm.trans hq.2.1) (by decide)
      · rcases eq_or_lt_of_le h2 with rfl | h2; · exact absurd (hct.symm.trans hq.2.1) (by decide)
        · exact absurd ((hm _ h1 h2).symm.trans hq.2.1) (by decide)
    if hlt : t < p ∨ p + 2 < s then exact h.2.2.2 (hrun hs hst ht hlt hcs hct hm)
    else if htu : t = p then
      have h3 : a + 1 = -2 := by simpa [hq.1, htu] using hct
      exact h.2.2.2 <| (hasInteriorRun_iff d (-2) (-3)).mpr ⟨s, p + 1, hs, by omega, by omega,
        (ho s (by omega)).symm.trans hcs, hc.2.1, fun j h1 h2 ↦ if hj : j = p then
          by rw [hj, hc.1]; congr 1; omega else (ho j (by omega)).symm.trans (hm j h1 (by omega))⟩
    else
      have h3 : b + 1 = -2 := by rw [show s = p + 2 by omega] at hcs; simpa [hq.2.2] using hcs
      exact h.2.2.2 <| (hasInteriorRun_iff d (-2) (-3)).mpr ⟨p + 1, t, by omega, by omega, by omega,
        hc.2.1, (ho t (by omega)).symm.trans hct, fun j h1 h2 ↦ if hj : j = p + 2 then
          by rw [hj, hc.2.2]; congr 1; omega else (ho j (by omega)).symm.trans (hm j (by omega) h2)⟩
/-- If `c` is a minimal sequence with an interior `-2`, flipping interior `-2`s yields a canonical
minimal sequence of the same length and continuant that contains an interior `2`. -/
theorem exists_isCanonicalMinimalSeq_of_has_interior_neg_two {c : List ℤ} (hc : IsMinimalSeq c)
    (hneg : ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < c.length), c[i] = -2) :
    ∃ c' : List ℤ, IsCanonicalMinimalSeq c' ∧ continuant c' = continuant c ∧
      c'.length = c.length ∧ ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < c'.length), c'[i] = 2 := by
  have hst : ∀ s d, IsMinimalSeq d → (2 : ℤ) ∈ interior d → interiorNegSum d = s →
      ∃ d', IsCanonicalMinimalSeq d' ∧ continuant d' = continuant d ∧
        d'.length = d.length ∧ (2 : ℤ) ∈ interior d' := fun s ↦ by
    induction s using Nat.strong_induction_on with | ind s ih =>
      intro d hd h2 hsum; if hm2 : (-2 : ℤ) ∈ interior d then
        obtain ⟨_, _, _, _, hsp, _, hct₁, hl₁, hlt, h2'⟩ := flip_interior_neg_two hm2
        obtain ⟨d', hc', hct, hl, h2''⟩ :=
          ih _ (hsum ▸ hlt) _ (isMinimalSeq_flip_neg_two (hsp ▸ hd)) h2' rfl
        exact ⟨d', hc', hct.trans hct₁, hl.trans hl₁, h2''⟩
      else exact ⟨d, ⟨hd.1, fun i hi₁ hi₂ ↦ by
          have hge := hd.2.1 i hi₁ hi₂; rw [le_abs] at hge
          have : d[i] ≠ -2 := fun h ↦ hm2 (mem_interior_iff.mpr ⟨i, hi₁, hi₂, h⟩); omega,
          hd.2.2.1⟩, rfl, rfl, h2⟩
  obtain ⟨_, _, _, _, hsp, _, hct₁, hl₁, _, h2₁⟩ :=
    flip_interior_neg_two (mem_interior_iff.mpr hneg)
  obtain ⟨c', hc', hct, hl, h2'⟩ := hst _ _ (isMinimalSeq_flip_neg_two (hsp ▸ hc)) h2₁ rfl
  exact ⟨c', hc', hct.trans hct₁, hl.trans hl₁, mem_interior_iff.mp h2'⟩

/-- Shift the first entry by `k` and the last entry by `l` (or a singleton by `k + l`). -/
def shiftEndpoints (k l : ℤ) : List ℤ → List ℤ
  | [] => [] | [a] => [a + k + l]
  | a :: b :: rest => (a + k) :: ((b :: rest).dropLast ++ [(b :: rest).getLast (by simp) + l])
theorem shiftEndpoints_def (k l : ℤ) (c : List ℤ) : shiftEndpoints k l c = match c with
    | [] => [] | [a] => [a + k + l]
    | a :: b :: r => (a + k) :: ((b :: r).dropLast ++ [(b :: r).getLast (by simp) + l]) := by rfl
@[simp, grind =] theorem shiftEndpoints_nil (k l : ℤ) : shiftEndpoints k l [] = [] := by rfl
@[simp, grind =] theorem shiftEndpoints_singleton (k l a : ℤ) :
    shiftEndpoints k l [a] = [a + k + l] := by rfl
@[simp, grind =] theorem shiftEndpoints_cons_cons (k l a b : ℤ) (rest : List ℤ) :
    shiftEndpoints k l (a :: b :: rest) =
      (a + k) :: ((b :: rest).dropLast ++ [(b :: rest).getLast (by simp) + l]) := by rfl
@[simp, grind =] theorem shiftEndpoints_length (k l : ℤ) (c : List ℤ) :
    (shiftEndpoints k l c).length = c.length := by
  rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [List.length_dropLast]
theorem shiftEndpoints_ne_nil (k l : ℤ) {c : List ℤ} (hc : c ≠ []) : shiftEndpoints k l c ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, shiftEndpoints_length, List.length_pos_iff_ne_nil]; exact hc
theorem shiftEndpoints_head (k l : ℤ) {c : List ℤ} (hc : 2 ≤ c.length) :
    (shiftEndpoints k l c).head (shiftEndpoints_ne_nil k l (List.ne_nil_of_length_pos (by omega))) =
      c.head (List.ne_nil_of_length_pos (by omega)) + k := by
  rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at hc ⊢
theorem shiftEndpoints_getLast (k l : ℤ) {c : List ℤ} (hc : 2 ≤ c.length) :
    (shiftEndpoints k l c).getLast (shiftEndpoints_ne_nil k l (List.ne_nil_of_length_pos
      (by omega))) = c.getLast (List.ne_nil_of_length_pos (by omega)) + l := by
  rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at hc ⊢
@[simp, grind =] theorem shiftEndpoints_neg_cancel (k l : ℤ) :
    ∀ c : List ℤ, shiftEndpoints (-k) (-l) (shiftEndpoints k l c) = c
  | [] => rfl
  | [a] => by simp; ring
  | a :: b :: r => by
    obtain ⟨y, ys, ht⟩ := List.exists_cons_of_ne_nil (by simp :
      (b :: r).dropLast ++ [(b :: r).getLast (by simp) + l] ≠ [])
    have hg : (y :: ys).getLast (by simp) = (b :: r).getLast (by simp) + l := by
      simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] using
        (congrArg List.getLast? ht).symm
    rw [shiftEndpoints_cons_cons, ht, shiftEndpoints_cons_cons,
      show (y :: ys).dropLast = (b :: r).dropLast by rw [← ht]; simp, hg]
    simp [List.dropLast_append_getLast]
theorem shiftEndpoints_injective (k l : ℤ) : Function.Injective (shiftEndpoints k l) :=
  fun _ _ h ↦ by simpa [shiftEndpoints_neg_cancel] using congrArg (shiftEndpoints (-k) (-l)) h

/-- Shifting endpoints by `(k, l)` multiplies the `PSL(2, ℤ)` continuant on the left by `T^k` and
on the right by `M(0) T^l M(0)`. -/
theorem continuant_shiftEndpoints (k l : ℤ) {c : List ℤ} (hc : c ≠ []) :
    continuant (shiftEndpoints k l c) = ((ModularGroup.T ^ k : SL(2, ℤ)) : PSL(2, ℤ)) *
      continuant c * (singleContinuant 0 * ((ModularGroup.T ^ l : SL(2, ℤ)) : PSL(2, ℤ)) *
        singleContinuant 0) := by
  have hT (x : ℤ) : singleContinuant x =
      ((ModularGroup.T ^ x : SL(2, ℤ)) : PSL(2, ℤ)) * singleContinuant 0 := by
    rw [← mk_singleContinuant, SpecialLinearGroup.singleContinuant_eq_T_zpow_mul_S,
      QuotientGroup.mk_mul, ← SpecialLinearGroup.singleContinuant_zero, mk_singleContinuant]
  have hL (a : ℤ) : singleContinuant (a + k) =
      ((ModularGroup.T ^ k : SL(2, ℤ)) : PSL(2, ℤ)) * singleContinuant a := by
    rw [hT (a + k), add_comm, zpow_add, QuotientGroup.mk_mul, mul_assoc, ← hT a]
  have hR (a : ℤ) : singleContinuant (a + l) = singleContinuant a * (singleContinuant 0 *
      ((ModularGroup.T ^ l : SL(2, ℤ)) : PSL(2, ℤ)) * singleContinuant 0) := by
    have h0 : singleContinuant (0 : ℤ) * singleContinuant 0 = 1 := by
      simpa [continuant_cons, continuant_singleton] using continuant_zero_zero (R := ℤ)
    rw [hT (a + l), zpow_add, QuotientGroup.mk_mul, hT a]
    simp only [mul_assoc]; rw [← mul_assoc (singleContinuant 0), h0, one_mul]
  rcases c with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact absurd rfl hc
  · rw [shiftEndpoints_singleton, continuant_singleton, continuant_singleton, hR, hL, mul_assoc]
  · rw [shiftEndpoints_cons_cons, continuant_cons, continuant_append, continuant_singleton, hL, hR]
    conv_rhs => rw [continuant_cons, ← List.dropLast_append_getLast (List.cons_ne_nil b rest),
      continuant_append, continuant_singleton]
    simp only [mul_assoc]
/-- `shiftEndpoints` preserves `IsCanonicalMinimalSeq`. -/
theorem IsCanonicalMinimalSeq.shiftEndpoints (k l : ℤ) {c : List ℤ} (hc : IsCanonicalMinimalSeq c) :
    IsCanonicalMinimalSeq (shiftEndpoints k l c) := by
  have hint (i : ℕ) (hi₁ : 0 < i) (hi₂ : i + 1 < c.length) :
      (ProjectiveSpecialLinearGroup.shiftEndpoints k l c)[i]? = c[i]? := by
    rcases c with _ | ⟨_, _ | ⟨b, rest⟩⟩ <;> try (simp at hi₂; done)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₁.ne'
    simp only [shiftEndpoints_cons_cons, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [List.length_dropLast] at hi₂ ⊢; omega),
      List.getElem?_dropLast]; simp [show j < rest.length by simp at hi₂; omega]
  refine ⟨shiftEndpoints_ne_nil k l hc.1, fun i hi₁ hi₂ ↦ ?_, fun h232 ↦ ?_⟩
  · have hi₂' : i + 1 < c.length := by rwa [shiftEndpoints_length] at hi₂
    exact (List.getElem?_eq_some_iff.mp ((hint i hi₁ hi₂').trans
      (List.getElem?_eq_getElem (by omega)))).2 ▸ hc.2.1 i hi₁ hi₂'
  · obtain ⟨s, t, hs, hst, ht, hcs, hct, hmid⟩ := (hasInteriorRun_iff _ 2 3).mp h232
    rw [shiftEndpoints_length] at ht
    exact hc.2.2 <| (hasInteriorRun_iff c 2 3).mpr ⟨s, t, hs, hst, ht,
      (hint s hs (by omega)).symm.trans hcs, (hint t (by omega) ht).symm.trans hct,
      fun j h1 h2 ↦ (hint j (by omega) (by omega)).symm.trans (hmid j h1 h2)⟩

end ProjectiveSpecialLinearGroup
end Papers.arxiv_2104_01274.Matrix
