module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort,
Mohamed Djemai, Alexander G. Loukianov,
"On the Efficient Implementation of an Implicit Discrete-Time Differentiator",
arXiv:2105.00126 (v1), https://arxiv.org/abs/2105.00126.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.RootFinding.ModifiedShawTraub
public import PaperLib.NumericalAnalysis.RootFinding.SimultaneousHorner
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2105_00126.HiddModel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring

/-!
# Polynomial and Derivative Evaluation Algorithms for the Implicit Differentiator

Formalization of polynomial evaluation and Halley iteration (Sections II.A and III.A–III.C,
`conference_041818.tex:209–213, 284–291, 356–399, 437–446`)
from `conference_041818.tex` (`arXiv:2105.00126v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), instantiating
`NumericalAnalysis.hornerEval`, `NumericalAnalysis.simHorner*`, `NumericalAnalysis.shawTraub*`,
and `NumericalAnalysis.halleyEvalStep` / `halleyPolyStep`, with direct bridge theorems to
`HiddModel` (`hiddPolyEval`, `hiddPolyNeg`, `hiddPolyPos`, `hiddRootNeg`, `hiddRootPos`).

## Main declarations

- `Papers.arxiv_2105_00126.monicRootPoly`, `Papers.arxiv_2105_00126.monicRootPolyEval`,
  `Papers.arxiv_2105_00126.monicSeq`, `Papers.arxiv_2105_00126.extendCoeff`,
  `Papers.arxiv_2105_00126.hiddPolyNeg_eq_monicRootPoly_eval`,
  `Papers.arxiv_2105_00126.hiddPolyPos_eq_monicRootPoly_eval`.
- `Papers.arxiv_2105_00126.derivCoeffC`, `Papers.arxiv_2105_00126.derivCoeffD`,
  `Papers.arxiv_2105_00126.directDeriv1Eval`, `Papers.arxiv_2105_00126.directDeriv2Eval`.
- `Papers.arxiv_2105_00126.halfHornerVal`, `Papers.arxiv_2105_00126.halfHornerDeriv1`,
  `Papers.arxiv_2105_00126.halfHornerDeriv2`.
- `Papers.arxiv_2105_00126.fullHornerF`, `Papers.arxiv_2105_00126.fullHornerDF`,
  `Papers.arxiv_2105_00126.fullHornerDDF`, `Papers.arxiv_2105_00126.fullHornerFinalF`,
  `Papers.arxiv_2105_00126.fullHornerVal`, `Papers.arxiv_2105_00126.fullHornerDeriv1`,
  `Papers.arxiv_2105_00126.fullHornerDeriv2`.
- `Papers.arxiv_2105_00126.shawTraubPow`, `Papers.arxiv_2105_00126.shawTraubInit`,
  `Papers.arxiv_2105_00126.shawTraubTable`, `Papers.arxiv_2105_00126.shawTraubVal`,
  `Papers.arxiv_2105_00126.shawTraubDeriv1`, `Papers.arxiv_2105_00126.shawTraubDeriv2`.
- `Papers.arxiv_2105_00126.polyHalleyStep`,
  `Papers.arxiv_2105_00126.directDerivHalleyStep`,
  `Papers.arxiv_2105_00126.halfHornerHalleyStep`,
  `Papers.arxiv_2105_00126.fullHornerHalleyStep`,
  `Papers.arxiv_2105_00126.shawTraubHalleyStep`,
  `Papers.arxiv_2105_00126.polyHalleyStep_all_methods_eq`,
  `Papers.arxiv_2105_00126.hidd_halleyStep_all_methods_at_init`,
  `Papers.arxiv_2105_00126.hiddRootNeg_halleyStep_all_methods_eq`,
  `Papers.arxiv_2105_00126.hiddRootPos_halleyStep_all_methods_eq`.

## Source correspondence

- `conference_041818.tex` (`arXiv:2105.00126v1`):
  Section II.A (Halley step at `conference_041818.tex:209–213`), Section III.A (derivative
  coefficients at `conference_041818.tex:284–291`), Section III.B (Half-Horner and Full-Horner
  at `conference_041818.tex:356–399`), and Section III.C (modified Shaw–Traub at
  `conference_041818.tex:437–446`).

## Formalization Notes

None in this module (Section II.A and Section III.A–III.C statement discrepancies are documented
in `Papers/arxiv_2105_00126/SwitchingRoot.lean`, `Papers/arxiv_2105_00126/OperationCounts.lean`,
`Papers/arxiv_2105_00126/TimeComplexity.lean`, and `README.md`).
-/

public section

namespace Papers.arxiv_2105_00126

open NumericalAnalysis (hornerEval hornerEval_eq_sum hornerEval_eq_poly_eval
  halleyEvalStep halleyStep halleyPolyStep halleyPolyStep_def halleyPolyStep_apply
  halleyPolyStep_eq_halleyStep halleyEvalStep_apply halleyStep_apply halleyStep_of_map_eq_zero
  halleyPolyStep_eq_shawTraub simHornerF simHornerDF simHornerDDF simHornerFinalF simHornerVal
  simHornerDeriv1 simHornerDeriv2 simHornerF_zero simHornerF_succ simHornerFinalF_apply
  simHornerVal_apply simHornerDeriv1_apply simHornerDeriv2_apply simHornerF_eq simHornerDF_eq
  two_mul_simHornerDDF_eq simHornerVal_eq_eval simHornerDeriv1_eq_eval_derivative
  simHornerDeriv2_eq_eval_derivative2)

/-! ### 1. Canonical Polynomial Carrier, Sequence Bridge, and `HiddModel` Bridge -/

/-- Monic degree-`(n + 1)` polynomial `X ^ (n + 1) + ∑ l ∈ Icc 1 n, a l * X ^ l + c₀`. -/
noncomputable def monicRootPoly (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ (n + 1) +
    (∑ l ∈ Finset.Icc 1 n, Polynomial.C (a l) * Polynomial.X ^ l) + Polynomial.C c₀

/-- Definitional unfolding of `monicRootPoly`. -/
theorem monicRootPoly_def (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    monicRootPoly n a c₀ = Polynomial.X ^ (n + 1) +
      (∑ l ∈ Finset.Icc 1 n, Polynomial.C (a l) * Polynomial.X ^ l) + Polynomial.C c₀ := by rfl

/-- Evaluation of `monicRootPoly n a c₀` at `r : ℝ`. -/
noncomputable def monicRootPolyEval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  (monicRootPoly n a c₀).eval r

/-- Application lemma for `monicRootPolyEval`. -/
@[simp, grind =] theorem monicRootPolyEval_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    monicRootPolyEval n a c₀ r = (monicRootPoly n a c₀).eval r := by rfl

/-- `monicRootPoly n a c₀` has natural degree `n + 1`. -/
theorem monicRootPoly_natDegree (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    (monicRootPoly n a c₀).natDegree = n + 1 := by
  have hlt : ((∑ l ∈ Finset.Icc 1 n, Polynomial.C (a l) * Polynomial.X ^ l) +
      Polynomial.C c₀).degree < (Polynomial.X ^ (n + 1) : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) <| max_lt (lt_of_le_of_lt
      (Polynomial.degree_sum_le _ _) <| lt_of_le_of_lt (Finset.sup_le fun l hl ↦
        (Polynomial.degree_C_mul_X_pow_le l (a l)).trans (WithBot.coe_le_coe.mpr
          (Finset.mem_Icc.mp hl).2)) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
      (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos n)))
  rw [monicRootPoly, add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
    Polynomial.natDegree_X_pow]

/-- `monicRootPoly n a c₀` is monic over `ℝ`. -/
theorem monicRootPoly_monic (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) : (monicRootPoly n a c₀).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicRootPoly_natDegree, monicRootPoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [Finset.sum_eq_zero fun l hl ↦ by
    simp [show n + 1 ≠ l by have := (Finset.mem_Icc.mp hl).2; omega], add_zero, add_zero]

/-- Closed-form evaluation formula for `monicRootPoly n a c₀` at `r`. -/
@[simp, grind =] theorem monicRootPoly_eval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    (monicRootPoly n a c₀).eval r = r ^ (n + 1) + (∑ l ∈ Finset.Icc 1 n, a l * r ^ l) + c₀ := by
  simp only [monicRootPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

/-- Closed-form evaluation formula for the first derivative of `monicRootPoly n a c₀`. -/
@[simp, grind =] theorem monicRootPoly_eval_derivative (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    (Polynomial.derivative (monicRootPoly n a c₀)).eval r =
      ((n : ℝ) + 1) * r ^ n + ∑ l ∈ Finset.Icc 1 n, (l : ℝ) * a l * r ^ (l - 1) := by
  simp only [monicRootPoly, Polynomial.derivative_add, Polynomial.derivative_X_pow_succ,
    Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C,
    add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_finsetSum]
  exact congrArg (((n : ℝ) + 1) * r ^ n + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Closed-form evaluation formula for the second derivative of `monicRootPoly n a c₀`. -/
@[simp, grind =] theorem monicRootPoly_eval_derivative_derivative (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r =
      (n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) +
        ∑ l ∈ Finset.Icc 2 n, (l : ℝ) * ((l : ℝ) - 1) * a l * r ^ (l - 2) := by
  simp only [monicRootPoly, Polynomial.derivative_add, Polynomial.derivative_X_pow_succ,
    Polynomial.derivative_sum, Polynomial.derivative_C, add_zero, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
  refine congrArg₂ (· + ·) (by ring) <| (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega))
    fun l hl hn ↦ by
      simp only [Finset.mem_Icc, not_and, not_le] at hl hn
      rw [show l = 1 by omega]; simp).symm.trans (Finset.sum_congr rfl fun l hl ↦ ?_)
  have := (Finset.mem_Icc.mp hl).1
  rw [show ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    show l - 1 - 1 = l - 2 by omega]; ring

/-- Agreement between analytical `deriv` and `Polynomial.derivative` for `monicRootPoly`. -/
theorem monicRootPoly_deriv_eval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    deriv (fun x ↦ (monicRootPoly n a c₀).eval x) r =
      (Polynomial.derivative (monicRootPoly n a c₀)).eval r := (monicRootPoly n a c₀).deriv

/-- Agreement between second analytical `deriv` and `Polynomial.derivative`. -/
theorem monicRootPoly_deriv_deriv_eval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    deriv (deriv (fun x ↦ (monicRootPoly n a c₀).eval x)) r =
      (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r := by
  have h : deriv (fun x ↦ (monicRootPoly n a c₀).eval x) =
      fun x ↦ (Polynomial.derivative (monicRootPoly n a c₀)).eval x :=
    funext fun _ ↦ (monicRootPoly n a c₀).deriv
  rw [h]; exact (Polynomial.derivative (monicRootPoly n a c₀)).deriv

private lemma monicRootPoly_derivative_eq (n : ℕ) (a : ℕ → ℝ) (c₀ c₁ : ℝ) :
    (monicRootPoly n a c₀).derivative = (monicRootPoly n a c₁).derivative := by
  simp [monicRootPoly]

/-- Coefficient sequence `k ↦ c_k` for `monicRootPoly n a c₀`. -/
def monicSeq (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) : ℝ :=
  if k = n + 1 then 1 else if k = 0 then c₀ else a k

/-- Definitional unfolding of `monicSeq`. -/
theorem monicSeq_def (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    monicSeq n a c₀ = fun k ↦ if k = n + 1 then 1 else if k = 0 then c₀ else a k := by rfl

/-- Leading coefficient of `monicSeq n a c₀` at index `n + 1`. -/
@[simp, grind =] theorem monicSeq_top (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    monicSeq n a c₀ (n + 1) = 1 := by simp [monicSeq]

/-- Constant term of `monicSeq n a c₀` at index `0`. -/
@[simp, grind =] theorem monicSeq_zero (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    monicSeq n a c₀ 0 = c₀ := by simp [monicSeq]

/-- Interior coefficients of `monicSeq n a c₀` for `1 ≤ k ≤ n`. -/
@[simp, grind =] theorem monicSeq_of_pos_le {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (a : ℕ → ℝ)
    (c₀ : ℝ) : monicSeq n a c₀ k = a k := by
  simp [monicSeq, show k ≠ n + 1 by omega, show k ≠ 0 by omega]

/-- Expansion of `monicRootPoly n a c₀` as a range-`(n + 2)` polynomial sum over `monicSeq`. -/
theorem monicRootPoly_eq_coeffSum (n : ℕ) (a : ℕ → ℝ) (c₀ : ℝ) :
    monicRootPoly n a c₀ =
      ∑ k ∈ Finset.range (n + 2), Polynomial.C (monicSeq n a c₀ k) * Polynomial.X ^ k := by
  rw [monicRootPoly, Finset.sum_range_succ, monicSeq_top, Polynomial.C_1, one_mul]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hmid : ∑ l ∈ Finset.Icc 1 n, Polynomial.C (monicSeq n a c₀ l) * Polynomial.X ^ l =
      ∑ l ∈ Finset.Icc 1 n, Polynomial.C (a l) * Polynomial.X ^ l := Finset.sum_congr rfl
    fun l hl ↦ by have := Finset.mem_Icc.mp hl; rw [monicSeq_of_pos_le this.1 this.2]
  rw [hsplit, Finset.sum_insert (by simp), monicSeq_zero, pow_zero, mul_one, hmid]; ring

/-- Extension of `Fin (n + 1) → ℝ` to `ℕ → ℝ` padded by `0` above `n`. -/
def extendCoeff {n : ℕ} (a : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ n then a ⟨k, Nat.lt_succ_of_le hk⟩ else 0

/-- Evaluation of `extendCoeff a` for `k ≤ n`. -/
@[simp, grind =] theorem extendCoeff_of_le {n : ℕ} (a : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    extendCoeff a k = a ⟨k, Nat.lt_succ_of_le hk⟩ := by simp [extendCoeff, hk]

/-- Evaluation of `extendCoeff a` for `n < k`. -/
@[simp, grind =] theorem extendCoeff_of_gt {n : ℕ} (a : Fin (n + 1) → ℝ) {k : ℕ} (hk : n < k) :
    extendCoeff a k = 0 := by simp [extendCoeff, not_le.mpr hk]

/-- Bridge between `(monicRootPoly n (extendCoeff a) c₀).eval r` and `hiddPolyEval n a c₀ r`. -/
theorem monicRootPoly_eval_eq_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    (monicRootPoly n (extendCoeff a) c₀).eval r = hiddPolyEval n a c₀ r := by
  rw [monicRootPoly_eval, hiddPolyEval_apply]; congr 2
  exact Finset.sum_bij (fun l hl ↦ ⟨l, Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2⟩)
    (fun l hl ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by
      dsimp; have := (Finset.mem_Icc.mp hl).1; omega), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun l hl ↦ ⟨l, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (Fin.val_ne_zero_iff.mpr (Finset.mem_erase.mp hl).1), Nat.le_of_lt_succ l.isLt⟩,
      Fin.eta l l.isLt⟩) (fun l hl ↦ by rw [extendCoeff_of_le a (Finset.mem_Icc.mp hl).2])

/-- Bridge expressing `hiddPolyNeg n a b r` (`conference_041818.tex:187–191`) via
`monicRootPoly`. -/
theorem hiddPolyNeg_eq_monicRootPoly_eval (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyNeg n a b r = (monicRootPoly n (extendCoeff a) (-b + a 0)).eval r := by
  rw [hiddPolyNeg_eq_hiddPolyEval, monicRootPoly_eval_eq_hiddPolyEval]

/-- Bridge expressing `hiddPolyPos n a b r` (`conference_041818.tex:196–200`) via
`monicRootPoly`. -/
theorem hiddPolyPos_eq_monicRootPoly_eval (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyPos n a b r = (monicRootPoly n (extendCoeff a) (b + a 0)).eval r := by
  rw [hiddPolyPos_eq_hiddPolyEval, monicRootPoly_eval_eq_hiddPolyEval]

/-! ### 2. Precomputed Derivative Coefficients (`conference_041818.tex:284–291`) -/

/-- Precomputed first-derivative coefficients `c_{n+1} = n + 1` and `c_i = i * a_i`. -/
def derivCoeffC (n : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = n + 1 then (n : ℝ) + 1 else (i : ℝ) * a i

/-- Definitional unfolding of `derivCoeffC`. -/
theorem derivCoeffC_def (n : ℕ) (a : ℕ → ℝ) :
    derivCoeffC n a = fun i ↦ if i = n + 1 then (n : ℝ) + 1 else (i : ℝ) * a i := by rfl

/-- Leading first-derivative coefficient `c_{n+1} = n + 1`. -/
@[simp, grind =] theorem derivCoeffC_top (n : ℕ) (a : ℕ → ℝ) :
    derivCoeffC n a (n + 1) = (n : ℝ) + 1 := by simp [derivCoeffC]

/-- Lower first-derivative coefficients `c_i = i * a_i` for `i ≤ n`. -/
@[simp, grind =] theorem derivCoeffC_of_le {n i : ℕ} (hi : i ≤ n) (a : ℕ → ℝ) :
    derivCoeffC n a i = (i : ℝ) * a i := by simp [derivCoeffC, show i ≠ n + 1 by omega]

/-- Precomputed second-derivative coefficients `d_{n+1} = n * (n + 1)`, `d_i = i*(i-1)*a_i`. -/
def derivCoeffD (n : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = n + 1 then (n : ℝ) * ((n : ℝ) + 1) else (i : ℝ) * ((i : ℝ) - 1) * a i

/-- Definitional unfolding of `derivCoeffD`. -/
theorem derivCoeffD_def (n : ℕ) (a : ℕ → ℝ) :
    derivCoeffD n a = fun i ↦
      if i = n + 1 then (n : ℝ) * ((n : ℝ) + 1) else (i : ℝ) * ((i : ℝ) - 1) * a i := by rfl

/-- Leading second-derivative coefficient `d_{n+1} = n * (n + 1)`. -/
@[simp, grind =] theorem derivCoeffD_top (n : ℕ) (a : ℕ → ℝ) :
    derivCoeffD n a (n + 1) = (n : ℝ) * ((n : ℝ) + 1) := by simp [derivCoeffD]

/-- Lower second-derivative coefficients `d_i = i * (i - 1) * a_i` for `i ≤ n`. -/
@[simp, grind =] theorem derivCoeffD_of_le {n i : ℕ} (hi : i ≤ n) (a : ℕ → ℝ) :
    derivCoeffD n a i = (i : ℝ) * ((i : ℝ) - 1) * a i := by
  simp [derivCoeffD, show i ≠ n + 1 by omega]

/-- Direct evaluation of the first derivative using `derivCoeffC`. -/
def directDeriv1Eval (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  derivCoeffC n a (n + 1) * r ^ n + ∑ i ∈ Finset.Icc 1 n, derivCoeffC n a i * r ^ (i - 1)

/-- Closed-form evaluation equation for `directDeriv1Eval`. -/
@[simp, grind =] theorem directDeriv1Eval_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    directDeriv1Eval n a r =
      ((n : ℝ) + 1) * r ^ n + ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * a i * r ^ (i - 1) := by
  rw [directDeriv1Eval, derivCoeffC_top]
  exact congrArg (((n : ℝ) + 1) * r ^ n + ·)
    (Finset.sum_congr rfl fun i hi ↦ by rw [derivCoeffC_of_le (Finset.mem_Icc.mp hi).2])

/-- Direct evaluation of the second derivative using `derivCoeffD`. -/
def directDeriv2Eval (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  derivCoeffD n a (n + 1) * r ^ (n - 1) +
    ∑ i ∈ Finset.Icc 2 n, derivCoeffD n a i * r ^ (i - 2)

/-- Closed-form evaluation equation for `directDeriv2Eval`. -/
@[simp, grind =] theorem directDeriv2Eval_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    directDeriv2Eval n a r =
      (n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) +
        ∑ i ∈ Finset.Icc 2 n, (i : ℝ) * ((i : ℝ) - 1) * a i * r ^ (i - 2) := by
  rw [directDeriv2Eval, derivCoeffD_top]
  exact congrArg ((n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) + ·)
    (Finset.sum_congr rfl fun i hi ↦ by rw [derivCoeffD_of_le (Finset.mem_Icc.mp hi).2])

/-- Direct first-derivative evaluation equals `(monicRootPoly n a c₀).derivative.eval r`. -/
theorem directDeriv1Eval_eq_eval_derivative (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    directDeriv1Eval n a r = (Polynomial.derivative (monicRootPoly n a c₀)).eval r := by
  simp only [directDeriv1Eval_apply, monicRootPoly_eval_derivative]

/-- Direct second-derivative evaluation equals `(monicRootPoly n a c₀).derivative².eval r`. -/
theorem directDeriv2Eval_eq_eval_derivative2 (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    directDeriv2Eval n a r =
      (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r := by
  simp only [directDeriv2Eval_apply, monicRootPoly_eval_derivative_derivative]

/-! ### 3. Half-Horner Methodology (`conference_041818.tex:356-362`) -/

/-- Half-Horner evaluation of `monicRootPoly n a c₀` via `hornerEval`. -/
def halfHornerVal (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  hornerEval (· + ·) (· * ·) (n + 1) (monicSeq n a c₀) r

/-- Evaluation equation for `halfHornerVal`. -/
@[simp, grind =] theorem halfHornerVal_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerVal n a c₀ r = hornerEval (· + ·) (· * ·) (n + 1) (monicSeq n a c₀) r := by rfl

/-- Half-Horner first derivative via `hornerEval` on `derivCoeffC`. -/
def halfHornerDeriv1 (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  hornerEval (· + ·) (· * ·) n (fun k ↦ derivCoeffC n a (k + 1)) r

/-- Evaluation equation for `halfHornerDeriv1`. -/
@[simp, grind =] theorem halfHornerDeriv1_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    halfHornerDeriv1 n a r =
      hornerEval (· + ·) (· * ·) n (fun k ↦ derivCoeffC n a (k + 1)) r := by rfl

/-- Half-Horner second derivative via `hornerEval` on `derivCoeffD`. -/
def halfHornerDeriv2 (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  hornerEval (· + ·) (· * ·) (n - 1) (fun k ↦ derivCoeffD n a (k + 2)) r

/-- Evaluation equation for `halfHornerDeriv2`. -/
@[simp, grind =] theorem halfHornerDeriv2_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    halfHornerDeriv2 n a r =
      hornerEval (· + ·) (· * ·) (n - 1) (fun k ↦ derivCoeffD n a (k + 2)) r := by rfl

/-- Correctness of Half-Horner polynomial evaluation against `monicRootPoly`. -/
theorem halfHornerVal_eq_eval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerVal n a c₀ r = (monicRootPoly n a c₀).eval r := by
  rw [halfHornerVal_apply, hornerEval_eq_poly_eval, ← monicRootPoly_eq_coeffSum]

/-- Correctness of Half-Horner first-derivative evaluation against `Polynomial.derivative`. -/
theorem halfHornerDeriv1_eq_eval_derivative (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerDeriv1 n a r = (Polynomial.derivative (monicRootPoly n a c₀)).eval r := by
  rw [halfHornerDeriv1_apply, hornerEval_eq_sum, Finset.sum_range_succ,
    ← directDeriv1Eval_eq_eval_derivative n a c₀ r, directDeriv1Eval, add_comm]
  exact congrArg (_ + ·) <| Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ by simp)

/-- Correctness of Half-Horner second-derivative evaluation for `1 ≤ n`. -/
theorem halfHornerDeriv2_eq_eval_derivative2 {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerDeriv2 n a r =
      (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r := by
  rw [halfHornerDeriv2_apply, hornerEval_eq_sum, show n - 1 + 1 = n by omega]
  nth_rw 1 [show n = n - 1 + 1 by omega]
  rw [Finset.sum_range_succ, show n - 1 + 2 = n + 1 by omega,
    ← directDeriv2Eval_eq_eval_derivative2 n a c₀ r, directDeriv2Eval, add_comm]
  exact congrArg (_ + ·) <| Finset.sum_bij (fun k _ ↦ k + 2)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ by simp)

/-! ### 4. Full-Horner Methodology (`conference_041818.tex:383-399`) -/

/-- Primary Full-Horner recurrence `F_i`, instantiating `simHornerF`. -/
def fullHornerF (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℕ → ℝ := simHornerF n (monicSeq n a 0) r

/-- Definitional unfolding of `fullHornerF`. -/
theorem fullHornerF_def (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerF n a r = simHornerF n (monicSeq n a 0) r := by rfl

/-- Base case `i = 0` of `fullHornerF` for `1 ≤ n`. -/
@[simp, grind =] theorem fullHornerF_zero {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerF n a r 0 = r + a n := by
  rw [fullHornerF, simHornerF_zero, monicSeq_top, one_mul, monicSeq_of_pos_le hn le_rfl]

/-- Step recurrence of `fullHornerF` for `i + 1 < n`. -/
theorem fullHornerF_succ {n i : ℕ} (hi : i + 1 < n) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerF n a r (i + 1) = r * fullHornerF n a r i + a (n - i - 1) := by
  rw [fullHornerF, simHornerF_succ, monicSeq_of_pos_le (by omega) (by omega)]

/-- First-derivative Full-Horner recurrence `dF_i`, instantiating `simHornerDF`. -/
def fullHornerDF (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℕ → ℝ := simHornerDF n (monicSeq n a 0) r

/-- Definitional unfolding of `fullHornerDF`. -/
theorem fullHornerDF_def (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerDF n a r = simHornerDF n (monicSeq n a 0) r := by rfl

/-- Second-derivative Full-Horner recurrence `ddF_i`, instantiating `simHornerDDF`. -/
def fullHornerDDF (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℕ → ℝ := simHornerDDF n (monicSeq n a 0) r

/-- Definitional unfolding of `fullHornerDDF`. -/
theorem fullHornerDDF_def (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerDDF n a r = simHornerDDF n (monicSeq n a 0) r := by rfl

/-- Terminal Full-Horner value `F_{n-1}`, instantiating `simHornerFinalF`. -/
def fullHornerFinalF (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ := simHornerFinalF n (monicSeq n a 0) r

/-- Evaluation equation for `fullHornerFinalF` when `1 ≤ n`. -/
@[simp, grind =] theorem fullHornerFinalF_apply {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerFinalF n a r = r * fullHornerF n a r (n - 2) + a 1 := by
  rw [fullHornerFinalF, simHornerFinalF_apply, fullHornerF, monicSeq_of_pos_le le_rfl hn]

/-- Full-Horner polynomial evaluation `p(r)`, instantiating `simHornerVal`. -/
def fullHornerVal (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ := simHornerVal n (monicSeq n a c₀) r

/-- Evaluation equation for `fullHornerVal`. -/
@[simp, grind =] theorem fullHornerVal_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerVal n a c₀ r = r * simHornerFinalF n (monicSeq n a c₀) r + c₀ := by
  rw [fullHornerVal, simHornerVal_apply, monicSeq_zero]

/-- Full-Horner first-derivative evaluation, instantiating `simHornerDeriv1`. -/
def fullHornerDeriv1 (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ := simHornerDeriv1 n (monicSeq n a 0) r

/-- Evaluation equation for `fullHornerDeriv1`. -/
@[simp, grind =] theorem fullHornerDeriv1_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerDeriv1 n a r = r * fullHornerDF n a r (n - 2) + fullHornerFinalF n a r := by
  rw [fullHornerDeriv1, simHornerDeriv1_apply, fullHornerDF, fullHornerFinalF]

/-- Full-Horner second-derivative evaluation, instantiating `simHornerDeriv2`. -/
def fullHornerDeriv2 (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ := simHornerDeriv2 n (monicSeq n a 0) r

/-- Evaluation equation for `fullHornerDeriv2`. -/
@[simp, grind =] theorem fullHornerDeriv2_apply (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerDeriv2 n a r = 2 * fullHornerDDF n a r (n - 2) := by
  rw [fullHornerDeriv2, simHornerDeriv2_apply, fullHornerDDF]

/-- Closed-form loop invariant for `fullHornerF` at step `k < n`. -/
theorem fullHornerF_eq {n k : ℕ} (hk : k < n) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerF n a r k = r ^ (k + 1) + ∑ j ∈ Finset.Icc 0 k, a (n - j) * r ^ (k - j) := by
  rw [fullHornerF, simHornerF_eq, monicSeq_top, one_mul]
  exact congrArg (r ^ (k + 1) + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Closed-form loop invariant for `fullHornerDF` at step `k < n`. -/
theorem fullHornerDF_eq {n k : ℕ} (hk : k < n) (a : ℕ → ℝ) (r : ℝ) :
    fullHornerDF n a r k = ((k : ℝ) + 2) * r ^ (k + 1) +
      ∑ j ∈ Finset.Icc 0 k, ((k - j : ℕ) + 1 : ℝ) * a (n - j) * r ^ (k - j) := by
  rw [fullHornerDF, simHornerDF_eq, monicSeq_top, mul_one]
  exact congrArg (((k : ℝ) + 2) * r ^ (k + 1) + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Closed-form loop invariant for `2 * fullHornerDDF` at step `k < n`. -/
theorem two_mul_fullHornerDDF_eq {n k : ℕ} (hk : k < n) (a : ℕ → ℝ) (r : ℝ) :
    2 * fullHornerDDF n a r k = ((k : ℝ) + 2) * ((k : ℝ) + 3) * r ^ (k + 1) +
      ∑ j ∈ Finset.Icc 0 k,
        ((k - j : ℕ) + 1 : ℝ) * ((k - j : ℕ) + 2 : ℝ) * a (n - j) * r ^ (k - j) := by
  rw [fullHornerDDF, two_mul_simHornerDDF_eq, monicSeq_top, mul_one]
  exact congrArg (((k : ℝ) + 2) * ((k : ℝ) + 3) * r ^ (k + 1) + ·)
    (Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Correctness of Full-Horner polynomial evaluation for `2 ≤ n`. -/
theorem fullHornerVal_eq_eval {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerVal n a c₀ r = (monicRootPoly n a c₀).eval r := by
  rw [fullHornerVal, simHornerVal_eq_eval hn, monicRootPoly_eq_coeffSum]

/-- Correctness of Full-Horner first-derivative evaluation for `2 ≤ n`. -/
theorem fullHornerDeriv1_eq_eval_derivative {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerDeriv1 n a r = (Polynomial.derivative (monicRootPoly n a c₀)).eval r := by
  rw [fullHornerDeriv1, simHornerDeriv1_eq_eval_derivative hn,
    ← monicRootPoly_eq_coeffSum, monicRootPoly_derivative_eq n a 0 c₀]

/-- Correctness of Full-Horner second-derivative evaluation for `2 ≤ n`. -/
theorem fullHornerDeriv2_eq_eval_derivative2 {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerDeriv2 n a r =
      (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r := by
  rw [fullHornerDeriv2, simHornerDeriv2_eq_eval_derivative2 hn,
    ← monicRootPoly_eq_coeffSum, monicRootPoly_derivative_eq n a 0 c₀]

/-! ### 5. Modified Shaw–Traub Algorithm (`conference_041818.tex:437-446`) -/

/-- Precomputed powers `t_i = r ^ i`, instantiating `NumericalAnalysis.shawTraubPow`. -/
def shawTraubPow (r : ℝ) : ℕ → ℝ := NumericalAnalysis.shawTraubPow r

/-- `shawTraubPow r i` equals `r ^ i`. -/
@[simp, grind =] theorem shawTraubPow_eq_pow (r : ℝ) (i : ℕ) : shawTraubPow r i = r ^ i := by
  rw [shawTraubPow, NumericalAnalysis.shawTraubPow_eq_pow]

/-- Initial column `T_i^{-1}`, instantiating `NumericalAnalysis.shawTraubInit`. -/
def shawTraubInit (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) (i : ℕ) : ℝ :=
  NumericalAnalysis.shawTraubInit n (monicSeq n a c₀) r i

/-- Evaluation of `shawTraubInit` for `i < n`. -/
@[simp, grind =] theorem shawTraubInit_of_lt {n i : ℕ} (hi : i < n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubInit n a c₀ r i = a (n - i) * r ^ (n - i) := by
  rw [shawTraubInit, NumericalAnalysis.shawTraubInit_of_lt hi,
    monicSeq_of_pos_le (by omega) (by omega)]

/-- Evaluation of `shawTraubInit` for `n ≤ i`. -/
@[simp, grind =] theorem shawTraubInit_of_le {n i : ℕ} (hi : n ≤ i) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubInit n a c₀ r i = c₀ := by
  rw [shawTraubInit, NumericalAnalysis.shawTraubInit_of_le hi, monicSeq_zero]

/-- Modified Shaw–Traub table `T_i^j`, instantiating `NumericalAnalysis.shawTraubTable`. -/
def shawTraubTable (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℕ → ℕ → ℝ :=
  NumericalAnalysis.shawTraubTable n (monicSeq n a c₀) r

/-- Definitional unfolding of `shawTraubTable`. -/
theorem shawTraubTable_def (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubTable n a c₀ r = NumericalAnalysis.shawTraubTable n (monicSeq n a c₀) r := by rfl

/-- Modified Shaw–Traub polynomial evaluation, instantiating `NumericalAnalysis.shawTraubVal`. -/
def shawTraubVal (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  NumericalAnalysis.shawTraubVal n (monicSeq n a c₀) r

/-- Evaluation equation for `shawTraubVal`. -/
@[simp, grind =] theorem shawTraubVal_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubVal n a c₀ r = shawTraubTable n a c₀ r 0 (n + 1) := by
  rw [shawTraubVal, NumericalAnalysis.shawTraubVal_apply, shawTraubTable]

/-- Modified Shaw–Traub first-derivative evaluation, via `NumericalAnalysis.shawTraubDeriv1`. -/
noncomputable def shawTraubDeriv1 (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  NumericalAnalysis.shawTraubDeriv1 n (monicSeq n a c₀) r

/-- Evaluation equation for `shawTraubDeriv1`. -/
@[simp, grind =] theorem shawTraubDeriv1_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubDeriv1 n a c₀ r = shawTraubTable n a c₀ r 1 (n + 1) / r := by
  rw [shawTraubDeriv1, NumericalAnalysis.shawTraubDeriv1_apply, shawTraubTable]

/-- Modified Shaw–Traub second-derivative evaluation, via `NumericalAnalysis.shawTraubDeriv2`. -/
noncomputable def shawTraubDeriv2 (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  NumericalAnalysis.shawTraubDeriv2 n (monicSeq n a c₀) r

/-- Evaluation equation for `shawTraubDeriv2`. -/
@[simp, grind =] theorem shawTraubDeriv2_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubDeriv2 n a c₀ r = 2 * (shawTraubTable n a c₀ r 2 (n + 1) / r ^ 2) := by
  rw [shawTraubDeriv2, NumericalAnalysis.shawTraubDeriv2_apply, shawTraubTable]

/-- Closed-form formula for row `0` of `shawTraubTable` at index `i ≤ n`. -/
theorem shawTraubTable_zero_eq {n i : ℕ} (hi : i ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubTable n a c₀ r 0 i =
      r ^ (n + 1) + ∑ k ∈ Finset.range i, a (n - k) * r ^ (n - k) := by
  rw [shawTraubTable, NumericalAnalysis.shawTraubTable_zero_eq hi, monicSeq_top, one_mul]
  exact congrArg (r ^ (n + 1) + ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Closed-form formula for row `1` of `shawTraubTable` at index `1 ≤ i ≤ n + 1`. -/
theorem shawTraubTable_one_eq {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubTable n a c₀ r 1 i = (i : ℝ) * r ^ (n + 1) +
      ∑ m ∈ Finset.range (i - 1), ((i - 1 - m : ℕ) : ℝ) * a (n - m) * r ^ (n - m) := by
  rw [shawTraubTable, NumericalAnalysis.shawTraubTable_one_eq hi1 hi2, monicSeq_top, mul_one]
  exact congrArg ((i : ℝ) * r ^ (n + 1) + ·) (Finset.sum_congr rfl fun m hm ↦ by
    rw [Finset.mem_range] at hm; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Closed-form formula for `2 * shawTraubTable n a c₀ r 2 i` at index `2 ≤ i ≤ n + 1`. -/
theorem two_mul_shawTraubTable_two_eq {n i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ n + 1)
    (a : ℕ → ℝ) (c₀ r : ℝ) :
    2 * shawTraubTable n a c₀ r 2 i = (i : ℝ) * ((i : ℝ) - 1) * r ^ (n + 1) +
      ∑ m ∈ Finset.range (i - 2),
        ((i - 1 - m : ℕ) : ℝ) * ((i - 2 - m : ℕ) : ℝ) * a (n - m) * r ^ (n - m) := by
  rw [shawTraubTable, NumericalAnalysis.two_mul_shawTraubTable_two_eq hi1 hi2,
    monicSeq_top, mul_one]
  exact congrArg ((i : ℝ) * ((i : ℝ) - 1) * r ^ (n + 1) + ·)
    (Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [monicSeq_of_pos_le (by omega) (by omega)])

/-- Correctness of modified Shaw–Traub polynomial evaluation against `monicRootPoly`. -/
theorem shawTraubVal_eq_eval (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubVal n a c₀ r = (monicRootPoly n a c₀).eval r := by
  rw [shawTraubVal, NumericalAnalysis.shawTraubVal_eq_eval, monicRootPoly_eq_coeffSum]

/-- Correctness of modified Shaw–Traub first-derivative evaluation for `r ≠ 0`. -/
theorem shawTraubDeriv1_eq_eval_derivative {n : ℕ} {a : ℕ → ℝ} {c₀ r : ℝ} (hr : r ≠ 0) :
    shawTraubDeriv1 n a c₀ r = (Polynomial.derivative (monicRootPoly n a c₀)).eval r := by
  rw [shawTraubDeriv1, NumericalAnalysis.shawTraubDeriv1_eq_eval_derivative n _ hr,
    ← monicRootPoly_eq_coeffSum]

/-- Correctness of modified Shaw–Traub second-derivative evaluation for `2 ≤ n`, `r ≠ 0`. -/
theorem shawTraubDeriv2_eq_eval_derivative2 {n : ℕ} {a : ℕ → ℝ} {c₀ r : ℝ}
    (hn : 2 ≤ n) (hr : r ≠ 0) :
    shawTraubDeriv2 n a c₀ r =
      (Polynomial.derivative (Polynomial.derivative (monicRootPoly n a c₀))).eval r := by
  rw [shawTraubDeriv2, NumericalAnalysis.shawTraubDeriv2_eq_eval_derivative2 (by omega) _ hr,
    ← monicRootPoly_eq_coeffSum]

/-! ### 6. Halley Equivalence (`conference_041818.tex:209-213`) and Grounded HIDD Bridge -/

/-- Halley step (`conference_041818.tex:209-213`) for `monicRootPoly`, via `halleyPolyStep`. -/
noncomputable def polyHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  halleyPolyStep (monicRootPoly n a c₀) r

/-- Evaluation equation for `polyHalleyStep`. -/
@[simp, grind =] theorem polyHalleyStep_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    polyHalleyStep n a c₀ r = r - 2 * (Polynomial.derivative (monicRootPoly n a c₀)).eval r *
      (monicRootPoly n a c₀).eval r / (2 * ((Polynomial.derivative
        (monicRootPoly n a c₀)).eval r) ^ 2 - (Polynomial.derivative (Polynomial.derivative
          (monicRootPoly n a c₀))).eval r * (monicRootPoly n a c₀).eval r) := by
  rw [polyHalleyStep, halleyPolyStep_apply]

/-- `polyHalleyStep` equals `halleyStep` on `(monicRootPoly n a c₀).eval`. -/
theorem polyHalleyStep_eq_halleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    polyHalleyStep n a c₀ r = halleyStep (fun x ↦ (monicRootPoly n a c₀).eval x) r :=
  halleyPolyStep_eq_halleyStep (monicRootPoly n a c₀) r

/-- Halley step expressed via analytical `deriv` of `fun x ↦ (monicRootPoly n a c₀).eval x`. -/
theorem polyHalleyStep_eq_deriv (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    polyHalleyStep n a c₀ r = r - 2 * deriv (fun x ↦ (monicRootPoly n a c₀).eval x) r *
      (monicRootPoly n a c₀).eval r / (2 * (deriv (fun x ↦
        (monicRootPoly n a c₀).eval x) r) ^ 2 - deriv (deriv (fun x ↦
          (monicRootPoly n a c₀).eval x)) r * (monicRootPoly n a c₀).eval r) := by
  rw [polyHalleyStep_eq_halleyStep, halleyStep_apply]

/-- Direct-evaluation Halley step (`conference_041818.tex:209-213,284-291`) via
`halleyEvalStep`. -/
noncomputable def directDerivHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  halleyEvalStep (monicRootPolyEval n a c₀ r) (directDeriv1Eval n a r) (directDeriv2Eval n a r) r

/-- Evaluation equation for `directDerivHalleyStep`. -/
@[simp, grind =] theorem directDerivHalleyStep_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    directDerivHalleyStep n a c₀ r = r - 2 * directDeriv1Eval n a r * monicRootPolyEval n a c₀ r /
      (2 * (directDeriv1Eval n a r) ^ 2 -
        directDeriv2Eval n a r * monicRootPolyEval n a c₀ r) := by
  rw [directDerivHalleyStep, halleyEvalStep_apply]

/-- Half-Horner Halley step (`conference_041818.tex:209-213,356-362`) via `halleyEvalStep`. -/
noncomputable def halfHornerHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  halleyEvalStep (halfHornerVal n a c₀ r) (halfHornerDeriv1 n a r) (halfHornerDeriv2 n a r) r

/-- Evaluation equation for `halfHornerHalleyStep`. -/
@[simp, grind =] theorem halfHornerHalleyStep_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerHalleyStep n a c₀ r = r - 2 * halfHornerDeriv1 n a r * halfHornerVal n a c₀ r /
      (2 * (halfHornerDeriv1 n a r) ^ 2 - halfHornerDeriv2 n a r * halfHornerVal n a c₀ r) := by
  rw [halfHornerHalleyStep, halleyEvalStep_apply]

/-- Full-Horner Halley step (`conference_041818.tex:209-213,383-399`) via `halleyEvalStep`. -/
noncomputable def fullHornerHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  halleyEvalStep (fullHornerVal n a c₀ r) (fullHornerDeriv1 n a r) (fullHornerDeriv2 n a r) r

/-- Evaluation equation for `fullHornerHalleyStep`. -/
@[simp, grind =] theorem fullHornerHalleyStep_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerHalleyStep n a c₀ r = r - 2 * fullHornerDeriv1 n a r * fullHornerVal n a c₀ r /
      (2 * (fullHornerDeriv1 n a r) ^ 2 - fullHornerDeriv2 n a r * fullHornerVal n a c₀ r) := by
  rw [fullHornerHalleyStep, halleyEvalStep_apply]

/-- Modified Shaw–Traub Halley step (`conference_041818.tex:209-213,437-446`) via
`halleyEvalStep`. -/
noncomputable def shawTraubHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) : ℝ :=
  halleyEvalStep (shawTraubVal n a c₀ r) (shawTraubDeriv1 n a c₀ r) (shawTraubDeriv2 n a c₀ r) r

/-- Evaluation equation for `shawTraubHalleyStep`. -/
@[simp, grind =] theorem shawTraubHalleyStep_apply (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    shawTraubHalleyStep n a c₀ r = r - 2 * shawTraubDeriv1 n a c₀ r * shawTraubVal n a c₀ r /
      (2 * (shawTraubDeriv1 n a c₀ r) ^ 2 -
        shawTraubDeriv2 n a c₀ r * shawTraubVal n a c₀ r) := by
  rw [shawTraubHalleyStep, halleyEvalStep_apply]

/-- Direct-derivative Halley step equals `polyHalleyStep`. -/
theorem directDerivHalleyStep_eq_polyHalleyStep (n : ℕ) (a : ℕ → ℝ) (c₀ r : ℝ) :
    directDerivHalleyStep n a c₀ r = polyHalleyStep n a c₀ r := by
  rw [directDerivHalleyStep, polyHalleyStep, halleyPolyStep_def, monicRootPolyEval_apply,
    directDeriv1Eval_eq_eval_derivative n a c₀ r, directDeriv2Eval_eq_eval_derivative2 n a c₀ r]

/-- Half-Horner Halley step equals `polyHalleyStep` for `1 ≤ n`. -/
theorem halfHornerHalleyStep_eq_polyHalleyStep {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    halfHornerHalleyStep n a c₀ r = polyHalleyStep n a c₀ r := by
  rw [halfHornerHalleyStep, polyHalleyStep, halleyPolyStep_def, halfHornerVal_eq_eval,
    halfHornerDeriv1_eq_eval_derivative n a c₀ r, halfHornerDeriv2_eq_eval_derivative2 hn a c₀ r]

/-- Full-Horner Halley step equals `polyHalleyStep` for `2 ≤ n`. -/
theorem fullHornerHalleyStep_eq_polyHalleyStep {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (c₀ r : ℝ) :
    fullHornerHalleyStep n a c₀ r = polyHalleyStep n a c₀ r := by
  rw [fullHornerHalleyStep, polyHalleyStep, halleyPolyStep_def, fullHornerVal_eq_eval hn,
    fullHornerDeriv1_eq_eval_derivative hn a c₀ r, fullHornerDeriv2_eq_eval_derivative2 hn a c₀ r]

/-- Modified Shaw–Traub Halley step equals `polyHalleyStep` for `2 ≤ n` and `r ≠ 0`. -/
theorem shawTraubHalleyStep_eq_polyHalleyStep {n : ℕ} (hn : 2 ≤ n)
    {a : ℕ → ℝ} {c₀ r : ℝ} (hr : r ≠ 0) :
    shawTraubHalleyStep n a c₀ r = polyHalleyStep n a c₀ r := by
  rw [shawTraubHalleyStep, polyHalleyStep, monicRootPoly_eq_coeffSum, shawTraubVal,
    shawTraubDeriv1, shawTraubDeriv2,
    ← halleyPolyStep_eq_shawTraub (by omega) (monicSeq n a c₀) hr]

/-- Equivalence of all four Halley step methodologies with `polyHalleyStep` (`2 ≤ n`, `r ≠ 0`). -/
theorem polyHalleyStep_all_methods_eq {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (c₀ : ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    directDerivHalleyStep n a c₀ r = polyHalleyStep n a c₀ r ∧
      halfHornerHalleyStep n a c₀ r = polyHalleyStep n a c₀ r ∧
      fullHornerHalleyStep n a c₀ r = polyHalleyStep n a c₀ r ∧
      shawTraubHalleyStep n a c₀ r = polyHalleyStep n a c₀ r :=
  ⟨directDerivHalleyStep_eq_polyHalleyStep n a c₀ r,
    halfHornerHalleyStep_eq_polyHalleyStep (by omega) a c₀ r,
    fullHornerHalleyStep_eq_polyHalleyStep hn a c₀ r, shawTraubHalleyStep_eq_polyHalleyStep hn hr⟩

/-- Order-`3` benchmark sanity check (`n = 3`, `a l = 1`, `c₀ = -1`, `r = 2`): `1583 / 1502`. -/
theorem polyHalleyStep_benchmark_order_three :
    let a : ℕ → ℝ := fun _ ↦ 1
    directDerivHalleyStep 3 a (-1) 2 = 1583 / 1502 ∧
      halfHornerHalleyStep 3 a (-1) 2 = 1583 / 1502 ∧
      fullHornerHalleyStep 3 a (-1) 2 = 1583 / 1502 ∧
      shawTraubHalleyStep 3 a (-1) 2 = 1583 / 1502 ∧ polyHalleyStep 3 a (-1) 2 = 1583 / 1502 := by
  have hp : polyHalleyStep 3 (fun _ ↦ 1) (-1) 2 = 1583 / 1502 := by
    have h1 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have h2 : Finset.Icc 2 3 = {2, 3} := by decide
    simp only [polyHalleyStep_apply, monicRootPoly_eval, monicRootPoly_eval_derivative,
      monicRootPoly_eval_derivative_derivative, h1, h2]; norm_num
  have h := polyHalleyStep_all_methods_eq (n := 3) (by omega) (fun _ ↦ 1) (-1) two_ne_zero
  exact ⟨h.1.trans hp, h.2.1.trans hp, h.2.2.1.trans hp, h.2.2.2.trans hp, hp⟩

/-- On `hiddPolyEval n a c₀`, all four methods match `halleyStep` (`2 ≤ n`, `0 < r`). -/
theorem hiddPolyEval_halleyStep_all_methods_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin (n + 1) → ℝ)
    (c₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    let aSeq := extendCoeff a; let tgt := halleyStep (hiddPolyEval n a c₀) r
    directDerivHalleyStep n aSeq c₀ r = tgt ∧ halfHornerHalleyStep n aSeq c₀ r = tgt ∧
      fullHornerHalleyStep n aSeq c₀ r = tgt ∧ shawTraubHalleyStep n aSeq c₀ r = tgt := by
  have ht : polyHalleyStep n (extendCoeff a) c₀ r = halleyStep (hiddPolyEval n a c₀) r := by
    rw [polyHalleyStep_eq_halleyStep, show (fun x ↦ (monicRootPoly n (extendCoeff a) c₀).eval x) =
      hiddPolyEval n a c₀ from funext (monicRootPoly_eval_eq_hiddPolyEval n a c₀)]
  have h := polyHalleyStep_all_methods_eq hn (extendCoeff a) c₀ hr.ne'
  exact ⟨h.1.trans ht, h.2.1.trans ht, h.2.2.1.trans ht, h.2.2.2.trans ht⟩

/-- Grounded HIDD Halley equivalence on `hiddPolyNeg` (`conference_041818.tex:189`) and
`hiddPolyPos` (`conference_041818.tex:198`) at any positive `r` for `2 ≤ n`. -/
theorem hidd_halleyStep_all_methods_of_pos {n : ℕ} (hn : 2 ≤ n) (τ L σ₀ : ℝ)
    (lam z : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    let a := hiddCoeffA n τ L lam; let b := hiddCoeffB n τ σ₀ z; let aSeq := extendCoeff a
    let sNeg := halleyStep (hiddPolyNeg n a b) r; let sPos := halleyStep (hiddPolyPos n a b) r
    (directDerivHalleyStep n aSeq (-b + a 0) r = sNeg ∧
      halfHornerHalleyStep n aSeq (-b + a 0) r = sNeg ∧
      fullHornerHalleyStep n aSeq (-b + a 0) r = sNeg ∧
      shawTraubHalleyStep n aSeq (-b + a 0) r = sNeg) ∧
    (directDerivHalleyStep n aSeq (b + a 0) r = sPos ∧
      halfHornerHalleyStep n aSeq (b + a 0) r = sPos ∧
      fullHornerHalleyStep n aSeq (b + a 0) r = sPos ∧
      shawTraubHalleyStep n aSeq (b + a 0) r = sPos) :=
  ⟨by simpa only [show hiddPolyNeg n (hiddCoeffA n τ L lam) (hiddCoeffB n τ σ₀ z) =
    hiddPolyEval n _ _ from funext (hiddPolyNeg_eq_hiddPolyEval n _ _)] using
      hiddPolyEval_halleyStep_all_methods_eq hn _ _ hr,
    by simpa only [show hiddPolyPos n (hiddCoeffA n τ L lam) (hiddCoeffB n τ σ₀ z) =
      hiddPolyEval n _ _ from funext (hiddPolyPos_eq_hiddPolyEval n _ _)] using
        hiddPolyEval_halleyStep_all_methods_eq hn _ _ hr⟩

/-- Grounded HIDD Halley equivalence at the initial guesses
`r₀₀ = ((b - a 0) / 2) ^ (1 / (n + 1))` (`a 0 < b`) and
`r₀₀ = ((-b - a 0) / 2) ^ (1 / (n + 1))` (`b < -a 0`) for `2 ≤ n`. -/
theorem hidd_halleyStep_all_methods_at_init {n : ℕ} (hn : 2 ≤ n) (τ L σ₀ : ℝ)
    (lam z : Fin (n + 1) → ℝ) :
    let a := hiddCoeffA n τ L lam; let b := hiddCoeffB n τ σ₀ z; let aSeq := extendCoeff a
    (a 0 < b →
      let r₀₀ := ((b - a 0) / 2) ^ (1 / ((n : ℝ) + 1))
      let sNeg := halleyStep (hiddPolyNeg n a b) r₀₀
      directDerivHalleyStep n aSeq (-b + a 0) r₀₀ = sNeg ∧
        halfHornerHalleyStep n aSeq (-b + a 0) r₀₀ = sNeg ∧
        fullHornerHalleyStep n aSeq (-b + a 0) r₀₀ = sNeg ∧
        shawTraubHalleyStep n aSeq (-b + a 0) r₀₀ = sNeg) ∧
    (b < -a 0 →
      let r₀₀ := ((-b - a 0) / 2) ^ (1 / ((n : ℝ) + 1))
      let sPos := halleyStep (hiddPolyPos n a b) r₀₀
      directDerivHalleyStep n aSeq (b + a 0) r₀₀ = sPos ∧
        halfHornerHalleyStep n aSeq (b + a 0) r₀₀ = sPos ∧
        fullHornerHalleyStep n aSeq (b + a 0) r₀₀ = sPos ∧
        shawTraubHalleyStep n aSeq (b + a 0) r₀₀ = sPos) :=
  ⟨fun hb ↦ (hidd_halleyStep_all_methods_of_pos hn τ L σ₀ lam z
      (Real.rpow_pos_of_pos (by linarith) _)).1,
    fun hb ↦ (hidd_halleyStep_all_methods_of_pos hn τ L σ₀ lam z
      (Real.rpow_pos_of_pos (by linarith) _)).2⟩

/-- Grounded HIDD fixed-point equivalence at `hiddRootNeg` (`a 0 < b`) for `2 ≤ n`. -/
theorem hiddRootNeg_halleyStep_all_methods_eq {n : ℕ} (hn : 2 ≤ n) {τ L : ℝ} (σ₀ : ℝ)
    {lam z : Fin (n + 1) → ℝ} (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l)
    (hb : hiddCoeffA n τ L lam 0 < hiddCoeffB n τ σ₀ z) :
    let a := hiddCoeffA n τ L lam; let b := hiddCoeffB n τ σ₀ z
    let r := hiddRootNeg n a b; let aSeq := extendCoeff a
    directDerivHalleyStep n aSeq (-b + a 0) r = r ∧
      halfHornerHalleyStep n aSeq (-b + a 0) r = r ∧
      fullHornerHalleyStep n aSeq (-b + a 0) r = r ∧
      shawTraubHalleyStep n aSeq (-b + a 0) r = r := by
  have ha : ∀ l, l ≠ 0 → 0 ≤ hiddCoeffA n τ L lam l := fun l _ ↦ (hiddCoeffA_pos hτ hL hlam l).le
  have hf := halleyStep_of_map_eq_zero (hiddPolyNeg_hiddRootNeg ha hb)
  have h := (hidd_halleyStep_all_methods_of_pos hn τ L σ₀ lam z (hiddRootNeg_pos ha hb)).1
  exact ⟨h.1.trans hf, h.2.1.trans hf, h.2.2.1.trans hf, h.2.2.2.trans hf⟩

/-- Grounded HIDD fixed-point equivalence at `hiddRootPos` (`b < -a 0`) for `2 ≤ n`. -/
theorem hiddRootPos_halleyStep_all_methods_eq {n : ℕ} (hn : 2 ≤ n) {τ L : ℝ} (σ₀ : ℝ)
    {lam z : Fin (n + 1) → ℝ} (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l)
    (hb : hiddCoeffB n τ σ₀ z < -hiddCoeffA n τ L lam 0) :
    let a := hiddCoeffA n τ L lam; let b := hiddCoeffB n τ σ₀ z
    let r := hiddRootPos n a b; let aSeq := extendCoeff a
    directDerivHalleyStep n aSeq (b + a 0) r = r ∧
      halfHornerHalleyStep n aSeq (b + a 0) r = r ∧
      fullHornerHalleyStep n aSeq (b + a 0) r = r ∧
      shawTraubHalleyStep n aSeq (b + a 0) r = r := by
  have ha : ∀ l, l ≠ 0 → 0 ≤ hiddCoeffA n τ L lam l := fun l _ ↦ (hiddCoeffA_pos hτ hL hlam l).le
  have hf := halleyStep_of_map_eq_zero (hiddPolyPos_hiddRootPos ha hb)
  have h := (hidd_halleyStep_all_methods_of_pos hn τ L σ₀ lam z (hiddRootPos_pos ha hb)).2
  exact ⟨h.1.trans hf, h.2.1.trans hf, h.2.2.1.trans hf, h.2.2.2.trans hf⟩

end Papers.arxiv_2105_00126

end
