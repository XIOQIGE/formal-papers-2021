module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Papers.arxiv_2104_12196.Criterion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two-Variable Rational Functions over $\overline{\mathbb{Q}}$

This module provides the two-variable rational-function infrastructure `AlgC⟮X⟯⟮X⟯` used in the
formalization of Labib Haddad's `arXiv:2104.12196`:

1. **Pole sets and avoidance subrings**: `ratFuncPoles`, `ratFuncCoeffPoles`,
   `ratFuncAvoidSubring`, and the specialization ring homomorphisms `evalAtYHom` and
   `evalAtRatHom`.
2. **Coefficient-wise specialization**: `polyEval`, `polyEvalYComplex`, `polyEvalYAlg`,
   `ratFuncEvalYAlg`, `ratFuncEvalYComplex`, and `ratFuncEvalXY`, together with definitional,
   coefficient (`coeff_sum_C_mul_X_pow`), degree, monicity, basic-value, and division APIs.
3. **Formal derivative, complex analyticity, and ODE specialization**: `RatFunc.deriv`,
   `hasDerivAt_ratFunc_eval`, continuity away from coefficient poles, and evaluation of the
   first-order differential equation `ratFuncEvalYComplex_ode_eval`.
-/

namespace Papers.arxiv_2104_12196
public section
noncomputable section

open Complex
open scoped Topology RatFunc Polynomial
open Polynomial (aeval aeval_def aeval_C aeval_X derivative derivative_mul derivative_map
  coeff_map map_C map_X eval_mul eval_add eval_sub eval_pow eval_C eval_X eval_one eval₂_mul
  eval₂_add eval₂_sub eval₂_pow eval₂_C eval₂_X eval₂_one eval₂_id)

/-- Abbreviation for the algebraic closure of $\mathbb{Q}$ inside $\mathbb{C}$. -/
abbrev AlgC : Type := algebraicClosure ℚ ℂ

/-- The set of complex poles of `c : RatFunc AlgC`. -/
def ratFuncPoles (c : RatFunc AlgC) : Set ℂ := {y : ℂ | Polynomial.aeval y c.denom = 0}

/-- Definitional unfolding of `ratFuncPoles`. -/
theorem ratFuncPoles_def (c : RatFunc AlgC) :
    ratFuncPoles c = {y : ℂ | Polynomial.aeval y c.denom = 0} := by rfl

/-- Membership characterization for `ratFuncPoles`. -/
@[simp, grind =] theorem mem_ratFuncPoles_iff {c : RatFunc AlgC} {y : ℂ} :
    y ∈ ratFuncPoles c ↔ Polynomial.aeval y c.denom = 0 := Iff.rfl

/-- Finiteness of the complex zero set of a nonzero complex polynomial. -/
theorem finite_aeval_zero (p : ℂ[X]) (hp : p ≠ 0) :
    {t : ℂ | aeval t p = 0}.Finite := by
  simpa only [Polynomial.IsRoot, aeval_def, Algebra.algebraMap_self, eval₂_id,
    Set.mem_ofPred_eq] using Polynomial.finite_setOfPred_isRoot hp

/-- Every `c : RatFunc AlgC` has finitely many complex poles. -/
theorem finite_ratFuncPoles (c : RatFunc AlgC) : (ratFuncPoles c).Finite := by
  have hp : c.denom.map (algebraMap AlgC ℂ) ≠ 0 := fun h0 ↦ RatFunc.denom_ne_zero c
    (Polynomial.map_injective _ (algebraMap AlgC ℂ).injective (by simpa using h0))
  simpa [ratFuncPoles, aeval_def, Polynomial.eval₂_map, Algebra.algebraMap_self] using
    finite_aeval_zero _ hp

@[simp] theorem ratFuncPoles_zero : ratFuncPoles 0 = ∅ := by ext; simp [RatFunc.denom_zero]
@[simp] theorem ratFuncPoles_one : ratFuncPoles 1 = ∅ := by ext; simp [RatFunc.denom_one]
@[simp] theorem ratFuncPoles_C (a : AlgC) : ratFuncPoles (RatFunc.C a) = ∅ := by
  ext; simp [RatFunc.denom_C]
@[simp] theorem ratFuncPoles_X : ratFuncPoles (RatFunc.X : RatFunc AlgC) = ∅ := by
  ext; simp [RatFunc.denom_X]

/-- The set of complex $y$-poles of all coefficients of `R.num` and `R.denom`. -/
def ratFuncCoeffPoles (R : RatFunc (RatFunc AlgC)) : Set ℂ :=
  (⋃ i ∈ R.num.support, ratFuncPoles (R.num.coeff i)) ∪
    (⋃ i ∈ R.denom.support, ratFuncPoles (R.denom.coeff i))

/-- Definitional unfolding of `ratFuncCoeffPoles`. -/
theorem ratFuncCoeffPoles_def (R : RatFunc (RatFunc AlgC)) :
    ratFuncCoeffPoles R = (⋃ i ∈ R.num.support, ratFuncPoles (R.num.coeff i)) ∪
      (⋃ i ∈ R.denom.support, ratFuncPoles (R.denom.coeff i)) := by rfl

/-- Membership characterization for `ratFuncCoeffPoles`. -/
theorem mem_ratFuncCoeffPoles_iff {R : RatFunc (RatFunc AlgC)} {y : ℂ} :
    y ∈ ratFuncCoeffPoles R ↔
      (∃ i, y ∈ ratFuncPoles (R.num.coeff i)) ∨ (∃ i, y ∈ ratFuncPoles (R.denom.coeff i)) := by
  simp only [ratFuncCoeffPoles_def, Set.mem_union, Set.mem_iUnion, Polynomial.mem_support_iff,
    ne_eq, exists_prop]
  exact or_congr ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, fun h0 ↦ by simp [h0] at h, h⟩⟩
    ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, fun h0 ↦ by simp [h0] at h, h⟩⟩

/-- Non-membership characterization for `ratFuncCoeffPoles`. -/
theorem not_mem_ratFuncCoeffPoles_iff {R : RatFunc (RatFunc AlgC)} {y : ℂ} :
    y ∉ ratFuncCoeffPoles R ↔
      (∀ i, y ∉ ratFuncPoles (R.num.coeff i)) ∧ (∀ i, y ∉ ratFuncPoles (R.denom.coeff i)) := by
  rw [mem_ratFuncCoeffPoles_iff]; push Not; rfl

/-- Every `R : RatFunc (RatFunc AlgC)` has finitely many coefficient poles. -/
theorem finite_ratFuncCoeffPoles (R : RatFunc (RatFunc AlgC)) : (ratFuncCoeffPoles R).Finite :=
  ratFuncCoeffPoles_def R ▸ (R.num.support.finite_toSet.biUnion fun _ _ ↦
    finite_ratFuncPoles _).union (R.denom.support.finite_toSet.biUnion fun _ _ ↦
    finite_ratFuncPoles _)

private lemma coeff_one_poles (i : ℕ) : ratFuncPoles ((1 : AlgC⟮X⟯[X]).coeff i) = ∅ := by
  rw [Polynomial.coeff_one]; split_ifs <;> simp

@[simp] theorem ratFuncCoeffPoles_zero : ratFuncCoeffPoles 0 = ∅ := by
  ext y; simp [mem_ratFuncCoeffPoles_iff, RatFunc.num_zero, RatFunc.denom_zero, coeff_one_poles]
@[simp] theorem ratFuncCoeffPoles_one : ratFuncCoeffPoles 1 = ∅ := by
  ext y; simp [mem_ratFuncCoeffPoles_iff, RatFunc.num_one, RatFunc.denom_one, coeff_one_poles]
@[simp] theorem ratFuncCoeffPoles_C (c : RatFunc AlgC) :
    ratFuncCoeffPoles (RatFunc.C c) = ratFuncPoles c := by
  ext y; simp only [mem_ratFuncCoeffPoles_iff, RatFunc.num_C, RatFunc.denom_C,
    Polynomial.coeff_C, Polynomial.coeff_one]
  exact ⟨fun h ↦ by rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;> split_ifs at hi <;> simp_all,
    fun h ↦ Or.inl ⟨0, by simp [h]⟩⟩
@[simp] theorem ratFuncCoeffPoles_X :
    ratFuncCoeffPoles (RatFunc.X : RatFunc (RatFunc AlgC)) = ∅ := by
  ext y; simp only [mem_ratFuncCoeffPoles_iff, RatFunc.num_X, RatFunc.denom_X, coeff_one_poles,
    Polynomial.coeff_X, Set.mem_empty_iff_false, exists_false, or_false]
  exact ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi <;> simp at hi, False.elim⟩

/-- Divisibility of reduced denominator `g.denom` by any denominator `q ≠ 0` representing `g`. -/
theorem denom_dvd_of_div {K : Type*} [Field K] {g : K⟮X⟯} {p q : K[X]} (hq : q ≠ 0)
    (hg : g = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) : g.denom ∣ q :=
  (RatFunc.denom_dvd hq).mpr ⟨p, hg⟩

/-- Cross-multiplication identity for the reduced numerator and denominator of `p / q`. -/
theorem ratFunc_num_mul_eq {K : Type*} [Field K] {p q : K[X]} (hq : q ≠ 0) :
    (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).num * q =
      p * (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom :=
  RatFunc.algebraMap_injective K <| by rw [map_mul, map_mul, ← div_eq_div_iff
    (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)) (RatFunc.algebraMap_ne_zero hq),
    RatFunc.num_div_denom]

/-- Representation of `a * b` in `K⟮X⟯` as a quotient of polynomials. -/
theorem ratFunc_mul_eq {K : Type*} [Field K] (a b : K⟮X⟯) :
    a * b = algebraMap K[X] K⟮X⟯ (a.num * b.num) / algebraMap K[X] K⟮X⟯ (a.denom * b.denom) := by
  nth_rw 1 [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]; rw [map_mul, map_mul]; ring

/-- Representation of `a + b` in `K⟮X⟯` as a quotient of polynomials. -/
theorem ratFunc_add_eq {K : Type*} [Field K] (a b : K⟮X⟯) :
    a + b = algebraMap K[X] K⟮X⟯ (a.num * b.denom + a.denom * b.num) /
      algebraMap K[X] K⟮X⟯ (a.denom * b.denom) := by
  nth_rw 1 [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
  simp only [map_add, map_mul]; field_simp [RatFunc.algebraMap_ne_zero
    (RatFunc.denom_ne_zero a), RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero b)]

/-- Nonvanishing of `aeval y d` whenever `d ∣ q` and `aeval y q ≠ 0`. -/
theorem aeval_ne_zero_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ} {d q : K[X]}
    (hd : d ∣ q) (hq : aeval y q ≠ 0) : aeval y d ≠ 0 :=
  let ⟨_, hk⟩ := hd; fun h0 ↦ hq (by rw [hk, map_mul, h0, zero_mul])

/-- The subring of `RatFunc AlgC` whose denominators do not vanish at `y : ℂ`. -/
def ratFuncAvoidSubring (y : ℂ) : Subring (RatFunc AlgC) where
  carrier := {c : RatFunc AlgC | Polynomial.aeval y c.denom ≠ 0}
  mul_mem' ha hb := aeval_ne_zero_of_dvd (denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
    (RatFunc.denom_ne_zero _)) (ratFunc_mul_eq _ _)) (by rw [map_mul]; exact mul_ne_zero ha hb)
  one_mem' := by simp [RatFunc.denom_one]
  add_mem' ha hb := aeval_ne_zero_of_dvd (denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
    (RatFunc.denom_ne_zero _)) (ratFunc_add_eq _ _)) (by rw [map_mul]; exact mul_ne_zero ha hb)
  zero_mem' := by simp [RatFunc.denom_zero]
  neg_mem' {a} ha := aeval_ne_zero_of_dvd (denom_dvd_of_div (RatFunc.denom_ne_zero a)
    (p := -a.num) (by rw [map_neg, neg_div, RatFunc.num_div_denom])) ha

/-- Membership characterization for `ratFuncAvoidSubring`. -/
@[simp] theorem mem_ratFuncAvoidSubring_iff {y : ℂ} {c : RatFunc AlgC} :
    c ∈ ratFuncAvoidSubring y ↔ Polynomial.aeval y c.denom ≠ 0 := Iff.rfl

private lemma aeval_ratCast_eq_map (r : ℚ) (p : AlgC[X]) :
    algebraMap AlgC ℂ (Polynomial.eval (r : AlgC) p) = aeval (r : ℂ) p := by
  rw [aeval_def, ← eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, map_ratCast]
private lemma eval_ratCast_ne_zero {r : ℚ} {p : AlgC[X]} (hp : aeval (r : ℂ) p ≠ 0) :
    Polynomial.eval₂ (RingHom.id AlgC) (r : AlgC) p ≠ 0 := fun h0 ↦
  hp (by rw [← aeval_ratCast_eq_map, eval₂_id.symm.trans h0, map_zero])

/-- Evaluation ring homomorphism `ratFuncAvoidSubring y →+* ℂ`. -/
def evalAtYHom (y : ℂ) : ratFuncAvoidSubring y →+* ℂ where
  toFun c := RatFunc.eval (algebraMap AlgC ℂ) y c.1
  map_one' := (by simp [RatFunc.eval_one]); map_zero' := (by simp [RatFunc.eval_zero])
  map_mul' a b := RatFunc.eval_mul _ _
    (by rw [← aeval_def]; exact a.2) (by rw [← aeval_def]; exact b.2)
  map_add' a b := RatFunc.eval_add _ _
    (by rw [← aeval_def]; exact a.2) (by rw [← aeval_def]; exact b.2)

/-- Evaluation formula for `evalAtYHom`. -/
@[simp] theorem evalAtYHom_apply (y : ℂ) (c : ratFuncAvoidSubring y) :
    evalAtYHom y c = RatFunc.eval (algebraMap AlgC ℂ) y c.1 := by rfl

/-- Algebraic evaluation ring homomorphism `ratFuncAvoidSubring (r : ℂ) →+* AlgC` at `r : ℚ`. -/
def evalAtRatHom (r : ℚ) : ratFuncAvoidSubring (r : ℂ) →+* AlgC where
  toFun c := RatFunc.eval (RingHom.id AlgC) (r : AlgC) c.1
  map_one' := (by simp [RatFunc.eval_one]); map_zero' := (by simp [RatFunc.eval_zero])
  map_mul' a b := RatFunc.eval_mul _ _ (eval_ratCast_ne_zero a.2) (eval_ratCast_ne_zero b.2)
  map_add' a b := RatFunc.eval_add _ _ (eval_ratCast_ne_zero a.2) (eval_ratCast_ne_zero b.2)

/-- Evaluation formula for `evalAtRatHom`. -/
@[simp] theorem evalAtRatHom_apply (r : ℚ) (c : ratFuncAvoidSubring (r : ℂ)) :
    evalAtRatHom r c = RatFunc.eval (RingHom.id AlgC) (r : AlgC) c.1 := by rfl

/-- Compatibility between `evalAtRatHom r` and `evalAtYHom (r : ℂ)` via `algebraMap AlgC ℂ`. -/
theorem algebraMap_evalAtRatHom (r : ℚ) (c : ratFuncAvoidSubring (r : ℂ)) :
    algebraMap AlgC ℂ (evalAtRatHom r c) = evalAtYHom (r : ℂ) c := by
  simp only [evalAtRatHom_apply, evalAtYHom_apply, RatFunc.eval, eval₂_id, map_div₀,
    aeval_ratCast_eq_map, aeval_def]

/-- Coefficient-wise specialization of `p : (RatFunc AlgC)[X]` along `φ : RatFunc AlgC → K`. -/
def polyEval {K : Type*} [Field K] (φ : RatFunc AlgC → K) (p : (RatFunc AlgC)[X]) : K[X] :=
  ∑ i ∈ p.support, Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i

/-- Definitional unfolding of `polyEval`. -/
theorem polyEval_def {K : Type*} [Field K] (φ : RatFunc AlgC → K) (p : (RatFunc AlgC)[X]) :
    polyEval φ p = ∑ i ∈ p.support, Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i := by rfl

/-- Coefficient-wise specialization of `p : (RatFunc AlgC)[X]` at `y : ℂ`. -/
def polyEvalYComplex (y : ℂ) (p : (RatFunc AlgC)[X]) : ℂ[X] :=
  polyEval (RatFunc.eval (algebraMap AlgC ℂ) y) p

/-- Definitional unfolding of `polyEvalYComplex`. -/
theorem polyEvalYComplex_def (y : ℂ) (p : (RatFunc AlgC)[X]) :
    polyEvalYComplex y p =
      ∑ i ∈ p.support, Polynomial.C (RatFunc.eval (algebraMap AlgC ℂ) y (p.coeff i)) *
        Polynomial.X ^ i := by rfl

/-- Coefficient-wise specialization of `p : (RatFunc AlgC)[X]` at `r : ℚ`. -/
def polyEvalYAlg (r : ℚ) (p : (RatFunc AlgC)[X]) : AlgC[X] :=
  polyEval (RatFunc.eval (RingHom.id AlgC) (r : AlgC)) p

/-- Definitional unfolding of `polyEvalYAlg`. -/
theorem polyEvalYAlg_def (r : ℚ) (p : (RatFunc AlgC)[X]) :
    polyEvalYAlg r p =
      ∑ i ∈ p.support, Polynomial.C (RatFunc.eval (RingHom.id AlgC) (r : AlgC) (p.coeff i)) *
        Polynomial.X ^ i := by rfl

/-- Specialization of `R : RatFunc (RatFunc AlgC)` at $y = r \in \mathbb{Q}$ in `AlgC⟮X⟯`. -/
def ratFuncEvalYAlg (R : RatFunc (RatFunc AlgC)) (r : ℚ) : AlgC⟮X⟯ :=
  algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r R.num) /
    algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r R.denom)

/-- Definitional unfolding of `ratFuncEvalYAlg`. -/
theorem ratFuncEvalYAlg_def (R : RatFunc (RatFunc AlgC)) (r : ℚ) :
    ratFuncEvalYAlg R r = algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r R.num) /
      algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r R.denom) := by rfl

/-- Specialization of `R : RatFunc (RatFunc AlgC)` at $y \in \mathbb{C}$ in `ℂ⟮X⟯`. -/
def ratFuncEvalYComplex (R : RatFunc (RatFunc AlgC)) (y : ℂ) : ℂ⟮X⟯ :=
  algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y R.num) /
    algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y R.denom)

/-- Definitional unfolding of `ratFuncEvalYComplex`. -/
theorem ratFuncEvalYComplex_def (R : RatFunc (RatFunc AlgC)) (y : ℂ) :
    ratFuncEvalYComplex R y = algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y R.num) /
      algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y R.denom) := by rfl

/-- Two-variable evaluation of `R : RatFunc (RatFunc AlgC)` at `(t, y) : ℂ × ℂ`. -/
def ratFuncEvalXY (R : RatFunc (RatFunc AlgC)) (t y : ℂ) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) t (ratFuncEvalYComplex R y)

/-- Definitional unfolding of `ratFuncEvalXY`. -/
theorem ratFuncEvalXY_def (R : RatFunc (RatFunc AlgC)) (t y : ℂ) :
    ratFuncEvalXY R t y = RatFunc.eval (RingHom.id ℂ) t (ratFuncEvalYComplex R y) := by rfl

/-- Coefficient formula for a finite sum `∑ j ∈ s, C (f j) * X ^ j`. -/
theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (i : ℕ) :
    (∑ j ∈ s, Polynomial.C (f j) * Polynomial.X ^ j).coeff i = if i ∈ s then f i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp [Polynomial.lcoeff_apply, Finset.sum_ite_eq]

private lemma polyEval_coeff {K : Type*} [Field K] (φ : AlgC⟮X⟯ → K) (h0 : φ 0 = 0)
    (p : AlgC⟮X⟯[X]) (i : ℕ) : (polyEval φ p).coeff i = φ (p.coeff i) := by
  rw [polyEval_def, coeff_sum_C_mul_X_pow]
  split_ifs with h <;> [rfl; rw [Polynomial.notMem_support_iff.mp h, h0]]

/-- Coefficient formula for `polyEvalYComplex y p`. -/
theorem polyEvalYComplex_coeff (y : ℂ) (p : (RatFunc AlgC)[X]) (i : ℕ) :
    (polyEvalYComplex y p).coeff i = RatFunc.eval (algebraMap AlgC ℂ) y (p.coeff i) :=
  polyEval_coeff _ (by simp [RatFunc.eval_zero]) p i

/-- Coefficient formula for `polyEvalYAlg r p`. -/
theorem polyEvalYAlg_coeff (r : ℚ) (p : (RatFunc AlgC)[X]) (i : ℕ) :
    (polyEvalYAlg r p).coeff i = RatFunc.eval (RingHom.id AlgC) (r : AlgC) (p.coeff i) :=
  polyEval_coeff _ (by simp [RatFunc.eval_zero]) p i

/-- Degree bound `(polyEvalYComplex y p).natDegree ≤ p.natDegree`. -/
theorem polyEvalYComplex_natDegree_le (y : ℂ) (p : (RatFunc AlgC)[X]) :
    (polyEvalYComplex y p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ by
    rw [polyEvalYComplex_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, RatFunc.eval_zero]

/-- Degree bound `(polyEvalYAlg r p).natDegree ≤ p.natDegree`. -/
theorem polyEvalYAlg_natDegree_le (r : ℚ) (p : (RatFunc AlgC)[X]) :
    (polyEvalYAlg r p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ by
    rw [polyEvalYAlg_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, RatFunc.eval_zero]

private lemma polyEval_one {K : Type*} [Field K] (φ : AlgC⟮X⟯ → K) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    polyEval φ 1 = 1 := by
  ext i; rw [polyEval_coeff _ h0, Polynomial.coeff_one, Polynomial.coeff_one]
  split_ifs <;> simp [*]
private lemma polyEval_C {K : Type*} [Field K] (φ : AlgC⟮X⟯ → K) (h0 : φ 0 = 0) (c : AlgC⟮X⟯) :
    polyEval φ (Polynomial.C c) = Polynomial.C (φ c) := by
  ext i; rw [polyEval_coeff _ h0, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp [h0]
private lemma polyEval_X {K : Type*} [Field K] (φ : AlgC⟮X⟯ → K) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    polyEval φ Polynomial.X = Polynomial.X := by
  ext i; rw [polyEval_coeff _ h0, Polynomial.coeff_X, Polynomial.coeff_X]
  split_ifs <;> simp [h0, h1]
private lemma polyEval_map_subtype {K : Type*} [Field K] {y : ℂ} (ψ : ratFuncAvoidSubring y →+* K)
    (φ : AlgC⟮X⟯ → K) (hψ : ∀ a, ψ a = φ a.1) (h0 : φ 0 = 0) (p' : (ratFuncAvoidSubring y)[X]) :
    polyEval φ (p'.map (ratFuncAvoidSubring y).subtype) = p'.map ψ := by
  ext i; simp [polyEval_coeff _ h0, coeff_map, hψ]
private lemma polyEval_eq_map {K : Type*} [Field K] {y : ℂ} (ψ : ratFuncAvoidSubring y →+* K)
    (φ : AlgC⟮X⟯ → K) (hψ : ∀ a, ψ a = φ a.1) {p : AlgC⟮X⟯[X]}
    (hp : ∀ i, p.coeff i ∈ ratFuncAvoidSubring y) : ∃ p' : (ratFuncAvoidSubring y)[X],
      p'.map (ratFuncAvoidSubring y).subtype = p ∧ polyEval φ p = p'.map ψ := by
  let p' : (ratFuncAvoidSubring y)[X] := ∑ i ∈ p.support,
    Polynomial.C ⟨p.coeff i, hp i⟩ * Polynomial.X ^ i
  have hm : p'.map (ratFuncAvoidSubring y).subtype = p := by
    ext i
    rw [coeff_map, show p' = _ from rfl, coeff_sum_C_mul_X_pow]
    split_ifs with h <;> [rfl; exact (Polynomial.notMem_support_iff.mp h).symm]
  exact ⟨p', hm, hm ▸ polyEval_map_subtype ψ φ hψ ((hψ 0).symm.trans (map_zero ψ)) p'⟩

/-- Lifting of `p : (RatFunc AlgC)[X]` avoiding `y` to `(ratFuncAvoidSubring y)[X]` such that
`polyEvalYComplex y p` is the image under `evalAtYHom y`. -/
theorem polyEvalYComplex_eq_map {y : ℂ} {p : (RatFunc AlgC)[X]}
    (hp : ∀ i, p.coeff i ∈ ratFuncAvoidSubring y) : ∃ p' : (ratFuncAvoidSubring y)[X],
      p'.map (ratFuncAvoidSubring y).subtype = p ∧ polyEvalYComplex y p = p'.map (evalAtYHom y) :=
  polyEval_eq_map (evalAtYHom y) (RatFunc.eval (algebraMap AlgC ℂ) y) (fun _ ↦ rfl) hp

/-- Compatibility of `polyEvalYComplex y` with
`Polynomial.map (ratFuncAvoidSubring y).subtype`. -/
theorem polyEvalYComplex_map_subtype {y : ℂ} (p' : (ratFuncAvoidSubring y)[X]) :
    polyEvalYComplex y (p'.map (ratFuncAvoidSubring y).subtype) = p'.map (evalAtYHom y) :=
  polyEval_map_subtype (evalAtYHom y) (RatFunc.eval (algebraMap AlgC ℂ) y) (fun _ ↦ rfl)
    (by simp [RatFunc.eval_zero]) p'

/-- Coefficient specialization `polyEval φ` preserves monicity when `φ 0 = 0` and `φ 1 = 1`. -/
theorem polyEval_monic {K : Type*} [Field K] (φ : RatFunc AlgC → K) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    {q : (RatFunc AlgC)[X]} (hq : q.Monic) : (polyEval φ q).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one q.natDegree
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ by
      rw [polyEval_coeff _ h0, Polynomial.coeff_eq_zero_of_natDegree_lt hn, h0])
    (by rw [polyEval_coeff _ h0]; change φ q.leadingCoeff = 1; rw [hq.leadingCoeff, h1])

/-- The complex specialized denominator `polyEvalYComplex y R.denom` is always monic. -/
theorem polyEvalYComplex_denom_monic (R : RatFunc (RatFunc AlgC)) (y : ℂ) :
    (polyEvalYComplex y R.denom).Monic :=
  polyEval_monic _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one])
    (RatFunc.monic_denom R)

/-- The algebraic specialized denominator `polyEvalYAlg r R.denom` is always monic. -/
theorem polyEvalYAlg_denom_monic (R : RatFunc (RatFunc AlgC)) (r : ℚ) :
    (polyEvalYAlg r R.denom).Monic :=
  polyEval_monic _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one])
    (RatFunc.monic_denom R)

private lemma ratFuncEval_eq_div {K : Type*} [Field K] {y : ℂ} (ψ : ratFuncAvoidSubring y →+* K)
    (φ : AlgC⟮X⟯ → K) (hψ : ∀ a, ψ a = φ a.1) {p q : AlgC⟮X⟯[X]}
    (hp : ∀ i, p.coeff i ∈ ratFuncAvoidSubring y) (hq : ∀ i, q.coeff i ∈ ratFuncAvoidSubring y)
    (hq_ne : polyEval φ q ≠ 0) (hR : y ∉ ratFuncCoeffPoles
      (algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ p / algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ q)) :
    let R := algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ p / algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ q
    algebraMap K[X] K⟮X⟯ (polyEval φ R.num) / algebraMap K[X] K⟮X⟯ (polyEval φ R.denom) =
      algebraMap K[X] K⟮X⟯ (polyEval φ p) / algebraMap K[X] K⟮X⟯ (polyEval φ q) := by
  intro R; have hq0 : q ≠ 0 := fun h0 ↦ hq_ne (by simp [polyEval_def, h0])
  obtain ⟨pn, hpn1, hpn2⟩ := polyEval_eq_map ψ φ hψ (not_mem_ratFuncCoeffPoles_iff.mp hR).1
  obtain ⟨pd, hpd1, hpd2⟩ := polyEval_eq_map ψ φ hψ (not_mem_ratFuncCoeffPoles_iff.mp hR).2
  obtain ⟨pp, hpp1, hpp2⟩ := polyEval_eq_map ψ φ hψ hp
  obtain ⟨pq, hpq1, hpq2⟩ := polyEval_eq_map ψ φ hψ hq
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (polyEval_monic φ ((hψ 0).symm.trans
      (map_zero ψ)) ((hψ 1).symm.trans (map_one ψ)) (RatFunc.monic_denom R)).ne_zero)
    (RatFunc.algebraMap_ne_zero hq_ne), ← map_mul, ← map_mul, hpn2, hpq2, hpp2, hpd2,
    ← Polynomial.map_mul, ← Polynomial.map_mul]
  exact congrArg (algebraMap K[X] K⟮X⟯ ∘ Polynomial.map ψ) (Polynomial.map_injective _
    (ratFuncAvoidSubring y).subtype_injective (by
      simp only [Polynomial.map_mul, hpn1, hpq1, hpp1, hpd1]; exact ratFunc_num_mul_eq hq0))

/-- Mapping `polyEvalYAlg r p` to `ℂ[X]` equals `polyEvalYComplex (r : ℂ) p`. -/
theorem polyEvalYComplex_map_alg {r : ℚ} (p : (RatFunc AlgC)[X]) :
    (polyEvalYAlg r p).map (algebraMap AlgC ℂ) = polyEvalYComplex (r : ℂ) p := by
  refine (Polynomial.map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, RatFunc.eval, eval₂_id,
    map_div₀, aeval_ratCast_eq_map, aeval_def]

/-- Specialization of `0` under `ratFuncEvalYComplex`. -/
@[simp] theorem ratFuncEvalYComplex_zero (y : ℂ) : ratFuncEvalYComplex 0 y = 0 := by
  simp [ratFuncEvalYComplex_def, polyEvalYComplex, polyEval_def, RatFunc.num_zero]
/-- Specialization of `1` under `ratFuncEvalYComplex`. -/
@[simp] theorem ratFuncEvalYComplex_one (y : ℂ) : ratFuncEvalYComplex 1 y = 1 := by
  rw [ratFuncEvalYComplex_def, polyEvalYComplex, polyEvalYComplex, RatFunc.num_one,
    RatFunc.denom_one, polyEval_one _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]),
    map_one, div_one]
/-- Specialization of `RatFunc.C c` under `ratFuncEvalYComplex`. -/
@[simp] theorem ratFuncEvalYComplex_C (c : RatFunc AlgC) (y : ℂ) :
    ratFuncEvalYComplex (RatFunc.C c) y = RatFunc.C (RatFunc.eval (algebraMap AlgC ℂ) y c) := by
  rw [ratFuncEvalYComplex_def, polyEvalYComplex, polyEvalYComplex, RatFunc.num_C, RatFunc.denom_C,
    polyEval_C _ (by simp [RatFunc.eval_zero]), polyEval_one _ (by simp [RatFunc.eval_zero])
      (by simp [RatFunc.eval_one]), map_one, div_one, RatFunc.algebraMap_C]
/-- Specialization of `RatFunc.X` under `ratFuncEvalYComplex`. -/
@[simp] theorem ratFuncEvalYComplex_X (y : ℂ) : ratFuncEvalYComplex RatFunc.X y = RatFunc.X := by
  rw [ratFuncEvalYComplex_def, polyEvalYComplex, polyEvalYComplex, RatFunc.num_X, RatFunc.denom_X,
    polyEval_X _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]),
    polyEval_one _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]),
    map_one, div_one, RatFunc.algebraMap_X]
/-- Evaluation of `0` under `ratFuncEvalXY`. -/
@[simp] theorem ratFuncEvalXY_zero (t y : ℂ) : ratFuncEvalXY 0 t y = 0 := by
  simp [ratFuncEvalXY_def, RatFunc.eval_zero]
/-- Specialization of `0` under `ratFuncEvalYAlg`. -/
@[simp] theorem ratFuncEvalYAlg_zero (r : ℚ) : ratFuncEvalYAlg 0 r = 0 := by
  simp [ratFuncEvalYAlg_def, polyEvalYAlg, polyEval_def, RatFunc.num_zero]
/-- Specialization of `1` under `ratFuncEvalYAlg`. -/
@[simp] theorem ratFuncEvalYAlg_one (r : ℚ) : ratFuncEvalYAlg 1 r = 1 := by
  rw [ratFuncEvalYAlg_def, polyEvalYAlg, polyEvalYAlg, RatFunc.num_one, RatFunc.denom_one,
    polyEval_one _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]), map_one, div_one]
/-- Specialization of `RatFunc.C c` under `ratFuncEvalYAlg`. -/
@[simp] theorem ratFuncEvalYAlg_C (c : RatFunc AlgC) (r : ℚ) :
    ratFuncEvalYAlg (RatFunc.C c) r =
      RatFunc.C (RatFunc.eval (RingHom.id AlgC) (r : AlgC) c) := by
  rw [ratFuncEvalYAlg_def, polyEvalYAlg, polyEvalYAlg, RatFunc.num_C, RatFunc.denom_C,
    polyEval_C _ (by simp [RatFunc.eval_zero]), polyEval_one _ (by simp [RatFunc.eval_zero])
      (by simp [RatFunc.eval_one]), map_one, div_one, RatFunc.algebraMap_C]
/-- Specialization of `RatFunc.X` under `ratFuncEvalYAlg`. -/
@[simp] theorem ratFuncEvalYAlg_X (r : ℚ) : ratFuncEvalYAlg RatFunc.X r = RatFunc.X := by
  rw [ratFuncEvalYAlg_def, polyEvalYAlg, polyEvalYAlg, RatFunc.num_X, RatFunc.denom_X,
    polyEval_X _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]),
    polyEval_one _ (by simp [RatFunc.eval_zero]) (by simp [RatFunc.eval_one]),
    map_one, div_one, RatFunc.algebraMap_X]

/-- Quotient specialization rule for `ratFuncEvalYAlg`. -/
theorem ratFuncEvalYAlg_eq_div {p q : (RatFunc AlgC)[X]} {r : ℚ}
    (hp : ∀ i, p.coeff i ∈ ratFuncAvoidSubring (r : ℂ))
    (hq : ∀ i, q.coeff i ∈ ratFuncAvoidSubring (r : ℂ)) (hq_ne : polyEvalYAlg r q ≠ 0)
    (hR : (r : ℂ) ∉ ratFuncCoeffPoles (algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) p /
      algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) q)) :
    ratFuncEvalYAlg (algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) p /
      algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) q) r =
      algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r p) /
        algebraMap AlgC[X] AlgC⟮X⟯ (polyEvalYAlg r q) :=
  ratFuncEval_eq_div (evalAtRatHom r) (RatFunc.eval (RingHom.id AlgC) (r : AlgC))
    (fun _ ↦ rfl) hp hq hq_ne hR

/-- Quotient specialization rule for `ratFuncEvalYComplex`. -/
theorem ratFuncEvalYComplex_eq_div {p q : (RatFunc AlgC)[X]} {y : ℂ}
    (hp : ∀ i, p.coeff i ∈ ratFuncAvoidSubring y)
    (hq : ∀ i, q.coeff i ∈ ratFuncAvoidSubring y) (hq_ne : polyEvalYComplex y q ≠ 0)
    (hR : y ∉ ratFuncCoeffPoles (algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) p /
      algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) q)) :
    ratFuncEvalYComplex (algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) p /
      algebraMap (RatFunc AlgC)[X] (RatFunc (RatFunc AlgC)) q) y =
      algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y p) / algebraMap ℂ[X] ℂ⟮X⟯ (polyEvalYComplex y q) :=
  ratFuncEval_eq_div (evalAtYHom y) (RatFunc.eval (algebraMap AlgC ℂ) y)
    (fun _ ↦ rfl) hp hq hq_ne hR

private lemma ratFuncEvalYComplex_rat_num_denom (R : AlgC⟮X⟯⟮X⟯) (r : ℚ) :
    (ratFuncEvalYComplex R (r : ℂ)).num = (ratFuncEvalYAlg R r).num.map (algebraMap AlgC ℂ) ∧
      (ratFuncEvalYComplex R (r : ℂ)).denom =
        (ratFuncEvalYAlg R r).denom.map (algebraMap AlgC ℂ) := by
  let ι := algebraMap AlgC ℂ; set g := ratFuncEvalYAlg R r
  have hmon := (RatFunc.monic_denom g).map ι
  have heq : ratFuncEvalYComplex R (r : ℂ) =
      algebraMap ℂ[X] ℂ⟮X⟯ (g.num.map ι) / algebraMap ℂ[X] ℂ⟮X⟯ (g.denom.map ι) := by
    by_cases hqd : polyEvalYAlg r R.denom = 0
    · simp [ratFuncEvalYComplex_def, ← polyEvalYComplex_map_alg, hqd, g, ratFuncEvalYAlg_def]
    · have hqdC : polyEvalYComplex (r : ℂ) R.denom ≠ 0 := fun h0 ↦ hqd (Polynomial.map_injective
        ι ι.injective (by rw [polyEvalYComplex_map_alg, h0, Polynomial.map_zero ι]))
      rw [ratFuncEvalYComplex_def, div_eq_div_iff (RatFunc.algebraMap_ne_zero hqdC)
        (RatFunc.algebraMap_ne_zero hmon.ne_zero), ← map_mul, ← map_mul,
        ← polyEvalYComplex_map_alg, ← polyEvalYComplex_map_alg, ← Polynomial.map_mul,
        ← Polynomial.map_mul]
      exact congrArg (algebraMap ℂ[X] ℂ⟮X⟯ ∘ Polynomial.map ι)
        (ratFunc_num_mul_eq hqd (p := polyEvalYAlg r R.num)).symm
  have hnm := (ratFunc_num_mul_eq (K := ℂ) hmon.ne_zero (p := g.num.map ι)).symm
  rw [← heq] at hnm
  have hden := Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) hmon
    (associated_of_dvd_dvd
      ((ratFuncEvalYComplex R (r : ℂ)).isCoprime_num_denom.symm.dvd_of_dvd_mul_left
        ⟨_, hnm.symm.trans (mul_comm _ _)⟩)
      ((g.isCoprime_num_denom.map (Polynomial.mapRingHom ι)).symm.dvd_of_dvd_mul_left
        ⟨_, hnm.trans (mul_comm _ _)⟩))
  exact ⟨mul_right_cancel₀ hmon.ne_zero (by rw [← hnm, hden]), hden⟩

/-- Compatibility between denominators of `ratFuncEvalYComplex R (r : ℂ)` and
`ratFuncEvalYAlg R r`. -/
theorem ratFuncEvalYComplex_denom_rat (R : RatFunc (RatFunc AlgC)) (r : ℚ) :
    (ratFuncEvalYComplex R (r : ℂ)).denom =
      (ratFuncEvalYAlg R r).denom.map (algebraMap AlgC ℂ) :=
  (ratFuncEvalYComplex_rat_num_denom R r).2

/-- Compatibility between `ratFuncEvalXY R t (r : ℂ)` and evaluating `ratFuncEvalYAlg R r`. -/
theorem ratFuncEvalXY_rat_eq_eval_alg (R : RatFunc (RatFunc AlgC)) (t : ℂ) (r : ℚ) :
    ratFuncEvalXY R t (r : ℂ) = RatFunc.eval (algebraMap AlgC ℂ) t (ratFuncEvalYAlg R r) := by
  simp [ratFuncEvalXY_def, RatFunc.eval, (ratFuncEvalYComplex_rat_num_denom R r).1,
    ratFuncEvalYComplex_denom_rat, Polynomial.eval_map]

/-- Evaluation of a polynomial quotient `p / q` in `K⟮X⟯` when `Polynomial.eval₂ φ a q ≠ 0`. -/
theorem ratFunc_eval_div_poly.{u} {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (a : L) (p q : K[X]) (hq : Polynomial.eval₂ φ a q ≠ 0) :
    Polynomial.eval₂ φ a (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom ≠ 0 ∧
      RatFunc.eval φ a (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) =
        Polynomial.eval₂ φ a p / Polynomial.eval₂ φ a q := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hd : Polynomial.eval₂ φ a (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom ≠ 0 :=
    fun h0 ↦ let ⟨_, hk⟩ := denom_dvd_of_div hq0 (rfl : algebraMap K[X] K⟮X⟯ p / _ = _)
    hq (by rw [hk, eval₂_mul, h0, zero_mul])
  refine ⟨hd, by
    rw [RatFunc.eval, div_eq_div_iff hd hq]; simpa only [eval₂_mul] using
      congrArg (Polynomial.eval₂ φ a) (ratFunc_num_mul_eq hq0 (p := p))⟩

/-- Additivity of `RatFunc.eval φ a` over finite sums whose denominators avoid `a`. -/
theorem ratFunc_eval_sum.{u} {K L : Type u} [Field K] [Field L] (φ : K →+* L) (a : L)
    {ι : Type*} (s : Finset ι) (f : ι → K⟮X⟯)
    (hf : ∀ i ∈ s, Polynomial.eval₂ φ a (f i).denom ≠ 0) :
    Polynomial.eval₂ φ a (∑ i ∈ s, f i).denom ≠ 0 ∧
      RatFunc.eval φ a (∑ i ∈ s, f i) = ∑ i ∈ s, RatFunc.eval φ a (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [RatFunc.denom_zero, RatFunc.eval_zero]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_d, hs_v⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_d : Polynomial.eval₂ φ a (f i + ∑ j ∈ s, f j).denom ≠ 0 := fun h0 ↦
      let ⟨_, hk⟩ := denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
        (RatFunc.denom_ne_zero _)) (ratFunc_add_eq (f i) (∑ j ∈ s, f j))
      mul_ne_zero hfi hs_d (by rw [← eval₂_mul, hk, eval₂_mul, h0, zero_mul])
    simp only [Finset.sum_insert hi]
    exact ⟨hsum_d, by rw [RatFunc.eval_add φ a hfi hs_d, hs_v]⟩

private lemma hasDerivAt_polynomial_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (p : R[X]) (t : ℂ) : HasDerivAt (fun z : ℂ ↦ aeval z p) (aeval t p.derivative) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Polynomial.derivative_add, Pi.add_def] using hp.add hq
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      Polynomial.derivative_C_mul_X_pow]
    convert (hasDerivAt_pow n t).const_mul (algebraMap R ℂ a) using 1
    rcases n with _ | k <;> [simp; (simp; ring)]
private lemma hasDerivAt_ratFunc_eval_hom {K : Type} [Field K] [Algebra K ℂ] (g : K⟮X⟯)
    {t : ℂ} (ht : aeval t g.denom ≠ 0) : HasDerivAt (fun z : ℂ ↦ RatFunc.eval (algebraMap K ℂ)
      z g) (RatFunc.eval (algebraMap K ℂ) t (RatFunc.deriv g)) t := by
  have ht' : Polynomial.eval₂ (algebraMap K ℂ) t g.denom ≠ 0 := by simpa [aeval_def] using ht
  rw [show (fun z : ℂ ↦ RatFunc.eval (algebraMap K ℂ) z g) = fun z ↦ aeval z g.num /
      aeval z g.denom by ext z; simp [RatFunc.eval, aeval_def]]
  refine ((hasDerivAt_polynomial_aeval g.num t).div
    (hasDerivAt_polynomial_aeval g.denom t) ht).congr_deriv ?_
  conv_rhs => rw [RatFunc.deriv_def, (ratFunc_eval_div_poly (algebraMap K ℂ) t _
    (g.denom ^ 2) (by rw [eval₂_pow]; exact pow_ne_zero 2 ht')).2]
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, aeval_def]

/-- Complex differentiability of `z ↦ RatFunc.eval (RingHom.id ℂ) z g` away from poles. -/
theorem hasDerivAt_ratFunc_eval (g : ℂ⟮X⟯) {t : ℂ} (ht : Polynomial.aeval t g.denom ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ RatFunc.eval (RingHom.id ℂ) z g)
      (RatFunc.eval (RingHom.id ℂ) t (RatFunc.deriv g)) t := by
  simpa only [Algebra.algebraMap_self] using hasDerivAt_ratFunc_eval_hom g ht

/-- Complex differentiability of `z ↦ RatFunc.eval (algebraMap AlgC ℂ) z g` away from poles. -/
theorem hasDerivAt_ratFunc_eval_alg (g : AlgC⟮X⟯) {t : ℂ} (ht : Polynomial.aeval t g.denom ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ RatFunc.eval (algebraMap AlgC ℂ) z g)
      (RatFunc.eval (algebraMap AlgC ℂ) t (RatFunc.deriv g)) t := hasDerivAt_ratFunc_eval_hom g ht

/-- Every neighborhood `U ∈ 𝓝 z` in `ℂ` meets the complement of any finite set `S`. -/
theorem exists_mem_nhds_diff_finite {U S : Set ℂ} {z : ℂ} (hU : U ∈ 𝓝 z) (hS : S.Finite) :
    ∃ w ∈ U, w ∉ S :=
  let ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ⟨_, ⟨r, hr, rfl⟩, hnot⟩ := (((Set.Ioo_infinite hδ).image fun r _ r' _ h ↦
    Complex.ofReal_inj.mp (add_left_cancel h)).sdiff hS).nonempty
  ⟨z + (r : ℂ), hball (by simp [Metric.mem_ball, Real.norm_of_nonneg hr.1.le, hr.2]), hnot⟩

/-- Two functions `ℂ → ℂ` continuous at `t₀ ∈ U` and equal on `U \ S` (`S` finite) are equal
at `t₀`. -/
theorem continuousAt_eq_of_open_diff_finite {f₁ f₂ : ℂ → ℂ} {U S : Set ℂ} {t₀ : ℂ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hS : S.Finite) (hf₁ : ContinuousAt f₁ t₀)
    (hf₂ : ContinuousAt f₂ t₀) (heq : ∀ t ∈ U \ S, f₁ t = f₂ t) : f₁ t₀ = f₂ t₀ := by
  by_contra hne
  obtain ⟨t, ⟨htU, hne_t⟩, htS⟩ := exists_mem_nhds_diff_finite
    (Filter.inter_mem (hU.mem_nhds ht₀) ((hf₁.sub hf₂).eventually_ne (sub_ne_zero.mpr hne))) hS
  exact hne_t (sub_eq_zero.mpr (heq t ⟨htU, htS⟩))

/-- Continuity of a finite sum of `ℂ → ℂ` functions at `y₀`. -/
theorem continuousAt_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {y₀ : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) y₀) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) y₀ := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s' hi ih => simpa only [Finset.sum_insert hi, Pi.add_def] using
      (hf i (Finset.mem_insert_self i s')).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `y ↦ aeval t₁ (polyEvalYComplex y p)` away from coefficient poles of `p`. -/
theorem continuousAt_aeval_polyEvalYComplex (p : AlgC⟮X⟯[X]) {t₁ y₀ : ℂ}
    (hp : ∀ i, y₀ ∉ ratFuncPoles (p.coeff i)) :
    ContinuousAt (fun y : ℂ ↦ aeval t₁ (polyEvalYComplex y p)) y₀ := by
  rw [show (fun y : ℂ ↦ aeval t₁ (polyEvalYComplex y p)) = fun y : ℂ ↦ ∑ i ∈ p.support,
      RatFunc.eval (algebraMap AlgC ℂ) y (p.coeff i) * t₁ ^ i by
    ext y; simp [polyEvalYComplex_def, map_sum]]
  exact continuousAt_fun_sum p.support fun i _ ↦
    ((hasDerivAt_polynomial_aeval (p.coeff i).num y₀).continuousAt.div
      (hasDerivAt_polynomial_aeval (p.coeff i).denom y₀).continuousAt
      (by simpa [aeval_def] using hp i)).mul continuousAt_const

/-- Continuity of `y ↦ ratFuncEvalXY R t₁ y` when `y₀` avoids coefficient poles and `t₁` is not a
root of `polyEvalYComplex y₀ R.denom`. -/
theorem continuousAt_ratFuncEvalXY_of_denom_ne_zero (R : AlgC⟮X⟯⟮X⟯) {t₁ y₀ : ℂ}
    (hy₀ : y₀ ∉ ratFuncCoeffPoles R) (ht₁ : aeval t₁ (polyEvalYComplex y₀ R.denom) ≠ 0) :
    ContinuousAt (fun y : ℂ ↦ ratFuncEvalXY R t₁ y) y₀ := by
  have hy_sub := not_mem_ratFuncCoeffPoles_iff.mp hy₀
  have hden := continuousAt_aeval_polyEvalYComplex R.denom (t₁ := t₁) hy_sub.2
  refine ((continuousAt_aeval_polyEvalYComplex R.num (t₁ := t₁) hy_sub.1).div hden
    ht₁).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_iff.mpr (finite_ratFuncCoeffPoles R).isClosed).mem_nhds hy₀,
    hden.eventually_ne ht₁] with y hy_c hy_d
  have hy' := not_mem_ratFuncCoeffPoles_iff.mp hy_c
  rw [ratFuncEvalXY_def, ← RatFunc.num_div_denom R, ratFuncEvalYComplex_eq_div hy'.1 hy'.2
      (fun h0 ↦ hy_d (by simp [h0])) (by simpa [RatFunc.num_div_denom] using hy_c),
    (ratFunc_eval_div_poly (RingHom.id ℂ) t₁ _ _ (by simpa [aeval_def] using hy_d)).2]
  simp [aeval_def]

/-- Transfer of `(X - 1) ^ d` denominator divisibility from `R.denom` to
`polyEvalYComplex y R.denom` away from coefficient poles of `R`. -/
theorem polyEvalYComplex_denom_dvd_of_ratFunc_denom_dvd {R : AlgC⟮X⟯⟮X⟯} {d : ℕ}
    (hdvd : R.denom ∣ (Polynomial.X - 1) ^ d) {y : ℂ} (hy : y ∉ ratFuncCoeffPoles R) :
    polyEvalYComplex y R.denom ∣ (Polynomial.X - 1) ^ d := by
  let sub := (ratFuncAvoidSubring y).subtype
  obtain ⟨pd, hpd1, hpd2⟩ := polyEvalYComplex_eq_map (not_mem_ratFuncCoeffPoles_iff.mp hy).2
  have hpd_monic : pd.Monic := (ratFuncAvoidSubring y).subtype_injective (by
    have hdeg := hpd1 ▸ (Polynomial.natDegree_map_eq_of_injective
      (ratFuncAvoidSubring y).subtype_injective _).symm
    change sub (pd.coeff pd.natDegree) = 1
    rw [← coeff_map sub, hpd1, hdeg, ← Polynomial.leadingCoeff,
      (RatFunc.monic_denom R).leadingCoeff])
  have hrem : (Polynomial.X - 1 : (ratFuncAvoidSubring y)[X]) ^ d %ₘ pd = 0 :=
    Polynomial.map_injective _ (ratFuncAvoidSubring y).subtype_injective <| by
      rw [Polynomial.map_modByMonic _ hpd_monic, Polynomial.map_pow, Polynomial.map_sub, map_X,
        Polynomial.map_one, hpd1, Polynomial.map_zero]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (RatFunc.monic_denom R)).mpr hdvd
  rw [hpd2]; simpa using Polynomial.map_dvd (evalAtYHom y)
    ((Polynomial.modByMonic_eq_zero_iff_dvd hpd_monic).mp hrem)

/-- Nonvanishing of specialized denominators at `t ≠ 1` when `R.denom ∣ (X - 1) ^ d`. -/
theorem aeval_polyEvalYComplex_denom_ne_zero {R : AlgC⟮X⟯⟮X⟯} {d : ℕ}
    (hdvd : R.denom ∣ (Polynomial.X - 1) ^ d) {y t : ℂ} (hy : y ∉ ratFuncCoeffPoles R)
    (ht : t ≠ 1) : aeval t (polyEvalYComplex y R.denom) ≠ 0 ∧
      aeval t (ratFuncEvalYComplex R y).denom ≠ 0 := by
  have hd1 := polyEvalYComplex_denom_dvd_of_ratFunc_denom_dvd hdvd hy
  have hpow : aeval t ((Polynomial.X - 1 : ℂ[X]) ^ d) ≠ 0 := by
    rw [map_pow, map_sub, aeval_X, map_one]; exact pow_ne_zero d (sub_ne_zero.mpr ht)
  exact ⟨aeval_ne_zero_of_dvd hd1 hpow, aeval_ne_zero_of_dvd
    ((denom_dvd_of_div (polyEvalYComplex_denom_monic R y).ne_zero
      (rfl : ratFuncEvalYComplex R y = _)).trans hd1) hpow⟩

/-- Specialization of the rational-function differential relation
`C X * R₁ + X * RatFunc.deriv R₁ = (1 - X) * R₀` at `(t, y)` away from poles. -/
theorem ratFuncEvalYComplex_ode_eval {R₁ R₀ : AlgC⟮X⟯⟮X⟯}
    (hode : RatFunc.C (RatFunc.X : AlgC⟮X⟯) * R₁ + RatFunc.X * RatFunc.deriv R₁ =
      (1 - RatFunc.X) * R₀)
    {y t : ℂ} (hy₁ : y ∉ ratFuncCoeffPoles R₁) (hy₀ : y ∉ ratFuncCoeffPoles R₀)
    (hp₁ : (polyEvalYComplex y R₁.denom).eval t ≠ 0)
    (hp₀ : (polyEvalYComplex y R₀.denom).eval t ≠ 0) :
    y * RatFunc.eval (RingHom.id ℂ) t (ratFuncEvalYComplex R₁ y) +
      t * RatFunc.eval (RingHom.id ℂ) t (RatFunc.deriv (ratFuncEvalYComplex R₁ y)) =
        (1 - t) * RatFunc.eval (RingHom.id ℂ) t (ratFuncEvalYComplex R₀ y) := by
  let sub := (ratFuncAvoidSubring y).subtype; let aM := algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯
  obtain ⟨pn₁, hpn₁1, hpn₁2⟩ := polyEvalYComplex_eq_map (not_mem_ratFuncCoeffPoles_iff.mp hy₁).1
  obtain ⟨pd₁, hpd₁1, hpd₁2⟩ := polyEvalYComplex_eq_map (not_mem_ratFuncCoeffPoles_iff.mp hy₁).2
  obtain ⟨pn₀, hpn₀1, hpn₀2⟩ := polyEvalYComplex_eq_map (not_mem_ratFuncCoeffPoles_iff.mp hy₀).1
  obtain ⟨pd₀, hpd₀1, hpd₀2⟩ := polyEvalYComplex_eq_map (not_mem_ratFuncCoeffPoles_iff.mp hy₀).2
  let Y_sub : ratFuncAvoidSubring y := ⟨RatFunc.X, by simp [RatFunc.denom_X]⟩
  have hpoly_sub : (Polynomial.C Y_sub * pn₁ * pd₁ + Polynomial.X *
      (pd₁ * pn₁.derivative - pn₁ * pd₁.derivative)) * pd₀ =
      (1 - Polynomial.X) * pn₀ * pd₁ ^ 2 := Polynomial.map_injective _
    (ratFuncAvoidSubring y).subtype_injective (RatFunc.algebraMap_injective AlgC⟮X⟯ (by
      have h2 := congrArg (· * (aM (pd₁.map sub) ^ 2 * aM (pd₀.map sub))) hode
      rw [show R₁ = aM (pn₁.map sub) / aM (pd₁.map sub) by
          rw [hpn₁1, hpd₁1, RatFunc.num_div_denom],
        show R₀ = aM (pn₀.map sub) / aM (pd₀.map sub) by rw [hpn₀1, hpd₀1, RatFunc.num_div_denom],
        RatFunc.deriv_div _ _, map_pow] at h2
      dsimp only [aM, sub] at h2
      field_simp [hpd₁1 ▸ RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R₁),
        hpd₀1 ▸ RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R₀)] at h2
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        map_C, map_X, Polynomial.map_one, ← derivative_map, map_mul, map_add, map_sub, map_pow,
        map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        show (ratFuncAvoidSubring y).subtype Y_sub = RatFunc.X from rfl] at h2 ⊢
      linear_combination h2))
  have hpoly_C := congrArg (Polynomial.eval t ∘ Polynomial.map (evalAtYHom y)) hpoly_sub
  simp only [Function.comp_apply, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_pow, map_C, map_X, Polynomial.map_one, show evalAtYHom y Y_sub = y by
    simp [Y_sub, RatFunc.eval_X], ← derivative_map, ← hpn₁2, ← hpd₁2, ← hpn₀2, ← hpd₀2,
    eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one] at hpoly_C
  have hev (p q : ℂ[X]) (hq : q.eval t ≠ 0) :=
    (ratFunc_eval_div_poly (RingHom.id ℂ) t p q (by simpa [eval₂_id] using hq)).2
  rw [ratFuncEvalYComplex_def, ratFuncEvalYComplex_def, RatFunc.deriv_div _ _, hev _ _ hp₁,
    hev _ _ hp₀, hev _ _ (by rw [eval_pow]; exact pow_ne_zero 2 hp₁)]
  simp only [eval₂_id, eval_sub, eval_mul, eval_pow]; field_simp [hp₁, hp₀]
  linear_combination hpoly_C

end
end
end Papers.arxiv_2104_12196
