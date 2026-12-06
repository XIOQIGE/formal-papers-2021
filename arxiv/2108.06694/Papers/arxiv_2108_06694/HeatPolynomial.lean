module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Backward Heat Polynomials and Space-Time Hermite Decomposition

This module develops the polynomial and differential-equation theory of backward heat polynomials
`∂_t P + (1 / 2) ∂_{xx} P = 0` for the formalization of M. Mania and R. Tevzadze,
*Martingale Transformations of Brownian Motion with Application to Functional Equations*
(`arXiv:2108.06694v1`):

1. **Bivariate backward heat polynomials** (`Papers.arxiv_2108_06694.IsHeatPolynomial`,
   `Papers.arxiv_2108_06694.IsHeatPolynomialOfDegreeLE`,
   `Papers.arxiv_2108_06694.IsHeatPolynomialOfExactDegree`): genuine bivariate polynomial
   definitions via
   `MvPolynomial (Fin 2) ℝ` solving `∂_t P + (1 / 2) ∂_{xx} P = 0`, together with unfolding APIs,
   degree monotonicity, and vector-space closure laws.
2. **Rodrigues formula, exponential generating function, and Hermite basis decomposition**:
   the Gaussian Rodrigues formula (`Papers.arxiv_2108_06694.scaledHermite_eq_rodrigues_of_pos`),
   exponential generating series (`Papers.arxiv_2108_06694.hasSum_scaledHermite_div_factorial`),
   exact-degree heat-polynomial membership and linear independence of `scaledHermite`,
   backward-heat vanishing-derivative characterization on `(0, ∞) × ℝ`
   (`Papers.arxiv_2108_06694.eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero`),
   basis decomposition
   (`Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite`),
   degree-`2` classification (`Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_two_iff`),
   exact-degree-`2` counterexample
   (`Papers.arxiv_2108_06694.not_exists_isHeatPolynomialOfExactDegree_two_eq_id`),
   and the degree-`3` explicit expansion
   (`Papers.arxiv_2108_06694.heatPolynomial_degree_three_example`).

## Main declarations

* `Papers.arxiv_2108_06694.IsHeatPolynomial`,
  `Papers.arxiv_2108_06694.IsHeatPolynomialOfDegreeLE`,
  `Papers.arxiv_2108_06694.IsHeatPolynomialOfExactDegree`.
* `Papers.arxiv_2108_06694.scaledHermite_eq_rodrigues_of_pos`,
  `Papers.arxiv_2108_06694.hasSum_scaledHermite_div_factorial`,
  `Papers.arxiv_2108_06694.tsum_scaledHermite_div_factorial`.
* `Papers.arxiv_2108_06694.isHeatPolynomialOfExactDegree_scaledHermite`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_scaledHermite`,
  `Papers.arxiv_2108_06694.isHeatPolynomial_scaledHermite`,
  `Papers.arxiv_2108_06694.linearIndependent_scaledHermite`.
* `Papers.arxiv_2108_06694.eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero`,
  `exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_iteratedDeriv_eq_zero`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_two_iff`,
  `Papers.arxiv_2108_06694.not_exists_isHeatPolynomialOfExactDegree_two_eq_id`,
  `Papers.arxiv_2108_06694.heatPolynomial_degree_three_example`.

## Source correspondence

* Section 4 (Theorem 5, Eq. (45); Corollary 2, Eq. (47); Remark 4):
  `Papers.arxiv_2108_06694.IsHeatPolynomial`,
  `Papers.arxiv_2108_06694.IsHeatPolynomialOfDegreeLE`,
  `Papers.arxiv_2108_06694.IsHeatPolynomialOfExactDegree`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_two_iff`,
  `Papers.arxiv_2108_06694.not_exists_isHeatPolynomialOfExactDegree_two_eq_id`,
  `Papers.arxiv_2108_06694.eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero`.
* Appendix (`H_k(t, x)` Rodrigues formula, generating function, heat-polynomial basis, and `n = 3`
  example):
  `Papers.arxiv_2108_06694.scaledHermite_eq_rodrigues_of_pos`,
  `Papers.arxiv_2108_06694.hasSum_scaledHermite_div_factorial`,
  `Papers.arxiv_2108_06694.linearIndependent_scaledHermite`,
  `Papers.arxiv_2108_06694.isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite`,
  `Papers.arxiv_2108_06694.heatPolynomial_degree_three_example`.

## Formalization notes

* In Section 4 (Theorem 5, Eq. (45)), "heat polynomial `P` of degree `n`" means degree at most `n`
  (`IsHeatPolynomialOfDegreeLE n P`), matching Remark 4 and the Appendix expansion
  $\sum_{k=0}^n C_k H_k(t, x)$: for example, `f(t, x) = x` satisfies the quadratic-variation bound
  for every `n ≥ 1` (in particular `n = 2`), whereas no heat polynomial `P` of exact total degree
  `2` satisfies `x = P(t, x) + c(t)`
  (`Papers.arxiv_2108_06694.not_exists_isHeatPolynomialOfExactDegree_two_eq_id`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2108_06694


/-! ### 1. Bivariate backward heat polynomials -/

section HeatPolynomialDefs

/-- `IsHeatPolynomial P` states that `P : ℝ → ℝ → ℝ` is represented globally by a bivariate real
polynomial `p : MvPolynomial (Fin 2) ℝ` (`P t x = p(t, x)`) and satisfies the backward heat
equation `∂_t P(t, x) + (1 / 2) ∂_{xx} P(t, x) = 0` on `ℝ × ℝ`. -/
def IsHeatPolynomial (P : ℝ → ℝ → ℝ) : Prop :=
  (∃ p : MvPolynomial (Fin 2) ℝ, ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
    ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0

/-- Definitional unfolding lemma for `Papers.arxiv_2108_06694.IsHeatPolynomial`. -/
theorem isHeatPolynomial_def (P : ℝ → ℝ → ℝ) :
    IsHeatPolynomial P =
      ((∃ p : MvPolynomial (Fin 2) ℝ, ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0) :=
  by unfold IsHeatPolynomial; rfl

/-- Characterization lemma for `Papers.arxiv_2108_06694.IsHeatPolynomial`. -/
theorem isHeatPolynomial_iff {P : ℝ → ℝ → ℝ} :
    IsHeatPolynomial P ↔
      (∃ p : MvPolynomial (Fin 2) ℝ, ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0 :=
  Iff.rfl

/-- `IsHeatPolynomialOfDegreeLE n P` states that `P : ℝ → ℝ → ℝ` is represented by a bivariate
polynomial `p : MvPolynomial (Fin 2) ℝ` of total degree at most `n` solving the backward heat
equation `∂_t P(t, x) + (1 / 2) ∂_{xx} P(t, x) = 0` on `ℝ × ℝ`. -/
def IsHeatPolynomialOfDegreeLE (n : ℕ) (P : ℝ → ℝ → ℝ) : Prop :=
  (∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ n ∧
    ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
    ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0

/-- Definitional unfolding lemma for `Papers.arxiv_2108_06694.IsHeatPolynomialOfDegreeLE`. -/
theorem isHeatPolynomialOfDegreeLE_def (n : ℕ) (P : ℝ → ℝ → ℝ) :
    IsHeatPolynomialOfDegreeLE n P =
      ((∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ n ∧
        ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0) :=
  by unfold IsHeatPolynomialOfDegreeLE; rfl

/-- Characterization lemma for `Papers.arxiv_2108_06694.IsHeatPolynomialOfDegreeLE`. -/
theorem isHeatPolynomialOfDegreeLE_iff {n : ℕ} {P : ℝ → ℝ → ℝ} :
    IsHeatPolynomialOfDegreeLE n P ↔
      (∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ n ∧
        ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0 :=
  Iff.rfl

/-- `IsHeatPolynomialOfExactDegree n P` states that `P : ℝ → ℝ → ℝ` is represented by a nonzero
bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` of exact total degree `n` solving the backward
heat equation `∂_t P(t, x) + (1 / 2) ∂_{xx} P(t, x) = 0` on `ℝ × ℝ`. -/
def IsHeatPolynomialOfExactDegree (n : ℕ) (P : ℝ → ℝ → ℝ) : Prop :=
  (∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree = n ∧
    ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
    ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0

/-- Definitional unfolding lemma for `Papers.arxiv_2108_06694.IsHeatPolynomialOfExactDegree`. -/
theorem isHeatPolynomialOfExactDegree_def (n : ℕ) (P : ℝ → ℝ → ℝ) :
    IsHeatPolynomialOfExactDegree n P =
      ((∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree = n ∧
        ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0) :=
  by unfold IsHeatPolynomialOfExactDegree; rfl

/-- Characterization lemma for `Papers.arxiv_2108_06694.IsHeatPolynomialOfExactDegree`. -/
theorem isHeatPolynomialOfExactDegree_iff {n : ℕ} {P : ℝ → ℝ → ℝ} :
    IsHeatPolynomialOfExactDegree n P ↔
      (∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree = n ∧
        ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) ∧
        ∀ t x : ℝ, deriv (fun s ↦ P s x) t + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y)) x = 0 :=
  Iff.rfl

/-- Every backward heat polynomial of degree at most `n` is a backward heat polynomial. -/
theorem IsHeatPolynomialOfDegreeLE.isHeatPolynomial {n : ℕ} {P : ℝ → ℝ → ℝ}
    (h : IsHeatPolynomialOfDegreeLE n P) : IsHeatPolynomial P :=
  ⟨⟨h.1.choose, h.1.choose_spec.2⟩, h.2⟩

/-- Every backward heat polynomial of exact degree `n` has degree at most `n`. -/
theorem IsHeatPolynomialOfExactDegree.isHeatPolynomialOfDegreeLE {n : ℕ} {P : ℝ → ℝ → ℝ}
    (h : IsHeatPolynomialOfExactDegree n P) : IsHeatPolynomialOfDegreeLE n P :=
  ⟨⟨h.1.choose, h.1.choose_spec.2.1.le, h.1.choose_spec.2.2⟩, h.2⟩

/-- Every backward heat polynomial of exact degree `n` is a backward heat polynomial. -/
theorem IsHeatPolynomialOfExactDegree.isHeatPolynomial {n : ℕ} {P : ℝ → ℝ → ℝ}
    (h : IsHeatPolynomialOfExactDegree n P) : IsHeatPolynomial P :=
  h.isHeatPolynomialOfDegreeLE.isHeatPolynomial

/-- A function is a backward heat polynomial if and only if it is a backward heat polynomial of
degree at most `n` for some `n : ℕ`. -/
theorem isHeatPolynomial_iff_exists_isHeatPolynomialOfDegreeLE {P : ℝ → ℝ → ℝ} :
    IsHeatPolynomial P ↔ ∃ n : ℕ, IsHeatPolynomialOfDegreeLE n P :=
  ⟨fun ⟨⟨p, hp⟩, hpde⟩ ↦ ⟨p.totalDegree, ⟨p, le_rfl, hp⟩, hpde⟩, fun ⟨_, hn⟩ ↦ hn.isHeatPolynomial⟩

/-- Monotonicity of `IsHeatPolynomialOfDegreeLE` in the degree bound. -/
theorem IsHeatPolynomialOfDegreeLE.mono {m n : ℕ} {P : ℝ → ℝ → ℝ} (hmn : m ≤ n)
    (h : IsHeatPolynomialOfDegreeLE m P) : IsHeatPolynomialOfDegreeLE n P :=
  ⟨⟨h.1.choose, h.1.choose_spec.1.trans hmn, h.1.choose_spec.2⟩, h.2⟩

private lemma eval_fin2_eq_sum (p : MvPolynomial (Fin 2) ℝ) (t x : ℝ) :
    MvPolynomial.eval ![t, x] p = ∑ d ∈ p.support, p.coeff d * (t ^ d 0 * x ^ d 1) := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (p.coeff d * ·) ?_
  change (d.prod fun i e ↦ ![t, x] i ^ e) = t ^ d 0 * x ^ d 1
  rw [d.prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp

private lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] p) := by
  rw [show (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] p) =
      fun z : ℝ × ℝ ↦ ∑ d ∈ p.support, p.coeff d * (z.1 ^ d 0 * z.2 ^ d 1) from
    funext fun z ↦ eval_fin2_eq_sum p z.1 z.2]
  exact ContDiff.sum fun d _ ↦ by fun_prop

private lemma contDiff_of_exists_mvPolynomial {P : ℝ → ℝ → ℝ}
    (h : ∃ p : MvPolynomial (Fin 2) ℝ, ∀ t x : ℝ, P t x = MvPolynomial.eval ![t, x] p) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ P z.1 z.2) := by
  obtain ⟨p, hp⟩ := h
  rw [show (fun z : ℝ × ℝ ↦ P z.1 z.2) = fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] p from
    funext fun z ↦ hp z.1 z.2]
  exact contDiff_mvPolynomial_eval p

private lemma differentiable_left_of_contDiff {P : ℝ → ℝ → ℝ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ P z.1 z.2)) (x : ℝ) :
    Differentiable ℝ (fun s ↦ P s x) :=
  (hP.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)

private lemma contDiff_right_of_contDiff {P : ℝ → ℝ → ℝ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ P z.1 z.2)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (P t) := hP.comp (contDiff_const.prodMk contDiff_id)

/-- The zero function is a backward heat polynomial of degree at most `n` for every `n : ℕ`. -/
theorem isHeatPolynomialOfDegreeLE_zero (n : ℕ) : IsHeatPolynomialOfDegreeLE n 0 :=
  ⟨⟨0, by simp, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

/-- The zero function is a backward heat polynomial. -/
theorem isHeatPolynomial_zero : IsHeatPolynomial 0 :=
  (isHeatPolynomialOfDegreeLE_zero 0).isHeatPolynomial

/-- Closure of `IsHeatPolynomialOfDegreeLE n` under pointwise addition. -/
theorem IsHeatPolynomialOfDegreeLE.add {n : ℕ} {P Q : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomialOfDegreeLE n P) (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    IsHeatPolynomialOfDegreeLE n (fun t x ↦ P t x + Q t x) := by
  rcases hP with ⟨⟨p, hp_deg, hp⟩, hp_pde⟩; rcases hQ with ⟨⟨q, hq_deg, hq⟩, hq_pde⟩
  have hPc := contDiff_of_exists_mvPolynomial ⟨p, hp⟩
  have hQc := contDiff_of_exists_mvPolynomial ⟨q, hq⟩
  refine ⟨⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp_deg hq_deg),
    fun t x ↦ by simp [hp t x, hq t x]⟩, fun t x ↦ ?_⟩
  have hPx := contDiff_right_of_contDiff hPc t
  have hQx := contDiff_right_of_contDiff hQc t
  have hd_t : deriv (fun s ↦ P s x + Q s x) t = deriv (fun s ↦ P s x) t + deriv (fun s ↦ Q s x) t :=
    deriv_add (differentiable_left_of_contDiff hPc x t) (differentiable_left_of_contDiff hQc x t)
  have hd_x : deriv (fun y ↦ P t y + Q t y) = fun y ↦ deriv (P t) y + deriv (Q t) y :=
    funext fun y ↦ deriv_add (hPx.differentiable (by simp) y) (hQx.differentiable (by simp) y)
  have hd_xx : deriv (deriv (fun y ↦ P t y + Q t y)) x =
      deriv (deriv (P t)) x + deriv (deriv (Q t)) x := by
    rw [hd_x]
    exact deriv_add ((contDiff_infty_iff_deriv.mp hPx).2.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hQx).2.differentiable (by simp) x)
  dsimp only; rw [hd_t, hd_xx]
  linarith [hp_pde t x, hq_pde t x]

/-- Closure of `IsHeatPolynomialOfDegreeLE n` under scalar multiplication. -/
theorem IsHeatPolynomialOfDegreeLE.const_mul (c : ℝ) {n : ℕ} {P : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomialOfDegreeLE n P) :
    IsHeatPolynomialOfDegreeLE n (fun t x ↦ c * P t x) := by
  rcases hP with ⟨⟨p, hp_deg, hp⟩, hp_pde⟩
  refine ⟨⟨MvPolynomial.C c * p, (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa [MvPolynomial.totalDegree_C] using hp_deg),
    fun t x ↦ by simp [hp t x]⟩, fun t x ↦ ?_⟩
  have hd_x : deriv (fun y ↦ c * P t y) = fun y ↦ c * deriv (P t) y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [deriv_const_mul_field c, hd_x, deriv_const_mul_field c]
  linear_combination c * hp_pde t x

/-- Closure of `IsHeatPolynomialOfDegreeLE n` under pointwise negation. -/
theorem IsHeatPolynomialOfDegreeLE.neg {n : ℕ} {P : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomialOfDegreeLE n P) :
    IsHeatPolynomialOfDegreeLE n (fun t x ↦ -P t x) := by simpa using hP.const_mul (-1)

/-- Closure of `IsHeatPolynomialOfDegreeLE n` under pointwise subtraction. -/
theorem IsHeatPolynomialOfDegreeLE.sub {n : ℕ} {P Q : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomialOfDegreeLE n P) (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    IsHeatPolynomialOfDegreeLE n (fun t x ↦ P t x - Q t x) := by
  simpa [sub_eq_add_neg] using hP.add hQ.neg

/-- Closure of `IsHeatPolynomialOfDegreeLE n` under finite sums. -/
theorem isHeatPolynomialOfDegreeLE_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    {F : ι → ℝ → ℝ → ℝ} (hF : ∀ i ∈ s, IsHeatPolynomialOfDegreeLE n (F i)) :
    IsHeatPolynomialOfDegreeLE n (fun t x ↦ ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [isHeatPolynomialOfDegreeLE_iff] using isHeatPolynomialOfDegreeLE_zero n
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsHeatPolynomial` under pointwise addition. -/
theorem IsHeatPolynomial.add {P Q : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomial P) (hQ : IsHeatPolynomial Q) :
    IsHeatPolynomial (fun t x ↦ P t x + Q t x) := by
  obtain ⟨m, hm⟩ := isHeatPolynomial_iff_exists_isHeatPolynomialOfDegreeLE.mp hP
  obtain ⟨n, hn⟩ := isHeatPolynomial_iff_exists_isHeatPolynomialOfDegreeLE.mp hQ
  exact ((hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))).isHeatPolynomial

/-- Closure of `IsHeatPolynomial` under scalar multiplication. -/
theorem IsHeatPolynomial.const_mul (c : ℝ) {P : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomial P) : IsHeatPolynomial (fun t x ↦ c * P t x) :=
  let ⟨_, hn⟩ := isHeatPolynomial_iff_exists_isHeatPolynomialOfDegreeLE.mp hP
  (hn.const_mul c).isHeatPolynomial

/-- Closure of `IsHeatPolynomial` under pointwise negation. -/
theorem IsHeatPolynomial.neg {P : ℝ → ℝ → ℝ} (hP : IsHeatPolynomial P) :
    IsHeatPolynomial (fun t x ↦ -P t x) := by simpa using hP.const_mul (-1)

/-- Closure of `IsHeatPolynomial` under pointwise subtraction. -/
theorem IsHeatPolynomial.sub {P Q : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomial P) (hQ : IsHeatPolynomial Q) :
    IsHeatPolynomial (fun t x ↦ P t x - Q t x) := by simpa [sub_eq_add_neg] using hP.add hQ.neg

end HeatPolynomialDefs

/-! ### 2. Rodrigues formula, generating series, Hermite basis, and Liouville ODE reduction -/

section HermiteAndBasis

/-- **Rodrigues formula for space-time scaled Hermite polynomials**: for `k : ℕ`, `t > 0`, and
`x : ℝ`,
$\mathcal{H}_k(t, x) = (-t)^k \exp(x^2 / (2t)) \, \partial_x^k [\exp(-y^2 / (2t))]_{y = x}$. -/
theorem scaledHermite_eq_rodrigues_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    scaledHermite k t x =
      (-t) ^ k * Real.exp (x ^ 2 / (2 * t)) *
        iteratedDeriv k (fun y ↦ Real.exp (-y ^ 2 / (2 * t))) x := by
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht
  have hsqrt_ne : √t ≠ 0 := hsqrt_pos.ne'
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2))
  have hg_smooth : ContDiff ℝ k g := by dsimp [g]; fun_prop
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t))) = fun y ↦ g ((√t)⁻¹ * y) := by
    ext y
    dsimp [g]
    congr 1
    rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]
    ring
  rw [hfun, iteratedDeriv_comp_const_mul hg_smooth ((√t)⁻¹), iteratedDeriv_eq_iterate]
  dsimp [g]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian k ((√t)⁻¹ * x),
    scaledHermite_of_pos k ht x]
  have harg : -(((√t)⁻¹ * x) ^ 2 / 2) = -(x ^ 2 / (2 * t)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]; ring
  have hxdiv : (√t)⁻¹ * x = x / √t := by ring
  rw [harg, hxdiv]
  have hexp_cancel : Real.exp (x ^ 2 / (2 * t)) * Real.exp (-(x ^ 2 / (2 * t))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow : (-t) ^ k * (√t)⁻¹ ^ k * (-1 : ℝ) ^ k = t ^ ((k : ℝ) / 2) := by
    have hsign : (-t) ^ k * (-1 : ℝ) ^ k = t ^ k := by
      rw [← mul_pow]; ring_nf
    have h1 : (-t) ^ k * (√t)⁻¹ ^ k * (-1 : ℝ) ^ k = (t * (√t)⁻¹) ^ k := by
      calc (-t) ^ k * (√t)⁻¹ ^ k * (-1 : ℝ) ^ k
          = ((-t) ^ k * (-1 : ℝ) ^ k) * (√t)⁻¹ ^ k := by ring
        _ = t ^ k * (√t)⁻¹ ^ k := by rw [hsign]
        _ = (t * (√t)⁻¹) ^ k := (mul_pow _ _ _).symm
    have h2 : t * (√t)⁻¹ = √t := by
      nth_rw 1 [← Real.mul_self_sqrt ht.le]
      field_simp [hsqrt_ne]
    rw [h1, h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    ring_nf
  calc t ^ ((k : ℝ) / 2) * aeval (x / √t) (hermite k)
      = (t ^ ((k : ℝ) / 2) * aeval (x / √t) (hermite k)) * 1 := (mul_one _).symm
    _ = ((-t) ^ k * (√t)⁻¹ ^ k * (-1 : ℝ) ^ k) * aeval (x / √t) (hermite k) *
          (Real.exp (x ^ 2 / (2 * t)) * Real.exp (-(x ^ 2 / (2 * t)))) := by
        rw [hpow, hexp_cancel]
    _ = (-t) ^ k * Real.exp (x ^ 2 / (2 * t)) *
          ((√t)⁻¹ ^ k * ((-1 : ℝ) ^ k * aeval (x / √t) (hermite k) *
            Real.exp (-(x ^ 2 / (2 * t))))) := by ring

/-- **Exponential generating function of space-time scaled Hermite polynomials**: for all
`t, x, σ : ℝ`, the power series $\sum_{k=0}^\infty \sigma^k \frac{\mathcal{H}_k(t, x)}{k!}$
converges to $\exp(\sigma x - \frac{\sigma^2}{2} t)$. -/
theorem hasSum_scaledHermite_div_factorial (t x σ : ℝ) :
    HasSum (fun k : ℕ ↦ σ ^ k * (scaledHermite k t x / (k ! : ℝ)))
      (Real.exp (σ * x - σ ^ 2 / 2 * t)) := by
  convert hasSum_scaledHermite t x σ using 1
  · ext k; ring
  · congr 1; ring

/-- `tsum` form of the exponential generating function for `scaledHermite`:
$\sum_{k=0}^\infty \sigma^k \frac{\mathcal{H}_k(t, x)}{k!} =
\exp(\sigma x - \frac{\sigma^2}{2} t)$. -/
theorem tsum_scaledHermite_div_factorial (t x σ : ℝ) :
    (∑' k : ℕ, σ ^ k * (scaledHermite k t x / (k ! : ℝ))) =
      Real.exp (σ * x - σ ^ 2 / 2 * t) :=
  (hasSum_scaledHermite_div_factorial t x σ).tsum_eq

private noncomputable def scaledHermiteMvPoly (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    MvPolynomial.C ((Polynomial.hermite k).coeff j : ℝ) *
      MvPolynomial.X 0 ^ ((k - j) / 2) * MvPolynomial.X 1 ^ j

private lemma eval_scaledHermiteMvPoly (k : ℕ) (t x : ℝ) :
    MvPolynomial.eval ![t, x] (scaledHermiteMvPoly k) = scaledHermite k t x := by
  simp [scaledHermiteMvPoly, scaledHermite_def]

private lemma scaledHermiteMvPoly_ne_zero (k : ℕ) : scaledHermiteMvPoly k ≠ 0 := by
  intro h0
  have h1 := eval_scaledHermiteMvPoly k 0 1
  rw [h0, map_zero, scaledHermite_zero_left, one_pow] at h1
  exact zero_ne_one h1

private lemma totalDegree_monomial_term_le (c : ℝ) (a b : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
      MvPolynomial.X (1 : Fin 2) ^ b).totalDegree ≤ a + b := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine Nat.add_le_add ?_ (by simp [MvPolynomial.totalDegree_X_pow])
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]

private lemma totalDegree_scaledHermiteMvPoly (k : ℕ) :
    (scaledHermiteMvPoly k).totalDegree = k := by
  rcases k with _ | m
  · simp [scaledHermiteMvPoly]
  · rw [scaledHermiteMvPoly, Finset.sum_range_succ]
    have htop_eq : MvPolynomial.C ((Polynomial.hermite (m + 1)).coeff (m + 1) : ℝ) *
        MvPolynomial.X (0 : Fin 2) ^ ((m + 1 - (m + 1)) / 2) *
        MvPolynomial.X (1 : Fin 2) ^ (m + 1) =
        MvPolynomial.X (1 : Fin 2) ^ (m + 1) := by
      have hc : (Polynomial.hermite (m + 1)).coeff (m + 1) = 1 :=
        Polynomial.coeff_hermite_self (m + 1)
      rw [hc, Int.cast_one, map_one, one_mul, Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
    rw [htop_eq]
    have hlow : (∑ j ∈ Finset.range (m + 1),
        MvPolynomial.C ((Polynomial.hermite (m + 1)).coeff j : ℝ) *
          MvPolynomial.X (0 : Fin 2) ^ ((m + 1 - j) / 2) *
          MvPolynomial.X (1 : Fin 2) ^ j).totalDegree <
        (MvPolynomial.X (1 : Fin 2) ^ (m + 1) : MvPolynomial (Fin 2) ℝ).totalDegree := by
      rw [MvPolynomial.totalDegree_X_pow]
      refine Nat.lt_succ_of_le (MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      exact (totalDegree_monomial_term_le _ _ _).trans (by omega)
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlow,
      MvPolynomial.totalDegree_X_pow]

/-- The `n`-th space-time scaled Hermite polynomial `scaledHermite n` is a backward heat polynomial
of exact total degree `n`. -/
theorem isHeatPolynomialOfExactDegree_scaledHermite (n : ℕ) :
    IsHeatPolynomialOfExactDegree n (scaledHermite n) :=
  ⟨⟨scaledHermiteMvPoly n, scaledHermiteMvPoly_ne_zero n, totalDegree_scaledHermiteMvPoly n,
    fun t x ↦ (eval_scaledHermiteMvPoly n t x).symm⟩,
    deriv_scaledHermite_add_half_deriv_deriv_eq_zero n⟩

/-- Whenever `k ≤ n`, `scaledHermite k` is a backward heat polynomial of degree at most `n`. -/
theorem isHeatPolynomialOfDegreeLE_scaledHermite {k n : ℕ} (hkn : k ≤ n) :
    IsHeatPolynomialOfDegreeLE n (scaledHermite k) :=
  (isHeatPolynomialOfExactDegree_scaledHermite k).isHeatPolynomialOfDegreeLE.mono hkn

/-- Every space-time scaled Hermite polynomial `scaledHermite k` is a backward heat polynomial. -/
theorem isHeatPolynomial_scaledHermite (k : ℕ) : IsHeatPolynomial (scaledHermite k) :=
  (isHeatPolynomialOfExactDegree_scaledHermite k).isHeatPolynomial

/-- **Linear independence of space-time scaled Hermite polynomials**: for every `n : ℕ`, the family
`k ↦ scaledHermite k` indexed by `Fin (n + 1)` is `ℝ`-linearly independent in `ℝ → ℝ → ℝ`. -/
theorem linearIndependent_scaledHermite (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ scaledHermite k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let r : ℝ[X] := ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hr : r = 0 := Polynomial.funext fun x ↦ by
    have hx := congrFun (congrFun hc 0) x
    simp only [r, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hx ⊢
    simpa [scaledHermite_zero_left] using hx
  have hci := congrArg (fun p : ℝ[X] ↦ p.coeff (i : ℕ)) hr
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hci
  have hci' : (∑ k : Fin (n + 1), if (i : ℕ) = (k : ℕ) then c k else 0) = 0 := by
    simpa [Polynomial.coeff_C_mul_X_pow] using hci
  have hsum_eq : (∑ k : Fin (n + 1), if (i : ℕ) = (k : ℕ) then c k else 0) = c i := by
    trans ∑ k : Fin (n + 1), if i = k then c k else 0
    · refine Finset.sum_congr rfl fun k _ ↦ by simp [Fin.ext_iff]
    · simp
  linarith [hci', hsum_eq]

private lemma const_of_periodic_of_iteratedDeriv_eq_zero (m : ℕ) :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → (∀ x : ℝ, g (x + 1) = g x) →
      iteratedDeriv (m + 1) g = 0 → ∀ x : ℝ, g x = g 0 := by
  induction m with
  | zero =>
    intro g hg _ hvan x
    rw [iteratedDeriv_one] at hvan
    exact is_const_of_deriv_eq_zero (hg.differentiable (by simp)) (congrFun hvan) x 0
  | succ k ih =>
    intro g hg hper hvan x
    have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
    have hper' (y : ℝ) : deriv g (y + 1) = deriv g y := by
      have hcomp : HasDerivAt (g ∘ fun z : ℝ ↦ z + 1) (deriv g (y + 1)) y := by
        simpa using (hg_diff (y + 1)).hasDerivAt.comp y ((hasDerivAt_id y).add_const 1)
      have heq : (g ∘ fun z : ℝ ↦ z + 1) = g := funext hper
      rw [heq] at hcomp
      exact hcomp.deriv.symm
    have hvan' : iteratedDeriv (k + 1) (deriv g) = 0 := by
      rwa [← iteratedDeriv_succ']
    have hconst' : ∀ y : ℝ, deriv g y = deriv g 0 :=
      ih (contDiff_infty_iff_deriv.mp hg).2 hper' hvan'
    obtain ⟨ξ, -, hξ⟩ := exists_deriv_eq_zero zero_lt_one hg.continuous.continuousOn
      (by simpa using (hper 0).symm)
    have hd0 : deriv g 0 = 0 := by rw [← hconst' ξ, hξ]
    exact is_const_of_deriv_eq_zero hg_diff (fun y ↦ (hconst' y).trans hd0) x 0

private lemma exists_sum_scaledHermite_shift_sub_eq (n : ℕ) :
    ∀ k : ℕ, k ≤ n → ∃ B : Fin (n + 2) → ℝ, ∀ t x : ℝ,
      scaledHermite k t x =
        ∑ j : Fin (n + 2), B j * (scaledHermite j t (x + 1) - scaledHermite j t x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    have hconv (t x : ℝ) :
        scaledHermite (k + 1) t (x + 1) - scaledHermite (k + 1) t x =
          ((k + 1 : ℕ) : ℝ) * scaledHermite k t x +
            ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * scaledHermite i t x := by
      have hadd := scaledHermite_add (k + 1) t 0 x 1
      rw [add_zero] at hadd
      rw [hadd, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, scaledHermite_zero_left,
        pow_zero, mul_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
      have hrest :
          ∑ i ∈ Finset.range k,
            ((k + 1).choose i : ℝ) * scaledHermite i t x * (1 : ℝ) ^ (k + 1 - i) =
          ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * scaledHermite i t x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_pow, mul_one]
      rw [hrest]
      ring
    choose B_ih hB_ih using fun (i : Fin k) ↦ ih i.1 i.2 (by omega)
    let idx : Fin (n + 2) := ⟨k + 1, by omega⟩
    let B : Fin (n + 2) → ℝ := fun j ↦
      ((k + 1 : ℕ) : ℝ)⁻¹ *
        ((if j = idx then 1 else 0) -
          ∑ i : Fin k, ((k + 1).choose (i : ℕ) : ℝ) * B_ih i j)
    refine ⟨B, fun t x ↦ ?_⟩
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsolve : scaledHermite k t x =
        ((k + 1 : ℕ) : ℝ)⁻¹ *
          ((scaledHermite (k + 1) t (x + 1) - scaledHermite (k + 1) t x) -
            ∑ i : Fin k, ((k + 1).choose (i : ℕ) : ℝ) * scaledHermite i t x) := by
      have hc := hconv t x
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((k + 1).choose i : ℝ) * scaledHermite i t x) k]
        at hc
      apply mul_left_cancel₀ hk_ne
      rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      linarith
    rw [hsolve]
    simp_rw [hB_ih _ t x, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hrhs :
        ∑ j : Fin (n + 2), B j * (scaledHermite j t (x + 1) - scaledHermite j t x) =
          ((k + 1 : ℕ) : ℝ)⁻¹ *
            ((scaledHermite (k + 1) t (x + 1) - scaledHermite (k + 1) t x) -
              ∑ j : Fin (n + 2),
                ∑ i : Fin k,
                  ((k + 1).choose (i : ℕ) : ℝ) * B_ih i j *
                    (scaledHermite j t (x + 1) - scaledHermite j t x)) := by
      dsimp [B]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ idx
        (fun j ↦ scaledHermite (j : ℕ) t (x + 1) - scaledHermite (j : ℕ) t x)]
      simp only [Finset.mem_univ, ↓reduceIte, idx]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hrhs.symm

private lemma iteratedDeriv_scaledHermite_right_eq_zero_of_lt {j m : ℕ} (hjm : j < m) (t : ℝ) :
    iteratedDeriv m (scaledHermite j t) = 0 := by
  induction j generalizing m with
  | zero =>
    rcases m with _ | m'
    · omega
    · rw [iteratedDeriv_succ']
      have hd : deriv (scaledHermite 0 t) = 0 := by
        have h0 : scaledHermite 0 t = fun _ ↦ 1 := funext (scaledHermite_zero t)
        ext x; rw [h0, deriv_const]; rfl
      rw [hd]
      ext x; simp
  | succ j ih =>
    rcases m with _ | m'
    · omega
    · rw [iteratedDeriv_succ']
      have hd : deriv (scaledHermite (j + 1) t) =
          fun x ↦ ((j + 1 : ℕ) : ℝ) * scaledHermite j t x :=
        funext (deriv_scaledHermite_right j t)
      rw [hd]
      ext x
      rw [iteratedDeriv_const_mul_field]
      have hz := congrFun (ih (by omega : j < m')) x
      simp [hz]

private lemma eq_const_of_backwardHeat_of_iteratedDeriv_one_eq_zero {u : ℝ → ℝ → ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_vanish : ∀ t > 0, iteratedDeriv 1 (u t) = 0)
    (h_diff_t : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (h_pde : ∀ t > 0, ∀ x : ℝ, deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0) :
    ∀ t > 0, ∀ x : ℝ, u t x = u 1 0 := by
  have hx_const (t : ℝ) (ht : 0 < t) (x : ℝ) : u t x = u t 0 := by
    have hd := h_vanish t ht
    rw [iteratedDeriv_one] at hd
    exact is_const_of_deriv_eq_zero ((h_smooth t ht).differentiable (by simp)) (congrFun hd) x 0
  have ht_deriv (t : ℝ) (ht : 0 < t) : deriv (fun s ↦ u s 0) t = 0 := by
    have hd : deriv (u t) = 0 := by simpa [iteratedDeriv_one] using h_vanish t ht
    have h0 := h_pde t ht 0
    rw [hd, deriv_zero] at h0
    simp only [Pi.zero_apply, mul_zero, add_zero] at h0
    exact h0
  let g : ℝ → ℝ := fun r ↦ u (Real.exp r) 0
  have hg_deriv (r : ℝ) : HasDerivAt g 0 r := by
    have hexp_pos : 0 < Real.exp r := Real.exp_pos r
    have hc := (h_diff_t (Real.exp r) hexp_pos 0).hasDerivAt.comp r (Real.hasDerivAt_exp r)
    rw [ht_deriv (Real.exp r) hexp_pos, zero_mul] at hc
    exact hc
  have hg_const (r : ℝ) : g r = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg_deriv z).differentiableAt)
      (fun z ↦ (hg_deriv z).deriv) r 0
  intro t ht x
  rw [hx_const t ht x, ← Real.exp_log ht]
  simpa [g] using hg_const (Real.log t)

/-- **Vanishing-derivative backward heat characterization**: if `u : ℝ → ℝ → ℝ` on `(0, ∞) × ℝ` is
smooth in `x` with `∂_x^{n+1} u(t, ·) = 0`, differentiable in `t`, and satisfies
`∂_t u(t, x) + (1 / 2) ∂_{xx} u(t, x) = 0`, then on `(0, ∞) × ℝ` it is a unique linear combination
$\sum_{k=0}^n C_k \mathcal{H}_k(t, x)$ of space-time scaled Hermite polynomials. -/
theorem eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero (n : ℕ) {u : ℝ → ℝ → ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_vanish : ∀ t > 0, iteratedDeriv (n + 1) (u t) = 0)
    (h_diff_t : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (h_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0) :
    ∃ C : Fin (n + 1) → ℝ, ∀ t > 0, ∀ x : ℝ,
      u t x = ∑ k : Fin (n + 1), C k * scaledHermite k t x := by
  induction n generalizing u with
  | zero =>
    refine ⟨fun _ ↦ u 1 0, fun t ht x ↦ ?_⟩
    simpa [scaledHermite_zero] using
      eq_const_of_backwardHeat_of_iteratedDeriv_one_eq_zero h_smooth h_vanish h_diff_t h_pde t ht x
  | succ n ih =>
    let w : ℝ → ℝ → ℝ := fun t x ↦ u t (x + 1) - u t x
    have hw_smooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (w t) :=
      ((h_smooth t ht).comp (contDiff_id.add contDiff_const)).sub (h_smooth t ht)
    have hw_vanish (t : ℝ) (ht : 0 < t) : iteratedDeriv (n + 1) (w t) = 0 := by
      ext x
      have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ u t (y + 1)) :=
        (h_smooth t ht).comp (contDiff_id.add contDiff_const)
      change iteratedDeriv (n + 1) ((fun y ↦ u t (y + 1)) - u t) x = 0
      rw [iteratedDeriv_sub (hf1.contDiffAt.of_le (by simp))
          ((h_smooth t ht).contDiffAt.of_le (by simp)),
        congrFun (iteratedDeriv_comp_add_const (n + 1) (u t) 1) x]
      have hd_zero : deriv (iteratedDeriv (n + 1) (u t)) = 0 := by
        rw [← iteratedDeriv_succ]
        exact h_vanish t ht
      have hfn_diff : Differentiable ℝ (iteratedDeriv (n + 1) (u t)) :=
        ((contDiff_iff_iteratedDeriv.mp (h_smooth t ht)).2 (n + 1) (by simp))
      have hc := is_const_of_deriv_eq_zero hfn_diff (congrFun hd_zero) (x + 1) x
      linarith
    have hw_diff_t (t : ℝ) (ht : 0 < t) (x : ℝ) : DifferentiableAt ℝ (fun s ↦ w s x) t :=
      (h_diff_t t ht (x + 1)).sub (h_diff_t t ht x)
    have hw_pde (t : ℝ) (ht : 0 < t) (x : ℝ) :
        deriv (fun s ↦ w s x) t + (1 / 2 : ℝ) * deriv (deriv (w t)) x = 0 := by
      have hdt : deriv (fun s ↦ w s x) t =
          deriv (fun s ↦ u s (x + 1)) t - deriv (fun s ↦ u s x) t :=
        deriv_sub (h_diff_t t ht (x + 1)) (h_diff_t t ht x)
      have hdx : deriv (w t) = fun y ↦ deriv (u t) (y + 1) - deriv (u t) y := by
        ext y
        have h1 : HasDerivAt (u t ∘ fun z : ℝ ↦ z + 1) (deriv (u t) (y + 1)) y := by
          simpa using (((h_smooth t ht).differentiable (by simp) (y + 1)).hasDerivAt.comp y
            ((hasDerivAt_id y).add_const 1))
        exact (h1.sub (((h_smooth t ht).differentiable (by simp) y).hasDerivAt)).deriv
      have hut' : ContDiff ℝ (⊤ : ℕ∞) (deriv (u t)) :=
        (contDiff_infty_iff_deriv.mp (h_smooth t ht)).2
      have hdxx : deriv (deriv (w t)) x =
          deriv (deriv (u t)) (x + 1) - deriv (deriv (u t)) x := by
        rw [hdx]
        have h1 : HasDerivAt (deriv (u t) ∘ fun z : ℝ ↦ z + 1)
            (deriv (deriv (u t)) (x + 1)) x := by
          simpa using ((hut'.differentiable (by simp) (x + 1)).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const 1))
        exact (h1.sub ((hut'.differentiable (by simp) x).hasDerivAt)).deriv
      rw [hdt, hdxx]
      linarith [h_pde t ht (x + 1), h_pde t ht x]
    obtain ⟨c, hc⟩ := ih hw_smooth hw_vanish hw_diff_t hw_pde
    choose B hB using fun (k : Fin (n + 1)) ↦
      exists_sum_scaledHermite_shift_sub_eq n k (Nat.lt_succ_iff.mp k.2)
    let D : Fin (n + 2) → ℝ := fun j ↦ ∑ k : Fin (n + 1), c k * B k j
    let S : ℝ → ℝ → ℝ := fun t x ↦ ∑ j : Fin (n + 2), D j * scaledHermite j t x
    have hS_poly : IsHeatPolynomialOfDegreeLE (n + 1) S :=
      isHeatPolynomialOfDegreeLE_sum Finset.univ (n + 1) fun j _ ↦
        (isHeatPolynomialOfDegreeLE_scaledHermite (Nat.lt_succ_iff.mp j.2)).const_mul (D j)
    have hS_contDiff := contDiff_of_exists_mvPolynomial
      ⟨hS_poly.1.choose, hS_poly.1.choose_spec.2⟩
    let u₀ : ℝ → ℝ → ℝ := fun t x ↦ u t x - S t x
    have hu₀_smooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (u₀ t) :=
      (h_smooth t ht).sub (contDiff_right_of_contDiff hS_contDiff t)
    have hS_vanish (t : ℝ) : iteratedDeriv (n + 2) (S t) = 0 := by
      ext x
      have hterm (j : Fin (n + 2)) :
          ContDiffAt ℝ (n + 2) (fun y ↦ D j * scaledHermite j t y) x :=
        (contDiff_const.mul
          (contDiff_right_of_contDiff (contDiff_scaledHermite j) t)).contDiffAt.of_le (by simp)
      change iteratedDeriv (n + 2) (fun y ↦ ∑ j : Fin (n + 2), D j * scaledHermite j t y) x = 0
      rw [iteratedDeriv_fun_sum (fun j _ ↦ hterm j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_scaledHermite_right_eq_zero_of_lt j.2 t) x, Pi.zero_apply, mul_zero]
    have hu₀_vanish (t : ℝ) (ht : 0 < t) : iteratedDeriv (n + 2) (u₀ t) = 0 := by
      ext x
      change iteratedDeriv (n + 2) (u t - S t) x = 0
      rw [iteratedDeriv_sub ((h_smooth t ht).contDiffAt.of_le (by simp))
          ((contDiff_right_of_contDiff hS_contDiff t).contDiffAt.of_le (by simp)),
        congrFun (h_vanish t ht) x, congrFun (hS_vanish t) x, sub_self]
    have hu₀_per (t : ℝ) (ht : 0 < t) (x : ℝ) : u₀ t (x + 1) = u₀ t x := by
      have hw_eq := hc t ht x
      have hS_diff : S t (x + 1) - S t x = ∑ k : Fin (n + 1), c k * scaledHermite k t x := by
        dsimp [S, D]
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hBk : ∑ j : Fin (n + 2),
            c k * B k j * (scaledHermite j t (x + 1) - scaledHermite j t x) =
            c k * ∑ j : Fin (n + 2), B k j * (scaledHermite j t (x + 1) - scaledHermite j t x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hBk, ← hB k t x]
      dsimp [u₀]
      linarith [hw_eq, hS_diff]
    have hu₀_const_x (t : ℝ) (ht : 0 < t) (x : ℝ) : u₀ t x = u₀ t 0 :=
      const_of_periodic_of_iteratedDeriv_eq_zero (n + 1) (hu₀_smooth t ht) (hu₀_per t ht)
        (hu₀_vanish t ht) x
    have hu₀_van1 (t : ℝ) (ht : 0 < t) : iteratedDeriv 1 (u₀ t) = 0 := by
      rw [iteratedDeriv_one]
      ext x
      have heq : u₀ t = fun _ ↦ u₀ t 0 := funext (hu₀_const_x t ht)
      rw [heq, deriv_const]
      rfl
    have hu₀_diff_t (t : ℝ) (ht : 0 < t) (x : ℝ) : DifferentiableAt ℝ (fun s ↦ u₀ s x) t :=
      (h_diff_t t ht x).sub (differentiable_left_of_contDiff hS_contDiff x t)
    have hu₀_pde (t : ℝ) (ht : 0 < t) (x : ℝ) :
        deriv (fun s ↦ u₀ s x) t + (1 / 2 : ℝ) * deriv (deriv (u₀ t)) x = 0 := by
      have hdt : deriv (fun s ↦ u₀ s x) t =
          deriv (fun s ↦ u s x) t - deriv (fun s ↦ S s x) t :=
        deriv_sub (h_diff_t t ht x) (differentiable_left_of_contDiff hS_contDiff x t)
      have hSt : ContDiff ℝ (⊤ : ℕ∞) (S t) := contDiff_right_of_contDiff hS_contDiff t
      have hdx : deriv (u₀ t) = fun y ↦ deriv (u t) y - deriv (S t) y := by
        ext y
        exact deriv_sub ((h_smooth t ht).differentiable (by simp) y)
          (hSt.differentiable (by simp) y)
      have hdxx : deriv (deriv (u₀ t)) x = deriv (deriv (u t)) x - deriv (deriv (S t)) x := by
        rw [hdx]
        exact deriv_sub
          (((contDiff_infty_iff_deriv.mp (h_smooth t ht)).2).differentiable (by simp) x)
          (((contDiff_infty_iff_deriv.mp hSt).2).differentiable (by simp) x)
      rw [hdt, hdxx]
      linarith [h_pde t ht x, hS_poly.2 t x]
    have hu₀_eq := eq_const_of_backwardHeat_of_iteratedDeriv_one_eq_zero
      hu₀_smooth hu₀_van1 hu₀_diff_t hu₀_pde
    refine ⟨fun j ↦ D j + if j = 0 then u₀ 1 0 else 0, fun t ht x ↦ ?_⟩
    have h0 := hu₀_eq t ht x
    dsimp [u₀, S] at h0
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hite : (∑ j : Fin (n + 2), (if j = 0 then u₀ 1 0 else 0) * scaledHermite j t x) =
        u₀ 1 0 := by
      simp
    rw [hite]
    linarith

/-- Corollary of `eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero`: any function on
`(0, ∞) × ℝ` with vanishing `(n + 1)`-st spatial derivative solving the backward heat equation
agrees on `(0, ∞) × ℝ` with a backward heat polynomial of degree at most `n`. -/
theorem exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_iteratedDeriv_eq_zero (n : ℕ)
    {u : ℝ → ℝ → ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_vanish : ∀ t > 0, iteratedDeriv (n + 1) (u t) = 0)
    (h_diff_t : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (h_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0) :
    ∃ P : ℝ → ℝ → ℝ, IsHeatPolynomialOfDegreeLE n P ∧ ∀ t > 0, ∀ x : ℝ, u t x = P t x := by
  obtain ⟨C, hC⟩ := eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero n
    h_smooth h_vanish h_diff_t h_pde
  refine ⟨fun t x ↦ ∑ k : Fin (n + 1), C k * scaledHermite k t x,
    isHeatPolynomialOfDegreeLE_sum Finset.univ n fun k _ ↦
      (isHeatPolynomialOfDegreeLE_scaledHermite (Nat.lt_succ_iff.mp k.2)).const_mul (C k),
    hC⟩

private lemma iteratedDeriv_pow_eq_zero_of_lt {b m : ℕ} (hbm : b < m) :
    iteratedDeriv m (fun x : ℝ ↦ x ^ b) = 0 := by
  ext x
  rw [iteratedDeriv_pow]
  have hdesc : b.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hbm
  simp [hdesc]

private lemma mvPolynomial_eq_of_eval_Ioi_zero {p q : MvPolynomial (Fin 2) ℝ}
    (h : ∀ t > 0, ∀ x : ℝ, MvPolynomial.eval ![t, x] p = MvPolynomial.eval ![t, x] q) :
    p = q := by
  let s : Fin 2 → Set ℝ := ![Ioi 0, univ]
  have hs : ∀ i : Fin 2, (s i).Infinite
    | 0 => Ioi_infinite 0
    | 1 => infinite_univ
  refine MvPolynomial.funext_set s hs fun v hv ↦ ?_
  have hv0 : 0 < v 0 := by simpa [s] using hv 0 trivial
  have hvec : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [← hvec]
  exact h (v 0) hv0 (v 1)

/-- **Hermite basis decomposition of backward heat polynomials**: `P : ℝ → ℝ → ℝ` is a backward
heat polynomial of total degree at most `n` if and only if there exist constants
`C : Fin (n + 1) → ℝ` such that $P(t, x) = \sum_{k=0}^n C_k \mathcal{H}_k(t, x)$ for all
`t, x : ℝ`. -/
theorem isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite (n : ℕ) (P : ℝ → ℝ → ℝ) :
    IsHeatPolynomialOfDegreeLE n P ↔
      ∃ C : Fin (n + 1) → ℝ, ∀ t x : ℝ, P t x = ∑ k : Fin (n + 1), C k * scaledHermite k t x := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · rcases hP with ⟨⟨p, hp_deg, hp⟩, hp_pde⟩
    have hPc := contDiff_of_exists_mvPolynomial ⟨p, hp⟩
    have h_vanish (t : ℝ) (_ : 0 < t) : iteratedDeriv (n + 1) (P t) = 0 := by
      ext x
      have hfun : P t = fun y ↦ ∑ d ∈ p.support, p.coeff d * t ^ d 0 * y ^ d 1 := by
        ext y; rw [hp t y, eval_fin2_eq_sum]; simp [mul_assoc]
      rw [hfun, iteratedDeriv_fun_sum (fun d _ ↦ by fun_prop)]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd1_lt : d 1 < n + 1 := by
        have hle := MvPolynomial.le_totalDegree hd
        have hd_sum : (d.sum fun _ e ↦ e) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_pow_eq_zero_of_lt hd1_lt) x, Pi.zero_apply, mul_zero]
    obtain ⟨C, hC⟩ := eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero n
      (fun t _ ↦ contDiff_right_of_contDiff hPc t) h_vanish
      (fun t _ x ↦ differentiable_left_of_contDiff hPc x t)
      (fun t _ x ↦ hp_pde t x)
    let q : MvPolynomial (Fin 2) ℝ :=
      ∑ k : Fin (n + 1), MvPolynomial.C (C k) * scaledHermiteMvPoly k
    have hpq : p = q := mvPolynomial_eq_of_eval_Ioi_zero fun t ht x ↦ by
      rw [← hp t x, hC t ht x]
      simp [q, eval_scaledHermiteMvPoly]
    refine ⟨C, fun t x ↦ ?_⟩
    rw [hp t x, hpq]
    simp [q, eval_scaledHermiteMvPoly]
  · rintro ⟨C, hC⟩
    have hsum : IsHeatPolynomialOfDegreeLE n
        (fun t x ↦ ∑ k : Fin (n + 1), C k * scaledHermite k t x) :=
      isHeatPolynomialOfDegreeLE_sum Finset.univ n fun k _ ↦
        (isHeatPolynomialOfDegreeLE_scaledHermite (Nat.lt_succ_iff.mp k.2)).const_mul (C k)
    rwa [show P = fun t x ↦ ∑ k : Fin (n + 1), C k * scaledHermite k t x from
      funext fun t ↦ funext (hC t)]

/-- **Characterization of backward heat polynomials of degree at most `2`**: `P` satisfies
`IsHeatPolynomialOfDegreeLE 2 P` if and only if `P(t, x) = a (x^2 - t) + b x + c₀` for some real
constants `a, b, c₀`. -/
theorem isHeatPolynomialOfDegreeLE_two_iff (P : ℝ → ℝ → ℝ) :
    IsHeatPolynomialOfDegreeLE 2 P ↔
      ∃ a b c₀ : ℝ, ∀ t x : ℝ, P t x = a * (x ^ 2 - t) + b * x + c₀ := by
  rw [isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C 2, C 1, C 0, fun t x ↦ ?_⟩
    rw [hC t x, Fin.sum_univ_three]
    change C 0 * scaledHermite 0 t x + C 1 * scaledHermite 1 t x + C 2 * scaledHermite 2 t x = _
    rw [scaledHermite_zero, scaledHermite_one, scaledHermite_two]
    ring
  · rintro ⟨a, b, c₀, h⟩
    refine ⟨![c₀, b, a], fun t x ↦ ?_⟩
    rw [h t x, Fin.sum_univ_three]
    change _ = ![c₀, b, a] 0 * scaledHermite 0 t x + ![c₀, b, a] 1 * scaledHermite 1 t x +
      ![c₀, b, a] 2 * scaledHermite 2 t x
    rw [scaledHermite_zero, scaledHermite_one, scaledHermite_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- **No backward heat polynomial of exact total degree `2` represents `x` up to a function of
time**: there do not exist `P : ℝ → ℝ → ℝ` with `IsHeatPolynomialOfExactDegree 2 P` and
`c : ℝ≥0 → ℝ` such that `x = P(t, x) + c(t)` for all `t : ℝ≥0` and `x : ℝ`. -/
theorem not_exists_isHeatPolynomialOfExactDegree_two_eq_id :
    ¬ ∃ (P : ℝ → ℝ → ℝ) (c : ℝ≥0 → ℝ),
      IsHeatPolynomialOfExactDegree 2 P ∧ ∀ t : ℝ≥0, ∀ x : ℝ, x = P t x + c t := by
  rintro ⟨P, c, hP, heq⟩
  obtain ⟨a, b, c₀, hform⟩ :=
    (isHeatPolynomialOfDegreeLE_two_iff P).mp hP.isHeatPolynomialOfDegreeLE
  have h0 := heq 0 0
  have h1 := heq 0 1
  have hm1 := heq 0 (-1)
  rw [NNReal.coe_zero, hform 0 0] at h0
  rw [NNReal.coe_zero, hform 0 1] at h1
  rw [NNReal.coe_zero, hform 0 (-1)] at hm1
  have ha : a = 0 := by linarith
  rcases hP.1 with ⟨p, -, hp_deg, hp_eval⟩
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c₀
  have hpq : p = q := mvPolynomial_eq_of_eval_Ioi_zero fun t _ x ↦ by
    rw [← hp_eval t x, hform t x, ha]
    simp [q]
  have hdeg_le : p.totalDegree ≤ 1 := by
    rw [hpq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  omega

/-- **Degree-`3` backward heat polynomial expansion**: for all `C₀, C₁, C₂, C₃, t, x : ℝ`,
$C_0 x^3 + C_1 x^2 + (-3 C_0 t + C_2) x - C_1 t + C_3 =
C_0 \mathcal{H}_3(t, x) + C_1 \mathcal{H}_2(t, x) + C_2 \mathcal{H}_1(t, x) +
C_3 \mathcal{H}_0(t, x)$. -/
theorem heatPolynomial_degree_three_example (C₀ C₁ C₂ C₃ t x : ℝ) :
    C₀ * x ^ 3 + C₁ * x ^ 2 + (-3 * C₀ * t + C₂) * x - C₁ * t + C₃ =
      C₀ * scaledHermite 3 t x + C₁ * scaledHermite 2 t x +
        C₂ * scaledHermite 1 t x + C₃ * scaledHermite 0 t x := by
  rw [scaledHermite_three, scaledHermite_two, scaledHermite_one, scaledHermite_zero]
  ring

end HermiteAndBasis


end Papers.arxiv_2108_06694

end
end
