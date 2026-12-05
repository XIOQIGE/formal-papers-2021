module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Fourth-Order Differential Form, Equational Constraints, and Integration by Parts

Fourth-order jet polynomial `tJetPoly`, the integrand density `e2nDensity`, differential
homogeneity (`isDiffHomogeneous_tJetPoly`, `isDiffHomogeneous_constraintPoly`,
`isDiffHomogeneous_constraintFluxPoly`), the 28 fourth-order equational constraint polynomials
`constraintPoly` with their boundary flux polynomials `constraintFluxPoly` and differentiation
directions `constraintDir`, divergence identities `rpow_mul_constraintPoly_eq_coordinateDeriv`,
whole-space integration by parts `integral_coordinateDeriv_eq_zero`, vanishing integrals under
`HasFourthOrderJetDecay`, and the reduced quadratic and non-quadratic constraint families
`rHatPoly` and `rTildePoly` with their spanning identities and vanishing integrals.

## Main declarations

- `Papers.arxiv_2103_06650.tJetPoly`, `Papers.arxiv_2103_06650.e2nDensity`,
  `Papers.arxiv_2103_06650.isDiffHomogeneous_tJetPoly`,
  `Papers.arxiv_2103_06650.integrable_rpow_mul_e2nDensity`.
- `Papers.arxiv_2103_06650.constraintPoly`, `Papers.arxiv_2103_06650.constraintDir`,
  `Papers.arxiv_2103_06650.constraintFluxPoly`,
  `Papers.arxiv_2103_06650.isDiffHomogeneous_constraintPoly`,
  `Papers.arxiv_2103_06650.isDiffHomogeneous_constraintFluxPoly`,
  `Papers.arxiv_2103_06650.rpow_mul_constraintPoly_eq_coordinateDeriv`.
- `Papers.arxiv_2103_06650.integral_coordinateDeriv_eq_zero`,
  `Papers.arxiv_2103_06650.integral_rpow_mul_constraint_eq_zero`.
- `Papers.arxiv_2103_06650.rHatPoly`, `Papers.arxiv_2103_06650.rTildePoly`,
  `Papers.arxiv_2103_06650.rHatSpanCoeff`, `Papers.arxiv_2103_06650.rTildeSpanCoeff`,
  `Papers.arxiv_2103_06650.rHatPoly_in_span`, `Papers.arxiv_2103_06650.rTildePoly_in_span`,
  `Papers.arxiv_2103_06650.integrable_rpow_mul_rHat`,
  `Papers.arxiv_2103_06650.integrable_rpow_mul_rTilde`,
  `Papers.arxiv_2103_06650.integral_rpow_mul_rHat_eq_zero`,
  `Papers.arxiv_2103_06650.integral_rpow_mul_rTilde_eq_zero`.

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.1, `\eqref{eq-tab}` and `\eqref{E2n}`: `tJetPoly`,
  `e2nDensity`, `isDiffHomogeneous_tJetPoly`, `integrable_rpow_mul_e2nDensity`.
- `arXiv:2103.06650v1`, Section 2.2 & Appendix, `\eqref{lem4}` and `\eqref{eq-2cons}`:
  `constraintPoly`, `constraintDir`, `constraintFluxPoly`,
  `rpow_mul_constraintPoly_eq_coordinateDeriv`, `integral_rpow_mul_constraint_eq_zero`.
- `arXiv:2103.06650v1`, Section 3.2: `rHatPoly`, `rTildePoly`, `rHatPoly_in_span`,
  `rTildePoly_in_span`, `integral_rpow_mul_rHat_eq_zero`, `integral_rpow_mul_rTilde_eq_zero`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory
open scoped ContDiff

namespace Papers.arxiv_2103_06650

section FourthOrderForm

/-- Fourth-order jet polynomial `T_{a,b}` in the 15 jet variables. -/
def tJetPoly (n : ℕ) (p μ : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C (4 * (n : ℝ) * p ^ 4) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (2 * (n : ℝ) * p ^ 3) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (8 * (n : ℝ) * p ^ 3) * ju * ju01 * ju10 * ju11 +
  MvPolynomial.C (4 * (n : ℝ) * p ^ 3) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (-15 * (n : ℝ) * p ^ 3) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (-μ * p ^ 3) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju01 * ju21 +
  MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju02 * ju20 +
  MvPolynomial.C (4 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju10 * ju12 +
  MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju11 ^ 2 +
  MvPolynomial.C (-3 * (n : ℝ) * p ^ 2) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (-20 * (n : ℝ) * p ^ 2) * ju * ju01 * ju10 * ju11 +
  MvPolynomial.C (-8 * (n : ℝ) * p ^ 2) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (-μ * p ^ 2) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (-μ * p ^ 2) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (16 * (n : ℝ) * p ^ 2) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (5 * μ * p ^ 2) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C ((n : ℝ) * p) * ju ^ 3 * ju22 +
  MvPolynomial.C (-2 * (n : ℝ) * p) * ju ^ 2 * ju01 * ju21 +
  MvPolynomial.C (-(n : ℝ) * p) * ju ^ 2 * ju02 * ju20 +
  MvPolynomial.C (-4 * (n : ℝ) * p) * ju ^ 2 * ju10 * ju12 +
  MvPolynomial.C (-2 * (n : ℝ) * p) * ju ^ 2 * ju11 ^ 2 +
  MvPolynomial.C (-μ * p) * ju ^ 2 * ju02 * ju20 +
  MvPolynomial.C (-(n : ℝ) * p) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (12 * (n : ℝ) * p) * ju * ju01 * ju10 * ju11 +
  MvPolynomial.C (2 * (n : ℝ) * p) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (3 * μ * p) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (3 * μ * p) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (-(n : ℝ) * p) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (-8 * μ * p) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (-(n : ℝ)) * ju ^ 2 * ju02 * ju20 +
  MvPolynomial.C μ * ju ^ 2 * ju02 * ju20 +
  MvPolynomial.C (2 * (n : ℝ)) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (2 * (n : ℝ)) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (-2 * μ) * ju * ju01 ^ 2 * ju20 +
  MvPolynomial.C (-2 * μ) * ju * ju02 * ju10 ^ 2 +
  MvPolynomial.C (-4 * (n : ℝ)) * ju01 ^ 2 * ju10 ^ 2 +
  MvPolynomial.C (4 * μ) * ju01 ^ 2 * ju10 ^ 2

theorem tJetPoly_def (n : ℕ) (p μ : ℝ) :
    tJetPoly n p μ =
      MvPolynomial.C (4 * (n : ℝ) * p ^ 4) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (2 * (n : ℝ) * p ^ 3) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (8 * (n : ℝ) * p ^ 3) * ju * ju01 * ju10 * ju11 +
      MvPolynomial.C (4 * (n : ℝ) * p ^ 3) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (-15 * (n : ℝ) * p ^ 3) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (-μ * p ^ 3) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju01 * ju21 +
      MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju02 * ju20 +
      MvPolynomial.C (4 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju10 * ju12 +
      MvPolynomial.C (2 * (n : ℝ) * p ^ 2) * ju ^ 2 * ju11 ^ 2 +
      MvPolynomial.C (-3 * (n : ℝ) * p ^ 2) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (-20 * (n : ℝ) * p ^ 2) * ju * ju01 * ju10 * ju11 +
      MvPolynomial.C (-8 * (n : ℝ) * p ^ 2) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (-μ * p ^ 2) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (-μ * p ^ 2) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (16 * (n : ℝ) * p ^ 2) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (5 * μ * p ^ 2) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C ((n : ℝ) * p) * ju ^ 3 * ju22 +
      MvPolynomial.C (-2 * (n : ℝ) * p) * ju ^ 2 * ju01 * ju21 +
      MvPolynomial.C (-(n : ℝ) * p) * ju ^ 2 * ju02 * ju20 +
      MvPolynomial.C (-4 * (n : ℝ) * p) * ju ^ 2 * ju10 * ju12 +
      MvPolynomial.C (-2 * (n : ℝ) * p) * ju ^ 2 * ju11 ^ 2 +
      MvPolynomial.C (-μ * p) * ju ^ 2 * ju02 * ju20 +
      MvPolynomial.C (-(n : ℝ) * p) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (12 * (n : ℝ) * p) * ju * ju01 * ju10 * ju11 +
      MvPolynomial.C (2 * (n : ℝ) * p) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (3 * μ * p) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (3 * μ * p) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (-(n : ℝ) * p) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (-8 * μ * p) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (-(n : ℝ)) * ju ^ 2 * ju02 * ju20 +
      MvPolynomial.C μ * ju ^ 2 * ju02 * ju20 +
      MvPolynomial.C (2 * (n : ℝ)) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (2 * (n : ℝ)) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (-2 * μ) * ju * ju01 ^ 2 * ju20 +
      MvPolynomial.C (-2 * μ) * ju * ju02 * ju10 ^ 2 +
      MvPolynomial.C (-4 * (n : ℝ)) * ju01 ^ 2 * ju10 ^ 2 +
      MvPolynomial.C (4 * μ) * ju01 ^ 2 * ju10 ^ 2 := rfl

/-- Fourth-order differential density `E_{2,n}(f)(x) = ∑_{a,b} T_{a,b}(f)(x) / (p - 1)`. -/
def e2nDensity {n : ℕ} (p μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, evalJet a b f x (tJetPoly n p μ) / (p - 1)

theorem e2nDensity_def {n : ℕ} (p μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    e2nDensity p μ f x =
      ∑ a : Fin n, ∑ b : Fin n, evalJet a b f x (tJetPoly n p μ) / (p - 1) := rfl

private lemma dh_eq {d' o' d o : ℕ} {P : MvPolynomial (Fin 15) ℝ}
    (h : IsDiffHomogeneous d' o' P) (hd : d' = d) (ho : o' = o) :
    IsDiffHomogeneous d o P := by
  subst hd; subst ho; exact h

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hg k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- `tJetPoly n p μ` is differentially homogeneous of degree `4` and derivative order `4`. -/
theorem isDiffHomogeneous_tJetPoly (n : ℕ) (p μ : ℝ) :
    IsDiffHomogeneous 4 4 (tJetPoly n p μ) := by
  rw [tJetPoly_def]
  simp only [ju_def, ju10_def, ju01_def, ju20_def, ju11_def, ju02_def,
    ju21_def, ju12_def, ju22_def]
  repeat refine IsDiffHomogeneous.add ?_ ?_
  all_goals
    exact dh_eq
      (by repeat first
        | apply IsDiffHomogeneous.mul
        | exact isDiffHomogeneous_C _
        | exact isDiffHomogeneous_X _)
      (by simp) (by simp)

/-- Under `HasFourthOrderJetDecay p f`, `x ↦ (f x) ^ (3 * p - 6) * e2nDensity p μ f x` is
Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_rpow_mul_e2nDensity {n : ℕ} {p : ℝ} (μ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdecay : HasFourthOrderJetDecay p f) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * e2nDensity p μ f x) volume := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 6) * e2nDensity p μ f x) =
      fun x ↦ ∑ a : Fin n, ∑ b : Fin n,
        ((f x) ^ (3 * p - 6) * evalJet a b f x (tJetPoly n p μ)) / (p - 1) := by
    funext x
    rw [e2nDensity_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (mul_div_assoc _ _ _).symm
  rw [hrew]
  refine integrable_sum_finset Finset.univ _ fun a _ ↦ ?_
  refine integrable_sum_finset Finset.univ _ fun b _ ↦ ?_
  exact (hdecay.integrable_four a b (isDiffHomogeneous_tJetPoly n p μ)).div_const (p - 1)

end FourthOrderForm

section EquationalConstraints

/-- The 28 fourth-order equational constraint polynomials `R_{1,a,b}, ..., R_{28,a,b}` indexed
by `k : Fin 28`. -/
def constraintPoly (k : Fin 28) (p : ℝ) : MvPolynomial (Fin 15) ℝ :=
  match k.val with
  | 0 => MvPolynomial.C (3 * p) * ju10 ^ 4 + 3 * ju * ju20 * ju10 ^ 2 - 5 * ju10 ^ 4
  | 1 => MvPolynomial.C (3 * p) * ju01 ^ 4 + 3 * ju * ju02 * ju01 ^ 2 - 5 * ju01 ^ 4
  | 2 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju30 + ju ^ 3 * ju40 -
        3 * ju ^ 2 * ju10 * ju30
  | 3 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju30 + ju ^ 3 * ju31 -
        3 * ju ^ 2 * ju01 * ju30
  | 4 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju21 + ju ^ 3 * ju31 -
        3 * ju ^ 2 * ju10 * ju21
  | 5 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju21 + ju ^ 3 * ju22 -
        3 * ju ^ 2 * ju01 * ju21
  | 6 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju12 + ju ^ 3 * ju22 -
        3 * ju ^ 2 * ju10 * ju12
  | 7 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju12 + ju ^ 3 * ju13 -
        3 * ju ^ 2 * ju01 * ju12
  | 8 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju03 + ju ^ 3 * ju13 -
        3 * ju ^ 2 * ju10 * ju03
  | 9 =>
      MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju03 + ju ^ 3 * ju04 -
        3 * ju ^ 2 * ju01 * ju03
  | 10 =>
      MvPolynomial.C (3 * p) * ju01 * ju10 ^ 3 + 3 * ju * ju11 * ju10 ^ 2 -
        5 * ju10 ^ 3 * ju01
  | 11 =>
      MvPolynomial.C (3 * p) * ju01 ^ 3 * ju10 + 3 * ju * ju11 * ju01 ^ 2 -
        5 * ju01 ^ 3 * ju10
  | 12 =>
      MvPolynomial.C (3 * p) * ju01 ^ 2 * ju10 ^ 2 + 2 * ju * ju01 * ju10 * ju11 +
        ju * ju10 ^ 2 * ju02 - 5 * ju10 ^ 2 * ju01 ^ 2
  | 13 =>
      MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju20 + ju ^ 2 * ju10 * ju30 +
        ju ^ 2 * ju20 ^ 2 - 4 * ju * ju20 * ju10 ^ 2
  | 14 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju20 + ju ^ 2 * ju01 * ju30 +
        ju ^ 2 * ju11 * ju20 - 4 * ju * ju20 * ju10 * ju01
  | 15 =>
      MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju11 + ju ^ 2 * ju10 * ju21 +
        ju ^ 2 * ju11 * ju20 - 4 * ju * ju11 * ju10 ^ 2
  | 16 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju20 + ju ^ 2 * ju10 * ju21 +
        ju ^ 2 * ju11 * ju20 - 4 * ju * ju20 * ju10 * ju01
  | 17 =>
      MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju20 + ju ^ 2 * ju01 * ju21 +
        ju ^ 2 * ju02 * ju20 - 4 * ju * ju01 ^ 2 * ju20
  | 18 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju11 + ju ^ 2 * ju01 * ju21 +
        ju ^ 2 * ju11 ^ 2 - 4 * ju * ju01 * ju10 * ju11
  | 19 =>
      MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju02 + ju ^ 2 * ju10 * ju12 +
        ju ^ 2 * ju02 * ju20 - 4 * ju * ju10 ^ 2 * ju02
  | 20 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju11 + ju ^ 2 * ju10 * ju12 +
        ju ^ 2 * ju11 ^ 2 - 4 * ju * ju01 * ju10 * ju11
  | 21 =>
      MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju11 + ju ^ 2 * ju01 * ju12 +
        ju ^ 2 * ju02 * ju11 - 4 * ju * ju11 * ju01 ^ 2
  | 22 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju02 + ju ^ 2 * ju01 * ju12 +
        ju ^ 2 * ju02 * ju11 - 4 * ju * ju02 * ju10 * ju01
  | 23 =>
      MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju02 + ju ^ 2 * ju10 * ju03 +
        ju ^ 2 * ju02 * ju11 - 4 * ju * ju02 * ju10 * ju01
  | 24 =>
      MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju02 + ju ^ 2 * ju01 * ju03 +
        ju ^ 2 * ju02 ^ 2 - 4 * ju * ju02 * ju01 ^ 2
  | 25 =>
      MvPolynomial.C (3 * p) * ju01 * ju10 ^ 3 + 2 * ju * ju20 * ju10 * ju01 +
        ju * ju11 * ju10 ^ 2 - 5 * ju10 ^ 3 * ju01
  | 26 =>
      MvPolynomial.C (3 * p) * ju01 ^ 2 * ju10 ^ 2 + ju * ju01 ^ 2 * ju20 +
        2 * ju * ju01 * ju10 * ju11 - 5 * ju10 ^ 2 * ju01 ^ 2
  | _ =>
      MvPolynomial.C (3 * p) * ju01 ^ 3 * ju10 + ju * ju11 * ju01 ^ 2 +
        2 * ju * ju02 * ju10 * ju01 - 5 * ju01 ^ 3 * ju10

theorem constraintPoly_def (k : Fin 28) (p : ℝ) :
    constraintPoly k p = match k.val with
      | 0 => MvPolynomial.C (3 * p) * ju10 ^ 4 + 3 * ju * ju20 * ju10 ^ 2 - 5 * ju10 ^ 4
      | 1 => MvPolynomial.C (3 * p) * ju01 ^ 4 + 3 * ju * ju02 * ju01 ^ 2 - 5 * ju01 ^ 4
      | 2 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju30 + ju ^ 3 * ju40 -
            3 * ju ^ 2 * ju10 * ju30
      | 3 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju30 + ju ^ 3 * ju31 -
            3 * ju ^ 2 * ju01 * ju30
      | 4 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju21 + ju ^ 3 * ju31 -
            3 * ju ^ 2 * ju10 * ju21
      | 5 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju21 + ju ^ 3 * ju22 -
            3 * ju ^ 2 * ju01 * ju21
      | 6 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju12 + ju ^ 3 * ju22 -
            3 * ju ^ 2 * ju10 * ju12
      | 7 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju12 + ju ^ 3 * ju13 -
            3 * ju ^ 2 * ju01 * ju12
      | 8 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju10 * ju03 + ju ^ 3 * ju13 -
            3 * ju ^ 2 * ju10 * ju03
      | 9 =>
          MvPolynomial.C (3 * p) * ju ^ 2 * ju01 * ju03 + ju ^ 3 * ju04 -
            3 * ju ^ 2 * ju01 * ju03
      | 10 =>
          MvPolynomial.C (3 * p) * ju01 * ju10 ^ 3 + 3 * ju * ju11 * ju10 ^ 2 -
            5 * ju10 ^ 3 * ju01
      | 11 =>
          MvPolynomial.C (3 * p) * ju01 ^ 3 * ju10 + 3 * ju * ju11 * ju01 ^ 2 -
            5 * ju01 ^ 3 * ju10
      | 12 =>
          MvPolynomial.C (3 * p) * ju01 ^ 2 * ju10 ^ 2 + 2 * ju * ju01 * ju10 * ju11 +
            ju * ju10 ^ 2 * ju02 - 5 * ju10 ^ 2 * ju01 ^ 2
      | 13 =>
          MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju20 + ju ^ 2 * ju10 * ju30 +
            ju ^ 2 * ju20 ^ 2 - 4 * ju * ju20 * ju10 ^ 2
      | 14 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju20 + ju ^ 2 * ju01 * ju30 +
            ju ^ 2 * ju11 * ju20 - 4 * ju * ju20 * ju10 * ju01
      | 15 =>
          MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju11 + ju ^ 2 * ju10 * ju21 +
            ju ^ 2 * ju11 * ju20 - 4 * ju * ju11 * ju10 ^ 2
      | 16 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju20 + ju ^ 2 * ju10 * ju21 +
            ju ^ 2 * ju11 * ju20 - 4 * ju * ju20 * ju10 * ju01
      | 17 =>
          MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju20 + ju ^ 2 * ju01 * ju21 +
            ju ^ 2 * ju02 * ju20 - 4 * ju * ju01 ^ 2 * ju20
      | 18 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju11 + ju ^ 2 * ju01 * ju21 +
            ju ^ 2 * ju11 ^ 2 - 4 * ju * ju01 * ju10 * ju11
      | 19 =>
          MvPolynomial.C (3 * p) * ju * ju10 ^ 2 * ju02 + ju ^ 2 * ju10 * ju12 +
            ju ^ 2 * ju02 * ju20 - 4 * ju * ju10 ^ 2 * ju02
      | 20 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju11 + ju ^ 2 * ju10 * ju12 +
            ju ^ 2 * ju11 ^ 2 - 4 * ju * ju01 * ju10 * ju11
      | 21 =>
          MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju11 + ju ^ 2 * ju01 * ju12 +
            ju ^ 2 * ju02 * ju11 - 4 * ju * ju11 * ju01 ^ 2
      | 22 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju02 + ju ^ 2 * ju01 * ju12 +
            ju ^ 2 * ju02 * ju11 - 4 * ju * ju02 * ju10 * ju01
      | 23 =>
          MvPolynomial.C (3 * p) * ju * ju01 * ju10 * ju02 + ju ^ 2 * ju10 * ju03 +
            ju ^ 2 * ju02 * ju11 - 4 * ju * ju02 * ju10 * ju01
      | 24 =>
          MvPolynomial.C (3 * p) * ju * ju01 ^ 2 * ju02 + ju ^ 2 * ju01 * ju03 +
            ju ^ 2 * ju02 ^ 2 - 4 * ju * ju02 * ju01 ^ 2
      | 25 =>
          MvPolynomial.C (3 * p) * ju01 * ju10 ^ 3 + 2 * ju * ju20 * ju10 * ju01 +
            ju * ju11 * ju10 ^ 2 - 5 * ju10 ^ 3 * ju01
      | 26 =>
          MvPolynomial.C (3 * p) * ju01 ^ 2 * ju10 ^ 2 + ju * ju01 ^ 2 * ju20 +
            2 * ju * ju01 * ju10 * ju11 - 5 * ju10 ^ 2 * ju01 ^ 2
      | _ =>
          MvPolynomial.C (3 * p) * ju01 ^ 3 * ju10 + ju * ju11 * ju01 ^ 2 +
            2 * ju * ju02 * ju10 * ju01 - 5 * ju01 ^ 3 * ju10 := rfl

/-- Differentiation direction (`true` for coordinate `a`, `false` for coordinate `b`) for the
divergence representation of `constraintPoly k p`. -/
def constraintDir (k : Fin 28) : Bool :=
  match k.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => false
  | 11 => true
  | 12 => false
  | 13 => true
  | 14 => true
  | 15 => true
  | 16 => false
  | 17 => false
  | 18 => true
  | 19 => true
  | 20 => false
  | 21 => false
  | 22 => true
  | 23 => false
  | 24 => false
  | 25 => true
  | 26 => true
  | _ => false

theorem constraintDir_def (k : Fin 28) :
    constraintDir k = match k.val with
      | 0 => true
      | 1 => false
      | 2 => true
      | 3 => false
      | 4 => true
      | 5 => false
      | 6 => true
      | 7 => false
      | 8 => true
      | 9 => false
      | 10 => false
      | 11 => true
      | 12 => false
      | 13 => true
      | 14 => true
      | 15 => true
      | 16 => false
      | 17 => false
      | 18 => true
      | 19 => true
      | 20 => false
      | 21 => false
      | 22 => true
      | 23 => false
      | 24 => false
      | 25 => true
      | 26 => true
      | _ => false := rfl

/-- Boundary flux polynomial `Q_k` satisfying
`u^{3p-6} R_{k+1} = ∂_{c_k} (u^{3p-5} Q_k)`. -/
def constraintFluxPoly (k : Fin 28) : MvPolynomial (Fin 15) ℝ :=
  match k.val with
  | 0 => ju10 ^ 3
  | 1 => ju01 ^ 3
  | 2 => ju ^ 2 * ju30
  | 3 => ju ^ 2 * ju30
  | 4 => ju ^ 2 * ju21
  | 5 => ju ^ 2 * ju21
  | 6 => ju ^ 2 * ju12
  | 7 => ju ^ 2 * ju12
  | 8 => ju ^ 2 * ju03
  | 9 => ju ^ 2 * ju03
  | 10 => ju10 ^ 3
  | 11 => ju01 ^ 3
  | 12 => ju10 ^ 2 * ju01
  | 13 => ju * ju10 * ju20
  | 14 => ju * ju01 * ju20
  | 15 => ju * ju10 * ju11
  | 16 => ju * ju10 * ju20
  | 17 => ju * ju01 * ju20
  | 18 => ju * ju01 * ju11
  | 19 => ju * ju10 * ju02
  | 20 => ju * ju10 * ju11
  | 21 => ju * ju01 * ju11
  | 22 => ju * ju01 * ju02
  | 23 => ju * ju10 * ju02
  | 24 => ju * ju01 * ju02
  | 25 => ju10 ^ 2 * ju01
  | 26 => ju10 * ju01 ^ 2
  | _ => ju10 * ju01 ^ 2

theorem constraintFluxPoly_def (k : Fin 28) :
    constraintFluxPoly k = match k.val with
      | 0 => ju10 ^ 3
      | 1 => ju01 ^ 3
      | 2 => ju ^ 2 * ju30
      | 3 => ju ^ 2 * ju30
      | 4 => ju ^ 2 * ju21
      | 5 => ju ^ 2 * ju21
      | 6 => ju ^ 2 * ju12
      | 7 => ju ^ 2 * ju12
      | 8 => ju ^ 2 * ju03
      | 9 => ju ^ 2 * ju03
      | 10 => ju10 ^ 3
      | 11 => ju01 ^ 3
      | 12 => ju10 ^ 2 * ju01
      | 13 => ju * ju10 * ju20
      | 14 => ju * ju01 * ju20
      | 15 => ju * ju10 * ju11
      | 16 => ju * ju10 * ju20
      | 17 => ju * ju01 * ju20
      | 18 => ju * ju01 * ju11
      | 19 => ju * ju10 * ju02
      | 20 => ju * ju10 * ju11
      | 21 => ju * ju01 * ju11
      | 22 => ju * ju01 * ju02
      | 23 => ju * ju10 * ju02
      | 24 => ju * ju01 * ju02
      | 25 => ju10 ^ 2 * ju01
      | 26 => ju10 * ju01 ^ 2
      | _ => ju10 * ju01 ^ 2 := rfl

private def jetVar10 (i : Fin 10) : MvPolynomial (Fin 15) ℝ :=
  match i.val with
  | 0 => ju
  | 1 => ju10
  | 2 => ju01
  | 3 => ju20
  | 4 => ju11
  | 5 => ju02
  | 6 => ju30
  | 7 => ju21
  | 8 => ju12
  | _ => ju03

private def jetVarDeriv10 (dir : Bool) (i : Fin 10) : MvPolynomial (Fin 15) ℝ :=
  match i.val with
  | 0 => if dir then ju10 else ju01
  | 1 => if dir then ju20 else ju11
  | 2 => if dir then ju11 else ju02
  | 3 => if dir then ju30 else ju21
  | 4 => if dir then ju21 else ju12
  | 5 => if dir then ju12 else ju03
  | 6 => if dir then ju40 else ju31
  | 7 => if dir then ju31 else ju22
  | 8 => if dir then ju22 else ju13
  | _ => if dir then ju13 else ju04

private def fluxTriple (k : Fin 28) : Fin 10 × Fin 10 × Fin 10 :=
  match k.val with
  | 0 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩)
  | 4 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩)
  | 5 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩)
  | 6 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩)
  | 7 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩)
  | 8 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩)
  | 9 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 11 => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 13 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | 14 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
  | 15 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩)
  | 16 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | 17 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
  | 18 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 19 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩)
  | 20 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩)
  | 21 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 22 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩)
  | 23 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩)
  | 24 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩)
  | 25 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 26 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | _ => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)

private lemma differentiableAt_jetDeriv {n : ℕ} (a b : Fin n) (r s : ℕ) (hrs : r + s ≤ 3)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (jetDeriv a b r s f) x := by
  rw [jetDeriv_def]
  refine (hf.coordinateDeriv_of_le _ ?_).differentiable one_ne_zero x
  simp only [List.length_append, List.length_replicate]
  exact_mod_cast (by omega : 1 + (r + s) ≤ 4)

private lemma coordinateDeriv_jetDeriv {n : ℕ} (a b : Fin n) (dir : Bool) (r s : ℕ)
    (hrs : r + s ≤ 3) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [if dir then a else b] (jetDeriv a b r s f) x =
      if dir then jetDeriv a b (r + 1) s f x else jetDeriv a b r (s + 1) f x := by
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact jetDeriv_succ_right a b r s
      (hf.of_le (by exact_mod_cast (by omega : r + s + 1 ≤ 4))) x
  · simp only [↓reduceIte]
    exact jetDeriv_succ_left a b r s f x

private lemma jetVar10_eq_jetDeriv {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin 10) :
    (fun y ↦ evalJet a b f y (jetVar10 i)) =
      match i.val with
      | 0 => jetDeriv a b 0 0 f
      | 1 => jetDeriv a b 1 0 f
      | 2 => jetDeriv a b 0 1 f
      | 3 => jetDeriv a b 2 0 f
      | 4 => jetDeriv a b 1 1 f
      | 5 => jetDeriv a b 0 2 f
      | 6 => jetDeriv a b 3 0 f
      | 7 => jetDeriv a b 2 1 f
      | 8 => jetDeriv a b 1 2 f
      | _ => jetDeriv a b 0 3 f := by
  fin_cases i <;>
    funext y <;>
    dsimp only [jetVar10, Fin.val] <;>
    simp [jetDeriv_zero_zero]

private lemma evalJet_jetVarDeriv10 {n : ℕ} (a b : Fin n) (dir : Bool)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin 10) (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x (jetVarDeriv10 dir i) =
      match i.val with
      | 0 => if dir then jetDeriv a b 1 0 f x else jetDeriv a b 0 1 f x
      | 1 => if dir then jetDeriv a b 2 0 f x else jetDeriv a b 1 1 f x
      | 2 => if dir then jetDeriv a b 1 1 f x else jetDeriv a b 0 2 f x
      | 3 => if dir then jetDeriv a b 3 0 f x else jetDeriv a b 2 1 f x
      | 4 => if dir then jetDeriv a b 2 1 f x else jetDeriv a b 1 2 f x
      | 5 => if dir then jetDeriv a b 1 2 f x else jetDeriv a b 0 3 f x
      | 6 => if dir then jetDeriv a b 4 0 f x else jetDeriv a b 3 1 f x
      | 7 => if dir then jetDeriv a b 3 1 f x else jetDeriv a b 2 2 f x
      | 8 => if dir then jetDeriv a b 2 2 f x else jetDeriv a b 1 3 f x
      | _ => if dir then jetDeriv a b 1 3 f x else jetDeriv a b 0 4 f x := by
  fin_cases i <;>
    cases dir <;>
    dsimp only [jetVarDeriv10, Fin.val] <;>
    simp

private lemma jetVar10_spec {n : ℕ} (a b : Fin n) (dir : Bool)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (i : Fin 10) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y ↦ evalJet a b f y (jetVar10 i)) x ∧
      TauCeti.coordinateDeriv [if dir then a else b]
        (fun y ↦ evalJet a b f y (jetVar10 i)) x =
        evalJet a b f x (jetVarDeriv10 dir i) := by
  rw [jetVar10_eq_jetDeriv a b f i, evalJet_jetVarDeriv10 a b dir f i x]
  fin_cases i <;>
    exact ⟨differentiableAt_jetDeriv a b _ _ (by omega) hf x,
      coordinateDeriv_jetDeriv a b dir _ _ (by omega) hf x⟩

private lemma coordinateDeriv_rpow_mul {n : ℕ} (c : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfx : 0 < f x) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (q : ℝ) :
    TauCeti.coordinateDeriv [c] (fun y ↦ (f y) ^ q * g y) x =
      (f x) ^ (q - 1) *
        (q * TauCeti.coordinateDeriv [c] f x * g x +
          f x * TauCeti.coordinateDeriv [c] g x) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hpow : HasFDerivAt (fun y ↦ (f y) ^ q)
      ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.rpow_const (Or.inl hfx.ne')
  have hmul := hpow.mul hg.hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ (f y) ^ q * g y) x =
      (f x) ^ q • fderiv ℝ g x + (g x) • ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) :=
    hmul.fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hpow_eq : (f x) ^ q = (f x) ^ (q - 1) * f x := by
    rw [Real.rpow_sub_one hfx.ne' q, div_mul_cancel₀ _ hfx.ne']
  rw [hpow_eq]
  ring

private lemma coordinateDeriv_triple_jetVar10 {n : ℕ} (a b : Fin n) (dir : Bool)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (v₁ v₂ v₃ : Fin 10) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ
        (fun y ↦ evalJet a b f y (jetVar10 v₁ * jetVar10 v₂ * jetVar10 v₃)) x ∧
      TauCeti.coordinateDeriv [if dir then a else b]
        (fun y ↦ evalJet a b f y (jetVar10 v₁ * jetVar10 v₂ * jetVar10 v₃)) x =
        evalJet a b f x
          (jetVarDeriv10 dir v₁ * jetVar10 v₂ * jetVar10 v₃ +
            jetVar10 v₁ * jetVarDeriv10 dir v₂ * jetVar10 v₃ +
            jetVar10 v₁ * jetVar10 v₂ * jetVarDeriv10 dir v₃) := by
  have h1 := jetVar10_spec a b dir hf v₁ x
  have h2 := jetVar10_spec a b dir hf v₂ x
  have h3 := jetVar10_spec a b dir hf v₃ x
  have hfun : (fun y ↦ evalJet a b f y (jetVar10 v₁ * jetVar10 v₂ * jetVar10 v₃)) =
      fun y ↦ evalJet a b f y (jetVar10 v₁) * evalJet a b f y (jetVar10 v₂) *
        evalJet a b f y (jetVar10 v₃) := by
    funext y
    simp only [evalJet_mul]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (h1.1.mul h2.1).mul h3.1
  · rw [hfun, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have h12 : HasFDerivAt
        (fun y ↦ evalJet a b f y (jetVar10 v₁) * evalJet a b f y (jetVar10 v₂))
        (evalJet a b f x (jetVar10 v₁) • fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₂)) x +
          evalJet a b f x (jetVar10 v₂) • fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₁)) x)
        x :=
      h1.1.hasFDerivAt.mul h2.1.hasFDerivAt
    have h123 := h12.mul h3.1.hasFDerivAt
    have hfd : fderiv ℝ (fun y ↦
        evalJet a b f y (jetVar10 v₁) * evalJet a b f y (jetVar10 v₂) *
          evalJet a b f y (jetVar10 v₃)) x =
        (evalJet a b f x (jetVar10 v₁) * evalJet a b f x (jetVar10 v₂)) •
            fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₃)) x +
          evalJet a b f x (jetVar10 v₃) •
            (evalJet a b f x (jetVar10 v₁) •
                fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₂)) x +
              evalJet a b f x (jetVar10 v₂) •
                fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₁)) x) :=
      h123.fderiv
    rw [hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, evalJet_add, evalJet_mul]
    have d1 : fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₁)) x
        (EuclideanSpace.single (if dir then a else b) 1) =
        evalJet a b f x (jetVarDeriv10 dir v₁) := by
      rw [← TauCeti.coordinateDeriv_nil (fun y ↦ evalJet a b f y (jetVar10 v₁)),
        ← TauCeti.coordinateDeriv_cons]
      exact h1.2
    have d2 : fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₂)) x
        (EuclideanSpace.single (if dir then a else b) 1) =
        evalJet a b f x (jetVarDeriv10 dir v₂) := by
      rw [← TauCeti.coordinateDeriv_nil (fun y ↦ evalJet a b f y (jetVar10 v₂)),
        ← TauCeti.coordinateDeriv_cons]
      exact h2.2
    have d3 : fderiv ℝ (fun y ↦ evalJet a b f y (jetVar10 v₃)) x
        (EuclideanSpace.single (if dir then a else b) 1) =
        evalJet a b f x (jetVarDeriv10 dir v₃) := by
      rw [← TauCeti.coordinateDeriv_nil (fun y ↦ evalJet a b f y (jetVar10 v₃)),
        ← TauCeti.coordinateDeriv_cons]
      exact h3.2
    rw [d1, d2, d3]
    ring

private lemma constraintFluxPoly_eq_triple (k : Fin 28) :
    constraintFluxPoly k =
      jetVar10 (fluxTriple k).1 * jetVar10 (fluxTriple k).2.1 *
        jetVar10 (fluxTriple k).2.2 := by
  fin_cases k <;>
    simp only [constraintFluxPoly_def, fluxTriple, jetVar10] <;>
    ring

private lemma constraintPoly_eq_flux_identity (k : Fin 28) (p : ℝ) :
    constraintPoly k p =
      MvPolynomial.C (3 * p - 5) * (if constraintDir k then ju10 else ju01) *
        constraintFluxPoly k +
        ju *
          (jetVarDeriv10 (constraintDir k) (fluxTriple k).1 *
            jetVar10 (fluxTriple k).2.1 * jetVar10 (fluxTriple k).2.2 +
          jetVar10 (fluxTriple k).1 *
            jetVarDeriv10 (constraintDir k) (fluxTriple k).2.1 *
            jetVar10 (fluxTriple k).2.2 +
          jetVar10 (fluxTriple k).1 * jetVar10 (fluxTriple k).2.1 *
            jetVarDeriv10 (constraintDir k) (fluxTriple k).2.2) := by
  fin_cases k <;>
    simp only [constraintPoly_def, constraintDir_def, constraintFluxPoly_def,
      fluxTriple, jetVar10, jetVarDeriv10] <;>
    (try simp only [Bool.false_eq_true]) <;>
    (try simp only [ite_true]) <;>
    (try simp only [ite_false]) <;>
    simp only [MvPolynomial.C_sub, MvPolynomial.C_mul, map_ofNat] <;>
    ring

private lemma differentiableAt_rpow_mul_constraintFlux {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (p : ℝ) (a b : Fin n) (k : Fin 28) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ
      (fun y ↦ (f y) ^ (3 * p - 5) * evalJet a b f y (constraintFluxPoly k)) x := by
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)) x
  have hpow : DifferentiableAt ℝ (fun y ↦ (f y) ^ (3 * p - 5)) x :=
    hf_diff.rpow_const (Or.inl (hf_pos x).ne')
  have hflux : DifferentiableAt ℝ (fun y ↦ evalJet a b f y (constraintFluxPoly k)) x := by
    rw [show (fun y ↦ evalJet a b f y (constraintFluxPoly k)) =
        fun y ↦ evalJet a b f y
          (jetVar10 (fluxTriple k).1 * jetVar10 (fluxTriple k).2.1 *
            jetVar10 (fluxTriple k).2.2) from
      funext fun y ↦ by rw [constraintFluxPoly_eq_triple k]]
    exact (coordinateDeriv_triple_jetVar10 a b (constraintDir k) hf
      (fluxTriple k).1 (fluxTriple k).2.1 (fluxTriple k).2.2 x).1
  exact hpow.mul hflux

/-- Divergence representation of each of the 28 fourth-order constraint polynomials:
`(f x) ^ (3 * p - 6) * R_{k+1}(f)(x) = ∂_{c_k} ((f x) ^ (3 * p - 5) * Q_k(f)(x))`. -/
theorem rpow_mul_constraintPoly_eq_coordinateDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (p : ℝ) (a b : Fin n) (k : Fin 28) (x : EuclideanSpace ℝ (Fin n)) :
    (f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p) =
      TauCeti.coordinateDeriv [if constraintDir k then a else b]
        (fun y ↦ (f y) ^ (3 * p - 5) * evalJet a b f y (constraintFluxPoly k)) x := by
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)) x
  have htr := coordinateDeriv_triple_jetVar10 a b (constraintDir k) hf
    (fluxTriple k).1 (fluxTriple k).2.1 (fluxTriple k).2.2 x
  have hfun_eq : (fun y ↦ (f y) ^ (3 * p - 5) * evalJet a b f y (constraintFluxPoly k)) =
      fun y ↦ (f y) ^ (3 * p - 5) * evalJet a b f y
        (jetVar10 (fluxTriple k).1 * jetVar10 (fluxTriple k).2.1 *
          jetVar10 (fluxTriple k).2.2) :=
    funext fun y ↦ by rw [constraintFluxPoly_eq_triple k]
  rw [hfun_eq]
  rw [coordinateDeriv_rpow_mul (if constraintDir k then a else b) (hf_pos x) hf_diff htr.1
    (3 * p - 5)]
  have hf_dir : TauCeti.coordinateDeriv [if constraintDir k then a else b] f x =
      evalJet a b f x (if constraintDir k then ju10 else ju01) := by
    have hf0 : f = jetDeriv a b 0 0 f := funext fun y ↦ (jetDeriv_zero_zero a b f y).symm
    cases hdir : constraintDir k
    · simp only [Bool.false_eq_true, ↓reduceIte, evalJet_ju01]
      conv_lhs => rw [hf0]
      exact jetDeriv_succ_right a b 0 0 (hf.of_le (by decide)) x
    · simp only [↓reduceIte, evalJet_ju10]
      conv_lhs => rw [hf0]
      exact jetDeriv_succ_left a b 0 0 f x
  rw [hf_dir, htr.2, ← constraintFluxPoly_eq_triple k]
  have hexp : (3 * p - 5 : ℝ) - 1 = 3 * p - 6 := by ring
  rw [hexp, constraintPoly_eq_flux_identity k p]
  simp only [evalJet_add, evalJet_mul, evalJet_C, evalJet_ju]

/-- Integration by parts over `ℝⁿ`: the integral of a first-order coordinate derivative
vanishes when both the function and its coordinate derivative are integrable. -/
theorem integral_coordinateDeriv_eq_zero {n : ℕ} (c : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_diff : ∀ x, DifferentiableAt ℝ g x)
    (hg_int : Integrable g volume)
    (hdg_int : Integrable (TauCeti.coordinateDeriv [c] g) volume) :
    ∫ x, TauCeti.coordinateDeriv [c] g x = 0 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single c 1
  have hderiv : ∀ x, TauCeti.coordinateDeriv [c] g x = (1 : ℝ) * fderiv ℝ g x e := fun x ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, one_mul]
  have hf0 : ∀ x, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x = 0 :=
    fun x ↦ (hasFDerivAt_const (1 : ℝ) x).fderiv
  simp_rw [hderiv]
  have hf'g : Integrable (fun x ↦ fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x e *
      g x) volume := by
    have hzero : (fun x ↦ fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x e * g x) =
        0 := funext fun x ↦ by simp only [hf0, zero_apply, zero_mul, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero (EuclideanSpace ℝ (Fin n)) ℝ volume
  have hfg' : Integrable (fun x ↦ (1 : ℝ) * fderiv ℝ g x e) volume := by
    simpa only [← hderiv] using hdg_int
  have hfg : Integrable (fun x ↦ (1 : ℝ) * g x) volume := by
    simpa only [one_mul] using hg_int
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ ↦ differentiableAt_const (1 : ℝ)) (fun x _ ↦ hg_diff x)]
  simp only [hf0, zero_apply, zero_mul, integral_zero, neg_zero]

/-- Every equational constraint `constraintPoly k p` is differentially homogeneous of degree `4`
and derivative order `4`. -/
theorem isDiffHomogeneous_constraintPoly (k : Fin 28) (p : ℝ) :
    IsDiffHomogeneous 4 4 (constraintPoly k p) := by
  fin_cases k <;>
    simp only [constraintPoly_def, ju_def, ju10_def, ju01_def, ju20_def, ju11_def, ju02_def,
      ju30_def, ju21_def, ju12_def, ju03_def, ju40_def, ju31_def, ju22_def, ju13_def, ju04_def]
  all_goals
    repeat first
      | refine IsDiffHomogeneous.add ?_ ?_
      | refine IsDiffHomogeneous.sub ?_ ?_
    all_goals
      exact dh_eq
        (by repeat first
          | apply IsDiffHomogeneous.mul
          | exact isDiffHomogeneous_C _
          | exact isDiffHomogeneous_X _)
        (by simp) (by simp)

/-- Every boundary flux polynomial `constraintFluxPoly k` is differentially homogeneous of degree
`3` and derivative order `3`. -/
theorem isDiffHomogeneous_constraintFluxPoly (k : Fin 28) :
    IsDiffHomogeneous 3 3 (constraintFluxPoly k) := by
  fin_cases k <;>
    simp only [constraintFluxPoly_def, ju_def, ju10_def, ju01_def, ju20_def, ju11_def, ju02_def,
      ju30_def, ju21_def, ju12_def, ju03_def]
  all_goals
    exact dh_eq
      (by repeat first
        | apply IsDiffHomogeneous.mul
        | exact isDiffHomogeneous_C _
        | exact isDiffHomogeneous_X _)
      (by simp) (by simp)

/-- Each of the 28 fourth-order equational constraints integrates to `0` against `f ^ (3p - 6)`
under `HasFourthOrderJetDecay p f`. -/
theorem integral_rpow_mul_constraint_eq_zero {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) (a b : Fin n) (k : Fin 28) :
    ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p) = 0 := by
  let c := if constraintDir k then a else b
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (f y) ^ (3 * p - 5) * evalJet a b f y (constraintFluxPoly k)
  have hcongr : (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p)) =
      TauCeti.coordinateDeriv [c] g :=
    funext fun x ↦ rpow_mul_constraintPoly_eq_coordinateDeriv hf hf_pos p a b k x
  rw [hcongr]
  refine integral_coordinateDeriv_eq_zero c
    (differentiableAt_rpow_mul_constraintFlux hf hf_pos p a b k)
    (hdecay.integrable_three a b (isDiffHomogeneous_constraintFluxPoly k)) ?_
  rw [← hcongr]
  exact hdecay.integrable_four a b (isDiffHomogeneous_constraintPoly k p)

end EquationalConstraints

section ReducedConstraints

/-- Reduced quadratic constraint polynomials `\widehat{R}_1, ..., \widehat{R}_9` indexed by
`i : Fin 9`. -/
def rHatPoly (i : Fin 9) (p : ℝ) : MvPolynomial (Fin 15) ℝ :=
  match i.val with
  | 0 => 2 * jm1 * jm5 + MvPolynomial.C (2 * (3 * p - 5) / 3) * jm4 * jm5
  | 1 => jm2 * jm6 + MvPolynomial.C ((3 * p - 5) / 3) * jm5 * jm6
  | 2 => -6 * jm3 * jm5 + MvPolynomial.C (2 * (5 - 3 * p)) * jm5 * jm6
  | 3 => MvPolynomial.C (3 * p - 5) * jm4 ^ 2 + 3 * jm1 * jm4
  | 4 => MvPolynomial.C (3 * p - 5) * jm6 ^ 2 + 3 * jm3 * jm6
  | 5 => MvPolynomial.C (3 * p - 5) * jm4 * jm5 + 3 * jm2 * jm4
  | 6 => MvPolynomial.C (3 * p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4
  | 7 =>
      jm1 * jm3 - jm2 ^ 2 + MvPolynomial.C ((9 * p - 12) / 2) * jm3 * jm4 +
        MvPolynomial.C ((9 * p ^ 2 - 27 * p + 20) / 2) * jm5 ^ 2
  | _ => jm1 * jm6 - jm3 * jm4

theorem rHatPoly_def (i : Fin 9) (p : ℝ) :
    rHatPoly i p = match i.val with
      | 0 => 2 * jm1 * jm5 + MvPolynomial.C (2 * (3 * p - 5) / 3) * jm4 * jm5
      | 1 => jm2 * jm6 + MvPolynomial.C ((3 * p - 5) / 3) * jm5 * jm6
      | 2 => -6 * jm3 * jm5 + MvPolynomial.C (2 * (5 - 3 * p)) * jm5 * jm6
      | 3 => MvPolynomial.C (3 * p - 5) * jm4 ^ 2 + 3 * jm1 * jm4
      | 4 => MvPolynomial.C (3 * p - 5) * jm6 ^ 2 + 3 * jm3 * jm6
      | 5 => MvPolynomial.C (3 * p - 5) * jm4 * jm5 + 3 * jm2 * jm4
      | 6 => MvPolynomial.C (3 * p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4
      | 7 =>
          jm1 * jm3 - jm2 ^ 2 + MvPolynomial.C ((9 * p - 12) / 2) * jm3 * jm4 +
            MvPolynomial.C ((9 * p ^ 2 - 27 * p + 20) / 2) * jm5 ^ 2
      | _ => jm1 * jm6 - jm3 * jm4 := rfl

/-- Reduced non-quadratic constraint polynomials `\widetilde{R}_1, ..., \widetilde{R}_{13}`
indexed by `i : Fin 13`. -/
def rTildePoly (i : Fin 13) (p : ℝ) : MvPolynomial (Fin 15) ℝ :=
  match i.val with
  | 0 =>
      ju ^ 3 * ju04 + MvPolynomial.C (3 - 3 * p) * jm1 ^ 2 +
        MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm4 ^ 2
  | 1 =>
      ju ^ 3 * ju13 + MvPolynomial.C (3 - 3 * p) * jm1 * jm2 +
        MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm4 * jm5
  | 2 =>
      ju ^ 3 * ju31 + MvPolynomial.C (3 - 3 * p) * jm2 * jm3 +
        MvPolynomial.C (-9 * p ^ 2 + 21 * p - 12) * jm3 * jm5
  | 3 =>
      ju ^ 3 * ju40 + MvPolynomial.C (3 - 3 * p) * jm3 ^ 2 +
        MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm6 ^ 2
  | 4 =>
      ju ^ 2 * ju01 * ju03 + jm1 ^ 2 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 ^ 2
  | 5 =>
      ju ^ 2 * ju01 * ju12 + jm1 * jm2 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 * jm5
  | 6 =>
      ju ^ 2 * ju01 * ju30 + jm2 * jm3 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm5 * jm6
  | 7 =>
      ju ^ 2 * ju10 * ju03 + jm1 * jm2 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 * jm5
  | 8 =>
      ju ^ 2 * ju10 * ju21 + jm2 * jm3 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm5 * jm6
  | 9 =>
      ju ^ 2 * ju10 * ju30 + jm3 ^ 2 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm6 ^ 2
  | 10 =>
      ju ^ 3 * ju22 + MvPolynomial.C (3 - 3 * p) * jm2 ^ 2 +
        MvPolynomial.C ((9 * p ^ 2 - 21 * p + 12) / 2) * jm3 * jm4 +
        MvPolynomial.C ((27 * p ^ 3 - 108 * p ^ 2 + 141 * p - 60) / 2) * jm5 ^ 2
  | 11 =>
      ju ^ 2 * ju01 * ju21 + jm2 ^ 2 + MvPolynomial.C ((4 - 3 * p) / 2) * jm3 * jm4 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 2) * jm5 ^ 2
  | _ =>
      ju ^ 2 * ju10 * ju12 + jm2 ^ 2 + MvPolynomial.C ((4 - 3 * p) / 2) * jm3 * jm4 +
        MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 2) * jm5 ^ 2

theorem rTildePoly_def (i : Fin 13) (p : ℝ) :
    rTildePoly i p = match i.val with
      | 0 =>
          ju ^ 3 * ju04 + MvPolynomial.C (3 - 3 * p) * jm1 ^ 2 +
            MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm4 ^ 2
      | 1 =>
          ju ^ 3 * ju13 + MvPolynomial.C (3 - 3 * p) * jm1 * jm2 +
            MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm4 * jm5
      | 2 =>
          ju ^ 3 * ju31 + MvPolynomial.C (3 - 3 * p) * jm2 * jm3 +
            MvPolynomial.C (-9 * p ^ 2 + 21 * p - 12) * jm3 * jm5
      | 3 =>
          ju ^ 3 * ju40 + MvPolynomial.C (3 - 3 * p) * jm3 ^ 2 +
            MvPolynomial.C (9 * p ^ 3 - 36 * p ^ 2 + 47 * p - 20) * jm6 ^ 2
      | 4 =>
          ju ^ 2 * ju01 * ju03 + jm1 ^ 2 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 ^ 2
      | 5 =>
          ju ^ 2 * ju01 * ju12 + jm1 * jm2 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 * jm5
      | 6 =>
          ju ^ 2 * ju01 * ju30 + jm2 * jm3 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm5 * jm6
      | 7 =>
          ju ^ 2 * ju10 * ju03 + jm1 * jm2 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm4 * jm5
      | 8 =>
          ju ^ 2 * ju10 * ju21 + jm2 * jm3 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm5 * jm6
      | 9 =>
          ju ^ 2 * ju10 * ju30 + jm3 ^ 2 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 3) * jm6 ^ 2
      | 10 =>
          ju ^ 3 * ju22 + MvPolynomial.C (3 - 3 * p) * jm2 ^ 2 +
            MvPolynomial.C ((9 * p ^ 2 - 21 * p + 12) / 2) * jm3 * jm4 +
            MvPolynomial.C ((27 * p ^ 3 - 108 * p ^ 2 + 141 * p - 60) / 2) * jm5 ^ 2
      | 11 =>
          ju ^ 2 * ju01 * ju21 + jm2 ^ 2 + MvPolynomial.C ((4 - 3 * p) / 2) * jm3 * jm4 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 2) * jm5 ^ 2
      | _ =>
          ju ^ 2 * ju10 * ju12 + jm2 ^ 2 + MvPolynomial.C ((4 - 3 * p) / 2) * jm3 * jm4 +
            MvPolynomial.C ((-9 * p ^ 2 + 27 * p - 20) / 2) * jm5 ^ 2 := rfl

/-- Explicit linear-combination coefficients expressing scaled `rHatPoly i p` in terms of
`constraintPoly k p`. -/
def rHatSpanCoeff (i : Fin 9) (p : ℝ) (k : Fin 28) : ℝ :=
  match i.val, k.val with
  | 0, 11 => -1
  | 0, 27 => 3
  | 1, 10 => 1
  | 2, 10 => 3
  | 2, 25 => -9
  | 3, 1 => 3
  | 4, 0 => 3
  | 5, 11 => 3
  | 6, 26 => 3
  | 7, 17 => 6 * (p - 1)
  | 7, 18 => -(6 * (p - 1))
  | 7, 26 => 3 * (p - 1) * (3 * p - 4)
  | 8, 12 => 3
  | 8, 26 => -3
  | _, _ => 0

theorem rHatSpanCoeff_def (i : Fin 9) (p : ℝ) (k : Fin 28) :
    rHatSpanCoeff i p k = match i.val, k.val with
      | 0, 11 => -1
      | 0, 27 => 3
      | 1, 10 => 1
      | 2, 10 => 3
      | 2, 25 => -9
      | 3, 1 => 3
      | 4, 0 => 3
      | 5, 11 => 3
      | 6, 26 => 3
      | 7, 17 => 6 * (p - 1)
      | 7, 18 => -(6 * (p - 1))
      | 7, 26 => 3 * (p - 1) * (3 * p - 4)
      | 8, 12 => 3
      | 8, 26 => -3
      | _, _ => 0 := rfl

/-- Explicit linear-combination coefficients expressing scaled `rTildePoly i p` in terms of
`constraintPoly k p`. -/
def rTildeSpanCoeff (i : Fin 13) (p : ℝ) (k : Fin 28) : ℝ :=
  match i.val, k.val with
  | 0, 1 => 3 * (3 * p - 4) * (p - 1)
  | 0, 9 => 3
  | 0, 24 => 3 * (3 - 3 * p)
  | 1, 7 => 3
  | 1, 11 => 3 * (3 * p - 4) * (p - 1)
  | 1, 21 => 3 * (3 - 3 * p)
  | 2, 3 => 3
  | 2, 14 => 3 * (3 - 3 * p)
  | 3, 0 => 3 * (3 * p - 4) * (p - 1)
  | 3, 2 => 3
  | 3, 13 => 3 * (3 - 3 * p)
  | 4, 1 => 4 - 3 * p
  | 4, 24 => 3
  | 5, 11 => 4 - 3 * p
  | 5, 21 => 3
  | 6, 10 => 4 - 3 * p
  | 6, 14 => 3
  | 6, 15 => 3
  | 6, 16 => -3
  | 7, 11 => 4 - 3 * p
  | 7, 21 => 3
  | 7, 22 => -3
  | 7, 23 => 3
  | 8, 10 => 4 - 3 * p
  | 8, 15 => 3
  | 9, 0 => 4 - 3 * p
  | 9, 13 => 3
  | 10, 5 => 6 * (p - 1)
  | 10, 18 => -(6 * (p - 1) * (3 * p - 3))
  | 10, 26 => 3 * (p - 1) * (3 * p - 3) * (3 * p - 4)
  | 11, 18 => 6 * (p - 1)
  | 11, 26 => -(3 * (p - 1) * (3 * p - 4))
  | 12, 20 => 6 * (p - 1)
  | 12, 26 => -(3 * (p - 1) * (3 * p - 4))
  | _, _ => 0

theorem rTildeSpanCoeff_def (i : Fin 13) (p : ℝ) (k : Fin 28) :
    rTildeSpanCoeff i p k = match i.val, k.val with
      | 0, 1 => 3 * (3 * p - 4) * (p - 1)
      | 0, 9 => 3
      | 0, 24 => 3 * (3 - 3 * p)
      | 1, 7 => 3
      | 1, 11 => 3 * (3 * p - 4) * (p - 1)
      | 1, 21 => 3 * (3 - 3 * p)
      | 2, 3 => 3
      | 2, 14 => 3 * (3 - 3 * p)
      | 3, 0 => 3 * (3 * p - 4) * (p - 1)
      | 3, 2 => 3
      | 3, 13 => 3 * (3 - 3 * p)
      | 4, 1 => 4 - 3 * p
      | 4, 24 => 3
      | 5, 11 => 4 - 3 * p
      | 5, 21 => 3
      | 6, 10 => 4 - 3 * p
      | 6, 14 => 3
      | 6, 15 => 3
      | 6, 16 => -3
      | 7, 11 => 4 - 3 * p
      | 7, 21 => 3
      | 7, 22 => -3
      | 7, 23 => 3
      | 8, 10 => 4 - 3 * p
      | 8, 15 => 3
      | 9, 0 => 4 - 3 * p
      | 9, 13 => 3
      | 10, 5 => 6 * (p - 1)
      | 10, 18 => -(6 * (p - 1) * (3 * p - 3))
      | 10, 26 => 3 * (p - 1) * (3 * p - 3) * (3 * p - 4)
      | 11, 18 => 6 * (p - 1)
      | 11, 26 => -(3 * (p - 1) * (3 * p - 4))
      | 12, 20 => 6 * (p - 1)
      | 12, 26 => -(3 * (p - 1) * (3 * p - 4))
      | _, _ => 0 := rfl

private lemma sum_fin28_apply {M : Type*} [AddCommMonoid M] (g : Fin 28 → M) :
    ∑ k : Fin 28, g k =
      g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + (g ⟨2, by decide⟩ + (g ⟨3, by decide⟩ +
      (g ⟨4, by decide⟩ + (g ⟨5, by decide⟩ + (g ⟨6, by decide⟩ + (g ⟨7, by decide⟩ +
      (g ⟨8, by decide⟩ + (g ⟨9, by decide⟩ + (g ⟨10, by decide⟩ + (g ⟨11, by decide⟩ +
      (g ⟨12, by decide⟩ + (g ⟨13, by decide⟩ + (g ⟨14, by decide⟩ + (g ⟨15, by decide⟩ +
      (g ⟨16, by decide⟩ + (g ⟨17, by decide⟩ + (g ⟨18, by decide⟩ + (g ⟨19, by decide⟩ +
      (g ⟨20, by decide⟩ + (g ⟨21, by decide⟩ + (g ⟨22, by decide⟩ + (g ⟨23, by decide⟩ +
      (g ⟨24, by decide⟩ + (g ⟨25, by decide⟩ + (g ⟨26, by decide⟩ +
        g ⟨27, by decide⟩)))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma three_smul_C_div_three (x : ℝ) :
    (3 : ℝ) • (MvPolynomial.C (x / 3) : MvPolynomial (Fin 15) ℝ) = MvPolynomial.C x := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
  congr 1
  ring

private lemma six_mul_sub_one_smul_C_div_two (p x : ℝ) :
    (6 * (p - 1)) • (MvPolynomial.C (x / 2) : MvPolynomial (Fin 15) ℝ) =
      MvPolynomial.C (3 * (p - 1) * x) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
  congr 1
  ring

private lemma rHatPoly_in_span_seven (p : ℝ) :
    (6 * (p - 1)) • rHatPoly ⟨7, by decide⟩ p =
      ∑ k : Fin 28, rHatSpanCoeff ⟨7, by decide⟩ p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  simp only [rHatSpanCoeff_def, zero_smul, add_zero, zero_add]
  simp only [rHatPoly_def, constraintPoly_def, jm1_def, jm2_def, jm3_def, jm4_def, jm5_def]
  simp only [smul_add, smul_sub, ← smul_mul_assoc, six_mul_sub_one_smul_C_div_two]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
    MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
    MvPolynomial.C_1, map_ofNat]
  ring

private lemma rHatPoly_in_span_ne (i : Fin 9) (p : ℝ) (hi : i ≠ 7) :
    (3 : ℝ) • rHatPoly i p =
      ∑ k : Fin 28, rHatSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  on_goal 8 => exact absurd rfl hi
  all_goals
    simp only [rHatSpanCoeff_def, zero_smul, add_zero]
    (try simp only [zero_add])
    simp only [rHatPoly_def, constraintPoly_def]
    (try simp only [jm1_def]); (try simp only [jm2_def]); (try simp only [jm3_def])
    (try simp only [jm4_def]); (try simp only [jm5_def]); (try simp only [jm6_def])
    (try simp only [smul_add])
    simp only [smul_sub, ← smul_mul_assoc]
    (try simp only [three_smul_C_div_three])
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    (try simp only [MvPolynomial.C_sub])
    (try simp only [MvPolynomial.C_neg])
    simp only [MvPolynomial.C_mul]
    (try simp only [MvPolynomial.C_sub])
    (try simp only [MvPolynomial.C_mul])
    (try simp only [MvPolynomial.C_1])
    simp only [map_ofNat]
    ring

/-- Every reduced quadratic constraint polynomial `rHatPoly i p` (scaled by `3` for `i ≠ 7` and
by `6 * (p - 1)` for `i = 7`) equals an explicit linear combination of `constraintPoly k p`. -/
theorem rHatPoly_in_span (i : Fin 9) (p : ℝ) :
    (if i = 7 then 6 * (p - 1) else 3) • rHatPoly i p =
      ∑ k : Fin 28, rHatSpanCoeff i p k • constraintPoly k p := by
  by_cases hi : i = 7
  · subst hi
    exact rHatPoly_in_span_seven p
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact rHatPoly_in_span_ne i p hi

private lemma rTildePoly_in_span_0_1 (i : Fin 13) (p : ℝ) (hi : i.val < 2) :
    (3 : ℝ) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  any_goals (exfalso; simp only at *; omega)
  all_goals
    simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
    simp only [rTildePoly_def, constraintPoly_def, jm1_def, jm4_def]
    (try simp only [jm2_def]); (try simp only [jm5_def])
    simp only [smul_add, smul_sub, ← smul_mul_assoc]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
      MvPolynomial.C_sub, MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_1,
      map_ofNat]
    ring

private lemma rTildePoly_in_span_2_3 (i : Fin 13) (p : ℝ)
    (hi2 : ¬ i.val < 2) (hi4 : i.val < 4) :
    (3 : ℝ) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  any_goals (exfalso; simp only at *; omega)
  all_goals
    simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
    simp only [rTildePoly_def, constraintPoly_def, jm3_def]
    (try simp only [jm2_def]); (try simp only [jm5_def]); (try simp only [jm6_def])
    simp only [smul_add, smul_sub, ← smul_mul_assoc]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
      MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
      MvPolynomial.C_1, map_ofNat]
    ring

private lemma rTildePoly_in_span_4_6 (i : Fin 13) (p : ℝ)
    (hi4 : ¬ i.val < 4) (hi7 : i.val < 7) :
    (3 : ℝ) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  any_goals (exfalso; simp only at *; omega)
  all_goals
    simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
    simp only [rTildePoly_def, constraintPoly_def]
    (try simp only [jm1_def]); (try simp only [jm2_def]); (try simp only [jm3_def])
    (try simp only [jm4_def]); (try simp only [jm5_def]); (try simp only [jm6_def])
    simp only [smul_add, smul_sub, ← smul_mul_assoc, three_smul_C_div_three]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
      MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
      map_ofNat]
    ring

private lemma rTildePoly_in_span_7_9 (i : Fin 13) (p : ℝ)
    (hi7 : ¬ i.val < 7) (hi10 : i.val < 10) :
    (3 : ℝ) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  any_goals (exfalso; simp only at *; omega)
  all_goals
    simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
    simp only [rTildePoly_def, constraintPoly_def]
    (try simp only [jm1_def]); (try simp only [jm2_def]); (try simp only [jm3_def])
    (try simp only [jm4_def]); (try simp only [jm5_def]); (try simp only [jm6_def])
    simp only [smul_add, smul_sub, ← smul_mul_assoc, three_smul_C_div_three]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
      MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
      map_ofNat]
    ring

private lemma rTildePoly_in_span_10 (p : ℝ) :
    (6 * (p - 1)) • rTildePoly ⟨10, by decide⟩ p =
      ∑ k : Fin 28, rTildeSpanCoeff ⟨10, by decide⟩ p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
  simp only [rTildePoly_def, constraintPoly_def, jm2_def, jm3_def, jm4_def, jm5_def]
  simp only [smul_add, smul_sub, ← smul_mul_assoc, six_mul_sub_one_smul_C_div_two]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
    MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
    MvPolynomial.C_1, map_ofNat]
  ring

private lemma rTildePoly_in_span_11_12 (i : Fin 13) (p : ℝ) (hi : ¬ i.val < 11) :
    (6 * (p - 1)) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  rw [sum_fin28_apply]
  fin_cases i
  any_goals (exfalso; simp only at *; omega)
  all_goals
    simp only [rTildeSpanCoeff_def, zero_smul, add_zero, zero_add]
    simp only [rTildePoly_def, constraintPoly_def, jm2_def, jm3_def, jm4_def, jm5_def]
    simp only [smul_add, smul_sub, ← smul_mul_assoc, six_mul_sub_one_smul_C_div_two]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_add,
      MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_pow,
      MvPolynomial.C_1, map_ofNat]
    ring

/-- Every reduced non-quadratic constraint polynomial `rTildePoly i p` (scaled by `3` for
`i < 10` and by `6 * (p - 1)` for `10 ≤ i`) equals an explicit linear combination of
`constraintPoly k p`. -/
theorem rTildePoly_in_span (i : Fin 13) (p : ℝ) :
    (if i.val < 10 then 3 else 6 * (p - 1)) • rTildePoly i p =
      ∑ k : Fin 28, rTildeSpanCoeff i p k • constraintPoly k p := by
  by_cases hi2 : i.val < 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.val < 10) h]
    exact rTildePoly_in_span_0_1 i p hi2
  · by_cases hi4 : i.val < 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.val < 10) h]
      exact rTildePoly_in_span_2_3 i p hi2 hi4
    · by_cases hi7 : i.val < 7
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.val < 10) h]
        exact rTildePoly_in_span_4_6 i p hi4 hi7
      · by_cases hi10 : i.val < 10
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi10 h]
          exact rTildePoly_in_span_7_9 i p hi7 hi10
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi10]
          by_cases hi11 : i.val < 11
          · have hi_eq : i = ⟨10, by decide⟩ := Fin.ext (by dsimp; omega)
            subst hi_eq
            exact rTildePoly_in_span_10 p
          · exact rTildePoly_in_span_11_12 i p hi11

private lemma evalJet_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : ι → MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (∑ k ∈ s, P k) = ∑ k ∈ s, evalJet a b f x (P k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalJet_def]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, evalJet_add, ih]

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ k ∈ s, Integrable (g k) μ) :
    ∫ x, ∑ k ∈ s, g k x ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [integral_add (hg k (Finset.mem_insert_self k s))
      (integrable_sum_finset s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma integrable_rpow_mul_of_span {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdecay : HasFourthOrderJetDecay p f)
    (a b : Fin n) {P : MvPolynomial (Fin 15) ℝ} {c : ℝ} (hc : c ≠ 0)
    {coeff : Fin 28 → ℝ}
    (hspan : c • P = ∑ k : Fin 28, coeff k • constraintPoly k p) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x P) volume := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x P) =
      fun x ↦ c⁻¹ * ∑ k : Fin 28,
        coeff k * ((f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p)) := by
    funext x
    have hval : c * evalJet a b f x P =
        ∑ k : Fin 28, coeff k * evalJet a b f x (constraintPoly k p) := by
      have := congr_arg (evalJet a b f x) hspan
      simpa only [evalJet_smul, evalJet_sum] using this
    calc
      (f x) ^ (3 * p - 6) * evalJet a b f x P
          = c⁻¹ * (c * ((f x) ^ (3 * p - 6) * evalJet a b f x P)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ * ((f x) ^ (3 * p - 6) * (c * evalJet a b f x P)) := by ring
      _ = c⁻¹ * ((f x) ^ (3 * p - 6) *
            ∑ k : Fin 28, coeff k * evalJet a b f x (constraintPoly k p)) := by rw [hval]
      _ = c⁻¹ * ∑ k : Fin 28,
            coeff k * ((f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p)) := by
            rw [Finset.mul_sum]
            refine congr_arg (c⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hrew]
  refine Integrable.const_mul (integrable_sum_finset Finset.univ _ fun k _ ↦ ?_) c⁻¹
  exact (hdecay.integrable_four a b (isDiffHomogeneous_constraintPoly k p)).const_mul (coeff k)

private lemma integral_rpow_mul_eq_zero_of_span {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) (a b : Fin n) {P : MvPolynomial (Fin 15) ℝ}
    {c : ℝ} (hc : c ≠ 0) {coeff : Fin 28 → ℝ}
    (hspan : c • P = ∑ k : Fin 28, coeff k • constraintPoly k p) :
    ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x P = 0 := by
  have hmul : c * ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x P = 0 := by
    rw [← integral_const_mul]
    have hrew : (fun x ↦ c * ((f x) ^ (3 * p - 6) * evalJet a b f x P)) =
        fun x ↦ ∑ k : Fin 28,
          coeff k * ((f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p)) := by
      funext x
      have hval : c * evalJet a b f x P =
          ∑ k : Fin 28, coeff k * evalJet a b f x (constraintPoly k p) := by
        have := congr_arg (evalJet a b f x) hspan
        simpa only [evalJet_smul, evalJet_sum] using this
      calc
        c * ((f x) ^ (3 * p - 6) * evalJet a b f x P)
            = (f x) ^ (3 * p - 6) * (c * evalJet a b f x P) := by ring
        _ = (f x) ^ (3 * p - 6) *
              ∑ k : Fin 28, coeff k * evalJet a b f x (constraintPoly k p) := by rw [hval]
        _ = ∑ k : Fin 28,
              coeff k * ((f x) ^ (3 * p - 6) * evalJet a b f x (constraintPoly k p)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, integral_sum_finset Finset.univ _ fun k _ ↦
      (hdecay.integrable_four a b (isDiffHomogeneous_constraintPoly k p)).const_mul (coeff k)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_rpow_mul_constraint_eq_zero hf hf_pos hdecay a b k, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hc

/-- Integrability of `x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly i p)` under
`HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integrable_rpow_mul_rHat {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdecay : HasFourthOrderJetDecay p f)
    (a b : Fin n) (i : Fin 9) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly i p)) volume := by
  have hc : (if i = 7 then 6 * (p - 1) else 3) ≠ 0 := by
    split_ifs
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
    · norm_num
  exact integrable_rpow_mul_of_span hdecay a b hc (rHatPoly_in_span i p)

/-- Integrability of `x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly i p)` under
`HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integrable_rpow_mul_rTilde {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdecay : HasFourthOrderJetDecay p f)
    (a b : Fin n) (i : Fin 13) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly i p)) volume := by
  have hc : (if i.val < 10 then 3 else 6 * (p - 1)) ≠ 0 := by
    split_ifs
    · norm_num
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
  exact integrable_rpow_mul_of_span hdecay a b hc (rTildePoly_in_span i p)

/-- Each reduced quadratic constraint polynomial `rHatPoly i p` integrates to `0` against
`f ^ (3p - 6)` under `HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integral_rpow_mul_rHat_eq_zero {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) (a b : Fin n) (i : Fin 9) :
    ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly i p) = 0 := by
  have hc : (if i = 7 then 6 * (p - 1) else 3) ≠ 0 := by
    split_ifs
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
    · norm_num
  exact integral_rpow_mul_eq_zero_of_span hf hf_pos hdecay a b hc (rHatPoly_in_span i p)

/-- Each reduced non-quadratic constraint polynomial `rTildePoly i p` integrates to `0` against
`f ^ (3p - 6)` under `HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integral_rpow_mul_rTilde_eq_zero {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) (a b : Fin n) (i : Fin 13) :
    ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly i p) = 0 := by
  have hc : (if i.val < 10 then 3 else 6 * (p - 1)) ≠ 0 := by
    split_ifs
    · norm_num
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)
  exact integral_rpow_mul_eq_zero_of_span hf hf_pos hdecay a b hc (rTildePoly_in_span i p)

end ReducedConstraints

end Papers.arxiv_2103_06650
