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

public import Papers.arxiv_2103_06650.Constraints

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Hessian Trace Inequality and Reduction to a Binary Quadratic Form

Algebraic and integral reduction of the fourth-order differential density `e2nDensity` to a
2-by-2 quadratic form in `m_2 = u u_{1,1}` and `m_5 = u_{1,0} u_{0,1}`:
- Hessian trace inequality jet polynomial `i1JetPoly`, pointwise term `i1Term`, total density
  `i1Total`, jet identification `i1Term_eq_evalJet`, and pointwise nonnegativity `i1Total_nonneg`
  via `InformationTheory.bochner_hessian_quad_nonneg`.
- Symmetrized fourth-order form `lJetPoly`, reduced form `lHatJetPoly`, elimination multiplier
  `p7Coeff`, polynomial reduction identities `lJetPoly_sub_constraints_eq_lHatJetPoly` and
  `lHatJetPoly_add_p7_rHat7`, and Savaré–Toscani vanishing `lHatJetPoly_at_barenblattMu_theta1`.
- Nonnegativity of the binary quadratic form from minor/discriminant parameters
  (`evalJet_quadForm_nonneg_of_s1_s2_s3`), pointwise nonnegativity of the reduced polynomial
  (`evalJet_lHatJetPoly_nonneg_of_quadForm`), symmetric sum identity `evalJet_lJetPoly_symm_sum`,
  and whole-space integral nonnegativity `e2n_integral_nonneg_of_quadForm` and
  `e2n_integral_nonneg_of_s1_s2_s3`.

## Main declarations

- `Papers.arxiv_2103_06650.i1JetPoly`, `Papers.arxiv_2103_06650.isDiffHomogeneous_i1JetPoly`,
  `Papers.arxiv_2103_06650.i1Term`, `Papers.arxiv_2103_06650.i1Total`,
  `Papers.arxiv_2103_06650.i1Term_eq_evalJet`, `Papers.arxiv_2103_06650.i1Total_nonneg`,
  `Papers.arxiv_2103_06650.integrable_rpow_mul_i1Total`.
- `Papers.arxiv_2103_06650.lJetPoly`, `Papers.arxiv_2103_06650.lHatJetPoly`,
  `Papers.arxiv_2103_06650.p7Coeff`, `Papers.arxiv_2103_06650.quadReductionConstraintPoly`,
  `Papers.arxiv_2103_06650.lJetPoly_sub_constraints_eq_lHatJetPoly`,
  `Papers.arxiv_2103_06650.lJetPoly_add_constraint_eq_lHat_add_p7`,
  `Papers.arxiv_2103_06650.lHatJetPoly_add_p7_rHat7`,
  `Papers.arxiv_2103_06650.lHatJetPoly_at_barenblattMu_theta1`.
- `Papers.arxiv_2103_06650.evalJet_quadForm_nonneg_of_s1_s2_s3`,
  `Papers.arxiv_2103_06650.evalJet_lHatJetPoly_nonneg_of_quadForm`,
  `Papers.arxiv_2103_06650.evalJet_lJetPoly_symm_sum`,
  `Papers.arxiv_2103_06650.integrable_rpow_mul_quadReductionConstraint`,
  `Papers.arxiv_2103_06650.integral_rpow_mul_quadReductionConstraint_eq_zero`,
  `Papers.arxiv_2103_06650.e2n_integral_nonneg_of_quadForm`,
  `Papers.arxiv_2103_06650.e2n_integral_nonneg_of_s1_s2_s3`.

## Source correspondence

- `arXiv:2103.06650v1`, Section 3.1, `\eqref{eq-nc1}` and `\eqref{eq-Lab}`: `i1JetPoly`, `i1Term`,
  `i1Total`, `i1Term_eq_evalJet`, `i1Total_nonneg`, `lJetPoly`.
- `arXiv:2103.06650v1`, Section 3.2, `\eqref{2.12a}` and `\eqref{eq-or1}`: `lHatJetPoly`,
  `p7Coeff`, `lJetPoly_sub_constraints_eq_lHatJetPoly`, `lHatJetPoly_add_p7_rHat7`,
  `evalJet_quadForm_nonneg_of_s1_s2_s3`, `e2n_integral_nonneg_of_s1_s2_s3`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory InformationTheory
open scoped ContDiff

namespace Papers.arxiv_2103_06650

section HessianTraceInequality

/-- Hessian trace inequality jet polynomial `I_{1,a,b}` in the 15 jet variables. -/
def i1JetPoly (n : ℕ) (p : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C ((p - 1) ^ 2) *
    ((jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2 -
      MvPolynomial.C (1 / (n : ℝ)) *
        (jm3 + MvPolynomial.C (p - 2) * jm6) *
        (jm1 + MvPolynomial.C (p - 2) * jm4))

theorem i1JetPoly_def (n : ℕ) (p : ℝ) :
    i1JetPoly n p =
      MvPolynomial.C ((p - 1) ^ 2) *
        ((jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2 -
          MvPolynomial.C (1 / (n : ℝ)) *
            (jm3 + MvPolynomial.C (p - 2) * jm6) *
            (jm1 + MvPolynomial.C (p - 2) * jm4)) := rfl

/-- `i1JetPoly n p` is differentially homogeneous of degree `4` and derivative order `4`. -/
theorem isDiffHomogeneous_i1JetPoly (n : ℕ) (p : ℝ) :
    IsDiffHomogeneous 4 4 (i1JetPoly n p) := by
  rw [i1JetPoly_def]
  have h25 : IsDiffHomogeneous 2 2 (jm2 + MvPolynomial.C (p - 2) * jm5) :=
    isDiffHomogeneous_jm2.add (isDiffHomogeneous_jm5.C_mul _)
  have h36 : IsDiffHomogeneous 2 2 (jm3 + MvPolynomial.C (p - 2) * jm6) :=
    isDiffHomogeneous_jm3.add (isDiffHomogeneous_jm6.C_mul _)
  have h14 : IsDiffHomogeneous 2 2 (jm1 + MvPolynomial.C (p - 2) * jm4) :=
    isDiffHomogeneous_jm1.add (isDiffHomogeneous_jm4.C_mul _)
  have hsq : IsDiffHomogeneous 4 4 ((jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2) :=
    h25.pow 2
  have hprod : IsDiffHomogeneous 4 4
      (MvPolynomial.C (1 / (n : ℝ)) * (jm3 + MvPolynomial.C (p - 2) * jm6) *
        (jm1 + MvPolynomial.C (p - 2) * jm4)) :=
    (h36.C_mul _).mul h14
  exact (hsq.sub hprod).C_mul _

/-- Pointwise Hessian trace inequality term `I_{1,a,b}(f)(x)` for coordinates `a` and `b`. -/
def i1Term {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) : ℝ :=
  (f x) ^ (6 - 2 * p) *
    ((TauCeti.coordinateDeriv [a, b] (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 -
      (1 / (n : ℝ)) *
        TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ (p - 1)) x *
        TauCeti.coordinateDeriv [b, b] (fun y ↦ (f y) ^ (p - 1)) x)

theorem i1Term_def {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    i1Term p f x a b =
      (f x) ^ (6 - 2 * p) *
        ((TauCeti.coordinateDeriv [a, b] (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 -
          (1 / (n : ℝ)) *
            TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ (p - 1)) x *
            TauCeti.coordinateDeriv [b, b] (fun y ↦ (f y) ^ (p - 1)) x) := rfl

/-- Total Hessian trace inequality density `I_1(f)(x) = ∑_{a,b} I_{1,a,b}(f)(x)`. -/
def i1Total {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, i1Term p f x a b

theorem i1Total_def {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    i1Total p f x = ∑ a : Fin n, ∑ b : Fin n, i1Term p f x a b := rfl

private lemma coordinateDeriv_single_rpow {n : ℕ} (p : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (d : Fin n) :
    TauCeti.coordinateDeriv [d] (fun y ↦ (f y) ^ (p - 1)) =
      fun y ↦ (p - 1) * ((f y) ^ (p - 2) * TauCeti.coordinateDeriv [d] f y) := by
  funext y
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hf_diff : DifferentiableAt ℝ f y := (hf.differentiable (by decide)) y
  have hpow : HasFDerivAt (fun z ↦ (f z) ^ (p - 1))
      (((p - 1) * (f y) ^ ((p - 1) - 1)) • fderiv ℝ f y) y :=
    hf_diff.hasFDerivAt.rpow_const (Or.inl (hf_pos y).ne')
  rw [hpow.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [show (p - 1 : ℝ) - 1 = p - 2 by ring]
  ring

private lemma coordinateDeriv_pair_rpow {n : ℕ} (p : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (c d : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [c, d] (fun y ↦ (f y) ^ (p - 1)) x =
      (p - 1) * (f x) ^ (p - 3) *
        (f x * TauCeti.coordinateDeriv [c, d] f x +
          (p - 2) * TauCeti.coordinateDeriv [c] f x * TauCeti.coordinateDeriv [d] f x) := by
  have hfirst : TauCeti.coordinateDeriv [d] (fun y ↦ (f y) ^ (p - 1)) =
      fun y ↦ (p - 1) * ((f y) ^ (p - 2) * TauCeti.coordinateDeriv [d] f y) :=
    coordinateDeriv_single_rpow p hf hf_pos d
  rw [TauCeti.coordinateDeriv_cons, hfirst]
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)) x
  have hd_diff : DifferentiableAt ℝ (TauCeti.coordinateDeriv [d] f) x := by
    refine (hf.coordinateDeriv_of_le [d] ?_).differentiable one_ne_zero x
    simp only [List.length_singleton]
    exact_mod_cast (by omega : 1 + 1 ≤ 4)
  have hpow : HasFDerivAt (fun y ↦ (f y) ^ (p - 2))
      (((p - 2) * (f x) ^ ((p - 2) - 1)) • fderiv ℝ f x) x :=
    hf_diff.hasFDerivAt.rpow_const (Or.inl (hf_pos x).ne')
  have hmul :
      HasFDerivAt (fun y ↦ (p - 1) * ((f y) ^ (p - 2) * TauCeti.coordinateDeriv [d] f y))
        ((p - 1) •
          ((f x) ^ (p - 2) • fderiv ℝ (TauCeti.coordinateDeriv [d] f) x +
            TauCeti.coordinateDeriv [d] f x •
              (((p - 2) * (f x) ^ ((p - 2) - 1)) • fderiv ℝ f x))) x :=
    (hpow.mul hd_diff.hasFDerivAt).const_mul (p - 1)
  rw [hmul.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have hcd : fderiv ℝ (TauCeti.coordinateDeriv [d] f) x (EuclideanSpace.single c 1) =
      TauCeti.coordinateDeriv [c, d] f x :=
    (TauCeti.coordinateDeriv_cons c [d] f x).symm
  have hc : fderiv ℝ f x (EuclideanSpace.single c 1) = TauCeti.coordinateDeriv [c] f x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hcd, hc, show (p - 2 : ℝ) - 1 = p - 3 by ring,
    show (p - 2 : ℝ) = (p - 3) + 1 by ring, Real.rpow_add_one (hf_pos x).ne']
  ring

/-- Pointwise equality between the Hessian trace inequality term `i1Term p f x a b` and the
evaluation of `i1JetPoly n p` on the 15-variable jet of `f` at `x`. -/
theorem i1Term_eq_evalJet {n : ℕ} {p : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (a b : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    i1Term p f x a b = evalJet a b f x (i1JetPoly n p) := by
  rw [i1Term_def, i1JetPoly_def,
    coordinateDeriv_pair_rpow p hf hf_pos a b x,
    coordinateDeriv_pair_rpow p hf hf_pos a a x,
    coordinateDeriv_pair_rpow p hf hf_pos b b x]
  simp only [evalJet_mul, evalJet_sub, evalJet_pow, evalJet_add, evalJet_C,
    evalJet_jm1, evalJet_jm2, evalJet_jm3, evalJet_jm4, evalJet_jm5, evalJet_jm6]
  have h10 : jetDeriv a b 1 0 f x = TauCeti.coordinateDeriv [a] f x := by
    rw [jetDeriv_def]
    rfl
  have h01 : jetDeriv a b 0 1 f x = TauCeti.coordinateDeriv [b] f x := by
    rw [jetDeriv_def]
    rfl
  have h20 : jetDeriv a b 2 0 f x = TauCeti.coordinateDeriv [a, a] f x := by
    rw [jetDeriv_def]
    rfl
  have h11 : jetDeriv a b 1 1 f x = TauCeti.coordinateDeriv [a, b] f x := by
    rw [jetDeriv_def]
    rfl
  have h02 : jetDeriv a b 0 2 f x = TauCeti.coordinateDeriv [b, b] f x := by
    rw [jetDeriv_def]
    rfl
  rw [h10, h01, h20, h11, h02]
  have hpow : (f x) ^ (6 - 2 * p) * ((f x) ^ (p - 3) * (f x) ^ (p - 3)) = 1 := by
    rw [← Real.rpow_add (hf_pos x), ← Real.rpow_add (hf_pos x),
      show (6 - 2 * p) + ((p - 3) + (p - 3)) = 0 by ring, Real.rpow_zero]
  calc
    (f x) ^ (6 - 2 * p) *
        (((p - 1) * (f x) ^ (p - 3) *
            (f x * TauCeti.coordinateDeriv [a, b] f x +
              (p - 2) * TauCeti.coordinateDeriv [a] f x * TauCeti.coordinateDeriv [b] f x)) ^ 2 -
          1 / (n : ℝ) *
            ((p - 1) * (f x) ^ (p - 3) *
              (f x * TauCeti.coordinateDeriv [a, a] f x +
                (p - 2) * TauCeti.coordinateDeriv [a] f x * TauCeti.coordinateDeriv [a] f x)) *
            ((p - 1) * (f x) ^ (p - 3) *
              (f x * TauCeti.coordinateDeriv [b, b] f x +
                (p - 2) * TauCeti.coordinateDeriv [b] f x * TauCeti.coordinateDeriv [b] f x)))
        = ((f x) ^ (6 - 2 * p) * ((f x) ^ (p - 3) * (f x) ^ (p - 3))) *
            ((p - 1) ^ 2 *
              ((f x * TauCeti.coordinateDeriv [a, b] f x +
                  (p - 2) * (TauCeti.coordinateDeriv [a] f x *
                    TauCeti.coordinateDeriv [b] f x)) ^ 2 -
                1 / (n : ℝ) *
                  (f x * TauCeti.coordinateDeriv [a, a] f x +
                    (p - 2) * TauCeti.coordinateDeriv [a] f x ^ 2) *
                  (f x * TauCeti.coordinateDeriv [b, b] f x +
                    (p - 2) * TauCeti.coordinateDeriv [b] f x ^ 2))) := by ring
    _ = 1 *
          ((p - 1) ^ 2 *
            ((f x * TauCeti.coordinateDeriv [a, b] f x +
                (p - 2) * (TauCeti.coordinateDeriv [a] f x *
                  TauCeti.coordinateDeriv [b] f x)) ^ 2 -
              1 / (n : ℝ) *
                (f x * TauCeti.coordinateDeriv [a, a] f x +
                  (p - 2) * TauCeti.coordinateDeriv [a] f x ^ 2) *
                (f x * TauCeti.coordinateDeriv [b, b] f x +
                  (p - 2) * TauCeti.coordinateDeriv [b] f x ^ 2))) := by rw [hpow]
    _ = (p - 1) ^ 2 *
          ((f x * TauCeti.coordinateDeriv [a, b] f x +
              (p - 2) * (TauCeti.coordinateDeriv [a] f x *
                TauCeti.coordinateDeriv [b] f x)) ^ 2 -
            1 / (n : ℝ) *
              (f x * TauCeti.coordinateDeriv [a, a] f x +
                (p - 2) * TauCeti.coordinateDeriv [a] f x ^ 2) *
              (f x * TauCeti.coordinateDeriv [b, b] f x +
                (p - 2) * TauCeti.coordinateDeriv [b] f x ^ 2)) := by ring

/-- Pointwise nonnegativity of the total Hessian trace inequality density `i1Total p f x` for
`1 ≤ n` and `0 ≤ f x`, deduced from `InformationTheory.bochner_hessian_quad_nonneg`. -/
theorem i1Total_nonneg {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : 0 ≤ f x) :
    0 ≤ i1Total p f x := by
  rw [i1Total_def]
  let H : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n ↦ TauCeti.coordinateDeriv [i, j] (fun y ↦ (f y) ^ (p - 1)) x
  have hboch := InformationTheory.bochner_hessian_quad_nonneg hn
    (le_rfl : sobolevThresholdExponent n ≤ sobolevThresholdExponent n) H
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : sobolevThresholdExponent n - 1 = -(1 / (n : ℝ)) := by
    rw [sobolevThresholdExponent_of_ne_zero (by omega)]
    field_simp [hn0]
    ring
  have htr : (Matrix.trace H) ^ 2 = ∑ a : Fin n, ∑ b : Fin n, H a a * H b b := by
    change (∑ a : Fin n, H a a) ^ 2 = ∑ a : Fin n, ∑ b : Fin n, H a a * H b b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have hsum_eq :
      ∑ a : Fin n, ∑ b : Fin n,
        ((TauCeti.coordinateDeriv [a, b] (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 -
          (1 / (n : ℝ)) *
            TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ (p - 1)) x *
            TauCeti.coordinateDeriv [b, b] (fun y ↦ (f y) ^ (p - 1)) x) =
        (∑ i : Fin n, ∑ j : Fin n, H i j ^ 2) +
          (sobolevThresholdExponent n - 1) * (Matrix.trace H) ^ 2 := by
    rw [hcoeff, htr, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [H, Matrix.of_apply]
    ring
  have hinner : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      ((TauCeti.coordinateDeriv [a, b] (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 -
        (1 / (n : ℝ)) *
          TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ (p - 1)) x *
          TauCeti.coordinateDeriv [b, b] (fun y ↦ (f y) ^ (p - 1)) x) :=
    hsum_eq ▸ hboch
  have hfactor :
      ∑ a : Fin n, ∑ b : Fin n, i1Term p f x a b =
        (f x) ^ (6 - 2 * p) *
          ∑ a : Fin n, ∑ b : Fin n,
            ((TauCeti.coordinateDeriv [a, b] (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 -
              (1 / (n : ℝ)) *
                TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ (p - 1)) x *
                TauCeti.coordinateDeriv [b, b] (fun y ↦ (f y) ^ (p - 1)) x) := by
    simp_rw [i1Term_def, ← Finset.mul_sum]
  rw [hfactor]
  exact mul_nonneg (Real.rpow_nonneg hx _) hinner

end HessianTraceInequality

section PolynomialReduction

/-- Symmetrized fourth-order differential jet polynomial
`L_{a,b} = (T_{a,b} + T_{b,a}) / (p - 1) + c_1 (I_{1,a,b} + I_{1,b,a})`. -/
def lJetPoly (n : ℕ) (p μ c1 : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C (1 / (p - 1)) * (tJetPoly n p μ + swapJet (tJetPoly n p μ)) +
    MvPolynomial.C c1 * (i1JetPoly n p + swapJet (i1JetPoly n p))

theorem lJetPoly_def (n : ℕ) (p μ c1 : ℝ) :
    lJetPoly n p μ c1 =
      MvPolynomial.C (1 / (p - 1)) * (tJetPoly n p μ + swapJet (tJetPoly n p μ)) +
        MvPolynomial.C c1 * (i1JetPoly n p + swapJet (i1JetPoly n p)) := rfl

/-- Reduced quadratic jet polynomial `\widehat{L}_{a,b}` after eliminating higher-order
derivatives and non-diagonal quadratic monomials. -/
def lHatJetPoly (n : ℕ) (p μ c1 : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C (2 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * jm2 ^ 2 +
    MvPolynomial.C (5 * (n : ℝ) * p - 5 * (n : ℝ) * p ^ 2 + 5 * p * μ + 4 * (n : ℝ) - 4 * μ) *
      jm3 * jm4 +
    MvPolynomial.C
        (18 * (n : ℝ) * p ^ 2 - 7 * (n : ℝ) * p ^ 3 + 7 * p ^ 2 * μ - 3 * (n : ℝ) * p -
          19 * p * μ - 12 * (n : ℝ) + 12 * μ) *
      jm5 ^ 2 +
    MvPolynomial.C (c1 / (n : ℝ)) *
      (MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) * jm2 ^ 2 +
        MvPolynomial.C ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) *
          jm3 * jm4 +
        MvPolynomial.C
            ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) - 19 * p + 12) *
              (p ^ 2 - 2 * p + 1)) *
          jm5 ^ 2)

theorem lHatJetPoly_def (n : ℕ) (p μ c1 : ℝ) :
    lHatJetPoly n p μ c1 =
      MvPolynomial.C (2 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * jm2 ^ 2 +
        MvPolynomial.C
            (5 * (n : ℝ) * p - 5 * (n : ℝ) * p ^ 2 + 5 * p * μ + 4 * (n : ℝ) - 4 * μ) *
          jm3 * jm4 +
        MvPolynomial.C
            (18 * (n : ℝ) * p ^ 2 - 7 * (n : ℝ) * p ^ 3 + 7 * p ^ 2 * μ - 3 * (n : ℝ) * p -
              19 * p * μ - 12 * (n : ℝ) + 12 * μ) *
          jm5 ^ 2 +
        MvPolynomial.C (c1 / (n : ℝ)) *
          (MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) * jm2 ^ 2 +
            MvPolynomial.C ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) *
              jm3 * jm4 +
            MvPolynomial.C
                ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
                  19 * p + 12) * (p ^ 2 - 2 * p + 1)) *
              jm5 ^ 2) := rfl

/-- Multiplier `p_7` eliminating `m_3 m_4` from `\widehat{L}_{a,b}` using `\widehat{R}_7`. -/
def p7Coeff (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  (2 * (n : ℝ) * p ^ 3 * c1 + 5 * (n : ℝ) ^ 2 * p ^ 2 - 8 * (n : ℝ) * p ^ 2 * c1 -
    5 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p - 5 * (n : ℝ) * p * μ + 10 * (n : ℝ) * p * c1 +
    14 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ - 4 * (n : ℝ) * c1 - 13 * p * c1 +
    4 * c1) / (n : ℝ)

theorem p7Coeff_def (n : ℕ) (p μ c1 : ℝ) :
    p7Coeff n p μ c1 =
      (2 * (n : ℝ) * p ^ 3 * c1 + 5 * (n : ℝ) ^ 2 * p ^ 2 - 8 * (n : ℝ) * p ^ 2 * c1 -
        5 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p - 5 * (n : ℝ) * p * μ + 10 * (n : ℝ) * p * c1 +
        14 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ - 4 * (n : ℝ) * c1 - 13 * p * c1 +
        4 * c1) / (n : ℝ) := rfl

private lemma swapJet_C (c : ℝ) :
    swapJet (MvPolynomial.C c : MvPolynomial (Fin 15) ℝ) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact AlgEquiv.commutes swapJet c

private lemma swapJet_ju : swapJet ju = ju := by
  rw [ju_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju10 : swapJet ju10 = ju01 := by
  rw [ju10_def, ju01_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju01 : swapJet ju01 = ju10 := by
  rw [ju01_def, ju10_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju20 : swapJet ju20 = ju02 := by
  rw [ju20_def, ju02_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju11 : swapJet ju11 = ju11 := by
  rw [ju11_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju02 : swapJet ju02 = ju20 := by
  rw [ju02_def, ju20_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju21 : swapJet ju21 = ju12 := by
  rw [ju21_def, ju12_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju12 : swapJet ju12 = ju21 := by
  rw [ju12_def, ju21_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_ju22 : swapJet ju22 = ju22 := by
  rw [ju22_def, swapJet_def, MvPolynomial.rename_X]
  rfl

private lemma swapJet_jm1 : swapJet jm1 = jm3 := by
  rw [jm1_def, jm3_def, map_mul, swapJet_ju, swapJet_ju02]

private lemma swapJet_jm2 : swapJet jm2 = jm2 := by
  rw [jm2_def, map_mul, swapJet_ju, swapJet_ju11]

private lemma swapJet_jm3 : swapJet jm3 = jm1 := by
  rw [jm3_def, jm1_def, map_mul, swapJet_ju, swapJet_ju20]

private lemma swapJet_jm4 : swapJet jm4 = jm6 := by
  rw [jm4_def, jm6_def, map_pow, swapJet_ju01]

private lemma swapJet_jm5 : swapJet jm5 = jm5 := by
  rw [jm5_def, map_mul, swapJet_ju10, swapJet_ju01, mul_comm]

private lemma swapJet_jm6 : swapJet jm6 = jm4 := by
  rw [jm6_def, jm4_def, map_pow, swapJet_ju10]

private def tDivP1Poly (n : ℕ) (p μ : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C
      (2 * (4 * (n : ℝ) * p ^ 3 - (11 * (n : ℝ) + μ) * p ^ 2 + (5 * (n : ℝ) + 4 * μ) * p +
        4 * (n : ℝ) - 4 * μ)) *
      ju01 ^ 2 * ju10 ^ 2 +
    MvPolynomial.C
        (6 * (n : ℝ) * p ^ 2 - (5 * (n : ℝ) + 2 * μ) * p - 4 * (n : ℝ) + 4 * μ) *
      ju * ju01 ^ 2 * ju20 +
    MvPolynomial.C
        (6 * (n : ℝ) * p ^ 2 - (5 * (n : ℝ) + 2 * μ) * p - 4 * (n : ℝ) + 4 * μ) *
      ju * ju02 * ju10 ^ 2 +
    MvPolynomial.C (16 * (n : ℝ) * p ^ 2 - 24 * (n : ℝ) * p) * ju * ju01 * ju10 * ju11 +
    MvPolynomial.C (6 * (n : ℝ) * p) * ju ^ 2 * ju01 * ju21 +
    MvPolynomial.C (6 * (n : ℝ) * p) * ju ^ 2 * ju10 * ju12 +
    MvPolynomial.C (4 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * ju ^ 2 * ju02 * ju20 +
    MvPolynomial.C (4 * (n : ℝ) * p) * ju ^ 2 * ju11 ^ 2

private lemma tJetPoly_add_swapJet (n : ℕ) (p μ : ℝ) :
    tJetPoly n p μ + swapJet (tJetPoly n p μ) =
      MvPolynomial.C (p - 1) * tDivP1Poly n p μ +
        MvPolynomial.C (2 * (n : ℝ) * p) * ju ^ 3 * ju22 := by
  rw [tJetPoly_def, tDivP1Poly]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, swapJet_C,
    swapJet_ju, swapJet_ju10, swapJet_ju01, swapJet_ju20, swapJet_ju11, swapJet_ju02,
    swapJet_ju21, swapJet_ju12, swapJet_ju22]
  simp only [MvPolynomial.C_1]
  ring

private lemma i1JetPoly_add_swapJet (n : ℕ) (p : ℝ) :
    i1JetPoly n p + swapJet (i1JetPoly n p) =
      MvPolynomial.C (2 * (p - 1) ^ 2) * (jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2 -
        MvPolynomial.C (1 / (n : ℝ)) *
          (MvPolynomial.C (2 * (p - 1) ^ 2) *
            (jm3 + MvPolynomial.C (p - 2) * jm6) * (jm1 + MvPolynomial.C (p - 2) * jm4)) := by
  rw [i1JetPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, swapJet_C,
    swapJet_jm1, swapJet_jm2, swapJet_jm3, swapJet_jm4, swapJet_jm5, swapJet_jm6]
  simp only [map_ofNat]
  ring

private lemma eq_of_mul_C_eq {a : ℝ} (ha : a ≠ 0) {P Q : MvPolynomial (Fin 15) ℝ}
    (h : MvPolynomial.C a * P = MvPolynomial.C a * Q) : P = Q := by
  calc
    P = MvPolynomial.C (a⁻¹ * a) * P := by rw [inv_mul_cancel₀ ha, MvPolynomial.C_1, one_mul]
    _ = MvPolynomial.C a⁻¹ * (MvPolynomial.C a * P) := by rw [MvPolynomial.C_mul, mul_assoc]
    _ = MvPolynomial.C a⁻¹ * (MvPolynomial.C a * Q) := by rw [h]
    _ = MvPolynomial.C (a⁻¹ * a) * Q := by rw [← mul_assoc, ← MvPolynomial.C_mul]
    _ = Q := by rw [inv_mul_cancel₀ ha, MvPolynomial.C_1, one_mul]

private lemma C_mul_div_cancel {a b : ℝ} (hb : b ≠ 0) :
    (MvPolynomial.C b : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C (a / b) =
      MvPolynomial.C a := by
  rw [← MvPolynomial.C_mul, mul_div_cancel₀ a hb]

private lemma C_div_mul_cancel {a b : ℝ} (hb : b ≠ 0) :
    (MvPolynomial.C (a / b) : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C b =
      MvPolynomial.C a := by
  rw [← MvPolynomial.C_mul, div_mul_cancel₀ a hb]

private lemma C_mul_C_mul_div_cancel {a b c : ℝ} (hb : b ≠ 0)
    (P : MvPolynomial (Fin 15) ℝ) :
    (MvPolynomial.C b : MvPolynomial (Fin 15) ℝ) *
        (MvPolynomial.C c * (MvPolynomial.C (a / b) * P)) =
      MvPolynomial.C (c * a) * P := by
  rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
  congr 1
  field_simp [hb]

private lemma rHatPoly7_eq (p : ℝ) :
    rHatPoly ⟨7, by decide⟩ p =
      jm1 * jm3 - jm2 ^ 2 + MvPolynomial.C ((9 / 2 : ℝ) * p - 6) * jm3 * jm4 +
        MvPolynomial.C ((9 / 2 : ℝ) * p ^ 2 - (27 / 2 : ℝ) * p + 10) * jm5 ^ 2 := by
  rw [rHatPoly_def]
  dsimp only
  have h1 : (9 * p - 12) / 2 = (9 / 2 : ℝ) * p - 6 := by ring
  have h2 : (9 * p ^ 2 - 27 * p + 20) / 2 =
      (9 / 2 : ℝ) * p ^ 2 - (27 / 2 : ℝ) * p + 10 := by ring
  rw [h1, h2]
  rfl

private lemma rTildePoly10_eq (p : ℝ) :
    rTildePoly ⟨10, by decide⟩ p =
      ju ^ 3 * ju22 +
        MvPolynomial.C (p - 1) *
          (-3 * jm2 ^ 2 + MvPolynomial.C ((9 / 2 : ℝ) * p - 6) * jm3 * jm4 +
            MvPolynomial.C ((27 / 2 : ℝ) * p ^ 2 - (81 / 2 : ℝ) * p + 30) * jm5 ^ 2) := by
  rw [rTildePoly_def]
  dsimp only
  have h1 : (9 * p ^ 2 - 21 * p + 12) / 2 = (p - 1) * ((9 / 2 : ℝ) * p - 6) := by ring
  have h2 : (27 * p ^ 3 - 108 * p ^ 2 + 141 * p - 60) / 2 =
      (p - 1) * ((27 / 2 : ℝ) * p ^ 2 - (81 / 2 : ℝ) * p + 30) := by ring
  rw [h1, h2]
  simp only [MvPolynomial.C_add, MvPolynomial.C_sub, MvPolynomial.C_mul,
    MvPolynomial.C_pow, MvPolynomial.C_1, map_ofNat]
  ring

private lemma rTildePoly11_eq (p : ℝ) :
    rTildePoly ⟨11, by decide⟩ p =
      ju ^ 2 * ju01 * ju21 + jm2 ^ 2 + MvPolynomial.C (2 - (3 / 2 : ℝ) * p) * jm3 * jm4 +
        MvPolynomial.C (-(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10) * jm5 ^ 2 := by
  rw [rTildePoly_def]
  dsimp only
  have h1 : (4 - 3 * p) / 2 = 2 - (3 / 2 : ℝ) * p := by ring
  have h2 : (-9 * p ^ 2 + 27 * p - 20) / 2 =
      -(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10 := by ring
  rw [h1, h2]
  rfl

private lemma rTildePoly12_eq (p : ℝ) :
    rTildePoly ⟨12, by decide⟩ p =
      ju ^ 2 * ju10 * ju12 + jm2 ^ 2 + MvPolynomial.C (2 - (3 / 2 : ℝ) * p) * jm3 * jm4 +
        MvPolynomial.C (-(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10) * jm5 ^ 2 := by
  rw [rTildePoly_def]
  dsimp only
  have h1 : (4 - 3 * p) / 2 = 2 - (3 / 2 : ℝ) * p := by ring
  have h2 : (-9 * p ^ 2 + 27 * p - 20) / 2 =
      -(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10 := by ring
  rw [h1, h2]
  rfl

private lemma rHatPoly8_eq (p : ℝ) :
    rHatPoly ⟨8, by decide⟩ p = jm1 * jm6 - jm3 * jm4 := rfl

private lemma rHatPoly6_eq (p : ℝ) :
    rHatPoly ⟨6, by decide⟩ p =
      MvPolynomial.C (3 * p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4 := rfl

private lemma two_mul_rHatPoly7 (p : ℝ) :
    (MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rHatPoly ⟨7, by decide⟩ p =
      2 * jm1 * jm3 - 2 * jm2 ^ 2 + MvPolynomial.C (9 * p - 12) * jm3 * jm4 +
        MvPolynomial.C (9 * p ^ 2 - 27 * p + 20) * jm5 ^ 2 := by
  have hc1 :
      (2 : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C ((9 / 2 : ℝ) * p - 6) =
        MvPolynomial.C (9 * p - 12) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  have hc2 :
      (2 : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C ((9 / 2 : ℝ) * p ^ 2 - (27 / 2 : ℝ) * p + 10) =
        MvPolynomial.C (9 * p ^ 2 - 27 * p + 20) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  rw [rHatPoly7_eq, map_ofNat]
  linear_combination jm3 * jm4 * hc1 + jm5 ^ 2 * hc2

private lemma two_mul_rTildePoly11 (p : ℝ) :
    (MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rTildePoly ⟨11, by decide⟩ p =
      2 * ju ^ 2 * ju01 * ju21 + 2 * jm2 ^ 2 + MvPolynomial.C (4 - 3 * p) * jm3 * jm4 +
        MvPolynomial.C (-9 * p ^ 2 + 27 * p - 20) * jm5 ^ 2 := by
  have hc1 :
      (2 : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C (2 - (3 / 2 : ℝ) * p) =
        MvPolynomial.C (4 - 3 * p) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  have hc2 :
      (2 : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C (-(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10) =
        MvPolynomial.C (-9 * p ^ 2 + 27 * p - 20) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  rw [rTildePoly11_eq, map_ofNat]
  linear_combination jm3 * jm4 * hc1 + jm5 ^ 2 * hc2

private lemma two_mul_rTildePoly12 (p : ℝ) :
    (MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rTildePoly ⟨12, by decide⟩ p =
      2 * ju ^ 2 * ju10 * ju12 + 2 * jm2 ^ 2 + MvPolynomial.C (4 - 3 * p) * jm3 * jm4 +
        MvPolynomial.C (-9 * p ^ 2 + 27 * p - 20) * jm5 ^ 2 := by
  have hc1 :
      (2 : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C (2 - (3 / 2 : ℝ) * p) =
        MvPolynomial.C (4 - 3 * p) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  have hc2 :
      (2 : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C (-(9 / 2 : ℝ) * p ^ 2 + (27 / 2 : ℝ) * p - 10) =
        MvPolynomial.C (-9 * p ^ 2 + 27 * p - 20) := by
    rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
    congr 1
    ring
  rw [rTildePoly12_eq, map_ofNat]
  linear_combination jm3 * jm4 * hc1 + jm5 ^ 2 * hc2

private lemma C_mul_lHatJetPoly {n : ℕ} (hn0 : (n : ℝ) ≠ 0) (p μ c1 : ℝ) :
    MvPolynomial.C (n : ℝ) * lHatJetPoly n p μ c1 =
      MvPolynomial.C (n : ℝ) *
          (MvPolynomial.C (2 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * jm2 ^ 2 +
            MvPolynomial.C
                (5 * (n : ℝ) * p - 5 * (n : ℝ) * p ^ 2 + 5 * p * μ + 4 * (n : ℝ) - 4 * μ) *
              jm3 * jm4 +
            MvPolynomial.C
                (18 * (n : ℝ) * p ^ 2 - 7 * (n : ℝ) * p ^ 3 + 7 * p ^ 2 * μ -
                  3 * (n : ℝ) * p - 19 * p * μ - 12 * (n : ℝ) + 12 * μ) *
              jm5 ^ 2) +
        MvPolynomial.C c1 *
          (MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) * jm2 ^ 2 +
            MvPolynomial.C ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) *
              jm3 * jm4 +
            MvPolynomial.C
                ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
                  19 * p + 12) * (p ^ 2 - 2 * p + 1)) *
              jm5 ^ 2) := by
  rw [lHatJetPoly_def]
  have h1 :
      MvPolynomial.C (n : ℝ) *
          ((MvPolynomial.C (2 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * jm2 ^ 2 +
              MvPolynomial.C
                  (5 * (n : ℝ) * p - 5 * (n : ℝ) * p ^ 2 + 5 * p * μ + 4 * (n : ℝ) - 4 * μ) *
                jm3 * jm4 +
              MvPolynomial.C
                  (18 * (n : ℝ) * p ^ 2 - 7 * (n : ℝ) * p ^ 3 + 7 * p ^ 2 * μ -
                    3 * (n : ℝ) * p - 19 * p * μ - 12 * (n : ℝ) + 12 * μ) *
                jm5 ^ 2) +
            MvPolynomial.C (c1 / (n : ℝ)) *
              (MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) * jm2 ^ 2 +
                MvPolynomial.C
                    ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) *
                  jm3 * jm4 +
                MvPolynomial.C
                    ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
                      19 * p + 12) * (p ^ 2 - 2 * p + 1)) *
                  jm5 ^ 2)) =
        MvPolynomial.C (n : ℝ) *
            (MvPolynomial.C (2 * (n : ℝ) * p + 2 * (n : ℝ) - 2 * μ) * jm2 ^ 2 +
              MvPolynomial.C
                  (5 * (n : ℝ) * p - 5 * (n : ℝ) * p ^ 2 + 5 * p * μ + 4 * (n : ℝ) - 4 * μ) *
                jm3 * jm4 +
              MvPolynomial.C
                  (18 * (n : ℝ) * p ^ 2 - 7 * (n : ℝ) * p ^ 3 + 7 * p ^ 2 * μ -
                    3 * (n : ℝ) * p - 19 * p * μ - 12 * (n : ℝ) + 12 * μ) *
                jm5 ^ 2) +
          MvPolynomial.C c1 *
            (MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) * jm2 ^ 2 +
              MvPolynomial.C
                  ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) *
                jm3 * jm4 +
              MvPolynomial.C
                  ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
                    19 * p + 12) * (p ^ 2 - 2 * p + 1)) *
                jm5 ^ 2) := by
    rw [mul_add, ← mul_assoc, C_mul_div_cancel hn0]
  linear_combination h1

/-- Algebraic reduction of `lJetPoly n p μ c1` modulo the reduced equational constraints
`rHatPoly` (`\widehat{R}_7, \widehat{R}_8, \widehat{R}_9`) and `rTildePoly`
(`\widetilde{R}_{11}, \widetilde{R}_{12}, \widetilde{R}_{13}`) to `lHatJetPoly n p μ c1`. -/
theorem lJetPoly_sub_constraints_eq_lHatJetPoly {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : p ≠ 1)
    (μ c1 : ℝ) :
    lHatJetPoly n p μ c1 =
      lJetPoly n p μ c1 -
        MvPolynomial.C
            (2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
              5 * p * c1 - 2 * c1)) *
          rHatPoly ⟨6, by decide⟩ p -
        MvPolynomial.C
            (2 / (n : ℝ) *
              (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1)) *
          rHatPoly ⟨7, by decide⟩ p -
        MvPolynomial.C
            (1 / (n : ℝ) *
              (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
                2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
                10 * p * c1 + 4 * c1)) *
          rHatPoly ⟨8, by decide⟩ p -
        MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * rTildePoly ⟨10, by decide⟩ p -
        MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨11, by decide⟩ p -
        MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨12, by decide⟩ p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  refine eq_of_mul_C_eq hn0 ?_
  rw [C_mul_lHatJetPoly hn0, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
    lJetPoly_def,
    mul_add (MvPolynomial.C (n : ℝ)) (MvPolynomial.C (1 / (p - 1)) * _),
    tJetPoly_add_swapJet, i1JetPoly_add_swapJet]
  have hp1_left :
      MvPolynomial.C (1 / (p - 1)) *
          (MvPolynomial.C (p - 1) * tDivP1Poly n p μ +
            MvPolynomial.C (2 * (n : ℝ) * p) * ju ^ 3 * ju22) =
        tDivP1Poly n p μ + MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * ju ^ 3 * ju22 := by
    rw [mul_add, ← mul_assoc, C_div_mul_cancel hp1, MvPolynomial.C_1, one_mul, ← mul_assoc,
      ← mul_assoc, ← MvPolynomial.C_mul, one_div_mul_eq_div]
  have hI1 :
      MvPolynomial.C (n : ℝ) *
          (MvPolynomial.C c1 *
            (MvPolynomial.C (2 * (p - 1) ^ 2) * (jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2 -
              MvPolynomial.C (1 / (n : ℝ)) *
                (MvPolynomial.C (2 * (p - 1) ^ 2) *
                  (jm3 + MvPolynomial.C (p - 2) * jm6) *
                  (jm1 + MvPolynomial.C (p - 2) * jm4)))) =
        MvPolynomial.C (n : ℝ) *
            (MvPolynomial.C c1 *
              (MvPolynomial.C (2 * (p - 1) ^ 2) * (jm2 + MvPolynomial.C (p - 2) * jm5) ^ 2)) -
          MvPolynomial.C c1 *
            (MvPolynomial.C (2 * (p - 1) ^ 2) *
              (jm3 + MvPolynomial.C (p - 2) * jm6) * (jm1 + MvPolynomial.C (p - 2) * jm4)) := by
    have hnc :
        (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
            (MvPolynomial.C c1 * MvPolynomial.C (1 / (n : ℝ))) =
          MvPolynomial.C c1 := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
      congr 1
      field_simp [hn0]
    rw [mul_sub (MvPolynomial.C c1), mul_sub (MvPolynomial.C (n : ℝ)),
      ← mul_assoc (MvPolynomial.C c1) (MvPolynomial.C (1 / (n : ℝ))),
      ← mul_assoc (MvPolynomial.C (n : ℝ)) (MvPolynomial.C c1 * MvPolynomial.C (1 / (n : ℝ))),
      hnc]
  have hn_r7 :
      MvPolynomial.C (n : ℝ) *
          (MvPolynomial.C
              (2 / (n : ℝ) *
                (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 -
                  c1)) *
            rHatPoly ⟨7, by decide⟩ p) =
        MvPolynomial.C
            (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1) *
          ((MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rHatPoly ⟨7, by decide⟩ p) := by
    have hc :
        (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
            MvPolynomial.C
              (2 / (n : ℝ) *
                (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 -
                  c1)) =
          MvPolynomial.C
              (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1) *
            MvPolynomial.C 2 := by
      rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
      congr 1
      field_simp [hn0]
    rw [← mul_assoc, hc, mul_assoc]
  have hn_r8 :
      MvPolynomial.C (n : ℝ) *
          (MvPolynomial.C
              (1 / (n : ℝ) *
                (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
                  2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
                  10 * p * c1 + 4 * c1)) *
            rHatPoly ⟨8, by decide⟩ p) =
        MvPolynomial.C
            (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
              2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
              10 * p * c1 + 4 * c1) *
          rHatPoly ⟨8, by decide⟩ p := by
    have hc :
        (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
            MvPolynomial.C
              (1 / (n : ℝ) *
                (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
                  2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
                  10 * p * c1 + 4 * c1)) =
          MvPolynomial.C
            (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
              2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
              10 * p * c1 + 4 * c1) := by
      rw [← MvPolynomial.C_mul]
      congr 1
      field_simp [hn0]
    rw [← mul_assoc, hc]
  have hp1_right :
      MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * rTildePoly ⟨10, by decide⟩ p =
        MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * ju ^ 3 * ju22 +
          MvPolynomial.C ((n : ℝ) * p) *
            (-6 * jm2 ^ 2 + MvPolynomial.C (9 * p - 12) * jm3 * jm4 +
              MvPolynomial.C (27 * p ^ 2 - 81 * p + 60) * jm5 ^ 2) := by
    have htwo :
        (MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) *
            (-3 * jm2 ^ 2 + MvPolynomial.C ((9 / 2 : ℝ) * p - 6) * jm3 * jm4 +
              MvPolynomial.C ((27 / 2 : ℝ) * p ^ 2 - (81 / 2 : ℝ) * p + 30) * jm5 ^ 2) =
          -6 * jm2 ^ 2 + MvPolynomial.C (9 * p - 12) * jm3 * jm4 +
            MvPolynomial.C (27 * p ^ 2 - 81 * p + 60) * jm5 ^ 2 := by
      have hc1 :
          (2 : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C ((9 / 2 : ℝ) * p - 6) =
            MvPolynomial.C (9 * p - 12) := by
        rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
        congr 1
        ring
      have hc2 :
          (2 : MvPolynomial (Fin 15) ℝ) *
              MvPolynomial.C ((27 / 2 : ℝ) * p ^ 2 - (81 / 2 : ℝ) * p + 30) =
            MvPolynomial.C (27 * p ^ 2 - 81 * p + 60) := by
        rw [← map_ofNat MvPolynomial.C 2, ← MvPolynomial.C_mul]
        congr 1
        ring
      rw [map_ofNat]
      linear_combination jm3 * jm4 * hc1 + jm5 ^ 2 * hc2
    rw [rTildePoly10_eq, mul_add, ← mul_assoc, ← mul_assoc (MvPolynomial.C _),
      C_div_mul_cancel hp1,
      show (MvPolynomial.C (2 * (n : ℝ) * p) : MvPolynomial (Fin 15) ℝ) =
          MvPolynomial.C ((n : ℝ) * p) * MvPolynomial.C 2 by
        rw [← MvPolynomial.C_mul]; congr 1; ring,
      mul_assoc (MvPolynomial.C ((n : ℝ) * p)), htwo]
  have h_rt11 :
      MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨11, by decide⟩ p =
        MvPolynomial.C (3 * (n : ℝ) * p) *
          ((MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rTildePoly ⟨11, by decide⟩ p) := by
    rw [← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    ring
  have h_rt12 :
      MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨12, by decide⟩ p =
        MvPolynomial.C (3 * (n : ℝ) * p) *
          ((MvPolynomial.C 2 : MvPolynomial (Fin 15) ℝ) * rTildePoly ⟨12, by decide⟩ p) := by
    rw [← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    ring
  rw [hp1_left, hI1, hn_r7, two_mul_rHatPoly7, hn_r8, hp1_right, h_rt11, two_mul_rTildePoly11,
    h_rt12, two_mul_rTildePoly12, rHatPoly6_eq, rHatPoly8_eq]
  dsimp only [tDivP1Poly]
  simp only [jm1_def, jm2_def, jm3_def, jm4_def, jm5_def, jm6_def]
  simp only [MvPolynomial.C_add, MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul,
    MvPolynomial.C_pow, MvPolynomial.C_1, map_ofNat]
  ring

/-- Elimination of `m_3 m_4` from `\widehat{L}_{a,b}` via `p_7 \widehat{R}_7`, yielding the
binary quadratic form `A_1 m_2^2 + A_2 m_2 m_5 + A_3 m_5^2`. -/
theorem lHatJetPoly_add_p7_rHat7 {n : ℕ} (hn : n ≠ 0) (p μ c1 : ℝ) :
    lHatJetPoly n p μ c1 + MvPolynomial.C (p7Coeff n p μ c1) * rHatPoly ⟨6, by decide⟩ p =
      MvPolynomial.C (quadCoeffA1 n p μ c1) * jm2 ^ 2 +
        MvPolynomial.C (quadCoeffA2 n p μ c1) * jm2 * jm5 +
        MvPolynomial.C (quadCoeffA3 n p μ c1) * jm5 ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine eq_of_mul_C_eq hn0 ?_
  have hnA1 :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C (quadCoeffA1 n p μ c1) =
        MvPolynomial.C
          (-2 * c1 * p ^ 2 + 4 * c1 * p + 2 * (n : ℝ) ^ 2 * p + 2 * (n : ℝ) * c1 +
            2 * (n : ℝ) * c1 * p ^ 2 - 4 * (n : ℝ) * c1 * p - 2 * c1 - 2 * (n : ℝ) * μ +
            2 * (n : ℝ) ^ 2) := by
    rw [quadCoeffA1_def, ← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0]
  have hnA2 :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C (quadCoeffA2 n p μ c1) =
        MvPolynomial.C
          (4 * (n : ℝ) * c1 * p ^ 3 - 16 * (n : ℝ) * c1 * p ^ 2 - 10 * c1 * p ^ 3 -
            10 * (n : ℝ) * p * μ + 20 * (n : ℝ) * c1 * p + 28 * c1 * p ^ 2 - 26 * c1 * p +
            10 * (n : ℝ) ^ 2 * p ^ 2 - 10 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) * μ -
            8 * (n : ℝ) * c1 + 8 * c1 - 8 * (n : ℝ) ^ 2) := by
    rw [quadCoeffA2_def, ← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0]
  have hnA3 :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C (quadCoeffA3 n p μ c1) =
        MvPolynomial.C
          (-8 * (n : ℝ) * μ + 8 * (n : ℝ) ^ 2 + 26 * (n : ℝ) * c1 * p ^ 2 -
            24 * (n : ℝ) * c1 * p - 8 * c1 - 12 * (n : ℝ) * c1 * p ^ 3 +
            2 * (n : ℝ) * c1 * p ^ 4 + 8 * (n : ℝ) * c1 - 52 * c1 * p ^ 2 + 34 * c1 * p +
            34 * c1 * p ^ 3 - 8 * c1 * p ^ 4 + 18 * (n : ℝ) * p * μ +
            8 * (n : ℝ) ^ 2 * p ^ 3 - 22 * (n : ℝ) ^ 2 * p ^ 2 - 8 * (n : ℝ) * p ^ 2 * μ +
            10 * (n : ℝ) ^ 2 * p) := by
    rw [quadCoeffA3_def, ← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0]
  have hnp7 :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) * MvPolynomial.C (p7Coeff n p μ c1) =
        MvPolynomial.C
          (2 * (n : ℝ) * p ^ 3 * c1 + 5 * (n : ℝ) ^ 2 * p ^ 2 - 8 * (n : ℝ) * p ^ 2 * c1 -
            5 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p - 5 * (n : ℝ) * p * μ +
            10 * (n : ℝ) * p * c1 + 14 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
            4 * (n : ℝ) * c1 - 13 * p * c1 + 4 * c1) := by
    rw [p7Coeff_def, C_mul_div_cancel hn0]
  rw [mul_add, C_mul_lHatJetPoly hn0, rHatPoly6_eq]
  have hrhs_rew :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
          (MvPolynomial.C (quadCoeffA1 n p μ c1) * jm2 ^ 2 +
            MvPolynomial.C (quadCoeffA2 n p μ c1) * jm2 * jm5 +
            MvPolynomial.C (quadCoeffA3 n p μ c1) * jm5 ^ 2) -
        (jm2 ^ 2 * (MvPolynomial.C (n : ℝ) * MvPolynomial.C (quadCoeffA1 n p μ c1)) +
          jm2 * jm5 * (MvPolynomial.C (n : ℝ) * MvPolynomial.C (quadCoeffA2 n p μ c1)) +
          jm5 ^ 2 * (MvPolynomial.C (n : ℝ) * MvPolynomial.C (quadCoeffA3 n p μ c1))) = 0 := by
    ring
  have hlhs_rew :
      (MvPolynomial.C (n : ℝ) : MvPolynomial (Fin 15) ℝ) *
          (MvPolynomial.C (p7Coeff n p μ c1) *
            (MvPolynomial.C (3 * p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4)) -
        (MvPolynomial.C (3 * p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4) *
          (MvPolynomial.C (n : ℝ) * MvPolynomial.C (p7Coeff n p μ c1)) = 0 := by
    ring
  simp only [MvPolynomial.C_add, MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul,
    MvPolynomial.C_pow, MvPolynomial.C_1, map_ofNat] at hnA1 hnA2 hnA3 hnp7 hrhs_rew hlhs_rew ⊢
  linear_combination hlhs_rew - hrhs_rew +
    ((3 * MvPolynomial.C p - 5) * jm5 ^ 2 + 2 * jm2 * jm5 + jm3 * jm4) * hnp7 -
    jm2 ^ 2 * hnA1 - jm2 * jm5 * hnA2 - jm5 ^ 2 * hnA3

/-- Vanishing of `\widehat{L}_{a,b}` at the Savaré–Toscani Barenblatt scaling
`μ = barenblattMu n p` and multiplier `c_1 = theta1 n p`. -/
theorem lHatJetPoly_at_barenblattMu_theta1 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : p ≠ 1) :
    lHatJetPoly n p (barenblattMu n p) (theta1 n p) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [lHatJetPoly_def, barenblattMu_def, theta1_def]
  have ha1 :
      (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ)) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C ((2 * (n : ℝ) - 2) * (p ^ 2 - 2 * p + 1)) =
        MvPolynomial.C (-2 * (2 * (n : ℝ) - 2)) := by
    rw [← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0, hp1]
    ring
  have ha2 :
      (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ)) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C ((4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4) * (p ^ 2 - 2 * p + 1)) =
        MvPolynomial.C (-2 * (4 * (n : ℝ) - 2 * (n : ℝ) * p + 5 * p - 4)) := by
    rw [← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0, hp1]
    ring
  have ha3 :
      (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ)) : MvPolynomial (Fin 15) ℝ) *
          MvPolynomial.C
            ((14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
              19 * p + 12) * (p ^ 2 - 2 * p + 1)) =
        MvPolynomial.C
          (-2 * (14 * (n : ℝ) * p - 4 * (n : ℝ) * p ^ 2 + 7 * p ^ 2 - 12 * (n : ℝ) -
            19 * p + 12)) := by
    rw [← MvPolynomial.C_mul]
    congr 1
    field_simp [hn0, hp1]
    ring
  rw [mul_add (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    mul_add (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    ← mul_assoc (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    ← mul_assoc (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    ← mul_assoc (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    ← mul_assoc (MvPolynomial.C (-2 * (n : ℝ) / (p - 1) ^ 2 / (n : ℝ))),
    ha1, ha2, ha3]
  simp only [MvPolynomial.C_add, MvPolynomial.C_sub, MvPolynomial.C_neg, MvPolynomial.C_mul,
    MvPolynomial.C_pow, MvPolynomial.C_1, map_ofNat]
  ring

end PolynomialReduction

section IntegralReduction

/-- Nonnegativity of the binary quadratic form `A_1 m_2^2 + A_2 m_2 m_5 + A_3 m_5^2` for
`n ≠ 0` and `0 < p` when the minor and discriminant factors `s_1, s_2, s_3` are nonnegative. -/
theorem evalJet_quadForm_nonneg_of_s1_s2_s3 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 0 < p)
    (μ c1 : ℝ) (hs1 : 0 ≤ s1Param n p μ c1) (hs2 : 0 ≤ s2Param n p μ c1)
    (hs3 : 0 ≤ s3Param n p μ c1) (m2 m5 : ℝ) :
    0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 + quadCoeffA2 n p μ c1 * m2 * m5 +
      quadCoeffA3 n p μ c1 * m5 ^ 2 := by
  set A1 := quadCoeffA1 n p μ c1
  set A2 := quadCoeffA2 n p μ c1
  set A3 := quadCoeffA3 n p μ c1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hA1_nn : 0 ≤ A1 := by
    rw [show A1 = 2 / (n : ℝ) * s1Param n p μ c1 from quadCoeffA1_eq hn p μ c1]
    exact mul_nonneg (by positivity) hs1
  have hA3_nn : 0 ≤ A3 := by
    rw [show A3 = 2 / (n : ℝ) * s2Param n p μ c1 from quadCoeffA3_eq hn p μ c1]
    exact mul_nonneg (by positivity) hs2
  have hdisc_nn : 0 ≤ A1 * A3 - (1 / 4 : ℝ) * A2 ^ 2 := by
    rw [show A1 * A3 - (1 / 4 : ℝ) * A2 ^ 2 = p / (n : ℝ) ^ 2 * s3Param n p μ c1 from
      quadDiscriminant_eq hn p μ c1]
    exact mul_nonneg (by positivity) hs3
  rcases eq_or_lt_of_le hA1_nn with hA1_zero | hA1_pos
  · have hA2_zero : A2 = 0 := by
      rw [← hA1_zero] at hdisc_nn
      nlinarith [sq_nonneg A2]
    rw [← hA1_zero, hA2_zero]
    simp only [zero_mul, add_zero, zero_add]
    exact mul_nonneg hA3_nn (sq_nonneg m5)
  · have hcs :
        A1 * m2 ^ 2 + A2 * m2 * m5 + A3 * m5 ^ 2 =
          A1 * (m2 + A2 / (2 * A1) * m5) ^ 2 +
            ((A1 * A3 - (1 / 4 : ℝ) * A2 ^ 2) / A1) * m5 ^ 2 := by
      field_simp [hA1_pos.ne']
      ring
    rw [hcs]
    exact add_nonneg (mul_nonneg hA1_pos.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hdisc_nn hA1_pos.le) (sq_nonneg m5))

/-- Pointwise nonnegativity of `evalJet a b f x (\widehat{L}_{a,b} + p_7 \widehat{R}_7)`
whenever the reduced binary quadratic form is positive semidefinite. -/
theorem evalJet_lHatJetPoly_nonneg_of_quadForm {n : ℕ} (hn : n ≠ 0) (p μ c1 : ℝ)
    (hquad : ∀ m2 m5 : ℝ,
      0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 + quadCoeffA2 n p μ c1 * m2 * m5 +
        quadCoeffA3 n p μ c1 * m5 ^ 2)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    0 ≤ evalJet a b f x
      (lHatJetPoly n p μ c1 + MvPolynomial.C (p7Coeff n p μ c1) * rHatPoly ⟨6, by decide⟩ p) := by
  rw [lHatJetPoly_add_p7_rHat7 hn p μ c1]
  simp only [evalJet_add, evalJet_mul, evalJet_pow, evalJet_C]
  exact hquad (evalJet a b f x jm2) (evalJet a b f x jm5)

/-- Double sum of `evalJet a b f x (lJetPoly n p μ c1)` over all coordinate pairs `(a, b)`
equals `2 * e2nDensity p μ f x + 2 * c1 * i1Total p f x`. -/
theorem evalJet_lJetPoly_symm_sum {n : ℕ} (p μ c1 : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Fin n, ∑ b : Fin n, evalJet a b f x (lJetPoly n p μ c1) =
      2 * e2nDensity p μ f x + 2 * c1 * i1Total p f x := by
  have hterm (a b : Fin n) :
      evalJet a b f x (lJetPoly n p μ c1) =
        (evalJet a b f x (tJetPoly n p μ) / (p - 1) +
          evalJet b a f x (tJetPoly n p μ) / (p - 1)) +
        (c1 * i1Term p f x a b + c1 * i1Term p f x b a) := by
    rw [lJetPoly_def]
    simp only [evalJet_add, evalJet_mul, evalJet_C, evalJet_swapJet _ _ hf x,
      ← i1Term_eq_evalJet hf hf_pos]
    rw [one_div_mul_eq_div, add_div]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have ht1 : ∑ a : Fin n, ∑ b : Fin n, evalJet a b f x (tJetPoly n p μ) / (p - 1) =
      e2nDensity p μ f x := (e2nDensity_def p μ f x).symm
  have ht2 : ∑ a : Fin n, ∑ b : Fin n, evalJet b a f x (tJetPoly n p μ) / (p - 1) =
      e2nDensity p μ f x := by
    rw [Finset.sum_comm]
    exact (e2nDensity_def p μ f x).symm
  have hi1 : ∑ a : Fin n, ∑ b : Fin n, c1 * i1Term p f x a b = c1 * i1Total p f x := by
    simp_rw [← Finset.mul_sum, ← i1Total_def]
  have hi2 : ∑ a : Fin n, ∑ b : Fin n, c1 * i1Term p f x b a = c1 * i1Total p f x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← i1Total_def]
  rw [ht1, ht2, hi1, hi2]
  ring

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

/-- Under `ContDiff ℝ 4 f`, `∀ x, 0 < f x`, and `HasFourthOrderJetDecay p f`, the weighted
Hessian trace density `x ↦ (f x) ^ (3 * p - 6) * i1Total p f x` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_rpow_mul_i1Total {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * i1Total p f x) volume := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 6) * i1Total p f x) =
      fun x ↦ ∑ a : Fin n, ∑ b : Fin n,
        (f x) ^ (3 * p - 6) * evalJet a b f x (i1JetPoly n p) := by
    funext x
    rw [i1Total_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [i1Term_eq_evalJet hf hf_pos a b x]
  rw [hrew]
  refine integrable_sum_finset Finset.univ _ fun a _ ↦ ?_
  refine integrable_sum_finset Finset.univ _ fun b _ ↦ ?_
  exact hdecay.integrable_four a b (isDiffHomogeneous_i1JetPoly n p)

/-- Combined constraint polynomial reducing `lJetPoly n p μ c1` to
`lHatJetPoly n p μ c1 + p7Coeff n p μ c1 * \widehat{R}_7`. -/
def quadReductionConstraintPoly (n : ℕ) (p μ c1 : ℝ) : MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.C
      (p7Coeff n p μ c1 -
        2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
          5 * p * c1 - 2 * c1)) *
      rHatPoly ⟨6, by decide⟩ p -
    MvPolynomial.C
      (2 / (n : ℝ) *
        (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1)) *
      rHatPoly ⟨7, by decide⟩ p -
    MvPolynomial.C
      (1 / (n : ℝ) *
        (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
          2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
          10 * p * c1 + 4 * c1)) *
      rHatPoly ⟨8, by decide⟩ p -
    MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * rTildePoly ⟨10, by decide⟩ p -
    MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨11, by decide⟩ p -
    MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨12, by decide⟩ p

theorem quadReductionConstraintPoly_def (n : ℕ) (p μ c1 : ℝ) :
    quadReductionConstraintPoly n p μ c1 =
      MvPolynomial.C
          (p7Coeff n p μ c1 -
            2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
              5 * p * c1 - 2 * c1)) *
          rHatPoly ⟨6, by decide⟩ p -
        MvPolynomial.C
          (2 / (n : ℝ) *
            (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1)) *
          rHatPoly ⟨7, by decide⟩ p -
        MvPolynomial.C
          (1 / (n : ℝ) *
            (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
              2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
              10 * p * c1 + 4 * c1)) *
          rHatPoly ⟨8, by decide⟩ p -
        MvPolynomial.C (2 * (n : ℝ) * p / (p - 1)) * rTildePoly ⟨10, by decide⟩ p -
        MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨11, by decide⟩ p -
        MvPolynomial.C (6 * (n : ℝ) * p) * rTildePoly ⟨12, by decide⟩ p := rfl

/-- Polynomial identity expressing `lJetPoly + quadReductionConstraintPoly` as
`lHatJetPoly + p7Coeff * \widehat{R}_7`. -/
theorem lJetPoly_add_constraint_eq_lHat_add_p7 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : p ≠ 1)
    (μ c1 : ℝ) :
    lJetPoly n p μ c1 + quadReductionConstraintPoly n p μ c1 =
      lHatJetPoly n p μ c1 + MvPolynomial.C (p7Coeff n p μ c1) * rHatPoly ⟨6, by decide⟩ p := by
  have hred := lJetPoly_sub_constraints_eq_lHatJetPoly hn hp μ c1
  rw [quadReductionConstraintPoly_def, MvPolynomial.C_sub, sub_mul]
  linear_combination -hred

private lemma evalJet_quadReductionConstraint {n : ℕ} (p μ c1 : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b x : _) :
    (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1) =
      (p7Coeff n p μ c1 -
          2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
            5 * p * c1 - 2 * c1)) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨6, by decide⟩ p)) -
      (2 / (n : ℝ) *
          (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1)) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨7, by decide⟩ p)) -
      (1 / (n : ℝ) *
          (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p -
            2 * (n : ℝ) * p * μ + 8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ -
            10 * p * c1 + 4 * c1)) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨8, by decide⟩ p)) -
      (2 * (n : ℝ) * p / (p - 1)) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨10, by decide⟩ p)) -
      (6 * (n : ℝ) * p) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨11, by decide⟩ p)) -
      (6 * (n : ℝ) * p) *
        ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨12, by decide⟩ p)) := by
  rw [quadReductionConstraintPoly_def]
  simp only [evalJet_sub, evalJet_mul, evalJet_C]
  ring

/-- Integrability of `x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly ...)`
under `HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integrable_rpow_mul_quadReductionConstraint {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    (μ c1 : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdecay : HasFourthOrderJetDecay p f)
    (a b : Fin n) :
    Integrable
      (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1))
      volume := by
  have h1 := (integrable_rpow_mul_rHat hp hdecay a b ⟨6, by decide⟩).const_mul
    (p7Coeff n p μ c1 -
      2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
        5 * p * c1 - 2 * c1))
  have h2 := (integrable_rpow_mul_rHat hp hdecay a b ⟨7, by decide⟩).const_mul
    (2 / (n : ℝ) *
      (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1))
  have h3 := (integrable_rpow_mul_rHat hp hdecay a b ⟨8, by decide⟩).const_mul
    (1 / (n : ℝ) *
      (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p - 2 * (n : ℝ) * p * μ +
        8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ - 10 * p * c1 + 4 * c1))
  have h4 := (integrable_rpow_mul_rTilde hp hdecay a b ⟨10, by decide⟩).const_mul
    (2 * (n : ℝ) * p / (p - 1))
  have h5 := (integrable_rpow_mul_rTilde hp hdecay a b ⟨11, by decide⟩).const_mul
    (6 * (n : ℝ) * p)
  have h6 := (integrable_rpow_mul_rTilde hp hdecay a b ⟨12, by decide⟩).const_mul
    (6 * (n : ℝ) * p)
  have hrew :
      (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1)) =
        _ :=
    funext fun x ↦ evalJet_quadReductionConstraint p μ c1 f a b x
  rw [hrew]
  exact ((((h1.sub h2).sub h3).sub h4).sub h5).sub h6

/-- `quadReductionConstraintPoly` integrates to `0` against `f ^ (3p - 6)` under
`HasFourthOrderJetDecay p f` for `p ≠ 1`. -/
theorem integral_rpow_mul_quadReductionConstraint_eq_zero {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    (μ c1 : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_pos : ∀ x, 0 < f x) (hdecay : HasFourthOrderJetDecay p f) (a b : Fin n) :
    ∫ x, (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1) = 0 := by
  let F1 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (p7Coeff n p μ c1 -
      2 * (p ^ 3 * c1 + 4 * (n : ℝ) * p ^ 2 - 4 * p ^ 2 * c1 - 6 * (n : ℝ) * p +
        5 * p * c1 - 2 * c1)) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨6, by decide⟩ p))
  let F2 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 / (n : ℝ) *
      (2 * (n : ℝ) ^ 2 * p - p ^ 2 * c1 + (n : ℝ) ^ 2 - (n : ℝ) * μ + 2 * p * c1 - c1)) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨7, by decide⟩ p))
  let F3 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 / (n : ℝ) *
      (6 * (n : ℝ) ^ 2 * p ^ 2 - 2 * p ^ 3 * c1 - 5 * (n : ℝ) ^ 2 * p - 2 * (n : ℝ) * p * μ +
        8 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) * μ - 10 * p * c1 + 4 * c1)) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rHatPoly ⟨8, by decide⟩ p))
  let F4 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 * (n : ℝ) * p / (p - 1)) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨10, by decide⟩ p))
  let F5 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (6 * (n : ℝ) * p) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨11, by decide⟩ p))
  let F6 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (6 * (n : ℝ) * p) *
      ((f x) ^ (3 * p - 6) * evalJet a b f x (rTildePoly ⟨12, by decide⟩ p))
  have h1 : Integrable F1 volume :=
    (integrable_rpow_mul_rHat hp hdecay a b ⟨6, by decide⟩).const_mul _
  have h2 : Integrable F2 volume :=
    (integrable_rpow_mul_rHat hp hdecay a b ⟨7, by decide⟩).const_mul _
  have h3 : Integrable F3 volume :=
    (integrable_rpow_mul_rHat hp hdecay a b ⟨8, by decide⟩).const_mul _
  have h4 : Integrable F4 volume :=
    (integrable_rpow_mul_rTilde hp hdecay a b ⟨10, by decide⟩).const_mul _
  have h5 : Integrable F5 volume :=
    (integrable_rpow_mul_rTilde hp hdecay a b ⟨11, by decide⟩).const_mul _
  have h6 : Integrable F6 volume :=
    (integrable_rpow_mul_rTilde hp hdecay a b ⟨12, by decide⟩).const_mul _
  have h12 : Integrable (fun x ↦ F1 x - F2 x) volume := h1.sub h2
  have h123 : Integrable (fun x ↦ F1 x - F2 x - F3 x) volume := h12.sub h3
  have h1234 : Integrable (fun x ↦ F1 x - F2 x - F3 x - F4 x) volume := h123.sub h4
  have h12345 : Integrable (fun x ↦ F1 x - F2 x - F3 x - F4 x - F5 x) volume := h1234.sub h5
  have hrew : ∀ x,
      (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1) =
        F1 x - F2 x - F3 x - F4 x - F5 x - F6 x :=
    fun x ↦ evalJet_quadReductionConstraint p μ c1 f a b x
  simp_rw [hrew]
  rw [integral_sub h12345 h6, integral_sub h1234 h5, integral_sub h123 h4,
    integral_sub h12 h3, integral_sub h1 h2]
  dsimp only [F1, F2, F3, F4, F5, F6]
  simp only [integral_const_mul,
    integral_rpow_mul_rHat_eq_zero hp hf hf_pos hdecay a b ⟨6, by decide⟩,
    integral_rpow_mul_rHat_eq_zero hp hf hf_pos hdecay a b ⟨7, by decide⟩,
    integral_rpow_mul_rHat_eq_zero hp hf hf_pos hdecay a b ⟨8, by decide⟩,
    integral_rpow_mul_rTilde_eq_zero hp hf hf_pos hdecay a b ⟨10, by decide⟩,
    integral_rpow_mul_rTilde_eq_zero hp hf hf_pos hdecay a b ⟨11, by decide⟩,
    integral_rpow_mul_rTilde_eq_zero hp hf hf_pos hdecay a b ⟨12, by decide⟩,
    mul_zero, sub_zero]

/-- Integral nonnegativity `0 ≤ ∫ x, (f x) ^ (3 * p - 6) * e2nDensity p μ f x` from a
nonpositive multiplier `c_1 ≤ 0` making the reduced binary quadratic form positive
semidefinite, for any positive `C^4` function `f` satisfying `HasFourthOrderJetDecay p f`. -/
theorem e2n_integral_nonneg_of_quadForm {n : ℕ} (hn : 1 ≤ n) {p μ c1 : ℝ}
    (hp_ne : p ≠ 1) (hc1 : c1 ≤ 0)
    (hquad : ∀ m2 m5 : ℝ,
      0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 + quadCoeffA2 n p μ c1 * m2 * m5 +
        quadCoeffA3 n p μ c1 * m5 ^ 2)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) :
    0 ≤ ∫ x, (f x) ^ (3 * p - 6) * e2nDensity p μ f x := by
  have hn0 : n ≠ 0 := by omega
  have he2n_int : Integrable (fun x ↦ (f x) ^ (3 * p - 6) * e2nDensity p μ f x) volume :=
    integrable_rpow_mul_e2nDensity μ hdecay
  have hi1_int : Integrable (fun x ↦ (f x) ^ (3 * p - 6) * i1Total p f x) volume :=
    integrable_rpow_mul_i1Total hf hf_pos hdecay
  let gC : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun a b x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (quadReductionConstraintPoly n p μ c1)
  let gCTotal : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ a : Fin n, ∑ b : Fin n, gC a b x
  have hgC_int (a b : Fin n) : Integrable (gC a b) volume :=
    integrable_rpow_mul_quadReductionConstraint hp_ne μ c1 hdecay a b
  have hgCTotal_int : Integrable gCTotal volume :=
    integrable_sum_finset Finset.univ _ fun a _ ↦
      integrable_sum_finset Finset.univ _ fun b _ ↦ hgC_int a b
  have hgCTotal_zero : ∫ x, gCTotal x = 0 := by
    rw [integral_sum_finset Finset.univ _ fun a _ ↦
      integrable_sum_finset Finset.univ _ fun b _ ↦ hgC_int a b]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_sum_finset Finset.univ _ fun b _ ↦ hgC_int a b]
    exact Finset.sum_eq_zero fun b _ ↦
      integral_rpow_mul_quadReductionConstraint_eq_zero hp_ne μ c1 hf hf_pos hdecay a b
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ a : Fin n, ∑ b : Fin n,
      (f x) ^ (3 * p - 6) *
        evalJet a b f x (lJetPoly n p μ c1 + quadReductionConstraintPoly n p μ c1)
  let T1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ 2 * ((f x) ^ (3 * p - 6) * e2nDensity p μ f x)
  let T2 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (2 * c1) * ((f x) ^ (3 * p - 6) * i1Total p f x)
  have hT1 : Integrable T1 volume := he2n_int.const_mul 2
  have hT2 : Integrable T2 volume := hi1_int.const_mul (2 * c1)
  have hT12 : Integrable (fun x ↦ T1 x + T2 x) volume := hT1.add hT2
  have hS_eq : ∀ x, S x = T1 x + T2 x + gCTotal x := fun x ↦ by
    dsimp only [S, T1, T2, gCTotal, gC]
    simp_rw [evalJet_add, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [evalJet_lJetPoly_symm_sum p μ c1 hf hf_pos x]
    ring
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x ↦ by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    refine mul_nonneg (Real.rpow_nonneg (hf_pos x).le _) ?_
    rw [lJetPoly_add_constraint_eq_lHat_add_p7 hn0 hp_ne μ c1]
    exact evalJet_lHatJetPoly_nonneg_of_quadForm hn0 p μ c1 hquad x a b
  have hIntS_nonneg : 0 ≤ ∫ x, S x := integral_nonneg hS_nonneg
  simp_rw [hS_eq] at hIntS_nonneg
  rw [integral_add hT12 hgCTotal_int, integral_add hT1 hT2,
    hgCTotal_zero, add_zero] at hIntS_nonneg
  have hIntT1 : ∫ x, T1 x = 2 * ∫ x, (f x) ^ (3 * p - 6) * e2nDensity p μ f x :=
    integral_const_mul 2 _
  have hIntT2 : ∫ x, T2 x = (2 * c1) * ∫ x, (f x) ^ (3 * p - 6) * i1Total p f x :=
    integral_const_mul (2 * c1) _
  rw [hIntT1, hIntT2] at hIntS_nonneg
  have hi1_nonneg : 0 ≤ ∫ x, (f x) ^ (3 * p - 6) * i1Total p f x :=
    integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (hf_pos x).le _) (i1Total_nonneg hn p f x (hf_pos x).le)
  have hi1_term_nonpos : (2 * c1) * (∫ x, (f x) ^ (3 * p - 6) * i1Total p f x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hi1_nonneg
  linarith

/-- Integral nonnegativity `0 ≤ ∫ x, (f x) ^ (3 * p - 6) * e2nDensity p μ f x` for `1 ≤ n`,
`0 < p` (`p ≠ 1`), and `c_1 ≤ 0` when the minor and discriminant factors `s_1, s_2, s_3` are
nonnegative and `f` satisfies `HasFourthOrderJetDecay p f`. -/
theorem e2n_integral_nonneg_of_s1_s2_s3 {n : ℕ} (hn : 1 ≤ n) {p μ c1 : ℝ}
    (hp_pos : 0 < p) (hp_ne : p ≠ 1) (hc1 : c1 ≤ 0)
    (hs1 : 0 ≤ s1Param n p μ c1) (hs2 : 0 ≤ s2Param n p μ c1) (hs3 : 0 ≤ s3Param n p μ c1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hdecay : HasFourthOrderJetDecay p f) :
    0 ≤ ∫ x, (f x) ^ (3 * p - 6) * e2nDensity p μ f x :=
  e2n_integral_nonneg_of_quadForm hn hp_ne hc1
    (evalJet_quadForm_nonneg_of_s1_s2_s3 (by omega) hp_pos μ c1 hs1 hs2 hs3)
    hf hf_pos hdecay

end IntegralReduction

end Papers.arxiv_2103_06650
