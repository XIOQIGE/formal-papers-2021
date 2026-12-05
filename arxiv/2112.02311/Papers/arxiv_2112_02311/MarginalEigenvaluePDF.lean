module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Ergodic
   Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling",
   arXiv:2112.02311 (v1), https://arxiv.org/abs/2112.02311. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLUEDet
public import Papers.arxiv_2112_02311.WishartJointPDF

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marginal Eigenvalue PDF of Correlated Wishart Matrices

This module formalizes (under standard Lean axioms) the Gamma moment matrix and cofactors,
the paper's marginal unordered eigenvalue PDF expression, the Appendix B Gamma and Macdonald
modified Bessel-$K$ integral evaluations, formal integral counterexamples demonstrating that the
paper's un-repaired marginal PDF does not integrate to `1`, and the repaired conditional and
marginal eigenvalue densities together with exact normalization and the isotropic Laguerre Unitary
Ensemble (LUE) one-point correlation identity.

## Main declarations

* `Papers.arxiv_2112_02311.gammaMomentMatrix`,
  `Papers.arxiv_2112_02311.gammaMomentCofactor`,
  `Papers.arxiv_2112_02311.gammaMomentCofactor_eq_det_submatrix`,
  `Papers.arxiv_2112_02311.gammaMomentCofactor_fin_one`: Gamma moment matrix and its cofactors.
* `Papers.arxiv_2112_02311.paperMarginalPdf`,
  `Papers.arxiv_2112_02311.paperMarginalPdf_eq_zero_of_isotropic`: the paper's marginal
  eigenvalue density formula and its isotropic Vandermonde degeneracy.
* `Papers.arxiv_2112_02311.integral_rpow_mul_exp_neg_Ioi`,
  `Papers.arxiv_2112_02311.integral_exp_neg_div_mul_rpow_mul_exp_neg_Ioi`,
  `Papers.arxiv_2112_02311.integrableOn_rpow_mul_besselK_two_sqrt`,
  `Papers.arxiv_2112_02311.integral_rpow_mul_besselK_two_sqrt`,
  `Papers.arxiv_2112_02311.integral_rpow_half_mul_besselK_two_sqrt`: Gamma, Basset--GIG, and
  Macdonald Bessel-$K$ Mellin-type moment integrals on `(0, ∞)`.
* `Papers.arxiv_2112_02311.integral_paperMarginalPdf_one_one`,
  `Papers.arxiv_2112_02311.integral_paperMarginalPdf_one_one_counterexample`,
  `Papers.arxiv_2112_02311.integral_paperMarginalPdf_two_one`,
  `Papers.arxiv_2112_02311.integral_paperMarginalPdf_two_one_counterexample`: exact closed-form
  integrals and counterexamples proving that `paperMarginalPdf` fails to integrate to `1`.
* `Papers.arxiv_2112_02311.condEigenvalueMatrix`,
  `Papers.arxiv_2112_02311.condUnorderedEigenvaluePdf`,
  `Papers.arxiv_2112_02311.integrableOn_condUnorderedEigenvaluePdf_Ioi`,
  `Papers.arxiv_2112_02311.integral_condUnorderedEigenvaluePdf_Ioi`,
  `Papers.arxiv_2112_02311.condUnorderedEigenvaluePdf_one_left`,
  `Papers.arxiv_2112_02311.condUnorderedEigenvaluePdf_nonneg_of_one_left`,
  `Papers.arxiv_2112_02311.repairedMarginalPdf`,
  `Papers.arxiv_2112_02311.repairedMarginalPdf_one_left`,
  `Papers.arxiv_2112_02311.repairedMarginalPdf_one_left_nonneg`,
  `Papers.arxiv_2112_02311.integral_repairedMarginalPdf_one_left_Ioi`: Jin et al. (2010)
  conditional unordered eigenvalue PDF, its exact unit normalization on `(0, ∞)`, and the
  repaired marginal density `repairedMarginalPdf` with exact scalar (`q = 1`) Bessel-$K$ evaluation
  and unit integral.
* `Papers.arxiv_2112_02311.isotropicLUEOnePointPdf`,
  `Papers.arxiv_2112_02311.isotropicLUEOnePointPdf_nonneg`,
  `Papers.arxiv_2112_02311.integrableOn_isotropicLUEOnePointPdf_Ioi`,
  `Papers.arxiv_2112_02311.integral_isotropicLUEOnePointPdf_Ioi`, and
  `average_expectation_scaledWishartEigenvalues_eq_isotropicLUEOnePointPdf`
  (in `Papers.arxiv_2112_02311`): isotropic Laguerre Christoffel--Darboux one-point density
  and exact empirical-average scaled Wishart eigenvalue expectation identity.

## Source correspondence

* `CapacityIRS.tex`, Section III.A, Theorem 1 (`\label{MarginalPDF}`,
  eq. (17)): `gammaMomentMatrix`, `gammaMomentCofactor`, and
  `paperMarginalPdf`.
* `CapacityIRS.tex`, Appendix B (`\label{Theorem1}`, eqs. (25)--(31)): conditional unordered
  eigenvalue
  density `condUnorderedEigenvaluePdf` (citing Jin et al. 2010) and Gamma / Bessel-$K$ integral
  identities.

## Formalization Notes

* In `CapacityIRS.tex` (`arXiv:2112.02311v1`, Section III.A,
  Theorem 1, eq. (17), and Appendix B, eqs. (27)--(31)), the marginal unordered eigenvalue density
  `paperMarginalPdf` exhibits two compounding discrepancies:
  1. For `q = 1`, where no Vandermonde quotient appears, eq. (17) omits the factor of `2` from
     eq. (31) and records the scale exponent `γ_l^{(p - M + l - 1)/2}` in the
     denominator instead of `γ_l^{(p + M - 2q + l + 1)/2}` (omitting `γ_l^{M - q + 1}`). At
     `(q, M, p, s) = (1, 1, 1, 1)` with `γ = ![1]`,
     `integral_paperMarginalPdf_one_one_counterexample` proves that `paperMarginalPdf` integrates
     to `1 / 2 ≠ 1` on `(0, ∞)`, whereas `repairedMarginalPdf_one_left` and
     `integral_repairedMarginalPdf_one_left_Ioi` show that the repaired density
     `(2 / γ₀) K₀(2 √(λ / γ₀))` integrates to `1`.
  2. For `q ≥ 2`, Appendix B (the unnumbered `\mathcal{I}_k` integral between eqs. (27) and (28),
     and eq. (28)) integrates over `{0 ≤ c₁ < ⋯ < c_q < ∞}` rather than `scaledOrderedCone γ` and
     replaces the denominator `∏_{i < j} (c_j - c_i)` with
     `∏_{i < j} (γ_j - γ_i)(c_j / γ_j - c_i / γ_i)`. At `(q, M, p, s) = (2, 1, 2, 1)`,
     `integral_paperMarginalPdf_two_one` proves that `paperMarginalPdf 2 1 2 1 ![γ₀, γ₁]`
     integrates to `(γ₁ - γ₀ / 2) / (γ₁ - γ₀)` on `(0, ∞)`, yielding `3 / 2 ≠ 1` at `![1, 2]` and
     `0 ≠ 1` at `![2, 1]` (`integral_paperMarginalPdf_two_one_counterexample`), while the
     Vandermonde denominator `∏_{i < j} (γ_j - γ_i)` vanishes in the isotropic case `γ₁ = γ₀`
     (`paperMarginalPdf_eq_zero_of_isotropic`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2112_02311

/-! ### Gamma Moment Matrix and Cofactors -/

section GammaMomentMatrix

/-- `q × q` Gamma moment matrix with `(m, n)` entry `Γ(p - q + m + n + 1)` (0-indexed). -/
def gammaMomentMatrix (p q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun m n : Fin q ↦ Real.Gamma ((p : ℝ) - (q : ℝ) + (m.val : ℝ) + (n.val : ℝ) + 1)

/-- Definitional expansion of `gammaMomentMatrix`. -/
theorem gammaMomentMatrix_def (p q : ℕ) :
    gammaMomentMatrix p q =
      Matrix.of fun m n : Fin q ↦
        Real.Gamma ((p : ℝ) - (q : ℝ) + (m.val : ℝ) + (n.val : ℝ) + 1) :=
  (rfl)

/-- Entrywise evaluation of `gammaMomentMatrix`. -/
@[simp]
theorem gammaMomentMatrix_apply (p q : ℕ) (m n : Fin q) :
    gammaMomentMatrix p q m n =
      Real.Gamma ((p : ℝ) - (q : ℝ) + (m.val : ℝ) + (n.val : ℝ) + 1) := by
  rw [gammaMomentMatrix_def, Matrix.of_apply]

/-- `(l, k)` cofactor of the `q × q` Gamma moment matrix `gammaMomentMatrix p q`, defined as the
`(k, l)` entry of its adjugate matrix. -/
def gammaMomentCofactor (p q : ℕ) (l k : Fin q) : ℝ :=
  (gammaMomentMatrix p q).adjugate k l

/-- Definitional expansion of `gammaMomentCofactor`. -/
theorem gammaMomentCofactor_def (p q : ℕ) (l k : Fin q) :
    gammaMomentCofactor p q l k = (gammaMomentMatrix p q).adjugate k l :=
  (rfl)

/-- Signed minor determinant formula for `gammaMomentCofactor` on `Fin (r + 1)`. -/
theorem gammaMomentCofactor_eq_det_submatrix (p r : ℕ) (l k : Fin (r + 1)) :
    gammaMomentCofactor p (r + 1) l k =
      (-1 : ℝ) ^ (l.val + k.val) *
        ((gammaMomentMatrix p (r + 1)).submatrix l.succAbove k.succAbove).det := by
  rw [gammaMomentCofactor_def, Matrix.adjugate_fin_succ_eq_det_submatrix]

/-- For `q = 1`, the sole cofactor `gammaMomentCofactor p 1 0 0` equals `1`. -/
@[simp]
theorem gammaMomentCofactor_fin_one (p : ℕ) :
    gammaMomentCofactor p 1 0 0 = 1 := by
  rw [gammaMomentCofactor_def, Matrix.adjugate_fin_one, Matrix.one_apply_eq]

end GammaMomentMatrix

/-! ### Paper's Unordered Eigenvalue Marginal PDF Formula -/

section PaperMarginalPDF

/-- Un-repaired marginal unordered eigenvalue density expression from the paper, expressed in
0-indexed coordinates `l, k : Fin q`. -/
def paperMarginalPdf (q M p s : ℕ) (γ : Fin q → ℝ) (lam : ℝ) : ℝ :=
  (wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
    ∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
      lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
        (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
          (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
        Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
        gammaMomentCofactor p q l k

/-- Definitional expansion of `paperMarginalPdf`. -/
theorem paperMarginalPdf_def (q M p s : ℕ) (γ : Fin q → ℝ) (lam : ℝ) :
    paperMarginalPdf q M p s γ lam =
      (wishartNormConst p q / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ j - γ i))) *
        ∑ l : Fin q, ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
          lam ^ (((M : ℝ) + (p : ℝ) - 2 * (q : ℝ) + 2 * (k.val : ℝ) + (l.val : ℝ)) / 2) /
            (Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
              (γ l) ^ (((p : ℝ) - (M : ℝ) + (l.val : ℝ)) / 2)) *
            Real.besselK ((p : ℝ) - (M : ℝ) + (l.val : ℝ)) (2 * Real.sqrt (lam / γ l)) *
            gammaMomentCofactor p q l k :=
  (rfl)

/-- For `2 ≤ q` and isotropic scale parameters `γ = fun _ ↦ γ₀`, `paperMarginalPdf` vanishes
identically because its Vandermonde denominator is zero. -/
theorem paperMarginalPdf_eq_zero_of_isotropic {q : ℕ} (hq : 2 ≤ q) (M p s : ℕ) (γ₀ lam : ℝ) :
    paperMarginalPdf q M p s (fun _ ↦ γ₀) lam = 0 := by
  let i₀ : Fin q := ⟨0, by omega⟩
  let i₁ : Fin q := ⟨1, by omega⟩
  have hlt : i₀ < i₁ := Nat.zero_lt_one
  have hvand : (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (γ₀ - γ₀)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (sub_self γ₀)
  rw [paperMarginalPdf_def, hvand, mul_zero, div_zero, zero_mul]

end PaperMarginalPDF

/-! ### Gamma, GIG, and Bessel-$K$ Mellin Moment Integrals on `(0, ∞)` -/

section BesselKMoments

private lemma integrableOn_rpow_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x)) (Set.Ioi (0 : ℝ)) volume :=
  (Real.GammaIntegral_convergent ha).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Euler's Gamma integral `∫_0^∞ x^{a - 1} e^{-x} dx = Γ(a)` for `0 < a`. -/
theorem integral_rpow_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (a - 1) * Real.exp (-x) = Real.Gamma a := by
  rw [Real.Gamma_eq_integral ha]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

private lemma integrableOn_rpow_mul_exp_neg_div_Ioi {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(u / x))) (Set.Ioi (0 : ℝ)) volume := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ (x⁻¹ * t) ^ (a - 1) * Real.exp (-(x⁻¹ * t)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) 0
      (inv_pos.mpr hx)).mpr (by simpa using integrableOn_rpow_mul_exp_neg_Ioi ha)
  have hmul : IntegrableOn
      (fun t : ℝ ↦ x ^ (a - 1) * ((x⁻¹ * t) ^ (a - 1) * Real.exp (-(x⁻¹ * t))))
      (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (x ^ (a - 1))
  refine hmul.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow (inv_nonneg.mpr hx.le) hu.le, ← mul_assoc, ← mul_assoc,
    ← Real.mul_rpow hx.le (inv_nonneg.mpr hx.le), mul_inv_cancel₀ hx.ne', Real.one_rpow,
    one_mul, inv_mul_eq_div]

private lemma integral_rpow_mul_exp_neg_div_Ioi {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-(u / x)) = x ^ a * Real.Gamma a := by
  have hsc := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) 0
    (inv_pos.mpr hx)
  rw [mul_zero, smul_eq_mul, inv_inv, integral_rpow_mul_exp_neg_Ioi ha] at hsc
  have hrewrite :
      (∫ u in Set.Ioi (0 : ℝ), (x⁻¹ * u) ^ (a - 1) * Real.exp (-(x⁻¹ * u))) =
        x ^ (-(a - 1)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-(u / x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.mul_rpow (inv_nonneg.mpr hx.le) hu.le, Real.rpow_neg hx.le, Real.inv_rpow hx.le]
    simp only [inv_mul_eq_div]
    ring
  rw [hrewrite] at hsc
  have hpow : x ^ (a - 1) * x ^ (-(a - 1)) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hmul : x ^ (a - 1) * (x * Real.Gamma a) = x ^ a * Real.Gamma a := by
    have hx1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    conv_lhs => rhs; lhs; rw [hx1]
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
  calc ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-(u / x))
      = x ^ (a - 1) * (x ^ (-(a - 1)) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-(u / x))) := by
          rw [← mul_assoc, hpow, one_mul]
    _ = x ^ (a - 1) * (x * Real.Gamma a) := by rw [hsc]
    _ = x ^ a * Real.Gamma a := hmul

private lemma gigKernel_two_two_mul_eq (ν u x : ℝ) (hx : 0 < x) :
    ProbabilityTheory.gigKernel ν 2 (2 * u) x =
      Real.exp (-(u / x)) * x ^ (ν - 1) * Real.exp (-x) := by
  rw [ProbabilityTheory.gigKernel_of_pos ν 2 (2 * u) hx]
  have hexp : Real.exp (-(2 * x + (2 * u) / x) / 2) = Real.exp (-(u / x)) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; field_simp [hx.ne']; ring
  rw [hexp]; ring

private lemma gigNormConst_two_two_mul_eq (ν u : ℝ) :
    ProbabilityTheory.gigNormConst ν 2 (2 * u) =
      2 * u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u) := by
  rw [ProbabilityTheory.gigNormConst_def]
  have hdiv : (2 * u) / 2 = u := by ring
  have hsqrt : Real.sqrt (2 * (2 * u)) = 2 * Real.sqrt u := by
    rw [show 2 * (2 * u) = 4 * u by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hdiv, hsqrt]

/-- Basset--Macdonald generalized inverse Gaussian integral evaluation on `(0, ∞)` for `0 < u`. -/
theorem integral_exp_neg_div_mul_rpow_mul_exp_neg_Ioi (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(u / x)) * x ^ (ν - 1) * Real.exp (-x) =
      2 * u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u) := by
  rw [← gigNormConst_two_two_mul_eq ν u,
    ← ProbabilityTheory.integral_gigKernel_Ioi ν (by norm_num : (0 : ℝ) < 2)
      (by positivity : 0 < 2 * u)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (gigKernel_two_two_mul_eq ν u x hx).symm

private lemma lintegral_ofReal_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → ℝ}
    (hf_nn : ∀ x ∈ s, 0 ≤ f x) (hf_int : IntegrableOn f s μ) :
    ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  have hnn_ae : ∀ᵐ x ∂(μ.restrict s), 0 ≤ f x :=
    (ae_restrict_iff' hs).mpr (Eventually.of_forall hf_nn)
  have heq : ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ = ∫⁻ x in s, ‖f x‖ₑ ∂μ :=
    setLIntegral_congr_fun hs fun x hx ↦ (Real.eNorm_eq_ofReal (hf_nn x hx)).symm
  rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hf_int.aestronglyMeasurable,
    ENNReal.ofReal_toReal (heq ▸ hf_int.2.ne)]

private lemma continuousOn_rpow_mul_besselK_two_sqrt (α ν : ℝ) :
    ContinuousOn (fun u : ℝ ↦ u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)) (Set.Ioi 0) := by
  have hpow : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1)) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)
  have harg : ContinuousOn (fun u : ℝ ↦ 2 * Real.sqrt u) (Set.Ioi 0) :=
    continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hmaps : Set.MapsTo (fun u : ℝ ↦ 2 * Real.sqrt u) (Set.Ioi 0) (Set.Ioi 0) :=
    fun _ hx ↦ mul_pos two_pos (Real.sqrt_pos.mpr hx)
  exact hpow.mul ((Real.contDiffOn_besselK_Ioi ν).continuousOn.comp harg hmaps)

private lemma lintegral_two_mul_rpow_mul_besselK_two_sqrt {α ν : ℝ}
    (h1 : 0 < α - ν / 2) (h2 : 0 < α + ν / 2) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))) ∂volume =
      ENNReal.ofReal (Real.Gamma (α - ν / 2) * Real.Gamma (α + ν / 2)) := by
  let F : ℝ → ℝ → ℝ := fun u x ↦ u ^ (α - ν / 2 - 1) * ProbabilityTheory.gigKernel ν 2 (2 * u) x
  have hF_meas : Measurable (Function.uncurry fun u x : ℝ ↦ ENNReal.ofReal (F u x)) := by
    have hpow : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (α - ν / 2 - 1) := measurable_fst.pow_const _
    have hgig : Measurable fun p : ℝ × ℝ ↦ ProbabilityTheory.gigKernel ν 2 (2 * p.1) p.2 :=
      ProbabilityTheory.measurable_uncurry_gigKernel.comp
        ((measurable_const.prodMk ((measurable_const.prodMk (measurable_const.mul measurable_fst))))
          |>.prodMk measurable_snd)
    exact (hpow.mul hgig).ennreal_ofReal
  have hF_nn : ∀ u x : ℝ, 0 < u → 0 < x → 0 ≤ F u x := fun u x hu _ ↦
    mul_nonneg (Real.rpow_nonneg hu.le _) (ProbabilityTheory.gigKernel_nonneg ν 2 (2 * u) x)
  have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (F u x) ∂volume =
        ENNReal.ofReal (2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))) := by
    intro u (hu : 0 < u)
    have hint_x : IntegrableOn (F u) (Set.Ioi 0) volume :=
      (ProbabilityTheory.integrableOn_gigKernel_Ioi ν (by norm_num : (0 : ℝ) < 2)
        (by positivity : 0 < 2 * u)).const_mul (u ^ (α - ν / 2 - 1))
    rw [lintegral_ofReal_eq_ofReal_integral measurableSet_Ioi
      (fun x hx ↦ hF_nn u x hu hx) hint_x]
    congr 1
    dsimp only [F]
    rw [integral_const_mul,
      ProbabilityTheory.integral_gigKernel_Ioi ν (by norm_num : (0 : ℝ) < 2)
        (by positivity : 0 < 2 * u),
      gigNormConst_two_two_mul_eq ν u]
    have hpow : u ^ (α - ν / 2 - 1) * u ^ (ν / 2) = u ^ (α - 1) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    rw [show u ^ (α - ν / 2 - 1) * (2 * u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u)) =
      2 * ((u ^ (α - ν / 2 - 1) * u ^ (ν / 2)) * Real.besselK ν (2 * Real.sqrt u)) by ring, hpow]
  have hinner_x : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F u x) ∂volume =
        ENNReal.ofReal (Real.Gamma (α - ν / 2) * (x ^ ((α + ν / 2) - 1) * Real.exp (-x))) := by
    intro x (hx : 0 < x)
    have hF_eq : ∀ u ∈ Set.Ioi (0 : ℝ), F u x =
        (x ^ (ν - 1) * Real.exp (-x)) *
          (u ^ ((α - ν / 2) - 1) * Real.exp (-(u / x))) := fun u _ ↦ by
      dsimp only [F]; rw [gigKernel_two_two_mul_eq ν u x hx]; ring
    have hmul : IntegrableOn
        (fun u : ℝ ↦ (x ^ (ν - 1) * Real.exp (-x)) *
          (u ^ ((α - ν / 2) - 1) * Real.exp (-(u / x))))
        (Set.Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_div_Ioi h1 hx).const_mul _
    have hint_u : IntegrableOn (fun u ↦ F u x) (Set.Ioi 0) volume :=
      hmul.congr_fun (fun u hu ↦ (hF_eq u hu).symm) measurableSet_Ioi
    rw [lintegral_ofReal_eq_ofReal_integral measurableSet_Ioi
      (fun u hu ↦ hF_nn u x hu hx) hint_u]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi hF_eq, integral_const_mul,
      integral_rpow_mul_exp_neg_div_Ioi h1 hx]
    have hpow : x ^ (ν - 1) * x ^ (α - ν / 2) = x ^ ((α + ν / 2) - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [show x ^ (ν - 1) * Real.exp (-x) * (x ^ (α - ν / 2) * Real.Gamma (α - ν / 2)) =
      Real.Gamma (α - ν / 2) * ((x ^ (ν - 1) * x ^ (α - ν / 2)) * Real.exp (-x)) by ring, hpow]
  have houter_x :
      ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal
            (Real.Gamma (α - ν / 2) * (x ^ ((α + ν / 2) - 1) * Real.exp (-x))) ∂volume =
        ENNReal.ofReal (Real.Gamma (α - ν / 2) * Real.Gamma (α + ν / 2)) := by
    have hint_x : IntegrableOn
        (fun x : ℝ ↦ Real.Gamma (α - ν / 2) * (x ^ ((α + ν / 2) - 1) * Real.exp (-x)))
        (Set.Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_Ioi h2).const_mul (Real.Gamma (α - ν / 2))
    rw [lintegral_ofReal_eq_ofReal_integral measurableSet_Ioi
      (fun x (hx : 0 < x) ↦ mul_nonneg (Real.Gamma_pos_of_pos h1).le
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)) hint_x,
      integral_const_mul, integral_rpow_mul_exp_neg_Ioi h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ (hinner_u u hu).symm),
    lintegral_lintegral_swap hF_meas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hinner_x, houter_x]

/-- Integrability of `u ↦ u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)` on `(0, ∞)` whenever
`0 < α - ν / 2` and `0 < α + ν / 2`. -/
theorem integrableOn_rpow_mul_besselK_two_sqrt {α ν : ℝ}
    (h1 : 0 < α - ν / 2) (h2 : 0 < α + ν / 2) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)) (Set.Ioi 0) := by
  have h2int : IntegrableOn
      (fun u : ℝ ↦ 2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))) (Set.Ioi 0) := by
    refine ⟨((continuousOn_rpow_mul_besselK_two_sqrt α ν).const_mul 2).aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ u in Set.Ioi (0 : ℝ),
          ‖2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))‖ₑ ∂volume =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
        Real.eNorm_eq_ofReal (mul_nonneg two_pos.le (mul_nonneg (Real.rpow_nonneg hu.le _)
          (Real.besselK_pos ν (mul_pos two_pos (Real.sqrt_pos.mpr hu))).le))
    rw [heq, lintegral_two_mul_rpow_mul_besselK_two_sqrt h1 h2]
    exact ENNReal.ofReal_lt_top
  have hhalf : IntegrableOn
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u))))
      (Set.Ioi 0) volume := h2int.const_mul (1 / 2 : ℝ)
  exact hhalf.congr_fun (fun u _ ↦ by dsimp only; ring) measurableSet_Ioi

/-- Mellin moment formula `∫_0^∞ u^{α - 1} K_ν(2 √u) du = (1 / 2) Γ(α - ν / 2) Γ(α + ν / 2)` for
`0 < α - ν / 2` and `0 < α + ν / 2`. -/
theorem integral_rpow_mul_besselK_two_sqrt {α ν : ℝ}
    (h1 : 0 < α - ν / 2) (h2 : 0 < α + ν / 2) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u) =
      (1 / 2) * Real.Gamma (α - ν / 2) * Real.Gamma (α + ν / 2) := by
  have h2int := (integrableOn_rpow_mul_besselK_two_sqrt h1 h2).const_mul (2 : ℝ)
  have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ 2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) ↦
      mul_nonneg two_pos.le (mul_nonneg (Real.rpow_nonneg hu.le _)
        (Real.besselK_pos ν (mul_pos two_pos (Real.sqrt_pos.mpr hu))).le))
  have h2val : ∫ u in Set.Ioi (0 : ℝ), 2 * (u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)) =
      Real.Gamma (α - ν / 2) * Real.Gamma (α + ν / 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn h2int.aestronglyMeasurable,
      lintegral_two_mul_rpow_mul_besselK_two_sqrt h1 h2,
      ENNReal.toReal_ofReal (mul_nonneg (Real.Gamma_pos_of_pos h1).le
        (Real.Gamma_pos_of_pos h2).le)]
  rw [integral_const_mul] at h2val
  linarith

/-- Specialization `∫_0^∞ u^{ν / 2} K_ν(2 √u) du = (1 / 2) Γ(ν + 1)` for `-1 < ν`. -/
theorem integral_rpow_half_mul_besselK_two_sqrt {ν : ℝ} (hν : -1 < ν) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u) =
      (1 / 2) * Real.Gamma (ν + 1) := by
  have h := integral_rpow_mul_besselK_two_sqrt (α := ν / 2 + 1) (ν := ν)
    (by ring_nf; exact zero_lt_one) (by ring_nf; linarith)
  rwa [show (ν / 2 + 1) - 1 = ν / 2 by ring, show (ν / 2 + 1) - ν / 2 = 1 by ring,
    show (ν / 2 + 1) + ν / 2 = ν + 1 by ring, Real.Gamma_one, mul_one] at h

end BesselKMoments

/-! ### Formal Integral Counterexamples for the Paper's Marginal PDF -/

section MarginalPdfCounterexamples

private lemma integrableOn_scaled_rpow_half_mul_besselK {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    IntegrableOn (fun lam : ℝ ↦ (lam / c) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (lam / c)))
      (Set.Ioi 0) volume := by
  have h1 : 0 < (ν / 2 + 1) - ν / 2 := by ring_nf; exact zero_lt_one
  have h2 : 0 < (ν / 2 + 1) + ν / 2 := by ring_nf; linarith
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u))
      (Set.Ioi 0) volume := by
    simpa [add_sub_cancel_right] using integrableOn_rpow_mul_besselK_two_sqrt h1 h2
  have hcomp : IntegrableOn
      (fun lam : ℝ ↦ (c⁻¹ * lam) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (c⁻¹ * lam)))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u)) 0 (inv_pos.mpr hc)).mpr
      (by simpa using hbase)
  refine hcomp.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [inv_mul_eq_div]

private lemma integral_scaled_rpow_half_mul_besselK {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    ∫ lam in Set.Ioi (0 : ℝ), (lam / c) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (lam / c)) =
      c * ((1 / 2) * Real.Gamma (ν + 1)) := by
  have hsc := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt u)) 0 (inv_pos.mpr hc)
  rw [mul_zero, smul_eq_mul, inv_inv, integral_rpow_half_mul_besselK_two_sqrt hν] at hsc
  have hcongr : (∫ lam in Set.Ioi (0 : ℝ),
        (c⁻¹ * lam) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (c⁻¹ * lam))) =
      ∫ lam in Set.Ioi (0 : ℝ),
        (lam / c) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (lam / c)) :=
    setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by rw [inv_mul_eq_div]
  rwa [hcongr] at hsc

/-- Closed-form integral of `paperMarginalPdf 1 1 1 1 (fun _ ↦ γ₀)` on `(0, ∞)` for `0 < γ₀`. -/
theorem integral_paperMarginalPdf_one_one {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∫ lam in Set.Ioi (0 : ℝ), paperMarginalPdf 1 1 1 1 (fun _ ↦ γ₀) lam = γ₀ / 2 := by
  have hK : wishartNormConst 1 1 = 1 := by
    rw [wishartNormConst_def, Fin.prod_univ_one]
    simp [Real.Gamma_one]
  have hfun : (fun lam : ℝ ↦ paperMarginalPdf 1 1 1 1 (fun _ ↦ γ₀) lam) =
      fun lam : ℝ ↦ (lam / γ₀) ^ ((0 : ℝ) / 2) * Real.besselK 0 (2 * Real.sqrt (lam / γ₀)) := by
    funext lam
    rw [paperMarginalPdf_def, hK]
    have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
    have hfilt : Finset.univ.filter (fun k : Fin 1 ↦ 1 - 1 ≤ k.val) = Finset.univ := by
      ext k; fin_cases k; simp
    rw [Fin.prod_univ_one, hIoi, Finset.prod_empty, Nat.cast_one, mul_one, div_one, one_mul,
      hfilt, Fin.sum_univ_one, Fin.sum_univ_one, gammaMomentCofactor_fin_one]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero, mul_one]
    norm_num
  rw [hfun, integral_scaled_rpow_half_mul_besselK (by norm_num : (-1 : ℝ) < 0) hγ₀,
    zero_add, Real.Gamma_one]
  ring

/-- Counterexample (`q = M = p = s = 1`, `γ = ![1]`): `paperMarginalPdf` integrates to `1 / 2 ≠ 1`
on `(0, ∞)`. -/
theorem integral_paperMarginalPdf_one_one_counterexample :
    ∫ lam in Set.Ioi (0 : ℝ), paperMarginalPdf 1 1 1 1 ![1] lam = 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 := by
  have heq : (![1] : Fin 1 → ℝ) = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i; simp
  rw [heq, integral_paperMarginalPdf_one_one zero_lt_one]
  exact ⟨by norm_num, by norm_num⟩

/-- Closed-form integral of `paperMarginalPdf 2 1 2 1 ![γ₀, γ₁]` on `(0, ∞)` for `0 < γ₀`,
`0 < γ₁`, and `γ₀ ≠ γ₁`. -/
theorem integral_paperMarginalPdf_two_one {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hne : γ₀ ≠ γ₁) :
    ∫ lam in Set.Ioi (0 : ℝ), paperMarginalPdf 2 1 2 1 ![γ₀, γ₁] lam =
      (γ₁ - γ₀ / 2) / (γ₁ - γ₀) := by
  have hK : wishartNormConst 2 2 = 1 := by
    rw [wishartNormConst_def, Fin.prod_univ_two]; simp
  have hcof0 : gammaMomentCofactor 2 2 0 1 = -1 := by
    rw [gammaMomentCofactor_eq_det_submatrix 2 1 0 1, Matrix.det_fin_one]
    norm_num [Real.Gamma_two]
  have hcof1 : gammaMomentCofactor 2 2 1 1 = 1 := by
    rw [gammaMomentCofactor_eq_det_submatrix 2 1 1 1, Matrix.det_fin_one]; simp
  have hcongr : ∀ lam ∈ Set.Ioi (0 : ℝ),
      paperMarginalPdf 2 1 2 1 ![γ₀, γ₁] lam =
        (1 / (γ₁ - γ₀)) *
          ((lam / γ₁) ^ ((2 : ℝ) / 2) * Real.besselK 2 (2 * Real.sqrt (lam / γ₁)) -
            (lam / γ₀) ^ ((1 : ℝ) / 2) * Real.besselK 1 (2 * Real.sqrt (lam / γ₀))) := by
    intro lam (hlam : 0 < lam)
    rw [paperMarginalPdf_def, hK]
    have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ 2 - 1 ≤ k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [Fin.prod_univ_two, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, one_mul, hfilt,
      Fin.sum_univ_two]
    simp only [Finset.sum_singleton, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hcof0, hcof1]
    have hnorm : ((1 : ℝ) + ((2 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) + 2 * 1 + 0) / 2 = 1 / 2 ∧
        ((1 : ℝ) + ((2 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) + 2 * 1 + 1) / 2 = 2 / 2 ∧
        (((2 : ℕ) : ℝ) - (1 : ℝ) + 0) / 2 = 1 / 2 ∧
        (((2 : ℕ) : ℝ) - (1 : ℝ) + 1) / 2 = 2 / 2 ∧
        ((2 : ℕ) : ℝ) - (1 : ℝ) + 0 = 1 ∧ ((2 : ℕ) : ℝ) - (1 : ℝ) + 1 = 2 ∧
        Real.Gamma ((1 : ℝ) - ((2 : ℕ) : ℝ) + 1 + 1) = 1 := by norm_num
    rw [hnorm.2.2.2.2.2.2, hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1,
      hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1, one_mul, one_mul,
      ← Real.div_rpow hlam.le hγ₀.le, ← Real.div_rpow hlam.le hγ₁.le]
    ring
  have hint0 := integrableOn_scaled_rpow_half_mul_besselK (ν := 1) (by norm_num) hγ₀
  have hint1 := integrableOn_scaled_rpow_half_mul_besselK (ν := 2) (by norm_num) hγ₁
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint0,
    integral_scaled_rpow_half_mul_besselK (ν := 2) (by norm_num) hγ₁,
    integral_scaled_rpow_half_mul_besselK (ν := 1) (by norm_num) hγ₀]
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one zero_lt_one.ne', Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
      show (2 : ℝ) = 1 + 1 by norm_num, hG2, mul_one]
  rw [hG2, hG3]
  have hdiff : γ₁ - γ₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hdiff]

/-- Counterexample (`q = 2, M = 1, p = 2, s = 1`): `paperMarginalPdf 2 1 2 1 ![1, 2]` integrates to
`3 / 2 ≠ 1` and `paperMarginalPdf 2 1 2 1 ![2, 1]` integrates to `0 ≠ 1` on `(0, ∞)`. -/
theorem integral_paperMarginalPdf_two_one_counterexample :
    (∫ lam in Set.Ioi (0 : ℝ), paperMarginalPdf 2 1 2 1 ![1, 2] lam = 3 / 2 ∧ (3 / 2 : ℝ) ≠ 1) ∧
      (∫ lam in Set.Ioi (0 : ℝ), paperMarginalPdf 2 1 2 1 ![2, 1] lam = 0 ∧ (0 : ℝ) ≠ 1) := by
  have h12 := integral_paperMarginalPdf_two_one (γ₀ := 1) (γ₁ := 2) zero_lt_one (by norm_num)
    (by norm_num)
  have h21 := integral_paperMarginalPdf_two_one (γ₀ := 2) (γ₁ := 1) (by norm_num) zero_lt_one
    (by norm_num)
  norm_num at h12 h21
  exact ⟨⟨h12, by norm_num⟩, ⟨h21, by norm_num⟩⟩

end MarginalPdfCounterexamples

/-! ### Repaired Conditional and Marginal Eigenvalue PDFs -/

section RepairedConditionalAndMarginalPDF

/-- Conditional eigenvalue matrix `D_k(λ)` (Jin et al., 2010), whose `k`-th column is replaced by
`m ↦ exp(-λ / c_m) c_m^{q - M - 1}` and whose remaining columns are Vandermonde powers
`m ↦ c_m^n`. -/
def condEigenvalueMatrix (q M : ℕ) (c : Fin q → ℝ) (lam : ℝ) (k : Fin q) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun m n : Fin q ↦
    if n = k then Real.exp (-(lam / c m)) * (c m) ^ ((q : ℝ) - (M : ℝ) - 1)
    else (c m) ^ n.val

/-- Definitional expansion of `condEigenvalueMatrix`. -/
theorem condEigenvalueMatrix_def (q M : ℕ) (c : Fin q → ℝ) (lam : ℝ) (k : Fin q) :
    condEigenvalueMatrix q M c lam k =
      Matrix.of fun m n : Fin q ↦
        if n = k then Real.exp (-(lam / c m)) * (c m) ^ ((q : ℝ) - (M : ℝ) - 1)
        else (c m) ^ n.val :=
  (rfl)

/-- Entrywise evaluation of `condEigenvalueMatrix`. -/
@[simp]
theorem condEigenvalueMatrix_apply (q M : ℕ) (c : Fin q → ℝ) (lam : ℝ) (k m n : Fin q) :
    condEigenvalueMatrix q M c lam k m n =
      if n = k then Real.exp (-(lam / c m)) * (c m) ^ ((q : ℝ) - (M : ℝ) - 1)
      else (c m) ^ n.val := by
  rw [condEigenvalueMatrix_def, Matrix.of_apply]

/-- Conditional unordered eigenvalue probability density function `f_{λ | c}(λ)` on `(0, ∞)`
(Jin et al., 2010). -/
def condUnorderedEigenvaluePdf (q M s : ℕ) (c : Fin q → ℝ) (lam : ℝ) : ℝ :=
  (1 / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (c j - c i))) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
      lam ^ (M + k.val - q) / Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
        (condEigenvalueMatrix q M c lam k).det

/-- Definitional expansion of `condUnorderedEigenvaluePdf`. -/
theorem condUnorderedEigenvaluePdf_def (q M s : ℕ) (c : Fin q → ℝ) (lam : ℝ) :
    condUnorderedEigenvaluePdf q M s c lam =
      (1 / ((s : ℝ) * ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (c j - c i))) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ q - s ≤ k.val),
          lam ^ (M + k.val - q) / Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
            (condEigenvalueMatrix q M c lam k).det :=
  (rfl)

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(a * x))) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_rpow_mul_exp_neg_Ioi (by positivity : (0 : ℝ) < (n + 1 : ℕ))).congr_fun
      (fun u _ ↦ by dsimp only; rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast])
      measurableSet_Ioi
  have hcomp : IntegrableOn (fun x : ℝ ↦ (a * x) ^ n * Real.exp (-(a * x)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ n * Real.exp (-u)) 0 ha).mpr (by simpa using h1)
  have hmul : IntegrableOn (fun x : ℝ ↦ (a ^ n)⁻¹ * ((a * x) ^ n * Real.exp (-(a * x))))
      (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (a ^ n)⁻¹
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ha.ne'), one_mul]

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(a * x)) =
      Real.Gamma ((n + 1 : ℕ) : ℝ) / a ^ (n + 1) := by
  have h1 : ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) = Real.Gamma ((n + 1 : ℕ) : ℝ) := by
    rw [← integral_rpow_mul_exp_neg_Ioi (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
  have hsc := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ n * Real.exp (-u)) 0 ha
  rw [mul_zero, smul_eq_mul, h1] at hsc
  have hrew : (∫ x in Set.Ioi (0 : ℝ), (a * x) ^ n * Real.exp (-(a * x))) =
      a ^ n * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(a * x)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_pow]; ring
  rw [hrew] at hsc
  have hne : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  calc ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(a * x))
      = (a ^ n)⁻¹ * (a⁻¹ * Real.Gamma ((n + 1 : ℕ) : ℝ)) := by
          rw [← hsc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = Real.Gamma ((n + 1 : ℕ) : ℝ) / a ^ (n + 1) := by
          rw [pow_succ', div_eq_mul_inv, mul_inv_rev]; ring

private lemma condMatrix_term_eq_sum_perm (q M : ℕ) (c : Fin q → ℝ) (k : Fin q) (lam : ℝ) :
    lam ^ (M + k.val - q) / Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
        (condEigenvalueMatrix q M c lam k).det =
      ∑ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℝ) * (∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) *
            (c (σ k)) ^ ((q : ℝ) - (M : ℝ) - 1) /
          Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1)) *
          (lam ^ (M + k.val - q) * Real.exp (-((c (σ k))⁻¹ * lam))) := by
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
  have herase : ∏ j ∈ Finset.univ.erase k, condEigenvalueMatrix q M c lam k (σ j) j =
      ∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [condEigenvalueMatrix_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [herase, condEigenvalueMatrix_apply, ite_eq_left rfl,
    show -(lam / c (σ k)) = -((c (σ k))⁻¹ * lam) by rw [div_eq_mul_inv]; ring]
  simp only [Units.smul_def, zsmul_eq_mul]; ring

private lemma integrableOn_condMatrix_term_Ioi (q M : ℕ) {c : Fin q → ℝ}
    (hc : ∀ i, 0 < c i) (k : Fin q) :
    IntegrableOn
      (fun lam : ℝ ↦
        lam ^ (M + k.val - q) / Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
          (condEigenvalueMatrix q M c lam k).det)
      (Set.Ioi 0) volume := by
  have heq : (fun lam : ℝ ↦
        lam ^ (M + k.val - q) / Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1) *
          (condEigenvalueMatrix q M c lam k).det) =
      fun lam : ℝ ↦ ∑ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℝ) * (∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) *
            (c (σ k)) ^ ((q : ℝ) - (M : ℝ) - 1) /
          Real.Gamma ((M : ℝ) - (q : ℝ) + (k.val : ℝ) + 1)) *
          (lam ^ (M + k.val - q) * Real.exp (-((c (σ k))⁻¹ * lam))) :=
    funext (condMatrix_term_eq_sum_perm q M c k)
  rw [heq]
  exact integrable_finsetSum _ fun σ _ ↦
    (integrableOn_pow_mul_exp_neg_mul_Ioi (M + k.val - q) (inv_pos.mpr (hc (σ k)))).const_mul _

/-- `condUnorderedEigenvaluePdf q M s c` is integrable on `(0, ∞)` whenever `∀ i, 0 < c i`. -/
theorem integrableOn_condUnorderedEigenvaluePdf_Ioi {q M s : ℕ}
    {c : Fin q → ℝ} (hc : ∀ i, 0 < c i) :
    IntegrableOn (condUnorderedEigenvaluePdf q M s c) (Set.Ioi 0) :=
  (integrable_finsetSum _ fun k _ ↦ integrableOn_condMatrix_term_Ioi q M hc k).const_mul _

/-- **Unit normalization of the conditional eigenvalue density**: for `1 ≤ q`, `1 ≤ s`,
`s ≤ min M q`, `∀ i, 0 < c i`, and `Function.Injective c`, `condUnorderedEigenvaluePdf q M s c`
integrates to `1` over `(0, ∞)`. -/
theorem integral_condUnorderedEigenvaluePdf_Ioi {q M s : ℕ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hs_le : s ≤ min M q)
    {c : Fin q → ℝ} (hc : ∀ i, 0 < c i) (hinj : Function.Injective c) :
    ∫ lam in Set.Ioi (0 : ℝ), condUnorderedEigenvaluePdf q M s c lam = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hsM : s ≤ M := le_trans hs_le (min_le_left M (r + 1))
  have hsq : s ≤ r + 1 := le_trans hs_le (min_le_right M (r + 1))
  let V : ℝ := ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (c j - c i)
  have hV_ne : V ≠ 0 := by
    have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    rwa [Matrix.det_vandermonde] at hv
  let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun k : Fin (r + 1) ↦ r + 1 - s ≤ k.val)
  have hS_card : S.card = s := by
    let f : Fin s ↪ Fin (r + 1) :=
      { toFun := fun j ↦ ⟨r + 1 - s + j.val, by have := j.isLt; omega⟩
        inj' := fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
    have hmap : Finset.univ.map f = S := by
      ext k
      simp only [Finset.mem_map, Finset.mem_univ, true_and, S, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; change r + 1 - s ≤ r + 1 - s + j.val; omega,
        fun hk ↦ ⟨⟨k.val - (r + 1 - s), by have := k.isLt; omega⟩,
          Fin.ext (by change r + 1 - s + (k.val - (r + 1 - s)) = k.val; omega)⟩⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hterm_int : ∀ k ∈ S,
      ∫ lam in Set.Ioi (0 : ℝ),
        lam ^ (M + k.val - (r + 1)) /
          Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1) *
          (condEigenvalueMatrix (r + 1) M c lam k).det = V := by
    intro k hk
    have hk_ge : r + 1 - s ≤ k.val := (Finset.mem_filter.mp hk).2
    have hq_le : r + 1 ≤ M + k.val := by omega
    have hgamma_arg :
        (M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1 =
          ((M + k.val - (r + 1) + 1 : ℕ) : ℝ) := by
      push_cast [hq_le]; ring
    have hgamma_ne : Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1) ≠ 0 := by
      rw [hgamma_arg]; exact (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp_rw [condMatrix_term_eq_sum_perm (r + 1) M c k]
    rw [integral_finsetSum _ fun σ _ ↦
      (integrableOn_pow_mul_exp_neg_mul_Ioi (M + k.val - (r + 1))
        (inv_pos.mpr (hc (σ k)))).const_mul _]
    have hperm : ∀ σ : Equiv.Perm (Fin (r + 1)),
        ∫ lam in Set.Ioi (0 : ℝ),
          ((Equiv.Perm.sign σ : ℝ) * (∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) *
              (c (σ k)) ^ (((r + 1 : ℕ) : ℝ) - (M : ℝ) - 1) /
            Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1)) *
            (lam ^ (M + k.val - (r + 1)) * Real.exp (-((c (σ k))⁻¹ * lam))) =
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin (r + 1), (c (σ j)) ^ j.val := by
      intro σ
      rw [integral_const_mul,
        integral_pow_mul_exp_neg_mul_Ioi (M + k.val - (r + 1)) (inv_pos.mpr (hc (σ k))),
        ← hgamma_arg, inv_pow, div_inv_eq_mul]
      have hpow_c :
          (c (σ k)) ^ (((r + 1 : ℕ) : ℝ) - (M : ℝ) - 1) * (c (σ k)) ^ (M + k.val - (r + 1) + 1) =
            (c (σ k)) ^ k.val := by
        rw [← Real.rpow_natCast (c (σ k)) (M + k.val - (r + 1) + 1), ← Real.rpow_add (hc (σ k))]
        have hexp :
            (((r + 1 : ℕ) : ℝ) - (M : ℝ) - 1) + ((M + k.val - (r + 1) + 1 : ℕ) : ℝ) =
              (k.val : ℝ) := by rw [← hgamma_arg]; ring
        rw [hexp, Real.rpow_natCast]
      have hprod_c : (∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) * (c (σ k)) ^ k.val =
          ∏ j : Fin (r + 1), (c (σ j)) ^ j.val :=
        Finset.prod_erase_mul Finset.univ (fun j : Fin (r + 1) ↦ (c (σ j)) ^ j.val)
          (Finset.mem_univ k)
      have hrearr :
          ((Equiv.Perm.sign σ : ℝ) * (∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) *
              (c (σ k)) ^ (((r + 1 : ℕ) : ℝ) - (M : ℝ) - 1) /
            Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1)) *
            (Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1) *
              (c (σ k)) ^ (M + k.val - (r + 1) + 1)) =
          (Equiv.Perm.sign σ : ℝ) *
            ((∏ j ∈ Finset.univ.erase k, (c (σ j)) ^ j.val) *
              ((c (σ k)) ^ (((r + 1 : ℕ) : ℝ) - (M : ℝ) - 1) *
                (c (σ k)) ^ (M + k.val - (r + 1) + 1))) *
            (Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1) /
              Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1)) := by ring
      rw [hrearr, hpow_c, hprod_c, div_self hgamma_ne, mul_one]
    simp_rw [hperm]
    dsimp only [V]
    rw [← Matrix.det_vandermonde c, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp [Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]
  have hfun_eq : (fun lam : ℝ ↦ condUnorderedEigenvaluePdf (r + 1) M s c lam) =
      fun lam : ℝ ↦ (1 / ((s : ℝ) * V)) *
        ∑ k ∈ S,
          lam ^ (M + k.val - (r + 1)) /
            Real.Gamma ((M : ℝ) - ((r + 1 : ℕ) : ℝ) + (k.val : ℝ) + 1) *
            (condEigenvalueMatrix (r + 1) M c lam k).det := rfl
  rw [hfun_eq, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrableOn_condMatrix_term_Ioi (r + 1) M hc k,
    Finset.sum_congr rfl hterm_int, Finset.sum_const, hS_card, nsmul_eq_mul]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs_ne, hV_ne]

/-- At `q = 1, 1 ≤ M, s = 1`, `condUnorderedEigenvaluePdf` reduces to the exact Erlang/Gamma
density `λ^{M - 1} / (Γ(M) c_0^M) e^{-λ / c_0}`. -/
theorem condUnorderedEigenvaluePdf_one_left {M : ℕ} (hM : 1 ≤ M) (c : Fin 1 → ℝ) (lam : ℝ) :
    condUnorderedEigenvaluePdf 1 M 1 c lam =
      lam ^ (M - 1) / (Real.Gamma (M : ℝ) * c 0 ^ M) * Real.exp (-(lam / c 0)) := by
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  have hfilt : Finset.univ.filter (fun k : Fin 1 ↦ 1 - 1 ≤ k.val) = Finset.univ := by
    ext k; fin_cases k; simp
  rw [condUnorderedEigenvaluePdf_def, Fin.prod_univ_one, hIoi, Finset.prod_empty, Nat.cast_one,
    mul_one, div_one, one_mul, hfilt, Fin.sum_univ_one, Matrix.det_fin_one,
    condEigenvalueMatrix_apply, ite_eq_left rfl]
  simp only [Fin.val_zero, Nat.cast_one, CharP.cast_eq_zero]
  have hsub : M + 0 - 1 = M - 1 := by omega
  have hgarg : (M : ℝ) - 1 + 0 + 1 = (M : ℝ) := by ring
  have hpow : (c 0) ^ ((1 : ℝ) - (M : ℝ) - 1) = ((c 0) ^ M)⁻¹ := by
    rw [show (1 : ℝ) - (M : ℝ) - 1 = -((M : ℕ) : ℝ) by ring,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  rw [hsub, hgarg, hpow]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Nonnegativity of `condUnorderedEigenvaluePdf 1 M 1 c lam` for `1 ≤ M`, `0 ≤ c 0`, and
`0 ≤ lam`. -/
theorem condUnorderedEigenvaluePdf_nonneg_of_one_left {M : ℕ} (hM : 1 ≤ M) {c : Fin 1 → ℝ}
    (hc : 0 ≤ c 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ condUnorderedEigenvaluePdf 1 M 1 c lam := by
  rw [condUnorderedEigenvaluePdf_one_left hM c lam]
  have hgamma : 0 ≤ Real.Gamma (M : ℝ) :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).le
  exact mul_nonneg (div_nonneg (pow_nonneg hlam _) (mul_nonneg hgamma (pow_nonneg hc _)))
    (Real.exp_pos _).le

/-- Repaired marginal unordered eigenvalue PDF obtained by integrating `condUnorderedEigenvaluePdf`
against the exact scaled Wishart joint eigenvalue density `jointPdf` over `scaledOrderedCone γ`. -/
def repairedMarginalPdf (q M p s : ℕ) (γ : Fin q → ℝ) (lam : ℝ) : ℝ :=
  ∫ c in scaledOrderedCone γ, condUnorderedEigenvaluePdf q M s c lam * jointPdf p q γ c

/-- Definitional expansion of `repairedMarginalPdf`. -/
theorem repairedMarginalPdf_def (q M p s : ℕ) (γ : Fin q → ℝ) (lam : ℝ) :
    repairedMarginalPdf q M p s γ lam =
      ∫ c in scaledOrderedCone γ, condUnorderedEigenvaluePdf q M s c lam * jointPdf p q γ c :=
  (rfl)

/-- Exact closed-form evaluation of `repairedMarginalPdf` in the scalar (`q = 1, s = 1`) case for
`1 ≤ M`, `1 ≤ p`, `0 < γ₀`, and `0 < lam`. -/
theorem repairedMarginalPdf_one_left {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p)
    {γ₀ lam : ℝ} (hγ₀ : 0 < γ₀) (hlam : 0 < lam) :
    repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam =
      2 * lam ^ (((M : ℝ) + (p : ℝ)) / 2 - 1) /
        (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ (((M : ℝ) + (p : ℝ)) / 2)) *
        Real.besselK ((p : ℝ) - (M : ℝ)) (2 * Real.sqrt (lam / γ₀)) := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he_apply : ∀ x : ℝ, e x = fun _ : Fin 1 ↦ x := fun x ↦ funext fun i ↦ by fin_cases i; rfl
  have hpre : e ⁻¹' scaledOrderedCone (fun _ : Fin 1 ↦ γ₀) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, mem_scaledOrderedCone, Set.mem_Ioi, he_apply]
    exact ⟨fun h ↦ h.1 0, fun hx ↦ ⟨fun _ ↦ hx, fun i j hij ↦
      absurd (Subsingleton.elim i j) (ne_of_lt hij)⟩⟩
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hcov : repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam =
      ∫ x in Set.Ioi (0 : ℝ),
        condUnorderedEigenvaluePdf 1 M 1 (fun _ ↦ x) lam *
          jointPdf p 1 (fun _ ↦ γ₀) (fun _ ↦ x) := by
    rw [repairedMarginalPdf_def]
    refine (hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun c : Fin 1 → ℝ ↦
        condUnorderedEigenvaluePdf 1 M 1 c lam * jointPdf p 1 (fun _ ↦ γ₀) c)
      (scaledOrderedCone (fun _ : Fin 1 ↦ γ₀))).symm.trans ?_
    rw [hpre]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [he_apply x]
  have hK : wishartNormConst p 1 = (Real.Gamma (p : ℝ))⁻¹ := by
    rw [wishartNormConst_def, Fin.prod_univ_one]
    simp [Real.Gamma_one]
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      condUnorderedEigenvaluePdf 1 M 1 (fun _ ↦ x) lam *
          jointPdf p 1 (fun _ ↦ γ₀) (fun _ ↦ x) =
        (lam ^ (M - 1) / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ p)) *
          ProbabilityTheory.gigKernel ((p : ℝ) - (M : ℝ)) (2 / γ₀) (2 * lam) x := by
    intro x (hx : 0 < x)
    rw [condUnorderedEigenvaluePdf_one_left hM (fun _ ↦ x) lam,
      jointPdf_def, hK, Fin.prod_univ_one, Fin.prod_univ_one, hIoi, Finset.prod_empty, mul_one,
      ProbabilityTheory.gigKernel_of_pos ((p : ℝ) - (M : ℝ)) (2 / γ₀) (2 * lam) hx]
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1]
    have hxpow : x ^ (p - 1) * (x ^ M)⁻¹ = x ^ (((p : ℝ) - (M : ℝ)) - 1) := by
      rw [← Real.rpow_natCast x (p - 1), ← Real.rpow_natCast x M, ← Real.rpow_neg hx.le,
        ← Real.rpow_add hx, Nat.cast_sub hp, Nat.cast_one]
      congr 1; ring
    have hexp : Real.exp (-(lam / x)) * Real.exp (-(x / γ₀)) =
        Real.exp (-((2 / γ₀) * x + (2 * lam) / x) / 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hx.ne', hγ₀.ne']; ring
    have hcoeff : lam ^ (M - 1) / (Real.Gamma (M : ℝ) * x ^ M) * Real.exp (-(lam / x)) *
          ((Real.Gamma (p : ℝ))⁻¹ * (x ^ (p - 1) * Real.exp (-(x / γ₀)) / γ₀ ^ p)) =
        (lam ^ (M - 1) / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ p)) *
          ((x ^ (p - 1) * (x ^ M)⁻¹) * (Real.exp (-(lam / x)) * Real.exp (-(x / γ₀)))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hcoeff, hxpow, hexp]
  rw [hcov, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ProbabilityTheory.integral_gigKernel_Ioi ((p : ℝ) - (M : ℝ))
      (by positivity : 0 < 2 / γ₀) (by positivity : 0 < 2 * lam),
    ProbabilityTheory.gigNormConst_def]
  have hdiv : (2 * lam) / (2 / γ₀) = lam * γ₀ := by field_simp [hγ₀.ne']
  have hsqrt : Real.sqrt ((2 / γ₀) * (2 * lam)) = 2 * Real.sqrt (lam / γ₀) := by
    rw [show (2 / γ₀) * (2 * lam) = 4 * (lam / γ₀) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hdiv, hsqrt, Real.mul_rpow hlam.le hγ₀.le]
  have hlampow : lam ^ (M - 1) * lam ^ (((p : ℝ) - (M : ℝ)) / 2) =
      lam ^ (((M : ℝ) + (p : ℝ)) / 2 - 1) := by
    rw [← Real.rpow_natCast lam (M - 1), ← Real.rpow_add hlam, Nat.cast_sub hM, Nat.cast_one]
    congr 1; ring
  have hγpow : (γ₀ ^ p)⁻¹ * γ₀ ^ (((p : ℝ) - (M : ℝ)) / 2) =
      (γ₀ ^ (((M : ℝ) + (p : ℝ)) / 2))⁻¹ := by
    rw [← Real.rpow_natCast γ₀ p, ← Real.rpow_neg hγ₀.le, ← Real.rpow_add hγ₀,
      ← Real.rpow_neg hγ₀.le]
    congr 1; ring
  have hGM : Real.Gamma (M : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGP : Real.Gamma (p : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hγp : γ₀ ^ p ≠ 0 := (pow_pos hγ₀ p).ne'
  have hγmp : γ₀ ^ (((M : ℝ) + (p : ℝ)) / 2) ≠ 0 := (Real.rpow_pos_of_pos hγ₀ _).ne'
  have hrearr : (lam ^ (M - 1) / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ p)) *
        (2 * (lam ^ (((p : ℝ) - (M : ℝ)) / 2) * γ₀ ^ (((p : ℝ) - (M : ℝ)) / 2)) *
          Real.besselK ((p : ℝ) - (M : ℝ)) (2 * Real.sqrt (lam / γ₀))) =
      (2 * (lam ^ (M - 1) * lam ^ (((p : ℝ) - (M : ℝ)) / 2)) *
          ((γ₀ ^ p)⁻¹ * γ₀ ^ (((p : ℝ) - (M : ℝ)) / 2)) /
        (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ))) *
        Real.besselK ((p : ℝ) - (M : ℝ)) (2 * Real.sqrt (lam / γ₀)) := by
    field_simp [hGM, hGP, hγp]
  rw [hrearr, hlampow, hγpow]
  field_simp [hGM, hGP, hγmp]

/-- Nonnegativity of `repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam` for `1 ≤ M`, `0 ≤ γ₀`, and
`0 ≤ lam`. -/
theorem repairedMarginalPdf_one_left_nonneg {M p : ℕ} (hM : 1 ≤ M)
    {γ₀ lam : ℝ} (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) :
    0 ≤ repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam := by
  rw [repairedMarginalPdf_def]
  refine setIntegral_nonneg ?_ fun c hc ↦ ?_
  · have heq : scaledOrderedCone (fun _ : Fin 1 ↦ γ₀) =
        posOrthant 1 ∩ ⋂ (i : Fin 1) (j : Fin 1) (_ : i < j),
          {c : Fin 1 → ℝ | c i / γ₀ < c j / γ₀} := by
      ext c
      simp only [mem_scaledOrderedCone, Set.mem_inter_iff, mem_posOrthant, Set.mem_iInter,
        Set.mem_ofPred, StrictMono]
    rw [heq]
    exact (measurableSet_posOrthant 1).inter <| MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((measurable_pi_apply i).div_const _)
          ((measurable_pi_apply j).div_const _)
  · exact mul_nonneg
      (condUnorderedEigenvaluePdf_nonneg_of_one_left hM ((mem_scaledOrderedCone.mp hc).1 0).le hlam)
      (jointPdf_nonneg (fun _ ↦ hγ₀) (fun i ↦ ((mem_scaledOrderedCone.mp hc).1 i).le))

/-- **Unit normalization of the repaired scalar marginal PDF**: for `1 ≤ M`, `1 ≤ p`, and
`0 < γ₀`, `repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀)` integrates to `1` over `(0, ∞)`. -/
theorem integral_repairedMarginalPdf_one_left_Ioi {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∫ lam in Set.Ioi (0 : ℝ), repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam = 1 := by
  let α : ℝ := ((M : ℝ) + (p : ℝ)) / 2
  let ν : ℝ := (p : ℝ) - (M : ℝ)
  have h1 : 0 < α - ν / 2 := by
    have : α - ν / 2 = (M : ℝ) := by dsimp only [α, ν]; ring
    rw [this]; exact Nat.cast_pos.mpr (by omega)
  have h2 : 0 < α + ν / 2 := by
    have : α + ν / 2 = (p : ℝ) := by dsimp only [α, ν]; ring
    rw [this]; exact Nat.cast_pos.mpr (by omega)
  have hGM : Real.Gamma (M : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hGP : Real.Gamma (p : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hcongr : ∀ lam ∈ Set.Ioi (0 : ℝ),
      repairedMarginalPdf 1 M p 1 (fun _ ↦ γ₀) lam =
        (2 / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀)) *
          ((lam / γ₀) ^ (α - 1) * Real.besselK ν (2 * Real.sqrt (lam / γ₀))) := by
    intro lam (hlam : 0 < lam)
    rw [repairedMarginalPdf_one_left hM hp hγ₀ hlam, Real.div_rpow hlam.le hγ₀.le]
    have hγpow : γ₀ ^ (α - 1) * γ₀ = γ₀ ^ α := by
      have h1' : γ₀ = γ₀ ^ (1 : ℝ) := (Real.rpow_one γ₀).symm
      conv_lhs => rhs; rw [h1']
      rw [← Real.rpow_add hγ₀, sub_add_cancel]
    have hγam1 : γ₀ ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hγ₀ (α - 1)).ne'
    change 2 * lam ^ (α - 1) / (Real.Gamma (M : ℝ) * Real.Gamma (p : ℝ) * γ₀ ^ α) *
        Real.besselK ν (2 * Real.sqrt (lam / γ₀)) = _
    rw [← hγpow]
    field_simp [hGM, hGP, hγ₀.ne', hγam1]
  have hsc := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (α - 1) * Real.besselK ν (2 * Real.sqrt u)) 0 (inv_pos.mpr hγ₀)
  rw [mul_zero, smul_eq_mul, inv_inv, integral_rpow_mul_besselK_two_sqrt h1 h2] at hsc
  have hcongr_u : (∫ lam in Set.Ioi (0 : ℝ),
        (γ₀⁻¹ * lam) ^ (α - 1) * Real.besselK ν (2 * Real.sqrt (γ₀⁻¹ * lam))) =
      ∫ lam in Set.Ioi (0 : ℝ),
        (lam / γ₀) ^ (α - 1) * Real.besselK ν (2 * Real.sqrt (lam / γ₀)) :=
    setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by rw [inv_mul_eq_div]
  rw [hcongr_u] at hsc
  have hM_eq : α - ν / 2 = (M : ℝ) := by dsimp only [α, ν]; ring
  have hP_eq : α + ν / 2 = (p : ℝ) := by dsimp only [α, ν]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsc, hM_eq, hP_eq]
  field_simp [hGM, hGP, hγ₀.ne']

end RepairedConditionalAndMarginalPDF

/-! ### Isotropic LUE One-Point Density and Empirical Eigenvalue Expectation -/

section IsotropicLUEOnePoint

/-- Isotropic Laguerre Unitary Ensemble (LUE) one-point marginal eigenvalue probability density
`(q γ₀)⁻¹ K_q^{(p - q)}(λ / γ₀, λ / γ₀)` for `q × q` scaled complex Wishart matrices with `p`
degrees of freedom and scalar variance `γ₀`. -/
def isotropicLUEOnePointPdf (p q : ℕ) (γ₀ lam : ℝ) : ℝ :=
  (1 / ((q : ℝ) * γ₀)) * ProbabilityTheory.laguerreCDKernel (p - q) q (lam / γ₀) (lam / γ₀)

/-- Definitional expansion of `isotropicLUEOnePointPdf`. -/
theorem isotropicLUEOnePointPdf_def (p q : ℕ) (γ₀ lam : ℝ) :
    isotropicLUEOnePointPdf p q γ₀ lam =
      (1 / ((q : ℝ) * γ₀)) * ProbabilityTheory.laguerreCDKernel (p - q) q (lam / γ₀) (lam / γ₀) :=
  (rfl)

/-- `isotropicLUEOnePointPdf p q γ₀ lam` is nonnegative whenever `0 < γ₀`. -/
theorem isotropicLUEOnePointPdf_nonneg (p q : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (lam : ℝ) :
    0 ≤ isotropicLUEOnePointPdf p q γ₀ lam := by
  rw [isotropicLUEOnePointPdf_def, ProbabilityTheory.laguerreCDKernel_def]
  refine mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) hγ₀.le)) ?_
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

private lemma integrableOn_laguerreCDKernel_diag_Ioi (d q : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel d q x x) (Set.Ioi 0) volume := by
  have heq : (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel d q x x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range q,
        ProbabilityTheory.laguerrePhi d k x * ProbabilityTheory.laguerrePhi d k x :=
    funext fun x ↦ ProbabilityTheory.laguerreCDKernel_def d q x x
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ ProbabilityTheory.integrableOn_laguerrePhi_mul_Ioi d k k

private lemma integral_laguerreCDKernel_diag_Ioi (d q : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.laguerreCDKernel d q x x = (q : ℝ) := by
  have heq : (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel d q x x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range q,
        ProbabilityTheory.laguerrePhi d k x * ProbabilityTheory.laguerrePhi d k x :=
    funext fun x ↦ ProbabilityTheory.laguerreCDKernel_def d q x x
  rw [heq, integral_finsetSum _ fun k _ ↦ ProbabilityTheory.integrableOn_laguerrePhi_mul_Ioi d k k]
  simp [ProbabilityTheory.integral_laguerrePhi_mul_Ioi]

/-- `isotropicLUEOnePointPdf p q γ₀` is integrable on `(0, ∞)` whenever `0 < γ₀`. -/
theorem integrableOn_isotropicLUEOnePointPdf_Ioi (p q : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IntegrableOn (isotropicLUEOnePointPdf p q γ₀) (Set.Ioi 0) := by
  have hcomp : IntegrableOn
      (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel (p - q) q (γ₀⁻¹ * x) (γ₀⁻¹ * x))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel (p - q) q x x) 0 (inv_pos.mpr hγ₀)).mpr
      (by simpa using integrableOn_laguerreCDKernel_diag_Ioi (p - q) q)
  have hmul : IntegrableOn
      (fun lam : ℝ ↦ (1 / ((q : ℝ) * γ₀)) *
        ProbabilityTheory.laguerreCDKernel (p - q) q (γ₀⁻¹ * lam) (γ₀⁻¹ * lam))
      (Set.Ioi 0) volume := hcomp.const_mul _
  refine hmul.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [isotropicLUEOnePointPdf_def, inv_mul_eq_div]

/-- **Unit normalization of the isotropic LUE one-point PDF**: for `1 ≤ q` and `0 < γ₀`,
`isotropicLUEOnePointPdf p q γ₀` integrates to `1` over `(0, ∞)`. -/
theorem integral_isotropicLUEOnePointPdf_Ioi (p : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∫ lam in Set.Ioi (0 : ℝ), isotropicLUEOnePointPdf p q γ₀ lam = 1 := by
  have hsc := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ ProbabilityTheory.laguerreCDKernel (p - q) q x x) 0 (inv_pos.mpr hγ₀)
  rw [mul_zero, smul_eq_mul, inv_inv, integral_laguerreCDKernel_diag_Ioi] at hsc
  have hcongr : (∫ lam in Set.Ioi (0 : ℝ),
        ProbabilityTheory.laguerreCDKernel (p - q) q (γ₀⁻¹ * lam) (γ₀⁻¹ * lam)) =
      ∫ lam in Set.Ioi (0 : ℝ),
        ProbabilityTheory.laguerreCDKernel (p - q) q (lam / γ₀) (lam / γ₀) :=
    setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by rw [inv_mul_eq_div]
  rw [hcongr] at hsc
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun lam : ℝ ↦ isotropicLUEOnePointPdf p q γ₀ lam) =
      fun lam : ℝ ↦ (1 / ((q : ℝ) * γ₀)) *
        ProbabilityTheory.laguerreCDKernel (p - q) q (lam / γ₀) (lam / γ₀) := rfl
  rw [heq, integral_const_mul, hsc]
  field_simp [hq_ne, hγ₀.ne']

private lemma integrableOn_laguerreLUEWeight_posOrthant (d q : ℕ) :
    IntegrableOn (laguerreLUEWeight d (n := q)) (posOrthant q) volume := by
  cases q with
  | zero =>
      have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        refine ⟨?_⟩
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ < ⊤
        rw [Measure.pi_univ]; simp
      have heq : (laguerreLUEWeight d (n := 0)) = fun _ ↦ (1 : ℝ) := by
        funext x; simp [laguerreLUEWeight_def]
      rw [heq]; exact integrableOn_const (measure_ne_top volume _)
  | succ m => exact integrableOn_laguerreLUEWeight m d

private lemma integrableOn_jamesWishartOrderedPdf_posOrthant (p q : ℕ) :
    IntegrableOn (jamesWishartOrderedPdf p q) (posOrthant q) volume := by
  have heq : jamesWishartOrderedPdf p q = fun x ↦
      wishartNormConst p q * laguerreLUEWeight (p - q) x :=
    funext fun x ↦ jamesWishartOrderedPdf_def p q x
  rw [heq]
  exact (integrableOn_laguerreLUEWeight_posOrthant (p - q) q).const_mul (wishartNormConst p q)

private lemma measurable_jamesWishartOrderedPdf (p q : ℕ) :
    Measurable (jamesWishartOrderedPdf p q) := by
  have heq : jamesWishartOrderedPdf p q = fun x ↦
      wishartNormConst p q * ((∏ i : Fin q, (x i) ^ (p - q) * Real.exp (-(x i))) *
        (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2)) :=
    funext fun x ↦ by rw [jamesWishartOrderedPdf_def, laguerreLUEWeight_def]
  rw [heq]
  exact measurable_const.mul ((Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).pow_const (p - q)).mul
      (Real.measurable_exp.comp (measurable_pi_apply i).neg)).mul
    (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      ((measurable_pi_apply j).sub (measurable_pi_apply i)).pow_const 2))

private lemma jamesWishartOrderedPdf_comp_perm (p q : ℕ) (w : Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    jamesWishartOrderedPdf p q (w ∘ σ) = jamesWishartOrderedPdf p q w := by
  rw [jamesWishartOrderedPdf_def, jamesWishartOrderedPdf_def]
  congr 1
  have hpos : (2 : ℝ) ^ (q * (p - q) + q * (q - 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [← laguerreBetaWeight_two_smul (p - q) (w ∘ σ), ← laguerreBetaWeight_two_smul (p - q) w]
  exact laguerreBetaWeight_comp_perm 2 (p - q) (fun i ↦ 2 * w i) σ

private lemma measurable_orderedWishartEigenvalues (p q : ℕ) :
    Measurable (orderedWishartEigenvalues (p := p) (q := q)) := by
  have hcont_mat : Continuous fun X : Matrix (Fin q) (Fin p) ℂ ↦
      (((Real.sqrt 2)⁻¹ : ℂ) • X) * (((Real.sqrt 2)⁻¹ : ℂ) • X)ᴴ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hmeas_X := (continuous_eigenvalues₀_of_continuous hcont_mat
    (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X))).measurable
  have heq : orderedWishartEigenvalues (p := p) (q := q) = fun X ↦ fun i ↦
      (Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X)).eigenvalues₀
        ⟨q - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :=
    funext fun X ↦ orderedWishartEigenvalues_def X
  rw [heq]
  exact Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp hmeas_X

private lemma measurable_laguerrePhi (d k : ℕ) :
    Measurable (ProbabilityTheory.laguerrePhi d k) := by
  have heq : ProbabilityTheory.laguerrePhi d k = fun t : ℝ ↦
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        t ^ ((d : ℝ) / 2) * Real.exp (-t / 2) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) * t ^ j / (j.factorial : ℝ) :=
    funext fun t ↦ by rw [ProbabilityTheory.laguerrePhi_def, ProbabilityTheory.laguerrePoly_def]
  rw [heq]
  exact (((measurable_const.mul (measurable_id.pow_const _)).mul
    (Real.measurable_exp.comp (measurable_id.neg.div_const 2))).mul
    (Finset.measurable_sum _ fun j _ ↦
      ((measurable_const.mul (measurable_id.pow_const j)).div_const _)))

private lemma integrableOn_laguerrePhi_mul_g_Ioi (d k₁ k₂ : ℕ) {γ₀ : ℝ}
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : ∀ x : ℝ, |g x| ≤ C) :
    IntegrableOn
      (fun t : ℝ ↦
        ProbabilityTheory.laguerrePhi d k₁ t * ProbabilityTheory.laguerrePhi d k₂ t * g (γ₀ * t))
      (Set.Ioi (0 : ℝ)) volume := by
  have h0 := ProbabilityTheory.integrableOn_laguerrePhi_mul_Ioi d k₁ k₂
  refine (h0.norm.const_mul C).mono'
    (((measurable_laguerrePhi d k₁).mul (measurable_laguerrePhi d k₂)).mul
      (hg_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (γ₀ * t)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma integral_posOrthant_eq_factorial_mul_ordered_real {q : ℕ}
    {f : (Fin q → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin q)) (x : Fin q → ℝ), f (x ∘ σ) = f x)
    (hf_nn : ∀ x ∈ posOrthant q, 0 ≤ f x)
    (hf_int : IntegrableOn f (posOrthant q) volume) :
    ∫ x in posOrthant q, f x ∂volume =
      (q.factorial : ℝ) * ∫ x in orderedPosChamber q, f x ∂volume := by
  have hord_sub : orderedPosChamber q ⊆ posOrthant q :=
    fun _ hx ↦ mem_posOrthant.mpr (mem_orderedPosChamber.mp hx).1
  have hlint := lintegral_posOrthant_eq_factorial_mul_ordered
    (ENNReal.measurable_ofReal.comp hf_meas) (fun σ x ↦ by simp [hf_symm σ x])
  simp only [Function.comp_apply] at hlint
  rw [lintegral_ofReal_eq_ofReal_integral (measurableSet_posOrthant q) hf_nn hf_int,
    lintegral_ofReal_eq_ofReal_integral (measurableSet_orderedPosChamber q)
      (fun x hx ↦ hf_nn x (hord_sub hx)) (hf_int.mono_set hord_sub),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q.factorial)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg (measurableSet_posOrthant q) hf_nn)
    (mul_nonneg (Nat.cast_nonneg _)
      (setIntegral_nonneg (measurableSet_orderedPosChamber q)
        (fun x hx ↦ hf_nn x (hord_sub hx))))).mp hlint

private lemma perm_eq_of_forall_ne_eq {q : ℕ} {σ τ : Equiv.Perm (Fin q)} {i : Fin q}
    (h : ∀ j : Fin q, j ≠ i → σ j = τ j) : σ = τ := by
  refine Equiv.ext fun x ↦ ?_
  by_cases hxi : x = i
  · subst hxi
    let y : Fin q := τ.symm (σ x)
    have hty : τ y = σ x := τ.apply_symm_apply (σ x)
    by_cases hyx : y = x
    · rw [← hyx, hty, hyx]
    · exact absurd (σ.injective ((h y hyx).trans hty)) hyx
  · exact h x hxi

private lemma integral_posOrthant_jamesWishartOrderedPdf_mul_coord {p q : ℕ}
    (hqp : q ≤ p) {γ₀ : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hC : ∀ x : ℝ, |g x| ≤ C) (i : Fin q) :
    ∫ w in posOrthant q, jamesWishartOrderedPdf p q w * g (γ₀ * w i) ∂volume =
      ∑ σ : Equiv.Perm (Fin q),
        ∫ t in Set.Ioi (0 : ℝ),
          ProbabilityTheory.laguerrePhi (p - q) (σ i).val t *
            ProbabilityTheory.laguerrePhi (p - q) (σ i).val t * g (γ₀ * t) := by
  have hpos_eq : posOrthant q = Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ)) := by
    ext w; simp [mem_posOrthant]
  have hpi :
      (volume : Measure (Fin q → ℝ)).restrict (Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ))) =
        Measure.pi (fun _ : Fin q ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    change (Measure.pi (fun _ : Fin q ↦ (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ))) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin q ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi 0)
  have hpt : ∀ w ∈ posOrthant q,
      jamesWishartOrderedPdf p q w * g (γ₀ * w i) =
        ∑ σ : Equiv.Perm (Fin q), ∑ τ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin q,
              (ProbabilityTheory.laguerrePhi (p - q) (σ j).val (w j) *
                ProbabilityTheory.laguerrePhi (p - q) (τ j).val (w j) *
                if j = i then g (γ₀ * w j) else 1) := by
    intro w hw
    let A : Matrix (Fin q) (Fin q) ℝ :=
      Matrix.of fun r j : Fin q ↦ ProbabilityTheory.laguerrePhi (p - q) r.val (w j)
    have hdet_sq :
        (laguerrePolyDetConst (p - q) q) ^ 2 * laguerreLUEWeight (p - q) w = A.det ^ 2 :=
      (det_laguerrePhi_sq_eq_laguerreLUEWeight (p - q) q hw).symm
    rw [jamesWishartOrderedPdf_def, wishartNormConst_eq_laguerrePolyDetConst_sq hqp, hdet_sq,
      sq, Matrix.det_apply, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [A, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    have hif : g (γ₀ * w i) = ∏ j : Fin q, if j = i then g (γ₀ * w j) else 1 := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    calc ((Equiv.Perm.sign σ : ℝ) *
            ∏ j : Fin q, ProbabilityTheory.laguerrePhi (p - q) (σ j).val (w j)) *
          (((Equiv.Perm.sign τ : ℝ) *
            ∏ j : Fin q, ProbabilityTheory.laguerrePhi (p - q) (τ j).val (w j)) *
          g (γ₀ * w i))
        = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ((∏ j : Fin q, ProbabilityTheory.laguerrePhi (p - q) (σ j).val (w j)) *
              (∏ j : Fin q, ProbabilityTheory.laguerrePhi (p - q) (τ j).val (w j)) *
              ∏ j : Fin q, if j = i then g (γ₀ * w j) else 1) := by
          nth_rw 1 [hif]; ring
      _ = _ := by rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hint_j : ∀ (σ τ : Equiv.Perm (Fin q)) (j : Fin q),
      IntegrableOn
        (fun t : ℝ ↦
          ProbabilityTheory.laguerrePhi (p - q) (σ j).val t *
            ProbabilityTheory.laguerrePhi (p - q) (τ j).val t *
            if j = i then g (γ₀ * t) else 1)
        (Set.Ioi (0 : ℝ)) volume := by
    intro σ τ j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      exact integrableOn_laguerrePhi_mul_g_Ioi (p - q) (σ j).val (τ j).val hg_meas hC
    · simp only [hji, ↓reduceIte, mul_one]
      exact ProbabilityTheory.integrableOn_laguerrePhi_mul_Ioi (p - q) (σ j).val (τ j).val
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin q),
      IntegrableOn
        (fun w : Fin q → ℝ ↦
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin q,
              (ProbabilityTheory.laguerrePhi (p - q) (σ j).val (w j) *
                ProbabilityTheory.laguerrePhi (p - q) (τ j).val (w j) *
                if j = i then g (γ₀ * w j) else 1))
        (Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ))) volume := by
    intro σ τ
    rw [IntegrableOn, hpi]
    exact (Integrable.fintype_prod fun j ↦ hint_j σ τ j).const_mul _
  rw [setIntegral_congr_fun (measurableSet_posOrthant q) hpt, hpos_eq,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint_prod σ τ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ hint_prod σ τ, Finset.sum_eq_single σ]
  · let f_diag : Fin q → ℝ → ℝ := fun j t ↦
      ProbabilityTheory.laguerrePhi (p - q) (σ j).val t *
        ProbabilityTheory.laguerrePhi (p - q) (σ j).val t * if j = i then g (γ₀ * t) else 1
    rw [integral_const_mul, hpi, MeasureTheory.integral_fintype_prod_eq_prod (f := f_diag)]
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.prod_eq_single i]
    · simp [f_diag]
    · intro j _ hji
      simp [f_diag, hji, ProbabilityTheory.integral_laguerrePhi_mul_Ioi]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · intro τ _ hne
    let f_off : Fin q → ℝ → ℝ := fun j t ↦
      ProbabilityTheory.laguerrePhi (p - q) (σ j).val t *
        ProbabilityTheory.laguerrePhi (p - q) (τ j).val t * if j = i then g (γ₀ * t) else 1
    rw [integral_const_mul, hpi, MeasureTheory.integral_fintype_prod_eq_prod (f := f_off)]
    obtain ⟨j₀, hj₀i, hj₀ne⟩ : ∃ j : Fin q, j ≠ i ∧ σ j ≠ τ j := by
      by_contra hall; push Not at hall; exact hne (perm_eq_of_forall_ne_eq hall).symm
    have hzero : ∫ t in Set.Ioi (0 : ℝ), f_off j₀ t = 0 := by
      simp [f_off, hj₀i, ProbabilityTheory.integral_laguerrePhi_mul_Ioi, Fin.val_ne_of_ne hj₀ne]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ σ) hnot

private lemma integrableOn_jamesWishartOrderedPdf_mul_bounded {p q : ℕ}
    {h : (Fin q → ℝ) → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : ∀ w, |h w| ≤ B) :
    IntegrableOn (fun w : Fin q → ℝ ↦ jamesWishartOrderedPdf p q w * h w)
      (posOrthant q) volume := by
  refine ((integrableOn_jamesWishartOrderedPdf_posOrthant p q).const_mul B).mono'
    ((measurable_jamesWishartOrderedPdf p q).mul hh_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant q)] with w hw
  have hpdf := jamesWishartOrderedPdf_nonneg (p := p) (q := q)
    fun j ↦ (mem_posOrthant.mp hw j).le
  rw [Real.norm_eq_abs, abs_mul, mul_comm B, abs_of_nonneg hpdf]
  exact mul_le_mul_of_nonneg_left (hB w) hpdf

private lemma integral_posOrthant_jamesWishartOrderedPdf_mul_sum {p q : ℕ}
    (hqp : q ≤ p) {γ₀ : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hC : ∀ x : ℝ, |g x| ≤ C) :
    ∫ w in posOrthant q,
        jamesWishartOrderedPdf p q w * ∑ i : Fin q, g (γ₀ * w i) ∂volume =
      (q.factorial : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ),
          g (γ₀ * t) * ProbabilityTheory.laguerreCDKernel (p - q) q t t := by
  have hint_i : ∀ i : Fin q,
      IntegrableOn (fun w : Fin q → ℝ ↦ jamesWishartOrderedPdf p q w * g (γ₀ * w i))
        (posOrthant q) volume := fun i ↦
    integrableOn_jamesWishartOrderedPdf_mul_bounded
      (hg_meas.comp (measurable_const.mul (measurable_pi_apply i))) (fun w ↦ hC (γ₀ * w i))
  have hsum_int :
      (∫ w in posOrthant q,
        jamesWishartOrderedPdf p q w * ∑ i : Fin q, g (γ₀ * w i) ∂volume) =
      ∑ i : Fin q, ∫ w in posOrthant q, jamesWishartOrderedPdf p q w * g (γ₀ * w i) ∂volume := by
    have hmul : (fun w : Fin q → ℝ ↦
          jamesWishartOrderedPdf p q w * ∑ i : Fin q, g (γ₀ * w i)) =
        fun w : Fin q → ℝ ↦ ∑ i : Fin q, jamesWishartOrderedPdf p q w * g (γ₀ * w i) :=
      funext fun w ↦ Finset.mul_sum _ _ _
    rw [hmul, integral_finsetSum _ fun i _ ↦ hint_i i]
  rw [hsum_int]
  simp_rw [integral_posOrthant_jamesWishartOrderedPdf_mul_coord hqp hg_meas hC]
  rw [Finset.sum_comm]
  have hperm_sum : ∀ σ : Equiv.Perm (Fin q),
      (∑ i : Fin q,
        ∫ t in Set.Ioi (0 : ℝ),
          ProbabilityTheory.laguerrePhi (p - q) (σ i).val t *
            ProbabilityTheory.laguerrePhi (p - q) (σ i).val t * g (γ₀ * t)) =
      ∫ t in Set.Ioi (0 : ℝ),
        g (γ₀ * t) * ProbabilityTheory.laguerreCDKernel (p - q) q t t := by
    intro σ
    have hsum_r := integral_finsetSum (Finset.univ : Finset (Fin q))
      (f := fun (r : Fin q) (t : ℝ) ↦
        ProbabilityTheory.laguerrePhi (p - q) r.val t *
          ProbabilityTheory.laguerrePhi (p - q) r.val t * g (γ₀ * t))
      (fun r _ ↦ integrableOn_laguerrePhi_mul_g_Ioi (p - q) r.val r.val hg_meas hC)
    rw [Equiv.sum_comp σ (fun r : Fin q ↦
      ∫ t in Set.Ioi (0 : ℝ),
        ProbabilityTheory.laguerrePhi (p - q) r.val t *
          ProbabilityTheory.laguerrePhi (p - q) r.val t * g (γ₀ * t)), ← hsum_r]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ProbabilityTheory.laguerreCDKernel_def, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hperm_sum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Exact isotropic LUE one-point expectation identity**: for `1 ≤ q ≤ p`, `0 < γ₀`, and any
bounded measurable function `g : ℝ → ℝ`, the average expectation of `g` across the `q` scaled
Wishart eigenvalues equals the integral of `g` against `isotropicLUEOnePointPdf p q γ₀` on
`(0, ∞)`. -/
theorem average_expectation_scaledWishartEigenvalues_eq_isotropicLUEOnePointPdf
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    (1 / (q : ℝ)) * ∑ i : Fin q,
        ∫ X, g (γ₀ * orderedWishartEigenvalues (p := p) (q := q) X i)
          ∂stdComplexMatrixMeasure q p =
      ∫ lam in Set.Ioi (0 : ℝ), g lam * isotropicLUEOnePointPdf p q γ₀ lam := by
  obtain ⟨C₀, hC₀⟩ := hg_bdd
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : ℝ, |g x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  let ev : Matrix (Fin q) (Fin p) ℂ → (Fin q → ℝ) :=
    orderedWishartEigenvalues (p := p) (q := q)
  let dens : (Fin q → ℝ) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal ((orderedPosChamber q).indicator (jamesWishartOrderedPdf p q) w)
  have hdens_meas : Measurable dens :=
    ((measurable_jamesWishartOrderedPdf p q).indicator
      (measurableSet_orderedPosChamber q)).ennreal_ofReal
  have hexp_i : ∀ i : Fin q,
      (∫ X, g (γ₀ * ev X i) ∂stdComplexMatrixMeasure q p) =
        ∫ w in orderedPosChamber q, jamesWishartOrderedPdf p q w * g (γ₀ * w i) ∂volume := by
    intro i
    have hg_comp : Measurable fun w : Fin q → ℝ ↦ g (γ₀ * w i) :=
      hg_meas.comp (measurable_const.mul (measurable_pi_apply i))
    rw [← integral_map (measurable_orderedWishartEigenvalues p q).aemeasurable
        hg_comp.aestronglyMeasurable,
      map_orderedWishartEigenvalues_stdComplexMatrixMeasure hq hqp,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_meas.aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← MeasureTheory.integral_indicator (measurableSet_orderedPosChamber q)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [dens]
    by_cases hw : w ∈ orderedPosChamber q
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw,
        ENNReal.toReal_ofReal (jamesWishartOrderedPdf_nonneg fun j ↦
          ((mem_orderedPosChamber.mp hw).1 j).le), smul_eq_mul]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_smul]
  let F : (Fin q → ℝ) → ℝ := fun w ↦ ∑ i : Fin q, g (γ₀ * w i)
  have hF_meas : Measurable F :=
    Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_const.mul (measurable_pi_apply i))
  have hF_symm : ∀ (σ : Equiv.Perm (Fin q)) (w : Fin q → ℝ), F (w ∘ σ) = F w := fun σ w ↦
    Equiv.sum_comp σ (fun i : Fin q ↦ g (γ₀ * w i))
  have hF_bound : ∀ w : Fin q → ℝ, |F w| ≤ (q : ℝ) * C := fun w ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hC (γ₀ * w i)).trans (by simp)
  have hord_sub : orderedPosChamber q ⊆ posOrthant q :=
    fun _ hx ↦ mem_posOrthant.mpr (mem_orderedPosChamber.mp hx).1
  have hsum_ord :
      (∑ i : Fin q, ∫ X, g (γ₀ * ev X i) ∂stdComplexMatrixMeasure q p) =
        ∫ w in orderedPosChamber q, jamesWishartOrderedPdf p q w * F w ∂volume := by
    simp_rw [hexp_i]
    have hsum_i := integral_finsetSum (Finset.univ : Finset (Fin q))
      (f := fun (i : Fin q) (w : Fin q → ℝ) ↦ jamesWishartOrderedPdf p q w * g (γ₀ * w i))
      (fun i _ ↦ (integrableOn_jamesWishartOrderedPdf_mul_bounded
        (hg_meas.comp (measurable_const.mul (measurable_pi_apply i)))
        (fun w ↦ hC (γ₀ * w i))).mono_set hord_sub)
    exact hsum_i.symm.trans
      (setIntegral_congr_fun (measurableSet_orderedPosChamber q) fun w _ ↦ by
        simp only [F, Finset.mul_sum])
  let M : ℝ := (q : ℝ) * C
  have hFM_meas : Measurable (fun w : Fin q → ℝ ↦ F w + M) := hF_meas.add measurable_const
  have hint_pos_F := integrableOn_jamesWishartOrderedPdf_mul_bounded (p := p) hFM_meas
    (B := 2 * M) (fun w ↦ by
      rw [abs_of_nonneg (by linarith [(abs_le.mp (hF_bound w)).1])]
      linarith [(abs_le.mp (hF_bound w)).2])
  have hint_pos_M := integrableOn_jamesWishartOrderedPdf_mul_bounded (p := p)
    (measurable_const : Measurable (fun _ : Fin q → ℝ ↦ M))
    (B := M) (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) hC0)])
  have hsymm_FM := integral_posOrthant_eq_factorial_mul_ordered_real
    ((measurable_jamesWishartOrderedPdf p q).mul hFM_meas)
    (fun σ w ↦ by simp [jamesWishartOrderedPdf_comp_perm p q w σ, hF_symm σ w])
    (fun w hw ↦ mul_nonneg (jamesWishartOrderedPdf_nonneg fun j ↦ (mem_posOrthant.mp hw j).le)
      (by linarith [(abs_le.mp (hF_bound w)).1])) hint_pos_F
  have hsymm_M := integral_posOrthant_eq_factorial_mul_ordered_real
    ((measurable_jamesWishartOrderedPdf p q).mul measurable_const)
    (fun σ w ↦ by simp [jamesWishartOrderedPdf_comp_perm p q w σ])
    (fun w hw ↦ mul_nonneg (jamesWishartOrderedPdf_nonneg fun j ↦ (mem_posOrthant.mp hw j).le)
      (mul_nonneg (Nat.cast_nonneg q) hC0)) hint_pos_M
  have hpos_sub :
      (∫ w in posOrthant q, jamesWishartOrderedPdf p q w * F w ∂volume) =
        (q.factorial : ℝ) *
          ∫ w in orderedPosChamber q, jamesWishartOrderedPdf p q w * F w ∂volume := by
    simp only [Pi.mul_apply] at hsymm_FM hsymm_M
    rw [show (fun w : Fin q → ℝ ↦ jamesWishartOrderedPdf p q w * F w) =
        fun w : Fin q → ℝ ↦
          jamesWishartOrderedPdf p q w * (F w + M) - jamesWishartOrderedPdf p q w * M from
        funext fun w ↦ by ring,
      integral_sub hint_pos_F hint_pos_M,
      integral_sub (hint_pos_F.mono_set hord_sub) (hint_pos_M.mono_set hord_sub),
      hsymm_FM, hsymm_M]; ring
  have hord_val :
      (∫ w in orderedPosChamber q, jamesWishartOrderedPdf p q w * F w ∂volume) =
        ∫ t in Set.Ioi (0 : ℝ),
          g (γ₀ * t) * ProbabilityTheory.laguerreCDKernel (p - q) q t t := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))
    rw [← hpos_sub]
    exact integral_posOrthant_jamesWishartOrderedPdf_mul_sum hqp hg_meas hC
  have hsc := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ g (γ₀ * t) * ProbabilityTheory.laguerreCDKernel (p - q) q t t) 0 (inv_pos.mpr hγ₀)
  rw [mul_zero, smul_eq_mul, inv_inv] at hsc
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr_lam :
      (∫ lam in Set.Ioi (0 : ℝ), g (γ₀ * (γ₀⁻¹ * lam)) *
        ProbabilityTheory.laguerreCDKernel (p - q) q (γ₀⁻¹ * lam) (γ₀⁻¹ * lam)) =
      ((q : ℝ) * γ₀) * ∫ lam in Set.Ioi (0 : ℝ), g lam * isotropicLUEOnePointPdf p q γ₀ lam := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans (integral_const_mul _ _)
    rw [← mul_assoc, mul_inv_cancel₀ hγ₀.ne', one_mul, inv_mul_eq_div, isotropicLUEOnePointPdf_def]
    field_simp [hq_ne, hγ₀.ne']
  rw [hcongr_lam] at hsc
  have hrel : (∫ t in Set.Ioi (0 : ℝ),
        g (γ₀ * t) * ProbabilityTheory.laguerreCDKernel (p - q) q t t) =
      (q : ℝ) * ∫ lam in Set.Ioi (0 : ℝ), g lam * isotropicLUEOnePointPdf p q γ₀ lam :=
    mul_left_cancel₀ hγ₀.ne' (hsc.symm.trans (by ring))
  change (1 / (q : ℝ)) * ∑ i : Fin q, ∫ X, g (γ₀ * ev X i) ∂stdComplexMatrixMeasure q p = _
  rw [hsum_ord, hord_val, hrel]
  field_simp [hq_ne]

end IsotropicLUEOnePoint

end Papers.arxiv_2112_02311

end
