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

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLUEDet
public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalJacobian
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartBidiagonal
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartEigenvalueLaw

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Eigenvalue Distribution of Correlated Wishart Matrices

This module formalizes (under standard Lean axioms) the joint ordered eigenvalue probability
density function of scaled complex Wishart matrices from Anastasios Papazafeiropoulos, *"Ergodic
Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling"*
(`arXiv:2112.02311v1`), deriving it from the unit-variance complex Gaussian Wishart law via
Dumitriu--Edelman bidiagonalization and Andréief's determinant identity, and resolving the
support-cone discrepancy in the scaled eigenvalue density statement via an explicit integral
counterexample.

## Main declarations

* `Papers.arxiv_2112_02311.wishartNormConst`,
  `Papers.arxiv_2112_02311.wishartNormConst_eq_laguerrePolyDetConst_sq`,
  `Papers.arxiv_2112_02311.integral_orderedPosChamber_laguerreLUEWeight`: complex Wishart
  normalization constant and exact Laguerre Unitary Ensemble partition integral over
  `orderedPosChamber q`.
* `Papers.arxiv_2112_02311.jamesWishartOrderedPdf`,
  `Papers.arxiv_2112_02311.orderedWishartEigenvalues`,
  `Papers.arxiv_2112_02311.map_orderedWishartEigenvalues_stdComplexMatrixMeasure`: James (1964)
  ordered complex Wishart eigenvalue PDF and exact pushforward law for unit-variance complex
  Gaussian matrices.
* `Papers.arxiv_2112_02311.scaledOrderedCone`,
  `Papers.arxiv_2112_02311.jointPdf`,
  `Papers.arxiv_2112_02311.integral_jointPdf_scaledOrderedCone`,
  `Papers.arxiv_2112_02311.map_scaledWishartEigenvalues_stdComplexMatrixMeasure`: transformed
  ordered cone, scaled joint eigenvalue PDF, normalization to `1`, and exact pushforward law for
  scaled Wishart eigenvalues.
* `Papers.arxiv_2112_02311.naiveOrderedCone`,
  `Papers.arxiv_2112_02311.integral_jointPdf_naiveOrderedCone_counterexample`: formal integral
  counterexample proving that `jointPdf 2 2 ![2, 1]` integrates to `26 / 27 ≠ 1` over the naive
  ordered cone `{0 ≤ c₁ < c₂ < ∞}`.

## Source correspondence

* `CapacityIRS.tex`, Section III.A, Lemma 1 (`\label{JointPDFLemma}`,
  eq. (16)): normalization constant `wishartNormConst` and scaled joint
  eigenvalue density `jointPdf` on the transformed support cone `scaledOrderedCone`.
* `CapacityIRS.tex`, Appendix A (`\label{Lemma1}`, eqs. (22)--(24),
  `\label{JointPDFLemma1}`--`\label{JointPDFLemma3}`): James (1964) ordered complex Wishart
  eigenvalue density `jamesWishartOrderedPdf` and diagonal Jacobian `w_i = c_i / γ_i`.

## Formalization Notes

* In `CapacityIRS.tex` (`arXiv:2112.02311v1`, Section III.A,
  Lemma 1, eq. (16)), the joint density of `c_i = γ_i w_i` (`γ_i > 0`, `0 < w₁ < ⋯ < w_q < ∞`)
  is stated on the naive ordered cone `{0 ≤ c₁ < ⋯ < c_q < ∞}` (`naiveOrderedCone q`). Under the
  diagonal change of variables `w_i = c_i / γ_i` in Appendix A, the image of
  `{0 < w₁ < ⋯ < w_q < ∞}` is instead `Ω_γ = {0 < c₁ / γ₁ < ⋯ < c_q / γ_q < ∞}`
  (`scaledOrderedCone γ`). Whenever the positive weights `γ_i` are not all equal, `jointPdf` does
  not integrate to `1` on `naiveOrderedCone q`: for `p = q = 2` and `γ = ![2, 1]`,
  `integral_jointPdf_naiveOrderedCone_counterexample` proves that the integral over
  `naiveOrderedCone 2` equals `26 / 27 ≠ 1`, whereas `integral_jointPdf_scaledOrderedCone` proves
  that the integral over `scaledOrderedCone γ` equals `1`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2112_02311

/-! ### Normalization Constant and LUE Partition Integral -/

section NormalizationConstant

/-- Complex Wishart joint eigenvalue normalization constant
`(∏_{i < q} Γ(q - i) Γ(p - i))⁻¹` for `q × q` Wishart matrices with `p` degrees of freedom. -/
def wishartNormConst (p q : ℕ) : ℝ :=
  (∏ i : Fin q, Real.Gamma ((q - i.val : ℕ) : ℝ) * Real.Gamma ((p - i.val : ℕ) : ℝ))⁻¹

/-- Definitional expansion of `wishartNormConst`. -/
theorem wishartNormConst_def (p q : ℕ) :
    wishartNormConst p q =
      (∏ i : Fin q, Real.Gamma ((q - i.val : ℕ) : ℝ) * Real.Gamma ((p - i.val : ℕ) : ℝ))⁻¹ :=
  (rfl)

private lemma gamma_natCast_nonneg (n : ℕ) : 0 ≤ Real.Gamma (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).le

/-- `wishartNormConst p q` is nonnegative for all `p, q : ℕ`. -/
theorem wishartNormConst_nonneg (p q : ℕ) : 0 ≤ wishartNormConst p q := by
  rw [wishartNormConst_def]
  exact inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (gamma_natCast_nonneg _) (gamma_natCast_nonneg _))

/-- `wishartNormConst p q` is strictly positive whenever `q ≤ p`. -/
theorem wishartNormConst_pos {p q : ℕ} (hqp : q ≤ p) : 0 < wishartNormConst p q := by
  rw [wishartNormConst_def]
  refine inv_pos.mpr (Finset.prod_pos fun i _ ↦ mul_pos ?_ ?_)
  · exact Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
  · exact Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))

/-- `wishartNormConst p q` equals the square of the Laguerre--Vandermonde determinant constant
`ProbabilityTheory.laguerrePolyDetConst (p - q) q` whenever `q ≤ p`. -/
theorem wishartNormConst_eq_laguerrePolyDetConst_sq {p q : ℕ} (hqp : q ≤ p) :
    wishartNormConst p q = (ProbabilityTheory.laguerrePolyDetConst (p - q) q) ^ 2 := by
  rw [wishartNormConst_def, laguerrePolyDetConst_def, ← Finset.prod_pow]
  let revPerm : Equiv.Perm (Fin q) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hterm : ∀ k : Fin q,
      (Real.sqrt ((k.val.factorial : ℝ) / ((k.val + (p - q)).factorial : ℝ)) *
        ((-1 : ℝ) ^ k.val / (k.val.factorial : ℝ))) ^ 2 =
      (Real.Gamma ((q - (revPerm k).val : ℕ) : ℝ) *
        Real.Gamma ((p - (revPerm k).val : ℕ) : ℝ))⁻¹ := fun k ↦ by
    have hq_sub : q - (revPerm k).val = k.val + 1 := by
      change q - (Fin.rev k).val = k.val + 1
      rw [Fin.val_rev]; omega
    have hp_sub : p - (revPerm k).val = (k.val + (p - q)) + 1 := by
      change p - (Fin.rev k).val = (k.val + (p - q)) + 1
      rw [Fin.val_rev]; omega
    rw [hq_sub, hp_sub, Nat.cast_add_one, Nat.cast_add_one,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    have ha : (0 : ℝ) < (k.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hb : (0 : ℝ) < ((k.val + (p - q)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsign : ((-1 : ℝ) ^ k.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, Real.sq_sqrt (div_nonneg ha.le hb.le), div_pow, hsign]
    field_simp [ha.ne', hb.ne']
  simp_rw [hterm]
  rw [← Finset.prod_inv_distrib]
  exact (Equiv.prod_comp revPerm fun i : Fin q ↦
    (Real.Gamma ((q - i.val : ℕ) : ℝ) * Real.Gamma ((p - i.val : ℕ) : ℝ))⁻¹).symm

private lemma laguerreLUEWeight_nonneg_of_nonneg {d n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ laguerreLUEWeight d x := by
  rw [laguerreLUEWeight_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (hx i) _) (Real.exp_pos _).le)
    (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sq_nonneg _)

private lemma measurable_laguerreLUEWeight (d n : ℕ) :
    Measurable (laguerreLUEWeight d (n := n)) := by
  have heq : (laguerreLUEWeight d (n := n)) = fun x ↦
      (∏ i : Fin n, (x i) ^ d * Real.exp (-(x i))) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) :=
    funext fun x ↦ laguerreLUEWeight_def d x
  rw [heq]
  exact (Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).pow_const d).mul
      (Real.measurable_exp.comp (measurable_pi_apply i).neg)).mul
    (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      ((measurable_pi_apply j).sub (measurable_pi_apply i)).pow_const 2)

private lemma laguerreLUEWeight_comp_perm (d q : ℕ) (x : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    laguerreLUEWeight d (x ∘ σ) = laguerreLUEWeight d x := by
  have hpos : (2 : ℝ) ^ (q * d + q * (q - 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [← laguerreBetaWeight_two_smul d (x ∘ σ), ← laguerreBetaWeight_two_smul d x]
  exact laguerreBetaWeight_comp_perm 2 d (fun i ↦ 2 * x i) σ

private lemma integrableOn_laguerreLUEWeight_posOrthant (d q : ℕ) :
    IntegrableOn (laguerreLUEWeight d (n := q)) (posOrthant q) volume := by
  cases q with
  | zero =>
      have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        refine ⟨?_⟩
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ < ⊤
        rw [Measure.pi_univ]
        simp
      have heq : (laguerreLUEWeight d (n := 0)) = fun _ ↦ (1 : ℝ) := by
        funext x; simp [laguerreLUEWeight_def]
      rw [heq]
      exact integrableOn_const (measure_ne_top volume _)
  | succ m => exact integrableOn_laguerreLUEWeight m d

private lemma integrableOn_laguerreLUEWeight_ordered (d q : ℕ) :
    IntegrableOn (laguerreLUEWeight d (n := q)) (orderedPosChamber q) volume :=
  (integrableOn_laguerreLUEWeight_posOrthant d q).mono_set
    (fun _ hx ↦ mem_posOrthant.mpr (mem_orderedPosChamber.mp hx).1)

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

/-- The integral of `laguerreLUEWeight (p - q)` over the ordered positive chamber
`orderedPosChamber q` equals `(wishartNormConst p q)⁻¹` whenever `q ≤ p`. -/
theorem integral_orderedPosChamber_laguerreLUEWeight {p q : ℕ} (hqp : q ≤ p) :
    ∫ w in orderedPosChamber q, laguerreLUEWeight (p - q) w ∂volume =
      (wishartNormConst p q)⁻¹ := by
  let φ : Fin q → ℝ → ℝ := fun k x ↦ laguerrePhi (p - q) k.val x
  have hpos_eq : posOrthant q = Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp [mem_posOrthant]
  have hand := andreief_integral_eq_det (N := q) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun i j ↦ integrableOn_laguerrePhi_mul_Ioi (p - q) i.val j.val)
  have hlhs :
      ∫ x in Set.univ.pi (fun _ : Fin q ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin q ↦ φ i (x j)).det *
            (Matrix.of fun i j : Fin q ↦ φ i (x j)).det ∂volume =
        (laguerrePolyDetConst (p - q) q) ^ 2 *
          ∫ x in posOrthant q, laguerreLUEWeight (p - q) x ∂volume := by
    rw [← hpos_eq, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_posOrthant q) fun x hx ↦
      (sq _).symm.trans (det_laguerrePhi_sq_eq_laguerreLUEWeight (p - q) q hx)
  have hgram :
      (Matrix.of fun i j : Fin q ↦ ∫ t in Set.Ioi (0 : ℝ), φ i t * φ j t ∂volume) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, φ, integral_laguerrePhi_mul_Ioi]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Fin.val_ne_of_ne hij]
  rw [hlhs, hgram, Matrix.det_one, mul_one] at hand
  have hlint_symm := lintegral_posOrthant_eq_factorial_mul_ordered
    (ENNReal.measurable_ofReal.comp (measurable_laguerreLUEWeight (p - q) q))
    (fun σ x ↦ by simp [laguerreLUEWeight_comp_perm])
  simp only [Function.comp_apply] at hlint_symm
  rw [lintegral_ofReal_eq_ofReal_integral (measurableSet_posOrthant q)
      (fun x hx ↦ laguerreLUEWeight_nonneg_of_nonneg fun i ↦ (mem_posOrthant.mp hx i).le)
      (integrableOn_laguerreLUEWeight_posOrthant (p - q) q),
    lintegral_ofReal_eq_ofReal_integral (measurableSet_orderedPosChamber q)
      (fun x hx ↦ laguerreLUEWeight_nonneg_of_nonneg fun i ↦ ((mem_orderedPosChamber.mp hx).1 i).le)
      (integrableOn_laguerreLUEWeight_ordered (p - q) q),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q.factorial)] at hlint_symm
  have hsymm_real :
      ∫ x in posOrthant q, laguerreLUEWeight (p - q) x ∂volume =
        (q.factorial : ℝ) * ∫ x in orderedPosChamber q, laguerreLUEWeight (p - q) x ∂volume :=
    (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (measurableSet_posOrthant q) fun x hx ↦
        laguerreLUEWeight_nonneg_of_nonneg fun i ↦ (mem_posOrthant.mp hx i).le)
      (mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg (measurableSet_orderedPosChamber q) fun x hx ↦
          laguerreLUEWeight_nonneg_of_nonneg fun i ↦
            ((mem_orderedPosChamber.mp hx).1 i).le))).mp hlint_symm
  rw [← wishartNormConst_eq_laguerrePolyDetConst_sq hqp, hsymm_real] at hand
  have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  refine eq_inv_of_mul_eq_one_right (mul_left_cancel₀ hfac_ne ?_)
  calc (q.factorial : ℝ) * (wishartNormConst p q *
          ∫ x in orderedPosChamber q, laguerreLUEWeight (p - q) x ∂volume)
      = wishartNormConst p q * ((q.factorial : ℝ) *
          ∫ x in orderedPosChamber q, laguerreLUEWeight (p - q) x ∂volume) := by ring
    _ = (q.factorial : ℝ) * 1 := by rw [hand, mul_one]

end NormalizationConstant

/-! ### James (1964) Complex Wishart Ordered Eigenvalue PDF -/

section JamesWishartPDF

/-- James (1964) ordered eigenvalue probability density function on `orderedPosChamber q` for a
`q × q` unit-variance complex Wishart matrix with `p` degrees of freedom. -/
def jamesWishartOrderedPdf (p q : ℕ) (w : Fin q → ℝ) : ℝ :=
  wishartNormConst p q * laguerreLUEWeight (p - q) w

/-- Definitional expansion of `jamesWishartOrderedPdf`. -/
theorem jamesWishartOrderedPdf_def (p q : ℕ) (w : Fin q → ℝ) :
    jamesWishartOrderedPdf p q w = wishartNormConst p q * laguerreLUEWeight (p - q) w :=
  (rfl)

/-- Explicit exponential-power-Vandermonde form of `jamesWishartOrderedPdf`. -/
theorem jamesWishartOrderedPdf_eq (p q : ℕ) (w : Fin q → ℝ) :
    jamesWishartOrderedPdf p q w =
      wishartNormConst p q * Real.exp (-∑ i : Fin q, w i) *
        (∏ i : Fin q, w i ^ (p - q)) *
        ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (w j - w i) ^ 2 := by
  rw [jamesWishartOrderedPdf_def, laguerreLUEWeight_def, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib]
  ring

/-- `jamesWishartOrderedPdf p q w` is nonnegative whenever all coordinates `w i` are nonnegative. -/
theorem jamesWishartOrderedPdf_nonneg {p q : ℕ} {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ jamesWishartOrderedPdf p q w :=
  mul_nonneg (wishartNormConst_nonneg p q) (laguerreLUEWeight_nonneg_of_nonneg hw)

private lemma integrableOn_jamesWishartOrderedPdf_posOrthant (p q : ℕ) :
    IntegrableOn (jamesWishartOrderedPdf p q) (posOrthant q) volume :=
  (integrableOn_laguerreLUEWeight_posOrthant (p - q) q).const_mul (wishartNormConst p q)

/-- `jamesWishartOrderedPdf p q` is integrable on `orderedPosChamber q`. -/
theorem integrableOn_jamesWishartOrderedPdf (p q : ℕ) :
    IntegrableOn (jamesWishartOrderedPdf p q) (orderedPosChamber q) volume :=
  (integrableOn_jamesWishartOrderedPdf_posOrthant p q).mono_set
    (fun _ hw ↦ mem_posOrthant.mpr (mem_orderedPosChamber.mp hw).1)

/-- `jamesWishartOrderedPdf p q` integrates to `1` over `orderedPosChamber q` whenever `q ≤ p`. -/
theorem integral_jamesWishartOrderedPdf_orderedPosChamber {p q : ℕ} (hqp : q ≤ p) :
    ∫ w in orderedPosChamber q, jamesWishartOrderedPdf p q w ∂volume = 1 := by
  simp_rw [jamesWishartOrderedPdf_def]
  rw [integral_const_mul, integral_orderedPosChamber_laguerreLUEWeight hqp,
    mul_inv_cancel₀ (wishartNormConst_pos hqp).ne']

/-- Increasing eigenvalues `w_0 ≤ ⋯ ≤ w_{q-1}` of the unit-variance complex Wishart matrix
`((√2)⁻¹ • X) * ((√2)⁻¹ • X)ᴴ`. -/
def orderedWishartEigenvalues {p q : ℕ} (X : Matrix (Fin q) (Fin p) ℂ) : Fin q → ℝ :=
  fun i ↦
    (Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X)).eigenvalues₀
      ⟨q - 1 - i.val, by rw [Fintype.card_fin]; omega⟩

/-- Definitional expansion of `orderedWishartEigenvalues`. -/
theorem orderedWishartEigenvalues_def {p q : ℕ} (X : Matrix (Fin q) (Fin p) ℂ) :
    orderedWishartEigenvalues X =
      fun i ↦
        (Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X)).eigenvalues₀
          ⟨q - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :=
  (rfl)

private lemma eigenvalues₀_smul_of_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (haA : ((a : ℂ) • A).IsHermitian) :
    haA.eigenvalues₀ = fun i ↦ a * hA.eigenvalues₀ i := by
  have hcp : ((a : ℂ) • A).charpoly =
      ∏ i : Fin (Fintype.card (Fin N)),
        (Polynomial.X - Polynomial.C (((a * hA.eigenvalues₀ i : ℝ) : ℂ))) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_smul, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul]
    have hdiag : (a : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        Matrix.diagonal (fun j : Fin N ↦ ((a * hA.eigenvalues j : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hdiag, Matrix.charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
    simp only [e, hA.eigenvalues_apply_equivOfCardEq]
  have hroots : ((a : ℂ) • A).charpoly.roots =
      Multiset.map (fun i : Fin (Fintype.card (Fin N)) ↦ ((a * hA.eigenvalues₀ i : ℝ) : ℂ))
        Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hsort := congrArg (fun m : Multiset ℂ ↦ (m.map RCLike.re).sort (· ≥ ·)) hroots
  rw [haA.sort_roots_charpoly_eq_eigenvalues₀] at hsort
  have hrhs : (Multiset.map (fun i ↦ ((a * hA.eigenvalues₀ i : ℝ) : ℂ)) Finset.univ.val |>.map
      RCLike.re).sort (· ≥ ·) = List.ofFn (fun i ↦ a * hA.eigenvalues₀ i) := by
    rw [Multiset.map_map, Fin.univ_val_map]
    simp only [Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact Antitone.sortedGE_ofFn
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) ha)
  rw [hrhs] at hsort
  exact List.ofFn_inj.mp hsort

private lemma measurable_orderedWishartEigenvalues (p q : ℕ) :
    Measurable (orderedWishartEigenvalues (p := p) (q := q)) := by
  have hcont_mat : Continuous fun X : Matrix (Fin q) (Fin p) ℂ ↦
      (((Real.sqrt 2)⁻¹ : ℂ) • X) * (((Real.sqrt 2)⁻¹ : ℂ) • X)ᴴ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hmeas_X := (continuous_eigenvalues₀_of_continuous hcont_mat
    (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X))).measurable
  exact Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp hmeas_X

private lemma lintegral_orderedPosChamber_scaleTwo {m : ℕ} (g : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ lam in orderedPosChamber (m + 1), g lam ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
        ∫⁻ w in orderedPosChamber (m + 1), g (fun i ↦ 2 * w i) ∂volume := by
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w i ↦ 2 * w i
  have hf' : ∀ w ∈ orderedPosChamber (m + 1),
      HasFDerivWithinAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ))
        (orderedPosChamber (m + 1)) w :=
    fun w _ ↦ ((hasFDerivAt_id w).const_smul (2 : ℝ)).hasFDerivWithinAt
  have hfinj : Set.InjOn f (orderedPosChamber (m + 1)) := fun _ _ _ _ h ↦ funext fun i ↦ by
    have := congr_fun h i; linarith
  have hdet : |((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).det| =
      (2 : ℝ) ^ (m + 1) := by
    have hlin : ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).det =
        (Matrix.diagonal (fun _ : Fin (m + 1) ↦ (2 : ℝ))).det := by
      rw [← det_toLin'_toContinuousLinearMap]
      congr 1; ext w i; simp [Matrix.mulVec_diagonal]
    rw [hlin, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      abs_of_pos (by positivity)]
  have himg : f '' orderedPosChamber (m + 1) = orderedPosChamber (m + 1) := by
    ext lam
    simp only [Set.mem_image, mem_orderedPosChamber, f]
    constructor
    · rintro ⟨w, ⟨hw_pos, hw_mono⟩, rfl⟩
      exact ⟨fun i ↦ mul_pos two_pos (hw_pos i),
        fun i j hij ↦ mul_lt_mul_of_pos_left (hw_mono hij) two_pos⟩
    · rintro ⟨hlam_pos, hlam_mono⟩
      exact ⟨fun i ↦ lam i / 2, ⟨fun i ↦ half_pos (hlam_pos i),
        fun i j hij ↦ div_lt_div_of_pos_right (hlam_mono hij) two_pos⟩,
        funext fun i ↦ by ring⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_orderedPosChamber (m + 1)) hf' hfinj g
  rw [himg] at hcov
  rw [hcov]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma setLIntegral_indicator_one_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : α → ℝ) :
    ∫⁻ x in A, B.indicator (1 : α → ℝ≥0∞) x * ENNReal.ofReal (f x) ∂μ =
      ∫⁻ x in B, ENNReal.ofReal (A.indicator f x) ∂μ := by
  rw [← lintegral_indicator hA, ← lintegral_indicator hB]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private lemma map_orderedWishartEigenvalues_succ (m d : ℕ) :
    (stdComplexMatrixMeasure (m + 1) (d + (m + 1))).map
      (orderedWishartEigenvalues (p := d + (m + 1)) (q := m + 1)) =
      volume.withDensity fun w ↦
        ENNReal.ofReal ((orderedPosChamber (m + 1)).indicator
          (jamesWishartOrderedPdf (d + (m + 1)) (m + 1)) w) := by
  have hc_eq : ((Real.sqrt 2)⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Complex.ofReal_inv]
  have hc_mul : ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [hc_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hgram_smul : ∀ X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ,
      (((Real.sqrt 2)⁻¹ : ℂ) • X) * (((Real.sqrt 2)⁻¹ : ℂ) • X)ᴴ =
        ((2⁻¹ : ℝ) : ℂ) • (X * Xᴴ) := fun X ↦ by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_mul]
  let revIdx (i : Fin (m + 1)) : Fin (Fintype.card (Fin (m + 1))) :=
    ⟨(Fin.rev i).val, by rw [Fintype.card_fin]; exact (Fin.rev i).isLt⟩
  let eig₀ : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ →
      (Fin (Fintype.card (Fin (m + 1))) → ℝ) :=
    fun X ↦ (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
  let scaleRev : (Fin (Fintype.card (Fin (m + 1))) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun v i ↦ 2⁻¹ * v (revIdx i)
  have hcomp : orderedWishartEigenvalues (p := d + (m + 1)) (q := m + 1) = scaleRev ∘ eig₀ := by
    funext X i
    simp only [orderedWishartEigenvalues_def, Function.comp_apply, scaleRev, eig₀]
    have hsmul_herm : (((2⁻¹ : ℝ) : ℂ) • (X * Xᴴ)).IsHermitian :=
      (hgram_smul X) ▸ Matrix.isHermitian_mul_conjTranspose_self (((Real.sqrt 2)⁻¹ : ℂ) • X)
    have heig := eigenvalues₀_smul_of_nonneg (Matrix.isHermitian_mul_conjTranspose_self X)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) hsmul_herm
    have hidx : (⟨m + 1 - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin (m + 1)))) = revIdx i :=
      Fin.ext (by simp [revIdx, Fin.val_rev])
    have heig_congr : ∀ {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hAB : A = B)
        (hA : A.IsHermitian) (hB : B.IsHermitian), hA.eigenvalues₀ = hB.eigenvalues₀ := by
      rintro A _ rfl _ _; rfl
    have hcongr : (Matrix.isHermitian_mul_conjTranspose_self
          (((Real.sqrt 2)⁻¹ : ℂ) • X)).eigenvalues₀
          ⟨m + 1 - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ =
        hsmul_herm.eigenvalues₀ (revIdx i) := by
      rw [hidx, heig_congr (hgram_smul X) _ hsmul_herm]
    rw [hcongr, heig]
  have hmeas_eig₀ : Measurable eig₀ := by
    have hcont_mat :
        Continuous fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ ↦ X * Xᴴ := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop
    exact (continuous_eigenvalues₀_of_continuous hcont_mat
      (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self X)).measurable
  have hmeas_scaleRev : Measurable scaleRev :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply _)
  have hmeas_bidiag : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hmeas_comp : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      scaleRev (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    hmeas_scaleRev.comp hmeas_bidiag
  have hmap_eq : (stdComplexMatrixMeasure (m + 1) (d + (m + 1))).map
      (orderedWishartEigenvalues (p := d + (m + 1)) (q := m + 1)) =
      (bidiagChiMeasure 2 m d).map
        (fun p ↦ scaleRev (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) := by
    rw [hcomp, ← Measure.map_map hmeas_scaleRev hmeas_eig₀,
      map_eigenvalues₀_stdComplexMatrixMeasure m d,
      Measure.map_map hmeas_scaleRev hmeas_bidiag]
    rfl
  rw [hmap_eq]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_comp hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (hs.preimage hmeas_comp)]
  let φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
    fun v ↦ s.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (fun i ↦ 2⁻¹ * v (Fin.rev i))
  have hmeas_rev : Measurable fun v : Fin (m + 1) → ℝ ↦
      (fun i : Fin (m + 1) ↦ 2⁻¹ * v (Fin.rev i)) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply (Fin.rev i))
  have hφ : Measurable φ := (measurable_const.indicator hs).comp hmeas_rev
  have hφ_comp : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        ((fun p ↦ scaleRev (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) ⁻¹' s).indicator
          (1 : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) → ℝ≥0∞) p) =
      fun p ↦ φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
        ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) := by
    funext p
    dsimp only [φ, scaleRev, revIdx]
    by_cases hp : (fun i : Fin (m + 1) ↦ 2⁻¹ * (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
        ⟨(Fin.rev i).val, by rw [Fintype.card_fin]; exact (Fin.rev i).isLt⟩) ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hp), Set.indicator_of_mem hp]; rfl
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hp), Set.indicator_of_notMem hp]
  rw [hφ_comp]
  obtain ⟨_, _, hord⟩ := lintegral_bidiagChiMeasure_ordered (by omega : 1 ≤ 2) m d hφ
  rw [hord]
  have hφ_rev : ∀ lam : Fin (m + 1) → ℝ,
      φ (fun i ↦ lam (Fin.rev i)) =
        s.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (fun i ↦ 2⁻¹ * lam i) := fun lam ↦ by
    dsimp only [φ]; congr 1; funext i; rw [Fin.rev_rev]
  simp_rw [hφ_rev]
  rw [lintegral_orderedPosChamber_scaleTwo
      (fun lam ↦ s.indicator 1 (fun i ↦ 2⁻¹ * lam i) *
        ENNReal.ofReal (laguerreBetaWeight 2 d lam)),
    lintegral_orderedPosChamber_scaleTwo (fun lam ↦ ENNReal.ofReal (laguerreBetaWeight 2 d lam))]
  have hhalf : ∀ w : Fin (m + 1) → ℝ, (fun i : Fin (m + 1) ↦ 2⁻¹ * (2 * w i)) = w :=
    fun w ↦ funext fun i ↦ by ring
  simp_rw [hhalf, laguerreBetaWeight_two_smul,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hnum_pull : ∫⁻ w in orderedPosChamber (m + 1),
        s.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) w *
          (ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * d + (m + 1) * (m + 1 - 1))) *
            ENNReal.ofReal (laguerreLUEWeight d w)) ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * d + (m + 1) * (m + 1 - 1))) *
        ∫⁻ w in orderedPosChamber (m + 1),
          s.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) w *
            ENNReal.ofReal (laguerreLUEWeight d w) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun (measurableSet_orderedPosChamber (m + 1)) fun w _ ↦ by ring
  rw [hnum_pull, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_mul_left _ _
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have hsub : (d + (m + 1)) - (m + 1) = d := by omega
  have hden : ∫⁻ w in orderedPosChamber (m + 1), ENNReal.ofReal (laguerreLUEWeight d w) ∂volume =
      ENNReal.ofReal ((wishartNormConst (d + (m + 1)) (m + 1))⁻¹) := by
    have hint := integral_orderedPosChamber_laguerreLUEWeight (p := d + (m + 1)) (q := m + 1)
      (by omega)
    rw [hsub] at hint
    rw [lintegral_ofReal_eq_ofReal_integral (measurableSet_orderedPosChamber (m + 1))
      (fun w hw ↦ laguerreLUEWeight_nonneg_of_nonneg fun i ↦ ((mem_orderedPosChamber.mp hw).1 i).le)
      (integrableOn_laguerreLUEWeight_ordered d (m + 1)), hint]
  have hK_pos : 0 < wishartNormConst (d + (m + 1)) (m + 1) := wishartNormConst_pos (by omega)
  rw [hden, div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hK_pos, inv_inv, mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_indicator_one_mul volume (measurableSet_orderedPosChamber (m + 1)) hs]
  refine setLIntegral_congr_fun (measurableSet_orderedPosChamber (m + 1)) fun w _ ↦ ?_
  rw [jamesWishartOrderedPdf_def, hsub, ENNReal.ofReal_mul hK_pos.le]
  ring

/-- **Exact pushforward law of ordered complex Wishart eigenvalues**: for `1 ≤ q ≤ p`, the
increasing eigenvalues `orderedWishartEigenvalues X` of `((√2)⁻¹ • X) * ((√2)⁻¹ • X)ᴴ` under
`stdComplexMatrixMeasure q p` have density
`(orderedPosChamber q).indicator (jamesWishartOrderedPdf p q)` with respect to Lebesgue measure. -/
theorem map_orderedWishartEigenvalues_stdComplexMatrixMeasure {p q : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    (stdComplexMatrixMeasure q p).map (orderedWishartEigenvalues (p := p) (q := q)) =
      volume.withDensity fun w ↦
        ENNReal.ofReal ((orderedPosChamber q).indicator (jamesWishartOrderedPdf p q) w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hqp
  exact map_orderedWishartEigenvalues_succ m d

end JamesWishartPDF

/-! ### Scaled Joint Eigenvalue PDF and Pushforward Law -/

section ScaledWishartPDF

/-- Transformed ordered positive cone `{c | (∀ i, 0 < c i) ∧ StrictMono (fun i ↦ c i / γ i)}`
associated with positive scale parameters `γ`. -/
def scaledOrderedCone {q : ℕ} (γ : Fin q → ℝ) : Set (Fin q → ℝ) :=
  {c | (∀ i, 0 < c i) ∧ StrictMono fun i ↦ c i / γ i}

/-- Definitional characterization of `scaledOrderedCone`. -/
@[simp]
theorem mem_scaledOrderedCone {q : ℕ} {γ c : Fin q → ℝ} :
    c ∈ scaledOrderedCone γ ↔ (∀ i, 0 < c i) ∧ StrictMono fun i ↦ c i / γ i :=
  Iff.rfl

private lemma measurableSet_scaledOrderedCone {q : ℕ} (γ : Fin q → ℝ) :
    MeasurableSet (scaledOrderedCone γ) := by
  have heq : scaledOrderedCone γ =
      posOrthant q ∩ ⋂ (i : Fin q) (j : Fin q) (_ : i < j),
        {c : Fin q → ℝ | c i / γ i < c j / γ j} := by
    ext c
    simp only [mem_scaledOrderedCone, Set.mem_inter_iff, mem_posOrthant, Set.mem_iInter,
      Set.mem_ofPred, StrictMono]
  rw [heq]
  exact (measurableSet_posOrthant q).inter <| MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((measurable_pi_apply i).div_const _)
        ((measurable_pi_apply j).div_const _)

/-- Joint eigenvalue probability density function of scaled complex Wishart eigenvalues
`c_i = γ_i w_i` on `scaledOrderedCone γ`. -/
def jointPdf (p q : ℕ) (γ c : Fin q → ℝ) : ℝ :=
  wishartNormConst p q *
    (∏ i : Fin q, c i ^ (p - q) * Real.exp (-(c i / γ i)) / γ i ^ (p - q + 1)) *
    ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (c j / γ j - c i / γ i) ^ 2

/-- Definitional expansion of `jointPdf`. -/
theorem jointPdf_def (p q : ℕ) (γ c : Fin q → ℝ) :
    jointPdf p q γ c =
      wishartNormConst p q *
        (∏ i : Fin q, c i ^ (p - q) * Real.exp (-(c i / γ i)) / γ i ^ (p - q + 1)) *
        ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (c j / γ j - c i / γ i) ^ 2 :=
  (rfl)

/-- `jointPdf p q γ c` is nonnegative whenever all `γ i` and `c i` are nonnegative. -/
theorem jointPdf_nonneg {p q : ℕ} {γ c : Fin q → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hc : ∀ i, 0 ≤ c i) : 0 ≤ jointPdf p q γ c := by
  rw [jointPdf_def]
  refine mul_nonneg (mul_nonneg (wishartNormConst_nonneg p q) ?_) ?_
  · refine Finset.prod_nonneg fun i _ ↦ div_nonneg ?_ (pow_nonneg (hγ i) _)
    exact mul_nonneg (pow_nonneg (hc i) _) (Real.exp_pos _).le
  · exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact Jacobian identity relating `jointPdf p q γ c` to `jamesWishartOrderedPdf p q` evaluated
at `fun i ↦ c i / γ i`. -/
theorem jointPdf_eq_jamesWishartOrderedPdf_mul_jacobian (p q : ℕ) (γ c : Fin q → ℝ) :
    jointPdf p q γ c =
      jamesWishartOrderedPdf p q (fun i ↦ c i / γ i) * ∏ i : Fin q, (γ i)⁻¹ := by
  rw [jointPdf_def, jamesWishartOrderedPdf_def, laguerreLUEWeight_def]
  have hprod :
      (∏ i : Fin q, (c i / γ i) ^ (p - q) * Real.exp (-(c i / γ i))) *
        (∏ i : Fin q, (γ i)⁻¹) =
      ∏ i : Fin q, c i ^ (p - q) * Real.exp (-(c i / γ i)) / γ i ^ (p - q + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc (c i / γ i) ^ (p - q) * Real.exp (-(c i / γ i)) * (γ i)⁻¹
        = (c i ^ (p - q) * ((γ i ^ (p - q))⁻¹ * (γ i)⁻¹)) * Real.exp (-(c i / γ i)) := by
            rw [div_pow, div_eq_mul_inv]; ring
      _ = (c i ^ (p - q) * (γ i * γ i ^ (p - q))⁻¹) * Real.exp (-(c i / γ i)) := by
            rw [mul_inv_rev]
      _ = c i ^ (p - q) * Real.exp (-(c i / γ i)) / γ i ^ (p - q + 1) := by
            rw [← pow_succ', ← div_eq_mul_inv]; ring
  rw [← hprod]; ring

private lemma scaleVec_image_orderedPosChamber {q : ℕ} {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) :
    (fun w : Fin q → ℝ ↦ fun i ↦ γ i * w i) '' orderedPosChamber q = scaledOrderedCone γ := by
  ext c
  simp only [Set.mem_image, mem_orderedPosChamber, mem_scaledOrderedCone]
  constructor
  · rintro ⟨w, ⟨hw_pos, hw_mono⟩, rfl⟩
    refine ⟨fun i ↦ mul_pos (hγ i) (hw_pos i), fun i j hij ↦ ?_⟩
    simp only [mul_div_cancel_left₀ _ (hγ i).ne', mul_div_cancel_left₀ _ (hγ j).ne']
    exact hw_mono hij
  · rintro ⟨hc_pos, hc_mono⟩
    refine ⟨fun i ↦ c i / γ i, ⟨fun i ↦ div_pos (hc_pos i) (hγ i), hc_mono⟩,
      funext fun i ↦ mul_div_cancel₀ _ (hγ i).ne'⟩

private lemma scaleVec_injOn {q : ℕ} {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) (s : Set (Fin q → ℝ)) :
    Set.InjOn (fun w : Fin q → ℝ ↦ fun i ↦ γ i * w i) s :=
  fun _ _ _ _ h ↦ funext fun i ↦ mul_left_cancel₀ (hγ i).ne' (congr_fun h i)

private lemma scaleVec_hasFDerivAt {q : ℕ} (γ w : Fin q → ℝ) :
    HasFDerivAt (fun x : Fin q → ℝ ↦ fun i ↦ γ i * x i)
      (Matrix.toLin' (Matrix.diagonal γ)).toContinuousLinearMap w := by
  have heq : (fun x : Fin q → ℝ ↦ fun i ↦ γ i * x i) =
      ⇑(Matrix.toLin' (Matrix.diagonal γ)).toContinuousLinearMap := by
    funext x i; simp [Matrix.mulVec_diagonal]
  rw [heq]; exact ContinuousLinearMap.hasFDerivAt _

private lemma scaleVec_abs_det {q : ℕ} {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) :
    |((Matrix.toLin' (Matrix.diagonal γ)).toContinuousLinearMap).det| = ∏ i : Fin q, γ i := by
  rw [det_toLin'_toContinuousLinearMap, Matrix.det_diagonal]
  exact abs_of_pos (Finset.prod_pos fun i _ ↦ hγ i)

private lemma scaleVec_det_mul_jointPdf {p q : ℕ} {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i)
    (w : Fin q → ℝ) :
    (∏ i : Fin q, γ i) * jointPdf p q γ (fun i ↦ γ i * w i) =
      jamesWishartOrderedPdf p q w := by
  rw [jointPdf_eq_jamesWishartOrderedPdf_mul_jacobian,
    show (fun i : Fin q ↦ (γ i * w i) / γ i) = w from
      funext fun i ↦ mul_div_cancel_left₀ _ (hγ i).ne',
    ← mul_assoc, mul_comm (∏ i, γ i), mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun i _ ↦ mul_inv_cancel₀ (hγ i).ne'), mul_one]

/-- `jointPdf p q γ` is integrable on `scaledOrderedCone γ` whenever every `γ i > 0`. -/
theorem integrableOn_jointPdf {p q : ℕ} {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) :
    IntegrableOn (jointPdf p q γ) (scaledOrderedCone γ) volume := by
  rw [← scaleVec_image_orderedPosChamber hγ,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (measurableSet_orderedPosChamber q) (fun w _ ↦ (scaleVec_hasFDerivAt γ w).hasFDerivWithinAt)
      (scaleVec_injOn hγ _)]
  simp_rw [scaleVec_abs_det hγ, smul_eq_mul, scaleVec_det_mul_jointPdf hγ]
  exact integrableOn_jamesWishartOrderedPdf p q

/-- `jointPdf p q γ` integrates to `1` over `scaledOrderedCone γ` whenever `q ≤ p` and every
`γ i > 0`. -/
theorem integral_jointPdf_scaledOrderedCone {p q : ℕ} (hqp : q ≤ p) {γ : Fin q → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    ∫ c in scaledOrderedCone γ, jointPdf p q γ c ∂volume = 1 := by
  rw [← scaleVec_image_orderedPosChamber hγ,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_orderedPosChamber q)
      (fun w _ ↦ (scaleVec_hasFDerivAt γ w).hasFDerivWithinAt) (scaleVec_injOn hγ _)]
  simp_rw [scaleVec_abs_det hγ, smul_eq_mul, scaleVec_det_mul_jointPdf hγ]
  exact integral_jamesWishartOrderedPdf_orderedPosChamber hqp

/-- **Exact pushforward law of scaled complex Wishart eigenvalues**: for `1 ≤ q ≤ p` and
`∀ i, 0 < γ i`, the scaled eigenvalues `i ↦ γ i * orderedWishartEigenvalues X i` under
`stdComplexMatrixMeasure q p` have density `(scaledOrderedCone γ).indicator (jointPdf p q γ)` with
respect to Lebesgue measure. -/
theorem map_scaledWishartEigenvalues_stdComplexMatrixMeasure {p q : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) :
    (stdComplexMatrixMeasure q p).map
      (fun X i ↦ γ i * orderedWishartEigenvalues (p := p) (q := q) X i) =
      volume.withDensity fun c ↦
        ENNReal.ofReal ((scaledOrderedCone γ).indicator (jointPdf p q γ) c) := by
  let T : (Fin q → ℝ) → (Fin q → ℝ) := fun w i ↦ γ i * w i
  have hT_meas : Measurable T :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hcomp : (fun X : Matrix (Fin q) (Fin p) ℂ ↦ fun i : Fin q ↦
        γ i * orderedWishartEigenvalues (p := p) (q := q) X i) =
      T ∘ orderedWishartEigenvalues (p := p) (q := q) := rfl
  rw [hcomp, ← Measure.map_map hT_meas (measurable_orderedWishartEigenvalues p q),
    map_orderedWishartEigenvalues_stdComplexMatrixMeasure hq hqp]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hT_meas hs, withDensity_apply _ (hs.preimage hT_meas),
    withDensity_apply _ hs,
    ← setLIntegral_indicator_one_mul volume (measurableSet_orderedPosChamber q)
      (hs.preimage hT_meas),
    ← setLIntegral_indicator_one_mul volume (measurableSet_scaledOrderedCone γ) hs]
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_orderedPosChamber q) (fun w _ ↦ (scaleVec_hasFDerivAt γ w).hasFDerivWithinAt)
    (scaleVec_injOn hγ _)
    (fun c ↦ s.indicator (1 : (Fin q → ℝ) → ℝ≥0∞) c * ENNReal.ofReal (jointPdf p q γ c))
  rw [scaleVec_image_orderedPosChamber hγ] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun (measurableSet_orderedPosChamber q) fun w _ ↦ ?_
  have hind : (T ⁻¹' s).indicator (1 : (Fin q → ℝ) → ℝ≥0∞) w =
      s.indicator (1 : (Fin q → ℝ) → ℝ≥0∞) (T w) := by
    by_cases hw : T w ∈ s <;> simp [hw]
  rw [scaleVec_abs_det hγ, hind, ← scaleVec_det_mul_jointPdf (p := p) hγ w,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hγ i).le)]
  change s.indicator 1 (T w) * (ENNReal.ofReal (∏ i, γ i) * ENNReal.ofReal (jointPdf p q γ (T w))) =
    ENNReal.ofReal (∏ i, γ i) * (s.indicator 1 (T w) * ENNReal.ofReal (jointPdf p q γ (T w)))
  ring

end ScaledWishartPDF

/-! ### Support-Cone Counterexample on `naiveOrderedCone` -/

section SupportCounterexample

/-- Naive ordered nonnegative cone `{c | (∀ i, 0 ≤ c i) ∧ StrictMono c}`. -/
def naiveOrderedCone (q : ℕ) : Set (Fin q → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ StrictMono c}

/-- Definitional characterization of `naiveOrderedCone`. -/
@[simp]
theorem mem_naiveOrderedCone {q : ℕ} {c : Fin q → ℝ} :
    c ∈ naiveOrderedCone q ↔ (∀ i, 0 ≤ c i) ∧ StrictMono c :=
  Iff.rfl

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1))
      (fun u _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]) measurableSet_Ioi
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ u ^ n * Real.exp (-u)) 0 hc).mpr (by simpa using h1)
  refine IntegrableOn.congr_fun (hcomp.const_mul (c ^ n)⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc.ne'), one_mul, neg_mul]

private lemma integral_Ioi_pow_mul_exp_neg_mul (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-c * x) ∂volume =
      (n.factorial : ℝ) / c ^ (n + 1) := by
  have h1 : ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) ∂volume = (n.factorial : ℝ) := by
    have hg := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial] at hg; rw [hg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hsc := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ n * Real.exp (-u)) 0 hc
  rw [mul_zero, smul_eq_mul, h1, show (∫ x in Set.Ioi (0 : ℝ), (c * x) ^ n * Real.exp (-(c * x))) =
    c ^ n * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-c * x) from by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_pow, neg_mul]; ring] at hsc
  calc ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-c * x) ∂volume
      = (c ^ n)⁻¹ * (c ^ n * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-c * x) ∂volume) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc.ne'), one_mul]
    _ = (n.factorial : ℝ) / c ^ (n + 1) := by
          rw [hsc, pow_succ', div_eq_mul_inv, mul_inv_rev]; ring

private lemma integral_Ioi_add_right_eq (x : ℝ) (f : ℝ → ℝ) :
    ∫ y in Set.Ioi x, f y ∂volume = ∫ t in Set.Ioi (0 : ℝ), f (t + x) ∂volume := by
  have heq := (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addRight x).measurableEmbedding f (Set.Ioi x)
  rw [show (fun t : ℝ ↦ t + x) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) by ext t; simp] at heq
  exact heq.symm

private lemma setIntegral_add3 {s : Set ℝ} (f g h : ℝ → ℝ)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hh : IntegrableOn h s volume) :
    ∫ x in s, (f x + g x + h x) ∂volume =
      (∫ x in s, f x ∂volume) + (∫ x in s, g x ∂volume) + ∫ x in s, h x ∂volume :=
  (integral_add (hf.add hg) hh).trans
    (congrArg (· + ∫ x in s, h x ∂volume) (integral_add hf hg))

private lemma jointPdf_two_two_counterexample_apply (c : Fin 2 → ℝ) :
    jointPdf 2 2 (![2, 1] : Fin 2 → ℝ) c =
      (1 / 2 : ℝ) * Real.exp (-(c 0) / 2) * Real.exp (-(c 1)) * (c 1 - c 0 / 2) ^ 2 := by
  have hK : wishartNormConst 2 2 = 1 := by
    rw [wishartNormConst_def, Fin.prod_univ_two]; simp [Real.Gamma_one]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  rw [jointPdf_def, hK, one_mul, Fin.prod_univ_two, Fin.prod_univ_two, hIoi0, hIoi1,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, neg_div]
  ring

/-- **Counterexample to the naive ordered support cone**: for `p = q = 2` and `γ = ![2, 1]`
(which satisfies `∀ i, 0 < γ i`), the integral of `jointPdf 2 2 γ` over `naiveOrderedCone 2`
equals `26 / 27`, and in particular does not equal `1`. -/
theorem integral_jointPdf_naiveOrderedCone_counterexample :
    let γ : Fin 2 → ℝ := ![2, 1]
    (∀ i, 0 < γ i) ∧
      ∫ c in naiveOrderedCone 2, jointPdf 2 2 γ c ∂volume = 26 / 27 ∧
      ∫ c in naiveOrderedCone 2, jointPdf 2 2 γ c ∂volume ≠ 1 := by
  dsimp only
  have hval :
      ∫ c in naiveOrderedCone 2, jointPdf 2 2 (![2, 1] : Fin 2 → ℝ) c ∂volume = 26 / 27 := by
    let g : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * Real.exp (-p.1 / 2) * Real.exp (-p.2) * (p.2 - p.1 / 2) ^ 2
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    let S_naiv : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2}
    let S_pos : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
    have hS_naiv_meas : MeasurableSet S_naiv :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hS_meas : MeasurableSet S_pos :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hpre : e ⁻¹' S_naiv = naiveOrderedCone 2 := by
      ext c
      simp only [Set.mem_preimage, S_naiv, Set.mem_ofPred, e, MeasurableEquiv.finTwoArrow_apply,
        mem_naiveOrderedCone]
      refine ⟨fun ⟨h0, hlt⟩ ↦ ⟨fun i ↦ ?_,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩,
        fun ⟨hnn, hmono⟩ ↦ ⟨hnn 0, hmono (by decide : (0 : Fin 2) < 1)⟩⟩
      fin_cases i
      · exact h0
      · exact le_trans h0 hlt.le
    have hstep1 : ∫ c in naiveOrderedCone 2, jointPdf 2 2 (![2, 1] : Fin 2 → ℝ) c ∂volume =
        ∫ p in S_naiv, g p ∂volume := by
      rw [← hpre, setIntegral_congr_fun (hS_naiv_meas.preimage e.measurable)
        (fun c _ ↦ jointPdf_two_two_counterexample_apply c)]
      exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb e.measurableEmbedding
        g S_naiv
    have hae : (S_naiv : Set (ℝ × ℝ)) =ᵐ[volume] S_pos := by
      have hsub : S_pos ⊆ S_naiv := fun _ hp ↦ ⟨hp.1.le, hp.2⟩
      have hdiff : S_naiv \ S_pos ⊆ ({0} : Set ℝ) ×ˢ Set.univ := by
        rintro ⟨x, y⟩ ⟨⟨hx0, hxy⟩, hnot⟩
        refine ⟨?_, trivial⟩
        simp only [Set.mem_singleton_iff]
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hx0 (Ne.symm hne), hxy⟩
      have hnull : (volume : Measure (ℝ × ℝ)) (({0} : Set ℝ) ×ˢ Set.univ) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff hnull,
        by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    have hS_sub : S_pos ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
      fun _ hp ↦ ⟨hp.1, lt_trans hp.1 hp.2⟩
    have hg_int_box : IntegrableOn g (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
      have hprod (a b : ℕ) :
          IntegrableOn (fun p : ℝ × ℝ ↦
            (p.1 ^ a * Real.exp (-(1 / 2 : ℝ) * p.1)) * (p.2 ^ b * Real.exp (-(1 : ℝ) * p.2)))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integrableOn_pow_mul_exp_neg_mul_Ioi a (by norm_num)).mul_prod
          (integrableOn_pow_mul_exp_neg_mul_Ioi b zero_lt_one)
      refine IntegrableOn.congr_fun
        ((((hprod 2 0).const_mul (1 / 8)).sub ((hprod 1 1).const_mul (1 / 2))).add
          ((hprod 0 2).const_mul (1 / 2))) (fun p _ ↦ ?_)
        (measurableSet_Ioi.prod measurableSet_Ioi)
      simp only [Pi.add_apply, Pi.sub_apply, pow_zero, pow_one, one_mul, g]
      rw [show -(1 / 2 : ℝ) * p.1 = -p.1 / 2 by ring, show -(1 : ℝ) * p.2 = -p.2 by ring]; ring
    have hstep2 : ∫ p in S_pos, g p ∂volume =
        ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi x, g (x, y) ∂volume ∂volume := by
      rw [← Set.inter_eq_right.mpr hS_sub, ← MeasureTheory.setIntegral_indicator hS_meas,
        Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (hg_int_box.indicator hS_meas)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hinner_eq : ∫ y in Set.Ioi (0 : ℝ), S_pos.indicator g (x, y) ∂volume =
          ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi x).indicator (fun y ↦ g (x, y)) y ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have hmem : (x, y) ∈ S_pos ↔ x < y := ⟨fun h ↦ h.2, fun h ↦ ⟨hx0, h⟩⟩
        by_cases hxy : x < y
        · rw [Set.indicator_of_mem (hmem.mpr hxy), Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem (mt hmem.mp hxy), Set.indicator_of_notMem hxy]
      rw [hinner_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx0.le)]
    have hinner : ∀ x : ℝ, ∫ y in Set.Ioi x, g (x, y) ∂volume =
        1 * (x ^ 0 * Real.exp (-(3 / 2 : ℝ) * x)) +
          (1 / 2 : ℝ) * (x ^ 1 * Real.exp (-(3 / 2 : ℝ) * x)) +
          (1 / 8 : ℝ) * (x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x)) := fun x ↦ by
      rw [integral_Ioi_add_right_eq x (fun y ↦ g (x, y))]
      have hdecomp : (fun t : ℝ ↦ g (x, t + x)) = fun t : ℝ ↦
          ((1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * x)) * (t ^ 2 * Real.exp (-(1 : ℝ) * t)) +
            ((1 / 2 : ℝ) * x * Real.exp (-(3 / 2 : ℝ) * x)) * (t ^ 1 * Real.exp (-(1 : ℝ) * t)) +
            ((1 / 8 : ℝ) * x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x)) *
              (t ^ 0 * Real.exp (-(1 : ℝ) * t)) := by
        funext t; dsimp only [g]
        have hexp : Real.exp (-x / 2) * Real.exp (-(t + x)) =
            Real.exp (-(3 / 2 : ℝ) * x) * Real.exp (-(1 : ℝ) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (1 / 2 : ℝ) * Real.exp (-x / 2) * Real.exp (-(t + x)) * ((t + x) - x / 2) ^ 2
            = (1 / 2 : ℝ) * (Real.exp (-x / 2) * Real.exp (-(t + x))) *
                (t ^ 2 + x * t + x ^ 2 / 4) := by ring
          _ = (1 / 2 : ℝ) * (Real.exp (-(3 / 2 : ℝ) * x) * Real.exp (-(1 : ℝ) * t)) *
                (t ^ 2 + x * t + x ^ 2 / 4) := by rw [hexp]
          _ = _ := by simp only [pow_zero, pow_one]; ring
      rw [hdecomp, setIntegral_add3 _ _ _
        ((integrableOn_pow_mul_exp_neg_mul_Ioi 2 zero_lt_one).const_mul _)
        ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).const_mul _)
        ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioi_pow_mul_exp_neg_mul 2 zero_lt_one,
        integral_Ioi_pow_mul_exp_neg_mul 1 zero_lt_one,
        integral_Ioi_pow_mul_exp_neg_mul 0 zero_lt_one]
      simp only [Nat.factorial, Nat.cast_succ, Nat.cast_zero, one_pow, div_one, pow_zero,
        pow_one, mul_one]; ring
    rw [hstep1, setIntegral_congr_set hae, hstep2]
    simp_rw [hinner]
    rw [setIntegral_add3 _ _ _
      ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _)
      ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _)
      ((integrableOn_pow_mul_exp_neg_mul_Ioi 2 (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_pow_mul_exp_neg_mul 0 (by norm_num : (0 : ℝ) < 3 / 2),
      integral_Ioi_pow_mul_exp_neg_mul 1 (by norm_num : (0 : ℝ) < 3 / 2),
      integral_Ioi_pow_mul_exp_neg_mul 2 (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num [Nat.factorial]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, hval, by rw [hval]; norm_num⟩

end SupportCounterexample

end Papers.arxiv_2112_02311
