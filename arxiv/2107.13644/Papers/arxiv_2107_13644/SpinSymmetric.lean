module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, Aynur Özcan, "Spin and
   Pseudo-Spin Symmetries in Radial Dirac Equation and Exceptional Hermite Polynomials",
   arXiv:2107.13644 (v1), https://arxiv.org/abs/2107.13644. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13644.DiracSymmetry
public import Papers.arxiv_2107_13644.PointTransform
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spin-Symmetric Dirac Solutions via Exceptional Hermite Polynomials

Formalizes Section 3.2 (Spin Symmetric Case) of Yeşiltaş–Özcan (`arXiv:2107.13644v1`):
- Bridge between `hermiteWronskianOneOne`, `Polynomial.exceptionalHermiteDenomPolyR [1, 1]`,
  the exceptional Hermite ODE for `Polynomial.exceptionalHermitePolyR [1, 1] n`, and
  `isotonicWave`.
- Spin-symmetric rational potentials `(18)`, tensor potentials `(19)`, gauge generators `(mu)`,
  and their `α`-scaled family `(17)`, `(170)`.
- Reduction of `(spinGaugeG, spinGaugeH)` to `(exceptionalHermiteG, exceptionalHermiteH)` for
  `λ = [1, 1]`.
- Verification of the upper-component Schrödinger-type equation `(20)` and constants `(C1)-(C3)`.
- Exact spinor solutions `(spinUpperWave, spinLowerWave)` solving `(2)`, `(0010)`, `(268)-(269)`,
  and `IsRadialDiracSolOn`, together with joint non-vacuity witnesses for `n = 0, 3, 4`.

## Scope note on Eq. `(17)`

Comparing `(12)` to `(10)` for `λ = [1, 1]` (`|λ| = 2`) forces `m = 2`, so real energy
eigenvalues satisfy `E^2 - M^2 = 2 * α^2 * (n - 2)` whenever `M^2 + 2 * α^2 * (n - 2) ≥ 0`
(whereas literal `(17)` allowing arbitrary integer `m` fails the Dirac reduction; see
`SourceDiscrepancies.lean` and `README.md#formalization-notes`). Note also that `n = 1, 2` waves
collapse to `0`
(`H_{[1,1],1} = H_{[1,1],2} = 0`), while `n = 0` gives a non-degenerate solution when `M^2 > 4 α^2`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_13644

open Filter Set
open scoped ContDiff Polynomial Topology

/-! ### Private Calculus Helpers -/

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma hasDerivAt_poly_eval_deriv (p : ℝ[X]) (r : ℝ) :
    HasDerivAt (deriv fun t : ℝ ↦ p.eval t) (p.derivative.derivative.eval r) r := by
  rw [show (deriv fun t : ℝ ↦ p.eval t) = fun t ↦ p.derivative.eval t from
    funext fun t ↦ (p.hasDerivAt t).deriv]
  exact p.derivative.hasDerivAt r

private lemma contDiffAt_sqrt_abs {f : ℝ → ℝ} {z : ℝ} {m : ℕ∞ω}
    (hf : ContDiffAt ℝ m f z) (hfz : f z ≠ 0) :
    ContDiffAt ℝ m (fun t ↦ Real.sqrt |f t|) z := by
  rcases lt_or_gt_of_ne hfz with hneg | hpos
  · exact (hf.neg.sqrt (neg_ne_zero.mpr hfz)).congr_of_eventuallyEq
      ((hf.continuousAt.eventually (gt_mem_nhds hneg)).mono fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht])
  · exact (hf.sqrt hfz).congr_of_eventuallyEq
      ((hf.continuousAt.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht])

private lemma hasDerivAt_log_abs_half {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) (hfz : f z ≠ 0) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log |f t|) (f' / (2 * f z)) z := by
  have hlog : HasDerivAt (fun t ↦ Real.log |f t|) (f' / f z) z := by
    rcases lt_or_gt_of_ne hfz with hneg | hpos
    · have hev : (fun t ↦ Real.log |f t|) =ᶠ[𝓝 z] fun t ↦ Real.log (-f t) :=
        (hf.continuousAt.eventually (gt_mem_nhds hneg)).mono fun t ht ↦ by
          dsimp only; rw [abs_of_neg ht]
      exact ((hf.neg.log (neg_ne_zero.mpr hfz)).congr_of_eventuallyEq hev).congr_deriv
        (by simp only [Pi.neg_apply, neg_div_neg_eq])
    · have hev : (fun t ↦ Real.log |f t|) =ᶠ[𝓝 z] fun t ↦ Real.log (f t) :=
        (hf.continuousAt.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ by
          dsimp only; rw [abs_of_pos ht]
      exact (hf.log hfz).congr_of_eventuallyEq hev
  exact (hlog.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-! ### 1. Exceptional Hermite `(1, 1)` ODE Bridge -/

/-- Identification of `hermiteWronskianOneOne` with
`Polynomial.exceptionalHermiteDenomPolyR [1, 1]`. -/
theorem hermiteWronskianOneOne_eq_denomPolyR (r : ℝ) :
    hermiteWronskianOneOne r = (Polynomial.exceptionalHermiteDenomPolyR [1, 1]).eval r := by
  rw [hermiteWronskianOneOne_apply, Polynomial.exceptionalHermiteDenomPolyR_def,
    Polynomial.exceptionalHermiteDenomPoly_one_one]
  simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]

/-- Every exceptional Hermite polynomial `Polynomial.exceptionalHermitePolyR [1, 1] n` solves the
second-order linear ODE with `(exceptionalHermiteG, exceptionalHermiteH)` for `m = 2`. -/
theorem exceptionalHermitePolyR_one_one_solve_ode (n : ℕ) (r : ℝ) :
    ODE.secondOrderLinearOp 1 (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne n 2)
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] n).eval t) r = 0 := by
  let H := Polynomial.exceptionalHermiteDenomPolyR [1, 1]
  let P := Polynomial.exceptionalHermitePolyR [1, 1] n
  have hcleared := congrArg (Polynomial.eval r)
    (Polynomial.exceptionalHermitePolyR_cleared_ode Polynomial.isDecreasingPartition_one_one
      (n := n) (by simp))
  have hH_eq : hermiteWronskianOneOne = fun t ↦ H.eval t :=
    funext hermiteWronskianOneOne_eq_denomPolyR
  have hH' : deriv hermiteWronskianOneOne r = H.derivative.eval r := by
    rw [hH_eq]; exact (H.hasDerivAt r).deriv
  have hH'' : deriv (deriv hermiteWronskianOneOne) r = H.derivative.derivative.eval r := by
    rw [hH_eq]; exact (hasDerivAt_poly_eval_deriv H r).deriv
  have hP' : deriv (fun t ↦ P.eval t) r = P.derivative.eval r := (P.hasDerivAt r).deriv
  have hP'' : deriv (deriv (fun t ↦ P.eval t)) r = P.derivative.derivative.eval r :=
    (hasDerivAt_poly_eval_deriv P r).deriv
  have hHne : H.eval r ≠ 0 := by
    rw [← hermiteWronskianOneOne_eq_denomPolyR]; exact hermiteWronskianOneOne_ne_zero r
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, List.sum_cons, List.sum_nil,
    add_zero] at hcleared
  rw [secondOrderLinearOp_one_apply, exceptionalHermiteG_apply, exceptionalHermiteH_apply, hP'',
    hP', hH'', hH', hermiteWronskianOneOne_eq_denomPolyR r]
  dsimp only [H, P] at hcleared hHne ⊢
  field_simp [hHne]; linear_combination hcleared

/-- `isotonicWave N α` evaluated at `Polynomial.exceptionalHermitePolyR [1, 1] n` satisfies the
isotonic Schrödinger ODE (`m = 2`). -/
theorem isotonicWave_exceptionalHermite_one_one_sol {N α : ℝ} (hα : 0 < α) (n : ℕ) (z : ℝ) :
    deriv (deriv (isotonicWave N α
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] n).eval t))) z +
      isotonicNormalPot α n 2 z *
        isotonicWave N α (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] n).eval t) z = 0 :=
  isotonicWave_eq_sol hα ((contDiff_poly_eval _).contDiffAt.of_le le_top)
    (exceptionalHermitePolyR_one_one_solve_ode n (α * z))

/-! ### 2. Spin-Symmetric Potentials `(18)`, `(19)`, `(mu)` and `α`-Scaled Family -/

/-- Scaled denominator `α^2 (-9 + 13 (α z)^2 + 4 (α z)^6) - (E^2 - M^2) (1 + 2 (α z)^2)^2`
appearing in `E - M - 2 * spinPotentialScaled` and Eq. `(20)`. -/
noncomputable def spinDenomScaled (α E M z : ℝ) : ℝ :=
  α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
    (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2
theorem spinDenomScaled_def (α E M : ℝ) :
    spinDenomScaled α E M = fun z ↦ α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
      (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2 := (rfl)
@[simp, grind =]
theorem spinDenomScaled_apply (α E M z : ℝ) :
    spinDenomScaled α E M z = α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
      (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2 := (rfl)

/-- Unscaled (`α = 1`) denominator `-9 + 13 r^2 + 4 r^6 - (E^2 - M^2) (1 + 2 r^2)^2` in `(20)`. -/
noncomputable def spinDenom (E M r : ℝ) : ℝ := spinDenomScaled 1 E M r
theorem spinDenom_def (E M : ℝ) : spinDenom E M = fun r ↦ spinDenomScaled 1 E M r := (rfl)
@[simp, grind =]
theorem spinDenom_apply (E M r : ℝ) : spinDenom E M r = spinDenomScaled 1 E M r := (rfl)
/-- Expanded polynomial formula for `spinDenom`. -/
theorem spinDenom_eq (E M r : ℝ) :
    spinDenom E M r = -9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2 := by
  simp [spinDenom_apply, spinDenomScaled_apply]

/-- `α`-scaled spin-symmetric vector/scalar potential
`V(z) = α^2 (-9 + 13 (α z)^2 + 4 (α z)^6) / (2 (E + M) (1 + 2 (α z)^2)^2)`. -/
noncomputable def spinPotentialScaled (α E M z : ℝ) : ℝ :=
  α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
    (2 * (E + M) * (1 + 2 * (α * z) ^ 2) ^ 2)
theorem spinPotentialScaled_def (α E M : ℝ) :
    spinPotentialScaled α E M = fun z ↦ α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
      (2 * (E + M) * (1 + 2 * (α * z) ^ 2) ^ 2) := (rfl)
@[simp, grind =]
theorem spinPotentialScaled_apply (α E M z : ℝ) :
    spinPotentialScaled α E M z = α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
      (2 * (E + M) * (1 + 2 * (α * z) ^ 2) ^ 2) := (rfl)

/-- Spin-symmetric vector/scalar potential
`V(r) = (-9 + 13 r^2 + 4 r^6) / (2 (E + M) (1 + 2 r^2)^2)` (Eq. `(18)`). -/
noncomputable def spinPotential (E M r : ℝ) : ℝ :=
  (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E + M) * (1 + 2 * r ^ 2) ^ 2)
theorem spinPotential_def (E M : ℝ) : spinPotential E M = fun r ↦
    (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E + M) * (1 + 2 * r ^ 2) ^ 2) := (rfl)
@[simp, grind =]
theorem spinPotential_apply (E M r : ℝ) : spinPotential E M r =
    (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E + M) * (1 + 2 * r ^ 2) ^ 2) := (rfl)
/-- Specialization of `spinPotentialScaled` to `α = 1`. -/
@[simp]
theorem spinPotentialScaled_one (E M : ℝ) : spinPotentialScaled 1 E M = spinPotential E M := by
  ext r; simp [spinPotentialScaled_apply, spinPotential_apply]

/-- Factorization of `E - M - 2 * spinPotentialScaled` in terms of `spinDenomScaled`. -/
theorem sub_two_mul_spinPotentialScaled {α E M z : ℝ} (hEM : E + M ≠ 0) :
    E - M - 2 * spinPotentialScaled α E M z =
      -spinDenomScaled α E M z / ((E + M) * (1 + 2 * (α * z) ^ 2) ^ 2) := by
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  rw [spinPotentialScaled_apply, spinDenomScaled_apply]; field_simp [hEM, h1]; ring

/-- Factorization of `M - E + 2 * spinPotentialScaled` in terms of `spinDenomScaled`. -/
theorem sub_add_two_mul_spinPotentialScaled {α E M z : ℝ} (hEM : E + M ≠ 0) :
    M - E + 2 * spinPotentialScaled α E M z =
      spinDenomScaled α E M z / ((E + M) * (1 + 2 * (α * z) ^ 2) ^ 2) := by
  linear_combination -(sub_two_mul_spinPotentialScaled (α := α) (z := z) hEM)

/-- Unscaled (`α = 1`) factorization of `E - M - 2 * spinPotential`. -/
theorem sub_two_mul_spinPotential {E M r : ℝ} (hEM : E + M ≠ 0) :
    E - M - 2 * spinPotential E M r = -spinDenom E M r / ((E + M) * (1 + 2 * r ^ 2) ^ 2) := by
  simpa [spinPotentialScaled_one, spinDenom_apply] using
    sub_two_mul_spinPotentialScaled (α := 1) (z := r) hEM

/-- Unscaled (`α = 1`) factorization of `M - E + 2 * spinPotential`. -/
theorem sub_add_two_mul_spinPotential {E M r : ℝ} (hEM : E + M ≠ 0) :
    M - E + 2 * spinPotential E M r = spinDenom E M r / ((E + M) * (1 + 2 * r ^ 2) ^ 2) := by
  simpa [spinPotentialScaled_one, spinDenom_apply] using
    sub_add_two_mul_spinPotentialScaled (α := 1) (z := r) hEM

/-- Local `ContDiffAt` regularity of `spinPotentialScaled` whenever `E + M ≠ 0`. -/
theorem contDiffAt_spinPotentialScaled {α E M : ℝ} (hEM : E + M ≠ 0) (m : ℕ∞ω) (z : ℝ) :
    ContDiffAt ℝ m (spinPotentialScaled α E M) z := by
  rw [spinPotentialScaled_def]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hden := mul_ne_zero (mul_ne_zero two_ne_zero hEM) (pow_ne_zero 2 h1)
  have hnum : ContDiffAt ℝ m
      (fun t ↦ α ^ 2 * (-9 + 13 * (α * t) ^ 2 + 4 * (α * t) ^ 6)) z := by fun_prop
  have hd : ContDiffAt ℝ m (fun t ↦ 2 * (E + M) * (1 + 2 * (α * t) ^ 2) ^ 2) z := by fun_prop
  exact hnum.div hd hden

/-- Explicit radial derivative of `spinPotentialScaled` whenever `E + M ≠ 0`. -/
theorem hasDerivAt_spinPotentialScaled {α E M : ℝ} (hEM : E + M ≠ 0) (z : ℝ) :
    HasDerivAt (spinPotentialScaled α E M)
      (α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
        ((E + M) * (1 + 2 * (α * z) ^ 2) ^ 3)) z := by
  rw [spinPotentialScaled_def]
  have hz := (hasDerivAt_id' z).const_mul α
  have hnum := (((hasDerivAt_const z (-9 : ℝ)).fun_add ((hz.fun_pow 2).const_mul 13)).fun_add
    ((hz.fun_pow 6).const_mul 4)).const_mul (α ^ 2)
  have hden := (((hasDerivAt_const z (1 : ℝ)).fun_add
    ((hz.fun_pow 2).const_mul 2)).fun_pow 2).const_mul (2 * (E + M))
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hne := mul_ne_zero (mul_ne_zero two_ne_zero hEM) (pow_ne_zero 2 h1)
  refine (hnum.fun_div hden hne).congr_deriv ?_
  field_simp [hEM, h1]; ring

/-- Explicit radial derivative of `spinPotential` (`α = 1`) whenever `E + M ≠ 0`. -/
theorem hasDerivAt_spinPotential {E M : ℝ} (hEM : E + M ≠ 0) (r : ℝ) :
    HasDerivAt (spinPotential E M)
      (r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) / ((E + M) * (1 + 2 * r ^ 2) ^ 3)) r := by
  simpa [spinPotentialScaled_one] using hasDerivAt_spinPotentialScaled (α := 1) hEM r

/-- `α`-scaled spin-symmetric tensor potential `U(z) = k / z + V'(z) / (E - M - 2 V(z))`. -/
noncomputable def spinTensorScaled (α k E M z : ℝ) : ℝ :=
  k / z + deriv (spinPotentialScaled α E M) z / (E - M - 2 * spinPotentialScaled α E M z)
theorem spinTensorScaled_def (α k E M : ℝ) : spinTensorScaled α k E M = fun z ↦
    k / z + deriv (spinPotentialScaled α E M) z /
      (E - M - 2 * spinPotentialScaled α E M z) := (rfl)
@[simp, grind =]
theorem spinTensorScaled_apply (α k E M z : ℝ) : spinTensorScaled α k E M z =
    k / z + deriv (spinPotentialScaled α E M) z /
      (E - M - 2 * spinPotentialScaled α E M z) := (rfl)

/-- Spin-symmetric tensor potential `U(r) = k / r + V'(r) / (E - M - 2 V(r))` (Eq. `(19)`). -/
noncomputable def spinTensor (k E M r : ℝ) : ℝ :=
  k / r + deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r)
theorem spinTensor_def (k E M : ℝ) : spinTensor k E M = fun r ↦
    k / r + deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r) := (rfl)
@[simp, grind =]
theorem spinTensor_apply (k E M r : ℝ) : spinTensor k E M r =
    k / r + deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r) := (rfl)

/-- Specialization of `spinTensorScaled` to `α = 1`. -/
@[simp]
theorem spinTensorScaled_one (k E M : ℝ) : spinTensorScaled 1 k E M = spinTensor k E M := by
  ext r; simp [spinTensorScaled_apply, spinTensor_apply, spinPotentialScaled_one]

/-- Explicit rational-function expansion of `spinTensorScaled`. -/
theorem spinTensorScaled_eq_explicit {α k E M z : ℝ} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M z ≠ 0) :
    spinTensorScaled α k E M z =
      k / z - α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
        ((1 + 2 * (α * z) ^ 2) * spinDenomScaled α E M z) := by
  rw [spinTensorScaled_apply, (hasDerivAt_spinPotentialScaled hEM z).deriv,
    sub_two_mul_spinPotentialScaled hEM]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp [hEM, h1, hden]; ring

/-- Explicit rational-function expansion of `spinTensor` (`α = 1`, Eq. `(19)`). -/
theorem spinTensor_eq_explicit {k E M r : ℝ} (hEM : E + M ≠ 0) (hden : spinDenom E M r ≠ 0) :
    spinTensor k E M r = k / r - r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) /
      ((1 + 2 * r ^ 2) * spinDenom E M r) := by
  simpa [spinTensorScaled_one, spinDenom_apply] using
    spinTensorScaled_eq_explicit (α := 1) (k := k) hEM (by simpa [spinDenom_apply] using hden)

/-- `α`-scaled spin-symmetric gauge function
`μ(z) = -(α^2 z + 4 α^2 z / (1 + 2 (α z)^2)) - V'(z) / (E - M - 2 V(z))`. -/
noncomputable def spinMuScaled (α E M z : ℝ) : ℝ :=
  -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
    deriv (spinPotentialScaled α E M) z / (E - M - 2 * spinPotentialScaled α E M z)
theorem spinMuScaled_def (α E M : ℝ) :
    spinMuScaled α E M = fun z ↦ -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
      deriv (spinPotentialScaled α E M) z / (E - M - 2 * spinPotentialScaled α E M z) := (rfl)
@[simp, grind =]
theorem spinMuScaled_apply (α E M z : ℝ) :
    spinMuScaled α E M z = -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
      deriv (spinPotentialScaled α E M) z / (E - M - 2 * spinPotentialScaled α E M z) := (rfl)

/-- Spin-symmetric gauge function `μ(r)` (Eq. `(mu)`). -/
noncomputable def spinMu (E M r : ℝ) : ℝ :=
  -(r + 4 * r / (1 + 2 * r ^ 2)) -
    deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r)
theorem spinMu_def (E M : ℝ) : spinMu E M = fun r ↦ -(r + 4 * r / (1 + 2 * r ^ 2)) -
    deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r) := (rfl)
@[simp, grind =]
theorem spinMu_apply (E M r : ℝ) : spinMu E M r = -(r + 4 * r / (1 + 2 * r ^ 2)) -
    deriv (spinPotential E M) r / (E - M - 2 * spinPotential E M r) := (rfl)

/-- Specialization of `spinMuScaled` to `α = 1`. -/
@[simp]
theorem spinMuScaled_one (E M : ℝ) : spinMuScaled 1 E M = spinMu E M := by
  ext r; simp [spinMuScaled_apply, spinMu_apply, spinPotentialScaled_one]

/-- Explicit rational-function expansion of `spinMuScaled`. -/
theorem spinMuScaled_eq_explicit {α E M z : ℝ} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M z ≠ 0) :
    spinMuScaled α E M z = -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) +
      α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
        ((1 + 2 * (α * z) ^ 2) * spinDenomScaled α E M z) := by
  rw [spinMuScaled_apply, (hasDerivAt_spinPotentialScaled hEM z).deriv,
    sub_two_mul_spinPotentialScaled hEM]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp [hEM, h1, hden]; ring

/-! ### 3. Reduction of `(spinGaugeG, spinGaugeH)` to Exceptional Hermite ODE `(17)` -/

/-- Reduction of the spin first-order coefficient `spinGaugeG` to
`α * exceptionalHermiteG hermiteWronskianOneOne (α * z)`. -/
theorem spinGaugeG_eq_exceptionalHermiteScaled (α E M z : ℝ) :
    spinGaugeG E M (spinPotentialScaled α E M) (spinMuScaled α E M) z =
      α * exceptionalHermiteG hermiteWronskianOneOne (α * z) := by
  rw [spinGaugeG_apply, spinMuScaled_apply, exceptionalHermiteG_apply,
    deriv_hermiteWronskianOneOne, hermiteWronskianOneOne_apply]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp [h1]; ring

/-- Specialization of `spinGaugeG_eq_exceptionalHermiteScaled` to `α = 1`. -/
theorem spinGaugeG_eq_exceptionalHermite (E M r : ℝ) :
    spinGaugeG E M (spinPotential E M) (spinMu E M) r =
      exceptionalHermiteG hermiteWronskianOneOne r := by
  simpa [spinPotentialScaled_one, spinMuScaled_one] using
    spinGaugeG_eq_exceptionalHermiteScaled 1 E M r

private lemma contDiffAt_spinRatioScaled {α E M z : ℝ} {m : ℕ∞ω} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M z ≠ 0) :
    ContDiffAt ℝ m
      (fun t ↦ deriv (spinPotentialScaled α E M) t /
        (E - M - 2 * spinPotentialScaled α E M t)) z := by
  let R : ℝ → ℝ := fun t ↦
    -(α ^ 4 * t * (49 - 26 * (α * t) ^ 2 + 12 * (α * t) ^ 4 + 8 * (α * t) ^ 6)) /
      ((1 + 2 * (α * t) ^ 2) * spinDenomScaled α E M t)
  have hR_ev : (fun t ↦ deriv (spinPotentialScaled α E M) t /
      (E - M - 2 * spinPotentialScaled α E M t)) =ᶠ[𝓝 z] R := by
    have hcont : Continuous fun t ↦ spinDenomScaled α E M t := by
      rw [spinDenomScaled_def]; fun_prop
    filter_upwards [hcont.continuousAt.eventually_ne hden] with t ht
    rw [(hasDerivAt_spinPotentialScaled hEM t).deriv, sub_two_mul_spinPotentialScaled hEM]
    have h1 : 1 + 2 * (α * t) ^ 2 ≠ 0 := by positivity
    dsimp only [R]; field_simp [hEM, h1, ht]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hnum : ContDiffAt ℝ m (fun t ↦
      -(α ^ 4 * t * (49 - 26 * (α * t) ^ 2 + 12 * (α * t) ^ 4 + 8 * (α * t) ^ 6))) z := by
    fun_prop
  have hd : ContDiffAt ℝ m
      (fun t ↦ (1 + 2 * (α * t) ^ 2) * spinDenomScaled α E M t) z := by
    rw [spinDenomScaled_def]; fun_prop
  exact (hnum.div hd (mul_ne_zero h1 hden)).congr_of_eventuallyEq hR_ev

private lemma contDiffAt_spinMuScaled {α E M z : ℝ} {m : ℕ∞ω} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M z ≠ 0) :
    ContDiffAt ℝ m (spinMuScaled α E M) z := by
  rw [spinMuScaled_def]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hnum : ContDiffAt ℝ m (fun t : ℝ ↦ 4 * α ^ 2 * t) z := by fun_prop
  have hd : ContDiffAt ℝ m (fun t : ℝ ↦ 1 + 2 * (α * t) ^ 2) z := by fun_prop
  exact (((contDiffAt_const.mul contDiffAt_id).add (hnum.div hd h1)).neg).sub
    (contDiffAt_spinRatioScaled hEM hden)

/-- Reduction of `spinGaugeH` to `α^2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * z)`
under the spectral condition `E^2 - M^2 = 2 α^2 (n - 2)` (Eq. `(17)` with `m = 2`). -/
theorem spinGaugeH_eq_exceptionalHermiteScaled {α k E M z : ℝ} {n : ℕ}
    (hz : z ≠ 0) (hEM : E + M ≠ 0) (hden : spinDenomScaled α E M z ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)) :
    spinGaugeH E M k (spinPotentialScaled α E M) (spinTensorScaled α k E M)
      (spinMuScaled α E M) z =
      α ^ 2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * z) := by
  let V := spinPotentialScaled α E M
  let R : ℝ → ℝ := fun t ↦ deriv V t / (E - M - 2 * V t)
  let μ₀ : ℝ → ℝ := fun t ↦ -(α ^ 2 * t + 4 * α ^ 2 * t / (1 + 2 * (α * t) ^ 2))
  have hR_diff : DifferentiableAt ℝ R z :=
    (contDiffAt_spinRatioScaled (m := 1) hEM hden).differentiableAt (by norm_num)
  have hdU : deriv (spinTensorScaled α k E M) z = -k / z ^ 2 + deriv R z := by
    rw [spinTensorScaled_def]
    exact (((hasDerivAt_inv hz).const_mul k).congr_deriv (by ring) |>.fun_add
      hR_diff.hasDerivAt).deriv
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hdμ₀ : HasDerivAt μ₀ (-(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) /
      (1 + 2 * (α * z) ^ 2) ^ 2)) z := by
    have hz' := (hasDerivAt_id' z).const_mul α
    have hb := (hasDerivAt_const z (1 : ℝ)).fun_add ((hz'.fun_pow 2).const_mul 2)
    have hnum := (hasDerivAt_id' z).const_mul (4 * α ^ 2)
    have hlin := (hasDerivAt_id' z).const_mul (α ^ 2)
    exact ((hlin.fun_add (hnum.fun_div hb h1)).neg).congr_deriv (by field_simp [h1]; ring)
  have hdμ : deriv (spinMuScaled α E M) z =
      -(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2) - deriv R z := by
    rw [spinMuScaled_def]; exact (hdμ₀.fun_sub hR_diff.hasDerivAt).deriv
  have hDne : E - M - 2 * V z ≠ 0 := by
    rw [show V z = spinPotentialScaled α E M z from rfl, sub_two_mul_spinPotentialScaled hEM]
    exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (pow_ne_zero 2 h1))
  have hR_mul : deriv V z = R z * (E - M - 2 * V z) :=
    (div_eq_iff hDne).mp (rfl : deriv V z / (E - M - 2 * V z) = R z)
  rw [spinGaugeH_apply, exceptionalHermiteH_apply, deriv_deriv_hermiteWronskianOneOne,
    deriv_hermiteWronskianOneOne, hermiteWronskianOneOne_apply, hdU, hdμ,
    show spinTensorScaled α k E M z = k / z + R z from rfl,
    show spinMuScaled α E M z = μ₀ z - R z from rfl]
  change -(k * (k - 1) / z ^ 2 - 2 * k * (k / z + R z) / z + (k / z + R z) ^ 2 +
    2 * (E + M) * V z - (-k / z ^ 2 + deriv R z) -
    2 * (-k + z * (k / z + R z)) * deriv V z / (z * (E - M - 2 * V z)) - (E ^ 2 - M ^ 2) -
    (μ₀ z - R z) ^ 2 - 2 * (μ₀ z - R z) * deriv V z / (E - M - 2 * V z) -
    (-(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2) - deriv R z)) =
    _
  rw [hR_mul]
  have hcancel :
      -(k * (k - 1) / z ^ 2 - 2 * k * (k / z + R z) / z + (k / z + R z) ^ 2 +
        2 * (E + M) * V z - (-k / z ^ 2 + deriv R z) -
        2 * (-k + z * (k / z + R z)) * (R z * (E - M - 2 * V z)) / (z * (E - M - 2 * V z)) -
        (E ^ 2 - M ^ 2) - (μ₀ z - R z) ^ 2 -
        2 * (μ₀ z - R z) * (R z * (E - M - 2 * V z)) / (E - M - 2 * V z) -
        (-(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2) -
          deriv R z)) =
      -(2 * (E + M) * V z - (E ^ 2 - M ^ 2) - μ₀ z ^ 2 -
        (-(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2))) := by
    field_simp [hz, hDne]; ring
  rw [hcancel, hE]
  dsimp only [V, μ₀]; rw [spinPotentialScaled_apply]; push_cast; field_simp [hEM, h1]; ring

/-- Unscaled (`α = 1`) specialization of `spinGaugeH_eq_exceptionalHermiteScaled`. -/
theorem spinGaugeH_eq_exceptionalHermite {k E M r : ℝ} {n : ℕ}
    (hr : r ≠ 0) (hEM : E + M ≠ 0) (hden : spinDenom E M r ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2)) :
    spinGaugeH E M k (spinPotential E M) (spinTensor k E M) (spinMu E M) r =
      exceptionalHermiteH hermiteWronskianOneOne n 2 r := by
  simpa [spinPotentialScaled_one, spinTensorScaled_one, spinMuScaled_one] using
    spinGaugeH_eq_exceptionalHermiteScaled (α := 1) (k := k) hr hEM
      (by simpa [spinDenom_apply] using hden) (by simpa using hE)

/-! ### 4. Upper-Component ODE `(20)` and Constants `(C1)-(C3)` -/

/-- Constant `C₁` of Eq. `(C1)` in Eq. `(20)`. -/
noncomputable def spinC1 (E M : ℝ) : ℝ :=
  (9 + E ^ 2 - M ^ 2) * (-39 + 4 * E ^ 4 + (12 - 8 * M ^ 2) * E ^ 2 + 4 * M ^ 2 * (M ^ 2 - 3))
theorem spinC1_def (E M : ℝ) : spinC1 E M = (9 + E ^ 2 - M ^ 2) *
    (-39 + 4 * E ^ 4 + (12 - 8 * M ^ 2) * E ^ 2 + 4 * M ^ 2 * (M ^ 2 - 3)) := (rfl)

/-- Constant `C₂` of Eq. `(C2)` in Eq. `(20)`. -/
noncomputable def spinC2 (E M : ℝ) : ℝ :=
  4 * (169 + 4 * E ^ 6 + 131 * M ^ 2 - 12 * E ^ 4 * M ^ 2 - 4 * M ^ 6 +
    E ^ 2 * (-131 + 12 * M ^ 4))
theorem spinC2_def (E M : ℝ) : spinC2 E M =
    4 * (169 + 4 * E ^ 6 + 131 * M ^ 2 - 12 * E ^ 4 * M ^ 2 - 4 * M ^ 6 +
      E ^ 2 * (-131 + 12 * M ^ 4)) := (rfl)

/-- Constant `C₃` of Eq. `(C3)` in Eq. `(20)`. -/
noncomputable def spinC3 (E M : ℝ) : ℝ :=
  4 * (81 + 4 * E ^ 6 + 43 * M ^ 2 + 16 * M ^ 4 - 4 * M ^ 6 +
    4 * E ^ 4 * (4 - 3 * M ^ 2) + E ^ 2 * (-43 - 32 * M ^ 2 + 12 * M ^ 4))
theorem spinC3_def (E M : ℝ) : spinC3 E M =
    4 * (81 + 4 * E ^ 6 + 43 * M ^ 2 + 16 * M ^ 4 - 4 * M ^ 6 +
      4 * E ^ 4 * (4 - 3 * M ^ 2) + E ^ 2 * (-43 - 32 * M ^ 2 + 12 * M ^ 4)) := (rfl)

/-- Corrected effective upper-component potential of Eq. `(20)` (with `spinDenom E M r ^ 2` in
term 3 and `spinDenom E M r` in term 4). -/
noncomputable def spinUpperPot (E M r : ℝ) : ℝ :=
  -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
    3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) / spinDenom E M r ^ 2 +
    2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
      6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) / spinDenom E M r
theorem spinUpperPot_def (E M : ℝ) : spinUpperPot E M = fun r ↦
    -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
      3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) / spinDenom E M r ^ 2 +
      2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
        6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) / spinDenom E M r := (rfl)
@[simp, grind =]
theorem spinUpperPot_apply (E M r : ℝ) : spinUpperPot E M r =
    -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
      3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) / spinDenom E M r ^ 2 +
      2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
        6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) / spinDenom E M r := (rfl)

/-- Verification of Eq. `(20)`: evaluating `spinSymmUpperOp` at `(spinPotential E M,
spinTensor k E M)` yields `-F'' + spinUpperPot E M * F - (E^2 - M^2) * F`. -/
theorem spinSymmUpperOp_spinPotential_eq {k M E r : ℝ} (F : ℝ → ℝ)
    (hr : r ≠ 0) (hEM : E + M ≠ 0) (hden : spinDenom E M r ≠ 0) :
    spinSymmUpperOp k M E (spinPotential E M) (spinTensor k E M) F r =
      -deriv (deriv F) r + spinUpperPot E M r * F r - (E ^ 2 - M ^ 2) * F r := by
  let A : ℝ → ℝ := fun t ↦ 49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6
  let B : ℝ → ℝ := fun t ↦ (1 + 2 * t ^ 2) * spinDenom E M t
  let R : ℝ → ℝ := fun t ↦ -t * A t / B t
  have hcontD : Continuous (spinDenom E M) := by rw [spinDenom_def, spinDenomScaled_def]; fun_prop
  have hU_ev : spinTensor k E M =ᶠ[𝓝 r] fun t ↦ k / t + R t :=
    (hcontD.continuousAt.eventually_ne hden).mono fun t ht ↦ by
      rw [spinTensor_eq_explicit hEM ht]; dsimp only [R, A, B]; ring
  have hA' : HasDerivAt A (-52 * r + 48 * r ^ 3 + 48 * r ^ 5) r :=
    ((((hasDerivAt_const r (49 : ℝ)).fun_sub ((hasDerivAt_pow 2 r).const_mul 26)).fun_add
      ((hasDerivAt_pow 4 r).const_mul 12)).fun_add ((hasDerivAt_pow 6 r).const_mul 8)).congr_deriv
      (by ring)
  have hb : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t ^ 2) (4 * r) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_add
      ((hasDerivAt_pow 2 r).const_mul 2)).congr_deriv (by ring)
  have hD' : HasDerivAt (spinDenom E M)
      (26 * r + 24 * r ^ 5 - (E ^ 2 - M ^ 2) * (8 * r * (1 + 2 * r ^ 2))) r := by
    rw [show spinDenom E M = fun t ↦
        -9 + 13 * t ^ 2 + 4 * t ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * t ^ 2) ^ 2 from
      funext (spinDenom_eq E M)]
    exact ((((hasDerivAt_const r (-9 : ℝ)).fun_add ((hasDerivAt_pow 2 r).const_mul 13)).fun_add
      ((hasDerivAt_pow 6 r).const_mul 4)).fun_sub
      ((hb.fun_pow 2).const_mul (E ^ 2 - M ^ 2))).congr_deriv (by ring)
  have h1 : 1 + 2 * r ^ 2 ≠ 0 := by positivity
  have hR' : HasDerivAt R
      (((-1 * A r + (-r) * (-52 * r + 48 * r ^ 3 + 48 * r ^ 5)) * B r -
        (-r * A r) * (4 * r * spinDenom E M r + (1 + 2 * r ^ 2) *
          (26 * r + 24 * r ^ 5 - (E ^ 2 - M ^ 2) * (8 * r * (1 + 2 * r ^ 2))))) / B r ^ 2) r :=
    (((hasDerivAt_id' r).neg.fun_mul hA').fun_div (hb.fun_mul hD')
      (mul_ne_zero h1 hden)).congr_deriv (by simp only [Pi.neg_apply]; dsimp only [B])
  have hdU : deriv (spinTensor k E M) r = -k / r ^ 2 + deriv R r := by
    have hk' : HasDerivAt (fun t : ℝ ↦ k / t) (-k / r ^ 2) r :=
      ((hasDerivAt_inv hr).const_mul k).congr_deriv (by ring)
    rw [hU_ev.deriv_eq, hR'.deriv]
    exact (hk'.fun_add hR').deriv
  have hV_split : 2 * (E + M) * spinPotential E M r =
      -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 := by
    rw [spinPotential_apply]; field_simp [hEM, h1]; ring
  have hk_cancel : (k / r + R r) ^ 2 - 2 * k * (k / r + R r) / r + k * (k + 1) / r ^ 2 +
      (-k / r ^ 2 + deriv R r) = R r ^ 2 + deriv R r := by field_simp [hr]; ring
  have hR_eq : R r ^ 2 + deriv R r =
      3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) / spinDenom E M r ^ 2 +
      2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
        6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) / spinDenom E M r := by
    rw [hR'.deriv]; dsimp only [R, B, A]; rw [spinC1_def, spinC2_def, spinC3_def, spinDenom_eq]
    have hden' : -9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2 ≠ 0 := by
      simpa [spinDenom_eq] using hden
    field_simp [h1, hden']
    set Δ : ℝ := E ^ 2 - M ^ 2
    have hE2 : E ^ 2 = Δ + M ^ 2 := by ring
    simp only [hE2]; ring
  have hcoeff : 2 * (E + M) * spinPotential E M r + (k / r + R r) ^ 2 -
      2 * k * (k / r + R r) / r + k * (k + 1) / r ^ 2 + (-k / r ^ 2 + deriv R r) =
      spinUpperPot E M r := by
    rw [spinUpperPot_apply]; linear_combination hV_split + hk_cancel + hR_eq
  rw [spinSymmUpperOp_apply, hdU, hU_ev.eq_of_nhds]; linear_combination F r * hcoeff

/-! ### 5. Exact Spinor Solutions `(Gₙ, Fₙ)` and Joint Non-Vacuity Witnesses -/

/-- `α`-scaled lower spinor wavefunction `Gₙ(z)` associated to
`Polynomial.exceptionalHermitePolyR [1, 1] n` and `spinPotentialScaled α E M`. -/
noncomputable def spinLowerWaveScaled (N α E M : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  N * Real.sqrt |E - M - 2 * spinPotentialScaled α E M z| * Real.exp (-(α * z) ^ 2 / 2) *
    (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) / (1 + 2 * (α * z) ^ 2)
theorem spinLowerWaveScaled_def (N α E M : ℝ) (n : ℕ) : spinLowerWaveScaled N α E M n = fun z ↦
    N * Real.sqrt |E - M - 2 * spinPotentialScaled α E M z| * Real.exp (-(α * z) ^ 2 / 2) *
      (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) / (1 + 2 * (α * z) ^ 2) := (rfl)
@[simp, grind =]
theorem spinLowerWaveScaled_apply (N α E M : ℝ) (n : ℕ) (z : ℝ) :
    spinLowerWaveScaled N α E M n z =
      N * Real.sqrt |E - M - 2 * spinPotentialScaled α E M z| * Real.exp (-(α * z) ^ 2 / 2) *
        (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) /
        (1 + 2 * (α * z) ^ 2) := (rfl)

/-- Unscaled (`α = 1`) lower spinor wavefunction `Gₙ(r)`. -/
noncomputable def spinLowerWave (N E M : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  spinLowerWaveScaled N 1 E M n r
theorem spinLowerWave_def (N E M : ℝ) (n : ℕ) :
    spinLowerWave N E M n = fun r ↦ spinLowerWaveScaled N 1 E M n r := (rfl)
@[simp, grind =]
theorem spinLowerWave_apply (N E M : ℝ) (n : ℕ) (r : ℝ) :
    spinLowerWave N E M n r = spinLowerWaveScaled N 1 E M n r := (rfl)
/-- Specialization of `spinLowerWaveScaled` to `α = 1`. -/
@[simp]
theorem spinLowerWaveScaled_one (N E M : ℝ) (n : ℕ) :
    spinLowerWaveScaled N 1 E M n = spinLowerWave N E M n := (rfl)

/-- `α`-scaled upper spinor wavefunction `Fₙ(z)` reconstructed from `spinLowerWaveScaled` via
Eq. `(269)`. -/
noncomputable def spinUpperWaveScaled (N α k E M : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (deriv (spinLowerWaveScaled N α E M n) z +
    (-k / z + spinTensorScaled α k E M z) * spinLowerWaveScaled N α E M n z) /
    (M - E + 2 * spinPotentialScaled α E M z)
theorem spinUpperWaveScaled_def (N α k E M : ℝ) (n : ℕ) :
    spinUpperWaveScaled N α k E M n = fun z ↦ (deriv (spinLowerWaveScaled N α E M n) z +
      (-k / z + spinTensorScaled α k E M z) * spinLowerWaveScaled N α E M n z) /
      (M - E + 2 * spinPotentialScaled α E M z) := (rfl)
@[simp, grind =]
theorem spinUpperWaveScaled_apply (N α k E M : ℝ) (n : ℕ) (z : ℝ) :
    spinUpperWaveScaled N α k E M n z = (deriv (spinLowerWaveScaled N α E M n) z +
      (-k / z + spinTensorScaled α k E M z) * spinLowerWaveScaled N α E M n z) /
      (M - E + 2 * spinPotentialScaled α E M z) := (rfl)

/-- Unscaled (`α = 1`) upper spinor wavefunction `Fₙ(r)`. -/
noncomputable def spinUpperWave (N k E M : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  spinUpperWaveScaled N 1 k E M n r
theorem spinUpperWave_def (N k E M : ℝ) (n : ℕ) :
    spinUpperWave N k E M n = fun r ↦ spinUpperWaveScaled N 1 k E M n r := (rfl)
@[simp, grind =]
theorem spinUpperWave_apply (N k E M : ℝ) (n : ℕ) (r : ℝ) :
    spinUpperWave N k E M n r = spinUpperWaveScaled N 1 k E M n r := (rfl)

/-- Specialization of `spinUpperWaveScaled` to `α = 1`. -/
@[simp]
theorem spinUpperWaveScaled_one (N k E M : ℝ) (n : ℕ) :
    spinUpperWaveScaled N 1 k E M n = spinUpperWave N k E M n := (rfl)

/-- Local `ContDiffAt` regularity of `spinLowerWaveScaled N α E M n` whenever `E + M ≠ 0` and
`spinDenomScaled α E M z ≠ 0`. -/
theorem contDiffAt_spinLowerWaveScaled {N α E M : ℝ} {n : ℕ} {z : ℝ} {m : ℕ∞ω}
    (hEM : E + M ≠ 0) (hden : spinDenomScaled α E M z ≠ 0) :
    ContDiffAt ℝ m (spinLowerWaveScaled N α E M n) z := by
  rw [spinLowerWaveScaled_def]
  have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hD_ne : E - M - 2 * spinPotentialScaled α E M z ≠ 0 := by
    rw [sub_two_mul_spinPotentialScaled hEM]
    exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (pow_ne_zero 2 h1))
  have hsqrt := contDiffAt_sqrt_abs (contDiffAt_const.sub (contDiffAt_const.mul
    (contDiffAt_spinPotentialScaled hEM m z))) hD_ne
  have hexp : ContDiffAt ℝ m (fun t : ℝ ↦ Real.exp (-(α * t) ^ 2 / 2)) z := by fun_prop
  have hpoly : ContDiffAt ℝ m
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)) z :=
    ((contDiff_poly_eval _).contDiffAt.of_le le_top).comp z (contDiffAt_const.mul contDiffAt_id)
  exact (((contDiffAt_const.mul hsqrt).mul hexp).mul hpoly).div (by fun_prop) h1

private lemma spinSymmLowerOp_eq_neg_secondOrderLinearOp
    (k M E : ℝ) (V U G : ℝ → ℝ) (r : ℝ) :
    spinSymmLowerOp k M E V U G r =
      -ODE.secondOrderLinearOp 1 (spinBarG E M V) (spinBarH E M k V U) G r := by
  simp only [spinSymmLowerOp_apply, secondOrderLinearOp_one_apply, spinBarG_apply, spinBarH_apply]
  ring

private lemma secondOrderLinearOp_scaled_exceptionalHermite (N α : ℝ) (n : ℕ) (z : ℝ) :
    ODE.secondOrderLinearOp 1
      (fun t ↦ α * exceptionalHermiteG hermiteWronskianOneOne (α * t))
      (fun t ↦ α ^ 2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * t))
      (fun t ↦ N * (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)) z = 0 := by
  let P := fun r ↦ (Polynomial.exceptionalHermitePolyR [1, 1] n).eval r
  have h1 : ∀ t, deriv (fun s ↦ N * P (α * s)) t = N * α * deriv P (α * t) := fun t ↦ by
    have hp := (Polynomial.exceptionalHermitePolyR [1, 1] n).hasDerivAt (α * t)
    have hcomp := (hp.comp t ((hasDerivAt_id' t).const_mul α)).const_mul N
    simpa [Function.comp_def, P, hp.deriv] using hcomp.deriv.trans (by ring)
  have h2 : deriv (deriv (fun s ↦ N * P (α * s))) z = N * α ^ 2 * deriv (deriv P) (α * z) := by
    rw [show (deriv fun s ↦ N * P (α * s)) = fun t ↦ N * α * deriv P (α * t) from funext h1]
    have hp' := hasDerivAt_poly_eval_deriv (Polynomial.exceptionalHermitePolyR [1, 1] n) (α * z)
    have hd := ((hp'.comp z ((hasDerivAt_id' z).const_mul α)).const_mul (N * α)).deriv
    simp only [Function.comp_def] at hd
    rw [hd, hp'.deriv]; ring
  rw [secondOrderLinearOp_one_apply, h2, h1 z]
  have hode := exceptionalHermitePolyR_one_one_solve_ode n (α * z)
  rw [secondOrderLinearOp_one_apply] at hode
  linear_combination (N * α ^ 2) * hode

private lemma hasDerivAt_spinGaugeMfn {α E M t : ℝ} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M t ≠ 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log |E - M - 2 * spinPotentialScaled α E M s| -
        (α * s) ^ 2 / 2 - Real.log (1 + 2 * (α * s) ^ 2))
      (spinMuScaled α E M t) t := by
  have h1 : 1 + 2 * (α * t) ^ 2 ≠ 0 := by positivity
  have hVt := hasDerivAt_spinPotentialScaled (α := α) hEM t
  have hD_ne : E - M - 2 * spinPotentialScaled α E M t ≠ 0 := by
    rw [sub_two_mul_spinPotentialScaled hEM]
    exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (pow_ne_zero 2 h1))
  have hD_deriv : HasDerivAt (fun s ↦ E - M - 2 * spinPotentialScaled α E M s)
      (-2 * deriv (spinPotentialScaled α E M) t) t :=
    ((hasDerivAt_const t (E - M)).fun_sub (hVt.const_mul 2)).congr_deriv (by rw [hVt.deriv]; ring)
  have hlog1 := hasDerivAt_log_abs_half hD_deriv hD_ne
  have hz' := (hasDerivAt_id' t).const_mul α
  have hsq := (hz'.fun_pow 2).div_const 2
  have hlog2 := ((hasDerivAt_const t (1 : ℝ)).fun_add ((hz'.fun_pow 2).const_mul 2)).log h1
  refine ((hlog1.fun_sub hsq).fun_sub hlog2).congr_deriv ?_
  rw [spinMuScaled_apply]; field_simp [hD_ne, h1]; ring

private lemma spinLowerWaveScaled_eq_exp_gauge {N α E M t : ℝ} (hEM : E + M ≠ 0)
    (hden : spinDenomScaled α E M t ≠ 0) (n : ℕ) :
    spinLowerWaveScaled N α E M n t =
      Real.exp ((1 / 2 : ℝ) * Real.log |E - M - 2 * spinPotentialScaled α E M t| -
        (α * t) ^ 2 / 2 - Real.log (1 + 2 * (α * t) ^ 2)) *
      (N * (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)) := by
  have h1_pos : 0 < 1 + 2 * (α * t) ^ 2 := by positivity
  have hD_pos : 0 < |E - M - 2 * spinPotentialScaled α E M t| := by
    refine abs_pos.mpr ?_; rw [sub_two_mul_spinPotentialScaled hEM]
    exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (pow_ne_zero 2 h1_pos.ne'))
  have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log |E - M - 2 * spinPotentialScaled α E M t|) =
      Real.sqrt |E - M - 2 * spinPotentialScaled α E M t| := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD_pos, mul_comm]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log h1_pos, hexp_sqrt, spinLowerWaveScaled_apply,
    show -(α * t) ^ 2 / 2 = -((α * t) ^ 2 / 2) by ring, Real.exp_neg]
  ring

/-- The lower wavefunction `spinLowerWaveScaled N α E M n` solves the spin-symmetric lower
second-order ODE `(2)` whenever `z ≠ 0`, `E + M ≠ 0`, `spinDenomScaled α E M z ≠ 0`, and
`E^2 - M^2 = 2 α^2 (n - 2)`. -/
theorem spinSymmLowerOp_spinLowerWaveScaled_eq_zero {N α k E M : ℝ} {n : ℕ} {z : ℝ}
    (hz : z ≠ 0) (hEM : E + M ≠ 0) (hden : spinDenomScaled α E M z ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)) :
    spinSymmLowerOp k M E (spinPotentialScaled α E M) (spinTensorScaled α k E M)
      (spinLowerWaveScaled N α E M n) z = 0 := by
  let V := spinPotentialScaled α E M
  let U := spinTensorScaled α k E M
  let μ := spinMuScaled α E M
  let G := spinLowerWaveScaled N α E M n
  let G1 : ℝ → ℝ := fun t ↦ N * (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)
  let Mfn : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log |E - M - 2 * V t| - (α * t) ^ 2 / 2 - Real.log (1 + 2 * (α * t) ^ 2)
  let Ω : Set ℝ := {t | spinDenomScaled α E M t ≠ 0}
  have hΩ : IsOpen Ω := by
    have hcont : Continuous fun t ↦ spinDenomScaled α E M t := by
      rw [spinDenomScaled_def]; fun_prop
    exact hcont.isOpen_preimage {x | x ≠ 0} isOpen_ne
  have hG1_cd : ContDiffAt ℝ 2 G1 z := contDiffAt_const.mul
    (((contDiff_poly_eval _).contDiffAt.of_le le_top).comp z
      (contDiffAt_const.mul contDiffAt_id))
  have hgauge := secondOrderLinearOp_spinGauge (E := E) (mass := M) (k := k)
    (M := Mfn) (μ := μ) (V := V) (U := U) (G := G) (G1 := G1) hΩ hden
    (fun t ht ↦ hasDerivAt_spinGaugeMfn hEM ht)
    (fun t ht ↦ spinLowerWaveScaled_eq_exp_gauge hEM ht n)
    (contDiffAt_spinMuScaled hEM hden) hG1_cd
  have hcongr : ODE.secondOrderLinearOp 1 (spinGaugeG E M V μ) (spinGaugeH E M k V U μ) G1 z =
      0 := by
    dsimp only [V, U, μ]
    rw [secondOrderLinearOp_one_congr
      (g₂ := fun t ↦ α * exceptionalHermiteG hermiteWronskianOneOne (α * t))
      (h₂ := fun t ↦ α ^ 2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * t))
      (spinGaugeG_eq_exceptionalHermiteScaled α E M z)
      (spinGaugeH_eq_exceptionalHermiteScaled (k := k) hz hEM hden hE) EventuallyEq.rfl]
    exact secondOrderLinearOp_scaled_exceptionalHermite N α n z
  rw [spinSymmLowerOp_eq_neg_secondOrderLinearOp, hgauge, hcongr, mul_zero, neg_zero]

/-- Unscaled (`α = 1`) specialization of `spinSymmLowerOp_spinLowerWaveScaled_eq_zero`. -/
theorem spinSymmLowerOp_spinLowerWave_eq_zero {N k E M : ℝ} {n : ℕ} {r : ℝ}
    (hr : r ≠ 0) (hEM : E + M ≠ 0) (hden : spinDenom E M r ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2)) :
    spinSymmLowerOp k M E (spinPotential E M) (spinTensor k E M)
      (spinLowerWave N E M n) r = 0 := by
  simpa [spinPotentialScaled_one, spinTensorScaled_one, spinLowerWaveScaled_one] using
    spinSymmLowerOp_spinLowerWaveScaled_eq_zero (N := N) (α := 1) (k := k) hr hEM
      (by simpa [spinDenom_apply] using hden) (by simpa using hE)

/-- The exact spinor `(spinUpperWaveScaled N α k E M n, spinLowerWaveScaled N α E M n)` solves
the coupled spin-symmetric radial Dirac system `(268)-(269)` (`IsRadialDiracSolOn`) on `Ω`. -/
theorem isRadialDiracSolOn_spinWaveScaled {N α k E M : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ0 : ∀ z ∈ Ω, z ≠ 0) (hEM : E + M ≠ 0)
    (hden : ∀ z ∈ Ω, spinDenomScaled α E M z ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)) :
    IsRadialDiracSolOn k M E (spinPotentialScaled α E M) (spinPotentialScaled α E M)
      (spinTensorScaled α k E M) (spinUpperWaveScaled N α k E M n)
      (spinLowerWaveScaled N α E M n) Ω := by
  have hD : ∀ z ∈ Ω, M - E + 2 * spinPotentialScaled α E M z ≠ 0 := fun z hz ↦ by
    rw [sub_add_two_mul_spinPotentialScaled hEM]
    have h1 : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
    exact div_ne_zero (hden z hz) (mul_ne_zero hEM (pow_ne_zero 2 h1))
  have hU : ∀ z ∈ Ω, DifferentiableAt ℝ (spinTensorScaled α k E M) z := fun z hz ↦ by
    rw [spinTensorScaled_def]
    exact ((differentiableAt_inv (hΩ0 z hz)).const_mul k).add
      ((contDiffAt_spinRatioScaled (m := 1) hEM (hden z hz)).differentiableAt (by norm_num))
  exact dirac_of_spinSymm_lower_ode hΩ0 hD
    (fun z _ ↦ (hasDerivAt_spinPotentialScaled hEM z).differentiableAt) hU
    (fun z hz ↦ contDiffAt_spinLowerWaveScaled hEM (hden z hz))
    (fun z hz ↦ spinSymmLowerOp_spinLowerWaveScaled_eq_zero (hΩ0 z hz) hEM (hden z hz) hE)

/-- Unscaled (`α = 1`) specialization of `isRadialDiracSolOn_spinWaveScaled`:
`(spinUpperWave, spinLowerWave)` solves the coupled radial Dirac system on `Ω`. -/
theorem isRadialDiracSolOn_spinWave {N k E M : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ0 : ∀ r ∈ Ω, r ≠ 0) (hEM : E + M ≠ 0) (hden : ∀ r ∈ Ω, spinDenom E M r ≠ 0)
    (hE : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2)) :
    IsRadialDiracSolOn k M E (spinPotential E M) (spinPotential E M)
      (spinTensor k E M) (spinUpperWave N k E M n) (spinLowerWave N E M n) Ω := by
  simpa [spinPotentialScaled_one, spinTensorScaled_one, spinUpperWaveScaled_one,
    spinLowerWaveScaled_one] using
    isRadialDiracSolOn_spinWaveScaled (N := N) (α := 1) (k := k) hΩ0 hEM
      (fun r hr ↦ by simpa [spinDenom_apply] using hden r hr) (by simpa using hE)

/-- Upper spin-symmetric second-order ODE `(0010)` for `spinUpperWave` on an open domain `Ω`. -/
theorem spinSymmUpperOp_spinUpperWave_eq_zero {N k E M : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hΩ0 : ∀ r ∈ Ω, r ≠ 0) (hEM : E + M ≠ 0)
    (hden : ∀ r ∈ Ω, spinDenom E M r ≠ 0) (hE : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2))
    {r : ℝ} (hr : r ∈ Ω) :
    spinSymmUpperOp k M E (spinPotential E M) (spinTensor k E M)
      (spinUpperWave N k E M n) r = 0 := by
  have hsol := isRadialDiracSolOn_spinWave (N := N) (k := k) hΩ0 hEM hden hE
  have hU : DifferentiableAt ℝ (spinTensor k E M) r := by
    rw [← spinTensorScaled_one, spinTensorScaled_def]
    exact ((differentiableAt_inv (hΩ0 r hr)).const_mul k).add
      ((contDiffAt_spinRatioScaled (m := 1) hEM
        (by simpa [spinDenom_apply] using hden r hr)).differentiableAt (by norm_num))
  exact (spinSymm_upper_ode_of_dirac hΩ hsol hr (hΩ0 r hr) hU).2

/-- Upper spin-symmetric ODE `(20)` for `spinUpperWave` in terms of `spinUpperPot E M`. -/
theorem spinSymm_upper_ode_spinUpperWave_eq_zero {N k E M : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hΩ0 : ∀ r ∈ Ω, r ≠ 0) (hEM : E + M ≠ 0)
    (hden : ∀ r ∈ Ω, spinDenom E M r ≠ 0) (hE : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2))
    {r : ℝ} (hr : r ∈ Ω) :
    -deriv (deriv (spinUpperWave N k E M n)) r +
      spinUpperPot E M r * spinUpperWave N k E M n r -
      (E ^ 2 - M ^ 2) * spinUpperWave N k E M n r = 0 := by
  rw [← spinSymmUpperOp_spinPotential_eq _ (hΩ0 r hr) hEM (hden r hr)]
  exact spinSymmUpperOp_spinUpperWave_eq_zero hΩ hΩ0 hEM hden hE hr

private lemma spinDenom_neg_of_Ioo {E M r : ℝ} (hΔ : 2 ≤ E ^ 2 - M ^ 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : spinDenom E M r < 0 := by
  rw [spinDenom_eq]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr4_nonneg : 0 ≤ r ^ 4 := by positivity
  have hr6_lt : r ^ 6 < 1 := by nlinarith [hr2_pos, hr2_lt]
  have hmul : 2 * (1 + 2 * r ^ 2) ^ 2 ≤ (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hΔ (sq_nonneg _)
  nlinarith

private lemma spinLowerWave_ne_zero_of_eval_ne_zero {E M r : ℝ} {n : ℕ}
    (hEM : E + M ≠ 0) (hden : spinDenom E M r ≠ 0)
    (hpoly : (Polynomial.exceptionalHermitePolyR [1, 1] n).eval r ≠ 0) :
    spinLowerWave 1 E M n r ≠ 0 := by
  rw [spinLowerWave_apply, spinLowerWaveScaled_apply, one_mul, spinPotentialScaled_one, one_mul]
  have hD_ne : E - M - 2 * spinPotential E M r ≠ 0 := by
    rw [sub_two_mul_spinPotential hEM]
    exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (pow_ne_zero 2 (by positivity)))
  have hs := (Real.sqrt_pos.mpr (abs_pos.mpr hD_ne)).ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs (Real.exp_ne_zero _)) hpoly) (by positivity)

/-- Joint non-vacuity witness for `n = 0`, `M = 5/2`, `E = 3/2`, `k = 1`, `N = 1` on `Ioo (1/2) 1`:
`spinDenom (3/2) (5/2) r > 0`, `(F₀, G₀)` solves `IsRadialDiracSolOn`, and `G₀(r) ≠ 0` everywhere on
`(1/2, 1)` (showing `n = 0` gives a non-degenerate Dirac solution whenever `M^2 > 4`). -/
theorem spinWave_zero_witness :
    IsRadialDiracSolOn 1 (5 / 2) (3 / 2) (spinPotential (3 / 2) (5 / 2))
      (spinPotential (3 / 2) (5 / 2)) (spinTensor 1 (3 / 2) (5 / 2))
      (spinUpperWave 1 1 (3 / 2) (5 / 2) 0) (spinLowerWave 1 (3 / 2) (5 / 2) 0)
      (Set.Ioo (1 / 2) 1) ∧
      ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, spinLowerWave 1 (3 / 2) (5 / 2) 0 r ≠ 0 := by
  have hden : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, spinDenom (3 / 2) (5 / 2) r ≠ 0 := fun r hr ↦ by
    rw [spinDenom_eq]
    have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hr6 : 0 ≤ r ^ 6 := by positivity
    linarith [show -9 + 13 * r ^ 2 + 4 * r ^ 6 - ((3 / 2 : ℝ) ^ 2 - (5 / 2) ^ 2) *
        (1 + 2 * r ^ 2) ^ 2 = 4 * r ^ 6 + 16 * r ^ 4 + 29 * r ^ 2 - 5 by ring]
  have hsol := isRadialDiracSolOn_spinWave (N := 1) (k := 1) (E := 3 / 2) (M := 5 / 2) (n := 0)
    (fun _ (hr : _ ∈ Set.Ioo (1 / 2 : ℝ) 1) ↦ by linarith [hr.1]) (by norm_num) hden
    (by norm_num)
  have hpoly0 : ∀ r : ℝ, (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r = 16 := fun r ↦ by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_zero]
    simp
  exact ⟨hsol, fun r hr ↦ spinLowerWave_ne_zero_of_eval_ne_zero (by norm_num) (hden r hr)
    (by rw [hpoly0]; norm_num)⟩

/-- Joint non-vacuity witness for `n = 3`, `M = 1/2`, `E = 3/2`, `k = 1`, `N = 1` on `Ioo 0 1`:
`spinDenom (3/2) (1/2) r < 0`, `(F₃, G₃)` solves `IsRadialDiracSolOn`, `G₃(r) ≠ 0` everywhere on
`(0, 1)`, and `F₃(1/2) ≠ 0`. -/
theorem spinWave_three_witness :
    IsRadialDiracSolOn 1 (1 / 2) (3 / 2) (spinPotential (3 / 2) (1 / 2))
      (spinPotential (3 / 2) (1 / 2)) (spinTensor 1 (3 / 2) (1 / 2))
      (spinUpperWave 1 1 (3 / 2) (1 / 2) 3) (spinLowerWave 1 (3 / 2) (1 / 2) 3)
      (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, spinLowerWave 1 (3 / 2) (1 / 2) 3 r ≠ 0) ∧
      spinUpperWave 1 1 (3 / 2) (1 / 2) 3 (1 / 2) ≠ 0 := by
  have hden : ∀ r ∈ Set.Ioo (0 : ℝ) 1, spinDenom (3 / 2) (1 / 2) r ≠ 0 := fun r hr ↦
    (spinDenom_neg_of_Ioo (by norm_num) hr).ne
  have hsol := isRadialDiracSolOn_spinWave (N := 1) (k := 1) (E := 3 / 2) (M := 1 / 2) (n := 3)
    (fun _ (hr : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hr.1.ne') (by norm_num) hden (by norm_num)
  have hpoly3 : ∀ r : ℝ,
      (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r = 128 * r ^ 3 + 192 * r := fun r ↦ by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨hsol, fun r hr ↦ spinLowerWave_ne_zero_of_eval_ne_zero (by norm_num) (hden r hr)
    (by rw [hpoly3]; nlinarith [hr.1, sq_nonneg r]), ?_⟩
  let Mfn : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log |(3 / 2 : ℝ) - 1 / 2 - 2 * spinPotentialScaled 1 (3 / 2) (1 / 2) t| -
      (1 * t) ^ 2 / 2 - Real.log (1 + 2 * (1 * t) ^ 2)
  let P : ℝ → ℝ := fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval (1 * t)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hG_ev : spinLowerWave 1 (3 / 2) (1 / 2) 3 =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t ↦ Real.exp (Mfn t) * P t := by
    filter_upwards [isOpen_Ioo.mem_nhds hhalf_mem] with t ht
    simpa [spinLowerWave_apply, Mfn, P] using
      spinLowerWaveScaled_eq_exp_gauge (N := 1) (α := 1) (E := 3 / 2) (M := 1 / 2)
        (by norm_num) (by simpa [spinDenom_apply] using hden t ht) 3
  have hMfn' := hasDerivAt_spinGaugeMfn (α := 1) (E := 3 / 2) (M := 1 / 2) (t := 1 / 2)
    (by norm_num) (by simpa [spinDenom_apply] using hden (1 / 2) hhalf_mem)
  have hP' : HasDerivAt P 288 (1 / 2) := by
    rw [show P = fun t : ℝ ↦ 128 * t ^ 3 + 192 * t from funext fun t ↦ by simp [P, hpoly3]]
    exact (((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul 128).fun_add
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 192)).congr_deriv (by norm_num)
  have hG' : deriv (spinLowerWave 1 (3 / 2) (1 / 2) 3) (1 / 2) =
      Real.exp (Mfn (1 / 2)) * (spinMu (3 / 2) (1 / 2) (1 / 2) * P (1 / 2) + 288) := by
    have hprod := hMfn'.exp.fun_mul hP'
    rw [hG_ev.deriv_eq, hprod.deriv, spinMuScaled_one]; ring
  have hD_ne : (1 / 2 : ℝ) - 3 / 2 + 2 * spinPotential (3 / 2) (1 / 2) (1 / 2) ≠ 0 := by
    rw [sub_add_two_mul_spinPotential (by norm_num)]
    exact div_ne_zero (hden (1 / 2) hhalf_mem) (by norm_num)
  have hP_val : P (1 / 2) = 112 := by simp [P, hpoly3]; norm_num
  have hnum : spinMu (3 / 2) (1 / 2) (1 / 2) * P (1 / 2) + 288 +
      (-1 / (1 / 2 : ℝ) + spinTensor 1 (3 / 2) (1 / 2) (1 / 2)) * P (1 / 2) = 248 / 3 := by
    rw [spinMu_apply, spinTensor_apply, hP_val]; norm_num; ring
  rw [spinUpperWave_apply, spinUpperWaveScaled_apply, spinLowerWaveScaled_one, hG',
    hG_ev.eq_of_nhds, spinTensorScaled_one, spinPotentialScaled_one]
  rw [show Real.exp (Mfn (1 / 2)) * (spinMu (3 / 2) (1 / 2) (1 / 2) * P (1 / 2) + 288) +
      (-1 / (1 / 2) + spinTensor 1 (3 / 2) (1 / 2) (1 / 2)) *
        (Real.exp (Mfn (1 / 2)) * P (1 / 2)) =
      Real.exp (Mfn (1 / 2)) * (248 / 3) by linear_combination Real.exp (Mfn (1 / 2)) * hnum]
  exact div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by norm_num)) hD_ne

/-- Joint non-vacuity witness for `n = 4`, `M = 3/2`, `E = 5/2`, `k = 1`, `N = 1` on `Ioo 0 1`:
`spinDenom (5/2) (3/2) r < 0`, `(F₄, G₄)` solves `IsRadialDiracSolOn` on `(0, 1)`, and `G₄(r) ≠ 0`
on `(1/2, 1)` (while the degree-4 polynomial `768 r^4 + 768 r^2 - 192` has a radial node at
`r = √((√2 - 1) / 2) ∈ (0, 1)`). -/
theorem spinWave_four_witness :
    IsRadialDiracSolOn 1 (3 / 2) (5 / 2) (spinPotential (5 / 2) (3 / 2))
      (spinPotential (5 / 2) (3 / 2)) (spinTensor 1 (5 / 2) (3 / 2))
      (spinUpperWave 1 1 (5 / 2) (3 / 2) 4) (spinLowerWave 1 (5 / 2) (3 / 2) 4)
      (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, spinLowerWave 1 (5 / 2) (3 / 2) 4 r ≠ 0) ∧
      spinLowerWave 1 (5 / 2) (3 / 2) 4 (1 / 2) ≠ 0 := by
  have hden : ∀ r ∈ Set.Ioo (0 : ℝ) 1, spinDenom (5 / 2) (3 / 2) r ≠ 0 := fun r hr ↦
    (spinDenom_neg_of_Ioo (by norm_num) hr).ne
  have hsol := isRadialDiracSolOn_spinWave (N := 1) (k := 1) (E := 5 / 2) (M := 3 / 2) (n := 4)
    (fun _ (hr : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hr.1.ne') (by norm_num) hden (by norm_num)
  have hpoly4 : ∀ r : ℝ, (Polynomial.exceptionalHermitePolyR [1, 1] 4).eval r =
      768 * r ^ 4 + 768 * r ^ 2 - 192 := fun r ↦ by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_four]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨hsol, fun r hr ↦ spinLowerWave_ne_zero_of_eval_ne_zero (by norm_num)
    (hden r ⟨by linarith [hr.1], hr.2⟩) ?_,
    spinLowerWave_ne_zero_of_eval_ne_zero (by norm_num)
      (hden (1 / 2) (by constructor <;> norm_num)) (by rw [hpoly4]; norm_num)⟩
  rw [hpoly4]
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
  have hr4 : (1 / 16 : ℝ) < r ^ 4 := by nlinarith
  linarith

end Papers.arxiv_2107_13644

end
