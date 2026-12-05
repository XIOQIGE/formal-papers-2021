module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Coefficients of the inverse of functions for the subclass of the class U(\lambda)",
   arXiv:2104.11588 (arXiv:2104.11588v1, 2021-04-22), https://arxiv.org/abs/2104.11588.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Papers.arxiv_2104_11588.Defs
public import Papers.arxiv_2104_11588.InverseCoeffs

/-!
# Extremal Functions, Exact Inverse Coefficients, and Interior Subordination Witnesses

Establishes (under standard Lean axioms) the analytic, membership, subordination, and
Taylor/inverse-coefficient properties of the extremal family
$f_\lambda(z) = z / ((1 - z)(1 - \lambda z))$ (`extremalUFun`) and its specialization at
$\lambda = 1$ to the Koebe function (`Complex.koebeFun`), together with the genuine interior
witness `interiorSubordExample` and a formal check of the algebraic simplification discrepancy on
line 205 of `main.tex` (`arXiv:2104.11588`, `arXiv:2104.11588v1`,
dated `2021-04-22`).

## Main declarations

- `Papers.arxiv_2104_11588.isNormalizedAnalytic_extremalUFun`,
  `Papers.arxiv_2104_11588.inv_dslope_sq_mul_deriv_sub_one_extremalUFun`,
  `Papers.arxiv_2104_11588.isUClass_extremalUFun`,
  `Papers.arxiv_2104_11588.isSubordinate_dslope_extremalUFun`: normalized analyticity,
  $\mathcal{U}(\lambda)$ differential identity and membership, and subordination for `extremalUFun`.
- `Papers.arxiv_2104_11588.taylorCoeffZero_extremalUFun`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_extremalUFun`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_koebeFun`: exact Taylor and inverse Taylor coefficients
  up to order `4` for `extremalUFun` and `Complex.koebeFun`.
- `Papers.arxiv_2104_11588.interiorSubordExample`,
  `Papers.arxiv_2104_11588.interiorSubordExample_def`,
  `Papers.arxiv_2104_11588.interiorSubordExample_apply`,
  `Papers.arxiv_2104_11588.interiorSubordExample_zero`,
  `Papers.arxiv_2104_11588.isNormalizedAnalytic_interiorSubordExample`,
  `Papers.arxiv_2104_11588.isUClass_interiorSubordExample`,
  `Papers.arxiv_2104_11588.isSubordinate_dslope_interiorSubordExample`,
  `Papers.arxiv_2104_11588.interiorSubordExample_schwarz_quad_ne_lam`: genuine interior witness
  with $|c_1| = 1 / 2$ showing `(1 + \lambda)(1 - |c_1|^2) + \lambda |c_1|^2 \ne \lambda`.

## Source correspondence

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`):

- Line 205 (proof-step algebraic simplification):
  `interiorSubordExample`, `interiorSubordExample_def`, `interiorSubordExample_apply`,
  `interiorSubordExample_zero`, `isNormalizedAnalytic_interiorSubordExample`,
  `isUClass_interiorSubordExample`, `isSubordinate_dslope_interiorSubordExample`,
  `interiorSubordExample_schwarz_quad_ne_lam`.
- `` and lines 230–241 (extremal family $f_\lambda$ and Koebe inverse):
  `isNormalizedAnalytic_extremalUFun`, `inv_dslope_sq_mul_deriv_sub_one_extremalUFun`,
  `isUClass_extremalUFun`, `isSubordinate_dslope_extremalUFun`, `taylorCoeffZero_extremalUFun`,
  `invTaylorCoeff_extremalUFun`, `invTaylorCoeff_koebeFun`.

## Formalization Notes

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`), line 205 states
`(1 + \lambda)(1 - |c_1|^2) + \lambda |c_1|^2 = \lambda` inside the proof bound for `t`; the
left-hand side simplifies to `1 + \lambda - |c_1|^2` and differs from `\lambda` whenever
`|c_1| < 1` (witnessed by `interiorSubordExample_schwarz_quad_ne_lam`). This is a proof-step
statement discrepancy only: the bound `|(1 + \lambda) c_2 - \lambda c_1^2| \le \lambda` itself
holds for all subordinated `f \in \mathcal{U}(\lambda)` via ``.
-/

public section

namespace Papers.arxiv_2104_11588

open Complex Filter Metric Set Topology

/-! ### Private scaled-kernel helper for `extremalUFun` and `interiorSubordExample` -/

private lemma scaledUFun_hasDerivAt {a : ℂ} (ha : ‖a‖ ≤ 1) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - a * z) * (1 - (lam : ℂ) * (a * z)) ≠ 0 ∧
      HasDerivAt (fun w : ℂ ↦ w / ((1 - a * w) * (1 - (lam : ℂ) * (a * w))))
        ((1 - (lam : ℂ) * (a * z) ^ 2) / ((1 - a * z) * (1 - (lam : ℂ) * (a * z))) ^ 2) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have haz : ‖a * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt hz1
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlam0]
    exact hlam1
  have hlamaz : ‖(lam : ℂ) * (a * z)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hlam_norm).trans_lt haz
  have hne1 : 1 - a * z ≠ 0 := fun h ↦ by
    have heq1 : ‖(1 : ℂ)‖ = ‖a * z‖ := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one] at heq1
    linarith
  have hne2 : 1 - (lam : ℂ) * (a * z) ≠ 0 := fun h ↦ by
    have heq1 : ‖(1 : ℂ)‖ = ‖(lam : ℂ) * (a * z)‖ := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one] at heq1
    linarith
  have hden_ne : (1 - a * z) * (1 - (lam : ℂ) * (a * z)) ≠ 0 := mul_ne_zero hne1 hne2
  have hd_az : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
    simpa using (hasDerivAt_id' z).const_mul a
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) z := by
    simpa using hd_az.const_sub (1 : ℂ)
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - (lam : ℂ) * (a * w)) (-(lam : ℂ) * a) z := by
    simpa using ((hd_az.const_mul (lam : ℂ)).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ (1 - a * w) * (1 - (lam : ℂ) * (a * w)))
      ((-a) * (1 - (lam : ℂ) * (a * z)) + (1 - a * z) * (-(lam : ℂ) * a)) z :=
    hd1.fun_mul hd2
  refine ⟨hden_ne, ((hasDerivAt_id' z).fun_div hden hden_ne).congr_deriv ?_⟩
  have hnum :
      1 * ((1 - a * z) * (1 - (lam : ℂ) * (a * z))) -
          z * ((-a) * (1 - (lam : ℂ) * (a * z)) + (1 - a * z) * (-(lam : ℂ) * a)) =
        1 - (lam : ℂ) * (a * z) ^ 2 := by
    ring
  rw [hnum]

private lemma scaledUFun_properties {a : ℂ} (ha : ‖a‖ ≤ 1) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / ((1 - a * z) * (1 - (lam : ℂ) * (a * z)))
    IsNormalizedAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope g 0 z = ((1 - a * z) * (1 - (lam : ℂ) * (a * z)))⁻¹) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (dslope g 0 z)⁻¹ ^ 2 * deriv g z - 1 = -(lam : ℂ) * (a * z) ^ 2) ∧
      IsSubordinate (dslope g 0) (uSubordTarget (lam : ℂ)) := by
  intro g
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := fun z hz ↦
    (scaledUFun_hasDerivAt ha hlam0 hlam1 hz).2.differentiableAt.differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : deriv g 0 = 1 := by
    have hd := (scaledUFun_hasDerivAt ha hlam0 hlam1 h0).2.deriv
    simpa using hd
  have hg_norm : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr ⟨hg_diff, hg0, hdg0⟩
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope g 0 z = ((1 - a * z) * (1 - (lam : ℂ) * (a * z)))⁻¹ := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same, hdg0]
    · rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero]
      dsimp only [g]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hz0, one_mul]
  have hid : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope g 0 z)⁻¹ ^ 2 * deriv g z - 1 = -(lam : ℂ) * (a * z) ^ 2 := by
    intro z hz
    obtain ⟨hden_ne, hderiv⟩ := scaledUFun_hasDerivAt ha hlam0 hlam1 hz
    rw [hdslope z hz, inv_inv, hderiv.deriv,
      mul_div_cancel₀ _ (pow_ne_zero 2 hden_ne)]
    ring
  have hω : IsSchwarzMap (fun z ↦ a * z) := by
    rw [isSchwarzMap_iff]
    refine ⟨(differentiableOn_const a).mul differentiableOn_id, fun z hz ↦ ?_, mul_zero a⟩
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)
  have hsub : IsSubordinate (dslope g 0) (uSubordTarget (lam : ℂ)) :=
    isSubordinate_uSubordTarget_iff_exists_schwarz.mpr ⟨fun z ↦ a * z, hω, hdslope⟩
  exact ⟨hg_norm, hdslope, hid, hsub⟩

private lemma scaledUFun_isUClass {a : ℂ} (ha : ‖a‖ ≤ 1) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsUClass lam (fun z ↦ z / ((1 - a * z) * (1 - (lam : ℂ) * (a * z)))) := by
  let g : ℂ → ℂ := fun z ↦ z / ((1 - a * z) * (1 - (lam : ℂ) * (a * z)))
  obtain ⟨hg_norm, hdslope, hid, _⟩ := scaledUFun_properties ha hlam0.le hlam1
  refine isUClass_iff.mpr ⟨hg_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hdslope z hz]
    exact inv_ne_zero (scaledUFun_hasDerivAt ha hlam0.le hlam1 hz).1
  · rw [hid z hz, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam0.le, norm_pow,
      norm_mul]
    have hlt1 : ‖a‖ * ‖z‖ < 1 :=
      (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)
    have hsq : (‖a‖ * ‖z‖) ^ 2 < 1 := by
      have hnn : 0 ≤ ‖a‖ * ‖z‖ := mul_nonneg (norm_nonneg a) (norm_nonneg z)
      nlinarith
    simpa [mul_one] using mul_lt_mul_of_pos_left hsq hlam0

/-! ### Extremal family `extremalUFun` and Koebe inverse coefficients -/

section ExtremalFunProps

private lemma extremalUFun_eq_scaled (lam : ℝ) :
    extremalUFun lam =
      fun z : ℂ ↦ z / ((1 - (1 : ℂ) * z) * (1 - (lam : ℂ) * ((1 : ℂ) * z))) := by
  ext z
  simp [extremalUFun_apply]

/-- For `0 ≤ lam` and `lam ≤ 1`, the extremal function `extremalUFun lam` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_extremalUFun {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsNormalizedAnalytic (extremalUFun lam) := by
  rw [extremalUFun_eq_scaled]
  exact (scaledUFun_properties (a := (1 : ℂ)) (by simp) hlam0 hlam1).1

/-- Exact $\mathcal{U}(\lambda)$ differential identity for `extremalUFun lam` on
`Metric.ball (0 : ℂ) 1`. -/
theorem inv_dslope_sq_mul_deriv_sub_one_extremalUFun {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope (extremalUFun lam) 0 z)⁻¹ ^ 2 * deriv (extremalUFun lam) z - 1 =
      -(lam : ℂ) * z ^ 2 := by
  rw [extremalUFun_eq_scaled]
  simpa using (scaledUFun_properties (a := (1 : ℂ)) (by simp) hlam0 hlam1).2.2.1 z hz

/-- For `0 < lam` and `lam ≤ 1`, `extremalUFun lam` belongs to `IsUClass lam`. -/
theorem isUClass_extremalUFun {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsUClass lam (extremalUFun lam) := by
  rw [extremalUFun_eq_scaled]
  exact scaledUFun_isUClass (a := (1 : ℂ)) (by simp) hlam0 hlam1

/-- For `0 ≤ lam` and `lam ≤ 1`, the origin difference quotient `dslope (extremalUFun lam) 0` is
subordinate to `uSubordTarget (lam : ℂ)`. -/
theorem isSubordinate_dslope_extremalUFun {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsSubordinate (dslope (extremalUFun lam) 0) (uSubordTarget (lam : ℂ)) := by
  rw [extremalUFun_eq_scaled]
  exact (scaledUFun_properties (a := (1 : ℂ)) (by simp) hlam0 hlam1).2.2.2

/-- Exact second, third, and fourth Taylor coefficients at `0` of `extremalUFun lam` for
`0 ≤ lam ≤ 1`. -/
theorem taylorCoeffZero_extremalUFun {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    taylorCoeffZero (extremalUFun lam) 2 = 1 + (lam : ℂ) ∧
      taylorCoeffZero (extremalUFun lam) 3 = 1 + (lam : ℂ) + (lam : ℂ) ^ 2 ∧
      taylorCoeffZero (extremalUFun lam) 4 = 1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 := by
  have hcomp := taylorCoeffZero_eq_of_dslope_eq_inv_one_sub_mul hlam0 hlam1
    (isNormalizedAnalytic_extremalUFun hlam0 hlam1) isSchwarzMap_id
    (fun z hz ↦ dslope_extremalUFun_eq hlam0 hlam1 hz)
  have hid1 : taylorCoeffZero (id : ℂ → ℂ) 1 = 1 := by simp [taylorCoeffZero_one]
  have hid2 : taylorCoeffZero (id : ℂ → ℂ) 2 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_one]
    have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    simp [hd]
  have hid3 : taylorCoeffZero (id : ℂ → ℂ) 3 = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
    have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    simp [hd]
  rw [hid1, hid2, hid3] at hcomp
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hcomp.1
  · linear_combination hcomp.2.1
  · linear_combination hcomp.2.2

/-- Exact second, third, and fourth inverse Taylor coefficients at `0` of `extremalUFun lam` for
`0 ≤ lam ≤ 1`. -/
theorem invTaylorCoeff_extremalUFun {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    invTaylorCoeff (extremalUFun lam) 2 = -(1 + (lam : ℂ)) ∧
      invTaylorCoeff (extremalUFun lam) 3 = 1 + 3 * (lam : ℂ) + (lam : ℂ) ^ 2 ∧
      invTaylorCoeff (extremalUFun lam) 4 =
        -(1 + (lam : ℂ)) * (1 + 5 * (lam : ℂ) + (lam : ℂ) ^ 2) := by
  have hf := isNormalizedAnalytic_extremalUFun hlam0 hlam1
  have hs := hf.localInvZero_spec
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_extremalUFun hlam0 hlam1
  rw [invTaylorCoeff_def, invTaylorCoeff_def, invTaylorCoeff_def]
  rw [taylorCoeffZero_localInv_two hf hs, taylorCoeffZero_localInv_three hf hs,
    taylorCoeffZero_localInv_four hf hs, ha2, ha3, ha4]
  refine ⟨rfl, by ring, by ring⟩

/-- Exact second, third, and fourth inverse Taylor coefficients at `0` of the Koebe function
`Complex.koebeFun`. -/
theorem invTaylorCoeff_koebeFun :
    invTaylorCoeff koebeFun 2 = -2 ∧
      invTaylorCoeff koebeFun 3 = 5 ∧
      invTaylorCoeff koebeFun 4 = -14 := by
  rw [← extremalUFun_one_eq_koebeFun]
  obtain ⟨h2, h3, h4⟩ := invTaylorCoeff_extremalUFun zero_le_one le_rfl
  rw [h2, h3, h4]
  norm_num

end ExtremalFunProps

/-! ### Genuine interior witness and Schwarz quadratic combination check -/

section InteriorWitness

/-- Genuine interior subordination witness `z / ((1 - z / 2) * (1 - lam * (z / 2)))` with
Schwarz-function linear coefficient `c₁ = 1 / 2`. -/
noncomputable def interiorSubordExample (lam : ℝ) (z : ℂ) : ℂ :=
  z / ((1 - z / 2) * (1 - (lam : ℂ) * (z / 2)))

/-- Definitional formula for `interiorSubordExample lam` as a function `ℂ → ℂ`. -/
theorem interiorSubordExample_def (lam : ℝ) :
    interiorSubordExample lam = fun z : ℂ ↦ z / ((1 - z / 2) * (1 - (lam : ℂ) * (z / 2))) := by
  rfl

/-- Pointwise evaluation formula for `interiorSubordExample`. -/
@[simp, grind =]
theorem interiorSubordExample_apply (lam : ℝ) (z : ℂ) :
    interiorSubordExample lam z = z / ((1 - z / 2) * (1 - (lam : ℂ) * (z / 2))) := by
  rfl

/-- `interiorSubordExample lam` vanishes at the origin. -/
theorem interiorSubordExample_zero (lam : ℝ) : interiorSubordExample lam 0 = 0 := by
  simp

private lemma interiorSubordExample_eq_scaled (lam : ℝ) :
    interiorSubordExample lam =
      fun z : ℂ ↦ z / ((1 - (1 / 2 : ℂ) * z) * (1 - (lam : ℂ) * ((1 / 2 : ℂ) * z))) := by
  ext z
  simp [interiorSubordExample_apply, div_eq_mul_inv, mul_comm]

/-- For `0 ≤ lam` and `lam ≤ 1`, `interiorSubordExample lam` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_interiorSubordExample {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsNormalizedAnalytic (interiorSubordExample lam) := by
  rw [interiorSubordExample_eq_scaled]
  exact (scaledUFun_properties (a := (1 / 2 : ℂ)) (by norm_num) hlam0 hlam1).1

/-- For `0 < lam` and `lam ≤ 1`, `interiorSubordExample lam` belongs to `IsUClass lam`. -/
theorem isUClass_interiorSubordExample {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsUClass lam (interiorSubordExample lam) := by
  rw [interiorSubordExample_eq_scaled]
  exact scaledUFun_isUClass (a := (1 / 2 : ℂ)) (by norm_num) hlam0 hlam1

/-- For `0 ≤ lam` and `lam ≤ 1`, `dslope (interiorSubordExample lam) 0` is subordinate to
`uSubordTarget (lam : ℂ)`. -/
theorem isSubordinate_dslope_interiorSubordExample {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsSubordinate (dslope (interiorSubordExample lam) 0) (uSubordTarget (lam : ℂ)) := by
  rw [interiorSubordExample_eq_scaled]
  exact (scaledUFun_properties (a := (1 / 2 : ℂ)) (by norm_num) hlam0 hlam1).2.2.2

/-- Interior subordination witness showing that for every `0 < lam ≤ 1`, there exist `f` and `ω`
satisfying `IsUClass lam f`, `IsSchwarzMap ω`, and
`dslope f 0 z = ((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1` for which
`(1 + lam) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) + lam * ‖taylorCoeffZero ω 1‖ ^ 2 ≠ lam`. -/
theorem interiorSubordExample_schwarz_quad_ne_lam {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ f ω : ℂ → ℂ, IsUClass lam f ∧ IsSchwarzMap ω ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) ∧
      (1 + lam) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) + lam * ‖taylorCoeffZero ω 1‖ ^ 2 ≠ lam := by
  let ω : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z
  have ha : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hω : IsSchwarzMap ω := by
    rw [isSchwarzMap_iff]
    refine ⟨(differentiableOn_const _).mul differentiableOn_id, fun z hz ↦ ?_, mul_zero _⟩
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (interiorSubordExample lam) 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹ := by
    rw [interiorSubordExample_eq_scaled]
    exact (scaledUFun_properties ha hlam0.le hlam1).2.1
  have hderiv : deriv ω 0 = 1 / 2 := by
    simp [ω]
  have hc1 : ‖taylorCoeffZero ω 1‖ = 1 / 2 := by
    rw [taylorCoeffZero_one, hderiv]
    norm_num
  refine ⟨interiorSubordExample lam, ω, isUClass_interiorSubordExample hlam0 hlam1, hω,
    hdslope, ?_⟩
  rw [hc1]
  intro heq
  linarith

end InteriorWitness

end Papers.arxiv_2104_11588
