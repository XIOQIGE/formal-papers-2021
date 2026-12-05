module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2103_03601.Defs
public import Papers.arxiv_2103_03601.CharacterizeRHP
public import Papers.arxiv_2103_03601.SzegoFunction
public import Papers.arxiv_2103_03601.ModelRHP
public import Papers.arxiv_2103_03601.SteepestDescentF
public import Papers.arxiv_2103_03601.SteepestDescentS

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third Steepest-Descent Transformation `S ↦ R` (Section 3.3, Lemma 3.3)

Formalization of the constant outer parametrix `M(z)` (`(3.26)`--`(3.27)`), the third Deift--Zhou
steepest-descent transformation `R(z) = S(z) M(z)⁻¹` (`(3.31)`--`(3.37)`, Lemma 3.3), the
end-to-end steepest-descent packaging `otpCanonModelSol`, and explicit refutations of the `(3.26)`,
`(3.27)`, `(3.35)`, and `(3.36)` source discrepancies from Section 3.3 (`lines 806-980`) of *The
Strong
Asymptotic Analysis of the first kind Orthogonal Trigonometric Polynomial*
(`main.tex`, `arXiv:2103.03601`).

## Main declarations

* `otpParametrixM`, `IsParametrixMProblem`, `isParametrixMProblem_otpParametrixM`,
  `eq_otpParametrixM_of_isParametrixMProblem`.
* `otpModelJumpG`, `periodic_otpModelJumpG`, `differentiableOn_otpModelJumpG`,
  `continuousOn_otpModelJumpG_closure`, `isUnit_otpModelJumpG`.
* `otpTransformR`, `isModelPeriodicRHP_otpTransformR`,
  `isSteepestSProblem_of_isModelPeriodicRHP`, `otpCanonModelSol`,
  `isModelPeriodicRHP_otpCanonModelSol`.
* Section 3.3 errata witnesses: `not_printed_parametrixM_two`, `not_printed_modelJumpG_one`.

## Source correspondence & formalization notes

* Eq. `(3.26)`--`(3.37)` (`lines 806-980`), Lemma 3.3.
* Errata repaired: Eq. `(3.26)`--`(3.27)` print `[[0, 2], [-1/2, 0]] e^{2C}` instead of
  `[[0, (1/2) e^{2C}], [-2 e^{-2C}, 0]]`; Eq. `(3.35)` prints `e^{-2C - iz} [[0, -2], [1/2, 0]]`
  instead of `e^{-iz} [[0, -(1/2) e^{2C}], [2 e^{-2C}, 0]]`; Eq. `(3.36)` prints `-2` instead of
  `(1/2) e^{4C}` on `L_r` and `-1/2` instead of `2` on `L_{-r}^-`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 0. Shared Matrix, Strip, and Boundary Helpers -/

private lemma open_im_gt (a : ℝ) : IsOpen {z : ℂ | a < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma open_im_lt (b : ℝ) : IsOpen {z : ℂ | z.im < b} :=
  isOpen_lt Complex.continuous_im continuous_const

private lemma open_abs_im_lt (r : ℝ) : IsOpen {z : ℂ | |z.im| < r} :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private lemma open_im_ne (y : ℝ) : IsOpen {z : ℂ | z.im ≠ y} :=
  isOpen_ne.preimage Complex.continuous_im

private lemma open_im_ne_and_abs_ne (r : ℝ) : IsOpen {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r} :=
  (open_im_ne 0).inter (isOpen_ne.preimage Complex.continuous_im.abs)

private lemma matrix_tendsto_iff {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin 2) (Fin 2) ℂ} {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto f l (𝓝 L) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (L i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma matrix_mul_tendsto {α : Type*} {l : Filter α}
    {A B : α → Matrix (Fin 2) (Fin 2) ℂ} {LA LB : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Tendsto A l (𝓝 LA)) (hB : Tendsto B l (𝓝 LB)) :
    Tendsto (fun a ↦ A a * B a) l (𝓝 (LA * LB)) := by
  refine matrix_tendsto_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((matrix_tendsto_iff.mp hA i 0).mul (matrix_tendsto_iff.mp hB 0 j)).add
    ((matrix_tendsto_iff.mp hA i 1).mul (matrix_tendsto_iff.mp hB 1 j))

private lemma matrix_differentiableOn_mul {s : Set ℂ} {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s)
    (hB : ∀ i j, DifferentiableOn ℂ (fun z ↦ B z i j) s) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (A z * B z) i j) s := fun i j ↦ by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private lemma matrix_continuousAt_of_differentiableOn {s : Set ℂ} (hs : IsOpen s)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s)
    {z : ℂ} (hz : z ∈ s) : ContinuousAt A z :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hA i j).continuousOn.continuousAt (hs.mem_nhds hz)

private lemma matrix_continuous_comp_line {s : Set ℂ} (y : ℝ)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s)
    (hy : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ s) :
    Continuous fun x : ℝ ↦ A ((x : ℂ) + (y : ℂ) * Complex.I) :=
  (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (hA i j).continuousOn).comp_continuous (by fun_prop) hy

private lemma matrix_continuous_comp_ofReal {s : Set ℂ}
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s)
    (hy : ∀ x : ℝ, (x : ℂ) ∈ s) : Continuous fun x : ℝ ↦ A (x : ℂ) := by
  simpa using matrix_continuous_comp_line 0 hA (by simpa using hy)

private lemma differentiableOn_matrix_glue {Ω : Set ℂ} (hΩ : IsOpen Ω) (y₀ : ℝ)
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {fPlus fMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) (Ω ∩ {z : ℂ | z.im ≠ y₀}))
    (hfP_cont : Continuous fPlus)
    (hfP_lim : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ Ω →
      Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (fPlus x)))
    (hfM_lim : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ Ω →
      Tendsto f (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (fMinus x)))
    (hf_line : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ Ω →
      f ((x : ℂ) + (y₀ : ℂ) * Complex.I) = fPlus x)
    (hjump : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ Ω → fPlus x = fMinus x) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) Ω := fun i j ↦ by
  refine Complex.differentiableOn_periodic_of_continuousOn_im_ne hΩ (fun z₀ hz₀ ↦ ?_) (hf_diff i j)
  by_cases hzim : z₀.im = y₀
  · have hz₀_eq : (z₀.re : ℂ) + (y₀ : ℂ) * Complex.I = z₀ :=
      Complex.ext (by simp) (by simp [hzim])
    have hz₀_mem : (z₀.re : ℂ) + (y₀ : ℂ) * Complex.I ∈ Ω := hz₀_eq.symm ▸ hz₀
    have hgt : ContinuousWithinAt (fun z ↦ f z i j) {z : ℂ | y₀ < z.im} z₀ := by
      rw [ContinuousWithinAt, ← hz₀_eq, hf_line _ hz₀_mem]
      simpa [hz₀_eq] using matrix_tendsto_iff.mp (hfP_lim z₀.re hz₀_mem) i j
    have hlt : ContinuousWithinAt (fun z ↦ f z i j) {z : ℂ | z.im < y₀} z₀ := by
      rw [ContinuousWithinAt, ← hz₀_eq, hf_line _ hz₀_mem, hjump _ hz₀_mem]
      simpa [hz₀_eq] using matrix_tendsto_iff.mp (hfM_lim z₀.re hz₀_mem) i j
    have heq : ContinuousWithinAt (fun z ↦ f z i j) (Ω ∩ {z : ℂ | z.im = y₀}) z₀ := by
      have hc : ContinuousAt (fun z : ℂ ↦ fPlus z.re i j) z₀ :=
        ((continuous_pi_iff.mp (continuous_pi_iff.mp hfP_cont i)) j).continuousAt.comp
          Complex.continuous_re.continuousAt
      refine hc.continuousWithinAt.congr (fun w ⟨hwΩ, (hw : w.im = y₀)⟩ ↦ ?_) ?_
      · have hweq : (w.re : ℂ) + (y₀ : ℂ) * Complex.I = w := Complex.ext (by simp) (by simp [hw])
        rw [← hweq, hf_line w.re (hweq.symm ▸ hwΩ)]; simp
      · conv_lhs => rw [← hz₀_eq, hf_line z₀.re hz₀_mem]
    exact ((hgt.union hlt).union heq).mono fun w hw ↦ by
      rcases lt_trichotomy w.im y₀ with h | h | h
      exacts [Or.inl (Or.inr h), Or.inr ⟨hw, h⟩, Or.inl (Or.inl h)]
  · exact ((hf_diff i j).continuousOn.continuousAt
      ((hΩ.inter (open_im_ne y₀)).mem_nhds ⟨hz₀, hzim⟩)).continuousWithinAt

private lemma nhdsWithin_im_gt_neBot (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        ((x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I) = -((η / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]; linarith⟩

private lemma nhdsWithin_im_lt_neBot (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        ((x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I) = ((η / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]; linarith⟩

private lemma periodic_nhdsWithin_bdy {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR_per : Function.Periodic R (2 * Real.pi)) {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {P : ℂ → Prop} {y₀ : ℝ} (hP_sh : ∀ w : ℂ, P w → P (w - 2 * (Real.pi : ℂ)))
    (hP_ne : ∀ x : ℝ, Filter.NeBot (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)))
    (hl : ∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (f x))) :
    Function.Periodic f (2 * Real.pi) := fun x ↦ by
  let p : ℂ := ((x + 2 * Real.pi : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hshift : Tendsto (fun w : ℂ ↦ w - 2 * (Real.pi : ℂ))
      (𝓝[{z : ℂ | P z}] p) (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [show ((x : ℂ) + (y₀ : ℂ) * Complex.I) = p - 2 * (Real.pi : ℂ) by
        dsimp [p]; push_cast; ring]
      exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin hP_sh⟩
  have hlim2 : Tendsto R (𝓝[{z : ℂ | P z}] p) (𝓝 (f x)) := ((hl x).comp hshift).congr fun w ↦ by
    dsimp only [Function.comp_def]
    conv_rhs => rw [show w = (w - 2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) by ring, hR_per]
  have : Filter.NeBot (𝓝[{z : ℂ | P z}] p) := hP_ne (x + 2 * Real.pi)
  exact tendsto_nhds_unique (hl (x + 2 * Real.pi)) hlim2

private lemma exp_int_mul_periodic (k : ℤ) (z : ℂ) :
    Complex.exp (Complex.I * (k : ℂ) * (z + 2 * (Real.pi : ℂ))) =
      Complex.exp (Complex.I * (k : ℂ) * z) := by
  have heq : Complex.I * (k : ℂ) * (z + 2 * (Real.pi : ℂ)) =
      Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_nat_mul_periodic (m : ℕ) (z : ℂ) :
    Complex.exp (Complex.I * (m : ℂ) * (z + 2 * (Real.pi : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * z) := by simpa using exp_int_mul_periodic m z

private lemma exp_neg_nat_mul_periodic (m : ℕ) (z : ℂ) :
    Complex.exp (-Complex.I * (m : ℂ) * (z + 2 * (Real.pi : ℂ))) =
      Complex.exp (-Complex.I * (m : ℂ) * z) := by
  simpa [Int.cast_neg, mul_neg, neg_mul] using exp_int_mul_periodic (-(m : ℤ)) z

private lemma differentiableOn_unit_lower (s : Set ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f s) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (!![1, 0; f z, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j) s :=
  fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exacts [differentiableOn_const 1, differentiableOn_const 0, hf, differentiableOn_const 1]

private lemma differentiableOn_unit_upper (s : Set ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f s) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (!![1, f z; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j) s :=
  fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exacts [differentiableOn_const 1, hf, differentiableOn_const 0, differentiableOn_const 1]

private lemma differentiableOn_szegoDExtPlus_strip {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtPlus w ρ) {z : ℂ | |z.im| < ρ} :=
  (differentiableOn_szegoDExtPlus hw).mono fun z (hz : |z.im| < ρ) ↦ (abs_lt.mp hz).1

private lemma differentiableOn_szegoDExtMinus_strip {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtMinus w ρ) {z : ℂ | |z.im| < ρ} :=
  (differentiableOn_szegoDExtMinus hw).mono fun z (hz : |z.im| < ρ) ↦ (abs_lt.mp hz).2

private lemma differentiableOn_szegoSq_div_w {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (c s : ℂ) (D : ℂ → ℂ)
    (hD : DifferentiableOn ℂ D {z : ℂ | |z.im| < ρ}) :
    DifferentiableOn ℂ
      (fun z ↦ c * Complex.exp (s * z) * (D z) ^ 2 * (w z)⁻¹) {z : ℂ | |z.im| < ρ} := by
  simp_rw [sq]
  exact (((((differentiable_const c).mul (Complex.differentiable_exp.comp
    (by fun_prop))).differentiableOn.mul (hD.mul hD))).mul
      (hw.differentiableOn.inv fun _ hz ↦ hw.ne_zero hz))

private lemma differentiableOn_piecewise_im_ne_zero {ρ : ℝ} (hρ : 0 < ρ)
    {f fUp fLo : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hfUp : ∀ i j, DifferentiableOn ℂ (fun z ↦ fUp z i j) {z : ℂ | -ρ < z.im})
    (hfLo : ∀ i j, DifferentiableOn ℂ (fun z ↦ fLo z i j) {z : ℂ | z.im < ρ})
    (hUp : ∀ z : ℂ, 0 < z.im → f z = fUp z)
    (hLo : ∀ z : ℂ, z.im < 0 → f z = fLo z) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) {z : ℂ | z.im ≠ 0} := fun i j z hz ↦ by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (((hfLo i j).differentiableAt
      ((open_im_lt ρ).mem_nhds (hlt.trans hρ))).congr_of_eventuallyEq
      (Eventually.mono ((open_im_lt 0).mem_nhds hlt) fun u hu ↦
        by simp [hLo u hu])).differentiableWithinAt
  · exact (((hfUp i j).differentiableAt ((open_im_gt (-ρ)).mem_nhds
      ((neg_lt_zero.mpr hρ).trans hgt))).congr_of_eventuallyEq
      (Eventually.mono ((open_im_gt 0).mem_nhds hgt) fun u hu ↦
        by simp [hUp u hu])).differentiableWithinAt

/-! ### 1. Constant Outer Parametrix `M(z)` (Eqs. (3.26)--(3.27)) -/

/-- Constant parametrix `M(z)` (`(3.27)`): equals `otpModelConstM w` on `0 < Im z` and `1` on
`Im z ≤ 0`. -/
noncomputable def otpParametrixM (w : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 < z.im then otpModelConstM w else 1

/-- Definitional formula for `otpParametrixM`. -/
theorem otpParametrixM_def (w : ℂ → ℂ) (z : ℂ) :
    otpParametrixM w z = if 0 < z.im then otpModelConstM w else 1 := by rfl

/-- Constant-jump Riemann--Hilbert problem `(3.26)` characterizing the outer parametrix `M(z)`. -/
def IsParametrixMProblem (w : ℂ → ℂ) (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Function.Periodic M (2 * Real.pi) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) {z : ℂ | z.im ≠ 0}) ∧
    (∃ MPlus MMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Continuous MPlus ∧ Continuous MMinus ∧
      (∀ x : ℝ, Tendsto M (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (MPlus x))) ∧
      (∀ x : ℝ, Tendsto M (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (MMinus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), MPlus x = MMinus x * otpModelConstM w) ∧
    Tendsto M (Filter.comap Complex.im Filter.atTop) (𝓝 (otpModelConstM w)) ∧
    Tendsto M (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- Definitional formula for `IsParametrixMProblem`. -/
theorem isParametrixMProblem_def (w : ℂ → ℂ) (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsParametrixMProblem w M =
      (Function.Periodic M (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) {z : ℂ | z.im ≠ 0}) ∧
        (∃ MPlus MMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous MPlus ∧ Continuous MMinus ∧
          (∀ x : ℝ, Tendsto M (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (MPlus x))) ∧
          (∀ x : ℝ, Tendsto M (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (MMinus x))) ∧
          ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), MPlus x = MMinus x * otpModelConstM w) ∧
        Tendsto M (Filter.comap Complex.im Filter.atTop) (𝓝 (otpModelConstM w)) ∧
        Tendsto M (Filter.comap Complex.im Filter.atBot) (𝓝 1)) := by rfl

/-- Verification that `otpParametrixM w` solves `IsParametrixMProblem w`. -/
theorem isParametrixMProblem_otpParametrixM (w : ℂ → ℂ) :
    IsParametrixMProblem w (otpParametrixM w) := by
  rw [isParametrixMProblem_def]
  refine ⟨fun z ↦ by simp [otpParametrixM_def],
    differentiableOn_piecewise_im_ne_zero one_pos
      (fUp := fun _ ↦ otpModelConstM w)
      (fLo := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun i j ↦ differentiableOn_const (otpModelConstM w i j))
      (fun i j ↦ differentiableOn_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
      (fun _ h ↦ by rw [otpParametrixM_def, ite_eq_left_iff.mpr fun h0 ↦ absurd h h0])
      (fun _ h ↦ by
        rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h0 : 0 < _) ↦ absurd h0 h.asymm]),
    ⟨fun _ ↦ otpModelConstM w, fun _ ↦ 1, continuous_const, continuous_const,
      fun x ↦ tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun z hz ↦ by
        simp [otpParametrixM_def, hz]),
      fun x ↦ tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun z
        (hz : z.im < 0) ↦ by
          rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hz h.asymm]),
      fun _ _ ↦ by rw [one_mul]⟩, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    simp [otpParametrixM_def, hz]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
    rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hz h.asymm]

/-- Uniqueness of the constant parametrix `(3.26)` via periodic Liouville. -/
theorem eq_otpParametrixM_of_isParametrixMProblem {w : ℂ → ℂ}
    {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsParametrixMProblem w M)
    {z : ℂ} (hz : z.im ≠ 0) : M z = otpParametrixM w z := by
  rw [isParametrixMProblem_def] at hM
  obtain ⟨hM_per, hM_diff, ⟨MP, MM, hMPc, _, hMPl, hMMl, hM_jump⟩, hM_top, hM_bot⟩ := hM
  have hMP_per := periodic_nhdsWithin_bdy hM_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot 0) fun x ↦ by simpa using hMPl x
  have hMM_per := periodic_nhdsWithin_bdy hM_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot 0) fun x ↦ by simpa using hMMl x
  have hM_jump_all : ∀ x : ℝ, MP x = MM x * otpModelConstM w :=
    eq_forall_real_of_periodic_eq_on_Icc hMP_per (fun x ↦ by rw [hMM_per x]) hM_jump
  let H : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun u ↦ M u * (if 0 < u.im then otpModelConstMInv w else 1)
  have hH_eq : H z = 1 := by
    ext i j
    have hdiff_H : DifferentiableOn ℂ (fun v ↦ (H v - 1) i j) {v : ℂ | v.im ≠ 0} :=
      fun v (hv : v.im ≠ 0) ↦ by
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact (((hM_diff i j).sub (differentiableOn_const
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))).differentiableAt
            ((open_im_ne 0).mem_nhds hv) |>.congr_of_eventuallyEq
            (Eventually.mono ((open_im_lt 0).mem_nhds hlt) fun (s : ℂ) (hs : s.im < 0) ↦ by
              simp [H, ite_eq_right_iff.mpr fun (h : 0 < s.im) ↦
                absurd h hs.asymm])).differentiableWithinAt
        · exact (((matrix_differentiableOn_mul hM_diff
            (fun a b ↦ differentiableOn_const (otpModelConstMInv w a b)) i j).sub
            (differentiableOn_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))).differentiableAt
            ((open_im_ne 0).mem_nhds hv) |>.congr_of_eventuallyEq
            (Eventually.mono ((open_im_gt 0).mem_nhds hgt) fun (s : ℂ) (hs : 0 < s.im) ↦ by
              simp [H, hs])).differentiableWithinAt
    have htop_lim : Tendsto (fun v ↦ M v * otpModelConstMInv w - 1)
        (Filter.comap Complex.im Filter.atTop) (𝓝 0) :=
      ((matrix_mul_tendsto hM_top tendsto_const_nhds).sub tendsto_const_nhds).trans_eq
        (congrArg 𝓝 (by rw [otpModelConstM_mul_inv, sub_self]))
    have hbot_lim : Tendsto (fun v ↦ M v - 1) (Filter.comap Complex.im Filter.atBot) (𝓝 0) :=
      (hM_bot.sub tendsto_const_nhds).trans_eq (congrArg 𝓝 (sub_self 1))
    have h0 := Complex.eq_zero_of_periodicLineRHP_homog (y₀ := 0)
      (fun v ↦ by simp [H, hM_per v]) hdiff_H
      ((continuous_pi_iff.mp (continuous_pi_iff.mp
        ((hMPc.mul (continuous_const : Continuous fun _ : ℝ ↦ otpModelConstMInv w)).sub
          (continuous_const : Continuous fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))) i)) j)
      (fun x ↦ by
        rw [show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (x : ℂ) by simp]
        exact (matrix_tendsto_iff.mp (((matrix_mul_tendsto (hMPl x)
          (tendsto_const_nhds (x := otpModelConstMInv w))).sub
          (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).congr'
          (Eventually.mono self_mem_nhdsWithin fun (s : ℂ) (hs : 0 < s.im) ↦ by
            simp [H, hs]))) i j)
      (fun x ↦ by
        rw [show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (x : ℂ) by simp]
        exact (matrix_tendsto_iff.mp (((hMMl x).sub
          (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).congr'
          (Eventually.mono self_mem_nhdsWithin fun (s : ℂ) (hs : s.im < 0) ↦ by
            simp [H, ite_eq_right_iff.mpr fun (h : 0 < s.im) ↦ absurd h hs.asymm]))) i j)
      (fun x ↦ by simp [hM_jump_all x, mul_assoc, otpModelConstM_mul_inv, mul_one])
      ((matrix_tendsto_iff.mp htop_lim i j).congr' (by
        filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with s (hs : 0 < s.im)
        simp [H, hs]))
      ((matrix_tendsto_iff.mp hbot_lim i j).congr' (by
        filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with s (hs : s.im < 0)
        simp [H, ite_eq_right_iff.mpr fun (h : 0 < s.im) ↦ absurd h hs.asymm]))
      hz
    exact sub_eq_zero.mp h0
  dsimp [H] at hH_eq
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hlt h.asymm, mul_one] at hH_eq
    rw [hH_eq, otpParametrixM_def,
      ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hlt h.asymm]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hH_eq
    calc M z = M z * (otpModelConstMInv w * otpModelConstM w) := by
          rw [otpModelConstMInv_mul, mul_one]
      _ = otpModelConstM w := by rw [← mul_assoc, hH_eq, one_mul]
      _ = otpParametrixM w z := by simp [otpParametrixM_def, hgt]

/-! ### 2. Model Jump `G(z)`, Third Transform `S ↦ R`, and `otpCanonModelSol` -/

/-- Repaired jump matrix `G(z)` (`(3.36)`) of the final periodic model RHP `(3.35)`, carrying
factors `(1/2) e^{4C}` and `2` along `Im z > 0` and `Im z < 0`. -/
noncomputable def otpModelJumpG (w : ℂ → ℂ) (ρ _r : ℝ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 ≤ z.im then
    !![1, (1 / 2 : ℂ) * Complex.exp (4 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) *
          Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹;
       0, 1]
  else
    !![1, 0;
       2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
         (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹, 1]

/-- Definitional formula for `otpModelJumpG`. -/
theorem otpModelJumpG_def (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) (z : ℂ) :
    otpModelJumpG w ρ r n z =
      if 0 ≤ z.im then
        !![1, (1 / 2 : ℂ) * Complex.exp (4 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) *
              Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
              (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹;
           0, 1]
      else
        !![1, 0;
           2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
             (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹, 1] := by rfl

/-- `2π`-periodicity of `otpModelJumpG w ρ r n`. -/
theorem periodic_otpModelJumpG {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (r : ℝ) (n : ℕ) : Function.Periodic (otpModelJumpG w ρ r n) (2 * Real.pi) := fun z ↦ by
  have h1 := exp_nat_mul_periodic (2 * n - 1) z
  have h2 := exp_neg_nat_mul_periodic (2 * n - 1) z
  rw [otpModelJumpG_def, otpModelJumpG_def, show (z + 2 * (Real.pi : ℂ)).im = z.im by simp]
  split_ifs
  · simp only [h1, szegoDExtPlus_add_two_pi, hw.periodic z]
  · simp only [h2, szegoDExtMinus_add_two_pi, hw.periodic z]

private lemma differentiableOn_otpModelJumpG_open {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (r : ℝ) (n : ℕ) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpModelJumpG w ρ r n z i j)
      {z : ℂ | z.im ≠ 0 ∧ |z.im| < ρ} := fun i j z hz ↦ by
  rcases lt_or_gt_of_ne hz.1 with hlt | hgt
  · have hd := differentiableOn_unit_lower _ (differentiableOn_szegoSq_div_w hw 2
      (-Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (szegoDExtMinus w ρ)
      (differentiableOn_szegoDExtMinus_strip hw))
    exact ((hd i j).differentiableAt ((open_abs_im_lt ρ).mem_nhds hz.2) |>.congr_of_eventuallyEq
      (Eventually.mono ((open_im_lt 0).mem_nhds hlt) fun u (hu : u.im < 0) ↦ by
        rw [otpModelJumpG_def,
          ite_eq_right_iff.mpr fun (h : 0 ≤ u.im) ↦ absurd h hu.not_ge])).differentiableWithinAt
  · have hd := differentiableOn_unit_upper _ (differentiableOn_szegoSq_div_w hw
      ((1 / 2 : ℂ) * Complex.exp (4 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)))
      (Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (szegoDExtPlus w ρ)
      (differentiableOn_szegoDExtPlus_strip hw))
    exact ((hd i j).differentiableAt ((open_abs_im_lt ρ).mem_nhds hz.2) |>.congr_of_eventuallyEq
      (Eventually.mono ((open_im_gt 0).mem_nhds hgt) fun u (hu : 0 < u.im) ↦ by
        simp [otpModelJumpG_def, hu.le])).differentiableWithinAt

/-- Entrywise holomorphy of `otpModelJumpG w ρ r n` on `annularStrip r ε`. -/
theorem differentiableOn_otpModelJumpG {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (_hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) (n : ℕ) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpModelJumpG w ρ r n z i j) (annularStrip r ε) :=
  fun i j ↦ (differentiableOn_otpModelJumpG_open hw r n i j).mono fun z hz ↦ by
    rw [mem_annularStrip] at hz
    exact ⟨abs_pos.mp (lt_of_le_of_lt (sub_pos.mpr hεr).le hz.1), hz.2.trans hrερ⟩

/-- Continuity of `otpModelJumpG w ρ r n` on the closed annular strip
`{z | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε}`. -/
theorem continuousOn_otpModelJumpG_closure {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (_hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) (n : ℕ) :
    ContinuousOn (otpModelJumpG w ρ r n) {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε} :=
  (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (differentiableOn_otpModelJumpG_open hw r n i j).continuousOn).mono fun _ hz ↦
    ⟨abs_pos.mp (lt_of_lt_of_le (sub_pos.mpr hεr) hz.1), hz.2.trans_lt hrερ⟩

/-- Pointwise invertibility of `otpModelJumpG w ρ r n` on `annularStrip r ε`. -/
theorem isUnit_otpModelJumpG {w : ℂ → ℂ} {ρ r ε : ℝ}
    (_hw : IsAnalyticPeriodicWeight w ρ) (_hε : 0 < ε) (_hεr : ε < r) (_hrερ : r + ε < ρ)
    (n : ℕ) (z : ℂ) (_hz : z ∈ annularStrip r ε) :
    IsUnit (otpModelJumpG w ρ r n z) := by
  rw [Matrix.isUnit_iff_isUnit_det, otpModelJumpG_def]
  split_ifs <;> simp [Matrix.det_fin_two]

private lemma otpModelConstM_mul_jumpU_mul_inv (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {t : ℂ}
    (ht : 0 ≤ t.im) :
    otpModelConstM w *
      !![1, 0;
         -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
           (szegoDExtPlus w ρ t) ^ 2 * (w t)⁻¹, 1] *
      otpModelConstMInv w = otpModelJumpG w ρ r n t := by
  rw [otpModelJumpG_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have he4 : Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) *
      Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) =
      Complex.exp (4 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpModelConstM_def, otpModelConstMInv_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp
  · calc (1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) *
          (-2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
            szegoDExtPlus w ρ t ^ 2 * (w t)⁻¹) *
          (-(1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)))
        = (1 / 2 : ℂ) *
            (Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) *
              Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ))) *
            Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
            szegoDExtPlus w ρ t ^ 2 * (w t)⁻¹ := by ring
      _ = _ := by rw [he4]
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp

/-- Third steepest-descent transform `R(z) = S(z) M(z)⁻¹` (`(3.31)`), extended continuously onto
`ℝ` by the lower boundary limit so that `R` is holomorphic across `ℝ`. -/
noncomputable def otpTransformR (w : ℂ → ℂ) (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 < z.im then S z * otpModelConstMInv w
  else if z.im < 0 then S z
  else limUnder (𝓝[{u : ℂ | u.im < 0}] (z.re : ℂ)) S

/-- Definitional formula for `otpTransformR`. -/
theorem otpTransformR_def (w : ℂ → ℂ) (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    otpTransformR w S z =
      if 0 < z.im then S z * otpModelConstMInv w
      else if z.im < 0 then S z
      else limUnder (𝓝[{u : ℂ | u.im < 0}] (z.re : ℂ)) S := by rfl

/-- Forward direction of Lemma 3.3: if `S` solves `IsSteepestSProblem`, then `otpTransformR w S`
solves the model periodic RHP `IsModelPeriodicRHP r (otpModelConstMInv w) (otpModelJumpG w ρ r n)`.
-/
theorem isModelPeriodicRHP_otpTransformR {w : ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r) {n : ℕ}
    {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSteepestSProblem w ρ r n S) :
    IsModelPeriodicRHP r (otpModelConstMInv w) (otpModelJumpG w ρ r n) (otpTransformR w S) := by
  rw [isSteepestSProblem_def] at hS
  obtain ⟨hS_per, hS_diff, ⟨SIU, SOU, SIL, SOL, SPlus0, SMinus0, hSIUc, hSOUc, hSILc, hSOLc,
      _, hSM0c, hSIU_lim, hSOU_lim, hSIL_lim, hSOL_lim, hSP0_lim, hSM0_lim,
      hjU, hj0, hjL⟩, hS_top, hS_bot⟩ := hS
  have hSP0_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot 0) fun x ↦ by simpa using hSP0_lim x
  have hSM0_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot 0) fun x ↦ by simpa using hSM0_lim x
  have hj0_all : ∀ x : ℝ, SPlus0 x = SMinus0 x * otpModelConstM w :=
    eq_forall_real_of_periodic_eq_on_Icc hSP0_per (fun x ↦ by rw [hSM0_per x]) hj0
  have hR_real (x : ℝ) : otpTransformR w S (x : ℂ) = SMinus0 x := by
    rw [otpTransformR_def, ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp)]
    have : Filter.NeBot (𝓝[{u : ℂ | u.im < 0}] (x : ℂ)) := by
      simpa using nhdsWithin_im_lt_neBot 0 x
    simpa using (hSM0_lim x).limUnder_eq
  have hR_per : Function.Periodic (otpTransformR w S) (2 * Real.pi) := fun z ↦ by
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · have hlt' : (z + 2 * (Real.pi : ℂ)).im < 0 := by simpa using hlt
      rw [otpTransformR_def, otpTransformR_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt'.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt' h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hS_per z]
    · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [heq])
      have hz' : z + 2 * (Real.pi : ℂ) = ((z.re + 2 * Real.pi : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [heq])
      conv_lhs => rw [hz']
      conv_rhs => rw [hz]
      rw [hR_real, hR_real, hSM0_per z.re]
    · simp [otpTransformR_def, hgt, hS_per z]
  have hR_diff_off0 : ∀ i j, DifferentiableOn ℂ (fun z ↦ otpTransformR w S z i j)
      {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r} := fun i j z hz ↦ by
    rcases lt_or_gt_of_ne hz.1 with hlt | hgt
    · exact ((hS_diff i j).differentiableAt ((open_im_ne_and_abs_ne r).mem_nhds hz)
        |>.congr_of_eventuallyEq
        (Eventually.mono ((open_im_lt 0).mem_nhds hlt) fun u (hu : u.im < 0) ↦ by
          simp [otpTransformR_def, hu.not_gt, hu])).differentiableWithinAt
    · exact ((matrix_differentiableOn_mul hS_diff
        (fun a b ↦ differentiableOn_const (otpModelConstMInv w a b)) i j).differentiableAt
          ((open_im_ne_and_abs_ne r).mem_nhds hz) |>.congr_of_eventuallyEq
        (Eventually.mono ((open_im_gt 0).mem_nhds hgt) fun (u : ℂ) (hu : 0 < u.im) ↦ by
          rw [otpTransformR_def, ite_eq_left hu])).differentiableWithinAt
  have hR_diff_in : ∀ i j, DifferentiableOn ℂ (fun z ↦ otpTransformR w S z i j)
      {z : ℂ | |z.im| < r} := by
    refine differentiableOn_matrix_glue (open_abs_im_lt r) 0 (fPlus := SMinus0)
      (fMinus := SMinus0)
      (fun i j ↦ (hR_diff_off0 i j).mono fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1.ne⟩) hSM0c
      (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ by simpa using hR_real x) (fun _ _ ↦ rfl)
    · rw [show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (x : ℂ) by simp]
      refine ((matrix_mul_tendsto (hSP0_lim x) tendsto_const_nhds).congr'
        (Eventually.mono self_mem_nhdsWithin fun (u : ℂ) (hu : 0 < u.im) ↦ by
          rw [otpTransformR_def, ite_eq_left hu])).trans_eq (congrArg 𝓝 ?_)
      rw [hj0_all x, mul_assoc, otpModelConstM_mul_inv, mul_one]
    · rw [show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (x : ℂ) by simp]
      exact (hSM0_lim x).congr'
        (Eventually.mono self_mem_nhdsWithin fun (u : ℂ) (hu : u.im < 0) ↦ by
          simp [otpTransformR_def, hu.not_gt, hu])
  rw [isModelPeriodicRHP_def]
  refine ⟨hR_per, fun i j z (hz : |z.im| ≠ r) ↦ ?_,
    ⟨fun x ↦ SIU x * otpModelConstMInv w, fun x ↦ SOU x * otpModelConstMInv w, SIL, SOL,
      hSIUc.mul continuous_const, hSOUc.mul continuous_const, hSILc, hSOLc,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact ((hR_diff_in i j).differentiableAt
        ((open_abs_im_lt r).mem_nhds hlt)).differentiableWithinAt
    · have hne0 : z.im ≠ 0 := fun h ↦ by simp [h] at hgt; linarith
      exact ((hR_diff_off0 i j).differentiableAt
        ((open_im_ne_and_abs_ne r).mem_nhds ⟨hne0, hz⟩)).differentiableWithinAt
  · refine (matrix_mul_tendsto (hSIU_lim x) tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((open_im_gt 0).mem_nhds (by simp [hr]))] with z _ (hz : 0 < z.im)
    simp [otpTransformR_def, hz]
  · refine (matrix_mul_tendsto (hSOU_lim x) tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : r < z.im)
    simp [otpTransformR_def, hr.trans hz]
  · refine (hSIL_lim x).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((open_im_lt 0).mem_nhds (by simp [hr]))] with z _ (hz : z.im < 0)
    simp [otpTransformR_def, hz.not_gt, hz]
  · refine (hSOL_lim x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < -r)
    have hz0 : z.im < 0 := hz.trans (neg_lt_zero.mpr hr)
    simp [otpTransformR_def, hz0.not_gt, hz0]
  · dsimp only
    rw [hjU x hx]
    calc (SOU x * !![1, 0;
            -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
              (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
              (w ((x : ℂ) + r * Complex.I))⁻¹, 1]) * otpModelConstMInv w
        = (SOU x * (otpModelConstMInv w * otpModelConstM w)) *
            !![1, 0;
              -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
                (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
                (w ((x : ℂ) + r * Complex.I))⁻¹, 1] *
            otpModelConstMInv w := by rw [otpModelConstMInv_mul, mul_one]
      _ = (SOU x * otpModelConstMInv w) *
            (otpModelConstM w *
              !![1, 0;
                -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
                  (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
                  (w ((x : ℂ) + r * Complex.I))⁻¹, 1] *
              otpModelConstMInv w) := by simp only [mul_assoc]
      _ = (SOU x * otpModelConstMInv w) * otpModelJumpG w ρ r n ((x : ℂ) + r * Complex.I) := by
          rw [otpModelConstM_mul_jumpU_mul_inv w ρ r n (by simp [hr.le])]
  · rw [hjL x hx, otpModelJumpG_def, ite_eq_right_iff.mpr (by simp [hr])]
  · refine ((matrix_mul_tendsto hS_top (tendsto_const_nhds (x := otpModelConstMInv w))).sub
      tendsto_const_nhds).congr' ?_ |>.trans_eq (congrArg 𝓝 (by rw [one_mul, sub_self]))
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    rw [otpTransformR_def, ite_eq_left hz, ← smul_mul_assoc]
  · refine hS_bot.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
    simp [otpTransformR_def, hz.not_gt, hz]

/-- Converse direction of Lemma 3.3: if `R` solves the model RHP `(3.35)`, then
`z ↦ R z * otpParametrixM w z` solves `IsSteepestSProblem`. -/
theorem isSteepestSProblem_of_isModelPeriodicRHP {w : ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r) (n : ℕ)
    {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : IsModelPeriodicRHP r (otpModelConstMInv w) (otpModelJumpG w ρ r n) R) :
    IsSteepestSProblem w ρ r n (fun z ↦ R z * otpParametrixM w z) := by
  rw [isModelPeriodicRHP_def] at hR
  obtain ⟨hR_per, hR_diff, ⟨RIU, ROU, RIL, ROL, hRIUc, hROUc, hRILc, hROLc,
      hRIU_lim, hROU_lim, hRIL_lim, hROL_lim, hjU, hjL⟩, hR_top, hR_bot⟩ := hR
  have hM := isParametrixMProblem_otpParametrixM w
  rw [isParametrixMProblem_def] at hM
  have hopen_offr : IsOpen {z : ℂ | |z.im| ≠ r} := isOpen_ne.preimage Complex.continuous_im.abs
  have hR_real_c : Continuous fun x : ℝ ↦ R (x : ℂ) :=
    matrix_continuous_comp_ofReal hR_diff fun x ↦ by simpa using hr.ne
  rw [isSteepestSProblem_def]
  refine ⟨fun z ↦ by dsimp only; rw [hR_per z, hM.1 z], fun i j z (hz : z.im ≠ 0 ∧ |z.im| ≠ r) ↦ ?_,
    ⟨fun x ↦ RIU x * otpModelConstM w, fun x ↦ ROU x * otpModelConstM w, RIL, ROL,
      fun x ↦ R (x : ℂ) * otpModelConstM w, fun x ↦ R (x : ℂ),
      hRIUc.mul continuous_const, hROUc.mul continuous_const, hRILc, hROLc,
      hR_real_c.mul continuous_const, hR_real_c,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
      fun x hx ↦ ?_, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · exact ((matrix_differentiableOn_mul
      (fun a b ↦ (hR_diff a b).mono (s := {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r}) fun _ hz' ↦ hz'.2)
      (fun a b ↦ (hM.2.1 a b).mono (s := {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r}) fun _ hz' ↦ hz'.1)
      i j).differentiableAt ((open_im_ne_and_abs_ne r).mem_nhds hz)).differentiableWithinAt
  · refine (matrix_mul_tendsto (hRIU_lim x) tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((open_im_gt 0).mem_nhds (by simp [hr]))] with z _ (hz : 0 < z.im)
    simp [otpParametrixM_def, hz]
  · refine (matrix_mul_tendsto (hROU_lim x) tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : r < z.im)
    simp [otpParametrixM_def, hr.trans hz]
  · refine (hRIL_lim x).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((open_im_lt 0).mem_nhds (by simp [hr]))] with z _ (hz : z.im < 0)
    rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hz h.asymm, mul_one]
  · refine (hROL_lim x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < -r)
    rw [otpParametrixM_def,
      ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd (hz.trans (neg_lt_zero.mpr hr)) h.asymm,
      mul_one]
  · refine (matrix_mul_tendsto ((matrix_continuousAt_of_differentiableOn hopen_offr hR_diff
      (by simpa using hr.ne)).tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
    simp [otpParametrixM_def, hz]
  · refine ((matrix_continuousAt_of_differentiableOn hopen_offr hR_diff
      (by simpa using hr.ne)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < 0)
    rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hz h.asymm, mul_one]
  · dsimp only
    rw [hjU x hx, ← otpModelConstM_mul_jumpU_mul_inv w ρ r n (by simp [hr.le]),
      mul_assoc (ROU x), mul_assoc (otpModelConstM w * _), otpModelConstMInv_mul, mul_one,
      ← mul_assoc (ROU x)]
  · dsimp only; rw [hjL x hx, otpModelJumpG_def, ite_eq_right_iff.mpr (by simp [hr])]
  · have hsum : Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * z) • R z)
        (Filter.comap Complex.im Filter.atTop) (𝓝 (otpModelConstMInv w)) :=
      ((hR_top.add tendsto_const_nhds).congr fun z ↦ sub_add_cancel _ _).trans_eq
        (congrArg 𝓝 (zero_add _))
    refine ((matrix_mul_tendsto hsum (tendsto_const_nhds (x := otpModelConstM w))).congr' ?_)
      |>.trans_eq (congrArg 𝓝 (by rw [otpModelConstMInv_mul]))
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    simp [otpParametrixM_def, hz]
  · refine hR_bot.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
    rw [otpParametrixM_def, ite_eq_right_iff.mpr fun (h : 0 < z.im) ↦ absurd hz h.asymm, mul_one]

/-- Canonical solution `R(z)` of the model periodic Riemann--Hilbert problem `(3.35)` obtained
by applying the three Deift--Zhou steepest descent transformations `Y ↦ F ↦ S ↦ R` to
`otpRHPSolution w n`. -/
noncomputable def otpCanonModelSol (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) :
    ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  otpTransformR w (otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)))

/-- Definitional formula for `otpCanonModelSol`. -/
theorem otpCanonModelSol_def (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) :
    otpCanonModelSol w ρ r n =
      otpTransformR w (otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n))) := by rfl

/-- End-to-end steepest-descent equivalence: for an analytic periodic weight `w` of strip width
`ρ`, `0 < r < ρ`, and `n ≥ 2`, `otpCanonModelSol w ρ r n` solves `IsModelPeriodicRHP`. -/
theorem isModelPeriodicRHP_otpCanonModelSol {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ) {n : ℕ} (hn : 2 ≤ n) :
    IsModelPeriodicRHP r (otpModelConstMInv w) (otpModelJumpG w ρ r n)
      (otpCanonModelSol w ρ r n) := by
  rw [otpCanonModelSol_def]
  exact isModelPeriodicRHP_otpTransformR hr
    (isSteepestSProblem_otpTransformS hw hr hrρ (by omega)
      (isSteepestFProblem_otpTransformF hw (by omega) (isMatrixOTPProblem_otpRHPSolution hw hn)))

/-! ### 3. Concrete Errata Witnesses for Section 3.3 -/

/-- Counterexample witnessing the `(3.26)`--`(3.27)` and `(3.35)` errata: at `w = 2`, the printed
outer parametrix limit `[[0, 2], [-1/2, 0]] e^{2C}` and its inverse `e^{-2C} [[0, -2], [1/2, 0]]`
differ from `otpModelConstM w` and `otpModelConstMInv w`, and fail `IsParametrixMProblem`. -/
theorem not_printed_parametrixM_two :
    let w : ℂ → ℂ := fun _ ↦ (2 : ℂ)
    let C : ℂ := (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)
    let M_pr_top : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (2 * C) • !![0, 2; -(1 / 2 : ℂ), 0]
    let M_pr : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ if 0 < z.im then M_pr_top else 1
    let MInv_pr : Matrix (Fin 2) (Fin 2) ℂ :=
      Complex.exp (-2 * C) • !![0, -2; (1 / 2 : ℂ), 0]
    M_pr_top ≠ otpModelConstM w ∧
      MInv_pr ≠ otpModelConstMInv w ∧
      ¬ IsParametrixMProblem w M_pr := by
  intro w C M_pr_top M_pr MInv_pr
  have he2C : Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) = (2 : ℂ) := by
    have hC : (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ) = ((2 : ℝ)⁻¹ * Real.log 2 : ℝ) := by
      simp only [w, show (fun x : ℝ ↦ ((2 : ℂ)).re) = fun _ ↦ (2 : ℝ) from rfl, szegoConst_two]
    rw [hC, show (2 : ℂ) * (((2 : ℝ)⁻¹ * Real.log 2 : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have heneg2C : Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) = (1 / 2 : ℂ) := by
    rw [show -2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ) =
      -(2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) by ring, Complex.exp_neg, he2C]
    norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun hP ↦ ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    dsimp only [M_pr_top, C] at h01
    rw [otpModelConstM_def] at h01
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, he2C] at h01
    norm_num at h01
  · have h10 := congrFun (congrFun h 1) 0
    dsimp only [MInv_pr, C] at h10
    rw [otpModelConstMInv_def] at h10
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, heneg2C] at h10
    norm_num at h10
  · have huniq := eq_otpParametrixM_of_isParametrixMProblem hP (z := Complex.I) (by simp)
    simp only [M_pr, otpParametrixM_def, Complex.I_im, zero_lt_one, ↓reduceIte] at huniq
    have h01 := congrFun (congrFun huniq 0) 1
    dsimp only [M_pr_top, C] at h01
    rw [otpModelConstM_def] at h01
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, he2C] at h01
    norm_num at h01

/-- Counterexample witnessing the `(3.36)` erratum: at `w = 1, r = 1/2, n = 2`, the printed
jump `G_printed` (`-2` on `L_r` and `-1/2` on `L_{-r}^-`) disagrees with `otpModelJumpG` at
`± i / 2` and fails `IsModelPeriodicRHP` for `otpCanonModelSol (fun _ ↦ 1) 1 (1/2) 2`. -/
theorem not_printed_modelJumpG_one :
    let w : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let G_pr : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      if 0 ≤ z.im then
        !![1, -2 * Complex.exp (Complex.I * 3 * z) * (szegoDExtPlus w 1 z) ^ 2 * (w z)⁻¹; 0, 1]
      else
        !![1, 0;
           -(1 / 2 : ℂ) * Complex.exp (-Complex.I * 3 * z) *
             (szegoDExtMinus w 1 z) ^ 2 * (w z)⁻¹, 1]
    G_pr ((1 / 2 : ℝ) * Complex.I) ≠ otpModelJumpG w 1 (1 / 2) 2 ((1 / 2 : ℝ) * Complex.I) ∧
      G_pr (-(1 / 2 : ℝ) * Complex.I) ≠ otpModelJumpG w 1 (1 / 2) 2 (-(1 / 2 : ℝ) * Complex.I) ∧
      ¬ IsModelPeriodicRHP (1 / 2) (otpModelConstMInv w) G_pr (otpCanonModelSol w 1 (1 / 2) 2) := by
  intro w G_pr
  have htrue := isModelPeriodicRHP_otpCanonModelSol isAnalyticPeriodicWeight_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (le_rfl : 2 ≤ 2)
  have hG_diff_top : G_pr ((1 / 2 : ℝ) * Complex.I) ≠
      otpModelJumpG w 1 (1 / 2) 2 ((1 / 2 : ℝ) * Complex.I) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have hDp : szegoDExtPlus w 1 ((1 / 2 : ℝ) * Complex.I) = 1 :=
      szegoDExtPlus_one (by simp; norm_num)
    simp only [G_pr, otpModelJumpG_def, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num,
      ↓reduceIte, hDp, w, show (fun x : ℝ ↦ ((1 : ℂ)).re) = fun _ ↦ (1 : ℝ) from rfl,
      szegoConst_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, inv_one, one_pow,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.reduceMul, Nat.add_one_sub_one, Nat.cast_ofNat] at h01
    have hne : Complex.exp (Complex.I * 3 * (↑(1 / 2 : ℝ) * Complex.I)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hcoeff : (-2 : ℂ) = 1 / 2 := mul_right_cancel₀ hne h01
    norm_num at hcoeff
  have hG_diff_bot : G_pr (-(1 / 2 : ℝ) * Complex.I) ≠
      otpModelJumpG w 1 (1 / 2) 2 (-(1 / 2 : ℝ) * Complex.I) := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    have hDm : szegoDExtMinus w 1 (-(1 / 2 : ℝ) * Complex.I) = 1 :=
      szegoDExtMinus_one (by simp; norm_num)
    have him : ¬ (0 : ℝ) ≤ (-(1 / 2 : ℝ) * Complex.I).im := by simp
    simp only [G_pr, otpModelJumpG_def, him, ↓reduceIte, hDm, w, one_pow, inv_one, mul_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.reduceMul, Nat.add_one_sub_one, Nat.cast_ofNat] at h10
    have hne : Complex.exp (-Complex.I * 3 * (-(1 / 2 : ℝ) * Complex.I)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hcoeff : (-(1 / 2 : ℂ)) = 2 := mul_right_cancel₀ hne h10
    norm_num at hcoeff
  refine ⟨hG_diff_top, hG_diff_bot, fun hbad ↦ ?_⟩
  obtain ⟨_, _, ⟨RIU, ROU, RIL, ROL, _, _, _, _, hRIU_l, hROU_l, _, _, hjU_t, _⟩, _, _⟩ := htrue
  obtain ⟨_, _, ⟨RIU', ROU', RIL', ROL', _, _, _, _, hRIU_l', hROU_l', _, _, hjU_b, _⟩, _, _⟩ :=
    hbad
  have : Filter.NeBot (𝓝[{z : ℂ | z.im < (1 / 2 : ℝ)}] ((0 : ℝ) + (1 / 2 : ℝ) * Complex.I)) :=
    nhdsWithin_im_lt_neBot (1 / 2) 0
  have : Filter.NeBot (𝓝[{z : ℂ | (1 / 2 : ℝ) < z.im}] ((0 : ℝ) + (1 / 2 : ℝ) * Complex.I)) :=
    nhdsWithin_im_gt_neBot (1 / 2) 0
  have hI : RIU 0 = RIU' 0 := tendsto_nhds_unique (hRIU_l 0) (hRIU_l' 0)
  have hO : ROU 0 = ROU' 0 := tendsto_nhds_unique (hROU_l 0) (hROU_l' 0)
  have hmul_eq : ROU 0 * otpModelJumpG w 1 (1 / 2) 2 ((1 / 2 : ℝ) * Complex.I) =
      ROU 0 * G_pr ((1 / 2 : ℝ) * Complex.I) := by
    have h1 := hjU_t 0 ⟨le_rfl, Real.two_pi_pos.le⟩
    have h2 := hjU_b 0 ⟨le_rfl, Real.two_pi_pos.le⟩
    simp only [Complex.ofReal_zero, zero_add] at h1 h2
    rw [← h1, hI, h2, hO]
  have hint_exp (m : ℤ) :
      ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
    split_ifs with hm
    · subst hm; simp
    · have hmC : Complex.I * (m : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
      have hder : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ (Complex.I * (m : ℂ))⁻¹ *
              Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
            (Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ))) τ := fun τ _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
            (Complex.I * (m : ℂ)) τ := by
          simpa using ((hasDerivAt_id τ).ofReal_comp).const_mul (Complex.I * (m : ℂ))
        refine (((Complex.hasDerivAt_exp _).comp τ hd).const_mul
          (Complex.I * (m : ℂ))⁻¹).congr_deriv ?_
        rw [mul_left_comm, inv_mul_cancel₀ hmC, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
      have h2pi : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi,
        Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hadd_int (a b : ℂ) :
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))) =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (a * (τ : ℂ))) +
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (b * (τ : ℂ)) :=
    intervalIntegral.integral_add
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
  have hY01 (z : ℂ) (hz : 0 < z.im) :
      otpCauchyOp (fun _ : ℝ ↦ (1 : ℝ)) (firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2) z =
        (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * z) := by
    have hs := hasSum_exp_neg_I_mul_otpCauchyOp_of_im_pos isPeriodicWeight_one
      (f := firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2) (by
        simp only [firstKindMonicOTP_one (by norm_num : 1 ≤ 2)]; fun_prop) 2 hz
    have hcos_eq : ∀ τ : ℝ, firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) * ((1 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (τ : ℂ)) +
          Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (τ : ℂ))) := fun τ ↦ by
      rw [firstKindMonicOTP_one (by norm_num : 1 ≤ 2), Complex.cos]
      simp only [Nat.cast_ofNat]; push_cast; ring
    have hs' : HasSum (fun k : ℕ ↦ if k = 2 then (1 / 2 : ℂ) else 0)
        (Complex.exp (-Complex.I * (2 : ℂ) * z) *
          otpCauchyOp (fun _ : ℝ ↦ (1 : ℝ)) (firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2) z) := by
      refine hs.congr_fun fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : ∫ τ in (0 : ℝ)..(2 * Real.pi),
            firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) * ((1 : ℝ) : ℂ) = 0 := by
          rw [intervalIntegral.integral_congr fun τ _ ↦ hcos_eq τ,
            intervalIntegral.integral_const_mul, hadd_int, hint_exp 2, hint_exp (-2)]
          simp
        rw [h0]; simp
      · have hintk : (∫ τ in (0 : ℝ)..(2 * Real.pi),
              firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) *
                Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * ((1 : ℝ) : ℂ)) =
            if k = 2 then (Real.pi : ℂ) else 0 := by
          have hfn : ∀ τ : ℝ, firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) *
                Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * ((1 : ℝ) : ℂ) =
              (1 / 2 : ℂ) *
                (Complex.exp (Complex.I * (((2 - (k : ℤ) : ℤ) : ℂ)) * (τ : ℂ)) +
                  Complex.exp (Complex.I * (((-2 - (k : ℤ) : ℤ) : ℂ)) * (τ : ℂ))) := fun τ ↦ by
            calc firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) *
                  Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * ((1 : ℝ) : ℂ)
                = (firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2 (τ : ℂ) * ((1 : ℝ) : ℂ)) *
                    Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) := by ring
              _ = (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (τ : ℂ)) +
                    Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (τ : ℂ))) *
                    Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) := by rw [hcos_eq τ]
              _ = (1 / 2 : ℂ) *
                    (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (τ : ℂ) +
                        -Complex.I * (k : ℂ) * (τ : ℂ)) +
                      Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (τ : ℂ) +
                        -Complex.I * (k : ℂ) * (τ : ℂ))) := by
                  simp only [Complex.exp_add]; ring
              _ = _ := by
                  simp only [Int.cast_sub, Int.cast_ofNat, Int.cast_neg, Int.cast_natCast]
                  congr 2 <;> congr 1 <;> ring
          rw [intervalIntegral.integral_congr fun τ _ ↦ hfn τ,
            intervalIntegral.integral_const_mul, hadd_int,
            hint_exp (2 - (k : ℤ)), hint_exp (-2 - (k : ℤ))]
          have hne2 : (-2 - (k : ℤ)) ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2, add_zero]
          by_cases hk2 : k = 2
          · subst hk2; simp
          · have hne1 : (2 - (k : ℤ)) ≠ 0 := by omega
            simp [hk2, hne1]
        simp only [hk0, ↓reduceIte, hintk]
        by_cases hk2 : k = 2
        · subst hk2
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          simp only [↓reduceIte, Nat.cast_ofNat, sub_self, mul_zero, zero_mul, Complex.exp_zero,
            mul_one]
          field_simp [hpi]
        · simp [hk2]
    have hsum_eq := hs'.unique (hasSum_ite_eq (2 : ℕ) (1 / 2 : ℂ))
    have hmul := congrArg (Complex.exp (Complex.I * (2 : ℂ) * z) * ·) hsum_eq
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * 2 * z + -Complex.I * 2 * z = 0 by ring,
      Complex.exp_zero, one_mul] at hmul
    rw [hmul]; ring_nf
  have hR00 : ∀ z : ℂ, (1 / 2 : ℝ) < z.im → otpCanonModelSol w 1 (1 / 2) 2 z 0 0 = 1 := by
    intro z hz
    have hz0 : 0 < z.im := (by norm_num : (0 : ℝ) < 1 / 2).trans hz
    have hDp : szegoDExtPlus w 1 z = 1 := szegoDExtPlus_one (by linarith)
    have hC1 : szegoConst (fun _ : ℝ ↦ (1 : ℝ)) = 0 := szegoConst_one
    rw [otpCanonModelSol_def, otpTransformR_def, ite_eq_left hz0, otpTransformS_def,
      otpTransformV_def, ite_eq_left hz.le, otpTransformF_def, otpTransformU_def, ite_eq_left hz0]
    simp only [otpRHPSolution_def, otpModelConstMInv_def, w, Complex.one_re, hDp, hC1,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, inv_one, mul_one, Nat.cast_ofNat,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    have hy01 : otpCauchyOp (fun _ : ℝ ↦ (1 : ℝ)) (firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) 2) z =
        (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * z) := hY01 z hz0
    rw [hy01]
    have hexp0 : Complex.exp (-Complex.I * 2 * z) * Complex.exp (2 * Complex.I * z) *
        Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
      simp only [← Complex.exp_add]; rw [show -Complex.I * 2 * z + 2 * Complex.I * z +
        Complex.I * z + -Complex.I * z = 0 by ring, Complex.exp_zero]
    linear_combination (norm := ring) (1 : ℂ) * hexp0
  have hROU00 : ROU 0 0 0 = 1 := by
    have h0 := (matrix_tendsto_iff.mp (hROU_l 0)) 0 0
    have h1 : Tendsto (fun z : ℂ ↦ otpCanonModelSol w 1 (1 / 2) 2 z 0 0)
        (𝓝[{z : ℂ | (1 / 2 : ℝ) < z.im}] ((0 : ℝ) + (1 / 2 : ℝ) * Complex.I)) (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun z hz ↦ (hR00 z hz).symm)
    exact tendsto_nhds_unique h0 h1
  have h01_eq := congrFun (congrFun hmul_eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hROU00, one_mul] at h01_eq
  have hDp0 : szegoDExtPlus w 1 ((1 / 2 : ℝ) * Complex.I) = 1 :=
    szegoDExtPlus_one (by simp; norm_num)
  have hC0 : szegoConst (fun x : ℝ ↦ (w x).re) = 0 := by simpa [w] using szegoConst_one
  have him0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) * Complex.I).im := by simp
  simp only [otpModelJumpG_def, G_pr, him0, ↓reduceIte, hDp0, hC0, w, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, inv_one, one_pow, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.reduceMul, Nat.add_one_sub_one,
    Nat.cast_ofNat] at h01_eq
  have h01_sub : (1 / 2 : ℂ) * Complex.exp (Complex.I * 3 * ((1 / 2 : ℝ) * Complex.I)) =
      -2 * Complex.exp (Complex.I * 3 * ((1 / 2 : ℝ) * Complex.I)) := by
    linear_combination h01_eq
  have hne : Complex.exp (Complex.I * 3 * ((1 / 2 : ℝ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
  have hcoeff : (1 / 2 : ℂ) = -2 := mul_right_cancel₀ hne h01_sub
  norm_num at hcoeff

end Papers.arxiv_2103_03601

end
