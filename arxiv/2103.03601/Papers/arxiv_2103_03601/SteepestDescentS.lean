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
public import Papers.arxiv_2103_03601.SzegoFunction
public import Papers.arxiv_2103_03601.SteepestDescentF

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Second Steepest-Descent Transformation `F ↦ S` (Section 3.2, Lemma 3.2)

Formalization of the UDL jump factorization `(3.15)` and the second Deift--Zhou steepest descent
transformation `S(z) = F(z) V(z)` (`(3.15)`--`(3.25)`, Lemma 3.2) from Section 3.2
(`lines 672-805`) of *The Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric
Polynomial* (`main.tex`, `arXiv:2103.03601`).

## Main declarations

* `otpModelConstM`, `otpModelConstMInv`, `otpModelConstM_mul_inv`, `otpModelConstMInv_mul`,
  `otpFJump_eq_mul`.
* `otpTransformV`, `otpTransformS`, `IsSteepestSProblem`.
* `isSteepestSProblem_otpTransformS`, `isSteepestFProblem_of_isSteepestSProblem`.
* `not_printed_factorization_two`, `not_printed_S_jump_one`: explicit refutations of the
  `(3.15)` and `(3.24)` source discrepancies.

## Source correspondence & errata

* Eq. `(3.15)`--`(3.25)` (`lines 672-805`), Lemma 3.2.
* Errata repaired: Eq. `(3.15)` omits `e^{2C}` and uses `(1/2, 2, -1/2)` instead of
  `(2, (1/2) e^{2C}, -2 e^{-2C})` (`not_printed_factorization_two`); Eq. `(3.21)`--`(3.24)` inherit
  `1/2` vs `2`, and `(3.24)` inverts the jump matrix on `[0, 2π]` (`not_printed_S_jump_one`).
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

private lemma matrix_differentiableOn_smul {s : Set ℂ} {c : ℂ → ℂ}
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hc : DifferentiableOn ℂ c s)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) s) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (c z • A z) i j) s := fun i j z hz ↦
  (hc z hz).smul (hA i j z hz)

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

private lemma unit_lower_tri_mul (a b : ℂ) :
    (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; b, 1] = !![1, 0; a + b, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma tendsto_bdy_mul {R B f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {L : Matrix (Fin 2) (Fin 2) ℂ} {P : ℂ → Prop} {p : ℂ} {s t : Set ℂ}
    (hA : Tendsto R (𝓝[{z : ℂ | P z}] p) (𝓝 L)) (ht : IsOpen t) (hpt : p ∈ t)
    (hs : IsOpen s) (hps : p ∈ s)
    (hB : ∀ i j, DifferentiableOn ℂ (fun z ↦ B z i j) s)
    (heq : ∀ w : ℂ, P w → w ∈ t → R w * B w = f w) :
    Tendsto f (𝓝[{z : ℂ | P z}] p) (𝓝 (L * B p)) := by
  refine (matrix_mul_tendsto hA
    ((matrix_continuousAt_of_differentiableOn hs hB hps).tendsto.mono_left
      nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht.mem_nhds hpt)] with w h1 h2
  exact heq w h1 h2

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

private lemma differentiableOn_exp_smul_one (k : ℂ) :
    ∀ i j, DifferentiableOn ℂ
      (fun z ↦ (Complex.exp (k * z) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) Set.univ :=
  matrix_differentiableOn_smul (Complex.differentiable_exp.comp (by fun_prop)).differentiableOn
    fun _ _ ↦ differentiableOn_const _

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

/-! ### 1. UDL Factorization (Eq. (3.15)) and Constant Parametrix Matrix -/

/-- Repaired upper constant parametrix matrix `M_+ = [[0, (1/2) e^{2C}], [-2 e^{-2C}, 0]]`. -/
noncomputable def otpModelConstM (w : ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ));
     -2 * Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)), 0]

/-- Definitional formula for `otpModelConstM`. -/
theorem otpModelConstM_def (w : ℂ → ℂ) :
    otpModelConstM w =
      !![0, (1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ));
         -2 * Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)), 0] := by rfl

/-- Explicit inverse `M_+⁻¹ = [[0, -(1/2) e^{2C}], [2 e^{-2C}, 0]]` of `otpModelConstM w`. -/
noncomputable def otpModelConstMInv (w : ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ));
     2 * Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)), 0]

/-- Definitional formula for `otpModelConstMInv`. -/
theorem otpModelConstMInv_def (w : ℂ → ℂ) :
    otpModelConstMInv w =
      !![0, -(1 / 2 : ℂ) * Complex.exp (2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ));
         2 * Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)), 0] := by rfl

/-- Right inverse identity `otpModelConstM w * otpModelConstMInv w = 1`. -/
@[simp] theorem otpModelConstM_mul_inv (w : ℂ → ℂ) :
    otpModelConstM w * otpModelConstMInv w = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpModelConstM_def, otpModelConstMInv_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      mul_zero, zero_mul, add_zero, zero_add]
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp

/-- Left inverse identity `otpModelConstMInv w * otpModelConstM w = 1`. -/
@[simp] theorem otpModelConstMInv_mul (w : ℂ → ℂ) :
    otpModelConstMInv w * otpModelConstM w = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpModelConstM_def, otpModelConstMInv_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      mul_zero, zero_mul, add_zero, zero_add]
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp
  · rw [mul_mul_mul_comm, ← Complex.exp_add]; simp

/-- Repaired UDL factorization `(3.15)` of the first steepest-descent jump `otpFJump w ρ n x` on
`ℝ` for `1 ≤ n`. -/
theorem otpFJump_eq_mul {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    otpFJump w ρ n x =
      !![1, 0;
         2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
           (szegoDExtMinus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹, 1] *
        (Complex.exp (Complex.I * (x : ℂ)) • otpModelConstM w) *
        !![1, 0;
           2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
             (szegoDExtPlus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹, 1] := by
  have hfac := szegoDExtPlus_mul_szegoDExtMinus_ofReal hw x
  have hwx : ((w (x : ℂ)).re : ℂ) = w (x : ℂ) := Complex.ext rfl (by simp [hw.im_eq_zero x])
  rw [hwx] at hfac
  have hDp_ne : szegoDExtPlus w ρ (x : ℂ) ≠ 0 := szegoDExtPlus_ne_zero w ρ x
  have hDm_ne : szegoDExtMinus w ρ (x : ℂ) ≠ 0 := szegoDExtMinus_ne_zero w ρ x
  have heC_mul : Complex.exp (2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) *
      Complex.exp (-2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hw_eq : w (x : ℂ) = Complex.exp (2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) *
      szegoDExtPlus w ρ (x : ℂ) * szegoDExtMinus w ρ (x : ℂ) := by
    rw [mul_assoc, hfac, ← mul_assoc, heC_mul, one_mul]
  have hexp00 : Complex.exp (Complex.I * (x : ℂ)) *
      Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) =
      Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
  have hexp11 : Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (-2 * Complex.I * ((n - 1 : ℕ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub hn]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpFJump_def, otpModelConstM_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, add_zero, mul_zero,
      mul_one, one_mul]
  · rw [← hexp00]; ring
  · ring
  · rw [hw_eq, show (-2 : ℂ) * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ) =
        -(2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) by ring, Complex.exp_neg,
      show -Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ) =
        -(Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) by ring, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero _, hDp_ne, hDm_ne]; ring
  · rw [← hexp11]; ring

/-! ### 2. Second Transform `F ↦ S` (Eqs. (3.21)--(3.25), Lemma 3.2) -/

/-- Repaired second steepest-descent right multiplier `V(z)` (`(3.21)`), carrying factors `±2`
in the lower off-diagonal entries on `0 < ±Im z < r`. -/
noncomputable def otpTransformV (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if r ≤ z.im then
    Complex.exp (-Complex.I * z) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else if 0 < z.im then
    Complex.exp (-Complex.I * z) •
      !![1, 0;
         -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
           (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹, 1]
  else if z.im = 0 then
    1
  else if -r ≤ z.im then
    !![1, 0;
       2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
         (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹, 1]
  else
    1

/-- Definitional formula for `otpTransformV`. -/
theorem otpTransformV_def (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) (z : ℂ) :
    otpTransformV w ρ r n z =
      if r ≤ z.im then Complex.exp (-Complex.I * z) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else if 0 < z.im then
        Complex.exp (-Complex.I * z) •
          !![1, 0; -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹, 1]
      else if z.im = 0 then 1
      else if -r ≤ z.im then
        !![1, 0; 2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹, 1]
      else 1 := by rfl

/-- Second steepest-descent transform `S(z) = F(z) V(z)` (`(3.22)`). -/
noncomputable def otpTransformS (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  F z * otpTransformV w ρ r n z

/-- Definitional formula for `otpTransformS`. -/
theorem otpTransformS_def (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    otpTransformS w ρ r n F z = F z * otpTransformV w ρ r n z := by rfl

/-- Second steepest-descent periodic `2 × 2` matrix Riemann--Hilbert problem (`(3.23)`). -/
def IsSteepestSProblem (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ)
    (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Function.Periodic S (2 * Real.pi) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ S z i j) {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r}) ∧
    (∃ SIU SOU SIL SOL SPlus0 SMinus0 : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Continuous SIU ∧ Continuous SOU ∧ Continuous SIL ∧ Continuous SOL ∧
      Continuous SPlus0 ∧ Continuous SMinus0 ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + r * Complex.I)) (𝓝 (SIU x))) ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + r * Complex.I)) (𝓝 (SOU x))) ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - r * Complex.I)) (𝓝 (SIL x))) ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - r * Complex.I)) (𝓝 (SOL x))) ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (SPlus0 x))) ∧
      (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (SMinus0 x))) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        let t : ℂ := (x : ℂ) + r * Complex.I
        SIU x = SOU x * !![1, 0;
          -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
            (szegoDExtPlus w ρ t) ^ 2 * (w t)⁻¹, 1]) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), SPlus0 x = SMinus0 x * otpModelConstM w) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        let t : ℂ := (x : ℂ) - r * Complex.I
        SIL x = SOL x * !![1, 0;
          2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
            (szegoDExtMinus w ρ t) ^ 2 * (w t)⁻¹, 1])) ∧
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * z) • S z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto S (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- Definitional formula for `IsSteepestSProblem`. -/
theorem isSteepestSProblem_def (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ)
    (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSteepestSProblem w ρ r n S =
      (Function.Periodic S (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ S z i j) {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r}) ∧
        (∃ SIU SOU SIL SOL SPlus0 SMinus0 : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous SIU ∧ Continuous SOU ∧ Continuous SIL ∧ Continuous SOL ∧
          Continuous SPlus0 ∧ Continuous SMinus0 ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + r * Complex.I)) (𝓝 (SIU x))) ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + r * Complex.I)) (𝓝 (SOU x))) ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - r * Complex.I)) (𝓝 (SIL x))) ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - r * Complex.I)) (𝓝 (SOL x))) ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (SPlus0 x))) ∧
          (∀ x : ℝ, Tendsto S (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (SMinus0 x))) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            let t : ℂ := (x : ℂ) + r * Complex.I
            SIU x = SOU x * !![1, 0;
              -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
                (szegoDExtPlus w ρ t) ^ 2 * (w t)⁻¹, 1]) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), SPlus0 x = SMinus0 x * otpModelConstM w) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            let t : ℂ := (x : ℂ) - r * Complex.I
            SIL x = SOL x * !![1, 0;
              2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
                (szegoDExtMinus w ρ t) ^ 2 * (w t)⁻¹, 1])) ∧
        Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * z) • S z)
          (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
        Tendsto S (Filter.comap Complex.im Filter.atBot) (𝓝 1)) := by rfl

private noncomputable def otpVPos (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (s c : ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (s * z) •
    !![1, 0;
       c * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
         (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹, 1]

private noncomputable def otpVNeg (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (c : ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0;
     c * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
       (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹, 1]

private lemma otpVPos_mul (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {s₁ s₂ c₁ c₂ : ℂ}
    (hs : s₁ + s₂ = 0) (hc : c₁ + c₂ = 0) (z : ℂ) :
    otpVPos w ρ n s₁ c₁ z * otpVPos w ρ n s₂ c₂ z = 1 := by
  simp only [otpVPos, smul_mul_smul_comm, unit_lower_tri_mul, ← Complex.exp_add]
  rw [show s₁ * z + s₂ * z = (s₁ + s₂) * z by ring, hs, zero_mul, Complex.exp_zero, one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  linear_combination (norm := ring)
    (Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
      (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹) * hc

private lemma otpVNeg_mul (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {c₁ c₂ : ℂ} (hc : c₁ + c₂ = 0) (z : ℂ) :
    otpVNeg w ρ n c₁ z * otpVNeg w ρ n c₂ z = 1 := by
  simp only [otpVNeg, unit_lower_tri_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  linear_combination (norm := ring)
    (Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
      (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹) * hc

private lemma otpTransformV_of_ge (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ} (hz : r ≤ z.im) :
    otpTransformV w ρ r n z = Complex.exp (-Complex.I * z) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [otpTransformV_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

private lemma otpTransformV_of_pos_lt (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hz1 : 0 < z.im) (hz2 : z.im < r) :
    otpTransformV w ρ r n z = otpVPos w ρ n (-Complex.I) (-2) z := by
  rw [otpTransformV_def, ite_eq_right_iff.mpr fun h ↦ absurd hz2 h.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hz1 h]; rfl

private lemma otpTransformV_of_neg_ge (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hz1 : -r ≤ z.im) (hz2 : z.im < 0) : otpTransformV w ρ r n z = otpVNeg w ρ n 2 z := by
  rw [otpTransformV_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ absurd hz2 h.asymm,
    ite_eq_right_iff.mpr fun h ↦ absurd h hz2.ne,
    ite_eq_left_iff.mpr fun h ↦ absurd hz1 h]; rfl

private lemma otpTransformV_of_lt_neg (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hr : 0 < r) (hz : z.im < -r) : otpTransformV w ρ r n z = 1 := by
  rw [otpTransformV_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ absurd hz h.not_gt]

private lemma otpTransformV_inv_of_ge (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ} (hz : r ≤ z.im) :
    (otpTransformV w ρ r n z)⁻¹ = Complex.exp (Complex.I * z) • 1 := by
  rw [otpTransformV_of_ge w ρ r n hz]
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one, ← Complex.exp_add,
    show -Complex.I * z + Complex.I * z = 0 by ring, Complex.exp_zero, one_smul]

private lemma otpTransformV_inv_of_pos_lt (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hz1 : 0 < z.im) (hz2 : z.im < r) :
    (otpTransformV w ρ r n z)⁻¹ = otpVPos w ρ n Complex.I 2 z := by
  rw [otpTransformV_of_pos_lt w ρ r n hz1 hz2]
  exact Matrix.inv_eq_right_inv (otpVPos_mul w ρ n (neg_add_cancel _) (by norm_num) z)

private lemma otpTransformV_inv_of_neg_ge (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hz1 : -r ≤ z.im) (hz2 : z.im < 0) :
    (otpTransformV w ρ r n z)⁻¹ = otpVNeg w ρ n (-2) z := by
  rw [otpTransformV_of_neg_ge w ρ r n hz1 hz2]
  exact Matrix.inv_eq_right_inv (otpVNeg_mul w ρ n (by norm_num) z)

private lemma otpTransformV_inv_of_lt_neg (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) {z : ℂ}
    (hr : 0 < r) (hz : z.im < -r) : (otpTransformV w ρ r n z)⁻¹ = 1 := by
  rw [otpTransformV_of_lt_neg w ρ r n hr hz, inv_one]

private lemma periodic_otpTransformV {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (r : ℝ) (n : ℕ) : Function.Periodic (otpTransformV w ρ r n) (2 * Real.pi) := fun z ↦ by
  have h1 : Complex.exp (-Complex.I * (z + 2 * (Real.pi : ℂ))) = Complex.exp (-Complex.I * z) := by
    simpa using exp_neg_nat_mul_periodic 1 z
  have h2 := exp_nat_mul_periodic (2 * n - 1) z
  have h3 := exp_neg_nat_mul_periodic (2 * n - 1) z
  rw [otpTransformV_def, otpTransformV_def, show (z + 2 * (Real.pi : ℂ)).im = z.im by simp]
  split_ifs
  · simp only [h1]
  · simp only [h1, h2, szegoDExtPlus_add_two_pi, hw.periodic z]
  · rfl
  · simp only [h3, szegoDExtMinus_add_two_pi, hw.periodic z]
  · rfl

private lemma differentiableOn_otpVPos {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (n : ℕ) (s c : ℂ) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpVPos w ρ n s c z i j) {z : ℂ | |z.im| < ρ} :=
  matrix_differentiableOn_smul (Complex.differentiable_exp.comp (by fun_prop)).differentiableOn
    (differentiableOn_unit_lower _
      (differentiableOn_szegoSq_div_w hw c (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
        (szegoDExtPlus w ρ) (differentiableOn_szegoDExtPlus_strip hw)))

private lemma differentiableOn_otpVNeg {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (n : ℕ) (c : ℂ) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpVNeg w ρ n c z i j) {z : ℂ | |z.im| < ρ} :=
  differentiableOn_unit_lower _
    (differentiableOn_szegoSq_div_w hw c (-Complex.I * ((2 * n - 1 : ℕ) : ℂ))
      (szegoDExtMinus w ρ) (differentiableOn_szegoDExtMinus_strip hw))

private lemma differentiableOn_otpTransformV_aux {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (G GUp GBPos GBNeg : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hGUp_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ GUp z i j) Set.univ)
    (hGBPos_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ GBPos z i j) {z : ℂ | |z.im| < ρ})
    (hGBNeg_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ GBNeg z i j) {z : ℂ | |z.im| < ρ})
    (hG_up : ∀ z : ℂ, r ≤ z.im → G z = GUp z)
    (hG_bpos : ∀ z : ℂ, 0 < z.im → z.im < r → G z = GBPos z)
    (hG_bneg : ∀ z : ℂ, -r ≤ z.im → z.im < 0 → G z = GBNeg z)
    (hG_lo : ∀ z : ℂ, z.im < -r → G z = 1) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r} := by
  intro i j z hz
  rcases lt_or_gt_of_ne hz.1 with hlt0 | hgt0
  · have hner : z.im ≠ -r := fun h ↦ hz.2 (by simp [h, abs_of_pos hr])
    rcases lt_or_gt_of_ne hner with hltr | hgtr
    · exact ((differentiableOn_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).differentiableAt
        Filter.univ_mem |>.congr_of_eventuallyEq
        (Eventually.mono ((open_im_lt (-r)).mem_nhds hltr) fun u hu ↦
          by simp [hG_lo u hu])).differentiableWithinAt
    · have hzρ : |z.im| < ρ := by rw [abs_of_neg hlt0]; linarith
      exact (((hGBNeg_diff i j).differentiableAt
        ((open_abs_im_lt ρ).mem_nhds hzρ)).congr_of_eventuallyEq
        (Eventually.mono (((open_im_gt (-r)).inter (open_im_lt 0)).mem_nhds ⟨hgtr, hlt0⟩)
          fun u hu ↦ by simp [hG_bneg u hu.1.le hu.2])).differentiableWithinAt
  · have hner : z.im ≠ r := fun h ↦ hz.2 (by simp [h, abs_of_pos hr])
    rcases lt_or_gt_of_ne hner with hltr | hgtr
    · have hzρ : |z.im| < ρ := by rw [abs_of_pos hgt0]; linarith
      exact (((hGBPos_diff i j).differentiableAt
        ((open_abs_im_lt ρ).mem_nhds hzρ)).congr_of_eventuallyEq
        (Eventually.mono (((open_im_gt 0).inter (open_im_lt r)).mem_nhds ⟨hgt0, hltr⟩)
          fun u hu ↦ by simp [hG_bpos u hu.1 hu.2])).differentiableWithinAt
    · exact (((hGUp_diff i j).differentiableAt Filter.univ_mem).congr_of_eventuallyEq
        (Eventually.mono ((open_im_gt r).mem_nhds hgtr) fun u hu ↦
          by simp [hG_up u hu.le])).differentiableWithinAt

private lemma otpFJump_mul_otpVPos {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    otpFJump w ρ n x * otpVPos w ρ n (-Complex.I) (-2) (x : ℂ) =
      otpVNeg w ρ n 2 (x : ℂ) * otpModelConstM w := by
  rw [otpFJump_eq_mul hw hn x, otpVPos, otpVNeg, mul_smul_comm,
    mul_assoc (_ * (Complex.exp (Complex.I * (x : ℂ)) • otpModelConstM w)),
    unit_lower_tri_mul]
  rw [show 2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
        (szegoDExtPlus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹ +
      (-2 : ℂ) * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
        (szegoDExtPlus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹ = 0 by ring]
  rw [show (!![1, 0; (0 : ℂ), 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp,
    mul_one, mul_smul_comm, smul_smul, ← Complex.exp_add,
    show -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 by ring, Complex.exp_zero, one_smul]

/-- Forward direction of Lemma 3.2: if `F` solves `IsSteepestFProblem`, then
`otpTransformS w ρ r n F` solves `IsSteepestSProblem`. -/
theorem isSteepestSProblem_otpTransformS {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ) {n : ℕ} (hn : 1 ≤ n)
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hF : IsSteepestFProblem w ρ n F) :
    IsSteepestSProblem w ρ r n (otpTransformS w ρ r n F) := by
  rw [isSteepestFProblem_def] at hF
  obtain ⟨hF_per, hF_diff, ⟨FP, FM, hFPc, hFMc, hFPl, hFMl, hF_jump⟩, hF_top, hF_bot⟩ := hF
  have hVPos_diff := differentiableOn_otpVPos hw n (-Complex.I) (-2)
  have hVNeg_diff := differentiableOn_otpVNeg hw n 2
  have hVUp_diff := differentiableOn_exp_smul_one (-Complex.I)
  have hV_diff := differentiableOn_otpTransformV_aux hr hrρ (otpTransformV w ρ r n)
    (fun z ↦ Complex.exp (-Complex.I * z) • 1)
    (otpVPos w ρ n (-Complex.I) (-2)) (otpVNeg w ρ n 2)
    hVUp_diff hVPos_diff hVNeg_diff
    (fun _ hz ↦ otpTransformV_of_ge w ρ r n hz)
    (fun _ h1 h2 ↦ otpTransformV_of_pos_lt w ρ r n h1 h2)
    (fun _ h1 h2 ↦ otpTransformV_of_neg_ge w ρ r n h1 h2)
    (fun _ hz ↦ otpTransformV_of_lt_neg w ρ r n hr hz)
  have hF_up_c := matrix_continuous_comp_line r hF_diff fun x ↦ by simp [hr.ne']
  have hF_lo_c : Continuous fun x : ℝ ↦ F ((x : ℂ) - r * Complex.I) := by
    simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      matrix_continuous_comp_line (-r) hF_diff fun x ↦ by simp [hr.ne']
  have hBPos_up_c :=
    matrix_continuous_comp_line r hVPos_diff fun x ↦ by simp [abs_of_pos hr, hrρ]
  have hUp_up_c : Continuous fun x : ℝ ↦
      Complex.exp (-Complex.I * ((x : ℂ) + r * Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (Complex.continuous_exp.comp (by fun_prop)).smul continuous_const
  have hBNeg_lo_c : Continuous fun x : ℝ ↦ otpVNeg w ρ n 2 ((x : ℂ) - r * Complex.I) := by
    simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      matrix_continuous_comp_line (-r) hVNeg_diff fun x ↦ by simp [abs_of_pos hr, hrρ]
  rw [isSteepestSProblem_def]
  refine ⟨fun z ↦ by simp only [otpTransformS_def, hF_per z, periodic_otpTransformV hw r n z],
    matrix_differentiableOn_mul (fun i j ↦ (hF_diff i j).mono fun _ h ↦ h.1) hV_diff,
    ⟨fun x ↦ F ((x : ℂ) + r * Complex.I) *
        otpVPos w ρ n (-Complex.I) (-2) ((x : ℂ) + r * Complex.I),
     fun x ↦ F ((x : ℂ) + r * Complex.I) *
       (Complex.exp (-Complex.I * ((x : ℂ) + r * Complex.I)) • 1),
     fun x ↦ F ((x : ℂ) - r * Complex.I) * otpVNeg w ρ n 2 ((x : ℂ) - r * Complex.I),
     fun x ↦ F ((x : ℂ) - r * Complex.I),
     fun x ↦ FP x * otpVPos w ρ n (-Complex.I) (-2) (x : ℂ),
     fun x ↦ FM x * otpVNeg w ρ n 2 (x : ℂ),
     hF_up_c.mul hBPos_up_c, hF_up_c.mul hUp_up_c, hF_lo_c.mul hBNeg_lo_c, hF_lo_c,
     hFPc.mul (matrix_continuous_comp_ofReal hVPos_diff fun x ↦ by simpa using hw.rho_pos),
     hFMc.mul (matrix_continuous_comp_ofReal hVNeg_diff fun x ↦ by simpa using hw.rho_pos),
     fun x ↦ tendsto_bdy_mul ((matrix_continuousAt_of_differentiableOn (open_im_ne 0) hF_diff
         (by simp [hr.ne'])).tendsto.mono_left nhdsWithin_le_nhds)
       (open_im_gt 0) (by simp [hr]) (open_abs_im_lt ρ) (by simp [abs_of_pos hr, hrρ])
       hVPos_diff (fun z h1 h2 ↦ by rw [otpTransformS_def, otpTransformV_of_pos_lt w ρ r n h2 h1]),
     fun x ↦ tendsto_bdy_mul ((matrix_continuousAt_of_differentiableOn (open_im_ne 0) hF_diff
         (by simp [hr.ne'])).tendsto.mono_left nhdsWithin_le_nhds)
       isOpen_univ (Set.mem_univ _) isOpen_univ (Set.mem_univ _) hVUp_diff
       (fun z (hz : r < z.im) _ ↦ by rw [otpTransformS_def, otpTransformV_of_ge w ρ r n hz.le]),
     fun x ↦ tendsto_bdy_mul ((matrix_continuousAt_of_differentiableOn (open_im_ne 0) hF_diff
         (by simp [hr.ne'])).tendsto.mono_left nhdsWithin_le_nhds)
       (open_im_lt 0) (by simp [hr]) (open_abs_im_lt ρ) (by simp [abs_of_pos hr, hrρ])
       hVNeg_diff
       (fun z h1 h2 ↦ by rw [otpTransformS_def, otpTransformV_of_neg_ge w ρ r n h1.le h2]),
     fun x ↦ ((matrix_continuousAt_of_differentiableOn (open_im_ne 0) hF_diff
         (by simp [hr.ne'])).tendsto.mono_left nhdsWithin_le_nhds).congr'
       (Eventually.mono self_mem_nhdsWithin fun z (hz : z.im < -r) ↦ by
         rw [otpTransformS_def, otpTransformV_of_lt_neg w ρ r n hr hz, mul_one]),
     fun x ↦ tendsto_bdy_mul (hFPl x) (open_im_lt r) (by simp [hr])
       (open_abs_im_lt ρ) (by simp [hw.rho_pos]) hVPos_diff
       (fun z h1 h2 ↦ by rw [otpTransformS_def, otpTransformV_of_pos_lt w ρ r n h1 h2]),
     fun x ↦ tendsto_bdy_mul (hFMl x) (open_im_gt (-r)) (by simp [hr])
       (open_abs_im_lt ρ) (by simp [hw.rho_pos]) hVNeg_diff
       (fun z h1 h2 ↦ by rw [otpTransformS_def, otpTransformV_of_neg_ge w ρ r n h2.le h1]),
     fun x _ ↦ by
       dsimp only [otpVPos]
       rw [mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc],
     fun x hx ↦ by
       dsimp only; rw [hF_jump x hx, mul_assoc, otpFJump_mul_otpVPos hw hn x, ← mul_assoc],
     fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · refine hF_top.congr' ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop r)] with z (hz : r ≤ z.im)
    rw [otpTransformS_def, otpTransformV_of_ge w ρ r n hz, mul_smul_comm, mul_one,
      smul_smul, ← Complex.exp_add, show Complex.I * z + -Complex.I * z = 0 by ring,
      Complex.exp_zero, one_smul]
  · refine hF_bot.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (-r))] with z (hz : z.im < -r)
    rw [otpTransformS_def, otpTransformV_of_lt_neg w ρ r n hr hz, mul_one]

/-- Converse direction of Lemma 3.2: if `S` solves `IsSteepestSProblem`, then
`z ↦ S z * (otpTransformV w ρ r n z)⁻¹` extends analytically across `Im z = ±r` to a solution
of `IsSteepestFProblem`. -/
theorem isSteepestFProblem_of_isSteepestSProblem {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ) {n : ℕ} (hn : 1 ≤ n)
    {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSteepestSProblem w ρ r n S) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsSteepestFProblem w ρ n F ∧
      ∀ z : ℂ, |z.im| ≠ r → F z = S z * (otpTransformV w ρ r n z)⁻¹ := by
  rw [isSteepestSProblem_def] at hS
  obtain ⟨hS_per, hS_diff, ⟨SIU, SOU, SIL, SOL, SPlus0, SMinus0, _, hSOUc, _, hSOLc,
      hSP0c, hSM0c, hSIU_lim, hSOU_lim, hSIL_lim, hSOL_lim, hSP0_lim, hSM0_lim,
      hjU, hj0, hjL⟩, hS_top, hS_bot⟩ := hS
  have hSIU_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot r) hSIU_lim
  have hSOU_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot r) hSOU_lim
  have hSIL_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot (-r))
    fun x ↦ by simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hSIL_lim x
  have hSOL_per := periodic_nhdsWithin_bdy hS_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot (-r))
    fun x ↦ by simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hSOL_lim x
  have hjU_all : ∀ x : ℝ, let t : ℂ := (x : ℂ) + r * Complex.I
      SIU x = SOU x * !![1, 0; -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
        (szegoDExtPlus w ρ t) ^ 2 * (w t)⁻¹, 1] :=
    eq_forall_real_of_periodic_eq_on_Icc hSIU_per (fun x ↦ by
      rw [hSOU_per x, show ((x + 2 * Real.pi : ℝ) : ℂ) + r * Complex.I =
        ((x : ℂ) + r * Complex.I) + 2 * (Real.pi : ℂ) by push_cast; ring,
        exp_nat_mul_periodic, szegoDExtPlus_add_two_pi, hw.periodic]) hjU
  have hjL_all : ∀ x : ℝ, let t : ℂ := (x : ℂ) - r * Complex.I
      SIL x = SOL x * !![1, 0; 2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * t) *
        (szegoDExtMinus w ρ t) ^ 2 * (w t)⁻¹, 1] :=
    eq_forall_real_of_periodic_eq_on_Icc hSIL_per (fun x ↦ by
      rw [hSOL_per x, show ((x + 2 * Real.pi : ℝ) : ℂ) - r * Complex.I =
        ((x : ℂ) - r * Complex.I) + 2 * (Real.pi : ℂ) by push_cast; ring,
        exp_neg_nat_mul_periodic, szegoDExtMinus_add_two_pi, hw.periodic]) hjL
  have hVPosInv_diff := differentiableOn_otpVPos hw n Complex.I 2
  have hVNegInv_diff := differentiableOn_otpVNeg hw n (-2)
  have hVUpInv_diff := differentiableOn_exp_smul_one Complex.I
  have hVInv_diff := differentiableOn_otpTransformV_aux hr hrρ
    (fun z ↦ (otpTransformV w ρ r n z)⁻¹) (fun z ↦ Complex.exp (Complex.I * z) • 1)
    (otpVPos w ρ n Complex.I 2) (otpVNeg w ρ n (-2)) hVUpInv_diff hVPosInv_diff hVNegInv_diff
    (fun _ hz ↦ otpTransformV_inv_of_ge w ρ r n hz)
    (fun _ h1 h2 ↦ otpTransformV_inv_of_pos_lt w ρ r n h1 h2)
    (fun _ h1 h2 ↦ otpTransformV_inv_of_neg_ge w ρ r n h1 h2)
    (fun _ hz ↦ otpTransformV_inv_of_lt_neg w ρ r n hr hz)
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    if z.im = r then Complex.exp (Complex.I * z) • SOU z.re
    else if z.im = -r then SOL z.re
    else S z * (otpTransformV w ρ r n z)⁻¹
  have hF_off : ∀ z : ℂ, |z.im| ≠ r → F z = S z * (otpTransformV w ρ r n z)⁻¹ := fun z hz ↦ by
    have h1 : z.im ≠ r := fun h ↦ hz (by simp [h, abs_of_pos hr])
    have h2 : z.im ≠ -r := fun h ↦ hz (by simp [h, abs_of_pos hr])
    dsimp [F]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun z ↦ by
    have hp : Complex.exp (Complex.I * (z + 2 * (Real.pi : ℂ))) = Complex.exp (Complex.I * z) := by
      simpa using exp_nat_mul_periodic 1 z
    have him : (z + 2 * (Real.pi : ℂ)).im = z.im := by simp
    have hre : (z + 2 * (Real.pi : ℂ)).re = z.re + 2 * Real.pi := by simp
    dsimp only [F]
    rw [him, hre, hp, hSOU_per z.re, hSOL_per z.re, hS_per z, periodic_otpTransformV hw r n z]
  have hF_diff_off : ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j)
      {z : ℂ | z.im ≠ 0 ∧ |z.im| ≠ r} := fun i j z hz ↦
    ((matrix_differentiableOn_mul hS_diff hVInv_diff i j).differentiableAt
      ((open_im_ne_and_abs_ne r).mem_nhds hz) |>.congr_of_eventuallyEq
      (Eventually.mono ((open_im_ne_and_abs_ne r).mem_nhds hz) fun u hu ↦
        by simp [hF_off u hu.2])).differentiableWithinAt
  have hF_diff_pos : ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) {z : ℂ | 0 < z.im} := by
    let upF : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun x ↦ Complex.exp (Complex.I * ((x : ℂ) + r * Complex.I)) • SOU x
    refine differentiableOn_matrix_glue (open_im_gt 0) r (fPlus := upF) (fMinus := upF)
      (fun i j ↦ (hF_diff_off i j).mono fun z ⟨(hz1 : 0 < z.im), (hz2 : z.im ≠ r)⟩ ↦
        ⟨hz1.ne', by rw [abs_of_pos hz1]; exact hz2⟩)
      ((Complex.continuous_exp.comp (by fun_prop)).smul hSOUc) (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      (fun x _ ↦ by dsimp [F, upF]; simp) (fun _ _ ↦ rfl)
    · refine (tendsto_bdy_mul (hSOU_lim x) isOpen_univ (Set.mem_univ _) isOpen_univ
        (Set.mem_univ _) hVUpInv_diff fun z (hz : r < z.im) _ ↦ by
          rw [hF_off z (by rw [abs_of_pos (hr.trans hz)]; exact hz.ne'),
            otpTransformV_inv_of_ge w ρ r n hz.le]).trans_eq
        (congrArg 𝓝 (by simp [upF]))
    · refine (tendsto_bdy_mul (hSIU_lim x) (open_im_gt 0) (by simp [hr]) (open_abs_im_lt ρ)
        (by simp [abs_of_pos hr, hrρ]) hVPosInv_diff fun z h1 h2 ↦ by
          rw [hF_off z (by rw [abs_of_pos h2]; exact h1.ne),
            otpTransformV_inv_of_pos_lt w ρ r n h2 h1]).trans_eq (congrArg 𝓝 ?_)
      rw [hjU_all x, mul_assoc]
      have hpr : !![(1 : ℂ), 0;
            -2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
              (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
              (w ((x : ℂ) + r * Complex.I))⁻¹, 1] *
          otpVPos w ρ n Complex.I 2 ((x : ℂ) + r * Complex.I) =
          Complex.exp (Complex.I * ((x : ℂ) + r * Complex.I)) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [otpVPos, mul_smul_comm, unit_lower_tri_mul, show -2 *
            Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
            (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
            (w ((x : ℂ) + r * Complex.I))⁻¹ + 2 *
            Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) + r * Complex.I)) *
            (szegoDExtPlus w ρ ((x : ℂ) + r * Complex.I)) ^ 2 *
            (w ((x : ℂ) + r * Complex.I))⁻¹ = 0 by ring]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hpr, mul_smul_comm, mul_one]
  have hF_diff_neg : ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) {z : ℂ | z.im < 0} := by
    refine differentiableOn_matrix_glue (open_im_lt 0) (-r) (fPlus := SOL) (fMinus := SOL)
      (fun i j ↦ (hF_diff_off i j).mono fun z ⟨(hz1 : z.im < 0), (hz2 : z.im ≠ -r)⟩ ↦
        ⟨hz1.ne, by rw [abs_of_neg hz1]; exact fun h ↦ hz2 (by linarith)⟩)
      hSOLc (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      (fun x _ ↦ by
        dsimp [F]; rw [ite_eq_right_iff.mpr fun h ↦ by simp at h; linarith,
          ite_eq_left_iff.mpr fun h ↦ by simp at h]; simp)
      (fun _ _ ↦ rfl)
    · refine (tendsto_bdy_mul
        (by simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hSIL_lim x)
        (open_im_lt 0) (by simp [hr]) (open_abs_im_lt ρ) (by simp [abs_of_pos hr, hrρ])
        hVNegInv_diff fun z h1 h2 ↦ by
          rw [hF_off z (by rw [abs_of_neg h2]; linarith),
            otpTransformV_inv_of_neg_ge w ρ r n h1.le h2]).trans_eq (congrArg 𝓝 ?_)
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      rw [hjL_all x, mul_assoc]
      have hpr : !![(1 : ℂ), 0;
            2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) - r * Complex.I)) *
              (szegoDExtMinus w ρ ((x : ℂ) - r * Complex.I)) ^ 2 *
              (w ((x : ℂ) - r * Complex.I))⁻¹, 1] *
          otpVNeg w ρ n (-2) ((x : ℂ) - r * Complex.I) = 1 := by
        rw [otpVNeg, unit_lower_tri_mul, show 2 *
            Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) - r * Complex.I)) *
            (szegoDExtMinus w ρ ((x : ℂ) - r * Complex.I)) ^ 2 *
            (w ((x : ℂ) - r * Complex.I))⁻¹ + (-2 : ℂ) *
            Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * ((x : ℂ) - r * Complex.I)) *
            (szegoDExtMinus w ρ ((x : ℂ) - r * Complex.I)) ^ 2 *
            (w ((x : ℂ) - r * Complex.I))⁻¹ = 0 by ring]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hpr, mul_one]
    · have hsol : Tendsto S (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) + (-r : ℝ) * Complex.I))
          (𝓝 (SOL x)) := by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hSOL_lim x
      refine hsol.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z.im < -r)
      rw [hF_off z (by rw [abs_of_neg (hz.trans (neg_lt_zero.mpr hr))]; linarith),
        otpTransformV_inv_of_lt_neg w ρ r n hr hz, mul_one]
  refine ⟨F, ?_, hF_off⟩
  rw [isSteepestFProblem_def]
  refine ⟨hF_per, fun i j z (hz : z.im ≠ 0) ↦ ?_,
    ⟨fun x ↦ SPlus0 x * otpVPos w ρ n Complex.I 2 (x : ℂ),
     fun x ↦ SMinus0 x * otpVNeg w ρ n (-2) (x : ℂ),
     hSP0c.mul (matrix_continuous_comp_ofReal hVPosInv_diff fun x ↦ by simpa using hw.rho_pos),
     hSM0c.mul (matrix_continuous_comp_ofReal hVNegInv_diff fun x ↦ by simpa using hw.rho_pos),
     fun x ↦ tendsto_bdy_mul (hSP0_lim x) (open_im_lt r) (by simp [hr]) (open_abs_im_lt ρ)
       (by simp [hw.rho_pos]) hVPosInv_diff fun z h1 h2 ↦ by
         rw [hF_off z (by rw [abs_of_pos h1]; exact h2.ne),
           otpTransformV_inv_of_pos_lt w ρ r n h1 h2],
     fun x ↦ tendsto_bdy_mul (hSM0_lim x) (open_im_gt (-r)) (by simp [hr]) (open_abs_im_lt ρ)
       (by simp [hw.rho_pos]) hVNegInv_diff fun z (h1 : z.im < 0) (h2 : -r < z.im) ↦ by
         rw [hF_off z (by rw [abs_of_neg h1]; linarith),
           otpTransformV_inv_of_neg_ge w ρ r n h2.le h1],
     fun x hx ↦ ?_⟩, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact ((hF_diff_neg i j).differentiableAt
        ((open_im_lt 0).mem_nhds hlt)).differentiableWithinAt
    · exact ((hF_diff_pos i j).differentiableAt
        ((open_im_gt 0).mem_nhds hgt)).differentiableWithinAt
  · dsimp only
    calc SPlus0 x * otpVPos w ρ n Complex.I 2 (x : ℂ)
        = SMinus0 x * otpModelConstM w * otpVPos w ρ n Complex.I 2 (x : ℂ) := by rw [hj0 x hx]
      _ = SMinus0 x * (otpVNeg w ρ n (-2) (x : ℂ) * otpVNeg w ρ n 2 (x : ℂ)) *
            otpModelConstM w * otpVPos w ρ n Complex.I 2 (x : ℂ) := by
          rw [otpVNeg_mul w ρ n (by norm_num), mul_one]
      _ = SMinus0 x * otpVNeg w ρ n (-2) (x : ℂ) *
            ((otpVNeg w ρ n 2 (x : ℂ) * otpModelConstM w) *
              otpVPos w ρ n Complex.I 2 (x : ℂ)) := by simp only [mul_assoc]
      _ = SMinus0 x * otpVNeg w ρ n (-2) (x : ℂ) *
            ((otpFJump w ρ n x * otpVPos w ρ n (-Complex.I) (-2) (x : ℂ)) *
              otpVPos w ρ n Complex.I 2 (x : ℂ)) := by
          rw [otpFJump_mul_otpVPos hw hn x]
      _ = (SMinus0 x * otpVNeg w ρ n (-2) (x : ℂ)) * otpFJump w ρ n x := by
          rw [mul_assoc (otpFJump w ρ n x), otpVPos_mul w ρ n (neg_add_cancel _) (by norm_num),
            mul_one]
  · refine hS_top.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop r)] with z (hz : r < z.im)
    rw [hF_off z (by rw [abs_of_pos (hr.trans hz)]; exact hz.ne'),
      otpTransformV_inv_of_ge w ρ r n hz.le, mul_smul_comm, mul_one]
  · refine hS_bot.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (-r))] with z (hz : z.im < -r)
    rw [hF_off z (by rw [abs_of_neg (hz.trans (neg_lt_zero.mpr hr))]; linarith),
      otpTransformV_inv_of_lt_neg w ρ r n hr hz, mul_one]

/-! ### 3. Concrete Errata Witnesses for Section 3.2 -/

/-- Counterexample witnessing the `(3.15)` erratum: at `w = 2` (`C = (1/2) log 2 ≠ 0`), the
printed UDL factorization omitting `e^{2C}` gives a nonzero `(2, 1)` entry `-3/8` at `x = 0`. -/
theorem not_printed_factorization_two (n : ℕ) :
    let w : ℂ → ℂ := fun _ ↦ (2 : ℂ)
    let L_pr : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1, 0;
         (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (0 : ℂ)) *
           (szegoDExtMinus w 1 0) ^ 2 * (w 0)⁻¹, 1]
    let M_pr : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; -(1 / 2 : ℂ), 0]
    let U_pr : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1, 0;
         (1 / 2 : ℂ) * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (0 : ℂ)) *
           (szegoDExtPlus w 1 0) ^ 2 * (w 0)⁻¹, 1]
    (L_pr * M_pr * U_pr) 1 0 = -(3 / 8 : ℂ) ∧
      L_pr * M_pr * U_pr ≠
        !![(szegoDExtPlus w 1 0) ^ 2 * (w 0)⁻¹, 2;
           0, (szegoDExtMinus w 1 0) ^ 2 * (w 0)⁻¹] := by
  intro w L_pr M_pr U_pr
  have h10 : (L_pr * M_pr * U_pr) 1 0 = -(3 / 8 : ℂ) := by
    simp only [L_pr, M_pr, U_pr, szegoDExtPlus_two (z := 0) (by norm_num),
      szegoDExtMinus_two (z := 0) (by norm_num), w, mul_zero, Complex.exp_zero, mul_one,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨h10, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 1) 0
  rw [h10] at h0; simp at h0

/-- Counterexample witnessing the `(3.24)` erratum: the printed constant jump matrix
`[[0, 2], [-1/2, 0]]⁻¹` differs from both `[[0, 2], [-1/2, 0]]` and the true `w = 1` jump
`otpModelConstM (fun _ ↦ 1)`. -/
theorem not_printed_S_jump_one :
    (!![(0 : ℂ), (2 : ℂ); -(1 / 2 : ℂ), 0])⁻¹ ≠ !![0, (2 : ℂ); -(1 / 2 : ℂ), 0] ∧
      (!![(0 : ℂ), (2 : ℂ); -(1 / 2 : ℂ), 0])⁻¹ ≠ otpModelConstM (fun _ : ℂ ↦ (1 : ℂ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 2; -(1 / 2 : ℂ), 0]
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by simp [A, Matrix.det_fin_two])
  constructor
  · intro h
    have h00 := congrFun (congrFun (h ▸ hmul) 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  · intro h
    have h00 := congrFun (congrFun (h ▸ hmul) 0) 0
    simp only [A, otpModelConstM_def, show (fun x : ℝ ↦ ((1 : ℂ)).re) = fun _ ↦ (1 : ℝ) from rfl,
      szegoConst_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h00
    norm_num at h00

end Papers.arxiv_2103_03601

end
