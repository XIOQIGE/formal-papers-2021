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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# First Steepest-Descent Transformation `Y ↦ F` (Section 3.1, Lemma 3.1)

Formalization of the first Deift--Zhou steepest descent transformation `F(z) = Y(z) U(z)`
(`(3.11)`--`(3.14)`, Lemma 3.1) from Section 3.1 (`lines 630-670`) of *The Strong Asymptotic
Analysis of the first kind Orthogonal Trigonometric Polynomial*
(`main.tex`, `arXiv:2103.03601`).

## Main declarations

* `otpTransformU`, `otpTransformF`, `otpFJump`, `IsSteepestFProblem`.
* `isSteepestFProblem_otpTransformF`, `isMatrixOTPProblem_of_isSteepestFProblem`.
* `not_printed_U_asymptotic_one`: explicit refutation of the `(1/2)` coefficient in `(3.11)`.

## Source correspondence & formalization notes

* Eq. `(3.11)`--`(3.14)` (`lines 630-670`), Lemma 3.1.
* Errata repaired: Eq. `(3.11)` prints `1/2` in the `(1, 1)` entry of `U(z)` instead of `2`
  (giving `(Y(it) U_printed(it))_{1,1} → 1/4 ≠ 1`, witnessed by `not_printed_U_asymptotic_one`);
  Eq. `(3.13)` inherits factor `2` in `(J_F)_{1,2}` instead of `1/2`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 0. Shared Matrix and Asymptotic Helpers -/

private lemma open_im_gt (a : ℝ) : IsOpen {z : ℂ | a < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma open_im_lt (b : ℝ) : IsOpen {z : ℂ | z.im < b} :=
  isOpen_lt Complex.continuous_im continuous_const

private lemma open_im_ne (y : ℝ) : IsOpen {z : ℂ | z.im ≠ y} :=
  isOpen_ne.preimage Complex.continuous_im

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

private lemma tendsto_exp_pos_mul_im_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr hm))).comp
      tendsto_comap)).congr fun z ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [Complex.norm_exp, show (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im by
    simp [Complex.mul_re]]

private lemma tendsto_exp_neg_mul_im_atBot {m : ℕ} (hm : 0 < m) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * (m : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atBot (Nat.cast_pos.mpr hm)).comp tendsto_comap)).congr fun z ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [Complex.norm_exp, show (-Complex.I * (m : ℂ) * z).re = (m : ℝ) * z.im by
    simp [Complex.mul_re]]

private lemma cos_nat_mul_ne_zero_of_im_ne_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos ((n : ℂ) * z) ≠ 0 := by
  intro h0; rw [Complex.cos_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0
  have him := congrArg Complex.im hk
  simp [Complex.mul_im] at him
  exact hz (him.resolve_left (by omega))

private lemma differentiableOn_diag_matrix {s : Set ℂ} {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a s) (hb : DifferentiableOn ℂ b s) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (!![a z, 0; 0, b z] : Matrix (Fin 2) (Fin 2) ℂ) i j) s :=
  fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exacts [ha, differentiableOn_const 0, differentiableOn_const 0, hb]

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

/-! ### 1. First Transform `Y ↦ F` (Eqs. (3.11)--(3.14), Lemma 3.1) -/

/-- Repaired first steepest-descent right multiplier `U(z)` (`(3.11)`), with factor `2` in the
`(1, 1)` entry so that `F(z) = Y(z) U(z) → I` as `Im z → ±∞`. -/
noncomputable def otpTransformU (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 < z.im then
    !![2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z, 0;
       0, Complex.exp (Complex.I * z) * (szegoDExtPlus w ρ z)⁻¹]
  else
    !![2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z, 0;
       0, Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹]

/-- Definitional formula for `otpTransformU`. -/
theorem otpTransformU_def (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (z : ℂ) :
    otpTransformU w ρ n z =
      if 0 < z.im then
        !![2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z, 0;
           0, Complex.exp (Complex.I * z) * (szegoDExtPlus w ρ z)⁻¹]
      else
        !![2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z, 0;
           0, Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
             (szegoDExtMinus w ρ z)⁻¹] := by rfl

/-- First steepest-descent transform `F(z) = Y(z) U(z)` (`(3.12)`). -/
noncomputable def otpTransformF (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ)
    (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Y z * otpTransformU w ρ n z

/-- Definitional formula for `otpTransformF`. -/
theorem otpTransformF_def (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ)
    (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    otpTransformF w ρ n Y z = Y z * otpTransformU w ρ n z := by rfl

/-- Repaired real-axis jump matrix `J_F(x)` for the first steepest-descent RHP (`(3.13)`),
carrying the missing overall factor `e^{2C}` and `(1/2) e^{ix}` in the `(1, 2)` entry. -/
noncomputable def otpFJump (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) •
    !![Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)) *
          (szegoDExtPlus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹,
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (x : ℂ));
       0,
        Complex.exp (-2 * Complex.I * ((n - 1 : ℕ) : ℂ) * (x : ℂ)) *
          (szegoDExtMinus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹]

/-- Definitional formula for `otpFJump`. -/
theorem otpFJump_def (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) (x : ℝ) :
    otpFJump w ρ n x =
      Complex.exp (2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) •
        !![Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)) *
              (szegoDExtPlus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹,
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (x : ℂ));
           0,
            Complex.exp (-2 * Complex.I * ((n - 1 : ℕ) : ℂ) * (x : ℂ)) *
              (szegoDExtMinus w ρ (x : ℂ)) ^ 2 * (w (x : ℂ))⁻¹] := by rfl

/-- First steepest-descent periodic `2 × 2` matrix Riemann--Hilbert problem (`(3.13)`). -/
def IsSteepestFProblem (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Function.Periodic F (2 * Real.pi) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) {z : ℂ | z.im ≠ 0}) ∧
    (∃ FPlus FMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Continuous FPlus ∧ Continuous FMinus ∧
      (∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (FPlus x))) ∧
      (∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (FMinus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), FPlus x = FMinus x * otpFJump w ρ n x) ∧
    Tendsto F (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto F (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- Definitional formula for `IsSteepestFProblem`. -/
theorem isSteepestFProblem_def (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSteepestFProblem w ρ n F =
      (Function.Periodic F (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) {z : ℂ | z.im ≠ 0}) ∧
        (∃ FPlus FMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous FPlus ∧ Continuous FMinus ∧
          (∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (FPlus x))) ∧
          (∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (FMinus x))) ∧
          ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), FPlus x = FMinus x * otpFJump w ρ n x) ∧
        Tendsto F (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
        Tendsto F (Filter.comap Complex.im Filter.atBot) (𝓝 1)) := by rfl

private noncomputable def otpUDiag (s₁ s₂ : ℂ) (D : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * Complex.exp (s₁ * z) * D z, 0; 0, Complex.exp (s₂ * z) * (D z)⁻¹]

private noncomputable def otpUDiagInv (s₁ s₂ : ℂ) (D : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 * Complex.exp (s₁ * z) * D z)⁻¹, 0; 0, Complex.exp (-s₂ * z) * D z]

private lemma otpTransformU_of_im_pos (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    otpTransformU w ρ n z = otpUDiag (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) z := by
  rw [otpTransformU_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]; rfl

private lemma otpTransformU_of_im_neg (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {z : ℂ} (hz : z.im < 0) :
    otpTransformU w ρ n z =
      otpUDiag (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
        (szegoDExtMinus w ρ) z := by
  rw [otpTransformU_def, ite_eq_right_iff.mpr fun h ↦ absurd hz h.asymm]; rfl

private lemma otpUDiag_mul_inv (s₁ s₂ : ℂ) {D : ℂ → ℂ} {z : ℂ} (hD : D z ≠ 0) :
    otpUDiag s₁ s₂ D z * otpUDiagInv s₁ s₂ D z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpUDiag, otpUDiagInv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add]
  · exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hD)
  · rw [mul_mul_mul_comm, ← Complex.exp_add, show s₂ * z + -s₂ * z = 0 by ring,
      Complex.exp_zero, inv_mul_cancel₀ hD, mul_one]

private lemma otpUDiagInv_mul (s₁ s₂ : ℂ) {D : ℂ → ℂ} {z : ℂ} (hD : D z ≠ 0) :
    otpUDiagInv s₁ s₂ D z * otpUDiag s₁ s₂ D z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpUDiag, otpUDiagInv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add]
  · exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hD)
  · rw [mul_mul_mul_comm, ← Complex.exp_add, show -s₂ * z + s₂ * z = 0 by ring,
      Complex.exp_zero, mul_inv_cancel₀ hD, mul_one]

private lemma otpTransformU_inv_of_im_pos (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (otpTransformU w ρ n z)⁻¹ =
      otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) z := by
  rw [otpTransformU_of_im_pos w ρ n hz]
  exact Matrix.inv_eq_right_inv (otpUDiag_mul_inv _ _ (szegoDExtPlus_ne_zero w ρ z))

private lemma otpTransformU_inv_of_im_neg (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) {z : ℂ} (hz : z.im < 0) :
    (otpTransformU w ρ n z)⁻¹ =
      otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
        (szegoDExtMinus w ρ) z := by
  rw [otpTransformU_of_im_neg w ρ n hz]
  exact Matrix.inv_eq_right_inv (otpUDiag_mul_inv _ _ (szegoDExtMinus_ne_zero w ρ z))

private lemma periodic_otpTransformU (w : ℂ → ℂ) (ρ : ℝ) (n : ℕ) :
    Function.Periodic (otpTransformU w ρ n) (2 * Real.pi) := fun z ↦ by
  have h1 := exp_nat_mul_periodic n z
  have h2 := exp_neg_nat_mul_periodic n z
  have h3 : Complex.exp (Complex.I * (z + 2 * (Real.pi : ℂ))) = Complex.exp (Complex.I * z) := by
    simpa using exp_nat_mul_periodic 1 z
  have h4 := exp_nat_mul_periodic (2 * n - 1) z
  rw [otpTransformU_def, otpTransformU_def, show (z + 2 * (Real.pi : ℂ)).im = z.im by simp]
  split_ifs
  · simp only [h1, h3, szegoDExtPlus_add_two_pi]
  · simp only [h2, h4, szegoDExtMinus_add_two_pi]

private lemma differentiableOn_otpUDiag {hs : Set ℂ} (s₁ s₂ : ℂ) {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D hs) (hD0 : ∀ z ∈ hs, D z ≠ 0) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpUDiag s₁ s₂ D z i j) hs :=
  differentiableOn_diag_matrix
    (((differentiable_const (2 : ℂ)).mul
      (Complex.differentiable_exp.comp (by fun_prop))).differentiableOn.mul hD)
    ((Complex.differentiable_exp.comp (by fun_prop)).differentiableOn.mul (hD.inv hD0))

private lemma differentiableOn_otpUDiagInv {hs : Set ℂ} (s₁ s₂ : ℂ) {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D hs) (hD0 : ∀ z ∈ hs, D z ≠ 0) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ otpUDiagInv s₁ s₂ D z i j) hs :=
  differentiableOn_diag_matrix
    ((((differentiable_const (2 : ℂ)).mul
      (Complex.differentiable_exp.comp (by fun_prop))).differentiableOn.mul hD).inv
        fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) (hD0 z hz))
    ((Complex.differentiable_exp.comp (by fun_prop)).differentiableOn.mul hD)

private lemma otpRHPJump_mul_otpUUpper {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    otpRHPJump (fun t : ℝ ↦ (w t).re) n x *
        otpUDiag (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ) =
      otpUDiag (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
        (szegoDExtMinus w ρ) (x : ℂ) * otpFJump w ρ n x := by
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
  have hexp2n : Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) *
      Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp11 : Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * (x : ℂ)) *
      Complex.exp (-2 * Complex.I * ((n - 1 : ℕ) : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub hn]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpRHPJump_def, otpUDiag, otpFJump_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, hwx]
  · rw [← hexp2n, hw_eq]; field_simp [Complex.exp_ne_zero _, hDp_ne, hDm_ne]
  · rw [hw_eq]; field_simp [hDp_ne]
  · rw [← hexp11, hw_eq]; field_simp [Complex.exp_ne_zero _, hDp_ne, hDm_ne]

private lemma two_mul_cos_mul_exp_pos_eq (n : ℕ) (z : ℂ) :
    2 * Complex.cos ((n : ℂ) * z) * Complex.exp (Complex.I * (n : ℂ) * z) =
      Complex.exp (Complex.I * ((2 * n : ℕ) : ℂ) * z) + 1 := by
  rw [Complex.cos]
  have h1 : Complex.exp ((n : ℂ) * z * Complex.I) * Complex.exp (Complex.I * (n : ℂ) * z) =
      Complex.exp (Complex.I * ((2 * n : ℕ) : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((n : ℂ) * z) * Complex.I) *
      Complex.exp (Complex.I * (n : ℂ) * z) = 1 := by
    rw [← Complex.exp_add, show -((n : ℂ) * z) * Complex.I + Complex.I * (n : ℂ) * z = 0 by ring,
      Complex.exp_zero]
  linear_combination h1 + h2

private lemma two_mul_cos_mul_exp_neg_eq (n : ℕ) (z : ℂ) :
    2 * Complex.cos ((n : ℂ) * z) * Complex.exp (-Complex.I * (n : ℂ) * z) =
      1 + Complex.exp (-Complex.I * ((2 * n : ℕ) : ℂ) * z) := by
  rw [Complex.cos]
  have h1 : Complex.exp ((n : ℂ) * z * Complex.I) *
      Complex.exp (-Complex.I * (n : ℂ) * z) = 1 := by
    rw [← Complex.exp_add, show (n : ℂ) * z * Complex.I + -Complex.I * (n : ℂ) * z = 0 by ring,
      Complex.exp_zero]
  have h2 : Complex.exp (-((n : ℂ) * z) * Complex.I) *
      Complex.exp (-Complex.I * (n : ℂ) * z) =
      Complex.exp (-Complex.I * ((2 * n : ℕ) : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination h1 + h2

private lemma tendsto_two_mul_cos_mul_exp_pos {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ 2 * Complex.cos ((n : ℂ) * z) * Complex.exp (Complex.I * (n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
  simpa [two_mul_cos_mul_exp_pos_eq] using
    (tendsto_exp_pos_mul_im_atTop (by omega : 0 < 2 * n)).add (tendsto_const_nhds (x := (1 : ℂ)))

private lemma tendsto_two_mul_cos_mul_exp_neg {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ 2 * Complex.cos ((n : ℂ) * z) * Complex.exp (-Complex.I * (n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℂ))).add
    (tendsto_exp_neg_mul_im_atBot (by omega : 0 < 2 * n))
  rw [add_zero] at h
  exact h.congr fun z ↦ (two_mul_cos_mul_exp_neg_eq n z).symm

private lemma tendsto_diag_one {α : Type*} {l : Filter α} {a b : α → ℂ}
    (ha : Tendsto a l (𝓝 1)) (hb : Tendsto b l (𝓝 1)) :
    Tendsto (fun x ↦ (!![a x, 0; 0, b x] : Matrix (Fin 2) (Fin 2) ℂ)) l (𝓝 1) := by
  refine matrix_tendsto_iff.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [ha, hb, tendsto_const_nhds]

private lemma tendsto_otpTransformU_asymp_top {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦
        !![2 * Complex.cos ((n : ℂ) * z) * Complex.exp (Complex.I * (n : ℂ) * z) *
            szegoDExtPlus w ρ z, 0;
           0, (szegoDExtPlus w ρ z)⁻¹])
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) :=
  tendsto_diag_one
    (by simpa using (tendsto_two_mul_cos_mul_exp_pos hn).mul (tendsto_szegoDExtPlus_im_atTop hw))
    (by simpa using (tendsto_szegoDExtPlus_im_atTop hw).inv₀ one_ne_zero)

private lemma tendsto_otpTransformU_asymp_bot {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦
        !![2 * Complex.cos ((n : ℂ) * z) * Complex.exp (-Complex.I * (n : ℂ) * z) *
            szegoDExtMinus w ρ z, 0;
           0, (szegoDExtMinus w ρ z)⁻¹])
      (Filter.comap Complex.im Filter.atBot) (𝓝 1) :=
  tendsto_diag_one
    (by simpa [neg_mul] using
      (tendsto_two_mul_cos_mul_exp_neg hn).mul (tendsto_szegoDExtMinus_im_atBot hw))
    (by simpa using (tendsto_szegoDExtMinus_im_atBot hw).inv₀ one_ne_zero)

private lemma tendsto_otpTransformU_inv_asymp_top {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ (otpTransformU w ρ n z)⁻¹ * otpRHPAsympUpper n z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
  refine (tendsto_diag_one
    (by simpa using ((tendsto_two_mul_cos_mul_exp_pos hn).mul
      (tendsto_szegoDExtPlus_im_atTop hw)).inv₀ (by norm_num))
    (tendsto_szegoDExtPlus_im_atTop hw)).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
  rw [otpTransformU_inv_of_im_pos w ρ n hz]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpUDiagInv, otpRHPAsympUpper_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  · ring
  · rw [mul_right_comm, ← Complex.exp_add]; simp

private lemma tendsto_otpTransformU_inv_asymp_bot {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ (otpTransformU w ρ n z)⁻¹ * otpRHPAsympLower n z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 1) := by
  refine (tendsto_diag_one
    (by simpa [neg_mul] using ((tendsto_two_mul_cos_mul_exp_neg hn).mul
      (tendsto_szegoDExtMinus_im_atBot hw)).inv₀ (by norm_num))
    (tendsto_szegoDExtMinus_im_atBot hw)).congr' ?_
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
  rw [otpTransformU_inv_of_im_neg w ρ n hz]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, otpUDiagInv, otpRHPAsympLower_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  · ring
  · rw [mul_right_comm, ← Complex.exp_add]; simp

/-- Forward direction of Lemma 3.1: if `Y` solves the matrix OTP problem `(2.1)`, then
`otpTransformF w ρ n Y` solves the steepest-descent problem `IsSteepestFProblem`. -/
theorem isSteepestFProblem_otpTransformF {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n)
    {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n Y) :
    IsSteepestFProblem w ρ n (otpTransformF w ρ n Y) := by
  obtain ⟨hY_per, hY_diff, ⟨YP, YM, hYPc, hYMc, hYPl, hYMl, hY_jump⟩, hY_top, hY_bot⟩ := hY
  have hUUp_diff := differentiableOn_otpUDiag (Complex.I * (n : ℂ)) Complex.I
    (differentiableOn_szegoDExtPlus hw) fun z _ ↦ szegoDExtPlus_ne_zero w ρ z
  have hULo_diff := differentiableOn_otpUDiag (-Complex.I * (n : ℂ))
    (Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (differentiableOn_szegoDExtMinus hw)
    fun z _ ↦ szegoDExtMinus_ne_zero w ρ z
  rw [isSteepestFProblem_def]
  refine ⟨fun z ↦ by simp only [otpTransformF_def, hY_per z, periodic_otpTransformU w ρ n z],
    matrix_differentiableOn_mul hY_diff
      (differentiableOn_piecewise_im_ne_zero hw.rho_pos hUUp_diff hULo_diff
        (fun _ ↦ otpTransformU_of_im_pos w ρ n) (fun _ ↦ otpTransformU_of_im_neg w ρ n)),
    ⟨fun x ↦ YP x * otpUDiag (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ),
      fun x ↦ YM x * otpUDiag (-Complex.I * (n : ℂ))
        (Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (szegoDExtMinus w ρ) (x : ℂ),
      hYPc.mul (matrix_continuous_comp_ofReal hUUp_diff fun x ↦ by simpa using hw.rho_pos),
      hYMc.mul (matrix_continuous_comp_ofReal hULo_diff fun x ↦ by simpa using hw.rho_pos),
      fun x ↦ tendsto_bdy_mul (hYPl x) isOpen_univ (Set.mem_univ _) (open_im_gt (-ρ))
        (by simp [hw.rho_pos]) hUUp_diff
        fun z hz _ ↦ by rw [otpTransformF_def, otpTransformU_of_im_pos w ρ n hz],
      fun x ↦ tendsto_bdy_mul (hYMl x) isOpen_univ (Set.mem_univ _) (open_im_lt ρ)
        (by simp [hw.rho_pos]) hULo_diff
        fun z hz _ ↦ by rw [otpTransformF_def, otpTransformU_of_im_neg w ρ n hz],
      fun x hx ↦ by
        dsimp only
        rw [hY_jump x hx, mul_assoc, otpRHPJump_mul_otpUUpper hw hn x, ← mul_assoc]⟩, ?_, ?_⟩
  · refine (by simpa using matrix_mul_tendsto hY_top (tendsto_otpTransformU_asymp_top hw hn) :
      Tendsto (fun z : ℂ ↦ (Y z * otpRHPAsympUpper n z) * _) _ (𝓝 1)).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    have hcos : Complex.cos ((n : ℂ) * z) ≠ 0 := cos_nat_mul_ne_zero_of_im_ne_zero hn hz.ne'
    rw [otpTransformF_def, otpTransformU_of_im_pos w ρ n hz, mul_assoc]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [otpRHPAsympUpper_def, otpUDiag, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hcos]
  · refine (by simpa using matrix_mul_tendsto hY_bot (tendsto_otpTransformU_asymp_bot hw hn) :
      Tendsto (fun z : ℂ ↦ (Y z * otpRHPAsympLower n z) * _) _ (𝓝 1)).congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
    have hcos : Complex.cos ((n : ℂ) * z) ≠ 0 := cos_nat_mul_ne_zero_of_im_ne_zero hn hz.ne
    rw [otpTransformF_def, otpTransformU_of_im_neg w ρ n hz, mul_assoc]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [otpRHPAsympLower_def, otpUDiag, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hcos]

/-- Converse direction of Lemma 3.1: if `F` solves `IsSteepestFProblem`, then
`z ↦ F z * (otpTransformU w ρ n z)⁻¹` solves the matrix OTP problem `(2.1)`. -/
theorem isMatrixOTPProblem_of_isSteepestFProblem {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 1 ≤ n)
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hF : IsSteepestFProblem w ρ n F) :
    IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n (fun z ↦ F z * (otpTransformU w ρ n z)⁻¹) := by
  rw [isSteepestFProblem_def] at hF
  obtain ⟨hF_per, hF_diff, ⟨FP, FM, hFPc, hFMc, hFPl, hFMl, hF_jump⟩, hF_top, hF_bot⟩ := hF
  have hUUpInv_diff := differentiableOn_otpUDiagInv (Complex.I * (n : ℂ)) Complex.I
    (differentiableOn_szegoDExtPlus hw) fun z _ ↦ szegoDExtPlus_ne_zero w ρ z
  have hULoInv_diff := differentiableOn_otpUDiagInv (-Complex.I * (n : ℂ))
    (Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (differentiableOn_szegoDExtMinus hw)
    fun z _ ↦ szegoDExtMinus_ne_zero w ρ z
  refine ⟨fun z ↦ by dsimp only; rw [hF_per z, periodic_otpTransformU w ρ n z],
    matrix_differentiableOn_mul hF_diff
      (differentiableOn_piecewise_im_ne_zero hw.rho_pos hUUpInv_diff hULoInv_diff
        (fun _ ↦ otpTransformU_inv_of_im_pos w ρ n) (fun _ ↦ otpTransformU_inv_of_im_neg w ρ n)),
    ⟨fun x ↦ FP x * otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ),
      fun x ↦ FM x * otpUDiagInv (-Complex.I * (n : ℂ))
        (Complex.I * ((2 * n - 1 : ℕ) : ℂ)) (szegoDExtMinus w ρ) (x : ℂ),
      hFPc.mul (matrix_continuous_comp_ofReal hUUpInv_diff fun x ↦ by simpa using hw.rho_pos),
      hFMc.mul (matrix_continuous_comp_ofReal hULoInv_diff fun x ↦ by simpa using hw.rho_pos),
      fun x ↦ tendsto_bdy_mul (hFPl x) isOpen_univ (Set.mem_univ _) (open_im_gt (-ρ))
        (by simp [hw.rho_pos]) hUUpInv_diff
        fun z hz _ ↦ by rw [otpTransformU_inv_of_im_pos w ρ n hz],
      fun x ↦ tendsto_bdy_mul (hFMl x) isOpen_univ (Set.mem_univ _) (open_im_lt ρ)
        (by simp [hw.rho_pos]) hULoInv_diff
        fun z hz _ ↦ by rw [otpTransformU_inv_of_im_neg w ρ n hz],
      fun x hx ↦ ?_⟩, ?_, ?_⟩
  · dsimp only
    have hmul : otpFJump w ρ n x *
          otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ) =
        otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
            (szegoDExtMinus w ρ) (x : ℂ) *
          otpRHPJump (fun t : ℝ ↦ (w t).re) n x := by
      calc otpFJump w ρ n x *
              otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ)
          = (otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                (szegoDExtMinus w ρ) (x : ℂ) *
              otpUDiag (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                (szegoDExtMinus w ρ) (x : ℂ)) *
              (otpFJump w ρ n x *
                otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ)) := by
            rw [otpUDiagInv_mul _ _ (szegoDExtMinus_ne_zero w ρ x), one_mul]
        _ = otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                (szegoDExtMinus w ρ) (x : ℂ) *
              ((otpUDiag (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                  (szegoDExtMinus w ρ) (x : ℂ) * otpFJump w ρ n x) *
                otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ)) := by
            simp only [mul_assoc]
        _ = otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                (szegoDExtMinus w ρ) (x : ℂ) *
              ((otpRHPJump (fun t : ℝ ↦ (w t).re) n x *
                  otpUDiag (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ)) *
                otpUDiagInv (Complex.I * (n : ℂ)) Complex.I (szegoDExtPlus w ρ) (x : ℂ)) := by
            rw [← otpRHPJump_mul_otpUUpper hw hn x]
        _ = otpUDiagInv (-Complex.I * (n : ℂ)) (Complex.I * ((2 * n - 1 : ℕ) : ℂ))
                (szegoDExtMinus w ρ) (x : ℂ) *
              otpRHPJump (fun t : ℝ ↦ (w t).re) n x := by
            rw [mul_assoc (otpRHPJump _ _ _),
              otpUDiag_mul_inv _ _ (szegoDExtPlus_ne_zero w ρ x), mul_one]
    rw [hF_jump x hx, mul_assoc, hmul, ← mul_assoc]
  · refine (by simpa using matrix_mul_tendsto hF_top (tendsto_otpTransformU_inv_asymp_top hw hn) :
      Tendsto (fun z : ℂ ↦ F z * ((otpTransformU w ρ n z)⁻¹ * otpRHPAsympUpper n z))
        _ (𝓝 1)).congr fun z ↦ by dsimp only; rw [mul_assoc]
  · refine (by simpa using matrix_mul_tendsto hF_bot (tendsto_otpTransformU_inv_asymp_bot hw hn) :
      Tendsto (fun z : ℂ ↦ F z * ((otpTransformU w ρ n z)⁻¹ * otpRHPAsympLower n z))
        _ (𝓝 1)).congr fun z ↦ by dsimp only; rw [mul_assoc]

/-! ### 2. Concrete Erratum Witness for `(3.11)` -/

/-- Counterexample witnessing the `(3.11)` erratum: with the printed `(1/2)` coefficient in place
of `2` in `U_{1,1}(z)`, at `w = 1, n = 2` one has `(Y(it) U_printed(it))_{1,1} → 1/4 ≠ 1`. -/
theorem not_printed_U_asymptotic_one :
    let U_printed : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      if 0 < z.im then
        !![(1 / 2 : ℂ) * Complex.exp (Complex.I * 2 * z) *
             szegoDExtPlus (fun _ ↦ 1) 1 z, 0;
           0, Complex.exp (Complex.I * z) * (szegoDExtPlus (fun _ ↦ 1) 1 z)⁻¹]
      else
        !![(1 / 2 : ℂ) * Complex.exp (-Complex.I * 2 * z) *
             szegoDExtMinus (fun _ ↦ 1) 1 z, 0;
           0, Complex.exp (Complex.I * 3 * z) * (szegoDExtMinus (fun _ ↦ 1) 1 z)⁻¹]
    Tendsto (fun t : ℝ ↦
        (otpRHPSolution (fun _ ↦ 1) 2 ((t : ℂ) * Complex.I) *
          U_printed ((t : ℂ) * Complex.I)) 0 0)
      atTop (𝓝 (1 / 4 : ℂ)) ∧
    ¬ Tendsto (fun z : ℂ ↦ otpRHPSolution (fun _ ↦ 1) 2 z * U_printed z)
        (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
  intro U_printed
  have him_t : Tendsto (fun t : ℝ ↦ ((t : ℂ) * Complex.I)) atTop
      (Filter.comap Complex.im Filter.atTop) :=
    tendsto_comap_iff.mpr (tendsto_id.congr fun t ↦ by simp)
  have hlim_t : Tendsto (fun t : ℝ ↦
      (otpRHPSolution (fun _ ↦ 1) 2 ((t : ℂ) * Complex.I) *
        U_printed ((t : ℂ) * Complex.I)) 0 0) atTop (𝓝 (1 / 4 : ℂ)) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 4 : ℂ) * (Complex.exp (-(4 * t : ℝ)) + 1))
        atTop (𝓝 (1 / 4 : ℂ)) := by
      have hexp : Tendsto (fun t : ℝ ↦ Complex.exp (-(4 * t : ℝ))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <|
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0))).congr
            fun t ↦ by simp [Complex.norm_exp, mul_comm]
      have h1 : Tendsto (fun t : ℝ ↦ Complex.exp (-(4 * t : ℝ)) + 1) atTop (𝓝 1) := by
        simpa using hexp.add (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℂ))).mul h1
    refine h0.congr' (Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun t (ht : 0 < t) ↦ ?_)
    have hz : 0 < ((t : ℂ) * Complex.I).im := by simpa using ht
    have hD : szegoDExtPlus (fun _ : ℂ ↦ (1 : ℂ)) 1 ((t : ℂ) * Complex.I) = 1 :=
      szegoDExtPlus_one (by linarith)
    have h11 : firstKindMonicOTP (fun x : ℝ ↦ ((1 : ℂ)).re) 2 ((t : ℂ) * Complex.I) =
        Complex.cos (2 * ((t : ℂ) * Complex.I)) := by
      simpa using firstKindMonicOTP_one (by norm_num : 1 ≤ 2) ((t : ℂ) * Complex.I)
    simp only [U_printed, otpRHPSolution_def, hz, ↓reduceIte, hD, mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, h11]
    have hcos := two_mul_cos_mul_exp_pos_eq 2 ((t : ℂ) * Complex.I)
    simp only [Nat.cast_ofNat, Nat.reduceMul] at hcos
    calc (1 / 4 : ℂ) * (Complex.exp (-(4 * (t : ℝ) : ℝ)) + 1)
        = (1 / 4 : ℂ) * (Complex.exp (Complex.I * 4 * ((t : ℂ) * Complex.I)) + 1) := by
          congr 2; push_cast; ring_nf; simp [Complex.I_sq]
      _ = (1 / 4 : ℂ) * (2 * Complex.cos (2 * ((t : ℂ) * Complex.I)) *
            Complex.exp (Complex.I * 2 * ((t : ℂ) * Complex.I))) := by rw [← hcos]
      _ = _ := by ring
  refine ⟨hlim_t, fun htop ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim_t ((matrix_tendsto_iff.mp (htop.comp him_t)) 0 0)
  norm_num at heq

end Papers.arxiv_2103_03601

end
