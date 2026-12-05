module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Determinant

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivector Exponential in the 3D Clifford Algebra `Cl(0, 3)`

This module formalizes Section 3 of Dargys and Acus (`arXiv:2104.01905`), establishing the closed
coordinate formula for `NormedSpace.exp A` in `CliffordAlgebra (TauCeti.realCliffordForm 0 3)`
(`Theorem 3.1`, `Eq. (3.1)`), the determinant factorization `Det(v + B) = a₊^2 a₋^2` (`Eq. (3.3)`),
the center square-root decomposition (`Eqs. (3.4)–(3.6)`), and the special cases `a₊ = 0`,
`a₋ = 0`, and `a₊ = a₋ = 0`.

## Main declarations

- `Papers.arxiv_2104_01905.expCl03APos`, `expCl03ANeg`: characteristic frequencies `a₊`, `a₋`
  in `Cl(0, 3)` (`Eq. (3.1)`).
- `Papers.arxiv_2104_01905.expCl03Coeffs`: closed coordinate expression for `exp A` in `Cl(0, 3)`.
- `Papers.arxiv_2104_01905.exp_cl03_at_t`, `exp_cl03`, `exp_cl03_of_ne_zero`: `Theorem 3.1`
  (`Eq. (3.1)`).
- `Papers.arxiv_2104_01905.cl03_vec_biv_sq`, `cl03_det_vec_biv`, `cl03_det_center`,
  `cl03_center_sqrt_pos_branch`, `cl03_center_sqrt_neg_branch`: center and determinant identities
  (`Eqs. (3.3)–(3.6)`).
- `Papers.arxiv_2104_01905.exp_cl03_of_aPos_eq_zero`, `exp_cl03_of_aNeg_eq_zero`,
  `exp_cl03_of_aPos_aNeg_eq_zero`: special-case formulas (`Subsection 3.1`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Characteristic Frequencies and Exponential Formula in `Cl(0, 3)` (`Theorem 3.1`) -/

/-- Characteristic frequency `a₊` for a general multivector in `Cl(0, 3)` (`Eq. (3.1)`). -/
noncomputable def expCl03APos (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  Real.sqrt ((a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2)

theorem expCl03APos_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      Real.sqrt ((a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2) := by
  unfold expCl03APos; rfl

/-- Characteristic frequency `a₋` for a general multivector in `Cl(0, 3)` (`Eq. (3.1)`). -/
noncomputable def expCl03ANeg (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  Real.sqrt ((a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2)

theorem expCl03ANeg_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      Real.sqrt ((a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2) := by
  unfold expCl03ANeg; rfl

theorem expCl03APos_nonneg (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    0 ≤ expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03APos_def]
  exact Real.sqrt_nonneg _

theorem expCl03ANeg_nonneg (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    0 ≤ expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03ANeg_def]
  exact Real.sqrt_nonneg _

theorem expCl03APos_sq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      (a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2 := by
  rw [expCl03APos_def]
  exact Real.sq_sqrt (by positivity)

theorem expCl03ANeg_sq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      (a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2 := by
  rw [expCl03ANeg_def]
  exact Real.sq_sqrt (by positivity)

/-- Closed coordinate formula for `exp(A)` in `Cl(0, 3)` (`Eq. (3.1)`), expressed with
`Real.sinc` so that it holds uniformly including when `a₊ = 0` or `a₋ = 0`. -/
noncomputable def expCl03Coeffs (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let ep := Real.exp a₁₂₃
  let em := Real.exp (-a₁₂₃)
  let s := (1 / 2 : ℝ) * Real.exp a₀
  mkMV 0 3 rfl
    (s * (ep * Real.cos ap + em * Real.cos am))
    (s * (ep * (a₁ - a₂₃) * Real.sinc ap + em * (a₁ + a₂₃) * Real.sinc am))
    (s * (ep * (a₂ + a₁₃) * Real.sinc ap + em * (a₂ - a₁₃) * Real.sinc am))
    (s * (ep * (a₃ - a₁₂) * Real.sinc ap + em * (a₃ + a₁₂) * Real.sinc am))
    (s * (-ep * (a₃ - a₁₂) * Real.sinc ap + em * (a₃ + a₁₂) * Real.sinc am))
    (s * (ep * (a₂ + a₁₃) * Real.sinc ap - em * (a₂ - a₁₃) * Real.sinc am))
    (s * (-ep * (a₁ - a₂₃) * Real.sinc ap + em * (a₁ + a₂₃) * Real.sinc am))
    (s * (ep * Real.cos ap - em * Real.cos am))

theorem expCl03Coeffs_def (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    expCl03Coeffs a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let ep := Real.exp a₁₂₃
      let em := Real.exp (-a₁₂₃)
      let s := (1 / 2 : ℝ) * Real.exp a₀
      mkMV 0 3 rfl
        (s * (ep * Real.cos ap + em * Real.cos am))
        (s * (ep * (a₁ - a₂₃) * Real.sinc ap + em * (a₁ + a₂₃) * Real.sinc am))
        (s * (ep * (a₂ + a₁₃) * Real.sinc ap + em * (a₂ - a₁₃) * Real.sinc am))
        (s * (ep * (a₃ - a₁₂) * Real.sinc ap + em * (a₃ + a₁₂) * Real.sinc am))
        (s * (-ep * (a₃ - a₁₂) * Real.sinc ap + em * (a₃ + a₁₂) * Real.sinc am))
        (s * (ep * (a₂ + a₁₃) * Real.sinc ap - em * (a₂ - a₁₃) * Real.sinc am))
        (s * (-ep * (a₁ - a₂₃) * Real.sinc ap + em * (a₁ + a₂₃) * Real.sinc am))
        (s * (ep * Real.cos ap - em * Real.cos am)) := by
  unfold expCl03Coeffs; rfl

private lemma expCl03APos_smul (t a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03APos (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) =
      |t| * expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03APos_def, expCl03APos_def]
  have hsq : (t * a₃ - t * a₁₂) ^ 2 + (t * a₂ + t * a₁₃) ^ 2 + (t * a₁ - t * a₂₃) ^ 2 =
      t ^ 2 * ((a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

private lemma expCl03ANeg_smul (t a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03ANeg (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) =
      |t| * expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03ANeg_def, expCl03ANeg_def]
  have hsq : (t * a₃ + t * a₁₂) ^ 2 + (t * a₂ - t * a₁₃) ^ 2 + (t * a₁ + t * a₂₃) ^ 2 =
      t ^ 2 * ((a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

private lemma cos_abs_mul (t ω : ℝ) : Real.cos (|t| * ω) = Real.cos (t * ω) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]

private lemma sinc_abs_mul (t ω : ℝ) : Real.sinc (|t| * ω) = Real.sinc (t * ω) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, neg_mul]
    by_cases h : t * ω = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h), Real.sinc_of_ne_zero h, Real.sin_neg,
        neg_div_neg_eq]

private lemma expCl03Coeffs_smul (t a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    expCl03Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃) =
      let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let ep := Real.exp (t * a₁₂₃)
      let em := Real.exp (-(t * a₁₂₃))
      let s := (1 / 2 : ℝ) * Real.exp (t * a₀)
      mkMV 0 3 rfl
        (s * (ep * Real.cos (t * ap) + em * Real.cos (t * am)))
        (s * (ep * (a₁ - a₂₃) * (t * Real.sinc (t * ap)) +
          em * (a₁ + a₂₃) * (t * Real.sinc (t * am))))
        (s * (ep * (a₂ + a₁₃) * (t * Real.sinc (t * ap)) +
          em * (a₂ - a₁₃) * (t * Real.sinc (t * am))))
        (s * (ep * (a₃ - a₁₂) * (t * Real.sinc (t * ap)) +
          em * (a₃ + a₁₂) * (t * Real.sinc (t * am))))
        (s * (-ep * (a₃ - a₁₂) * (t * Real.sinc (t * ap)) +
          em * (a₃ + a₁₂) * (t * Real.sinc (t * am))))
        (s * (ep * (a₂ + a₁₃) * (t * Real.sinc (t * ap)) -
          em * (a₂ - a₁₃) * (t * Real.sinc (t * am))))
        (s * (-ep * (a₁ - a₂₃) * (t * Real.sinc (t * ap)) +
          em * (a₁ + a₂₃) * (t * Real.sinc (t * am))))
        (s * (ep * Real.cos (t * ap) - em * Real.cos (t * am))) := by
  rw [expCl03Coeffs_def]
  dsimp only
  rw [expCl03APos_smul, expCl03ANeg_smul, cos_abs_mul, cos_abs_mul, sinc_abs_mul, sinc_abs_mul]
  congr 1 <;> ring

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u * c)) (c * Real.exp (t * c)) t := by
  have hmul : HasDerivAt (fun u : ℝ => u * c) (1 * c) t := (hasDerivAt_id t).mul_const c
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * c)) (Real.exp (t * c) * (1 * c)) t :=
    show HasDerivAt (Real.exp ∘ fun u : ℝ => u * c) (Real.exp (t * c) * (1 * c)) t from
      (Real.hasDerivAt_exp (t * c)).comp t hmul
  convert hexp using 1
  ring

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u * c))) (-c * Real.exp (-(t * c))) t := by
  have hmul : HasDerivAt (fun u : ℝ => -(u * c)) (-(1 * c)) t :=
    ((hasDerivAt_id t).mul_const c).neg
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u * c)))
      (Real.exp (-(t * c)) * (-(1 * c))) t :=
    show HasDerivAt (Real.exp ∘ fun u : ℝ => -(u * c))
        (Real.exp (-(t * c)) * (-(1 * c))) t from
      (Real.hasDerivAt_exp (-(t * c))).comp t hmul
  convert hexp using 1
  ring

private lemma hasDerivAt_expCl03Curve (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ t : ℝ) :
    HasDerivAt
      (fun u : ℝ => expCl03Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
        (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃))
      (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        expCl03Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃)
          (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃)) t := by
  have heq :
      (fun u : ℝ => expCl03Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
        (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃)) =
      (fun u : ℝ =>
        let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
        let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
        let ep := Real.exp (u * a₁₂₃)
        let em := Real.exp (-(u * a₁₂₃))
        let s := (1 / 2 : ℝ) * Real.exp (u * a₀)
        mkMV 0 3 rfl
          (s * (ep * Real.cos (u * ap) + em * Real.cos (u * am)))
          (s * (ep * (a₁ - a₂₃) * (u * Real.sinc (u * ap)) +
            em * (a₁ + a₂₃) * (u * Real.sinc (u * am))))
          (s * (ep * (a₂ + a₁₃) * (u * Real.sinc (u * ap)) +
            em * (a₂ - a₁₃) * (u * Real.sinc (u * am))))
          (s * (ep * (a₃ - a₁₂) * (u * Real.sinc (u * ap)) +
            em * (a₃ + a₁₂) * (u * Real.sinc (u * am))))
          (s * (-ep * (a₃ - a₁₂) * (u * Real.sinc (u * ap)) +
            em * (a₃ + a₁₂) * (u * Real.sinc (u * am))))
          (s * (ep * (a₂ + a₁₃) * (u * Real.sinc (u * ap)) -
            em * (a₂ - a₁₃) * (u * Real.sinc (u * am))))
          (s * (-ep * (a₁ - a₂₃) * (u * Real.sinc (u * ap)) +
            em * (a₁ + a₂₃) * (u * Real.sinc (u * am))))
          (s * (ep * Real.cos (u * ap) - em * Real.cos (u * am)))) := by
    ext u
    exact expCl03Coeffs_smul u a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃
  rw [heq, expCl03Coeffs_smul, mkMV_mul]
  dsimp only
  set ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hE0 := (hasDerivAt_exp_mul a₀ t).const_mul (1 / 2 : ℝ)
  have hEp := hasDerivAt_exp_mul a₁₂₃ t
  have hEm := hasDerivAt_exp_neg_mul a₁₂₃ t
  have hCp := hasDerivAt_cos_mul ap t
  have hCm := hasDerivAt_cos_mul am t
  have hSp := hasDerivAt_id_mul_sinc ap t
  have hSm := hasDerivAt_id_mul_sinc am t
  have hap2 : ap ^ 2 = (a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2 :=
    expCl03APos_sq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have ham2 : am ^ 2 = (a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2 :=
    expCl03ANeg_sq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hd0 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * Real.cos (u * ap) + Real.exp (-(u * a₁₂₃)) * Real.cos (u * am)))
      _ t := hE0.mul ((hEp.mul hCp).add (hEm.mul hCm))
  have hd1 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₁ - a₂₃) * (u * Real.sinc (u * ap)) +
          Real.exp (-(u * a₁₂₃)) * (a₁ + a₂₃) * (u * Real.sinc (u * am))))
      _ t := hE0.mul (((hEp.mul_const (a₁ - a₂₃)).mul hSp).add ((hEm.mul_const (a₁ + a₂₃)).mul hSm))
  have hd2 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₂ + a₁₃) * (u * Real.sinc (u * ap)) +
          Real.exp (-(u * a₁₂₃)) * (a₂ - a₁₃) * (u * Real.sinc (u * am))))
      _ t := hE0.mul (((hEp.mul_const (a₂ + a₁₃)).mul hSp).add ((hEm.mul_const (a₂ - a₁₃)).mul hSm))
  have hd3 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₃ - a₁₂) * (u * Real.sinc (u * ap)) +
          Real.exp (-(u * a₁₂₃)) * (a₃ + a₁₂) * (u * Real.sinc (u * am))))
      _ t := hE0.mul (((hEp.mul_const (a₃ - a₁₂)).mul hSp).add ((hEm.mul_const (a₃ + a₁₂)).mul hSm))
  have hd12 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (-Real.exp (u * a₁₂₃) * (a₃ - a₁₂) * (u * Real.sinc (u * ap)) +
          Real.exp (-(u * a₁₂₃)) * (a₃ + a₁₂) * (u * Real.sinc (u * am))))
      _ t :=
    hE0.mul (((hEp.neg.mul_const (a₃ - a₁₂)).mul hSp).add ((hEm.mul_const (a₃ + a₁₂)).mul hSm))
  have hd13 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₂ + a₁₃) * (u * Real.sinc (u * ap)) -
          Real.exp (-(u * a₁₂₃)) * (a₂ - a₁₃) * (u * Real.sinc (u * am))))
      _ t :=
    hE0.mul (((hEp.mul_const (a₂ + a₁₃)).mul hSp).sub ((hEm.mul_const (a₂ - a₁₃)).mul hSm))
  have hd23 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (-Real.exp (u * a₁₂₃) * (a₁ - a₂₃) * (u * Real.sinc (u * ap)) +
          Real.exp (-(u * a₁₂₃)) * (a₁ + a₂₃) * (u * Real.sinc (u * am))))
      _ t :=
    hE0.mul (((hEp.neg.mul_const (a₁ - a₂₃)).mul hSp).add ((hEm.mul_const (a₁ + a₂₃)).mul hSm))
  have hd123 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * Real.cos (u * ap) - Real.exp (-(u * a₁₂₃)) * Real.cos (u * am)))
      _ t := hE0.mul ((hEp.mul hCp).sub (hEm.mul hCm))
  convert hasDerivAt_mkMV 0 3 rfl hd0 hd1 hd2 hd3 hd12 hd13 hd23 hd123 using 1
  simp only [Pi.neg_apply, sigWeight_03, hap2, ham2]
  congr 1 <;> ring

/-- Scalar-parameter exponential `exp(t A)` in `Cl(0, 3)` (`Eq. (3.2)`). -/
theorem exp_cl03_at_t (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ t : ℝ) :
    NormedSpace.exp (t • mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl03Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃)
        (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃) := by
  have h0 : expCl03Coeffs ((0 : ℝ) * a₀) ((0 : ℝ) * a₁) ((0 : ℝ) * a₂) ((0 : ℝ) * a₃)
      ((0 : ℝ) * a₁₂) ((0 : ℝ) * a₁₃) ((0 : ℝ) * a₂₃) ((0 : ℝ) * a₁₂₃) = 1 := by
    rw [expCl03Coeffs_smul]
    dsimp only
    simp only [zero_mul, Real.exp_zero, Real.cos_zero, neg_zero, mul_zero, mul_one]
    norm_num
  exact ((eq_exp_of_hasDerivAt (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)
    (fun u => expCl03Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
      (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃))
    h0 (hasDerivAt_expCl03Curve a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)).1 t).symm

/-- **Theorem 3.1 (`Eq. (3.1)`)**: Closed-form coordinate exponential of a general multivector
`A = a₀ + a₁ e₁ + a₂ e₂ + a₃ e₃ + a₁₂ e₁₂ + a₁₃ e₁₃ + a₂₃ e₂₃ + a₁₂₃ I` in `Cl(0, 3)`. -/
theorem exp_cl03 (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    NormedSpace.exp (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl03Coeffs a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ := by
  have h1 := exp_cl03_at_t a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ 1
  simpa only [one_smul, one_mul] using h1

/-- Explicit `sin(a₊)/a₊` and `sin(a₋)/a₋` form of `Theorem 3.1` (`Eq. (3.1)`) when `a₊ ≠ 0`
and `a₋ ≠ 0`. -/
theorem exp_cl03_of_ne_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0)
    (ham : expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let ep := Real.exp a₁₂₃
    let em := Real.exp (-a₁₂₃)
    let s := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 0 3 rfl
        (s * (ep * Real.cos ap + em * Real.cos am))
        (s * (ep * (a₁ - a₂₃) * (Real.sin ap / ap) + em * (a₁ + a₂₃) * (Real.sin am / am)))
        (s * (ep * (a₂ + a₁₃) * (Real.sin ap / ap) + em * (a₂ - a₁₃) * (Real.sin am / am)))
        (s * (ep * (a₃ - a₁₂) * (Real.sin ap / ap) + em * (a₃ + a₁₂) * (Real.sin am / am)))
        (s * (-ep * (a₃ - a₁₂) * (Real.sin ap / ap) + em * (a₃ + a₁₂) * (Real.sin am / am)))
        (s * (ep * (a₂ + a₁₃) * (Real.sin ap / ap) - em * (a₂ - a₁₃) * (Real.sin am / am)))
        (s * (-ep * (a₁ - a₂₃) * (Real.sin ap / ap) + em * (a₁ + a₂₃) * (Real.sin am / am)))
        (s * (ep * Real.cos ap - em * Real.cos am)) := by
  rw [exp_cl03, expCl03Coeffs_def]
  dsimp only
  rw [Real.sinc_of_ne_zero hap, Real.sinc_of_ne_zero ham]

/-! ### 2. Determinant, Center Square Root, and Special Cases (`Subsection 3.1`) -/

/-- Scalar part `a_S = -(v + B) · (v + B)` of `-(v + B)^2` in `Cl(0, 3)` (`Eq. (3.4)`). -/
def expCl03AS (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2

theorem expCl03AS_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := by
  unfold expCl03AS; rfl

/-- Pseudoscalar coefficient `a_I = -2(a₃ a₁₂ - a₂ a₁₃ + a₁ a₂₃)` of `-(v + B)^2` in `Cl(0, 3)`
(`Eq. (3.4)`). -/
def expCl03AI (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  -2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃)

theorem expCl03AI_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = -2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by
  unfold expCl03AI; rfl

/-- Center identity `-(v + B)(v + B) = a_S + a_I I` in `Cl(0, 3)` (`Eq. (3.4)`). -/
theorem cl03_vec_biv_sq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    -(mkMV 0 3 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 * mkMV 0 3 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      algebraMap ℝ _ (expCl03AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
        expCl03AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI 0 3 rfl := by
  rw [mkMV_mul, mkMV_neg]
  simp only [sigWeight_03]
  rw [mkMV_def, expCl03AS_def, expCl03AI_def]
  have h1 : -(0 * 0 + -1 * a₁ * a₁ + -1 * a₂ * a₂ + -1 * a₃ * a₃ - -1 * -1 * a₁₂ * a₁₂ -
      -1 * -1 * a₁₃ * a₁₃ - -1 * -1 * a₂₃ * a₂₃ - -1 * -1 * -1 * 0 * 0) =
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := by ring
  have h2 : -(0 * 0 + 0 * 0 + a₁ * a₂₃ + a₂₃ * a₁ - a₂ * a₁₃ - a₁₃ * a₂ + a₃ * a₁₂ + a₁₂ * a₃) =
      -2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by ring
  have hv1 : -(0 * a₁ + a₁ * 0 - -1 * a₂ * a₁₂ + -1 * a₁₂ * a₂ - -1 * a₃ * a₁₃ + -1 * a₁₃ * a₃ -
      -1 * -1 * a₂₃ * 0 - -1 * -1 * 0 * a₂₃) = 0 := by ring
  have hv2 : -(0 * a₂ + a₂ * 0 + -1 * a₁ * a₁₂ - -1 * a₁₂ * a₁ - -1 * a₃ * a₂₃ + -1 * a₂₃ * a₃ +
      -1 * -1 * a₁₃ * 0 + -1 * -1 * 0 * a₁₃) = 0 := by ring
  have hv3 : -(0 * a₃ + a₃ * 0 + -1 * a₁ * a₁₃ - -1 * a₁₃ * a₁ + -1 * a₂ * a₂₃ - -1 * a₂₃ * a₂ -
      -1 * -1 * a₁₂ * 0 - -1 * -1 * 0 * a₁₂) = 0 := by ring
  have hb12 : -(0 * a₁₂ + a₁₂ * 0 + a₁ * a₂ - a₂ * a₁ - -1 * a₁₃ * a₂₃ + -1 * a₂₃ * a₁₃ +
      -1 * a₃ * 0 + -1 * 0 * a₃) = 0 := by ring
  have hb13 : -(0 * a₁₃ + a₁₃ * 0 + a₁ * a₃ - a₃ * a₁ + -1 * a₁₂ * a₂₃ - -1 * a₂₃ * a₁₂ -
      -1 * a₂ * 0 - -1 * 0 * a₂) = 0 := by ring
  have hb23 : -(0 * a₂₃ + a₂₃ * 0 + a₂ * a₃ - a₃ * a₂ - -1 * a₁₂ * a₁₃ + -1 * a₁₃ * a₁₂ +
      -1 * a₁ * 0 + -1 * 0 * a₁) = 0 := by ring
  rw [h1, h2, hv1, hv2, hv3, hb12, hb13, hb23]
  simp only [zero_smul, add_zero]

/-- Determinant of the vector-plus-bivector part `Det(v + B) = a₊^2 a₋^2` in `Cl(0, 3)`
(`Eq. (3.3)`). -/
theorem cl03_det_vec_biv (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mvDetReal (mkMV 0 3 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 * expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 := by
  rw [mvDetReal_mkMV, expCl03APos_sq, expCl03ANeg_sq]
  simp only [sigWeight_03]
  ring

/-- `a₊^2 = a_S + a_I` in `Cl(0, 3)` (`Eq. (3.6)`). -/
theorem cl03_aPos_sq_eq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl03AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ + expCl03AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03APos_sq, expCl03AS_def, expCl03AI_def]
  ring

/-- `a₋^2 = a_S - a_I` in `Cl(0, 3)` (`Eq. (3.6)`). -/
theorem cl03_aNeg_sq_eq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl03AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ - expCl03AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl03ANeg_sq, expCl03AS_def, expCl03AI_def]
  ring

/-- Determinant of a central element `a_S + a_I I` in `Cl(0, 3)` (`Subsection 3.1`). -/
theorem cl03_det_center (aS aI : ℝ) :
    mvDetReal (algebraMap ℝ _ aS + aI • pseudoscalarI 0 3 rfl) =
      (aS + aI) ^ 2 * (aS - aI) ^ 2 := by
  have hmk : algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) aS +
      aI • pseudoscalarI 0 3 rfl = mkMV 0 3 rfl aS 0 0 0 0 0 0 aI := by
    rw [mkMV_def]
    simp only [zero_smul, add_zero]
  rw [hmk, mvDetReal_mkMV]
  simp only [sigWeight_03]
  ring

/-- Determinant of `a_S + a_I I` expressed in terms of `a₊` and `a₋` (`Subsection 3.1`). -/
theorem cl03_det_center_eq_aPos_aNeg (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mvDetReal (algebraMap ℝ _ (expCl03AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
        expCl03AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI 0 3 rfl) =
      expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 4 * expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 4 := by
  rw [cl03_det_center, ← cl03_aPos_sq_eq, ← cl03_aNeg_sq_eq]
  ring

private lemma cl03_center_mul_self (aR aP : ℝ) :
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) aR + aP • pseudoscalarI 0 3 rfl) *
      (algebraMap ℝ _ aR + aP • pseudoscalarI 0 3 rfl) =
    algebraMap ℝ _ (aR ^ 2 + aP ^ 2) + (2 * aR * aP) • pseudoscalarI 0 3 rfl := by
  have hmk : ∀ r p : ℝ,
      algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) r + p • pseudoscalarI 0 3 rfl =
        mkMV 0 3 rfl r 0 0 0 0 0 0 p := by
    intro r p
    rw [mkMV_def]
    simp only [zero_smul, add_zero]
  rw [hmk, hmk, mkMV_mul]
  simp only [sigWeight_03]
  congr 1 <;> ring

/-- First square-root branch of the center `a_S + a_I I` in `Cl(0, 3)` (`Eqs. (3.5)–(3.6)`). -/
theorem cl03_center_sqrt_pos_branch {aS aI ε : ℝ} (haS : 0 < aS) (hgt : aI ^ 2 < aS ^ 2)
    (hε : ε ^ 2 = 1) :
    let d := Real.sqrt (aS ^ 2 - aI ^ 2)
    let denom := Real.sqrt 2 * Real.sqrt (aS + d)
    let aR := ε * ((aS + d) / denom)
    let aP := ε * (aI / denom)
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) aR + aP • pseudoscalarI 0 3 rfl) *
        (algebraMap ℝ _ aR + aP • pseudoscalarI 0 3 rfl) =
      algebraMap ℝ _ aS + aI • pseudoscalarI 0 3 rfl ∧
    (aR + aP) ^ 2 = aS + aI ∧
    (aR - aP) ^ 2 = aS - aI := by
  dsimp only
  set d := Real.sqrt (aS ^ 2 - aI ^ 2)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = aS ^ 2 - aI ^ 2 := Real.sq_sqrt (by linarith)
  have hpos : 0 < aS + d := by linarith
  have hden_ne : Real.sqrt 2 * Real.sqrt (aS + d) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr hpos)
  have hden_sq : (Real.sqrt 2 * Real.sqrt (aS + d)) ^ 2 = 2 * (aS + d) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le]
  set denom := Real.sqrt 2 * Real.sqrt (aS + d)
  set aR := ε * ((aS + d) / denom)
  set aP := ε * (aI / denom)
  have hsum_sq : aR ^ 2 + aP ^ 2 = aS := by
    have h1 : aR ^ 2 + aP ^ 2 = ε ^ 2 * (((aS + d) ^ 2 + aI ^ 2) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    linear_combination hd_sq
  have hprod : 2 * aR * aP = aI := by
    have h1 : 2 * aR * aP = ε ^ 2 * ((2 * (aS + d) * aI) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cl03_center_mul_self, hsum_sq, hprod]
  · linear_combination hsum_sq + hprod
  · linear_combination hsum_sq - hprod

/-- Second square-root branch of the center `a_S + a_I I` in `Cl(0, 3)` (`Eqs. (3.5)–(3.6)`). -/
theorem cl03_center_sqrt_neg_branch {aS aI ε : ℝ} (haS : 0 < aS) (haI : aI ≠ 0)
    (hgt : aI ^ 2 < aS ^ 2) (hε : ε ^ 2 = 1) :
    let d := Real.sqrt (aS ^ 2 - aI ^ 2)
    let denom := Real.sqrt 2 * Real.sqrt (aS - d)
    let aR := ε * ((aS - d) / denom)
    let aP := ε * (aI / denom)
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) aR + aP • pseudoscalarI 0 3 rfl) *
        (algebraMap ℝ _ aR + aP • pseudoscalarI 0 3 rfl) =
      algebraMap ℝ _ aS + aI • pseudoscalarI 0 3 rfl ∧
    (aR + aP) ^ 2 = aS + aI ∧
    (aR - aP) ^ 2 = aS - aI := by
  dsimp only
  set d := Real.sqrt (aS ^ 2 - aI ^ 2)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = aS ^ 2 - aI ^ 2 := Real.sq_sqrt (by linarith)
  have haI_sq_pos : 0 < aI ^ 2 := sq_pos_of_ne_zero haI
  have hd_lt : d < aS := by
    by_contra hle
    push Not at hle
    have hprod_nonneg : 0 ≤ (d - aS) * (d + aS) := mul_nonneg (by linarith) (by linarith)
    have hdiff : (d - aS) * (d + aS) = -aI ^ 2 := by
      calc
        (d - aS) * (d + aS) = d ^ 2 - aS ^ 2 := by ring
        _ = (aS ^ 2 - aI ^ 2) - aS ^ 2 := by rw [hd_sq]
        _ = -aI ^ 2 := by ring
    linarith
  have hpos : 0 < aS - d := by linarith
  have hden_ne : Real.sqrt 2 * Real.sqrt (aS - d) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr hpos)
  have hden_sq : (Real.sqrt 2 * Real.sqrt (aS - d)) ^ 2 = 2 * (aS - d) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le]
  set denom := Real.sqrt 2 * Real.sqrt (aS - d)
  set aR := ε * ((aS - d) / denom)
  set aP := ε * (aI / denom)
  have hsum_sq : aR ^ 2 + aP ^ 2 = aS := by
    have h1 : aR ^ 2 + aP ^ 2 = ε ^ 2 * (((aS - d) ^ 2 + aI ^ 2) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    linear_combination hd_sq
  have hprod : 2 * aR * aP = aI := by
    have h1 : 2 * aR * aP = ε ^ 2 * ((2 * (aS - d) * aI) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cl03_center_mul_self, hsum_sq, hprod]
  · linear_combination hsum_sq + hprod
  · linear_combination hsum_sq - hprod

/-- Characterization of the degenerate locus `a₊ = 0` (`Subsection 3.1`). -/
theorem cl03_aPos_eq_zero_iff (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 ↔ a₃ = a₁₂ ∧ a₂ = -a₁₃ ∧ a₁ = a₂₃ := by
  constructor
  · intro h
    have hsq : (a₃ - a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2 = 0 := by
      rw [← expCl03APos_sq, h]
      ring
    have h1 : a₃ - a₁₂ = 0 := by nlinarith [sq_nonneg (a₂ + a₁₃), sq_nonneg (a₁ - a₂₃)]
    have h2 : a₂ + a₁₃ = 0 := by nlinarith [sq_nonneg (a₃ - a₁₂), sq_nonneg (a₁ - a₂₃)]
    have h3 : a₁ - a₂₃ = 0 := by nlinarith [sq_nonneg (a₃ - a₁₂), sq_nonneg (a₂ + a₁₃)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, h2, rfl⟩
    rw [expCl03APos_def, h2]
    norm_num

/-- Characterization of the degenerate locus `a₋ = 0` (`Subsection 3.1`). -/
theorem cl03_aNeg_eq_zero_iff (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 ↔ a₃ = -a₁₂ ∧ a₂ = a₁₃ ∧ a₁ = -a₂₃ := by
  constructor
  · intro h
    have hsq : (a₃ + a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2 = 0 := by
      rw [← expCl03ANeg_sq, h]
      ring
    have h1 : a₃ + a₁₂ = 0 := by nlinarith [sq_nonneg (a₂ - a₁₃), sq_nonneg (a₁ + a₂₃)]
    have h2 : a₂ - a₁₃ = 0 := by nlinarith [sq_nonneg (a₃ + a₁₂), sq_nonneg (a₁ + a₂₃)]
    have h3 : a₁ + a₂₃ = 0 := by nlinarith [sq_nonneg (a₃ + a₁₂), sq_nonneg (a₂ - a₁₃)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, rfl, h1⟩
    rw [expCl03ANeg_def, h3, h1]
    norm_num

/-- Special case `a₊ = 0` of `Theorem 3.1` (`Subsection 3.1`). -/
theorem exp_cl03_of_aPos_eq_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let am := expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let c := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 0 3 rfl
        (c * (Real.exp a₁₂₃ + Real.exp (-a₁₂₃) * Real.cos am))
        (c * (Real.exp (-a₁₂₃) * (a₁ + a₂₃) * Real.sinc am))
        (c * (Real.exp (-a₁₂₃) * (a₂ - a₁₃) * Real.sinc am))
        (c * (Real.exp (-a₁₂₃) * (a₃ + a₁₂) * Real.sinc am))
        (c * (Real.exp (-a₁₂₃) * (a₃ + a₁₂) * Real.sinc am))
        (c * (-Real.exp (-a₁₂₃) * (a₂ - a₁₃) * Real.sinc am))
        (c * (Real.exp (-a₁₂₃) * (a₁ + a₂₃) * Real.sinc am))
        (c * (Real.exp a₁₂₃ - Real.exp (-a₁₂₃) * Real.cos am)) := by
  obtain ⟨h3, h2, h1⟩ := (cl03_aPos_eq_zero_iff a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).mp hap
  rw [exp_cl03, expCl03Coeffs_def]
  dsimp only
  rw [hap, h1, h2, h3]
  simp only [Real.cos_zero, mul_one, sub_self, neg_add_cancel]
  congr 1 <;> ring

/-- Special case `a₋ = 0` of `Theorem 3.1` (`Subsection 3.1`). -/
theorem exp_cl03_of_aNeg_eq_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (ham : expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let ap := expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let c := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 0 3 rfl
        (c * (Real.exp a₁₂₃ * Real.cos ap + Real.exp (-a₁₂₃)))
        (c * (Real.exp a₁₂₃ * (a₁ - a₂₃) * Real.sinc ap))
        (c * (Real.exp a₁₂₃ * (a₂ + a₁₃) * Real.sinc ap))
        (c * (Real.exp a₁₂₃ * (a₃ - a₁₂) * Real.sinc ap))
        (c * (-Real.exp a₁₂₃ * (a₃ - a₁₂) * Real.sinc ap))
        (c * (Real.exp a₁₂₃ * (a₂ + a₁₃) * Real.sinc ap))
        (c * (-Real.exp a₁₂₃ * (a₁ - a₂₃) * Real.sinc ap))
        (c * (Real.exp a₁₂₃ * Real.cos ap - Real.exp (-a₁₂₃))) := by
  obtain ⟨h3, h2, h1⟩ := (cl03_aNeg_eq_zero_iff a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).mp ham
  rw [exp_cl03, expCl03Coeffs_def]
  dsimp only
  rw [ham, h1, h2, h3]
  simp only [Real.cos_zero, mul_one, sub_self, neg_add_cancel]
  congr 1 <;> ring

/-- Special case `a₊ = a₋ = 0` (pure scalar plus pseudoscalar `a₀ + a₁₂₃ I`) of `Theorem 3.1`
(`Subsection 3.1`). -/
theorem exp_cl03_of_aPos_aNeg_eq_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0)
    (ham : expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    NormedSpace.exp (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 0 3 rfl
        ((1 / 2 : ℝ) * Real.exp a₀ * (Real.exp a₁₂₃ + Real.exp (-a₁₂₃)))
        0 0 0 0 0 0
        ((1 / 2 : ℝ) * Real.exp a₀ * (Real.exp a₁₂₃ - Real.exp (-a₁₂₃))) := by
  obtain ⟨h3p, h2p, h1p⟩ := (cl03_aPos_eq_zero_iff a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).mp hap
  obtain ⟨h3m, h2m, h1m⟩ := (cl03_aNeg_eq_zero_iff a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).mp ham
  rw [exp_cl03_of_aPos_eq_zero a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ hap]
  rw [ham, h1m, h2m, h3m]
  simp only [Real.cos_zero, Real.sinc_zero, mul_one, neg_add_cancel, sub_self, mul_zero]

end Papers.arxiv_2104_01905
