module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661v1,
   https://arxiv.org/abs/2103.16661v1, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2103_16661.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix A Dispersion Analysis and Determinant / Trace of `B2(ψ)`

Formalization of the rest-frame dispersion relation in Appendix A (unnumbered displays) and the
determinant and trace properties of the 1+1D BDN dissipation matrix `B2(ψ)` in Section 3
(`(3.8)`–`(3.10)`), including both the repaired causality equivalence and the refutation of the
literal misprinted causality inequality.

## Main declarations

* **Rest-frame dispersion matrix and polynomial (Appendix A)**:
  `restDispersionB4`, `appendixDispersionMatrix`,
  `restDispersionB4_eq_neg_appendixDispersionMatrix`, `det_restDispersionB4_eq`,
  `dispersionPoly`, `dispersionPolyC`, `det_appendixDispersionMatrix_complex_eq`,
  `det_appendixDispersionMatrix_eq`, `dispersionDiscriminant`, `dispersionDiscriminant_eq`,
  `dispersionPoly_at_one`.
* **Repaired Appendix A characterization & literal `(1.7)` disproof**:
  `dispersionPoly_roots_nonneg_iff`, `appendixA_causal_iff_repaired`,
  `appendixA_strictlyCausal_iff_repaired`, `appendixA_luminal_iff_sharplyCausal`,
  `appendixA_literal_disproof`, `appendixA_literal_disproof_det`.
* **Determinant polynomial and trace of `B2(ψ)` (`(3.8)`–`(3.10)`)**:
  `detB4Coeff`, `detB2Coeff`, `detB0Coeff`, `B2_det_eq_factorized`, `B2_det_eq_poly`,
  `detB4Coeff_nuStar`, `detB2Coeff_nuStar`, `detB0Coeff_nuStar`, `B2_det_nuStar_neg`,
  `detB4Coeff_pos_iff`, `detB4Coeff_neg_iff`, `B2_det_pos_of_large_v`,
  `B2_det_neg_of_literalStrictlyCausal`, `B2_00_neg`, `B2_11_nonpos`, `B2_trace_neg`.

## Source correspondence

`TWRFD_v270321.tex` (§3 L588–664 `(3.8)`–`(3.10)`, Appendix A
L682–736, `arXiv:2103.16661v1`).

## Formalization notes

* Equations `(1.7)` (L141–143) and `(1.12)` (L180–182) reverse `≥` / `>` as `≤` / `<` relative to
  the Appendix A characteristic speed bounds `σ² ≤ 1` and `σ² < 1`; `appendixA_literal_disproof`
  refutes the literal inequality at `(η, μ, ν) = (1, 2, 1)`, and
  `B2_det_neg_of_literalStrictlyCausal` records the opposite sign of `det B2` under the literal
  strict inequality.
-/

public section

namespace Papers.arxiv_2103_16661

open Matrix

/-! ### 1. Rest-Frame Dispersion Matrix and Characteristic Polynomial (Appendix A) -/

section DispersionRelation

/-- Rest-frame contraction `λ² B^{α0γ0} + i ξ λ (B^{α0γ1} + B^{α1γ0}) - ξ² B^{α1γ1}`
evaluated on `(α, γ) ∈ {0, 1}²` at the fluid rest state `ψ₀ = (1, 0, 0, 0)`. -/
noncomputable def restDispersionB4 (η μ ν : ℝ) (lam xi : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ψ₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let block (b d : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun α γ ↦ (B4 η μ ν ψ₀ (Fin.castAdd 2 α) b (Fin.castAdd 2 γ) d : ℂ)
  lam ^ 2 • block 0 0 + (Complex.I * xi * lam) • (block 0 1 + block 1 0) - xi ^ 2 • block 1 1

theorem restDispersionB4_def (η μ ν : ℝ) (lam xi : ℂ) :
    restDispersionB4 η μ ν lam xi =
      let ψ₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
      let block (b d : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun α γ ↦ (B4 η μ ν ψ₀ (Fin.castAdd 2 α) b (Fin.castAdd 2 γ) d : ℂ)
      lam ^ 2 • block 0 0 + (Complex.I * xi * lam) • (block 0 1 + block 1 0) -
        xi ^ 2 • block 1 1 := by rfl

@[simp] theorem restDispersionB4_apply (η μ ν : ℝ) (lam xi : ℂ) (α γ : Fin 2) :
    restDispersionB4 η μ ν lam xi α γ =
      lam ^ 2 * (B4 η μ ν ![1, 0, 0, 0] (Fin.castAdd 2 α) 0 (Fin.castAdd 2 γ) 0 : ℂ) +
        Complex.I * xi * lam *
          ((B4 η μ ν ![1, 0, 0, 0] (Fin.castAdd 2 α) 0 (Fin.castAdd 2 γ) 1 : ℂ) +
           (B4 η μ ν ![1, 0, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 0 : ℂ)) -
        xi ^ 2 * (B4 η μ ν ![1, 0, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1 : ℂ) := by rfl

/-- Explicit `2 × 2` dispersion matrix from Appendix A. -/
noncomputable def appendixDispersionMatrix (η μ ν : ℝ) (lam xi : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 9 * (μ : ℂ) * lam ^ 2 - (ν : ℂ) * xi ^ 2
       else Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ)))
    else
      (if j = 0 then Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ))
       else (ν : ℂ) * lam ^ 2 + ((etaTilde η : ℂ) - (μ : ℂ)) * xi ^ 2)

theorem appendixDispersionMatrix_def (η μ ν : ℝ) (lam xi : ℂ) :
    appendixDispersionMatrix η μ ν lam xi =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 9 * (μ : ℂ) * lam ^ 2 - (ν : ℂ) * xi ^ 2
           else Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ)))
        else
          (if j = 0 then Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ))
           else (ν : ℂ) * lam ^ 2 + ((etaTilde η : ℂ) - (μ : ℂ)) * xi ^ 2) := by rfl

@[simp] theorem appendixDispersionMatrix_00 (η μ ν : ℝ) (lam xi : ℂ) :
    appendixDispersionMatrix η μ ν lam xi 0 0 =
      9 * (μ : ℂ) * lam ^ 2 - (ν : ℂ) * xi ^ 2 := by rfl

@[simp] theorem appendixDispersionMatrix_01 (η μ ν : ℝ) (lam xi : ℂ) :
    appendixDispersionMatrix η μ ν lam xi 0 1 =
      Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ)) := by rfl

@[simp] theorem appendixDispersionMatrix_10 (η μ ν : ℝ) (lam xi : ℂ) :
    appendixDispersionMatrix η μ ν lam xi 1 0 =
      Complex.I * xi * lam * (3 * (μ : ℂ) + (ν : ℂ)) := by rfl

@[simp] theorem appendixDispersionMatrix_11 (η μ ν : ℝ) (lam xi : ℂ) :
    appendixDispersionMatrix η μ ν lam xi 1 1 =
      (ν : ℂ) * lam ^ 2 + ((etaTilde η : ℂ) - (μ : ℂ)) * xi ^ 2 := by rfl

private lemma castAdd2_zero : Fin.castAdd 2 (0 : Fin 2) = 0 := by rfl

private lemma castAdd2_one : Fin.castAdd 2 (1 : Fin 2) = 1 := by rfl

private lemma rest0 : (![1, 0, 0, 0] : Fin 4 → ℝ) 0 = 1 := by rfl
private lemma rest1 : (![1, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := by rfl
private lemma rest2 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := by rfl
private lemma rest3 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := by rfl

private lemma fourVel4_rest : fourVel4 ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
  have hsq : minkowskiSq4 ![1, 0, 0, 0] = 1 := by
    rw [minkowskiSq4_apply]; norm_num
  have hth : theta4 ![1, 0, 0, 0] = 1 := by
    rw [theta4_def, hsq, Real.sqrt_one, inv_one]
  ext α
  rw [fourVel4_apply, hth, one_mul]

/-- The raw 3+1D rest-frame contraction `restDispersionB4` equals
`-appendixDispersionMatrix` (Appendix A). -/
theorem restDispersionB4_eq_neg_appendixDispersionMatrix (η μ ν : ℝ) (lam xi : ℂ) :
    restDispersionB4 η μ ν lam xi = -appendixDispersionMatrix η μ ν lam xi := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, restDispersionB4_apply, Matrix.neg_apply,
      appendixDispersionMatrix_00, appendixDispersionMatrix_01, appendixDispersionMatrix_10,
      appendixDispersionMatrix_11, castAdd2_zero, castAdd2_one, B4_def, fourVel4_rest,
      Bvisc4_def, Bther4_def, Bvelo4_def, projPi4_def, Fin.sum_univ_four, Fin.isValue,
      rest0, rest1, rest2, rest3, g4_zero, g4_one, g4_two, g4_three, etaTilde_def] <;>
    push_cast <;> ring

/-- Determinant identity connecting the 3+1D contraction `restDispersionB4` to
`appendixDispersionMatrix` (Appendix A). -/
theorem det_restDispersionB4_eq (η μ ν : ℝ) (lam xi : ℂ) :
    (restDispersionB4 η μ ν lam xi).det = (appendixDispersionMatrix η μ ν lam xi).det := by
  rw [restDispersionB4_eq_neg_appendixDispersionMatrix, Matrix.det_neg, Fintype.card_fin]
  norm_num

/-- Characteristic speed polynomial `π(s) = 9 μ ν s² - 3 μ (3 η̃ + 2 ν) s - ν (η̃ - μ)`
(Appendix A). -/
noncomputable def dispersionPoly (η μ ν s : ℝ) : ℝ :=
  9 * μ * ν * s ^ 2 - 3 * μ * (3 * etaTilde η + 2 * ν) * s - ν * (etaTilde η - μ)

theorem dispersionPoly_def (η μ ν s : ℝ) :
    dispersionPoly η μ ν s =
      9 * μ * ν * s ^ 2 - 3 * μ * (3 * etaTilde η + 2 * ν) * s - ν * (etaTilde η - μ) := by rfl

/-- Complexified characteristic speed polynomial `π(s)` evaluated at `s : ℂ` (Appendix A). -/
noncomputable def dispersionPolyC (η μ ν : ℝ) (s : ℂ) : ℂ :=
  9 * (μ : ℂ) * (ν : ℂ) * s ^ 2 -
    3 * (μ : ℂ) * (3 * (etaTilde η : ℂ) + 2 * (ν : ℂ)) * s -
    (ν : ℂ) * ((etaTilde η : ℂ) - (μ : ℂ))

theorem dispersionPolyC_def (η μ ν : ℝ) (s : ℂ) :
    dispersionPolyC η μ ν s =
      9 * (μ : ℂ) * (ν : ℂ) * s ^ 2 -
        3 * (μ : ℂ) * (3 * (etaTilde η : ℂ) + 2 * (ν : ℂ)) * s -
        (ν : ℂ) * ((etaTilde η : ℂ) - (μ : ℂ)) := by rfl

@[simp] theorem dispersionPolyC_ofReal (η μ ν s : ℝ) :
    dispersionPolyC η μ ν (s : ℂ) = (dispersionPoly η μ ν s : ℂ) := by
  rw [dispersionPolyC_def, dispersionPoly_def]
  push_cast
  ring

/-- Complex determinant factorization `(appendixDispersionMatrix η μ ν (i σ ξ) ξ).det = ξ⁴ π(σ²)`
for `σ, ξ : ℂ` (Appendix A). -/
theorem det_appendixDispersionMatrix_complex_eq (η μ ν : ℝ) (σ xi : ℂ) :
    (appendixDispersionMatrix η μ ν (Complex.I * σ * xi) xi).det =
      xi ^ 4 * dispersionPolyC η μ ν (σ ^ 2) := by
  have hlam : (Complex.I * σ * xi) ^ 2 = -(σ ^ 2 * xi ^ 2) := by
    calc (Complex.I * σ * xi) ^ 2 = Complex.I ^ 2 * σ ^ 2 * xi ^ 2 := by ring
      _ = (-1) * σ ^ 2 * xi ^ 2 := by rw [Complex.I_sq]
      _ = -(σ ^ 2 * xi ^ 2) := by ring
  have hcross : Complex.I * xi * (Complex.I * σ * xi) = -(σ * xi ^ 2) := by
    calc Complex.I * xi * (Complex.I * σ * xi) = Complex.I ^ 2 * σ * xi ^ 2 := by ring
      _ = (-1) * σ * xi ^ 2 := by rw [Complex.I_sq]
      _ = -(σ * xi ^ 2) := by ring
  rw [Matrix.det_fin_two, appendixDispersionMatrix_00, appendixDispersionMatrix_01,
    appendixDispersionMatrix_10, appendixDispersionMatrix_11, hlam, hcross, dispersionPolyC_def]
  ring

/-- Real-speed determinant factorization `(appendixDispersionMatrix η μ ν (i σ ξ) ξ).det = ξ⁴ π(σ²)`
(Appendix A). -/
theorem det_appendixDispersionMatrix_eq (η μ ν σ : ℝ) (xi : ℂ) :
    (appendixDispersionMatrix η μ ν (Complex.I * (σ : ℂ) * xi) xi).det =
      xi ^ 4 * (dispersionPoly η μ ν (σ ^ 2) : ℂ) := by
  rw [det_appendixDispersionMatrix_complex_eq, ← Complex.ofReal_pow, dispersionPolyC_ofReal]

/-- Discriminant `Δ = η̃ (81 μ² η̃ + 36 μ ν (3 μ + ν))` of `dispersionPoly`. -/
noncomputable def dispersionDiscriminant (η μ ν : ℝ) : ℝ :=
  etaTilde η * (81 * μ ^ 2 * etaTilde η + 36 * μ * ν * (3 * μ + ν))

theorem dispersionDiscriminant_def (η μ ν : ℝ) :
    dispersionDiscriminant η μ ν =
      etaTilde η * (81 * μ ^ 2 * etaTilde η + 36 * μ * ν * (3 * μ + ν)) := by rfl

/-- Exact quadratic discriminant identity `b² - 4 a c = Δ` for `dispersionPoly`. -/
theorem dispersionDiscriminant_eq (η μ ν : ℝ) :
    (-3 * μ * (3 * etaTilde η + 2 * ν)) ^ 2 - 4 * (9 * μ * ν) * (-ν * (etaTilde η - μ)) =
      dispersionDiscriminant η μ ν := by
  rw [dispersionDiscriminant_def]
  ring

/-- Strict positivity of `dispersionDiscriminant` when `0 < η`, `0 < μ`, `0 < ν`. -/
theorem dispersionDiscriminant_pos {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    0 < dispersionDiscriminant η μ ν := by
  rw [dispersionDiscriminant_def]
  have hηt : 0 < etaTilde η := etaTilde_pos_iff.mpr hη
  positivity

/-- Value of `dispersionPoly` at `s = 1`: `π(1) = 4 μ ν - (9 μ + ν) η̃`. -/
theorem dispersionPoly_at_one (η μ ν : ℝ) :
    dispersionPoly η μ ν 1 = 4 * μ * ν - (9 * μ + ν) * etaTilde η := by
  rw [dispersionPoly_def]
  ring

/-- Factorization of `dispersionPoly η μ ν 1` in terms of `ν - nuStar η μ`. -/
theorem dispersionPoly_at_one_eq_nuStar {η μ : ℝ} (hη : 0 < η)
    (hμ : (4 / 3 : ℝ) * η ≤ μ) (ν : ℝ) :
    dispersionPoly η μ ν 1 = (4 / 3 : ℝ) * (3 * μ - η) * (ν - nuStar η μ) := by
  have hsub : 0 < 3 * μ - η := by linarith
  have hinv : (3 * μ - η) * (3 * μ - η)⁻¹ = 1 := mul_inv_cancel₀ hsub.ne'
  rw [dispersionPoly_at_one, etaTilde_def, nuStar_eq_div hη hμ, div_eq_mul_inv]
  linear_combination 12 * η * μ * hinv

private lemma dispersionPolyC_mul_identity (η μ ν : ℝ) (s : ℂ) :
    36 * (μ : ℂ) * (ν : ℂ) * dispersionPolyC η μ ν s =
      (18 * (μ : ℂ) * (ν : ℂ) * s -
        3 * (μ : ℂ) * (3 * (etaTilde η : ℂ) + 2 * (ν : ℂ))) ^ 2 -
      (dispersionDiscriminant η μ ν : ℂ) := by
  rw [dispersionPolyC_def, dispersionDiscriminant_def]
  push_cast
  ring

private lemma dispersionPolyC_eq_zero_iff {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν)
    (s : ℂ) :
    dispersionPolyC η μ ν s = 0 ↔
      s = (((3 * μ * (3 * etaTilde η + 2 * ν) -
        Real.sqrt (dispersionDiscriminant η μ ν)) / (18 * μ * ν) : ℝ) : ℂ) ∨
      s = (((3 * μ * (3 * etaTilde η + 2 * ν) +
        Real.sqrt (dispersionDiscriminant η μ ν)) / (18 * μ * ν) : ℝ) : ℂ) := by
  have hΔ : 0 ≤ dispersionDiscriminant η μ ν :=
    (dispersionDiscriminant_pos hη hμ hν).le
  have hsqrt_sq : (Real.sqrt (dispersionDiscriminant η μ ν) : ℂ) ^ 2 =
      (dispersionDiscriminant η μ ν : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ]
  have h36 : (36 : ℂ) * (μ : ℂ) * (ν : ℂ) ≠ 0 := by
    exact_mod_cast (show 36 * μ * ν ≠ 0 by positivity)
  have h18 : (18 : ℂ) * (μ : ℂ) * (ν : ℂ) ≠ 0 := by
    exact_mod_cast (show 18 * μ * ν ≠ 0 by positivity)
  let bpos : ℝ := 3 * μ * (3 * etaTilde η + 2 * ν)
  let r : ℝ := Real.sqrt (dispersionDiscriminant η μ ν)
  have hfac :
      36 * (μ : ℂ) * (ν : ℂ) * dispersionPolyC η μ ν s =
        (18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) + (r : ℂ)) *
        (18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) - (r : ℂ)) := by
    rw [dispersionPolyC_mul_identity, ← hsqrt_sq]
    dsimp [bpos, r]
    push_cast
    ring
  calc dispersionPolyC η μ ν s = 0
      ↔ 36 * (μ : ℂ) * (ν : ℂ) * dispersionPolyC η μ ν s = 0 := by
        rw [mul_eq_zero, or_iff_right h36]
    _ ↔ (18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) + (r : ℂ)) *
        (18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) - (r : ℂ)) = 0 := by rw [hfac]
    _ ↔ 18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) + (r : ℂ) = 0 ∨
        18 * (μ : ℂ) * (ν : ℂ) * s - (bpos : ℂ) - (r : ℂ) = 0 := mul_eq_zero
    _ ↔ s = (((bpos - r) / (18 * μ * ν) : ℝ) : ℂ) ∨
        s = (((bpos + r) / (18 * μ * ν) : ℝ) : ℂ) := by
      push_cast
      constructor <;> rintro (h | h)
      · left
        refine (eq_div_iff h18).mpr ?_
        linear_combination h
      · right
        refine (eq_div_iff h18).mpr ?_
        linear_combination h
      · left
        have hs := (eq_div_iff h18).mp h
        linear_combination hs
      · right
        have hs := (eq_div_iff h18).mp h
        linear_combination hs

private lemma dispersionPoly_sq_diff_one (η μ ν : ℝ) :
    (12 * μ * (ν - η)) ^ 2 - dispersionDiscriminant η μ ν =
      36 * μ * ν * dispersionPoly η μ ν 1 := by
  rw [dispersionDiscriminant_def, dispersionPoly_at_one, etaTilde_def]
  ring

/-- All complex roots of `dispersionPoly` are real and nonnegative if and only if
`(4 / 3) η ≤ μ` (given `0 < η, μ, ν`). -/
theorem dispersionPoly_roots_nonneg_iff {η μ ν : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (∀ s : ℂ, dispersionPolyC η μ ν s = 0 → s.im = 0 ∧ 0 ≤ s.re) ↔
      (4 / 3 : ℝ) * η ≤ μ := by
  have hηt : 0 < etaTilde η := etaTilde_pos_iff.mpr hη
  have hΔ : 0 < dispersionDiscriminant η μ ν := dispersionDiscriminant_pos hη hμ hν
  have hb : 0 ≤ 3 * μ * (3 * etaTilde η + 2 * ν) := by positivity
  have h18 : 0 < 18 * μ * ν := by positivity
  let bpos : ℝ := 3 * μ * (3 * etaTilde η + 2 * ν)
  let r : ℝ := Real.sqrt (dispersionDiscriminant η μ ν)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = dispersionDiscriminant η μ ν := Real.sq_sqrt hΔ.le
  constructor
  · intro h
    have hs1 : dispersionPolyC η μ ν (((bpos - r) / (18 * μ * ν) : ℝ) : ℂ) = 0 :=
      (dispersionPolyC_eq_zero_iff hη hμ hν _).mpr (Or.inl rfl)
    have hre : 0 ≤ (bpos - r) / (18 * μ * ν) := by
      have h' := (h _ hs1).2
      rwa [Complex.ofReal_re] at h'
    have hr_le : r ≤ bpos := by
      have hsub : 0 ≤ bpos - r := (div_nonneg_iff.mp hre).elim (fun x ↦ x.1)
        (fun x ↦ by linarith)
      linarith
    have hsq_le : dispersionDiscriminant η μ ν ≤ bpos ^ 2 := by
      rw [← hr_sq]
      exact pow_le_pow_left₀ hr_nn hr_le 2
    have hrem : 0 ≤ 36 * μ * ν ^ 2 * (μ - etaTilde η) := by
      have hid : bpos ^ 2 - dispersionDiscriminant η μ ν = 36 * μ * ν ^ 2 * (μ - etaTilde η) := by
        dsimp [bpos]
        rw [dispersionDiscriminant_def]
        ring
      linarith
    have h36 : 0 < 36 * μ * ν ^ 2 := by positivity
    have hsub_nn : 0 ≤ μ - etaTilde η := (mul_nonneg_iff_of_pos_left h36).mp hrem
    rw [etaTilde_def] at hsub_nn
    linarith
  · intro hμ_ge s hs
    rw [dispersionPolyC_eq_zero_iff hη hμ hν s] at hs
    have hsub_nn : 0 ≤ μ - etaTilde η := by rw [etaTilde_def]; linarith
    have hid : bpos ^ 2 - dispersionDiscriminant η μ ν = 36 * μ * ν ^ 2 * (μ - etaTilde η) := by
      dsimp [bpos]
      rw [dispersionDiscriminant_def]
      ring
    have hsq_le : r ^ 2 ≤ bpos ^ 2 := by
      rw [hr_sq]
      have h36 : 0 ≤ 36 * μ * ν ^ 2 * (μ - etaTilde η) := by positivity
      linarith
    have hr_le : r ≤ bpos := (abs_le_of_sq_le_sq' hsq_le hb).2
    rcases hs with rfl | rfl
    · refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr hr_le) h18.le
    · refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      exact div_nonneg (add_nonneg hb hr_nn) h18.le

/-- **Repaired Appendix A characterization (general causality)**: for `0 < η, μ, ν`, all complex
roots `s` of `dispersionPoly` satisfy `s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1` if and only if
`IsCausal η μ ν` (`(4 / 3) η ≤ μ ∧ nuStar η μ ≤ ν`). -/
theorem appendixA_causal_iff_repaired {η μ ν : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (∀ s : ℂ, dispersionPolyC η μ ν s = 0 → s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) ↔
      IsCausal η μ ν := by
  have hΔ : 0 < dispersionDiscriminant η μ ν := dispersionDiscriminant_pos hη hμ hν
  have h18 : 0 < 18 * μ * ν := by positivity
  let bpos : ℝ := 3 * μ * (3 * etaTilde η + 2 * ν)
  let r : ℝ := Real.sqrt (dispersionDiscriminant η μ ν)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ
  have hr_sq : r ^ 2 = dispersionDiscriminant η μ ν := Real.sq_sqrt hΔ.le
  constructor
  · intro h
    have hnonneg : (4 / 3 : ℝ) * η ≤ μ :=
      (dispersionPoly_roots_nonneg_iff hη hμ hν).mp fun s hs ↦
        ⟨(h s hs).1, (h s hs).2.1⟩
    have hs2 : dispersionPolyC η μ ν (((bpos + r) / (18 * μ * ν) : ℝ) : ℂ) = 0 :=
      (dispersionPolyC_eq_zero_iff hη hμ hν _).mpr (Or.inr rfl)
    have hre : (bpos + r) / (18 * μ * ν) ≤ 1 := by
      have h' := (h _ hs2).2.2
      rwa [Complex.ofReal_re] at h'
    have hlin : bpos + r ≤ 18 * μ * ν := (div_le_one h18).mp hre
    have hdiff_eq : 18 * μ * ν - bpos = 12 * μ * (ν - η) := by
      dsimp [bpos]; rw [etaTilde_def]; ring
    have hr_le : r ≤ 12 * μ * (ν - η) := by linarith
    have hc_pos : 0 ≤ 12 * μ * (ν - η) := hr_pos.le.trans hr_le
    have hsq : dispersionDiscriminant η μ ν ≤ (12 * μ * (ν - η)) ^ 2 := by
      rw [← hr_sq]
      exact pow_le_pow_left₀ hr_pos.le hr_le 2
    have hpoly_nn : 0 ≤ 36 * μ * ν * dispersionPoly η μ ν 1 := by
      linarith [dispersionPoly_sq_diff_one η μ ν]
    have h36 : 0 < 36 * μ * ν := by positivity
    have hpi1 : 0 ≤ dispersionPoly η μ ν 1 := (mul_nonneg_iff_of_pos_left h36).mp hpoly_nn
    rw [dispersionPoly_at_one_eq_nuStar hη hnonneg ν] at hpi1
    have hfac_pos : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
    have hsub : 0 ≤ ν - nuStar η μ := (mul_nonneg_iff_of_pos_left hfac_pos).mp hpi1
    exact isCausal_iff.mpr ⟨hnonneg, sub_nonneg.mp hsub⟩
  · intro hc s hs
    obtain ⟨hμ_ge, hν_ge⟩ := isCausal_iff.mp hc
    have hnonneg := (dispersionPoly_roots_nonneg_iff hη hμ hν).mpr hμ_ge s hs
    refine ⟨hnonneg.1, hnonneg.2, ?_⟩
    have hlt_nu : η < ν := by
      have h3 := three_mul_lt_nuStar hη hμ_ge
      linarith
    have hc_pos : 0 ≤ 12 * μ * (ν - η) := by nlinarith
    have hpi1 : 0 ≤ dispersionPoly η μ ν 1 := by
      rw [dispersionPoly_at_one_eq_nuStar hη hμ_ge ν]
      have hfac_pos : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
      exact mul_nonneg hfac_pos.le (sub_nonneg.mpr hν_ge)
    have hsq : r ^ 2 ≤ (12 * μ * (ν - η)) ^ 2 := by
      rw [hr_sq]
      have h36 : 0 < 36 * μ * ν := by positivity
      linarith [dispersionPoly_sq_diff_one η μ ν, mul_nonneg h36.le hpi1]
    have hr_le : r ≤ 12 * μ * (ν - η) := (abs_le_of_sq_le_sq' hsq hc_pos).2
    have hdiff_eq : 18 * μ * ν - bpos = 12 * μ * (ν - η) := by
      dsimp [bpos]; rw [etaTilde_def]; ring
    rw [dispersionPolyC_eq_zero_iff hη hμ hν s] at hs
    rcases hs with rfl | rfl
    · rw [Complex.ofReal_re, div_le_one h18]
      linarith
    · rw [Complex.ofReal_re, div_le_one h18]
      linarith

/-- **Repaired Appendix A characterization (strict causality)**: for `0 < η, μ, ν`, all complex
roots `s` of `dispersionPoly` satisfy `s.im = 0 ∧ 0 ≤ s.re ∧ s.re < 1` if and only if
`IsStrictlyCausal η μ ν` (`(4 / 3) η ≤ μ ∧ nuStar η μ < ν`). -/
theorem appendixA_strictlyCausal_iff_repaired {η μ ν : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (∀ s : ℂ, dispersionPolyC η μ ν s = 0 → s.im = 0 ∧ 0 ≤ s.re ∧ s.re < 1) ↔
      IsStrictlyCausal η μ ν := by
  have hΔ : 0 < dispersionDiscriminant η μ ν := dispersionDiscriminant_pos hη hμ hν
  have h18 : 0 < 18 * μ * ν := by positivity
  let bpos : ℝ := 3 * μ * (3 * etaTilde η + 2 * ν)
  let r : ℝ := Real.sqrt (dispersionDiscriminant η μ ν)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ
  have hr_sq : r ^ 2 = dispersionDiscriminant η μ ν := Real.sq_sqrt hΔ.le
  constructor
  · intro h
    have hnonneg : (4 / 3 : ℝ) * η ≤ μ :=
      (dispersionPoly_roots_nonneg_iff hη hμ hν).mp fun s hs ↦
        ⟨(h s hs).1, (h s hs).2.1⟩
    have hs2 : dispersionPolyC η μ ν (((bpos + r) / (18 * μ * ν) : ℝ) : ℂ) = 0 :=
      (dispersionPolyC_eq_zero_iff hη hμ hν _).mpr (Or.inr rfl)
    have hre : (bpos + r) / (18 * μ * ν) < 1 := by
      have h' := (h _ hs2).2.2
      rwa [Complex.ofReal_re] at h'
    have hlin : bpos + r < 18 * μ * ν := (div_lt_one h18).mp hre
    have hdiff_eq : 18 * μ * ν - bpos = 12 * μ * (ν - η) := by
      dsimp [bpos]; rw [etaTilde_def]; ring
    have hr_lt : r < 12 * μ * (ν - η) := by linarith
    have hsq : dispersionDiscriminant η μ ν < (12 * μ * (ν - η)) ^ 2 := by
      rw [← hr_sq]
      exact pow_lt_pow_left₀ hr_lt hr_pos.le two_ne_zero
    have hpoly_pos : 0 < 36 * μ * ν * dispersionPoly η μ ν 1 := by
      linarith [dispersionPoly_sq_diff_one η μ ν]
    have h36 : 0 < 36 * μ * ν := by positivity
    have hpi1 : 0 < dispersionPoly η μ ν 1 := (mul_pos_iff_of_pos_left h36).mp hpoly_pos
    rw [dispersionPoly_at_one_eq_nuStar hη hnonneg ν] at hpi1
    have hfac_pos : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
    have hsub : 0 < ν - nuStar η μ := (mul_pos_iff_of_pos_left hfac_pos).mp hpi1
    exact isStrictlyCausal_iff.mpr ⟨hnonneg, sub_pos.mp hsub⟩
  · intro hsc s hs
    obtain ⟨hμ_ge, hν_gt⟩ := isStrictlyCausal_iff.mp hsc
    have hnonneg := (dispersionPoly_roots_nonneg_iff hη hμ hν).mpr hμ_ge s hs
    refine ⟨hnonneg.1, hnonneg.2, ?_⟩
    have hlt_nu : η < ν := by
      have h3 := three_mul_lt_nuStar hη hμ_ge
      linarith
    have hc_pos : 0 < 12 * μ * (ν - η) := by nlinarith
    have hpi1 : 0 < dispersionPoly η μ ν 1 := by
      rw [dispersionPoly_at_one_eq_nuStar hη hμ_ge ν]
      have hfac_pos : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
      exact mul_pos hfac_pos (sub_pos.mpr hν_gt)
    have hsq : r ^ 2 < (12 * μ * (ν - η)) ^ 2 := by
      rw [hr_sq]
      have h36 : 0 < 36 * μ * ν := by positivity
      linarith [dispersionPoly_sq_diff_one η μ ν, mul_pos h36 hpi1]
    have hr_lt : r < 12 * μ * (ν - η) := (abs_lt_of_sq_lt_sq' hsq hc_pos.le).2
    have hdiff_eq : 18 * μ * ν - bpos = 12 * μ * (ν - η) := by
      dsimp [bpos]; rw [etaTilde_def]; ring
    rw [dispersionPolyC_eq_zero_iff hη hμ hν s] at hs
    rcases hs with rfl | rfl
    · rw [Complex.ofReal_re, div_lt_one h18]
      linarith
    · rw [Complex.ofReal_re, div_lt_one h18]
      linarith

/-- Under `IsCausal η μ ν` (`0 < η`), a luminal characteristic speed `π(1) = 0` occurs if and
only if `IsSharplyCausal η μ ν`. -/
theorem appendixA_luminal_iff_sharplyCausal {η μ ν : ℝ}
    (hη : 0 < η) (hc : IsCausal η μ ν) :
    dispersionPoly η μ ν 1 = 0 ↔ IsSharplyCausal η μ ν := by
  obtain ⟨hμ, _⟩ := isCausal_iff.mp hc
  have hfac_ne : (4 / 3 : ℝ) * (3 * μ - η) ≠ 0 := by linarith
  rw [dispersionPoly_at_one_eq_nuStar hη hμ ν, mul_eq_zero, or_iff_right hfac_ne, sub_eq_zero,
    isSharplyCausal_iff]
  exact ⟨fun h ↦ ⟨hμ, h⟩, fun h ↦ h.2⟩

/-- **Disproof of literal `(1.7)`**: at `(η, μ, ν) = (1, 2, 1)`, all positivity assumptions and the
literal misprinted causality condition `IsLiteralCausal 1 2 1` hold, yet `dispersionPoly 1 2 1`
has a real root `s > 1`, corresponding to a superluminal characteristic speed `σ² > 1`. -/
theorem appendixA_literal_disproof :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ IsLiteralCausal 1 2 1 ∧
      ∃ s : ℝ, 1 < s ∧ dispersionPoly 1 2 1 s = 0 := by
  have hnu : nuStar 1 2 = (18 / 5 : ℝ) := by
    rw [nuStar_eq_div (by norm_num) (by norm_num)]
    norm_num
  have hlit : IsLiteralCausal 1 2 1 := by
    rw [isLiteralCausal_iff, hnu]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hlit, 1 + Real.sqrt 78 / 9, ?_, ?_⟩
  · have hrt : 0 < Real.sqrt 78 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · rw [dispersionPoly_def, etaTilde_def]
    have hsq : Real.sqrt 78 ^ 2 = 78 := Real.sq_sqrt (by norm_num)
    linear_combination (2 / 9 : ℝ) * hsq

/-- Companion determinant witness to `appendixA_literal_disproof`: at `(1, 2, 1)` there exists a
superluminal speed `σ` (`σ² > 1`) where `(restDispersionB4 1 2 1 (i σ ξ) ξ).det = 0`. -/
theorem appendixA_literal_disproof_det :
    IsLiteralCausal 1 2 1 ∧
      ∃ σ : ℝ, 1 < σ ^ 2 ∧
        ∀ xi : ℂ, (restDispersionB4 1 2 1 (Complex.I * (σ : ℂ) * xi) xi).det = 0 := by
  rcases appendixA_literal_disproof with ⟨_, _, _, hlit, s, hs1, hpoly⟩
  have hs0 : 0 ≤ s := by linarith
  refine ⟨hlit, Real.sqrt s, ?_, fun xi ↦ ?_⟩
  · rwa [Real.sq_sqrt hs0]
  · rw [det_restDispersionB4_eq, det_appendixDispersionMatrix_eq, Real.sq_sqrt hs0, hpoly]
    simp

end DispersionRelation

/-! ### 2. Determinant Polynomial and Trace of `B2(ψ)` (`(3.8)`–`(3.10)`) -/

section DetAndTraceB2

/-- Quartic coefficient `c₄(η̃, μ, ν) = -9 η̃ μ - η̃ ν + 4 μ ν` in `det B2(ψ)` (`(3.8)`). -/
noncomputable def detB4Coeff (η μ ν : ℝ) : ℝ :=
  -9 * etaTilde η * μ - etaTilde η * ν + 4 * μ * ν

theorem detB4Coeff_def (η μ ν : ℝ) :
    detB4Coeff η μ ν = -9 * etaTilde η * μ - etaTilde η * ν + 4 * μ * ν := by rfl

/-- Quadratic coefficient `c₂(η̃, μ, ν) = -9 η̃ μ - 2 η̃ ν - 4 μ ν` in `det B2(ψ)` (`(3.8)`). -/
noncomputable def detB2Coeff (η μ ν : ℝ) : ℝ :=
  -9 * etaTilde η * μ - 2 * etaTilde η * ν - 4 * μ * ν

theorem detB2Coeff_def (η μ ν : ℝ) :
    detB2Coeff η μ ν = -9 * etaTilde η * μ - 2 * etaTilde η * ν - 4 * μ * ν := by rfl

/-- Constant coefficient `c₀(η̃, μ, ν) = -η̃ ν + μ ν` in `det B2(ψ)` (`(3.8)`). -/
noncomputable def detB0Coeff (η μ ν : ℝ) : ℝ :=
  -etaTilde η * ν + μ * ν

theorem detB0Coeff_def (η μ ν : ℝ) :
    detB0Coeff η μ ν = -etaTilde η * ν + μ * ν := by rfl

/-- Intermediate rank-1 bilinear decomposition (`(3.8)`) of `det B2(ψ)` on
`TauCeti.futureCone ℝ`. -/
theorem B2_det_eq_factorized (η μ ν : ℝ) {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (B2 η μ ν ψ).det =
      -9 * etaTilde η * μ * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 -
        etaTilde η * ν * (1 + (velUV ψ).2 ^ 2) ^ 2 +
        μ * ν * (2 * (velUV ψ).2 ^ 2 - 1) ^ 2 := by
  have huv : (velUV ψ).1 ^ 2 = 1 + (velUV ψ).2 ^ 2 := by linarith [velUV_sq_sub hψ]
  have hu4 : (velUV ψ).1 ^ 4 = (1 + (velUV ψ).2 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, huv]
  have hcross (A : ℝ) :
      (-((velUV ψ).1 * (velUV ψ).2) * A) * (-((velUV ψ).1 * (velUV ψ).2) * A) =
        (velUV ψ).1 ^ 2 * ((velUV ψ).2 ^ 2 * A ^ 2) := by ring
  rw [Matrix.det_fin_two, B2_10, B2_00, B2_01, B2_11, hcross, hu4, huv]
  ring

/-- Polynomial expansion `det B2(ψ) = c₄ v⁴ + c₂ v² + c₀` (`(3.8)`) on
`TauCeti.futureCone ℝ`, where `v = (velUV ψ).2`. -/
theorem B2_det_eq_poly (η μ ν : ℝ) {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (B2 η μ ν ψ).det =
      detB4Coeff η μ ν * (velUV ψ).2 ^ 4 +
        detB2Coeff η μ ν * (velUV ψ).2 ^ 2 +
        detB0Coeff η μ ν := by
  rw [B2_det_eq_factorized η μ ν hψ, detB4Coeff_def, detB2Coeff_def, detB0Coeff_def]
  ring

private lemma nuStar_mul_sub_etaTilde {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    nuStar η μ * (4 * μ - etaTilde η) = 9 * etaTilde η * μ := by
  have hsub : 0 < 3 * μ - η := by linarith
  have hinv : (3 * μ - η) * (3 * μ - η)⁻¹ = 1 := mul_inv_cancel₀ hsub.ne'
  rw [nuStar_eq_div hη hμ, etaTilde_def, div_eq_mul_inv]
  linear_combination 12 * η * μ * hinv

/-- At `ν = nuStar η μ`, the quartic coefficient `c₄` vanishes (`(3.9)`–`(3.10)`). -/
theorem detB4Coeff_nuStar {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    detB4Coeff η μ (nuStar η μ) = 0 := by
  rw [detB4Coeff_def]
  linear_combination nuStar_mul_sub_etaTilde hη hμ

/-- At `ν = nuStar η μ`, `c₂ = -ν (η̃ + 8 μ)` (`(3.9)`). -/
theorem detB2Coeff_nuStar {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) :
    detB2Coeff η μ (nuStar η μ) = -nuStar η μ * (etaTilde η + 8 * μ) := by
  rw [detB2Coeff_def]
  linear_combination nuStar_mul_sub_etaTilde hη hμ

/-- At `ν = nuStar η μ`, `c₀ = ν (μ - η̃)` (`(3.10)`). -/
theorem detB0Coeff_nuStar (η μ : ℝ) :
    detB0Coeff η μ (nuStar η μ) = nuStar η μ * (μ - etaTilde η) := by
  rw [detB0Coeff_def]
  ring

/-- In the sharply causal case (`ν = nuStar η μ`), `det B2(ψ) < 0` whenever `v² > 1 / 8`
(covering both shock end states `ψ_-` and `ψ_+`, §3). -/
theorem B2_det_nuStar_neg {η μ ν : ℝ} {ψ : ℝ × ℝ}
    (hη : 0 < η) (hsc : IsSharplyCausal η μ ν)
    (hψ : ψ ∈ TauCeti.futureCone ℝ) (hv : (1 / 8 : ℝ) < (velUV ψ).2 ^ 2) :
    (B2 η μ ν ψ).det < 0 := by
  obtain ⟨hμ, rfl⟩ := isSharplyCausal_iff.mp hsc
  have hν : 0 < nuStar η μ := nuStar_pos hη hμ
  have hηt : 0 < etaTilde η := etaTilde_pos_iff.mpr hη
  have hμpos : 0 < μ := by linarith
  rw [B2_det_eq_poly η μ (nuStar η μ) hψ, detB4Coeff_nuStar hη hμ,
    detB2Coeff_nuStar hη hμ, detB0Coeff_nuStar η μ]
  have hlin : (etaTilde η + 8 * μ) * (1 / 8 : ℝ) < (etaTilde η + 8 * μ) * (velUV ψ).2 ^ 2 :=
    mul_lt_mul_of_pos_left hv (by positivity)
  have hneg : μ - etaTilde η - (etaTilde η + 8 * μ) * (velUV ψ).2 ^ 2 < 0 := by linarith
  calc 0 * (velUV ψ).2 ^ 4 + -nuStar η μ * (etaTilde η + 8 * μ) * (velUV ψ).2 ^ 2 +
        nuStar η μ * (μ - etaTilde η)
      = nuStar η μ * (μ - etaTilde η - (etaTilde η + 8 * μ) * (velUV ψ).2 ^ 2) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hν hneg

/-- Exact affine factorization `c₄(η̃, μ, ν) = (4 / 3) (3 μ - η) (ν - nuStar η μ)`. -/
theorem detB4Coeff_eq_nuStar {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (ν : ℝ) :
    detB4Coeff η μ ν = (4 / 3 : ℝ) * (3 * μ - η) * (ν - nuStar η μ) := by
  have hsub : 0 < 3 * μ - η := by linarith
  have hinv : (3 * μ - η) * (3 * μ - η)⁻¹ = 1 := mul_inv_cancel₀ hsub.ne'
  rw [detB4Coeff_def, etaTilde_def, nuStar_eq_div hη hμ, div_eq_mul_inv]
  linear_combination 12 * η * μ * hinv

/-- Sign equivalence for `c₄`: `0 < detB4Coeff η μ ν ↔ nuStar η μ < ν` when `0 < η` and
`(4 / 3) η ≤ μ`. -/
theorem detB4Coeff_pos_iff {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (ν : ℝ) :
    0 < detB4Coeff η μ ν ↔ nuStar η μ < ν := by
  rw [detB4Coeff_eq_nuStar hη hμ ν]
  have hc : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
  rw [mul_pos_iff_of_pos_left hc, sub_pos]

/-- Sign equivalence for `c₄`: `detB4Coeff η μ ν < 0 ↔ ν < nuStar η μ` when `0 < η` and
`(4 / 3) η ≤ μ`. -/
theorem detB4Coeff_neg_iff {η μ : ℝ} (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (ν : ℝ) :
    detB4Coeff η μ ν < 0 ↔ ν < nuStar η μ := by
  rw [detB4Coeff_eq_nuStar hη hμ ν]
  have hc : 0 < (4 / 3 : ℝ) * (3 * μ - η) := by linarith
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩

/-- Under repaired strict causality `IsStrictlyCausal η μ ν` (`0 < η`), `det B2(ψ) > 0` for
all sufficiently large `|(velUV ψ).2|`. -/
theorem B2_det_pos_of_large_v {η μ ν : ℝ} (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    ∃ V₀ : ℝ, 0 < V₀ ∧
      ∀ ψ ∈ TauCeti.futureCone ℝ, V₀ < |(velUV ψ).2| → 0 < (B2 η μ ν ψ).det := by
  obtain ⟨hμ, hν⟩ := isStrictlyCausal_iff.mp hsc
  have hc4 : 0 < detB4Coeff η μ ν := (detB4Coeff_pos_iff hη hμ ν).mpr hν
  let V₀ : ℝ := 1 + (|detB2Coeff η μ ν| + |detB0Coeff η μ ν|) / detB4Coeff η μ ν
  have hV₀_ge : 1 ≤ V₀ := by
    dsimp [V₀]
    linarith [div_nonneg (add_nonneg (abs_nonneg (detB2Coeff η μ ν))
      (abs_nonneg (detB0Coeff η μ ν))) hc4.le]
  refine ⟨V₀, by linarith, fun ψ hψ hv ↦ ?_⟩
  rw [B2_det_eq_poly η μ ν hψ]
  have hv_gt_one : 1 < |(velUV ψ).2| := lt_of_le_of_lt hV₀_ge hv
  have hv2_gt_one : 1 < (velUV ψ).2 ^ 2 := by nlinarith [sq_abs (velUV ψ).2]
  have hv2_gt_V₀ : V₀ < (velUV ψ).2 ^ 2 := by
    rw [← sq_abs (velUV ψ).2]
    nlinarith
  have hmul : detB4Coeff η μ ν * V₀ =
      detB4Coeff η μ ν + |detB2Coeff η μ ν| + |detB0Coeff η μ ν| := by
    dsimp [V₀]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc4.ne']
    ring
  have hlead : |detB2Coeff η μ ν| + |detB0Coeff η μ ν| <
      detB4Coeff η μ ν * (velUV ψ).2 ^ 2 := by
    nlinarith
  have hc2_lb : -|detB2Coeff η μ ν| ≤ detB2Coeff η μ ν := neg_abs_le _
  have hc0_lb : -|detB0Coeff η μ ν| ≤ detB0Coeff η μ ν := neg_abs_le _
  have hstep1 : |detB0Coeff η μ ν| < detB4Coeff η μ ν * (velUV ψ).2 ^ 2 + detB2Coeff η μ ν := by
    linarith
  have hstep2 : |detB0Coeff η μ ν| * (velUV ψ).2 ^ 2 <
      (detB4Coeff η μ ν * (velUV ψ).2 ^ 2 + detB2Coeff η μ ν) * (velUV ψ).2 ^ 2 :=
    mul_lt_mul_of_pos_right hstep1 (by linarith)
  have hstep3 : 0 ≤ |detB0Coeff η μ ν| * ((velUV ψ).2 ^ 2 - 1) :=
    mul_nonneg (abs_nonneg _) (by linarith)
  linarith

/-- Under the literal misprinted strict causality condition `IsLiteralStrictlyCausal η μ ν`
(`0 < η`, `0 < ν`), `det B2(ψ) < 0` on the entire shock velocity range `v² > 1 / 8`. -/
theorem B2_det_neg_of_literalStrictlyCausal {η μ ν : ℝ} {ψ : ℝ × ℝ}
    (hη : 0 < η) (hlsc : IsLiteralStrictlyCausal η μ ν) (hν : 0 < ν)
    (hψ : ψ ∈ TauCeti.futureCone ℝ) (hv : (1 / 8 : ℝ) < (velUV ψ).2 ^ 2) :
    (B2 η μ ν ψ).det < 0 := by
  obtain ⟨hμ, hνlt⟩ := isLiteralStrictlyCausal_iff.mp hlsc
  have hc4 : detB4Coeff η μ ν < 0 := (detB4Coeff_neg_iff hη hμ ν).mpr hνlt
  have hηt : 0 < etaTilde η := etaTilde_pos_iff.mpr hη
  have hμpos : 0 < μ := by linarith
  let δ : ℝ := (velUV ψ).2 ^ 2 - (1 / 8 : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hv
  rw [B2_det_eq_poly η μ ν hψ]
  have hdecomp :
      detB4Coeff η μ ν * (velUV ψ).2 ^ 4 + detB2Coeff η μ ν * (velUV ψ).2 ^ 2 +
          detB0Coeff η μ ν =
        (9 / 64 : ℝ) * (detB4Coeff η μ ν - 8 * etaTilde η * ν) +
          ((detB4Coeff η μ ν / 4 + detB2Coeff η μ ν) * δ + detB4Coeff η μ ν * δ ^ 2) := by
    dsimp [δ]
    rw [detB4Coeff_def, detB2Coeff_def, detB0Coeff_def]
    ring
  have hterm1 : (9 / 64 : ℝ) * (detB4Coeff η μ ν - 8 * etaTilde η * ν) < 0 := by
    have h8 : 0 < 8 * etaTilde η * ν := by positivity
    linarith
  have hc2_neg : detB2Coeff η μ ν < 0 := by
    rw [detB2Coeff_def]
    have h1 : 0 < 9 * etaTilde η * μ := by positivity
    have h2 : 0 < 2 * etaTilde η * ν := by positivity
    have h3 : 0 < 4 * μ * ν := by positivity
    linarith
  have hterm2 : (detB4Coeff η μ ν / 4 + detB2Coeff η μ ν) * δ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hδ
  have hterm3 : detB4Coeff η μ ν * δ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hc4 (sq_pos_of_pos hδ)
  linarith

/-- Strict negativity of the `(0, 0)` entry of `B2(ψ)` for `0 < η`, `(4 / 3) η ≤ μ`, `0 < ν`. -/
theorem B2_00_neg {η μ ν : ℝ} {ψ : ℝ × ℝ}
    (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (hν : 0 < ν) (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    B2 η μ ν ψ 0 0 < 0 := by
  have hηt : etaTilde η ≤ μ := by rw [etaTilde_def]; exact hμ
  have hμpos : 0 < μ := by linarith
  have huv : (velUV ψ).1 ^ 2 = 1 + (velUV ψ).2 ^ 2 := by linarith [velUV_sq_sub hψ]
  rw [B2_00, huv]
  have h1 : etaTilde η * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 -
      16 * μ * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 ≤ 0 := by
    rw [show etaTilde η * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 -
        16 * μ * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 =
      (etaTilde η - 16 * μ) * ((1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h2 : 1 ≤ ((1 + (velUV ψ).2 ^ 2) + (velUV ψ).2 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (velUV ψ).2]
  have h3 : ν ≤ ν * ((1 + (velUV ψ).2 ^ 2) + (velUV ψ).2 ^ 2) ^ 2 :=
    le_mul_of_one_le_right hν.le h2
  linarith

/-- Nonpositivity of the `(1, 1)` entry of `B2(ψ)` for `0 < η`, `(4 / 3) η ≤ μ`, `0 < ν`. -/
theorem B2_11_nonpos {η μ ν : ℝ} {ψ : ℝ × ℝ}
    (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (hν : 0 < ν) (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    B2 η μ ν ψ 1 1 ≤ 0 := by
  have hηt : etaTilde η ≤ μ := by rw [etaTilde_def]; exact hμ
  have hμpos : 0 < μ := by linarith
  have huv : (velUV ψ).1 ^ 2 = 1 + (velUV ψ).2 ^ 2 := by linarith [velUV_sq_sub hψ]
  have hu4 : (velUV ψ).1 ^ 4 = (1 + (velUV ψ).2 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, huv]
  rw [B2_11, hu4, huv]
  have h1 : etaTilde η * (1 + (velUV ψ).2 ^ 2) ^ 2 ≤ μ * (1 + (velUV ψ).2 ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hηt (sq_nonneg _)
  have h2 : (1 + (velUV ψ).2 ^ 2) ^ 2 ≤ (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 := by
    nlinarith [sq_nonneg (velUV ψ).2]
  have h3 : μ * (1 + (velUV ψ).2 ^ 2) ^ 2 ≤ μ * (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 hμpos.le
  have h4 : 0 ≤ 4 * ν * (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2 := by positivity
  linarith

/-- Strict negativity of `(B2 η μ ν ψ).trace` on `TauCeti.futureCone ℝ` whenever `0 < η`,
`(4 / 3) η ≤ μ`, and `0 < ν` (§3 L657). -/
theorem B2_trace_neg {η μ ν : ℝ} {ψ : ℝ × ℝ}
    (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (hν : 0 < ν) (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (B2 η μ ν ψ).trace < 0 := by
  rw [Matrix.trace_fin_two]
  exact add_neg_of_neg_of_nonpos (B2_00_neg hη hμ hν hψ) (B2_11_nonpos hη hμ hν hψ)

end DetAndTraceB2

end Papers.arxiv_2103_16661
