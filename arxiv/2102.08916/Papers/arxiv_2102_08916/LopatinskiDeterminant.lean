module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Trakhinin, "On weak stability of shock
   waves in 2D compressible elastodynamics", arXiv:2102.08916v1,
   https://arxiv.org/abs/2102.08916v1.
   Original paper copyright (c) 2021 Yuri Trakhinin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HyperbolicDispersion
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2102_08916.Defs
public import Papers.arxiv_2102_08916.LinearizedSystem
public import Papers.arxiv_2102_08916.StabilityAlgebra

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dispersion Factorization, Boundary Nullvector, and Lopatinski Determinant

Dispersion matrix factorization `(37)` and `(38)`, uniqueness, simplicity, and
non-degeneracy of the unstable root `λ⁺` (for `η > 0` and `η = 0`), explicit boundary nullvector
`Ũ₀` solving `(34)`, image `𝒜₁ Ũ₀`, exact Lopatinski determinant formula `(39)`/`(43)`
establishing equivalence with `eq86Poly`, and the Appendix A 1-shock bounded-mode bridge,
verified under standard Lean axioms.

## Main declarations

* `dispMat`, `dispMat_eq_dispersionMatrix`, `dispSigma1`, `dispSigma2`, `dispQ`,
  `dispPolyFactor3`, `dispPolyFactor3_eq_eq83Poly`, `dispMat_det_eq`, `dispMat_minor16_det_eq`.
* `lamPlus_unique_dispMat`, `lamPlus_isSimple_dispersionPoly`, `lamPlus_nondeg`,
  `lamPlusZero_nondeg`.
* `uTilde0`, `uTilde0Printed`, `a1UTilde0`, `a1UTilde0Printed`, `linBMat_mulVec_uTilde0`,
  `uTilde0_ne_zero`, `linBMat_mulVec_eq_zero_iff`, `linA₁C_mulVec_uTilde0`.
* `eq84Poly`, `lopatinskiMat`, `lopatinskiMat_det_eq`, `eq84Poly_eq_of_eq83Poly`,
  `lopatinskiMat_det_ne_zero_iff_eq86Poly`.
* `exists_leftNullvec_dispMat`, `lopatinskiMat_det_ne_zero_iff_noBoundedMode`,
  `lopatinskiMat_det_ne_zero_of_eta_pos`, `noBoundedMode_of_eta_pos`.

## Formalization Notes

- In `main.tex` (`arXiv:2102.08916v1`, §3, lines 432–434), the sixth component (`0`-based `Fin 7`
  index `5`, for `F₁₂`) of `Ũ₀` omits `-\mathcal{F}_{12} s`; `uTilde0` includes
  `-(ℱ 0 1 : ℂ) * s` while `uTilde0Printed` records the printed formula.
- In `main.tex` (`arXiv:2102.08916v1`, §3, line 438), the third component (`0`-based `Fin 7`
  index `2`, for `v₂`) of `\mathcal{A}_1 \widetilde{U}_0` prints `M - M_1^2` instead of
  `M^2 - M_1^2`; `a1UTilde0` uses `M ^ 2 - m1Sq ℱ` while `a1UTilde0Printed` records the printed
  formula. See `README.md#formalization-notes`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §3 and Appendix A).
-/

public section

namespace Papers.arxiv_2102_08916

open Matrix

/-! ### 1. Dispersion Matrix and Factorization `(37)`, `(38)` -/

/-- Dispersion matrix `s 𝒜₀ + λ 𝒜₁ + i w 𝒜₂` of the linearized elastodynamics system. -/
def dispMat (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    Matrix (Fin 7) (Fin 7) ℂ :=
  s • linA₀C M + lam • linA₁C M ℱ + (Complex.I * (w : ℂ)) • linA₂C ℱ

theorem dispMat_def (M ℱ s lam w) :
    dispMat M ℱ s lam w = s • linA₀C M + lam • linA₁C M ℱ + (Complex.I * (w : ℂ)) • linA₂C ℱ :=
  by rfl

@[simp] theorem dispMat_apply (M ℱ s lam w i j) : dispMat M ℱ s lam w i j =
    s * linA₀C M i j + lam * linA₁C M ℱ i j + Complex.I * (w : ℂ) * linA₂C ℱ i j := by
  simp [dispMat_def, mul_assoc]

/-- Complex transpose symmetry of `dispMat`. -/
theorem dispMat_isSymm (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    (dispMat M ℱ s lam w).IsSymm := by
  rw [dispMat_def]
  exact (((linA₀C_isSymm M).smul _).add ((linA₁C_isSymm M ℱ).smul _)).add
    ((linA₂C_isSymm ℱ).smul _)

/-- Identification of `dispMat` at `s = η + i ξ` with `SymmetricHyperbolic.dispersionMatrix`. -/
theorem dispMat_eq_dispersionMatrix (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (η ξ : ℝ) (lam : ℂ) (w : ℝ) :
    dispMat M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) lam w =
      SymmetricHyperbolic.dispersionMatrix (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η lam :=
  (dispersionMatrix_linSystem_eq M ℱ η ξ w lam).symm

/-- First elastic shear symbol `σ₁ = ℱ₁₁ λ + i w ℱ₂₁`. -/
def dispSigma1 (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) (w : ℝ) : ℂ :=
  (ℱ 0 0 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 0 : ℂ)

theorem dispSigma1_def : dispSigma1 = fun ℱ (lam : ℂ) (w : ℝ) ↦
    (ℱ 0 0 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 0 : ℂ) := by rfl

@[simp] theorem dispSigma1_apply (ℱ lam w) : dispSigma1 ℱ lam w =
    (ℱ 0 0 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 0 : ℂ) := by rfl

/-- Second elastic shear symbol `σ₂ = ℱ₁₂ λ + i w ℱ₂₂`. -/
def dispSigma2 (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) (w : ℝ) : ℂ :=
  (ℱ 0 1 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 1 : ℂ)

theorem dispSigma2_def : dispSigma2 = fun ℱ (lam : ℂ) (w : ℝ) ↦
    (ℱ 0 1 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 1 : ℂ) := by rfl

@[simp] theorem dispSigma2_apply (ℱ lam w) : dispSigma2 ℱ lam w =
    (ℱ 0 1 : ℂ) * lam + Complex.I * (w : ℂ) * (ℱ 1 1 : ℂ) := by rfl

/-- Quadratic shear factor `Q = M² (s + λ)² - σ₁² - σ₂²` in `(37)`. -/
def dispQ (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (s + lam) ^ 2 - dispSigma1 ℱ lam w ^ 2 - dispSigma2 ℱ lam w ^ 2

theorem dispQ_def : dispQ = fun (M : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦
    (M : ℂ) ^ 2 * (s + lam) ^ 2 - dispSigma1 ℱ lam w ^ 2 - dispSigma2 ℱ lam w ^ 2 := by rfl

@[simp] theorem dispQ_apply (M ℱ s lam w) : dispQ M ℱ s lam w =
    (M : ℂ) ^ 2 * (s + lam) ^ 2 - dispSigma1 ℱ lam w ^ 2 - dispSigma2 ℱ lam w ^ 2 := by rfl

/-- Third dispersion factor `M² (s + λ)² - σ₁² - σ₂² - λ² + w²` in `(37)` and `(38)`. -/
def dispPolyFactor3 (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  dispQ M ℱ s lam w - lam ^ 2 + (w : ℂ) ^ 2

theorem dispPolyFactor3_def : dispPolyFactor3 = fun (M : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦
    dispQ M ℱ s lam w - lam ^ 2 + (w : ℂ) ^ 2 := by rfl

@[simp] theorem dispPolyFactor3_apply (M ℱ s lam w) : dispPolyFactor3 M ℱ s lam w =
    dispQ M ℱ s lam w - lam ^ 2 + (w : ℂ) ^ 2 := by rfl

/-- Algebraic identification of `dispPolyFactor3` with `eq83Poly`. -/
theorem dispPolyFactor3_eq_eq83Poly (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    dispPolyFactor3 M ℱ s lam w = eq83Poly M ℱ s lam w := by
  simp only [dispPolyFactor3_apply, dispQ_apply, dispSigma1_apply, dispSigma2_apply,
    eq83Poly_apply, mStarSq_apply, m1Sq_apply, k2Param_apply, m2Sq_apply, ell0_apply]
  push_cast
  linear_combination -((ℱ 1 0 : ℂ) ^ 2 + (ℱ 1 1 : ℂ) ^ 2) * (w : ℂ) ^ 2 * Complex.I_sq

private lemma sum_fin7C (f : Fin 7 → ℂ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma sum_fin6C (f : Fin 6 → ℂ) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]; ring

private lemma dispMat_eq_of (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    dispMat M ℱ s lam w = Matrix.of
      ![ ![s + lam, lam, Complex.I * (w : ℂ), 0, 0, 0, 0],
         ![lam, (s + lam) * (M : ℂ) ^ 2, 0, -dispSigma1 ℱ lam w, 0, -dispSigma2 ℱ lam w, 0],
         ![Complex.I * (w : ℂ), 0, (s + lam) * (M : ℂ) ^ 2, 0,
           -dispSigma1 ℱ lam w, 0, -dispSigma2 ℱ lam w],
         ![0, -dispSigma1 ℱ lam w, 0, s + lam, 0, 0, 0],
         ![0, 0, -dispSigma1 ℱ lam w, 0, s + lam, 0, 0],
         ![0, -dispSigma2 ℱ lam w, 0, 0, 0, s + lam, 0],
         ![0, 0, -dispSigma2 ℱ lam w, 0, 0, 0, s + lam] ] := by
  simp_rw [dispSigma1_apply, dispSigma2_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dispMat_apply] <;> ring

private lemma dispMat_minor16_eq_of (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (s lam : ℂ) (w : ℝ) :
    (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ = Matrix.of
      ![ ![(s + lam) * (M : ℂ) ^ 2, 0, -dispSigma1 ℱ lam w, 0, -dispSigma2 ℱ lam w, 0],
         ![0, (s + lam) * (M : ℂ) ^ 2, 0, -dispSigma1 ℱ lam w, 0, -dispSigma2 ℱ lam w],
         ![-dispSigma1 ℱ lam w, 0, s + lam, 0, 0, 0],
         ![0, -dispSigma1 ℱ lam w, 0, s + lam, 0, 0],
         ![-dispSigma2 ℱ lam w, 0, 0, 0, s + lam, 0],
         ![0, -dispSigma2 ℱ lam w, 0, 0, 0, s + lam] ] := by
  simp_rw [dispSigma1_apply, dispSigma2_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dispMat_apply] <;> ring

private lemma dispMat_mulVec_zero_sum {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    {s lam : ℂ} {w : ℝ} (hsum : s + lam = 0) :
    ∃ v : Fin 7 → ℂ, v ≠ 0 ∧ dispMat M ℱ s lam w *ᵥ v = 0 ∧
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 := by
  by_cases h : dispSigma1 ℱ lam w = 0 ∧ dispSigma2 ℱ lam w = 0
  · refine ⟨![0, 0, 0, 0, 1, 0, 0], ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · intro h0; exact one_ne_zero (α := ℂ) (by simpa using congrFun h0 (4 : Fin 7))
    · ext i
      rw [dispMat_eq_of, hsum, h.1, h.2]
      fin_cases i <;> simp [mulVec, dotProduct, sum_fin7C]
  · have hne : dispSigma1 ℱ lam w ≠ 0 ∨ dispSigma2 ℱ lam w ≠ 0 := not_and_or.mp h
    refine ⟨![0, 0, 0, 0, dispSigma2 ℱ lam w, 0, -dispSigma1 ℱ lam w], ?_, ?_,
        rfl, rfl, rfl, rfl, rfl⟩
    · intro h0
      exact hne.elim
        (fun h1 ↦ h1 (neg_eq_zero.mp (by simpa using congrFun h0 (6 : Fin 7))))
        (fun h2 ↦ h2 (by simpa using congrFun h0 (4 : Fin 7)))
    · ext i
      rw [dispMat_eq_of, hsum]
      fin_cases i <;> simp [mulVec, dotProduct, sum_fin7C]
      ring

private lemma det_lopatinski_dispMat_of_zero46 (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (s lam : ℂ) (w : ℝ) (r₀ : Fin 7 → ℂ) (hr4 : r₀ 4 = 0) (hr6 : r₀ 6 = 0) :
    (SymmetricHyperbolic.lopatinskiMatrix (dispMat M ℱ s lam w) r₀).det =
      (s + lam) ^ 2 * dispQ M ℱ s lam w *
        (r₀ 0 * dispQ M ℱ s lam w -
          lam * ((s + lam) * r₀ 1 + r₀ 3 * dispSigma1 ℱ lam w + r₀ 5 * dispSigma2 ℱ lam w) -
          Complex.I * (w : ℂ) * (s + lam) * r₀ 2) := by
  set Ω := s + lam
  set σ₁ := dispSigma1 ℱ lam w
  set σ₂ := dispSigma2 ℱ lam w
  set Q := dispQ M ℱ s lam w
  let L : Matrix (Fin 7) (Fin 7) ℂ := SymmetricHyperbolic.lopatinskiMatrix (dispMat M ℱ s lam w) r₀
  change L.det = _
  by_cases hΩ : Ω = 0
  · rw [hΩ, zero_pow two_ne_zero, zero_mul, zero_mul]
    obtain ⟨v, hv_ne, hv_disp, hv0, hv1, hv2, hv3, hv5⟩ :=
      dispMat_mulVec_zero_sum (M := M) (ℱ := ℱ) (w := w) hΩ
    refine exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    ext i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [L, mulVec, dotProduct, sum_fin7C, hv0, hv1, hv2, hv3, hr4, hv5, hr6]
    · have hi := congrFun hv_disp i
      simpa [L, SymmetricHyperbolic.lopatinskiMatrix_def, hi0, mulVec, dotProduct] using hi
  · let R : Matrix (Fin 7) (Fin 7) ℂ :=
      Matrix.of fun i j ↦ if i = j then 1 else match i.val, j.val with
        | 0, 3 => -(r₀ 3 / Ω) | 0, 5 => -(r₀ 5 / Ω)
        | 1, 3 => σ₁ / Ω | 1, 5 => σ₂ / Ω
        | 2, 4 => σ₁ / Ω | 2, 6 => σ₂ / Ω
        | _, _ => 0
    have hR_up : R.IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
    have hR_det : R.det = 1 := by
      rw [det_of_isUpperTriangular hR_up]
      exact Finset.prod_eq_one fun i _ ↦ by simp [R]
    let S : Matrix (Fin 3) (Fin 3) ℂ :=
      ![ ![r₀ 0, r₀ 1 + (r₀ 3 * σ₁ + r₀ 5 * σ₂) / Ω, r₀ 2],
         ![lam, Q / Ω, 0],
         ![Complex.I * (w : ℂ), 0, Q / Ω] ]
    let C : Matrix (Fin 4) (Fin 3) ℂ :=
      ![ ![0, -σ₁, 0], ![0, 0, -σ₁], ![0, -σ₂, 0], ![0, 0, -σ₂] ]
    have hR0 : ∀ j : Fin 7, (R * L) 0 j = L 0 j - (r₀ 3 / Ω) * L 3 j - (r₀ 5 / Ω) * L 5 j :=
      fun j ↦ by simp [R, Matrix.mul_apply, sum_fin7C]; ring
    have hR1 : ∀ j : Fin 7, (R * L) 1 j = L 1 j + (σ₁ / Ω) * L 3 j + (σ₂ / Ω) * L 5 j :=
      fun j ↦ by simp [R, Matrix.mul_apply, sum_fin7C]
    have hR2 : ∀ j : Fin 7, (R * L) 2 j = L 2 j + (σ₁ / Ω) * L 4 j + (σ₂ / Ω) * L 6 j :=
      fun j ↦ by simp [R, Matrix.mul_apply, sum_fin7C]
    have hRtail : ∀ (i : Fin 4) (j : Fin 7), (R * L) (i.natAdd 3) j = L (i.natAdd 3) j :=
      fun i j ↦ by fin_cases i <;> simp [R, Matrix.mul_apply]
    have hL0 : ∀ j : Fin 7, L 0 j = r₀ j :=
      SymmetricHyperbolic.lopatinskiMatrix_apply_zero _ _
    have hL_succ : ∀ (i : Fin 6) (j : Fin 7), L i.succ j = dispMat M ℱ s lam w i.succ j :=
      SymmetricHyperbolic.lopatinskiMatrix_apply_succ _ _
    have hL1 : ∀ j : Fin 7, L 1 j = ![lam, Ω * (M : ℂ) ^ 2, 0, -σ₁, 0, -σ₂, 0] j := fun j ↦ by
      rw [show L 1 j = dispMat M ℱ s lam w 1 j from hL_succ 0 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hL2 : ∀ j : Fin 7,
        L 2 j = ![Complex.I * (w : ℂ), 0, Ω * (M : ℂ) ^ 2, 0, -σ₁, 0, -σ₂] j := fun j ↦ by
      rw [show L 2 j = dispMat M ℱ s lam w 2 j from hL_succ 1 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hL3 : ∀ j : Fin 7, L 3 j = ![0, -σ₁, 0, Ω, 0, 0, 0] j := fun j ↦ by
      rw [show L 3 j = dispMat M ℱ s lam w 3 j from hL_succ 2 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hL4 : ∀ j : Fin 7, L 4 j = ![0, 0, -σ₁, 0, Ω, 0, 0] j := fun j ↦ by
      rw [show L 4 j = dispMat M ℱ s lam w 4 j from hL_succ 3 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hL5 : ∀ j : Fin 7, L 5 j = ![0, -σ₂, 0, 0, 0, Ω, 0] j := fun j ↦ by
      rw [show L 5 j = dispMat M ℱ s lam w 5 j from hL_succ 4 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hL6 : ∀ j : Fin 7, L 6 j = ![0, 0, -σ₂, 0, 0, 0, Ω] j := fun j ↦ by
      rw [show L 6 j = dispMat M ℱ s lam w 6 j from hL_succ 5 j, dispMat_eq_of]
      fin_cases j <;> rfl
    have hRL0 : ∀ j : Fin 7,
        (R * L) 0 j = ![r₀ 0, r₀ 1 + (r₀ 3 * σ₁ + r₀ 5 * σ₂) / Ω, r₀ 2, 0, 0, 0, 0] j :=
      fun j ↦ by
        rw [hR0, hL0, hL3, hL5]
        fin_cases j <;> dsimp <;> first
          | (rw [hr4]; ring)
          | (rw [hr6]; ring)
          | (field_simp [hΩ]; ring)
    have hRL1 : ∀ j : Fin 7, (R * L) 1 j = ![lam, Q / Ω, 0, 0, 0, 0, 0] j := fun j ↦ by
      rw [hR1, hL1, hL3, hL5]
      revert j
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.isValue, cons_val_zero,
        cons_val_succ, and_true]
      refine ⟨by ring, ?_, by ring, by field_simp [hΩ]; ring, by ring,
        by field_simp [hΩ]; ring, by ring⟩
      field_simp [hΩ]
      dsimp only [Q, Ω, σ₁, σ₂]
      rw [dispQ_apply]
      ring
    have hRL2 : ∀ j : Fin 7, (R * L) 2 j = ![Complex.I * (w : ℂ), 0, Q / Ω, 0, 0, 0, 0] j :=
      fun j ↦ by
        rw [hR2, hL2, hL4, hL6]
        revert j
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.isValue, cons_val_zero,
          cons_val_succ, and_true]
        refine ⟨by ring, by ring, ?_, by ring, by field_simp [hΩ]; ring, by ring,
          by field_simp [hΩ]; ring⟩
        field_simp [hΩ]
        dsimp only [Q, Ω, σ₁, σ₂]
        rw [dispQ_apply]
        ring
    have h23 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
    have h24 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
    have h34 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    have hc0 : Fin.castAdd 4 (0 : Fin 3) = 0 := rfl
    have hc1 : Fin.castAdd 4 (1 : Fin 3) = 1 := rfl
    have hc2 : Fin.castAdd 4 (2 : Fin 3) = 2 := rfl
    have hn0 : Fin.natAdd 3 (0 : Fin 4) = 3 := rfl
    have hn1 : Fin.natAdd 3 (1 : Fin 4) = 4 := rfl
    have hn2 : Fin.natAdd 3 (2 : Fin 4) = 5 := rfl
    have hn3 : Fin.natAdd 3 (3 : Fin 4) = 6 := rfl
    have hRL : (R * L).submatrix (finSumFinEquiv (m := 3) (n := 4))
        (finSumFinEquiv (m := 3) (n := 4)) =
        fromBlocks S 0 C (Ω • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      ext a b
      rw [submatrix_apply]
      rcases a with i | i <;> rcases b with j | j <;> revert i j
      · simp only [finSumFinEquiv_apply_left, Fin.forall_fin_succ, Fin.forall_fin_zero,
          Fin.succ_zero_eq_one, h23, hc0, hc1, hc2, hRL0, hRL1, hRL2, and_true]
        exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.forall_fin_succ,
          Fin.forall_fin_zero, Fin.succ_zero_eq_one, h23, h24, h34, hc0, hc1, hc2, hn0, hn1, hn2,
          hn3, hRL0, hRL1, hRL2, and_true]
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.forall_fin_succ,
          Fin.forall_fin_zero, Fin.succ_zero_eq_one, h23, h24, h34, hc0, hc1, hc2, hn0, hn1, hn2,
          hn3, hRtail, hL3, hL4, hL5, hL6, and_true]
        exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      · simp only [finSumFinEquiv_apply_right, Fin.forall_fin_succ, Fin.forall_fin_zero,
          Fin.succ_zero_eq_one, h23, h24, h34, hn0, hn1, hn2, hn3, hRtail, hL3, hL4, hL5, hL6,
          fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, and_true]
        simp
    have hS_det : S.det = (Q / Ω ^ 2) * (r₀ 0 * Q -
        lam * (Ω * r₀ 1 + r₀ 3 * σ₁ + r₀ 5 * σ₂) - Complex.I * (w : ℂ) * Ω * r₀ 2) := by
      rw [det_fin_three]
      simp [S]
      field_simp [hΩ]; ring
    have hdet_eq : L.det = (R * L).det := by rw [det_mul, hR_det, one_mul]
    rw [hdet_eq, ← det_reindex_self (finSumFinEquiv (m := 3) (n := 4)).symm (R * L),
      reindex_apply, Equiv.symm_symm, hRL, det_fromBlocks_zero₁₂, det_smul, Fintype.card_fin,
      det_one, mul_one, hS_det]
    field_simp [hΩ]

/-- Dispersion determinant factorization `(37)`:
`det (s 𝒜₀ + λ 𝒜₁ + i w 𝒜₂) = (s + λ)³ Q (Q - λ² + w²)`. -/
theorem dispMat_det_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    (dispMat M ℱ s lam w).det =
      (s + lam) ^ 3 * dispQ M ℱ s lam w * dispPolyFactor3 M ℱ s lam w := by
  have hL : dispMat M ℱ s lam w =
      SymmetricHyperbolic.lopatinskiMatrix (dispMat M ℱ s lam w) (dispMat M ℱ s lam w 0) := by
    ext i j; by_cases hi : i = 0 <;> simp [hi, SymmetricHyperbolic.lopatinskiMatrix_def]
  have hr : dispMat M ℱ s lam w 0 0 = s + lam ∧ dispMat M ℱ s lam w 0 1 = lam ∧
      dispMat M ℱ s lam w 0 2 = Complex.I * (w : ℂ) ∧ dispMat M ℱ s lam w 0 3 = 0 ∧
      dispMat M ℱ s lam w 0 4 = 0 ∧ dispMat M ℱ s lam w 0 5 = 0 ∧
      dispMat M ℱ s lam w 0 6 = 0 := by
    simp [dispMat_apply]
  rw [hL, det_lopatinski_dispMat_of_zero46 M ℱ s lam w _ hr.2.2.2.2.1 hr.2.2.2.2.2.2,
    hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1, dispPolyFactor3_apply]
  linear_combination -(s + lam) ^ 3 * dispQ M ℱ s lam w * (w : ℂ) ^ 2 * Complex.I_sq

/-- Cofactor minor `(1..6) × (1..6)` determinant `(s + λ)² Q²`. -/
theorem dispMat_minor16_det_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    ((dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ).det =
      (s + lam) ^ 2 * dispQ M ℱ s lam w ^ 2 := by
  set Ω := s + lam
  set σ₁ := dispSigma1 ℱ lam w
  set σ₂ := dispSigma2 ℱ lam w
  set Q := dispQ M ℱ s lam w
  set D6 := (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ
  by_cases hΩ : Ω = 0
  · have hΩ' : s + lam = 0 := hΩ
    rw [hΩ, zero_pow two_ne_zero, zero_mul]
    let v : Fin 6 → ℂ := if σ₁ = 0 ∧ σ₂ = 0 then ![0, 0, 1, 0, 0, 0]
      else ![0, 0, σ₂, 0, -σ₁, 0]
    refine exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩
    · dsimp only [v]; split_ifs with h
      · exact fun h0 ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h0 (2 : Fin 6))
      · exact (not_and_or.mp h).elim
          (fun h1 h0 ↦ h1 (neg_eq_zero.mp (by simpa using congrFun h0 (4 : Fin 6))))
          (fun h2 h0 ↦ h2 (by simpa using congrFun h0 (2 : Fin 6)))
    · dsimp only [v]; split_ifs with h
      · ext i
        rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
          dispMat_minor16_eq_of, hΩ', show dispSigma1 ℱ lam w = 0 from h.1,
          show dispSigma2 ℱ lam w = 0 from h.2]
        fin_cases i <;> simp [mulVec, dotProduct, sum_fin6C]
      · ext i
        rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
          dispMat_minor16_eq_of, hΩ']
        fin_cases i <;> simp [mulVec, dotProduct, sum_fin6C, σ₁, σ₂]
        ring
  · let R : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun i j ↦ if i = j then 1 else match i.val, j.val with
        | 0, 2 => σ₁ / Ω | 0, 4 => σ₂ / Ω
        | 1, 3 => σ₁ / Ω | 1, 5 => σ₂ / Ω
        | _, _ => 0
    have hR_up : R.IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
    have hR_det : R.det = 1 := by
      rw [det_of_isUpperTriangular hR_up]
      exact Finset.prod_eq_one fun i _ ↦ by simp [R]
    have hR0 : ∀ j : Fin 6, (R * D6) 0 j = D6 0 j + (σ₁ / Ω) * D6 2 j + (σ₂ / Ω) * D6 4 j :=
      fun j ↦ by simp [R, Matrix.mul_apply, sum_fin6C]
    have hR1 : ∀ j : Fin 6, (R * D6) 1 j = D6 1 j + (σ₁ / Ω) * D6 3 j + (σ₂ / Ω) * D6 5 j :=
      fun j ↦ by simp [R, Matrix.mul_apply, sum_fin6C]
    have hRtail : ∀ (i : Fin 6), 2 ≤ i.val → ∀ j : Fin 6, (R * D6) i j = D6 i j := by
      intro i hi j
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      all_goals simp [R, Matrix.mul_apply]
    have hD6_0 : ∀ j : Fin 6, D6 0 j = ![Ω * (M : ℂ) ^ 2, 0, -σ₁, 0, -σ₂, 0] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hD6_1 : ∀ j : Fin 6, D6 1 j = ![0, Ω * (M : ℂ) ^ 2, 0, -σ₁, 0, -σ₂] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hD6_2 : ∀ j : Fin 6, D6 2 j = ![-σ₁, 0, Ω, 0, 0, 0] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hD6_3 : ∀ j : Fin 6, D6 3 j = ![0, -σ₁, 0, Ω, 0, 0] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hD6_4 : ∀ j : Fin 6, D6 4 j = ![-σ₂, 0, 0, 0, Ω, 0] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hD6_5 : ∀ j : Fin 6, D6 5 j = ![0, -σ₂, 0, 0, 0, Ω] j := fun j ↦ by
      rw [show D6 = (dispMat M ℱ s lam w).submatrix Fin.succ Fin.succ from rfl,
        dispMat_minor16_eq_of]
      fin_cases j <;> rfl
    have hRD6_0 : ∀ j : Fin 6, (R * D6) 0 j = ![Q / Ω, 0, 0, 0, 0, 0] j := fun j ↦ by
      rw [hR0, hD6_0, hD6_2, hD6_4]
      revert j
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.isValue, cons_val_zero,
        cons_val_succ, and_true]
      refine ⟨?_, by ring, by field_simp [hΩ]; ring, by ring,
        by field_simp [hΩ]; ring, by ring⟩
      field_simp [hΩ]
      dsimp only [Q, Ω, σ₁, σ₂]
      rw [dispQ_apply]
      ring
    have hRD6_1 : ∀ j : Fin 6, (R * D6) 1 j = ![0, Q / Ω, 0, 0, 0, 0] j := fun j ↦ by
      rw [hR1, hD6_1, hD6_3, hD6_5]
      revert j
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.isValue, cons_val_zero,
        cons_val_succ, and_true]
      refine ⟨by ring, ?_, by ring, by field_simp [hΩ]; ring, by ring,
        by field_simp [hΩ]; ring⟩
      field_simp [hΩ]
      dsimp only [Q, Ω, σ₁, σ₂]
      rw [dispQ_apply]
      ring
    have hRL_low : (R * D6).IsLowerTriangular := by
      intro i j hij
      fin_cases i
      · change (R * D6) 0 _ = 0
        rw [hRD6_0]; fin_cases j <;> first | exact absurd hij (by decide) | rfl
      · change (R * D6) 1 _ = 0
        rw [hRD6_1]; fin_cases j <;> first | exact absurd hij (by decide) | rfl
      · change (R * D6) 2 _ = 0
        rw [hRtail 2 (by decide), hD6_2]
        fin_cases j <;> first | exact absurd hij (by decide) | rfl
      · change (R * D6) 3 _ = 0
        rw [hRtail 3 (by decide), hD6_3]
        fin_cases j <;> first | exact absurd hij (by decide) | rfl
      · change (R * D6) 4 _ = 0
        rw [hRtail 4 (by decide), hD6_4]
        fin_cases j <;> first | exact absurd hij (by decide) | rfl
      · change (R * D6) 5 _ = 0
        rw [hRtail 5 (by decide), hD6_5]
        fin_cases j <;> exact absurd hij (by decide)
    have hdiag : ∀ i : Fin 6, (R * D6) i i = if i.val < 2 then Q / Ω else Ω := fun i ↦ by
      fin_cases i
      · change (R * D6) 0 0 = _; rw [hRD6_0]; rfl
      · change (R * D6) 1 1 = _; rw [hRD6_1]; rfl
      · change (R * D6) 2 2 = _; rw [hRtail 2 (by decide), hD6_2]; rfl
      · change (R * D6) 3 3 = _; rw [hRtail 3 (by decide), hD6_3]; rfl
      · change (R * D6) 4 4 = _; rw [hRtail 4 (by decide), hD6_4]; rfl
      · change (R * D6) 5 5 = _; rw [hRtail 5 (by decide), hD6_5]; rfl
    rw [show D6.det = (R * D6).det by rw [det_mul, hR_det, one_mul],
      det_of_isLowerTriangular (R * D6) hRL_low, Finset.prod_congr rfl fun i _ ↦ hdiag i,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.reduceLT,
      ↓reduceIte, Nat.lt_irrefl, Fin.isValue]
    field_simp [hΩ]

/-! ### 2. Simplicity and Non-Degeneracy of `lamPlus` (`η > 0`) and `lamPlusZero` (`η = 0`) -/

/-- Under Lax bounds `M₁ < M < M_*` and `η > 0`, `lamPlus` is the unique open-RHP root of
`det (dispMat M ℱ (η + i ξ) λ w) = 0`. -/
theorem lamPlus_unique_dispMat {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    (∃! lam : ℂ, 0 < lam.re ∧
        (dispMat M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) lam w).det = 0) ∧
      (0 < (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w).re ∧
        (dispMat M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ))
          (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w) w).det = 0) := by
  have hm := m_pos hMach.1
  have hβ := betaSq_pos hm.le hMach.2
  have hU := SymmetricHyperbolic.existsUnique_hersh_unstable_root
    (linA₀C_posDef hm.ne') (linA₁C_isOneShockSignature hMach.1 hMach.2)
    (linDispB_isHermitian M ℱ ξ w) hη
  simp_rw [← dispMat_eq_dispersionMatrix] at hU
  refine ⟨hU, lamPlus_re_pos_of_re_pos hMach (by simp [hη]) w, ?_⟩
  rw [dispMat_det_eq, dispPolyFactor3_eq_eq83Poly,
    (eq83Poly_iff_lamPlus_or_lamMinus hβ.ne' _ _ _).mpr (Or.inl rfl), mul_zero]

/-- `lamPlus` is a simple root of `SymmetricHyperbolic.dispersionPoly`. -/
theorem lamPlus_isSimple_dispersionPoly {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    (Polynomial.derivative (SymmetricHyperbolic.dispersionPoly
      (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η)).eval
      (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w) ≠ 0 := by
  set s := (η : ℂ) + Complex.I * (ξ : ℂ)
  set lam := lamPlus M ℱ s w
  set P := SymmetricHyperbolic.dispersionPoly (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η
  have hA₀ := linA₀C_posDef (m_pos hMach.1).ne'
  have hA₁ := linA₁C_isOneShockSignature hMach.1 hMach.2
  have hB := linDispB_isHermitian M ℱ ξ w
  obtain ⟨_, hre, hdet⟩ := lamPlus_unique_dispMat hMach hη ξ w
  rw [dispMat_eq_dispersionMatrix] at hdet
  have hmem : lam ∈ P.roots :=
    (SymmetricHyperbolic.dispersionMatrix_det_eq_zero_iff_mem_roots
      (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) hA₁.isUnit_det η lam).mp hdet
  have hcount : P.roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 :=
    SymmetricHyperbolic.hersh_unstable_root_count hA₀ hA₁ hB hη
  have hP0 : P ≠ 0 := (SymmetricHyperbolic.dispersionPoly_monic _ _ _ η).ne_zero
  obtain ⟨q, hPq⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hmem)
  intro hderiv
  have hq0 : q.eval lam = 0 := by
    have hd := congrArg (Polynomial.eval lam) (congrArg Polynomial.derivative hPq)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
      add_zero] at hd
    exact hd.symm.trans hderiv
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  have hP_fac : P = (Polynomial.X - Polynomial.C lam) * ((Polynomial.X - Polynomial.C lam) * q') :=
    by rw [hPq, hq']
  have hq'_ne : q' ≠ 0 := fun h ↦ hP0 (by rw [hP_fac, h, mul_zero, mul_zero])
  have hX_ne : Polynomial.X - Polynomial.C lam ≠ 0 := Polynomial.X_sub_C_ne_zero lam
  have hroots : P.roots = lam ::ₘ (lam ::ₘ q'.roots) := by
    rw [hP_fac, Polynomial.roots_mul (mul_ne_zero hX_ne (mul_ne_zero hX_ne hq'_ne)),
      Polynomial.roots_mul (mul_ne_zero hX_ne hq'_ne), Polynomial.roots_X_sub_C]
    simp
  have hc := congrArg (Multiset.countP (fun z : ℂ ↦ 0 < z.re)) hroots
  have hre' : 0 < lam.re := hre
  rw [hcount] at hc
  simp only [Multiset.countP_cons, hre', ↓reduceIte] at hc
  omega

private lemma real_root_sq_ne_w_sq {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {η ξ r w : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hrw : r ^ 2 = w ^ 2)
    (h83 : eq83Poly M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) (r : ℂ) w = 0) : False := by
  have hm := m_pos hMach.1
  have hm1 := m1Sq_lt_mSq hMach.1
  have hell := ell0_sq_le_m1Sq_mul_m2Sq ℱ
  have hre : M ^ 2 * ((η + r) ^ 2 - ξ ^ 2) - mStarSq ℱ * r ^ 2 + k2Param ℱ * w ^ 2 = 0 := by
    have h0 := congrArg Complex.re h83
    simp only [Complex.zero_re] at h0
    rw [← h0]; simp [eq83Poly_apply, sq]
  have him : 2 * M ^ 2 * (η + r) * ξ - 2 * ell0 ℱ * r * w = 0 := by
    have h0 := congrArg Complex.im h83
    simp only [Complex.zero_im] at h0
    rw [← h0]; simp [eq83Poly_apply, sq]; ring
  have hξ : M ^ 2 * (η + r) * ξ = ell0 ℱ * r * w := by linarith
  have hξsq : M ^ 4 * (η + r) ^ 2 * ξ ^ 2 = ell0 ℱ ^ 2 * r ^ 2 * w ^ 2 := by
    linear_combination (M ^ 2 * (η + r) * ξ + ell0 ℱ * r * w) * hξ
  have hdiff : mStarSq ℱ * r ^ 2 - k2Param ℱ * w ^ 2 = (m1Sq ℱ - m2Sq ℱ) * r ^ 2 := by
    rw [mStarSq_apply, k2Param_apply, hrw]; ring
  have hid : (M ^ 2 * (η + r) ^ 2 - m1Sq ℱ * r ^ 2) *
      (M ^ 2 * (η + r) ^ 2 + m2Sq ℱ * r ^ 2) +
      (m1Sq ℱ * m2Sq ℱ - ell0 ℱ ^ 2) * r ^ 4 = 0 := by
    linear_combination M ^ 2 * (η + r) ^ 2 * hre + hξsq +
      M ^ 2 * (η + r) ^ 2 * hdiff - ell0 ℱ ^ 2 * r ^ 2 * hrw
  have hr_sq : r ^ 2 ≤ (η + r) ^ 2 := by nlinarith
  have h1 : 0 < M ^ 2 * (η + r) ^ 2 - m1Sq ℱ * r ^ 2 := by
    nlinarith [m1Sq_nonneg ℱ, sq_pos_of_pos hr]
  have h2 : 0 < M ^ 2 * (η + r) ^ 2 + m2Sq ℱ * r ^ 2 := by
    nlinarith [m2Sq_nonneg ℱ, sq_pos_of_pos hm, sq_pos_of_pos hr]
  have h3 : 0 ≤ (m1Sq ℱ * m2Sq ℱ - ell0 ℱ ^ 2) * r ^ 4 := by nlinarith [pow_pos hr 4]
  nlinarith [mul_pos h1 h2]

/-- Non-degeneracy of `lamPlus` for `η > 0`: `s + λ⁺ ≠ 0`, `Q ≠ 0`, and `w² - (λ⁺)² ≠ 0`. -/
theorem lamPlus_nondeg {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    ((η : ℂ) + Complex.I * (ξ : ℂ)) + lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w ≠ 0 ∧
      dispQ M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ))
        (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w) w ≠ 0 ∧
      (w : ℂ) ^ 2 - lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w ^ 2 ≠ 0 := by
  set s := (η : ℂ) + Complex.I * (ξ : ℂ)
  set lam := lamPlus M ℱ s w
  have hm := m_pos hMach.1
  have hβ := betaSq_pos hm.le hMach.2
  have hre : 0 < lam.re := lamPlus_re_pos_of_re_pos hMach (by simp [s, hη]) w
  have h83 : eq83Poly M ℱ s lam w = 0 :=
    (eq83Poly_iff_lamPlus_or_lamMinus hβ.ne' s lam w).mpr (Or.inl rfl)
  have hQ_eq : dispQ M ℱ s lam w = -((w : ℂ) ^ 2 - lam ^ 2) := by
    rw [← dispPolyFactor3_eq_eq83Poly, dispPolyFactor3_apply] at h83
    linear_combination h83
  have hQ_ne : dispQ M ℱ s lam w ≠ 0 := by
    intro hQ0
    have hlamsq : lam ^ 2 = (w : ℂ) ^ 2 := by linear_combination hQ0 - hQ_eq
    have him0 : lam.im = 0 := by
      have him := congrArg Complex.im hlamsq
      rw [sq, Complex.mul_im, show ((w : ℂ) ^ 2).im = 0 by
        exact_mod_cast Complex.ofReal_im (w ^ 2)] at him
      exact (mul_eq_zero.mp (by linarith : (2 * lam.re) * lam.im = 0)).resolve_left (by positivity)
    have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl him0
    have hrw : lam.re ^ 2 = w ^ 2 := by
      have h := congrArg Complex.re hlamsq
      rw [hlam_eq] at h
      simpa [sq] using h
    rw [hlam_eq] at h83
    exact real_root_sq_ne_w_sq hMach hη.le hre hrw h83
  refine ⟨fun h0 ↦ ?_, hQ_ne, fun h0 ↦ hQ_ne (by rw [hQ_eq, h0, neg_zero])⟩
  have := congrArg Complex.re h0
  simp only [s, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at this
  linarith

/-- Non-degeneracy of `lamPlusZero` at `η = 0` for `(ξ, w) ≠ (0, 0)`. -/
theorem lamPlusZero_nondeg {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {ξ w : ℝ} (hnz : (ξ, w) ≠ (0, 0)) :
    let lam0 := lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w)
    Complex.I * (ξ : ℂ) + lam0 ≠ 0 ∧
      dispQ M ℱ (Complex.I * (ξ : ℂ)) lam0 w ≠ 0 ∧ (w : ℂ) ^ 2 - lam0 ^ 2 ≠ 0 := by
  set w' := if 0 ≤ ell0 ℱ then w else -w
  set lam0 := lamPlusZero M ℱ ξ w'
  have hm := m_pos hMach.1
  have hβ := betaSq_pos hm.le hMach.2
  have hms := mStarSq_ge_one ℱ
  have hσ := sigmaParam_ge_one ℱ
  have hnz' : (ξ, w') ≠ (0, 0) := fun h ↦ hnz <| Prod.ext (Prod.ext_iff.mp h).1 <| by
    have hw' := (Prod.ext_iff.mp h).2; dsimp only [w'] at hw'; split_ifs at hw' <;> linarith
  have h83abs : eq83Abs M ℱ (Complex.I * (ξ : ℂ)) lam0 w' = 0 :=
    eq83Abs_lamPlusZero hMach ξ w'
  have h83 : eq83Poly M ℱ (Complex.I * (ξ : ℂ)) lam0 w = 0 := by
    rw [eq83Poly_eq_eq83Abs]; exact h83abs
  have hQ_eq : dispQ M ℱ (Complex.I * (ξ : ℂ)) lam0 w = -((w : ℂ) ^ 2 - lam0 ^ 2) := by
    rw [← dispPolyFactor3_eq_eq83Poly, dispPolyFactor3_apply] at h83
    linear_combination h83
  have hΩ_ne : Complex.I * (ξ : ℂ) + lam0 ≠ 0 := by
    intro h0
    have hlam_eq : lam0 = -(Complex.I * (ξ : ℂ)) := eq_neg_of_add_eq_zero_right h0
    have hre : mStarSq ℱ * ξ ^ 2 - 2 * |ell0 ℱ| * ξ * w' + k2Param ℱ * w' ^ 2 = 0 := by
      have h := congrArg Complex.re h83abs
      simp only [Complex.zero_re] at h
      rw [← h, hlam_eq]; simp [eq83Abs_apply, sq]; ring
    have hsum : (mStarSq ℱ * ξ - |ell0 ℱ| * w') ^ 2 + sigmaParam ℱ ^ 2 * w' ^ 2 = 0 := by
      have h1 := sigmaParam_sq ℱ; have h2 := sq_abs (ell0 ℱ)
      linear_combination mStarSq ℱ * hre + w' ^ 2 * h1 + w' ^ 2 * h2
    have h1 : sigmaParam ℱ ^ 2 * w' ^ 2 = 0 := by
      nlinarith [sq_nonneg (mStarSq ℱ * ξ - |ell0 ℱ| * w')]
    have hw'0 : w' = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (by positivity))
    have h2 : (mStarSq ℱ * ξ - |ell0 ℱ| * w') ^ 2 = 0 := by
      nlinarith [sq_nonneg (sigmaParam ℱ * w')]
    have hξ0 : ξ = 0 :=
      (mul_eq_zero.mp (by simpa [hw'0] using eq_zero_of_pow_eq_zero h2)).resolve_left
        (by positivity)
    exact hnz' (Prod.ext hξ0 hw'0)
  have hQ_ne : dispQ M ℱ (Complex.I * (ξ : ℂ)) lam0 w ≠ 0 := by
    intro hQ0
    have hlamsq : lam0 ^ 2 = (w : ℂ) ^ 2 := by linear_combination hQ0 - hQ_eq
    by_cases hw0 : w = 0
    · subst hw0
      have hlamsq0 : lam0 ^ 2 = 0 := by simpa using hlamsq
      have hlam0 : lam0 = 0 := eq_zero_of_pow_eq_zero hlamsq0
      have h0 : -((M : ℂ) ^ 2 * (ξ : ℂ) ^ 2) = 0 := by
        simpa [hlam0, eq83Poly_apply] using h83
      have hre0 : M = 0 ∨ ξ = 0 := by
        have := congrArg Complex.re h0
        simpa [sq] using this
      have hξ0 : ξ = 0 := hre0.resolve_left hm.ne'
      exact hnz (Prod.ext hξ0 rfl)
    · by_cases hD : quadDW M ℱ ξ w' < 0
      · have hre : 0 < lam0.re := by
          dsimp only [lam0]
          simp only [lamPlusZero_apply, rhpSqrtZero_apply, hD, ↓reduceIte]
          simp only [Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self,
            zero_add]
          exact div_pos (Real.sqrt_pos.mpr (by linarith)) hβ
        have him0 : lam0.im = 0 := by
          have him := congrArg Complex.im hlamsq
          rw [sq, Complex.mul_im, show ((w : ℂ) ^ 2).im = 0 by
            exact_mod_cast Complex.ofReal_im (w ^ 2)] at him
          exact (mul_eq_zero.mp (by linarith : (2 * lam0.re) * lam0.im = 0)).resolve_left
            (by positivity)
        have hlam_eq : lam0 = (lam0.re : ℂ) := Complex.ext rfl him0
        have hrw : lam0.re ^ 2 = w ^ 2 := by
          have h := congrArg Complex.re hlamsq
          rw [hlam_eq] at h
          simpa [sq] using h
        rw [hlam_eq] at h83
        exact real_root_sq_ne_w_sq hMach le_rfl hre hrw (by simpa using h83)
      · have hre0 : lam0.re = 0 := by
          simp only [lam0, lamPlusZero_apply, rhpSqrtZero_apply, hD, ↓reduceIte]
          split_ifs
          · rw [Complex.div_ofReal_re, Complex.add_re]
            refine div_eq_zero_iff.mpr (Or.inl ?_)
            simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
              zero_mul, mul_zero, sub_self, add_zero]
          · rw [Complex.div_ofReal_re, Complex.add_re]
            refine div_eq_zero_iff.mpr (Or.inl ?_)
            simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, zero_mul, mul_zero, neg_zero, sub_self, add_zero]
        have hsqre : (lam0 ^ 2).re = -lam0.im ^ 2 := by
          rw [sq, Complex.mul_re, hre0]; ring
        have hwre : ((w : ℂ) ^ 2).re = w ^ 2 := by simp [sq]
        have heq := congrArg Complex.re hlamsq
        rw [hsqre, hwre] at heq
        nlinarith [sq_nonneg lam0.im, sq_pos_of_ne_zero hw0]
  exact ⟨hΩ_ne, hQ_ne, fun h0 ↦ hQ_ne (by rw [hQ_eq, h0, neg_zero])⟩

/-! ### 3. Boundary Nullvector `uTilde0`, `a1UTilde0`, and `(34)` Kernel -/

/-- Repaired boundary nullvector `Ũ₀(s, w)` solving `(34)` (`-ℱ₁₂ s` included in the sixth
component, `0`-based index `5`). -/
noncomputable def uTilde0 (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    Fin 7 → ℂ :=
  ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
    -(ℱ 0 0 : ℂ) * s +
      Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
    -(ℱ 0 1 : ℂ) * s +
      Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)]

theorem uTilde0_def : uTilde0 = fun (M R : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
      -(ℱ 0 0 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
      -(ℱ 0 1 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)] := by rfl

@[simp] theorem uTilde0_apply (M R ℱ s w i) : uTilde0 M R ℱ s w i =
    ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
      -(ℱ 0 0 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
      -(ℱ 0 1 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)] i := by rfl

/-- Verbatim printed formula for `Ũ₀` from `main.tex` lines 432–434 (missing `-ℱ₁₂ s`
in the sixth component, `0`-based index `5`). -/
noncomputable def uTilde0Printed (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    Fin 7 → ℂ :=
  ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
    -(ℱ 0 0 : ℂ) * s +
      Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
    Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)]

theorem uTilde0Printed_def : uTilde0Printed = fun (M R : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
      -(ℱ 0 0 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)] := by rfl

@[simp] theorem uTilde0Printed_apply (M R ℱ s w i) : uTilde0Printed M R ℱ s w i =
    ![s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      -(d0Param M ℱ : ℂ) * s + Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ),
      -(ℱ 0 0 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ),
      Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ)] i := by rfl

/-- Repaired vector `𝒜₁ Ũ₀` with `M² - M₁²` in the third component (`0`-based index `2`). -/
noncomputable def a1UTilde0 (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    Fin 7 → ℂ :=
  -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) •
    ![s,
      Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
      Complex.I * ((R * (M ^ 2 - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
      0,
      Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
      0]

theorem a1UTilde0_def : a1UTilde0 = fun (M R : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) •
      ![s,
        Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
        Complex.I * ((R * (M ^ 2 - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
        Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
        0,
        Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
        0] := by rfl

@[simp] theorem a1UTilde0_apply (M R ℱ s w i) : a1UTilde0 M R ℱ s w i =
    -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) *
      ![s,
        Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
        Complex.I * ((R * (M ^ 2 - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
        Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
        0,
        Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
        0] i := by rfl

/-- Verbatim printed formula for `𝒜₁ Ũ₀` from `main.tex` line 438 (`M - M₁²` in the third
component, `0`-based index `2`). -/
noncomputable def a1UTilde0Printed (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    Fin 7 → ℂ :=
  -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) •
    ![s,
      Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
      Complex.I * ((R * (M - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
      Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
      0,
      Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
      0]

theorem a1UTilde0Printed_def : a1UTilde0Printed = fun (M R : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) •
      ![s,
        Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
        Complex.I * ((R * (M - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
        Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
        0,
        Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
        0] := by rfl

@[simp] theorem a1UTilde0Printed_apply (M R ℱ s w i) : a1UTilde0Printed M R ℱ s w i =
    -((betaSq M ℱ / (2 * M ^ 2) : ℝ) : ℂ) *
      ![s,
        Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2,
        Complex.I * ((R * (M - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ),
        Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s,
        0,
        Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s,
        0] i := by rfl

/-- Boundary nullvector verification `(s 𝔅₀ + i w 𝔅₂ + 𝔅₃) Ũ₀ = 0` for `(34)`. -/
theorem linBMat_mulVec_uTilde0 {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    linBMat M R ℱ s w *ᵥ uTilde0 M R ℱ s w = 0 := by
  ext i
  fin_cases i <;>
    simp only [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
      linB₃_apply, uTilde0_apply, d0Param_apply, a0Param_apply, betaSq_apply, mStarSq_apply,
      m1Sq_apply, ell0_apply, Pi.zero_apply] <;>
    norm_num <;>
    field_simp [hM, hR] <;>
    ring

private lemma a0Param_ne_zero {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : betaSq M ℱ ≠ 0) : a0Param M R ℱ ≠ 0 := by
  rw [a0Param_apply]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hβ hR))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM))

/-- Nonvanishing of `uTilde0` whenever `M ≠ 0`, `R ≠ 0`, `β² ≠ 0`, and `(s, w) ≠ (0, 0)`. -/
theorem uTilde0_ne_zero {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : betaSq M ℱ ≠ 0)
    {s : ℂ} {w : ℝ} (hsw : s ≠ 0 ∨ w ≠ 0) :
    uTilde0 M R ℱ s w ≠ 0 := by
  intro h0
  have ha0 : Complex.I * (a0Param M R ℱ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (a0Param_ne_zero hM hR hβ))
  have hw0 : w = 0 := by
    have h2 : Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ) = 0 := by
      simpa [uTilde0_apply] using congrFun h0 (2 : Fin 7)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha0)
  have hs0 : s = 0 := by
    simpa [uTilde0_apply, hw0] using congrFun h0 (0 : Fin 7)
  exact hsw.elim (fun hs ↦ hs hs0) (fun hw ↦ hw hw0)

/-- Exact 1-dimensional kernel characterization of `(s 𝔅₀ + i w 𝔅₂ + 𝔅₃) v = 0`. -/
theorem linBMat_mulVec_eq_zero_iff {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : betaSq M ℱ ≠ 0)
    {s : ℂ} {w : ℝ} (hsw : s ≠ 0 ∨ w ≠ 0) (v : Fin 7 → ℂ) :
    linBMat M R ℱ s w *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • uTilde0 M R ℱ s w := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hrow : ∀ i : Fin 6, (linBMat M R ℱ s w *ᵥ v) i = 0 := fun i ↦ congrFun hv i
    have hr0 : (d0Param M ℱ : ℂ) * v 0 + v 1 -
        ((ell0 ℱ / (M ^ 2 * R) : ℝ) : ℂ) * v 2 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply, sub_eq_add_neg] using hrow 0
    have hr1 : -(Complex.I * (w : ℂ) * (a0Param M R ℱ : ℂ)) * v 0 +
        (s - Complex.I * (w : ℂ) * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ)) * v 2 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply, sub_eq_add_neg] using hrow 1
    have hr2 : (ℱ 0 0 : ℂ) * v 0 - ((ℱ 1 0 / R : ℝ) : ℂ) * v 2 + v 3 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply, sub_eq_add_neg] using hrow 2
    have hr3 : (ℱ 0 1 : ℂ) * v 0 - ((ℱ 1 1 / R : ℝ) : ℂ) * v 2 + v 5 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply, sub_eq_add_neg] using hrow 3
    have hr4 : -((ℱ 0 0 : ℂ) * v 2) + v 4 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply] using hrow 4
    have hr5 : -((ℱ 0 1 : ℂ) * v 2) + v 6 = 0 := by
      simpa [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
        linB₃_apply] using hrow 5
    set u0 := s - Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ)
    set u2 := Complex.I * (a0Param M R ℱ : ℂ) * (w : ℂ)
    have hu_eq : u0 * v 2 = u2 * v 0 := by
      dsimp only [u0, u2]; linear_combination hr1
    have ha0 : Complex.I * (a0Param M R ℱ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (a0Param_ne_zero hM hR hβ))
    have hu_ne : u0 ≠ 0 ∨ u2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hw0 : w = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hboth.2).resolve_left ha0)
      have hs0 : s = 0 := by simpa [u0, hw0] using hboth.1
      exact hsw.elim (fun hs ↦ hs hs0) (fun hw ↦ hw hw0)
    have hpair : ∃ c : ℂ, v 0 = c * u0 ∧ v 2 = c * u2 := by
      rcases hu_ne with hu0 | hu2
      · refine ⟨v 0 / u0, (div_mul_cancel₀ _ hu0).symm, ?_⟩
        rw [div_mul_eq_mul_div, mul_comm (v 0), ← hu_eq, mul_comm u0, mul_div_cancel_right₀ _ hu0]
      · refine ⟨v 2 / u2, ?_, (div_mul_cancel₀ _ hu2).symm⟩
        rw [div_mul_eq_mul_div, mul_comm (v 2), hu_eq, mul_comm u2, mul_div_cancel_right₀ _ hu2]
    rcases hpair with ⟨c, hv0, hv2⟩
    refine ⟨c, ?_⟩
    have hu0' : uTilde0 M R ℱ s w 0 = u0 := rfl
    have hu2' : uTilde0 M R ℱ s w 2 = u2 := rfl
    ext i; fin_cases i
    · exact hv0
    · simp only [Pi.smul_apply, smul_eq_mul, uTilde0_apply]
      change v 1 = c * (-(d0Param M ℱ : ℂ) * s +
        Complex.I * ((ell0 ℱ / M ^ 2 : ℝ) : ℂ) * (w : ℂ))
      rw [show v 1 = -(d0Param M ℱ : ℂ) * v 0 + ((ell0 ℱ / (M ^ 2 * R) : ℝ) : ℂ) * v 2 by
        linear_combination hr0, hv0, hv2]
      dsimp only [u0, u2]
      simp only [d0Param_apply, a0Param_apply, betaSq_apply, mStarSq_apply, m1Sq_apply]
      push_cast; field_simp [hM, hR]; ring
    · exact hv2
    · simp only [Pi.smul_apply, smul_eq_mul, uTilde0_apply]
      change v 3 = c * (-(ℱ 0 0 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 0 / R + ell0 ℱ * ℱ 0 0 / M ^ 2 : ℝ) : ℂ) * (w : ℂ))
      rw [show v 3 = -(ℱ 0 0 : ℂ) * v 0 + ((ℱ 1 0 / R : ℝ) : ℂ) * v 2 by
        linear_combination hr2, hv0, hv2]
      dsimp only [u0, u2]; push_cast; field_simp [hM, hR]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, uTilde0_apply]
      change v 4 = c * (Complex.I * ((a0Param M R ℱ * ℱ 0 0 : ℝ) : ℂ) * (w : ℂ))
      rw [show v 4 = (ℱ 0 0 : ℂ) * v 2 by linear_combination hr4, hv2]
      dsimp only [u2]; push_cast; ring
    · simp only [Pi.smul_apply, smul_eq_mul, uTilde0_apply]
      change v 5 = c * (-(ℱ 0 1 : ℂ) * s +
        Complex.I * ((a0Param M R ℱ * ℱ 1 1 / R + ell0 ℱ * ℱ 0 1 / M ^ 2 : ℝ) : ℂ) * (w : ℂ))
      rw [show v 5 = -(ℱ 0 1 : ℂ) * v 0 + ((ℱ 1 1 / R : ℝ) : ℂ) * v 2 by
        linear_combination hr3, hv0, hv2]
      dsimp only [u0, u2]; push_cast; field_simp [hM, hR]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, uTilde0_apply]
      change v 6 = c * (Complex.I * ((a0Param M R ℱ * ℱ 0 1 : ℝ) : ℂ) * (w : ℂ))
      rw [show v 6 = (ℱ 0 1 : ℂ) * v 2 by linear_combination hr5, hv2]
      dsimp only [u2]; push_cast; ring
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, linBMat_mulVec_uTilde0 hM hR ℱ s w, smul_zero]

/-- Explicit matrix-vector product `𝒜₁ Ũ₀ = a1UTilde0` for `M ≠ 0`, `R ≠ 0`. -/
theorem linA₁C_mulVec_uTilde0 {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w = a1UTilde0 M R ℱ s w := by
  ext i
  fin_cases i <;>
    simp only [mulVec, dotProduct, sum_fin7C, linA₁C_apply, linA₁_apply, uTilde0_apply,
      a1UTilde0_apply, d0Param_apply, a0Param_apply, betaSq_apply, mStarSq_apply, m1Sq_apply,
      ell0_apply] <;>
    norm_num <;>
    field_simp [hM, hR] <;>
    ring

/-- Discrepancy witness: verbatim `uTilde0Printed` fails `(34)` under `M₁ < M < M_*`, `0 < R`,
and `det ℱ ≠ 0` (`M = 1`, `R = 2`, `ℱ = !![1/2, 1/2; 0, 1]`, `s = 1`, `w = 0`). -/
theorem uTilde0Printed_mulVec_ne_zero :
    let ℱ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 1]
    Real.sqrt (m1Sq ℱ) < (1 : ℝ) ∧ (1 : ℝ) < Real.sqrt (mStarSq ℱ) ∧ ℱ.det ≠ 0 ∧
      linBMat 1 2 ℱ 1 0 *ᵥ uTilde0Printed 1 2 ℱ 1 0 ≠ 0 := by
  dsimp only
  have hm1 : m1Sq (!![(1 / 2 : ℝ), 1 / 2; 0, 1]) = 1 / 2 := by simp [m1Sq_apply]; norm_num
  have hms : mStarSq (!![(1 / 2 : ℝ), 1 / 2; 0, 1]) = 3 / 2 := by
    simp [mStarSq_apply, m1Sq_apply]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm1]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · rw [hms]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · simp [det_fin_two]
  · intro h0
    have h3 := congrFun h0 (3 : Fin 6)
    simp [mulVec, dotProduct, sum_fin7C, linBMat_apply, linB₀_apply, linB₂_apply,
      linB₃_apply, uTilde0Printed_apply] at h3

/-- Discrepancy witness: verbatim `a1UTilde0Printed` differs from `𝒜₁ Ũ₀` under `M₁ < M < M_*`,
`0 < R`, and `det ℱ ≠ 0` (`M = √3 / 2`, `R = 2`, `ℱ = diag(1/2, 1)`, `s = 0`, `w = 1`). -/
theorem a1UTilde0Printed_ne :
    let M : ℝ := Real.sqrt 3 / 2
    let ℱ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
    Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ) ∧ ℱ.det ≠ 0 ∧
      a1UTilde0Printed M 2 ℱ 0 1 ≠ linA₁C M ℱ *ᵥ uTilde0 M 2 ℱ 0 1 := by
  dsimp only
  set M : ℝ := Real.sqrt 3 / 2
  set ℱ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm1 : m1Sq ℱ = 1 / 4 := by simp [ℱ, m1Sq_apply]; norm_num
  have hms : mStarSq ℱ = 5 / 4 := by simp [ℱ, mStarSq_apply, m1Sq_apply]; norm_num
  have hM0 : M ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm1]; exact (Real.sqrt_lt' (by positivity)).mpr (by dsimp [M]; nlinarith [hsq3])
  · rw [hms]; exact Real.lt_sqrt_of_sq_lt (by dsimp [M]; nlinarith [hsq3])
  · simp [ℱ, det_diagonal]
  · rw [linA₁C_mulVec_uTilde0 hM0 (by norm_num)]
    intro h0
    have h2 := congrFun h0 (2 : Fin 7)
    simp only [a1UTilde0Printed_apply, a1UTilde0_apply, Fin.isValue, Matrix.cons_val] at h2
    have him := congrArg Complex.im h2
    simp only [betaSq_apply, hms, hm1, Complex.mul_im, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, mul_zero, mul_one, neg_zero, sub_zero, zero_add, add_zero] at him
    have hne : -((5 / 4 - M ^ 2) / (2 * M ^ 2)) ≠ 0 := by
      have hpos : 0 < 5 / 4 - M ^ 2 := by dsimp [M]; nlinarith [hsq3]
      exact neg_ne_zero.mpr (div_ne_zero hpos.ne' (by positivity))
    have hM_eq : M = M ^ 2 := by
      have hmul := mul_left_cancel₀ hne (by linear_combination him :
        -((5 / 4 - M ^ 2) / (2 * M ^ 2)) * (2 * (M - 1 / 4)) =
          -((5 / 4 - M ^ 2) / (2 * M ^ 2)) * (2 * (M ^ 2 - 1 / 4)))
      linarith
    have hM_sq : M ^ 2 = 3 / 4 := by dsimp [M]; nlinarith [hsq3]
    have hsqrt : Real.sqrt 3 = 3 / 2 := by dsimp [M] at hM_eq hM_sq; linarith
    nlinarith [hsq3, hsqrt]

/-! ### 4. Lopatinski Matrix and Equivalence `(39)` / `(43)` / `(46)` -/

/-- Boundary Lopatinski polynomial `(43)` / `(39)`. -/
def eq84Poly (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (s + lam) * ((M : ℂ) ^ 2 * lam * s + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2) +
    ((mStarSq ℱ : ℂ) * lam ^ 2 - (k2Param ℱ : ℂ) * (w : ℂ) ^ 2) * s -
    2 * Complex.I * (ell0 ℱ : ℂ) * lam ^ 2 * (w : ℂ)

theorem eq84Poly_def : eq84Poly = fun (M R : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦
    (s + lam) * ((M : ℂ) ^ 2 * lam * s + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2) +
      ((mStarSq ℱ : ℂ) * lam ^ 2 - (k2Param ℱ : ℂ) * (w : ℂ) ^ 2) * s -
      2 * Complex.I * (ell0 ℱ : ℂ) * lam ^ 2 * (w : ℂ) := by rfl

@[simp] theorem eq84Poly_apply (M R ℱ s lam w) : eq84Poly M R ℱ s lam w =
    (s + lam) * ((M : ℂ) ^ 2 * lam * s + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2) +
      ((mStarSq ℱ : ℂ) * lam ^ 2 - (k2Param ℱ : ℂ) * (w : ℂ) ^ 2) * s -
      2 * Complex.I * (ell0 ℱ : ℂ) * lam ^ 2 * (w : ℂ) := by rfl

/-- Lopatinski matrix `𝔏(s, λ, w)` replacing row 0 of `dispMat` with `𝒜₁ Ũ₀`. -/
noncomputable def lopatinskiMat (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (s lam : ℂ) (w : ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  SymmetricHyperbolic.lopatinskiMatrix (dispMat M ℱ s lam w) (linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w)

theorem lopatinskiMat_def (M R ℱ s lam w) : lopatinskiMat M R ℱ s lam w =
    SymmetricHyperbolic.lopatinskiMatrix (dispMat M ℱ s lam w)
      (linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w) := by rfl

@[simp] theorem lopatinskiMat_apply (M R ℱ s lam w i j) : lopatinskiMat M R ℱ s lam w i j =
    if i = 0 then (linA₁C M ℱ *ᵥ uTilde0 M R ℱ s w) j else dispMat M ℱ s lam w i j := by
  rw [lopatinskiMat_def, SymmetricHyperbolic.lopatinskiMatrix_def, of_apply]

private lemma a1UTilde0_factor_eq (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (s lam : ℂ) (w : ℝ) :
    let r₀ := a1UTilde0 M R ℱ s w
    r₀ 0 * dispQ M ℱ s lam w -
      lam * ((s + lam) * r₀ 1 + r₀ 3 * dispSigma1 ℱ lam w + r₀ 5 * dispSigma2 ℱ lam w) -
      Complex.I * (w : ℂ) * (s + lam) * r₀ 2 =
      -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) *
        (s * dispPolyFactor3 M ℱ s lam w + eq84Poly M R ℱ s lam w) := by
  intro r₀
  have hr0 : r₀ 0 = -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) * s := by
    simp [r₀, a1UTilde0_apply]
  have hr1 : r₀ 1 = -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) *
      (Complex.I * (ell0 ℱ : ℂ) * (w : ℂ) - s * (M : ℂ) ^ 2) := by
    simp [r₀, a1UTilde0_apply]
  have hr2 : r₀ 2 = -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) *
      (Complex.I * ((R * (M ^ 2 - m1Sq ℱ) : ℝ) : ℂ) * (w : ℂ)) := by
    simp [r₀, a1UTilde0_apply]
  have hr3 : r₀ 3 = -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) *
      (Complex.I * (ℱ 1 0 : ℂ) * (w : ℂ) - (ℱ 0 0 : ℂ) * s) := by
    simp [r₀, a1UTilde0_apply]
  have hr5 : r₀ 5 = -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) *
      (Complex.I * (ℱ 1 1 : ℂ) * (w : ℂ) - (ℱ 0 1 : ℂ) * s) := by
    simp [r₀, a1UTilde0_apply]
  rw [hr0, hr1, hr2, hr3, hr5]
  simp only [dispPolyFactor3_apply, dispQ_apply, dispSigma1_apply, dispSigma2_apply,
    eq84Poly_apply, kParam_apply, mStarSq_apply, m1Sq_apply, k2Param_apply, m2Sq_apply,
    ell0_apply]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact factorization of `det 𝔏` in terms of `Q`, `dispPolyFactor3`, and `eq84Poly`. -/
theorem lopatinskiMat_det_eq {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0)
    (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    (lopatinskiMat M R ℱ s lam w).det =
      -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) * (s + lam) ^ 2 * dispQ M ℱ s lam w *
        (s * dispPolyFactor3 M ℱ s lam w + eq84Poly M R ℱ s lam w) := by
  rw [lopatinskiMat_def, linA₁C_mulVec_uTilde0 hM hR,
    det_lopatinski_dispMat_of_zero46 M ℱ s lam w _ (by simp) (by simp),
    a1UTilde0_factor_eq]
  ring

/-- Exact polynomial identity `(s + λ) * eq86Poly = eq84Poly + s * eq83Poly`. -/
theorem eq84Poly_eq_of_eq83Poly (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    (s + lam) * eq86Poly M R ℱ s lam w =
      eq84Poly M R ℱ s lam w + s * eq83Poly M ℱ s lam w := by
  simp only [eq86Poly_apply, eq84Poly_apply, eq83Poly_apply]
  ring

/-- Equivalence between `det 𝔏 ≠ 0` and `eq86Poly ≠ 0` for all `η ≥ 0` with
`η² + ξ² + w² ≠ 0` under the Lax bounds `M₁ < M < M_*` and `0 < R`. -/
theorem lopatinskiMat_det_ne_zero_iff_eq86Poly {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R)
    {η : ℝ} (hη : 0 ≤ η) {ξ w : ℝ} (hnz : η ^ 2 + ξ ^ 2 + w ^ 2 ≠ 0) :
    let s := (η : ℂ) + Complex.I * (ξ : ℂ)
    let lamStar := if η = 0 then lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w)
      else lamPlus M ℱ s w
    (lopatinskiMat M R ℱ s lamStar w).det ≠ 0 ↔ eq86Poly M R ℱ s lamStar w ≠ 0 := by
  have hm := m_pos hMach.1
  have hβ := betaSq_pos hm.le hMach.2
  have hc_ne : -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm.ne'))))
  dsimp only
  set s := (η : ℂ) + Complex.I * (ξ : ℂ)
  set lamStar := if η = 0 then lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w)
    else lamPlus M ℱ s w
  have h83 : eq83Poly M ℱ s lamStar w = 0 := by
    by_cases hη0 : η = 0
    · simp only [lamStar, s, hη0, ↓reduceIte, Complex.ofReal_zero, zero_add]
      rw [eq83Poly_eq_eq83Abs]
      exact eq83Abs_lamPlusZero hMach ξ _
    · simp only [lamStar, hη0, ↓reduceIte]
      exact (eq83Poly_iff_lamPlus_or_lamMinus hβ.ne' s (lamPlus M ℱ s w) w).mpr (Or.inl rfl)
  have hnondeg : s + lamStar ≠ 0 ∧ dispQ M ℱ s lamStar w ≠ 0 := by
    by_cases hη0 : η = 0
    · have hxw : (ξ, w) ≠ (0, 0) := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := h
        exact hnz (by simp [hη0])
      have hnd := lamPlusZero_nondeg hMach hxw
      have hs0 : s = Complex.I * (ξ : ℂ) := by simp [s, hη0]
      have hl0 : lamStar = lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w) := by
        simp [lamStar, hη0]
      rw [hs0, hl0]
      exact ⟨hnd.1, hnd.2.1⟩
    · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
      have hnd := lamPlus_nondeg hMach hηpos ξ w
      have hl : lamStar = lamPlus M ℱ s w := by simp [lamStar, hη0]
      rw [hl]
      exact ⟨hnd.1, hnd.2.1⟩
  have hdet : (lopatinskiMat M R ℱ s lamStar w).det =
      -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) * (s + lamStar) ^ 3 * dispQ M ℱ s lamStar w *
        eq86Poly M R ℱ s lamStar w := by
    rw [lopatinskiMat_det_eq hm.ne' hR.ne' ℱ s lamStar w, dispPolyFactor3_eq_eq83Poly,
      add_comm (s * eq83Poly M ℱ s lamStar w), ← eq84Poly_eq_of_eq83Poly]
    ring
  rw [hdet]
  have hpre : -((betaSq M ℱ : ℂ) / (2 * (M : ℂ) ^ 2)) * (s + lamStar) ^ 3 *
      dispQ M ℱ s lamStar w ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero 3 hnondeg.1)) hnondeg.2
  exact ⟨fun h h0 ↦ h (mul_eq_zero_of_right _ h0), fun h ↦ mul_ne_zero hpre h⟩

/-! ### 5. Appendix A: 1-Shock Bounded-Mode Bridge -/

/-- Under Lax bounds `M₁ < M < M_*` and `η > 0`, the dispersion matrix at `s = η + i ξ` and
`λ⁺` admits a left nullvector `X ≠ 0` with `X 0 ≠ 0`. -/
theorem exists_leftNullvec_dispMat {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    let s := (η : ℂ) + Complex.I * (ξ : ℂ)
    let lam := lamPlus M ℱ s w
    ∃ X : Fin 7 → ℂ, X ≠ 0 ∧ vecMul X (dispMat M ℱ s lam w) = 0 ∧ X 0 ≠ 0 := by
  dsimp only
  set s := (η : ℂ) + Complex.I * (ξ : ℂ)
  set lam := lamPlus M ℱ s w
  set D := dispMat M ℱ s lam w
  obtain ⟨_, _, hdet⟩ := lamPlus_unique_dispMat hMach hη ξ w
  obtain ⟨X, hX_ne, hDX⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hXD : vecMul X D = 0 := by
    rw [← mulVec_transpose, (dispMat_isSymm M ℱ s lam w).eq, hDX]
  refine ⟨X, hX_ne, hXD, fun hX0 ↦ ?_⟩
  let X' : Fin 6 → ℂ := fun i ↦ X i.succ
  have hX'_ne : X' ≠ 0 := fun h0 ↦
    hX_ne (funext fun i ↦ Fin.cases hX0 (fun j ↦ congrFun h0 j) i)
  have hD6_mul : (D.submatrix Fin.succ Fin.succ) *ᵥ X' = 0 := by
    ext i
    have hi := congrFun hDX i.succ
    rw [mulVec, dotProduct, Fin.sum_univ_succ, hX0, mul_zero, zero_add] at hi
    simpa only [mulVec, dotProduct, submatrix_apply, X', D, s, lam, Pi.zero_apply] using hi
  have hD6_det : (D.submatrix Fin.succ Fin.succ).det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨X', hX'_ne, hD6_mul⟩
  have hnd := lamPlus_nondeg hMach hη ξ w
  rw [show D = dispMat M ℱ s lam w from rfl, dispMat_minor16_det_eq] at hD6_det
  exact mul_ne_zero (pow_ne_zero 2 hnd.1) (pow_ne_zero 2 hnd.2.1) hD6_det

/-- Equivalence between `det 𝔏 ≠ 0` and absence of nonzero bounded half-space modes in the
boundary kernel for `η > 0` (`Appendix A`). -/
theorem lopatinskiMat_det_ne_zero_iff_noBoundedMode {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    let s := (η : ℂ) + Complex.I * (ξ : ℂ)
    (lopatinskiMat M R ℱ s (lamPlus M ℱ s w) w).det ≠ 0 ↔
      ∀ v : Fin 7 → ℂ, linBMat M R ℱ s w *ᵥ v = 0 →
        SymmetricHyperbolic.IsBoundedHalfSpaceMode
          (SymmetricHyperbolic.halfSpaceSystemMatrix
            (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η) v →
        v = 0 := by
  dsimp only
  set s := (η : ℂ) + Complex.I * (ξ : ℂ)
  set lam := lamPlus M ℱ s w
  have hm := m_pos hMach.1
  have hβ := betaSq_pos hm.le hMach.2
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [s, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
    linarith
  obtain ⟨_, hre, hdet⟩ := lamPlus_unique_dispMat hMach hη ξ w
  rw [dispMat_eq_dispersionMatrix] at hdet
  obtain ⟨X, hX_ne, hXmul, hX0⟩ := exists_leftNullvec_dispMat hMach hη ξ w
  rw [dispMat_eq_dispersionMatrix] at hXmul
  have hMsymm : (SymmetricHyperbolic.dispersionMatrix
      (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η lam).IsSymm := by
    rw [← dispMat_eq_dispersionMatrix]
    exact dispMat_isSymm M ℱ s lam w
  have hbridge := SymmetricHyperbolic.oneShock_lopatinskiDet_ne_zero_iff_noBoundedMode
    (B_bdy := linBMat M R ℱ s w) (U₀ := uTilde0 M R ℱ s w)
    (linA₀C_posDef hm.ne') (linA₁C_isOneShockSignature hMach.1 hMach.2)
    (linDispB_isHermitian M ℱ ξ w) hη hre hdet
    (lamPlus_isSimple_dispersionPoly hMach hη ξ w) hMsymm hX_ne hXmul hX0
    (uTilde0_ne_zero hm.ne' hR.ne' hβ.ne' (Or.inl hs_ne))
    (linBMat_mulVec_eq_zero_iff hm.ne' hR.ne' hβ.ne' (Or.inl hs_ne))
  dsimp only [s, lam] at hbridge ⊢
  rw [lopatinskiMat_def, dispMat_eq_dispersionMatrix]
  exact hbridge

/-- Nonvanishing of the Lopatinski determinant for all `η > 0` and `(ξ, w) ∈ ℝ²`, ruling out
violent instability. -/
theorem lopatinskiMat_det_ne_zero_of_eta_pos {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    (lopatinskiMat M R ℱ ((η : ℂ) + Complex.I * (ξ : ℂ))
      (lamPlus M ℱ ((η : ℂ) + Complex.I * (ξ : ℂ)) w) w).det ≠ 0 := by
  have hnz : η ^ 2 + ξ ^ 2 + w ^ 2 ≠ 0 := by
    have hpos : 0 < η ^ 2 + ξ ^ 2 + w ^ 2 := by positivity
    exact hpos.ne'
  have hiff := lopatinskiMat_det_ne_zero_iff_eq86Poly hMach hR hη.le hnz
  dsimp only at hiff
  simp only [hη.ne', ↓reduceIte] at hiff
  exact hiff.mpr (no_violent_instability hR hMach (by simp [hη]) w)

/-- Absence of nonzero bounded half-space modes in the boundary kernel for all `η > 0`
and `(ξ, w) ∈ ℝ²`. -/
theorem noBoundedMode_of_eta_pos {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) (ξ w : ℝ) :
    let s := (η : ℂ) + Complex.I * (ξ : ℂ)
    ∀ v : Fin 7 → ℂ, linBMat M R ℱ s w *ᵥ v = 0 →
      SymmetricHyperbolic.IsBoundedHalfSpaceMode
        (SymmetricHyperbolic.halfSpaceSystemMatrix
          (linA₀C M) (linA₁C M ℱ) (linDispB M ℱ ξ w) η) v →
      v = 0 :=
  (lopatinskiMat_det_ne_zero_iff_noBoundedMode hMach hR hη ξ w).mp
    (lopatinskiMat_det_ne_zero_of_eta_pos hMach hR hη ξ w)

end Papers.arxiv_2102_08916
