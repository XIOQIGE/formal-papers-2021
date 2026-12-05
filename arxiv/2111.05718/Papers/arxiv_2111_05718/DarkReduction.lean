module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.DarkKPBilinear
import Papers.arxiv_2111_05718.DeterminantCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dark Soliton Reductions and Theorem 2 for the Massive Thirring Model

This module formalizes Section 3.3 of Chen and Feng (`arXiv:2111.05718v1`): dimension reduction
under `\label{condition-1}`, complex conjugate reduction for pure imaginary `(a, b)`, and
Theorem 2 (`\label{multi-dark-sol-theorem-01}`--`\label{constraint-condition}`) establishing
the general `N`-dark soliton solution to the massive Thirring model together with an
unconditional `N = 1` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2111_05718.kpTau_shift_kl`, `Papers.arxiv_2111_05718.kpTau_deriv_tb`,
  `Papers.arxiv_2111_05718.kpTau_deriv_ta`
* `Papers.arxiv_2111_05718.darkConstraint_iff_kpReduction`,
  `Papers.arxiv_2111_05718.kpTau_conj_reduction`,
  `Papers.arxiv_2111_05718.multiDarkFStar_eq_star_multiDarkF`
* `Papers.arxiv_2111_05718.multiDark_isMTDarkBilinear`,
  `Papers.arxiv_2111_05718.theorem2_multi_dark_soliton`,
  `Papers.arxiv_2111_05718.theorem2_nonvacuous_one_dark`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Dimension reduction (`\label{condition-1}`, lines 759--818) -> `kpTau_shift_kl`,
    `kpTau_deriv_tb`, `kpTau_deriv_ta`
  - Complex conjugate reduction (lines 820--830) -> `kpTau_conj_reduction`,
    `multiDarkFStar_eq_star_multiDarkF`
  - Theorem 2 (`\label{multi-dark-sol-theorem-01}`--`\label{constraint-condition}`,
    lines 831--863) -> `theorem2_multi_dark_soliton`, `theorem2_nonvacuous_one_dark`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix

/-! ### 3. Dimension reduction -/

section DimensionReduction

private noncomputable def kpCauchyCore (N : ℕ) (p pBar : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ I * p i / (p i + pBar j)

private noncomputable def kpRedMat (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + diagonal (fun i ↦ kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
    kpPsi (pBar i) a b (ξBar₀ i) n k l x₁ xm₁ ta tb) * kpCauchyCore N p pBar

private lemma kpPsi_ne_zero {pBar a b ξBar₀ : ℂ} (hpBar : pBar ≠ 0) (hpBa : pBar + a ≠ 0)
    (hpBb : pBar + b ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb ≠ 0 := by
  simp only [kpPsi_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero n (div_ne_zero (by norm_num) hpBar))
    (zpow_ne_zero k (div_ne_zero (by norm_num) hpBa)))
    (zpow_ne_zero l (div_ne_zero (by norm_num) hpBb))) (Complex.exp_ne_zero _)

private lemma kpTau_eq_det_kpRedMat (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hpBar : ∀ j, pBar j ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      (kpRedMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb).det := by
  let d₁ : Fin N → ℂ := fun i ↦ kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb
  let d₂ : Fin N → ℂ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb
  have hmat : kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      1 + diagonal d₁ * kpCauchyCore N p pBar * diagonal d₂ := by
    ext i j
    simp only [kpMat_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mul_apply,
      diagonal_apply, kpCauchyCore, d₁, d₂]
    congr 1
    rw [Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
    simp only [↓reduceIte]; ring
  rw [kpTau_eq_det_kpMat, hmat, det_one_add_diagonal_mul_diagonal _ d₁ d₂
    (fun j ↦ kpPsi_ne_zero (hpBar j) (hpBa j) (hpBb j) n k l x₁ xm₁ ta tb)]; rfl

private lemma kpRed_factor_identity {p pBar a b : ℂ}
    (hp : p ≠ 0) (hpBa : pBar + a ≠ 0) (hpBb : pBar + b ≠ 0)
    (hred : (p - b) * (pBar + b) = b * (a - b)) :
    (-p / pBar)⁻¹ * (-(p - b) / (pBar + b)) = -(p - a) / (pBar + a) := by
  have hpoly : p * (p - a) * (pBar + b) + pBar * (pBar + a) * (p - b) = 0 := by
    linear_combination (p + pBar) * hred
  field_simp; linear_combination hpoly

/-- Under the reduction condition `(p_i - b)(p̄_i + b) = b(a - b)`, `kpTau` satisfies the
discrete shift identity `τ_{n-1, k, l+1} = τ_{n, k+1, l}`. -/
theorem kpTau_shift_kl (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0)
    (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (hred : ∀ i, (p i - b) * (pBar i + b) = b * (a - b))
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpTau N p pBar ξ₀ ξBar₀ a b (n - 1) k (l + 1) x₁ xm₁ ta tb =
      kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb := by
  rw [kpTau_eq_det_kpRedMat N p pBar ξ₀ ξBar₀ a b hpBar hpBa hpBb,
    kpTau_eq_det_kpRedMat N p pBar ξ₀ ξBar₀ a b hpBar hpBa hpBb]
  refine congrArg Matrix.det ?_; ext i j
  simp only [kpRedMat, Matrix.add_apply, Matrix.mul_apply, diagonal_apply]; congr 1
  rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp),
    Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
  simp only [↓reduceIte]; congr 1
  rw [kpPhi_sub_n (hp i), kpPhi_add_l (hpb i), kpPhi_add_k (hpa i),
    kpPsi_sub_n (hpBar i) n k (l + 1), kpPsi_add_l (hpBb i) n k, kpPsi_add_k (hpBa i) n k l]
  have := hp i; have := hpBar i; have := hpb i; have := hpBb i; have := hpBa i
  have hfac := kpRed_factor_identity (hp i) (hpBa i) (hpBb i) (hred i)
  calc _ = ((-p i / pBar i)⁻¹ * (-(p i - b) / (pBar i + b))) *
        (kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
         kpPsi (pBar i) a b (ξBar₀ i) n k l x₁ xm₁ ta tb) := by field_simp
    _ = (-(p i - a) / (pBar i + a)) * _ := by rw [hfac]
    _ = _ := by field_simp

private lemma kpRedMat_entry_hasDerivAt {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    {n k l : ℤ} {x₁ xm₁ ta tb : ℝ → ℝ} {d₁ d₂ : ℂ} {t : ℝ} (i j : Fin N)
    (h1 : HasDerivAt (fun r ↦ kpXi (p i) a b (ξ₀ i) (x₁ r) (xm₁ r) (ta r) (tb r)) d₁ t)
    (h2 : HasDerivAt (fun r ↦ kpXiBar (pBar i) a b (ξBar₀ i) (x₁ r) (xm₁ r) (ta r) (tb r)) d₂ t) :
    HasDerivAt
      (fun r ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l (x₁ r) (xm₁ r) (ta r) (tb r) i j)
      ((d₁ + d₂) * kpPhi (p i) a b (ξ₀ i) n k l (x₁ t) (xm₁ t) (ta t) (tb t) *
        kpPsi (pBar i) a b (ξBar₀ i) n k l (x₁ t) (xm₁ t) (ta t) (tb t) *
        kpCauchyCore N p pBar i j) t := by
  have hfn :
      (fun r ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l (x₁ r) (xm₁ r) (ta r) (tb r) i j) =
      fun r ↦ (if i = j then (1 : ℂ) else 0) + kpCauchyCore N p pBar i j *
        kpPhi (p i) a b (ξ₀ i) n k l (x₁ r) (xm₁ r) (ta r) (tb r) *
        kpPsi (pBar i) a b (ξBar₀ i) n k l (x₁ r) (xm₁ r) (ta r) (tb r) := funext fun r ↦ by
    simp only [kpRedMat, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, diagonal_apply]
    rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
    simp only [↓reduceIte]; ring
  rw [hfn]
  convert kpMat_entry_hasDerivAt (δ := if i = j then (1 : ℂ) else 0)
    (K := kpCauchyCore N p pBar i j) (n := n) (k := k) (l := l) h1 h2 using 1; ring

private lemma deriv_det_eq_mul_of_entry_deriv {m : ℕ}
    {M₁ M₂ : ℝ → Matrix (Fin m) (Fin m) ℂ} {t₁ t₂ : ℝ} (c : ℂ) (heq : M₁ t₁ = M₂ t₂)
    (h1 : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₁ s i j) t₁)
    (h2 : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₂ s i j) t₂)
    (hderiv : ∀ i j, deriv (fun s ↦ M₁ s i j) t₁ = c * deriv (fun s ↦ M₂ s i j) t₂) :
    deriv (fun s ↦ (M₁ s).det) t₁ = c * deriv (fun s ↦ (M₂ s).det) t₂ := by
  rw [deriv_det_eq_trace_adjugate_mul h1, deriv_det_eq_trace_adjugate_mul h2, heq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hderiv j i]; ring

/-- Under `(p_i - b)(p̄_i + b) = b(a - b)`, the `t_b`-derivative of `kpTau` equals
`(b (a - b))⁻¹` times its `x_1`-derivative. -/
theorem kpTau_deriv_tb (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hpBar : ∀ j, pBar j ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (hred : ∀ i, (p i - b) * (pBar i + b) = b * (a - b))
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    deriv (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta s) tb =
      (1 / (b * (a - b))) *
        deriv (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l s xm₁ ta tb) x₁ := by
  simp_rw [kpTau_eq_det_kpRedMat N p pBar ξ₀ ξBar₀ a b hpBar hpBa hpBb]
  have hdtb : ∀ i j, HasDerivAt
      (fun s ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta s i j) _ tb := fun i j ↦
    kpRedMat_entry_hasDerivAt (x₁ := fun _ ↦ x₁) (xm₁ := fun _ ↦ xm₁) (ta := fun _ ↦ ta)
      (tb := fun s ↦ s) i j (kpXi_hasDerivAt_tb _ _ _ _ _ _ _ _)
      (kpXiBar_hasDerivAt_tb _ _ _ _ _ _ _ _)
  have hdx : ∀ i j, HasDerivAt
      (fun s ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l s xm₁ ta tb i j) _ x₁ := fun i j ↦
    kpRedMat_entry_hasDerivAt (x₁ := fun s ↦ s) (xm₁ := fun _ ↦ xm₁) (ta := fun _ ↦ ta)
      (tb := fun _ ↦ tb) i j (kpXi_hasDerivAt_x₁ _ _ _ _ _ _ _ _)
      (kpXiBar_hasDerivAt_x₁ _ _ _ _ _ _ _ _)
  refine deriv_det_eq_mul_of_entry_deriv _ rfl
    (fun i j ↦ (hdtb i j).differentiableAt) (fun i j ↦ (hdx i j).differentiableAt) fun i j ↦ ?_
  rw [(hdtb i j).deriv, (hdx i j).deriv]; have := hpb i; have := hpBb i
  rw [show 1 / (p i - b) + 1 / (pBar i + b) = (1 / (b * (a - b))) * (p i + pBar i) by
    rw [← hred i]; field_simp; ring]
  ring

/-- Under `(p_i - b)(p̄_i + b) = b(a - b)`, the `t_a`-derivative of `kpTau` equals
`(-b / (a - b))` times its `x_{-1}`-derivative. -/
theorem kpTau_deriv_ta (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0)
    (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (hred : ∀ i, (p i - b) * (pBar i + b) = b * (a - b))
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    deriv (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb) ta =
      (-b / (a - b)) *
        deriv (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb) xm₁ := by
  simp_rw [kpTau_eq_det_kpRedMat N p pBar ξ₀ ξBar₀ a b hpBar hpBa hpBb]
  have hdta : ∀ i j, HasDerivAt
      (fun s ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb i j) _ ta := fun i j ↦
    kpRedMat_entry_hasDerivAt (x₁ := fun _ ↦ x₁) (xm₁ := fun _ ↦ xm₁) (ta := fun s ↦ s)
      (tb := fun _ ↦ tb) i j (kpXi_hasDerivAt_ta _ _ _ _ _ _ _ _)
      (kpXiBar_hasDerivAt_ta _ _ _ _ _ _ _ _)
  have hdxm : ∀ i j, HasDerivAt
      (fun s ↦ kpRedMat N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb i j) _ xm₁ := fun i j ↦
    kpRedMat_entry_hasDerivAt (x₁ := fun _ ↦ x₁) (xm₁ := fun s ↦ s) (ta := fun _ ↦ ta)
      (tb := fun _ ↦ tb) i j (kpXi_hasDerivAt_xm₁ _ _ _ _ _ _ _ _)
      (kpXiBar_hasDerivAt_xm₁ _ _ _ _ _ _ _ _)
  refine deriv_det_eq_mul_of_entry_deriv _ rfl
    (fun i j ↦ (hdta i j).differentiableAt) (fun i j ↦ (hdxm i j).differentiableAt) fun i j ↦ ?_
  rw [(hdta i j).deriv, (hdxm i j).deriv]
  have := hp i; have := hpBar i; have := hpa i; have := hpBa i
  have h5 : a - b ≠ 0 := fun hab ↦ by
    have hm := hred i; rw [hab, mul_zero] at hm; exact mul_ne_zero (hpb i) (hpBb i) hm
  have hpoly :
      (p i + pBar i) * ((a - b) * (p i * pBar i) + b * (p i - a) * (pBar i + a)) = 0 := by
    linear_combination a * (p i + pBar i) * hred i
  rw [show 1 / (p i - a) + 1 / (pBar i + a) = (-b / (a - b)) * (1 / p i + 1 / pBar i) by
    field_simp; linear_combination hpoly]
  ring

end DimensionReduction

/-! ### 4. Complex conjugate reduction and Theorem 2 (Multi-dark soliton solutions) -/

section MultiDarkTheorem

/-- Equivalence between `DarkConstraint σ ρ₁ ρ₂ α p` and the KP reduction condition
`(p - b)(p^* + b) = b(a - b)` for `a = i α`, `b = i α (1 + σ ρ₁ ρ₂)` when `σ = ±1`. -/
theorem darkConstraint_iff_kpReduction {σ ρ₁ ρ₂ α : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : ℂ) :
    DarkConstraint σ ρ₁ ρ₂ α p ↔
      (p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
        (star p + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) =
        (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
          (I * (α : ℂ) - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) := by
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrhs : (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
      (I * (α : ℂ) - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) =
      (α : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ) * ((σ : ℂ) + (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by
    calc _ = -I ^ 2 * (α : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ) *
            ((σ : ℂ) + (σ : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by ring
      _ = _ := by rw [I_sq, hσ2]; ring
  rw [DarkConstraint_iff, hrhs]

private lemma kpXi_multiDark (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : ℂ) (x t : ℝ) :
    kpXi p (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) ξ₀
      ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      multiDarkXi σ ρ₁ ρ₂ α p ξ₀ x t := by
  simp only [kpXi_apply, multiDarkXi_apply, ofReal_zero, mul_zero, add_zero]; push_cast; ring

private lemma kpXiBar_multiDark (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : ℂ) (x t : ℝ) :
    kpXiBar (star p) (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
      (star ξ₀) ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      star (multiDarkXi σ ρ₁ ρ₂ α p ξ₀ x t) := by
  change kpXiBar ((starRingEnd ℂ) p) _ _ ((starRingEnd ℂ) ξ₀) _ _ _ _ = (starRingEnd ℂ) _
  simp only [kpXiBar_apply, multiDarkXi_apply, map_add, map_sub, map_mul, map_div₀, map_one,
    ofReal_zero, mul_zero, add_zero, conj_ofReal]
  push_cast; ring

private lemma kpTau_multiDark_entry (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ pBar ξBar₀ : ℂ) (n k l : ℤ)
    (x t : ℝ) :
    kpPhi p (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) ξ₀ n k l
        ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 *
      kpPsi (star pBar) (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
        (star ξBar₀) n k l ((ρ₂ / (α * ρ₁)) * x)
        (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      (p ^ n * (p - I * (α : ℂ)) ^ k *
        (p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) ^ l) *
      ((-1 / star pBar) ^ n * (-1 / (star pBar + I * (α : ℂ))) ^ k *
        (-1 / (star pBar + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) ^ l) *
      Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p ξ₀ x t +
        star (multiDarkXi σ ρ₁ ρ₂ α pBar ξBar₀ x t)) := by
  simp only [kpPhi_apply, kpPsi_apply, kpXi_multiDark, kpXiBar_multiDark, Complex.exp_add]; ring

private lemma star_sub_imag_ne_zero {z a : ℂ} (ha : star a = -a) (hza : z - a ≠ 0) :
    star z + a ≠ 0 := by
  have hc : star (z - a) = star z + a := by
    change (starRingEnd ℂ) _ = _; simp only [map_sub, ← Complex.star_def, ha]; ring
  rw [← hc]; exact star_ne_zero.mpr hza

/-- Identification of `kpTau_{0,0,0}` with `multiDarkF`. -/
theorem kpTau_eq_multiDarkF (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j))
      (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
      0 0 0 ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t := by
  rw [kpTau_def, multiDarkF_def]; refine congrArg Matrix.det ?_; ext i j
  dsimp only [Matrix.of_apply]; rw [mul_assoc, kpTau_multiDark_entry]
  simp only [_root_.zpow_zero, one_mul, mul_one]

/-- Identification of `kpTau_{-1,0,0}` with `multiDarkFStar`. -/
theorem kpTau_eq_multiDarkFStar (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (p ξ₀ : Fin N → ℂ) (hp : ∀ i, p i ≠ 0) (x t : ℝ) :
    kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j))
      (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
      (-1) 0 0 ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      multiDarkFStar N σ ρ₁ ρ₂ α p ξ₀ x t := by
  rw [kpTau_def, multiDarkFStar_def]; refine congrArg Matrix.det ?_; ext i j
  dsimp only [Matrix.of_apply]; rw [mul_assoc, kpTau_multiDark_entry]
  simp only [_root_.zpow_neg_one, _root_.zpow_zero, mul_one]
  have := hp i; have : star (p j) ≠ 0 := star_ne_zero.mpr (hp j)
  rw [← mul_assoc, show (I * p i / (p i + star (p j))) * ((p i)⁻¹ * (-1 / star (p j))⁻¹) =
    -(I * star (p j) / (p i + star (p j))) by field_simp]; ring

/-- Identification of `kpTau_{-1,1,0}` with `multiDarkG`. -/
theorem kpTau_eq_multiDarkG (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (p ξ₀ : Fin N → ℂ) (hp : ∀ i, p i ≠ 0) (hpa : ∀ i, p i - I * (α : ℂ) ≠ 0) (x t : ℝ) :
    kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j))
      (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
      (-1) 1 0 ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      multiDarkG N σ ρ₁ ρ₂ α p ξ₀ x t := by
  rw [kpTau_def, multiDarkG_def]; refine congrArg Matrix.det ?_; ext i j
  dsimp only [Matrix.of_apply]; rw [mul_assoc, kpTau_multiDark_entry]
  simp only [_root_.zpow_neg_one, _root_.zpow_one, _root_.zpow_zero, mul_one]
  have := hp i; have : star (p j) ≠ 0 := star_ne_zero.mpr (hp j)
  have := star_sub_imag_ne_zero
    (by change (starRingEnd ℂ) _ = _; simp [conj_I, conj_ofReal]) (hpa j)
  rw [← mul_assoc, show (I * p i / (p i + star (p j))) * ((p i)⁻¹ * (p i - I * (α : ℂ)) *
      ((-1 / star (p j))⁻¹ * (-1 / (star (p j) + I * (α : ℂ))))) =
    (-I * star (p j) / (p i + star (p j))) *
      (-(p i - I * (α : ℂ)) / (star (p j) + I * (α : ℂ))) by field_simp]

/-- Identification of `kpTau_{-1,0,1}` with `multiDarkH`. -/
theorem kpTau_eq_multiDarkH (N : ℕ) (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin N → ℂ) (hp : ∀ i, p i ≠ 0)
    (hpb : ∀ i, p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) ≠ 0) (x t : ℝ) :
    kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j))
      (I * (α : ℂ)) (I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
      (-1) 0 1 ((ρ₂ / (α * ρ₁)) * x) (-(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂) * t) 0 0 =
      multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x t := by
  rw [kpTau_def, multiDarkH_def]; refine congrArg Matrix.det ?_; ext i j
  dsimp only [Matrix.of_apply]; rw [mul_assoc, kpTau_multiDark_entry]
  simp only [_root_.zpow_neg_one, _root_.zpow_zero, _root_.zpow_one, mul_one]
  let b : ℂ := I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))
  have := hp i; have : star (p j) ≠ 0 := star_ne_zero.mpr (hp j)
  have := star_sub_imag_ne_zero
    (by change (starRingEnd ℂ) _ = _; simp [conj_I, conj_ofReal]) (hpb j)
  rw [← mul_assoc, show (I * p i / (p i + star (p j))) * ((p i)⁻¹ * (p i - b) *
      ((-1 / star (p j))⁻¹ * (-1 / (star (p j) + b)))) =
    (-I * star (p j) / (p i + star (p j))) * (-(p i - b) / (star (p j) + b)) by field_simp]

private lemma star_kpTau_eq_of_coeff (N : ℕ) (p ξ₀ : Fin N → ℂ) (a b : ℂ)
    (n₁ k₁ l₁ n₂ k₂ l₂ : ℤ) (x₁ xm₁ : ℝ)
    (hcoeff : ∀ i j,
      star ((I * p j / (p j + star (p i))) * (p j ^ n₁ * (p j - a) ^ k₁ * (p j - b) ^ l₁) *
        ((-1 / star (p i)) ^ n₁ * (-1 / (star (p i) + a)) ^ k₁ *
          (-1 / (star (p i) + b)) ^ l₁)) =
      (I * p i / (p i + star (p j))) * (p i ^ n₂ * (p i - a) ^ k₂ * (p i - b) ^ l₂) *
        ((-1 / star (p j)) ^ n₂ * (-1 / (star (p j) + a)) ^ k₂ *
          (-1 / (star (p j) + b)) ^ l₂)) :
    star (kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b n₁ k₁ l₁ x₁ xm₁ 0 0) =
      kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b n₂ k₂ l₂ x₁ xm₁ 0 0 := by
  have hstar_xi : ∀ j, star (kpXi (p j) a b (ξ₀ j) x₁ xm₁ 0 0) =
      kpXiBar (star (p j)) a b (star (ξ₀ j)) x₁ xm₁ 0 0 := fun j ↦ by
    change (starRingEnd ℂ) (kpXi _ _ _ _ _ _ _ _) = _
    simp only [kpXi_apply, kpXiBar_apply, map_add, map_mul, map_div₀, map_one, ofReal_zero,
      mul_zero, add_zero, conj_ofReal, ← Complex.star_def]
  have hstar_exp : ∀ i j,
      star (Complex.exp (kpXi (p j) a b (ξ₀ j) x₁ xm₁ 0 0) *
        Complex.exp (kpXiBar (star (p i)) a b (star (ξ₀ i)) x₁ xm₁ 0 0)) =
      Complex.exp (kpXi (p i) a b (ξ₀ i) x₁ xm₁ 0 0) *
        Complex.exp (kpXiBar (star (p j)) a b (star (ξ₀ j)) x₁ xm₁ 0 0) := fun i j ↦ by
    change (starRingEnd ℂ) _ = _; rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    change Complex.exp (star _) * Complex.exp (star _) = _
    rw [hstar_xi j, ← hstar_xi i, star_star, mul_comm]
  rw [kpTau_eq_det_kpMat, kpTau_eq_det_kpMat, star_det_eq_det_conjTranspose]
  refine congrArg Matrix.det ?_; ext i j
  simp only [conjTranspose_apply, kpMat_apply, kpPhi_apply, kpPsi_apply, star_add]
  rw [show star (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 by
    by_cases hij : i = j <;> simp [hij, eq_comm]]; congr 1
  rw [show star ((I * p j / (p j + star (p i))) * (p j ^ n₁ * (p j - a) ^ k₁ * (p j - b) ^ l₁ *
        Complex.exp (kpXi (p j) a b (ξ₀ j) x₁ xm₁ 0 0)) *
      ((-1 / star (p i)) ^ n₁ * (-1 / (star (p i) + a)) ^ k₁ * (-1 / (star (p i) + b)) ^ l₁ *
        Complex.exp (kpXiBar (star (p i)) a b (star (ξ₀ i)) x₁ xm₁ 0 0))) =
      star ((I * p j / (p j + star (p i))) * (p j ^ n₁ * (p j - a) ^ k₁ * (p j - b) ^ l₁) *
        ((-1 / star (p i)) ^ n₁ * (-1 / (star (p i) + a)) ^ k₁ *
          (-1 / (star (p i) + b)) ^ l₁)) *
      star (Complex.exp (kpXi (p j) a b (ξ₀ j) x₁ xm₁ 0 0) *
        Complex.exp (kpXiBar (star (p i)) a b (star (ξ₀ i)) x₁ xm₁ 0 0)) by
    simp only [star_mul]; ring, hcoeff i j, hstar_exp i j]; ring

/-- Complex conjugate reduction identities:
when `a` and `b` are pure imaginary (`star a = -a`, `star b = -b`), `pBar = star ∘ p`, and
`ξBar₀ = star ∘ ξ₀`, we have `τ_{-1,0,0} = τ_{0,0,0}^*`, `τ_{-1,1,0}^* = τ_{0,-1,0}`, and
`τ_{-1,0,1}^* = τ_{0,0,-1}`. -/
theorem kpTau_conj_reduction (N : ℕ) (p ξ₀ : Fin N → ℂ) (a b : ℂ)
    (ha_im : star a = -a) (hb_im : star b = -b)
    (hp : ∀ i, p i ≠ 0) (hpa : ∀ i, p i - a ≠ 0) (hpb : ∀ i, p i - b ≠ 0)
    (x₁ xm₁ : ℝ) :
    kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b (-1) 0 0 x₁ xm₁ 0 0 =
      star (kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b 0 0 0 x₁ xm₁ 0 0) ∧
    star (kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b (-1) 1 0 x₁ xm₁ 0 0) =
      kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b 0 (-1) 0 x₁ xm₁ 0 0 ∧
    star (kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b (-1) 0 1 x₁ xm₁ 0 0) =
      kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b 0 0 (-1) x₁ xm₁ 0 0 := by
  have hk : ∀ (a' b' : ℂ), star a' = -a' → (∀ i, p i - a' ≠ 0) →
      star (kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a' b' (-1) 1 0 x₁ xm₁ 0 0) =
      kpTau N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a' b' 0 (-1) 0 x₁ xm₁ 0 0 :=
    fun a' b' ha' hpa' ↦ star_kpTau_eq_of_coeff N p ξ₀ a' b' (-1) 1 0 0 (-1) 0 x₁ xm₁ fun i j ↦ by
      have := hp i; have : star (p j) ≠ 0 := star_ne_zero.mpr (hp j); have := hpa' i
      have := star_sub_imag_ne_zero ha' (hpa' j)
      simp only [_root_.zpow_zero, _root_.zpow_neg_one, _root_.zpow_one, one_mul, mul_one]
      change (starRingEnd ℂ) _ = _
      simp only [map_mul, map_div₀, map_add, map_sub, map_inv₀, map_neg, map_one, conj_I,
        ← Complex.star_def, star_star, ha', sub_neg_eq_add, ← sub_eq_add_neg]
      rw [div_eq_mul_inv (-I * star (p j)), div_eq_mul_inv (I * p i), add_comm (star (p j)) (p i)]
      have hnum : (-I * star (p j)) * ((star (p j))⁻¹ * (star (p j) + a')) *
          ((-1 / p i)⁻¹ * (-1 / (p i - a'))) =
          (I * p i) * (p i - a')⁻¹ * (-1 / (star (p j) + a'))⁻¹ := by field_simp
      linear_combination (p i + star (p j))⁻¹ * hnum
  refine ⟨?_, hk a b ha_im hpa, ?_⟩
  · refine (star_kpTau_eq_of_coeff N p ξ₀ a b 0 0 0 (-1) 0 0 x₁ xm₁ fun i j ↦ ?_).symm
    have := hp i; have : star (p j) ≠ 0 := star_ne_zero.mpr (hp j)
    simp only [_root_.zpow_zero, _root_.zpow_neg_one, mul_one]; change (starRingEnd ℂ) _ = _
    simp only [map_div₀, map_mul, map_add, conj_I, ← Complex.star_def, star_star]
    rw [div_eq_mul_inv (-I * star (p j)), div_eq_mul_inv (I * p i), add_comm (star (p j)) (p i)]
    have hnum : -I * star (p j) = I * p i * (p i)⁻¹ * (-1 / star (p j))⁻¹ := by field_simp
    linear_combination (p i + star (p j))⁻¹ * hnum
  · have h3 := hk b a hb_im hpb
    rwa [kpTau_swap_ab N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b (-1) 0 1 x₁ xm₁ 0 0,
      kpTau_swap_ab N p (fun j ↦ star (p j)) ξ₀ (fun j ↦ star (ξ₀ j)) a b 0 0 (-1) x₁ xm₁ 0 0]
      at h3

/-- Complex-conjugate identity `multiDarkFStar = star (multiDarkF)` for multi-dark soliton
determinants. -/
theorem multiDarkFStar_eq_star_multiDarkF (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiDarkFStar N σ ρ₁ ρ₂ α p ξ₀ x t = star (multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t) := by
  rw [multiDarkFStar_def, multiDarkF_def, star_det_eq_det_conjTranspose]
  refine congrArg Matrix.det ?_; ext i j
  simp only [conjTranspose_apply, Matrix.of_apply, star_add]
  rw [show (if i = j then (1 : ℂ) else 0) = star (if j = i then (1 : ℂ) else 0) by
    by_cases hij : i = j <;> simp [hij, eq_comm], sub_eq_add_neg]; congr 1
  change -(_) = (starRingEnd ℂ) _
  simp only [map_mul, map_div₀, conj_I, ← Complex.exp_conj, map_add,
    ← Complex.star_def, star_star]
  rw [add_comm (star (p j)) (p i), add_comm (star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))]
  ring

private lemma kpTau_hasDerivAt_x₁ {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    DifferentiableAt ℝ (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l s xm₁ ta tb) x₁ := by
  simp_rw [kpTau_eq_det_kpMat]
  exact differentiableAt_det_of_entries fun i j ↦
    (kpMat_hasDerivAt_x₁ hp hpp n k l x₁ xm₁ ta tb i j).differentiableAt

private lemma kpTau_hasDerivAt_xm₁ {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    DifferentiableAt ℝ (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb) xm₁ := by
  simp_rw [kpTau_eq_det_kpMat]
  exact differentiableAt_det_of_entries fun i j ↦
    (kpMat_hasDerivAt_xm₁ hp hpBar hpp n k l x₁ xm₁ ta tb i j).differentiableAt

private lemma deriv_comp_mul_left {f : ℝ → ℂ} {c x : ℝ} (hf : DifferentiableAt ℝ f (c * x)) :
    deriv (fun s ↦ f (c * s)) x = (c : ℂ) * deriv f (c * x) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, Complex.real_smul] using ((hf.hasDerivAt).scomp x hlin).deriv

private lemma multiDark_differentiableAt (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (p ξ₀ : Fin N → ℂ) (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0)
    (hpa : ∀ i, p i - I * (α : ℂ) ≠ 0)
    (hpb : ∀ i, p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) ≠ 0) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ multiDarkF N σ ρ₁ ρ₂ α p ξ₀ s t) x ∧
    DifferentiableAt ℝ (fun s ↦ multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x s) t ∧
    DifferentiableAt ℝ (fun s ↦ multiDarkG N σ ρ₁ ρ₂ α p ξ₀ s t) x ∧
    DifferentiableAt ℝ (fun s ↦ multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x s) t := by
  let a : ℂ := I * (α : ℂ)
  let b : ℂ := I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))
  let c₁ : ℝ := ρ₂ / (α * ρ₁); let cm₁ : ℝ := -(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂)
  let pBar : Fin N → ℂ := fun j ↦ star (p j); let ξBar₀ : Fin N → ℂ := fun j ↦ star (ξ₀ j)
  have hlin_x : DifferentiableAt ℝ (fun s : ℝ ↦ c₁ * s) x :=
    ((hasDerivAt_id x).const_mul c₁).differentiableAt
  have hlin_t : DifferentiableAt ℝ (fun s : ℝ ↦ cm₁ * s) t :=
    ((hasDerivAt_id t).const_mul cm₁).differentiableAt
  have hpBar : ∀ j, pBar j ≠ 0 := fun j ↦ star_ne_zero.mpr (hp j)
  simp only [show ∀ s r, multiDarkF N σ ρ₁ ρ₂ α p ξ₀ s r =
      kpTau N p pBar ξ₀ ξBar₀ a b 0 0 0 (c₁ * s) (cm₁ * r) 0 0 from
      fun s r ↦ (kpTau_eq_multiDarkF N σ ρ₁ ρ₂ α p ξ₀ s r).symm,
    show ∀ s r, multiDarkG N σ ρ₁ ρ₂ α p ξ₀ s r =
      kpTau N p pBar ξ₀ ξBar₀ a b (-1) 1 0 (c₁ * s) (cm₁ * r) 0 0 from
      fun s r ↦ (kpTau_eq_multiDarkG N σ ρ₁ ρ₂ α p ξ₀ hp hpa s r).symm,
    show ∀ s r, multiDarkH N σ ρ₁ ρ₂ α p ξ₀ s r =
      kpTau N p pBar ξ₀ ξBar₀ a b (-1) 0 1 (c₁ * s) (cm₁ * r) 0 0 from
      fun s r ↦ (kpTau_eq_multiDarkH N σ ρ₁ ρ₂ α p ξ₀ hp hpb s r).symm]
  exact ⟨(kpTau_hasDerivAt_x₁ hp hpp 0 0 0 (c₁ * x) (cm₁ * t) 0 0).comp x hlin_x,
    (kpTau_hasDerivAt_xm₁ hp hpBar hpp 0 0 0 (c₁ * x) (cm₁ * t) 0 0).comp t hlin_t,
    (kpTau_hasDerivAt_x₁ hp hpp (-1) 1 0 (c₁ * x) (cm₁ * t) 0 0).comp x hlin_x,
    (kpTau_hasDerivAt_xm₁ hp hpBar hpp (-1) 0 1 (c₁ * x) (cm₁ * t) 0 0).comp t hlin_t⟩

/-- Multi-dark soliton determinants satisfy the NVBC bilinear system `IsMTDarkBilinear`. -/
theorem multiDark_isMTDarkBilinear (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (p ξ₀ : Fin N → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0)
    (hpa : ∀ i, p i - I * (α : ℂ) ≠ 0)
    (hpb : ∀ i, p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) ≠ 0)
    (hdc : ∀ i, DarkConstraint σ ρ₁ ρ₂ α (p i)) :
    IsMTDarkBilinear σ ρ₁ ρ₂
      (multiDarkF N σ ρ₁ ρ₂ α p ξ₀)
      (multiDarkG N σ ρ₁ ρ₂ α p ξ₀)
      (multiDarkH N σ ρ₁ ρ₂ α p ξ₀) := by
  cases N with
  | zero =>
    intro x t
    simp only [bilinearD₁_apply, bilinearD₂_apply, multiDarkF_def, multiDarkG_def,
      multiDarkH_def, Matrix.det_isEmpty, deriv_const']
    norm_num
  | succ m =>
    intro x t
    let a : ℂ := I * (α : ℂ)
    let b : ℂ := I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))
    let c₁ : ℝ := ρ₂ / (α * ρ₁); let cm₁ : ℝ := -(ρ₁ * α * (1 + σ * ρ₁ * ρ₂) / ρ₂)
    let pBar : Fin (m + 1) → ℂ := fun j ↦ star (p j)
    let ξBar₀ : Fin (m + 1) → ℂ := fun j ↦ star (ξ₀ j)
    let τ := kpTau (m + 1) p pBar ξ₀ ξBar₀ a b
    have ha_im : star a = -a := by
      change (starRingEnd ℂ) _ = _; simp only [a, map_mul, conj_I, conj_ofReal]; ring
    have hb_im : star b = -b := by
      change (starRingEnd ℂ) _ = _; simp only [b, map_mul, map_add, map_one, conj_I, conj_ofReal]
      ring
    have hpBar : ∀ j, pBar j ≠ 0 := fun j ↦ star_ne_zero.mpr (hp j)
    have hpBa : ∀ j, pBar j + a ≠ 0 := fun j ↦ star_sub_imag_ne_zero ha_im (hpa j)
    have hpBb : ∀ j, pBar j + b ≠ 0 := fun j ↦ star_sub_imag_ne_zero hb_im (hpb j)
    have hred : ∀ i, (p i - b) * (pBar i + b) = b * (a - b) := fun i ↦
      (darkConstraint_iff_kpReduction hσ (p i)).mp (hdc i)
    have hnonz_ba : b * (a - b) ≠ 0 := by rw [← hred 0]; exact mul_ne_zero (hpb 0) (hpBb 0)
    have hb_ne := left_ne_zero_of_mul hnonz_ba; have hab_ne := right_ne_zero_of_mul hnonz_ba
    have := ofReal_ne_zero.mpr hρ₁; have := ofReal_ne_zero.mpr hρ₂
    have := ofReal_ne_zero.mpr hα
    have ha_ne : a ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hα)
    have hf_eq : ∀ s r, multiDarkF (m + 1) σ ρ₁ ρ₂ α p ξ₀ s r = τ 0 0 0 (c₁ * s) (cm₁ * r) 0 0 :=
      fun s r ↦ (kpTau_eq_multiDarkF (m + 1) σ ρ₁ ρ₂ α p ξ₀ s r).symm
    have hg_eq : ∀ s r, multiDarkG (m + 1) σ ρ₁ ρ₂ α p ξ₀ s r =
        τ (-1) 1 0 (c₁ * s) (cm₁ * r) 0 0 :=
      fun s r ↦ (kpTau_eq_multiDarkG (m + 1) σ ρ₁ ρ₂ α p ξ₀ hp hpa s r).symm
    have hh_eq : ∀ s r, multiDarkH (m + 1) σ ρ₁ ρ₂ α p ξ₀ s r =
        τ (-1) 0 1 (c₁ * s) (cm₁ * r) 0 0 :=
      fun s r ↦ (kpTau_eq_multiDarkH (m + 1) σ ρ₁ ρ₂ α p ξ₀ hp hpb s r).symm
    have hfs_eq : ∀ s r, star (multiDarkF (m + 1) σ ρ₁ ρ₂ α p ξ₀ s r) =
        τ (-1) 0 0 (c₁ * s) (cm₁ * r) 0 0 := fun s r ↦ by
      rw [hf_eq]
      exact (kpTau_conj_reduction (m + 1) p ξ₀ a b ha_im hb_im hp hpa hpb
        (c₁ * s) (cm₁ * r)).1.symm
    let hx : ℝ := c₁ * x; let ht : ℝ := cm₁ * t
    have hdx : ∀ n k l, deriv (fun s ↦ τ n k l (c₁ * s) (cm₁ * t) 0 0) x =
        (c₁ : ℂ) * deriv (fun r ↦ τ n k l r ht 0 0) hx := fun n k l ↦
      deriv_comp_mul_left (f := fun r ↦ τ n k l r ht 0 0)
        (kpTau_hasDerivAt_x₁ hp hpp n k l hx ht 0 0)
    have hdt : ∀ n k l, deriv (fun s ↦ τ n k l (c₁ * x) (cm₁ * s) 0 0) t =
        (cm₁ : ℂ) * deriv (fun r ↦ τ n k l hx r 0 0) ht := fun n k l ↦
      deriv_comp_mul_left (f := fun r ↦ τ n k l hx r 0 0)
        (kpTau_hasDerivAt_xm₁ hp hpBar hpp n k l hx ht 0 0)
    have hgs_val : star (multiDarkG (m + 1) σ ρ₁ ρ₂ α p ξ₀ x t) = τ 0 (-1) 0 hx ht 0 0 := by
      rw [hg_eq]; exact (kpTau_conj_reduction (m + 1) p ξ₀ a b ha_im hb_im hp hpa hpb hx ht).2.1
    have hhs_val : star (multiDarkH (m + 1) σ ρ₁ ρ₂ α p ξ₀ x t) = τ 0 0 (-1) hx ht 0 0 := by
      rw [hh_eq]; exact (kpTau_conj_reduction (m + 1) p ξ₀ a b ha_im hb_im hp hpa hpb hx ht).2.2
    have hsh1 : τ 0 1 0 hx ht 0 0 = τ (-1) 0 1 hx ht 0 0 := by
      simpa using (kpTau_shift_kl (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpb hpBb
        hred 0 0 0 hx ht 0 0).symm
    have hsh2 : τ (-2) 0 1 hx ht 0 0 = τ (-1) 1 0 hx ht 0 0 := by
      simpa using kpTau_shift_kl (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpb hpBb
        hred (-1) 0 0 hx ht 0 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bilinearD₁_apply, hfs_eq]; simp only [hg_eq, hf_eq, hh_eq, hdx (-1) 1 0, hdx]
      have hkp := kpTau_bilinear1 (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpa hpBa (-1) 0 0
        hx ht 0 0
      simp only [neg_add_cancel, zero_add, bilinearD_apply] at hkp
      have hc : I * (c₁ : ℂ) * a = -((ρ₂ : ℂ) / (ρ₁ : ℂ)) := by
        simp only [c₁, a]; push_cast; field_simp; rw [I_sq]
      rw [← hsh1]
      linear_combination I * (c₁ : ℂ) * hkp -
        (τ (-1) 1 0 hx ht 0 0 * τ 0 0 0 hx ht 0 0 -
         τ 0 1 0 hx ht 0 0 * τ (-1) 0 0 hx ht 0 0) * hc
    · rw [bilinearD₁_apply]; simp only [hfs_eq, hhs_val]; simp only [hf_eq, hh_eq, hdx]
      have hkp := kpTau_bilinear4 (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpb hpBb (-1) 0 0
        hx ht 0 0
      simp only [neg_add_cancel, zero_add, zero_sub, bilinearD_apply,
        kpTau_deriv_tb (m + 1) p pBar ξ₀ ξBar₀ a b hpBar hpBa hpb hpBb hred 0 0 0 hx ht 0 0,
        kpTau_deriv_tb (m + 1) p pBar ξ₀ ξBar₀ a b hpBar hpBa hpb hpBb hred (-1) 0 0 hx ht 0 0]
        at hkp
      field_simp at hkp
      have hc : I * (c₁ : ℂ) * (a - b) = (σ : ℂ) * (ρ₂ : ℂ) ^ 2 := by
        simp only [c₁, a, b]; push_cast; field_simp; rw [I_sq]; ring
      linear_combination I * (c₁ : ℂ) * hkp +
        (τ 0 0 0 hx ht 0 0 * τ (-1) 0 0 hx ht 0 0 -
         τ (-1) 0 1 hx ht 0 0 * τ 0 0 (-1) hx ht 0 0) * hc
    · rw [bilinearD₂_apply]; simp only [hfs_eq]; simp only [hh_eq, hg_eq, hf_eq, hdt]
      have hkp := kpTau_bilinear2 (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpb hpBb (-1) 0 0
        hx ht 0 0
      simp only [zero_add, neg_add_cancel, show (-1 : ℤ) - 1 = -2 by ring,
        bilinearD_apply] at hkp
      have hc : I * (cm₁ : ℂ) = -((ρ₁ : ℂ) / (ρ₂ : ℂ)) * b := by
        simp only [cm₁, b]; push_cast; field_simp
      apply mul_left_cancel₀ hb_ne; rw [← hsh2]
      linear_combination I * (cm₁ : ℂ) * hkp -
        (τ (-1) 0 1 hx ht 0 0 * τ (-1) 0 0 hx ht 0 0 -
         τ (-2) 0 1 hx ht 0 0 * τ 0 0 0 hx ht 0 0) * hc
    · rw [bilinearD₂_apply]; simp only [hfs_eq, hgs_val]; simp only [hf_eq, hg_eq, hdt]
      have hkp := kpTau_bilinear3 (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpa hpBa (-1) 0 0
        hx ht 0 0
      simp only [neg_add_cancel, zero_sub, zero_add, bilinearD_apply,
        kpTau_deriv_ta (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpb hpBb hred
          0 0 0 hx ht 0 0,
        kpTau_deriv_ta (m + 1) p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpb hpBb hred
          (-1) 0 0 hx ht 0 0] at hkp
      field_simp at hkp
      have hc : I * (cm₁ : ℂ) * (a - b) = (σ : ℂ) * (ρ₁ : ℂ) ^ 2 * (a * b) := by
        simp only [cm₁, a, b]; push_cast; field_simp; ring
      apply mul_left_cancel₀ (mul_ne_zero ha_ne hb_ne)
      linear_combination I * (cm₁ : ℂ) * hkp +
        (τ (-1) 0 0 hx ht 0 0 * τ 0 0 0 hx ht 0 0 -
         τ (-1) 1 0 hx ht 0 0 * τ 0 (-1) 0 hx ht 0 0) * hc

/-- **Theorem 2** (`\label{multi-dark-sol-theorem-01}`--`\label{constraint-condition}`):
Under `σ = ±1`, nonvanishing background amplitudes `ρ₁, ρ₂ ≠ 0`, `α ≠ 0`, nonvanishing spectral
denominators, `DarkConstraint σ ρ₁ ρ₂ α (p i)`, and nonvanishing `multiDarkF`, the multi-dark
expressions `(multiDarkU, multiDarkV)` solve the massive Thirring model `IsMTSolution σ`. -/
theorem theorem2_multi_dark_soliton (N : ℕ) (σ ρ₁ ρ₂ α : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (p ξ₀ : Fin N → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0)
    (hpa : ∀ i, p i - I * (α : ℂ) ≠ 0)
    (hpb : ∀ i, p i - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) ≠ 0)
    (hdc : ∀ i, DarkConstraint σ ρ₁ ρ₂ α (p i))
    (hf0 : ∀ x t, multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t ≠ 0) :
    IsMTSolution σ (multiDarkU N σ ρ₁ ρ₂ α p ξ₀) (multiDarkV N σ ρ₁ ρ₂ α p ξ₀) := by
  have hdiff := fun x t ↦ multiDark_differentiableAt N σ ρ₁ ρ₂ α p ξ₀ hp hpp hpa hpb x t
  have hsol := proposition2_mt_dark_bilinearization hρ₁ hρ₂
    (fun x t ↦ (hdiff x t).1) (fun x t ↦ (hdiff x t).2.1)
    (fun x t ↦ (hdiff x t).2.2.1) (fun x t ↦ (hdiff x t).2.2.2) hf0
    (multiDark_isMTDarkBilinear N σ ρ₁ ρ₂ α hσ hρ₁ hρ₂ hα p ξ₀ hp hpp hpa hpb hdc)
  rwa [show (fun x t ↦ (ρ₁ : ℂ) * (multiDarkG N σ ρ₁ ρ₂ α p ξ₀ x t /
      star (multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t)) * multiDarkPhase σ ρ₁ ρ₂ x t) =
      multiDarkU N σ ρ₁ ρ₂ α p ξ₀ from by
        ext x t; rw [multiDarkU_apply, multiDarkFStar_eq_star_multiDarkF],
    show (fun x t ↦ (ρ₂ : ℂ) * (multiDarkH N σ ρ₁ ρ₂ α p ξ₀ x t /
      multiDarkF N σ ρ₁ ρ₂ α p ξ₀ x t) * multiDarkPhase σ ρ₁ ρ₂ x t) =
      multiDarkV N σ ρ₁ ρ₂ α p ξ₀ from rfl] at hsol

/-- Explicit non-vacuity witness for `theorem2_multi_dark_soliton`
(`N = 1`, `σ = ρ₁ = ρ₂ = α = 1`, `p₀ = √2 + 2i`, `ξ₀ = 0`): all spectral and nonvanishing
hypotheses hold and `(u, v)` is a genuine `1`-dark soliton solution of `IsMTSolution 1`. -/
theorem theorem2_nonvacuous_one_dark :
    let p₀ : ℂ := (Real.sqrt 2 : ℂ) + 2 * I
    ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
    (1 : ℝ) ≠ 0 ∧
    (∀ _ : Fin 1, p₀ ≠ 0) ∧
    (∀ _ _ : Fin 1, p₀ + star p₀ ≠ 0) ∧
    (∀ _ : Fin 1, p₀ - I * ((1 : ℝ) : ℂ) ≠ 0) ∧
    (∀ _ : Fin 1, p₀ - I * ((1 : ℝ) : ℂ) *
      (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) ≠ 0) ∧
    (∀ _ : Fin 1, DarkConstraint 1 1 1 1 p₀) ∧
    (∀ x t : ℝ, multiDarkF 1 1 1 1 1 (fun _ ↦ p₀) (fun _ ↦ 0) x t ≠ 0) ∧
    IsMTSolution 1 (multiDarkU 1 1 1 1 1 (fun _ ↦ p₀) (fun _ ↦ 0))
      (multiDarkV 1 1 1 1 1 (fun _ ↦ p₀) (fun _ ↦ 0)) := by
  intro p₀
  have hp_star : star p₀ = (Real.sqrt 2 : ℂ) - 2 * I := by
    change (starRingEnd ℂ) _ = _
    simp only [p₀, map_add, map_mul, map_ofNat, conj_ofReal, conj_I]; ring
  have hp : ∀ _ : Fin 1, p₀ ≠ 0 := fun _ h ↦ by
    have him := congrArg Complex.im h; simp [p₀] at him
  have hpp : ∀ _ _ : Fin 1, p₀ + star p₀ ≠ 0 := fun _ _ h ↦ by
    have hre := congrArg Complex.re h; simp [p₀] at hre
  have hpa : ∀ _ : Fin 1, p₀ - I * ((1 : ℝ) : ℂ) ≠ 0 := fun _ h ↦ by
    have him := congrArg Complex.im h; simp [p₀] at him; linarith
  have hpb : ∀ _ : Fin 1, p₀ - I * ((1 : ℝ) : ℂ) *
      (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) ≠ 0 := fun _ h ↦ by
    have hre := congrArg Complex.re h; simp [p₀] at hre
  have hdc : ∀ _ : Fin 1, DarkConstraint 1 1 1 1 p₀ := fun _ ↦ by
    rw [DarkConstraint_iff, hp_star]
    simp only [p₀, ofReal_one]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    linear_combination hsq
  have hf0 : ∀ x t : ℝ, multiDarkF 1 1 1 1 1 (fun _ ↦ p₀) (fun _ ↦ 0) x t ≠ 0 := fun x t h ↦ by
    rw [multiDarkF_def, Matrix.det_unique] at h; simp only [Matrix.of_apply, ↓reduceIte] at h
    let ξ := multiDarkXi 1 1 1 1 p₀ 0 x t
    have hexp : Complex.exp (ξ + star ξ) = ((Real.exp (2 * ξ.re) : ℝ) : ℂ) := by
      rw [show ξ + star ξ = ((2 * ξ.re : ℝ) : ℂ) by
        change ξ + (starRingEnd ℂ) ξ = _; rw [Complex.add_conj], ← Complex.ofReal_exp]
    have hcoef : I * p₀ / (p₀ + star p₀) =
        ((-(Real.sqrt 2)⁻¹ : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
      rw [hp_star]; dsimp [p₀]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    change 1 + (I * p₀ / (p₀ + star p₀)) * Complex.exp (ξ + star ξ) = 0 at h
    rw [hcoef, hexp] at h
    have him := congrArg Complex.im h
    simp only [add_im, one_im, zero_add, zero_im, mul_im, ofReal_im, mul_zero, add_zero,
      ofReal_re, I_im, mul_one, I_re] at him
    linarith [Real.exp_pos (2 * ξ.re)]
  exact ⟨Or.inl rfl, one_ne_zero, hp, hpp, hpa, hpb, hdc, hf0,
    theorem2_multi_dark_soliton 1 1 1 1 1 (Or.inl rfl) one_ne_zero one_ne_zero one_ne_zero
      (fun _ ↦ p₀) (fun _ ↦ 0) hp hpp hpa hpb hdc hf0⟩

end MultiDarkTheorem

end Papers.arxiv_2111_05718
