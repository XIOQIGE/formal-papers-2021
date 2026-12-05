module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.FoxH.Generalized
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import Papers.arxiv_2110_08707.ShiftedExpMellin
public import Papers.arxiv_2110_08707.SystemModel

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Upper Incomplete Fox's H-Function and Secrecy-Outage Mellin Identities

This module formalizes the generalized upper incomplete Fox's $H$-function expressions and
connects them directly to shifted-exponential Mellin transforms and secrecy outage probabilities
from Section III.B of `arXiv:2110.08707v1` (*Novel Secret-Key-Assisted Schemes for Secure
MISOME-OFDM Systems* by M. Marzban, A. El Shafie, and N. Al-Dhahir), built on the canonical
`Complex.upperIncompleteFoxH` and `Complex.generalizedFoxHY` carriers from
`PaperLib.Analysis.SpecialFunctions.FoxH.Generalized`.

## Main declarations

* `productShiftedExpFoxHPDF`, `eveSumRateFoxHPDF`, `eveSumRateSopFoxH`: Eq. (16) product PDF,
  repaired Eq. (17) Eve sum-rate PDF (with $(N + N_{\mathrm{cp}})$ scaling), and repaired
  Eq. (19) SOP expression (with $(N + N_{\mathrm{cp}})$ scaling and upper order $p = 1$)
  defined via `Complex.upperIncompleteFoxH` along $\mathrm{Re}(s) = c > 0$.
* `upperIncompleteFoxH_eq_foxH_zero`: exact reduction of `Complex.upperIncompleteFoxH` to
  `Complex.foxH` at contour `-c` when all threshold offsets vanish.
* `eveSumRateFoxHPDF_eq_mul_productShiftedExpFoxHPDF`: exact Jacobian change-of-variables
  identity connecting Eq. (17) at contour `c` to Eq. (16) at shifted contour `c + 1`.
* `upperIncompleteFoxHKernel_eveSumRateSopFoxH`, `eveSumRateSopFoxH_eq_zero_of_nonpos`:
  Mellin--Barnes kernel identity inserting the $s^{-1} = \Gamma(s) / \Gamma(1 + s)$
  tail-integration factor for $c > 0$ (Eq. (17) → Eq. (19)), and contour degeneracy for $c \le 0$.
* `productShiftedExpFoxHPDF_integrand_eq_mellin`, `eveSumRateFoxHPDF_integrand_eq_mellin`: exact
  $n = 1$ integrand identifications with `mellin (fun u ↦ (shiftedExpPDF γ₀ u : ℂ))`.
* `productShiftedExpFoxHPDF_integrand_integrable`, `eveSumRateFoxHPDF_integrand_integrable`,
  `eveSumRateSopFoxH_integrand_integrable`: $L^1$ vertical-contour integrability for
  Eqs. (16)--(17) ($2 \le n$) and Eq. (19) ($1 \le n$).
* `integral_Ioi_eveSumRateFoxHPDF_eq_eveSumRateSopFoxH`: Fubini + fundamental theorem of
  calculus derivation of Eq. (19) from Eq. (18) for all $N_{\mathrm{data}} \ge 2$ and $c > 0$.
* `eveSumRateSopFoxH_n_one_eq`, `eveSumRateSopFoxH_n_one_eq_expMeasure_tail`,
  `eveSumRateSopFoxH_n_one_eq_subchannelRate_sop`: exact $n = 1$ evaluation via
  `mellinInv_mellin_eq`, proving equality with `expMeasure_one_shifted_tail` and the exact
  Eve sub-channel outage probability $\mathbb{P}(R_{\mathrm{AE}}^0 > \mathcal{R}_{\mathrm{th}})$.
* `singleEveSumRate_sop_eq_one_sub_foxHY`, `singleEveSumRate_sop_stdExp_eq_one_sub_foxHY`:
  all-$n$ ($n \ge 1$) exact probability-space secrecy outage identity via
  `Complex.prob_prod_one_add_exp_lt_eq_foxHY` and `Complex.generalizedFoxHY`.

## Source correspondence

* `main.tex`: Section III.B, Eqs. (16)--(19).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_08707/README.md` for the omitted
$(N + N_{\mathrm{cp}})$ block-length exponent in Eqs. (17) and (19) (`main.tex:787, 803`) and
the order $\mathcal{H}_{0, N_{\mathrm{data}} + 1}^{N_{\mathrm{data}} + 1, 0}$ (instead of
$p = 1$) in Eq. (19) (`main.tex:803`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2110_08707

private lemma integral_Ioi_max_eq_upperIncompleteGamma (w : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hdom : 0 < w.re ∨ 0 < x) :
    (∫ t in Set.Ioi (max x 0), (t : ℂ) ^ (w - 1) * Complex.exp (-t)) =
      Complex.upperIncompleteGamma w x := by
  rw [max_eq_left hx, Complex.upperIncompleteGamma_eq_integral hx hdom]

private lemma upperIncompleteFoxHKernel_zero_right (n : ℕ) (b : Fin n → ℂ × ℝ × ℝ) (s : ℂ) :
    Complex.upperIncompleteFoxHKernel n 0 Fin.elim0 b s =
      ∏ d : Fin n, ∫ t in Set.Ioi (max (b d).2.2 0),
        (t : ℂ) ^ (((b d).1 + ((b d).2.1 : ℂ) * s) - 1) * Complex.exp (-t) := by
  rw [Complex.upperIncompleteFoxHKernel_def]
  have hf3 : Finset.univ.filter (fun j : Fin n ↦ n ≤ (j : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun j _ ↦ not_le.mpr j.isLt
  simp [hf3]

/-- Exact reduction of `Complex.upperIncompleteFoxH` to `Complex.foxH` at contour `-c` when all
threshold offsets $\mu_i = 0$ and $\nu_j = 0$ vanish and all Gamma arguments lie in the open
right half-plane $\mathrm{Re}(\cdot) > 0$ along $\mathrm{Re}(s) = c$. -/
theorem upperIncompleteFoxH_eq_foxH_zero (p q m n : ℕ) (a : Fin p → ℂ × ℝ)
    (b : Fin q → ℂ × ℝ) (c : ℝ) (z : ℂ)
    (ha1 : ∀ i : Fin p, (i : ℕ) < n → 0 < (1 - (a i).1).re - (a i).2 * c)
    (ha2 : ∀ i : Fin p, n ≤ (i : ℕ) → 0 < (a i).1.re + (a i).2 * c)
    (hb1 : ∀ j : Fin q, (j : ℕ) < m → 0 < (b j).1.re + (b j).2 * c)
    (hb2 : ∀ j : Fin q, m ≤ (j : ℕ) → 0 < (1 - (b j).1).re - (b j).2 * c) :
    Complex.upperIncompleteFoxH m n
      (fun i ↦ ((a i).1, (a i).2, 0)) (fun j ↦ ((b j).1, (b j).2, 0)) c z =
      Complex.foxH p q m n a b (-c) z := by
  rw [Complex.upperIncompleteFoxH_def, Complex.foxH_def, one_div]
  congr 1
  have hneg := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.upperIncompleteFoxHKernel m n
      (fun i ↦ ((a i).1, (a i).2, 0)) (fun j ↦ ((b j).1, (b j).2, 0))
      ((c : ℂ) + t * Complex.I) * z ^ (-((c : ℂ) + t * Complex.I))) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  rw [← hneg]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hpow : z ^ (-((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I)) =
      z ^ (((-c : ℝ) : ℂ) + u * Complex.I) := by
    congr 1; push_cast; ring
  have hker :
      Complex.upperIncompleteFoxHKernel m n
        (fun i ↦ ((a i).1, (a i).2, 0)) (fun j ↦ ((b j).1, (b j).2, 0))
        ((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I) =
      Complex.mellinBarnesKernel p q m n a b (((-c : ℝ) : ℂ) + u * Complex.I) := by
    rw [Complex.upperIncompleteFoxHKernel_def, Complex.mellinBarnesKernel_def]
    refine congrArg₂ (· / ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' :
          0 < ((b j).1 + ((b j).2 : ℂ) * ((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I)).re := by
        simpa [Complex.add_re, Complex.mul_re] using hb1 j (Finset.mem_filter.mp hj).2
      rw [integral_Ioi_max_eq_upperIncompleteGamma _ le_rfl (Or.inl hj'),
        Complex.upperIncompleteGamma_zero_right hj']
      congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' :
          0 < (1 - (a i).1 - ((a i).2 : ℂ) * ((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I)).re := by
        simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using
          ha1 i (Finset.mem_filter.mp hi).2
      rw [integral_Ioi_max_eq_upperIncompleteGamma _ le_rfl (Or.inl hi'),
        Complex.upperIncompleteGamma_zero_right hi']
      congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' :
          0 < (1 - (b j).1 - ((b j).2 : ℂ) * ((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I)).re := by
        simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using
          hb2 j (Finset.mem_filter.mp hj).2
      rw [integral_Ioi_max_eq_upperIncompleteGamma _ le_rfl (Or.inl hj'),
        Complex.upperIncompleteGamma_zero_right hj']
      congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : 0 < ((a i).1 + ((a i).2 : ℂ) * ((c : ℂ) + ((-1 * u : ℝ) : ℂ) * Complex.I)).re := by
        simpa [Complex.add_re, Complex.mul_re] using ha2 i (Finset.mem_filter.mp hi).2
      rw [integral_Ioi_max_eq_upperIncompleteGamma _ le_rfl (Or.inl hi'),
        Complex.upperIncompleteGamma_zero_right hi']
      congr 1; push_cast; ring
  rw [hpow, hker]

/-- Product-of-shifted-exponentials PDF in Eq. (16) (`main.tex:779`) via
`Complex.upperIncompleteFoxH` along $\mathrm{Re}(s) = c > 0$. -/
@[expose] def productShiftedExpFoxHPDF (n : ℕ) (γ : Fin n → ℝ) (c y : ℝ) : ℂ :=
  ((∏ d : Fin n, (γ d)⁻¹ * Real.exp (γ d)⁻¹ : ℝ) : ℂ) *
    Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹)) c
      ((y / (∏ d : Fin n, γ d) : ℝ) : ℂ)

/-- Definitional unfolding for `productShiftedExpFoxHPDF`. -/
theorem productShiftedExpFoxHPDF_def (n : ℕ) (γ : Fin n → ℝ) (c y : ℝ) :
    productShiftedExpFoxHPDF n γ c y =
      ((∏ d : Fin n, (γ d)⁻¹ * Real.exp (γ d)⁻¹ : ℝ) : ℂ) *
        Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹)) c
          ((y / (∏ d : Fin n, γ d) : ℝ) : ℂ) :=
  rfl

/-- Eve's sum-rate PDF in Eq. (17) (`main.tex:787`, repaired with OFDM block length
`blockLen = N + N_cp` so `y = 2^(blockLen * r)` and Jacobian factor `blockLen * log 2`) via
`Complex.upperIncompleteFoxH` along $\mathrm{Re}(s) = c > 0$. -/
@[expose] def eveSumRateFoxHPDF (n : ℕ) (γ : Fin n → ℝ) (blockLen : ℕ) (c r : ℝ) : ℂ :=
  (((blockLen : ℝ) * Real.log 2 * ∏ d : Fin n, Real.exp (γ d)⁻¹ : ℝ) : ℂ) *
    Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) c
      (((2 : ℝ) ^ ((blockLen : ℝ) * r) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding for `eveSumRateFoxHPDF`. -/
theorem eveSumRateFoxHPDF_def (n : ℕ) (γ : Fin n → ℝ) (blockLen : ℕ) (c r : ℝ) :
    eveSumRateFoxHPDF n γ blockLen c r =
      (((blockLen : ℝ) * Real.log 2 * ∏ d : Fin n, Real.exp (γ d)⁻¹ : ℝ) : ℂ) *
        Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) c
          (((2 : ℝ) ^ ((blockLen : ℝ) * r) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Single-Eve secrecy outage tail probability expression in Eq. (19) (`main.tex:803`) via
`Complex.upperIncompleteFoxH` at threshold $\mathcal{R}_{\mathrm{th}}$, repaired with block-length
exponent $(N + N_{\mathrm{cp}}) \mathcal{R}_{\mathrm{th}}$ and upper order $p = 1$
along $\mathrm{Re}(s) = c > 0$. -/
@[expose] def eveSumRateSopFoxH (n : ℕ) (γ : Fin n → ℝ) (blockLen : ℕ) (c rTh : ℝ) : ℂ :=
  (∏ d : Fin n, Real.exp (γ d)⁻¹ : ℂ) *
    Complex.upperIncompleteFoxH (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
      (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹))) c
      (((2 : ℝ) ^ ((blockLen : ℝ) * rTh) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding for `eveSumRateSopFoxH`. -/
theorem eveSumRateSopFoxH_def (n : ℕ) (γ : Fin n → ℝ) (blockLen : ℕ) (c rTh : ℝ) :
    eveSumRateSopFoxH n γ blockLen c rTh =
      (∏ d : Fin n, Real.exp (γ d)⁻¹ : ℂ) *
        Complex.upperIncompleteFoxH (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
          (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹))) c
          (((2 : ℝ) ^ ((blockLen : ℝ) * rTh) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Exact Jacobian change-of-variables identity connecting Eve's sum-rate PDF (Eq. (17)) along
$\mathrm{Re}(s) = c$ to the product-of-shifted-exponentials PDF (Eq. (16)) along the shifted
contour $\mathrm{Re}(s) = c + 1$ at $y = 2^{(N + N_{\mathrm{cp}}) r}$ for all $n \ge 0$:
$$p_{R_{\mathrm{AE}}}(r) = (N + N_{\mathrm{cp}}) \ln 2 \cdot 2^{(N + N_{\mathrm{cp}}) r}\,
p_Y\!\left(2^{(N + N_{\mathrm{cp}}) r}\right).$$ -/
theorem eveSumRateFoxHPDF_eq_mul_productShiftedExpFoxHPDF (n : ℕ) {γ : Fin n → ℝ}
    (hγ : ∀ d, 0 < γ d) (blockLen : ℕ) (c r : ℝ) :
    eveSumRateFoxHPDF n γ blockLen c r =
      (((blockLen : ℝ) * Real.log 2 * (2 : ℝ) ^ ((blockLen : ℝ) * r) : ℝ) : ℂ) *
        productShiftedExpFoxHPDF n γ (c + 1) ((2 : ℝ) ^ ((blockLen : ℝ) * r)) := by
  let y : ℝ := (2 : ℝ) ^ ((blockLen : ℝ) * r)
  let A : ℝ := ∏ d : Fin n, (γ d)⁻¹
  let kappa : ℝ := ∏ d : Fin n, Real.exp (γ d)⁻¹
  have hy : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hA : 0 < A := Finset.prod_pos fun d _ ↦ inv_pos.mpr (hγ d)
  have hx : 0 < y * A := mul_pos hy hA
  have hxC : ((y * A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdiv : y / (∏ d : Fin n, γ d) = y * A := by
    rw [div_eq_mul_inv]; congr 1
    exact (Finset.prod_inv_distrib (s := Finset.univ) (f := γ)).symm
  have hprod_split : (∏ d : Fin n, (γ d)⁻¹ * Real.exp (γ d)⁻¹) = A * kappa :=
    Finset.prod_mul_distrib
  rw [eveSumRateFoxHPDF_def, productShiftedExpFoxHPDF_def, hdiv, hprod_split]
  dsimp only [y, A, kappa]
  have hker_eq : ∀ t : ℝ,
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹)) (((c + 1 : ℝ) : ℂ) + t * Complex.I) =
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) := fun t ↦ by
    rw [upperIncompleteFoxHKernel_zero_right, upperIncompleteFoxHKernel_zero_right]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    congr 2; push_cast; ring
  have hint_shift :
      ((y * A : ℝ) : ℂ) *
        Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹))
          (c + 1) ((y * A : ℝ) : ℂ) =
      Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) c
        ((y * A : ℝ) : ℂ) := by
    rw [Complex.upperIncompleteFoxH_def, Complex.upperIncompleteFoxH_def, ← mul_assoc,
      mul_comm ((y * A : ℝ) : ℂ) (1 / (2 * Real.pi : ℂ)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hker_eq t]
    have hpow :
        ((y * A : ℝ) : ℂ) * ((y * A : ℝ) : ℂ) ^ (-(((c + 1 : ℝ) : ℂ) + t * Complex.I)) =
          ((y * A : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by
      nth_rw 1 [← Complex.cpow_one ((y * A : ℝ) : ℂ)]
      rw [← Complex.cpow_add _ _ hxC]
      congr 1; push_cast; ring
    calc
      ((y * A : ℝ) : ℂ) *
          (Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
            (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
            ((y * A : ℝ) : ℂ) ^ (-(((c + 1 : ℝ) : ℂ) + t * Complex.I)))
          = Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
              (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
              (((y * A : ℝ) : ℂ) *
                ((y * A : ℝ) : ℂ) ^ (-(((c + 1 : ℝ) : ℂ) + t * Complex.I))) := by ring
      _ = Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
            (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
            ((y * A : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by rw [hpow]
  have hpre :
      (((blockLen : ℝ) * Real.log 2 * y : ℝ) : ℂ) * (((A * kappa : ℝ) : ℂ) *
          Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹))
            (c + 1) ((y * A : ℝ) : ℂ)) =
        (((blockLen : ℝ) * Real.log 2 * kappa : ℝ) : ℂ) *
          (((y * A : ℝ) : ℂ) *
            Complex.upperIncompleteFoxH n 0 Fin.elim0 (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹))
              (c + 1) ((y * A : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hpre, hint_shift]

/-- Mellin--Barnes kernel identity inserting the $s^{-1} = \Gamma(s) / \Gamma(1 + s)$
tail-integration factor along any right contour $c > 0$ (Eq. (17) → Eq. (19)). -/
theorem upperIncompleteFoxHKernel_eveSumRateSopFoxH (n : ℕ) (γ : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
      (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)))
      ((c : ℂ) + t * Complex.I) =
      ((c : ℂ) + t * Complex.I)⁻¹ *
        Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
          (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) := by
  let s : ℂ := (c : ℂ) + t * Complex.I
  have hsre : 0 < s.re := by simp [s, hc]
  have h1sre : 0 < (1 + s).re := by simp [s]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  have hgam0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsre
  rw [upperIncompleteFoxHKernel_zero_right, Complex.upperIncompleteFoxHKernel_def]
  have hf1 : Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < n + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.isLt
  have hf2 : Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i hi ↦ by simp at hi
  have hf3 : Finset.univ.filter (fun j : Fin (n + 1) ↦ n + 1 ≤ (j : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun j _ ↦ not_le.mpr j.isLt
  have hf4 : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ Nat.zero_le _
  simp only [hf1, hf2, hf3, hf4, Finset.prod_empty, mul_one,
    Fin.prod_univ_succ, Fintype.prod_unique, Fin.cases_zero, Fin.cases_succ,
    Complex.ofReal_one, one_mul, zero_add]
  have hnum0 :
      (∫ u in Set.Ioi (max (0 : ℝ) 0), (u : ℂ) ^ (s - 1) * Complex.exp (-u)) =
        Complex.Gamma s := by
    rw [integral_Ioi_max_eq_upperIncompleteGamma s le_rfl (Or.inl hsre),
      Complex.upperIncompleteGamma_zero_right hsre]
  have hden0 :
      (∫ u in Set.Ioi (max (0 : ℝ) 0), (u : ℂ) ^ (1 + s - 1) * Complex.exp (-u)) =
        Complex.Gamma (1 + s) := by
    rw [integral_Ioi_max_eq_upperIncompleteGamma (1 + s) le_rfl (Or.inl h1sre),
      Complex.upperIncompleteGamma_zero_right h1sre]
  rw [hnum0, hden0, show 1 + s = s + 1 by ring, Complex.Gamma_add_one s hs0]
  dsimp only [s] at hs0 hgam0 ⊢
  field_simp [hs0, hgam0]

/-- Boundary degeneracy of `eveSumRateSopFoxH`: along any vertical line $\mathrm{Re}(s) = c$ with
$c \le 0$, the origin integral $\int_0^\infty u^{s-1} e^{-u}\,du$ fails to be integrable on
$(0, \infty)$ and takes the Bochner default `0`, so `eveSumRateSopFoxH` vanishes identically
(Eq. (19) requires $c > 0$). -/
theorem eveSumRateSopFoxH_eq_zero_of_nonpos (n : ℕ) (γ : Fin n → ℝ) (blockLen : ℕ)
    {c : ℝ} (hc : c ≤ 0) (rTh : ℝ) :
    eveSumRateSopFoxH n γ blockLen c rTh = 0 := by
  rw [eveSumRateSopFoxH_def, Complex.upperIncompleteFoxH_def]
  let b : Fin (n + 1) → ℂ × ℝ × ℝ :=
    Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹))
  have hker0 : ∀ t : ℝ,
      Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0)) b
        ((c : ℂ) + t * Complex.I) = 0 := fun t ↦ by
    rw [Complex.upperIncompleteFoxHKernel_def]
    have h0mem : (0 : Fin (n + 1)) ∈
        Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < n + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ n⟩
    have hb0 : b 0 = ((0 : ℂ), 1, 0) := by simp [b]
    have hfac :
        (∫ u in Set.Ioi (max (b 0).2.2 0),
          (u : ℂ) ^ (((b 0).1 + ((b 0).2.1 : ℂ) * ((c : ℂ) + t * Complex.I)) - 1) *
            Complex.exp (-u)) = 0 := by
      rw [hb0]
      simp only [max_self, Complex.ofReal_one, one_mul, zero_add]
      exact integral_undef (Complex.not_integrableOn_cpow_mul_exp_neg_Ioi_zero (by simp [hc]))
    have hprod :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < n + 1),
            (∫ u in Set.Ioi (max (b j).2.2 0),
              (u : ℂ) ^ (((b j).1 + ((b j).2.1 : ℂ) * ((c : ℂ) + t * Complex.I)) - 1) *
                Complex.exp (-u)) = 0 :=
      Finset.prod_eq_zero h0mem hfac
    rw [hprod, zero_mul, zero_div]
  change (∏ d : Fin n, (Real.exp (γ d)⁻¹ : ℂ)) * ((1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0)) b
        ((c : ℂ) + t * Complex.I) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * rTh) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ) ^
          (-((c : ℂ) + t * Complex.I))) = 0
  simp [hker0]

/-- Exact $n = 1$ integrand identification between `productShiftedExpFoxHPDF` and
`mellin (shiftedExpPDF γ₀)` along $\mathrm{Re}(s) = c$ (Eq. (16)). -/
theorem productShiftedExpFoxHPDF_integrand_eq_mellin {γ₀ y : ℝ} (hγ₀ : 0 < γ₀) (hy : 0 < y)
    (c t : ℝ) :
    ((∏ d : Fin 1, (![γ₀] d)⁻¹ * Real.exp ((![γ₀] d)⁻¹) : ℝ) : ℂ) *
      (Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
        (fun d : Fin 1 ↦ ((0 : ℂ), 1, (![γ₀] d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (((y / (∏ d : Fin 1, ![γ₀] d) : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I))) =
      mellin (fun u : ℝ ↦ (shiftedExpPDF γ₀ u : ℂ)) ((c : ℂ) + t * Complex.I) *
        (y : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by
  let s : ℂ := (c : ℂ) + t * Complex.I
  have hpref : (∏ d : Fin 1, (![γ₀] d)⁻¹ * Real.exp ((![γ₀] d)⁻¹) : ℝ) =
      γ₀⁻¹ * Real.exp (γ₀⁻¹) := by simp
  have hprod : (∏ d : Fin 1, ![γ₀] d) = γ₀ := by simp
  have hker :
      Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
          (fun d : Fin 1 ↦ ((0 : ℂ), 1, (![γ₀] d)⁻¹)) s =
        Complex.upperIncompleteGamma s (γ₀⁻¹) := by
    rw [upperIncompleteFoxHKernel_zero_right]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.ofReal_one, one_mul, zero_add]
    exact integral_Ioi_max_eq_upperIncompleteGamma s (inv_pos.mpr hγ₀).le
      (Or.inr (inv_pos.mpr hγ₀))
  have hpow :
      ((y / γ₀ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ (-s) * (γ₀ : ℂ) ^ s := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hy.le (inv_pos.mpr hγ₀).le (-s),
      inv_cpow_neg_eq_cpow hγ₀ s]
  change ((∏ d : Fin 1, (![γ₀] d)⁻¹ * Real.exp ((![γ₀] d)⁻¹) : ℝ) : ℂ) *
      (Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
        (fun d : Fin 1 ↦ ((0 : ℂ), 1, (![γ₀] d)⁻¹)) s *
        (((y / (∏ d : Fin 1, ![γ₀] d) : ℝ) : ℂ)) ^ (-s)) =
    mellin (fun u : ℝ ↦ (shiftedExpPDF γ₀ u : ℂ)) s * (y : ℂ) ^ (-s)
  rw [hpref, hprod, hker, hpow, shiftedExpPDF_mellin_eq hγ₀ s]
  push_cast; ring

/-- Exact $n = 1$ integrand identification between `eveSumRateFoxHPDF` and the shifted
Mellin transform `mellin (shiftedExpPDF γ₀) (1 + (c + t * I))` (Eq. (17)). -/
theorem eveSumRateFoxHPDF_integrand_eq_mellin {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (blockLen : ℕ) (c r t : ℝ) :
    (((blockLen : ℝ) * Real.log 2 * ∏ d : Fin 1, Real.exp ((![γ₀] d)⁻¹) : ℝ) : ℂ) *
      (Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
        (fun d : Fin 1 ↦ ((1 : ℂ), 1, (![γ₀] d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * r) * ∏ d : Fin 1, (![γ₀] d)⁻¹ : ℝ) : ℂ) ^
          (-((c : ℂ) + t * Complex.I))) =
      (((blockLen : ℝ) * Real.log 2 : ℝ) : ℂ) *
        mellin (fun u : ℝ ↦ (shiftedExpPDF γ₀ u : ℂ)) (1 + ((c : ℂ) + t * Complex.I)) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * r) : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by
  let y : ℝ := (2 : ℝ) ^ ((blockLen : ℝ) * r)
  let s : ℂ := (c : ℂ) + t * Complex.I
  have hy : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hpref : (∏ d : Fin 1, Real.exp ((![γ₀] d)⁻¹) : ℝ) = Real.exp (γ₀⁻¹) := by simp
  have hprod : (∏ d : Fin 1, (![γ₀] d)⁻¹) = γ₀⁻¹ := by simp
  have hker :
      Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
          (fun d : Fin 1 ↦ ((1 : ℂ), 1, (![γ₀] d)⁻¹)) s =
        Complex.upperIncompleteGamma (1 + s) (γ₀⁻¹) := by
    rw [upperIncompleteFoxHKernel_zero_right]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
    exact integral_Ioi_max_eq_upperIncompleteGamma (1 + s) (inv_pos.mpr hγ₀).le
      (Or.inr (inv_pos.mpr hγ₀))
  have hpow :
      ((y * γ₀⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ (-s) * (γ₀ : ℂ) ^ s := by
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hy.le (inv_pos.mpr hγ₀).le (-s),
      inv_cpow_neg_eq_cpow hγ₀ s]
  have hpow1 : (γ₀ : ℂ) ^ s = (γ₀ : ℂ)⁻¹ * (γ₀ : ℂ) ^ (1 + s) := by
    have hγc : (γ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₀.ne'
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hγc]
    congr 1; ring
  change (((blockLen : ℝ) * Real.log 2 * ∏ d : Fin 1, Real.exp ((![γ₀] d)⁻¹) : ℝ) : ℂ) *
      (Complex.upperIncompleteFoxHKernel 1 0 Fin.elim0
        (fun d : Fin 1 ↦ ((1 : ℂ), 1, (![γ₀] d)⁻¹)) s *
        ((y * ∏ d : Fin 1, (![γ₀] d)⁻¹ : ℝ) : ℂ) ^ (-s)) =
    (((blockLen : ℝ) * Real.log 2 : ℝ) : ℂ) *
      mellin (fun u : ℝ ↦ (shiftedExpPDF γ₀ u : ℂ)) (1 + s) * (y : ℂ) ^ (-s)
  rw [hpref, hprod, hker, hpow, hpow1, shiftedExpPDF_mellin_eq hγ₀ (1 + s)]
  push_cast; ring

private lemma continuous_finset_prod_complex {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma upperIncompleteFoxHKernel_prod_eq {n : ℕ} {γ : Fin n → ℝ}
    (hγ : ∀ d, 0 < γ d) (α s : ℂ) :
    Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ (α, 1, (γ d)⁻¹)) s =
      ∏ d : Fin n, Complex.upperIncompleteGamma (α + s) (γ d)⁻¹ := by
  rw [upperIncompleteFoxHKernel_zero_right]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [Complex.ofReal_one, one_mul,
    integral_Ioi_max_eq_upperIncompleteGamma _ (inv_pos.mpr (hγ d)).le
      (Or.inr (inv_pos.mpr (hγ d)))]

private lemma foxH_prod_upperIncompleteGamma_integrand_integrable {n : ℕ} (hn : 2 ≤ n)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d) {α : ℂ} {c z0 : ℝ}
    (hσ : 0 < α.re + c) (hz0 : 0 < z0) :
    Integrable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ (α, 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))) := by
  let σ : ℝ := α.re + c
  have heq : (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ (α, 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))) =
      fun t : ℝ ↦ (∏ d : Fin n,
        Complex.upperIncompleteGamma ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I) (γ d)⁻¹) *
        (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by
    ext t
    rw [upperIncompleteFoxHKernel_prod_eq hγ]
    congr 1
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    refine congrArg (fun w ↦ Complex.upperIncompleteGamma w (γ d)⁻¹) ?_
    exact Complex.ext (by simp [σ]) (by simp)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ (α, 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))) volume := by
    rw [heq]
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul ?_ (Continuous.cpow continuous_const (by fun_prop)
      (fun t ↦ Or.inl (by simp [hz0])))
    refine continuous_finset_prod_complex Finset.univ fun d _ ↦ ?_
    exact (continuous_upperIncompleteGamma_vertical (inv_pos.mpr (hγ d))).comp
      (continuous_const.add continuous_id)
  have hC_exists : ∀ d : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Complex.upperIncompleteGamma ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I) (γ d)⁻¹‖ ≤
        C * ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ := fun d ↦ by
    obtain ⟨C, hC0, hC⟩ := norm_upperIncompleteGamma_inv_le hσ (inv_pos.mpr (hγ d))
    exact ⟨C, hC0, fun t ↦ hC (α.im + t)⟩
  choose C hC0 hC using hC_exists
  let Ctot : ℝ := (∏ d : Fin n, C d) * σ⁻¹ ^ (n - 2) * z0 ^ (-c)
  have hshift : Integrable (fun t : ℝ ↦ (σ ^ 2 + (α.im + t) ^ 2)⁻¹) := by
    have heqv : (fun t : ℝ ↦ (σ ^ 2 + (α.im + t) ^ 2)⁻¹) =
        fun t : ℝ ↦ (σ ^ 2 + (t - (-α.im)) ^ 2)⁻¹ := by ext t; ring_nf
    rw [heqv]
    exact (verticalIntegrable_inv_sq_sum hσ).comp_sub_right (-α.im)
  refine (hshift.const_mul Ctot).mono' hmeas ?_
  filter_upwards with t
  rw [congrFun heq t, norm_mul]
  have hnorm_z : ‖(z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ = z0 ^ (-c) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hz0 (-((c : ℂ) + t * Complex.I))
  have hnorm_s_ge : σ ≤ ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖ := by
    have hre : ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I).re = σ := by simp
    exact le_trans (by rw [hre]; exact le_abs_self σ) (Complex.abs_re_le_norm _)
  have hinv_le : ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ ≤ σ⁻¹ :=
    inv_anti₀ hσ hnorm_s_ge
  have hprod_le :
      ‖∏ d : Fin n,
        Complex.upperIncompleteGamma ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I) (γ d)⁻¹‖ ≤
        (∏ d : Fin n, C d) * ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ ^ n := by
    rw [norm_prod]
    calc
      ∏ d : Fin n,
          ‖Complex.upperIncompleteGamma ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I) (γ d)⁻¹‖
          ≤ ∏ d : Fin n, (C d * ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹) := by
            gcongr with d; exact hC d t
      _ = (∏ d : Fin n, C d) * ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_le :
      ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ ^ n ≤
        σ⁻¹ ^ (n - 2) * (σ ^ 2 + (α.im + t) ^ 2)⁻¹ := by
    have hsplit : n = 2 + (n - 2) := by omega
    conv_lhs => rw [hsplit, pow_add]
    have hsq :
        ‖(σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I‖⁻¹ ^ 2 = (σ ^ 2 + (α.im + t) ^ 2)⁻¹ := by
      rw [inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hsq, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
      hinv_le (n - 2)) (by positivity)
  rw [hnorm_z]
  calc
    ‖∏ d : Fin n,
        Complex.upperIncompleteGamma ((σ : ℂ) + ((α.im + t : ℝ) : ℂ) * Complex.I) (γ d)⁻¹‖ *
        z0 ^ (-c)
        ≤ ((∏ d : Fin n, C d) * (σ⁻¹ ^ (n - 2) * (σ ^ 2 + (α.im + t) ^ 2)⁻¹)) * z0 ^ (-c) := by
          gcongr
          exact hprod_le.trans (mul_le_mul_of_nonneg_left hpow_le
            (Finset.prod_nonneg fun d _ ↦ hC0 d))
    _ = Ctot * (σ ^ 2 + (α.im + t) ^ 2)⁻¹ := by dsimp only [Ctot]; ring

/-- Contour-strip integrability of the `productShiftedExpFoxHPDF` Mellin--Barnes integrand for
`2 ≤ n`, right contour `0 < c`, positive SNRs `∀ d, 0 < γ d`, and `0 < y` (Eq. (16)). -/
theorem productShiftedExpFoxHPDF_integrand_integrable {n : ℕ} (hn : 2 ≤ n)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Integrable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((0 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (((y / (∏ d : Fin n, γ d) : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I))) :=
  foxH_prod_upperIncompleteGamma_integrand_integrable hn hγ (α := 0)
    (by simp [hc]) (div_pos hy (Finset.prod_pos fun d _ ↦ hγ d))

/-- Contour-strip integrability of the `eveSumRateFoxHPDF` Mellin--Barnes integrand for
`2 ≤ n`, `-1 < c` (in particular `0 < c`), and positive SNRs `∀ d, 0 < γ d` (Eq. (17)). -/
theorem eveSumRateFoxHPDF_integrand_integrable {n : ℕ} (hn : 2 ≤ n)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d) (blockLen : ℕ) {c : ℝ} (hc : -1 < c) (r : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * r) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ) ^
          (-((c : ℂ) + t * Complex.I))) :=
  foxH_prod_upperIncompleteGamma_integrand_integrable hn hγ (α := 1)
    (by simp; linarith)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Finset.prod_pos fun d _ ↦ inv_pos.mpr (hγ d)))

/-- Contour-strip integrability of the `eveSumRateSopFoxH` Mellin--Barnes integrand for
`1 ≤ n`, right contour `0 < c`, and positive SNRs `∀ d, 0 < γ d` (Eq. (19)). -/
theorem eveSumRateSopFoxH_integrand_integrable {n : ℕ} (hn : 1 ≤ n)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d) (blockLen : ℕ) {c : ℝ} (hc : 0 < c) (rTh : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
        (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)))
        ((c : ℂ) + t * Complex.I) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * rTh) * ∏ d : Fin n, (γ d)⁻¹ : ℝ) : ℂ) ^
          (-((c : ℂ) + t * Complex.I))) := by
  let z0 : ℝ := (2 : ℝ) ^ ((blockLen : ℝ) * rTh) * ∏ d : Fin n, (γ d)⁻¹
  have hz0 : 0 < z0 := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Finset.prod_pos fun d _ ↦ inv_pos.mpr (hγ d))
  have h1c : 0 < 1 + c := by linarith
  have heq : (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
        (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)))
        ((c : ℂ) + t * Complex.I) * (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))) =
      fun t : ℝ ↦ ((c : ℂ) + t * Complex.I)⁻¹ *
        (∏ d : Fin n,
          Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹) *
        (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I)) := by
    ext t
    rw [upperIncompleteFoxHKernel_eveSumRateSopFoxH n γ hc t,
      upperIncompleteFoxHKernel_prod_eq hγ]
    congr 2
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    refine congrArg (fun w ↦ Complex.upperIncompleteGamma w (γ d)⁻¹) ?_
    push_cast; ring
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
        (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)))
        ((c : ℂ) + t * Complex.I) * (z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))) volume := by
    rw [heq]
    refine Continuous.aestronglyMeasurable ?_
    have hcont_inv : Continuous (fun t : ℝ ↦ ((c : ℂ) + t * Complex.I)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ (continuousAt_inv₀ ?_).comp (by fun_prop)
      intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    have hcont_prod : Continuous (fun t : ℝ ↦
        ∏ d : Fin n,
          Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹) :=
      continuous_finset_prod_complex Finset.univ fun d _ ↦
        continuous_upperIncompleteGamma_vertical (inv_pos.mpr (hγ d))
    exact (hcont_inv.mul hcont_prod).mul
      (Continuous.cpow continuous_const (by fun_prop) (fun t ↦ Or.inl (by simp [hz0])))
  have hC_exists : ∀ d : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹‖ ≤
        C * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹ := fun d ↦
    norm_upperIncompleteGamma_inv_le h1c (inv_pos.mpr (hγ d))
  choose C hC0 hC using hC_exists
  let d₀ : Fin n := ⟨0, hn⟩
  let Ctot : ℝ := C d₀ * (∏ d ∈ Finset.univ.erase d₀, (C d * (1 + c)⁻¹)) * z0 ^ (-c)
  refine ((verticalIntegrable_inv_sq_sum hc).const_mul Ctot).mono' hmeas ?_
  filter_upwards with t
  rw [congrFun heq t, norm_mul, norm_mul, norm_inv]
  have hnorm_z : ‖(z0 : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ = z0 ^ (-c) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hz0 (-((c : ℂ) + t * Complex.I))
  have hsq1 : c ^ 2 + t ^ 2 = ‖(c : ℂ) + t * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hsq2 : c ^ 2 + t ^ 2 ≤ ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hle_norm : ‖(c : ℂ) + t * Complex.I‖ ≤ ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖ := by
    nlinarith [norm_nonneg ((c : ℂ) + t * Complex.I),
      norm_nonneg (((1 + c : ℝ) : ℂ) + t * Complex.I), hsq1, hsq2]
  have hpos1 : 0 < ‖(c : ℂ) + t * Complex.I‖ := by
    rw [norm_pos_iff]; intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have hinv_pair :
      ‖(c : ℂ) + t * Complex.I‖⁻¹ * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹ ≤
        (c ^ 2 + t ^ 2)⁻¹ := by
    calc ‖(c : ℂ) + t * Complex.I‖⁻¹ * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹
        ≤ ‖(c : ℂ) + t * Complex.I‖⁻¹ * ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 hle_norm) (inv_nonneg.mpr (norm_nonneg _))
      _ = (c ^ 2 + t ^ 2)⁻¹ := by rw [← sq, inv_pow, ← hsq1]
  have hinv_1c : ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹ ≤ (1 + c)⁻¹ := by
    refine inv_anti₀ h1c ?_
    have hre : (((1 + c : ℝ) : ℂ) + t * Complex.I).re = 1 + c := by simp
    exact le_trans (by rw [hre]; exact le_abs_self _) (Complex.abs_re_le_norm _)
  have hprod_split :
      ‖∏ d : Fin n,
          Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹‖ =
        ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d₀)⁻¹‖ *
          ∏ d ∈ Finset.univ.erase d₀,
            ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹‖ := by
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)]
  have herase_le :
      (∏ d ∈ Finset.univ.erase d₀,
          ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹‖) ≤
        ∏ d ∈ Finset.univ.erase d₀, (C d * (1 + c)⁻¹) := by
    gcongr with d
    exact (hC d t).trans (mul_le_mul_of_nonneg_left hinv_1c (hC0 d))
  rw [hprod_split, hnorm_z]
  have hprod_bound :
      ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d₀)⁻¹‖ *
          (∏ d ∈ Finset.univ.erase d₀,
            ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹‖) ≤
        (C d₀ * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹) *
          (∏ d ∈ Finset.univ.erase d₀, (C d * (1 + c)⁻¹)) :=
    mul_le_mul (hC d₀ t) herase_le (Finset.prod_nonneg fun d _ ↦ norm_nonneg _)
      (mul_nonneg (hC0 d₀) (inv_nonneg.mpr (norm_nonneg _)))
  calc
    ‖(c : ℂ) + t * Complex.I‖⁻¹ *
        (‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d₀)⁻¹‖ *
          ∏ d ∈ Finset.univ.erase d₀,
            ‖Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I)
              (γ d)⁻¹‖) * z0 ^ (-c)
        ≤ ‖(c : ℂ) + t * Complex.I‖⁻¹ *
            ((C d₀ * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹) *
              ∏ d ∈ Finset.univ.erase d₀, (C d * (1 + c)⁻¹)) * z0 ^ (-c) := by
          gcongr
    _ = C d₀ * (∏ d ∈ Finset.univ.erase d₀, (C d * (1 + c)⁻¹)) * z0 ^ (-c) *
          (‖(c : ℂ) + t * Complex.I‖⁻¹ * ‖((1 + c : ℝ) : ℂ) + t * Complex.I‖⁻¹) := by ring
    _ ≤ Ctot * (c ^ 2 + t ^ 2)⁻¹ := by
          dsimp only [Ctot]
          exact mul_le_mul_of_nonneg_left hinv_pair
            (mul_nonneg (mul_nonneg (hC0 d₀)
              (Finset.prod_nonneg fun d _ ↦ mul_nonneg (hC0 d) (inv_nonneg.mpr h1c.le)))
              (Real.rpow_nonneg hz0.le (-c)))

/-- Tail integral identity connecting Eve's sum-rate PDF (Eq. (17)) and secrecy outage
probability integral (Eq. (18)) to the closed-form incomplete Fox's $H$-function SOP expression
(Eq. (19)) for all $N_{\mathrm{data}} \ge 2$ and right contours $c > 0$:
$$\int_{\mathcal{R}_{\mathrm{th}}}^{\infty} p_{R_{\mathrm{AE}}}(r)\,dr =
P_{\mathrm{AB}}^{\mathrm{SOP}}(\mathcal{R}_{\mathrm{th}}).$$ -/
theorem integral_Ioi_eveSumRateFoxHPDF_eq_eveSumRateSopFoxH {n blockLen : ℕ}
    (hn : 2 ≤ n) (hb : 1 ≤ blockLen) {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d)
    {c : ℝ} (hc : 0 < c) (rTh : ℝ) :
    ∫ r in Set.Ioi rTh, eveSumRateFoxHPDF n γ blockLen c r =
      eveSumRateSopFoxH n γ blockLen c rTh := by
  let kappa : ℝ := ∏ d : Fin n, Real.exp (γ d)⁻¹
  let A : ℝ := ∏ d : Fin n, (γ d)⁻¹
  let B : ℝ := (blockLen : ℝ) * Real.log 2
  have hA : 0 < A := Finset.prod_pos fun d _ ↦ inv_pos.mpr (hγ d)
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hb) (Real.log_pos (by norm_num))
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  let K₀ : ℝ → ℂ := fun t ↦
    Complex.upperIncompleteFoxHKernel n 0 Fin.elim0 (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹))
      ((c : ℂ) + t * Complex.I)
  have hz_split : ∀ (r : ℝ) (s : ℂ),
      (((2 : ℝ) ^ ((blockLen : ℝ) * r) * A : ℝ) : ℂ) ^ (-s) =
        (A : ℂ) ^ (-s) * Complex.exp (-s * ((B : ℂ) * (r : ℂ))) := fun r s ↦ by
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le hA.le (-s),
      Complex.ofReal_rpow_cpow (by norm_num : (0 : ℝ) < 2) ((blockLen : ℝ) * r) (-s),
      Complex.ofReal_ofNat, Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      hlog, mul_comm ((A : ℂ) ^ (-s))]
    congr 2; dsimp only [B]; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun r t ↦
    (K₀ t * (A : ℂ) ^ (-((c : ℂ) + t * Complex.I))) *
      Complex.exp (-((c : ℂ) + t * Complex.I) * ((B : ℂ) * (r : ℂ)))
  have hK₀_cont : Continuous K₀ := by
    have hK₀_eq : K₀ = fun t : ℝ ↦
        ∏ d : Fin n,
          Complex.upperIncompleteGamma (((1 + c : ℝ) : ℂ) + t * Complex.I) (γ d)⁻¹ := by
      ext t; dsimp only [K₀]; rw [upperIncompleteFoxHKernel_prod_eq hγ]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      refine congrArg (fun w ↦ Complex.upperIncompleteGamma w (γ d)⁻¹) ?_
      push_cast; ring
    rw [hK₀_eq]
    exact continuous_finset_prod_complex Finset.univ fun d _ ↦
      continuous_upperIncompleteGamma_vertical (inv_pos.mpr (hγ d))
  have hA_cont : Continuous (fun t : ℝ ↦ (A : ℂ) ^ (-((c : ℂ) + t * Complex.I))) :=
    Continuous.cpow continuous_const (by fun_prop) (fun t ↦ Or.inl (by simp [hA]))
  have hF_cont : Continuous (Function.uncurry F) :=
    ((hK₀_cont.mul hA_cont).comp continuous_snd).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hint_t : Integrable (fun t : ℝ ↦ K₀ t * (A : ℂ) ^ (-((c : ℂ) + t * Complex.I))) := by
    refine (eveSumRateFoxHPDF_integrand_integrable hn hγ blockLen (by linarith : -1 < c) 0).congr
      (Eventually.of_forall fun t ↦ ?_)
    simp [K₀, A]
  have hint_r : IntegrableOn (fun r : ℝ ↦ Real.exp (-(c * B) * r)) (Set.Ioi rTh) :=
    exp_neg_integrableOn_Ioi rTh (mul_pos hc hB)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi rTh)).prod volume) := by
    refine (hint_r.mul_prod hint_t.norm).mono' hF_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hre : (-((c : ℂ) + p.2 * Complex.I) * ((B : ℂ) * (p.1 : ℂ))).re =
        -(c * B) * p.1 := by simp [Complex.mul_re]; ring
    rw [hre]
  have hinner_r : ∀ t : ℝ,
      ∫ r in Set.Ioi rTh, Complex.exp (-((c : ℂ) + t * Complex.I) * ((B : ℂ) * (r : ℂ))) =
        ((c : ℂ) + t * Complex.I)⁻¹ * (B : ℂ)⁻¹ *
          Complex.exp (-((c : ℂ) + t * Complex.I) * ((B : ℂ) * (rTh : ℂ))) := fun t ↦ by
    let s : ℂ := (c : ℂ) + t * Complex.I
    let w : ℂ := -(s * (B : ℂ))
    have hwre : w.re < 0 := by
      simp only [w, s, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
      exact neg_neg_of_pos (mul_pos hc hB)
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwre
    have hmul_eq : (fun r : ℝ ↦ Complex.exp (-s * ((B : ℂ) * (r : ℂ)))) =
        fun r : ℝ ↦ Complex.exp (w * (r : ℂ)) := by ext r; dsimp only [w]; ring_nf
    rw [hmul_eq]
    have hderiv : ∀ r ∈ Set.Ici rTh,
        HasDerivAt (fun x : ℝ ↦ w⁻¹ * Complex.exp (w * (x : ℂ))) (Complex.exp (w * (r : ℂ))) r :=
      fun r _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r := by
          simpa using (hasDerivAt_id r).ofReal_comp
        have h2 : HasDerivAt (fun x : ℝ ↦ w * (x : ℂ)) w r := by simpa using h1.const_mul w
        convert h2.cexp.const_mul w⁻¹ using 1; field_simp [hw0]
    have hint_exp : IntegrableOn (fun r : ℝ ↦ Complex.exp (w * (r : ℂ))) (Set.Ioi rTh) := by
      refine (exp_neg_integrableOn_Ioi rTh (neg_pos.mpr hwre)).mono'
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ ?_)
      rw [Complex.norm_exp]; simp
    have htend : Tendsto (fun x : ℝ ↦ w⁻¹ * Complex.exp (w * (x : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_exp : Tendsto (fun x : ℝ ↦ Real.exp (w.re * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hwre)
      have hnorm_eq : (fun x : ℝ ↦ ‖w⁻¹ * Complex.exp (w * (x : ℂ))‖) =
          fun x : ℝ ↦ ‖w⁻¹‖ * Real.exp (w.re * x) := by
        ext x; rw [norm_mul, Complex.norm_exp]; simp
      rw [hnorm_eq]; simpa using hlim_exp.const_mul ‖w⁻¹‖
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp htend, zero_sub]
    dsimp only [w, s]
    rw [inv_neg, mul_inv,
      show -(((c : ℂ) + t * Complex.I) * (B : ℂ)) * (rTh : ℂ) =
        -((c : ℂ) + t * Complex.I) * ((B : ℂ) * (rTh : ℂ)) by ring]
    ring
  have hpdf_eq : ∀ r : ℝ,
      eveSumRateFoxHPDF n γ blockLen c r =
        (((B * kappa : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))) * ∫ t : ℝ, F r t := fun r ↦ by
    rw [eveSumRateFoxHPDF_def, Complex.upperIncompleteFoxH_def, ← mul_assoc]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F, K₀]
    change Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (((2 : ℝ) ^ ((blockLen : ℝ) * r) * A : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) =
      (Complex.upperIncompleteFoxHKernel n 0 Fin.elim0
        (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)) ((c : ℂ) + t * Complex.I) *
        (A : ℂ) ^ (-((c : ℂ) + t * Complex.I))) *
        Complex.exp (-((c : ℂ) + t * Complex.I) * ((B : ℂ) * (r : ℂ)))
    rw [hz_split r ((c : ℂ) + t * Complex.I), mul_assoc]
  have hswap : (∫ r in Set.Ioi rTh, ∫ t : ℝ, F r t) = ∫ t : ℝ, ∫ r in Set.Ioi rTh, F r t :=
    (MeasureTheory.integral_prod (Function.uncurry F) hF_int).symm.trans
      (MeasureTheory.integral_prod_symm (Function.uncurry F) hF_int)
  calc
    ∫ r in Set.Ioi rTh, eveSumRateFoxHPDF n γ blockLen c r
        = ∫ r in Set.Ioi rTh,
            (((B * kappa : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))) * ∫ t : ℝ, F r t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hpdf_eq r
    _ = (((B * kappa : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))) *
          ∫ r in Set.Ioi rTh, ∫ t : ℝ, F r t := integral_const_mul _ _
    _ = (((B * kappa : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))) *
          ∫ t : ℝ, ∫ r in Set.Ioi rTh, F r t := by rw [hswap]
    _ = (kappa : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ,
            Complex.upperIncompleteFoxHKernel (n + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
              (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin n ↦ ((1 : ℂ), 1, (γ d)⁻¹)))
              ((c : ℂ) + t * Complex.I) *
              (((2 : ℝ) ^ ((blockLen : ℝ) * rTh) * A : ℝ) : ℂ) ^
                (-((c : ℂ) + t * Complex.I))) := by
          have hinner_swap :
              (((B * kappa : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))) *
                  ∫ t : ℝ, ∫ r in Set.Ioi rTh, F r t =
                (kappa : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
                  ∫ t : ℝ, (B : ℂ) * ∫ r in Set.Ioi rTh, F r t) := by
            rw [integral_const_mul]; push_cast; ring
          rw [hinner_swap]
          congr 2
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only [F]
          rw [integral_const_mul, hinner_r t,
            upperIncompleteFoxHKernel_eveSumRateSopFoxH n γ hc t,
            hz_split rTh ((c : ℂ) + t * Complex.I)]
          dsimp only [K₀]
          field_simp [hBC]
    _ = eveSumRateSopFoxH n γ blockLen c rTh := by
          rw [eveSumRateSopFoxH_def, Complex.upperIncompleteFoxH_def]
          dsimp only [kappa, A]
          rw [Complex.ofReal_prod]

/-- Exact $n = 1$ verification of `eveSumRateSopFoxH` via `mellinInv_mellin_eq`: for a single
sub-channel with SNR `0 < γ₀`, right contour `0 < c`, block length `blockLen : ℕ`, and
nonnegative threshold rate `0 ≤ rTh`, Eq. (19) evaluates directly (with no contour negation) to
the exact exponential survival tail
$\exp(-(2^{\mathcal{R}_{\mathrm{th}}(N + N_{\mathrm{cp}})} - 1) / \gamma_0)$. -/
theorem eveSumRateSopFoxH_n_one_eq {γ₀ c rTh : ℝ} (blockLen : ℕ)
    (hγ₀ : 0 < γ₀) (hc : 0 < c) (hr : 0 ≤ rTh) :
    eveSumRateSopFoxH 1 ![γ₀] blockLen c rTh =
      (Real.exp (-(((2 : ℝ) ^ ((blockLen : ℝ) * rTh) - 1) / γ₀)) : ℂ) := by
  let y₀ : ℝ := (2 : ℝ) ^ ((blockLen : ℝ) * rTh)
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hy₀_ge1 : 1 ≤ y₀ := Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr)
  have hmc : MellinConvergent (fun u : ℝ ↦ (shiftedExpTail γ₀ u : ℂ)) (c : ℂ) :=
    mellinConvergent_shiftedExpTail hγ₀ (by simp [hc])
  have hvi : Complex.VerticalIntegrable (mellin (fun u : ℝ ↦ (shiftedExpTail γ₀ u : ℂ))) c :=
    verticalIntegrable_mellin_shiftedExpTail hγ₀ hc
  have hcont : ContinuousAt (fun u : ℝ ↦ (shiftedExpTail γ₀ u : ℂ)) y₀ :=
    (Complex.continuous_ofReal.comp (continuous_shiftedExpTail γ₀)).continuousAt
  have hinv := mellinInv_mellin_eq c (fun u : ℝ ↦ (shiftedExpTail γ₀ u : ℂ)) hy₀_pos hmc hvi hcont
  rw [shiftedExpTail_def, ite_eq_left hy₀_ge1] at hinv
  rw [← hinv, eveSumRateSopFoxH_def, Complex.upperIncompleteFoxH_def, mellinInv]
  have hprod1 : (∏ d : Fin 1, (Real.exp ((![γ₀] d)⁻¹) : ℂ)) = (Real.exp (γ₀⁻¹) : ℂ) := by simp
  have hprod2 : (∏ d : Fin 1, (![γ₀] d)⁻¹) = γ₀⁻¹ := by simp
  rw [hprod1, hprod2, mul_left_comm, ← MeasureTheory.integral_const_mul, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  let s : ℂ := (c : ℂ) + t * Complex.I
  have hsre : 0 < s.re := by simp [s, hc]
  have hker :
      Complex.upperIncompleteFoxHKernel (1 + 1) 0 (fun _ : Fin 1 ↦ ((1 : ℂ), 1, 0))
        (Fin.cases ((0 : ℂ), 1, 0) (fun d : Fin 1 ↦ ((1 : ℂ), 1, (![γ₀] d)⁻¹))) s =
      s⁻¹ * Complex.upperIncompleteGamma (s + 1) (γ₀⁻¹) := by
    rw [upperIncompleteFoxHKernel_eveSumRateSopFoxH 1 ![γ₀] hc t,
      upperIncompleteFoxHKernel_zero_right]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
    rw [integral_Ioi_max_eq_upperIncompleteGamma (1 + s) (inv_pos.mpr hγ₀).le
      (Or.inr (inv_pos.mpr hγ₀)), add_comm 1 s]
  have hz_split :
      ((y₀ : ℂ) * (γ₀ : ℂ)⁻¹) ^ (-s) = (y₀ : ℂ) ^ (-s) * (γ₀ : ℂ) ^ s := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hy₀_pos.le (inv_pos.mpr hγ₀).le (-s),
      inv_cpow_neg_eq_cpow hγ₀ s]
  dsimp only [y₀] at hz_split ⊢
  rw [hker, hz_split, smul_eq_mul, mellin_shiftedExpTail_eq hγ₀ hsre]
  ring

/-- Exact $n = 1$ bridge between `eveSumRateSopFoxH` and `expMeasure_one_shifted_tail` (Eq. (19)
matching the fading survival probability). -/
theorem eveSumRateSopFoxH_n_one_eq_expMeasure_tail {γ₀ c rTh : ℝ} (blockLen : ℕ)
    (hγ₀ : 0 < γ₀) (hc : 0 < c) (hr : 0 ≤ rTh) :
    eveSumRateSopFoxH 1 ![γ₀] blockLen c rTh =
      ((ProbabilityTheory.expMeasure 1).real
        {x : ℝ | (2 : ℝ) ^ ((blockLen : ℝ) * rTh) < 1 + γ₀ * x} : ℂ) := by
  have hge1 : 0 ≤ (2 : ℝ) ^ ((blockLen : ℝ) * rTh) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr))
  rw [eveSumRateSopFoxH_n_one_eq blockLen hγ₀ hc hr,
    expMeasure_one_shifted_tail hγ₀, max_eq_left hge1]

/-- Exact $n = 1$ bridge equating `eveSumRateSopFoxH` to the single-subchannel Eve outage
probability $\mathbb{P}_{X \sim \mathrm{Exp}(1)}(R_{\mathrm{AE}}^0(X) > \mathcal{R}_{\mathrm{th}})$
in Eq. (19). -/
theorem eveSumRateSopFoxH_n_one_eq_subchannelRate_sop {γ₀ c rTh : ℝ} {blockLen : ℕ}
    (hγ₀ : 0 < γ₀) (hb : 0 < blockLen) (hc : 0 < c) (hr : 0 ≤ rTh) :
    eveSumRateSopFoxH 1 ![γ₀] blockLen c rTh =
      ((ProbabilityTheory.expMeasure 1).real
        {x : ℝ | rTh < subchannelRate blockLen γ₀ x 1 ∧ 0 ≤ x} : ℂ) := by
  have hb' : (0 : ℝ) < (blockLen : ℝ) := Nat.cast_pos.mpr hb
  have hset :
      {x : ℝ | rTh < subchannelRate blockLen γ₀ x 1 ∧ 0 ≤ x} =
        {x : ℝ | (2 : ℝ) ^ ((blockLen : ℝ) * rTh) < 1 + γ₀ * x} := by
    ext x
    simp only [Set.mem_ofPred_eq, subchannelRate_def, div_one, one_div]
    constructor
    · rintro ⟨hrx, hx0⟩
      have harg : 0 < 1 + γ₀ * x := by positivity
      rw [lt_inv_mul_iff₀ hb'] at hrx
      rw [← Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) harg]
      exact hrx
    · intro hlt
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((blockLen : ℝ) * rTh) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr)
      have hx0 : 0 ≤ x := by nlinarith
      refine ⟨?_, hx0⟩
      have harg : 0 < 1 + γ₀ * x := by positivity
      rw [lt_inv_mul_iff₀ hb',
        Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) harg]
      exact hlt
  rw [eveSumRateSopFoxH_n_one_eq_expMeasure_tail blockLen hγ₀ hc hr, hset]

/-- All-$n$ ($n \ge 1$) exact probability-space single-Eve secrecy outage identity (Section III.B,
Eqs. (15)--(19)): for independent shifted exponential channel powers `Y d ~ expMeasure (γ d)⁻¹`
with `0 < γ d`, `1 ≤ n`, `1 ≤ blockLen`, `0 < rTh`, and `0 < c`,
$$\mathbb{P}\!\left(\frac{1}{N + N_{\mathrm{cp}}} \log_2 \prod_{d=1}^{n} (1 + Y_d) \ge
\mathcal{R}_{\mathrm{th}}\right) = 1 - H_{n+1, 1}^{1, n}\!\left[ \frac{\prod_{d=1}^n \gamma_d}
{2^{(N+N_{\mathrm{cp}})\mathcal{R}_{\mathrm{th}}}} \,\middle|\, \dots \right]$$
via `Complex.prob_prod_one_add_exp_lt_eq_foxHY` and `Complex.generalizedFoxHY`. -/
theorem singleEveSumRate_sop_eq_one_sub_foxHY {n blockLen : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ blockLen)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d)
    (hlaw : ∀ d, ProbabilityTheory.HasLaw (Y d) (ProbabilityTheory.expMeasure (γ d)⁻¹) P)
    {rTh c : ℝ} (hr : 0 < rTh) (hc : 0 < c) :
    ((P.real
        {ω | rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + Y d ω))} : ℝ) : ℂ) =
      1 - Complex.generalizedFoxHY 1 n
        (Fin.snoc (fun d : Fin n ↦ ((0 : ℂ), (1 : ℝ), (γ d)⁻¹, (1 : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ d : Fin n, γ d) / (2 : ℝ) ^ ((blockLen : ℝ) * rTh) : ℝ) : ℂ) := by
  let x : ℝ := (2 : ℝ) ^ ((blockLen : ℝ) * rTh)
  have hb' : (0 : ℝ) < (blockLen : ℝ) := Nat.cast_pos.mpr hb
  have hx : 1 < x := Real.one_lt_rpow (by norm_num) (mul_pos hb' hr)
  let μ : Fin n → Measure ℝ := fun d ↦ ProbabilityTheory.expMeasure (γ d)⁻¹
  let ν : Measure (Fin n → ℝ) := Measure.pi μ
  have _ (d : Fin n) : IsProbabilityMeasure (μ d) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hγ d))
  have _ : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have hpi : ProbabilityTheory.HasLaw (fun ω d ↦ Y d ω) ν P := hind.hasLaw_pi hlaw
  let S : Set (Fin n → ℝ) := {u | ∏ d : Fin n, (1 + u d) < x}
  let T : Set (Fin n → ℝ) :=
    {u | rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + u d))}
  have hprod_cont : Continuous (fun u : Fin n → ℝ ↦ ∏ d : Fin n, (1 + u d)) := by fun_prop
  have hS_meas : MeasurableSet S := measurableSet_lt hprod_cont.measurable measurable_const
  have hT_meas : MeasurableSet T :=
    measurableSet_le measurable_const
      (measurable_const.mul ((Real.measurable_log.div_const (Real.log 2)).comp
        hprod_cont.measurable))
  have hae_pos : ∀ᵐ u ∂ν, ∀ d : Fin n, 0 < u d := by
    rw [ae_all_iff]
    exact fun d ↦
      ((measurePreserving_eval μ d).hasLaw.ae_iff measurableSet_Ioi.mem).mpr
        (TauCeti.Probability.ae_pos_expMeasure (γ d)⁻¹)
  have hcompl_ae : T =ᵐ[ν] Sᶜ := by
    filter_upwards [hae_pos] with u hu
    simp only [T, S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hpos : 0 < ∏ d : Fin n, (1 + u d) :=
      Finset.prod_pos fun d _ ↦ by linarith [hu d]
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hb',
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos]
  have hreal_eq :
      P.real {ω | rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + Y d ω))} =
        1 - P.real {ω | ∏ d : Fin n, (1 + Y d ω) < x} := by
    have h1 :
        P.real {ω | rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + Y d ω))} =
          ν.real T :=
      hpi.measureReal_eq (p := fun u : Fin n → ℝ ↦
        rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + u d))) hT_meas
    have h2 : P.real {ω | ∏ d : Fin n, (1 + Y d ω) < x} = ν.real S :=
      hpi.measureReal_eq (p := fun u : Fin n → ℝ ↦ ∏ d : Fin n, (1 + u d) < x) hS_meas
    have h3 : ν.real T = ν.real Sᶜ := measureReal_congr hcompl_ae
    have h4 : ν.real Sᶜ = 1 - ν.real S := by
      rw [measureReal_compl hS_meas, Measure.real_def, measure_univ, ENNReal.toReal_one]
    linarith
  rw [hreal_eq, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.prob_prod_one_add_exp_lt_eq_foxHY hn hind (fun d ↦ inv_pos.mpr (hγ d)) hlaw hx hc]
  congr 2
  dsimp only [x]
  simp only [inv_inv]

/-- Corollary of `singleEveSumRate_sop_eq_one_sub_foxHY` for scaled unit-rate independent
exponential channel gains `Y d ω = γ d * X d ω` with `X d ~ expMeasure 1`. -/
theorem singleEveSumRate_sop_stdExp_eq_one_sub_foxHY {n blockLen : ℕ} (hn : 1 ≤ n)
    (hb : 1 ≤ blockLen) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ d, ProbabilityTheory.HasLaw (X d) (ProbabilityTheory.expMeasure 1) P)
    {γ : Fin n → ℝ} (hγ : ∀ d, 0 < γ d)
    {rTh c : ℝ} (hr : 0 < rTh) (hc : 0 < c) :
    ((P.real
        {ω | rTh ≤ (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d : Fin n, (1 + γ d * X d ω))} :
        ℝ) : ℂ) =
      1 - Complex.generalizedFoxHY 1 n
        (Fin.snoc (fun d : Fin n ↦ ((0 : ℂ), (1 : ℝ), (γ d)⁻¹, (1 : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ d : Fin n, γ d) / (2 : ℝ) ^ ((blockLen : ℝ) * rTh) : ℝ) : ℂ) := by
  have hindY : ProbabilityTheory.iIndepFun (fun d ω ↦ γ d * X d ω) P :=
    ProbabilityTheory.Kernel.iIndepFun.comp hind (fun d x ↦ γ d * x)
      (fun d ↦ measurable_const_mul (γ d))
  have hlawY :
      ∀ d, ProbabilityTheory.HasLaw (fun ω ↦ γ d * X d ω)
        (ProbabilityTheory.expMeasure (γ d)⁻¹) P := fun d ↦ by
    have hscale :
        ProbabilityTheory.HasLaw (fun x : ℝ ↦ γ d * x)
          (ProbabilityTheory.expMeasure (γ d)⁻¹) (ProbabilityTheory.expMeasure 1) := by
      have hm := ProbabilityTheory.hasLaw_map (P := ProbabilityTheory.expMeasure 1)
        (measurable_const_mul (γ d)).aemeasurable
      rwa [TauCeti.Probability.expMeasure_map_const_mul (hγ d), one_div] at hm
    exact hscale.fun_comp (hlaw d)
  exact singleEveSumRate_sop_eq_one_sub_foxHY hn hb hindY hγ hlawY hr hc

end Papers.arxiv_2110_08707
