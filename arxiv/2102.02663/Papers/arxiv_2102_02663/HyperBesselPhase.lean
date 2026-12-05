module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselZeros
public import Papers.arxiv_2102_02663.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 4 Phase Infrastructure: Hyper-Bessel Integral `\mathcal{J}_n` and Change of Variables

This module formalizes the Section 4 integral setup and phase change of variables of R. B. Paris,
*Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
(`arXiv:2102.02663`, `main.tex:299–398`):

1. Definition of `\mathcal{J}_n` (`\ref{e13}`), integrability and positivity (`0 < m`,
   `∀ j, -1 < σ j`, `0 ≤ n`), Aktas–Baricz–Singh Theorem 4 bounds, and `m = 1` Bessel reduction.
2. Repaired coefficients `hyperBesselRepairedA` (`A_0, \dots, A_4`, `\ref{e22c}`), printed `A_3`
   (`hyperBesselPrintedA3`), and `\mathcal{J}_n` asymptotic term `mathcalJAsympTerm`.
3. Order-shift zero inequality `hyperBesselSeriesFirstZero_lt_shift_one`, phase map `gPhi` /
   `invGPhi` / `psiJ` / `tauJ` / `invTauJ`, and Laplace change-of-variable reductions `(\ref{e21})`
   and `mathcalJ_eq_integral_s`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### 1. Core Definitions, Integrability, ABS Bounds, and `m = 1` Reduction -/

/-- The finite-interval hyper-Bessel integral
`\mathcal{J}_n = \int_0^{j_{\vec\sigma, 1}} (\mathcal{J}_{\sigma_1, \ldots, \sigma_m}(x))^n dx`
from `(\ref{e13})` (`main.tex:334`). -/
def mathcalJ {m : ℕ} (σ : Fin m → ℝ) (n : ℝ) : ℝ :=
  ∫ x in Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ),
    (Hypergeometric.normHyperBessel σ x) ^ n

/-- Pointwise evaluation of `mathcalJ`. -/
theorem mathcalJ_apply {m : ℕ} (σ : Fin m → ℝ) (n : ℝ) :
    mathcalJ σ n = ∫ x in Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ),
      (Hypergeometric.normHyperBessel σ x) ^ n := by rfl

/-- Integrability of `(normHyperBessel σ x) ^ n` on `(0, hyperBesselFirstZero σ)` for `0 < m`,
`∀ j, -1 < σ j`, and `0 ≤ n`. -/
theorem mathcalJ_integrableOn {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {n : ℝ} (hn : 0 ≤ n) : IntegrableOn
      (fun x : ℝ ↦ (Hypergeometric.normHyperBessel σ x) ^ n)
      (Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ)) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) _ volume)
    ((Hypergeometric.continuous_normHyperBessel σ).measurable.pow_const n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_pos := Hypergeometric.normHyperBessel_pos_of_lt_firstZero hm hσ ⟨hx.1.le, hx.2⟩
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos n).le]
  exact Real.rpow_le_one hx_pos.le (((Hypergeometric.strictAntiOn_normHyperBessel_firstZero
    hm hσ).antitoneOn ⟨le_rfl, (Hypergeometric.hyperBesselFirstZero_pos hm hσ).le⟩
    ⟨hx.1.le, hx.2.le⟩ hx.1.le).trans_eq (Hypergeometric.normHyperBessel_zero σ)) hn

/-- Strict positivity of `mathcalJ σ n` for `0 < m`, `∀ j, -1 < σ j`, and `0 ≤ n`. -/
theorem mathcalJ_pos {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {n : ℝ} (hn : 0 ≤ n) : 0 < mathcalJ σ n := by
  rw [mathcalJ_apply]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo
    fun x hx ↦ (Real.rpow_pos_of_pos (Hypergeometric.normHyperBessel_pos_of_lt_firstZero hm hσ
      ⟨hx.1.le, hx.2⟩) n).le) (mathcalJ_integrableOn hm hσ hn)).mpr ?_
  refine lt_of_lt_of_le (by simpa [Real.volume_Ioo] using
    Hypergeometric.hyperBesselFirstZero_pos hm hσ) (measure_mono fun x hx ↦ ⟨?_, hx⟩)
  exact (Real.rpow_pos_of_pos
    (Hypergeometric.normHyperBessel_pos_of_lt_firstZero hm hσ ⟨hx.1.le, hx.2⟩) n).ne'

/-- Aktas–Baricz–Singh Theorem 4 enclosure (`main.tex:325`):
`(m + 1) μ₁(σ)^{-1/(m+1)} < j_{σ,1} < (m + 1) (μ₁(σ) - μ₂(σ))^{-1/(m+1)}`. -/
theorem abs_theorem4_hyperBesselFirstZero_bounds {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    ((m : ℝ) + 1) * (Hypergeometric.hyperBesselMu σ 1) ^ (-(1 : ℝ) / (m + 1)) <
        Hypergeometric.hyperBesselFirstZero σ ∧ Hypergeometric.hyperBesselFirstZero σ <
      ((m : ℝ) + 1) * (Hypergeometric.hyperBesselMu σ 1 -
        Hypergeometric.hyperBesselMu σ 2) ^ (-(1 : ℝ) / (m + 1)) :=
  ⟨Hypergeometric.hyperBesselFirstZero_gt_aktasBariczSingh hm hσ,
    Hypergeometric.hyperBesselFirstZero_lt_aktasBariczSingh hm hσ⟩

/-- Reduction of `Hypergeometric.hyperBessel` for `m = 1`, `σ = ![ν]` (`-1 < ν`) to
`Real.besselJ ν` (`main.tex:314–316`). -/
theorem hyperBessel_finOne_eq_besselJ {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    Hypergeometric.hyperBessel ![ν] x = Real.besselJ ν x :=
  Hypergeometric.hyperBessel_finOne (fun k ↦ by linarith [k.cast_nonneg (α := ℝ)]) x

/-- Reduction of `mathcalJ ![ν] n` (`m = 1`, `-1 < ν`) to the normalized classical Bessel
integral (`main.tex:341`, `(\ref{e100})` without the `x^{2\nu - 1}` weight). -/
theorem mathcalJ_finOne_eq_besselJ {ν : ℝ} (hν : -1 < ν) (n : ℝ) :
    mathcalJ ![ν] n = ∫ x in Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero ![ν]),
      (Real.Gamma (1 + ν) * Real.besselJ ν x / (x / 2) ^ ν) ^ n := by
  rw [mathcalJ_apply]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [Hypergeometric.normHyperBessel_finOne (fun k ↦ by linarith [k.cast_nonneg (α := ℝ)]) hx.1,
    div_mul_eq_mul_div]

/-- Dimensionless parameter ratio `\gamma_k = \mu_k / \mu_1 = \prod_{j=1}^m (\sigma_j + 1) /
(\sigma_j + k)` (`main.tex:383`). -/
def hyperBesselGammaParam {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) : ℝ :=
  Hypergeometric.hyperBesselMu σ k / Hypergeometric.hyperBesselMu σ 1

/-- Pointwise evaluation of `hyperBesselGammaParam`. -/
theorem hyperBesselGammaParam_apply {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) : hyperBesselGammaParam σ k =
    Hypergeometric.hyperBesselMu σ k / Hypergeometric.hyperBesselMu σ 1 := by rfl

/-- Product form of `hyperBesselGammaParam σ k`. -/
theorem hyperBesselGammaParam_eq_prod {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    hyperBesselGammaParam σ k = ∏ j : Fin m, (σ j + 1) / (σ j + (k : ℝ)) := by
  simp only [hyperBesselGammaParam_apply, Hypergeometric.hyperBesselMu_apply,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rw [inv_div_inv]

/-- Positivity of `hyperBesselGammaParam σ k` for `1 ≤ k` when `∀ j, -1 < σ j`. -/
theorem hyperBesselGammaParam_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {k : ℕ} (hk : 1 ≤ k) : 0 < hyperBesselGammaParam σ k :=
  div_pos (Hypergeometric.hyperBesselMu_pos hσ hk) (Hypergeometric.hyperBesselMu_pos hσ le_rfl)

/-- Repaired asymptotic coefficients `A_0, \dots, A_4` of Theorem 2 (`\ref{e22c}`,
`main.tex:370–380`), restoring the omitted `-\gamma_2 ((1 + 9p + 20p^2)\gamma_2^2 -
4p(4p + 1)\gamma_2\gamma_3 + 2p^2\gamma_3\gamma_4) / 48` block inside `A_3`. -/
def hyperBesselRepairedA {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) : ℝ :=
  let p : ℝ := (m : ℝ) + 1; let g2 := hyperBesselGammaParam σ 2
  let g3 := hyperBesselGammaParam σ 3; let g4 := hyperBesselGammaParam σ 4
  let g5 := hyperBesselGammaParam σ 5; match k with
  | 0 => 1 | 1 => (1 - g2) / 2
  | 2 => (p + 3 - 6 * (p + 1) * g2 + 3 * (3 * p + 1) * g2 ^ 2 - 4 * p * g2 * g3) / 24
  | 3 => (p + 1 - (p + 1) * (4 * p + 3) * g2 + 3 * (2 * p + 1) * (3 * p + 1) * g2 ^ 2 -
      4 * p * (2 * p + 1) * g2 * g3 - g2 * ((1 + 9 * p + 20 * p ^ 2) * g2 ^ 2 -
        4 * p * (4 * p + 1) * g2 * g3 + 2 * p ^ 2 * g3 * g4)) / 48
  | 4 => (15 + 30 * p + 5 * p ^ 2 - 2 * p ^ 3 - 60 * (p + 1) ^ 2 * (2 * p + 1) * g2 +
      10 * (3 + 13 * p + 14 * p ^ 2) * g2 * (3 * (3 * p + 1) * g2 - 4 * p * g3) - 60 * (3 * p + 1)
        * g2 * ((1 + 9 * p + 20 * p ^ 2) * g2 ^ 2 - 4 * p * (4 * p + 1) * g2 * g3 + 2 * p ^ 2 * g3
        * g4) + g2 * (15 * (1 + 18 * p + 107 * p ^ 2 + 210 * p ^ 3) * g2 ^ 3 - 120 * p *
        (1 + 11 * p + 30 * p ^ 2) * g2 ^ 2 * g3 + 40 * p ^ 2 * (5 * p + 1) * g2 * g3 *
        (2 * g3 + 3 * g4) - 48 * p ^ 3 * g3 * g4 * g5)) / 5760
  | _ => 0

/-- Pointwise evaluation of `hyperBesselRepairedA`. -/
theorem hyperBesselRepairedA_apply {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    let p : ℝ := (m : ℝ) + 1; let g2 := hyperBesselGammaParam σ 2
    let g3 := hyperBesselGammaParam σ 3; let g4 := hyperBesselGammaParam σ 4
    let g5 := hyperBesselGammaParam σ 5; hyperBesselRepairedA σ k = match k with
      | 0 => 1 | 1 => (1 - g2) / 2
      | 2 => (p + 3 - 6 * (p + 1) * g2 + 3 * (3 * p + 1) * g2 ^ 2 - 4 * p * g2 * g3) / 24
      | 3 => (p + 1 - (p + 1) * (4 * p + 3) * g2 + 3 * (2 * p + 1) * (3 * p + 1) * g2 ^ 2 -
          4 * p * (2 * p + 1) * g2 * g3 - g2 * ((1 + 9 * p + 20 * p ^ 2) * g2 ^ 2 -
            4 * p * (4 * p + 1) * g2 * g3 + 2 * p ^ 2 * g3 * g4)) / 48
      | 4 => (15 + 30 * p + 5 * p ^ 2 - 2 * p ^ 3 - 60 * (p + 1) ^ 2 * (2 * p + 1) * g2 +
          10 * (3 + 13 * p + 14 * p ^ 2) * g2 * (3 * (3 * p + 1) * g2 - 4 * p * g3) -
          60 * (3 * p + 1) * g2 * ((1 + 9 * p + 20 * p ^ 2) * g2 ^ 2 - 4 * p * (4 * p + 1) * g2 *
            g3 + 2 * p ^ 2 * g3 * g4) + g2 * (15 * (1 + 18 * p + 107 * p ^ 2 + 210 * p ^ 3) *
            g2 ^ 3 - 120 * p * (1 + 11 * p + 30 * p ^ 2) * g2 ^ 2 * g3 + 40 * p ^ 2 * (5 * p + 1)
            * g2 * g3 * (2 * g3 + 3 * g4) - 48 * p ^ 3 * g3 * g4 * g5)) / 5760
      | _ => 0 := by rfl

/-- The printed (incomplete) coefficient `A_3` in `main.tex:372` (`\ref{e22c}`). -/
def hyperBesselPrintedA3 {m : ℕ} (σ : Fin m → ℝ) : ℝ :=
  let p : ℝ := (m : ℝ) + 1; let g2 := hyperBesselGammaParam σ 2
  let g3 := hyperBesselGammaParam σ 3
  (p + 1 - (p + 1) * (4 * p + 3) * g2 + 3 * (2 * p + 1) * (3 * p + 1) * g2 ^ 2 -
    4 * p * (2 * p + 1) * g2 * g3) / 48

/-- Pointwise evaluation of `hyperBesselPrintedA3`. -/
theorem hyperBesselPrintedA3_apply {m : ℕ} (σ : Fin m → ℝ) : hyperBesselPrintedA3 σ =
    (((m : ℝ) + 1) + 1 - (((m : ℝ) + 1) + 1) * (4 * ((m : ℝ) + 1) + 3) *
      hyperBesselGammaParam σ 2 + 3 * (2 * ((m : ℝ) + 1) + 1) * (3 * ((m : ℝ) + 1) + 1) *
        hyperBesselGammaParam σ 2 ^ 2 - 4 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) *
        hyperBesselGammaParam σ 2 * hyperBesselGammaParam σ 3) / 48 := by rfl

/-- Explicit `k`-th term (`k < 5`) of Theorem 2 (`\ref{e23}`, `main.tex:395`) using
`hyperBesselRepairedA σ k` (equal to `0` for `k ≥ 5`; see `hyperBesselCoeffA` in
`HyperBesselIntegral` for the all-orders coefficients `k : ℕ`). -/
def mathcalJAsympTerm {m : ℕ} (σ : Fin m → ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  let p : ℝ := (m : ℝ) + 1
  (p / (n * Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
    ((-1 : ℝ) ^ k * hyperBesselRepairedA σ k / (n * p) ^ k) * Real.Gamma ((k : ℝ) + 1 / p + 1)

/-- Pointwise evaluation of `mathcalJAsympTerm`. -/
theorem mathcalJAsympTerm_apply {m : ℕ} (σ : Fin m → ℝ) (n : ℝ) (k : ℕ) :
    mathcalJAsympTerm σ n k =
      (((m : ℝ) + 1) / (n * Hypergeometric.hyperBesselMu σ 1) ^ (1 / ((m : ℝ) + 1))) *
        ((-1 : ℝ) ^ k * hyperBesselRepairedA σ k / (n * ((m : ℝ) + 1)) ^ k) *
        Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1) + 1) := by rfl

/-! ### 2. Order-Shift Zero Inequality, Phase Map, and Change of Variables (`\ref{e21}`) -/

private lemma hyperBesselMu_mul_prod_shift {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    Hypergeometric.hyperBesselMu σ 1 * ∏ i ∈ Finset.Icc 1 k,
        Hypergeometric.hyperBesselMu (fun j ↦ σ j + 1) i =
      ∏ i ∈ Finset.Icc 1 (k + 1), Hypergeometric.hyperBesselMu σ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ← mul_assoc,
      ih, Hypergeometric.hyperBesselMu_add_one]

private lemma prod_Icc_hyperBesselMu_update {m : ℕ} (τ : Fin m → ℝ) (r : Fin m)
    (hτ : ∀ j : Fin m, -1 < τ j) (k : ℕ) :
    (τ r + 1 + (k : ℝ)) * ∏ i ∈ Finset.Icc 1 k,
        Hypergeometric.hyperBesselMu (Function.update τ r (τ r + 1)) i =
      (τ r + 1) * ∏ i ∈ Finset.Icc 1 k, Hypergeometric.hyperBesselMu τ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (τ r + 1 + ((k + 1 : ℕ) : ℝ)) * Hypergeometric.hyperBesselMu
        (Function.update τ r (τ r + 1)) (k + 1) =
        (τ r + 1 + (k : ℝ)) * Hypergeometric.hyperBesselMu τ (k + 1) := by
      simp only [Hypergeometric.hyperBesselMu_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ r), Function.update_self, Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      push_cast; field_simp [(by linarith [hτ r] : τ r + 1 + ((k : ℝ) + 1) ≠ 0),
        (by linarith [hτ r] : τ r + ((k : ℝ) + 1) ≠ 0)]; ring
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ← mul_assoc,
      mul_right_comm _ _ (Hypergeometric.hyperBesselMu _ (k + 1)), hstep, mul_assoc,
      mul_left_comm (τ r + 1 + (k : ℝ)), ih]; ring

private lemma update_hyperBesselSeries_deriv_identity {m : ℕ} (τ : Fin m → ℝ) (r : Fin m)
    (hτ : ∀ j : Fin m, -1 < τ j) (u : ℝ) :
    (τ r + 1) * Hypergeometric.hyperBesselSeries (Function.update τ r (τ r + 1)) u +
        u * deriv (Hypergeometric.hyperBesselSeries (Function.update τ r (τ r + 1))) u =
      (τ r + 1) * Hypergeometric.hyperBesselSeries τ u := by
  let τ' := Function.update τ r (τ r + 1)
  let c : ℕ → ℝ | 0 => 0 | k + 1 => u * (-Hypergeometric.hyperBesselMu τ' 1 * ((-1 : ℝ) ^ k *
    (∏ i ∈ Finset.Icc 1 k, Hypergeometric.hyperBesselMu (fun j ↦ τ' j + 1) i) *
      u ^ k / (k ! : ℝ)))
  have hc : HasSum c (u * deriv (Hypergeometric.hyperBesselSeries τ') u) := by
    rw [← zero_add (u * deriv _ u), (Hypergeometric.hasDerivAt_hyperBesselSeries τ' u).deriv]
    exact (hasSum_nat_add_iff' 1).mp (by simpa [c] using ((Hypergeometric.hasSum_hyperBesselSeries
      (fun j ↦ τ' j + 1) u).mul_left (-Hypergeometric.hyperBesselMu τ' 1)).mul_left u)
  have hterm : ∀ k : ℕ, (τ r + 1) * ((-1 : ℝ) ^ k * (∏ i ∈ Finset.Icc 1 k,
      Hypergeometric.hyperBesselMu τ' i) * u ^ k / (k ! : ℝ)) + c k = (τ r + 1) * ((-1 : ℝ) ^ k *
      (∏ i ∈ Finset.Icc 1 k, Hypergeometric.hyperBesselMu τ i) * u ^ k / (k ! : ℝ)) := fun
    | 0 => by simp [c]
    | k + 1 => by
      have hid := prod_Icc_hyperBesselMu_update τ r hτ (k + 1); push_cast at hid
      dsimp only [c]; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ u k, pow_succ (-1 : ℝ) k]
      push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k ! : ℝ) ≠ 0)]
      linear_combination (u ^ k * u) *
        (-((k : ℝ) + 1) * hyperBesselMu_mul_prod_shift τ' k - hid)
  exact (((Hypergeometric.hasSum_hyperBesselSeries τ' u).mul_left (τ r + 1)).add hc |>.congr_fun
    fun k ↦ (hterm k).symm).unique ((Hypergeometric.hasSum_hyperBesselSeries τ u).mul_left _)

private lemma hyperBesselSeriesFirstZero_lt_update {m : ℕ} (hm : 0 < m)
    (τ : Fin m → ℝ) (r : Fin m) (hτ : ∀ j : Fin m, -1 < τ j) :
    Hypergeometric.hyperBesselSeriesFirstZero τ <
      Hypergeometric.hyperBesselSeriesFirstZero (Function.update τ r (τ r + 1)) := by
  let τ' := Function.update τ r (τ r + 1); let u₁' := Hypergeometric.hyperBesselSeriesFirstZero τ'
  have hτ' : ∀ j : Fin m, -1 < τ' j := fun j ↦ by
    by_cases hj : j = r <;> simp [τ', hj] <;> linarith [hτ r, hτ j]
  have hu₁'_pos := Hypergeometric.hyperBesselSeriesFirstZero_pos hm hτ'
  have ha : 0 < τ r + 1 := by linarith [hτ r]
  by_contra! hle; let f : ℝ → ℝ := fun u ↦ u ^ (τ r + 1) * Hypergeometric.hyperBesselSeries τ' u
  have hlt := strictMonoOn_of_deriv_pos (f := f) (convex_Icc 0 u₁')
    ((continuous_iff_continuousAt.mpr fun u ↦ (Real.continuousAt_rpow_const u _ (Or.inr ha.le)
      ).mul (Hypergeometric.continuous_hyperBesselSeries τ').continuousAt).continuousOn)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hmul := ((hasDerivAt_id' u).rpow_const (p := τ r + 1) (Or.inl hu.1.ne')).mul
        (Hypergeometric.analyticOnNhd_hyperBesselSeries τ' u trivial).differentiableAt.hasDerivAt
      rw [show deriv f u = (τ r + 1) * u ^ (τ r) * Hypergeometric.hyperBesselSeries τ u by
        change deriv ((fun y ↦ y ^ (τ r + 1)) * Hypergeometric.hyperBesselSeries τ') u = _
        rw [hmul.deriv, show τ r + 1 - 1 = τ r by ring, Real.rpow_add hu.1, Real.rpow_one]
        linear_combination u ^ (τ r) * update_hyperBesselSeries_deriv_identity τ r hτ u]
      exact mul_pos (mul_pos ha (Real.rpow_pos_of_pos hu.1 _))
        (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero hu.1.le (hu.2.trans_le hle)))
    (left_mem_Icc.mpr hu₁'_pos.le) (right_mem_Icc.mpr hu₁'_pos.le) hu₁'_pos
  dsimp only [f, u₁'] at hlt
  simp only [Real.zero_rpow ha.ne', zero_mul, Hypergeometric.hyperBesselSeries_firstZero hm hτ',
    mul_zero, lt_self_iff_false] at hlt

/-- The first positive zero of `hyperBesselSeries` strictly increases when shifting all parameters
`σ ↦ σ + 1` (`0 < m`, `∀ j, -1 < σ j`). -/
theorem hyperBesselSeriesFirstZero_lt_shift_one {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : Hypergeometric.hyperBesselSeriesFirstZero σ <
      Hypergeometric.hyperBesselSeriesFirstZero (fun j : Fin m ↦ σ j + 1) := by
  let τ : ℕ → Fin m → ℝ := fun k j ↦ if j.1 < k then σ j + 1 else σ j
  have hτ (k j) : -1 < τ k j := by dsimp only [τ]; split_ifs <;> linarith [hσ j]
  have hupd (k : ℕ) (hk : k < m) :
      τ (k + 1) = Function.update (τ k) ⟨k, hk⟩ (τ k ⟨k, hk⟩ + 1) := by
    ext j; by_cases hj : j = ⟨k, hk⟩
    · subst hj; simp [τ]
    · rw [Function.update_of_ne hj]; simp only [τ]; have : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      rw [if_congr (by omega : j.1 < k + 1 ↔ j.1 < k) rfl rfl]
  have hchain : ∀ k, k + 1 ≤ m → Hypergeometric.hyperBesselSeriesFirstZero σ <
      Hypergeometric.hyperBesselSeriesFirstZero (τ (k + 1)) := fun k ↦ by
    induction k with
    | zero => intro hk; rw [hupd 0 hk, show τ 0 = σ by ext j; simp [τ]]
              exact hyperBesselSeriesFirstZero_lt_update hm σ ⟨0, hk⟩ hσ
    | succ k ih => intro hk; exact (ih (by omega)).trans (hupd (k + 1) hk ▸
        hyperBesselSeriesFirstZero_lt_update hm (τ (k + 1)) ⟨k + 1, hk⟩ (hτ _))
  convert hchain (m - 1) (by omega) using 2
  ext j; dsimp only [τ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by have := j.isLt; omega) h]

/-- Logarithmic phase `g_Φ(u) = -log (₀F_m(; σ + 1; -u))` in `u = (x / (m + 1))^(m + 1)`. -/
def gPhi {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) : ℝ := -Real.log (Hypergeometric.hyperBesselSeries σ u)

/-- Pointwise evaluation of `gPhi`. -/
theorem gPhi_apply {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) :
    gPhi σ u = -Real.log (Hypergeometric.hyperBesselSeries σ u) := by rfl

/-- Origin value `gPhi σ 0 = 0`. -/
theorem gPhi_zero {m : ℕ} (σ : Fin m → ℝ) : gPhi σ 0 = 0 := by simp [gPhi_apply]

/-- Analyticity of `gPhi σ` at any point `u` where `0 < hyperBesselSeries σ u`. -/
theorem analyticAt_gPhi {m : ℕ} (σ : Fin m → ℝ) {u : ℝ}
    (hu : 0 < Hypergeometric.hyperBesselSeries σ u) : AnalyticAt ℝ (gPhi σ) u :=
  ((Hypergeometric.analyticOnNhd_hyperBesselSeries σ u trivial).log hu).neg.congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- Derivative of `gPhi σ` at any `u` where `0 < hyperBesselSeries σ u`. -/
theorem hasDerivAt_gPhi {m : ℕ} (σ : Fin m → ℝ) {u : ℝ}
    (hu : 0 < Hypergeometric.hyperBesselSeries σ u) :
    HasDerivAt (gPhi σ) (Hypergeometric.hyperBesselMu σ 1 *
      Hypergeometric.hyperBesselSeries (fun j : Fin m ↦ σ j + 1) u /
      Hypergeometric.hyperBesselSeries σ u) u :=
  ((Hypergeometric.hasDerivAt_hyperBesselSeries σ u).log hu.ne').neg.congr_deriv (by ring)

/-- Origin slope `deriv (gPhi σ) 0 = μ₁(σ)`. -/
theorem deriv_gPhi_zero {m : ℕ} (σ : Fin m → ℝ) :
    deriv (gPhi σ) 0 = Hypergeometric.hyperBesselMu σ 1 := by
  simpa using (hasDerivAt_gPhi σ (by simp : 0 < Hypergeometric.hyperBesselSeries σ 0)).deriv

/-- Positivity of `deriv (gPhi σ) u` on `[0, hyperBesselSeriesFirstZero σ)` for `0 < m` and
`∀ j, -1 < σ j`. -/
theorem deriv_gPhi_pos_of_mem_Ico {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {u : ℝ}
    (hu : u ∈ Set.Ico 0 (Hypergeometric.hyperBesselSeriesFirstZero σ)) : 0 < deriv (gPhi σ) u := by
  have hu_pos := Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero hu.1 hu.2
  rw [(hasDerivAt_gPhi σ hu_pos).deriv]
  exact div_pos (mul_pos (Hypergeometric.hyperBesselMu_pos hσ le_rfl)
    (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero hu.1
      (hu.2.trans (hyperBesselSeriesFirstZero_lt_shift_one hm hσ)))) hu_pos

/-- Strict monotonicity of `gPhi σ` on `[0, hyperBesselSeriesFirstZero σ)` for `0 < m` and
`∀ j, -1 < σ j`. -/
theorem strictMonoOn_gPhi {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    StrictMonoOn (gPhi σ) (Set.Ico 0 (Hypergeometric.hyperBesselSeriesFirstZero σ)) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 _) (fun _ hu ↦ (analyticAt_gPhi σ
    (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero
      hu.1 hu.2)).continuousAt.continuousWithinAt)
    fun _ hu ↦ deriv_gPhi_pos_of_mem_Ico hm hσ (Ioo_subset_Ico_self (by rwa [interior_Ico] at hu))

/-- Blowup `gPhi σ u → +∞` as `u → (hyperBesselSeriesFirstZero σ)⁻`. -/
theorem tendsto_gPhi_nhdsLT {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    Tendsto (gPhi σ) (𝓝[<] (Hypergeometric.hyperBesselSeriesFirstZero σ)) atTop := by
  refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_))
  · rw [← Hypergeometric.hyperBesselSeries_firstZero hm hσ]
    exact ((Hypergeometric.continuous_hyperBesselSeries σ).tendsto _).mono_left nhdsWithin_le_nhds
  · exact Filter.Eventually.mono (Ioo_mem_nhdsLT
      (Hypergeometric.hyperBesselSeriesFirstZero_pos hm hσ)) fun _ hu ↦
      Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero hu.1.le hu.2

/-- Bijectivity `gPhi σ '' Set.Ioo 0 u₁ = Set.Ioi 0`. -/
theorem image_gPhi_Ioo {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    gPhi σ '' Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) = Set.Ioi 0 :=
  image_Ioo_zero_eq_Ioi_zero (Hypergeometric.hyperBesselSeriesFirstZero_pos hm hσ)
    (fun _ hu ↦ (analyticAt_gPhi σ (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero
      hu.1 hu.2)).continuousAt.continuousWithinAt) (gPhi_zero σ) (strictMonoOn_gPhi hm hσ)
    (tendsto_gPhi_nhdsLT hm hσ)

/-- Inverse `u = v(s)` of `s = gPhi σ u` mapping `(0, ∞)` onto `(0, u₁)` (and `0` for `s ≤ 0`). -/
def invGPhi {m : ℕ} (σ : Fin m → ℝ) (s : ℝ) : ℝ := if 0 < s then Function.invFun (fun u : ℝ ↦
  if u ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) then gPhi σ u else 0) s else 0

/-- Pointwise evaluation of `invGPhi`. -/
theorem invGPhi_apply {m : ℕ} (σ : Fin m → ℝ) (s : ℝ) : invGPhi σ s = if 0 < s then
    Function.invFun (fun u : ℝ ↦
      if u ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) then gPhi σ u else 0) s
  else 0 := by rfl

/-- Origin value `invGPhi σ 0 = 0`. -/
theorem invGPhi_zero {m : ℕ} (σ : Fin m → ℝ) : invGPhi σ 0 = 0 := by simp [invGPhi_apply]

private lemma invGPhi_spec {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {s : ℝ} (hs : 0 < s) :
    invGPhi σ s ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) ∧
      gPhi σ (invGPhi σ s) = s := by
  let phiFun : ℝ → ℝ := fun u ↦
    if u ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) then gPhi σ u else 0
  obtain ⟨u, hu, hgu⟩ := (image_gPhi_Ioo hm hσ).symm.subset hs
  have hval := Function.invFun_eq (⟨u, by dsimp [phiFun]; split_ifs; exact hgu⟩ : ∃ x, phiFun x = s)
  rw [invGPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hmem : Function.invFun phiFun s ∈
      Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) := by_contra fun hnot ↦ by
    dsimp only [phiFun] at hval hnot; split_ifs at hval; linarith
  exact ⟨hmem, by dsimp [phiFun] at hval hmem; split_ifs at hval; exact hval⟩

/-- Range inclusion `invGPhi σ s ∈ Set.Ioo 0 (hyperBesselSeriesFirstZero σ)` for `0 < s`. -/
theorem invGPhi_mem_Ioo {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {s : ℝ} (hs : 0 < s) :
    invGPhi σ s ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) :=
  (invGPhi_spec hm hσ hs).1

/-- Right inverse `gPhi σ (invGPhi σ s) = s` for `0 < s`. -/
theorem gPhi_invGPhi {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {s : ℝ} (hs : 0 < s) : gPhi σ (invGPhi σ s) = s :=
  (invGPhi_spec hm hσ hs).2

/-- Left inverse `invGPhi σ (gPhi σ u) = u` for `u ∈ Set.Ioo 0 u₁`. -/
theorem invGPhi_gPhi {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ)) :
    invGPhi σ (gPhi σ u) = u :=
  (strictMonoOn_gPhi hm hσ).injOn (Ioo_subset_Ico_self (invGPhi_mem_Ioo hm hσ
    ((image_gPhi_Ioo hm hσ).subset ⟨u, hu, rfl⟩))) (Ioo_subset_Ico_self hu)
    (gPhi_invGPhi hm hσ ((image_gPhi_Ioo hm hσ).subset ⟨u, hu, rfl⟩))

/-- Right limit `invGPhi σ s → 0` as `s → 0⁺`. -/
theorem tendsto_invGPhi_nhdsGT_zero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : Tendsto (invGPhi σ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let u₁ := Hypergeometric.hyperBesselSeriesFirstZero σ; let δu : ℝ := min (ε / 2) (u₁ / 2)
  have hu₁ := Hypergeometric.hyperBesselSeriesFirstZero_pos hm hσ
  have hδu : 0 < δu ∧ δu < u₁ :=
    ⟨lt_min (half_pos hε) (half_pos hu₁), (min_le_right _ _).trans_lt (half_lt_self hu₁)⟩
  filter_upwards [Ioo_mem_nhdsGT (gPhi_zero σ ▸ strictMonoOn_gPhi hm hσ
    (left_mem_Ico.mpr hu₁) ⟨hδu.1.le, hδu.2⟩ hδu.1)] with s hs
  have hmem := invGPhi_mem_Ioo hm hσ hs.1; rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
  exact (lt_of_not_ge fun hle ↦ hs.2.not_ge <| gPhi_invGPhi hm hσ hs.1 ▸
    (strictMonoOn_gPhi hm hσ).monotoneOn ⟨hδu.1.le, hδu.2⟩ (Ioo_subset_Ico_self hmem)
      hle).trans_le ((min_le_left _ _).trans_lt (half_lt_self hε)).le

/-- Logarithmic phase `\psi(x) = -\log \mathcal{J}_{\vec\sigma}(x)` (`main.tex:349`). -/
def psiJ {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ := -Real.log (Hypergeometric.normHyperBessel σ x)

/-- Pointwise evaluation of `psiJ`. -/
theorem psiJ_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    psiJ σ x = -Real.log (Hypergeometric.normHyperBessel σ x) := by rfl

/-- Fractional phase map `\tau(x) = \psi(x)^{1 / (m + 1)}` (`main.tex:351`). -/
def tauJ {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ := (psiJ σ x) ^ ((1 : ℝ) / ((m : ℝ) + 1))

/-- Pointwise evaluation of `tauJ`. -/
theorem tauJ_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    tauJ σ x = (psiJ σ x) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by rfl

/-- Global inverse `x(\tau) = (m + 1) v(\tau^{m + 1})^{1 / (m + 1)}` of `\tau = \psi(x)^{1/(m+1)}`
on `(0, ∞)` (and `0` for `τ ≤ 0`). -/
def invTauJ {m : ℕ} (σ : Fin m → ℝ) (τ : ℝ) : ℝ := if 0 < τ then
  ((m : ℝ) + 1) * (invGPhi σ (τ ^ ((m : ℝ) + 1))) ^ ((1 : ℝ) / ((m : ℝ) + 1)) else 0

/-- Pointwise evaluation of `invTauJ`. -/
theorem invTauJ_apply {m : ℕ} (σ : Fin m → ℝ) (τ : ℝ) : invTauJ σ τ = if 0 < τ then
    ((m : ℝ) + 1) * (invGPhi σ (τ ^ ((m : ℝ) + 1))) ^ ((1 : ℝ) / ((m : ℝ) + 1)) else 0 := by rfl

private lemma rpow_succ_inv_pow {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) = x := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul hx, show ((1 : ℝ) / ((m : ℝ) + 1)) *
    ((m + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp [hm1.ne'], Real.rpow_one]

private lemma invTauJ_mem_Ioo {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {τ : ℝ} (hτ : 0 < τ) : invTauJ σ τ ∈ Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ) := by
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hu := invGPhi_mem_Ioo hm hσ (Real.rpow_pos_of_pos hτ ((m : ℝ) + 1))
  rw [invTauJ_apply, ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
    Hypergeometric.hyperBesselFirstZero_eq_mul_rpow hm hσ]
  exact ⟨mul_pos hp (Real.rpow_pos_of_pos hu.1 _),
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu.1.le hu.2 (by positivity)) hp⟩

private lemma tauJ_invTauJ {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {τ : ℝ} (hτ : 0 < τ) : tauJ σ (invTauJ σ τ) = τ := by
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : 0 < τ ^ ((m : ℝ) + 1) := Real.rpow_pos_of_pos hτ _
  rw [tauJ_apply, psiJ_apply, Hypergeometric.normHyperBessel_eq_hyperBesselSeries, invTauJ_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hτ h, mul_div_cancel_left₀ _ hp.ne',
    rpow_succ_inv_pow (invGPhi_mem_Ioo hm hσ hs).1.le, ← gPhi_apply, gPhi_invGPhi hm hσ hs,
    ← Real.rpow_mul hτ.le, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma tauJ_cov_props {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    let p : ℝ := (m : ℝ) + 1; let j₁ := Hypergeometric.hyperBesselFirstZero σ
    let τ' : ℝ → ℝ := fun x ↦ (1 / p) * (psiJ σ x) ^ (1 / p - 1) *
      (deriv (gPhi σ) ((x / p) ^ (m + 1)) * (x / p) ^ m)
    StrictMonoOn (tauJ σ) (Set.Ioo 0 j₁) ∧ tauJ σ '' Set.Ioo 0 j₁ = Set.Ioi 0 ∧
      (∀ x ∈ Set.Ioo 0 j₁, HasDerivAt (tauJ σ) (τ' x) x) ∧
      (∀ x ∈ Set.Ioo 0 j₁, 0 < τ' x) ∧ (∀ x ∈ Set.Ioo 0 j₁, 0 < psiJ σ x) := by
  intro p j₁ τ'; have hp : 0 < p := by positivity
  have hu_mem (x : ℝ) (hx : x ∈ Set.Ioo 0 j₁) :
      (x / p) ^ (m + 1) ∈ Set.Ioo 0 (Hypergeometric.hyperBesselSeriesFirstZero σ) :=
    ⟨pow_pos (div_pos hx.1 hp) _, (pow_lt_pow_left₀ ((div_lt_iff₀ hp).mpr <| by
        simpa [p, j₁, Hypergeometric.hyperBesselFirstZero_eq_mul_rpow hm hσ, mul_comm] using hx.2)
      (div_nonneg hx.1.le hp.le) (Nat.succ_ne_zero m)).trans_eq
      (rpow_succ_inv_pow (Hypergeometric.hyperBesselSeriesFirstZero_pos hm hσ).le)⟩
  have hpsi_eq (x : ℝ) (_ : x ∈ Set.Ioo 0 j₁) : psiJ σ x = gPhi σ ((x / p) ^ (m + 1)) := by
    rw [psiJ_apply, gPhi_apply, Hypergeometric.normHyperBessel_eq_hyperBesselSeries]
  have hpsi_pos (x : ℝ) (hx : x ∈ Set.Ioo 0 j₁) : 0 < psiJ σ x := (hpsi_eq x hx).symm ▸
    gPhi_zero σ ▸ strictMonoOn_gPhi hm hσ (left_mem_Ico.mpr
      (Hypergeometric.hyperBesselSeriesFirstZero_pos hm hσ)) (Ioo_subset_Ico_self (hu_mem x hx))
      (hu_mem x hx).1
  have hτ_deriv (x : ℝ) (hx : x ∈ Set.Ioo 0 j₁) : HasDerivAt (tauJ σ) (τ' x) x :=
    ((((analyticAt_gPhi σ (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero (hu_mem x hx).1.le
      (hu_mem x hx).2)).differentiableAt.hasDerivAt.comp x (((hasDerivAt_id' x).div_const p).pow
      (m + 1))).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx)
      hpsi_eq)).rpow_const (Or.inl (hpsi_pos x hx).ne')).congr_deriv
      (by dsimp only [τ', p]; push_cast; field_simp [hp.ne'])
  have hτ_pos (x : ℝ) (hx : x ∈ Set.Ioo 0 j₁) : 0 < τ' x := mul_pos (mul_pos (one_div_pos.mpr hp)
    (Real.rpow_pos_of_pos (hpsi_pos x hx) _)) (mul_pos (deriv_gPhi_pos_of_mem_Ico hm hσ
    (Ioo_subset_Ico_self (hu_mem x hx))) (pow_pos (div_pos hx.1 hp) m))
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo 0 j₁)
      (fun x hx ↦ (hτ_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hτ_deriv x (interior_subset hx)).deriv ▸ hτ_pos x (interior_subset hx)),
    subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact Real.rpow_pos_of_pos (hpsi_pos x hx) _)
      (fun τ (hτ : 0 < τ) ↦ ⟨invTauJ σ τ, invTauJ_mem_Ioo hm hσ hτ, tauJ_invTauJ hm hσ hτ⟩),
    hτ_deriv, hτ_pos, hpsi_pos⟩

/-- Differentiability of `invTauJ σ` on `(0, ∞)` for `0 < m` and `∀ j, -1 < σ j`. -/
theorem differentiableAt_invTauJ {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {τ : ℝ} (hτ : 0 < τ) : DifferentiableAt ℝ (invTauJ σ) τ := by
  obtain ⟨hτ_mono, hτ_img, hτ_deriv, hτ_pos, _⟩ := tauJ_cov_props hm hσ
  exact ((strictMonoOn_and_hasDerivAt_inverse isOpen_Ioo hτ_mono hτ_img hτ_deriv hτ_pos
    (fun _ ht ↦ invTauJ_mem_Ioo hm hσ ht) (fun _ ht ↦ tauJ_invTauJ hm hσ ht)).2.2 τ
    hτ).differentiableAt

/-- Exponential-phase form of `\mathcal{J}_n` (`main.tex:350`):
`\mathcal{J}_n = \int_0^{j_{\vec\sigma, 1}} e^{-n \psi(x)} dx`. -/
theorem mathcalJ_eq_integral_exp_neg_psi {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (n : ℝ) : mathcalJ σ n =
    ∫ x in Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ), Real.exp (-n * psiJ σ x) := by
  rw [mathcalJ_apply]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [psiJ_apply, neg_mul_neg, mul_comm n, Real.rpow_def_of_pos
    (Hypergeometric.normHyperBessel_pos_of_lt_firstZero hm hσ ⟨hx.1.le, hx.2⟩)]

/-- Change-of-variable identity (`\ref{e21}`, `main.tex:353`):
`\mathcal{J}_n = \int_0^\infty e^{-n \tau^p} (dx / d\tau) d\tau`. -/
theorem mathcalJ_eq_integral_tau {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (n : ℝ) :
    (IntegrableOn (fun x : ℝ ↦ (Hypergeometric.normHyperBessel σ x) ^ n)
        (Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ)) volume ↔
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-n * τ ^ ((m : ℝ) + 1)) * deriv (invTauJ σ) τ)
        (Set.Ioi 0) volume) ∧ mathcalJ σ n =
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-n * τ ^ ((m : ℝ) + 1)) * deriv (invTauJ σ) τ := by
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨hτ_mono, hτ_img, hτ_deriv, hτ_pos, hpsi_pos⟩ := tauJ_cov_props hm hσ
  have hcov := integrableOn_iff_and_integral_eq_inverse isOpen_Ioo hτ_mono hτ_img hτ_deriv hτ_pos
    (fun _ hτ ↦ invTauJ_mem_Ioo hm hσ hτ) (fun _ hτ ↦ tauJ_invTauJ hm hσ hτ)
    (fun x ↦ (Hypergeometric.normHyperBessel σ x) ^ n)
  have hcongr : Set.EqOn
      (fun τ : ℝ ↦ deriv (invTauJ σ) τ * (Hypergeometric.normHyperBessel σ (invTauJ σ τ)) ^ n)
      (fun τ : ℝ ↦ Real.exp (-n * τ ^ ((m : ℝ) + 1)) * deriv (invTauJ σ) τ) (Set.Ioi 0) := by
    intro τ (hτ : 0 < τ); have hx_mem := invTauJ_mem_Ioo hm hσ hτ
    have hpow : τ ^ ((m : ℝ) + 1) = psiJ σ (invTauJ σ τ) := by
      nth_rw 1 [← tauJ_invTauJ hm hσ hτ]; rw [tauJ_apply, ← Real.rpow_mul (hpsi_pos _ hx_mem).le,
        one_div_mul_cancel hp.ne', Real.rpow_one]
    dsimp only; rw [Real.rpow_def_of_pos (Hypergeometric.normHyperBessel_pos_of_lt_firstZero hm hσ
      ⟨hx_mem.1.le, hx_mem.2⟩), ← neg_neg (Real.log _), ← psiJ_apply, ← hpow,
      mul_comm (deriv _ τ)]; ring_nf
  exact ⟨hcov.1.trans (integrableOn_congr_fun hcongr measurableSet_Ioi),
    (mathcalJ_apply σ n ▸ hcov.2).trans (setIntegral_congr_fun measurableSet_Ioi hcongr)⟩

/-- Reduction of `\mathcal{J}_n` to a standard Laplace integral in `s = \tau^{m + 1}` via
`Defs.integral_Ioi_exp_neg_mul_rpow_mul`. -/
theorem mathcalJ_eq_integral_s {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (n : ℝ) : let p : ℝ := (m : ℝ) + 1
    (IntegrableOn (fun x : ℝ ↦ (Hypergeometric.normHyperBessel σ x) ^ n)
        (Set.Ioo 0 (Hypergeometric.hyperBesselFirstZero σ)) volume ↔
      IntegrableOn (fun s : ℝ ↦ Real.exp (-n * s) *
        (p⁻¹ * s ^ (p⁻¹ - 1) * deriv (invTauJ σ) (s ^ p⁻¹))) (Set.Ioi 0) volume) ∧
      mathcalJ σ n = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-n * s) *
        (p⁻¹ * s ^ (p⁻¹ - 1) * deriv (invTauJ σ) (s ^ p⁻¹)) :=
  let h1 := mathcalJ_eq_integral_tau hm hσ n
  let h2 := integral_Ioi_exp_neg_mul_rpow_mul (by positivity : (0 : ℝ) < (m : ℝ) + 1) n _
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩


end Papers.arxiv_2102_02663

end
