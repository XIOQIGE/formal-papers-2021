module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2104_05073.SpinCorrelators
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

/-!
# Stress Tensor Trace and Mixed Spin/Stress-Tensor Correlation Functions

This module formalizes the leading connected, full subleading `O(R⁻¹/²)`, and mixed spin /
stress-tensor correlation functions on a phase-separated strip from Alessio Squarcini,
*"Multipoint correlation functions at phase separation. Exact results from field theory"*,
`arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Stress tensor trace correlators**: `stressConnectedCorrelator`,
  `stressConnectedCorrelator_eq_spectral`, `stressConnectedCorrelator_two_pi_mul_sq`,
  `stressCorrelatorSubleading`, `stressCorrelatorSubleading_zero`,
  `stressCorrelatorSubleading_succ`.
* **Mixed spin and stress tensor correlators**: `mixedSpinStressLeading`,
  `mixedSpinStressLeading_zero`, `mixedSpinStressLeading_self`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 4.3 (`(18012021_1500)`, `(30012021_1618)`, `(30012021_1614)`): stress-tensor connected
  correlator, full `O(R⁻¹/²)` expansion, and mixed spin/stress-tensor correlators with `m = 0`
  and `m = n` consistency checks.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Real
open scoped Matrix

namespace Papers.arxiv_2104_05073

/-! ### 3. Stress Tensor Trace and Mixed Correlation Functions -/

section StressTensorAndMixed

/-- Leading connected `n`-point correlation function `(F_Θ / m) ^ n * P_n` of the stress
tensor trace `Θ` on a phase-separated strip. -/
def stressConnectedCorrelator {n : ℕ} (c : StripConfig n) (formFactorΘ : ℝ) : ℝ :=
  (formFactorΘ / c.m) ^ n * passageProb c

/-- Definitional unfolding of `stressConnectedCorrelator`. -/
theorem stressConnectedCorrelator_def {n : ℕ} (c : StripConfig n) (formFactorΘ : ℝ) :
    stressConnectedCorrelator c formFactorΘ = (formFactorΘ / c.m) ^ n * passageProb c := by
  rfl

/-- Derivation of `stressConnectedCorrelator` from the rescaled `(n + 1)`-fold spectral
functional `Lbag 1 Rbag` normalized by `partitionFunLeading c.R c.m f₀`. -/
theorem stressConnectedCorrelator_eq_spectral {n : ℕ} (c : StripConfig n)
    (formFactorΘ f₀ : ℝ) (hf₀ : f₀ ≠ 0) :
    ((‖f₀‖ ^ 2 / partitionFunLeading c.R c.m f₀ : ℝ) : ℂ) *
        (((2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) *
          formFactorΘ ^ n * Real.exp (-c.m * c.R) : ℝ) : ℂ) *
        ((2 * √Real.pi : ℝ) : ℂ)⁻¹ *
        spectralFunctional c.eta c.tau (fun _ => 1) =
      ((stressConnectedCorrelator c formFactorΘ : ℝ) : ℂ) := by
  rw [spectralFunctional_one_eq_passageProb c, stressConnectedCorrelator_def,
    partitionFunLeading_def]
  have hf_ne : ‖f₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf₀)
  have hexp_ne : Real.exp (-c.m * c.R) ≠ 0 := Real.exp_ne_zero _
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hmR_pos : 0 < c.m * c.R := mul_pos c.hm c.hR
  have h2mR : 0 < 2 / (c.m * c.R) := div_pos two_pos hmR_pos
  have hR2m : 0 < c.R / (2 * c.m) := div_pos c.hR (mul_pos two_pos c.hm)
  have hpart : (‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 / √(2 * Real.pi * c.m * c.R) * Real.exp (-c.m * c.R))) *
      Real.exp (-c.m * c.R) * (2 * √Real.pi)⁻¹ = √(c.m * c.R / 2) := by
    have hsq : √(2 * Real.pi * c.m * c.R) = √2 * √Real.pi * √(c.m * c.R) := by
      rw [show 2 * Real.pi * c.m * c.R = 2 * Real.pi * (c.m * c.R) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]
    rw [hsq, Real.sqrt_div hmR_pos.le 2]
    field_simp [hf_ne, hexp_ne, hpi_pos.ne', Real.sqrt_ne_zero'.mpr two_pos,
      Real.sqrt_ne_zero'.mpr hmR_pos]
    rw [Real.sq_sqrt two_pos.le]
  have hrpow : √(c.m * c.R / 2) * (2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) *
      (corrScale c.R c.m) ^ n = c.m ^ (-(n : ℤ)) := by
    have hsplit : (2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) =
        (2 / (c.m * c.R)) ^ ((n : ℝ) / 2) * √(2 / (c.m * c.R)) := by
      rw [add_div, Real.rpow_add h2mR, ← Real.sqrt_eq_rpow]
    have hcancel : √(c.m * c.R / 2) * √(2 / (c.m * c.R)) = 1 := by
      rw [← Real.sqrt_mul (half_pos hmR_pos).le,
        show c.m * c.R / 2 * (2 / (c.m * c.R)) = 1 by
          field_simp [hmR_pos.ne']; exact div_self hmR_pos.ne',
        Real.sqrt_one]
    have hlam_pow : (corrScale c.R c.m) ^ n = (c.R / (2 * c.m)) ^ ((n : ℝ) / 2) := by
      rw [corrScale_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n,
        ← Real.rpow_mul hR2m.le, one_div_mul_eq_div]
    have hprod_n : (2 / (c.m * c.R)) ^ ((n : ℝ) / 2) * (c.R / (2 * c.m)) ^ ((n : ℝ) / 2) =
        c.m ^ (-(n : ℤ)) := by
      rw [← Real.mul_rpow h2mR.le hR2m.le,
        show 2 / (c.m * c.R) * (c.R / (2 * c.m)) = (c.m ^ 2)⁻¹ by
          field_simp [c.hm.ne', c.hR.ne'],
        Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast c.m 2, ← Real.rpow_mul c.hm.le,
        show (2 : ℕ) * ((n : ℝ) / 2) = (n : ℝ) by norm_num; ring, ← Real.rpow_neg c.hm.le,
        show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast]
    rw [hsplit, hlam_pow]
    linear_combination
      (2 / (c.m * c.R)) ^ ((n : ℝ) / 2) * (c.R / (2 * c.m)) ^ ((n : ℝ) / 2) * hcancel + hprod_n
  have hreal : (‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 / √(2 * Real.pi * c.m * c.R) * Real.exp (-c.m * c.R))) *
      ((2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) * formFactorΘ ^ n * Real.exp (-c.m * c.R)) *
      (2 * √Real.pi)⁻¹ * (corrScale c.R c.m ^ n * passageProb c) =
      (formFactorΘ / c.m) ^ n * passageProb c := by
    calc (‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 / √(2 * Real.pi * c.m * c.R) * Real.exp (-c.m * c.R))) *
          ((2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) * formFactorΘ ^ n * Real.exp (-c.m * c.R)) *
          (2 * √Real.pi)⁻¹ * (corrScale c.R c.m ^ n * passageProb c)
        = ((‖f₀‖ ^ 2 / (‖f₀‖ ^ 2 / √(2 * Real.pi * c.m * c.R) * Real.exp (-c.m * c.R))) *
            Real.exp (-c.m * c.R) * (2 * √Real.pi)⁻¹) *
          (2 / (c.m * c.R)) ^ (((n : ℝ) + 1) / 2) * corrScale c.R c.m ^ n *
          (formFactorΘ ^ n * passageProb c) := by ring
      _ = c.m ^ (-(n : ℤ)) * (formFactorΘ ^ n * passageProb c) := by rw [hpart, hrpow]
      _ = (formFactorΘ / c.m) ^ n * passageProb c := by
          rw [zpow_neg, zpow_natCast, div_pow]; field_simp [c.hm.ne']
  exact_mod_cast hreal

/-- Specialization of `stressConnectedCorrelator` under the relativistic normalization
`F_Θ(I * π) = 2 * π * m ^ 2`. -/
theorem stressConnectedCorrelator_two_pi_mul_sq {n : ℕ} (c : StripConfig n) :
    stressConnectedCorrelator c (2 * Real.pi * c.m ^ 2) =
      (2 * Real.pi * c.m) ^ n * passageProb c := by
  rw [stressConnectedCorrelator_def]; congr 2; field_simp [c.hm.ne']

/-- Full `n`-point correlation function of the stress tensor trace `Θ` up to and including
order `R⁻¹/²`, guarded at `n = 0`. -/
def stressCorrelatorSubleading {n : ℕ} (c : StripConfig n) (vevΘ formFactorΘ : ℝ) : ℝ :=
  vevΘ ^ n +
    (if n = 0 then 0
      else vevΘ ^ (n - 1) * (formFactorΘ / c.m) *
        ∑ i : Fin n, passageProb (c.restrictSingleton i))

/-- Definitional unfolding of `stressCorrelatorSubleading`. -/
theorem stressCorrelatorSubleading_def {n : ℕ} (c : StripConfig n) (vevΘ formFactorΘ : ℝ) :
    stressCorrelatorSubleading c vevΘ formFactorΘ =
      vevΘ ^ n +
        (if n = 0 then 0
          else vevΘ ^ (n - 1) * (formFactorΘ / c.m) *
            ∑ i : Fin n, passageProb (c.restrictSingleton i)) := by
  rfl

/-- At `n = 0`, `stressCorrelatorSubleading` evaluates to `1` for every `vevΘ` (including `0`). -/
@[simp]
theorem stressCorrelatorSubleading_zero (c : StripConfig 0) (vevΘ formFactorΘ : ℝ) :
    stressCorrelatorSubleading c vevΘ formFactorΘ = 1 := by
  simp [stressCorrelatorSubleading_def]

/-- For `n + 1` insertions, `stressCorrelatorSubleading` unfolds to the vacuum offset plus the
one-connected sum over all insertion points. -/
theorem stressCorrelatorSubleading_succ {n : ℕ} (c : StripConfig (n + 1)) (vevΘ formFactorΘ : ℝ) :
    stressCorrelatorSubleading c vevΘ formFactorΘ =
      vevΘ ^ (n + 1) +
        vevΘ ^ n * (formFactorΘ / c.m) *
          ∑ i : Fin (n + 1), passageProb (c.restrictSingleton i) := by
  simp [stressCorrelatorSubleading_def]

/-- Leading connected mixed correlation function of `n - m` spin fields and `m` stress tensor
insertions (`m ≤ n`). -/
def mixedSpinStressLeading {n m : ℕ} (hm : m ≤ n) (c : StripConfig (n - m))
    (vevA vevB : Fin (n - m) → ℝ) (vevΘ : ℝ) : ℝ :=
  if h : m ≤ n then
    vevΘ ^ m * (∏ j : Fin (n - m), -((vevA j - vevB j) / 2)) * stripClusterFun c
  else False.elim (h hm)

/-- Definitional unfolding of `mixedSpinStressLeading`. -/
theorem mixedSpinStressLeading_def {n m : ℕ} (hm : m ≤ n) (c : StripConfig (n - m))
    (vevA vevB : Fin (n - m) → ℝ) (vevΘ : ℝ) :
    mixedSpinStressLeading hm c vevA vevB vevΘ =
      vevΘ ^ m * (∏ j : Fin (n - m), -((vevA j - vevB j) / 2)) * stripClusterFun c := by
  simp [mixedSpinStressLeading, hm]

/-- Consistency check `m = 0`: `mixedSpinStressLeading` reduces to the leading connected
`n`-point spin correlation function `spinConnectedCorrelator c vevA vevB`. -/
theorem mixedSpinStressLeading_zero {n : ℕ} (c : StripConfig n)
    (vevA vevB : Fin n → ℝ) (vevΘ : ℝ) :
    mixedSpinStressLeading (n := n) (m := 0) (Nat.zero_le n) c vevA vevB vevΘ =
      spinConnectedCorrelator c vevA vevB := by
  simp [mixedSpinStressLeading_def, spinConnectedCorrelator_def, vevHalfJump_def]

/-- Consistency check `m = n`: `mixedSpinStressLeading` reduces to the leading `n`-point
stress-tensor vacuum offset `vevΘ ^ n`. -/
theorem mixedSpinStressLeading_self {n : ℕ} (c : StripConfig (n - n))
    (vevA vevB : Fin (n - n) → ℝ) (vevΘ : ℝ) :
    mixedSpinStressLeading (n := n) (m := n) le_rfl c vevA vevB vevΘ = vevΘ ^ n := by
  rw [mixedSpinStressLeading_def]
  have hprod : (∏ j : Fin (n - n), -((vevA j - vevB j) / 2)) = 1 := by
    convert Finset.prod_empty
    ext j; exact absurd j.isLt (by simp)
  have hcl : stripClusterFun c = 1 := by
    have h0 : n - n = 0 := Nat.sub_self n
    generalize n - n = k at c h0
    subst h0
    exact stripClusterFun_zero c
  rw [hprod, hcl, mul_one, mul_one]

end StressTensorAndMixed

end Papers.arxiv_2104_05073
