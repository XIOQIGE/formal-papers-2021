module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.MacdonaldKernel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete Macdonald Weight and Parameter Differentiability

Properties of the discrete orthogonality weight
$\omega_k^\nu(t, \lambda) = \rho_{k + \nu + 1}(t) \lambda^k / k!$ from Section 1 and Section 2 of
Semyon Yakubovich, *Discrete orthogonal polynomials associated with Macdonald function*
(`main.tex`), including positivity, the Meixner boundary limit at
$t = 0$, Gamma majorization, power-moment summability, the Pearson three-term difference equation,
partial differential-difference equations in $t$ and $\lambda$, the second-order ODE in $t$, and
term-by-term parameter differentiability of power-moment and polynomial-weighted series.

## Main declarations

- **Discrete weight $\omega_k^\nu(t, \lambda)$ and summability**:
  - `macdonaldWeight`, `macdonaldWeight_def`, `macdonaldWeight_pos`,
    `macdonaldWeight_zero_time`, `mul_macdonaldWeight_succ`, `macdonaldWeight_le_gamma_mul`,
    `summable_pow_mul_gamma_div_factorial`, `summable_pow_mul_macdonaldWeight`: definition,
    positivity, Meixner limit at $t = 0$, parameter shift, Gamma majorization, and power-moment
    summability for $0 \le \lambda < 1$.
- **Difference and differential equations**:
  - `macdonaldWeight_pearson`, `hasDerivAt_macdonaldWeight_time`, `deriv_macdonaldWeight_time`,
    `hasDerivAt_macdonaldWeight_time_zero`, `deriv_macdonaldWeight_time_zero`,
    `hasDerivAt_macdonaldWeight_lam`, `lam_mul_deriv_macdonaldWeight_lam`, `macdonaldWeight_pde`,
    `macdonaldWeight_ode`: Pearson difference equation, partial derivatives in $t$ and $\lambda$,
    partial differential-difference equation, and second-order ODE in $t$.
- **Parameter differentiability of weighted series**:
  - `hasDerivAt_tsum_eval_mul_macdonaldWeight_time`,
    `differentiableAt_tsum_pow_mul_macdonaldWeight_time`,
    `differentiableAt_tsum_pow_mul_macdonaldWeight_lam`: term-by-term differentiation in $t$ and
    $\lambda$ for power-moment series and $C^1$-coefficient polynomial-weighted series.

## Source correspondence

- Section 1 (`lines 105, 164–190` of `main.tex`):
  - Weight $\omega_k(t, \lambda)$ & Eqs. `(1.17)`–`(1.21)`: `macdonaldWeight`,
    `macdonaldWeight_pos`, `macdonaldWeight_zero_time`, `mul_macdonaldWeight_succ`,
    `macdonaldWeight_le_gamma_mul`, `summable_pow_mul_gamma_div_factorial`,
    `summable_pow_mul_macdonaldWeight`, `macdonaldWeight_pearson`,
    `hasDerivAt_macdonaldWeight_time`, `deriv_macdonaldWeight_time`,
    `hasDerivAt_macdonaldWeight_time_zero`, `deriv_macdonaldWeight_time_zero`,
    `hasDerivAt_macdonaldWeight_lam`, `lam_mul_deriv_macdonaldWeight_lam`, `macdonaldWeight_pde`,
    `macdonaldWeight_ode`.
- Section 2 (`lines 197–223, 346–358` of `main.tex`):
  - Parameter differentiability of moments and $C^1$-coefficient polynomial sums:
    `hasDerivAt_tsum_eval_mul_macdonaldWeight_time`,
    `differentiableAt_tsum_pow_mul_macdonaldWeight_time`,
    `differentiableAt_tsum_pow_mul_macdonaldWeight_lam`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics Real Polynomial
open scoped Topology ContDiff Real

namespace Papers.arxiv_2107_00943

/-! ### Discrete weight $\omega_k^\nu(t, \lambda)$, summability, and differential equations -/

/-- Discrete orthogonality weight $\omega_k^\nu(t, \lambda) =
\rho_{k + \nu + 1}(t) \lambda^k / k!$ on `ℕ`. -/
@[pp_nodot]
def macdonaldWeight (ν t lam : ℝ) (k : ℕ) : ℝ :=
  macdonaldKernel ((k : ℝ) + ν + 1) t * lam ^ k / (k.factorial : ℝ)

/-- Unfolds `macdonaldWeight` to `macdonaldKernel ((k : ℝ) + ν + 1) t * lam ^ k / k!`. -/
theorem macdonaldWeight_def (ν t lam : ℝ) (k : ℕ) :
    macdonaldWeight ν t lam k =
      macdonaldKernel ((k : ℝ) + ν + 1) t * lam ^ k / (k.factorial : ℝ) := by rfl

/-- Strict positivity of `macdonaldWeight` for `-1 < ν`, `0 ≤ t`, and `0 < lam`. -/
theorem macdonaldWeight_pos {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam : 0 < lam) (k : ℕ) :
    0 < macdonaldWeight ν t lam k := by
  rw [macdonaldWeight_def]
  have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_pos (mul_pos (macdonaldKernel_pos hord ht) (pow_pos hlam k))
    (Nat.cast_pos.mpr k.factorial_pos)

/-- Meixner boundary specialization of `macdonaldWeight` at `t = 0`: for `-1 < ν`,
`macdonaldWeight ν 0 lam k = Gamma (k + ν + 1) * lam ^ k / k!`. -/
theorem macdonaldWeight_zero_time {ν : ℝ} (hν : -1 < ν) (lam : ℝ) (k : ℕ) :
    macdonaldWeight ν 0 lam k = Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ) := by
  rw [macdonaldWeight_def, macdonaldKernel_zero_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]

/-- Index-parameter shift identity `(k + 1) * macdonaldWeight ν t lam (k + 1) =
lam * macdonaldWeight (ν + 1) t lam k`. -/
theorem mul_macdonaldWeight_succ (ν t lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * macdonaldWeight ν t lam (k + 1) = lam * macdonaldWeight (ν + 1) t lam k := by
  rw [macdonaldWeight_def, macdonaldWeight_def, Nat.factorial_succ, pow_succ]
  have hidx : ((k + 1 : ℕ) : ℝ) + ν + 1 = (k : ℝ) + (ν + 1) + 1 := by push_cast; ring
  rw [hidx]; push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk1, hkf]

/-- Upper bound `macdonaldWeight ν t lam k ≤ Gamma (k + ν + 1) * lam ^ k / k!` for `-1 < ν`,
`0 ≤ t`, and `0 ≤ lam`. -/
theorem macdonaldWeight_le_gamma_mul {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam : 0 ≤ lam)
    (k : ℕ) :
    macdonaldWeight ν t lam k ≤ Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ) := by
  rw [macdonaldWeight_def]
  have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (macdonaldKernel_le_gamma hord ht) (pow_nonneg hlam k))
    (Nat.cast_nonneg _)

/-- Summability of the Meixner-type power-moment majorant series
`k ↦ k ^ m * (Gamma (k + ν + 1) * lam ^ k / k!)` for `-1 < ν` and `0 ≤ lam < 1`. -/
theorem summable_pow_mul_gamma_div_factorial {ν lam : ℝ} (hν : -1 < ν) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (m : ℕ) :
    Summable
      (fun k : ℕ ↦ (k : ℝ) ^ m * (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ))) := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  · let f : ℕ → ℝ :=
      fun k ↦ (k : ℝ) ^ m * (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ))
    have hf_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < f k := fun {k} hk ↦ by
      dsimp only [f]
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
      have hord : 0 < (k : ℝ) + ν + 1 := by linarith
      exact mul_pos (pow_pos hk_pos m)
        (div_pos (mul_pos (Gamma_pos_of_pos hord) (pow_pos hlam_pos k))
          (Nat.cast_pos.mpr k.factorial_pos))
    refine summable_of_ratio_test_tendsto_lt_one hlam1
      (by filter_upwards [eventually_ge_atTop 1] with k hk using (hf_pos hk).ne') ?_
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv1 : Tendsto (fun k : ℕ ↦ ν / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ν
    have h1 : Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / (k : ℝ)) ^ m) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv0).pow m
    have h2 : Tendsto (fun k : ℕ ↦ 1 + ν / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1
    have hlim :
        Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / (k : ℝ)) ^ m * (1 + ν / ((k : ℝ) + 1)) * lam)
          atTop (𝓝 lam) := by simpa using (h1.mul h2).mul_const lam
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    have hord : 0 < (k : ℝ) + ν + 1 := by linarith
    rw [Real.norm_of_nonneg (hf_pos (by omega : 1 ≤ k + 1)).le, Real.norm_of_nonneg (hf_pos hk).le]
    dsimp only [f]
    have hG : Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) =
        ((k : ℝ) + ν + 1) * Gamma ((k : ℝ) + ν + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + ν + 1 = ((k : ℝ) + ν + 1) + 1 by push_cast; ring,
        Gamma_add_one hord.ne']
    rw [hG, Nat.factorial_succ, pow_succ lam]
    have hpow_m : ((k + 1 : ℕ) : ℝ) ^ m = (k : ℝ) ^ m * (1 + 1 / (k : ℝ)) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; field_simp [hk_pos.ne']
    rw [hpow_m]; push_cast
    have hGne : Gamma ((k : ℝ) + ν + 1) ≠ 0 := (Gamma_pos_of_pos hord).ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hlam_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam_pos.ne'
    have hkm_ne : (k : ℝ) ^ m ≠ 0 := pow_ne_zero m hk_pos.ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hGne, hkf, hlam_ne, hkm_ne, hk1_ne]; ring

/-- Summability of the power-moment series `k ↦ k ^ m * macdonaldWeight ν t lam k` for `-1 < ν`,
`0 ≤ t`, and `0 ≤ lam < 1`. -/
theorem summable_pow_mul_macdonaldWeight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * macdonaldWeight ν t lam k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_pow_mul_gamma_div_factorial hν hlam0 hlam1 m)
  · rw [macdonaldWeight_def]
    have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m)
      (div_nonneg (mul_nonneg (macdonaldKernel_pos hord ht).le (pow_nonneg hlam0 k))
        (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonneg_left (macdonaldWeight_le_gamma_mul hν ht hlam0 k)
      (pow_nonneg (Nat.cast_nonneg k) m)

/-- Pearson-type three-term difference equation satisfied by `macdonaldWeight` for `0 < t` and
`2 ≤ k`. -/
theorem macdonaldWeight_pearson (ν lam : ℝ) {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : 2 ≤ k) :
    (k : ℝ) * ((k : ℝ) - 1) * macdonaldWeight ν t lam k -
      ((k : ℝ) - 1) * ((k : ℝ) + ν) * lam * macdonaldWeight ν t lam (k - 1) -
      t * lam ^ 2 * macdonaldWeight ν t lam (k - 2) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  have hk1 : j + 2 - 1 = j + 1 := by omega
  have hk2 : j + 2 - 2 = j := by omega
  rw [hk1, hk2, macdonaldWeight_def, macdonaldWeight_def, macdonaldWeight_def]
  have hrec := macdonaldKernel_add_one ((j : ℝ) + ν + 2) ht
  have hi2 : ((j + 2 : ℕ) : ℝ) + ν + 1 = ((j : ℝ) + ν + 2) + 1 := by push_cast; ring
  have hi1 : ((j + 1 : ℕ) : ℝ) + ν + 1 = (j : ℝ) + ν + 2 := by push_cast; ring
  have hi0 : (j : ℝ) + ν + 1 = ((j : ℝ) + ν + 2) - 1 := by ring
  rw [hi2, hi1, hi0, hrec, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj2, hj1, hjf]; ring

private lemma hasDerivAt_macdonaldWeight_time_aux (ν lam : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ macdonaldWeight ν u lam k)
      (-macdonaldKernel ((k : ℝ) + ν) t * lam ^ k / (k.factorial : ℝ)) t := by
  have hd := (hasDerivAt_macdonaldKernel ((k : ℝ) + ν + 1) ht).mul_const
    (lam ^ k / (k.factorial : ℝ))
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
  · rw [macdonaldWeight_def, mul_div_assoc]
  · rw [show (k : ℝ) + ν + 1 - 1 = (k : ℝ) + ν by ring, mul_div_assoc]

/-- Time derivative of `macdonaldWeight` for `0 < t` and `1 ≤ k`:
`HasDerivAt (fun u ↦ macdonaldWeight ν u lam k)
  (-(lam / k) * macdonaldWeight ν t lam (k - 1)) t`. -/
theorem hasDerivAt_macdonaldWeight_time (ν lam : ℝ) {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : 1 ≤ k) :
    HasDerivAt (fun u ↦ macdonaldWeight ν u lam k)
      (-(lam / (k : ℝ)) * macdonaldWeight ν t lam (k - 1)) t := by
  refine (hasDerivAt_macdonaldWeight_time_aux ν lam k ht).congr_deriv ?_
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, macdonaldWeight_def, Nat.factorial_succ, pow_succ]
  have hidx : ((j + 1 : ℕ) : ℝ) + ν = (j : ℝ) + ν + 1 := by push_cast; ring
  rw [hidx]; push_cast
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj1, hjf]

/-- Formula `deriv (fun u ↦ macdonaldWeight ν u lam k) t =
-(lam / k) * macdonaldWeight ν t lam (k - 1)` for `0 < t` and `1 ≤ k`. -/
theorem deriv_macdonaldWeight_time (ν lam : ℝ) {t : ℝ} {k : ℕ} (ht : 0 < t) (hk : 1 ≤ k) :
    deriv (fun u ↦ macdonaldWeight ν u lam k) t =
      (-(lam / (k : ℝ)) * macdonaldWeight ν t lam (k - 1)) :=
  (hasDerivAt_macdonaldWeight_time ν lam ht hk).deriv

/-- Time derivative of `macdonaldWeight` at `k = 0` for `0 < t`:
`HasDerivAt (fun u ↦ macdonaldWeight ν u lam 0) (-macdonaldKernel ν t) t`. -/
theorem hasDerivAt_macdonaldWeight_time_zero (ν lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ macdonaldWeight ν u lam 0) (-macdonaldKernel ν t) t := by
  simpa using hasDerivAt_macdonaldWeight_time_aux ν lam 0 ht

/-- Formula `deriv (fun u ↦ macdonaldWeight ν u lam 0) t = -macdonaldKernel ν t` for `0 < t`. -/
theorem deriv_macdonaldWeight_time_zero (ν lam : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun u ↦ macdonaldWeight ν u lam 0) t = -macdonaldKernel ν t :=
  (hasDerivAt_macdonaldWeight_time_zero ν lam ht).deriv

/-- Derivative of `macdonaldWeight` with respect to the parameter `lam`. -/
theorem hasDerivAt_macdonaldWeight_lam (ν t lam : ℝ) (k : ℕ) :
    HasDerivAt (fun s ↦ macdonaldWeight ν t s k)
      (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) / (k.factorial : ℝ))
      lam :=
  (((hasDerivAt_pow k lam).const_mul (macdonaldKernel ((k : ℝ) + ν + 1) t)).div_const
    (k.factorial : ℝ))

/-- Euler homogeneity identity in `lam`:
`lam * deriv (fun s ↦ macdonaldWeight ν t s k) lam = k * macdonaldWeight ν t lam k`. -/
theorem lam_mul_deriv_macdonaldWeight_lam (ν t lam : ℝ) (k : ℕ) :
    lam * deriv (fun s ↦ macdonaldWeight ν t s k) lam = (k : ℝ) * macdonaldWeight ν t lam k := by
  rw [(hasDerivAt_macdonaldWeight_lam ν t lam k).deriv, macdonaldWeight_def]
  rcases k with _ | j
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Partial differential-difference equation for `macdonaldWeight` on `0 < t`:
`lam * ∂_lam ω_k - t * ∂_t ω_k = ∂_lam ω_{k + 1} - (ν + 1) * ω_k`. -/
theorem macdonaldWeight_pde (ν lam : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    lam * deriv (fun s ↦ macdonaldWeight ν t s k) lam -
        t * deriv (fun u ↦ macdonaldWeight ν u lam k) t =
      deriv (fun s ↦ macdonaldWeight ν t s (k + 1)) lam -
        (ν + 1) * macdonaldWeight ν t lam k := by
  rw [lam_mul_deriv_macdonaldWeight_lam ν t lam k,
    (hasDerivAt_macdonaldWeight_time_aux ν lam k ht).deriv,
    (hasDerivAt_macdonaldWeight_lam ν t lam (k + 1)).deriv, macdonaldWeight_def]
  have hrec := macdonaldKernel_add_one ((k : ℝ) + ν + 1) ht
  rw [show (k : ℝ) + ν + 1 - 1 = (k : ℝ) + ν by ring] at hrec
  have hi_succ : ((k + 1 : ℕ) : ℝ) + ν + 1 = ((k : ℝ) + ν + 1) + 1 := by push_cast; ring
  rw [Nat.add_sub_cancel, hi_succ, hrec, Nat.factorial_succ]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk1, hkf]; ring

/-- Second-order ordinary differential equation in `t` satisfied by `macdonaldWeight` on
`0 < t`. -/
theorem macdonaldWeight_ode (ν lam : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    t * deriv (deriv (fun u ↦ macdonaldWeight ν u lam k)) t -
      ((k : ℝ) + ν) * deriv (fun u ↦ macdonaldWeight ν u lam k) t -
      macdonaldWeight ν t lam k = 0 := by
  have hev :
      deriv (fun u ↦ macdonaldWeight ν u lam k) =ᶠ[𝓝 t]
        fun u ↦ -macdonaldKernel ((k : ℝ) + ν) u * (lam ^ k / (k.factorial : ℝ)) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    rw [(hasDerivAt_macdonaldWeight_time_aux ν lam k hu).deriv, mul_div_assoc]
  have hd_inner :
      HasDerivAt (fun u ↦ -macdonaldKernel ((k : ℝ) + ν) u * (lam ^ k / (k.factorial : ℝ)))
        (macdonaldKernel ((k : ℝ) + ν - 1) t * (lam ^ k / (k.factorial : ℝ))) t :=
    ((hasDerivAt_macdonaldKernel ((k : ℝ) + ν) ht).neg.mul_const
      (lam ^ k / (k.factorial : ℝ))).congr_deriv (by ring)
  have hd2 := hd_inner.congr_of_eventuallyEq hev
  rw [hd2.deriv, (hasDerivAt_macdonaldWeight_time_aux ν lam k ht).deriv, macdonaldWeight_def]
  have hrec := macdonaldKernel_add_one ((k : ℝ) + ν) ht
  rw [show (k : ℝ) + ν + 1 = ((k : ℝ) + ν) + 1 by ring, hrec]
  ring

/-! ### Parameter differentiability of power moments and polynomial-weighted series -/

private lemma summable_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun k ↦ ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun k ↦ ∑ i ∈ insert a s, f i k) = fun k ↦ f a k + ∑ i ∈ s, f i k := by
      ext k; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_add_const_pow_mul_gamma_div_factorial {ν lam : ℝ} (hν : -1 < ν)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (c : ℝ) (D : ℕ) :
    Summable
      (fun j : ℕ ↦ ((j : ℝ) + c) ^ D *
        (Gamma ((j : ℝ) + ν + 1) * lam ^ j / (j.factorial : ℝ))) := by
  have heq :
      (fun j : ℕ ↦ ((j : ℝ) + c) ^ D *
        (Gamma ((j : ℝ) + ν + 1) * lam ^ j / (j.factorial : ℝ))) =
      fun j : ℕ ↦ ∑ r ∈ Finset.range (D + 1), (D.choose r : ℝ) * c ^ (D - r) *
        ((j : ℝ) ^ r * (Gamma ((j : ℝ) + ν + 1) * lam ^ j / (j.factorial : ℝ))) := by
    ext j
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [heq]
  exact summable_finset_sum_nat _ _ fun r _ ↦
    (summable_pow_mul_gamma_div_factorial hν hlam0 hlam1 r).mul_left _

private lemma norm_le_add_one_of_continuousAt {f : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    ∀ᶠ t in 𝓝 t₀, ‖f t‖ ≤ ‖f t₀‖ + 1 := by
  filter_upwards [Metric.tendsto_nhds.mp hf.norm 1 zero_lt_one] with t ht
  rw [Real.dist_eq, abs_sub_lt_iff] at ht
  linarith

/-- Term-by-term time differentiation of `t ↦ ∑' k, (P t).eval k * macdonaldWeight ν t lam k` at
`0 < t₀` for polynomial families `P : ℝ → ℝ[X]` of locally bounded degree with $C^1$
coefficients. -/
theorem hasDerivAt_tsum_eval_mul_macdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {P : ℝ → ℝ[X]} {D : ℕ}
    (hdeg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ D)
    (hcoeff : ∀ j ≤ D, ContDiffAt ℝ 1 (fun t ↦ (P t).coeff j) t₀) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, (P t).eval (k : ℝ) * macdonaldWeight ν t lam k)
      (∑' k : ℕ,
        (deriv (fun u ↦ (P u).eval (k : ℝ)) t₀ * macdonaldWeight ν t₀ lam k +
          (P t₀).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t₀)) t₀ := by
  have hker_cont : ContinuousAt (macdonaldKernel ν) t₀ :=
    (contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht₀)
  have hc_diff : ∀ᶠ t in 𝓝 t₀, ∀ j ∈ Finset.Iic D,
      DifferentiableAt ℝ (fun u ↦ (P u).coeff j) t := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    filter_upwards [(hcoeff j (Finset.mem_Iic.mp hj)).eventually
      (by simp : (1 : WithTop ℕ∞) ≠ ∞)] with t ht using ht.differentiableAt_one
  have hc0_bd : ∀ᶠ t in 𝓝 t₀, ∀ j ∈ Finset.Iic D,
      ‖(P t).coeff j‖ ≤ ‖(P t₀).coeff j‖ + 1 :=
    Filter.eventually_all_finset _ |>.mpr fun j hj ↦
      norm_le_add_one_of_continuousAt (hcoeff j (Finset.mem_Iic.mp hj)).continuousAt
  have hc1_bd : ∀ᶠ t in 𝓝 t₀, ∀ j ∈ Finset.Iic D,
      ‖deriv (fun u ↦ (P u).coeff j) t‖ ≤ ‖deriv (fun u ↦ (P u).coeff j) t₀‖ + 1 := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    have hcd : ContinuousAt (deriv (fun u ↦ (P u).coeff j)) t₀ :=
      ((hcoeff j (Finset.mem_Iic.mp hj)).derivWithin
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    exact norm_le_add_one_of_continuousAt hcd
  have hnhds : ∀ᶠ t in 𝓝 t₀,
      t ∈ Ioo (0 : ℝ) (t₀ + 1) ∧ (P t).natDegree ≤ D ∧
      ‖macdonaldKernel ν t‖ ≤ ‖macdonaldKernel ν t₀‖ + 1 ∧
      (∀ j ≤ D, DifferentiableAt ℝ (fun u ↦ (P u).coeff j) t) ∧
      (∀ j ≤ D, ‖(P t).coeff j‖ ≤ ‖(P t₀).coeff j‖ + 1) ∧
      (∀ j ≤ D, ‖deriv (fun u ↦ (P u).coeff j) t‖ ≤ ‖deriv (fun u ↦ (P u).coeff j) t₀‖ + 1) := by
    filter_upwards [Ioo_mem_nhds ht₀ (lt_add_one t₀), hdeg,
      norm_le_add_one_of_continuousAt hker_cont, hc_diff, hc0_bd, hc1_bd] with
      t h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, fun j hj ↦ h4 j (Finset.mem_Iic.mpr hj),
      fun j hj ↦ h5 j (Finset.mem_Iic.mpr hj), fun j hj ↦ h6 j (Finset.mem_Iic.mpr hj)⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℕ → ℝ → ℝ := fun k t ↦ (P t).eval (k : ℝ) * macdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (k : ℝ) ^ j) *
      macdonaldWeight ν t lam k +
    (P t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t
  have hderiv_eval : ∀ k : ℕ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (k : ℝ) ^ j) t := by
    intro k t ht
    obtain ⟨_, _, _, hcdiff, _, _⟩ := hab ht
    have hev_eval : (fun u ↦ (P u).eval (k : ℝ)) =ᶠ[𝓝 t]
        fun u ↦ ∑ j ∈ Finset.range (D + 1), (P u).coeff j * (k : ℝ) ^ j := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (P u).eval_eq_sum_range' (Nat.lt_succ_of_le (hab hu).2.1) (k : ℝ)
    exact (HasDerivAt.fun_sum fun j hj ↦
      (hcdiff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).hasDerivAt.mul_const
        _).congr_of_eventuallyEq hev_eval
  have hderiv_g : ∀ k : ℕ, ∀ t ∈ Ioo a b, HasDerivAt (g k) (g' k t) t := by
    intro k t ht
    obtain ⟨ht0, _, _, _, _, _⟩ := hab ht
    have hd_w : HasDerivAt (fun u ↦ macdonaldWeight ν u lam k)
        (deriv (fun u ↦ macdonaldWeight ν u lam k) t) t := by
      cases k with
      | zero => exact (hasDerivAt_macdonaldWeight_time_zero ν lam ht0.1).differentiableAt.hasDerivAt
      | succ m =>
        exact (hasDerivAt_macdonaldWeight_time ν lam ht0.1
          (Nat.succ_pos m)).differentiableAt.hasDerivAt
    exact (hderiv_eval k t ht).mul hd_w
  let M₀ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖(P t₀).coeff j‖ + 1)
  let M₁ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖deriv (fun u ↦ (P u).coeff j) t₀‖ + 1)
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then
      M₁ * (Gamma (ν + 1) * 1 / 1) + M₀ * (‖macdonaldKernel ν t₀‖ + 1)
    else
      M₁ * (((k : ℝ) + 1) ^ D *
        (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ))) +
      (M₀ * lam) * ((((k - 1 : ℕ) : ℝ) + 2) ^ D *
        (Gamma (((k - 1 : ℕ) : ℝ) + ν + 1) * lam ^ (k - 1) / ((k - 1).factorial : ℝ)))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ ↦ u (j + 1)) = fun j : ℕ ↦
        M₁ * ((((j + 1 : ℕ) : ℝ) + 1) ^ D *
          (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) / ((j + 1).factorial : ℝ))) +
        (M₀ * lam) * (((j : ℝ) + 2) ^ D *
          (Gamma ((j : ℝ) + ν + 1) * lam ^ j / (j.factorial : ℝ))) := by
      ext j; simp [u]
    rw [heq]
    have hs1 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) + 1) ^ D *
        (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) / ((j + 1).factorial : ℝ))) :=
      (summable_nat_add_iff 1).mpr
        (summable_add_const_pow_mul_gamma_div_factorial hν hlam0 hlam1 1 D)
    have hs2 : Summable (fun j : ℕ ↦ ((j : ℝ) + 2) ^ D *
        (Gamma ((j : ℝ) + ν + 1) * lam ^ j / (j.factorial : ℝ))) :=
      summable_add_const_pow_mul_gamma_div_factorial hν hlam0 hlam1 2 D
    exact (hs1.mul_left M₁).add (hs2.mul_left (M₀ * lam))
  have hbound : ∀ k : ℕ, ∀ t ∈ Ioo a b, ‖g' k t‖ ≤ u k := by
    intro k t ht
    obtain ⟨ht0, hdeg_t, hker_t, _, hc0_t, hc1_t⟩ := hab ht
    have hk_le : ∀ j ∈ Finset.range (D + 1), (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ D := fun j hj ↦ by
      have hjD : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j
        _ ≤ ((k : ℝ) + 1) ^ D := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hjD
    have hP_bd : ‖(P t).eval (k : ℝ)‖ ≤ M₀ * ((k : ℝ) + 1) ^ D := by
      rw [(P t).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_t) (k : ℝ)]
      calc ‖∑ j ∈ Finset.range (D + 1), (P t).coeff j * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1), ‖(P t).coeff j * (k : ℝ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1), (‖(P t₀).coeff j‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc0_t j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₀ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hdP_bd : ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (k : ℝ) ^ j‖ ≤
        M₁ * ((k : ℝ) + 1) ^ D := by
      calc ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1), ‖deriv (fun u ↦ (P u).coeff j) t * (k : ℝ) ^ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1),
              (‖deriv (fun u ↦ (P u).coeff j) t₀‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc1_t j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₁ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hw_nonneg : ∀ m : ℕ, 0 ≤ macdonaldWeight ν t lam m := fun m ↦ by
      rw [macdonaldWeight_def]
      have hord : 0 < (m : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_nonneg (mul_nonneg (macdonaldKernel_pos hord ht0.1.le).le (pow_nonneg hlam0 m))
        (Nat.cast_nonneg _)
    have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ by positivity
    have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun j _ ↦ by positivity
    dsimp only [g', u]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, ↓reduceIte]
      rw [deriv_macdonaldWeight_time_zero ν lam ht0.1]
      have hw0_le : macdonaldWeight ν t lam 0 ≤ Gamma (ν + 1) * 1 / 1 := by
        simpa using macdonaldWeight_le_gamma_mul hν ht0.1.le hlam0 0
      have hdP0 : ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (0 : ℝ) ^ j‖ ≤
          M₁ * 1 := by
        simpa using hdP_bd
      have hP0 : ‖(P t).eval 0‖ ≤ M₀ * 1 := by
        simpa using hP_bd
      calc ‖(∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (0 : ℝ) ^ j) *
              macdonaldWeight ν t lam 0 + (P t).eval 0 * (-macdonaldKernel ν t)‖
          ≤ ‖(∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (0 : ℝ) ^ j) *
              macdonaldWeight ν t lam 0‖ + ‖(P t).eval 0 * (-macdonaldKernel ν t)‖ :=
            norm_add_le _ _
        _ = ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) t * (0 : ℝ) ^ j‖ *
              ‖macdonaldWeight ν t lam 0‖ + ‖(P t).eval 0‖ * ‖macdonaldKernel ν t‖ := by
            rw [norm_mul, norm_mul, norm_neg]
        _ ≤ (M₁ * 1) * (Gamma (ν + 1) * 1 / 1) + (M₀ * 1) * (‖macdonaldKernel ν t₀‖ + 1) := by
            rw [Real.norm_of_nonneg (hw_nonneg 0)]
            exact add_le_add (mul_le_mul hdP0 hw0_le (hw_nonneg 0) (by positivity))
              (mul_le_mul hP0 hker_t (norm_nonneg _) (by positivity))
        _ = M₁ * (Gamma (ν + 1) * 1 / 1) + M₀ * (‖macdonaldKernel ν t₀‖ + 1) := by ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rw [deriv_macdonaldWeight_time ν lam ht0.1 (Nat.succ_pos m), Nat.succ_sub_one]
      have hw_le1 := macdonaldWeight_le_gamma_mul hν ht0.1.le hlam0 (m + 1)
      have hw_le0 := macdonaldWeight_le_gamma_mul hν ht0.1.le hlam0 m
      have hdiv_le : lam / ((m + 1 : ℕ) : ℝ) ≤ lam := by
        refine div_le_self hlam0 ?_
        exact_mod_cast Nat.succ_pos m
      have hcast_eq : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      calc ‖(∑ j ∈ Finset.range (D + 1),
              deriv (fun u ↦ (P u).coeff j) t * ((m + 1 : ℕ) : ℝ) ^ j) *
              macdonaldWeight ν t lam (m + 1) +
              (P t).eval ((m + 1 : ℕ) : ℝ) *
                (-(lam / ((m + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam m)‖
          ≤ ‖(∑ j ∈ Finset.range (D + 1),
              deriv (fun u ↦ (P u).coeff j) t * ((m + 1 : ℕ) : ℝ) ^ j) *
              macdonaldWeight ν t lam (m + 1)‖ +
            ‖(P t).eval ((m + 1 : ℕ) : ℝ) *
              (-(lam / ((m + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam m)‖ :=
            norm_add_le _ _
        _ = ‖∑ j ∈ Finset.range (D + 1),
              deriv (fun u ↦ (P u).coeff j) t * ((m + 1 : ℕ) : ℝ) ^ j‖ *
              ‖macdonaldWeight ν t lam (m + 1)‖ +
            ‖(P t).eval ((m + 1 : ℕ) : ℝ)‖ *
              ‖-(lam / ((m + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam m‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (M₁ * (((m + 1 : ℕ) : ℝ) + 1) ^ D) *
              (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ)) +
            (M₀ * (((m + 1 : ℕ) : ℝ) + 1) ^ D) *
              (lam * (Gamma ((m : ℝ) + ν + 1) * lam ^ m / (m.factorial : ℝ))) := by
            rw [Real.norm_of_nonneg (hw_nonneg (m + 1)), norm_mul, norm_neg,
              Real.norm_of_nonneg (div_nonneg hlam0 (Nat.cast_nonneg _)),
              Real.norm_of_nonneg (hw_nonneg m)]
            refine add_le_add ?_ ?_
            · exact mul_le_mul hdP_bd hw_le1 (hw_nonneg (m + 1)) (by positivity)
            · refine mul_le_mul hP_bd (mul_le_mul hdiv_le hw_le0 (hw_nonneg m) hlam0) ?_
                (by positivity)
              exact mul_nonneg (div_nonneg hlam0 (Nat.cast_nonneg _)) (hw_nonneg m)
        _ = M₁ * ((((m + 1 : ℕ) : ℝ) + 1) ^ D *
              (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ))) +
            (M₀ * lam) * (((m : ℝ) + 2) ^ D *
              (Gamma ((m : ℝ) + ν + 1) * lam ^ m / (m.factorial : ℝ))) := by
            rw [hcast_eq]; ring
  have hg0 : Summable (fun k : ℕ ↦ g k t₀) := by
    have h0 : Summable (fun k : ℕ ↦ (M₀ * ((k : ℝ) + 1) ^ D) *
        (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ))) :=
      ((summable_add_const_pow_mul_gamma_div_factorial hν hlam0 hlam1 1 D).mul_left M₀).congr
        fun k ↦ by ring
    refine Summable.of_norm_bounded h0 fun k ↦ ?_
    obtain ⟨ht0, hdeg_t, _, _, hc0_t, _⟩ := hab ⟨ha, hb⟩
    have hk_le : ∀ j ∈ Finset.range (D + 1), (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ D := fun j hj ↦ by
      have hjD : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j
        _ ≤ ((k : ℝ) + 1) ^ D := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hjD
    have hP_bd : ‖(P t₀).eval (k : ℝ)‖ ≤ M₀ * ((k : ℝ) + 1) ^ D := by
      rw [(P t₀).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_t) (k : ℝ)]
      calc ‖∑ j ∈ Finset.range (D + 1), (P t₀).coeff j * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1), ‖(P t₀).coeff j * (k : ℝ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1), (‖(P t₀).coeff j‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc0_t j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₀ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hw_nonneg : 0 ≤ macdonaldWeight ν t₀ lam k := by
      rw [macdonaldWeight_def]
      have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_nonneg (mul_nonneg (macdonaldKernel_pos hord ht0.1.le).le (pow_nonneg hlam0 k))
        (Nat.cast_nonneg _)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg hw_nonneg]
    exact mul_le_mul hP_bd (macdonaldWeight_le_gamma_mul hν ht0.1.le hlam0 k) hw_nonneg
      (by positivity)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hderiv_g hbound ⟨ha, hb⟩ hg0 ⟨ha, hb⟩
  refine hmain.congr_deriv ?_
  refine tsum_congr fun k ↦ ?_
  dsimp only [g']
  rw [(hderiv_eval k t₀ ⟨ha, hb⟩).deriv]

/-- Parameter differentiability with respect to `t` of the `m`-th power moment of `macdonaldWeight`
at `0 < t₀` for `-1 < ν` and `0 ≤ lam < 1`. -/
theorem differentiableAt_tsum_pow_mul_macdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (m : ℕ) :
    DifferentiableAt ℝ (fun t ↦ ∑' k : ℕ, (k : ℝ) ^ m * macdonaldWeight ν t lam k) t₀ := by
  have hd := hasDerivAt_tsum_eval_mul_macdonaldWeight_time hν ht₀ hlam0 hlam1
    (P := fun _ : ℝ ↦ (X : ℝ[X]) ^ m) (D := m)
    (Eventually.of_forall fun _ ↦ natDegree_X_pow_le m)
    (fun j _ ↦ contDiffAt_const)
  simpa only [eval_X_pow] using hd.differentiableAt

/-- Parameter differentiability with respect to `lam` of the `m`-th power moment of
`macdonaldWeight` at `0 < lam₀ < 1` for `-1 < ν` and `0 ≤ t`. -/
theorem differentiableAt_tsum_pow_mul_macdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam₀0 : 0 < lam₀) (hlam₀1 : lam₀ < 1) (m : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ ∑' k : ℕ, (k : ℝ) ^ m * macdonaldWeight ν t lam k) lam₀ := by
  let r : ℝ := (1 + lam₀) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hmem : lam₀ ∈ Ioo (lam₀ / 2) r := ⟨by linarith, by dsimp only [r]; linarith⟩
  let g : ℕ → ℝ → ℝ := fun k lam ↦ (k : ℝ) ^ m * macdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k lam ↦
    (k : ℝ) ^ m *
      (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) / (k.factorial : ℝ))
  let u : ℕ → ℝ := fun k ↦
    r⁻¹ * ((k : ℝ) ^ (m + 1) * (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)))
  have hu : Summable u :=
    (summable_pow_mul_gamma_div_factorial hν hr0.le hr1 (m + 1)).mul_left r⁻¹
  have hg : ∀ k : ℕ, ∀ lam ∈ Ioo (lam₀ / 2) r, HasDerivAt (g k) (g' k lam) lam :=
    fun k lam _ ↦ (hasDerivAt_macdonaldWeight_lam ν t lam k).const_mul _
  have hg' : ∀ k : ℕ, ∀ lam ∈ Ioo (lam₀ / 2) r, ‖g' k lam‖ ≤ u k := by
    intro k lam hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) hlam.1
    have hlam_le : lam ≤ r := hlam.2.le
    dsimp only [g', u]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, norm_zero,
        zero_pow (Nat.succ_ne_zero m), le_refl]
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
      have hker_le := macdonaldKernel_le_gamma hord ht
      have hker_pos := macdonaldKernel_pos hord ht
      have hpow_le : lam ^ j ≤ r ^ j := pow_le_pow_left₀ hlam_pos.le hlam_le j
      have hval_nonneg : 0 ≤ (((j + 1 : ℕ) : ℝ) ^ m *
          (macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) t * (((j + 1 : ℕ) : ℝ) * lam ^ j) /
            ((j + 1).factorial : ℝ))) := by positivity
      rw [Real.norm_of_nonneg hval_nonneg]
      have hfac : ((j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
      calc (((j + 1 : ℕ) : ℝ) ^ m *
            (macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) t * (((j + 1 : ℕ) : ℝ) * lam ^ j) /
              ((j + 1).factorial : ℝ)))
          ≤ (((j + 1 : ℕ) : ℝ) ^ m *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * (((j + 1 : ℕ) : ℝ) * r ^ j) /
                ((j + 1).factorial : ℝ))) := by
            gcongr
        _ = r⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (m + 1) *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) /
                ((j + 1).factorial : ℝ))) := by
            rw [pow_succ r j, pow_succ (((j + 1 : ℕ) : ℝ)) m]
            field_simp [hr0.ne', hfac]
  have hg0 : Summable (fun k : ℕ ↦ g k lam₀) :=
    summable_pow_mul_macdonaldWeight hν ht hlam₀0.le hlam₀1 m
  exact (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' hmem hg0 hmem).differentiableAt

end Papers.arxiv_2107_00943

end
