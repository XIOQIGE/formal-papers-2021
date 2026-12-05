module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2110_09394.CocoRecurrence

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Asymptotics of ``

Asymptotic complexity analysis for Theorem ``
(`OuvryPolychronakos.tex:360-364, 380-385`) from Ouvry--Polychronakos (*Signed area enumeration
for lattice walks*, `arXiv:2110.09394v3`), proved under standard Lean axioms:

* `cocoGrowthRate`, `cocoGrowthRate_eq`, `cocoGrowthRate_sq`, `cocoGrowthRate_bounds`,
  `cocoSummandCount_binet`, `tendsto_cocoSummandCount_div_pow`, and
  `tendsto_cocoSummandCount_rpow`: Binet formula, `φ = 4 / (5 - √17) ∈ (4.56, 4.57)`, and
  asymptotic growth `r(n) ~ ((5 - √17) / (4 √17)) φ^n` and `r(n)^{1/n} → φ`.
* `cocoSummandCount_lt_centralBinom_sq` and `tendsto_cocoSummandCount_div_centralBinom_sq`:
  strict bound `r(n) < ((2n).choose n)^2` and exponential decay `r(n) / ((2n).choose n)^2 → 0`.
-/

public section

namespace Papers.arxiv_2110_09394

open scoped Topology

/-! ### 1. Growth rate `φ`, Binet formula, and asymptotics (`OuvryPolychronakos.tex:361-383`) -/

/-- Dominant exponential growth rate `φ = 4 / (5 - √17)` of `cocoSummandCount`
(`OuvryPolychronakos.tex:362, 380`). -/
noncomputable def cocoGrowthRate : ℝ :=
  4 / (5 - Real.sqrt 17)

/-- Definitional formula for `cocoGrowthRate`. -/
theorem cocoGrowthRate_def : cocoGrowthRate = 4 / (5 - Real.sqrt 17) := by
  rfl

private theorem sqrt_seventeen_bounds : (4.12 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 4.14 := by
  have hnn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Conjugate-rationalized form `cocoGrowthRate = (5 + √17) / 2`. -/
theorem cocoGrowthRate_eq : cocoGrowthRate = (5 + Real.sqrt 17) / 2 := by
  have hlt : Real.sqrt 17 < 5 := lt_trans sqrt_seventeen_bounds.2 (by norm_num)
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [cocoGrowthRate_def, div_eq_div_iff (by linarith) (by norm_num)]
  nlinarith [hsq]

/-- Characteristic quadratic identity `φ^2 = 5 φ - 2` satisfied by `cocoGrowthRate`. -/
theorem cocoGrowthRate_sq : cocoGrowthRate ^ 2 = 5 * cocoGrowthRate - 2 := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [cocoGrowthRate_eq]
  linear_combination hsq / 4

/-- Numerical bounds `4.56 < cocoGrowthRate < 4.57` (`OuvryPolychronakos.tex:362`). -/
theorem cocoGrowthRate_bounds : (4.56 : ℝ) < cocoGrowthRate ∧ cocoGrowthRate < 4.57 := by
  have hb := sqrt_seventeen_bounds
  rw [cocoGrowthRate_eq]
  exact ⟨by linarith, by linarith⟩

/-- Binet closed form for `cocoSummandCount n` (`n ≥ 1`):
`r(n) = 1 + (φ^{n-1} - ((5 - √17) / 2)^{n-1}) / √17`. -/
theorem cocoSummandCount_binet {n : ℕ} (hn : 1 ≤ n) :
    (cocoSummandCount n : ℝ) =
      1 + (cocoGrowthRate ^ (n - 1) - ((5 - Real.sqrt 17) / 2) ^ (n - 1)) / Real.sqrt 17 := by
  let ψ : ℝ := (5 - Real.sqrt 17) / 2
  have hs_ne : Real.sqrt 17 ≠ 0 := by
    have := sqrt_seventeen_bounds.1
    linarith
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hψ_sq : ψ ^ 2 = 5 * ψ - 2 := by
    dsimp only [ψ]
    linear_combination hsq / 4
  have hφ_sq : cocoGrowthRate ^ 2 = 5 * cocoGrowthRate - 2 := cocoGrowthRate_sq
  have hpair : ∀ m : ℕ,
      (cocoSummandCount (m + 1) : ℝ) =
        1 + (cocoGrowthRate ^ m - ψ ^ m) / Real.sqrt 17 ∧
      (cocoSummandCount (m + 2) : ℝ) =
        1 + (cocoGrowthRate ^ (m + 1) - ψ ^ (m + 1)) / Real.sqrt 17 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [cocoSummandCount_one], ?_⟩
      rw [cocoSummandCount_two, pow_one, pow_one, cocoGrowthRate_eq]
      dsimp only [ψ]
      field_simp
      ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrecR : (cocoSummandCount (m + 3) : ℝ) =
          5 * (cocoSummandCount (m + 2) : ℝ) - 2 * (cocoSummandCount (m + 1) : ℝ) - 2 := by
        exact_mod_cast cocoSummandCount_rec_int (by omega : 1 ≤ m + 1)
      rw [hrecR, ih.2, ih.1]
      have hpowφ : cocoGrowthRate ^ (m + 2) =
        5 * cocoGrowthRate ^ (m + 1) - 2 * cocoGrowthRate ^ m := by
        calc cocoGrowthRate ^ (m + 2) = cocoGrowthRate ^ 2 * cocoGrowthRate ^ m := by ring
          _ = (5 * cocoGrowthRate - 2) * cocoGrowthRate ^ m := by rw [hφ_sq]
          _ = 5 * cocoGrowthRate ^ (m + 1) - 2 * cocoGrowthRate ^ m := by ring
      have hpowψ : ψ ^ (m + 2) = 5 * ψ ^ (m + 1) - 2 * ψ ^ m := by
        calc ψ ^ (m + 2) = ψ ^ 2 * ψ ^ m := by ring
          _ = (5 * ψ - 2) * ψ ^ m := by rw [hψ_sq]
          _ = 5 * ψ ^ (m + 1) - 2 * ψ ^ m := by ring
      rw [hpowφ, hpowψ]
      field_simp
      ring
  have := (hpair (n - 1)).1
  rwa [Nat.sub_add_cancel hn] at this

/-- Positivity of the asymptotic leading constant `(5 - √17) / (4 √17)`. -/
theorem cocoLeadingCoeff_pos : 0 < (5 - Real.sqrt 17) / (4 * Real.sqrt 17) := by
  have hb := sqrt_seventeen_bounds
  exact div_pos (by linarith [hb.2]) (by linarith [hb.1])

/-- Exact asymptotic ratio `r(n) / φ^n → (5 - √17) / (4 √17)` (`OuvryPolychronakos.tex:362, 380`).
-/
theorem tendsto_cocoSummandCount_div_pow :
    Filter.Tendsto (fun n : ℕ ↦ (cocoSummandCount n : ℝ) / cocoGrowthRate ^ n)
      Filter.atTop (𝓝 ((5 - Real.sqrt 17) / (4 * Real.sqrt 17))) := by
  let ψ : ℝ := (5 - Real.sqrt 17) / 2
  let c : ℝ := (5 - Real.sqrt 17) / (4 * Real.sqrt 17)
  have hφ_pos : 0 < cocoGrowthRate := lt_trans (by norm_num) cocoGrowthRate_bounds.1
  have hφ_gt1 : 1 < cocoGrowthRate := lt_trans (by norm_num) cocoGrowthRate_bounds.1
  have hb := sqrt_seventeen_bounds
  have hs0 : Real.sqrt 17 ≠ 0 := by linarith [hb.1]
  have hden : 5 - Real.sqrt 17 ≠ 0 := by linarith [hb.2]
  have hψ_pos : 0 < ψ := by dsimp only [ψ]; linarith
  have hψ_lt1 : ψ < 1 := by dsimp only [ψ]; linarith
  have hinv_eq : cocoGrowthRate⁻¹ = (5 - Real.sqrt 17) / 4 := by
    rw [cocoGrowthRate_def, inv_div]
  have hc_eq : cocoGrowthRate⁻¹ / Real.sqrt 17 = c := by
    rw [hinv_eq]
    dsimp only [c]
    ring
  have hev : ∀ᶠ n in Filter.atTop,
      (cocoSummandCount n : ℝ) / cocoGrowthRate ^ n =
        (cocoGrowthRate⁻¹) ^ n + c - c * (ψ / cocoGrowthRate) ^ (n - 1) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [cocoSummandCount_binet hn]
    have hpow : cocoGrowthRate ^ n = cocoGrowthRate * cocoGrowthRate ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : (1 : ℝ) / cocoGrowthRate ^ n = (cocoGrowthRate⁻¹) ^ n := by
      rw [one_div, inv_pow]
    have h2 : cocoGrowthRate ^ (n - 1) / (Real.sqrt 17 * cocoGrowthRate ^ n) = c := by
      rw [← hc_eq, hpow]
      field_simp
    have h3 : ψ ^ (n - 1) / (Real.sqrt 17 * cocoGrowthRate ^ n) =
        c * (ψ / cocoGrowthRate) ^ (n - 1) := by
      rw [← hc_eq, hpow]
      dsimp only [ψ]
      simp only [div_pow]
      field_simp
    calc
      (1 + (cocoGrowthRate ^ (n - 1) - ψ ^ (n - 1)) / Real.sqrt 17) / cocoGrowthRate ^ n
        = 1 / cocoGrowthRate ^ n +
            cocoGrowthRate ^ (n - 1) / (Real.sqrt 17 * cocoGrowthRate ^ n) -
            ψ ^ (n - 1) / (Real.sqrt 17 * cocoGrowthRate ^ n) := by ring
      _ = (cocoGrowthRate⁻¹) ^ n + c - c * (ψ / cocoGrowthRate) ^ (n - 1) := by
            rw [h1, h2, h3]
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (cocoGrowthRate⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((inv_lt_one_of_one_lt₀ hφ_gt1))
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ (ψ / cocoGrowthRate) ^ (n - 1)) Filter.atTop (𝓝 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ (ψ / cocoGrowthRate) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hφ_pos).mpr (lt_trans hψ_lt1 hφ_gt1))
    exact hbase.comp (Filter.tendsto_sub_atTop_nat 1)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (cocoGrowthRate⁻¹) ^ n + c - c * (ψ / cocoGrowthRate) ^ (n - 1))
      Filter.atTop (𝓝 (0 + c - c * 0)) :=
    (hlim1.add tendsto_const_nhds).sub (tendsto_const_nhds.mul hlim2)
  rw [zero_add, mul_zero, sub_zero] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private theorem tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (Real.log c * (n : ℝ)⁻¹))
      Filter.atTop (𝓝 (Real.exp (Real.log c * 0))) := by
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero, Real.exp_zero] at hexp
  refine hexp.congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos hc]

/-- Exponential growth rate `r(n)^{1/n} → φ = 4 / (5 - √17)` (`OuvryPolychronakos.tex:362, 380`).
-/
theorem tendsto_cocoSummandCount_rpow :
    Filter.Tendsto (fun n : ℕ ↦ (cocoSummandCount n : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (𝓝 cocoGrowthRate) := by
  let c : ℝ := (5 - Real.sqrt 17) / (4 * Real.sqrt 17)
  have hc_pos : 0 < c := cocoLeadingCoeff_pos
  have hφ_pos : 0 < cocoGrowthRate := lt_trans (by norm_num) cocoGrowthRate_bounds.1
  have hdiv := tendsto_cocoSummandCount_div_pow
  have hIoo : Set.Ioo (c / 2) (2 * c) ∈ 𝓝 c :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hev_div : ∀ᶠ n in Filter.atTop,
      c / 2 < (cocoSummandCount n : ℝ) / cocoGrowthRate ^ n ∧
        (cocoSummandCount n : ℝ) / cocoGrowthRate ^ n < 2 * c :=
    hdiv.eventually hIoo
  have hev_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      (c / 2) ^ ((n : ℝ)⁻¹) * cocoGrowthRate ≤ (cocoSummandCount n : ℝ) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [hev_div, hev_ge1] with n hn_div hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_pos : 0 < cocoGrowthRate ^ n := pow_pos hφ_pos n
    have hle : (c / 2) * cocoGrowthRate ^ n ≤ (cocoSummandCount n : ℝ) :=
      (le_div_iff₀ hpow_pos).mp hn_div.1.le
    have hrpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) hpow_pos.le, ← Real.rpow_natCast cocoGrowthRate n,
      ← Real.rpow_mul hφ_pos.le, mul_inv_cancel₀ hn0, Real.rpow_one] at hrpow
    exact hrpow
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      (cocoSummandCount n : ℝ) ^ ((n : ℝ)⁻¹) ≤ (2 * c) ^ ((n : ℝ)⁻¹) * cocoGrowthRate := by
    filter_upwards [hev_div, hev_ge1] with n hn_div hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_pos : 0 < cocoGrowthRate ^ n := pow_pos hφ_pos n
    have hle : (cocoSummandCount n : ℝ) ≤ (2 * c) * cocoGrowthRate ^ n :=
      (div_le_iff₀ hpow_pos).mp hn_div.2.le
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) hpow_pos.le, ← Real.rpow_natCast cocoGrowthRate n,
      ← Real.rpow_mul hφ_pos.le, mul_inv_cancel₀ hn0, Real.rpow_one] at hrpow
    exact hrpow
  have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ (c / 2) ^ ((n : ℝ)⁻¹) * cocoGrowthRate)
      Filter.atTop (𝓝 (1 * cocoGrowthRate)) :=
    (tendsto_const_rpow_inv (by positivity)).mul tendsto_const_nhds
  have hlim_hi : Filter.Tendsto (fun n : ℕ ↦ (2 * c) ^ ((n : ℝ)⁻¹) * cocoGrowthRate)
      Filter.atTop (𝓝 (1 * cocoGrowthRate)) :=
    (tendsto_const_rpow_inv (by positivity)).mul tendsto_const_nhds
  rw [one_mul] at hlim_lo hlim_hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi

/-! ### 2. Comparison with `((2 * n).choose n)^2` (`OuvryPolychronakos.tex:383`) -/

private theorem cocoSummandCount_succ_le_five_mul {n : ℕ} (hn : 1 ≤ n) :
    cocoSummandCount (n + 1) ≤ 5 * cocoSummandCount n := by
  rcases n with _ | _ | m
  · omega
  · rw [cocoSummandCount_one, cocoSummandCount_two]; decide
  · have hrec := cocoSummandCount_rec (by omega : 1 ≤ m + 1)
    rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, hrec]
    omega

private theorem centralBinom_succ_ge_three_mul {n : ℕ} (hn : 1 ≤ n) :
    3 * (2 * n).choose n ≤ (2 * (n + 1)).choose (n + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ 2 * (n + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h1
  rw [show 2 * n - n = n by omega] at h2
  have hfac2n : Nat.factorial (2 * (n + 1)) =
      (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfacn : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
  have hmul :
      (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1) *
          (Nat.factorial n * Nat.factorial n) =
        2 * (n + 1) * (2 * n + 1) * (2 * n).choose n *
          (Nat.factorial n * Nat.factorial n) := by
    calc
      (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1) *
          (Nat.factorial n * Nat.factorial n)
        = (2 * (n + 1)).choose (n + 1) * Nat.factorial (n + 1) * Nat.factorial (n + 1) := by
            rw [hfacn]; ring
      _ = Nat.factorial (2 * (n + 1)) := h1
      _ = (2 * n + 2) * (2 * n + 1) *
            ((2 * n).choose n * Nat.factorial n * Nat.factorial n) := by rw [hfac2n, h2]
      _ = 2 * (n + 1) * (2 * n + 1) * (2 * n).choose n *
            (Nat.factorial n * Nat.factorial n) := by ring
  have hcancel1 : (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1) =
      2 * (n + 1) * (2 * n + 1) * (2 * n).choose n :=
    Nat.mul_right_cancel (mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)) hmul
  have hrec : (n + 1) * (2 * (n + 1)).choose (n + 1) =
      2 * (2 * n + 1) * (2 * n).choose n := by
    refine Nat.mul_left_cancel (Nat.succ_pos n) ?_
    calc
      (n + 1) * ((n + 1) * (2 * (n + 1)).choose (n + 1))
        = (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1) := by ring
      _ = 2 * (n + 1) * (2 * n + 1) * (2 * n).choose n := hcancel1
      _ = (n + 1) * (2 * (2 * n + 1) * (2 * n).choose n) := by ring
  exact Nat.le_of_mul_le_mul_left
    (by
      rw [hrec]
      have hlin : 3 * (n + 1) ≤ 2 * (2 * n + 1) := by omega
      calc (n + 1) * (3 * (2 * n).choose n)
          = 3 * (n + 1) * (2 * n).choose n := by ring
        _ ≤ 2 * (2 * n + 1) * (2 * n).choose n := Nat.mul_le_mul_right _ hlin)
    (Nat.succ_pos n)

/-- For every `n ≥ 1`, the `coco` summand count is strictly smaller than the total number of
closed walks `((2 * n).choose n) ^ 2` (`OuvryPolychronakos.tex:383-384`). -/
theorem cocoSummandCount_lt_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    cocoSummandCount n < ((2 * n).choose n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [cocoSummandCount_one]
    decide
  | succ n hn ih =>
    have hr := cocoSummandCount_succ_le_five_mul hn
    have hcb := centralBinom_succ_ge_three_mul hn
    have hsq : 9 * ((2 * n).choose n) ^ 2 ≤ ((2 * (n + 1)).choose (n + 1)) ^ 2 := by
      nlinarith
    omega

/-- Exponential decay `r(n) / ((2 * n).choose n)^2 → 0` (`OuvryPolychronakos.tex:383-384`). -/
theorem tendsto_cocoSummandCount_div_centralBinom_sq :
    Filter.Tendsto
      (fun n : ℕ ↦ (cocoSummandCount n : ℝ) / (((2 * n).choose n : ℝ) ^ 2))
      Filter.atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (cocoSummandCount n : ℝ) / (((2 * n).choose n : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [cocoSummandCount_one]
      norm_num
    | succ n hn ih =>
      have hr : (cocoSummandCount (n + 1) : ℝ) ≤ 5 * (cocoSummandCount n : ℝ) := by
        exact_mod_cast cocoSummandCount_succ_le_five_mul hn
      have hcb_nat := centralBinom_succ_ge_three_mul hn
      have hcb : 9 * ((2 * n).choose n : ℝ) ^ 2 ≤ ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 2 := by
        have hnat : 9 * ((2 * n).choose n) ^ 2 ≤ ((2 * (n + 1)).choose (n + 1)) ^ 2 := by
          nlinarith
        exact_mod_cast hnat
      have hcb_ne : ((2 * n).choose n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hpos1 : (0 : ℝ) < ((2 * n).choose n : ℝ) ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 2 := by
        have : 0 < (2 * (n + 1)).choose (n + 1) := Nat.choose_pos (by omega)
        positivity
      have hstep :
          (cocoSummandCount (n + 1) : ℝ) / ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 2 ≤
            (5 / 9 : ℝ) * ((cocoSummandCount n : ℝ) / ((2 * n).choose n : ℝ) ^ 2) := by
        rw [div_le_iff₀ hpos2]
        calc
          (cocoSummandCount (n + 1) : ℝ)
            ≤ 5 * (cocoSummandCount n : ℝ) := hr
          _ = (5 / 9 : ℝ) * ((cocoSummandCount n : ℝ) / ((2 * n).choose n : ℝ) ^ 2) *
                (9 * ((2 * n).choose n : ℝ) ^ 2) := by field_simp
          _ ≤ (5 / 9 : ℝ) * ((cocoSummandCount n : ℝ) / ((2 * n).choose n : ℝ) ^ 2) *
                ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_left hcb (by positivity)
      calc
        (cocoSummandCount (n + 1) : ℝ) / ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 2
          ≤ (5 / 9 : ℝ) * ((cocoSummandCount n : ℝ) / ((2 * n).choose n : ℝ) ^ 2) := hstep
        _ ≤ (5 / 9 : ℝ) * ((1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (n + 1 - 1) := by
            rw [Nat.add_sub_cancel, show (5 / 9 : ℝ) ^ n = (5 / 9 : ℝ) * (5 / 9 : ℝ) ^ (n - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']]
            ring
  have hlim_hi : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (n - 1))
      Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (5 / 9 : ℝ) ^ (n - 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat 1)
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)

end Papers.arxiv_2110_09394
