module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2104_02983.Model
public import Papers.arxiv_2104_02983.Optimality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_02983.Scalarization

/-!
# Formalization Notes Counterexamples and Repaired Statements

Formal counterexamples and repaired statements under standard Lean axioms for three
discrepancies in `BvsARN.tex` (`arXiv:2104.02983`):

1. **Dependence of the cumulative firepower integral on the fire allocation** (Section 2.2,
   lines 221--224): the proof claims that at any fixed time `t_0` in the first stage,
   `X(t_0) = \int_0^{t_0} B(s)\, ds` is a positive constant independent of the fire allocation
   `\Pi`, and infers that increasing `C_2` while decreasing `C_1` increases the cubic energy
   expression for `B(t_0)`. On the genuine mixed NCW ODE system with the first numerical
   example's parameters, `X(t_0)` strictly varies with `\Pi` on `(0, T]`, and treating `X(t_0)` as
   an independent constant fails to preserve monotonicity of the cubic energy polynomial when both
   `C_2` and `X` increase.
2. **Printed Stage-2 threatening-rate inequality in the first numerical example** (Section 3.1,
   line 318): for Case 1 of the first numerical example (`\alpha_c^N = 2/5`, `\alpha_d^N = 3/20`,
   `\gamma_A = 1/5`, `\beta_R = 1/2`, `\beta_N = 3/10`, `\beta_A = 1/5`, `R_0 = 120`, `N_0 = 20`),
   the text states that in the second stage `B` concentrates on `R` because `b_1 > b_2`, whereas
   `b_1 = 1/5 < 9/20 = b_2` (`b_2 > b_1 > b_3`). Once `N` is eliminated in Stage 1, `R` loses NCW
   support and its Stage-2 rate becomes `\alpha_d^N \beta_R = 3/40 > 1/25 = b_3`, so `B` indeed
   targets `R` in Stage 2.
3. **Printed threatening-rate inequality in the second numerical example** (Section 3, line 341):
   for the second numerical example's parameters, the text prints `b_2 = 0.04` (a typographical
   label for `b_3`) and states `b_2 > b_1 > b_3`, whereas the exact values are `b_1 = 1/5`,
   `b_2 = 3/25`, and `b_3 = 1/25`, so `b_1 > b_2 > b_3` holds and yields the optimal allocation
   `\Pi^* = (1, 0, 0)`.

## Main declarations

- `Papers.arxiv_2104_02983.exists_cumFire_strictly_varies_with_allocation`
- `Papers.arxiv_2104_02983.energy_cubic_not_monotone_in_independent_cumFire`
- `Papers.arxiv_2104_02983.erratum_first_example_stage2_printed_ineq_false`
- `Papers.arxiv_2104_02983.erratum_first_example_repaired_ineq`
- `Papers.arxiv_2104_02983.erratum_second_example_printed_ineq_false`
- `Papers.arxiv_2104_02983.erratum_second_example_repaired_ineq`

## Source correspondence

- `BvsARN.tex`, Section 2.2 (lines 221--224): proof step asserting
  that `X(t_0)` is constant with respect to `\Pi`.
- `BvsARN.tex`, Section 3.1 (line 318): printed inequality
  `b_1 > b_2` in the Stage-2 allocation justification for Case 1 of the first numerical example.
- `BvsARN.tex`, Section 3 (line 341): printed threatening rates and
  ordering in the second numerical example.

## Formalization Notes

All three discrepancies above are formalized with explicit counterexamples and repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

private lemma sinh_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    Real.sinh x ≤ 2 * x := by
  rw [Real.sinh_eq]
  have hpos : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hinv_le : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    exact hexp_neg
  have hexp_pos : Real.exp x ≤ (1 - x)⁻¹ := le_inv_of_le_inv₀ hpos hinv_le
  have hu : (1 - x)⁻¹ * (1 - x) = 1 := inv_mul_cancel₀ hpos.ne'
  refine le_trans (div_le_div_of_nonneg_right (sub_le_sub hexp_pos hexp_neg) (by norm_num)) ?_
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    (((1 - x)⁻¹ - (1 - x)) / 2) * (1 - x)
      = ((1 - x)⁻¹ * (1 - x) - (1 - x) ^ 2) / 2 := by ring
    _ = (1 - (1 - x) ^ 2) / 2 := by rw [hu]
    _ ≤ (2 * x) * (1 - x) := by nlinarith

private lemma cosh_le_nine_eighths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    Real.cosh x ≤ 9 / 8 := by
  rw [Real.cosh_eq]
  have hpos : 0 < 1 - x := by linarith
  have hexp_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinv_le : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : Real.exp x ≤ (1 - x)⁻¹ := le_inv_of_le_inv₀ hpos hinv_le
  have hinv : (1 - x)⁻¹ ≤ (4 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have hinv_val : (4 / 5 : ℝ)⁻¹ = 5 / 4 := by norm_num
  linarith

private lemma firstStageTrajOn_case1_of_pi {π : Fin 3 → ℝ}
    (hπ_adm : π ∈ admissibleAllocations) (hπ_prod : π 0 * π 1 = 0)
    (hc₂_pos : 0 < threatRateR (2 / 5) (1 / 2) * π 0 +
      threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 * π 1 +
      threatRateA (1 / 5) (1 / 5) * π 2)
    (hc₂_le : threatRateR (2 / 5) (1 / 2) * π 0 +
      threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 * π 1 +
      threatRateA (1 / 5) (1 / 5) * π 2 ≤ 1) :
    let B := pureTrajB (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π
    let R := pureTrajR (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π
    let N := pureTrajN (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π
    let A := pureTrajA (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π
    IsFirstStageTrajOn (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
      170 120 20 50 π (1 / 5) B R N A ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), 100 ≤ B t := by
  intro B R N A
  have hmix : IsMixedNCWTrajOn (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
      170 120 20 50 π (1 / 5) B R N A :=
    isMixedNCWTrajOn_pureTraj (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
      170 120 20 50 π (1 / 5) (by norm_num) hπ_prod
  set c₂ := threatRateR (2 / 5) (1 / 2) * π 0 +
    threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 * π 1 +
    threatRateA (1 / 5) (1 / 5) * π 2
  set ω := Real.sqrt c₂
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hc₂_pos
  have hω_le : ω ≤ 1 := Real.sqrt_le_one.mpr hc₂_le
  have hB_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), 100 ≤ B t ∧ B t ≤ 200 := by
    intro t ht
    have hωt0 : 0 ≤ ω * t := mul_nonneg hω_pos.le ht.1
    have hωt1 : ω * t ≤ 1 / 5 := by
      calc
        ω * t ≤ 1 * (1 / 5) := mul_le_mul hω_le ht.2 ht.1 zero_le_one
        _ = 1 / 5 := one_mul _
    have hB_eq : B t = 170 * Real.cosh (ω * t) - (58 / ω) * Real.sinh (ω * t) := by
      change pureTrajB (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π t = _
      rw [pureTrajB_def]
      dsimp only
      split_ifs with h
      · have hc₃ : (2 / 5 : ℝ) * 120 + (1 / 5 : ℝ) * 50 = 58 := by norm_num
        rw [hc₃]
      · exact False.elim (h hc₂_pos)
    have hcosh_ge : 170 ≤ 170 * Real.cosh (ω * t) := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (ω * t), Real.add_one_le_exp (-(ω * t))]
    have hsinh_le : (58 / ω) * Real.sinh (ω * t) ≤ 116 * t := by
      calc
        (58 / ω) * Real.sinh (ω * t)
          ≤ (58 / ω) * (2 * (ω * t)) :=
            mul_le_mul_of_nonneg_left (sinh_le_two_mul hωt0 hωt1)
              (div_nonneg (by norm_num) hω_pos.le)
        _ = 116 * t := by
            have hω_ne : ω ≠ 0 := hω_pos.ne'
            field_simp
            ring
    have hcosh_le : 170 * Real.cosh (ω * t) ≤ 170 * (9 / 8) :=
      mul_le_mul_of_nonneg_left (cosh_le_nine_eighths hωt0 hωt1) (by norm_num)
    have hsinh_nn : 0 ≤ Real.sinh (ω * t) := by
      rw [Real.sinh_eq]
      have hexp1 : 1 ≤ Real.exp (ω * t) := Real.one_le_exp hωt0
      have hexp2 : Real.exp (-(ω * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsinh_ge : 0 ≤ (58 / ω) * Real.sinh (ω * t) :=
      mul_nonneg (div_nonneg (by norm_num) hω_pos.le) hsinh_nn
    refine ⟨by linarith [ht.2], by linarith⟩
  have hX_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
      pureCumFire (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π t ≤ 40 := by
    intro t ht
    rw [← cumFire_pureTraj, cumFire_def]
    have hint : IntervalIntegrable B MeasureTheory.volume 0 t :=
      (hmix.2.2.2.2.1.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hle : (∫ s in (0 : ℝ)..t, B s) ≤ ∫ _ in (0 : ℝ)..t, (200 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
        (fun s hs ↦ (hB_bounds s ⟨hs.1, hs.2.trans ht.2⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith [ht.2]
  refine ⟨⟨hmix, fun t ht ↦ ?_⟩, fun t ht ↦ (hB_bounds t ht).1⟩
  have hX_t := hX_le t ht
  have hX_nn : 0 ≤ pureCumFire (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
      170 120 20 50 π t := by
    rw [← cumFire_pureTraj]
    exact cumFire_nonneg (fun s hs ↦ by linarith [(hB_bounds s ⟨hs.1, hs.2.trans ht.2⟩).1]) ht.1
  have hπ01 := (mem_admissibleAllocations_iff.mp hπ_adm).1
  have hπ0 : π 0 ≤ 1 := (hπ01 0).2
  have hπ1 : π 1 ≤ 1 := (hπ01 1).2
  have hπ2 : π 2 ≤ 1 := (hπ01 2).2
  refine ⟨by linarith [(hB_bounds t ht).1], ?_, ?_, ?_⟩
  · change pureTrajR (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π t ≥ 0
    rw [pureTrajR_def]
    nlinarith
  · change pureTrajN (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π t ≥ 0
    rw [pureTrajN_def]
    nlinarith
  · change pureTrajA (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 π t ≥ 0
    rw [pureTrajA_def]
    nlinarith

private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf0 : f 0 = 0) (hfc : ContinuousOn f (Set.Icc 0 b))
    (hfd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hf'pos : ∀ x ∈ Set.Ioo 0 b, 0 < f' x) :
    0 < f b := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hb hfc hfd
  have hpos : 0 < (f b - f 0) / (b - 0) := hslope ▸ hf'pos c hc
  rw [hf0, sub_zero, sub_zero, div_pos_iff_of_pos_right hb] at hpos
  exact hpos

/-- For the mixed NCW combat system under the first numerical example's parameter values, both pure
allocations `(1, 0, 0)` (`allocR`) and `(0, 1, 0)` (`allocN`) admit valid nonnegative first-stage
trajectories on `[0, T]` for `T = 1/5`, and for every `t_0 \in (0, T]` the cumulative firepower
integral `cumFire` is strictly smaller under `allocR` than under `allocN`. This refutes the
proof claim that `X(t_0)` is independent of the fire allocation. -/
theorem exists_cumFire_strictly_varies_with_allocation :
    let B₁ := pureTrajB (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocR
    let R₁ := pureTrajR (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocR
    let N₁ := pureTrajN (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocR
    let A₁ := pureTrajA (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocR
    let B₂ := pureTrajB (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocN
    let R₂ := pureTrajR (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocN
    let N₂ := pureTrajN (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocN
    let A₂ := pureTrajA (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5) 170 120 20 50 allocN
    ∃ T > 0,
      IsFirstStageTrajOn (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
        170 120 20 50 allocR T B₁ R₁ N₁ A₁ ∧
      IsFirstStageTrajOn (1 / 2) (1 / 5) (3 / 10) (2 / 5) (3 / 20) (1 / 5)
        170 120 20 50 allocN T B₂ R₂ N₂ A₂ ∧
      ∀ t₀ ∈ Set.Ioc 0 T, cumFire B₁ t₀ < cumFire B₂ t₀ := by
  intro B₁ R₁ N₁ A₁ B₂ R₂ N₂ A₂
  have hc₂R_eq : threatRateR (2 / 5) (1 / 2) * allocR 0 +
      threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 * allocR 1 +
      threatRateA (1 / 5) (1 / 5) * allocR 2 = 1 / 5 := by
    simp only [threatRateR_def, threatRateN_def, threatRateA_def,
      allocR_zero, allocR_one, allocR_two]
    norm_num
  have hc₂N_eq : threatRateR (2 / 5) (1 / 2) * allocN 0 +
      threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 * allocN 1 +
      threatRateA (1 / 5) (1 / 5) * allocN 2 = 9 / 20 := by
    simp only [threatRateR_def, threatRateN_def, threatRateA_def,
      allocN_zero, allocN_one, allocN_two]
    norm_num
  obtain ⟨htraj₁, _⟩ := firstStageTrajOn_case1_of_pi
    allocR_mem_admissibleAllocations (by simp) (by linarith) (by linarith)
  obtain ⟨htraj₂, hB₂_ge⟩ := firstStageTrajOn_case1_of_pi
    allocN_mem_admissibleAllocations (by simp) (by linarith) (by linarith)
  refine ⟨1 / 5, by norm_num, htraj₁, htraj₂, fun t₀ ht₀ ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ cumFire B₂ t - cumFire B₁ t
  let u' : ℝ → ℝ := fun t ↦ B₂ t - B₁ t
  let u'' : ℝ → ℝ := fun t ↦
    ((9 / 20 : ℝ) * cumFire B₂ t - 58) - ((1 / 5 : ℝ) * cumFire B₁ t - 58)
  have hu0 : u 0 = 0 := by simp [u]
  have hu'0 : u' 0 = 0 := by simp [u', B₁, B₂]
  have hu_cont : ContinuousOn u (Set.Icc 0 (1 / 5)) :=
    (continuousOn_cumFire htraj₂.1.2.2.2.2.1).sub (continuousOn_cumFire htraj₁.1.2.2.2.2.1)
  have hu'_cont : ContinuousOn u' (Set.Icc 0 (1 / 5)) :=
    htraj₂.1.2.2.2.2.1.sub htraj₁.1.2.2.2.2.1
  have hdu : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 5), HasDerivAt u (u' t) t := fun t ht ↦
    (hasDerivAt_cumFire htraj₂.1.2.2.2.2.1 ht).sub (hasDerivAt_cumFire htraj₁.1.2.2.2.2.1 ht)
  have hdu' : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 5), HasDerivAt u' (u'' t) t := by
    intro t ht
    have hd₂ : HasDerivAt B₂ ((9 / 20 : ℝ) * cumFire B₂ t - 58) t := by
      convert hasDerivAt_B_eq_quadratic htraj₂.1 (by norm_num) ht using 1
      simp only [reducedC1_apply, reducedC2_apply, reducedC3_apply,
        allocN_zero, allocN_one, allocN_two]
      ring
    have hd₁ : HasDerivAt B₁ ((1 / 5 : ℝ) * cumFire B₁ t - 58) t := by
      convert hasDerivAt_B_eq_quadratic htraj₁.1 (by norm_num) ht using 1
      simp only [reducedC1_apply, reducedC2_apply, reducedC3_apply,
        allocR_zero, allocR_one, allocR_two]
      ring
    exact hd₂.sub hd₁
  have hX₂_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), 0 ≤ cumFire B₂ t := fun t ht ↦
    cumFire_nonneg (fun s hs ↦ (htraj₂.2 s ⟨hs.1, hs.2.trans ht.2⟩).1) ht.1
  have hcmp : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), 0 ≤ u t ∧ 0 ≤ u' t := by
    refine second_order_linear_ineq_nonneg (Real.sqrt_nonneg (1 / 5))
      hu0 hu'0 hu_cont hu'_cont hdu hdu' ?_
    intro t ht
    have hsq : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
    have hX₂ := hX₂_nn t (Set.Ioo_subset_Icc_self ht)
    have hid : u'' t - Real.sqrt (1 / 5) ^ 2 * u t = (1 / 4 : ℝ) * cumFire B₂ t := by
      dsimp [u, u'']
      rw [hsq]
      ring
    linarith
  have hu''_pos : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < u'' s := by
    intro s hs
    have hX₂_pos : 0 < cumFire B₂ s := by
      rw [cumFire_def]
      have hint : IntervalIntegrable B₂ MeasureTheory.volume 0 s :=
        (htraj₂.1.2.2.2.2.1.mono (Set.Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc
          hs.1.le
      have hle : (∫ _ in (0 : ℝ)..s, (100 : ℝ)) ≤ ∫ r in (0 : ℝ)..s, B₂ r :=
        intervalIntegral.integral_mono_on hs.1.le intervalIntegrable_const hint
          (fun r hr ↦ hB₂_ge r ⟨hr.1, hr.2.trans hs.2.le⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      linarith [hs.1]
    have hus := (hcmp s (Set.Ioo_subset_Icc_self hs)).1
    have hid : u'' s = (1 / 5 : ℝ) * u s + (1 / 4 : ℝ) * cumFire B₂ s := by
      dsimp [u, u'']
      ring
    linarith
  have hu'_pos : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 5), 0 < u' r := by
    intro r hr
    exact pos_of_hasDerivAt_pos hr.1 hu'0
      (hu'_cont.mono (Set.Icc_subset_Icc le_rfl hr.2.le))
      (fun x hx ↦ hdu' x ⟨hx.1, hx.2.trans hr.2⟩)
      (fun x hx ↦ hu''_pos x ⟨hx.1, hx.2.trans hr.2⟩)
  have hu_pos : 0 < u t₀ :=
    pos_of_hasDerivAt_pos ht₀.1 hu0
      (hu_cont.mono (Set.Icc_subset_Icc le_rfl ht₀.2))
      (fun x hx ↦ hdu x ⟨hx.1, hx.2.trans_le ht₀.2⟩)
      (fun x hx ↦ hu'_pos x ⟨hx.1, hx.2.trans_le ht₀.2⟩)
  exact sub_pos.mp hu_pos

/-- Treating the cumulative firepower `X(t_0)` as an independent constant when comparing the linear
coefficient `C_2` does not preserve monotonicity of the cubic energy polynomial: for `C_1 = 0`,
`C_3 = 58`, and `B_0 = 170`, increasing both `C_2` (from `1/5` to `9/20`) and `X` (from `10` to
`12`) strictly decreases `-(2/3) C_1 X^3 + C_2 X^2 - 2 C_3 X + B_0^2`. -/
theorem energy_cubic_not_monotone_in_independent_cumFire :
    let C₃ : ℝ := 58
    let B₀ : ℝ := 170
    ∃ C₂₁ C₂₂ X₁ X₂ : ℝ,
      0 < C₂₁ ∧ C₂₁ < C₂₂ ∧ 0 < X₁ ∧ X₁ < X₂ ∧
      -(2 / 3 : ℝ) * 0 * X₂ ^ 3 + C₂₂ * X₂ ^ 2 - 2 * C₃ * X₂ + B₀ ^ 2 <
        -(2 / 3 : ℝ) * 0 * X₁ ^ 3 + C₂₁ * X₁ ^ 2 - 2 * C₃ * X₁ + B₀ ^ 2 := by
  refine ⟨1 / 5, 9 / 20, 10, 12, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Refutation of the printed Stage-2 inequality `b_1 > b_2` in Case 1 of the first numerical
example (`\beta_R = 1/2`, `\beta_N = 3/10`, `\beta_A = 1/5`, `\alpha_c^N = 2/5`,
`\alpha_d^N = 3/20`, `\gamma_A = 1/5`, `R_0 = 120`, `N_0 = 20`), where `b_1 = 1/5` is strictly
smaller than `b_2 = 9/20`. -/
theorem erratum_first_example_stage2_printed_ineq_false :
    ¬ (threatRateR (2 / 5) (1 / 2) > threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20) := by
  simp only [threatRateR_def, threatRateN_def]
  norm_num

/-- Repaired threatening-rate ordering for Case 1 of the first numerical example
(`\beta_R = 1/2`, `\beta_N = 3/10`, `\beta_A = 1/5`, `\alpha_c^N = 2/5`, `\alpha_d^N = 3/20`,
`\gamma_A = 1/5`, `R_0 = 120`, `N_0 = 20`): Stage 1 has `b_2 > b_1 > b_3`, and after `N` is
eliminated, disconnected `R` has Stage-2 effective rate `\alpha_d^N \beta_R = 3/40 > 1/25 = b_3`. -/
theorem erratum_first_example_repaired_ineq :
    threatRateN (3 / 20) (2 / 5) (3 / 10) 120 20 > threatRateR (2 / 5) (1 / 2) ∧
      threatRateR (2 / 5) (1 / 2) > threatRateA (1 / 5) (1 / 5) ∧
      (3 / 20 : ℝ) * (1 / 2) > threatRateA (1 / 5) (1 / 5) := by
  simp only [threatRateR_def, threatRateN_def, threatRateA_def]
  norm_num

/-- Refutation of the printed threatening-rate chain `b_2 > b_1 > b_3` in the second numerical
example (`\beta_R = 1/2`, `\beta_A = 1/5`, `\beta_N = 1/5`, `\alpha_c = 2/5`, `\alpha_d = 3/20`,
`\gamma_A = 1/5`, `R_0 = 120`, `N_0 = 50`), where `b_2 = 3/25` is strictly smaller than
`b_1 = 1/5`. -/
theorem erratum_second_example_printed_ineq_false :
    ¬ (threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 > threatRateR (2 / 5) (1 / 2) ∧
        threatRateR (2 / 5) (1 / 2) > threatRateA (1 / 5) (1 / 5)) := by
  simp only [threatRateR_def, threatRateN_def, threatRateA_def]
  norm_num

/-- Repaired threatening-rate values, strict ordering `b_1 > b_2 > b_3`, and optimal first-stage
fire allocation `allocR = (1, 0, 0)` for the second numerical example (`\beta_R = 1/2`,
`\beta_A = 1/5`, `\beta_N = 1/5`, `\alpha_c = 2/5`, `\alpha_d = 3/20`, `\gamma_A = 1/5`,
`R_0 = 120`, `N_0 = 50`). -/
theorem erratum_second_example_repaired_ineq :
    threatRateR (2 / 5) (1 / 2) = 1 / 5 ∧
      threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 = 3 / 25 ∧
      threatRateA (1 / 5) (1 / 5) = 1 / 25 ∧
      threatRateR (2 / 5) (1 / 2) > threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 ∧
      threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 > threatRateA (1 / 5) (1 / 5) ∧
      optimalAllocation (threatRateR (2 / 5) (1 / 2))
        (threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50)
        (threatRateA (1 / 5) (1 / 5)) = allocR := by
  have hb₁ : threatRateR (2 / 5) (1 / 2) = 1 / 5 := by
    simp only [threatRateR_def]
    norm_num
  have hb₂ : threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 = 3 / 25 := by
    simp only [threatRateN_def]
    norm_num
  have hb₃ : threatRateA (1 / 5) (1 / 5) = 1 / 25 := by
    simp only [threatRateA_def]
    norm_num
  have h12 : threatRateR (2 / 5) (1 / 2) > threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 := by
    linarith
  have h23 : threatRateN (3 / 20) (2 / 5) (1 / 5) 120 50 > threatRateA (1 / 5) (1 / 5) := by
    linarith
  refine ⟨hb₁, hb₂, hb₃, h12, h23, ?_⟩
  rw [optimalAllocation_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨h12.le, (h23.trans h12).le⟩)
  · exact False.elim (h ⟨h12.le, (h23.trans h12).le⟩)

end Papers.arxiv_2104_02983
