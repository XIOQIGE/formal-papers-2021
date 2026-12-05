module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.DeficiencyIndices
public import Papers.arxiv_2110_15913.JacobiNormalizedSol
public import Papers.arxiv_2110_15913.PrincipalSolutions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Jacobi Endpoint Classification and Principal/Nonprincipal Solutions

This module formalizes the opening part of Section 5 (`\lb{s6}`, `main.tex` lines 1007–1110) of
Gesztesy, Piorkowski, and Stanfill (`arXiv:2110.15913v1`) under standard Lean axioms:

1. **Endpoint asymptotics of `y_2` (`(6.5)`)**: asymptotic expansions of `jacobiZeroSol2 α β x`
   as `x ↑ +1` and `x ↓ -1` (recording the sign flip at `x ↓ -1` and the logarithmic remainder at
   `α = 1` / `β = 1`; see `README.md#formalization-notes`).
2. **Regular / limit-circle / limit-point classification (`(6.6)`) and operator consequences**:
   `IsRegularAtLeft`, `IsRegularAtRight`, exact `(α, β)` equivalences at `∓1`, essential
   self-adjointness of `jacobiPreminOp α β`, deficiency indices of `jacobiMinOp α β`, and the
   Legendre, Gegenbauer, and Chebyshev I/II specializations of Remark 5.1.
3. **Principal and nonprincipal solutions (`(6.9)`–`(6.10)`)**: `exists_jacobiPrincipalPairLeft`,
   `exists_jacobiPrincipalPairRight`, and endpoint asymptotics of `u_{-1,α,β}(0, ·)`.

## Formalization notes

* In `(5.4)` (`\lb{6.5}`, `main.tex` lines 1040–1041), for `x ∈ (-1, 0)` the integral
  `y_2(x) = ∫_0^x (1 - x')^(-1 - α) (1 + x')^(-1 - β) dx'` is strictly negative, so as `x ↓ -1`
  the leading term has the opposite sign (`-2^(-1 - α) β⁻¹ (1 + x)^(-β)` for `β ≠ 0` and
  `+2^(-1 - α) ln(1 + x)` for `β = 0`, matching `(6.9)` four lines below). In addition, when
  `α = 1` (at `+1`) or `β = 1` (at `-1`), `(1 ∓ x)^(-1) * O(1 ∓ x) = O(1)` does not absorb the
  second-order `O(|ln(1 ∓ x)|)` remainder. Both are proved in repaired form below; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Polynomial Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Asymptotics of `jacobiZeroSol2` at `±1` (`(6.5)`) -/

/-- Sign of `jacobiZeroSol2 α β x` on `(0, 1)` and `(-1, 0)`: `y_2(x) > 0` for `x ∈ (0, 1)` and
`y_2(x) < 0` for `x ∈ (-1, 0)` (witnessing the sign correction in `(6.5)` as `x ↓ -1`). -/
theorem jacobiZeroSol2_pos_and_neg (α β : ℝ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < jacobiZeroSol2 α β x) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 0, jacobiZeroSol2 α β x < 0) := by
  have hpos : ∀ γ δ x, x ∈ Set.Ioo (0 : ℝ) 1 → 0 < jacobiZeroSol2 γ δ x := by
    intro γ δ x hx
    rw [jacobiZeroSol2_apply]
    have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo (by norm_num) hx.2
    exact intervalIntegral.integral_pos hx.1
      ((continuousOn_inv_jacobiP γ δ).mono hsub |>.congr fun t ht ↦ by
        dsimp only
        rw [jacobiP_apply, mul_inv, ← Real.rpow_neg (sub_pos.mpr (hsub ht).2).le,
          ← Real.rpow_neg (by linarith [(hsub ht).1])]
        congr 2 <;> ring)
      (fun t ht ↦ mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr (hsub ⟨ht.1.le, ht.2⟩).2) _).le
        (Real.rpow_pos_of_pos (by linarith [(hsub ⟨ht.1.le, ht.2⟩).1]) _).le)
      ⟨0, ⟨le_rfl, hx.1.le⟩, by simp⟩
  refine ⟨hpos α β, fun x hx ↦ ?_⟩
  have hnx : -x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := jacobiZeroSol2_neg α β (-x)
  rw [neg_neg] at h1
  linarith [hpos β α (-x) hnx]

private lemma lipschitz_one_add_rpow_near_one (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |(1 + t) ^ q - 2 ^ q| ≤ M * (1 - t) := by
  have hcont_d : ContinuousOn (fun s : ℝ ↦ q * (1 + s) ^ (q - 1)) (Set.Icc 0 1) :=
    continuousOn_const.mul <| ((continuous_const.add continuous_id).continuousOn).rpow_const
      fun s hs ↦ Or.inl (by change 1 + s ≠ 0; linarith [hs.1])
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hsub_cc : Set.uIcc t 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl
  have hd : ∀ s ∈ Set.uIcc t 1,
      HasDerivAt (fun u : ℝ ↦ (1 + u) ^ q) (q * (1 + s) ^ (q - 1)) s := fun s hs ↦ by
    have hs0 := hsub_cc hs
    refine ((Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (by change 1 + s ≠ 0; linarith [hs0.1]))).comp s
      ((hasDerivAt_id s).const_add 1)).congr_deriv ?_
    dsimp only [id]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hcont_d.mono hsub_cc).intervalIntegrable (μ := volume))
  rw [show (1 + (1 : ℝ)) = 2 by norm_num] at hint
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1)
    (C := max M₀ 0) fun s hs ↦ by
      rw [Set.uIoc_of_le ht.2] at hs
      exact (hM₀ s ⟨ht.1.trans hs.1.le, hs.2⟩).trans (le_max_left _ _)
  rw [hint, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_sub_comm] at hnorm
  exact hnorm

private lemma integral_one_sub_rpow_zero_x {s : ℝ} (hs : s ≠ -1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (1 - t) ^ s = (s + 1)⁻¹ * (1 - (1 - x) ^ (s + 1)) := by
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc 0 x := by rw [Set.uIcc_of_le hx.1.le]
  have hi : IntervalIntegrable (fun t ↦ (1 - t) ^ s) volume 0 x :=
    (((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
      (ht : t ∈ Set.uIcc 0 x) ↦ Or.inl (by change 1 - t ≠ 0; linarith [(hsub ht).2, hx.2])
      ).intervalIntegrable (μ := volume))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ -(s + 1)⁻¹ * (1 - u) ^ (s + 1)) ((1 - t) ^ s) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [(hsub ht).2, hx.2]
    have hne : s + 1 ≠ 0 := fun h ↦ hs (by linarith)
    refine (((Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl h1t.ne')).comp t
      ((hasDerivAt_id t).const_sub 1)).const_mul (-(s + 1)⁻¹)).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_zero, Real.one_rpow]; ring

private lemma integral_one_sub_inv_zero_x {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 : ℝ) = -Real.log (1 - x) := by
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc 0 x := by rw [Set.uIcc_of_le hx.1.le]
  have hi : IntervalIntegrable (fun t ↦ (1 - t) ^ (-1 : ℝ)) volume 0 x :=
    (((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
      (ht : t ∈ Set.uIcc 0 x) ↦ Or.inl (by change 1 - t ≠ 0; linarith [(hsub ht).2, hx.2])
      ).intervalIntegrable (μ := volume))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ -Real.log (1 - u)) ((1 - t) ^ (-1 : ℝ)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [(hsub ht).2, hx.2]
    refine (((Real.hasDerivAt_log h1t.ne').comp t
      ((hasDerivAt_id t).const_sub 1)).neg).congr_deriv ?_
    rw [Real.rpow_neg_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_zero, Real.log_one, neg_zero,
    sub_zero]

/-- **Right-endpoint asymptotics of `jacobiZeroSol2` (`(6.5)` at `x ↑ +1`)**:
1. For `α = 0`: `y_2(x) = -2^(-1 - β) ln(1 - x) + O(1)` as `x ↑ +1`.
2. For `α ≠ 0`, `α ≠ 1`: `y_2(x) = 2^(-1 - β) α⁻¹ (1 - x)^(-α) [1 + O(1 - x)] + O(1)` as `x ↑ +1`.
3. For `α = 1`: `y_2(x) - 2^(-1 - β) (1 - x)⁻¹ = O(|ln(1 - x)| + 1)` as `x ↑ +1`. -/
theorem jacobiZeroSol2_asymptotics_right (β : ℝ) :
    ((fun x ↦ jacobiZeroSol2 0 β x - (-2 ^ (-1 - β) * Real.log (1 - x)))
      =O[nhdsWithin 1 (Set.Iio 1)] (fun _ ↦ (1 : ℝ))) ∧
    (∀ {α : ℝ}, α ≠ 0 → α ≠ 1 → ∃ r bdd : ℝ → ℝ,
      r =O[nhdsWithin 1 (Set.Iio 1)] (fun x ↦ 1 - x) ∧
      bdd =O[nhdsWithin 1 (Set.Iio 1)] (fun _ ↦ (1 : ℝ)) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        jacobiZeroSol2 α β x = 2 ^ (-1 - β) * α⁻¹ * (1 - x) ^ (-α) * (1 + r x) + bdd x) ∧
    ((fun x ↦ jacobiZeroSol2 1 β x - 2 ^ (-1 - β) * (1 - x)⁻¹)
      =O[nhdsWithin 1 (Set.Iio 1)] (fun x ↦ |Real.log (1 - x)| + 1)) := by
  obtain ⟨M, hM0, hlip⟩ := lipschitz_one_add_rpow_near_one (-1 - β)
  have hev_01 : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with x h1 h2 using ⟨h1, h2⟩
  have hdecomp : ∀ α : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |jacobiZeroSol2 α β x - 2 ^ (-1 - β) * ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 - α)| ≤
        M * ∫ t in (0 : ℝ)..x, (1 - t) ^ (-α) := by
    intro α x hx
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
      rw [Set.uIcc_of_le hx.1.le]; exact Icc_subset_Ioo (by norm_num) hx.2
    have hi1 : IntervalIntegrable (fun t ↦ (1 - t) ^ (-1 - α) * (1 + t) ^ (-1 - β)) volume 0 x :=
      ((continuousOn_inv_jacobiP α β).mono hsub |>.congr fun t ht ↦ by
        rw [jacobiP_apply, mul_inv, ← Real.rpow_neg (sub_pos.mpr (hsub ht).2).le,
          ← Real.rpow_neg (by linarith [(hsub ht).1])]
        congr 2 <;> ring).intervalIntegrable (μ := volume)
    have hi2 : IntervalIntegrable (fun t ↦ 2 ^ (-1 - β) * (1 - t) ^ (-1 - α)) volume 0 x :=
      (((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
        (ht : t ∈ Set.uIcc 0 x) ↦ Or.inl (sub_pos.mpr (hsub ht).2).ne'
        ).intervalIntegrable (μ := volume)).const_mul _
    have hi_bd : IntervalIntegrable (fun t ↦ M * (1 - t) ^ (-α)) volume 0 x :=
      (((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
        (ht : t ∈ Set.uIcc 0 x) ↦ Or.inl (sub_pos.mpr (hsub ht).2).ne'
        ).intervalIntegrable (μ := volume)).const_mul _
    rw [jacobiZeroSol2_apply, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1.le).trans
      (intervalIntegral.integral_mono_on hx.1.le (hi1.sub hi2).norm hi_bd fun t ht ↦ ?_)
    have h1t : 0 < 1 - t := by linarith [ht.2, hx.2]
    rw [Real.norm_eq_abs, show (1 - t) ^ (-1 - α) * (1 + t) ^ (-1 - β) -
        2 ^ (-1 - β) * (1 - t) ^ (-1 - α) =
        ((1 + t) ^ (-1 - β) - 2 ^ (-1 - β)) * (1 - t) ^ (-1 - α) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t _)]
    calc |(1 + t) ^ (-1 - β) - 2 ^ (-1 - β)| * (1 - t) ^ (-1 - α)
        ≤ (M * (1 - t)) * (1 - t) ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right (hlip t ⟨ht.1, ht.2.trans hx.2.le⟩)
            (Real.rpow_pos_of_pos h1t _).le
      _ = M * ((1 - t) ^ (1 : ℝ) * (1 - t) ^ (-1 - α)) := by rw [Real.rpow_one]; ring
      _ = M * (1 - t) ^ (-α) := by rw [← Real.rpow_add h1t]; congr 2; ring
  refine ⟨?_, ?_, ?_⟩
  · refine IsBigO.of_bound M ?_
    filter_upwards [hev_01] with x hx
    have hd := hdecomp 0 x hx
    rw [sub_zero, integral_one_sub_inv_zero_x hx, neg_zero] at hd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one,
      show jacobiZeroSol2 0 β x - -2 ^ (-1 - β) * Real.log (1 - x) =
        jacobiZeroSol2 0 β x - 2 ^ (-1 - β) * -Real.log (1 - x) by ring]
    refine hd.trans ?_
    have h1 : ∫ t in (0 : ℝ)..x, (1 - t) ^ (0 : ℝ) = x := by simp
    rw [h1]; nlinarith [hx.2]
  · intro α hα0 hα1
    have hs1 : (-1 - α : ℝ) ≠ -1 := fun h ↦ hα0 (by linarith)
    have hs2 : (-α : ℝ) ≠ -1 := fun h ↦ hα1 (by linarith)
    let rem : ℝ → ℝ := fun x ↦
      jacobiZeroSol2 α β x - 2 ^ (-1 - β) * ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 - α)
    let J : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (1 - t) ^ (-α)
    let θ : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then rem x / J x else 0
    have hJ_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < J x := fun x hx ↦
      intervalIntegral.integral_pos hx.1
        (((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
          (ht : t ∈ Set.Icc 0 x) ↦ Or.inl (by change 1 - t ≠ 0; linarith [ht.2, hx.2])))
        (fun t ht ↦ (Real.rpow_pos_of_pos (by linarith [ht.2, hx.2]) _).le)
        ⟨0, ⟨le_rfl, hx.1.le⟩, by simp⟩
    have hθ_bd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |θ x| ≤ M := fun x hx ↦ by
      dsimp only [θ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, abs_div, abs_of_pos (hJ_pos x hx),
        div_le_iff₀ (hJ_pos x hx)]
      exact hdecomp α x hx
    let r : ℝ → ℝ := fun x ↦ -θ x * (1 - α)⁻¹ * 2 ^ (1 + β) * α * (1 - x)
    let bdd : ℝ → ℝ := fun x ↦ -2 ^ (-1 - β) * α⁻¹ + θ x * (1 - α)⁻¹
    refine ⟨r, bdd, ?_, ?_, fun x hx ↦ ?_⟩
    · refine IsBigO.of_bound (M * |(1 - α)⁻¹| * 2 ^ (1 + β) * |α|) ?_
      filter_upwards [hev_01] with x hx
      dsimp only [r]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_pos.mpr hx.2).le, abs_mul, abs_mul, abs_mul,
        abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos two_pos _),
        abs_of_pos (sub_pos.mpr hx.2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hθ_bd x hx) (abs_nonneg _))
            (Real.rpow_pos_of_pos two_pos _).le)
          (abs_nonneg _))
        (sub_pos.mpr hx.2).le
    · refine IsBigO.of_bound (2 ^ (-1 - β) * |α|⁻¹ + M * |(1 - α)⁻¹|) ?_
      filter_upwards [hev_01] with x hx
      dsimp only [bdd]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos two_pos _), abs_inv, abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hθ_bd x hx) (abs_nonneg _))
    · have hrem_eq : rem x = θ x * J x := by
        dsimp only [θ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, div_mul_cancel₀ _ (hJ_pos x hx).ne']
      have hJ_val : J x = (1 - α)⁻¹ * (1 - (1 - x) ^ (1 - α)) := by
        dsimp only [J]
        rw [integral_one_sub_rpow_zero_x hs2 hx, show -α + 1 = 1 - α by ring]
      have hmain_int : ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 - α) = α⁻¹ * ((1 - x) ^ (-α) - 1) := by
        rw [integral_one_sub_rpow_zero_x hs1 hx, show -1 - α + 1 = -α by ring]; ring
      have h2m : 2 ^ (-1 - β) * 2 ^ (1 + β) = (1 : ℝ) := by
        rw [← Real.rpow_add two_pos, show -1 - β + (1 + β) = 0 by ring, Real.rpow_zero]
      have hpow_m : (1 - x) ^ (-α) * (1 - x) = (1 - x) ^ (1 - α) := by
        nth_rw 2 [← Real.rpow_one (1 - x)]
        rw [← Real.rpow_add (sub_pos.mpr hx.2)]
        congr 1; ring
      have hsol : jacobiZeroSol2 α β x =
          2 ^ (-1 - β) * (α⁻¹ * ((1 - x) ^ (-α) - 1)) + θ x * ((1 - α)⁻¹ *
            (1 - (1 - x) ^ (1 - α))) := by
        dsimp only [rem] at hrem_eq
        linarith [hrem_eq, congrArg (2 ^ (-1 - β) * ·) hmain_int, congrArg (θ x * ·) hJ_val]
      rw [hsol]
      dsimp only [r, bdd]
      calc 2 ^ (-1 - β) * (α⁻¹ * ((1 - x) ^ (-α) - 1)) +
            θ x * ((1 - α)⁻¹ * (1 - (1 - x) ^ (1 - α)))
          = 2 ^ (-1 - β) * α⁻¹ * (1 - x) ^ (-α) - 2 ^ (-1 - β) * α⁻¹ +
              θ x * (1 - α)⁻¹ -
              (2 ^ (-1 - β) * 2 ^ (1 + β)) * (α⁻¹ * α) * θ x * (1 - α)⁻¹ *
                ((1 - x) ^ (-α) * (1 - x)) := by
            rw [h2m, inv_mul_cancel₀ hα0, hpow_m]; ring
        _ = 2 ^ (-1 - β) * α⁻¹ * (1 - x) ^ (-α) *
              (1 + -θ x * (1 - α)⁻¹ * 2 ^ (1 + β) * α * (1 - x)) +
              (-2 ^ (-1 - β) * α⁻¹ + θ x * (1 - α)⁻¹) := by ring
  · refine IsBigO.of_bound (max M (2 ^ (-1 - β))) ?_
    filter_upwards [hev_01] with x hx
    have hd := hdecomp 1 x hx
    have hs1 : (-1 - (1 : ℝ)) ≠ -1 := by norm_num
    rw [integral_one_sub_rpow_zero_x hs1 hx, integral_one_sub_inv_zero_x hx,
      show (-1 - (1 : ℝ) + 1) = -1 by ring, Real.rpow_neg_one] at hd
    have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
    have habs_log : -Real.log (1 - x) = |Real.log (1 - x)| := (abs_of_neg hlog_neg).symm
    rw [habs_log] at hd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have htri : |jacobiZeroSol2 1 β x - 2 ^ (-1 - β) * (1 - x)⁻¹| ≤
        |jacobiZeroSol2 1 β x - 2 ^ (-1 - β) * ((-1 : ℝ)⁻¹ * (1 - (1 - x)⁻¹))| +
          2 ^ (-1 - β) := by
      have hid : jacobiZeroSol2 1 β x - 2 ^ (-1 - β) * (1 - x)⁻¹ =
          (jacobiZeroSol2 1 β x - 2 ^ (-1 - β) * ((-1 : ℝ)⁻¹ * (1 - (1 - x)⁻¹))) +
            (-2 ^ (-1 - β)) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by
        rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos two_pos _)])
    refine htri.trans ?_
    have hM_le : M ≤ max M (2 ^ (-1 - β)) := le_max_left _ _
    have h2_le : 2 ^ (-1 - β) ≤ max M (2 ^ (-1 - β)) := le_max_right _ _
    nlinarith [hd, abs_nonneg (Real.log (1 - x))]

/-- **Left-endpoint asymptotics of `jacobiZeroSol2` (`(6.5)` at `x ↓ -1`, repaired signs)**:
1. For `β = 0`: `y_2(x) = 2^(-1 - α) ln(1 + x) + O(1)` as `x ↓ -1`.
2. For `β ≠ 0`, `β ≠ 1`: `y_2(x) = -2^(-1 - α) β⁻¹ (1 + x)^(-β) [1 + O(1 + x)] + O(1)` as `x ↓ -1`.
3. For `β = 1`: `y_2(x) - (-2^(-1 - α) (1 + x)⁻¹) = O(|ln(1 + x)| + 1)` as `x ↓ -1`. -/
theorem jacobiZeroSol2_asymptotics_left (α : ℝ) :
    ((fun x ↦ jacobiZeroSol2 α 0 x - 2 ^ (-1 - α) * Real.log (1 + x))
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun _ ↦ (1 : ℝ))) ∧
    (∀ {β : ℝ}, β ≠ 0 → β ≠ 1 → ∃ r bdd : ℝ → ℝ,
      r =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ 1 + x) ∧
      bdd =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun _ ↦ (1 : ℝ)) ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
        jacobiZeroSol2 α β x = -2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x) + bdd x) ∧
    ((fun x ↦ jacobiZeroSol2 α 1 x - (-2 ^ (-1 - α) * (1 + x)⁻¹))
      =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ |Real.log (1 + x)| + 1)) := by
  have hneg_tend : Tendsto (fun x : ℝ ↦ -x) (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_neg (-1 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num))
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Iio.mpr
            (by linarith [mem_Ioi.mp hx]))
  obtain ⟨h0, hne, h1⟩ := jacobiZeroSol2_asymptotics_right α
  refine ⟨?_, ?_, ?_⟩
  · refine (h0.comp_tendsto hneg_tend).neg_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]
    have hsym := jacobiZeroSol2_neg α 0 (-x)
    rw [neg_neg] at hsym
    rw [show (1 - -x : ℝ) = 1 + x by ring]
    linarith
  · intro β hβ0 hβ1
    obtain ⟨rR, bddR, hrR, hbddR, heqR⟩ := hne hβ0 hβ1
    refine ⟨fun x ↦ rR (-x), fun x ↦ -bddR (-x),
      (hrR.comp_tendsto hneg_tend).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; ring),
      (hbddR.comp_tendsto hneg_tend).neg_left, fun x hx ↦ ?_⟩
    have hnx : -x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsym := jacobiZeroSol2_neg α β (-x)
    rw [neg_neg] at hsym
    have hr := heqR (-x) hnx
    rw [show (1 - -x : ℝ) = 1 + x by ring] at hr
    linarith
  · refine (h1.comp_tendsto hneg_tend).neg_left.congr' ?_
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [show (1 - -x : ℝ) = 1 + x by ring])
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]
    have hsym := jacobiZeroSol2_neg α 1 (-x)
    rw [neg_neg] at hsym
    rw [show (1 - -x : ℝ) = 1 + x by ring]
    linarith

/-! ### 2. Regular / Limit-Circle / Limit-Point Classification (`(6.6)`) and Remark 5.1 -/

/-- Endpoint regularity at `a`: `a` is finite and `1/p, q, r ∈ L¹(a, c)` for some `c ∈ (a, b)`. -/
@[expose] def IsRegularAtLeft (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  (∃ a₀ : ℝ, a = (a₀ : EReal)) ∧ ∃ c ∈ openInterval a b,
    IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a c) volume ∧
      IntegrableOn q (openInterval a c) volume ∧ IntegrableOn r (openInterval a c) volume

/-- Definitional unfolding of `IsRegularAtLeft`. -/
theorem isRegularAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsRegularAtLeft a b p q r = ((∃ a₀ : ℝ, a = (a₀ : EReal)) ∧ ∃ c ∈ openInterval a b,
      IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval a c) volume ∧
        IntegrableOn q (openInterval a c) volume ∧ IntegrableOn r (openInterval a c) volume) := rfl

/-- Endpoint regularity at `b`: `b` is finite and `1/p, q, r ∈ L¹(c, b)` for some `c ∈ (a, b)`. -/
@[expose] def IsRegularAtRight (a b : EReal) (p q r : ℝ → ℝ) : Prop :=
  (∃ b₀ : ℝ, b = (b₀ : EReal)) ∧ ∃ c ∈ openInterval a b,
    IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval c b) volume ∧
      IntegrableOn q (openInterval c b) volume ∧ IntegrableOn r (openInterval c b) volume

/-- Definitional unfolding of `IsRegularAtRight`. -/
theorem isRegularAtRight_def (a b : EReal) (p q r : ℝ → ℝ) :
    IsRegularAtRight a b p q r = ((∃ b₀ : ℝ, b = (b₀ : EReal)) ∧ ∃ c ∈ openInterval a b,
      IntegrableOn (fun x ↦ (p x)⁻¹) (openInterval c b) volume ∧
        IntegrableOn q (openInterval c b) volume ∧ IntegrableOn r (openInterval c b) volume) := rfl

/-- Every regular right endpoint is in the limit-circle case. -/
theorem IsRegularAtRight.isLimitCircleAtRight {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (hreg : IsRegularAtRight a b p q r) :
    IsLimitCircleAtRight a b p q r := by
  obtain ⟨_, c, hc, hp, hq, hr⟩ := hreg
  exact isLimitCircleAtRight_of_integrableOn h hc hp hq hr

/-- Every regular left endpoint is in the limit-circle case. -/
theorem IsRegularAtLeft.isLimitCircleAtLeft {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (hreg : IsRegularAtLeft a b p q r) :
    IsLimitCircleAtLeft a b p q r := by
  obtain ⟨⟨a₀, ha₀⟩, c, hc, hp, hq, hr⟩ := hreg
  rw [isLimitCircleAtLeft_iff_reflect h]
  have hset : openInterval ((-c : ℝ) : EReal) (-a) = Neg.neg ⁻¹' openInterval a (c : EReal) := by
    ext x; simp [mem_openInterval_iff, EReal.lt_neg_comm, EReal.neg_lt_comm, and_comm]
  refine IsRegularAtRight.isLimitCircleAtRight h.reflect ⟨⟨-a₀, by simp [ha₀]⟩, -c,
    neg_mem_openInterval_reflect.mpr hc, ?_, ?_, ?_⟩
  · have hm := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun x ↦ (p x)⁻¹) (s := openInterval a c) (Homeomorph.neg ℝ).measurableEmbedding).mpr hp
    rwa [hset]
  · have hm := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := q) (s := openInterval a c) (Homeomorph.neg ℝ).measurableEmbedding).mpr hq
    rwa [hset]
  · have hm := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := r) (s := openInterval a c) (Homeomorph.neg ℝ).measurableEmbedding).mpr hr
    rwa [hset]

/-- **`(6.6)` at `-1` (regular)**: `τ_{α,β}` is regular at `-1` iff `β ∈ (-1, 0)`. -/
theorem isRegularAtLeft_jacobi_iff (α β : ℝ) :
    IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ β ∈ Set.Ioo (-1) 0 := by
  rw [← integrableOn_jacobiCoeffs_Ioo_neg_one_zero_iff α β]
  have h := jacobiHyp2_1 α β
  have h0 : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; norm_num
  constructor
  · rintro ⟨_, c, hc, hp, _, hr⟩
    rw [openInterval_coe_coe] at hp hr
    rcases le_total c 0 with hle | hge
    · have hp0 : IntegrableOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Ioo (-1) 0) volume :=
        (hp.union (h.integrableOn_inv_p_Icc hc h0)).mono_set fun x hx ↦
          if hxc : x < c then Or.inl ⟨hx.1, hxc⟩ else Or.inr ⟨not_lt.mp hxc, hx.2.le⟩
      have hr0 : IntegrableOn (jacobiR α β) (Set.Ioo (-1) 0) volume :=
        (hr.union (h.integrableOn_r_Icc hc h0)).mono_set fun x hx ↦
          if hxc : x < c then Or.inl ⟨hx.1, hxc⟩ else Or.inr ⟨not_lt.mp hxc, hx.2.le⟩
      exact ⟨hp0, by rw [jacobiQ_def]; exact integrableOn_zero, hr0⟩
    · exact ⟨hp.mono_set (Ioo_subset_Ioo_right hge),
        by rw [jacobiQ_def]; exact integrableOn_zero,
        hr.mono_set (Ioo_subset_Ioo_right hge)⟩
  · rintro ⟨hp, hq, hr⟩
    refine ⟨⟨-1, rfl⟩, 0, h0, ?_, ?_, ?_⟩ <;> rw [openInterval_coe_coe]
    · exact hp
    · exact hq
    · exact hr

/-- **`(6.6)` at `+1` (regular)**: `τ_{α,β}` is regular at `+1` iff `α ∈ (-1, 0)`. -/
theorem isRegularAtRight_jacobi_iff (α β : ℝ) :
    IsRegularAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ α ∈ Set.Ioo (-1) 0 := by
  rw [← integrableOn_jacobiCoeffs_Ioo_zero_one_iff α β]
  have h := jacobiHyp2_1 α β
  have h0 : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; norm_num
  constructor
  · rintro ⟨_, c, hc, hp, _, hr⟩
    rw [openInterval_coe_coe] at hp hr
    rcases le_total 0 c with hle | hge
    · have hp0 : IntegrableOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Ioo 0 1) volume :=
        ((h.integrableOn_inv_p_Icc h0 hc).union hp).mono_set fun x hx ↦
          if hcx : c < x then Or.inr ⟨hcx, hx.2⟩ else Or.inl ⟨hx.1.le, not_lt.mp hcx⟩
      have hr0 : IntegrableOn (jacobiR α β) (Set.Ioo 0 1) volume :=
        ((h.integrableOn_r_Icc h0 hc).union hr).mono_set fun x hx ↦
          if hcx : c < x then Or.inr ⟨hcx, hx.2⟩ else Or.inl ⟨hx.1.le, not_lt.mp hcx⟩
      exact ⟨hp0, by rw [jacobiQ_def]; exact integrableOn_zero, hr0⟩
    · exact ⟨hp.mono_set (Ioo_subset_Ioo_left hge),
        by rw [jacobiQ_def]; exact integrableOn_zero,
        hr.mono_set (Ioo_subset_Ioo_left hge)⟩
  · rintro ⟨hp, hq, hr⟩
    refine ⟨⟨1, rfl⟩, 0, h0, ?_, ?_, ?_⟩ <;> rw [openInterval_coe_coe]
    · exact hp
    · exact hq
    · exact hr

private lemma eq_lin_comb_jacobi_zero_sol {α β : ℝ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
      (jacobiR α β) u₀ u₁ (fun t ↦ (0 : ℂ) * u₀ t)) :
    ∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal),
      u₀ x = u₀ 0 + u₁ 0 * (jacobiZeroSol2 α β x : ℂ) := by
  have hoo := openInterval_coe_coe (-1) 1
  have h0 : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hu₁_const : ∀ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), u₁ x = u₁ 0 := by
    intro x hx
    rcases le_total 0 x with hle | hge
    · have heq := (hu.2.2 0 x h0 hx hle).2
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun _ _ ↦ by simp),
        intervalIntegral.integral_zero] at heq
      exact sub_eq_zero.mp heq
    · have heq := (hu.2.2 x 0 hx h0 hge).2
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun _ _ ↦ by simp),
        intervalIntegral.integral_zero] at heq
      exact (sub_eq_zero.mp heq).symm
  intro x hx
  have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := hoo ▸ hx
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
    rcases le_total 0 x with hle | hge
    · rw [uIcc_of_le hle]; exact Icc_subset_Ioo (by norm_num) hx_oo.2
    · rw [uIcc_of_ge hge]; exact Icc_subset_Ioo hx_oo.1 (by norm_num)
  have hint : ∫ t in (0 : ℝ)..x, ((jacobiP α β t)⁻¹ : ℂ) * u₁ t =
      u₁ 0 * (jacobiZeroSol2 α β x : ℂ) := by
    rw [jacobiZeroSol2_apply, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_oo := hsub ht
    rw [hu₁_const t (hoo.symm ▸ ht_oo), ← Complex.ofReal_inv, jacobiP_apply, mul_inv,
      ← Real.rpow_neg (sub_pos.mpr ht_oo.2).le, ← Real.rpow_neg (by linarith [ht_oo.1]),
      show -(α + 1) = -1 - α by ring, show -(β + 1) = -1 - β by ring, mul_comm]
  rcases le_total 0 x with hle | hge
  · have heq := (hu.1.2.2 0 x h0 hx hle).2
    rw [hint] at heq; linear_combination heq
  · have heq := (hu.1.2.2 x 0 hx h0 hge).2
    rw [intervalIntegral.integral_symm, hint] at heq; linear_combination -heq

/-- **Weyl limit-circle classification at `-1`**: `IsLimitCircleAtLeft` holds iff `β ∈ (-1, 1)`. -/
theorem isLimitCircleAtLeft_jacobi_iff (α β : ℝ) :
    IsLimitCircleAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ β ∈ Set.Ioo (-1) 1 := by
  refine ⟨fun hLC ↦ (memL2NearLeft_jacobiZeroSol2_iff α β).mp <|
    hLC 0 _ _ ((isSLQuasiSol_jacobiZeroSol2 α β).congr_rhs (jacobiHyp2_1 α β)
      (Eventually.of_forall fun _ ↦ by simp)), fun hβ ↦ ?_⟩
  rw [isLimitCircleAtLeft_iff_exists_z (jacobiHyp2_1 α β)]
  refine ⟨0, fun u₀ u₁ hu ↦ ?_⟩
  obtain ⟨c₁, hc₁, hm₁⟩ := (memL2NearLeft_one_jacobiR_iff α β).mpr hβ.1
  obtain ⟨c₂, hc₂, hm₂⟩ := (memL2NearLeft_jacobiZeroSol2_iff α β).mpr hβ
  have hoo := openInterval_coe_coe (-1) 1
  rw [hoo] at hc₁ hc₂
  let c : ℝ := min c₁ c₂
  have hc_open : c ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨lt_min hc₁.1 hc₂.1, (min_le_left _ _).trans_lt hc₁.2⟩
  have hsub₁ : openInterval ((-1 : ℝ) : EReal) (c : EReal) ⊆
      openInterval ((-1 : ℝ) : EReal) (c₁ : EReal) :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left _ _))⟩
  have hsub₂ : openInterval ((-1 : ℝ) : EReal) (c : EReal) ⊆
      openInterval ((-1 : ℝ) : EReal) (c₂ : EReal) :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_right _ _))⟩
  have h_ac := (jacobiHyp2_1 α β).mono hc_open.1 le_rfl hc_open.2.le
  have hm₁' : MemLp (fun _ ↦ (1 : ℂ)) 2
      (slMeasure ((-1 : ℝ) : EReal) (c : EReal) (jacobiR α β)) := by
    obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn
      ((jacobiHyp2_1 α β).mono (hoo.symm ▸ hc₁).1 le_rfl (hoo.symm ▸ hc₁).2.le)).mp hm₁
    exact (memLp_slMeasure_iff_integrableOn h_ac).mpr ⟨hm.mono_set hsub₁, hi.mono_set hsub₁⟩
  have hm₂' : MemLp (fun x ↦ (jacobiZeroSol2 α β x : ℂ)) 2
      (slMeasure ((-1 : ℝ) : EReal) (c : EReal) (jacobiR α β)) := by
    obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn
      ((jacobiHyp2_1 α β).mono (hoo.symm ▸ hc₂).1 le_rfl (hoo.symm ▸ hc₂).2.le)).mp hm₂
    exact (memLp_slMeasure_iff_integrableOn h_ac).mpr ⟨hm.mono_set hsub₂, hi.mono_set hsub₂⟩
  refine ⟨c, hc_open, ((hm₁'.const_mul (u₀ 0)).add (hm₂'.const_mul (u₁ 0))).ae_eq ?_⟩
  rw [ae_slMeasure_eq h_ac]
  filter_upwards [ae_restrict_mem
    (MeasurableSet.openInterval ((-1 : ℝ) : EReal) (c : EReal))] with x hx
  dsimp only [Pi.add_apply]
  rw [mul_one, (eq_lin_comb_jacobi_zero_sol hu x ⟨hx.1, hx.2.trans hc_open.2⟩).symm]

/-- **Weyl limit-circle classification at `+1`**: `IsLimitCircleAtRight` holds iff `α ∈ (-1, 1)`. -/
theorem isLimitCircleAtRight_jacobi_iff (α β : ℝ) :
    IsLimitCircleAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ α ∈ Set.Ioo (-1) 1 := by
  rw [isLimitCircleAtRight_iff_reflect (jacobiHyp2_1 α β),
    show -((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) by rw [← EReal.coe_neg],
    show -((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) by rw [← EReal.coe_neg, neg_neg],
    show (fun x ↦ jacobiP α β (-x)) = jacobiP β α from funext (jacobiP_neg α β),
    show (fun x ↦ jacobiQ α β (-x)) = jacobiQ β α from rfl,
    show (fun x ↦ jacobiR α β (-x)) = jacobiR β α from funext (jacobiR_neg α β)]
  exact isLimitCircleAtLeft_jacobi_iff β α

/-- **`(6.6)` at `-1` (non-regular limit circle)**: `τ_{α,β}` is non-regular limit circle at `-1`
iff `β ∈ [0, 1)`. -/
theorem isSingularLimitCircleAtLeft_jacobi_iff (α β : ℝ) :
    (IsLimitCircleAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) ∧
      ¬ IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β)) ↔ β ∈ Set.Ico 0 1 := by
  rw [isLimitCircleAtLeft_jacobi_iff, isRegularAtLeft_jacobi_iff, mem_Ioo, mem_Ioo, mem_Ico]
  exact ⟨fun ⟨⟨h1, h2⟩, hnr⟩ ↦ ⟨by by_contra hlt; exact hnr ⟨h1, not_le.mp hlt⟩, h2⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨by linarith, h1⟩, fun ⟨_, hlt⟩ ↦ hlt.not_ge h0⟩⟩

/-- **`(6.6)` at `+1` (non-regular limit circle)**: `τ_{α,β}` is non-regular limit circle at `+1`
iff `α ∈ [0, 1)`. -/
theorem isSingularLimitCircleAtRight_jacobi_iff (α β : ℝ) :
    (IsLimitCircleAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) ∧
      ¬ IsRegularAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β)) ↔ α ∈ Set.Ico 0 1 := by
  rw [isLimitCircleAtRight_jacobi_iff, isRegularAtRight_jacobi_iff, mem_Ioo, mem_Ioo, mem_Ico]
  exact ⟨fun ⟨⟨h1, h2⟩, hnr⟩ ↦ ⟨by by_contra hlt; exact hnr ⟨h1, not_le.mp hlt⟩, h2⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨by linarith, h1⟩, fun ⟨_, hlt⟩ ↦ hlt.not_ge h0⟩⟩

/-- **`(6.6)` at `-1` (limit point)**: `τ_{α,β}` is limit point at `-1` iff `β ∉ (-1, 1)`. -/
theorem isLimitPointAtLeft_jacobi_iff (α β : ℝ) :
    IsLimitPointAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ β ∉ Set.Ioo (-1) 1 :=
  not_congr (isLimitCircleAtLeft_jacobi_iff α β)

/-- **`(6.6)` at `+1` (limit point)**: `τ_{α,β}` is limit point at `+1` iff `α ∉ (-1, 1)`. -/
theorem isLimitPointAtRight_jacobi_iff (α β : ℝ) :
    IsLimitPointAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔ α ∉ Set.Ioo (-1) 1 :=
  not_congr (isLimitCircleAtRight_jacobi_iff α β)

/-- **Quasi-regularity of `τ_{α,β}` on `(-1, 1)`**: holds iff `α ∈ (-1, 1)` and `β ∈ (-1, 1)`. -/
theorem isQuasiRegular_jacobi_iff (α β : ℝ) :
    IsQuasiRegular ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β) ↔
      α ∈ Set.Ioo (-1) 1 ∧ β ∈ Set.Ioo (-1) 1 := by
  rw [isQuasiRegular_iff, isLimitCircleAtLeft_jacobi_iff, isLimitCircleAtRight_jacobi_iff, and_comm]

/-- **Essential self-adjointness of `jacobiPreminOp α β` (`main.tex` lines 1104–1106)**:
`T_{min,0,α,β}` is essentially self-adjoint in `L²((-1, 1); r_{α,β} dx)` iff
`α ∉ (-1, 1) ∧ β ∉ (-1, 1)`. -/
theorem isEssentiallySelfAdjoint_jacobiPreminOp_iff (α β : ℝ) :
    (jacobiPreminOp α β).IsEssentiallySelfAdjoint ↔
      α ∉ Set.Ioo (-1) 1 ∧ β ∉ Set.Ioo (-1) 1 := by
  have h := jacobiHyp2_1 α β
  rw [jacobiPreminOp_def, LinearPMap.isEssentiallySelfAdjoint_def, ← slMinOp_def,
    isSelfAdjoint_slMinOp_iff h, isLimitPointAtLeft_jacobi_iff, isLimitPointAtRight_jacobi_iff]
  exact ⟨fun ⟨_, _, hLP⟩ ↦ ⟨hLP.2, hLP.1⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨dense_slPreminOp_domain h, isClosable_slPreminOp h, hβ, hα⟩⟩

/-- **Self-adjointness of `jacobiMinOp α β`**: holds iff `α ∉ (-1, 1) ∧ β ∉ (-1, 1)`. -/
theorem isSelfAdjoint_jacobiMinOp_iff (α β : ℝ) :
    IsSelfAdjoint (jacobiMinOp α β) ↔ α ∉ Set.Ioo (-1) 1 ∧ β ∉ Set.Ioo (-1) 1 := by
  rw [jacobiMinOp_def, isSelfAdjoint_slMinOp_iff (jacobiHyp2_1 α β),
    isLimitPointAtLeft_jacobi_iff, isLimitPointAtRight_jacobi_iff, and_comm]

/-- **Equality `T_{min,α,β} = T_{max,α,β}`**: holds iff `α ∉ (-1, 1) ∧ β ∉ (-1, 1)`. -/
theorem jacobiMinOp_eq_jacobiMaxOp_iff (α β : ℝ) :
    jacobiMinOp α β = jacobiMaxOp α β ↔ α ∉ Set.Ioo (-1) 1 ∧ β ∉ Set.Ioo (-1) 1 := by
  rw [jacobiMinOp_def, jacobiMaxOp_def, slMinOp_eq_slMaxOp_iff_limitPoint (jacobiHyp2_1 α β),
    isLimitPointAtLeft_jacobi_iff, isLimitPointAtRight_jacobi_iff, and_comm]

/-- **Deficiency indices of `jacobiMinOp α β`** across all three `(α, β)` parameter regimes. -/
theorem hasDeficiencyIndices_jacobiMinOp (α β : ℝ) :
    (α ∈ Set.Ioo (-1) 1 ∧ β ∈ Set.Ioo (-1) 1 → (jacobiMinOp α β).HasDeficiencyIndices 2 2) ∧
    ((α ∉ Set.Ioo (-1) 1 ∧ β ∈ Set.Ioo (-1) 1) ∨ (α ∈ Set.Ioo (-1) 1 ∧ β ∉ Set.Ioo (-1) 1) →
      (jacobiMinOp α β).HasDeficiencyIndices 1 1) ∧
    (α ∉ Set.Ioo (-1) 1 ∧ β ∉ Set.Ioo (-1) 1 → (jacobiMinOp α β).HasDeficiencyIndices 0 0) := by
  have hd := hasDeficiencyIndices_slMinOp (jacobiHyp2_1 α β)
  rw [← jacobiMinOp_def] at hd
  refine ⟨fun hQR ↦ hd.1 ((isQuasiRegular_jacobi_iff α β).mpr hQR), fun h1 ↦ hd.2.1 ?_,
    fun ⟨hα, hβ⟩ ↦ hd.2.2 ⟨(isLimitPointAtLeft_jacobi_iff α β).mpr hβ,
      (isLimitPointAtRight_jacobi_iff α β).mpr hα⟩⟩
  rcases h1 with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · exact Or.inl ⟨(isLimitCircleAtLeft_jacobi_iff α β).mpr hβ,
      (isLimitPointAtRight_jacobi_iff α β).mpr hα⟩
  · exact Or.inr ⟨(isLimitPointAtLeft_jacobi_iff α β).mpr hβ,
      (isLimitCircleAtRight_jacobi_iff α β).mpr hα⟩

/-- **Remark 5.1 (`main.tex` lines 1153–1157): Legendre, Gegenbauer, and Chebyshev I/II**:
1. **Legendre (`α = β = 0`)**: non-regular limit circle at both `∓1`, deficiency indices `(2, 2)`.
2. **Gegenbauer (`α = β = μ - 1/2`)**: regular at `∓1` iff `μ ∈ (-1/2, 1/2)`, non-regular limit
   circle at `∓1` iff `μ ∈ [1/2, 3/2)`, limit point at `∓1` (and essentially self-adjoint) iff
   `μ ∉ (-1/2, 3/2)`.
3. **Chebyshev I (`α = β = -1/2`)** and **Chebyshev II (`α = β = 1/2`)**: regular at `∓1` for
   Chebyshev I and non-regular limit circle at `∓1` for Chebyshev II. -/
theorem remark5_1_specializations (μ : ℝ) :
    ((IsLimitCircleAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP 0 0) (jacobiQ 0 0) (jacobiR 0 0) ∧
        ¬ IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP 0 0) (jacobiQ 0 0) (jacobiR 0 0)) ∧
      (IsLimitCircleAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP 0 0) (jacobiQ 0 0) (jacobiR 0 0) ∧
        ¬ IsRegularAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP 0 0) (jacobiQ 0 0) (jacobiR 0 0)) ∧
      (jacobiMinOp 0 0).HasDeficiencyIndices 2 2) ∧
    ((IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP (μ - 1 / 2) (μ - 1 / 2))
          (jacobiQ (μ - 1 / 2) (μ - 1 / 2)) (jacobiR (μ - 1 / 2) (μ - 1 / 2)) ↔
        μ ∈ Set.Ioo (-1 / 2) (1 / 2)) ∧
      ((IsLimitCircleAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
            (jacobiP (μ - 1 / 2) (μ - 1 / 2))
            (jacobiQ (μ - 1 / 2) (μ - 1 / 2)) (jacobiR (μ - 1 / 2) (μ - 1 / 2)) ∧
          ¬ IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
            (jacobiP (μ - 1 / 2) (μ - 1 / 2))
            (jacobiQ (μ - 1 / 2) (μ - 1 / 2)) (jacobiR (μ - 1 / 2) (μ - 1 / 2))) ↔
        μ ∈ Set.Ico (1 / 2) (3 / 2)) ∧
      ((jacobiPreminOp (μ - 1 / 2) (μ - 1 / 2)).IsEssentiallySelfAdjoint ↔
        μ ∉ Set.Ioo (-1 / 2) (3 / 2))) ∧
    (IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP (-1 / 2) (-1 / 2))
        (jacobiQ (-1 / 2) (-1 / 2)) (jacobiR (-1 / 2) (-1 / 2)) ∧
      IsRegularAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP (-1 / 2) (-1 / 2))
        (jacobiQ (-1 / 2) (-1 / 2)) (jacobiR (-1 / 2) (-1 / 2)) ∧
      (IsLimitCircleAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP (1 / 2) (1 / 2))
          (jacobiQ (1 / 2) (1 / 2)) (jacobiR (1 / 2) (1 / 2)) ∧
        ¬ IsRegularAtLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP (1 / 2) (1 / 2))
          (jacobiQ (1 / 2) (1 / 2)) (jacobiR (1 / 2) (1 / 2))) ∧
      (IsLimitCircleAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP (1 / 2) (1 / 2))
          (jacobiQ (1 / 2) (1 / 2)) (jacobiR (1 / 2) (1 / 2)) ∧
        ¬ IsRegularAtRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiP (1 / 2) (1 / 2))
          (jacobiQ (1 / 2) (1 / 2)) (jacobiR (1 / 2) (1 / 2)))) := by
  refine ⟨⟨(isSingularLimitCircleAtLeft_jacobi_iff 0 0).mpr (by constructor <;> norm_num),
      (isSingularLimitCircleAtRight_jacobi_iff 0 0).mpr (by constructor <;> norm_num),
      (hasDeficiencyIndices_jacobiMinOp 0 0).1 ⟨by constructor <;> norm_num,
        by constructor <;> norm_num⟩⟩,
    ⟨by rw [isRegularAtLeft_jacobi_iff, mem_Ioo, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
     by rw [isSingularLimitCircleAtLeft_jacobi_iff, mem_Ico, mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
     by rw [isEssentiallySelfAdjoint_jacobiPreminOp_iff, and_self, mem_Ioo, mem_Ioo]
        exact not_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩,
    ⟨(isRegularAtLeft_jacobi_iff _ _).mpr (by constructor <;> norm_num),
      (isRegularAtRight_jacobi_iff _ _).mpr (by constructor <;> norm_num),
      (isSingularLimitCircleAtLeft_jacobi_iff _ _).mpr (by constructor <;> norm_num),
      (isSingularLimitCircleAtRight_jacobi_iff _ _).mpr (by constructor <;> norm_num)⟩⟩

/-! ### 3. Principal and Nonprincipal Solutions (`(6.9)`–`(6.10)`) -/

private lemma tendsto_jacobiPrincipalNeg_nhdsGT (α : ℝ) {β : ℝ} (hβ : β < 0) :
    Tendsto (jacobiPrincipalNeg α β) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hint : IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹) (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ).congr_set_ae
      Ioo_ae_eq_Icc.symm
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹)
      (Set.uIcc (-1 : ℝ) 0) (-1) :=
    (intervalIntegral.continuousOn_primitive_interval hint) (-1) Set.left_mem_uIcc
  have h_eq : nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 0) = nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_Ioo_eq_nhdsGT (by norm_num)
  have h_le : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ nhdsWithin (-1 : ℝ) (Set.uIcc (-1 : ℝ) 0) := by
    rw [← h_eq, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have h0 := hcont.tendsto.mono_left h_le
  rw [intervalIntegral.integral_same] at h0
  exact h0.congr fun x ↦ by
    rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]

private lemma tendsto_jacobiNonprincipalNeg_atTop (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) :
    Tendsto (jacobiNonprincipalNeg α β) (nhdsWithin (-1) (Set.Ioi (-1))) atTop := by
  have hcont_c : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-1 - α)) (Set.Icc (-1) 0) :=
    ((continuous_const.sub continuous_id).continuousOn).rpow_const fun t ht ↦
      Or.inl (by change 1 - t ≠ 0; linarith [ht.2])
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hcont_c
  set c₁ : ℝ := (1 - t₀) ^ (-1 - α)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (by linarith [ht₀.2]) _
  have h1_add : Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add continuous_id).tendsto (-1)).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by norm_num))
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (by linarith [mem_Ioi.mp hx]))
  have hlog_top : Tendsto (fun x : ℝ ↦ jacobiNonprincipalNeg α β 0 + c₁ * (-Real.log (1 + x)))
      (nhdsWithin (-1) (Set.Ioi (-1))) atTop :=
    tendsto_atTop_add_const_left _ _ <| Tendsto.const_mul_atTop hc₁_pos <|
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_add)
  refine tendsto_atTop_mono' _ ?_ hlog_top
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx1 hx0
  have hx : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx1, hx0⟩
  have hoo := openInterval_coe_coe (-1) 1
  have hx_mem : x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨hx.1, hx.2.trans zero_lt_one⟩
  have h0_mem : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hsol := (isRealSLHomSol_jacobiNonprincipalNeg α β).1
  have heq := (hsol.1.2.2 x 0 hx_mem h0_mem hx.2.le).2
  have hsub : Set.uIcc x 0 ⊆ Set.Ioo (-1) 1 := by
    rw [Set.uIcc_of_le hx.2.le]; exact Icc_subset_Ioo hx.1 zero_lt_one
  have hint_eq : (∫ t in x..(0 : ℝ), ((jacobiP α β t)⁻¹ : ℂ) *
      (jacobiNonprincipalNegQuasi α β t : ℂ)) =
      Complex.ofReal (-∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹) := by
    rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [jacobiNonprincipalNegQuasi_eq_neg_one α hβ0 (hsub ht), Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_inv, mul_neg_one]
  rw [hint_eq, ← Complex.ofReal_sub] at heq
  have hu_eq : jacobiNonprincipalNeg α β x =
      jacobiNonprincipalNeg α β 0 + ∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹ := by
    linarith [Complex.ofReal_injective heq]
  have hi_p : IntervalIntegrable (fun t ↦ (jacobiP α β t)⁻¹) volume x 0 :=
    ((continuousOn_inv_jacobiP α β).mono hsub).intervalIntegrable (μ := volume)
  have hi_inv : IntervalIntegrable (fun t ↦ c₁ * (1 + t) ^ (-1 : ℝ)) volume x 0 :=
    (((continuous_const.add continuous_id).continuousOn.rpow_const fun t
      (ht : t ∈ Set.uIcc x 0) ↦ Or.inl (by change 1 + t ≠ 0; linarith [(hsub ht).1])
      ).intervalIntegrable (μ := volume)).const_mul c₁
  have hd_log : ∀ t ∈ Set.uIcc x 0,
      HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + t) ^ (-1 : ℝ)) t := fun t ht ↦ by
    have ht1 : 0 < 1 + t := by linarith [(hsub ht).1]
    refine ((Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).const_add 1)).congr_deriv ?_
    rw [mul_one, Real.rpow_neg_one]
  have hlog_int : ∫ t in x..(0 : ℝ), c₁ * (1 + t) ^ (-1 : ℝ) = c₁ * (-Real.log (1 + x)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log (by
        exact ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
          (ht : t ∈ Set.uIcc x 0) ↦ Or.inl (by change 1 + t ≠ 0; linarith [(hsub ht).1])
          ).intervalIntegrable (μ := volume)),
      add_zero, Real.log_one, zero_sub]
  rw [hu_eq, ← hlog_int]
  refine add_le_add_right (intervalIntegral.integral_mono_on hx.2.le hi_inv hi_p fun t ht ↦ ?_) _
  have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1.trans_le ht.1, ht.2.trans_lt zero_lt_one⟩
  have ht1 : 0 < 1 + t := by linarith [ht_oo.1]
  rw [jacobiP_apply, mul_inv, ← Real.rpow_neg (sub_pos.mpr ht_oo.2).le,
    ← Real.rpow_neg ht1.le, show -(α + 1) = -1 - α by ring, show -(β + 1) = -1 - β by ring]
  exact mul_le_mul (hmin ⟨hx.1.le.trans ht.1, ht.2⟩)
    (Real.rpow_le_rpow_of_exponent_ge ht1 (by linarith [ht.2]) (by linarith))
    (Real.rpow_pos_of_pos ht1 _).le (Real.rpow_pos_of_pos (sub_pos.mpr ht_oo.2) _).le

private lemma jacobiNonprincipalNeg_eq_sub_zeroSol2 (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiNonprincipalNeg α β x = jacobiNonprincipalNeg α β 0 - jacobiZeroSol2 α β x := by
  have hoo := openInterval_coe_coe (-1) 1
  have hx_mem : x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := hoo.symm ▸ hx
  have h0_mem : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hsol := (isRealSLHomSol_jacobiNonprincipalNeg α β).1
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
    rcases le_total 0 x with hle | hge
    · rw [uIcc_of_le hle]; exact Icc_subset_Ioo (by norm_num) hx.2
    · rw [uIcc_of_ge hge]; exact Icc_subset_Ioo hx.1 (by norm_num)
  have hint_eq : (∫ t in (0 : ℝ)..x, ((jacobiP α β t)⁻¹ : ℂ) *
      (jacobiNonprincipalNegQuasi α β t : ℂ)) = Complex.ofReal (-jacobiZeroSol2 α β x) := by
    rw [jacobiZeroSol2_apply, Complex.ofReal_neg, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_oo := hsub ht
    rw [jacobiNonprincipalNegQuasi_eq_neg_one α hβ0 ht_oo, ← Complex.ofReal_inv,
      jacobiP_apply, mul_inv,
      ← Real.rpow_neg (sub_pos.mpr ht_oo.2).le, ← Real.rpow_neg (by linarith [ht_oo.1]),
      show -(α + 1) = -1 - α by ring, show -(β + 1) = -1 - β by ring]
    push_cast; ring
  rcases le_total 0 x with hle | hge
  · have heq := (hsol.1.2.2 0 x h0_mem hx_mem hle).2
    rw [hint_eq, ← Complex.ofReal_sub] at heq
    linarith [Complex.ofReal_injective heq]
  · have heq := (hsol.1.2.2 x 0 hx_mem h0_mem hge).2
    rw [intervalIntegral.integral_symm, hint_eq, ← Complex.ofReal_neg, neg_neg,
      ← Complex.ofReal_sub] at heq
    linarith [Complex.ofReal_injective heq]

/-- **Existence of a cutoff `c ∈ (-1, 0)` on which `(jacobiPrincipalNeg, jacobiNonprincipalNeg)`
forms a normalized left-endpoint principal/nonprincipal pair (`(6.9)`)** for all `α, β ∈ ℝ`. -/
theorem exists_jacobiPrincipalPairLeft (α β : ℝ) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 0,
      IsPrincipalNonprincipalPairLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) c 0
        (jacobiPrincipalNeg α β) (jacobiPrincipalNegQuasi α β)
        (jacobiNonprincipalNeg α β) (jacobiNonprincipalNegQuasi α β) := by
  have hoo := openInterval_coe_coe (-1) 1
  have hrF : rightFilter ((-1 : ℝ) : EReal) = nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    rightFilter_coe (-1)
  by_cases hβ : β < 0
  · let c : ℝ := -(1 / 2)
    have hc_oo : c ∈ Set.Ioo (-1 : ℝ) 0 := by dsimp [c]; constructor <;> norm_num
    have hoo_c := openInterval_coe_coe (-1) c
    have hu₀_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≤ c → 0 < jacobiPrincipalNeg α β x := by
      intro x hx _
      rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
      have hi_1x : IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹) (Set.Ioo (-1) x) volume := by
        have hi0 := (integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ
        rcases le_total x 0 with hle | hge
        · exact hi0.mono_set (Ioo_subset_Ioo_right hle)
        · exact (hi0.union ((continuousOn_inv_jacobiP α β).mono
            (Icc_subset_Ioo (by norm_num) hx.2) |>.integrableOn_Icc)).mono_set fun t ht ↦
              if ht0 : t < 0 then Or.inl ⟨ht.1, ht0⟩ else Or.inr ⟨not_lt.mp ht0, ht.2.le⟩
      let m : ℝ := (-1 + x) / 2
      have hm_1 : -1 < m := by dsimp [m]; linarith [hx.1]
      have hmx : m < x := by dsimp [m]; linarith [hx.1]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm_1.le).mpr
          (hi_1x.mono_set (Ioo_subset_Ioo_right hmx.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmx.le).mpr
          (hi_1x.mono_set (Ioo_subset_Ioo_left hm_1.le)))
      rw [← hadj]
      have hnn : 0 ≤ ∫ t in (-1 : ℝ)..m, (jacobiP α β t)⁻¹ := by
        rw [intervalIntegral.integral_of_le hm_1.le,
          ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          inv_nonneg.mpr (jacobiP_pos α β ⟨ht.1, (ht.2.trans hmx).trans hx.2⟩).le
      have hsub_mx : Set.Icc m x ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hm_1 hx.2
      have hpos : 0 < ∫ t in m..x, (jacobiP α β t)⁻¹ :=
        intervalIntegral.integral_pos hmx ((continuousOn_inv_jacobiP α β).mono hsub_mx)
          (fun t ht ↦ inv_nonneg.mpr (jacobiP_pos α β (hsub_mx ⟨ht.1.le, ht.2⟩)).le)
          ⟨x, ⟨hmx.le, le_rfl⟩, inv_pos.mpr (jacobiP_pos α β hx)⟩
      linarith
    refine ⟨c, hc_oo, isRealSLHomSol_jacobiPrincipalNeg α β,
      isRealSLHomSol_jacobiNonprincipalNeg α β,
      fun x hx hxc ↦ ⟨(hu₀_pos x (hoo ▸ hx) hxc).ne', by simp [hβ]⟩,
      fun x hx ↦ wronskian_jacobiNonprincipalNeg_jacobiPrincipalNeg α β (hoo ▸ hx), ?_, ?_, ?_⟩
    · rw [hrF, isLittleO_iff_tendsto' (Eventually.of_forall fun x h0 ↦ by simp [hβ] at h0)]
      exact (tendsto_jacobiPrincipalNeg_nhdsGT α hβ).congr fun x ↦ by simp [hβ]
    · rw [hoo_c]; intro hint
      let M : ℝ := (∫ t in Set.Ioo (-1 : ℝ) c,
        (jacobiP α β t)⁻¹ * (jacobiPrincipalNeg α β t)⁻¹ ^ 2) + (jacobiPrincipalNeg α β c)⁻¹
      have hten_inv : Tendsto (fun x ↦ (jacobiPrincipalNeg α β x)⁻¹)
          (nhdsWithin (-1) (Set.Ioi (-1))) atTop :=
        tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_jacobiPrincipalNeg_nhdsGT α hβ) <| by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.1)]
              with x hx1 hxc using hu₀_pos x ⟨hx1, hxc.trans (hc_oo.2.trans zero_lt_one)⟩ hxc.le
      have hev_1c : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), -1 < x ∧ x < c := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.1)]
          with x h1 h2 using ⟨h1, h2⟩
      obtain ⟨x, hx_gt, hx_1, hx_c⟩ := ((hten_inv.eventually_gt_atTop M).and hev_1c).exists
      have hsub_xc : Set.uIcc x c ⊆ Set.Ioo (-1) 1 := by
        rw [uIcc_of_le hx_c.le]; exact Icc_subset_Ioo hx_1 (hc_oo.2.trans zero_lt_one)
      have hd_u : ∀ t ∈ Set.uIcc x c,
          HasDerivAt (fun s ↦ -(jacobiPrincipalNeg α β s)⁻¹)
            ((jacobiP α β t)⁻¹ * (jacobiPrincipalNeg α β t)⁻¹ ^ 2) t := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 1 := hsub_xc ht
        have htc : t ≤ c := (uIcc_of_le hx_c.le ▸ ht).2
        have hne := (hu₀_pos t ht_oo htc).ne'
        have hdu : HasDerivAt (jacobiPrincipalNeg α β) ((jacobiP α β t)⁻¹) t := by
          have hev : jacobiPrincipalNeg α β =ᶠ[𝓝 t]
              fun s ↦ (∫ u in (-1 : ℝ)..0, (jacobiP α β u)⁻¹) + jacobiZeroSol2 α β s := by
            filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs
              using jacobiPrincipalNeg_eq_add_jacobiZeroSol2 α hβ hs
          exact (hev.hasDerivAt_iff.mpr <|
            (hasDerivAt_jacobiZeroSol2 α β ht_oo).const_add _).congr_deriv rfl
        refine (hdu.inv hne).neg.congr_deriv ?_
        field_simp [hne]
      have hint_xc : IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹ * (jacobiPrincipalNeg α β t)⁻¹ ^ 2)
          (Set.uIcc x c) volume := by
        refine (((continuousOn_inv_jacobiP α β).mono hsub_xc).mul
          ((((isRealSLHomSol_jacobiPrincipalNeg α β).continuousOn.1.mono (hoo ▸ hsub_xc)).inv₀
            fun t ht ↦ (hu₀_pos t (hsub_xc ht) (uIcc_of_le hx_c.le ▸ ht).2).ne').pow 2)
          ).integrableOn_compact isCompact_uIcc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u
        (hint_xc.intervalIntegrable)
      have hle_tot : (∫ t in x..c, (jacobiP α β t)⁻¹ * (jacobiPrincipalNeg α β t)⁻¹ ^ 2) ≤
          ∫ t in Set.Ioo (-1 : ℝ) c, (jacobiP α β t)⁻¹ * (jacobiPrincipalNeg α β t)⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_of_le hx_c.le,
          ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        exact setIntegral_mono_set hint
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            mul_nonneg (inv_nonneg.mpr
              (jacobiP_pos α β ⟨ht.1, ht.2.trans (hc_oo.2.trans zero_lt_one)⟩).le) (sq_nonneg _))
          (Eventually.of_forall fun t ht ↦ ⟨hx_1.trans ht.1, ht.2⟩)
      dsimp only [M] at hx_gt
      linarith
    · rw [hoo_c]
      exact (((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ).mono_set
        (Ioo_subset_Ioo_right hc_oo.2.le)).congr_fun
        (fun x _ ↦ by simp [hβ]) measurableSet_Ioo
  · have hβ0 : 0 ≤ β := not_lt.mp hβ
    have hev_ge1 := (tendsto_jacobiNonprincipalNeg_atTop α hβ0).eventually_ge_atTop 1
    obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_ge1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let c : ℝ := min (-1 + δ / 2) (-1 / 2)
    have hc_oo : c ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hoo_c := openInterval_coe_coe (-1) c
    have huHat_ge1 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≤ c → 1 ≤ jacobiNonprincipalNeg α β x := by
      intro x hx hxc
      refine hU_sub ⟨hball ?_, hx.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hxc' : x ≤ -1 + δ / 2 := hxc.trans (min_le_left _ _)
      exact ⟨by linarith [hx.1], by linarith⟩
    refine ⟨c, hc_oo, isRealSLHomSol_jacobiPrincipalNeg α β,
      isRealSLHomSol_jacobiNonprincipalNeg α β,
      fun x hx hxc ↦ ⟨by simp [hβ], by linarith [huHat_ge1 x (hoo ▸ hx) hxc]⟩,
      fun x hx ↦ wronskian_jacobiNonprincipalNeg_jacobiPrincipalNeg α β (hoo ▸ hx), ?_, ?_, ?_⟩
    · rw [hrF, isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc_oo.1)]
          with x hx1 hxc h0
        linarith [huHat_ge1 x ⟨hx1, hxc.trans (hc_oo.2.trans zero_lt_one)⟩ hxc.le])]
      refine (tendsto_inv_atTop_zero.comp (tendsto_jacobiNonprincipalNeg_atTop α hβ0)).congr
        fun x ↦ by simp [hβ, div_eq_inv_mul]
    · rw [hoo_c]; intro hint
      have hint0 : IntegrableOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Ioo (-1) 0) volume := by
        have hi_c : IntegrableOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Ioo (-1) c) volume :=
          hint.congr_fun (fun x _ ↦ by simp [hβ]) measurableSet_Ioo
        have hi_c0 : IntegrableOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Icc c 0) volume :=
          ((continuousOn_inv_jacobiP α β).mono
            (Icc_subset_Ioo hc_oo.1 zero_lt_one)).integrableOn_Icc
        exact (hi_c.union hi_c0).mono_set fun x hx ↦
          if hxc : x < c then Or.inl ⟨hx.1, hxc⟩ else Or.inr ⟨not_lt.mp hxc, hx.2.le⟩
      exact hβ ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mp hint0)
    · rw [hoo_c]
      let a_seq : ℕ → ℝ := fun n ↦ -1 + (c + 1) / ((n : ℝ) + 2)
      have ha_oo : ∀ n : ℕ, a_seq n ∈ Set.Ioo (-1 : ℝ) c := fun n ↦ by
        have hc1 : 0 < c + 1 := by linarith [hc_oo.1]
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨by dsimp [a_seq]; linarith [div_pos hc1 (zero_lt_one.trans hn2)], ?_⟩
        dsimp [a_seq]
        have hlt : (c + 1) / ((n : ℝ) + 2) < c + 1 :=
          div_lt_self hc1 hn2
        linarith
      have ha_tend : Tendsto a_seq atTop (𝓝 (-1 : ℝ)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (c + 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using hdiv.const_add (-1 : ℝ)
      have hfi_n : ∀ n : ℕ, IntegrableOn
          (fun x ↦ (jacobiP α β x)⁻¹ * (jacobiNonprincipalNeg α β x)⁻¹ ^ 2)
          (Set.Ioc (a_seq n) c) volume := fun n ↦ by
        have hsub : Set.Icc (a_seq n) c ⊆ Set.Ioo (-1) 1 :=
          Icc_subset_Ioo (ha_oo n).1 (hc_oo.2.trans zero_lt_one)
        exact (((continuousOn_inv_jacobiP α β).mono hsub).mul
          ((((isRealSLHomSol_jacobiNonprincipalNeg α β).continuousOn.1.mono (hoo ▸ hsub)).inv₀
            fun t ht ↦ by linarith [huHat_ge1 t (hsub ht) ht.2]).pow 2)
          ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine (integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
        (I := (jacobiNonprincipalNeg α β c)⁻¹) hfi_n ha_tend ?_).congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc
      refine Eventually.of_forall fun n ↦ ?_
      have han := ha_oo n
      have hsub_nc : Set.uIcc (a_seq n) c ⊆ Set.Ioo (-1) 1 := by
        rw [uIcc_of_le han.2.le]; exact Icc_subset_Ioo han.1 (hc_oo.2.trans zero_lt_one)
      have hd_inv : ∀ t ∈ Set.uIcc (a_seq n) c,
          HasDerivAt (fun s ↦ (jacobiNonprincipalNeg α β s)⁻¹)
            ((jacobiP α β t)⁻¹ * (jacobiNonprincipalNeg α β t)⁻¹ ^ 2) t := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 1 := hsub_nc ht
        have htc : t ≤ c := (uIcc_of_le han.2.le ▸ ht).2
        have hne : jacobiNonprincipalNeg α β t ≠ 0 := by linarith [huHat_ge1 t ht_oo htc]
        have hdu : HasDerivAt (jacobiNonprincipalNeg α β) (-(jacobiP α β t)⁻¹) t := by
          have hev : jacobiNonprincipalNeg α β =ᶠ[𝓝 t]
              fun s ↦ jacobiNonprincipalNeg α β 0 - jacobiZeroSol2 α β s := by
            filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs
              using jacobiNonprincipalNeg_eq_sub_zeroSol2 α hβ0 hs
          exact (hev.hasDerivAt_iff.mpr <|
            (hasDerivAt_const t (jacobiNonprincipalNeg α β 0)).sub
              (hasDerivAt_jacobiZeroSol2 α β ht_oo)).congr_deriv (by ring)
        refine (hdu.inv hne).congr_deriv ?_
        field_simp [hne]
      have hi_nc : IntervalIntegrable
          (fun t ↦ (jacobiP α β t)⁻¹ * (jacobiNonprincipalNeg α β t)⁻¹ ^ 2)
          volume (a_seq n) c :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le han.2.le).mpr (hfi_n n)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hi_nc
      have hnorm_eq : (∫ x in Set.Ioc (a_seq n) c,
          ‖(jacobiP α β x)⁻¹ * (jacobiNonprincipalNeg α β x)⁻¹ ^ 2‖) =
          ∫ x in a_seq n..c, (jacobiP α β x)⁻¹ * (jacobiNonprincipalNeg α β x)⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_of_le han.2.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        exact Real.norm_of_nonneg (mul_nonneg
          (inv_nonneg.mpr (jacobiP_pos α β ⟨han.1.trans ht.1,
            ht.2.trans_lt (hc_oo.2.trans zero_lt_one)⟩).le) (sq_nonneg _))
      have hpos_an : 0 ≤ (jacobiNonprincipalNeg α β (a_seq n))⁻¹ :=
        inv_nonneg.mpr (by linarith [huHat_ge1 (a_seq n) ⟨han.1,
          han.2.trans (hc_oo.2.trans zero_lt_one)⟩ han.2.le])
      rw [hnorm_eq, hftc]; linarith

/-- **Existence of a cutoff `d ∈ (0, 1)` on which `(jacobiPrincipalPos, jacobiNonprincipalPos)`
forms a normalized right-endpoint principal/nonprincipal pair (`(6.10)`)** for all `α, β ∈ ℝ`. -/
theorem exists_jacobiPrincipalPairRight (α β : ℝ) :
    ∃ d ∈ Set.Ioo (0 : ℝ) 1,
      IsPrincipalNonprincipalPairRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP α β) (jacobiQ α β) (jacobiR α β) d 0
        (jacobiPrincipalPos α β) (jacobiPrincipalPosQuasi α β)
        (jacobiNonprincipalPos α β) (jacobiNonprincipalPosQuasi α β) := by
  obtain ⟨c, hc_oo, hpL⟩ := exists_jacobiPrincipalPairLeft β α
  refine ⟨-c, ⟨by linarith [hc_oo.2], by linarith [hc_oo.1]⟩, ?_⟩
  rw [isPrincipalNonprincipalPairRight_iff_reflect (jacobiHyp2_1 α β),
    show -((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) by rw [← EReal.coe_neg],
    show -((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) by rw [← EReal.coe_neg, neg_neg],
    neg_neg,
    show (fun x ↦ jacobiP α β (-x)) = jacobiP β α from funext (jacobiP_neg α β),
    show (fun x ↦ jacobiQ α β (-x)) = jacobiQ β α from rfl,
    show (fun x ↦ jacobiR α β (-x)) = jacobiR β α from funext (jacobiR_neg α β)]
  by_cases hα : α < 0
  · obtain ⟨hu, huHat, hne, hW, ho, hnint, hint⟩ := hpL
    have hu' : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP β α) (jacobiQ β α) (jacobiR β α) 0
        (fun x ↦ jacobiPrincipalPos α β (-x)) (fun x ↦ -jacobiPrincipalPosQuasi α β (-x)) := by
      have hm := hu.const_mul (k := (-1 : ℝ)) (by norm_num)
      simpa only [jacobiPrincipalPos_apply, jacobiPrincipalPosQuasi_apply,
        jacobiPrincipalNegQuasi_apply, hα, ↓reduceIte, neg_neg, neg_one_mul, mul_one] using hm
    have huHat' : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiP β α) (jacobiQ β α) (jacobiR β α) 0
        (fun x ↦ -jacobiNonprincipalPos α β (-x))
        (fun x ↦ jacobiNonprincipalPosQuasi α β (-x)) := by
      have hm := huHat.const_mul (k := (-1 : ℝ)) (by norm_num)
      simpa only [jacobiNonprincipalPos_apply, jacobiNonprincipalPosQuasi_apply,
        jacobiNonprincipalNeg_apply, jacobiNonprincipalNegQuasi_apply, hα, ↓reduceIte,
        neg_one_mul, mul_one, mul_zero] using hm
    refine ⟨hu', huHat', fun x hx hxc ↦ ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hne x hx hxc
      simpa [jacobiPrincipalPos_apply, jacobiNonprincipalPos_apply, hα] using
        And.intro (neg_ne_zero.mpr h1) h2
    · have hWx := hW x hx
      simp only [jacobiPrincipalPos_apply, jacobiPrincipalPosQuasi_apply,
        jacobiNonprincipalPos_apply, jacobiNonprincipalPosQuasi_apply, hα, ↓reduceIte, neg_neg]
      simp only [jacobiPrincipalNegQuasi_apply, jacobiNonprincipalNeg_apply,
        jacobiNonprincipalNegQuasi_apply, hα, ↓reduceIte] at hWx
      linarith
    · have ho' : (fun x ↦ -jacobiPrincipalNeg β α x) =o[rightFilter ((-1 : ℝ) : EReal)]
          (fun _ : ℝ ↦ (-1 : ℝ)) :=
        (ho.neg_left.neg_right).congr'
          (Eventually.of_forall fun _ ↦ rfl)
          (Eventually.of_forall fun x ↦ by simp [jacobiNonprincipalNeg_apply, hα])
      exact ho'.congr'
        (Eventually.of_forall fun x ↦ by simp [jacobiPrincipalPos_apply, hα])
        (Eventually.of_forall fun x ↦ by simp [jacobiNonprincipalPos_apply, hα])
    · intro hc_int
      refine hnint (hc_int.congr_fun (fun x _ ↦ ?_)
        (MeasurableSet.openInterval ((-1 : ℝ) : EReal) (c : EReal)))
      simp [jacobiPrincipalPos_apply, hα, inv_neg]
    · refine hint.congr_fun (fun x _ ↦ ?_)
        (MeasurableSet.openInterval ((-1 : ℝ) : EReal) (c : EReal))
      simp [jacobiNonprincipalPos_apply, jacobiNonprincipalNeg_apply, hα]
  · convert hpL using 1
    · ext x; simp [jacobiPrincipalPos_apply, jacobiPrincipalNeg_apply, hα]
    · ext x; simp [jacobiPrincipalPosQuasi_apply, jacobiPrincipalNegQuasi_apply, hα]
    · ext x; simp [jacobiNonprincipalPos_apply, hα]
    · ext x; simp [jacobiNonprincipalPosQuasi_apply, hα]

/-- **Asymptotics of `jacobiPrincipalNeg` (`(6.9)` first equation)**: for `β < 0`,
`u_{-1,α,β}(0, x) = -2^(-α - 1) β⁻¹ (1 + x)^(-β) [1 + O(1 + x)]` as `x ↓ -1`, and for `0 ≤ β`,
`u_{-1,α,β}(0, x) = 1`. -/
theorem jacobiPrincipalNeg_asymptotics (α : ℝ) :
    (∀ {β : ℝ}, β < 0 → ∃ r : ℝ → ℝ,
      r =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ 1 + x) ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
        jacobiPrincipalNeg α β x = -2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x)) ∧
    (∀ {β : ℝ} (x : ℝ), 0 ≤ β → jacobiPrincipalNeg α β x = 1) := by
  refine ⟨fun {β} hβ ↦ ?_, fun {β} x hβ ↦ by simp [not_lt.mpr hβ]⟩
  obtain ⟨M, hM0, hlip⟩ := lipschitz_one_add_rpow_near_one (-1 - α)
  have h1β_pos : 0 < 1 - β := by linarith
  let rem : ℝ → ℝ := fun x ↦ jacobiPrincipalNeg α β x - (-2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β))
  let r : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (-1 : ℝ) 0 then rem x / (-2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)) else 0
  have hrem_bd : ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      |rem x| ≤ M * (1 - β)⁻¹ * (1 + x) ^ (1 - β) := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hi_p : IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹) (Set.Ioo (-1) x) volume :=
      ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ).mono_set
        (Ioo_subset_Ioo_right hx.2.le)
    have hi_lead : IntegrableOn (fun t ↦ 2 ^ (-α - 1) * (1 + t) ^ (-1 - β))
        (Set.Ioo (-1) x) volume := by
      have hi0 : IntegrableOn (fun t ↦ (1 - t) ^ (0 : ℝ) * (1 + t) ^ (-1 - β))
          (Set.Ioo (-1) x) volume :=
        ((integrableOn_jacobiR_Ioo_neg_one_zero_iff 0 (-1 - β)).mpr (by linarith)).mono_set
          (Ioo_subset_Ioo_right hx.2.le)
      exact IntegrableOn.congr_fun (hi0.const_mul (2 ^ (-α - 1)))
        (fun t _ ↦ by simp) measurableSet_Ioo
    have hi_dom : IntegrableOn (fun t ↦ M * (1 + t) ^ (-β)) (Set.Ioo (-1) x) volume := by
      have hi0 : IntegrableOn (fun t ↦ (1 - t) ^ (0 : ℝ) * (1 + t) ^ (-β))
          (Set.Ioo (-1) x) volume :=
        ((integrableOn_jacobiR_Ioo_neg_one_zero_iff 0 (-β)).mpr (by linarith)).mono_set
          (Ioo_subset_Ioo_right hx.2.le)
      exact IntegrableOn.congr_fun (hi0.const_mul M) (fun t _ ↦ by simp) measurableSet_Ioo
    have hlead_int : ∫ t in (-1 : ℝ)..x, 2 ^ (-α - 1) * (1 + t) ^ (-1 - β) =
        -2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) := by
      let F : ℝ → ℝ := fun u ↦ -2 ^ (-α - 1) * β⁻¹ * (1 + u) ^ (-β)
      have hcontF : ContinuousOn F (Set.Icc (-1) x) :=
        continuousOn_const.mul <| ((continuous_const.add continuous_id).continuousOn).rpow_const
          fun u _ ↦ Or.inr (by linarith)
      have hdF : ∀ t ∈ Set.Ioo (-1 : ℝ) x,
          HasDerivAt F (2 ^ (-α - 1) * (1 + t) ^ (-1 - β)) t := fun t ht ↦ by
        have ht1 : 0 < 1 + t := by linarith [ht.1]
        refine (((Real.hasDerivAt_rpow_const (p := -β) (Or.inl ht1.ne')).comp t
          ((hasDerivAt_id t).const_add 1)).const_mul (-2 ^ (-α - 1) * β⁻¹)).congr_deriv ?_
        rw [mul_one, show -β - 1 = -1 - β by ring]; field_simp [hβ.ne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le hcontF
        (fun t ht ↦ (hdF t ht).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi_lead)
      rw [hftc]; dsimp only [F]
      rw [add_neg_cancel, Real.zero_rpow (neg_ne_zero.mpr hβ.ne), mul_zero, sub_zero]
    have hdom_int : ∫ t in (-1 : ℝ)..x, M * (1 + t) ^ (-β) =
        M * (1 - β)⁻¹ * (1 + x) ^ (1 - β) := by
      let G : ℝ → ℝ := fun u ↦ M * (1 - β)⁻¹ * (1 + u) ^ (1 - β)
      have hcontG : ContinuousOn G (Set.Icc (-1) x) :=
        continuousOn_const.mul <| ((continuous_const.add continuous_id).continuousOn).rpow_const
          fun u _ ↦ Or.inr (by linarith)
      have hdG : ∀ t ∈ Set.Ioo (-1 : ℝ) x,
          HasDerivAt G (M * (1 + t) ^ (-β)) t := fun t ht ↦ by
        have ht1 : 0 < 1 + t := by linarith [ht.1]
        refine (((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl ht1.ne')).comp t
          ((hasDerivAt_id t).const_add 1)).const_mul (M * (1 - β)⁻¹)).congr_deriv ?_
        rw [mul_one, show 1 - β - 1 = -β by ring]; field_simp [h1β_pos.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le hcontG
        (fun t ht ↦ (hdG t ht).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi_dom)
      rw [hftc]; dsimp only [G]
      rw [add_neg_cancel, Real.zero_rpow h1β_pos.ne', mul_zero, sub_zero]
    dsimp only [rem]
    rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, ← hlead_int,
      ← hdom_int, ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi_p)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi_lead),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1.le).trans ?_
    rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hi_p.sub hi_lead).norm hi_dom measurableSet_Ioo fun t ht ↦ ?_
    have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht.1, (ht.2.trans hx.2).trans zero_lt_one⟩
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hnt : -t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2, hx.2], by linarith [ht.1]⟩
    have hl := hlip (-t) hnt
    rw [show (1 + -t : ℝ) = 1 - t by ring, show (1 - -t : ℝ) = 1 + t by ring,
      show (-1 - α : ℝ) = -α - 1 by ring] at hl
    rw [Real.norm_eq_abs, jacobiP_apply, mul_inv,
      ← Real.rpow_neg (sub_pos.mpr ht_oo.2).le, ← Real.rpow_neg ht1.le,
      show -(α + 1) = -α - 1 by ring, show -(β + 1) = -1 - β by ring,
      show (1 - t) ^ (-α - 1) * (1 + t) ^ (-1 - β) - 2 ^ (-α - 1) * (1 + t) ^ (-1 - β) =
        ((1 - t) ^ (-α - 1) - 2 ^ (-α - 1)) * (1 + t) ^ (-1 - β) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht1 _)]
    calc |(1 - t) ^ (-α - 1) - 2 ^ (-α - 1)| * (1 + t) ^ (-1 - β)
        ≤ (M * (1 + t)) * (1 + t) ^ (-1 - β) :=
          mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos ht1 _).le
      _ = M * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-1 - β)) := by rw [Real.rpow_one]; ring
      _ = M * (1 + t) ^ (-β) := by rw [← Real.rpow_add ht1]; congr 2; ring
  refine ⟨r, IsBigO.of_bound (M * (1 - β)⁻¹ * 2 ^ (α + 1) * |β|) ?_, fun x hx ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx1 hx0
    have hx : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx1, hx0⟩
    have hx1_pos : 0 < 1 + x := by linarith [hx.1]
    have hden_pos : 0 < -2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) := by
      have hβ_neg : β⁻¹ < 0 := inv_lt_zero.mpr hβ
      exact mul_pos (by nlinarith [Real.rpow_pos_of_pos two_pos (-α - 1)])
        (Real.rpow_pos_of_pos hx1_pos _)
    dsimp only [r]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.norm_eq_abs,
      Real.norm_of_nonneg hx1_pos.le, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    refine (hrem_bd x hx).trans_eq ?_
    have h2 : 2 ^ (α + 1) * 2 ^ (-α - 1) = (1 : ℝ) := by
      rw [← Real.rpow_add two_pos, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
    have hp : (1 + x) * (1 + x) ^ (-β) = (1 + x) ^ (1 - β) := by
      nth_rw 1 [← Real.rpow_one (1 + x)]
      rw [← Real.rpow_add hx1_pos]
      congr 1
    have hb_inv : (-β) * (-β⁻¹) = (1 : ℝ) := by rw [neg_mul_neg, mul_inv_cancel₀ hβ.ne]
    rw [abs_of_neg hβ]
    calc M * (1 - β)⁻¹ * (1 + x) ^ (1 - β)
        = M * (1 - β)⁻¹ * (2 ^ (α + 1) * 2 ^ (-α - 1)) * ((-β) * -β⁻¹) *
            ((1 + x) * (1 + x) ^ (-β)) := by
          rw [h2, hb_inv, hp]; ring
      _ = M * (1 - β)⁻¹ * 2 ^ (α + 1) * -β * (1 + x) *
            (-2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)) := by ring
  · have hx1_pos : 0 < 1 + x := by linarith [hx.1]
    have hden_ne : -2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne')
        (inv_ne_zero hβ.ne)) (Real.rpow_pos_of_pos hx1_pos _).ne'
    have hr_eq : r x = rem x / (-2 ^ (-α - 1) * β⁻¹ * (1 + x) ^ (-β)) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
    rw [hr_eq, mul_add, mul_one, mul_div_cancel₀ _ hden_ne]
    dsimp only [rem]; ring


end Papers.arxiv_2110_15913

end
