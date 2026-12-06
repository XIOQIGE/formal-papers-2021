module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.SingularSlice

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Major-Arc Oscillatory Analysis, Replacement, and Complement Tail

Major-arc 1D oscillatory approximation bounds, generic-kernel major-arc replacement estimates,
and major-arc complement tails for Constantinos Poulias, *Diophantine Inequalities of Fractional
Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, proved under standard Lean axioms (Fourier
inversion, Lemma 6.1, positivity of singular constants, and the truncation counterexample live in
`Papers/arxiv-2107.14536/SingularSliceFourier.lean`; homogeneous and inhomogeneous major-arc
asymptotics live in `Papers/arxiv-2107.14536/MajorArcSingularIntegral.lean`):

1. **1D oscillatory approximation bounds**: `norm_oscApprox_le_self`,
   `norm_fracExpSum_sub_oscApprox_le`, and `norm_oscApprox_le` via piecewise Euler--Maclaurin
   differencing and integration by parts.
2. **Generic-kernel major-arc replacement and complement tail**: `norm_fracExpSum_le_self`,
   `norm_prod_sub_prod_le`, standard `(2.6.2)` replacement
   `norm_setIntegral_majorArc_prod_sub_le`, sharp `(2.8.6)` replacement
   `norm_setIntegral_majorArc_prod_sub_sharp_le`, `integrable_prod_oscApprox_mul`, and
   major-arc complement tail `(2.6.4)` `norm_setIntegral_compl_majorArc_prod_le`.

## Main declarations

- `Papers.«arxiv-2107.14536».norm_oscApprox_le_self`,
  `Papers.«arxiv-2107.14536».norm_fracExpSum_sub_oscApprox_le`,
  `Papers.«arxiv-2107.14536».norm_oscApprox_le`.
- `Papers.«arxiv-2107.14536».norm_fracExpSum_le_self`,
  `Papers.«arxiv-2107.14536».norm_prod_sub_prod_le`,
  `Papers.«arxiv-2107.14536».norm_setIntegral_majorArc_prod_sub_le`,
  `Papers.«arxiv-2107.14536».norm_setIntegral_majorArc_prod_sub_sharp_le`,
  `Papers.«arxiv-2107.14536».integrable_prod_oscApprox_mul`,
  `Papers.«arxiv-2107.14536».norm_setIntegral_compl_majorArc_prod_le`.

## Source correspondence

- `main.tex` (`\label{eq2.6.1}`–`\label{eq2.6.4}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators FourierTransform Topology

/-! ### Part 1: 1D Oscillatory Approximation Bounds -/

/-- Trivial upper bound `‖oscApprox θ P β‖ ≤ P` for $P \ge 0$. -/
theorem norm_oscApprox_le_self (θ : ℝ) {P : ℝ} (hP : 0 ≤ P) (β : ℝ) :
    ‖oscApprox θ P β‖ ≤ P := by
  rw [oscApprox_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := P)
    (f := fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ))
    (fun γ _ ↦ (CircleMethod.norm_stdExp _).le)
  simpa [sub_zero, abs_of_nonneg hP] using h

/-- Uniform Euler--Maclaurin approximation error bound between `fracExpSum θ P β` and
`oscApprox θ P β` for $\theta > 1$, $P \ge 1$, and all $\beta \in \mathbb{R}$. -/
theorem norm_fracExpSum_sub_oscApprox_le {θ : ℝ} (hθ : 1 < θ) {P : ℝ} (hP : 1 ≤ P) (β : ℝ) :
    ‖fracExpSum θ P β - oscApprox θ P β‖ ≤ (2 + 2 * Real.pi * θ) * (1 + P ^ θ * |β|) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  set N : ℕ := ⌊P⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hP)
  have hN_le_P : (N : ℝ) ≤ P := Nat.floor_le hP0.le
  have hP_sub_N : P - (N : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one P]
  have hf_cont : ContinuousOn (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) (Set.Icc 0 P) :=
    CircleMethod.continuous_stdExp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hθ0.le))
  have hf_ii : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ P →
      IntervalIntegrable (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) volume a b :=
    fun {a b} ha0 hab hbP ↦
      (hf_cont.mono (Set.Icc_subset_Icc ha0 hbP)).intervalIntegrable_of_Icc hab
  have hosc_split : oscApprox θ P β =
      (∑ x ∈ Finset.Icc 1 N,
        ∫ γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * γ ^ θ)) +
      ∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ) := by
    rw [oscApprox_def]
    have hsum : ∑ x ∈ Finset.Icc 1 N,
          ∫ γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
        ∫ γ in (0 : ℝ)..(N : ℝ), CircleMethod.stdExp (β * γ ^ θ) := by
      have hind : ∀ k : ℕ, (k : ℝ) ≤ P →
          ∑ x ∈ Finset.Icc 1 k,
            ∫ γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
          ∫ γ in (0 : ℝ)..(k : ℝ), CircleMethod.stdExp (β * γ ^ θ) := by
        intro k hkP
        induction k with
        | zero => simp
        | succ k ih =>
          have hk1P : (k : ℝ) + 1 ≤ P := by push_cast at hkP; exact hkP
          have hkP' : (k : ℝ) ≤ P := by linarith
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih hkP']
          push_cast
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hf_ii le_rfl (Nat.cast_nonneg k) hkP')
            (hf_ii (Nat.cast_nonneg k) (by linarith) hk1P)
          simpa [add_sub_cancel_right] using h1
      exact hind N hN_le_P
    rw [hsum]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf_ii le_rfl (Nat.cast_nonneg N) hN_le_P)
      (hf_ii (Nat.cast_nonneg N) hN_le_P le_rfl)).symm
  have hdiff_eq : fracExpSum θ P β - oscApprox θ P β =
      (∑ x ∈ Finset.Icc 1 N,
        ∫ γ in ((x : ℝ) - 1)..(x : ℝ),
          (CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ))) -
      ∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ) := by
    rw [fracExpSum_def, hosc_split]
    have hconst : ∀ x ∈ Finset.Icc 1 N,
        CircleMethod.stdExp (β * (x : ℝ) ^ θ) =
          ∫ _γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * (x : ℝ) ^ θ) :=
      fun x _ ↦ by simp [intervalIntegral.integral_const]
    have hsub_sum : ∑ x ∈ Finset.Icc 1 N, CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
        ∑ x ∈ Finset.Icc 1 N, ∫ γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
        ∑ x ∈ Finset.Icc 1 N, ∫ γ in ((x : ℝ) - 1)..(x : ℝ),
          (CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hxN : x ≤ N := (Finset.mem_Icc.mp hx).2
      have hx_le : (x : ℝ) ≤ P := (Nat.cast_le (α := ℝ)).mpr hxN |>.trans hN_le_P
      have hx1_nn : 0 ≤ (x : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
        linarith
      have hsub1 : CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
            ∫ γ in ((x : ℝ) - 1)..(x : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
          ∫ γ in ((x : ℝ) - 1)..(x : ℝ),
            (CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ)) := by
        conv_lhs => rw [hconst x hx]
        exact (intervalIntegral.integral_sub intervalIntegrable_const
          (hf_ii hx1_nn (by linarith) hx_le)).symm
      exact hsub1
    rw [sub_add_eq_sub_sub, hsub_sum]
  have htail : ‖∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ)‖ ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (N : ℝ)) (b := P)
      (f := fun γ ↦ CircleMethod.stdExp (β * γ ^ θ))
      (fun γ _ ↦ (CircleMethod.norm_stdExp _).le)
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hN_le_P)] at h
    exact h.trans hP_sub_N
  have hunit : ∀ x ∈ Finset.Icc 1 N,
      ‖∫ γ in ((x : ℝ) - 1)..(x : ℝ),
        (CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ))‖ ≤
        2 * Real.pi * |β| * ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) := by
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    have hx1_nn : 0 ≤ (x : ℝ) - 1 := by linarith
    have hpt : ∀ γ ∈ Set.uIoc ((x : ℝ) - 1) (x : ℝ),
        ‖CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ)‖ ≤
          2 * Real.pi * |β| * ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) := fun γ hγ ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hγ
      refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
      rw [← mul_sub, abs_mul]
      have hpow_le : γ ^ θ ≤ (x : ℝ) ^ θ := Real.rpow_le_rpow (hx1_nn.trans hγ.1.le) hγ.2 hθ0.le
      have hpow_ge : ((x : ℝ) - 1) ^ θ ≤ γ ^ θ :=
        Real.rpow_le_rpow hx1_nn hγ.1.le hθ0.le
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      have hsub_le : (x : ℝ) ^ θ - γ ^ θ ≤ (x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ := by linarith
      calc 2 * Real.pi * (|β| * ((x : ℝ) ^ θ - γ ^ θ))
          = (2 * Real.pi * |β|) * ((x : ℝ) ^ θ - γ ^ θ) := by ring
        _ ≤ (2 * Real.pi * |β|) * ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 2 * Real.pi * |β| * ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) := by ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa [abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - ((x : ℝ) - 1))] using h
  have hsum_le : ‖∑ x ∈ Finset.Icc 1 N,
      ∫ γ in ((x : ℝ) - 1)..(x : ℝ),
        (CircleMethod.stdExp (β * (x : ℝ) ^ θ) - CircleMethod.stdExp (β * γ ^ θ))‖ ≤
      2 * Real.pi * |β| * P ^ θ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hunit).trans ?_
    rw [← Finset.mul_sum]
    have htelesc : ∑ x ∈ Finset.Icc 1 N, ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) = (N : ℝ) ^ θ := by
      have htel : ∀ k : ℕ, ∑ x ∈ Finset.Icc 1 k, ((x : ℝ) ^ θ - ((x : ℝ) - 1) ^ θ) =
          (k : ℝ) ^ θ := fun k ↦ by
        induction k with
        | zero => simp [Real.zero_rpow hθ0.ne']
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
          push_cast; ring_nf
      exact htel N
    rw [htelesc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_P hθ0.le)
      (by positivity)
  rw [hdiff_eq]
  have htri := (norm_sub_le _ _).trans (add_le_add hsum_le htail)
  have hpi : 2 * Real.pi * |β| * P ^ θ ≤ 2 * Real.pi * θ * (P ^ θ * |β|) := by
    calc 2 * Real.pi * |β| * P ^ θ = (2 * Real.pi * (P ^ θ * |β|)) * 1 := by ring
      _ ≤ (2 * Real.pi * (P ^ θ * |β|)) * θ :=
          mul_le_mul_of_nonneg_left hθ.le (by positivity)
      _ = 2 * Real.pi * θ * (P ^ θ * |β|) := by ring
  have h1 : (1 : ℝ) ≤ 2 + 2 * Real.pi * θ := by nlinarith [Real.pi_pos]
  nlinarith [Real.rpow_nonneg hP0.le θ, abs_nonneg β, Real.pi_pos]

private lemma oscApprox_tail_bound {θ : ℝ} (hθ : 1 < θ) {a P β : ℝ}
    (ha : 0 < a) (haP : a ≤ P) (hβ : β ≠ 0) :
    ‖∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ)‖ ≤
      (3 / 2) * (Real.pi * θ)⁻¹ * (|β|⁻¹ * a ^ (1 - θ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  set c : ℝ := 2 * Real.pi * β * θ
  have hc : c ≠ 0 := by
    dsimp [c]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ) hθ0.ne'
  let u : ℝ → ℂ := fun γ ↦ (((c * γ ^ (θ - 1))⁻¹ : ℝ) : ℂ)
  let v : ℝ → ℂ := fun γ ↦ CircleMethod.stdExp (β * γ ^ θ)
  let u' : ℝ → ℂ := fun γ ↦ ((-(θ - 1) * (c * γ ^ θ)⁻¹ : ℝ) : ℂ)
  let v' : ℝ → ℂ :=
    fun γ ↦ (2 * Real.pi * Complex.I * ((β * θ * γ ^ (θ - 1) : ℝ) : ℂ)) * v γ
  have hu : ∀ γ ∈ Set.uIcc a P, HasDerivAt u (u' γ) γ := fun γ hγ ↦ by
    rw [Set.uIcc_of_le haP] at hγ
    have hγ_pos : 0 < γ := ha.trans_le hγ.1
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - θ)) ((1 - θ) * γ ^ (1 - θ - 1)) γ :=
      Real.hasDerivAt_rpow_const (Or.inl hγ_pos.ne')
    have hreal : HasDerivAt (fun t : ℝ ↦ (c * t ^ (θ - 1))⁻¹)
        (-(θ - 1) * (c * γ ^ θ)⁻¹) γ := by
      have heq : Set.EqOn (fun t : ℝ ↦ (c * t ^ (θ - 1))⁻¹) (fun t : ℝ ↦ c⁻¹ * t ^ (1 - θ))
          (Set.Ioi 0) := fun t ht ↦ by
        dsimp only
        rw [mul_inv, ← Real.rpow_neg (Set.mem_Ioi.mp ht).le, neg_sub]
      have hderiv := (hpow.const_mul c⁻¹).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hγ_pos, heq⟩)
      refine hderiv.congr_deriv ?_
      rw [show 1 - θ - 1 = -θ by ring, Real.rpow_neg hγ_pos.le, mul_inv]; ring
    exact hreal.ofReal_comp
  have hv : ∀ γ ∈ Set.uIcc a P, HasDerivAt v (v' γ) γ := fun γ hγ ↦ by
    rw [Set.uIcc_of_le haP] at hγ
    have hγ_pos : 0 < γ := ha.trans_le hγ.1
    have hpow : HasDerivAt (fun t : ℝ ↦ β * t ^ θ) (β * (θ * γ ^ (θ - 1))) γ :=
      (Real.hasDerivAt_rpow_const (Or.inl hγ_pos.ne')).const_mul β
    have hcexp : HasDerivAt
        (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I) * ((β * t ^ θ : ℝ) : ℂ)))
        (Complex.exp ((2 * Real.pi * Complex.I) * ((β * γ ^ θ : ℝ) : ℂ)) *
          ((2 * Real.pi * Complex.I) * ((β * (θ * γ ^ (θ - 1)) : ℝ) : ℂ))) γ :=
      ((hpow.ofReal_comp).const_mul (2 * Real.pi * Complex.I)).cexp
    have hveq : v = fun t : ℝ ↦
        Complex.exp ((2 * Real.pi * Complex.I) * ((β * t ^ θ : ℝ) : ℂ)) := by
      ext t; simp only [v, CircleMethod.stdExp_def]
    rw [hveq]
    refine hcexp.congr_deriv ?_
    dsimp [v', v]; rw [CircleMethod.stdExp_def]; push_cast; ring
  have hu'_cont : ContinuousOn u' (Set.Icc a P) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀
      (continuousOn_const.mul
        (continuousOn_id.rpow_const fun γ hγ ↦ Or.inl (ha.trans_le hγ.1).ne'))
      fun γ hγ ↦ mul_ne_zero hc (Real.rpow_pos_of_pos (ha.trans_le hγ.1) θ).ne')
  have hv'_cont : ContinuousOn v' (Set.Icc a P) := by
    refine (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun γ (hγ : γ ∈ Set.Icc a P) ↦
        Or.inl (ha.trans_le hγ.1).ne')))).mul ?_
    exact CircleMethod.continuous_stdExp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun γ (hγ : γ ∈ Set.Icc a P) ↦
        Or.inl (ha.trans_le hγ.1).ne'))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable_of_Icc haP)
    (hv'_cont.intervalIntegrable_of_Icc haP)
  have heq_integrand : ∀ γ ∈ Set.uIcc a P, u γ * v' γ =
      Complex.I * CircleMethod.stdExp (β * γ ^ θ) := fun γ hγ ↦ by
    rw [Set.uIcc_of_le haP] at hγ
    have hγ_pos : 0 < γ := ha.trans_le hγ.1
    have hpow_ne : γ ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
    dsimp [u, v', v, c]; push_cast
    field_simp [Real.pi_ne_zero, hβ, hθ0.ne', hpow_ne]
  have hint_eq : ∫ γ in a..P, u γ * v' γ =
      Complex.I * ∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ) := by
    rw [intervalIntegral.integral_congr heq_integrand, intervalIntegral.integral_const_mul]
  rw [hint_eq] at hibp
  have hnorm_lhs : ‖∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ)‖ =
      ‖Complex.I * ∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [hnorm_lhs, hibp]
  have hu_bound : ∀ γ : ℝ, a ≤ γ → ‖u γ‖ ≤ |c|⁻¹ * a ^ (1 - θ) := fun γ hγ ↦ by
    have hγ_pos : 0 < γ := ha.trans_le hγ
    dsimp [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hγ_pos _), mul_inv, mul_comm (|c|⁻¹),
      ← Real.rpow_neg hγ_pos.le, neg_sub, mul_comm (γ ^ (1 - θ))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hγ (by linarith)) (inv_nonneg.mpr (abs_nonneg c))
  have hbd_top : ‖u P * v P - u a * v a‖ ≤ 2 * (|c|⁻¹ * a ^ (1 - θ)) := by
    calc ‖u P * v P - u a * v a‖
        ≤ ‖u P * v P‖ + ‖u a * v a‖ := norm_sub_le _ _
      _ = ‖u P‖ + ‖u a‖ := by simp [v, CircleMethod.norm_stdExp]
      _ ≤ |c|⁻¹ * a ^ (1 - θ) + |c|⁻¹ * a ^ (1 - θ) :=
          add_le_add (hu_bound P haP) (hu_bound a le_rfl)
      _ = 2 * (|c|⁻¹ * a ^ (1 - θ)) := by ring
  have hbd_int : ‖∫ γ in a..P, u' γ * v γ‖ ≤ |c|⁻¹ * a ^ (1 - θ) := by
    have hnorm_u'v : ∀ γ ∈ Set.uIcc a P, ‖u' γ * v γ‖ = (|c|⁻¹ * (θ - 1)) * γ ^ (-θ) := by
      intro γ hγ
      rw [Set.uIcc_of_le haP] at hγ
      have hγ_pos : 0 < γ := ha.trans_le hγ.1
      dsimp [u', v]
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_of_pos (by linarith : 0 < θ - 1), abs_inv, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hγ_pos θ), mul_inv, ← Real.rpow_neg hγ_pos.le]
      ring
    have hle_int : ‖∫ γ in a..P, u' γ * v γ‖ ≤ ∫ γ in a..P, (|c|⁻¹ * (θ - 1)) * γ ^ (-θ) :=
      (intervalIntegral.norm_integral_le_integral_norm haP).trans
        (le_of_eq (intervalIntegral.integral_congr hnorm_u'v))
    rw [intervalIntegral.integral_const_mul] at hle_int
    have hprim_pow : ∀ γ ∈ Set.uIcc a P,
        HasDerivAt (fun t : ℝ ↦ -(t ^ (1 - θ)) / (θ - 1)) (γ ^ (-θ)) γ := fun γ hγ ↦ by
      rw [Set.uIcc_of_le haP] at hγ
      have hγ_pos : 0 < γ := ha.trans_le hγ.1
      have hd := (Real.hasDerivAt_rpow_const (Or.inl hγ_pos.ne') (p := 1 - θ)).neg.div_const (θ - 1)
      refine hd.congr_deriv ?_
      rw [show 1 - θ - 1 = -θ by ring]
      field_simp [(by linarith : θ - 1 ≠ 0)]; ring
    have hpow_eval : ∫ γ in a..P, γ ^ (-θ) = (a ^ (1 - θ) - P ^ (1 - θ)) / (θ - 1) := by
      have hc0 : ContinuousOn (fun γ : ℝ ↦ γ ^ (-θ)) (Set.Icc a P) :=
        continuousOn_id.rpow_const fun γ hγ ↦ Or.inl (ha.trans_le hγ.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_pow
        (hc0.intervalIntegrable_of_Icc haP)]
      ring
    rw [hpow_eval] at hle_int
    refine hle_int.trans ?_
    have hP_nn : 0 ≤ P ^ (1 - θ) := Real.rpow_nonneg (ha.trans_le haP).le _
    calc (|c|⁻¹ * (θ - 1)) * ((a ^ (1 - θ) - P ^ (1 - θ)) / (θ - 1))
        = |c|⁻¹ * (a ^ (1 - θ) - P ^ (1 - θ)) := by field_simp [(by linarith : θ - 1 ≠ 0)]
      _ ≤ |c|⁻¹ * a ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (abs_nonneg c))
  have htri : ‖u P * v P - u a * v a - ∫ γ in a..P, u' γ * v γ‖ ≤ 3 * (|c|⁻¹ * a ^ (1 - θ)) := by
    calc ‖u P * v P - u a * v a - ∫ γ in a..P, u' γ * v γ‖
        ≤ ‖u P * v P - u a * v a‖ + ‖∫ γ in a..P, u' γ * v γ‖ := norm_sub_le _ _
      _ ≤ 2 * (|c|⁻¹ * a ^ (1 - θ)) + |c|⁻¹ * a ^ (1 - θ) := add_le_add hbd_top hbd_int
      _ = 3 * (|c|⁻¹ * a ^ (1 - θ)) := by ring
  have hc_abs : |c| = 2 * Real.pi * θ * |β| := by
    dsimp [c]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos hθ0]; ring
  refine htri.trans_eq ?_
  rw [hc_abs]; field_simp [Real.pi_ne_zero, hθ0.ne', abs_ne_zero.mpr hβ]

/-- Decay estimate for the oscillatory integral approximation `oscApprox θ P β`: for $\theta > 1$,
there exists $C > 0$ depending only on $\theta$ such that for all $P \ge 0$ and $\beta \ne 0$,
`‖oscApprox θ P β‖ ≤ C * min P (|β| ^ (-(1 / θ)))` and
`‖oscApprox θ P β‖ ≤ 2 * C * P / (1 + P ^ θ * |β|) ^ (1 / θ)`. -/
theorem norm_oscApprox_le {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P β : ℝ}, 0 ≤ P → β ≠ 0 →
      ‖oscApprox θ P β‖ ≤ C * min P (|β| ^ (-(1 / θ))) ∧
        ‖oscApprox θ P β‖ ≤ 2 * C * P / (1 + P ^ θ * |β|) ^ (1 / θ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  set C : ℝ := 1 + 3 / 2 * (Real.pi * θ)⁻¹
  have hC : 0 < C := by positivity
  have hC_ge : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, fun {P β} hP hβ ↦ ?_⟩
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hbd1 : ‖oscApprox θ P β‖ ≤ C * min P (|β| ^ (-(1 / θ))) := by
    set a : ℝ := |β| ^ (-(1 / θ))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hβ_pos _
    rcases le_or_gt P a with hPa | haP
    · rw [min_eq_left hPa]
      exact (norm_oscApprox_le_self θ hP β).trans (le_mul_of_one_le_left hP hC_ge)
    · rw [min_eq_right haP.le]
      have hf_cont : ContinuousOn (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) (Set.Icc 0 P) :=
        CircleMethod.continuous_stdExp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hθ0.le))
      have hi1 : IntervalIntegrable (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) volume 0 a :=
        (hf_cont.mono (Set.Icc_subset_Icc le_rfl haP.le)).intervalIntegrable_of_Icc ha_pos.le
      have hi2 : IntervalIntegrable (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) volume a P :=
        (hf_cont.mono (Set.Icc_subset_Icc ha_pos.le le_rfl)).intervalIntegrable_of_Icc haP.le
      have hsplit : oscApprox θ P β =
          (∫ γ in (0 : ℝ)..a, CircleMethod.stdExp (β * γ ^ θ)) +
          ∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ) := by
        rw [oscApprox_def, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hhead : ‖∫ γ in (0 : ℝ)..a, CircleMethod.stdExp (β * γ ^ θ)‖ ≤ a := by
        simpa [oscApprox_def] using norm_oscApprox_le_self θ ha_pos.le β
      have htail := oscApprox_tail_bound hθ ha_pos haP.le hβ
      have ha_pow : |β|⁻¹ * a ^ (1 - θ) = a := by
        dsimp [a]
        rw [← Real.rpow_neg_one |β|, ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; field_simp [hθ0.ne']; ring
      rw [ha_pow] at htail
      calc ‖oscApprox θ P β‖
          ≤ ‖∫ γ in (0 : ℝ)..a, CircleMethod.stdExp (β * γ ^ θ)‖ +
              ‖∫ γ in a..P, CircleMethod.stdExp (β * γ ^ θ)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ a + 3 / 2 * (Real.pi * θ)⁻¹ * a := add_le_add hhead htail
        _ = C * a := by dsimp [C]; ring
  refine ⟨hbd1, ?_⟩
  rcases eq_or_lt_of_le hP with rfl | hP0
  · simp [oscApprox_def]
  · have hsum_le : 1 + P ^ θ * |β| ≤ (2 * max 1 (P ^ θ * |β|)) := by
      have := le_max_left 1 (P ^ θ * |β|)
      have := le_max_right 1 (P ^ θ * |β|)
      linarith
    have hpow_le : (1 + P ^ θ * |β|) ^ (1 / θ) ≤ (2 * max 1 (P ^ θ * |β|)) ^ (1 / θ) :=
      Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
    have h2_le : (2 : ℝ) ^ (1 / θ) ≤ 2 := by
      have : (1 / θ : ℝ) ≤ 1 := (div_le_one hθ0).mpr hθ.le
      calc (2 : ℝ) ^ (1 / θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two this
        _ = 2 := Real.rpow_one 2
    have hmin_le : min P (|β| ^ (-(1 / θ))) ≤ 2 * P / (1 + P ^ θ * |β|) ^ (1 / θ) := by
      have hfac : (1 + P ^ θ * |β|) ^ (1 / θ) ≤ 2 * (max 1 (P ^ θ * |β|)) ^ (1 / θ) := by
        calc (1 + P ^ θ * |β|) ^ (1 / θ) ≤ (2 * max 1 (P ^ θ * |β|)) ^ (1 / θ) := hpow_le
          _ = (2 : ℝ) ^ (1 / θ) * (max 1 (P ^ θ * |β|)) ^ (1 / θ) :=
              Real.mul_rpow zero_le_two (by positivity)
          _ ≤ 2 * (max 1 (P ^ θ * |β|)) ^ (1 / θ) :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      rcases le_max_iff.mp (le_rfl : max 1 (P ^ θ * |β|) ≤ max 1 (P ^ θ * |β|)) with h1 | h2
      · have hmax1 : max 1 (P ^ θ * |β|) = 1 :=
          le_antisymm h1 (le_max_left _ _)
        calc min P (|β| ^ (-(1 / θ))) * (1 + P ^ θ * |β|) ^ (1 / θ)
            ≤ P * (2 * (max 1 (P ^ θ * |β|)) ^ (1 / θ)) :=
              mul_le_mul (min_le_left _ _) hfac (by positivity) hP
          _ = 2 * P := by rw [hmax1, Real.one_rpow]; ring
      · have hle_r : (P ^ θ * |β|) ^ (1 / θ) ≤ (max 1 (P ^ θ * |β|)) ^ (1 / θ) :=
          Real.rpow_le_rpow (by positivity) (le_max_right 1 _) (by positivity)
        have hpeq : (P ^ θ * |β|) ^ (1 / θ) = P * |β| ^ (1 / θ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hP0.le,
            mul_one_div_cancel hθ0.ne', Real.rpow_one]
        have hmax_le : (max 1 (P ^ θ * |β|)) ^ (1 / θ) ≤ P * |β| ^ (1 / θ) := by
          have : max 1 (P ^ θ * |β|) ≤ P ^ θ * |β| := h2
          rw [← hpeq]
          exact Real.rpow_le_rpow (by positivity) this (by positivity)
        calc min P (|β| ^ (-(1 / θ))) * (1 + P ^ θ * |β|) ^ (1 / θ)
            ≤ |β| ^ (-(1 / θ)) * (2 * (max 1 (P ^ θ * |β|)) ^ (1 / θ)) :=
              mul_le_mul (min_le_right _ _) hfac (by positivity) (by positivity)
          _ ≤ |β| ^ (-(1 / θ)) * (2 * (P * |β| ^ (1 / θ))) := by gcongr
          _ = 2 * P * (|β| ^ (-(1 / θ)) * |β| ^ (1 / θ)) := by ring
          _ = 2 * P := by
              rw [← Real.rpow_add hβ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc ‖oscApprox θ P β‖
        ≤ C * min P (|β| ^ (-(1 / θ))) := hbd1
      _ ≤ C * (2 * P / (1 + P ^ θ * |β|) ^ (1 / θ)) := mul_le_mul_of_nonneg_left hmin_le hC.le
      _ = 2 * C * P / (1 + P ^ θ * |β|) ^ (1 / θ) := by ring

/-! ### Part 2: Generic-Kernel Major-Arc Replacement and Complement Tail -/

private lemma prod_le_prod_nonneg {ι : Type*} (A : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (hfg : ∀ i ∈ A, f i ≤ g i) : ∏ i ∈ A, f i ≤ ∏ i ∈ A, g i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih hS fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) (Finset.prod_nonneg hS)
      ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))

/-- Trivial upper bound `‖fracExpSum θ P α‖ ≤ P` for $P \ge 0$. -/
theorem norm_fracExpSum_le_self (θ : ℝ) {P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ‖fracExpSum θ P α‖ ≤ P := by
  rw [fracExpSum_def]
  exact (norm_sum_le _ _).trans (by simpa [CircleMethod.norm_stdExp] using Nat.floor_le hP)

/-- Telescoping product-difference bound over a finite index set `A`. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (A : Finset ι) (f g : ι → ℂ)
    {M : ι → ℝ} (hf : ∀ i ∈ A, ‖f i‖ ≤ M i) (hg : ∀ i ∈ A, ‖g i‖ ≤ M i) :
    ‖∏ i ∈ A, f i - ∏ i ∈ A, g i‖ ≤ ∑ i ∈ A, ‖f i - g i‖ * ∏ j ∈ A.erase i, M j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfa := hf a (Finset.mem_insert_self a S); have hga := hg a (Finset.mem_insert_self a S)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hpf : ‖∏ i ∈ S, f i‖ ≤ ∏ i ∈ S, M i := by
      rw [norm_prod]; exact prod_le_prod_nonneg S (fun _ _ ↦ norm_nonneg _)
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show ∏ i ∈ insert a S, f i - ∏ i ∈ insert a S, g i =
        (f a - g a) * ∏ i ∈ S, f i + g a * (∏ i ∈ S, f i - ∏ i ∈ S, g i) by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
      (mul_le_mul hga ih' (norm_nonneg _) ((norm_nonneg _).trans hfa))).trans_eq ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

/-- Continuity of `α ↦ oscApprox θ P α` for $P \ge 0$. -/
@[fun_prop]
theorem continuous_oscApprox (θ : ℝ) {P : ℝ} (hP : 0 ≤ P) : Continuous (oscApprox θ P) := by
  simp_rw [funext (oscApprox_def θ P), intervalIntegral.integral_of_le hP]
  exact MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun α ↦ (CircleMethod.continuous_stdExp.measurable.comp
      (measurable_const.mul (measurable_id.pow_const θ))).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    (Filter.Eventually.of_forall fun _ ↦
      CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const))

/-- Continuity of `α ↦ fracExpSum θ P α`. -/
@[fun_prop]
theorem continuous_fracExpSum (θ P : ℝ) : Continuous (fracExpSum θ P) := by
  simp_rw [funext (fracExpSum_def θ P)]; fun_prop

private lemma integrableOn_majorArc_prod_mul {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) {P : ℝ}
    (hP : 0 ≤ P) {K : ℝ → ℂ} {C_K : ℝ} (hK_meas : AEStronglyMeasurable K)
    (hKC : ∀ α, ‖K α‖ ≤ C_K) :
    IntegrableOn (fun α : ℝ ↦ (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α) (majorArc θ P) ∧
      IntegrableOn (fun α : ℝ ↦ (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α)
        (majorArc θ P) := by
  have hCK : 0 ≤ C_K := (norm_nonneg (K 0)).trans (hKC 0)
  have hm : MeasurableSet (majorArc θ P) := by
    rw [majorArc_def]; exact (isOpen_lt continuous_abs continuous_const).measurableSet
  have hfin : volume (majorArc θ P) < ⊤ := by
    rw [show majorArc θ P = Set.Ioo (-(P ^ (-θ + arcDelta0 θ))) (P ^ (-θ + arcDelta0 θ)) by
      ext α; simp [majorArc_def, abs_lt], Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hmk : ∀ (g : ℝ → ℂ), Continuous g → (∀ β, ‖g β‖ ≤ P) →
      IntegrableOn (fun α : ℝ ↦ (∏ i : Fin s, g (lam i * α)) * K α) (majorArc θ P) :=
    fun g hg hgb ↦ by
      have : ∀ i : Fin s, Continuous (fun α : ℝ ↦ g (lam i * α)) := fun i ↦ hg.comp (by fun_prop)
      refine (integrableOn_const (C := P ^ s * C_K) hfin.ne).mono'
        ((by fun_prop : Continuous fun α ↦ ∏ i : Fin s, g (lam i * α)).aestronglyMeasurable.mul
          hK_meas).restrict ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall fun α _ ↦ ?_))
      rw [norm_mul, norm_prod]
      exact mul_le_mul ((prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ hgb _).trans_eq (by simp)) (hKC α) (norm_nonneg _) (by positivity)
  exact ⟨hmk _ (continuous_fracExpSum θ P) (norm_fracExpSum_le_self θ hP),
    hmk _ (continuous_oscApprox θ hP) (norm_oscApprox_le_self θ hP)⟩

private lemma norm_setIntegral_ball_prod_sub_le {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 1 < θ)
    (lam : Fin s → ℝ) {P R : ℝ} (hP : 1 ≤ P) (hR : 0 ≤ R) {K : ℝ → ℂ} {C_K : ℝ}
    (hKC : ∀ α, ‖K α‖ ≤ C_K) :
    ‖∫ α in {α : ℝ | |α| < R}, ((∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α -
        (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α)‖ ≤
      2 * (2 + 2 * Real.pi * θ) * (∑ i : Fin s, (1 + |lam i|)) * C_K *
        P ^ ((s : ℝ) - 1) * max 1 (P ^ θ * R) * R := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP; have hCK : 0 ≤ C_K := (norm_nonneg (K 0)).trans (hKC 0)
  set L : ℝ := ∑ i : Fin s, (1 + |lam i|); set M : ℝ := max 1 (P ^ θ * R)
  have hS_eq : {α : ℝ | |α| < R} = Set.Ioo (-R) R := by ext α; simp [abs_lt]
  have hS_fin : volume {α : ℝ | |α| < R} < ⊤ := by
    rw [hS_eq, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hpt : ∀ α ∈ {α : ℝ | |α| < R},
      ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α -
        (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤
        (2 + 2 * Real.pi * θ) * L * C_K * P ^ ((s : ℝ) - 1) * M := fun α hα ↦ by
    rw [mem_ofPred_eq] at hα; rw [← sub_mul, norm_mul]
    have hprod : ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) -
        (∏ i : Fin s, oscApprox θ P (lam i * α))‖ ≤
        (2 + 2 * Real.pi * θ) * L * P ^ ((s : ℝ) - 1) * M := by
      refine (norm_prod_sub_prod_le Finset.univ _ _ (M := fun _ ↦ P)
        (fun i _ ↦ norm_fracExpSum_le_self θ hP0 _)
        (fun i _ ↦ norm_oscApprox_le_self θ hP0 _)).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]))
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, ← Real.rpow_natCast, Nat.cast_sub hs, Nat.cast_one]
      have hα_le : P ^ θ * |α| ≤ M :=
        (mul_le_mul_of_nonneg_left hα.le (by positivity)).trans (le_max_right _ _)
      have hlin : 1 + P ^ θ * |lam i * α| ≤ (1 + |lam i|) * M := by
        have hli := abs_nonneg (lam i); rw [abs_mul, mul_left_comm]
        nlinarith [le_max_left (1 : ℝ) (P ^ θ * R), mul_le_mul_of_nonneg_left hα_le hli]
      exact (mul_le_mul_of_nonneg_right ((norm_fracExpSum_sub_oscApprox_le hθ hP _).trans
        (mul_le_mul_of_nonneg_left hlin (by positivity))) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hprod (hKC α) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_setIntegral_le_of_norm_le_const hS_fin hpt).trans_eq ?_
  rw [show volume.real {α : ℝ | |α| < R} = 2 * R by
    rw [hS_eq, Real.volume_real_Ioo, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]]; ring

/-- Generic-kernel major-arc replacement bound `(2.6.2)`: for $s \ge 1$ and $\theta > 1$,
replacing $\prod_{i=1}^s f(\lambda_i \alpha; P)$ by $\prod_{i=1}^s \upsilon(\lambda_i \alpha; P)$
against any bounded measurable kernel $K$ over $\mathfrak{M}$ incurs error
$O_{s,\theta,\boldsymbol{\lambda}}(C_K P^{s - \theta - 1 + 2\delta_0})$. -/
theorem norm_setIntegral_majorArc_prod_sub_le {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 1 < θ)
    (lam : Fin s → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ {K : ℝ → ℂ} {C_K : ℝ},
      AEStronglyMeasurable K → (∀ α, ‖K α‖ ≤ C_K) →
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α) -
        (∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α)‖ ≤
        C * C_K * P ^ ((s : ℝ) - θ - 1 + 2 * arcDelta0 θ) := by
  set L : ℝ := ∑ i : Fin s, (1 + |lam i|); set C : ℝ := max 1 (2 * (2 + 2 * Real.pi * θ) * L)
  refine ⟨C, lt_max_of_lt_left one_pos, fun {P} hP {K C_K} hK_meas hKC ↦ ?_⟩
  have hPpos := zero_lt_one.trans_le hP; have hCK := (norm_nonneg (K 0)).trans (hKC 0)
  obtain ⟨hif, hiv⟩ := integrableOn_majorArc_prod_mul θ lam hPpos.le hK_meas hKC
  rw [← integral_sub hif hiv, majorArc_def]
  have hbd := norm_setIntegral_ball_prod_sub_le hs hθ lam hP (R := P ^ (-θ + arcDelta0 θ))
    (by positivity) hKC
  rw [show max 1 (P ^ θ * P ^ (-θ + arcDelta0 θ)) = P ^ arcDelta0 θ by
    rw [← Real.rpow_add hPpos, show θ + (-θ + arcDelta0 θ) = arcDelta0 θ by ring,
      max_eq_right (Real.one_le_rpow hP (arcDelta0_pos θ).le)]] at hbd
  refine hbd.trans ?_
  rw [mul_assoc _ (P ^ ((s : ℝ) - 1)), mul_assoc _ _ (P ^ (-θ + arcDelta0 θ)),
    ← Real.rpow_add hPpos, ← Real.rpow_add hPpos, show ((s : ℝ) - 1 + arcDelta0 θ) +
      (-θ + arcDelta0 θ) = (s : ℝ) - θ - 1 + 2 * arcDelta0 θ by ring]
  gcongr; exact le_max_right _ _

private lemma setIntegral_abs_mem {T : Set ℝ} (hT : MeasurableSet T) (hT_pos : ∀ x ∈ T, 0 < x)
    {f : ℝ → ℝ} (hf : IntegrableOn f T) :
    IntegrableOn (fun α : ℝ ↦ f |α|) {α : ℝ | |α| ∈ T} ∧
      ∫ α in {α : ℝ | |α| ∈ T}, f |α| = 2 * ∫ α in T, f α := by
  have hm : MeasurableSet {α : ℝ | |α| ∈ T} := hT.preimage continuous_abs.measurable
  have h1 : Integrable (T.indicator f) := (integrable_indicator_iff hT).mpr hf
  have heq : ({α : ℝ | |α| ∈ T} : Set ℝ).indicator (fun α ↦ f |α|) =
      fun α : ℝ ↦ T.indicator f α + T.indicator f (-α) := by
    ext α; rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · by_cases hm2 : -α ∈ T <;>
        simp [show α ∉ T from fun h ↦ not_lt_of_ge hlt.le (hT_pos α h), hm2, abs_of_neg hlt]
    · simp [show (0 : ℝ) ∉ T from fun h ↦ lt_irrefl 0 (hT_pos 0 h)]
    · by_cases hm1 : α ∈ T <;> simp [hm1, show -α ∉ T from fun h ↦
        not_lt_of_ge (by linarith : -α < 0).le (hT_pos (-α) h), abs_of_pos hgt]
  refine ⟨(integrable_indicator_iff hm).mp (heq ▸ h1.add h1.comp_neg), ?_⟩
  rw [← integral_indicator hm, heq, integral_add h1 h1.comp_neg, integral_neg_eq_self,
    integral_indicator hT, two_mul]

private lemma setIntegral_abs_rpow_of_le_abs {A r : ℝ} (hA : 0 < A) (hr : r < -1) :
    IntegrableOn (fun α : ℝ ↦ |α| ^ r) {α : ℝ | A ≤ |α|} ∧
      ∫ α in {α : ℝ | A ≤ |α|}, |α| ^ r = 2 * A ^ (r + 1) / (-r - 1) := by
  have h := setIntegral_abs_mem measurableSet_Ioi (fun _ hx ↦ hA.trans (mem_Ioi.mp hx))
    (integrableOn_Ioi_rpow_of_lt hr hA)
  have hcongr : ({α : ℝ | |α| ∈ Set.Ioi A} : Set ℝ) =ᵐ[volume] {α : ℝ | A ≤ |α|} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({A, -A} : Set ℝ)).measure_zero volume)]
      with α hα
    exact ⟨le_of_lt, fun hlt ↦ lt_of_le_of_ne hlt fun heq ↦ hα (by
      rcases (abs_eq hA.le).mp heq.symm with rfl | rfl <;> simp)⟩
  refine ⟨h.1.congr_set_ae hcongr.symm, ?_⟩
  rw [← setIntegral_congr_set hcongr, h.2, integral_Ioi_rpow_of_lt hr hA]
  field_simp [(by linarith : r + 1 ≠ 0), (by linarith : -r - 1 ≠ 0)]; ring

private lemma norm_prod_oscApprox_le_rpow {s : ℕ} {θ C₀ P : ℝ} {lam : Fin s → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (hC₀ : 0 ≤ C₀)
    (hosc : ∀ {β : ℝ}, β ≠ 0 → ‖oscApprox θ P β‖ ≤ C₀ * min P (|β| ^ (-(1 / θ))))
    {α : ℝ} (hα : α ≠ 0) :
    ‖∏ i : Fin s, oscApprox θ P (lam i * α)‖ ≤
      (∏ i : Fin s, C₀ * |lam i| ^ (-(1 / θ))) * |α| ^ (-((s : ℝ) / θ)) := by
  rw [norm_prod]
  refine (prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
    (g := fun i ↦ C₀ * |lam i| ^ (-(1 / θ)) * |α| ^ (-(1 / θ))) fun i _ ↦ ?_).trans_eq ?_
  · refine (hosc (mul_ne_zero (hlam i) hα)).trans ?_
    rw [mul_assoc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg α)]; congr 2; ring

/-- Integrability of `∏ i : Fin s, oscApprox θ P (lam i * α)` on $\mathbb{R}$ for $\theta > 1$,
$s > \theta$, $\lambda_i \ne 0$, and $P \ge 0$. -/
theorem integrable_prod_oscApprox {s : ℕ} {θ : ℝ} (hθ : 1 < θ) (hs : θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    Integrable (fun α : ℝ ↦ ∏ i : Fin s, oscApprox θ P (lam i * α)) := by
  have hr : -((s : ℝ) / θ) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div (zero_lt_one.trans hθ)]; exact hs
  obtain ⟨C₀, hC₀, hosc⟩ := norm_oscApprox_le hθ
  set M : ℝ := ∏ i : Fin s, C₀ * |lam i| ^ (-(1 / θ))
  have hM_nn : 0 ≤ M := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hdom1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ P ^ s)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  have hdom2 : Integrable (({α : ℝ | (1 : ℝ) ≤ |α|} : Set ℝ).indicator
      (fun α ↦ M * |α| ^ (-((s : ℝ) / θ)))) :=
    (integrable_indicator_iff (isClosed_le continuous_const continuous_abs).measurableSet).mpr
      ((setIntegral_abs_rpow_of_le_abs one_pos hr).1.const_mul M)
  refine (hdom1.add hdom2).mono' (continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_oscApprox θ hP).comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α ↦ ?_)
  rcases le_or_gt 1 |α| with hα | hα
  · have hbd := norm_prod_oscApprox_le_rpow hlam hC₀.le (fun {β} hβ ↦ (hosc hP hβ).1)
      (abs_pos.mp (lt_of_lt_of_le zero_lt_one hα))
    refine hbd.trans ?_; rw [Pi.add_apply, indicator_of_mem (show α ∈ {α : ℝ | 1 ≤ |α|} from hα)]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ by positivity) _)
  · have hbd : ‖∏ i : Fin s, oscApprox θ P (lam i * α)‖ ≤ P ^ s := by
      rw [norm_prod]; exact (prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ norm_oscApprox_le_self θ hP _).trans_eq (by simp)
    refine hbd.trans ?_; rw [Pi.add_apply, indicator_of_mem (abs_le.mp hα.le)]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) _)

/-- Integrability of `(∏ i : Fin s, oscApprox θ P (lam i * α)) * K α` on $\mathbb{R}$ for
$\theta > 1$, $s > \theta$, $\lambda_i \ne 0$, $P \ge 0$, and bounded measurable $K$. -/
theorem integrable_prod_oscApprox_mul {s : ℕ} {θ : ℝ} (hθ : 1 < θ) (hs : θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {P : ℝ} (hP : 0 ≤ P) {K : ℝ → ℂ} {C_K : ℝ}
    (hK_meas : AEStronglyMeasurable K) (hK : ∀ α, ‖K α‖ ≤ C_K) :
    Integrable (fun α : ℝ ↦ (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) :=
  ((integrable_prod_oscApprox hθ hs hlam hP).bdd_mul hK_meas
    (Filter.Eventually.of_forall hK)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Major-arc complement tail `(2.6.4)`: for $\theta > 1$, $s > \theta$, $\lambda_i \ne 0$, and
any bounded measurable kernel $K$, the integral of
$(\prod_{i=1}^s \upsilon(\lambda_i \alpha; P)) K(\alpha)$ over $\mathbb{R} \setminus \mathfrak{M}$
is $O_{s,\theta,\boldsymbol{\lambda}}(C_K P^{s - \theta - \delta_0 (s / \theta - 1)})$. -/
theorem norm_setIntegral_compl_majorArc_prod_le {s : ℕ} {θ : ℝ} (hθ : 1 < θ)
    (hs : θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ {K : ℝ → ℂ} {C_K : ℝ},
      AEStronglyMeasurable K → (∀ α, ‖K α‖ ≤ C_K) →
      ‖∫ α in (majorArc θ P)ᶜ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤
        C * C_K * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hr : -((s : ℝ) / θ) < -1 := by rw [neg_lt_neg_iff, one_lt_div hθ0]; exact hs
  obtain ⟨C₀, hC₀, hosc⟩ := norm_oscApprox_le hθ
  set M : ℝ := ∏ i : Fin s, C₀ * |lam i| ^ (-(1 / θ))
  have hdenom : 0 < (s : ℝ) / θ - 1 := sub_pos.mpr ((one_lt_div hθ0).mpr hs)
  set C : ℝ := max 1 (2 * M / ((s : ℝ) / θ - 1))
  refine ⟨C, lt_max_of_lt_left one_pos, fun {P} hP {K C_K} hK_meas hKC ↦ ?_⟩
  have hP0 : 0 ≤ P := zero_le_one.trans hP; have hCK : 0 ≤ C_K := (norm_nonneg (K 0)).trans (hKC 0)
  set A : ℝ := P ^ (-θ + arcDelta0 θ)
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _
  have htail := setIntegral_abs_rpow_of_le_abs hA hr
  have hpt : ∀ α ∈ {α : ℝ | A ≤ |α|},
      ‖(∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤ M * C_K * |α| ^ (-((s : ℝ) / θ)) :=
    fun α hα ↦ by
      rw [mem_ofPred_eq] at hα; rw [norm_mul]
      exact (mul_le_mul (norm_prod_oscApprox_le_rpow hlam hC₀.le (fun {β} hβ ↦ (hosc hP0 hβ).1)
        (abs_pos.mp (lt_of_lt_of_le hA hα))) (hKC α) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
  rw [show (majorArc θ P)ᶜ = {α : ℝ | A ≤ |α|} by
    ext α; simp only [mem_compl_iff, majorArc_def, mem_ofPred_eq, not_lt, A]] at *
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (integrable_prod_oscApprox_mul hθ hs hlam hP0 hK_meas hKC).norm.integrableOn
    (htail.1.const_mul (M * C_K))
    (isClosed_le continuous_const continuous_abs).measurableSet hpt).trans ?_)
  rw [integral_const_mul, htail.2,
    show A ^ (-((s : ℝ) / θ) + 1) = P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) by
      dsimp [A]; rw [← Real.rpow_mul hP0]; congr 1; field_simp [hθ0.ne']; ring,
    show -(-((s : ℝ) / θ)) - 1 = (s : ℝ) / θ - 1 by ring]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 _) hCK) (by positivity))

/-- Sharp major-arc replacement bound for $\theta > 2$, $s > 2\theta$, and $\lambda_i \ne 0$:
splitting $\mathfrak{M}$ at $|\alpha| = P^{-\theta}$ reduces the error exponent from
$s - \theta - 1 + 2\delta_0$ to $s - \theta - 1 + \delta_0$. -/
theorem norm_setIntegral_majorArc_prod_sub_sharp_le {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ {K : ℝ → ℂ} {C_K : ℝ},
      AEStronglyMeasurable K → (∀ α, ‖K α‖ ≤ C_K) →
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α) -
        (∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α)‖ ≤
        C * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ; have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs; linarith)
  obtain ⟨C₀, hC₀, hosc⟩ := norm_oscApprox_le hθ1
  set L : ℝ := ∑ i : Fin s, (1 + |lam i|)
  set M_coeff : Fin s → ℝ :=
    fun i ↦ C₀ * |lam i| ^ (-(1 / θ)) + (2 + 2 * Real.pi * θ) * (1 + |lam i|)
  set C₂ : ℝ := ∑ i : Fin s,
    ((2 + 2 * Real.pi * θ) * (1 + |lam i|)) * ∏ j ∈ Finset.univ.erase i, M_coeff j
  set C : ℝ := max 1 (2 * (2 + 2 * Real.pi * θ) * L + 4 * C₂)
  refine ⟨C, lt_max_of_lt_left one_pos, fun {P} hP {K C_K} hK_meas hKC ↦ ?_⟩
  have hP0 := zero_le_one.trans hP; have hPpos := zero_lt_one.trans_le hP
  have hCK : 0 ≤ C_K := (norm_nonneg (K 0)).trans (hKC 0)
  obtain ⟨hif, hiv⟩ := integrableOn_majorArc_prod_mul θ lam hP0 hK_meas hKC
  rw [← integral_sub hif hiv]
  set S₁ : Set ℝ := {α : ℝ | |α| < P ^ (-θ)}
  set S₂ : Set ℝ := {α : ℝ | P ^ (-θ) ≤ |α| ∧ |α| < P ^ (-θ + arcDelta0 θ)}
  have hm₂ : MeasurableSet S₂ := (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hunion : S₁ ∪ S₂ = majorArc θ P := by
    ext α; simp only [mem_union, mem_ofPred_eq, majorArc_def, S₁, S₂]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans_le (Real.rpow_le_rpow_of_exponent_le hP
      (by linarith [arcDelta0_pos θ]))) (fun h2 ↦ h2.2),
      fun hα ↦ (lt_or_ge |α| (P ^ (-θ))).imp id (⟨·, hα⟩)⟩
  have hsub_int := hif.sub hiv
  have hsplit := setIntegral_union (s := S₁) (t := S₂)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1) hm₂
    (hsub_int.mono_set (hunion ▸ subset_union_left))
    (hsub_int.mono_set (hunion ▸ subset_union_right))
  rw [hunion] at hsplit; simp only [Pi.sub_apply] at hsplit
  have hbd_S₁ : ‖∫ α in S₁, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α -
      (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤
      2 * (2 + 2 * Real.pi * θ) * L * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) := by
    have hbd := norm_setIntegral_ball_prod_sub_le hs1 hθ1 lam hP (R := P ^ (-θ)) (by positivity) hKC
    rw [show max 1 (P ^ θ * P ^ (-θ)) = 1 by
      rw [← Real.rpow_add hPpos, add_neg_cancel, Real.rpow_zero, max_self], mul_one] at hbd
    refine hbd.trans ?_; rw [mul_assoc _ (P ^ ((s : ℝ) - 1)), ← Real.rpow_add hPpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP
      (by linarith [arcDelta0_pos θ])) (by positivity)
  have hbd_S₂ : ‖∫ α in S₂, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α -
      (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤
      4 * C₂ * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) := by
    have hd_lt : arcDelta0 θ < 1 / 16 := by
      rw [arcDelta0_def, show (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) by norm_num]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hθ)
    have hpow_le_abs : ∀ {α : ℝ}, α ∈ S₂ → P ^ θ * |α| ≤ |α| ^ (-(1 / θ)) := fun {α} hα ↦ by
      have hα_pos : 0 < |α| := lt_of_lt_of_le (by positivity) hα.1
      have hmul : P ^ θ * |α| * |α| ^ (1 / θ) ≤ 1 := by
        rw [mul_assoc, ← Real.rpow_one_add' hα_pos.le (by positivity)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hα_pos.le hα.2.le (by positivity))
          (by positivity)).trans ?_
        rw [← Real.rpow_mul hP0, ← Real.rpow_add hPpos,
          show θ + (-θ + arcDelta0 θ) * (1 + 1 / θ) = arcDelta0 θ * (1 + 1 / θ) - 1 by
            field_simp [hθ0.ne']; ring]
        have h1θ : 1 + 1 / θ < 3 / 2 := by linarith [one_div_lt_one_div_of_lt two_pos hθ]
        exact Real.rpow_le_one_of_one_le_of_nonpos hP (by nlinarith [arcDelta0_pos θ])
      calc P ^ θ * |α| = (P ^ θ * |α| * |α| ^ (1 / θ)) * |α| ^ (-(1 / θ)) := by
            rw [mul_assoc, ← Real.rpow_add hα_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ |α| ^ (-(1 / θ)) := mul_le_of_le_one_left (by positivity) hmul
    set e : ℝ := 2 - ((s : ℝ) - 1) / θ
    have he_lt : e < 1 / 2 := by
      have := one_div_lt_one_div_of_lt two_pos hθ
      have : 2 - 1 / θ < ((s : ℝ) - 1) / θ := by
        rw [lt_div_iff₀ hθ0]; field_simp [hθ0.ne']; linarith
      dsimp [e]; linarith
    have he_bound : ∀ {α : ℝ}, α ∈ S₂ →
        |α| ^ e ≤ P ^ ((s : ℝ) - 2 * θ - 1 + arcDelta0 θ / 2) := fun {α} hα ↦ by
      have hα_pos : 0 < |α| := lt_of_lt_of_le (by positivity) hα.1
      have hbase : (-θ) * e = (s : ℝ) - 2 * θ - 1 := by dsimp [e]; field_simp [hθ0.ne']; ring
      rcases le_or_gt e 0 with he0 | he0
      · refine (Real.rpow_le_rpow_of_nonpos (by positivity) hα.1 he0).trans ?_
        rw [← Real.rpow_mul hP0, hbase]
        exact Real.rpow_le_rpow_of_exponent_le hP (by linarith [arcDelta0_pos θ])
      · refine (Real.rpow_le_rpow hα_pos.le hα.2.le he0.le).trans ?_
        rw [← Real.rpow_mul hP0, add_mul, hbase]; exact Real.rpow_le_rpow_of_exponent_le hP
          (by linarith [mul_le_mul_of_nonneg_left he_lt.le (arcDelta0_pos θ).le])
    have hpt2 : ∀ α ∈ S₂,
        ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α -
          (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α‖ ≤
          C₂ * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ / 2) * |α|⁻¹ := fun α hα ↦ by
      have hα_pos : 0 < |α| := lt_of_lt_of_le (by positivity) hα.1
      have h1_le_mul : 1 ≤ P ^ θ * |α| := (show (1 : ℝ) = P ^ θ * P ^ (-θ) by
        rw [← Real.rpow_add hPpos, add_neg_cancel, Real.rpow_zero]).trans_le
        (mul_le_mul_of_nonneg_left hα.1 (by positivity))
      have hv_0 : ∀ i : Fin s,
          ‖oscApprox θ P (lam i * α)‖ ≤ C₀ * |lam i| ^ (-(1 / θ)) * |α| ^ (-(1 / θ)) := fun i ↦
        (hosc hP0 (mul_ne_zero (hlam i) (abs_pos.mp hα_pos))).1.trans (by
          rw [mul_assoc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le)
      have herr_i : ∀ i : Fin s,
          ‖fracExpSum θ P (lam i * α) - oscApprox θ P (lam i * α)‖ ≤
            (2 + 2 * Real.pi * θ) * (1 + |lam i|) * (P ^ θ * |α|) := fun i ↦
        (norm_fracExpSum_sub_oscApprox_le hθ1 hP (lam i * α)).trans (by
          have hlin : 1 + P ^ θ * |lam i * α| ≤ (1 + |lam i|) * (P ^ θ * |α|) := by
            rw [abs_mul, mul_left_comm]; nlinarith
          rw [mul_assoc (2 + 2 * Real.pi * θ)]
          exact mul_le_mul_of_nonneg_left hlin (by positivity))
      have hf_i : ∀ i : Fin s, ‖fracExpSum θ P (lam i * α)‖ ≤ M_coeff i * |α| ^ (-(1 / θ)) :=
        fun i ↦ ((norm_le_norm_sub_add _ _).trans (add_le_add ((herr_i i).trans
          (mul_le_mul_of_nonneg_left (hpow_le_abs hα) (by positivity))) (hv_0 i))).trans_eq
          (by dsimp [M_coeff]; ring)
      have hprod : ‖(∏ i : Fin s, fracExpSum θ P (lam i * α)) -
          (∏ i : Fin s, oscApprox θ P (lam i * α))‖ ≤ C₂ * P ^ θ * |α|⁻¹ * |α| ^ e := by
        refine (norm_prod_sub_prod_le Finset.univ _ _ (M := fun i ↦ M_coeff i * |α| ^ (-(1 / θ)))
          (fun i _ ↦ hf_i i) fun i _ ↦ (hv_0 i).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))).trans ((Finset.sum_le_sum
          fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]))
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, Nat.cast_sub hs1, Nat.cast_one, ← Real.rpow_mul hα_pos.le,
          show -(1 / θ) * ((s : ℝ) - 1) = -(((s : ℝ) - 1) / θ) by ring]
        have hα_comb : |α| * |α| ^ (-(((s : ℝ) - 1) / θ)) = |α|⁻¹ * |α| ^ e := by
          conv_lhs => arg 1; rw [← Real.rpow_one |α|]
          conv_rhs => arg 1; rw [← Real.rpow_neg_one |α|]
          rw [← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]; congr 1; dsimp [e]; ring
        refine (mul_le_mul_of_nonneg_right (herr_i i) (by positivity)).trans_eq ?_
        rw [show ((2 + 2 * Real.pi * θ) * (1 + |lam i|) * (P ^ θ * |α|)) *
            ((∏ j ∈ Finset.univ.erase i, M_coeff j) * |α| ^ (-(((s : ℝ) - 1) / θ))) =
            ((2 + 2 * Real.pi * θ) * (1 + |lam i|) * ∏ j ∈ Finset.univ.erase i, M_coeff j) *
              P ^ θ * (|α| * |α| ^ (-(((s : ℝ) - 1) / θ))) by ring, hα_comb]; ring
      rw [← sub_mul, norm_mul]
      refine (mul_le_mul hprod (hKC α) (norm_nonneg _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he_bound hα)
          (by positivity)) hCK).trans_eq ?_)
      rw [show C₂ * P ^ θ * |α|⁻¹ * P ^ ((s : ℝ) - 2 * θ - 1 + arcDelta0 θ / 2) * C_K =
          C₂ * C_K * (P ^ θ * P ^ ((s : ℝ) - 2 * θ - 1 + arcDelta0 θ / 2)) * |α|⁻¹ by ring,
        ← Real.rpow_add hPpos, show θ + ((s : ℝ) - 2 * θ - 1 + arcDelta0 θ / 2) =
          (s : ℝ) - θ - 1 + arcDelta0 θ / 2 by ring]
    set a : ℝ := P ^ (-θ); set b : ℝ := P ^ (-θ + arcDelta0 θ)
    have ha_pos := Real.rpow_pos_of_pos hPpos (-θ)
    have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hP (by linarith [arcDelta0_pos θ])
    have hinv_sym := setIntegral_abs_mem measurableSet_Ico
      (fun _ hx ↦ ha_pos.trans_le (mem_Ico.mp hx).1)
      ((continuousOn_inv₀.mono (t := Set.Icc a b) fun x hx ↦
        (ha_pos.trans_le hx.1).ne').integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    change IntegrableOn (fun α : ℝ ↦ |α|⁻¹) S₂ ∧ ∫ α in S₂, |α|⁻¹ = _ at hinv_sym
    have hlog_le : Real.log (b / a) ≤ 2 * P ^ (arcDelta0 θ / 2) := by
      rw [show b / a = P ^ arcDelta0 θ by dsimp [a, b]; rw [← Real.rpow_sub hPpos]; congr 1; ring,
        Real.log_rpow hPpos, show arcDelta0 θ * Real.log P = 2 * Real.log (P ^ (arcDelta0 θ / 2))
          by rw [Real.log_rpow hPpos]; ring]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < P ^ (arcDelta0 θ / 2))]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hsub_int.mono_set (hunion ▸ subset_union_right)).norm (hinv_sym.1.const_mul _)
      hm₂ hpt2).trans ?_)
    rw [integral_const_mul, hinv_sym.2, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha_pos (ha_pos.trans_le hab)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le zero_le_two)
      (by positivity)).trans_eq ?_
    rw [show C₂ * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ / 2) * (2 * (2 * P ^ (arcDelta0 θ / 2)))
        = 4 * C₂ * C_K * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ / 2) * P ^ (arcDelta0 θ / 2)) by ring,
      ← Real.rpow_add hPpos, show (s : ℝ) - θ - 1 + arcDelta0 θ / 2 + arcDelta0 θ / 2 =
        (s : ℝ) - θ - 1 + arcDelta0 θ by ring]
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add hbd_S₁ hbd_S₂).trans (by
    rw [show 2 * (2 + 2 * Real.pi * θ) * L * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
        4 * C₂ * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) = (2 * (2 + 2 * Real.pi * θ) * L +
        4 * C₂) * C_K * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) by ring]
    gcongr; exact le_max_right _ _))

end Papers.arxiv_2107_14536
