module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2105_00601.ExamplesAndCounterexamples
public import Papers.arxiv_2105_00601.VonNeumannCFL

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies

Formal counterexamples on genuine mathematical carriers satisfying all standing paper assumptions
for the discrepancies documented in `README.md#formalization-notes` for Amanda Gute and Xingjie
Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion
Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot):

- `erratum_nlker_normalization`: `\eqref{NLKer}` (line 96) states
  `\int_{-δ}^{δ} |s|^2 γ(|s|) ds = 1` instead of `\int_0^1 s^2 γ(s) ds = 1` (resulting in
  `\int_0^δ s^2 γ_δ(s) ds = 1` vs `\int_{-δ}^{δ} s^2 γ_δ(s) ds = 2`).
- `erratum_interface_consistency_failure` & `erratum_interface_convergence_failure`: under
  unmodified `\eqref{QNL_op}` (`IsQNLSolution`, which places `x = 0` in `transitionalOp`),
  `discreteQNLOp` (whose `i = N` nonlocal stencil approximates `nonlocalOp`) incurs an `Ω(Δt)`
  single-step consistency error and an `Ω(1)` global error on `phiBump` (`C^3`).
- `erratum_c2_consistency_failure`: Section 3 (``, line 236) assumes
  only `u ∈ C^2`, which admits `Ω(Δt Δx^{1/2})` truncation error on a `C^2` witness in the
  local region.
- `erratum_sec2_sec4_operator_mismatch`: `\eqref{QNL_FDM}` (line 184) and Section 4
  (`\eqref{TMaxP_2}`, `\eqref{DMP_5}`, lines 505, 599) print inequivalent transitional weights
  and denominators (`weight1 / (2(j-1)Δx)` vs `weight2 / (2(k-1)^2 Δx^2)`).
- `erratum_static_dmp_nonconst_subharmonic` & `erratum_static_dmp_zero_tail_interior_max`:
  Section 4 (``, line 483) claims `u` must be constant on `I`, failing on
  affine subharmonic functions and compactly supported kernels with zero outer weights.
- `erratum_cfl_lambda_relation`: Section 6 (line 871) writes `λ₂ = Δx λ₁` instead of
  `λ₁ = Δx λ₂`.

The nonlocal and global `O(Δx^2)` order-of-accuracy counterexamples (`\eqref{NLerror}`, line 365
and `\eqref{Conv}`, line 717) are formalized in `OrderErrataWitnesses.lean`.

## Main declarations

- `Papers.arxiv_2105_00601.erratum_nlker_normalization`,
  `Papers.arxiv_2105_00601.erratum_interface_consistency_failure`,
  `Papers.arxiv_2105_00601.erratum_interface_convergence_failure`,
  `Papers.arxiv_2105_00601.erratum_sec2_sec4_operator_mismatch`,
  `Papers.arxiv_2105_00601.c2Bump`,
  `Papers.arxiv_2105_00601.c2Bump_def`,
  `Papers.arxiv_2105_00601.contDiff_c2Bump`,
  `Papers.arxiv_2105_00601.erratum_c2_consistency_failure`,
  `Papers.arxiv_2105_00601.erratum_static_dmp_nonconst_subharmonic`,
  `Papers.arxiv_2105_00601.erratum_static_dmp_zero_tail_interior_max`,
  `Papers.arxiv_2105_00601.erratum_cfl_lambda_relation`.

## Source correspondence

- Section 1 (`\eqref{NLKer}`, line 96), Section 2 (`\eqref{QNL_op}`, lines 162–166;
  `\eqref{QNL_FDM}`, line 184), Section 3 (``, lines 233–467),
  Section 4 (``, lines 478–539; `\eqref{TMaxP_2}`, line 505;
  `\eqref{DMP_5}`, line 599), Section 6 (line 871).

## Formalization Notes

- Each declaration in this module witnesses a statement discrepancy listed in
  `README.md#formalization-notes` on
  genuine mathematical carriers.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Kernel Normalization, Interface Mismatch, and `C^2` Regularity Witnesses -/

section NLKerAndInterface

/-- Moment-normalization witness for `constKernelProfile`:
`∫_{-δ}^δ |s|^2 constKernelProfile |s| ds` equals `1 / 4` at `δ = 1 / 2` and `2` at `δ = 1`
(neither equals `1`), while the rescaled second moment satisfies
`∫_{-δ}^δ s^2 γ_δ(s) ds = 2` and `∫_0^δ s^2 γ_δ(s) ds = 1` for every `δ > 0`. -/
theorem erratum_nlker_normalization :
    IsQNLProfile constKernelProfile ∧
      (∫ s in (-(1 / 2 : ℝ))..(1 / 2), |s| ^ 2 * constKernelProfile |s|) = 1 / 4 ∧
      (∫ s in (-1 : ℝ)..1, |s| ^ 2 * constKernelProfile |s|) = 2 ∧
      (∀ δ : ℝ, 0 < δ →
        (∫ s in (-δ)..δ, s ^ 2 * rescaledKernel δ constKernelProfile s) = 2 ∧
        (∫ s in (0 : ℝ)..δ, s ^ 2 * rescaledKernel δ constKernelProfile s) = 1) := by
  refine ⟨isQNLProfile_constKernelProfile, ?_, ?_, ?_⟩
  · have hcongr : ∫ s in (-(1 / 2 : ℝ))..(1 / 2), |s| ^ 2 * constKernelProfile |s| =
        ∫ s in (-(1 / 2 : ℝ))..(1 / 2), (3 : ℝ) * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      have hmem : |s| ∈ Icc (0 : ℝ) 1 :=
        ⟨abs_nonneg s, abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      rw [constKernelProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, sq_abs]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · have hcongr : ∫ s in (-1 : ℝ)..1, |s| ^ 2 * constKernelProfile |s| =
        ∫ s in (-1)..1, (3 : ℝ) * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      have hmem : |s| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg s, abs_le.mpr hs⟩
      rw [constKernelProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, sq_abs]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · intro δ hδ
    constructor
    · have hcongr : ∫ s in (-δ)..δ, s ^ 2 * rescaledKernel δ constKernelProfile s =
          ∫ s in (-δ)..δ, (3 / δ ^ 3) * s ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith)] at hs
        rw [rescaledKernel_constKernelProfile_eq hδ, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      have hδ0 : δ ≠ 0 := hδ.ne'
      field_simp [hδ0]
      ring
    · have hcongr : ∫ s in (0 : ℝ)..δ, s ^ 2 * rescaledKernel δ constKernelProfile s =
          ∫ s in (0 : ℝ)..δ, (3 / δ ^ 3) * s ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hδ.le] at hs
        have hmem : s ∈ Icc (-δ) δ := ⟨by linarith [hs.1], hs.2⟩
        rw [rescaledKernel_constKernelProfile_eq hδ, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      have hδ0 : δ ≠ 0 := hδ.ne'
      field_simp [hδ0]
      ring

private lemma phiBump_eq_poly {s : ℝ} (hs : -1 ≤ s) :
    phiBump s = (s + 1) ^ 4 * (1 - s) := by
  rw [phiBump_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

private lemma constKernel_half_eq_24 {s : ℝ} (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    rescaledKernel (1 / 2) constKernelProfile s = 24 := by
  rw [rescaledKernel_constKernelProfile_eq (by norm_num),
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  norm_num

private lemma phiBump_interface_gap :
    let δ : ℝ := 1 / 2
    let γ_δ := rescaledKernel δ constKernelProfile
    nonlocalOp δ γ_δ phiBump 0 - transitionalOp δ γ_δ phiBump 0 = 59 / 80 := by
  dsimp only
  let δ : ℝ := 1 / 2
  let γ_δ := rescaledKernel δ constKernelProfile
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 24 := fun s hs ↦ constKernel_half_eq_24 hs
  have h0 : phiBump 0 = 1 := by simp [phiBump_def]
  have hd0 : deriv phiBump 0 = 3 := by
    have hL : HasDerivAt (leftQuarticSpline (-1)) 4 0 := by
      simpa using hasDerivAt_leftQuarticSpline (-1) 0
    have hR : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) 0 := by
      simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)
    have hmul := hL.fun_mul hR
    have heq : (fun y ↦ leftQuarticSpline (-1) y * (1 - y)) = phiBump := rfl
    rw [heq] at hmul
    have hv : leftQuarticSpline (-1) 0 = 1 := by rw [leftQuarticSpline_def]; norm_num
    have hd : deriv phiBump 0 = 4 + -1 := by simpa [hv] using hmul.deriv
    linarith
  have hnl : nonlocalOp δ γ_δ phiBump 0 = 31 / 10 := by
    rw [nonlocalOp_def]
    dsimp only
    have hcongr : ∫ s in (-δ)..δ, (phiBump (0 + s) - phiBump 0) * γ_δ s =
        ∫ s in (-(1 / 2 : ℝ))..(1 / 2),
          (72 * s + 48 * s ^ 2 - 48 * s ^ 3 - 72 * s ^ 4 - 24 * s ^ 5) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num [δ])] at hs
      have h1 : -1 ≤ s := by dsimp only [δ] at hs; linarith [hs.1]
      rw [zero_add, phiBump_eq_poly h1, h0, hker s hs]
      ring
    have heval : ∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        (72 * s + 48 * s ^ 2 - 48 * s ^ 3 - 72 * s ^ 4 - 24 * s ^ 5) = 31 / 10 := by
      have hp : ∀ s : ℝ,
          HasDerivAt (fun t ↦ 36 * t ^ 2 + 16 * t ^ 3 - 12 * t ^ 4 - (72 / 5) * t ^ 5 - 4 * t ^ 6)
            (72 * s + 48 * s ^ 2 - 48 * s ^ 3 - 72 * s ^ 4 - 24 * s ^ 5) s := by
        intro s
        have h1 := ((hasDerivAt_pow 2 s).const_mul 36).add ((hasDerivAt_pow 3 s).const_mul 16)
        have h2 := (h1.sub ((hasDerivAt_pow 4 s).const_mul 12)).sub
          ((hasDerivAt_pow 5 s).const_mul (72 / 5 : ℝ))
        exact (h2.sub ((hasDerivAt_pow 6 s).const_mul 4)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    rw [hcongr, heval]
  have htr : transitionalOp δ γ_δ phiBump 0 = 189 / 80 := by
    rw [transitionalOp_def]
    dsimp only
    have hcongr : ∫ s in (0 : ℝ)..δ, γ_δ s * (phiBump (0 - s) - phiBump 0) =
        ∫ s in (0 : ℝ)..(1 / 2),
          (-72 * s + 48 * s ^ 2 + 48 * s ^ 3 - 72 * s ^ 4 + 24 * s ^ 5) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num [δ])] at hs
      have hmem : s ∈ Icc (-δ) δ := ⟨by dsimp only [δ]; linarith [hs.1], hs.2⟩
      have h1 : -1 ≤ -s := by dsimp only [δ] at hs; linarith [hs.2]
      rw [zero_sub, phiBump_eq_poly h1, h0, hker s hmem]
      ring
    have heval1 : ∫ s in (0 : ℝ)..(1 / 2),
        (-72 * s + 48 * s ^ 2 + 48 * s ^ 3 - 72 * s ^ 4 + 24 * s ^ 5) = -531 / 80 := by
      have hp : ∀ s : ℝ,
          HasDerivAt (fun t ↦ -36 * t ^ 2 + 16 * t ^ 3 + 12 * t ^ 4 - (72 / 5) * t ^ 5 + 4 * t ^ 6)
            (-72 * s + 48 * s ^ 2 + 48 * s ^ 3 - 72 * s ^ 4 + 24 * s ^ 5) s := by
        intro s
        have h1 := ((hasDerivAt_pow 2 s).const_mul (-36 : ℝ)).add
          ((hasDerivAt_pow 3 s).const_mul 16)
        have h2 := (h1.add ((hasDerivAt_pow 4 s).const_mul 12)).sub
          ((hasDerivAt_pow 5 s).const_mul (72 / 5 : ℝ))
        exact (h2.add ((hasDerivAt_pow 6 s).const_mul 4)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    have heval2 : ∫ s in (0 : ℝ)..δ, s * γ_δ s = 3 := by
      have hc : ∫ s in (0 : ℝ)..δ, s * γ_δ s = ∫ s in (0 : ℝ)..(1 / 2), 24 * s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num [δ])] at hs
        rw [hker s ⟨by dsimp only [δ]; linarith [hs.1], hs.2⟩]; ring
      rw [hc, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    rw [hcongr, heval1, heval2, hd0]
    simp; norm_num
  rw [hnl, htr]
  norm_num

private lemma phiBump_nonlocalOp_sum {N r : ℕ} (hN : 1 ≤ N)
    (hhor : horizon N r = 1 / 2) :
    let δ : ℝ := 1 / 2
    let γ_δ := rescaledKernel δ constKernelProfile
    nonlocalOp δ γ_δ phiBump 0 =
      ∑ j ∈ Finset.Icc 1 r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s) := by
  dsimp only
  let δ : ℝ := 1 / 2
  let γ_δ := rescaledKernel δ constKernelProfile
  have hdx : 0 < Δx N := Δx_pos hN
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 24 := fun s hs ↦ constKernel_half_eq_24 hs
  have hint_phi : ∀ (σ a b : ℝ), a ≤ b → -δ ≤ a → b ≤ δ →
      IntervalIntegrable (fun s ↦ (phiBump (σ * s) - phiBump 0) * γ_δ s) volume a b := by
    intro σ a b hab ha hb
    have hcont : ContinuousOn (fun s ↦ (phiBump (σ * s) - phiBump 0) * 24) (uIcc a b) := by
      have hc := contDiff_phiBump.continuous; fun_prop
    refine hcont.intervalIntegrable.congr fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    rw [hker s ⟨ha.trans hs.1.le, hs.2.trans hb⟩]
  have hint_neg := hint_phi 1 (-δ) 0 (by norm_num [δ]) le_rfl (by norm_num [δ])
  have hint_pos := hint_phi 1 0 δ (by norm_num [δ]) (by norm_num [δ]) le_rfl
  have hint1 := hint_phi (-1) 0 δ (by norm_num [δ]) (by norm_num [δ]) le_rfl
  have hnl_int : nonlocalOp δ γ_δ phiBump 0 =
      ∫ s in (0 : ℝ)..δ, (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s) := by
    rw [nonlocalOp_def]; dsimp only
    have hsplit : ∫ s in (-δ)..δ, (phiBump (0 + s) - phiBump 0) * γ_δ s =
        (∫ s in (-δ)..0, (phiBump (0 + s) - phiBump 0) * γ_δ s) +
          ∫ s in (0 : ℝ)..δ, (phiBump (0 + s) - phiBump 0) * γ_δ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (by simpa using hint_neg) (by simpa using hint_pos)).symm
    have hneg : ∫ s in (-δ)..0, (phiBump (0 + s) - phiBump 0) * γ_δ s =
        ∫ s in (0 : ℝ)..δ, (phiBump (0 - s) - phiBump 0) * γ_δ s := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -δ) (b := 0)
        (f := fun s ↦ (phiBump (0 - s) - phiBump 0) * γ_δ s)
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [γ_δ]; rw [rescaledKernel_neg]; simp [zero_add, sub_neg_eq_add]
    rw [hsplit, hneg, ← intervalIntegral.integral_add
      (by simpa [sub_eq_add_neg] using hint1) (by simpa using hint_pos)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num [δ])] at hs
    dsimp only [δ] at hs
    rw [zero_sub, zero_add, phiBump_eq_poly (by linarith [hs.2]),
      phiBump_eq_poly (by norm_num), phiBump_eq_poly (by linarith [hs.1])]
    ring
  rw [hnl_int]
  have hsplit :
      ∑ k ∈ Finset.Ico 0 r,
          ∫ s in ((k : ℝ) * Δx N)..(((k + 1 : ℕ) : ℝ) * Δx N),
            (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s) =
        ∫ s in ((0 : ℕ) : ℝ) * Δx N..(r : ℝ) * Δx N,
          (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s) := by
    refine intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le r) fun k hk ↦ ?_
    have hsub : uIcc ((k : ℝ) * Δx N) (((k + 1 : ℕ) : ℝ) * Δx N) ⊆ Icc (-δ) δ := by
      rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdx.le)]
      intro s hs
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt hk.2
      have hkr : (((k + 1 : ℕ) : ℝ) * Δx N) ≤ δ :=
        (mul_le_mul_of_nonneg_right hk_le hdx.le).trans_eq (by rw [← horizon_def, hhor])
      have hlo : (0 : ℝ) ≤ (k : ℝ) * Δx N := mul_nonneg (Nat.cast_nonneg k) hdx.le
      exact ⟨by dsimp only [δ]; linarith [hs.1], hs.2.trans hkr⟩
    have hpoly : ContinuousOn (fun s : ℝ ↦ (4 - 6 * s ^ 2) * (s ^ 2 * 24))
        (uIcc ((k : ℝ) * Δx N) (((k + 1 : ℕ) : ℝ) * Δx N)) := by fun_prop
    exact (hpoly.congr fun s hs ↦ by rw [hker s (hsub hs)]).intervalIntegrable
  simp only [Nat.cast_zero, zero_mul] at hsplit
  rw [show (r : ℝ) * Δx N = δ from (by rw [← horizon_def, hhor])] at hsplit
  rw [← hsplit]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _; dsimp only [δ, γ_δ]; simp only [Nat.add_sub_cancel]

private lemma phiBump_discrete_nonlocal_approx {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hhor : horizon N r = 1 / 2) :
    let γ_δ := rescaledKernel (1 / 2) constKernelProfile
    |discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N - nonlocalOp (1 / 2) γ_δ phiBump 0| ≤
      6 * Δx N := by
  dsimp only
  let δ : ℝ := 1 / 2
  let γ_δ := rescaledKernel δ constKernelProfile
  have hdx : 0 < Δx N := Δx_pos hN
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 24 := fun s hs ↦ constKernel_half_eq_24 hs
  have hgrid_sym : ∀ {j : ℕ}, 1 ≤ j → j ≤ r →
      (phiBump (gridPt N ((N : ℤ) + j)) - 2 * phiBump (gridPt N N) +
          phiBump (gridPt N ((N : ℤ) - j))) / ((j : ℝ) * Δx N) ^ 2 =
        4 - 6 * ((j : ℝ) * Δx N) ^ 2 := by
    intro j hj1 hjr
    have hjx_pos : 0 < (j : ℝ) * Δx N := mul_pos (by exact_mod_cast hj1) hdx
    have hjr' : (j : ℝ) ≤ r := by exact_mod_cast hjr
    have hjx_le : (j : ℝ) * Δx N ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hjr' hdx.le).trans_eq (by rw [← horizon_def, hhor])
    have hp : gridPt N ((N : ℤ) + j) = (j : ℝ) * Δx N := by simp [gridPt_apply]
    have hm : gridPt N ((N : ℤ) - j) = -((j : ℝ) * Δx N) := by simp [gridPt_apply]
    rw [hp, hm, gridPt_self, phiBump_eq_poly (by linarith [hjx_pos, hjx_le]),
      phiBump_eq_poly (by norm_num), phiBump_eq_poly (by linarith [hjx_pos, hjx_le])]
    have hsq : ((j : ℝ) * Δx N) ^ 2 ≠ 0 := pow_ne_zero 2 hjx_pos.ne'
    field_simp [hsq]; ring
  have hdisc_eq : discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N =
      ∑ j ∈ Finset.Icc 1 r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (4 - 6 * ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) := by
    rw [discreteQNLOp_of_le N r γ_δ _ le_rfl]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hgrid_sym (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
      weight2_def, intervalIntegral.integral_const_mul]
  have hnl_sum := phiBump_nonlocalOp_sum hN hhor
  dsimp only [δ, γ_δ] at hdisc_eq hnl_sum ⊢
  rw [hdisc_eq, hnl_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.Icc 1 r,
        ((∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            (4 - 6 * ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s)) -
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s))|
      ≤ ∑ j ∈ Finset.Icc 1 r,
          |(∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
              (4 - 6 * ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s)) -
            ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
              (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 r, 6 * Δx N * weight2 N γ_δ j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
      have ha_le : (((j - 1 : ℕ) : ℝ) * Δx N) ≤ (j : ℝ) * Δx N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hdx.le
      have hjr' : (j : ℝ) ≤ r := by exact_mod_cast hjr
      have hjb_δ : (j : ℝ) * Δx N ≤ δ :=
        (mul_le_mul_of_nonneg_right hjr' hdx.le).trans_eq (by rw [← horizon_def, hhor])
      have hint_w : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
          (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) :=
        intervalIntegrable_sq_mul_rescaledKernel isQNLProfile_constKernelProfile (by norm_num [δ])
          (mul_nonneg (Nat.cast_nonneg _) hdx.le) ha_le hjb_δ
      have hint_a := hint_w.const_mul (4 - 6 * ((j : ℝ) * Δx N) ^ 2)
      have hint_b : IntervalIntegrable (fun s ↦ (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s)) volume
          (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) := by
        have hsub : uIcc (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) ⊆ Icc (-δ) δ := by
          rw [uIcc_of_le ha_le]
          intro s hs
          have hlo : (0 : ℝ) ≤ (((j - 1 : ℕ) : ℝ) * Δx N) :=
            mul_nonneg (Nat.cast_nonneg (j - 1)) hdx.le
          exact ⟨by dsimp only [δ]; linarith [hs.1], hs.2.trans hjb_δ⟩
        have hpoly : ContinuousOn (fun s : ℝ ↦ (4 - 6 * s ^ 2) * (s ^ 2 * 24))
            (uIcc (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N)) := by fun_prop
        exact (hpoly.congr fun s hs ↦ by rw [hker s (hsub hs)]).intervalIntegrable
      rw [← intervalIntegral.integral_sub hint_a hint_b]
      have hnorm : ‖∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (4 - 6 * ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) -
            (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s)‖ ≤
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            6 * Δx N * (s ^ 2 * γ_δ s) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ha_le (Filter.Eventually.of_forall
          fun s hs ↦ ?_) (hint_w.const_mul (6 * Δx N))
        have hs_ge : (((j : ℝ) - 1) * Δx N) ≤ s := by simpa [Nat.cast_sub hj1] using hs.1.le
        have hs_le : s ≤ (j : ℝ) * Δx N := hs.2
        have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hs0 : 0 ≤ s := le_trans (mul_nonneg (by linarith) hdx.le) hs_ge
        have hjb : (j : ℝ) * Δx N ≤ 1 / 2 := by dsimp only [δ] at hjb_δ; exact hjb_δ
        have hdiff : |((j : ℝ) * Δx N) ^ 2 - s ^ 2| ≤ Δx N := by
          have hfac : ((j : ℝ) * Δx N) ^ 2 - s ^ 2 =
              ((j : ℝ) * Δx N - s) * ((j : ℝ) * Δx N + s) := by ring
          have h1 : 0 ≤ (j : ℝ) * Δx N - s := sub_nonneg.mpr hs_le
          have h2 : (j : ℝ) * Δx N - s ≤ Δx N := by linarith
          have h3 : 0 ≤ (j : ℝ) * Δx N + s := by linarith
          have h4 : (j : ℝ) * Δx N + s ≤ 1 := by linarith
          rw [abs_of_nonneg (by rw [hfac]; exact mul_nonneg h1 h3), hfac]
          exact (mul_le_mul h2 h4 h3 (Δx_nonneg N)).trans_eq (mul_one _)
        have hker_nn : 0 ≤ s ^ 2 * γ_δ s := mul_nonneg (sq_nonneg s)
          (rescaledKernel_nonneg isQNLProfile_constKernelProfile (by norm_num [δ]) s)
        rw [Real.norm_eq_abs, show (4 - 6 * ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) -
            (4 - 6 * s ^ 2) * (s ^ 2 * γ_δ s) =
            -(6 * (((j : ℝ) * Δx N) ^ 2 - s ^ 2)) * (s ^ 2 * γ_δ s) by ring,
          abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hker_nn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) hker_nn
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, ← weight2_def] at hnorm
      exact hnorm
    _ = 6 * Δx N * ∑ j ∈ Finset.Icc 1 r, weight2 N γ_δ j := by rw [← Finset.mul_sum]
    _ = 6 * Δx N := by
      have hsum : ∑ j ∈ Finset.Icc 1 r, weight2 N γ_δ j = 1 := by
        simpa [δ, γ_δ, hhor] using sum_weight2_eq_one isQNLProfile_constKernelProfile hN hr
      rw [hsum, mul_one]

/-- Failure of single-step consistency at the interface `x = 0` under unmodified `IsQNLSolution`:
assigning `x = 0` to `transitionalOp` yields the genuine `C^3` stationary solution
`u(x, t) = phiBump x`, yet at `i = N` (`x_N = 0`) the truncation error is at least `(1 / 2) * Δt`
for all `N ≥ 40` (`r ≤ N`, `horizon N r = 1 / 2`, `1 ≤ N_T`). -/
theorem erratum_interface_consistency_failure :
    let δ : ℝ := 1 / 2
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ phiBump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ phiBump x
    IsQNLSolution δ T γ_δ u f phiBump ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      (∃ N₀ : ℕ, ∀ {N r N_T : ℕ}, N₀ ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
        ∀ n < N_T,
          (1 / 2 : ℝ) * Δt T N_T ≤
            |u (gridPt N N) (timePt T N_T n) + Δt T N_T *
                (discreteQNLOp N r γ_δ (fun k ↦ u (gridPt N k) (timePt T N_T n)) N +
                  f (gridPt N N) (timePt T N_T n)) -
              u (gridPt N N) (timePt T N_T (n + 1))|) := by
  dsimp only
  let δ : ℝ := 1 / 2
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ phiBump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ phiBump x
  have hu_sol : IsQNLSolution δ T γ_δ u f phiBump := by
    refine ⟨?_, fun _ _ ↦ rfl, ?_⟩
    · intro x _ t _
      simpa [u, f] using hasDerivAt_const t (phiBump x)
    · intro _ _
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [u, phiBump_def]
        split_ifs with hge
        · have hx_eq : x = -1 := le_antisymm hx.2 hge
          simp [hx_eq]
        · rfl
      · simp [u, phiBump_def]
  have hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) :=
    (contDiff_phiBump.comp contDiff_fst).contDiffOn
  refine ⟨hu_sol, hu_cd, 40, fun {N r N_T} hN40 hr _ hNT hhor n _ ↦ ?_⟩
  have hN : 1 ≤ N := le_trans (by decide) hN40
  have hdx_le : Δx N ≤ 1 / 40 := by
    rw [Δx_def, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hN40)
  have happrox := phiBump_discrete_nonlocal_approx hN hr hhor
  have hgap := phiBump_interface_gap
  have hqnl0 : qnlOp δ γ_δ phiBump 0 = transitionalOp δ γ_δ phiBump 0 :=
    qnlOp_of_nonneg_of_le δ γ_δ phiBump le_rfl (by norm_num [δ])
  have hlow : (1 / 2 : ℝ) ≤
      |discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
        transitionalOp δ γ_δ phiBump 0| := by
    have h1 := abs_sub_abs_le_abs_sub
      (nonlocalOp δ γ_δ phiBump 0 - transitionalOp δ γ_δ phiBump 0)
      (nonlocalOp δ γ_δ phiBump 0 - discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N)
    rw [show (nonlocalOp δ γ_δ phiBump 0 - transitionalOp δ γ_δ phiBump 0) -
          (nonlocalOp δ γ_δ phiBump 0 - discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N) =
        discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
          transitionalOp δ γ_δ phiBump 0 by ring] at h1
    rw [hgap] at h1
    have h2 :
        |nonlocalOp δ γ_δ phiBump 0 - discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N| ≤
          6 * Δx N := by
      dsimp only [δ, γ_δ]
      simpa [abs_sub_comm] using happrox
    linarith [abs_of_pos (by norm_num : (0 : ℝ) < 59 / 80)]
  have hdt_nn : 0 ≤ Δt T N_T := Δt_nonneg (by norm_num [T]) N_T
  calc
    (1 / 2 : ℝ) * Δt T N_T
      ≤ |discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
          transitionalOp δ γ_δ phiBump 0| * Δt T N_T := mul_le_mul_of_nonneg_right hlow hdt_nn
    _ = |Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
          transitionalOp δ γ_δ phiBump 0)| := by
        rw [abs_mul, abs_of_nonneg hdt_nn, mul_comm]
    _ = |u (gridPt N N) (timePt T N_T n) + Δt T N_T *
          (discreteQNLOp N r γ_δ (fun k ↦ u (gridPt N k) (timePt T N_T n)) N +
            f (gridPt N N) (timePt T N_T n)) -
          u (gridPt N N) (timePt T N_T (n + 1))| := by
        simp only [u, f, gridPt_self, hqnl0]
        congr 1; ring

private lemma abs_discreteQNLOp_at_N_le {N r : ℕ} (hN : 1 ≤ N) (hrN : r ≤ N)
    (hhor : horizon N r = 1 / 2) {v : ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ k ∈ totalIdx N r, |v k| ≤ M) :
    |discreteQNLOp N r (rescaledKernel (1 / 2) constKernelProfile) v N| ≤ 48 * M := by
  let δ : ℝ := 1 / 2
  let γ_δ := rescaledKernel δ constKernelProfile
  have hdx : 0 < Δx N := Δx_pos hN
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 24 := fun s hs ↦ constKernel_half_eq_24 hs
  rw [discreteQNLOp_of_le N r γ_δ v le_rfl]
  calc
    |∑ j ∈ Finset.Icc 1 r,
        (v ((N : ℤ) + j) - 2 * v N + v ((N : ℤ) - j)) / ((j : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ j|
      ≤ ∑ j ∈ Finset.Icc 1 r,
          |(v ((N : ℤ) + j) - 2 * v N + v ((N : ℤ) - j)) / ((j : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 r, 96 * M * Δx N := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
      have hmemN : (N : ℤ) ∈ totalIdx N r :=
        interiorIdx_subset_totalIdx N r ((mem_interiorIdx N N).mpr ⟨by omega, by omega⟩)
      have hmemP : (N : ℤ) + j ∈ totalIdx N r := by
        rw [totalIdx_eq_Icc hN r, Finset.mem_Icc]; omega
      have hmemM : (N : ℤ) - j ∈ totalIdx N r := by
        rw [totalIdx_eq_Icc hN r, Finset.mem_Icc]; omega
      have hdiff : |v ((N : ℤ) + j) - 2 * v N + v ((N : ℤ) - j)| ≤ 4 * M := by
        have h1 := hv _ hmemP
        have h2 := hv _ hmemN
        have h3 := hv _ hmemM
        have h2v : |2 * v N| = 2 * |v N| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have h12 : |v ((N : ℤ) + j) - 2 * v N| ≤ |v ((N : ℤ) + j)| + |2 * v N| :=
          abs_sub (v ((N : ℤ) + j)) (2 * v N)
        linarith [abs_add_le (v ((N : ℤ) + j) - 2 * v N) (v ((N : ℤ) - j))]
      have hjx_pos : 0 < (j : ℝ) * Δx N := mul_pos (by exact_mod_cast hj1) hdx
      have ha_le : (((j - 1 : ℕ) : ℝ) * Δx N) ≤ (j : ℝ) * Δx N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hdx.le
      have hjb : (j : ℝ) * Δx N ≤ 1 / 2 := by
        calc
          (j : ℝ) * Δx N ≤ (r : ℝ) * Δx N :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hjr) hdx.le
          _ = 1 / 2 := by rw [← horizon_def, hhor]
      have hw_nn : 0 ≤ weight2 N γ_δ j :=
        weight2_nonneg (rescaledKernel_nonneg isQNLProfile_constKernelProfile (by norm_num [δ])) N j
      have hw_le : weight2 N γ_δ j ≤ ((j : ℝ) * Δx N) ^ 2 * 24 * Δx N := by
        rw [weight2_def]
        have hjb_δ : (j : ℝ) * Δx N ≤ δ := by dsimp only [δ]; exact hjb
        have hint : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
            (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) :=
          intervalIntegrable_sq_mul_rescaledKernel isQNLProfile_constKernelProfile
            (by norm_num [δ]) (mul_nonneg (Nat.cast_nonneg _) hdx.le) ha_le hjb_δ
        have hmono := intervalIntegral.integral_mono_on ha_le hint
          (intervalIntegrable_const (c := ((j : ℝ) * Δx N) ^ 2 * 24))
          fun s hs ↦ by
            have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _) hdx.le) hs.1
            have hmem : s ∈ Icc (-δ) δ := ⟨by dsimp only [δ]; linarith, hs.2.trans hjb⟩
            rw [hker s hmem]
            have hsq : s ^ 2 ≤ ((j : ℝ) * Δx N) ^ 2 := by nlinarith [hs0, hs.2]
            linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : (j : ℝ) * Δx N - (((j - 1 : ℕ) : ℝ) * Δx N) = Δx N := by
          rw [Nat.cast_sub hj1]; push_cast; ring
        rw [hlen] at hmono
        linarith
      have hsq_pos : 0 < ((j : ℝ) * Δx N) ^ 2 := sq_pos_of_pos hjx_pos
      rw [abs_mul, abs_div, abs_of_pos hsq_pos, abs_of_nonneg hw_nn]
      calc
        |v ((N : ℤ) + j) - 2 * v N + v ((N : ℤ) - j)| / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j
          ≤ (4 * M) / ((j : ℝ) * Δx N) ^ 2 * (((j : ℝ) * Δx N) ^ 2 * 24 * Δx N) := by
              exact mul_le_mul (div_le_div_of_nonneg_right hdiff hsq_pos.le) hw_le hw_nn
                (div_nonneg (by positivity) hsq_pos.le)
        _ = 96 * M * Δx N := by
              have hsq0 : ((j : ℝ) * Δx N) ^ 2 ≠ 0 := hsq_pos.ne'
              field_simp [hsq0]; ring
    _ = 48 * M := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      have hr_eq : (r : ℝ) * Δx N = 1 / 2 := by rw [← horizon_def, hhor]
      calc
        (r : ℝ) * (96 * M * Δx N) = 96 * M * ((r : ℝ) * Δx N) := by ring
        _ = 48 * M := by rw [hr_eq]; ring

/-- Non-convergence witness at the interface `x = 0` under unmodified `IsQNLSolution`:
for the `C^3` stationary solution `u(x, t) = phiBump x` of unmodified `IsQNLSolution`, every
discrete solution `u_disc` on any admissible grid with `40 ≤ N` and `horizon N r = 1 / 2`
incurs maximum global error at least `1 / 200` on `totalIdx N r × {0, ..., N_T}`. -/
theorem erratum_interface_convergence_failure :
    let δ : ℝ := 1 / 2
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ phiBump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ phiBump x
    IsQNLSolution δ T γ_δ u f phiBump ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      (∃ N₀ : ℕ, ∀ {N r N_T : ℕ}, N₀ ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
        ∀ {u_disc : ℤ → ℕ → ℝ},
          IsDiscreteQNLSolution N r N_T T γ_δ u_disc
            (fun k n ↦ f (gridPt N k) (timePt T N_T n))
            (fun k ↦ if k ∈ interiorIdx N then phiBump (gridPt N k) else 0)
            (fun _ _ ↦ 0) →
          ∃ n ≤ N_T, ∃ i ∈ totalIdx N r,
            (1 / 200 : ℝ) ≤ |u (gridPt N i) (timePt T N_T n) - u_disc i n|) := by
  dsimp only
  let δ : ℝ := 1 / 2
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ phiBump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ phiBump x
  refine ⟨erratum_interface_consistency_failure.1, erratum_interface_consistency_failure.2.1,
    40, fun {N r N_T} hN40 hr hrN hNT hhor {u_disc} hu_disc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hN : 1 ≤ N := le_trans (by decide) hN40
  have hdx_le : Δx N ≤ 1 / 40 := by
    rw [Δx_def, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hN40)
  have happrox := phiBump_discrete_nonlocal_approx hN hr hhor
  have hgap := phiBump_interface_gap
  have hqnl0 : qnlOp δ γ_δ phiBump 0 = transitionalOp δ γ_δ phiBump 0 :=
    qnlOp_of_nonneg_of_le δ γ_δ phiBump le_rfl (by norm_num [δ])
  have hdisc_lower : 47 / 80 ≤
      discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N - qnlOp δ γ_δ phiBump 0 := by
    rw [hqnl0]
    have h1 : -(6 * Δx N) ≤
        discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
          nonlocalOp δ γ_δ phiBump 0 := (abs_le.mp happrox).1
    linarith
  let e : ℤ → ℕ → ℝ := fun k n ↦ phiBump (gridPt N k) - u_disc k n
  have hN_int : (N : ℤ) ∈ interiorIdx N := (mem_interiorIdx N N).mpr ⟨by omega, by omega⟩
  have he0 : e N 0 = 0 := by
    dsimp only [e]
    rw [hu_disc.ic N (interiorIdx_subset_totalIdx N r hN_int)]
    simp [hN_int]
  have hstep : ∀ n < N_T, e N (n + 1) - e N n ≤ Δt T N_T * (-139 / 400) := by
    intro n hn
    have hdisc_eq := hu_disc.step N hN_int n hn
    have hdt_pos : 0 < Δt T N_T := Δt_pos (by norm_num [T]) hNT
    have he_eq : (fun k ↦ e k n) =
        (fun k ↦ phiBump (gridPt N k)) - (fun k ↦ u_disc k n) := rfl
    have hL_err : |discreteQNLOp N r γ_δ (fun k ↦ e k n) N| ≤ 48 * (1 / 200) := by
      refine abs_discreteQNLOp_at_N_le hN hrN hhor (by norm_num) fun k hk ↦ ?_
      exact (hlt n hn.le k hk).le
    have hL_sub : discreteQNLOp N r γ_δ (fun k ↦ e k n) N =
        discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N -
          discreteQNLOp N r γ_δ (fun k ↦ u_disc k n) N := by
      rw [he_eq, discreteQNLOp_sub]
    have hrate : (e N (n + 1) - e N n) / Δt T N_T =
        discreteQNLOp N r γ_δ (fun k ↦ e k n) N -
          (discreteQNLOp N r γ_δ (fun k ↦ phiBump (gridPt N k)) N - qnlOp δ γ_δ phiBump 0) := by
      have hfN : f (gridPt N N) (timePt T N_T n) = -qnlOp δ γ_δ phiBump 0 := by
        simp [f]
      rw [hL_sub]
      dsimp only [e]
      have hs : u_disc N (n + 1) - u_disc N n =
          Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ u_disc k n) N - qnlOp δ γ_δ phiBump 0) := by
        have hstep_n : (u_disc N (n + 1) - u_disc N n) / Δt T N_T =
            discreteQNLOp N r γ_δ (fun k ↦ u_disc k n) N +
              f (gridPt N N) (timePt T N_T n) := hdisc_eq
        rw [hfN] at hstep_n
        have heq_mul : u_disc N (n + 1) - u_disc N n =
            Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ u_disc k n) N +
              -qnlOp δ γ_δ phiBump 0) := by
          rw [← hstep_n]; field_simp [hdt_pos.ne']
        linarith
      rw [show (phiBump (gridPt N N) - u_disc N (n + 1)) -
            (phiBump (gridPt N N) - u_disc N n) =
          -(u_disc N (n + 1) - u_disc N n) by ring, hs]
      field_simp [hdt_pos.ne']
      ring
    have hrate_le : (e N (n + 1) - e N n) / Δt T N_T ≤ -139 / 400 := by
      rw [hrate]
      linarith [(abs_le.mp hL_err).2]
    rw [div_le_iff₀ hdt_pos] at hrate_le
    linarith
  have hsum_eq : e N N_T = ∑ n ∈ Finset.range N_T, (e N (n + 1) - e N n) := by
    rw [Finset.sum_range_sub (e N) N_T, he0, sub_zero]
  have hsum_le : e N N_T ≤ -(139 / 400 : ℝ) := by
    rw [hsum_eq]
    calc
      ∑ n ∈ Finset.range N_T, (e N (n + 1) - e N n)
        ≤ ∑ _n ∈ Finset.range N_T, Δt T N_T * (-139 / 400) :=
            Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_range.mp hn)
      _ = -(139 / 400 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Δt_def]
            have hNT0 : (N_T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNT).ne'
            dsimp only [T]
            field_simp [hNT0]
  have hN_tot : (N : ℤ) ∈ totalIdx N r := interiorIdx_subset_totalIdx N r hN_int
  have hNT_abs : |phiBump (gridPt N N) - u_disc N N_T| < 1 / 200 := hlt N_T le_rfl N hN_tot
  have heNT_abs : |e N N_T| < 1 / 200 := hNT_abs
  linarith [(abs_lt.mp heNT_abs).1]

private noncomputable def psiHalf (x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then (x - 1 / 2) ^ 2 * Real.sqrt (x - 1 / 2) else 0

private noncomputable def psiHalf1 (x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then (5 / 2) * (x - 1 / 2) * Real.sqrt (x - 1 / 2) else 0

private noncomputable def psiHalf2 (x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then (15 / 4) * Real.sqrt (x - 1 / 2) else 0

private lemma hasDerivAt_psiHalf (x : ℝ) : HasDerivAt psiHalf (psiHalf1 x) x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [psiHalf1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ?_)
    rw [psiHalf, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
  · rw [psiHalf1, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    simp only [sub_self, mul_zero, zero_mul]
    have hleft : HasDerivWithinAt psiHalf 0 (Iic (1 / 2)) (1 / 2) := by
      refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Iic (1 / 2)) 0).congr (fun y hy ↦ ?_) ?_
      · rcases lt_or_eq_of_le hy with hy_lt | rfl
        · rw [psiHalf, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_lt)]
        · simp [psiHalf]
      · simp [psiHalf]
    have hright : HasDerivWithinAt psiHalf 0 (Ici (1 / 2)) (1 / 2) := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hcont : Continuous (fun y : ℝ ↦ (y - 1 / 2) * Real.sqrt (y - 1 / 2)) :=
        (continuous_id.sub continuous_const).mul ((continuous_id.sub continuous_const).sqrt)
      have ht := (hcont.continuousWithinAt (x := (1 / 2 : ℝ))
        (s := Ici (1 / 2) \ {1 / 2})).tendsto
      simp only [sub_self, zero_mul] at ht
      refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
      have hy_gt : 1 / 2 < y := lt_of_le_of_ne hy.1 (Ne.symm hy.2)
      rw [slope_def_field, psiHalf, ite_eq_left_iff.mpr fun h ↦ absurd hy_gt.le h,
        psiHalf, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
      have hne : y - 1 / 2 ≠ 0 := sub_ne_zero.mpr hy_gt.ne'
      rw [show (y - 1 / 2) ^ 2 * Real.sqrt (y - 1 / 2) =
          ((y - 1 / 2) * Real.sqrt (y - 1 / 2)) * (y - 1 / 2) by ring,
        mul_div_cancel_right₀ _ hne]
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rw [psiHalf1, ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
    have hp : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2 * Real.sqrt (y - 1 / 2))
        ((5 / 2) * (x - 1 / 2) * Real.sqrt (x - 1 / 2)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
        simpa [mul_one] using (hsub.fun_pow 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y - 1 / 2))
          (1 / (2 * Real.sqrt (x - 1 / 2))) x := by
        simpa using HasDerivAt.sqrt hsub (by linarith)
      have hmul := h1.fun_mul h2
      refine hmul.congr_deriv ?_
      have hsq_pos : 0 < Real.sqrt (x - 1 / 2) := Real.sqrt_pos.mpr (by linarith)
      have hr2 : Real.sqrt (x - 1 / 2) ^ 2 = x - 1 / 2 := Real.sq_sqrt (by linarith)
      calc
        2 * (x - 1 / 2) * Real.sqrt (x - 1 / 2) +
            (x - 1 / 2) ^ 2 * (1 / (2 * Real.sqrt (x - 1 / 2)))
          = (4 * (x - 1 / 2) * Real.sqrt (x - 1 / 2) ^ 2 + (x - 1 / 2) ^ 2) /
              (2 * Real.sqrt (x - 1 / 2)) := by field_simp [hsq_pos.ne']; ring
        _ = (5 * (x - 1 / 2) * Real.sqrt (x - 1 / 2) ^ 2) /
              (2 * Real.sqrt (x - 1 / 2)) := by rw [hr2]; ring
        _ = (5 / 2) * (x - 1 / 2) * Real.sqrt (x - 1 / 2) := by
            field_simp [hsq_pos.ne']
    exact hp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
        rw [psiHalf, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hy) h])

private lemma hasDerivAt_psiHalf1 (x : ℝ) : HasDerivAt psiHalf1 (psiHalf2 x) x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [psiHalf2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ?_)
    rw [psiHalf1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
  · rw [psiHalf2, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    simp only [sub_self, Real.sqrt_zero, mul_zero]
    have hleft : HasDerivWithinAt psiHalf1 0 (Iic (1 / 2)) (1 / 2) := by
      refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Iic (1 / 2)) 0).congr (fun y hy ↦ ?_) ?_
      · rcases lt_or_eq_of_le hy with hy_lt | rfl
        · rw [psiHalf1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_lt)]
        · simp [psiHalf1]
      · simp [psiHalf1]
    have hright : HasDerivWithinAt psiHalf1 0 (Ici (1 / 2)) (1 / 2) := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hcont : Continuous (fun y : ℝ ↦ (5 / 2 : ℝ) * Real.sqrt (y - 1 / 2)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).sqrt)
      have ht := (hcont.continuousWithinAt (x := (1 / 2 : ℝ))
        (s := Ici (1 / 2) \ {1 / 2})).tendsto
      simp only [sub_self, Real.sqrt_zero, mul_zero] at ht
      refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
      have hy_gt : 1 / 2 < y := lt_of_le_of_ne hy.1 (Ne.symm hy.2)
      rw [slope_def_field, psiHalf1, ite_eq_left_iff.mpr fun h ↦ absurd hy_gt.le h,
        psiHalf1, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      simp only [sub_self, mul_zero, zero_mul, sub_zero]
      have hne : y - 1 / 2 ≠ 0 := sub_ne_zero.mpr hy_gt.ne'
      rw [show (5 / 2 : ℝ) * (y - 1 / 2) * Real.sqrt (y - 1 / 2) =
          ((5 / 2 : ℝ) * Real.sqrt (y - 1 / 2)) * (y - 1 / 2) by ring,
        mul_div_cancel_right₀ _ hne]
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rw [psiHalf2, ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
    have hp : HasDerivAt (fun y : ℝ ↦ (5 / 2) * (y - 1 / 2) * Real.sqrt (y - 1 / 2))
        ((15 / 4) * Real.sqrt (x - 1 / 2)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      have h1 : HasDerivAt (fun y : ℝ ↦ (5 / 2 : ℝ) * (y - 1 / 2)) (5 / 2) x := by
        simpa using hsub.const_mul (5 / 2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y - 1 / 2))
          (1 / (2 * Real.sqrt (x - 1 / 2))) x := by
        simpa using HasDerivAt.sqrt hsub (by linarith)
      have hmul := h1.fun_mul h2
      refine hmul.congr_deriv ?_
      have hsq_pos : 0 < Real.sqrt (x - 1 / 2) := Real.sqrt_pos.mpr (by linarith)
      have hr2 : Real.sqrt (x - 1 / 2) ^ 2 = x - 1 / 2 := Real.sq_sqrt (by linarith)
      calc
        (5 / 2 : ℝ) * Real.sqrt (x - 1 / 2) +
            (5 / 2) * (x - 1 / 2) * (1 / (2 * Real.sqrt (x - 1 / 2)))
          = (5 * Real.sqrt (x - 1 / 2) ^ 2 + (5 / 2) * (x - 1 / 2)) /
              (2 * Real.sqrt (x - 1 / 2)) := by field_simp [hsq_pos.ne']
        _ = ((15 / 2) * Real.sqrt (x - 1 / 2) ^ 2) / (2 * Real.sqrt (x - 1 / 2)) := by
            rw [hr2]; ring
        _ = (15 / 4) * Real.sqrt (x - 1 / 2) := by field_simp [hsq_pos.ne']; ring
    exact hp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
        rw [psiHalf1, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hy) h])

/-- Concrete `C^2(ℝ)` spatial profile `(x - 1/2)^{5/2} (1 - x)` for `x ≥ 1/2` and `0` for
`x < 1/2`, vanishing on `(-∞, 1/2] ∪ {1}`. -/
noncomputable def c2Bump (x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then (x - 1 / 2) ^ 2 * Real.sqrt (x - 1 / 2) * (1 - x) else 0

/-- Definitional characterization of `c2Bump`. -/
theorem c2Bump_def (x : ℝ) :
    c2Bump x = if 1 / 2 ≤ x then (x - 1 / 2) ^ 2 * Real.sqrt (x - 1 / 2) * (1 - x) else 0 := rfl

private lemma c2Bump_eq_psiHalf (x : ℝ) : c2Bump x = psiHalf x * (1 - x) := by
  dsimp only [c2Bump, psiHalf]
  split_ifs <;> ring

/-- `c2Bump` belongs to `C^2(ℝ)`. -/
theorem contDiff_c2Bump : ContDiff ℝ 2 c2Bump := by
  have hc2 : Continuous psiHalf2 := by
    refine Continuous.if (fun y hy ↦ ?_)
      (continuous_const.mul (continuous_id.sub continuous_const).sqrt) continuous_const
    change y ∈ frontier (Ici (1 / 2 : ℝ)) at hy
    rw [frontier_Ici] at hy
    subst hy
    simp
  have h1 : ContDiff ℝ 1 psiHalf1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_psiHalf1 x).differentiableAt, ?_⟩
    simpa only [show deriv psiHalf1 = psiHalf2 from funext fun x ↦ (hasDerivAt_psiHalf1 x).deriv]
      using hc2
  have h0 : ContDiff ℝ 2 psiHalf := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_psiHalf x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hdrv : deriv psiHalf = psiHalf1 := funext fun x ↦ (hasDerivAt_psiHalf x).deriv
    rw [hdrv]
    exact h1
  have heq : c2Bump = fun x ↦ psiHalf x * (1 - x) := funext c2Bump_eq_psiHalf
  rw [heq]
  exact h0.mul (contDiff_const.sub contDiff_id)

private lemma hasDerivAt_c2Bump (x : ℝ) :
    HasDerivAt c2Bump (psiHalf1 x * (1 - x) - psiHalf x) x := by
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hid
  have hmul : HasDerivAt (fun y : ℝ ↦ psiHalf y * (1 - y))
      (psiHalf1 x * (1 - x) - psiHalf x) x :=
    ((hasDerivAt_psiHalf x).fun_mul hsub).congr_deriv (by ring)
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall c2Bump_eq_psiHalf)

private lemma c2Bump_iteratedDeriv2_at {x : ℝ} (hpsi1 : psiHalf1 x = 0)
    (hpsi2 : psiHalf2 x = 0) : iteratedDeriv 2 c2Bump x = 0 := by
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hmul : HasDerivAt (fun y : ℝ ↦ psiHalf1 y * (1 - y))
      (psiHalf2 x * (1 - x) - psiHalf1 x) x :=
    ((hasDerivAt_psiHalf1 x).fun_mul hsub).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun z ↦ psiHalf1 z * (1 - z) - psiHalf z)
      (psiHalf2 x * (1 - x) - 2 * psiHalf1 x) x :=
    (hmul.fun_sub (hasDerivAt_psiHalf x)).congr_deriv (by ring)
  rw [hpsi2, hpsi1] at hd2
  have hderiv_eq : deriv c2Bump = fun z ↦ psiHalf1 z * (1 - z) - psiHalf z :=
    funext fun z ↦ (hasDerivAt_c2Bump z).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
  simpa using hd2.deriv

private lemma c2Bump_iteratedDeriv_two_at_half : iteratedDeriv 2 c2Bump (1 / 2) = 0 :=
  c2Bump_iteratedDeriv2_at (by simp [psiHalf1]) (by simp [psiHalf2])

private lemma c2Bump_zero_left {y : ℝ} (hy : y ≤ 1 / 2) : c2Bump y = 0 := by
  rcases lt_or_eq_of_le hy with hlt | rfl
  · rw [c2Bump_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
  · simp [c2Bump_def]

private lemma c2Bump_qnlOp_zero_eq :
    let δ : ℝ := 1 / 4
    let γ_δ := rescaledKernel δ constKernelProfile
    qnlOp δ γ_δ c2Bump 0 = qnlOpNonlocalInterface δ γ_δ c2Bump 0 := by
  dsimp only
  let δ : ℝ := 1 / 4
  let γ_δ := rescaledKernel δ constKernelProfile
  have hnl : nonlocalOp δ γ_δ c2Bump 0 = 0 := by
    rw [nonlocalOp_def]; dsimp only
    have hcongr : ∫ s in (-δ)..δ, (c2Bump (0 + s) - c2Bump 0) * γ_δ s =
        ∫ _ in (-δ)..δ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num [δ])] at hs
      have h1 : s ≤ 1 / 2 := by dsimp only [δ] at hs; linarith [hs.2]
      rw [zero_add, c2Bump_zero_left h1, c2Bump_zero_left (by norm_num), sub_self, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hnot0 : ¬ (1 / 2 : ℝ) ≤ 0 := by norm_num
  have hpsi0 : psiHalf 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot0
  have hpsi1_0 : psiHalf1 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot0
  have hpsi2_0 : psiHalf2 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot0
  have hd0 : deriv c2Bump 0 = 0 := by
    have hd := hasDerivAt_c2Bump 0
    rw [hpsi1_0, hpsi0] at hd; simpa using hd.deriv
  have hd2_0 : iteratedDeriv 2 c2Bump 0 = 0 := c2Bump_iteratedDeriv2_at hpsi1_0 hpsi2_0
  have htr : transitionalOp δ γ_δ c2Bump 0 = 0 := by
    rw [transitionalOp_def]; dsimp only
    have hcongr : ∫ s in (0 : ℝ)..δ, γ_δ s * (c2Bump (0 - s) - c2Bump 0) =
        ∫ _ in (0 : ℝ)..δ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num [δ])] at hs
      have h1 : -s ≤ 1 / 2 := by dsimp only [δ] at hs; linarith [hs.1]
      rw [zero_sub, c2Bump_zero_left h1, c2Bump_zero_left (by norm_num), sub_self, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero, hd0, hd2_0]; simp
  rw [qnlOp_of_nonneg_of_le _ _ _ le_rfl (by norm_num [δ]),
    qnlOpNonlocalInterface_of_le_zero _ _ _ le_rfl, htr, hnl]

/-- Counterexample showing `C^2` spatial regularity is insufficient for `O(Δt (Δx + Δt))`
consistency:
the genuine `C^2` stationary solution `u(x, t) = c2Bump x` satisfies `ContDiffOn ℝ 2`,
`IsQNLSolution`, and the interface-aligned PDE (`qnlOpNonlocalInterface`), yet at
`x_i = 1 / 2 > δ = 1 / 4` (with `Δt = Δx^2 / 4`) its single-step consistency error is
`Ω(Δt Δx^{1/2})`, violating `C Δt (Δx + Δt)` for every constant `C > 0`. -/
theorem erratum_c2_consistency_failure :
    let δ : ℝ := 1 / 4
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ c2Bump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOpNonlocalInterface δ γ_δ c2Bump x
    ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      IsQNLSolution δ T γ_δ u f c2Bump ∧
      (∀ C : ℝ, 0 < C →
        ∃ (N r N_T : ℕ) (i : ℤ) (n : ℕ),
          1 ≤ N ∧ 1 ≤ r ∧ r ≤ N ∧ 1 ≤ N_T ∧ horizon N r = δ ∧
          Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 ∧ i ∈ interiorIdx N ∧ n < N_T ∧
          C * Δt T N_T * (Δx N + Δt T N_T) <
            |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
                (discreteQNLOp N r γ_δ (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
                  f (gridPt N i) (timePt T N_T n)) -
              u (gridPt N i) (timePt T N_T (n + 1))|) := by
  dsimp only
  let δ : ℝ := 1 / 4
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ c2Bump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOpNonlocalInterface δ γ_δ c2Bump x
  have hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) :=
    (contDiff_c2Bump.comp contDiff_fst).contDiffOn
  have hzero_left : ∀ y ≤ 1 / 2, c2Bump y = 0 := fun _ hy ↦ c2Bump_zero_left hy
  have hu_sol : IsQNLSolution δ T γ_δ u f c2Bump := by
    refine ⟨?_, fun _ _ ↦ rfl, ?_⟩
    · intro x _ t _
      have heq : qnlOp δ γ_δ c2Bump x = qnlOpNonlocalInterface δ γ_δ c2Bump x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact c2Bump_qnlOp_zero_eq
        · exact (qnlOpNonlocalInterface_eq_qnlOp_of_ne_zero δ γ_δ c2Bump hx0).symm
      simpa [u, f, heq] using hasDerivAt_const t (c2Bump x)
    · intro _ _
      exact ⟨fun x hx ↦ c2Bump_zero_left (by linarith [hx.2]), by simp [u, c2Bump_def]⟩
  refine ⟨hu_cd, hu_sol, fun C hC ↦ ?_⟩
  let k : ℕ := Nat.ceil ((4 * C) ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_lt : (4 * C) ^ 2 < (k : ℝ) := by
    have hle : (4 * C) ^ 2 ≤ (Nat.ceil ((4 * C) ^ 2) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil ((4 * C) ^ 2) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  let N : ℕ := 4 * k
  let r : ℕ := k
  let N_T : ℕ := 64 * k ^ 2
  let i : ℤ := 6 * (k : ℤ)
  have hN : 1 ≤ N := by omega
  have hr : 1 ≤ r := hk1
  have hrN : r ≤ N := by omega
  have hNT : 1 ≤ N_T := Nat.mul_pos (by decide) (pow_pos hk1 2)
  have hhor : horizon N r = δ := by
    rw [horizon_def, Δx_def]
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    dsimp only [N, r, δ]
    push_cast
    field_simp [hk0]
  have hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 := by
    rw [Δt_def, Δx_def]
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    dsimp only [T, N_T, N]
    push_cast
    field_simp [hk0]
    norm_num
  have hi_mem : i ∈ interiorIdx N := by rw [mem_interiorIdx]; omega
  have hi_gt : (N : ℤ) + r < i := by dsimp only [N, r, i]; omega
  have hgrid : gridPt N i = 1 / 2 := by
    rw [gridPt_apply, Δx_def]
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    dsimp only [N, i]
    push_cast
    field_simp [hk0]
    norm_num
  have hdx : 0 < Δx N := Δx_pos hN
  have hdx_le : Δx N ≤ 1 / 4 := by
    rw [Δx_def]
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [show (N : ℝ) = 4 * k by dsimp only [N]; push_cast; ring, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hdisc : discreteQNLOp N r γ_δ (fun m ↦ c2Bump (gridPt N m)) i =
      Real.sqrt (Δx N) * (1 / 2 - Δx N) := by
    rw [discreteQNLOp_of_gt N r γ_δ _ hi_gt]
    have hp : gridPt N (i + 1) = 1 / 2 + Δx N := by
      have hshift : gridPt N (i + 1) = gridPt N i + Δx N := by
        rw [gridPt_apply, gridPt_apply]; push_cast; ring
      rw [hshift, hgrid]
    have hm : gridPt N (i - 1) = 1 / 2 - Δx N := by
      have hshift : gridPt N (i - 1) = gridPt N i - Δx N := by
        rw [gridPt_apply, gridPt_apply]; push_cast; ring
      rw [hshift, hgrid]
    rw [hgrid, hp, hm, hzero_left (1 / 2) le_rfl, hzero_left (1 / 2 - Δx N) (by linarith)]
    have hc2_p : c2Bump (1 / 2 + Δx N) =
        (Δx N) ^ 2 * Real.sqrt (Δx N) * (1 / 2 - Δx N) := by
      rw [c2Bump_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 1 / 2 ≤ 1 / 2 + Δx N) h]
      ring_nf
    rw [hc2_p]
    field_simp [hdx.ne']
    ring
  have hf_val : f (gridPt N i) (timePt T N_T 0) = 0 := by
    dsimp only [f]
    rw [hgrid, qnlOpNonlocalInterface_of_gt δ γ_δ c2Bump (by norm_num) (by norm_num [δ]),
      c2Bump_iteratedDeriv_two_at_half, neg_zero]
  have hdt_pos : 0 < Δt T N_T := Δt_pos (by norm_num [T]) hNT
  have hdt_le_dx : Δt T N_T ≤ Δx N := by
    have : Δt T N_T = (1 / 4) * (Δx N) ^ 2 := by
      rw [Δt_def, Δx_def]; dsimp only [T, N_T, N]; push_cast
      have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
      field_simp [hk0]; norm_num
    nlinarith [hdx, hdx_le]
  have hsqrt_gt : 2 * C * Δx N < (1 / 4 : ℝ) * Real.sqrt (Δx N) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_dx : Real.sqrt (Δx N) = 1 / (2 * Real.sqrt k) := by
      rw [Δx_def]; dsimp only [N]; push_cast
      rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num), hsqrt4]
    have h4C : 4 * C < Real.sqrt k := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * C)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hk_lt
    have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
    have hdx_eq : Δx N = 1 / (4 * (Real.sqrt k) ^ 2) := by
      rw [Δx_def, Real.sq_sqrt (Nat.cast_nonneg k)]; dsimp only [N]; push_cast; ring
    rw [hsqrt_dx, hdx_eq, ← sub_pos]
    have hfac : (1 / 4 : ℝ) * (1 / (2 * Real.sqrt k)) - 2 * C * (1 / (4 * (Real.sqrt k) ^ 2)) =
        (Real.sqrt k - 4 * C) / (8 * (Real.sqrt k) ^ 2) := by
      field_simp [hsqrt_k_pos.ne']
      ring
    rw [hfac]
    exact div_pos (sub_pos.mpr h4C) (by positivity)
  refine ⟨N, r, N_T, i, 0, hN, hr, hrN, hNT, hhor, hcfl, hi_mem, hNT, ?_⟩
  have herr_eq :
      |u (gridPt N i) (timePt T N_T 0) + Δt T N_T *
          (discreteQNLOp N r γ_δ (fun m ↦ u (gridPt N m) (timePt T N_T 0)) i +
            f (gridPt N i) (timePt T N_T 0)) -
        u (gridPt N i) (timePt T N_T (0 + 1))| =
      Δt T N_T * (Real.sqrt (Δx N) * (1 / 2 - Δx N)) := by
    dsimp only [u]
    rw [hf_val, hdisc, add_zero]
    rw [show c2Bump (gridPt N i) + Δt T N_T * (Real.sqrt (Δx N) * (1 / 2 - Δx N)) -
          c2Bump (gridPt N i) =
        Δt T N_T * (Real.sqrt (Δx N) * (1 / 2 - Δx N)) by ring,
      abs_of_nonneg (mul_nonneg hdt_pos.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))]
  rw [herr_eq]
  calc
    C * Δt T N_T * (Δx N + Δt T N_T)
      ≤ C * Δt T N_T * (2 * Δx N) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le hdt_pos.le)
    _ = Δt T N_T * (2 * C * Δx N) := by ring
    _ < Δt T N_T * ((1 / 4) * Real.sqrt (Δx N)) := mul_lt_mul_of_pos_left hsqrt_gt hdt_pos
    _ ≤ Δt T N_T * (Real.sqrt (Δx N) * (1 / 2 - Δx N)) := by
          refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
          nlinarith [Real.sqrt_nonneg (Δx N), hdx_le]

end NLKerAndInterface

/-! ### 2. Static DMP and CFL Parameter Counterexamples -/

section StaticDMPAndCFL

/-- Affine non-constant subharmonic witness showing weak static DMP does not imply constancy:
for `N = 4`, `r = 2`, `γ = constKernelProfile`, the non-constant grid function `v k = (k : ℝ)`
satisfies `(-L v)_j = 0 ≤ 0` for all `j ∈ interiorIdx N` (for both `discreteQNLOp` and
`discreteQNLOpSec4`) and `max_I v = max_{I_B} v`, yet `v` is non-constant on `I`. -/
theorem erratum_static_dmp_nonconst_subharmonic :
    let N : ℕ := 4
    let r : ℕ := 2
    let γ_δ := rescaledKernel (horizon N r) constKernelProfile
    let v : ℤ → ℝ := fun k ↦ (k : ℝ)
    (∀ j ∈ interiorIdx N, -discreteQNLOp N r γ_δ v j ≤ 0) ∧
      (∀ j ∈ interiorIdx N, -discreteQNLOpSec4 N r γ_δ v j ≤ 0) ∧
      (totalIdx N r).sup' (nonempty_totalIdx N r) v =
        (bdryIdx N r).sup' (nonempty_bdryIdx N r) v ∧
      ∃ a ∈ totalIdx N r, ∃ b ∈ totalIdx N r, v a ≠ v b := by
  dsimp only
  let N : ℕ := 4
  let r : ℕ := 2
  let γ_δ := rescaledKernel (horizon N r) constKernelProfile
  let v : ℤ → ℝ := fun k ↦ (k : ℝ)
  have hvanish_nl : ∀ {j : ℤ}, j ≤ N → discreteQNLOp N r γ_δ v j = 0 := by
    intro j hj
    rw [discreteQNLOp_of_le N r γ_δ v hj]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ)) = 0 := by
      dsimp only [v]; push_cast; ring
    rw [h0, zero_div, zero_mul]
  have hvanish_tr : ∀ {j : ℤ}, (N : ℤ) < j → j ≤ (N : ℤ) + r →
      ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
          (v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1)) /
            (2 * ((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k -
        ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
          (v (j + (k : ℤ) - 1) - v (j - (k : ℤ) + 1)) /
            (2 * ((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k +
        (∫ s in (gridPt N j)..(horizon N r), s * γ_δ s) * ((v (j + 1) - v j) / Δx N) +
        ((∫ s in (0 : ℝ)..(gridPt N j), s ^ 2 * γ_δ s) +
            gridPt N j * ∫ s in (gridPt N j)..(horizon N r), s * γ_δ s) *
            ((v (j + 1) - 2 * v j + v (j - 1)) / (Δx N) ^ 2) = 0 := by
    intro j hj1 hj2
    have hsum1 : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
        (v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1)) /
          (2 * ((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 : v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1) = 0 := by
        dsimp only [v]; push_cast; ring
      rw [h0, zero_div, zero_mul]
    have hsum2 : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
        (v (j + (k : ℤ) - 1) - v (j - (k : ℤ) + 1)) /
          (2 * ((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k =
        (∑ k ∈ Finset.Icc ((j - N).toNat + 1) r, weight1 N γ_δ k) / Δx N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge2 : (2 : ℕ) ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hkm1 : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
        linarith
      have hdx0 : Δx N ≠ 0 := Δx_ne_zero (by norm_num [N])
      have hnum : v (j + (k : ℤ) - 1) - v (j - (k : ℤ) + 1) = 2 * ((k : ℝ) - 1) := by
        dsimp only [v]; push_cast; ring
      rw [hnum]
      field_simp [hkm1, hdx0]
    have hw_sum : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r, weight1 N γ_δ k =
        ∫ s in (gridPt N j)..(horizon N r), s * γ_δ s :=
      sum_weight1_eq_integral_gridPt_horizon isQNLProfile_constKernelProfile (by norm_num [N])
        (by norm_num [r]) hj1.le hj2
    have hd1 : v (j + 1) - v j = 1 := by dsimp only [v]; push_cast; ring
    have hd2 : v (j + 1) - 2 * v j + v (j - 1) = 0 := by dsimp only [v]; push_cast; ring
    rw [hsum1, hsum2, hw_sum, hd1, hd2, one_div, zero_div, mul_zero, add_zero]
    ring
  have hzero_op : ∀ j ∈ interiorIdx N, discreteQNLOp N r γ_δ v j = 0 := fun j _ ↦ by
    by_cases hjN : j ≤ N
    · exact hvanish_nl hjN
    · by_cases hjr : j ≤ (N : ℤ) + r
      · rw [discreteQNLOp_of_gt_of_le N r γ_δ v (not_le.mp hjN) hjr]
        exact hvanish_tr (not_le.mp hjN) hjr
      · rw [discreteQNLOp_of_gt N r γ_δ v (not_le.mp hjr)]
        have h0 : v (j + 1) - 2 * v j + v (j - 1) = 0 := by dsimp only [v]; push_cast; ring
        rw [h0, zero_div]
  have hzero_op4 : ∀ j ∈ interiorIdx N, discreteQNLOpSec4 N r γ_δ v j = 0 := fun j hj ↦ by
    by_cases hjN : j ≤ N
    · simpa [discreteQNLOpSec4_of_le, discreteQNLOp_of_le, hjN] using hvanish_nl hjN
    · by_cases hjr : j ≤ (N : ℤ) + r
      · rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ v (not_le.mp hjN) hjr]
        have hsum1 : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
            (v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1)) /
              (2 * (((k : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ k = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h0 : v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1) = 0 := by
            dsimp only [v]; push_cast; ring
          rw [h0, zero_div, zero_mul]
        have htr := hvanish_tr (not_le.mp hjN) hjr
        have hsum0 : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
            (v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1)) /
              (2 * ((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h0 : v (j + (k : ℤ) - 1) - 2 * v j + v (j - (k : ℤ) + 1) = 0 := by
            dsimp only [v]; push_cast; ring
          rw [h0, zero_div, zero_mul]
        linarith
      · rw [discreteQNLOpSec4_of_gt N r γ_δ v (not_le.mp hjr)]
        have h0 : v (j + 1) - 2 * v j + v (j - 1) = 0 := by dsimp only [v]; push_cast; ring
        rw [h0, zero_div]
  refine ⟨fun j hj ↦ by rw [hzero_op j hj, neg_zero],
    fun j hj ↦ by rw [hzero_op4 j hj, neg_zero], ?_, ?_⟩
  · exact discreteQNLOp_static_dmp_eq (by norm_num [r]) (by norm_num [r, N])
      isQNLProfile_constKernelProfile fun j hj ↦ by rw [hzero_op j hj, neg_zero]
  · refine ⟨0, by simp [mem_totalIdx, mem_bdryIdx],
      1, by simp [mem_totalIdx, mem_interiorIdx], by norm_num [v]⟩

private lemma isQNLProfile_gammaHalf :
    IsQNLProfile (fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) (1 / 2) then 24 else 0) where
  nonneg s := by split_ifs <;> norm_num
  antitoneOn x hx y hy hxy := by
    dsimp only
    split_ifs with hy' hx'
    · exact le_rfl
    · exact absurd ⟨hx.1.le, hxy.trans hy'.2⟩ hx'
    · norm_num
    · exact le_rfl
  support_subset s hs := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.trans (by norm_num)⟩ hs]
  moment_one_integrable := by
    have hsub : EqOn (fun s ↦ s * if s ∈ Icc (0 : ℝ) (1 / 2) then 24 else 0)
        (Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun s ↦ 24 * s)) (Ioc (0 : ℝ) 1) := by
      intro s _; dsimp only
      by_cases hmem : s ∈ Icc (0 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]; ring
      · rw [Set.indicator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmem,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmem, mul_zero]
    have hind : IntegrableOn (Set.indicator (Icc (0 : ℝ) (1 / 2)) (fun s : ℝ ↦ 24 * s))
        (Ioc (0 : ℝ) 1) volume :=
      (((by fun_prop : ContinuousOn (fun s : ℝ ↦ 24 * s) (Icc (0 : ℝ) (1 / 2))).integrableOn_Icc
        ).integrable_indicator measurableSet_Icc).integrableOn
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hind.congr_fun hsub.symm measurableSet_Ioc)
  moment_two_integral := by
    let γ_half : ℝ → ℝ := fun s ↦ if s ∈ Icc (0 : ℝ) (1 / 2) then 24 else 0
    have h1 : ∫ s in (0 : ℝ)..1, s ^ 2 * γ_half s =
        (∫ s in (0 : ℝ)..(1 / 2), s ^ 2 * γ_half s) +
          ∫ s in (1 / 2 : ℝ)..1, s ^ 2 * γ_half s := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine (by fun_prop : ContinuousOn (fun s : ℝ ↦ 24 * s ^ 2)
            (uIcc 0 (1 / 2))).intervalIntegrable.congr fun s hs ↦ ?_
        rw [uIoc_of_le (by norm_num)] at hs
        have hmem : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.1.le, hs.2⟩
        dsimp only [γ_half]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]; ring
      · have hzero : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦ s ^ 2 * γ_half s)
            (uIoc (1 / 2) 1) := fun s hs ↦ by
          rw [uIoc_of_le (by norm_num)] at hs
          have hnot : s ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ (not_le.mpr hs.1) h.2
          dsimp only [γ_half]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
        exact (intervalIntegrable_const (c := 0)).congr hzero
    have ha : ∫ s in (0 : ℝ)..(1 / 2), s ^ 2 * γ_half s = 1 := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / 2), s ^ 2 * γ_half s =
          ∫ s in (0 : ℝ)..(1 / 2), (24 : ℝ) * s ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hs
        dsimp only [γ_half]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; norm_num
    have hb : ∫ s in (1 / 2 : ℝ)..1, s ^ 2 * γ_half s = 0 := by
      have hcongr : ∫ s in (1 / 2 : ℝ)..1, s ^ 2 * γ_half s = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le (by norm_num)] at hs
        have hnot : s ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ (not_le.mpr hs.1) h.2
        dsimp only [γ_half]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h1, ha, hb, add_zero]

/-- Compactly supported zero-tail kernel witness showing that an interior maximizer of a
subharmonic grid function (`(-L v)_j ≤ 0`) need not force constancy across `totalIdx` without strict
positivity of all subinterval weights `weight2`:
for `γ_half s = if s ∈ Icc 0 (1 / 2) then 24 else 0` (`IsQNLProfile`) and `N = 2`, `r = 2`, the
grid function `v k = if k = -1 then -1 else 0` attains its global maximum `0` on `totalIdx 2 2` at
`j₀ = 1 ∈ interiorIdx 2` while `v (-1) = -1 ≠ 0 = v 0`. -/
theorem erratum_static_dmp_zero_tail_interior_max :
    let γ_half : ℝ → ℝ := fun s ↦ if s ∈ Icc (0 : ℝ) (1 / 2) then 24 else 0
    let N : ℕ := 2
    let r : ℕ := 2
    let γ_δ := rescaledKernel (horizon N r) γ_half
    let v : ℤ → ℝ := fun k ↦ if k = -1 then -1 else 0
    IsQNLProfile γ_half ∧
      (∀ j ∈ interiorIdx N, -discreteQNLOp N r γ_δ v j ≤ 0) ∧
      (∀ j ∈ interiorIdx N, -discreteQNLOpSec4 N r γ_δ v j ≤ 0) ∧
      (1 : ℤ) ∈ interiorIdx N ∧
      v 1 = (totalIdx N r).sup' (nonempty_totalIdx N r) v ∧
      v (-1) ≠ v 0 := by
  dsimp only
  let γ_half : ℝ → ℝ := fun s ↦ if s ∈ Icc (0 : ℝ) (1 / 2) then 24 else 0
  let N : ℕ := 2
  let r : ℕ := 2
  let γ_δ := rescaledKernel (horizon N r) γ_half
  let v : ℤ → ℝ := fun k ↦ if k = -1 then -1 else 0
  have hhor : horizon N r = 1 := by simp [N, r, horizon_def, Δx_def]
  have hker_zero : ∀ {s : ℝ}, 1 / 2 < s → γ_δ s = 0 := fun {s} hs ↦ by
    dsimp only [γ_δ]
    rw [hhor, rescaledKernel_apply, inv_one, one_pow, one_mul, abs_of_pos (by linarith), div_one]
    have hnot : s ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ (not_le.mpr hs) h.2
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have htail_zero : ∀ p : ℕ, ∫ s in (1 / 2 : ℝ)..1, s ^ p * γ_δ s = 0 := fun p ↦ by
    have hcongr : ∫ s in (1 / 2 : ℝ)..1, s ^ p * γ_δ s = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at hs; rw [hker_zero hs.1, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hw1_2 : weight1 N γ_δ 2 = 0 := by
    rw [weight1_def, (show (((2 - 1 : ℕ) : ℝ) * Δx N) = 1 / 2 by simp [N, Δx_def]),
      (show ((2 : ℕ) : ℝ) * Δx N = 1 by simp [N, Δx_def])]
    simpa only [pow_one] using htail_zero 1
  have hw2_2 : weight2 N γ_δ 2 = 0 := by
    rw [weight2_def, (show (((2 - 1 : ℕ) : ℝ) * Δx N) = 1 / 2 by simp [N, Δx_def]),
      (show ((2 : ℕ) : ℝ) * Δx N = 1 by simp [N, Δx_def]), htail_zero 2]
  have htail3 : ∫ s in (gridPt N 3)..(horizon N r), s * γ_δ s = 0 := by
    rw [hhor, (show gridPt N 3 = 1 / 2 by simp [N, gridPt_apply, Δx_def])]
    simpa only [pow_one] using htail_zero 1
  have hv0 : ∀ k : ℤ, k ≠ -1 → v k = 0 := fun k hk ↦ by dsimp only [v]; simp [hk]
  have hop1 : discreteQNLOp N r γ_δ v 1 = 0 := by
    rw [discreteQNLOp_of_le N r γ_δ v (by decide)]
    have hS : Finset.Icc 1 r = {1, 2} := by decide
    rw [hS, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub]
    rw [hv0 2 (by decide), hv0 1 (by decide), hv0 0 (by decide), hw2_2]; norm_num
  have hop2 : discreteQNLOp N r γ_δ v 2 = 0 := by
    rw [discreteQNLOp_of_le N r γ_δ v (by decide)]
    have hS : Finset.Icc 1 r = {1, 2} := by decide
    rw [hS, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub]
    rw [hv0 3 (by decide), hv0 2 (by decide), hv0 1 (by decide),
      hv0 4 (by decide), hv0 0 (by decide)]; norm_num
  have hop3 : discreteQNLOp N r γ_δ v 3 = 0 := by
    rw [discreteQNLOp_of_gt_of_le N r γ_δ v (by decide) (by decide)]
    have hS : Finset.Icc ((3 - (N : ℤ)).toNat + 1) r = {2} := by decide
    rw [hS, Finset.sum_singleton, Finset.sum_singleton, hw1_2, htail3]
    simp only [Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub]
    rw [hv0 4 (by decide), hv0 3 (by decide), hv0 2 (by decide)]; norm_num
  have hop4_3 : discreteQNLOpSec4 N r γ_δ v 3 = 0 := by
    rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ v (by decide) (by decide)]
    have hS : Finset.Icc ((3 - (N : ℤ)).toNat + 1) r = {2} := by decide
    rw [hS, Finset.sum_singleton, Finset.sum_singleton, hw2_2, hw1_2, htail3]
    simp only [Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub]
    rw [hv0 4 (by decide), hv0 3 (by decide), hv0 2 (by decide)]; norm_num
  have hzero : ∀ j ∈ interiorIdx N, discreteQNLOp N r γ_δ v j = 0 := fun j hj ↦ by
    simp only [mem_interiorIdx, N] at hj
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  have hzero4 : ∀ j ∈ interiorIdx N, discreteQNLOpSec4 N r γ_δ v j = 0 := fun j hj ↦ by
    simp only [mem_interiorIdx, N] at hj
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [discreteQNLOpSec4_of_le, discreteQNLOp_of_le, N] using hop1
    · simpa [discreteQNLOpSec4_of_le, discreteQNLOp_of_le, N] using hop2
    · exact hop4_3
  have hsup : (totalIdx N r).sup' (nonempty_totalIdx N r) v = 0 := by
    refine le_antisymm (Finset.sup'_le _ v fun k _ ↦ by dsimp only [v]; split_ifs <;> norm_num) ?_
    exact le_trans (by norm_num [v])
      (Finset.le_sup' v (b := (1 : ℤ)) (by simp [N, mem_totalIdx, mem_interiorIdx]))
  refine ⟨isQNLProfile_gammaHalf, fun j hj ↦ by rw [hzero j hj, neg_zero],
    fun j hj ↦ by rw [hzero4 j hj, neg_zero], by simp [mem_interiorIdx],
    by rw [hsup]; norm_num [v], by norm_num [v]⟩

/-- Counterexample refuting `λ₂ = Δx · λ₁`:
for `N = 2`, `N_T = 1`, `T = 1` we have `λ₁ = 2`, `λ₂ = 4`, and
`Δx N * lambda1 N N_T T = 1 ≠ 4 = lambda2 N N_T T` (whereas `λ₁ = Δx · λ₂`). -/
theorem erratum_cfl_lambda_relation :
    let N : ℕ := 2
    let N_T : ℕ := 1
    let T : ℝ := 1
    lambda1 N N_T T = 2 ∧ lambda2 N N_T T = 4 ∧
      lambda2 N N_T T ≠ Δx N * lambda1 N N_T T := by
  dsimp only
  simp [lambda1_def, lambda2_def, Δt_def, Δx_def]
  norm_num

/-- Discrepancy witness between `discreteQNLOp` and `discreteQNLOpSec4` in the transitional region:
for `N = 4`, `r = 2`, `constKernelProfile`, and `v k = if k = 6 then 1 else 0` at
`i = 5 ∈ interiorIdx 4`, `discreteQNLOp` and `discreteQNLOpSec4` differ by `5 / 2 ≠ 0`. -/
theorem erratum_sec2_sec4_operator_mismatch :
    let N : ℕ := 4
    let r : ℕ := 2
    let γ_δ := rescaledKernel (horizon N r) constKernelProfile
    let v : ℤ → ℝ := fun k ↦ if k = 6 then 1 else 0
    (5 : ℤ) ∈ interiorIdx N ∧
      discreteQNLOpSec4 N r γ_δ v 5 - discreteQNLOp N r γ_δ v 5 = 5 / 2 ∧
      discreteQNLOp N r γ_δ v 5 ≠ discreteQNLOpSec4 N r γ_δ v 5 := by
  dsimp only
  let N : ℕ := 4
  let r : ℕ := 2
  let γ_δ := rescaledKernel (horizon N r) constKernelProfile
  let v : ℤ → ℝ := fun k ↦ if k = 6 then 1 else 0
  have hhor : horizon N r = 1 / 2 := by simp [N, r, horizon_def, Δx_def]; norm_num
  have hker : ∀ s ∈ Icc (0 : ℝ) (1 / 2), γ_δ s = 24 := fun s hs ↦ by
    dsimp only [γ_δ]; rw [hhor]; exact constKernel_half_eq_24 ⟨by linarith [hs.1], hs.2⟩
  have hbounds : (((2 - 1 : ℕ) : ℝ) * Δx N) = 1 / 4 ∧ ((2 : ℕ) : ℝ) * Δx N = 1 / 2 := by
    simp [N, Δx_def]; norm_num
  have hint : ∀ p : ℕ, ∫ s in (1 / 4 : ℝ)..(1 / 2), s ^ p * γ_δ s =
      ∫ s in (1 / 4 : ℝ)..(1 / 2), (24 : ℝ) * s ^ p := fun p ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [hker s ⟨by linarith [hs.1], hs.2⟩]; ring
  have hw1 : weight1 N γ_δ 2 = 9 / 4 := by
    have h1 := hint 1
    simp only [pow_one] at h1
    rw [weight1_def, hbounds.1, hbounds.2, h1, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hw2 : weight2 N γ_δ 2 = 7 / 8 := by
    rw [weight2_def, hbounds.1, hbounds.2, hint 2, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
  have hdiff : discreteQNLOpSec4 N r γ_δ v 5 - discreteQNLOp N r γ_δ v 5 = 5 / 2 := by
    rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ v (by decide) (by decide),
      discreteQNLOp_of_gt_of_le N r γ_δ v (by decide) (by decide)]
    have hS : Finset.Icc ((5 - (N : ℤ)).toNat + 1) r = {2} := by decide
    have hdx : Δx N = 1 / 4 := by simp [N, Δx_def]
    have hv : v (5 + (2 : ℤ) - 1) = 1 ∧ v 5 = 0 ∧ v (5 - (2 : ℤ) + 1) = 0 := by norm_num [v]
    rw [show ∀ a b c d e : ℝ, (a - b + c + d) - (e - b + c + d) = a - e from fun _ _ _ _ _ ↦
      by ring, hS, Finset.sum_singleton, Finset.sum_singleton, Nat.cast_ofNat,
      hv.1, hv.2.1, hv.2.2, hw2, hw1, hdx]
    norm_num
  refine ⟨by simp [mem_interiorIdx], hdiff, fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff
  norm_num at hdiff

end StaticDMPAndCFL

end Papers.arxiv_2105_00601
