module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.ContinuousTimePsi
public import Papers.arxiv_2111_00409.SteadyStateRKHS
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Continuous-Time Standard Kernels: Closed-Form `ν`, `ν̄`, Representer `φ₀`, and Squared Norms

Closed-form double-integral functions `ν(x, y)` and half-line integrals `ν̄(x)` for the
continuous-time TC, DC, and SS kernels, limits `ν(x, y) → ν̄(x) → ‖φ₀‖²`, pointwise evaluations
`dcRepCT_apply_kernel*CT`, repaired steady-state squared RKHS norms `‖dcRepCT hcont hk‖²`
(including `γ = 1` for DC), and genuine `ScalarRKHS (restrictKernelIci ...)` counterexamples for
Section V-B and Appendices A-K, A-M, and A-N of Mohammad Khosravi and Roy S. Smith,
*"Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain"*
(`arXiv:2111.00409v2`), under standard Lean axioms.

## Source correspondence

* `sec_05_SettingUpOptimization.tex`, `\label{thm:phi_0t_CT}` (lines 192–225), and
  `sec_99_Appendix.tex`, `\label{sec:appendix_proof_phi_0t_CT}` (lines 909–922):
  `dcRepCT_apply_kernelTCCT`, `dcRepCT_apply_kernelDCCT`, `dcRepCT_apply_kernelSSCT`.
* `sec_05_SettingUpOptimization.tex`, `\label{thm:nu_TC_DC_SS}` (lines 403–478), and
  `sec_99_Appendix.tex`, `\label{sec:appendix_proof_nu_TC_DC_SS}` (lines 1041–1148): Section 1.
* `sec_05_SettingUpOptimization.tex`, `\label{thm:norm_phi_0_CT}` (lines 484–496), and
  `sec_99_Appendix.tex`, `\label{sec:appendix_proof_norm_phi_0_CT}` (lines 1151–1165):
  Sections 2–3.

## Formalization notes

* **Section V-B (`sec_05_SettingUpOptimization.tex`, lines
  484–496)**: For `k_{DC}`, the printed formula writes `2 (ln α · ln(α γ))⁻²`, whereas
  integrating `ν_{DC}(x, y)` as `x, y → ∞` yields `2 / (ln α · ln(α γ))` (`1 ≠ 1 / 2` at
  `α = γ = e⁻¹`, witnessed in `erratum_norm_phi_0_CT_dc`). For `k_{SS}`, the printed formula
  writes `7 (27 ln α)⁻²`, whereas integrating `ν_{SS}(x, y)` yields `(7 / 27) / (ln α)²`
  (`7 / 27 ≠ 7 / 729` at `α = e⁻¹`, witnessed in `erratum_norm_phi_0_CT_ss`).
-/

public section

namespace Papers.arxiv_2111_00409

open scoped BigOperators Interval Topology
open MeasureTheory Filter Set

/-! ### Section 1: Closed-Form `ν` and `ν̄` for Standard Continuous-Time Kernels -/

section ClosedFormNuCT

/-- Closed-form double integral `ν_{TC}(x, y)` on `[0, x] × [0, y]`. -/
noncomputable def nuTCCT (α x y : ℝ) : ℝ :=
  min x y * (α ^ x + α ^ y) / Real.log α + 2 * (1 - α ^ min x y) / Real.log α ^ 2
theorem nuTCCT_def (α : ℝ) : nuTCCT α = fun x y ↦
    min x y * (α ^ x + α ^ y) / Real.log α + 2 * (1 - α ^ min x y) / Real.log α ^ 2 := by rfl
@[simp, grind =] theorem nuTCCT_apply (α x y : ℝ) : nuTCCT α x y =
    min x y * (α ^ x + α ^ y) / Real.log α + 2 * (1 - α ^ min x y) / Real.log α ^ 2 := by rfl
/-- Symmetry `nuTCCT α x y = nuTCCT α y x`. -/
theorem nuTCCT_symm (α x y : ℝ) : nuTCCT α x y = nuTCCT α y x := by
  simp only [nuTCCT_apply, min_comm x y, add_comm (α ^ x) (α ^ y)]

/-- Closed-form half-line integral `ν̄_{TC}(x)` on `[0, x] × [0, ∞)`. -/
noncomputable def barNuTCCT (α x : ℝ) : ℝ :=
  (x * α ^ x * Real.log α + 2 * (1 - α ^ x)) / Real.log α ^ 2
theorem barNuTCCT_def (α : ℝ) :
    barNuTCCT α = fun x ↦ (x * α ^ x * Real.log α + 2 * (1 - α ^ x)) / Real.log α ^ 2 := by rfl
@[simp, grind =] theorem barNuTCCT_apply (α x : ℝ) :
    barNuTCCT α x = (x * α ^ x * Real.log α + 2 * (1 - α ^ x)) / Real.log α ^ 2 := by rfl

/-- Closed-form double integral `ν_{DC}(x, y)` on `[0, x] × [0, y]`, extended continuously at
`γ = 1` via `nuTCCT α x y`. -/
noncomputable def nuDCCT (α γ x y : ℝ) : ℝ :=
  if γ = 1 then nuTCCT α x y
  else
    (1 - γ ^ (-min x y)) * ((α * γ) ^ x + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
      (2 - 2 * α ^ min x y) / (Real.log α * Real.log (α * γ))
theorem nuDCCT_def (α γ : ℝ) : nuDCCT α γ = fun x y ↦
    if γ = 1 then nuTCCT α x y
    else
      (1 - γ ^ (-min x y)) * ((α * γ) ^ x + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ min x y) / (Real.log α * Real.log (α * γ)) := by rfl
theorem nuDCCT_apply (α γ x y : ℝ) : nuDCCT α γ x y =
    if γ = 1 then nuTCCT α x y
    else
      (1 - γ ^ (-min x y)) * ((α * γ) ^ x + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ min x y) / (Real.log α * Real.log (α * γ)) := by rfl
/-- At `γ = 1`, `nuDCCT α 1 x y = nuTCCT α x y`. -/
@[simp, grind =] theorem nuDCCT_one (α x y : ℝ) : nuDCCT α 1 x y = nuTCCT α x y := by
  simp [nuDCCT]
/-- For `γ ≠ 1`, `nuDCCT` takes the non-degenerate DC logarithmic form. -/
theorem nuDCCT_of_ne_one {α γ : ℝ} (hγ1 : γ ≠ 1) (x y : ℝ) : nuDCCT α γ x y =
    (1 - γ ^ (-min x y)) * ((α * γ) ^ x + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
      (2 - 2 * α ^ min x y) / (Real.log α * Real.log (α * γ)) := by
  simp [nuDCCT, hγ1]
/-- Symmetry `nuDCCT α γ x y = nuDCCT α γ y x`. -/
theorem nuDCCT_symm (α γ x y : ℝ) : nuDCCT α γ x y = nuDCCT α γ y x := by
  by_cases hγ1 : γ = 1
  · subst hγ1; simp only [nuDCCT_one, nuTCCT_symm]
  · simp only [nuDCCT_of_ne_one hγ1, min_comm x y, add_comm ((α * γ) ^ x) ((α * γ) ^ y)]

/-- Closed-form half-line integral `ν̄_{DC}(x)` on `[0, x] × [0, ∞)`, extended continuously at
`γ = 1` via `barNuTCCT α x`. -/
noncomputable def barNuDCCT (α γ x : ℝ) : ℝ :=
  if γ = 1 then barNuTCCT α x
  else
    (α ^ x * γ ^ x - α ^ x) / (Real.log γ * Real.log (α * γ)) +
      (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ))
theorem barNuDCCT_def (α γ : ℝ) : barNuDCCT α γ = fun x ↦
    if γ = 1 then barNuTCCT α x
    else
      (α ^ x * γ ^ x - α ^ x) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) := by rfl
theorem barNuDCCT_apply (α γ x : ℝ) : barNuDCCT α γ x =
    if γ = 1 then barNuTCCT α x
    else
      (α ^ x * γ ^ x - α ^ x) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) := by rfl
/-- At `γ = 1`, `barNuDCCT α 1 x = barNuTCCT α x`. -/
@[simp, grind =] theorem barNuDCCT_one (α x : ℝ) : barNuDCCT α 1 x = barNuTCCT α x := by
  simp [barNuDCCT]
/-- For `γ ≠ 1`, `barNuDCCT` takes the non-degenerate DC logarithmic form. -/
theorem barNuDCCT_of_ne_one {α γ : ℝ} (hγ1 : γ ≠ 1) (x : ℝ) : barNuDCCT α γ x =
    (α ^ x * γ ^ x - α ^ x) / (Real.log γ * Real.log (α * γ)) +
      (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) := by
  simp [barNuDCCT, hγ1]

/-- Closed-form double integral `ν_{SS}(x, y)` on `[0, x] × [0, y]`. -/
noncomputable def nuSSCT (α x y : ℝ) : ℝ :=
  (α ^ min x y - 1) * (α ^ (2 * x) + α ^ (2 * y)) / (2 * Real.log α ^ 2) -
    min x y * (α ^ (3 * x) + α ^ (3 * y)) / (9 * Real.log α) +
    (7 - 7 * α ^ (3 * min x y)) / (27 * Real.log α ^ 2)
theorem nuSSCT_def (α : ℝ) : nuSSCT α = fun x y ↦
    (α ^ min x y - 1) * (α ^ (2 * x) + α ^ (2 * y)) / (2 * Real.log α ^ 2) -
      min x y * (α ^ (3 * x) + α ^ (3 * y)) / (9 * Real.log α) +
      (7 - 7 * α ^ (3 * min x y)) / (27 * Real.log α ^ 2) := by rfl
@[simp, grind =] theorem nuSSCT_apply (α x y : ℝ) : nuSSCT α x y =
    (α ^ min x y - 1) * (α ^ (2 * x) + α ^ (2 * y)) / (2 * Real.log α ^ 2) -
      min x y * (α ^ (3 * x) + α ^ (3 * y)) / (9 * Real.log α) +
      (7 - 7 * α ^ (3 * min x y)) / (27 * Real.log α ^ 2) := by rfl
/-- Symmetry `nuSSCT α x y = nuSSCT α y x`. -/
theorem nuSSCT_symm (α x y : ℝ) : nuSSCT α x y = nuSSCT α y x := by
  simp only [nuSSCT_apply, min_comm x y, add_comm (α ^ (2 * x)) (α ^ (2 * y)),
    add_comm (α ^ (3 * x)) (α ^ (3 * y))]

/-- Closed-form half-line integral `ν̄_{SS}(x)` on `[0, x] × [0, ∞)`. -/
noncomputable def barNuSSCT (α x : ℝ) : ℝ :=
  (14 - 27 * α ^ (2 * x) + 13 * α ^ (3 * x)) / (54 * Real.log α ^ 2) -
    x * α ^ (3 * x) / (9 * Real.log α)
theorem barNuSSCT_def (α : ℝ) : barNuSSCT α = fun x ↦
    (14 - 27 * α ^ (2 * x) + 13 * α ^ (3 * x)) / (54 * Real.log α ^ 2) -
      x * α ^ (3 * x) / (9 * Real.log α) := by rfl
@[simp, grind =] theorem barNuSSCT_apply (α x : ℝ) : barNuSSCT α x =
    (14 - 27 * α ^ (2 * x) + 13 * α ^ (3 * x)) / (54 * Real.log α ^ 2) -
      x * α ^ (3 * x) / (9 * Real.log α) := by rfl

private lemma mul_gamma_lt_one_ct {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : γ < α ^ (-(1 / 2 : ℝ))) : α * γ < 1 := by
  calc
    α * γ < α * α ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_left hγ hα0
    _ = α ^ (1 / 2 : ℝ) := by rw [← Real.rpow_one_add' hα0.le (by norm_num)]; norm_num
    _ < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)

private lemma intervalIntegral_swap_of_continuous {k : ℝ → ℝ → ℝ}
    (hk_cont : Continuous (Function.uncurry k)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t) =
      ∫ t in (0 : ℝ)..y, ∫ s in (0 : ℝ)..x, k s t := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) y)
  have hint_prod : Integrable (Function.uncurry k)
      ((volume.restrict (Set.uIoc (0 : ℝ) x)).prod μ) := by
    have hI : IntegrableOn (Function.uncurry k) (Set.Ioc (0 : ℝ) x ×ˢ Set.Ioc (0 : ℝ) y) volume :=
      (hk_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    rwa [Set.uIoc_of_le hx]
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := (0 : ℝ)) (b := x) (μ := μ)
    hint_prod
  have hlhs : (∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t) =
      ∫ s in (0 : ℝ)..x, ∫ t, k s t ∂μ :=
    intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_of_le hy
  exact hlhs.trans (hswap.trans (intervalIntegral.integral_of_le hy).symm)

private lemma integral_integral_of_le_of_symm {k nu : ℝ → ℝ → ℝ}
    (hk_cont : Continuous (Function.uncurry k)) (hk_symm : ∀ s t, k s t = k t s)
    (hnu_symm : ∀ x y, nu x y = nu y x)
    (hle : ∀ x y, 0 ≤ x → x ≤ y → ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t = nu x y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t = nu x y := by
  rcases le_total x y with hxy | hyx
  · exact hle x y hx hxy
  · rw [intervalIntegral_swap_of_continuous hk_cont hx hy,
      intervalIntegral.integral_congr fun _ _ ↦
        intervalIntegral.integral_congr fun s _ ↦ hk_symm s _,
      hle y x hy hyx, hnu_symm]

private lemma intervalIntegral_of_eqOn_hasDerivAt {g f F : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (heq : ∀ s, 0 ≤ s → s ≤ x → g s = f s) (hderiv : ∀ s, HasDerivAt F (f s) s)
    (hcont : Continuous f) : ∫ s in (0 : ℝ)..x, g s = F x - F 0 := by
  have hcongr : Set.EqOn g f (Set.uIcc 0 x) :=
    fun s hs ↦ by rw [Set.uIcc_of_le hx] at hs; exact heq s hs.1 hs.2
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable 0 x)]

private lemma hasDerivAt_rpow_std {c : ℝ} (hc0 : 0 < c) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c ^ x) (c ^ s * Real.log c) s :=
  (Real.hasStrictDerivAt_const_rpow hc0 s).hasDerivAt

private lemma hasDerivAt_rpow_mul {c : ℝ} (hc0 : 0 < c) (m s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c ^ (m * x)) (c ^ (m * s) * (m * Real.log c)) s :=
  HasDerivAt.congr_deriv ((hasDerivAt_rpow_std hc0 (m * s)).comp s
    ((hasDerivAt_id' s).const_mul m)) (by ring)

private lemma integral_integral_kernelTCCT_eq_nuTCCT_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelTCCT α s t = nuTCCT α x y := by
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u ↦ u * (α ^ u + α ^ y) / Real.log α + 2 * (1 - α ^ u) / Real.log α ^ 2)
      (s * α ^ s + (α ^ y - α ^ s) / Real.log α) s := fun s ↦
    ((((hasDerivAt_id' s).mul ((hasDerivAt_rpow_std hα0 s).add_const (α ^ y))).div_const _).add
      (((hasDerivAt_rpow_std hα0 s).const_sub 1).const_mul 2 |>.div_const _)).congr_deriv
      (by field_simp [hlog]; ring)
  have hinner : ∀ s, 0 ≤ s → s ≤ x →
      ∫ t in (0 : ℝ)..y, kernelTCCT α s t = s * α ^ s + (α ^ y - α ^ s) / Real.log α := by
    intro s hs0 hsx
    have hpsi := psiKernel_kernelTCCT (t := s) hα0 hα1 (hx.trans hxy)
    rwa [psiKernel_apply, psiTCCT_apply, etaClamp_apply, max_eq_left hs0,
      min_eq_left (hsx.trans hxy), sub_zero] at hpsi
  rw [intervalIntegral_of_eqOn_hasDerivAt hx hinner hderiv (by fun_prop)]
  simp [nuTCCT_apply, min_eq_left hxy]

/-- Theorem `\label{thm:nu_TC_DC_SS}` (i), double integral on `[0, x] × [0, y]`. -/
theorem integral_integral_kernelTCCT_eq_nuTCCT {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelTCCT α s t = nuTCCT α x y :=
  integral_integral_of_le_of_symm (continuous_uncurry_kernelTCCT hα0) (kernelTCCT_symm α)
    (nuTCCT_symm α) (fun _ _ ↦ integral_integral_kernelTCCT_eq_nuTCCT_le hα0 hα1) hx hy

private lemma integral_integral_kernelDCCT_eq_nuDCCT_le {α γ x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (hγ1 : γ ≠ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelDCCT α γ s t = nuDCCT α γ x y := by
  have hαγ0 : 0 < α * γ := mul_pos hα0 hγ0
  have hlogα : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  have hlogγ : Real.log γ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hγ0 hγ1
  have hlogαγ : Real.log (α * γ) ≠ 0 := (Real.log_neg hαγ0 (mul_gamma_lt_one_ct hα0 hα1 hγ)).ne
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u ↦ (1 - γ ^ (-u)) * ((α * γ) ^ u + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ u) / (Real.log α * Real.log (α * γ)))
      ((1 - γ ^ (-s)) / Real.log γ * (α * γ) ^ s +
        ((α * γ) ^ y - (α * γ) ^ s) / Real.log (α * γ) * γ ^ (-s)) s := fun s ↦ by
    have hγs : γ ^ s ≠ 0 := (Real.rpow_pos_of_pos hγ0 s).ne'
    have hγ_neg : HasDerivAt (fun x : ℝ ↦ γ ^ (-x)) (γ ^ (-s) * Real.log γ * -1) s :=
      (hasDerivAt_rpow_std hγ0 (-s)).comp s (hasDerivAt_id' s).neg
    have h1 := (hγ_neg.const_sub 1).mul ((hasDerivAt_rpow_std hαγ0 s).add_const ((α * γ) ^ y))
    have h2 := ((hasDerivAt_rpow_std hα0 s).const_mul 2).const_sub 2
    refine ((h1.div_const _).add (h2.div_const _)).congr_deriv ?_
    rw [Real.rpow_neg hγ0.le s, Real.mul_rpow hα0.le hγ0.le]
    rw [Real.log_mul hα0.ne' hγ0.ne'] at hlogαγ ⊢; field_simp [hlogα, hlogγ, hlogαγ, hγs]; ring
  have hinner : ∀ s, 0 ≤ s → s ≤ x → ∫ t in (0 : ℝ)..y, kernelDCCT α γ s t =
      (1 - γ ^ (-s)) / Real.log γ * (α * γ) ^ s +
        ((α * γ) ^ y - (α * γ) ^ s) / Real.log (α * γ) * γ ^ (-s) := fun s hs0 hsx ↦ by
    have hpsi := psiKernel_kernelDCCT (t := s) hα0 hα1 hγ0 hγ (hx.trans hxy)
    rwa [psiKernel_apply, psiDCCT_of_ne_one hγ1, etaClamp_apply, max_eq_left hs0,
      min_eq_left (hsx.trans hxy), neg_zero, Real.rpow_zero] at hpsi
  rw [intervalIntegral_of_eqOn_hasDerivAt hx hinner hderiv (by fun_prop), nuDCCT_of_ne_one hγ1,
    min_eq_left hxy]
  simp

/-- Theorem `\label{thm:nu_TC_DC_SS}` (ii), double integral on `[0, x] × [0, y]` (for all
admissible `γ`, including `γ = 1`). -/
theorem integral_integral_kernelDCCT_eq_nuDCCT {α γ x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelDCCT α γ s t = nuDCCT α γ x y := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [kernelDCCT_one_eq_kernelTCCT, nuDCCT_one]
    exact integral_integral_kernelTCCT_eq_nuTCCT hα0 hα1 hx hy
  · exact integral_integral_of_le_of_symm (continuous_uncurry_kernelDCCT hα0 hγ0)
      (kernelDCCT_symm α γ) (nuDCCT_symm α γ)
      (fun _ _ ↦ integral_integral_kernelDCCT_eq_nuDCCT_le hα0 hα1 hγ0 hγ hγ1) hx hy

private lemma integral_integral_kernelSSCT_eq_nuSSCT_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelSSCT α s t = nuSSCT α x y := by
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u ↦ (α ^ u - 1) * (α ^ (2 * u) + α ^ (2 * y)) / (2 * Real.log α ^ 2) -
        u * (α ^ (3 * u) + α ^ (3 * y)) / (9 * Real.log α) +
        (7 - 7 * α ^ (3 * u)) / (27 * Real.log α ^ 2))
      ((α ^ s - 1) / Real.log α * α ^ (2 * s) +
        (α ^ (2 * y) - α ^ (2 * s)) / (2 * Real.log α) * α ^ s -
        (1 / 3 : ℝ) * s * α ^ (3 * s) - (α ^ (3 * y) - α ^ (3 * s)) / (9 * Real.log α)) s := by
    intro s
    have h1 := ((hasDerivAt_rpow_std hα0 s).sub_const 1).mul
      ((hasDerivAt_rpow_mul hα0 2 s).add_const (α ^ (2 * y)))
    have h2 := (hasDerivAt_id' s).mul ((hasDerivAt_rpow_mul hα0 3 s).add_const (α ^ (3 * y)))
    have h3 := ((hasDerivAt_rpow_mul hα0 3 s).const_mul 7).const_sub 7
    refine (((h1.div_const _).sub (h2.div_const _)).add (h3.div_const _)).congr_deriv ?_
    rw [show α ^ (3 * s) = α ^ s * α ^ (2 * s) from by rw [← Real.rpow_add hα0]; congr 1; ring]
    field_simp [hlog]; ring
  have hinner : ∀ s, 0 ≤ s → s ≤ x → ∫ t in (0 : ℝ)..y, kernelSSCT α s t =
      (α ^ s - 1) / Real.log α * α ^ (2 * s) +
        (α ^ (2 * y) - α ^ (2 * s)) / (2 * Real.log α) * α ^ s -
        (1 / 3 : ℝ) * s * α ^ (3 * s) - (α ^ (3 * y) - α ^ (3 * s)) / (9 * Real.log α) := by
    intro s hs0 hsx
    have hpsi := psiKernel_kernelSSCT (t := s) hα0 hα1 (hx.trans hxy)
    rwa [psiKernel_apply, psiSSCT_apply, etaClamp_apply, max_eq_left hs0,
      min_eq_left (hsx.trans hxy), Real.rpow_zero, sub_zero] at hpsi
  rw [intervalIntegral_of_eqOn_hasDerivAt hx hinner hderiv (by fun_prop)]
  simp [nuSSCT_apply, min_eq_left hxy]

/-- Theorem `\label{thm:nu_TC_DC_SS}` (iii), double integral on `[0, x] × [0, y]`. -/
theorem integral_integral_kernelSSCT_eq_nuSSCT {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, kernelSSCT α s t = nuSSCT α x y :=
  integral_integral_of_le_of_symm (continuous_uncurry_kernelSSCT hα0) (kernelSSCT_symm α)
    (nuSSCT_symm α) (fun _ _ ↦ integral_integral_kernelSSCT_eq_nuSSCT_le hα0 hα1) hx hy

private lemma intervalIntegral_Ici_of_eqOn {k : ℝ → ℝ → ℝ} {phi F : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hphi : ∀ s, 0 ≤ s → ∫ t in Set.Ici (0 : ℝ), k s t = phi s)
    (hint : ∫ s in (0 : ℝ)..x, phi s = F x) :
    ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), k s t = F x := by
  have hcongr : Set.EqOn (fun s ↦ ∫ t in Set.Ici (0 : ℝ), k s t) phi (Set.uIcc 0 x) :=
    fun s hs ↦ by rw [Set.uIcc_of_le hx] at hs; exact hphi s hs.1
  rw [intervalIntegral.integral_congr hcongr, hint]

/-- For `0 < α < 1` and `x : ℝ`, `∫ s in 0..x, phiZeroTCCT α s = barNuTCCT α x`. -/
theorem integral_phiZeroTCCT_eq_barNuTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, phiZeroTCCT α s = barNuTCCT α x := by
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  have hderiv : ∀ s : ℝ, HasDerivAt (barNuTCCT α) (phiZeroTCCT α s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).mul (hasDerivAt_rpow_std hα0 s)).mul_const (Real.log α)
    have h2 := ((hasDerivAt_rpow_std hα0 s).const_sub 1).const_mul 2
    rw [barNuTCCT_def, phiZeroTCCT_apply]
    exact ((h1.add h2).div_const (Real.log α ^ 2)).congr_deriv (by field_simp [hlog]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((by rw [phiZeroTCCT_def]; fun_prop : Continuous _).intervalIntegrable 0 x)]
  simp [barNuTCCT_apply]

/-- Theorem `\label{thm:nu_TC_DC_SS}` (i), half-line integral `barNuTCCT α x`. -/
theorem integral_Ici_kernelTCCT_eq_barNuTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), kernelTCCT α s t = barNuTCCT α x :=
  intervalIntegral_Ici_of_eqOn hx (fun _ hs ↦ integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 hs)
    (integral_phiZeroTCCT_eq_barNuTCCT hα0 hα1 x)

/-- Half-line integral `∫ s in 0..x, phiZeroDCCT α γ s = barNuDCCT α γ x` (including `γ = 1`). -/
theorem integral_phiZeroDCCT_eq_barNuDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, phiZeroDCCT α γ s = barNuDCCT α γ x := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · simp only [phiZeroDCCT_one, barNuDCCT_one]
    exact integral_phiZeroTCCT_eq_barNuTCCT hα0 hα1 x
  · have hlogα : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
    have hlogγ : Real.log γ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hγ0 hγ1
    have hlogαγ : Real.log (α * γ) ≠ 0 :=
      (Real.log_neg (mul_pos hα0 hγ0) (mul_gamma_lt_one_ct hα0 hα1 hγ)).ne
    have hbar_fun : barNuDCCT α γ = fun s ↦
        (α ^ s * γ ^ s - α ^ s) / (Real.log γ * Real.log (α * γ)) +
          (2 - 2 * α ^ s) / (Real.log α * Real.log (α * γ)) :=
      funext fun s ↦ barNuDCCT_of_ne_one hγ1 s
    have hphi_fun : phiZeroDCCT α γ = fun s ↦
        -((1 - γ ^ s) / Real.log γ + 1 / Real.log (α * γ)) * α ^ s :=
      funext fun s ↦ phiZeroDCCT_of_ne_one hγ1 s
    have hderiv : ∀ s : ℝ, HasDerivAt (barNuDCCT α γ) (phiZeroDCCT α γ s) s := fun s ↦ by
      have h1 := ((hasDerivAt_rpow_std hα0 s).mul (hasDerivAt_rpow_std hγ0 s)).sub
        (hasDerivAt_rpow_std hα0 s)
      have h2 := ((hasDerivAt_rpow_std hα0 s).const_mul 2).const_sub 2
      rw [hbar_fun, phiZeroDCCT_of_ne_one hγ1]
      refine ((h1.div_const _).add (h2.div_const _)).congr_deriv ?_
      rw [Real.log_mul hα0.ne' hγ0.ne'] at hlogαγ ⊢; field_simp [hlogα, hlogγ, hlogαγ]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by rw [hphi_fun]; fun_prop : Continuous _).intervalIntegrable 0 x)]
    simp [barNuDCCT_of_ne_one hγ1]

/-- Theorem `\label{thm:nu_TC_DC_SS}` (ii), half-line integral `barNuDCCT α γ x` (for all
admissible `γ`, including `γ = 1`). -/
theorem integral_Ici_kernelDCCT_eq_barNuDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), kernelDCCT α γ s t = barNuDCCT α γ x :=
  intervalIntegral_Ici_of_eqOn hx
    (fun _ hs ↦ integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ hs)
    (integral_phiZeroDCCT_eq_barNuDCCT hα0 hα1 hγ0 hγ x)

/-- For `0 < α < 1` and `x : ℝ`, `∫ s in 0..x, phiZeroSSCT α s = barNuSSCT α x`. -/
theorem integral_phiZeroSSCT_eq_barNuSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, phiZeroSSCT α s = barNuSSCT α x := by
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  have hderiv : ∀ s : ℝ, HasDerivAt (barNuSSCT α) (phiZeroSSCT α s) s := fun s ↦ by
    have h1 := (((hasDerivAt_rpow_mul hα0 2 s).const_mul 27).const_sub 14).add
      ((hasDerivAt_rpow_mul hα0 3 s).const_mul 13)
    have h2 := (hasDerivAt_id' s).mul (hasDerivAt_rpow_mul hα0 3 s)
    rw [barNuSSCT_def, phiZeroSSCT_apply]
    refine ((h1.div_const _).sub (h2.div_const _)).congr_deriv ?_
    rw [show α ^ (3 * s) = α ^ s * α ^ (2 * s) from by rw [← Real.rpow_add hα0]; congr 1; ring]
    field_simp [hlog]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((by rw [phiZeroSSCT_def]; fun_prop : Continuous _).intervalIntegrable 0 x)]
  simp [barNuSSCT_apply]; norm_num

/-- Theorem `\label{thm:nu_TC_DC_SS}` (iii), half-line integral `barNuSSCT α x`. -/
theorem integral_Ici_kernelSSCT_eq_barNuSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), kernelSSCT α s t = barNuSSCT α x :=
  intervalIntegral_Ici_of_eqOn hx (fun _ hs ↦ integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 hs)
    (integral_phiZeroSSCT_eq_barNuSSCT hα0 hα1 x)

private lemma tendsto_rpow_atTop_zero_ct {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ ↦ β ^ x) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (Real.log_neg hβ0 hβ1)
    tendsto_id)).congr fun x ↦ (Real.rpow_def_of_pos hβ0 x).symm

private lemma tendsto_mul_rpow_atTop_zero_ct {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun x : ℝ ↦ x * β ^ x) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log β)
    (neg_pos.mpr (Real.log_neg hβ0 hβ1))).congr fun x ↦ by
      rw [Real.rpow_one, neg_neg, Real.rpow_def_of_pos hβ0 x]

/-- Limit `lim_{y → ∞} nuTCCT α x y = barNuTCCT α x` for `0 < α < 1`. -/
theorem tendsto_nuTCCT_eq_barNuTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Tendsto (nuTCCT α x) atTop (𝓝 (barNuTCCT α x)) := by
  have hev : nuTCCT α x =ᶠ[atTop]
      fun y ↦ x * (α ^ x + α ^ y) / Real.log α + 2 * (1 - α ^ x) / Real.log α ^ 2 := by
    filter_upwards [eventually_ge_atTop x] with y hxy; rw [nuTCCT_apply, min_eq_left hxy]
  have hbar : barNuTCCT α x =
      x * (α ^ x + 0) / Real.log α + 2 * (1 - α ^ x) / Real.log α ^ 2 := by
    rw [barNuTCCT_apply, add_zero]; field_simp [(Real.log_neg hα0 hα1).ne]
  exact Tendsto.congr' hev.symm (hbar ▸ (((tendsto_const_nhds.add
    (tendsto_rpow_atTop_zero_ct hα0 hα1)).const_mul x).div_const _).add tendsto_const_nhds)

/-- Limit `lim_{y → ∞} nuDCCT α γ x y = barNuDCCT α γ x` for `0 < α < 1`, `0 < γ < α^{-1/2}`. -/
theorem tendsto_nuDCCT_eq_barNuDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (x : ℝ) :
    Tendsto (nuDCCT α γ x) atTop (𝓝 (barNuDCCT α γ x)) := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [show nuDCCT α 1 x = nuTCCT α x from funext (nuDCCT_one α x), barNuDCCT_one]
    exact tendsto_nuTCCT_eq_barNuTCCT hα0 hα1 x
  · have hev : nuDCCT α γ x =ᶠ[atTop] fun y ↦
        (1 - γ ^ (-x)) * ((α * γ) ^ x + (α * γ) ^ y) / (Real.log γ * Real.log (α * γ)) +
          (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) := by
      filter_upwards [eventually_ge_atTop x] with y hxy
      rw [nuDCCT_of_ne_one hγ1, min_eq_left hxy]
    have hbar : barNuDCCT α γ x = (1 - γ ^ (-x)) * ((α * γ) ^ x + 0) /
        (Real.log γ * Real.log (α * γ)) + (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) := by
      rw [barNuDCCT_of_ne_one hγ1, add_zero, Real.mul_rpow hα0.le hγ0.le, Real.rpow_neg hγ0.le x]
      congr 1; field_simp [(Real.rpow_pos_of_pos hγ0 x).ne']
    exact Tendsto.congr' hev.symm (hbar ▸ (((tendsto_const_nhds.add (tendsto_rpow_atTop_zero_ct
      (mul_pos hα0 hγ0) (mul_gamma_lt_one_ct hα0 hα1 hγ))).const_mul _).div_const _).add
      tendsto_const_nhds)

/-- Limit `lim_{y → ∞} nuSSCT α x y = barNuSSCT α x` for `0 < α < 1`. -/
theorem tendsto_nuSSCT_eq_barNuSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Tendsto (nuSSCT α x) atTop (𝓝 (barNuSSCT α x)) := by
  have hev : nuSSCT α x =ᶠ[atTop] fun y ↦
      (α ^ x - 1) * (α ^ (2 * x) + (α ^ (2 : ℝ)) ^ y) / (2 * Real.log α ^ 2) -
        x * (α ^ (3 * x) + (α ^ (3 : ℝ)) ^ y) / (9 * Real.log α) +
        (7 - 7 * α ^ (3 * x)) / (27 * Real.log α ^ 2) := by
    filter_upwards [eventually_ge_atTop x] with y hxy
    rw [nuSSCT_apply, min_eq_left hxy, ← Real.rpow_mul hα0.le, ← Real.rpow_mul hα0.le]
  have hbar : barNuSSCT α x = (α ^ x - 1) * (α ^ (2 * x) + 0) / (2 * Real.log α ^ 2) -
      x * (α ^ (3 * x) + 0) / (9 * Real.log α) +
      (7 - 7 * α ^ (3 * x)) / (27 * Real.log α ^ 2) := by
    rw [barNuSSCT_apply, add_zero, add_zero,
      show α ^ (3 * x) = α ^ x * α ^ (2 * x) from by rw [← Real.rpow_add hα0]; congr 1; ring]
    field_simp [(Real.log_neg hα0 hα1).ne]; ring
  exact Tendsto.congr' hev.symm (hbar ▸ ((((tendsto_const_nhds.add (tendsto_rpow_atTop_zero_ct
    (Real.rpow_pos_of_pos hα0 2) (Real.rpow_lt_one hα0.le hα1 zero_lt_two))).const_mul _).div_const
    _).sub (((tendsto_const_nhds.add (tendsto_rpow_atTop_zero_ct (Real.rpow_pos_of_pos hα0 3)
    (Real.rpow_lt_one hα0.le hα1 (by norm_num)))).const_mul x).div_const _)).add
    tendsto_const_nhds)

end ClosedFormNuCT

/-! ### Section 2: Repaired Steady-State Squared Norms `\label{thm:norm_phi_0_CT}` -/

section ClosedFormNormPhiZeroCT

/-- Closed-form squared RKHS norm `‖φ₀‖² = 2 / (ln α)²` for the continuous-time TC kernel. -/
noncomputable def normPhiZeroTCCT (α : ℝ) : ℝ := 2 / Real.log α ^ 2
theorem normPhiZeroTCCT_def (α : ℝ) : normPhiZeroTCCT α = 2 / Real.log α ^ 2 := by rfl
@[simp, grind =]
theorem normPhiZeroTCCT_apply (α : ℝ) : normPhiZeroTCCT α = 2 / Real.log α ^ 2 := by rfl
/-- Positivity of `normPhiZeroTCCT α` for `0 < α` with `α ≠ 1`. -/
theorem normPhiZeroTCCT_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : 0 < normPhiZeroTCCT α :=
  div_pos zero_lt_two (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hα0 hα1))

/-- Repaired closed-form squared RKHS norm `‖φ₀‖² = 2 / (ln α · ln(α γ))` for the DC kernel. -/
noncomputable def normPhiZeroDCCT (α γ : ℝ) : ℝ := 2 / (Real.log α * Real.log (α * γ))
theorem normPhiZeroDCCT_def (α γ : ℝ) :
    normPhiZeroDCCT α γ = 2 / (Real.log α * Real.log (α * γ)) := by rfl
@[simp, grind =] theorem normPhiZeroDCCT_apply (α γ : ℝ) :
    normPhiZeroDCCT α γ = 2 / (Real.log α * Real.log (α * γ)) := by rfl
/-- At `γ = 1`, `normPhiZeroDCCT α 1` reduces to `normPhiZeroTCCT α`. -/
theorem normPhiZeroDCCT_one (α : ℝ) : normPhiZeroDCCT α 1 = normPhiZeroTCCT α := by
  simp [normPhiZeroDCCT_apply, normPhiZeroTCCT_apply, sq]
/-- Positivity of `normPhiZeroDCCT α γ` for `0 < α < 1` and `0 < γ < α^{-1/2}`. -/
theorem normPhiZeroDCCT_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) : 0 < normPhiZeroDCCT α γ :=
  div_pos zero_lt_two (mul_pos_of_neg_of_neg (Real.log_neg hα0 hα1)
    (Real.log_neg (mul_pos hα0 hγ0) (mul_gamma_lt_one_ct hα0 hα1 hγ)))

/-- Repaired closed-form squared RKHS norm `‖φ₀‖² = (7 / 27) / (ln α)²` for the SS kernel. -/
noncomputable def normPhiZeroSSCT (α : ℝ) : ℝ := (7 / 27 : ℝ) / Real.log α ^ 2
theorem normPhiZeroSSCT_def (α : ℝ) :
    normPhiZeroSSCT α = (7 / 27 : ℝ) / Real.log α ^ 2 := by rfl
@[simp, grind =] theorem normPhiZeroSSCT_apply (α : ℝ) :
    normPhiZeroSSCT α = (7 / 27 : ℝ) / Real.log α ^ 2 := by rfl
/-- Positivity of `normPhiZeroSSCT α` for `0 < α` with `α ≠ 1`. -/
theorem normPhiZeroSSCT_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : 0 < normPhiZeroSSCT α :=
  div_pos (by norm_num) (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hα0 hα1))

/-- Limit `lim_{x → ∞} barNuTCCT α x = normPhiZeroTCCT α` for `0 < α < 1`. -/
theorem tendsto_barNuTCCT_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (barNuTCCT α) atTop (𝓝 (normPhiZeroTCCT α)) := by
  have h2 : normPhiZeroTCCT α = (0 * Real.log α + 2 * (1 - 0)) / Real.log α ^ 2 := by
    simp [normPhiZeroTCCT_apply]
  rw [barNuTCCT_def, h2]
  exact (((tendsto_mul_rpow_atTop_zero_ct hα0 hα1).mul_const _).add
    ((tendsto_const_nhds.sub (tendsto_rpow_atTop_zero_ct hα0 hα1)).const_mul 2)).div_const _

/-- Limit `lim_{x → ∞} barNuDCCT α γ x = normPhiZeroDCCT α γ`. -/
theorem tendsto_barNuDCCT_atTop {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    Tendsto (barNuDCCT α γ) atTop (𝓝 (normPhiZeroDCCT α γ)) := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [show barNuDCCT α 1 = barNuTCCT α from funext (barNuDCCT_one α), normPhiZeroDCCT_one]
    exact tendsto_barNuTCCT_atTop hα0 hα1
  · have h1 : barNuDCCT α γ = fun x ↦ ((α * γ) ^ x - α ^ x) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * α ^ x) / (Real.log α * Real.log (α * γ)) :=
      funext fun x ↦ by rw [barNuDCCT_of_ne_one hγ1, Real.mul_rpow hα0.le hγ0.le]
    have h2 : normPhiZeroDCCT α γ = (0 - 0) / (Real.log γ * Real.log (α * γ)) +
        (2 - 2 * 0) / (Real.log α * Real.log (α * γ)) := by simp [normPhiZeroDCCT_apply]
    rw [h1, h2]
    exact (((tendsto_rpow_atTop_zero_ct (mul_pos hα0 hγ0) (mul_gamma_lt_one_ct hα0 hα1 hγ)).sub
      (tendsto_rpow_atTop_zero_ct hα0 hα1)).div_const _).add
      ((tendsto_const_nhds.sub ((tendsto_rpow_atTop_zero_ct hα0 hα1).const_mul 2)).div_const _)

/-- Limit `lim_{x → ∞} barNuSSCT α x = normPhiZeroSSCT α` for `0 < α < 1`. -/
theorem tendsto_barNuSSCT_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (barNuSSCT α) atTop (𝓝 (normPhiZeroSSCT α)) := by
  have h3p : 0 < α ^ (3 : ℝ) := Real.rpow_pos_of_pos hα0 3
  have h3l : α ^ (3 : ℝ) < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)
  have h1 : barNuSSCT α = fun x ↦
      (14 - 27 * (α ^ (2 : ℝ)) ^ x + 13 * (α ^ (3 : ℝ)) ^ x) / (54 * Real.log α ^ 2) -
        (x * (α ^ (3 : ℝ)) ^ x) / (9 * Real.log α) :=
    funext fun x ↦ by rw [barNuSSCT_apply, ← Real.rpow_mul hα0.le, ← Real.rpow_mul hα0.le]
  have h2 : normPhiZeroSSCT α = (14 - 27 * 0 + 13 * 0) / (54 * Real.log α ^ 2) -
      0 / (9 * Real.log α) := by rw [normPhiZeroSSCT_apply]; ring
  rw [h1, h2]
  exact (((tendsto_const_nhds.sub ((tendsto_rpow_atTop_zero_ct (Real.rpow_pos_of_pos hα0 2)
    (Real.rpow_lt_one hα0.le hα1 zero_lt_two)).const_mul 27)).add
    ((tendsto_rpow_atTop_zero_ct h3p h3l).const_mul 13)).div_const _).sub
    ((tendsto_mul_rpow_atTop_zero_ct h3p h3l).div_const _)

private lemma integral_Ici_phi_of_kernel {k : ℝ → ℝ → ℝ} {f F : ℝ → ℝ} {L : ℝ}
    (hk : IsIntegrableKernelCT k) (hf : ∀ s ∈ Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), k s t = f s)
    (hF : ∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, f s = F x) (hlim : Tendsto F atTop (𝓝 L)) :
    ∫ s in Set.Ici (0 : ℝ), f s = L := by
  have hk' := (isIntegrableKernelCT_iff k).mp hk
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hk'
  have hf_int : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    IntegrableOn.congr_fun hk'.integral_prod_left (fun s hs ↦ hf s hs) measurableSet_Ici
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (hf_int.mono_set Ioi_subset_Ici_self) tendsto_id)
    (hlim.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact (hF x hx).symm))

private lemma integral_prod_of_eqOn_Ici {k : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hk : IsIntegrableKernelCT k) (hf : ∀ s ∈ Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), k s t = f s)
    (hL : ∫ s in Set.Ici (0 : ℝ), f s = L) :
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), k p.1 p.2 = L := by
  have hk_int : IntegrableOn (Function.uncurry k)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (isIntegrableKernelCT_iff k).mp hk
  have hprod := MeasureTheory.setIntegral_prod (Function.uncurry k) hk_int
  rw [← Measure.volume_eq_prod] at hprod
  exact (hprod.trans (setIntegral_congr_fun measurableSet_Ici hf)).trans hL

private lemma integral_Ici_Ici_of_eqOn {k : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ s ∈ Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), k s t = f s)
    (hL : ∫ s in Set.Ici (0 : ℝ), f s = L) :
    ∫ s in Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), k s t = L :=
  (setIntegral_congr_fun measurableSet_Ici hf).trans hL

section NormDCRepCT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]

private lemma norm_dcRepCT_sq_of_kernel_eq
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {k : ℝ → ℝ → ℝ} {L : ℝ}
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = k s t)
    (hprod : ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), k p.1 p.2 = L) :
    ‖dcRepCT hcont hk‖ ^ 2 = L := by
  rw [(dcRepCT_norm_sq hcont hk).2.1]
  exact (setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici)
    fun p hp ↦ hker p.1 hp.1 p.2 hp.2).trans hprod

/-- For `0 < α < 1`, `∫ s in Set.Ici 0, phiZeroTCCT α s = normPhiZeroTCCT α`. -/
theorem integral_phiZeroTCCT_eq_normPhiZeroTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in Set.Ici (0 : ℝ), phiZeroTCCT α s = normPhiZeroTCCT α :=
  integral_Ici_phi_of_kernel (isIntegrableKernelCT_kernelTCCT hα0 hα1)
    (fun _ hs ↦ integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 hs)
    (fun x _ ↦ integral_phiZeroTCCT_eq_barNuTCCT hα0 hα1 x) (tendsto_barNuTCCT_atTop hα0 hα1)

/-- Product integral `∫ p in Ici 0 ×ˢ Ici 0, kernelTCCT α p.1 p.2 = normPhiZeroTCCT α`. -/
theorem integral_kernelTCCT_prod_eq_normPhiZeroTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), kernelTCCT α p.1 p.2 = normPhiZeroTCCT α :=
  integral_prod_of_eqOn_Ici (isIntegrableKernelCT_kernelTCCT hα0 hα1)
    (fun _ hs ↦ integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 hs)
    (integral_phiZeroTCCT_eq_normPhiZeroTCCT hα0 hα1)

/-- Iterated integral `∫ s in Ici 0, ∫ t in Ici 0, kernelTCCT α s t = normPhiZeroTCCT α`. -/
theorem integral_Ici_Ici_kernelTCCT_eq_normPhiZeroTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), kernelTCCT α s t = normPhiZeroTCCT α :=
  integral_Ici_Ici_of_eqOn (fun _ hs ↦ integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 hs)
    (integral_phiZeroTCCT_eq_normPhiZeroTCCT hα0 hα1)

/-- Pointwise evaluation of `dcRepCT` (`\label{thm:phi_0t_CT}` (i)):
`⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroTCCT α t` for `0 < α < 1` and `0 ≤ t`. -/
theorem dcRepCT_apply_kernelTCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelTCCT α s t)
    {t : ℝ} (ht : 0 ≤ t) :
    ⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroTCCT α t := by
  rw [dcRepCT_apply hcont hk ⟨t, ht⟩]
  exact (setIntegral_congr_fun measurableSet_Ici fun s hs ↦ hker t ht s hs).trans
    (integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 ht)

/-- Theorem `\label{thm:norm_phi_0_CT}` (i): `‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroTCCT α`. -/
theorem norm_dcRepCT_sq_kernelTCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelTCCT α s t) :
    ‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroTCCT α :=
  norm_dcRepCT_sq_of_kernel_eq hcont hk hker (integral_kernelTCCT_prod_eq_normPhiZeroTCCT hα0 hα1)

/-- Half-line integral `∫ s in Ici 0, phiZeroDCCT α γ s = normPhiZeroDCCT α γ`
(including `γ = 1`). -/
theorem integral_phiZeroDCCT_eq_normPhiZeroDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    ∫ s in Set.Ici (0 : ℝ), phiZeroDCCT α γ s = normPhiZeroDCCT α γ :=
  integral_Ici_phi_of_kernel (isIntegrableKernelCT_kernelDCCT hα0 hα1 hγ0 hγ)
    (fun _ hs ↦ integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ hs)
    (fun x _ ↦ integral_phiZeroDCCT_eq_barNuDCCT hα0 hα1 hγ0 hγ x)
    (tendsto_barNuDCCT_atTop hα0 hα1 hγ0 hγ)

/-- Product integral of `kernelDCCT α γ` on `[0, ∞)²` (including `γ = 1`). -/
theorem integral_kernelDCCT_prod_eq_normPhiZeroDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), kernelDCCT α γ p.1 p.2 = normPhiZeroDCCT α γ :=
  integral_prod_of_eqOn_Ici (isIntegrableKernelCT_kernelDCCT hα0 hα1 hγ0 hγ)
    (fun _ hs ↦ integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ hs)
    (integral_phiZeroDCCT_eq_normPhiZeroDCCT hα0 hα1 hγ0 hγ)

/-- Iterated integral of `kernelDCCT α γ` on `[0, ∞)²` (including `γ = 1`). -/
theorem integral_Ici_Ici_kernelDCCT_eq_normPhiZeroDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    ∫ s in Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), kernelDCCT α γ s t = normPhiZeroDCCT α γ :=
  integral_Ici_Ici_of_eqOn
    (fun _ hs ↦ integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ hs)
    (integral_phiZeroDCCT_eq_normPhiZeroDCCT hα0 hα1 hγ0 hγ)

/-- Pointwise evaluation of `dcRepCT` (`\label{thm:phi_0t_CT}` (ii), including `γ = 1`):
`⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroDCCT α γ t` for `0 < α < 1`, `0 < γ < α^{-1/2}`, and
`0 ≤ t`. -/
theorem dcRepCT_apply_kernelDCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ)))
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H s t = kernelDCCT α γ s t)
    {t : ℝ} (ht : 0 ≤ t) :
    ⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroDCCT α γ t := by
  rw [dcRepCT_apply hcont hk ⟨t, ht⟩]
  exact (setIntegral_congr_fun measurableSet_Ici fun s hs ↦ hker t ht s hs).trans
    (integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ ht)

/-- Repaired `\label{thm:norm_phi_0_CT}` (ii): `‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroDCCT α γ`. -/
theorem norm_dcRepCT_sq_kernelDCCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ)))
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      rkhsKernelCT H s t = kernelDCCT α γ s t) :
    ‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroDCCT α γ :=
  norm_dcRepCT_sq_of_kernel_eq hcont hk hker
    (integral_kernelDCCT_prod_eq_normPhiZeroDCCT hα0 hα1 hγ0 hγ)

/-- For `0 < α < 1`, `∫ s in Set.Ici 0, phiZeroSSCT α s = normPhiZeroSSCT α`. -/
theorem integral_phiZeroSSCT_eq_normPhiZeroSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in Set.Ici (0 : ℝ), phiZeroSSCT α s = normPhiZeroSSCT α :=
  integral_Ici_phi_of_kernel (isIntegrableKernelCT_kernelSSCT hα0 hα1)
    (fun _ hs ↦ integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 hs)
    (fun x _ ↦ integral_phiZeroSSCT_eq_barNuSSCT hα0 hα1 x) (tendsto_barNuSSCT_atTop hα0 hα1)

/-- Product integral `∫ p in Ici 0 ×ˢ Ici 0, kernelSSCT α p.1 p.2 = normPhiZeroSSCT α`. -/
theorem integral_kernelSSCT_prod_eq_normPhiZeroSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), kernelSSCT α p.1 p.2 = normPhiZeroSSCT α :=
  integral_prod_of_eqOn_Ici (isIntegrableKernelCT_kernelSSCT hα0 hα1)
    (fun _ hs ↦ integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 hs)
    (integral_phiZeroSSCT_eq_normPhiZeroSSCT hα0 hα1)

/-- Iterated integral `∫ s in Ici 0, ∫ t in Ici 0, kernelSSCT α s t = normPhiZeroSSCT α`. -/
theorem integral_Ici_Ici_kernelSSCT_eq_normPhiZeroSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in Set.Ici (0 : ℝ), ∫ t in Set.Ici (0 : ℝ), kernelSSCT α s t = normPhiZeroSSCT α :=
  integral_Ici_Ici_of_eqOn (fun _ hs ↦ integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 hs)
    (integral_phiZeroSSCT_eq_normPhiZeroSSCT hα0 hα1)

/-- Pointwise evaluation of `dcRepCT` (`\label{thm:phi_0t_CT}` (iii)):
`⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroSSCT α t` for `0 < α < 1` and `0 ≤ t`. -/
theorem dcRepCT_apply_kernelSSCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelSSCT α s t)
    {t : ℝ} (ht : 0 ≤ t) :
    ⇑(dcRepCT hcont hk) ⟨t, ht⟩ = phiZeroSSCT α t := by
  rw [dcRepCT_apply hcont hk ⟨t, ht⟩]
  exact (setIntegral_congr_fun measurableSet_Ici fun s hs ↦ hker t ht s hs).trans
    (integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 ht)

/-- Repaired `\label{thm:norm_phi_0_CT}` (iii): `‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroSSCT α`. -/
theorem norm_dcRepCT_sq_kernelSSCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hker : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), rkhsKernelCT H s t = kernelSSCT α s t) :
    ‖dcRepCT hcont hk‖ ^ 2 = normPhiZeroSSCT α :=
  norm_dcRepCT_sq_of_kernel_eq hcont hk hker (integral_kernelSSCT_prod_eq_normPhiZeroSSCT hα0 hα1)

end NormDCRepCT

end ClosedFormNormPhiZeroCT

/-! ### Section 3: Genuine RKHS Counterexamples for `\label{thm:norm_phi_0_CT}` -/

section NormPhiZeroCounterexamplesCT

private lemma inv_exp_one_pos : (0 : ℝ) < 1 / Real.exp 1 := one_div_pos.mpr (Real.exp_pos 1)
private lemma inv_exp_one_lt_one : (1 / Real.exp 1 : ℝ) < 1 :=
  (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr one_pos)
private lemma log_inv_exp_one : Real.log (1 / Real.exp 1 : ℝ) = -1 := by
  rw [one_div, Real.log_inv, Real.log_exp]

private lemma isMercerKernel_restrictKernelIci {k : ℝ → ℝ → ℝ}
    (hk : IsMercerKernel (fun s t : Set.Ici (0 : ℝ) ↦ k s.1 t.1)) :
    IsMercerKernel (restrictKernelIci k) := by
  rwa [show restrictKernelIci k = fun s t : Set.Ici (0 : ℝ) ↦ k s.1 t.1
    from funext fun s ↦ funext fun t ↦ restrictKernelIci_apply k s t]

private lemma scalarRKHS_restrict_dcRep_sq {k : ℝ → ℝ → ℝ} {L : ℝ}
    (hM : IsMercerKernel (fun s t : Set.Ici (0 : ℝ) ↦ k s.1 t.1))
    (hcontK : Continuous (Function.uncurry k)) (hintK : IsIntegrableKernelCT k)
    (hprod : ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), k p.1 p.2 = L) :
    ∃ (hfact : Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef),
      let _ := hfact
      let H := ScalarRKHS (restrictKernelIci k)
      ∃ (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
            (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
        (hk : IsIntegrableKernelCT (rkhsKernelCT H)), ‖dcRepCT hcont hk‖ ^ 2 = L := by
  let hfact : Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef :=
    ⟨posSemidef_scalarKernelMatrix (isMercerKernel_restrictKernelIci hM)⟩
  let H := @ScalarRKHS _ (restrictKernelIci k) hfact
  have hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    (continuousOn_uncurry_rkhsKernelCT_iff k).mpr hcontK.continuousOn
  have hk : IsIntegrableKernelCT (rkhsKernelCT H) :=
    (isIntegrableKernelCT_rkhsKernelCT_iff k).mpr hintK
  exact ⟨hfact, hcont, hk, norm_dcRepCT_sq_of_kernel_eq hcont hk
    (fun _ hs _ ht ↦ rkhsKernelCT_scalarRKHS k hs ht) hprod⟩

/-- Genuine RKHS counterexample for `\label{thm:norm_phi_0_CT}` part (ii) on
`ScalarRKHS (restrictKernelIci (kernelDCCT e⁻¹ e⁻¹))`: `‖dcRepCT hcont hk‖² = 1 ≠ 1 / 2`. -/
theorem erratum_norm_phi_0_CT_dc :
    let α : ℝ := 1 / Real.exp 1
    let γ : ℝ := 1 / Real.exp 1
    0 < α ∧ α < 1 ∧ 0 < γ ∧ γ < α ^ (-(1 / 2 : ℝ)) ∧ γ ≠ 1 ∧
      IsNonzeroIntegralKernelCT (kernelDCCT α γ) ∧
      ∃ (hfact : Fact (scalarKernelMatrix (restrictKernelIci (kernelDCCT α γ))).PosSemidef),
        let _ := hfact
        let H := ScalarRKHS (restrictKernelIci (kernelDCCT α γ))
        ∃ (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
              (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
          (hk : IsIntegrableKernelCT (rkhsKernelCT H)),
          ‖dcRepCT hcont hk‖ ^ 2 = (1 : ℝ) ∧
            2 * (Real.log α * Real.log (α * γ)) ^ (-2 : ℤ) = (1 / 2 : ℝ) ∧
            ‖dcRepCT hcont hk‖ ^ 2 ≠ 2 * (Real.log α * Real.log (α * γ)) ^ (-2 : ℤ) := by
  intro α γ
  have hα0 : 0 < α := inv_exp_one_pos
  have hα1 : α < 1 := inv_exp_one_lt_one
  have hγ : γ < α ^ (-(1 / 2 : ℝ)) :=
    hα1.trans (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hα0 hα1 (by norm_num))
  have hprod : ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), kernelDCCT α γ p.1 p.2 = (1 : ℝ) := by
    rw [integral_kernelDCCT_prod_eq_normPhiZeroDCCT hα0 hα1 hα0 hγ, normPhiZeroDCCT_apply,
      Real.log_mul hα0.ne' hα0.ne', log_inv_exp_one]; norm_num
  obtain ⟨hfact, hcont, hk, hnorm⟩ := scalarRKHS_restrict_dcRep_sq
    (isMercerKernel_restrict_kernelDCCT hα0 hα0 hγ) (continuous_uncurry_kernelDCCT hα0 hα0)
    (isIntegrableKernelCT_kernelDCCT hα0 hα1 hα0 hγ) hprod
  have hprinted : 2 * (Real.log α * Real.log (α * γ)) ^ (-2 : ℤ) = (1 / 2 : ℝ) := by
    rw [Real.log_mul hα0.ne' hα0.ne', log_inv_exp_one]; norm_num
  exact ⟨hα0, hα1, hα0, hγ, hα1.ne, isNonzeroIntegralKernelCT_kernelDCCT hα0 hα1 hα0 hγ,
    hfact, hcont, hk, hnorm, hprinted, by rw [hnorm, hprinted]; norm_num⟩

/-- Genuine RKHS counterexample for `\label{thm:norm_phi_0_CT}` part (iii) on
`ScalarRKHS (restrictKernelIci (kernelSSCT e⁻¹))`: `‖dcRepCT hcont hk‖² = 7 / 27 ≠ 7 / 729`. -/
theorem erratum_norm_phi_0_CT_ss :
    let α : ℝ := 1 / Real.exp 1
    0 < α ∧ α < 1 ∧ IsNonzeroIntegralKernelCT (kernelSSCT α) ∧
      ∃ (hfact : Fact (scalarKernelMatrix (restrictKernelIci (kernelSSCT α))).PosSemidef),
        let _ := hfact
        let H := ScalarRKHS (restrictKernelIci (kernelSSCT α))
        ∃ (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
              (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
          (hk : IsIntegrableKernelCT (rkhsKernelCT H)),
          ‖dcRepCT hcont hk‖ ^ 2 = (7 / 27 : ℝ) ∧
            7 * (27 * Real.log α) ^ (-2 : ℤ) = (7 / 729 : ℝ) ∧
            ‖dcRepCT hcont hk‖ ^ 2 ≠ 7 * (27 * Real.log α) ^ (-2 : ℤ) := by
  intro α
  have hα0 : 0 < α := inv_exp_one_pos
  have hα1 : α < 1 := inv_exp_one_lt_one
  have hprod : ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), kernelSSCT α p.1 p.2 = (7 / 27 : ℝ) := by
    rw [integral_kernelSSCT_prod_eq_normPhiZeroSSCT hα0 hα1, normPhiZeroSSCT_apply, log_inv_exp_one]
    norm_num
  obtain ⟨hfact, hcont, hk, hnorm⟩ := scalarRKHS_restrict_dcRep_sq
    (isMercerKernel_restrict_kernelSSCT hα0 hα1) (continuous_uncurry_kernelSSCT hα0)
    (isIntegrableKernelCT_kernelSSCT hα0 hα1) hprod
  have hprinted : 7 * (27 * Real.log α) ^ (-2 : ℤ) = (7 / 729 : ℝ) := by
    rw [log_inv_exp_one]; norm_num
  exact ⟨hα0, hα1, isNonzeroIntegralKernelCT_kernelSSCT hα0 hα1,
    hfact, hcont, hk, hnorm, hprinted, by rw [hnorm, hprinted]; norm_num⟩

end NormPhiZeroCounterexamplesCT

end Papers.arxiv_2111_00409
