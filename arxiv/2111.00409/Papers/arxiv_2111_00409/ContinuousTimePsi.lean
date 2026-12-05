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

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2111_00409.Defs
import Papers.arxiv_2111_00409.DiscreteTimeKernels

/-!
# Continuous-Time Standard Kernels, Mercer Positivity, Step-Input Integrals, and Closed Forms

This module formalizes the continuous-time Tuned/Correlated (TC), Diagonally/Correlated (DC), and
Stable Spline (SS) kernels, their joint continuity and Mercer positive-semidefiniteness on both `ℝ`
and `[0, ∞)`, their exponential decay bounds and Bochner integrability on `[0, ∞) × [0, ∞)`,
piecewise-constant step input signals, the kernel interval-integral functional `ψ(t, a, b)`, the
closed-form step-response representer expansion, the closed-form expressions for `ψ_{TC}`, `ψ_{DC}`,
and `ψ_{SS}`, the closed-form steady-state gain representers `φ_{0,t}`, and verification of the
standing non-zero integral kernel assumption from Sections IV-A, IV-C, V-B, and Appendices A-A and
A-I–A-K of Mohammad Khosravi and Roy S. Smith, *"Kernel-based Impulse Response Identification with
Side-Information on Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.kernelTCCT`, `Papers.arxiv_2111_00409.kernelDCCT`, and
  `Papers.arxiv_2111_00409.kernelSSCT`: continuous-time TC, DC, and SS kernels on `ℝ × ℝ`, with
  symmetry and joint continuity (`continuous_uncurry_kernelTCCT`, `continuous_uncurry_kernelDCCT`,
  `continuous_uncurry_kernelSSCT`).
* `Papers.arxiv_2111_00409.isMercerKernel_kernelTCCT`, `isMercerKernel_kernelDCCT`,
  `isMercerKernel_kernelSSCT`, `isMercerKernel_restrict_kernelTCCT`,
  `isMercerKernel_restrict_kernelDCCT`, and `isMercerKernel_restrict_kernelSSCT`: Mercer positivity
  on `ℝ` and on `Set.Ici (0 : ℝ)`.
* `Papers.arxiv_2111_00409.integrableOn_rpow_Ici`, `integral_rpow_Ici`,
  `isIntegrableKernelCT_of_exp_bound`, `integral_abs_le_of_exp_bound`, `abs_kernelTCCT_le`,
  `abs_kernelDCCT_le`, `abs_kernelSSCT_le`, `isIntegrableKernelCT_kernelTCCT`,
  `isIntegrableKernelCT_kernelDCCT`, and `isIntegrableKernelCT_kernelSSCT`: exponential decay bounds
  and product integrability on `[0, ∞) × [0, ∞)`.
* `Papers.arxiv_2111_00409.stepInputCT`, `shiftedBreakpoint`, `etaClamp`, `psiKernel`,
  `integral_kernel_stepInputCT_eq_sum_psiKernel`, and
  `convOpCT_stepInputCT_kernelSection_eq_sum_psiKernel`: piecewise-constant step inputs and
  closed-form reduction of the causal kernel-input integral to shifted-breakpoint values of `ψ`.
* `Papers.arxiv_2111_00409.psiTCCT`, `psiDCCT`, `psiSSCT`, `psiKernel_kernelTCCT`,
  `psiKernel_kernelDCCT`, and `psiKernel_kernelSSCT`: closed-form interval integrals for the
  standard continuous-time kernels.
* `Papers.arxiv_2111_00409.phiZeroTCCT`, `phiZeroDCCT`, `phiZeroSSCT`,
  `integral_kernelTCCT_eq_phiZeroTCCT`, `integral_kernelDCCT_eq_phiZeroDCCT`,
  `integral_kernelSSCT_eq_phiZeroSSCT`, `dcGainCT_kernelSection_kernelTCCT`,
  `dcGainCT_kernelSection_kernelDCCT`, `dcGainCT_kernelSection_kernelSSCT`,
  `isNonzeroIntegralKernelCT_kernelTCCT`, `isNonzeroIntegralKernelCT_kernelDCCT`, and
  `isNonzeroIntegralKernelCT_kernelSSCT`: closed-form steady-state gain representer sections
  `φ_{0,t}` and verification of `IsNonzeroIntegralKernelCT`.

## Source correspondence

* `sec_04_MainOptimization.tex`, lines 68–86 (`γ ∈ (0, √(α⁻¹))` on line 85): `kernelTCCT`,
  `kernelDCCT`,
  `kernelSSCT`, continuity, and Mercer positivity theorems on `ℝ` and `Set.Ici (0 : ℝ)`.
* `sec_99_Appendix.tex`, lines 23–55:
  `integrableOn_rpow_Ici`, `integral_rpow_Ici`, `isIntegrableKernelCT_of_exp_bound`,
  `integral_abs_le_of_exp_bound`, `abs_kernelTCCT_le`, `abs_kernelDCCT_le`, `abs_kernelSSCT_le`,
  `isIntegrableKernelCT_kernelTCCT`, `isIntegrableKernelCT_kernelDCCT`,
  `isIntegrableKernelCT_kernelSSCT`.
* `sec_05_SettingUpOptimization.tex`, and `sec_99_Appendix.tex`, lines 749–766: `stepInputCT`,
  `shiftedBreakpoint`, `psiKernel`, `integral_kernel_stepInputCT_eq_sum_psiKernel`,
  `convOpCT_stepInputCT_kernelSection_eq_sum_psiKernel`.
* `sec_05_SettingUpOptimization.tex`, and `sec_99_Appendix.tex`, lines 768–907: `etaClamp`,
  `psiTCCT`, `psiDCCT`,
  `psiSSCT`, `psiKernel_kernelTCCT`, `psiKernel_kernelDCCT`, `psiKernel_kernelSSCT`.
* `sec_05_SettingUpOptimization.tex`, `sec_99_Appendix.tex`, lines 909–922, and
  `sec_04_MainOptimization.tex`,
  `\label{ass:kernel_nonzero_integral}`: `phiZeroTCCT`, `phiZeroDCCT`, `phiZeroSSCT`,
  `integral_kernelTCCT_eq_phiZeroTCCT`, `integral_kernelDCCT_eq_phiZeroDCCT`,
  `integral_kernelSSCT_eq_phiZeroSSCT`, `dcGainCT_kernelSection_kernelTCCT`,
  `dcGainCT_kernelSection_kernelDCCT`, `dcGainCT_kernelSection_kernelSSCT`,
  `isNonzeroIntegralKernelCT_kernelTCCT`, `isNonzeroIntegralKernelCT_kernelDCCT`,
  `isNonzeroIntegralKernelCT_kernelSSCT`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped BigOperators Interval Topology
open MeasureTheory Filter Set

/-! ### Section 1: Standard Continuous-Time Kernels and Joint Continuity -/

section StandardKernelsCT

/-- The continuous-time Tuned/Correlated (TC) kernel `k_{TC}(s, t) = α^{max(s, t)}` on `ℝ × ℝ`. -/
noncomputable def kernelTCCT (α : ℝ) (s t : ℝ) : ℝ := α ^ max s t

/-- Definitional expansion of `kernelTCCT`. -/
theorem kernelTCCT_def (α : ℝ) : kernelTCCT α = fun s t ↦ α ^ max s t := by rfl

@[simp, grind =]
theorem kernelTCCT_apply (α s t : ℝ) : kernelTCCT α s t = α ^ max s t := by rfl

/-- The continuous-time TC kernel is symmetric in `(s, t)`. -/
theorem kernelTCCT_symm (α s t : ℝ) : kernelTCCT α s t = kernelTCCT α t s := by
  simp [kernelTCCT, max_comm]

/-- The continuous-time Diagonally/Correlated (DC) kernel
`k_{DC}(s, t) = α^{max(s, t)} γ^{|s - t|}` on `ℝ × ℝ`. -/
noncomputable def kernelDCCT (α γ : ℝ) (s t : ℝ) : ℝ := α ^ max s t * γ ^ |s - t|

/-- Definitional expansion of `kernelDCCT`. -/
theorem kernelDCCT_def (α γ : ℝ) : kernelDCCT α γ = fun s t ↦ α ^ max s t * γ ^ |s - t| := by rfl

@[simp, grind =]
theorem kernelDCCT_apply (α γ s t : ℝ) : kernelDCCT α γ s t = α ^ max s t * γ ^ |s - t| := by rfl

/-- The continuous-time DC kernel is symmetric in `(s, t)`. -/
theorem kernelDCCT_symm (α γ s t : ℝ) : kernelDCCT α γ s t = kernelDCCT α γ t s := by
  rw [kernelDCCT_apply, kernelDCCT_apply, max_comm, abs_sub_comm]

/-- At `γ = 1`, the continuous-time DC kernel reduces to the continuous-time TC kernel. -/
@[simp]
theorem kernelDCCT_one_eq_kernelTCCT (α : ℝ) : kernelDCCT α 1 = kernelTCCT α := by
  ext s t; simp [kernelDCCT, kernelTCCT]

/-- The continuous-time Stable Spline (SS) kernel
`k_{SS}(s, t) = α^{max(s, t) + s + t} - (1 / 3) α^{3 max(s, t)}` on `ℝ × ℝ`. -/
noncomputable def kernelSSCT (α : ℝ) (s t : ℝ) : ℝ :=
  α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t)

/-- Definitional expansion of `kernelSSCT`. -/
theorem kernelSSCT_def (α : ℝ) :
    kernelSSCT α = fun s t ↦ α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t) := by rfl

@[simp, grind =]
theorem kernelSSCT_apply (α s t : ℝ) :
    kernelSSCT α s t = α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t) := by rfl

/-- The continuous-time SS kernel is symmetric in `(s, t)`. -/
theorem kernelSSCT_symm (α s t : ℝ) : kernelSSCT α s t = kernelSSCT α t s := by
  rw [kernelSSCT_apply, kernelSSCT_apply, max_comm]; ring_nf

/-- For `0 < α`, the uncurried continuous-time TC kernel is continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_kernelTCCT {α : ℝ} (hα0 : 0 < α) :
    Continuous (Function.uncurry (kernelTCCT α)) := by
  have hfun : Function.uncurry (kernelTCCT α) = fun p : ℝ × ℝ ↦ α ^ max p.1 p.2 := by
    ext ⟨s, t⟩; rfl
  rw [hfun]
  exact continuous_const.rpow (continuous_fst.max continuous_snd) fun _ ↦ Or.inl hα0.ne'

/-- For `0 < α` and `0 < γ`, the uncurried continuous-time DC kernel is continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_kernelDCCT {α γ : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ) :
    Continuous (Function.uncurry (kernelDCCT α γ)) := by
  have hfun : Function.uncurry (kernelDCCT α γ) =
      fun p : ℝ × ℝ ↦ α ^ max p.1 p.2 * γ ^ |p.1 - p.2| := by ext ⟨s, t⟩; rfl
  rw [hfun]
  refine (continuous_const.rpow (continuous_fst.max continuous_snd) fun _ ↦ Or.inl hα0.ne').mul ?_
  exact continuous_const.rpow (continuous_fst.sub continuous_snd).abs fun _ ↦ Or.inl hγ0.ne'

/-- For `0 < α`, the uncurried continuous-time SS kernel is continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_kernelSSCT {α : ℝ} (hα0 : 0 < α) :
    Continuous (Function.uncurry (kernelSSCT α)) := by
  have hfun : Function.uncurry (kernelSSCT α) =
      fun p : ℝ × ℝ ↦ α ^ (max p.1 p.2 + p.1 + p.2) - (1 / 3 : ℝ) * α ^ (3 * max p.1 p.2) := by
    ext ⟨s, t⟩; rfl
  rw [hfun]
  have hmax : Continuous fun p : ℝ × ℝ ↦ max p.1 p.2 := continuous_fst.max continuous_snd
  refine (continuous_const.rpow ((hmax.add continuous_fst).add continuous_snd)
    fun _ ↦ Or.inl hα0.ne').sub ?_
  exact continuous_const.mul <|
    continuous_const.rpow (continuous_const.mul hmax) fun _ ↦ Or.inl hα0.ne'

end StandardKernelsCT

/-! ### Section 2: Mercer Positivity on `ℝ` and on `[0, ∞)` -/

section MercerKernelsCT

/-- Restricting a Mercer kernel `k : X → X → ℝ` to a subset `S : Set X` yields a Mercer kernel on
`S` whenever `k` does not vanish identically on `S × S`. -/
theorem IsMercerKernel.restrict {X : Type*} {k : X → X → ℝ} (hk : IsMercerKernel k)
    {S : Set X} (hne : ∃ s t : S, k s.1 t.1 ≠ 0) :
    IsMercerKernel (fun s t : S ↦ k s.1 t.1) :=
  (isMercerKernel_iff _).mpr
    ⟨fun s t ↦ hk.symm s.1 t.1, hne, fun m t a ↦ hk.posSemidef m (fun i ↦ (t i).1) a⟩

private lemma rpow_max_eq_min_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ) :
    α ^ max s t = min (α ^ s) (α ^ t) := by
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst,
      min_eq_right ((Real.rpow_le_rpow_left_iff_of_base_lt_one hα0 hα1).mpr hst)]
  · rw [max_eq_left hts,
      min_eq_left ((Real.rpow_le_rpow_left_iff_of_base_lt_one hα0 hα1).mpr hts)]

/-- For `0 < α < 1`, the continuous-time TC kernel is a Mercer kernel on `ℝ`. -/
theorem isMercerKernel_kernelTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (kernelTCCT α) := by
  rw [isMercerKernel_iff]
  refine ⟨kernelTCCT_symm α, ⟨0, 0, by simp [kernelTCCT]⟩, fun m t a ↦ ?_⟩
  have hrew : (∑ i : Fin m, ∑ j : Fin m, a i * kernelTCCT α (t i) (t j) * a j) =
      ∑ i : Fin m, ∑ j : Fin m, a i * min (α ^ t i) (α ^ t j) * a j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [kernelTCCT_apply, rpow_max_eq_min_rpow hα0 hα1]
  rw [hrew]
  exact posSemidef_min_of_nonneg m (fun i ↦ α ^ t i) (fun i ↦ Real.rpow_nonneg hα0.le (t i)) a

/-- Rescaling identity relating the continuous-time DC kernel to the TC kernel with parameter
`α γ²`: for `0 < α`, `0 < γ`, and all `s, t ∈ ℝ`,
`kernelDCCT α γ s t = γ ^ (-s) * kernelTCCT (α * γ ^ 2) s t * γ ^ (-t)`. -/
theorem kernelDCCT_eq_mul_kernelTCCT {α γ : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ) (s t : ℝ) :
    kernelDCCT α γ s t = γ ^ (-s) * kernelTCCT (α * γ ^ 2) s t * γ ^ (-t) := by
  have hγ2 : (γ ^ 2 : ℝ) ^ max s t = γ ^ (2 * max s t) := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ0.le]; norm_num
  rw [kernelDCCT_apply, kernelTCCT_apply, Real.mul_rpow hα0.le (sq_nonneg γ), hγ2]
  have hprod : γ ^ (-s) * (α ^ max s t * γ ^ (2 * max s t)) * γ ^ (-t) =
      α ^ max s t * (γ ^ (-s) * γ ^ (2 * max s t) * γ ^ (-t)) := by ring
  rw [hprod, ← Real.rpow_add hγ0, ← Real.rpow_add hγ0]
  congr 2
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [max_eq_left hts, abs_of_nonneg (sub_nonneg.mpr hts)]; ring

/-- For `0 < α` and `0 < γ < α^{-1/2}`, the continuous-time DC kernel is a Mercer kernel on `ℝ`. -/
theorem isMercerKernel_kernelDCCT {α γ : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ)
    (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    IsMercerKernel (kernelDCCT α γ) := by
  let β : ℝ := α * γ ^ 2
  have hβ0 : 0 < β := mul_pos hα0 (sq_pos_of_pos hγ0)
  have hβ1 : β < 1 := by
    have hsq : γ ^ 2 < (α ^ (-(1 / 2 : ℝ))) ^ 2 := pow_lt_pow_left₀ hγ hγ0.le two_ne_zero
    have hinv : (α ^ (-(1 / 2 : ℝ))) ^ 2 = α⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα0.le]; norm_num; exact Real.rpow_neg_one α
    exact (mul_lt_mul_of_pos_left (hinv ▸ hsq) hα0).trans_eq (mul_inv_cancel₀ hα0.ne')
  have hTC := isMercerKernel_kernelTCCT hβ0 hβ1
  rw [isMercerKernel_iff]
  refine ⟨kernelDCCT_symm α γ, ⟨0, 0, by simp [kernelDCCT]⟩, fun m t a ↦ ?_⟩
  have hrew : (∑ i : Fin m, ∑ j : Fin m, a i * kernelDCCT α γ (t i) (t j) * a j) =
      ∑ i : Fin m, ∑ j : Fin m,
        (a i * γ ^ (-t i)) * kernelTCCT β (t i) (t j) * (a j * γ ^ (-t j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [kernelDCCT_eq_mul_kernelTCCT hα0 hγ0]; ring
  rw [hrew]
  exact hTC.posSemidef m t fun i ↦ a i * γ ^ (-t i)

private lemma spline_cubic_eq_two_mul_integral {x y B : ℝ}
    (hx0 : 0 ≤ x) (hxB : x ≤ B) (hy0 : 0 ≤ y) :
    x * y * min x y - (1 / 3 : ℝ) * (min x y) ^ 3 =
      2 * ∫ u in (0 : ℝ)..B, max (x - u) 0 * max (y - u) 0 := by
  let c : ℝ := min x y
  have hc0 : 0 ≤ c := le_min hx0 hy0
  have hcB : c ≤ B := (min_le_left x y).trans hxB
  have hcont : Continuous fun u : ℝ ↦ max (x - u) 0 * max (y - u) 0 :=
    ((continuous_const.sub continuous_id).max continuous_const).mul
      ((continuous_const.sub continuous_id).max continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c B)]
  have hzero : ∫ u in c..B, max (x - u) 0 * max (y - u) 0 = 0 := by
    have hcongr : EqOn (fun u : ℝ ↦ max (x - u) 0 * max (y - u) 0) (fun _ ↦ 0) (uIcc c B) := by
      intro u hu; dsimp only; rw [uIcc_of_le hcB] at hu
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right (sub_nonpos.mpr ((min_eq_left hxy).symm.le.trans hu.1)), zero_mul]
      · rw [max_eq_right (sub_nonpos.mpr ((min_eq_right hyx).symm.le.trans hu.1)), mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hpoly : ∫ u in (0 : ℝ)..c, max (x - u) 0 * max (y - u) 0 =
      ∫ u in (0 : ℝ)..c, (x - u) * (y - u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hc0] at hu
    rw [max_eq_left (sub_nonneg.mpr (hu.2.trans (min_le_left x y))),
      max_eq_left (sub_nonneg.mpr (hu.2.trans (min_le_right x y)))]
  let P : ℝ → ℝ := fun u ↦ x * y * u - (x + y) / 2 * (u * u) + (1 / 3 : ℝ) * (u * u * u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) c, HasDerivAt P ((x - u) * (y - u)) u := fun u _ ↦ by
    have hu := hasDerivAt_id' u
    convert ((hu.const_mul (x * y)).sub ((hu.mul hu).const_mul ((x + y) / 2))).add
      (((hu.mul hu).mul hu).const_mul (1 / 3 : ℝ)) using 1
    simp only [Pi.mul_apply]; ring
  have hint_poly : IntervalIntegrable (fun u : ℝ ↦ (x - u) * (y - u)) volume 0 c :=
    ((continuous_const.sub continuous_id).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 c
  rw [hzero, add_zero, hpoly, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]
  dsimp only [P, c]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]; ring
  · rw [min_eq_right hyx]; ring

/-- For `0 < α < 1`, the continuous-time SS kernel is a Mercer kernel on `ℝ`. -/
theorem isMercerKernel_kernelSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (kernelSSCT α) := by
  rw [isMercerKernel_iff]
  refine ⟨kernelSSCT_symm α, ⟨0, 0, by norm_num [kernelSSCT]⟩, fun m t a ↦ ?_⟩
  let x : Fin m → ℝ := fun i ↦ α ^ t i
  have hx0 : ∀ i : Fin m, 0 ≤ x i := fun i ↦ Real.rpow_nonneg hα0.le (t i)
  let B : ℝ := (∑ k : Fin m, x k) + 1
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun k _ ↦ hx0 k) zero_le_one
  have hxB : ∀ i : Fin m, x i ≤ B := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ hx0 k) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hentry : ∀ i j : Fin m, kernelSSCT α (t i) (t j) =
      2 * ∫ u in (0 : ℝ)..B, max (x i - u) 0 * max (x j - u) 0 := fun i j ↦ by
    have hmin : α ^ max (t i) (t j) = min (x i) (x j) := rpow_max_eq_min_rpow hα0 hα1 (t i) (t j)
    have h1 : α ^ (max (t i) (t j) + t i + t j) = x i * x j * min (x i) (x j) := by
      rw [Real.rpow_add hα0, Real.rpow_add hα0, hmin]; ring
    have h2 : α ^ (3 * max (t i) (t j)) = (min (x i) (x j)) ^ 3 := by
      rw [mul_comm (3 : ℝ), Real.rpow_mul hα0.le, hmin]
      exact Real.rpow_natCast (min (x i) (x j)) 3
    rw [kernelSSCT_apply, h1, h2]
    exact spline_cubic_eq_two_mul_integral (hx0 i) (hxB i) (hx0 j)
  have hcont_term : ∀ i j : Fin m, IntervalIntegrable
      (fun u : ℝ ↦ a i * (max (x i - u) 0 * max (x j - u) 0) * a j) volume 0 B := fun _ _ ↦
    ((continuous_const.mul
      (((continuous_const.sub continuous_id).max continuous_const).mul
        ((continuous_const.sub continuous_id).max continuous_const))).mul
          continuous_const).intervalIntegrable 0 B
  have hcont_row : ∀ i : Fin m, IntervalIntegrable
      (fun u : ℝ ↦ ∑ j : Fin m, a i * (max (x i - u) 0 * max (x j - u) 0) * a j) volume 0 B := by
    intro i
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hcont_term i j with u
    simp
  have hsum_int : (∑ i : Fin m, ∑ j : Fin m, a i * kernelSSCT α (t i) (t j) * a j) =
      2 * ∫ u in (0 : ℝ)..B, (∑ i : Fin m, a i * max (x i - u) 0) ^ 2 := by
    have hsq_exp : ∫ u in (0 : ℝ)..B, (∑ i : Fin m, a i * max (x i - u) 0) ^ 2 =
        ∫ u in (0 : ℝ)..B,
          ∑ i : Fin m, ∑ j : Fin m, a i * (max (x i - u) 0 * max (x j - u) 0) * a j := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq_exp, intervalIntegral.integral_finsetSum (fun i _ ↦ hcont_row i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hcont_term i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrew_fn : (fun u : ℝ ↦ a i * (max (x i - u) 0 * max (x j - u) 0) * a j) =
        fun u : ℝ ↦ (a i * a j) * (max (x i - u) 0 * max (x j - u) 0) := funext fun _ ↦ by ring
    rw [hentry i j, hrew_fn, intervalIntegral.integral_const_mul]; ring
  rw [hsum_int]
  exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hB0 fun _ _ ↦ sq_nonneg _)

/-- Restriction of the continuous-time TC kernel (`0 < α < 1`) to `Set.Ici (0 : ℝ)` is a Mercer
kernel. -/
theorem isMercerKernel_restrict_kernelTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (fun s t : Set.Ici (0 : ℝ) ↦ kernelTCCT α s.1 t.1) :=
  (isMercerKernel_kernelTCCT hα0 hα1).restrict ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩, by simp [kernelTCCT]⟩

/-- Restriction of the continuous-time DC kernel (`0 < α`, `0 < γ < α^{-1/2}`) to
`Set.Ici (0 : ℝ)` is a Mercer kernel. -/
theorem isMercerKernel_restrict_kernelDCCT {α γ : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ)
    (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    IsMercerKernel (fun s t : Set.Ici (0 : ℝ) ↦ kernelDCCT α γ s.1 t.1) :=
  (isMercerKernel_kernelDCCT hα0 hγ0 hγ).restrict ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩, by simp [kernelDCCT]⟩

/-- Restriction of the continuous-time SS kernel (`0 < α < 1`) to `Set.Ici (0 : ℝ)` is a Mercer
kernel. -/
theorem isMercerKernel_restrict_kernelSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMercerKernel (fun s t : Set.Ici (0 : ℝ) ↦ kernelSSCT α s.1 t.1) :=
  (isMercerKernel_kernelSSCT hα0 hα1).restrict
    ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩, by norm_num [kernelSSCT]⟩

end MercerKernelsCT

/-! ### Section 3: Exponential Decay Bounds and Product Integrability on `[0, ∞)²` -/

section KernelIntegrabilityCT

private lemma hasDerivAt_const_rpow_div_log {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ β ^ x / Real.log β) (β ^ s) s := by
  have hlog : Real.log β ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hβ0 hβ1
  convert (Real.hasStrictDerivAt_const_rpow hβ0 s).hasDerivAt.div_const (Real.log β) using 1
  exact (mul_div_cancel_right₀ (β ^ s) hlog).symm

private lemma intervalIntegral_const_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) (a b : ℝ) :
    ∫ s in a..b, β ^ s = (β ^ b - β ^ a) / Real.log β := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ β ^ s) volume a b :=
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl hβ0.ne').intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_const_rpow_div_log hβ0 hβ1 s) hint, sub_div]

private lemma hasDerivAt_const_rpow_neg_div_log {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -γ ^ (-x) / Real.log γ) (γ ^ (-s)) s := by
  have hlog : Real.log γ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hγ0 hγ1
  have hneg : HasDerivAt (fun x : ℝ ↦ γ ^ (-x)) (-(γ ^ (-s) * Real.log γ)) s := by
    convert (Real.hasStrictDerivAt_const_rpow hγ0 (-s)).hasDerivAt.comp s
      (hasDerivAt_id' s).neg using 1
    · rfl
    · ring
  convert hneg.neg.div_const (Real.log γ) using 1
  rw [neg_neg, mul_div_cancel_right₀ _ hlog]

private lemma intervalIntegral_const_rpow_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (a b : ℝ) :
    ∫ s in a..b, γ ^ (-s) = (γ ^ (-a) - γ ^ (-b)) / Real.log γ := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ γ ^ (-s)) volume a b :=
    (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hγ0.ne').intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_const_rpow_neg_div_log hγ0 hγ1 s) hint]
  ring

private lemma tendsto_const_rpow_atTop_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun b : ℝ ↦ β ^ b) atTop (𝓝 0) := by
  have hrew : (fun b : ℝ ↦ β ^ b) = fun b : ℝ ↦ Real.exp (Real.log β * b) :=
    funext fun b ↦ Real.rpow_def_of_pos hβ0 b
  rw [hrew]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (Real.log_neg hβ0 hβ1) tendsto_id)

/-- For `0 < β < 1`, the exponential power function `s ↦ β ^ s` is Bochner integrable on
`[0, ∞)`. -/
theorem integrableOn_rpow_Ici {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun s : ℝ ↦ β ^ s) (Set.Ici (0 : ℝ)) := by
  have hcont : Continuous fun s : ℝ ↦ β ^ s :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl hβ0.ne'
  have htend : Tendsto (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, ‖β ^ s‖) atTop (𝓝 (-1 / Real.log β)) := by
    have hnorm : (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, ‖β ^ s‖) =
        fun b : ℝ ↦ (β ^ b - 1) / Real.log β := funext fun b ↦ by
      simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg hβ0.le _),
        intervalIntegral_const_rpow hβ0 hβ1.ne 0 b, Real.rpow_zero]
    rw [hnorm]
    simpa [neg_div] using
      ((tendsto_const_rpow_atTop_zero hβ0 hβ1).sub_const 1).div_const (Real.log β)
  exact (integrableOn_Ioi_of_intervalIntegral_norm_tendsto (-1 / Real.log β) 0
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_id htend).congr_set_ae Ioi_ae_eq_Ici.symm

/-- For `0 < β < 1`, `∫_{s ∈ [0, ∞)} β ^ s ds = -1 / ln β`. -/
theorem integral_rpow_Ici {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ s in Set.Ici (0 : ℝ), β ^ s = -1 / Real.log β := by
  have hIoi : IntegrableOn (fun s : ℝ ↦ β ^ s) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_Ici hβ0 hβ1).mono_set Ioi_subset_Ici_self
  have htend₂ : Tendsto (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, β ^ s) atTop (𝓝 (-1 / Real.log β)) := by
    have hrew : (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, β ^ s) = fun b : ℝ ↦ (β ^ b - 1) / Real.log β :=
      funext fun b ↦ by rw [intervalIntegral_const_rpow hβ0 hβ1.ne 0 b, Real.rpow_zero]
    rw [hrew]
    simpa [neg_div] using
      ((tendsto_const_rpow_atTop_zero hβ0 hβ1).sub_const 1).div_const (Real.log β)
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id) htend₂

private lemma rpow_half_add_eq_mul {α : ℝ} (hα0 : 0 < α) (s t : ℝ) :
    α ^ ((1 / 2 : ℝ) * (s + t)) = (α ^ (1 / 2 : ℝ)) ^ s * (α ^ (1 / 2 : ℝ)) ^ t := by
  rw [mul_add, Real.rpow_add hα0, Real.rpow_mul hα0.le, Real.rpow_mul hα0.le]

/-- General continuous-time kernel integrability criterion: if `k` is continuous on `[0, ∞)²` and
satisfies `|k(s, t)| ≤ C α^{(s + t) / 2}` on `[0, ∞)²` for `0 < α < 1`, then `k` satisfies
`IsIntegrableKernelCT k`. -/
theorem isIntegrableKernelCT_of_exp_bound {k : ℝ → ℝ → ℝ} {α C : ℝ}
    (hk_cont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hbound : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      |k s t| ≤ C * α ^ ((1 / 2 : ℝ) * (s + t))) :
    IsIntegrableKernelCT k := by
  rw [isIntegrableKernelCT_iff]
  let β : ℝ := α ^ (1 / 2 : ℝ)
  have hf : Integrable (fun s : ℝ ↦ β ^ s) (volume.restrict (Set.Ici (0 : ℝ))) :=
    integrableOn_rpow_Ici (Real.rpow_pos_of_pos hα0 _) (Real.rpow_lt_one hα0.le hα1 (by norm_num))
  have hprod : Integrable (fun p : ℝ × ℝ ↦ C * (β ^ p.1 * β ^ p.2))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) :=
    (hf.smul_prod hf).const_mul C
  rw [Measure.prod_restrict] at hprod
  have hmaj : IntegrableOn (fun p : ℝ × ℝ ↦ C * α ^ ((1 / 2 : ℝ) * (p.1 + p.2)))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) volume :=
    hprod.congr (Eventually.of_forall fun p ↦ by
      dsimp only [β]; rw [← rpow_half_add_eq_mul hα0 p.1 p.2])
  have hmeas_set : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    measurableSet_Ici.prod measurableSet_Ici
  refine hmaj.mono' (hk_cont.aestronglyMeasurable hmeas_set) ?_
  rw [ae_restrict_iff' hmeas_set]
  exact Eventually.of_forall fun p hp ↦ by
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair]; exact hbound p.1 hp.1 p.2 hp.2

/-- Double-integral upper bound `∫_{[0, ∞)²} |k(s, t)| ds dt ≤ 4 C / (ln α)²` under the
exponential decay estimate `|k(s, t)| ≤ C α^{(s + t) / 2}` on `[0, ∞)²`. -/
theorem integral_abs_le_of_exp_bound {k : ℝ → ℝ → ℝ} {α C : ℝ}
    (hk_cont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hbound : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      |k s t| ≤ C * α ^ ((1 / 2 : ℝ) * (s + t))) :
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), |k p.1 p.2| ≤
      4 * C / (Real.log α) ^ 2 := by
  have hk_int : IsIntegrableKernelCT k := isIntegrableKernelCT_of_exp_bound hk_cont hα0 hα1 hbound
  let β : ℝ := α ^ (1 / 2 : ℝ)
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hα0 (1 / 2 : ℝ)
  have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)
  have hf : Integrable (fun s : ℝ ↦ β ^ s) (volume.restrict (Set.Ici (0 : ℝ))) :=
    integrableOn_rpow_Ici hβ0 hβ1
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ C * (β ^ p.1 * β ^ p.2))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) volume := by
    have hp := (hf.smul_prod hf).const_mul C; rwa [Measure.prod_restrict] at hp
  calc
    ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), |k p.1 p.2|
      ≤ ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), C * (β ^ p.1 * β ^ p.2) :=
        setIntegral_mono_on hk_int.abs hprod_int (measurableSet_Ici.prod measurableSet_Ici)
          fun p hp ↦ by
            dsimp only [β]; rw [← rpow_half_add_eq_mul hα0 p.1 p.2]; exact hbound p.1 hp.1 p.2 hp.2
    _ = C * ((∫ s in Set.Ici (0 : ℝ), β ^ s) * (∫ t in Set.Ici (0 : ℝ), β ^ t)) := by
        rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul]
    _ = 4 * C / (Real.log α) ^ 2 := by
        have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
        rw [integral_rpow_Ici hβ0 hβ1, Real.log_rpow hα0 (1 / 2 : ℝ)]
        field_simp [hlog]; ring

/-- Pointwise exponential decay bound `|kernelTCCT α s t| ≤ α^{(s + t) / 2}` for `0 < α < 1`. -/
theorem abs_kernelTCCT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ) :
    |kernelTCCT α s t| ≤ α ^ ((1 / 2 : ℝ) * (s + t)) := by
  rw [kernelTCCT_apply, abs_of_pos (Real.rpow_pos_of_pos hα0 _)]
  refine Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le ?_
  have hs := le_max_left s t; have ht := le_max_right s t; linarith

/-- Pointwise exponential decay bound `|kernelDCCT α γ s t| ≤ α^{(s + t) / 2}` for `0 < α` and
`0 < γ < α^{-1/2}`. -/
theorem abs_kernelDCCT_le {α γ : ℝ} (hα0 : 0 < α) (hγ0 : 0 < γ)
    (hγ : γ < α ^ (-(1 / 2 : ℝ))) (s t : ℝ) :
    |kernelDCCT α γ s t| ≤ α ^ ((1 / 2 : ℝ) * (s + t)) := by
  rw [kernelDCCT_apply,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hγ0 _))]
  have hγ_pow : γ ^ |s - t| ≤ α ^ (-(1 / 2 : ℝ) * |s - t|) :=
    (Real.rpow_le_rpow hγ0.le hγ.le (abs_nonneg _)).trans_eq (Real.rpow_mul hα0.le _ _).symm
  refine (mul_le_mul_of_nonneg_left hγ_pow (Real.rpow_nonneg hα0.le _)).trans_eq ?_
  rw [← Real.rpow_add hα0]
  congr 1
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [max_eq_left hts, abs_of_nonneg (sub_nonneg.mpr hts)]; ring

/-- Pointwise exponential decay bound `|kernelSSCT α s t| ≤ (4 / 3) α^{(s + t) / 2}` on
`[0, ∞) × [0, ∞)` for `0 < α < 1`. -/
theorem abs_kernelSSCT_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |kernelSSCT α s t| ≤ (4 / 3 : ℝ) * α ^ ((1 / 2 : ℝ) * (s + t)) := by
  rw [kernelSSCT_apply]
  have h₁ : α ^ (max s t + s + t) ≤ α ^ ((1 / 2 : ℝ) * (s + t)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le ?_
    have hmax : 0 ≤ max s t := hs.trans (le_max_left s t); linarith
  have h₂ : α ^ (3 * max s t) ≤ α ^ ((1 / 2 : ℝ) * (s + t)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le ?_
    have hms := le_max_left s t; have hmt := le_max_right s t; linarith
  calc
    |α ^ (max s t + s + t) - (1 / 3 : ℝ) * α ^ (3 * max s t)|
      ≤ |α ^ (max s t + s + t)| + |(1 / 3 : ℝ) * α ^ (3 * max s t)| := abs_sub _ _
    _ = α ^ (max s t + s + t) + (1 / 3 : ℝ) * α ^ (3 * max s t) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hα0 _),
          abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _))]
    _ ≤ α ^ ((1 / 2 : ℝ) * (s + t)) + (1 / 3 : ℝ) * α ^ ((1 / 2 : ℝ) * (s + t)) :=
        add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = (4 / 3 : ℝ) * α ^ ((1 / 2 : ℝ) * (s + t)) := by ring

/-- For `0 < α < 1`, the continuous-time TC kernel satisfies `IsIntegrableKernelCT`. -/
theorem isIntegrableKernelCT_kernelTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsIntegrableKernelCT (kernelTCCT α) :=
  isIntegrableKernelCT_of_exp_bound (C := 1)
    (continuous_uncurry_kernelTCCT hα0).continuousOn hα0 hα1
    fun s _ t _ ↦ by rw [one_mul]; exact abs_kernelTCCT_le hα0 hα1 s t

/-- For `0 < α < 1` and `0 < γ < α^{-1/2}`, the continuous-time DC kernel satisfies
`IsIntegrableKernelCT`. -/
theorem isIntegrableKernelCT_kernelDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    IsIntegrableKernelCT (kernelDCCT α γ) :=
  isIntegrableKernelCT_of_exp_bound (C := 1)
    (continuous_uncurry_kernelDCCT hα0 hγ0).continuousOn hα0 hα1
    fun s _ t _ ↦ by rw [one_mul]; exact abs_kernelDCCT_le hα0 hγ0 hγ s t

/-- For `0 < α < 1`, the continuous-time SS kernel satisfies `IsIntegrableKernelCT`. -/
theorem isIntegrableKernelCT_kernelSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsIntegrableKernelCT (kernelSSCT α) :=
  isIntegrableKernelCT_of_exp_bound (C := 4 / 3)
    (continuous_uncurry_kernelSSCT hα0).continuousOn hα0 hα1
    fun _ hs _ ht ↦ abs_kernelSSCT_le hα0 hα1 hs ht

private lemma integrableOn_section_of_exp_bound {f : ℝ → ℝ} {α C t : ℝ}
    (hf : Continuous f) (hα0 : 0 < α) (hα1 : α < 1)
    (hbound : ∀ s ∈ Set.Ici (0 : ℝ), |f s| ≤ C * α ^ ((1 / 2 : ℝ) * (t + s))) :
    IntegrableOn f (Set.Ici (0 : ℝ)) := by
  let β : ℝ := α ^ (1 / 2 : ℝ)
  have hmaj : IntegrableOn (fun s : ℝ ↦ (C * β ^ t) * β ^ s) (Set.Ici (0 : ℝ)) :=
    (integrableOn_rpow_Ici (Real.rpow_pos_of_pos hα0 _)
      (Real.rpow_lt_one hα0.le hα1 (by norm_num))).const_mul (C * β ^ t)
  refine hmaj.mono' hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  exact Eventually.of_forall fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact (hbound s hs).trans_eq (by dsimp only [β]; rw [rpow_half_add_eq_mul hα0 t s, mul_assoc])

/-- For `0 < α < 1` and every `t ∈ ℝ`, `s ↦ kernelTCCT α t s` is Bochner integrable on `[0, ∞)`. -/
theorem integrableOn_kernelTCCT_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ kernelTCCT α t s) (Set.Ici (0 : ℝ)) :=
  integrableOn_section_of_exp_bound (C := 1) (t := t)
    ((continuous_uncurry_kernelTCCT hα0).comp (continuous_const.prodMk continuous_id)) hα0 hα1
    fun s _ ↦ by rw [one_mul]; exact abs_kernelTCCT_le hα0 hα1 t s

/-- For `0 < α < 1`, `0 < γ < α^{-1/2}`, and every `t ∈ ℝ`, `s ↦ kernelDCCT α γ t s` is Bochner
integrable on `[0, ∞)`. -/
theorem integrableOn_kernelDCCT_Ici {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ kernelDCCT α γ t s) (Set.Ici (0 : ℝ)) :=
  integrableOn_section_of_exp_bound (C := 1) (t := t)
    ((continuous_uncurry_kernelDCCT hα0 hγ0).comp (continuous_const.prodMk continuous_id)) hα0 hα1
    fun s _ ↦ by rw [one_mul]; exact abs_kernelDCCT_le hα0 hγ0 hγ t s

/-- For `0 < α < 1` and `0 ≤ t`, `s ↦ kernelSSCT α t s` is Bochner integrable on `[0, ∞)`. -/
theorem integrableOn_kernelSSCT_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ kernelSSCT α t s) (Set.Ici (0 : ℝ)) :=
  integrableOn_section_of_exp_bound (C := 4 / 3) (t := t)
    ((continuous_uncurry_kernelSSCT hα0).comp (continuous_const.prodMk continuous_id)) hα0 hα1
    fun _ hs ↦ abs_kernelSSCT_le hα0 hα1 ht hs

end KernelIntegrabilityCT

/-! ### Section 4: Step Inputs, `psiKernel`, Closed-Form Representers, and Standing Assumption -/

section StepInputAndPsiCT

/-- Piecewise-constant continuous-time step input signal
`u(t) = ∑_{i=0}^{n_s - 1} ξ_i 1_{[s_i, s_{i+1})}(t)` associated with amplitudes `ξ : Fin nS → ℝ`
and breakpoints `s : Fin (nS + 1) → ℝ`. -/
noncomputable def stepInputCT {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin nS, (Set.Ico (s i.castSucc) (s i.succ)).indicator (fun _ ↦ ξ i) t

/-- Definitional expansion of `stepInputCT`. -/
theorem stepInputCT_def {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) :
    stepInputCT ξ s =
      fun t ↦ ∑ i : Fin nS, (Set.Ico (s i.castSucc) (s i.succ)).indicator (fun _ ↦ ξ i) t := by rfl

@[simp, grind =]
theorem stepInputCT_apply {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (t : ℝ) :
    stepInputCT ξ s t =
      ∑ i : Fin nS, (Set.Ico (s i.castSucc) (s i.succ)).indicator (fun _ ↦ ξ i) t := by rfl

/-- Uniform pointwise bound `|stepInputCT ξ s t| ≤ ∑ i, |ξ i|`. -/
theorem abs_stepInputCT_le {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (t : ℝ) :
    |stepInputCT ξ s t| ≤ ∑ i : Fin nS, |ξ i| := by
  rw [stepInputCT_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa [Real.norm_eq_abs] using
    norm_indicator_le_norm_self (s := Set.Ico (s i.castSucc) (s i.succ)) (f := fun _ ↦ ξ i) t

/-- Every piecewise-constant step input `stepInputCT ξ s` is Borel measurable on `ℝ`. -/
theorem measurable_stepInputCT {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) :
    Measurable (stepInputCT ξ s) := by
  rw [stepInputCT_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator measurableSet_Ico

/-- Shifted breakpoint `s̄_i(τ) = max(τ - s_i, 0)` for breakpoint sequence `s : Fin (nS + 1) → ℝ`
at index `i : Fin (nS + 1)` and evaluation time `τ : ℝ`. -/
def shiftedBreakpoint {nS : ℕ} (s : Fin (nS + 1) → ℝ) (i : Fin (nS + 1)) (τ : ℝ) : ℝ :=
  max (τ - s i) 0

/-- Definitional expansion of `shiftedBreakpoint`. -/
theorem shiftedBreakpoint_def {nS : ℕ} (s : Fin (nS + 1) → ℝ) (i : Fin (nS + 1)) :
    shiftedBreakpoint s i = fun τ ↦ max (τ - s i) 0 := by rfl

@[simp, grind =]
theorem shiftedBreakpoint_apply {nS : ℕ} (s : Fin (nS + 1) → ℝ) (i : Fin (nS + 1)) (τ : ℝ) :
    shiftedBreakpoint s i τ = max (τ - s i) 0 := by rfl

/-- Every shifted breakpoint `shiftedBreakpoint s i τ` is non-negative. -/
theorem shiftedBreakpoint_nonneg {nS : ℕ} (s : Fin (nS + 1) → ℝ) (i : Fin (nS + 1)) (τ : ℝ) :
    0 ≤ shiftedBreakpoint s i τ := le_max_right _ _

/-- If the breakpoint sequence `s` is monotone, then `shiftedBreakpoint s · τ` is antitone. -/
theorem shiftedBreakpoint_antitone {nS : ℕ} {s : Fin (nS + 1) → ℝ} (hs : Monotone s) (τ : ℝ) :
    Antitone (fun i : Fin (nS + 1) ↦ shiftedBreakpoint s i τ) :=
  fun _ _ hij ↦ max_le_max_right 0 (sub_le_sub_left (hs hij) τ)

/-- Clamping function `η(t, a, b) = min(max(t, a), b)` used in the closed-form expressions for
`ψ_{TC}`, `ψ_{DC}`, and `ψ_{SS}`. -/
def etaClamp (t a b : ℝ) : ℝ := min (max t a) b

/-- Definitional expansion of `etaClamp`. -/
theorem etaClamp_def : etaClamp = fun t a b ↦ min (max t a) b := by rfl

@[simp, grind =]
theorem etaClamp_apply (t a b : ℝ) : etaClamp t a b = min (max t a) b := by rfl

/-- General kernel interval-integral functional `ψ(t, a, b) = ∫_a^b k(t, s) ds`. -/
noncomputable def psiKernel (k : ℝ → ℝ → ℝ) (t a b : ℝ) : ℝ := ∫ s in a..b, k t s

/-- Definitional expansion of `psiKernel`. -/
theorem psiKernel_def (k : ℝ → ℝ → ℝ) : psiKernel k = fun t a b ↦ ∫ s in a..b, k t s := by rfl

@[simp, grind =]
theorem psiKernel_apply (k : ℝ → ℝ → ℝ) (t a b : ℝ) : psiKernel k t a b = ∫ s in a..b, k t s := by
  rfl

private lemma shifted_Ico_ae_eq_Ioc {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    ({s' : ℝ | 0 ≤ s' ∧ τ - s' ∈ Set.Ico a b} : Set ℝ) =ᵐ[volume]
      Set.Ioc (max (τ - b) 0) (max (τ - a) 0) := by
  by_cases hτa : τ < a
  · have hempty : ({s' : ℝ | 0 ≤ s' ∧ τ - s' ∈ Set.Ico a b} : Set ℝ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ha, _⟩ ↦ by linarith
    have hrhs : Set.Ioc (max (τ - b) 0) (max (τ - a) 0) = ∅ := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    rw [hempty, hrhs]
  · push Not at hτa
    by_cases hτb : b ≤ τ
    · have heq : ({s' : ℝ | 0 ≤ s' ∧ τ - s' ∈ Set.Ico a b} : Set ℝ) =
          Set.Ioc (max (τ - b) 0) (max (τ - a) 0) := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ext s'; simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc]
        exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
      rw [heq]
    · push Not at hτb
      have heq : ({s' : ℝ | 0 ≤ s' ∧ τ - s' ∈ Set.Ico a b} : Set ℝ) =
          Set.Icc 0 (max (τ - a) 0) := by
        ext s'; simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc]
        rw [max_eq_left (by linarith)]
        exact ⟨fun ⟨hs', ha, _⟩ ↦ ⟨hs', by linarith⟩,
          fun ⟨hs', _⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
      rw [heq, max_eq_right (show τ - b ≤ 0 by linarith)]
      exact Ioc_ae_eq_Icc.symm

private lemma indicator_Ici_mul_Ico_ae_eq (g : ℝ → ℝ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    (Set.Ici (0 : ℝ)).indicator (fun s' ↦ g s' * (Set.Ico a b).indicator (fun _ ↦ c) (τ - s'))
      =ᵐ[volume]
    (Set.Ioc (max (τ - b) 0) (max (τ - a) 0)).indicator (fun s' ↦ c * g s') := by
  let S : Set ℝ := {s' : ℝ | 0 ≤ s' ∧ τ - s' ∈ Set.Ico a b}
  have hpoint :
      (Set.Ici (0 : ℝ)).indicator (fun s' ↦ g s' * (Set.Ico a b).indicator (fun _ ↦ c) (τ - s')) =
        S.indicator (fun s' ↦ c * g s') := by
    ext s'
    by_cases hs' : 0 ≤ s'
    · by_cases hmem : τ - s' ∈ Set.Ico a b
      · rw [Set.indicator_of_mem (show s' ∈ Set.Ici 0 from hs'), Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show s' ∈ S from ⟨hs', hmem⟩), mul_comm]
      · rw [Set.indicator_of_mem (show s' ∈ Set.Ici 0 from hs'), Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (show s' ∉ S from fun h ↦ hmem h.2), mul_zero]
    · rw [Set.indicator_of_notMem (show s' ∉ Set.Ici 0 from hs'),
        Set.indicator_of_notMem (show s' ∉ S from fun h ↦ hs' h.1)]
  rw [hpoint]
  exact indicator_ae_eq_of_ae_eq_set (shifted_Ico_ae_eq_Ioc hab τ)

/-- Reduction of the causal kernel integral against a piecewise-constant step input to a linear
combination of `psiKernel` evaluations at shifted breakpoints, assuming local integrability on
each compact interval `[0, b]`. -/
theorem integral_kernel_stepInputCT_eq_sum_psiKernel_of_localIntegrable {nS : ℕ}
    (k : ℝ → ℝ → ℝ) (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (t τ : ℝ) (hk : ∀ b : ℝ, 0 ≤ b → IntegrableOn (fun s' ↦ k t s') (Set.Icc (0 : ℝ) b)) :
    ∫ s' in Set.Ici (0 : ℝ), k t s' * stepInputCT ξ s (τ - s') =
      ∑ i : Fin nS, ξ i *
        psiKernel k t (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) := by
  have hexpand : (fun s' : ℝ ↦ k t s' * stepInputCT ξ s (τ - s')) =
      fun s' : ℝ ↦ ∑ i : Fin nS,
        k t s' * (Set.Ico (s i.castSucc) (s i.succ)).indicator (fun _ ↦ ξ i) (τ - s') :=
    funext fun _ ↦ by rw [stepInputCT_apply, Finset.mul_sum]
  have hint_term : ∀ i : Fin nS, IntegrableOn
      (fun s' : ℝ ↦ k t s' * (Set.Ico (s i.castSucc) (s i.succ)).indicator (fun _ ↦ ξ i) (τ - s'))
      (Set.Ici (0 : ℝ)) := fun i ↦ by
    have hsi : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ i)
    let a' : ℝ := max (τ - s i.succ) 0
    let b' : ℝ := max (τ - s i.castSucc) 0
    have hsub : Set.Ioc a' b' ⊆ Set.Icc (0 : ℝ) b' :=
      fun x hx ↦ ⟨(le_max_right _ _).trans hx.1.le, hx.2⟩
    have hint_rhs : Integrable ((Set.Ioc a' b').indicator (fun s' ↦ ξ i * k t s')) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact ((hk b' (le_max_right _ _)).mono_set hsub).const_mul (ξ i)
    rw [← integrable_indicator_iff measurableSet_Ici]
    exact hint_rhs.congr (indicator_Ici_mul_Ico_ae_eq (fun s' ↦ k t s') (ξ i) hsi τ).symm
  rw [hexpand, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ i)
  have hab' : shiftedBreakpoint s i.succ τ ≤ shiftedBreakpoint s i.castSucc τ :=
    shiftedBreakpoint_antitone hs_mono τ (Fin.castSucc_le_succ i)
  rw [← integral_indicator measurableSet_Ici,
    integral_congr_ae (indicator_Ici_mul_Ico_ae_eq (fun s' ↦ k t s') (ξ i) hsi τ),
    integral_indicator measurableSet_Ioc, integral_const_mul, psiKernel_apply,
    intervalIntegral.integral_of_le hab', shiftedBreakpoint_apply, shiftedBreakpoint_apply]

/-- Closed-form decomposition of the causal kernel-step-input integral in terms of `psiKernel` and
`shiftedBreakpoint` when `s' ↦ k t s'` is Bochner integrable on `[0, ∞)`. -/
theorem integral_kernel_stepInputCT_eq_sum_psiKernel {nS : ℕ}
    (k : ℝ → ℝ → ℝ) (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (t τ : ℝ) (hk : IntegrableOn (fun s' ↦ k t s') (Set.Ici (0 : ℝ))) :
    ∫ s' in Set.Ici (0 : ℝ), k t s' * stepInputCT ξ s (τ - s') =
      ∑ i : Fin nS, ξ i *
        psiKernel k t (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) :=
  integral_kernel_stepInputCT_eq_sum_psiKernel_of_localIntegrable k ξ hs_mono t τ
    fun _ _ ↦ hk.mono_set Icc_subset_Ici_self

/-- Closed-form decomposition of the causal kernel-step-input integral in terms of `psiKernel` and
`shiftedBreakpoint` when `s' ↦ k t s'` is continuous on `[0, ∞)`. -/
theorem integral_kernel_stepInputCT_eq_sum_psiKernel_of_continuousOn {nS : ℕ}
    (k : ℝ → ℝ → ℝ) (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (t τ : ℝ) (hk : ContinuousOn (fun s' ↦ k t s') (Set.Ici (0 : ℝ))) :
    ∫ s' in Set.Ici (0 : ℝ), k t s' * stepInputCT ξ s (τ - s') =
      ∑ i : Fin nS, ξ i *
        psiKernel k t (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) :=
  integral_kernel_stepInputCT_eq_sum_psiKernel_of_localIntegrable k ξ hs_mono t τ
    fun _ _ ↦ (hk.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc

/-- Closed-form step-response representer expansion for the continuous-time causal convolution
operator `convOpCT` applied to the kernel section `kernelSection k t`. -/
theorem convOpCT_stepInputCT_kernelSection_eq_sum_psiKernel {nS : ℕ}
    (k : ℝ → ℝ → ℝ) (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s)
    (t τ : ℝ) (hk : IntegrableOn (fun s' ↦ k t s') (Set.Ici (0 : ℝ))) :
    convOpCT (stepInputCT ξ s) τ (kernelSection k t) =
      ∑ i : Fin nS, ξ i *
        psiKernel k t (shiftedBreakpoint s i.succ τ) (shiftedBreakpoint s i.castSucc τ) := by
  rw [convOpCT_def, kernelSection_def]
  exact integral_kernel_stepInputCT_eq_sum_psiKernel k ξ hs_mono t τ hk

/-- Closed-form expression `ψ_{TC}(t, a, b)` for the interval integral of the continuous-time TC
kernel over `[a, b]`. -/
noncomputable def psiTCCT (α t a b : ℝ) : ℝ :=
  (etaClamp t a b - a) * α ^ t + (α ^ b - α ^ etaClamp t a b) / Real.log α

/-- Definitional expansion of `psiTCCT`. -/
theorem psiTCCT_def (α : ℝ) :
    psiTCCT α = fun t a b ↦
      (etaClamp t a b - a) * α ^ t + (α ^ b - α ^ etaClamp t a b) / Real.log α := by rfl

@[simp, grind =]
theorem psiTCCT_apply (α t a b : ℝ) :
    psiTCCT α t a b =
      (etaClamp t a b - a) * α ^ t + (α ^ b - α ^ etaClamp t a b) / Real.log α := by rfl

/-- Closed-form expression `ψ_{DC}(t, a, b)` for the interval integral of the continuous-time DC
kernel over `[a, b]`, extended continuously at `γ = 1` via `psiTCCT α t a b`. -/
noncomputable def psiDCCT (α γ t a b : ℝ) : ℝ :=
  if γ = 1 then psiTCCT α t a b
  else
    (γ ^ (-a) - γ ^ (-etaClamp t a b)) / Real.log γ * (α * γ) ^ t +
      ((α * γ) ^ b - (α * γ) ^ etaClamp t a b) / Real.log (α * γ) * γ ^ (-t)

/-- Definitional expansion of `psiDCCT`. -/
theorem psiDCCT_def (α γ : ℝ) :
    psiDCCT α γ = fun t a b ↦
      if γ = 1 then psiTCCT α t a b
      else
        (γ ^ (-a) - γ ^ (-etaClamp t a b)) / Real.log γ * (α * γ) ^ t +
          ((α * γ) ^ b - (α * γ) ^ etaClamp t a b) / Real.log (α * γ) * γ ^ (-t) := by rfl

/-- Pointwise evaluation of `psiDCCT`. -/
theorem psiDCCT_apply (α γ t a b : ℝ) :
    psiDCCT α γ t a b =
      if γ = 1 then psiTCCT α t a b
      else
        (γ ^ (-a) - γ ^ (-etaClamp t a b)) / Real.log γ * (α * γ) ^ t +
          ((α * γ) ^ b - (α * γ) ^ etaClamp t a b) / Real.log (α * γ) * γ ^ (-t) := by rfl

/-- At `γ = 1`, `psiDCCT α 1 t a b = psiTCCT α t a b`. -/
@[simp, grind =]
theorem psiDCCT_one (α t a b : ℝ) : psiDCCT α 1 t a b = psiTCCT α t a b := by
  simp [psiDCCT]

/-- For `γ ≠ 1`, `psiDCCT` takes the non-degenerate DC logarithmic form. -/
theorem psiDCCT_of_ne_one {α γ : ℝ} (hγ1 : γ ≠ 1) (t a b : ℝ) :
    psiDCCT α γ t a b =
      (γ ^ (-a) - γ ^ (-etaClamp t a b)) / Real.log γ * (α * γ) ^ t +
        ((α * γ) ^ b - (α * γ) ^ etaClamp t a b) / Real.log (α * γ) * γ ^ (-t) := by
  simp [psiDCCT, hγ1]

/-- Closed-form expression `ψ_{SS}(t, a, b)` for the interval integral of the continuous-time SS
kernel over `[a, b]`. -/
noncomputable def psiSSCT (α t a b : ℝ) : ℝ :=
  (α ^ etaClamp t a b - α ^ a) / Real.log α * α ^ (2 * t) +
    (α ^ (2 * b) - α ^ (2 * etaClamp t a b)) / (2 * Real.log α) * α ^ t -
    (1 / 3 : ℝ) * (etaClamp t a b - a) * α ^ (3 * t) -
    (α ^ (3 * b) - α ^ (3 * etaClamp t a b)) / (9 * Real.log α)

/-- Definitional expansion of `psiSSCT`. -/
theorem psiSSCT_def (α : ℝ) :
    psiSSCT α = fun t a b ↦
      (α ^ etaClamp t a b - α ^ a) / Real.log α * α ^ (2 * t) +
        (α ^ (2 * b) - α ^ (2 * etaClamp t a b)) / (2 * Real.log α) * α ^ t -
        (1 / 3 : ℝ) * (etaClamp t a b - a) * α ^ (3 * t) -
        (α ^ (3 * b) - α ^ (3 * etaClamp t a b)) / (9 * Real.log α) := by rfl

@[simp, grind =]
theorem psiSSCT_apply (α t a b : ℝ) :
    psiSSCT α t a b =
      (α ^ etaClamp t a b - α ^ a) / Real.log α * α ^ (2 * t) +
        (α ^ (2 * b) - α ^ (2 * etaClamp t a b)) / (2 * Real.log α) * α ^ t -
        (1 / 3 : ℝ) * (etaClamp t a b - a) * α ^ (3 * t) -
        (α ^ (3 * b) - α ^ (3 * etaClamp t a b)) / (9 * Real.log α) := by rfl

private lemma le_etaClamp_left {t a b : ℝ} (hab : a ≤ b) : a ≤ etaClamp t a b :=
  le_min (le_max_right t a) hab

private lemma etaClamp_le_right (t a b : ℝ) : etaClamp t a b ≤ b :=
  min_le_right (max t a) b

private lemma etaClamp_le_of_lt_left {t a b : ℝ} (h : a < etaClamp t a b) :
    etaClamp t a b ≤ t := by
  rw [etaClamp_apply] at h ⊢
  by_cases hta : t ≤ a
  · rw [max_eq_right hta] at h; exact absurd (min_le_left a b) h.not_ge
  · push Not at hta; rw [max_eq_left hta.le]; exact min_le_left t b

private lemma le_etaClamp_of_lt_right {t a b : ℝ} (h : etaClamp t a b < b) :
    t ≤ etaClamp t a b := by
  rw [etaClamp_apply] at h ⊢
  by_cases hmb : b ≤ max t a
  · rw [min_eq_right hmb] at h; exact absurd le_rfl h.not_ge
  · push Not at hmb; rw [min_eq_left hmb.le]; exact le_max_left t a

/-- Closed-form interval integral for the continuous-time TC kernel: for `0 < α < 1` and `a ≤ b`,
`psiKernel (kernelTCCT α) t a b = psiTCCT α t a b`. -/
theorem psiKernel_kernelTCCT {α t a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hab : a ≤ b) :
    psiKernel (kernelTCCT α) t a b = psiTCCT α t a b := by
  let c : ℝ := etaClamp t a b
  have hac : a ≤ c := le_etaClamp_left hab
  have hcb : c ≤ b := etaClamp_le_right t a b
  have hcont : Continuous fun s : ℝ ↦ kernelTCCT α t s :=
    (continuous_uncurry_kernelTCCT hα0).comp (continuous_const.prodMk continuous_id)
  rw [psiKernel_apply, psiTCCT_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)]
  have hleft : ∫ s in a..c, kernelTCCT α t s = (c - a) * α ^ t := by
    rcases hac.eq_or_lt with h_eq | hlt
    · simp [← h_eq]
    · have hcongr : EqOn (fun s : ℝ ↦ kernelTCCT α t s) (fun _ ↦ α ^ t) (uIcc a c) := fun s hs ↦ by
        dsimp only; rw [uIcc_of_le hac] at hs
        rw [kernelTCCT_apply, max_eq_left (hs.2.trans (etaClamp_le_of_lt_left hlt))]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hright : ∫ s in c..b, kernelTCCT α t s = (α ^ b - α ^ c) / Real.log α := by
    rcases hcb.eq_or_lt with h_eq | hlt
    · simp [h_eq]
    · have hcongr : EqOn (fun s : ℝ ↦ kernelTCCT α t s) (fun s ↦ α ^ s) (uIcc c b) := fun s hs ↦ by
        dsimp only; rw [uIcc_of_le hcb] at hs
        rw [kernelTCCT_apply, max_eq_right ((le_etaClamp_of_lt_right hlt).trans hs.1)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_const_rpow hα0 hα1.ne c b]
  rw [hleft, hright]

private lemma mul_gamma_lt_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : γ < α ^ (-(1 / 2 : ℝ))) : α * γ < 1 := by
  calc
    α * γ < α * α ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_left hγ hα0
    _ = α ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by rw [Real.rpow_add hα0, Real.rpow_one]
    _ = α ^ (1 / 2 : ℝ) := by norm_num
    _ < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)

/-- Closed-form interval integral for the continuous-time DC kernel: for `0 < α < 1`,
`0 < γ < α^{-1/2}` (including `γ = 1`), and `a ≤ b`,
`psiKernel (kernelDCCT α γ) t a b = psiDCCT α γ t a b`. -/
theorem psiKernel_kernelDCCT {α γ t a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (hab : a ≤ b) :
    psiKernel (kernelDCCT α γ) t a b = psiDCCT α γ t a b := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [kernelDCCT_one_eq_kernelTCCT, psiDCCT_one]
    exact psiKernel_kernelTCCT hα0 hα1 hab
  · let c : ℝ := etaClamp t a b
    have hac : a ≤ c := le_etaClamp_left hab
    have hcb : c ≤ b := etaClamp_le_right t a b
    have hcont : Continuous fun s : ℝ ↦ kernelDCCT α γ t s :=
      (continuous_uncurry_kernelDCCT hα0 hγ0).comp (continuous_const.prodMk continuous_id)
    rw [psiKernel_apply, psiDCCT_of_ne_one hγ1,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)]
    have hleft : ∫ s in a..c, kernelDCCT α γ t s =
        (γ ^ (-a) - γ ^ (-c)) / Real.log γ * (α * γ) ^ t := by
      rcases hac.eq_or_lt with h_eq | hlt
      · simp [← h_eq]
      · have hcongr : EqOn (fun s : ℝ ↦ kernelDCCT α γ t s)
            (fun s ↦ (α * γ) ^ t * γ ^ (-s)) (uIcc a c) := fun s hs ↦ by
          dsimp only; rw [uIcc_of_le hac] at hs
          have hst : s ≤ t := hs.2.trans (etaClamp_le_of_lt_left hlt)
          rw [kernelDCCT_apply, max_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst),
            sub_eq_add_neg, Real.rpow_add hγ0, Real.mul_rpow hα0.le hγ0.le]; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral_const_rpow_neg hγ0 hγ1 a c, mul_comm]
    have hright : ∫ s in c..b, kernelDCCT α γ t s =
        ((α * γ) ^ b - (α * γ) ^ c) / Real.log (α * γ) * γ ^ (-t) := by
      rcases hcb.eq_or_lt with h_eq | hlt
      · simp [h_eq]
      · have hcongr : EqOn (fun s : ℝ ↦ kernelDCCT α γ t s)
            (fun s ↦ (α * γ) ^ s * γ ^ (-t)) (uIcc c b) := fun s hs ↦ by
          dsimp only; rw [uIcc_of_le hcb] at hs
          have hts : t ≤ s := (le_etaClamp_of_lt_right hlt).trans hs.1
          have habs : |t - s| = s + -t := by rw [abs_of_nonpos (sub_nonpos.mpr hts)]; ring
          rw [kernelDCCT_apply, max_eq_right hts, habs, Real.rpow_add hγ0,
            Real.mul_rpow hα0.le hγ0.le]; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
          intervalIntegral_const_rpow (mul_pos hα0 hγ0) (mul_gamma_lt_one hα0 hα1 hγ).ne c b]
    rw [hleft, hright]

/-- Closed-form interval integral for the continuous-time SS kernel: for `0 < α < 1` and `a ≤ b`,
`psiKernel (kernelSSCT α) t a b = psiSSCT α t a b`. -/
theorem psiKernel_kernelSSCT {α t a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hab : a ≤ b) :
    psiKernel (kernelSSCT α) t a b = psiSSCT α t a b := by
  let c : ℝ := etaClamp t a b
  have hac : a ≤ c := le_etaClamp_left hab
  have hcb : c ≤ b := etaClamp_le_right t a b
  have hα2_pos : 0 < α ^ (2 : ℝ) := Real.rpow_pos_of_pos hα0 2
  have hα2_lt : α ^ (2 : ℝ) < 1 := Real.rpow_lt_one hα0.le hα1 zero_lt_two
  have hα3_pos : 0 < α ^ (3 : ℝ) := Real.rpow_pos_of_pos hα0 3
  have hα3_lt : α ^ (3 : ℝ) < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)
  have hcont₁ : Continuous fun s : ℝ ↦ α ^ (max t s + t + s) :=
    continuous_const.rpow
      (((continuous_const.max continuous_id).add continuous_const).add continuous_id)
      fun _ ↦ Or.inl hα0.ne'
  rw [psiKernel_apply]
  have hsub : (∫ s in a..b, kernelSSCT α t s) =
      (∫ s in a..b, α ^ (max t s + t + s)) -
        (1 / 3 : ℝ) * ∫ s in a..b, kernelTCCT (α ^ (3 : ℝ)) t s := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hcont₁.intervalIntegrable a b)]
    · exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [kernelSSCT_apply, kernelTCCT_apply, ← Real.rpow_mul hα0.le]
    · exact (continuous_const.mul <|
        continuous_const.rpow (continuous_const.max continuous_id)
          fun _ ↦ Or.inl hα3_pos.ne').intervalIntegrable a b
  have hfirst : (∫ s in a..b, α ^ (max t s + t + s)) =
      (α ^ c - α ^ a) / Real.log α * α ^ (2 * t) +
        (α ^ (2 * b) - α ^ (2 * c)) / (2 * Real.log α) * α ^ t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont₁.intervalIntegrable a c) (hcont₁.intervalIntegrable c b)]
    have hleft :
        (∫ s in a..c, α ^ (max t s + t + s)) = (α ^ c - α ^ a) / Real.log α * α ^ (2 * t) := by
      rcases hac.eq_or_lt with h_eq | hlt
      · simp [← h_eq]
      · have hcongr : EqOn (fun s : ℝ ↦ α ^ (max t s + t + s))
            (fun s ↦ α ^ s * α ^ (2 * t)) (uIcc a c) := fun s hs ↦ by
          dsimp only; rw [uIcc_of_le hac] at hs
          rw [max_eq_left (hs.2.trans (etaClamp_le_of_lt_left hlt)), ← Real.rpow_add hα0]
          congr 1; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
          intervalIntegral_const_rpow hα0 hα1.ne a c]
    have hright : (∫ s in c..b, α ^ (max t s + t + s)) =
        (α ^ (2 * b) - α ^ (2 * c)) / (2 * Real.log α) * α ^ t := by
      rcases hcb.eq_or_lt with h_eq | hlt
      · simp [h_eq]
      · have hcongr : EqOn (fun s : ℝ ↦ α ^ (max t s + t + s))
            (fun s ↦ (α ^ (2 : ℝ)) ^ s * α ^ t) (uIcc c b) := fun s hs ↦ by
          dsimp only; rw [uIcc_of_le hcb] at hs
          rw [max_eq_right ((le_etaClamp_of_lt_right hlt).trans hs.1), ← Real.rpow_mul hα0.le,
            ← Real.rpow_add hα0]
          congr 1; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
          intervalIntegral_const_rpow hα2_pos hα2_lt.ne c b, Real.log_rpow hα0 2,
          ← Real.rpow_mul hα0.le, ← Real.rpow_mul hα0.le]
    rw [hleft, hright]
  have htc3 := psiKernel_kernelTCCT (t := t) hα3_pos hα3_lt hab
  rw [psiKernel_apply, psiTCCT_apply, Real.log_rpow hα0 3, ← Real.rpow_mul hα0.le,
    ← Real.rpow_mul hα0.le, ← Real.rpow_mul hα0.le] at htc3
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  rw [hsub, hfirst, htc3, psiSSCT_apply]; dsimp only [c]; field_simp [hlog]; ring

/-- Closed-form continuous-time steady-state gain representer section
`φ_{0,t} = (t - 1 / ln α) α^t` for the TC kernel. -/
noncomputable def phiZeroTCCT (α t : ℝ) : ℝ := (t - 1 / Real.log α) * α ^ t

/-- Definitional expansion of `phiZeroTCCT`. -/
theorem phiZeroTCCT_def (α : ℝ) : phiZeroTCCT α = fun t ↦ (t - 1 / Real.log α) * α ^ t := by rfl

@[simp, grind =]
theorem phiZeroTCCT_apply (α t : ℝ) : phiZeroTCCT α t = (t - 1 / Real.log α) * α ^ t := by rfl

/-- Closed-form continuous-time steady-state gain representer section
`φ_{0,t} = -((1 - γ^t) / ln γ + 1 / ln(α γ)) α^t` for the DC kernel, extended continuously at
`γ = 1` via `phiZeroTCCT α t`. -/
noncomputable def phiZeroDCCT (α γ t : ℝ) : ℝ :=
  if γ = 1 then phiZeroTCCT α t
  else -((1 - γ ^ t) / Real.log γ + 1 / Real.log (α * γ)) * α ^ t

/-- Definitional expansion of `phiZeroDCCT`. -/
theorem phiZeroDCCT_def (α γ : ℝ) :
    phiZeroDCCT α γ = fun t ↦
      if γ = 1 then phiZeroTCCT α t
      else -((1 - γ ^ t) / Real.log γ + 1 / Real.log (α * γ)) * α ^ t := by rfl

/-- Pointwise evaluation of `phiZeroDCCT`. -/
theorem phiZeroDCCT_apply (α γ t : ℝ) :
    phiZeroDCCT α γ t =
      if γ = 1 then phiZeroTCCT α t
      else -((1 - γ ^ t) / Real.log γ + 1 / Real.log (α * γ)) * α ^ t := by rfl

/-- At `γ = 1`, `phiZeroDCCT α 1 t = phiZeroTCCT α t`. -/
@[simp, grind =]
theorem phiZeroDCCT_one (α t : ℝ) : phiZeroDCCT α 1 t = phiZeroTCCT α t := by
  simp [phiZeroDCCT]

/-- For `γ ≠ 1`, `phiZeroDCCT` takes the non-degenerate DC logarithmic form. -/
theorem phiZeroDCCT_of_ne_one {α γ : ℝ} (hγ1 : γ ≠ 1) (t : ℝ) :
    phiZeroDCCT α γ t = -((1 - γ ^ t) / Real.log γ + 1 / Real.log (α * γ)) * α ^ t := by
  simp [phiZeroDCCT, hγ1]

/-- Closed-form continuous-time steady-state gain representer section
`φ_{0,t} = ((11 / (18 ln α)) α^t - 1 / ln α - t α^t / 3) α^{2 t}` for the SS kernel. -/
noncomputable def phiZeroSSCT (α t : ℝ) : ℝ :=
  (11 / (18 * Real.log α) * α ^ t - 1 / Real.log α - t * α ^ t / 3) * α ^ (2 * t)

/-- Definitional expansion of `phiZeroSSCT`. -/
theorem phiZeroSSCT_def (α : ℝ) :
    phiZeroSSCT α = fun t ↦
      (11 / (18 * Real.log α) * α ^ t - 1 / Real.log α - t * α ^ t / 3) * α ^ (2 * t) := by rfl

@[simp, grind =]
theorem phiZeroSSCT_apply (α t : ℝ) :
    phiZeroSSCT α t =
      (11 / (18 * Real.log α) * α ^ t - 1 / Real.log α - t * α ^ t / 3) * α ^ (2 * t) := by rfl

/-- Closed-form half-line section integral for the continuous-time TC kernel: for `0 < α < 1` and
`0 ≤ t`, `∫_{s ∈ [0, ∞)} kernelTCCT α t s ds = phiZeroTCCT α t`. -/
theorem integral_kernelTCCT_eq_phiZeroTCCT {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ s in Set.Ici (0 : ℝ), kernelTCCT α t s = phiZeroTCCT α t := by
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ kernelTCCT α t s) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_kernelTCCT_Ici hα0 hα1 t).mono_set Ioi_subset_Ici_self
  have htend₂ :
      Tendsto (fun b : ℝ ↦ psiKernel (kernelTCCT α) t 0 b) atTop (𝓝 (phiZeroTCCT α t)) := by
    have hev : (fun b : ℝ ↦ psiKernel (kernelTCCT α) t 0 b) =ᶠ[atTop]
        fun b : ℝ ↦ t * α ^ t + (α ^ b - α ^ t) / Real.log α := by
      filter_upwards [eventually_ge_atTop t] with b htb
      rw [psiKernel_kernelTCCT hα0 hα1 (ht.trans htb), psiTCCT_apply,
        etaClamp_apply, max_eq_left ht, min_eq_left htb, sub_zero]
    refine Tendsto.congr' hev.symm ?_
    have heq : phiZeroTCCT α t = t * α ^ t + (0 - α ^ t) / Real.log α := by
      rw [phiZeroTCCT_apply]; ring
    rw [heq]
    exact (tendsto_const_nhds (x := t * α ^ t)).add
      (((tendsto_const_rpow_atTop_zero hα0 hα1).sub_const (α ^ t)).div_const (Real.log α))
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id) htend₂

/-- Closed-form half-line section integral for the continuous-time DC kernel: for `0 < α < 1`,
`0 < γ < α^{-1/2}` (including `γ = 1`), and `0 ≤ t`,
`∫_{s ∈ [0, ∞)} kernelDCCT α γ t s ds = phiZeroDCCT α γ t`. -/
theorem integral_kernelDCCT_eq_phiZeroDCCT {α γ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (ht : 0 ≤ t) :
    ∫ s in Set.Ici (0 : ℝ), kernelDCCT α γ t s = phiZeroDCCT α γ t := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [kernelDCCT_one_eq_kernelTCCT, phiZeroDCCT_one]
    exact integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 ht
  · have hαγ0 : 0 < α * γ := mul_pos hα0 hγ0
    have hαγ1 : α * γ < 1 := mul_gamma_lt_one hα0 hα1 hγ
    have hint_Ioi : IntegrableOn (fun s : ℝ ↦ kernelDCCT α γ t s) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_kernelDCCT_Ici hα0 hα1 hγ0 hγ t).mono_set Ioi_subset_Ici_self
    have htend₂ :
        Tendsto (fun b : ℝ ↦ psiKernel (kernelDCCT α γ) t 0 b) atTop (𝓝 (phiZeroDCCT α γ t)) := by
      have hev : (fun b : ℝ ↦ psiKernel (kernelDCCT α γ) t 0 b) =ᶠ[atTop]
          fun b : ℝ ↦ (1 - γ ^ (-t)) / Real.log γ * (α * γ) ^ t +
            ((α * γ) ^ b - (α * γ) ^ t) / Real.log (α * γ) * γ ^ (-t) := by
        filter_upwards [eventually_ge_atTop t] with b htb
        rw [psiKernel_kernelDCCT hα0 hα1 hγ0 hγ (ht.trans htb), psiDCCT_of_ne_one hγ1,
          etaClamp_apply, max_eq_left ht, min_eq_left htb, neg_zero, Real.rpow_zero]
      refine Tendsto.congr' hev.symm ?_
      have hcancel : γ ^ (-t) * γ ^ t = 1 := by
        rw [← Real.rpow_add hγ0, neg_add_cancel, Real.rpow_zero]
      have heq : phiZeroDCCT α γ t =
          (1 - γ ^ (-t)) / Real.log γ * (α * γ) ^ t +
            (0 - (α * γ) ^ t) / Real.log (α * γ) * γ ^ (-t) := by
        rw [phiZeroDCCT_of_ne_one hγ1, Real.mul_rpow hα0.le hγ0.le]
        linear_combination
          (α ^ t / Real.log γ + α ^ t / Real.log (α * γ)) * hcancel
      rw [heq]
      exact (tendsto_const_nhds (x := (1 - γ ^ (-t)) / Real.log γ * (α * γ) ^ t)).add
        ((((tendsto_const_rpow_atTop_zero hαγ0 hαγ1).sub_const ((α * γ) ^ t)).div_const
          (Real.log (α * γ))).mul_const (γ ^ (-t)))
    rw [integral_Ici_eq_integral_Ioi]
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id) htend₂

/-- Closed-form half-line section integral for the continuous-time SS kernel: for `0 < α < 1` and
`0 ≤ t`, `∫_{s ∈ [0, ∞)} kernelSSCT α t s ds = phiZeroSSCT α t`. -/
theorem integral_kernelSSCT_eq_phiZeroSSCT {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ s in Set.Ici (0 : ℝ), kernelSSCT α t s = phiZeroSSCT α t := by
  have hα2_pos : 0 < α ^ (2 : ℝ) := Real.rpow_pos_of_pos hα0 2
  have hα2_lt : α ^ (2 : ℝ) < 1 := Real.rpow_lt_one hα0.le hα1 zero_lt_two
  have hα3_pos : 0 < α ^ (3 : ℝ) := Real.rpow_pos_of_pos hα0 3
  have hα3_lt : α ^ (3 : ℝ) < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ kernelSSCT α t s) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_kernelSSCT_Ici hα0 hα1 ht).mono_set Ioi_subset_Ici_self
  have htend₂ :
      Tendsto (fun b : ℝ ↦ psiKernel (kernelSSCT α) t 0 b) atTop (𝓝 (phiZeroSSCT α t)) := by
    have hev : (fun b : ℝ ↦ psiKernel (kernelSSCT α) t 0 b) =ᶠ[atTop]
        fun b : ℝ ↦ (α ^ t - 1) / Real.log α * α ^ (2 * t) +
          ((α ^ (2 : ℝ)) ^ b - α ^ (2 * t)) / (2 * Real.log α) * α ^ t -
          (1 / 3 : ℝ) * t * α ^ (3 * t) -
          ((α ^ (3 : ℝ)) ^ b - α ^ (3 * t)) / (9 * Real.log α) := by
      filter_upwards [eventually_ge_atTop t] with b htb
      rw [psiKernel_kernelSSCT hα0 hα1 (ht.trans htb), psiSSCT_apply, etaClamp_apply,
        max_eq_left ht, min_eq_left htb, Real.rpow_zero, sub_zero, ← Real.rpow_mul hα0.le,
        ← Real.rpow_mul hα0.le]
    refine Tendsto.congr' hev.symm ?_
    have hpow3 : α ^ (3 * t) = α ^ t * α ^ (2 * t) := by rw [← Real.rpow_add hα0]; congr 1; ring
    have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
    have heq : phiZeroSSCT α t =
        (α ^ t - 1) / Real.log α * α ^ (2 * t) + (0 - α ^ (2 * t)) / (2 * Real.log α) * α ^ t -
          (1 / 3 : ℝ) * t * α ^ (3 * t) - (0 - α ^ (3 * t)) / (9 * Real.log α) := by
      rw [phiZeroSSCT_apply, hpow3]; field_simp [hlog]; ring
    rw [heq]
    exact (((tendsto_const_nhds (x := (α ^ t - 1) / Real.log α * α ^ (2 * t))).add
      ((((tendsto_const_rpow_atTop_zero hα2_pos hα2_lt).sub_const (α ^ (2 * t))).div_const
        (2 * Real.log α)).mul_const (α ^ t))).sub
      (tendsto_const_nhds (x := (1 / 3 : ℝ) * t * α ^ (3 * t)))).sub
      (((tendsto_const_rpow_atTop_zero hα3_pos hα3_lt).sub_const (α ^ (3 * t))).div_const
        (9 * Real.log α))
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id) htend₂

/-- Steady-state gain `dcGainCT` of the continuous-time TC kernel section at `t ≥ 0`. -/
theorem dcGainCT_kernelSection_kernelTCCT {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    dcGainCT (kernelSection (kernelTCCT α) t) = phiZeroTCCT α t := by
  rw [dcGainCT_def, kernelSection_def]
  exact integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 ht

/-- Steady-state gain `dcGainCT` of the continuous-time DC kernel section at `t ≥ 0` (for all
admissible `γ`, including `γ = 1`). -/
theorem dcGainCT_kernelSection_kernelDCCT {α γ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) (ht : 0 ≤ t) :
    dcGainCT (kernelSection (kernelDCCT α γ) t) = phiZeroDCCT α γ t := by
  rw [dcGainCT_def, kernelSection_def]
  exact integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ ht

/-- Steady-state gain `dcGainCT` of the continuous-time SS kernel section at `t ≥ 0`. -/
theorem dcGainCT_kernelSection_kernelSSCT {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    dcGainCT (kernelSection (kernelSSCT α) t) = phiZeroSSCT α t := by
  rw [dcGainCT_def, kernelSection_def]
  exact integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 ht

/-- For `0 < α < 1`, the continuous-time TC kernel satisfies the standing non-zero integral kernel
assumption `IsNonzeroIntegralKernelCT`. -/
theorem isNonzeroIntegralKernelCT_kernelTCCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonzeroIntegralKernelCT (kernelTCCT α) := by
  rw [isNonzeroIntegralKernelCT_iff]
  refine ⟨isMercerKernel_kernelTCCT hα0 hα1, (continuous_uncurry_kernelTCCT hα0).continuousOn,
    isIntegrableKernelCT_kernelTCCT hα0 hα1, 0, le_rfl, ?_⟩
  rw [integral_kernelTCCT_eq_phiZeroTCCT hα0 hα1 le_rfl, phiZeroTCCT_apply, Real.rpow_zero,
    zero_sub, mul_one]
  exact neg_ne_zero.mpr (one_div_ne_zero (Real.log_neg hα0 hα1).ne)

/-- For `0 < α < 1` and `0 < γ < α^{-1/2}`, the continuous-time DC kernel satisfies the standing
non-zero integral kernel assumption `IsNonzeroIntegralKernelCT` (for all admissible `γ`, including
`γ = 1`). -/
theorem isNonzeroIntegralKernelCT_kernelDCCT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ : γ < α ^ (-(1 / 2 : ℝ))) :
    IsNonzeroIntegralKernelCT (kernelDCCT α γ) := by
  rcases eq_or_ne γ 1 with rfl | hγ1
  · rw [kernelDCCT_one_eq_kernelTCCT]; exact isNonzeroIntegralKernelCT_kernelTCCT hα0 hα1
  · rw [isNonzeroIntegralKernelCT_iff]
    refine ⟨isMercerKernel_kernelDCCT hα0 hγ0 hγ,
      (continuous_uncurry_kernelDCCT hα0 hγ0).continuousOn,
      isIntegrableKernelCT_kernelDCCT hα0 hα1 hγ0 hγ, 0, le_rfl, ?_⟩
    rw [integral_kernelDCCT_eq_phiZeroDCCT hα0 hα1 hγ0 hγ le_rfl, phiZeroDCCT_of_ne_one hγ1,
      Real.rpow_zero, Real.rpow_zero, sub_self, zero_div, zero_add, mul_one]
    exact neg_ne_zero.mpr
      (one_div_ne_zero (Real.log_neg (mul_pos hα0 hγ0) (mul_gamma_lt_one hα0 hα1 hγ)).ne)

/-- For `0 < α < 1`, the continuous-time SS kernel satisfies the standing non-zero integral kernel
assumption `IsNonzeroIntegralKernelCT`. -/
theorem isNonzeroIntegralKernelCT_kernelSSCT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonzeroIntegralKernelCT (kernelSSCT α) := by
  rw [isNonzeroIntegralKernelCT_iff]
  refine ⟨isMercerKernel_kernelSSCT hα0 hα1, (continuous_uncurry_kernelSSCT hα0).continuousOn,
    isIntegrableKernelCT_kernelSSCT hα0 hα1, 0, le_rfl, ?_⟩
  have hlog : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  rw [integral_kernelSSCT_eq_phiZeroSSCT hα0 hα1 le_rfl, phiZeroSSCT_apply]
  have hval : (11 / (18 * Real.log α) * α ^ (0 : ℝ) - 1 / Real.log α - 0 * α ^ (0 : ℝ) / 3) *
      α ^ (2 * (0 : ℝ)) = -7 / (18 * Real.log α) := by
    simp only [mul_zero, Real.rpow_zero, mul_one, zero_div, sub_zero]; field_simp [hlog]; ring
  rw [hval]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hlog)

end StepInputAndPsiCT

end Papers.arxiv_2111_00409
