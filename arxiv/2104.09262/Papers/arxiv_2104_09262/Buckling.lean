module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09262.SecondVariation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Buckling Analysis of an Axially Compressible Cantilever

Formalization in Lean under standard Lean axioms of the mixed Dirichlet--Neumann Wirtinger
inequality, Sturm--Liouville buckling eigenvalue problem, critical buckling load formulations, and
dimensionless numerical benchmark bounds from Section 4.3 and Appendix B of Jirásek, La Malfa
Ribolla, and Horák (`arXiv:2104.09262v1`).

## Main declarations

* `mixedWirtinger_inequality`, `mixedWirtinger_equality_cosine`, `IsBucklingEigenmode`,
  `fundamentalCosine_isBucklingEigenmode`, `bucklingEigenmode_eigenvalue_ge`.
* `cantileverBucklingLength`, `eulerCriticalLoad`, `compressibleCriticalLoad`,
  `eulerCriticalLoad_eq_bucklingLength`, `compressibleCriticalLoad_bucklingLength_and_eq222`.
* `uniformCompression_stable_of_tension`, `uniformCompression_stable_below_Pcr`,
  `uniformCompression_unstable_above_Pcr`, `compressibleCriticalLoad_eq`,
  `noBuckling_of_stubbyBeam`, `compressibleCriticalLoad_approx_and_tendsto`,
  `buckling_dimensionless_benchmarks`.

## Source correspondence

* Section 4.3 (`\label{sec:buckling}`, lines 905--1020) and
  Appendix B (`\label{appC}`, `\label{eq217}`--`\label{eq223}`, lines 2437--2507): mixed
  Dirichlet--Neumann Wirtinger inequality, Sturm--Liouville eigenvalue problem, buckling-length
  critical load formulas, stability/instability, stubby-beam stability, $O(1 / EA^2)$ Euler limit,
  and dimensionless benchmark bounds ($L = 1, EI = 1, EA \in \{100, 10000\}$).

## Formalization Notes

None in this module (see `Papers.arxiv_2104_09262.SecondVariation` for the Appendix B axial
displacement sign erratum).
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Real MeasureTheory Filter Topology Asymptotics

private lemma hasDerivAt_var_b (x : ℝ) :
    HasDerivAt (fun t : ℝ => t) 1 x :=
  hasDerivAt_id x

/-- Mixed Dirichlet--Neumann Wirtinger inequality: for $L > 0$ and any function $\psi$ with
$\psi(L) = 0$ and continuous derivative $\psi'$ on $[0, L]$,
$\frac{\pi^2}{4 L^2} \int_0^L \psi(x)^2\,\mathrm{d}x \le \int_0^L \psi'(x)^2\,\mathrm{d}x$. -/
theorem mixedWirtinger_inequality {L : ℝ} (hL : 0 < L) (ψ ψ' : ℝ → ℝ)
    (hψ_deriv : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ (ψ' x) x)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc 0 L)) (hψL : ψ L = 0) :
    (Real.pi ^ 2 / (4 * L ^ 2)) * (∫ x in (0 : ℝ)..L, ψ x ^ 2) ≤
      ∫ x in (0 : ℝ)..L, ψ' x ^ 2 := by
  set ω := Real.pi / (2 * L)
  have hω_pos : 0 < ω := div_pos Real.pi_pos (by positivity)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 L) :=
    fun x hx => (hψ_deriv x hx).continuousAt.continuousWithinAt
  have hc_main : ContinuousOn (fun x => ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) (Set.Icc 0 L) :=
    (hψ'_cont.pow 2).sub (continuousOn_const.mul (hψ_cont.pow 2))
  have hint_main : IntervalIntegrable (fun x => ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hc_main.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ'_cont
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL.le⟩)
  have hψ_lip : ∀ b ∈ Set.Ioo (0 : ℝ) L, |ψ b| ≤ M * (L - b) := by
    intro b hb
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hψ_deriv x ⟨hb.1.le.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hM x ⟨hb.1.le.trans hx.1, hx.2.le⟩)
      L ⟨hb.2.le, le_rfl⟩
    rw [hψL, zero_sub, norm_neg, Real.norm_eq_abs] at hlip
    exact hlip
  have hsub_le : ∀ b ∈ Set.Ioo (0 : ℝ) L,
      -(ω * Real.tan (ω * b) * ψ b ^ 2) ≤
        ∫ x in (0 : ℝ)..b, (ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) := by
    intro b hb
    have hcos_pos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 < Real.cos (ω * x) := by
      intro x hx
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨?_, ?_⟩
      · nlinarith [Real.pi_pos, hx.1]
      · calc
          ω * x ≤ ω * b := mul_le_mul_of_nonneg_left hx.2 hω_pos.le
          _ < ω * L := mul_lt_mul_of_pos_left hb.2 hω_pos
          _ = Real.pi / 2 := by dsimp [ω]; field_simp
    let g : ℝ → ℝ := fun x => ω * Real.tan (ω * x) * ψ x ^ 2
    let g' : ℝ → ℝ := fun x =>
      ω ^ 2 * (1 + Real.tan (ω * x) ^ 2) * ψ x ^ 2 +
        2 * ω * Real.tan (ω * x) * ψ x * ψ' x
    have hdg : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt g (g' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hb.1.le] at hx
      have hcos_ne : Real.cos (ω * x) ≠ 0 := (hcos_pos x hx).ne'
      have hx_icc : x ∈ Set.Icc 0 L := ⟨hx.1, hx.2.trans hb.2.le⟩
      have htan : HasDerivAt (fun t => Real.tan (ω * t)) (ω / Real.cos (ω * x) ^ 2) x := by
        have hl : HasDerivAt (fun t => ω * t) ω x := by
          convert (hasDerivAt_var_b x).const_mul ω using 1
          ring
        convert (Real.hasDerivAt_tan hcos_ne).comp x hl using 1
        · ext t
          rfl
        · ring
      have hsq : HasDerivAt (fun t => ψ t ^ 2) (2 * ψ x * ψ' x) x := by
        convert (hψ_deriv x hx_icc).pow 2 using 1
        ring
      have hmul := (htan.const_mul ω).mul hsq
      have hsec : 1 / Real.cos (ω * x) ^ 2 = 1 + Real.tan (ω * x) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq (ω * x)
        field_simp
        linarith
      convert hmul using 1
      dsimp [g']
      symm
      calc
        ω * (ω / Real.cos (ω * x) ^ 2) * ψ x ^ 2 + ω * Real.tan (ω * x) * (2 * ψ x * ψ' x)
            = ω ^ 2 * (1 / Real.cos (ω * x) ^ 2) * ψ x ^ 2 +
                2 * ω * Real.tan (ω * x) * ψ x * ψ' x := by ring
        _ = ω ^ 2 * (1 + Real.tan (ω * x) ^ 2) * ψ x ^ 2 +
              2 * ω * Real.tan (ω * x) * ψ x * ψ' x := by rw [hsec]
    have hg'_int : IntervalIntegrable g' volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
      have hc_tan : ContinuousOn (fun x => Real.tan (ω * x)) (Set.Icc 0 b) := by
        simp_rw [Real.tan_eq_sin_div_cos]
        exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
          (fun x hx => (hcos_pos x hx).ne')
      have hψ_b : ContinuousOn ψ (Set.Icc 0 b) :=
        hψ_cont.mono (Set.Icc_subset_Icc le_rfl hb.2.le)
      have hψ'_b : ContinuousOn ψ' (Set.Icc 0 b) :=
        hψ'_cont.mono (Set.Icc_subset_Icc le_rfl hb.2.le)
      have hc_g' : ContinuousOn g' (Set.Icc 0 b) := by
        dsimp [g']
        exact ((continuousOn_const.mul (continuousOn_const.add (hc_tan.pow 2))).mul
          (hψ_b.pow 2)).add
          ((((continuousOn_const.mul hc_tan).mul hψ_b)).mul hψ'_b)
      exact hc_g'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdg hg'_int
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    have hint_b : IntervalIntegrable (fun x => ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
      exact hc_main.integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hb.2.le))
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..b, (ψ' x + ω * Real.tan (ω * x) * ψ x) ^ 2 :=
      intervalIntegral.integral_nonneg hb.1.le (fun x _ => sq_nonneg _)
    have heq_int : (∫ x in (0 : ℝ)..b, (ψ' x + ω * Real.tan (ω * x) * ψ x) ^ 2) =
        (∫ x in (0 : ℝ)..b, (ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2)) + ∫ x in (0 : ℝ)..b, g' x := by
      rw [← intervalIntegral.integral_add hint_b hg'_int]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp [g']
      ring
    rw [heq_int, hftc] at hnn
    dsimp [g] at hnn
    linarith
  have hlim_rhs : Tendsto (fun b => ∫ x in (0 : ℝ)..b, (ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2))
      (𝓝[<] L) (𝓝 (∫ x in (0 : ℝ)..L, (ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2))) := by
    have hint_uicc : IntegrableOn (fun x => ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) (Set.uIcc 0 L) volume :=
      Set.uIcc_of_le hL.le ▸ hc_main.integrableOn_Icc
    have hcont_prim := intervalIntegral.continuousOn_primitive_interval hint_uicc
    have hcwa := hcont_prim L Set.right_mem_uIcc
    have hle : 𝓝[<] L ≤ 𝓝[Set.uIcc 0 L] L :=
      (nhdsWithin_Ioo_eq_nhdsLT hL).symm ▸
        nhdsWithin_mono L (Set.Ioo_subset_Icc_self.trans_eq (Set.uIcc_of_le hL.le).symm)
    exact hcwa.tendsto.mono_left hle
  have hlim_lhs : Tendsto (fun b => -(ω * Real.tan (ω * b) * ψ b ^ 2)) (𝓝[<] L) (𝓝 0) := by
    have hbound : ∀ b ∈ Set.Ioo (0 : ℝ) L,
        -(Real.pi / 2 * M ^ 2 * (L - b)) ≤ -(ω * Real.tan (ω * b) * ψ b ^ 2) ∧
          -(ω * Real.tan (ω * b) * ψ b ^ 2) ≤ 0 := by
      intro b hb
      have harg_pos : 0 < ω * (L - b) := mul_pos hω_pos (sub_pos.mpr hb.2)
      have harg_le : ω * (L - b) ≤ Real.pi / 2 := by
        calc
          ω * (L - b) ≤ ω * L := mul_le_mul_of_nonneg_left (by linarith [hb.1]) hω_pos.le
          _ = Real.pi / 2 := by dsimp [ω]; field_simp
      have hcos_eq : Real.cos (ω * b) = Real.sin (ω * (L - b)) := by
        have harg : ω * b = Real.pi / 2 - ω * (L - b) := by
          dsimp [ω]
          field_simp
          ring
        rw [harg, Real.cos_pi_div_two_sub]
      have hcos_lb : (L - b) / L ≤ Real.cos (ω * b) := by
        rw [hcos_eq]
        have hlin := Real.mul_le_sin harg_pos.le harg_le
        calc
          (L - b) / L = (2 / Real.pi) * (ω * (L - b)) := by
            dsimp [ω]; field_simp
          _ ≤ Real.sin (ω * (L - b)) := hlin
      have hcos_pos : 0 < Real.cos (ω * b) := lt_of_lt_of_le (div_pos (sub_pos.mpr hb.2) hL) hcos_lb
      have hsin_nn : 0 ≤ Real.sin (ω * b) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos hω_pos hb.1).le
        calc
          ω * b ≤ ω * L := mul_le_mul_of_nonneg_left hb.2.le hω_pos.le
          _ = Real.pi / 2 := by dsimp [ω]; field_simp
          _ ≤ Real.pi := by linarith [Real.pi_pos]
      have htan_nn : 0 ≤ Real.tan (ω * b) := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg hsin_nn hcos_pos.le
      have htan_ub : Real.tan (ω * b) ≤ L / (L - b) := by
        rw [Real.tan_eq_sin_div_cos]
        calc
          Real.sin (ω * b) / Real.cos (ω * b)
              ≤ 1 / ((L - b) / L) :=
            div_le_div₀ zero_le_one (Real.sin_le_one _) (div_pos (sub_pos.mpr hb.2) hL) hcos_lb
          _ = L / (L - b) := by rw [one_div_div]
      have hnonneg : 0 ≤ ω * Real.tan (ω * b) * ψ b ^ 2 :=
        mul_nonneg (mul_nonneg hω_pos.le htan_nn) (sq_nonneg _)
      have hψ_sq : ψ b ^ 2 ≤ M ^ 2 * (L - b) ^ 2 := by
        have habs := hψ_lip b hb
        calc
          ψ b ^ 2 = |ψ b| ^ 2 := (sq_abs _).symm
          _ ≤ (M * (L - b)) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (ψ b)]) habs
          _ = M ^ 2 * (L - b) ^ 2 := by ring
      have hhub : ω * Real.tan (ω * b) * ψ b ^ 2 ≤ Real.pi / 2 * M ^ 2 * (L - b) := by
        have hLb_ne : L - b ≠ 0 := (sub_pos.mpr hb.2).ne'
        calc
          ω * Real.tan (ω * b) * ψ b ^ 2
              ≤ ω * (L / (L - b)) * (M ^ 2 * (L - b) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htan_ub hω_pos.le) hψ_sq
              (sq_nonneg _) (mul_nonneg hω_pos.le (div_nonneg hL.le (sub_pos.mpr hb.2).le))
          _ = (ω * L) * M ^ 2 * (L - b) := by field_simp
          _ = Real.pi / 2 * M ^ 2 * (L - b) := by
            have hωL : ω * L = Real.pi / 2 := by dsimp [ω]; field_simp
            rw [hωL]
      exact ⟨by linarith, by linarith⟩
    have ht_lo : Tendsto (fun b => -(Real.pi / 2 * M ^ 2 * (L - b))) (𝓝[<] L) (𝓝 0) := by
      have hcont : Continuous (fun b : ℝ => -(Real.pi / 2 * M ^ 2 * (L - b))) :=
        ((continuous_const.sub continuous_id).const_mul (Real.pi / 2 * M ^ 2)).neg
      have hcwa : ContinuousWithinAt (fun b : ℝ => -(Real.pi / 2 * M ^ 2 * (L - b)))
          (Set.Iio L) L := hcont.continuousWithinAt
      have h0 : -(Real.pi / 2 * M ^ 2 * (L - L)) = 0 := by ring
      exact h0 ▸ hcwa
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds
      (eventually_of_mem (Ioo_mem_nhdsLT hL) fun b hb => (hbound b hb).1)
      (eventually_of_mem (Ioo_mem_nhdsLT hL) fun b hb => (hbound b hb).2)
  have hineq : 0 ≤ ∫ x in (0 : ℝ)..L, (ψ' x ^ 2 - ω ^ 2 * ψ x ^ 2) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_of_mem (Ioo_mem_nhdsLT hL) hsub_le)
  have hint1 : IntervalIntegrable (fun x => ψ' x ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact (hψ'_cont.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable (fun x => ω ^ 2 * ψ x ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact (continuousOn_const.mul (hψ_cont.pow 2)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hineq
  have hωsq : ω ^ 2 = Real.pi ^ 2 / (4 * L ^ 2) := by dsimp [ω]; ring
  rw [hωsq] at hineq
  linarith

private lemma integral_cos_sq_half_pi {L : ℝ} (hL : L ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (Real.pi * x / (2 * L)) ^ 2) = L / 2 := by
  let F : ℝ → ℝ := fun x => x / 2 + (L / (2 * Real.pi)) * Real.sin (Real.pi * x / L)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (Real.cos (Real.pi * x / (2 * L)) ^ 2) x := by
    intro x _
    have hl : HasDerivAt (fun t => Real.pi * t / L) (Real.pi / L) x := by
      convert ((hasDerivAt_var_b x).const_mul Real.pi).div_const L using 1
      ring
    have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
      (hasDerivAt_var_b x).div_const 2
    have hd2 : HasDerivAt (fun t : ℝ => (L / (2 * Real.pi)) * Real.sin (Real.pi * t / L))
        ((L / (2 * Real.pi)) * (Real.cos (Real.pi * x / L) * (Real.pi / L))) x :=
      (hl.sin).const_mul (L / (2 * Real.pi))
    convert hd1.add hd2 using 1
    have h2 : Real.pi * x / L = 2 * (Real.pi * x / (2 * L)) := by ring
    rw [h2, Real.cos_two_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => Real.cos (Real.pi * x / (2 * L)) ^ 2) volume 0 L :=
    ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * L))).pow
      2).intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hL_eq : Real.pi * L / L = Real.pi := by field_simp
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero, hL_eq, Real.sin_pi,
    mul_zero] at hftc
  exact hftc

private lemma integral_sin_sq_half_pi {L : ℝ} (hL : L ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.sin (Real.pi * x / (2 * L)) ^ 2) = L / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 L := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun x => Real.cos (Real.pi * x / (2 * L)) ^ 2) volume 0 L :=
    ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * L))).pow
      2).intervalIntegrable 0 L
  have heq : (fun x : ℝ => Real.sin (Real.pi * x / (2 * L)) ^ 2) =
      fun x => 1 - Real.cos (Real.pi * x / (2 * L)) ^ 2 := by
    ext x
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x / (2 * L))]
  rw [heq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one, integral_cos_sq_half_pi hL]
  ring

/-- Equality in the mixed Dirichlet--Neumann Wirtinger inequality is attained by the fundamental
buckling rotation mode $\psi(x) = \cos(\pi x / (2 L))$. -/
theorem mixedWirtinger_equality_cosine {L : ℝ} (hL : 0 < L) :
    let ψ : ℝ → ℝ := fun x => Real.cos (Real.pi * x / (2 * L))
    let ψ' : ℝ → ℝ := fun x => -(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))
    (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) ∧
      ψ L = 0 ∧
      (Real.pi ^ 2 / (4 * L ^ 2)) * (∫ x in (0 : ℝ)..L, ψ x ^ 2) =
        ∫ x in (0 : ℝ)..L, ψ' x ^ 2 := by
  intro ψ ψ'
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hl : HasDerivAt (fun t => Real.pi * t / (2 * L)) (Real.pi / (2 * L)) x := by
      convert ((hasDerivAt_var_b x).const_mul Real.pi).div_const (2 * L) using 1
      ring
    convert hl.cos using 1
    ring
  · have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL.ne']
    simp [ψ, harg]
  · have heq : (fun x => ψ' x ^ 2) =
        fun x => (Real.pi ^ 2 / (4 * L ^ 2)) * Real.sin (Real.pi * x / (2 * L)) ^ 2 := by
      ext x
      dsimp [ψ']
      ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_cos_sq_half_pi hL.ne', integral_sin_sq_half_pi hL.ne']

/-- Classical Euler critical buckling load $P_E = EI \pi^2 / (4 L^2)$ of an axially
incompressible cantilever of length $L$ and flexural stiffness $EI$. -/
noncomputable def eulerCriticalLoad (L EI : ℝ) : ℝ :=
  EI * Real.pi ^ 2 / (4 * L ^ 2)

/-- Exact critical buckling load
$P_{cr} = \frac{EA}{2}\left(1 - \sqrt{1 - \frac{EI \pi^2}{EA L^2}}\right)$
of an axially compressible cantilever. -/
noncomputable def compressibleCriticalLoad (L EA EI : ℝ) : ℝ :=
  (EA / 2) * (1 - Real.sqrt (1 - EI * Real.pi ^ 2 / (EA * L ^ 2)))

lemma eulerCriticalLoad_def (L EI : ℝ) :
    eulerCriticalLoad L EI = EI * Real.pi ^ 2 / (4 * L ^ 2) := rfl

lemma compressibleCriticalLoad_def (L EA EI : ℝ) :
    compressibleCriticalLoad L EA EI =
      (EA / 2) * (1 - Real.sqrt (1 - EI * Real.pi ^ 2 / (EA * L ^ 2))) := rfl

/-- Under tensile or zero axial load ($P \le 0$), the second variation of total potential energy
is non-negative for all $C^2$ variations, so stability cannot be lost in tension. -/
theorem uniformCompression_stable_of_tension {L EA EI P : ℝ} (hL : 0 < L) (hEA : 0 < EA)
    (hEI : 0 < EI) (hP : P ≤ 0) (δu δw : ℝ → ℝ) :
    0 ≤ secondVariationUniformCompression L EA EI P δu δw := by
  rw [secondVariationUniformCompression_eq_integral]
  set lamS := uniformCompressionStretch EA P
  have hlamS_eq : lamS = 1 - P / EA := uniformCompressionStretch_eq EA P
  have hlamS_ge : 1 ≤ lamS := by
    rw [hlamS_eq]
    have hdiv : P / EA ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP hEA.le
    linarith
  have hlamS_pos : 0 < lamS := lt_of_lt_of_le zero_lt_one hlamS_ge
  refine intervalIntegral.integral_nonneg hL.le fun x _ => ?_
  have h1 : 0 ≤ EA * (deriv δu x ^ 2 + ((lamS - 1) / lamS) * deriv δw x ^ 2) :=
    mul_nonneg hEA.le (add_nonneg (sq_nonneg _)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hlamS_ge) hlamS_pos.le) (sq_nonneg _)))
  have h2 : 0 ≤ (EI / lamS ^ 2) * deriv (deriv δw) x ^ 2 :=
    mul_nonneg (div_nonneg hEI.le (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Quadratic characterization of $P_{cr}$: for $EI \pi^2 \le EA L^2$, $P_{cr}$ is the smaller
root of $\frac{P}{EI}\left(1 - \frac{P}{EA}\right) = \frac{\pi^2}{4 L^2}$, with
$P_{cr} \le EA / 2 \le EA - P_{cr}$ and exact factorization
$\frac{P}{EI}\left(1 - \frac{P}{EA}\right) - \frac{\pi^2}{4 L^2} =
\frac{(P - P_{cr})(EA - P_{cr} - P)}{EA \cdot EI}$. -/
theorem compressibleCriticalLoad_eq {L EA EI : ℝ} (hL : 0 < L) (hEA : 0 < EA) (hEI : 0 < EI)
    (hslend : EI * Real.pi ^ 2 ≤ EA * L ^ 2) :
    let Pcr := compressibleCriticalLoad L EA EI
    (Pcr / EI) * (1 - Pcr / EA) = Real.pi ^ 2 / (4 * L ^ 2) ∧
      0 < Pcr ∧ Pcr ≤ EA / 2 ∧
      (∀ P : ℝ, (P / EI) * (1 - P / EA) - Real.pi ^ 2 / (4 * L ^ 2) =
        (P - Pcr) * (EA - Pcr - P) / (EA * EI)) ∧
      (∀ P : ℝ, (P / EI) * (1 - P / EA) = Real.pi ^ 2 / (4 * L ^ 2) →
        P = Pcr ∨ P = EA - Pcr) := by
  intro Pcr
  set D := 1 - EI * Real.pi ^ 2 / (EA * L ^ 2)
  have hD_nn : 0 ≤ D := by
    dsimp [D]
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hslend
  have hD_lt : D < 1 := by
    dsimp [D]
    rw [sub_lt_self_iff]
    exact div_pos (mul_pos hEI (sq_pos_of_pos Real.pi_pos)) (mul_pos hEA (sq_pos_of_pos hL))
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
  have hPcr_sq : Pcr * (EA - Pcr) = EA * EI * Real.pi ^ 2 / (4 * L ^ 2) := by
    have hPcr_def : Pcr = (EA / 2) * (1 - Real.sqrt D) := rfl
    rw [hPcr_def]
    calc
      (EA / 2) * (1 - Real.sqrt D) * (EA - (EA / 2) * (1 - Real.sqrt D))
          = (EA ^ 2 / 4) * (1 - Real.sqrt D ^ 2) := by ring
      _ = (EA ^ 2 / 4) * (1 - D) := by rw [hsqrt_sq]
      _ = (EA ^ 2 / 4) * (EI * Real.pi ^ 2 / (EA * L ^ 2)) := by dsimp [D]; ring
      _ = EA * EI * Real.pi ^ 2 / (4 * L ^ 2) := by field_simp
  have hroot : (Pcr / EI) * (1 - Pcr / EA) = Real.pi ^ 2 / (4 * L ^ 2) := by
    calc
      (Pcr / EI) * (1 - Pcr / EA) = Pcr * (EA - Pcr) / (EA * EI) := by field_simp
      _ = (EA * EI * Real.pi ^ 2 / (4 * L ^ 2)) / (EA * EI) := by rw [hPcr_sq]
      _ = Real.pi ^ 2 / (4 * L ^ 2) := by field_simp
  have hPcr_pos : 0 < Pcr := by
    have hsqrt_lt : Real.sqrt D < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact hD_lt
    dsimp [Pcr, compressibleCriticalLoad]
    exact mul_pos (by positivity) (sub_pos.mpr hsqrt_lt)
  have hPcr_le : Pcr ≤ EA / 2 := by
    dsimp [Pcr, compressibleCriticalLoad]
    have h1 : 1 - Real.sqrt D ≤ 1 := sub_le_self 1 (Real.sqrt_nonneg _)
    nlinarith
  have hfact : ∀ P : ℝ, (P / EI) * (1 - P / EA) - Real.pi ^ 2 / (4 * L ^ 2) =
      (P - Pcr) * (EA - Pcr - P) / (EA * EI) := by
    intro P
    have hpi : Real.pi ^ 2 / (4 * L ^ 2) = Pcr * (EA - Pcr) / (EA * EI) := by
      rw [hPcr_sq]
      field_simp
    rw [hpi]
    field_simp
    ring
  refine ⟨hroot, hPcr_pos, hPcr_le, hfact, fun P hP => ?_⟩
  have hzero : (P - Pcr) * (EA - Pcr - P) / (EA * EI) = 0 := by
    rw [← hfact P, hP, sub_self]
  have hmul : (P - Pcr) * (EA - Pcr - P) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero hEA.ne' hEI.ne')
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linarith)

private lemma secondVariation_lowerBound {L EA EI P : ℝ} (hL : 0 < L) (hEA : 0 < EA)
    (hEI : 0 < EI) (hP : P < EA) (δu δw : ℝ → ℝ) (hδu : ContDiff ℝ 2 δu)
    (hδw : ContDiff ℝ 2 δw) (hδwL : deriv δw L = 0) :
    let lamS := uniformCompressionStretch EA P
    EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) +
      (EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) *
        (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) ≤
      secondVariationUniformCompression L EA EI P δu δw := by
  intro lamS
  have hlamS_eq : lamS = 1 - P / EA := uniformCompressionStretch_eq EA P
  have hlamS_pos : 0 < lamS := by
    rw [hlamS_eq, sub_pos, div_lt_one hEA]
    exact hP
  have hδw2 : Differentiable ℝ (deriv δw) := hδw.differentiable_deriv_two
  have hdu_cont : Continuous (deriv δu) := hδu.continuous_deriv (by decide)
  have hdw_cont : Continuous (deriv δw) := hδw.continuous_deriv (by decide)
  have hddw_cont : Continuous (deriv (deriv δw)) :=
    (hδw.deriv' : ContDiff ℝ 1 (deriv δw)).continuous_deriv_one
  have hwirt := mixedWirtinger_inequality hL (deriv δw) (deriv (deriv δw))
    (fun x _ => (hδw2 x).hasDerivAt) hddw_cont.continuousOn hδwL
  have hint_du : IntervalIntegrable (fun x => deriv δu x ^ 2) volume 0 L :=
    (hdu_cont.pow 2).intervalIntegrable 0 L
  have hint_dw : IntervalIntegrable (fun x => deriv δw x ^ 2) volume 0 L :=
    (hdw_cont.pow 2).intervalIntegrable 0 L
  have hint_ddw : IntervalIntegrable (fun x => deriv (deriv δw) x ^ 2) volume 0 L :=
    (hddw_cont.pow 2).intervalIntegrable 0 L
  have hsplit : secondVariationUniformCompression L EA EI P δu δw =
      EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) +
        EA * ((lamS - 1) / lamS) * (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) +
        (EI / lamS ^ 2) * (∫ x in (0 : ℝ)..L, deriv (deriv δw) x ^ 2) := by
    rw [secondVariationUniformCompression_eq_integral]
    have heq : (fun x => EA * (deriv δu x ^ 2 + ((lamS - 1) / lamS) * deriv δw x ^ 2) +
        (EI / lamS ^ 2) * deriv (deriv δw) x ^ 2) =
        fun x => (EA * deriv δu x ^ 2 + EA * ((lamS - 1) / lamS) * deriv δw x ^ 2) +
          (EI / lamS ^ 2) * deriv (deriv δw) x ^ 2 := by
      ext x
      ring
    rw [heq, intervalIntegral.integral_add
      ((hint_du.const_mul EA).add (hint_dw.const_mul (EA * ((lamS - 1) / lamS))))
      (hint_ddw.const_mul (EI / lamS ^ 2)),
      intervalIntegral.integral_add (hint_du.const_mul EA)
        (hint_dw.const_mul (EA * ((lamS - 1) / lamS))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hterm3 : (EI / lamS ^ 2) * ((Real.pi ^ 2 / (4 * L ^ 2)) *
      (∫ x in (0 : ℝ)..L, deriv δw x ^ 2)) ≤
      (EI / lamS ^ 2) * (∫ x in (0 : ℝ)..L, deriv (deriv δw) x ^ 2) :=
    mul_le_mul_of_nonneg_left hwirt (div_nonneg hEI.le (sq_nonneg _))
  have halg : EA * ((lamS - 1) / lamS) + (EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2)) =
      (EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) := by
    rw [hlamS_eq]
    have hlamS_ne : 1 - P / EA ≠ 0 := by
      rw [← hlamS_eq]
      exact hlamS_pos.ne'
    field_simp
    ring
  calc
    EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) +
        (EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) *
          (∫ x in (0 : ℝ)..L, deriv δw x ^ 2)
        = EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) +
            (EA * ((lamS - 1) / lamS) + (EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2))) *
              (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) := by rw [← halg]
    _ = EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) +
          EA * ((lamS - 1) / lamS) * (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) +
          (EI / lamS ^ 2) * ((Real.pi ^ 2 / (4 * L ^ 2)) *
            (∫ x in (0 : ℝ)..L, deriv δw x ^ 2)) := by ring
    _ ≤ secondVariationUniformCompression L EA EI P δu δw := by linarith

/-- Below the compressible critical buckling load ($P < P_{cr}$, covering both tensile
loading $P \le 0$ and subcritical compression $0 \le P < P_{cr}$), the second variation of total
potential energy is non-negative for all $C^2$ clamped-end variations ($\delta w_s'(L) = 0$),
establishing linear stability of the uniformly compressed straight state. -/
theorem uniformCompression_stable_below_Pcr {L EA EI P : ℝ} (hL : 0 < L) (hEA : 0 < EA)
    (hEI : 0 < EI) (hslend : EI * Real.pi ^ 2 ≤ EA * L ^ 2)
    (hPcr : P < compressibleCriticalLoad L EA EI) (δu δw : ℝ → ℝ)
    (hδu : ContDiff ℝ 2 δu) (hδw : ContDiff ℝ 2 δw) (hδwL : deriv δw L = 0) :
    0 ≤ secondVariationUniformCompression L EA EI P δu δw := by
  obtain ⟨_, _, hPcr_le, hfact, _⟩ := compressibleCriticalLoad_eq hL hEA hEI hslend
  have hP_lt_EA : P < EA := lt_of_lt_of_le hPcr (by linarith)
  have hlb := secondVariation_lowerBound hL hEA hEI hP_lt_EA δu δw hδu hδw hδwL
  have hdiff_pos : 0 < Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA) := by
    rw [← neg_sub, hfact P]
    have h1 : 0 < compressibleCriticalLoad L EA EI - P := sub_pos.mpr hPcr
    have h2 : 0 < EA - compressibleCriticalLoad L EA EI - P := by linarith
    have hnum : 0 < (compressibleCriticalLoad L EA EI - P) *
        (EA - compressibleCriticalLoad L EA EI - P) := mul_pos h1 h2
    have heq : -((P - compressibleCriticalLoad L EA EI) *
        (EA - compressibleCriticalLoad L EA EI - P) / (EA * EI)) =
        (compressibleCriticalLoad L EA EI - P) *
          (EA - compressibleCriticalLoad L EA EI - P) / (EA * EI) := by ring
    rw [heq]
    exact div_pos hnum (mul_pos hEA hEI)
  have hint1 : 0 ≤ ∫ x in (0 : ℝ)..L, deriv δu x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hint2 : 0 ≤ ∫ x in (0 : ℝ)..L, deriv δw x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have ht1 : 0 ≤ EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) := mul_nonneg hEA.le hint1
  have ht2 : 0 ≤ (EI / uniformCompressionStretch EA P ^ 2) *
      (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) *
      (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) :=
    mul_nonneg (mul_nonneg (div_nonneg hEI.le (sq_nonneg _)) hdiff_pos.le) hint2
  linarith

/-- Above the critical buckling load ($P_{cr} < P < EA - P_{cr}$), the fundamental buckling mode
$\delta u_s(x) = 0$, $\delta w_s(x) = \frac{2L}{\pi}(1 - \sin(\pi x / (2L)))$ satisfies all
clamped right-end boundary conditions and yields strictly negative second variation
$\delta^2 E_p(0, \delta w_s) < 0$. -/
theorem uniformCompression_unstable_above_Pcr {L EA EI P : ℝ} (hL : 0 < L) (hEA : 0 < EA)
    (hEI : 0 < EI) (hslend : EI * Real.pi ^ 2 ≤ EA * L ^ 2)
    (hP_gt : compressibleCriticalLoad L EA EI < P)
    (hP_lt : P < EA - compressibleCriticalLoad L EA EI) :
    ∃ δu δw : ℝ → ℝ,
      ContDiff ℝ 2 δu ∧ ContDiff ℝ 2 δw ∧
      δu L = 0 ∧ δw L = 0 ∧ deriv δw L = 0 ∧
      secondVariationUniformCompression L EA EI P δu δw < 0 := by
  let δu : ℝ → ℝ := fun _ => 0
  let δw : ℝ → ℝ := fun x => (2 * L / Real.pi) * (1 - Real.sin (Real.pi * x / (2 * L)))
  have hdw_at : ∀ x : ℝ, HasDerivAt δw (-Real.cos (Real.pi * x / (2 * L))) x := by
    intro x
    have hl : HasDerivAt (fun t => Real.pi * t / (2 * L)) (Real.pi / (2 * L)) x := by
      convert ((hasDerivAt_var_b x).const_mul Real.pi).div_const (2 * L) using 1; ring
    convert ((hasDerivAt_const x 1).sub hl.sin).const_mul (2 * L / Real.pi) using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  refine ⟨δu, δw, contDiff_const, ?_, rfl, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_const.sub
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const (2 * L))))
  · have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL.ne']
    simp [δw, harg]
  · have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL.ne']
    rw [(hdw_at L).deriv, harg, Real.cos_pi_div_two, neg_zero]
  · have hdw : ∀ x : ℝ, deriv δw x = -Real.cos (Real.pi * x / (2 * L)) :=
      fun x => (hdw_at x).deriv
    have hddw : ∀ x : ℝ,
        deriv (deriv δw) x = (Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L)) := by
      intro x
      have hfn : deriv δw = fun t => -Real.cos (Real.pi * t / (2 * L)) := funext hdw
      rw [hfn]
      have hl : HasDerivAt (fun t => Real.pi * t / (2 * L)) (Real.pi / (2 * L)) x := by
        convert ((hasDerivAt_var_b x).const_mul Real.pi).div_const (2 * L) using 1; ring
      have hd2 : HasDerivAt (fun t => -Real.cos (Real.pi * t / (2 * L)))
          ((Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) x := by
        convert hl.cos.neg using 1; ring
      exact hd2.deriv
    have hdu : ∀ x : ℝ, deriv δu x = 0 := fun x => deriv_const x 0
    set lamS := uniformCompressionStretch EA P
    have hlamS_eq : lamS = 1 - P / EA := uniformCompressionStretch_eq EA P
    have hlamS_pos : 0 < lamS := by
      obtain ⟨_, hPcr_pos, _, _, _⟩ := compressibleCriticalLoad_eq hL hEA hEI hslend
      rw [hlamS_eq, sub_pos, div_lt_one hEA]; linarith
    have hint1 : IntervalIntegrable (fun x => Real.cos (Real.pi * x / (2 * L)) ^ 2) volume 0 L :=
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * L))).pow
        2).intervalIntegrable 0 L
    have hint2 : IntervalIntegrable (fun x => Real.sin (Real.pi * x / (2 * L)) ^ 2) volume 0 L :=
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (2 * L))).pow
        2).intervalIntegrable 0 L
    have hval : secondVariationUniformCompression L EA EI P δu δw =
        (L * EI / (2 * lamS ^ 2)) *
          (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) := by
      rw [secondVariationUniformCompression_eq_integral]
      have heq : (fun x => EA * (deriv δu x ^ 2 + ((lamS - 1) / lamS) * deriv δw x ^ 2) +
          (EI / lamS ^ 2) * deriv (deriv δw) x ^ 2) =
          fun x => (EA * ((lamS - 1) / lamS)) * Real.cos (Real.pi * x / (2 * L)) ^ 2 +
            ((EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2))) *
              Real.sin (Real.pi * x / (2 * L)) ^ 2 := by
        ext x; rw [hdu, hdw, hddw]; ring
      rw [heq, intervalIntegral.integral_add
        (hint1.const_mul (EA * ((lamS - 1) / lamS)))
        (hint2.const_mul ((EI / lamS ^ 2) * (Real.pi ^ 2 / (4 * L ^ 2)))),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_sq_half_pi hL.ne', integral_sin_sq_half_pi hL.ne', hlamS_eq]
      have hlamS_ne : 1 - P / EA ≠ 0 := hlamS_eq ▸ hlamS_pos.ne'
      field_simp; ring
    rw [hval]
    obtain ⟨_, _, _, hfact, _⟩ := compressibleCriticalLoad_eq hL hEA hEI hslend
    have hdiff_neg : Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA) < 0 := by
      rw [← neg_sub, hfact P, neg_lt_zero]
      exact div_pos (mul_pos (sub_pos.mpr hP_gt) (sub_pos.mpr hP_lt)) (mul_pos hEA hEI)
    exact mul_neg_of_pos_of_neg (by positivity) hdiff_neg

/-- For a stubby beam satisfying $EA L^2 / EI < \pi^2$, stability is never lost at any axial load
$P < EA$: $\delta^2 E_p(\delta u_s, \delta w_s) \ge 0$ for all $C^2$ clamped-end variations. -/
theorem noBuckling_of_stubbyBeam {L EA EI : ℝ} (hL : 0 < L) (hEA : 0 < EA) (hEI : 0 < EI)
    (hstubby : EA * L ^ 2 / EI < Real.pi ^ 2) (P : ℝ) (hP : P < EA) (δu δw : ℝ → ℝ)
    (hδu : ContDiff ℝ 2 δu) (hδw : ContDiff ℝ 2 δw) (hδwL : deriv δw L = 0) :
    0 ≤ secondVariationUniformCompression L EA EI P δu δw := by
  have hlb := secondVariation_lowerBound hL hEA hEI hP δu δw hδu hδw hδwL
  have hdiff_pos : 0 < Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA) := by
    have hmax : (P / EI) * (1 - P / EA) ≤ EA / (4 * EI) := by
      have heq : EA / (4 * EI) - (P / EI) * (1 - P / EA) = (P - EA / 2) ^ 2 / (EA * EI) := by
        field_simp; ring
      linarith [div_nonneg (sq_nonneg (P - EA / 2)) (mul_pos hEA hEI).le]
    have hstub : EA / (4 * EI) < Real.pi ^ 2 / (4 * L ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [div_lt_iff₀ hEI] at hstubby; linarith
    linarith
  have hint1 : 0 ≤ ∫ x in (0 : ℝ)..L, deriv δu x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hint2 : 0 ≤ ∫ x in (0 : ℝ)..L, deriv δw x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have ht1 : 0 ≤ EA * (∫ x in (0 : ℝ)..L, deriv δu x ^ 2) := mul_nonneg hEA.le hint1
  have ht2 : 0 ≤ (EI / uniformCompressionStretch EA P ^ 2) *
      (Real.pi ^ 2 / (4 * L ^ 2) - (P / EI) * (1 - P / EA)) *
      (∫ x in (0 : ℝ)..L, deriv δw x ^ 2) :=
    mul_nonneg (mul_nonneg (div_nonneg hEI.le (sq_nonneg _)) hdiff_pos.le) hint2
  linarith

/-- Two-term asymptotic approximation $P_{cr} \ge P_E(1 + P_E / EA)$ with explicit $O(1 / EA^2)$
remainder bound and limit $P_{cr} \to P_E$ as $EA \to \infty$. -/
theorem compressibleCriticalLoad_approx_and_tendsto {L EI : ℝ} (hL : 0 < L) (hEI : 0 < EI) :
    let PE := eulerCriticalLoad L EI
    (∀ EA : ℝ, 4 * PE ≤ EA →
      PE * (1 + PE / EA) ≤ compressibleCriticalLoad L EA EI ∧
        compressibleCriticalLoad L EA EI - PE * (1 + PE / EA) ≤ 12 * PE ^ 3 / EA ^ 2) ∧
      ((fun EA : ℝ => compressibleCriticalLoad L EA EI - PE * (1 + PE / EA)) =O[atTop]
        (fun EA : ℝ => (1 : ℝ) / EA ^ 2)) ∧
      Tendsto (fun EA : ℝ => compressibleCriticalLoad L EA EI) atTop (𝓝 PE) := by
  intro PE
  have hPE_pos : 0 < PE := by dsimp [PE, eulerCriticalLoad]; positivity
  have hbound : ∀ EA : ℝ, 4 * PE ≤ EA →
      PE * (1 + PE / EA) ≤ compressibleCriticalLoad L EA EI ∧
        compressibleCriticalLoad L EA EI - PE * (1 + PE / EA) ≤ 12 * PE ^ 3 / EA ^ 2 := by
    intro EA hEA
    have hEA_pos : 0 < EA := lt_of_lt_of_le (by positivity) hEA
    set x := PE / EA
    have hx_pos : 0 < x := div_pos hPE_pos hEA_pos
    have hx_le : x ≤ 1 / 4 := by
      dsimp [x]; rw [div_le_div_iff₀ hEA_pos (by norm_num)]; linarith
    have h4x : EI * Real.pi ^ 2 / (EA * L ^ 2) = 4 * x := by
      dsimp [x, PE, eulerCriticalLoad]; field_simp
    have hPcr_eq : compressibleCriticalLoad L EA EI = (EA / 2) * (1 - Real.sqrt (1 - 4 * x)) := by
      rw [compressibleCriticalLoad_def, h4x]
    have hlin_pos : 0 < 1 - 2 * x - 2 * x ^ 2 := by nlinarith
    have hsq_lt : 1 - 4 * x < (1 - 2 * x - 2 * x ^ 2) ^ 2 := by
      have hdiff : (1 - 2 * x - 2 * x ^ 2) ^ 2 - (1 - 4 * x) = 4 * x ^ 3 * (2 + x) := by ring
      linarith [show 0 < 4 * x ^ 3 * (2 + x) by positivity]
    have hsqrt_lt : Real.sqrt (1 - 4 * x) < 1 - 2 * x - 2 * x ^ 2 :=
      (Real.sqrt_lt' hlin_pos).mpr hsq_lt
    have happrox : PE * (1 + PE / EA) = (EA / 2) * (2 * x + 2 * x ^ 2) := by
      dsimp [x]; field_simp
    have hlb : PE * (1 + PE / EA) ≤ compressibleCriticalLoad L EA EI := by
      rw [hPcr_eq, happrox]; nlinarith
    have hub : compressibleCriticalLoad L EA EI - PE * (1 + PE / EA) ≤
        12 * PE ^ 3 / EA ^ 2 := by
      rw [hPcr_eq, happrox]
      have hdenom_pos : 0 < (1 - 2 * x - 2 * x ^ 2) + Real.sqrt (1 - 4 * x) :=
        add_pos_of_pos_of_nonneg hlin_pos (Real.sqrt_nonneg (1 - 4 * x))
      have hrat : (1 - 2 * x - 2 * x ^ 2) - Real.sqrt (1 - 4 * x) =
          (8 * x ^ 3 + 4 * x ^ 4) / ((1 - 2 * x - 2 * x ^ 2) + Real.sqrt (1 - 4 * x)) := by
        have hsq_id : (1 - 2 * x - 2 * x ^ 2) ^ 2 - Real.sqrt (1 - 4 * x) ^ 2 =
            8 * x ^ 3 + 4 * x ^ 4 := by rw [Real.sq_sqrt (by linarith)]; ring
        rw [← hsq_id]; field_simp [hdenom_pos.ne']; ring
      have hnum_ub : 8 * x ^ 3 + 4 * x ^ 4 ≤ 9 * x ^ 3 := by
        have hx4 : x ^ 4 ≤ (1 / 4) * x ^ 3 := by
          simpa [pow_succ'] using mul_le_mul_of_nonneg_right hx_le (pow_nonneg hx_pos.le 3)
        linarith
      have hden_lb : (3 / 8 : ℝ) ≤ (1 - 2 * x - 2 * x ^ 2) + Real.sqrt (1 - 4 * x) := by
        nlinarith [sq_nonneg (x - 1 / 4), Real.sqrt_nonneg (1 - 4 * x)]
      have hdiff_ub : (1 - 2 * x - 2 * x ^ 2) - Real.sqrt (1 - 4 * x) ≤ 24 * x ^ 3 := by
        rw [hrat]
        exact (div_le_div₀ (by positivity) hnum_ub (by norm_num) hden_lb).trans_eq (by ring)
      calc
        (EA / 2) * (1 - Real.sqrt (1 - 4 * x)) - (EA / 2) * (2 * x + 2 * x ^ 2)
            = (EA / 2) * ((1 - 2 * x - 2 * x ^ 2) - Real.sqrt (1 - 4 * x)) := by ring
        _ ≤ (EA / 2) * (24 * x ^ 3) := mul_le_mul_of_nonneg_left hdiff_ub (by positivity)
        _ = 12 * PE ^ 3 / EA ^ 2 := by dsimp [x]; field_simp; ring
    exact ⟨hlb, hub⟩
  have hisO : (fun EA : ℝ => compressibleCriticalLoad L EA EI - PE * (1 + PE / EA)) =O[atTop]
      (fun EA : ℝ => (1 : ℝ) / EA ^ 2) := by
    refine IsBigO.of_bound (12 * PE ^ 3) ?_
    filter_upwards [eventually_ge_atTop (4 * PE)] with EA hEA
    rcases hbound EA hEA with ⟨hlb, hub⟩
    have hEA_pos : 0 < EA := lt_of_lt_of_le (by positivity) hEA
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlb), Real.norm_of_nonneg (by positivity)]
    simpa [div_eq_mul_inv, mul_comm] using hub
  have htend : Tendsto (fun EA : ℝ => compressibleCriticalLoad L EA EI) atTop (𝓝 PE) := by
    have h1 : Tendsto (fun EA : ℝ => PE * (1 + PE / EA)) atTop (𝓝 PE) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id)).const_mul PE
    have h2 : Tendsto (fun EA : ℝ => compressibleCriticalLoad L EA EI - PE * (1 + PE / EA))
        atTop (𝓝 0) :=
      hisO.trans_tendsto (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    simpa using h1.add h2
  exact ⟨hbound, hisO, htend⟩

/-- Sturm--Liouville differential eigenvalue problem `δφ'' + Λ * δφ = 0` on `[0, L]` with
twice differentiability on `[0, L]` and Neumann--Dirichlet boundary conditions `δφ'(0) = 0`,
`δφ(L) = 0`. -/
def IsBucklingEigenmode (L Λ : ℝ) (δφ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 L,
    DifferentiableAt ℝ δφ x ∧ DifferentiableAt ℝ (deriv δφ) x ∧
      deriv (deriv δφ) x + Λ * δφ x = 0) ∧
    deriv δφ 0 = 0 ∧ δφ L = 0

/-- Defining equivalence for `IsBucklingEigenmode`. -/
@[simp, grind =]
theorem isBucklingEigenmode_iff (L Λ : ℝ) (δφ : ℝ → ℝ) :
    IsBucklingEigenmode L Λ δφ ↔
      (∀ x ∈ Set.Icc 0 L,
        DifferentiableAt ℝ δφ x ∧ DifferentiableAt ℝ (deriv δφ) x ∧
          deriv (deriv δφ) x + Λ * δφ x = 0) ∧
        deriv δφ 0 = 0 ∧ δφ L = 0 := Iff.rfl

/-- The fundamental rotation mode `cos (π * x / (2 * L))` solves `IsBucklingEigenmode` with
eigenvalue `π ^ 2 / (4 * L ^ 2)`. -/
theorem fundamentalCosine_isBucklingEigenmode {L : ℝ} (hL : 0 < L) :
    IsBucklingEigenmode L (Real.pi ^ 2 / (4 * L ^ 2))
      (fun x ↦ Real.cos (Real.pi * x / (2 * L))) := by
  set ω := Real.pi / (2 * L)
  have hl : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.pi * t / (2 * L)) ω x := fun x ↦
    (((hasDerivAt_var_b x).const_mul Real.pi).div_const (2 * L)).congr_deriv (by dsimp [ω]; ring)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.cos (Real.pi * t / (2 * L)))
      (-ω * Real.sin (Real.pi * x / (2 * L))) x := fun x ↦
    (hl x).cos.congr_deriv (by ring)
  have hfn1 : deriv (fun t ↦ Real.cos (Real.pi * t / (2 * L))) =
      fun x ↦ -ω * Real.sin (Real.pi * x / (2 * L)) :=
    funext fun x ↦ (hd1 x).deriv
  refine ⟨fun x _ ↦ ?_, by rw [hfn1]; simp, ?_⟩
  · have hd2 : HasDerivAt (fun t ↦ -ω * Real.sin (Real.pi * t / (2 * L)))
        (-(ω ^ 2) * Real.cos (Real.pi * x / (2 * L))) x :=
      ((hl x).sin.const_mul (-ω)).congr_deriv (by ring)
    refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
    · rw [hfn1]; exact hd2.differentiableAt
    · rw [hfn1, hd2.deriv]; dsimp [ω]; ring
  · have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL.ne']
    simp [harg]

/-- Rayleigh-quotient identity and sharp lower bound `π ^ 2 / (4 * L ^ 2) ≤ Λ` for any nonzero
`C^2` eigenmode of `IsBucklingEigenmode L Λ δφ`. -/
theorem bucklingEigenmode_eigenvalue_ge {L Λ : ℝ} (hL : 0 < L) (δφ : ℝ → ℝ)
    (hδφ : ContDiff ℝ 2 δφ) (heig : IsBucklingEigenmode L Λ δφ)
    (hpos : 0 < ∫ x in (0 : ℝ)..L, δφ x ^ 2) :
    (∫ x in (0 : ℝ)..L, deriv δφ x ^ 2) = Λ * (∫ x in (0 : ℝ)..L, δφ x ^ 2) ∧
      Real.pi ^ 2 / (4 * L ^ 2) ≤ Λ := by
  obtain ⟨hode_pts, hd0, hL0⟩ := heig
  have hode : ∀ x ∈ Set.Icc 0 L, deriv (deriv δφ) x + Λ * δφ x = 0 :=
    fun x hx ↦ (hode_pts x hx).2.2
  have hd1 : Differentiable ℝ δφ := hδφ.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv δφ) := hδφ.differentiable_deriv_two
  have hc1 : Continuous (deriv δφ) := hδφ.continuous_deriv (by decide)
  have hc2 : Continuous (deriv (deriv δφ)) :=
    (hδφ.deriv' : ContDiff ℝ 1 (deriv δφ)).continuous_deriv_one
  have hint1 : IntervalIntegrable (fun x ↦ deriv δφ x ^ 2) volume 0 L :=
    (hc1.pow 2).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun x ↦ δφ x * deriv (deriv δφ) x) volume 0 L :=
    (hδφ.continuous.mul hc2).intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ δφ x * deriv δφ x)
    (fun x _ ↦ ((hd1 x).hasDerivAt.mul (hd2 x).hasDerivAt).congr_deriv (by ring))
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hL0, hd0, zero_mul, mul_zero, sub_self] at hftc
  have hcongr : (∫ x in (0 : ℝ)..L, δφ x * deriv (deriv δφ) x) =
      -(Λ * ∫ x in (0 : ℝ)..L, δφ x ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ -(Λ * δφ x ^ 2)) fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx; linear_combination δφ x * hode x hx,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hray : (∫ x in (0 : ℝ)..L, deriv δφ x ^ 2) = Λ * (∫ x in (0 : ℝ)..L, δφ x ^ 2) := by
    linarith [hftc, hcongr]
  have hwirt := mixedWirtinger_inequality hL δφ (deriv δφ)
    (fun x _ ↦ (hd1 x).hasDerivAt) hc1.continuousOn hL0
  exact ⟨hray, le_of_mul_le_mul_right (hwirt.trans_eq hray) hpos⟩

/-- Effective buckling length `L_b = 2 * L` of a fixed-free cantilever of length `L`. -/
def cantileverBucklingLength (L : ℝ) : ℝ := 2 * L

/-- Defining formula for `cantileverBucklingLength`. -/
theorem cantileverBucklingLength_def (L : ℝ) : cantileverBucklingLength L = 2 * L := rfl

/-- Expression of the classical Euler critical load `eulerCriticalLoad` in terms of the cantilever
buckling length `cantileverBucklingLength L = 2 * L`. -/
theorem eulerCriticalLoad_eq_bucklingLength {L : ℝ} (EI : ℝ) (hL : L ≠ 0) :
    eulerCriticalLoad L EI = EI * Real.pi ^ 2 / cantileverBucklingLength L ^ 2 := by
  rw [eulerCriticalLoad_def, cantileverBucklingLength_def]; field_simp; ring

/-- Buckling-length and Euler-load representations of `compressibleCriticalLoad`. -/
theorem compressibleCriticalLoad_bucklingLength_and_eq222 {L EA : ℝ} (EI : ℝ) (hEA : 0 < EA)
    (hL : L ≠ 0) :
    compressibleCriticalLoad L EA EI =
        (EA / 2) * (1 - Real.sqrt (1 -
          4 * EI * Real.pi ^ 2 / (EA * cantileverBucklingLength L ^ 2))) ∧
      compressibleCriticalLoad L EA EI =
        EA * (1 / 2 - Real.sqrt (1 / 4 - eulerCriticalLoad L EI / EA)) := by
  have hEA_ne : EA ≠ 0 := hEA.ne'
  refine ⟨?_, ?_⟩
  · rw [compressibleCriticalLoad_def, cantileverBucklingLength_def]; congr 3; field_simp; ring
  · rw [compressibleCriticalLoad_def, eulerCriticalLoad_def]
    have h4 : (1 : ℝ) - EI * Real.pi ^ 2 / (EA * L ^ 2) =
        4 * (1 / 4 - EI * Real.pi ^ 2 / (4 * L ^ 2) / EA) := by field_simp
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]; ring

/-- Dimensionless numerical benchmark bounds for `L = 1`, `EI = 1`, and `EA ∈ {100, 10000}`,
verifying `P_E ≈ 2.4674`, exact `P_cr ≈ 2.531485` and two-term `P_E (1 + P_E / EA) ≈ 2.5283` at
`EA = 100`, and six-digit agreement `≈ 2.46801` at `EA = 10000`. -/
theorem buckling_dimensionless_benchmarks :
    (24674 / 10000 < eulerCriticalLoad 1 1 ∧ eulerCriticalLoad 1 1 < 24675 / 10000) ∧
    (253148 / 100000 < compressibleCriticalLoad 1 100 1 ∧
      compressibleCriticalLoad 1 100 1 < 253149 / 100000) ∧
    (25282 / 10000 < eulerCriticalLoad 1 1 * (1 + eulerCriticalLoad 1 1 / 100) ∧
      eulerCriticalLoad 1 1 * (1 + eulerCriticalLoad 1 1 / 100) < 25284 / 10000) ∧
    (246800 / 100000 < compressibleCriticalLoad 1 10000 1 ∧
      compressibleCriticalLoad 1 10000 1 < 246802 / 100000) ∧
    (246800 / 100000 < eulerCriticalLoad 1 1 * (1 + eulerCriticalLoad 1 1 / 10000) ∧
      eulerCriticalLoad 1 1 * (1 + eulerCriticalLoad 1 1 / 10000) < 246802 / 100000) := by
  have hpi_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have hPE_lo : (3.141592 : ℝ) ^ 2 / 4 < eulerCriticalLoad 1 1 := by
    rw [eulerCriticalLoad_def]; linarith
  have hPE_hi : eulerCriticalLoad 1 1 < (3.141593 : ℝ) ^ 2 / 4 := by
    rw [eulerCriticalLoad_def]; linarith
  have hs100_hi : Real.sqrt (1 - 1 * Real.pi ^ 2 / (100 * 1 ^ 2)) < 1 - 2 * 253148 / 10000000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hs100_lo : 1 - 2 * 253149 / 10000000 < Real.sqrt (1 - 1 * Real.pi ^ 2 / (100 * 1 ^ 2)) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hs1e4_hi : Real.sqrt (1 - 1 * Real.pi ^ 2 / (10000 * 1 ^ 2)) < 1 - 2 * 246800 / 1000000000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hs1e4_lo : 1 - 2 * 246802 / 1000000000 < Real.sqrt (1 - 1 * Real.pi ^ 2 / (10000 * 1 ^ 2)) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ⟨by nlinarith, by nlinarith⟩, ?_,
    ⟨by nlinarith, by nlinarith⟩⟩
  · rw [compressibleCriticalLoad_def]; exact ⟨by linarith, by linarith⟩
  · rw [compressibleCriticalLoad_def]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2104_09262
