module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08257.ContinuousAKNS
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# AKNS-ZS Dyson Series, Gauge Transformation, and Linear Fourier First-Order Term

Norm-convergent Dyson series, gauge transformation $G(x, z) = \mathrm{diag}(e^{-\pi i x z},
e^{\pi i x z})$, gauge equivalence $\mathcal{F}^G[u](z) = G(1, z)\,\mathcal{F}[u](z)$, and
first-order linear Fourier term for the continuous AKNS-ZS system in Section 2 of Pavle Saksida,
*Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Dyson series**: `aknsDysonTerm`, `hasSum_aknsDysonTerm`, `aknsPropagator_eq_dysonSeriesLeft`.
- **Gauge transformation**: `aknsGaugeMatrix`, `aknsGaugeLax`, `hasDerivAt_aknsGaugeMatrix`,
  `aknsGaugeLax_eq_gauge_connection`, `aknsGaugePropagator`, `aknsGaugeTransform`,
  `aknsGaugePropagator_eq_mul`, `aknsGaugeTransform_eq`, `aknsGaugeTransform_int`.
- **Gauge Dyson series & first-order Fourier term**: `aknsGaugeDysonTerm`,
  `hasSum_aknsGaugeDysonTerm`, `aknsGaugeDysonTerm_one`, `aknsGaugeDysonTerm_one_eval_one`.

## Source correspondence

- Section 2, Dyson series expansion (lines 274--282).
- Section 2, gauge transformation and linear Fourier first-order term (lines 283--307).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Matrix Matrix.Norms.L2Operator Real Topology

namespace Papers.arxiv_2112_08257

section AKNSGaugeDyson

private noncomputable def offDiagCLM : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := offDiagMatrix
      map_add' := offDiagMatrix_add
      map_smul' := fun r u ↦ by rw [← offDiagMatrix_real_smul]; rfl }

private lemma offDiagCLM_apply (u : ℂ) : offDiagCLM u = offDiagMatrix u := rfl

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)
private lemma clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
private lemma clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]
private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma integrableOn_aknsLax {a b : ℝ} {u : ℝ → ℂ} (hu : IntegrableOn u (Icc a b))
    (z : ℝ) : IntegrableOn (fun t ↦ aknsLax (u t) z) (Icc a b) := by
  have heq : (fun t ↦ aknsLax (u t) z) = fun t ↦ aknsLax 0 z + offDiagCLM (u t) :=
    funext fun t ↦ aknsLax_eq_add_offDiag (u t) z
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (offDiagCLM.integrable_comp hu)

private lemma isCaratheodoryLipschitzOn_mulLeft {a b : ℝ} (hab : a ≤ b)
    (L : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hL : IntegrableOn L (Icc a b)) :
    ODE.IsCaratheodoryLipschitzOn (fun t M ↦ L t * M) a b
      (fun t ↦ ‖ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (L t)‖) := by
  have hA : IntegrableOn
      (fun t ↦ ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (L t)) (Icc a b) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).integrable_comp hL
  simpa only [ContinuousLinearMap.mul_apply', add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear hab hA.aestronglyMeasurable hA.norm integrableOn_zero

private lemma absolutelyContinuousOnInterval_matrix_mul
    {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ F t * G t) a b :=
  (hF.prodMk hG).comp_of_contDiffAt fun _ _ ↦
    ((ContinuousLinearMap.mul ℝ
      (Matrix (Fin 2) (Fin 2) ℂ)).isBoundedBilinearMap.contDiff (n := 1)).contDiffAt

/-! #### Dyson Series Expansion -/

/-- The `d`-th iterated simplex integral term of the AKNS Dyson series on `[0, x]`. -/
noncomputable def aknsDysonTerm (u : ℝ → ℂ) (z : ℝ) : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => fun _ ↦ 1
  | d + 1 => fun x ↦ ∫ s in (0 : ℝ)..x, aknsLax (u s) z * aknsDysonTerm u z d s

@[simp] theorem aknsDysonTerm_zero (u : ℝ → ℂ) (z x : ℝ) : aknsDysonTerm u z 0 x = 1 := by rfl
theorem aknsDysonTerm_succ (u : ℝ → ℂ) (z : ℝ) (d : ℕ) (x : ℝ) :
    aknsDysonTerm u z (d + 1) x =
      ∫ s in (0 : ℝ)..x, aknsLax (u s) z * aknsDysonTerm u z d s := by rfl

private lemma integral_mul_pow_div_factorial {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..x, k s * ((∫ τ in (0 : ℝ)..s, k τ) ^ d / (d.factorial : ℝ))) =
      (∫ τ in (0 : ℝ)..x, k τ) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).mpr hk
  let K : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, k τ
  let Ψ : ℝ → ℝ := fun r ↦ K r ^ (d + 1) / ((d + 1).factorial : ℝ)
  have hK_ac := hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 x :=
    (hK_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ (d + 1) / ((d + 1).factorial : ℝ))
      fun _ _ ↦ ((contDiff_id.pow (d + 1)).div_const _).contDiffAt).mono
      (by rw [uIcc_of_le hx.1, uIcc_of_le h01]; exact Icc_subset_Icc_right hx.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc 0 x → k s * (K s ^ d / (d.factorial : ℝ)) = deriv Ψ s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hs hsx
    rw [uIoc_of_le hx.1] at hsx
    have hdK := hs (uIcc_of_le h01 ▸ ⟨hsx.1.le, hsx.2.trans hx.2⟩) 0 left_mem_uIcc
    have hdΨ : HasDerivAt Ψ (((d + 1 : ℝ) * K s ^ d * k s) / ((d + 1).factorial : ℝ)) s := by
      simpa [Ψ] using (hdK.pow (d + 1)).div_const ((d + 1).factorial : ℝ)
    rw [hdΨ.deriv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hpos : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp [Ψ, K, zero_pow (Nat.succ_ne_zero d)]

private lemma hasSum_iteratedIntegral_of_integrableOn
    (L : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hL : IntegrableOn L (Icc 0 1))
    {T : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hT0 : ∀ x, T 0 x = 1)
    (hTs : ∀ d x, T (d + 1) x = ∫ s in (0 : ℝ)..x, L s * T d s)
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hΦ_cont : ContinuousOn Φ (Icc 0 1))
    (hΦ_sol : ∀ x ∈ Icc (0 : ℝ) 1, Φ x = 1 + ∫ s in (0 : ℝ)..x, L s * Φ s)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun d ↦ T d x) (Φ x) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let k : ℝ → ℝ := fun s ↦ ‖L s‖
  have hk : IntegrableOn k (Icc 0 1) := hL.norm
  let K : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, k τ
  have hK_cont : ContinuousOn K (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le h01 ▸ hk)
    rwa [uIcc_of_le h01] at h
  have hk_int_pow : ∀ d : ℕ, IntegrableOn (fun s ↦ k s * (K s ^ d / (d.factorial : ℝ))) (Icc 0 1) :=
    fun d ↦ by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hK_cont.pow d).div_const (d.factorial : ℝ))
      refine (hk.mul_const (max B 0)).mono'
        (hk.aestronglyMeasurable.mul
          (((hK_cont.pow d).div_const _).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (L s))]
      exact mul_le_mul_of_nonneg_left ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)
  have hcara := isCaratheodoryLipschitzOn_mulLeft h01 L hL
  have hT_bnd : ∀ d : ℕ, ContinuousOn (T d) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ‖T d r‖ ≤ K r ^ d / (d.factorial : ℝ) := by
    intro d; induction d with
    | zero =>
      refine ⟨continuousOn_const.congr fun r _ ↦ hT0 r, fun r _ ↦ ?_⟩
      rw [hT0]
      change ‖Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ))‖ ≤ _
      simp
    | succ d ih =>
      have hLT : IntegrableOn (fun s ↦ L s * T d s) (Icc 0 1) := hcara.integrableOn_comp ih.1
      have hprim : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, L s * T d s) (Icc 0 1) := by
        have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le h01 ▸ hLT)
        rwa [uIcc_of_le h01] at h
      refine ⟨hprim.congr fun r _ ↦ hTs d r, fun r hr ↦ ?_⟩
      rw [hTs]
      have hdom : IntervalIntegrable (fun s ↦ k s * (K s ^ d / (d.factorial : ℝ))) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hk_int_pow d).mono_set (Icc_subset_Icc_right hr.2))
      refine (intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hdom).trans_eq
        (integral_mul_pow_div_factorial hk d hr)
      filter_upwards with s hs
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (ih.2 s ⟨hs.1.le, hs.2.trans hr.2⟩) (norm_nonneg _))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ_cont.sub (continuousOn_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ))))
  let M₀ := max M 0
  let E : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun N r ↦ Φ r - ∑ d ∈ Finset.range (N + 1), T d r
  have hE_cont : ∀ N : ℕ, ContinuousOn (E N) (Icc 0 1) := by
    intro N; induction N with
    | zero =>
      have heq : E 0 = fun r ↦ Φ r - T 0 r := funext fun r ↦ by simp [E]
      rw [heq]; exact hΦ_cont.sub (hT_bnd 0).1
    | succ N ih =>
      have heq : E (N + 1) = fun r ↦ E N r - T (N + 1) r :=
        funext fun r ↦ by simp only [E, Finset.sum_range_succ, sub_sub]
      rw [heq]; exact ih.sub (hT_bnd (N + 1)).1
  have h_iv {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hG : ContinuousOn G (Icc 0 1))
      {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (fun s ↦ L s * G s) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((hcara.integrableOn_comp hG).mono_set (Icc_subset_Icc_right hr.2))
  have hE_eq : ∀ (N : ℕ), ∀ r ∈ Icc (0 : ℝ) 1,
      E (N + 1) r = ∫ s in (0 : ℝ)..r, L s * E N s := by
    intro N; induction N with
    | zero =>
      intro r hr
      simp only [E, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hT0 r, ← sub_sub, hΦ_sol r hr, add_sub_cancel_left, hTs 0 r,
        ← intervalIntegral.integral_sub (h_iv hΦ_cont hr) (h_iv (hT_bnd 0).1 hr)]
      exact intervalIntegral.integral_congr fun s _ ↦ (mul_sub (L s) (Φ s) (T 0 s)).symm
    | succ N ih =>
      intro r hr
      have hstep : E (N + 2) r = E (N + 1) r - T (N + 2) r := by
        simp only [E, Finset.sum_range_succ, sub_sub]
      rw [hstep, ih r hr, hTs (N + 1) r,
        ← intervalIntegral.integral_sub (h_iv (hE_cont N) hr) (h_iv (hT_bnd (N + 1)).1 hr)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_sub]; congr 1; simp only [E, Finset.sum_range_succ, sub_sub]
  have hrem_bnd : ∀ (N : ℕ), ∀ r ∈ Icc (0 : ℝ) 1,
      ‖E N r‖ ≤ M₀ * (K r ^ N / (N.factorial : ℝ)) := by
    intro N; induction N with
    | zero =>
      intro r hr
      have heqr : E 0 r = Φ r - 1 := by simp [E, hT0]
      rw [heqr]; simpa [M₀] using (hM r hr).trans (le_max_left M 0)
    | succ N ih =>
      intro r hr; rw [hE_eq N r hr]
      have hdom : IntervalIntegrable
          (fun s ↦ M₀ * (k s * (K s ^ N / (N.factorial : ℝ)))) volume 0 r :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hk_int_pow N).mono_set (Icc_subset_Icc_right hr.2))).const_mul M₀
      calc ‖∫ s in (0 : ℝ)..r, L s * E N s‖
        _ ≤ ∫ s in (0 : ℝ)..r, M₀ * (k s * (K s ^ N / (N.factorial : ℝ))) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hdom
            filter_upwards with s hs
            calc ‖L s * E N s‖ ≤ k s * ‖E N s‖ := norm_mul_le _ _
              _ ≤ k s * (M₀ * (K s ^ N / (N.factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans hr.2⟩) (norm_nonneg _)
              _ = M₀ * (k s * (K s ^ N / (N.factorial : ℝ))) := by ring
        _ = M₀ * ((K r ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
            rw [intervalIntegral.integral_const_mul, integral_mul_pow_div_factorial hk N hr]
  have hsum_norm : Summable (fun d ↦ ‖T d x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ (hT_bnd d).2 x hx)
      (Real.summable_pow_div_factorial (K x))
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (Real.summable_pow_div_factorial (K x)).tendsto_atTop_zero.const_mul M₀)
  rw [norm_sub_rev]; exact hrem_bnd N x hx

/-- **Norm-convergent Dyson series for `aknsPropagator`.** For every `u ∈ L¹[0, 1]`, `z : ℝ`, and
`x ∈ [0, 1]`, the iterated simplex integrals `aknsDysonTerm u z d x` sum to `aknsPropagator u z x`.
-/
theorem hasSum_aknsDysonTerm {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun d ↦ aknsDysonTerm u z d x) (aknsPropagator u z x) :=
  hasSum_iteratedIntegral_of_integrableOn (fun s ↦ aknsLax (u s) z) (integrableOn_aknsLax hu z)
    (aknsDysonTerm_zero u z) (aknsDysonTerm_succ u z)
    (continuousOn_aknsPropagator u z) (fun _ hr ↦ aknsPropagator_eq_one_add_integral hu z hr) hx

/-- Bridge to `TauCeti.dysonSeriesLeft` when `u : ℝ → ℂ` is continuous. -/
theorem aknsPropagator_eq_dysonSeriesLeft {u : ℝ → ℂ} (hu : Continuous u) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsPropagator u z x = TauCeti.dysonSeriesLeft (fun s ↦ aknsLax (u s) z) x := by
  have hL : Continuous (fun s ↦ aknsLax (u s) z) := by
    have heq : (fun s ↦ aknsLax (u s) z) = fun s ↦ aknsLax 0 z + offDiagCLM (u s) :=
      funext fun s ↦ aknsLax_eq_add_offDiag (u s) z
    rw [heq]; exact continuous_const.add (offDiagCLM.continuous.comp hu)
  symm
  refine eqOn_aknsPropagator_of_eq_one_add_integral hu.integrableOn_Icc z
    (TauCeti.continuous_dysonSeriesLeft hL).continuousOn (fun t _ ↦ ?_) hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ TauCeti.hasDerivAt_dysonSeriesLeft hL s)
    ((hL.mul (TauCeti.continuous_dysonSeriesLeft hL)).intervalIntegrable 0 t),
    TauCeti.dysonSeriesLeft_zero]
  abel

/-! #### Gauge Transformation and Linear Fourier First-Order Term -/

/-- The gauge transformation matrix `G(x, z) = diag(e^{-π i x z}, e^{π i x z}) = E(-x, z)`. -/
noncomputable def aknsGaugeMatrix (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := phaseMatrix (-x) z

theorem aknsGaugeMatrix_def (x z : ℝ) : aknsGaugeMatrix x z = phaseMatrix (-x) z := by rfl
@[simp] theorem aknsGaugeMatrix_zero_left (z : ℝ) : aknsGaugeMatrix 0 z = 1 := by
  simp [aknsGaugeMatrix]
@[simp] theorem inv_aknsGaugeMatrix (x z : ℝ) : (aknsGaugeMatrix x z)⁻¹ = phaseMatrix x z := by
  simp [aknsGaugeMatrix]

/-- The gauge-transformed Lax matrix `L^G(x, z) = offDiagMatrix (e^{-2 π i x z} u(x))`. -/
noncomputable def aknsGaugeLax (u : ℝ → ℂ) (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  offDiagMatrix (Complex.exp (-2 * Real.pi * Complex.I * x * z) * u x)

theorem aknsGaugeLax_def (u : ℝ → ℂ) (x z : ℝ) :
    aknsGaugeLax u x z = offDiagMatrix (Complex.exp (-2 * Real.pi * Complex.I * x * z) * u x) := by
  rfl

/-- Exact spatial derivative `G_x(x, z) = -L(0, z) G(x, z)` of the gauge matrix. -/
theorem hasDerivAt_aknsGaugeMatrix (x z : ℝ) :
    HasDerivAt (fun y ↦ aknsGaugeMatrix y z) (-aknsLax 0 z * aknsGaugeMatrix x z) x := by
  have heq : (fun y : ℝ ↦ NormedSpace.exp (y • (-aknsLax 0 z))) = fun y ↦ aknsGaugeMatrix y z :=
    funext fun y ↦ by rw [smul_neg, ← neg_smul, exp_smul_aknsLax_zero, aknsGaugeMatrix_def]
  have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-aknsLax 0 z) x
  have hval : -aknsLax 0 z * NormedSpace.exp (x • (-aknsLax 0 z)) =
      -aknsLax 0 z * aknsGaugeMatrix x z := congrArg (-aknsLax 0 z * ·) (congrFun heq x)
  rwa [heq, hval] at hd

/-- **Gauge connection identity:** `G_x G⁻¹ + G L G⁻¹ = L^G`. -/
theorem aknsGaugeLax_eq_gauge_connection (u : ℝ → ℂ) (x z : ℝ) :
    deriv (fun y ↦ aknsGaugeMatrix y z) x * (aknsGaugeMatrix x z)⁻¹ +
        aknsGaugeMatrix x z * aknsLax (u x) z * (aknsGaugeMatrix x z)⁻¹ =
      aknsGaugeLax u x z := by
  have hderiv : deriv (fun y ↦ aknsGaugeMatrix y z) x = -aknsLax 0 z * aknsGaugeMatrix x z :=
    (hasDerivAt_aknsGaugeMatrix x z).deriv
  rw [hderiv, inv_aknsGaugeMatrix, aknsGaugeMatrix_def, mul_assoc (-aknsLax 0 z),
    phaseMatrix_mul_phaseMatrix, neg_add_cancel, phaseMatrix_zero_left, mul_one,
    aknsLax_eq_add_offDiag (u x) z, mul_add, add_mul]
  have hdiag : phaseMatrix (-x) z * aknsLax 0 z * phaseMatrix x z = aknsLax 0 z := by
    have h := adPhase_qsuMatrix (-x) z (Real.pi * Complex.I * z) 0
    simpa [aknsLax_def, adPhase_def] using h
  have hoff : phaseMatrix (-x) z * offDiagMatrix (u x) * phaseMatrix x z = aknsGaugeLax u x z := by
    have h := adPhase_offDiagMatrix (-x) z (u x)
    simp only [adPhase_def, neg_neg] at h
    rw [h, aknsGaugeLax_def]
    congr 1; congr 1; congr 1; push_cast; ring
  rw [hdiag, hoff, neg_add_cancel_left]

private lemma integrableOn_exp_mul {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z) * u x)
      (Icc 0 1) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z)) := by
    fun_prop
  refine hu.norm.mono' (hcont.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with x
  have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z)‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (x : ℂ) * z =
      ((-2 * Real.pi * x * z : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hnorm, one_mul]

private lemma integrableOn_aknsGaugeLax {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ) :
    IntegrableOn (fun x ↦ aknsGaugeLax u x z) (Icc 0 1) :=
  offDiagCLM.integrable_comp (integrableOn_exp_mul hu z)

/-- The gauge-transformed AKNS propagator `Φ^G[u](x; z)` solving `Φ^G_x = L^G(x, z) Φ^G` on
`[0, 1]` with `Φ^G(0; z) = 1`. -/
noncomputable def aknsGaugePropagator (u : ℝ → ℂ) (z x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if hu : IntegrableOn u (Icc 0 1) then
    (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsGaugeLax u t z)
      (integrableOn_aknsGaugeLax hu z)).forwardSol 1 (clamp01 x)
  else
    aknsGaugeMatrix (clamp01 x) z

/-- The gauge-transformed AKNS nonlinear Fourier transform `𝓕^G[u](z) = Φ^G[u](1; z)`. -/
noncomputable def aknsGaugeTransform (u : ℝ → ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  aknsGaugePropagator u z 1

theorem aknsGaugeTransform_def (u : ℝ → ℂ) (z : ℝ) :
    aknsGaugeTransform u z = aknsGaugePropagator u z 1 := by rfl
private lemma aknsGaugePropagator_pos {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z x : ℝ) :
    aknsGaugePropagator u z x =
      (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsGaugeLax u t z)
        (integrableOn_aknsGaugeLax hu z)).forwardSol 1 (clamp01 x) := by
  simp only [aknsGaugePropagator, hu, ↓reduceDIte]
private lemma aknsGaugePropagator_neg {u : ℝ → ℂ} (hu : ¬ IntegrableOn u (Icc 0 1)) (z x : ℝ) :
    aknsGaugePropagator u z x = aknsGaugeMatrix (clamp01 x) z := by
  simp only [aknsGaugePropagator, hu, ↓reduceDIte]

private lemma aknsGaugePropagator_eq_one_add_integral {u : ℝ → ℂ}
    (hu : IntegrableOn u (Icc 0 1)) (z : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsGaugePropagator u z x =
      1 + ∫ s in (0 : ℝ)..x, aknsGaugeLax u s z * aknsGaugePropagator u z s := by
  let hf := isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsGaugeLax u t z)
    (integrableOn_aknsGaugeLax hu z)
  have heq : ∀ r ∈ Icc (0 : ℝ) 1, aknsGaugePropagator u z r = hf.forwardSol 1 r :=
    fun r hr ↦ by rw [aknsGaugePropagator_pos hu, clamp01_of_mem hr]
  rw [heq x hx, hf.forwardSol_eq_add_intervalIntegral 1 x hx]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hx.1] at hs; rw [heq s ⟨hs.1, hs.2.trans hx.2⟩]

private lemma continuousOn_aknsGaugePropagator {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1))
    (z : ℝ) : ContinuousOn (aknsGaugePropagator u z) (Icc 0 1) := by
  have hcont := (isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun t ↦ aknsGaugeLax u t z)
    (integrableOn_aknsGaugeLax hu z)).continuousOn_forwardSol 1
  exact ((hcont.comp_continuous continuous_clamp01 clamp01_mem_Icc).congr fun x ↦
    (aknsGaugePropagator_pos hu z x).symm).continuousOn

/-- **Gauge equivalence of AKNS propagators:** `Φ^G(x; z) = G(x, z) Φ(x; z)` on `[0, 1]`. -/
theorem aknsGaugePropagator_eq_mul (u : ℝ → ℂ) (z : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsGaugePropagator u z x = aknsGaugeMatrix x z * aknsPropagator u z x := by
  by_cases hu : IntegrableOn u (Icc 0 1)
  · let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ aknsGaugeMatrix r z * aknsPropagator u z r
    have hG_cont : Continuous (fun r ↦ aknsGaugeMatrix r z) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_aknsGaugeMatrix r z).continuousAt
    have hG_deriv_cont : Continuous (fun r ↦ -aknsLax 0 z * aknsGaugeMatrix r z) :=
      (continuous_const (y := -aknsLax 0 z)).mul hG_cont
    have hG_ac : AbsolutelyContinuousOnInterval (fun r ↦ aknsGaugeMatrix r z) 0 1 :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hG_deriv_cont.integrableOn_Icc).mpr fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_aknsGaugeMatrix s z)
            (hG_deriv_cont.intervalIntegrable 0 t), add_sub_cancel]).1
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 :=
      absolutelyContinuousOnInterval_matrix_mul hG_ac
        (absolutelyContinuousOnInterval_aknsPropagator u z)
    have hΨ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 1), HasDerivAt Ψ (aknsGaugeLax u s z * Ψ s) s := by
      filter_upwards [ae_hasDerivAt_aknsPropagator hu z] with s hs
      refine ((hasDerivAt_aknsGaugeMatrix s z).mul hs).congr_deriv ?_
      have hconn := aknsGaugeLax_eq_gauge_connection u s z
      rw [(hasDerivAt_aknsGaugeMatrix s z).deriv] at hconn
      rw [← hconn]; dsimp only [Ψ]
      rw [add_mul, mul_assoc (-aknsLax 0 z * aknsGaugeMatrix s z), inv_aknsGaugeMatrix,
        aknsGaugeMatrix_def, ← mul_assoc (phaseMatrix s z), phaseMatrix_mul_phaseMatrix,
        add_neg_cancel, phaseMatrix_zero_left, one_mul,
        mul_assoc (phaseMatrix (-s) z * aknsLax (u s) z),
        ← mul_assoc (phaseMatrix s z), phaseMatrix_mul_phaseMatrix, add_neg_cancel,
        phaseMatrix_zero_left, one_mul]
      noncomm_ring
    have hΨ_cont : ContinuousOn Ψ (Icc 0 1) :=
      hΨ_ac.continuousOn.mono (uIcc_of_le zero_le_one).symm.subset
    have hcara := isCaratheodoryLipschitzOn_mulLeft zero_le_one (fun s ↦ aknsGaugeLax u s z)
      (integrableOn_aknsGaugeLax hu z)
    have hΨ_sol : ∀ t ∈ Icc (0 : ℝ) 1, Ψ t = 1 + ∫ s in (0 : ℝ)..t, aknsGaugeLax u s z * Ψ s :=
      fun t ht ↦ by
        simpa [Ψ] using
          (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
            zero_le_one (hcara.integrableOn_comp hΨ_cont)).mp ⟨hΨ_ac, hΨ_deriv⟩ t ht
    have heq := hcara.eqOn_forwardSol_of_eq_add_intervalIntegral hΨ_cont hΨ_sol hx
    rw [aknsGaugePropagator_pos hu, clamp01_of_mem hx]
    exact heq.symm
  · rw [aknsGaugePropagator_neg hu, aknsPropagator_of_not_integrableOn hu,
      clamp01_of_mem hx, mul_one]

@[simp] theorem aknsGaugePropagator_zero (u : ℝ → ℂ) (z : ℝ) : aknsGaugePropagator u z 0 = 1 := by
  rw [aknsGaugePropagator_eq_mul u z (left_mem_Icc.mpr zero_le_one), aknsGaugeMatrix_zero_left,
    aknsPropagator_zero, mul_one]

/-- **Gauge relation for `aknsGaugeTransform`:** `𝓕^G[u](z) = E(-1, z) 𝓕[u](z)`. -/
theorem aknsGaugeTransform_eq (u : ℝ → ℂ) (z : ℝ) :
    aknsGaugeTransform u z = phaseMatrix (-1) z * aknsTransform u z := by
  rw [aknsGaugeTransform_def, aknsTransform_def,
    aknsGaugePropagator_eq_mul u z (right_mem_Icc.mpr zero_le_one), aknsGaugeMatrix_def]

/-- At integer frequencies `n : ℤ`, `𝓕^G[u](n) = (-1) ^ n • 𝓕[u](n)`. -/
theorem aknsGaugeTransform_int (u : ℝ → ℂ) (n : ℤ) :
    aknsGaugeTransform u (n : ℝ) = (-1 : ℂ) ^ n • aknsTransform u (n : ℝ) := by
  rw [aknsGaugeTransform_eq, phaseMatrix_neg_one_int, smul_mul_assoc, one_mul]

/-- The `d`-th iterated simplex integral term of the gauge-transformed AKNS Dyson series. -/
noncomputable def aknsGaugeDysonTerm (u : ℝ → ℂ) (z : ℝ) : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => fun _ ↦ 1
  | d + 1 => fun x ↦ ∫ s in (0 : ℝ)..x, aknsGaugeLax u s z * aknsGaugeDysonTerm u z d s

@[simp] theorem aknsGaugeDysonTerm_zero (u : ℝ → ℂ) (z x : ℝ) :
    aknsGaugeDysonTerm u z 0 x = 1 := by rfl
theorem aknsGaugeDysonTerm_succ (u : ℝ → ℂ) (z : ℝ) (d : ℕ) (x : ℝ) :
    aknsGaugeDysonTerm u z (d + 1) x =
      ∫ s in (0 : ℝ)..x, aknsGaugeLax u s z * aknsGaugeDysonTerm u z d s := by rfl

/-- **Norm-convergent Dyson series in the new gauge:** `∑_{d=0}^∞ aknsGaugeDysonTerm u z d x`
converges to `aknsGaugePropagator u z x` for `u ∈ L¹[0, 1]` and `x ∈ [0, 1]`. -/
theorem hasSum_aknsGaugeDysonTerm {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun d ↦ aknsGaugeDysonTerm u z d x) (aknsGaugePropagator u z x) :=
  hasSum_iteratedIntegral_of_integrableOn (fun s ↦ aknsGaugeLax u s z)
    (integrableOn_aknsGaugeLax hu z) (aknsGaugeDysonTerm_zero u z) (aknsGaugeDysonTerm_succ u z)
    (continuousOn_aknsGaugePropagator hu z)
    (fun _ hr ↦ aknsGaugePropagator_eq_one_add_integral hu z hr) hx

/-- **First-order linearization of `aknsGaugeDysonTerm`:** the `d = 1` gauge Dyson term is the
off-diagonal block of the linear Fourier integral `∫₀ˣ e^{-2 π i s z} u(s) ds`. -/
theorem aknsGaugeDysonTerm_one {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aknsGaugeDysonTerm u z 1 x =
      offDiagMatrix (∫ s in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * s * z) * u s) := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * z) * u s) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((integrableOn_exp_mul hu z).mono_set (Icc_subset_Icc_right hx.2))
  rw [aknsGaugeDysonTerm_succ, ← offDiagCLM_apply, ← offDiagCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [aknsGaugeDysonTerm_zero, mul_one, offDiagCLM_apply, aknsGaugeLax_def]

/-- Endpoint `x = 1` specialization: the first-order gauge Dyson term of `𝓕^G[u](z)` is the
off-diagonal matrix of the classical Fourier transform `∫₀¹ e^{-2 π i s z} u(s) ds`. -/
theorem aknsGaugeDysonTerm_one_eval_one {u : ℝ → ℂ} (hu : IntegrableOn u (Icc 0 1)) (z : ℝ) :
    aknsGaugeDysonTerm u z 1 1 =
      offDiagMatrix (∫ s in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * s * z) * u s) :=
  aknsGaugeDysonTerm_one hu z (right_mem_Icc.mpr zero_le_one)

end AKNSGaugeDyson

end Papers.arxiv_2112_08257

end
