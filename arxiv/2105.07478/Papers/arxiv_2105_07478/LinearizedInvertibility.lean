module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Ducrot, Hao Kang, Pierre Magal, "A
   short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model",
   arXiv:2105.07478, https://arxiv.org/abs/2105.07478, DOI: https://doi.org/10.1090/proc/15892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2105_07478.BoundedVariation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Linearized Renewal Derivatives, Desingularized Smoothness, and Invertibility (Lemma 4.4)
Derivatives `(4.5)`–`(4.7)` of `F`, harmonic kernel `(4.8)`, `C¹` smoothness and linearization of
`h` (`desingularizedMap_apply_eq_integral`, `contDiffOn_desingularizedMap`,
`hasFDerivAt_desingularizedMap_snd`), and Lemma 4.4 (`complementLinearizedCLE`,
`desingularizedLinearizedCLE`) of `arXiv:2105.07478` (`main.tex:680-935`).
## Formalization notes
- `(4.7)` (`main.tex:689`) and `D_{(ω, ν, z)} h(0, 1, ν₀, 0)` (`main.tex:760, 824, 844`): since
  Lemma 4.2 gives `∂_ω G(ω, x) = -ω⁻¹ L_ω(x)` for `ω ≠ 0`, `∂_ω [∂_x F(ω, ν, w̄_ν)(x)] =
  +(ω⁻¹ ∂_w f(ν, w̄_ν)) L_ω(x)`, flipping the sign of the `dω` Stieltjes column and `(4.11)`.
-/

public section
namespace Papers.arxiv_2105_07478
open MeasureTheory Set Filter Topology
open Real (cos sin)
open scoped ENNReal NNReal Real
local instance instFactTwoPiPosLI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private abbrev Circ := AddCircle (2 * Real.pi)
private noncomputable abbrev HC := harmonicComplement
private abbrev PC := PeriodicCont
private noncomputable abbrev SubDom := (ℝ × ℝ) × HC
private noncomputable abbrev pFst := ContinuousLinearMap.fst ℝ (ℝ × ℝ) HC
private noncomputable abbrev pSnd := ContinuousLinearMap.snd ℝ (ℝ × ℝ) HC
private abbrev Ioi0 : Set ℝ := Ioi (0 : ℝ)
private theorem evAll {α : Type*} {l : Filter α} {p : α → Prop} (h : ∀ x, p x) : ∀ᶠ x in l, p x :=
  Eventually.of_forall h
variable {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}

/-! ### 1. Derivatives `(4.5)`–`(4.7)` of `F` and harmonic kernel `(4.8)` -/
/-- Under Assumption 3.2, the normalized delay operator `G(ω, ·)` fixes constant functions. -/
@[simp] theorem delayAvgCLM_constPeriodic (hreg : IsFertilityRegular m b) (ω c : ℝ) :
    delayAvgCLM m b hreg.integrable_kernel ω (constPeriodic c) = constPeriodic c := by
  ext θ; rw [delayAvgCLM_apply]
  simp only [constPeriodic_apply, integral_mul_const, hreg.integral_kernel_eq_one, one_mul]
private theorem hasDerivAt_pair_snd (ν w : ℝ) : HasDerivAt (fun y : ℝ ↦ (ν, y)) (0, 1) w := by
  simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.const_add (ν, 0)).hasDerivAt
private theorem partialW_eq_fderiv (hf : ContDiff ℝ 2 f) (ν w : ℝ) :
    partialW f ν w = fderiv ℝ f (ν, w) (0, 1) := partialW_def f ν w ▸
  ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt w
    (hasDerivAt_pair_snd ν w)).deriv
private theorem contDiff_uncurry_partialW (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ partialW f p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ partialW f p.1 p.2) = (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
    ∘ fderiv ℝ f from funext fun p ↦ partialW_eq_fderiv hf p.1 p.2]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right (m := 1) (by decide))
private theorem hasDerivAt_f_snd (hf : ContDiff ℝ 2 f) (ν w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ f (ν, y)) (partialW f ν w) w := partialW_def f ν w ▸
  (((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by decide)).differentiableAt).hasDerivAt
private theorem hasDerivAt_partialW_wBar (hf : ContDiff ℝ 2 f) (hEq : IsEquilibriumBranch f I wBar)
    {ν : ℝ} (hν : ν ∈ I) :
    HasDerivAt (fun μ ↦ partialW f μ (wBar μ)) (deriv (fun μ ↦ partialW f μ (wBar μ)) ν) ν :=
  ((((contDiff_uncurry_partialW hf).differentiable one_ne_zero).differentiableAt).comp ν
    (differentiableAt_id.prodMk ((hEq.contDiffOn_wBar.contDiffAt
      (hEq.isOpen_interval.mem_nhds hν)).differentiableAt one_ne_zero))).hasDerivAt
/-- Equation `(4.5)` (`main.tex:682`): Fréchet derivative of `x ↦ F(ω, ν, x)` at `w̄_ν`. -/
theorem hasFDerivAt_periodicNonlinearMap_equilibrium (hreg : IsFertilityRegular m b)
    (hf : ContDiff ℝ 2 f) (wBar : ℝ → ℝ) (ω ν : ℝ) :
    HasFDerivAt (fun x ↦ periodicNonlinearMap m b hreg.integrable_kernel f hf (ω, ν, x))
      (periodicLinearizedX m b hreg.integrable_kernel f ω ν (wBar ν)) (constPeriodic (wBar ν)) := by
  have hs : ContDiff ℝ 2 (fun y : ℝ ↦ f (ν, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  let φ : C(ℝ, ℝ) := ⟨fun y ↦ f (ν, y), hs.continuous⟩
  let G := delayAvgCLM m b hreg.integrable_kernel ω; let c₀ := constPeriodic (wBar ν)
  refine (((hasFDerivAt_id c₀).sub ((ContinuousMap.hasFDerivAt_postcomp φ (hs.of_le (by decide))
    (G c₀)).comp c₀ G.hasFDerivAt)).congr_of_eventuallyEq
    (evAll fun x ↦ by ext θ; simp [periodicNonlinearMap_apply, φ, G])).congr_fderiv ?_
  ext dx θ; simp only [G, c₀, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.coe_mk, constPeriodic_apply,
    delayAvgCLM_constPeriodic hreg ω (wBar ν), periodicLinearizedX_apply, ContinuousMap.smul_apply,
    smul_eq_mul]; rw [show (⇑φ : ℝ → ℝ) = fun y ↦ f (ν, y) from rfl,
    (hasDerivAt_f_snd hf ν (wBar ν)).hasFDerivAt.fderiv]; simp [mul_comm]
/-- Chain-rule expansion of `d/dν [∂_w f(ν, w̄_ν)]` on `I` (`(4.6)`, `main.tex:685`). -/
theorem deriv_partialW_comp_wBar (hf : ContDiff ℝ 2 f) (hEq : IsEquilibriumBranch f I wBar)
    {ν : ℝ} (hν : ν ∈ I) : deriv (fun μ ↦ partialW f μ (wBar μ)) ν =
      deriv (fun μ ↦ partialW f μ (wBar ν)) ν + deriv (partialW f ν) (wBar ν) * deriv wBar ν := by
  let ψ (p : ℝ × ℝ) := partialW f p.1 p.2; have h1 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hψ := ((contDiff_uncurry_partialW hf).differentiable h1).differentiableAt (x := (ν, wBar ν))
  have hw := (hEq.contDiffOn_wBar.contDiffAt (hEq.isOpen_interval.mem_nhds hν)).differentiableAt h1
  have hp1 : HasDerivAt (fun μ : ℝ ↦ (μ, wBar ν)) (1, 0) ν := by
    simpa using ((hasDerivAt_id ν).hasFDerivAt.prodMk (hasFDerivAt_const (wBar ν) ν)).hasDerivAt
  have hpt : HasDerivAt (fun μ : ℝ ↦ (μ, wBar μ)) (1, deriv wBar ν) ν := by
    simpa using ((hasDerivAt_id ν).hasFDerivAt.prodMk hw.hasDerivAt.hasFDerivAt).hasDerivAt
  change deriv (ψ ∘ fun μ ↦ (μ, wBar μ)) ν =
    deriv (ψ ∘ fun μ ↦ (μ, wBar ν)) ν + deriv (ψ ∘ fun y ↦ (ν, y)) (wBar ν) * deriv wBar ν
  rw [(hψ.hasFDerivAt.comp_hasDerivAt ν hpt).deriv, (hψ.hasFDerivAt.comp_hasDerivAt ν hp1).deriv,
    (hψ.hasFDerivAt.comp_hasDerivAt (wBar ν) (hasDerivAt_pair_snd ν (wBar ν))).deriv,
    show ((1 : ℝ), deriv wBar ν) = (1, 0) + deriv wBar ν • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, mul_comm]
/-- Equation `(4.6)` (`main.tex:685`): derivative of `ν ↦ ∂_x F(ω, ν, w̄_ν)(x)` on `I`. -/
theorem hasDerivAt_periodicLinearizedX_nu (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hEq : IsEquilibriumBranch f I wBar) (ω : ℝ) {ν : ℝ} (hν : ν ∈ I) (x : PeriodicCont) :
    HasDerivAt (fun μ ↦ periodicLinearizedX m b hreg.integrable_kernel f ω μ (wBar μ) x)
      (-(deriv (fun μ ↦ partialW f μ (wBar μ)) ν) • delayAvgCLM m b hreg.integrable_kernel ω x) ν :=
  ((hasDerivAt_const ν x).sub ((hasDerivAt_partialW_wBar hf hEq hν).smul_const
    (delayAvgCLM m b hreg.integrable_kernel ω x))).congr_of_eventuallyEq
    (evAll fun _ ↦ by simp [periodicLinearizedX_apply]) |>.congr_deriv (by rw [zero_sub, neg_smul])
/-- Equation `(4.7)` (`main.tex:689`, `+ω⁻¹` repair): derivative of `σ ↦ ∂_x F(σ, ν, w̄_ν)(x)`. -/
theorem hasDerivAt_periodicLinearizedX_omega (hreg : IsFertilityRegular m b)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) {ω : ℝ} (hω : ω ≠ 0) (ν : ℝ) (x : PeriodicCont) :
    HasDerivAt (fun σ ↦ periodicLinearizedX m b hreg.integrable_kernel f σ ν (wBar ν) x)
      ((ω⁻¹ * partialW f ν (wBar ν)) • stieltjesDelayCLM m b ω x) ω := by
  refine ((hasDerivAt_const ω x).sub ((hasDerivAt_delayAvgMap_fst hreg hω x).const_smul
    (partialW f ν (wBar ν)))).congr_of_eventuallyEq (evAll fun _ ↦ by
      simp [periodicLinearizedX_apply, delayAvgMap_def]) |>.congr_deriv ?_
  ext θ; simp only [zero_sub, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
private theorem int_mul_trig {k trig : ℝ → ℝ} (hk : IntegrableOn k Ioi0 volume)
    (htc : Continuous trig) (htb : ∀ l, |trig l| ≤ 1) :
    IntegrableOn (fun l ↦ k l * trig l) Ioi0 volume :=
  hk.norm.mono' (hk.aestronglyMeasurable.mul htc.aestronglyMeasurable) (evAll fun l ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (htb l))
private theorem int_mul_exp_neg_I {w k : ℝ → ℝ} (hk : IntegrableOn k Ioi0 volume)
    (hwk : ∀ l, k l = w l * Real.exp (-m * l)) :
    (∫ l in Ioi0, (w l : ℂ) * Complex.exp (-(((m : ℂ) + Complex.I) * (l : ℂ)))) =
      ((∫ l in Ioi0, k l * cos l : ℝ) : ℂ) - ((∫ l in Ioi0, k l * sin l : ℝ) : ℂ) * Complex.I := by
  have hc := int_mul_trig hk Real.continuous_cos Real.abs_cos_le_one
  have hs := int_mul_trig hk Real.continuous_sin Real.abs_sin_le_one
  have hcos : Integrable (fun l ↦ ((k l * cos l : ℝ) : ℂ)) (volume.restrict Ioi0) := hc.ofReal
  have hsin : Integrable (fun l ↦ ((k l * sin l : ℝ) : ℂ)) (volume.restrict Ioi0) := hs.ofReal
  simp_rw [show ∀ l : ℝ, (w l : ℂ) * Complex.exp (-(((m : ℂ) + Complex.I) * (l : ℂ))) =
      ((k l * cos l : ℝ) : ℂ) - ((k l * sin l : ℝ) : ℂ) * Complex.I from fun l ↦ by
    rw [show -(((m : ℂ) + Complex.I) * (l : ℂ)) = ((-m * l : ℝ) : ℂ) + ((-l : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hwk l]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring]
  rw [integral_sub hcos (hsin.mul_const Complex.I), integral_mul_const]
  exact congrArg₂ (· - ·) (Complex.ofRealCLM.integral_comp_comm hc)
    (congrArg (· * Complex.I) (Complex.ofRealCLM.integral_comp_comm hs))
/-- Equation `(4.8)` (`main.tex:697`): real and imaginary parts of `Δ(ν₀, i) = 0` at `ω₀ = 1`. -/
theorem charFun_eq_zero_cos_sin (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    partialW f ν₀ (wBar ν₀) * (∫ l in Ioi (0 : ℝ), fertilityKernel m b l * Real.cos l) = 1 ∧
      partialW f ν₀ (wBar ν₀) * (∫ l in Ioi (0 : ℝ), fertilityKernel m b l * Real.sin l) = 0 := by
  have hz := hHopf.charFun_eq_zero
  simp only [Complex.ofReal_one, one_mul, charFun_def, sub_eq_zero] at hz
  rw [int_mul_exp_neg_I hreg.integrable_kernel (fertilityKernel_apply m b)] at hz
  have hre := congrArg Complex.re hz.symm; have him := congrArg Complex.im hz.symm
  simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  exact ⟨by linarith, by linarith⟩
private theorem int_kernel_sin_zero (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    (∫ l in Ioi0, fertilityKernel m b l * sin l) = 0 :=
  let ⟨hcos, hsin⟩ := charFun_eq_zero_cos_sin hreg hHopf
  (mul_eq_zero.mp hsin).resolve_left fun hc ↦ by simp [hc] at hcos
private theorem delay_avg_one_shift (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) (g q : PC)
    (hsh : ∀ t l : ℝ, g ((t - 1 * l : ℝ) : Circ) = g (t : Circ) * cos l + q (t : Circ) * sin l) :
    delayAvgCLM m b hreg.integrable_kernel 1 g =
      (∫ l in Ioi0, fertilityKernel m b l * cos l) • g := by
  have hc := int_mul_trig hreg.integrable_kernel Real.continuous_cos Real.abs_cos_le_one
  have hs := int_mul_trig hreg.integrable_kernel Real.continuous_sin Real.abs_sin_le_one
  ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ; rw [delayAvgCLM_coe]
  rw [ContinuousMap.smul_apply, smul_eq_mul]; simp_rw [hsh t, mul_add,
    mul_left_comm (fertilityKernel m b _)]
  rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,
    int_kernel_sin_zero hreg hHopf]; ring
/-- Action of `G(1, ·)` on `cosMode` at a critical point with `ω₀ = 1`. -/
theorem delayAvgCLM_cosMode_at_one (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    delayAvgCLM m b hreg.integrable_kernel 1 cosMode =
      (∫ l in Ioi (0 : ℝ), fertilityKernel m b l * Real.cos l) • cosMode :=
  delay_avg_one_shift hreg hHopf cosMode sinMode fun _ _ ↦ by
    simp only [cosMode_coe, sinMode_coe, one_mul, Real.cos_sub]
/-- Action of `G(1, ·)` on `sinMode` at a critical point with `ω₀ = 1`. -/
theorem delayAvgCLM_sinMode_at_one (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    delayAvgCLM m b hreg.integrable_kernel 1 sinMode =
      (∫ l in Ioi (0 : ℝ), fertilityKernel m b l * Real.cos l) • sinMode :=
  delay_avg_one_shift hreg hHopf sinMode (-cosMode) fun _ _ ↦ by
    simp only [cosMode_coe, sinMode_coe, ContinuousMap.neg_apply, one_mul, Real.sin_sub]; ring
/-- Harmonic kernel inclusion `X₁ ⊆ ker ∂_x F(1, ν₀, w̄_{ν₀})` (`main.tex:699-702`). -/
theorem harmonicSubspace_le_ker_periodicLinearizedX (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) : harmonicSubspace ≤ LinearMap.ker
      (periodicLinearizedX m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)).toLinearMap := by
  rw [harmonicSubspace_def, Submodule.span_le]; rintro x (rfl | rfl) <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      periodicLinearizedX_apply, delayAvgCLM_cosMode_at_one hreg hHopf,
      delayAvgCLM_sinMode_at_one hreg hHopf, smul_smul, (charFun_eq_zero_cos_sin hreg hHopf).1,
      one_smul, sub_self]

/-! ### 2. `C¹` regularity and linearization of the Crandall-Rabinowitz map `h` -/
/-- Unified FTC integral representation of `desingularizedMap` across `s = 0` and `s ≠ 0`. -/
theorem desingularizedMap_apply_eq_integral (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hEq : IsEquilibriumBranch f I wBar) {p : ℝ × ((ℝ × ℝ) × harmonicComplement)}
    (hν : p.2.1.2 ∈ I) (θ : AddCircle (2 * Real.pi)) :
    desingularizedMap m b hreg.integrable_kernel f hf wBar p θ = (cosMode θ +
      (p.2.2 : PeriodicCont) θ) - (∫ τ in (0 : ℝ)..1, partialW f p.2.1.2 (wBar p.2.1.2 + τ * p.1 *
        delayAvgCLM m b hreg.integrable_kernel p.2.1.1 (cosMode + (p.2.2 : PeriodicCont)) θ)) *
        delayAvgCLM m b hreg.integrable_kernel p.2.1.1 (cosMode + (p.2.2 : PeriodicCont)) θ := by
  rcases p with ⟨s, ⟨⟨ω, ν⟩, z⟩⟩; let hχ := hreg.integrable_kernel
  let Y : ℝ := delayAvgCLM m b hχ ω (cosMode + (z : PC)) θ
  change desingularizedMap m b hχ f hf wBar (s, ((ω, ν), z)) θ =
    (cosMode θ + (z : PC) θ) - (∫ τ in (0 : ℝ)..1, partialW f ν (wBar ν + τ * s * Y)) * Y
  if hs : s = 0 then
    subst hs; rw [desingularizedMap_zero, periodicLinearizedX_apply]
    simp only [Y, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, mul_zero, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, one_mul]
  else
    rw [desingularizedMap_of_ne_zero m b hχ f hf wBar hs ω ν z, ContinuousMap.smul_apply,
      smul_eq_mul, periodicNonlinearMap_apply, (delayAvgCLM m b hχ ω).map_add,
      (delayAvgCLM m b hχ ω).map_smul, delayAvgCLM_constPeriodic hreg ω (wBar ν)]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, constPeriodic_apply, smul_eq_mul]
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ f (ν, wBar ν + r * (s * Y)))
        (partialW f ν (wBar ν + τ * s * Y) * (s * Y)) τ := fun τ _ ↦ by
      have hin : HasDerivAt (fun r : ℝ ↦ wBar ν + r * (s * Y)) (s * Y) τ := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id τ).mul_const (s * Y)).const_add (wBar ν)
      have hcomp := (hasDerivAt_f_snd hf ν (wBar ν + τ * (s * Y))).comp τ hin
      rwa [← mul_assoc τ s Y] at hcomp
    have hc : Continuous (fun τ : ℝ ↦ partialW f ν (wBar ν + τ * s * Y) * (s * Y)) :=
      ((contDiff_uncurry_partialW hf).continuous.comp (continuous_const.prodMk
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)))).mul
        continuous_const
    have hint : (∫ τ in (0 : ℝ)..1, partialW f ν (wBar ν + τ * s * Y)) * (s * Y) =
        f (ν, wBar ν + s * Y) - wBar ν := by
      rw [← intervalIntegral.integral_mul_const, show (∫ τ in (0 : ℝ)..1,
            partialW f ν (wBar ν + τ * s * Y) * (s * Y)) = f (ν, wBar ν + s * Y) - f (ν, wBar ν) by
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1),
        ← hEq.fixedPoint_eq ν hν]
    change s⁻¹ * (wBar ν + s * (cosMode θ + (z : PC) θ) - f (ν, wBar ν + s * Y)) = _
    rw [show wBar ν + s * (cosMode θ + (z : PC) θ) - f (ν, wBar ν + s * Y) = s * ((cosMode θ +
          (z : PC) θ) - (∫ τ in (0 : ℝ)..1, partialW f ν (wBar ν + τ * s * Y)) * Y) by
        linear_combination hint, inv_mul_cancel_left₀ hs]
/-- Root property `h(0, 1, ν₀, 0) = 0` (`main.tex:742`). -/
theorem desingularizedMap_root (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    desingularizedMap m b hreg.integrable_kernel f hf wBar (0, ((1, ν₀), 0)) = 0 := by
  rw [desingularizedMap_zero, Submodule.coe_zero, add_zero]
  exact harmonicSubspace_le_ker_periodicLinearizedX hreg hHopf
    (by rw [harmonicSubspace_def]; exact Submodule.subset_span (by simp))
private noncomputable def periodicProdCLM : PC × PC →L[ℝ] C(Circ, ℝ × ℝ) :=
  LinearMap.mkContinuous ⟨⟨fun p ↦ ⟨fun θ ↦ (p.1 θ, p.2 θ), p.1.continuous.prodMk p.2.continuous⟩,
    fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun p ↦ (one_mul ‖p‖).symm ▸
      (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun θ ↦ max_le_max
        (ContinuousMap.norm_coe_le_norm p.1 θ) (ContinuousMap.norm_coe_le_norm p.2 θ)
@[simp] private theorem periodicProdCLM_apply (p : PC × PC) (θ : Circ) :
    periodicProdCLM p θ = (p.1 θ, p.2 θ) := by simp [periodicProdCLM]
private theorem isOpen_desing_dom (hEq : IsEquilibriumBranch f I wBar) :
    IsOpen {p : ℝ × SubDom | p.2.1.1 ≠ 0 ∧ p.2.1.2 ∈ I} :=
  (isOpen_ne.preimage (continuous_fst.comp (continuous_fst.comp continuous_snd))).inter
    (hEq.isOpen_interval.preimage (continuous_snd.comp (continuous_fst.comp continuous_snd)))
/-- Joint `C¹` regularity of `desingularizedMap` on `{p | ω ≠ 0 ∧ ν ∈ I}` (`main.tex:742`). -/
theorem contDiffOn_desingularizedMap (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hEq : IsEquilibriumBranch f I wBar) : ContDiffOn ℝ 1
      (desingularizedMap m b hreg.integrable_kernel f hf wBar)
      {p : ℝ × ((ℝ × ℝ) × harmonicComplement) | p.2.1.1 ≠ 0 ∧ p.2.1.2 ∈ I} := by
  let Dom := ℝ × SubDom; let U : Set Dom := {p | p.2.1.1 ≠ 0 ∧ p.2.1.2 ∈ I}
  let hχ := hreg.integrable_kernel; let cCLM : ℝ →L[ℝ] PC := ContinuousLinearMap.const ℝ Circ
  have hc_c1 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := PC) (n := 1) cCLM
  have hν_c1 : ContDiff ℝ 1 (fun p : Dom ↦ p.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have hz_c1 : ContDiff ℝ 1 (fun p : Dom ↦ (p.2.2 : PC)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := HC) (F := PC) (n := 1) HC.subtypeL).comp
      (contDiff_snd.comp contDiff_snd)
  let Y : Dom → PC := fun p ↦ delayAvgMap m b hχ (p.2.1.1, cosMode + (p.2.2 : PC))
  have hY : ContDiffOn ℝ 1 Y U := ContDiffOn.comp (g := delayAvgMap m b hχ) (t := {q | q.1 ≠ 0})
    (fun _ hq ↦ (contDiffAt_delayAvgMap hreg hq).contDiffWithinAt)
    ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_const.add hz_c1)).contDiffOn fun _ hp ↦ hp.1
  have hwB : ContDiffOn ℝ 1 (fun p : Dom ↦ wBar p.2.1.2) U :=
    hEq.contDiffOn_wBar.comp hν_c1.contDiffOn fun _ hp ↦ hp.2
  let pWCM : C(ℝ × ℝ, ℝ) := ⟨fun q ↦ partialW f q.1 q.2, (contDiff_uncurry_partialW hf).continuous⟩
  let Φ (p : Dom) (τ : ℝ) : PC :=
    pWCM.comp (periodicProdCLM (cCLM p.2.1.2, cCLM (wBar p.2.1.2) + (τ * p.1) • Y p))
  have hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (U ×ˢ uIcc (0 : ℝ) 1) := by
    have hfst : MapsTo (Prod.fst : Dom × ℝ → Dom) (U ×ˢ uIcc (0 : ℝ) 1) U := fun _ hp ↦ hp.1
    have h1 := (hc_c1.comp (hν_c1.comp contDiff_fst)).contDiffOn (s := U ×ˢ uIcc (0 : ℝ) 1)
    have h2 := hc_c1.comp_contDiffOn (hwB.comp contDiff_fst.contDiffOn hfst)
    have h3 := (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).contDiffOn.smul
      (hY.comp contDiff_fst.contDiffOn hfst)
    exact (ContinuousMap.contDiff_postcomp 1 pWCM (contDiff_uncurry_partialW hf)).comp_contDiffOn
      ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := PC × PC) (F := C(Circ, ℝ × ℝ)) (n := 1)
        periodicProdCLM).comp_contDiffOn (h1.prodMk (h2.add h3)))
  refine (((contDiff_const (c := cosMode)).add hz_c1).contDiffOn.sub
    (((ContinuousLinearMap.mul ℝ PC).isBoundedBilinearMap.contDiff (n := 1)).comp_contDiffOn
      ((hΦ.parametric_intervalIntegral (μ := volume) (isOpen_desing_dom hEq)).prodMk hY))).congr
      fun p hp ↦ ?_
  have hYp : Y p = delayAvgCLM m b hχ p.2.1.1 (cosMode + (p.2.2 : PC)) :=
    delayAvgMap_def m b hχ (p.2.1.1, cosMode + (p.2.2 : PC))
  ext θ; rw [desingularizedMap_apply_eq_integral hreg hf hEq hp.2 θ, ← hYp]
  have heval := (ContinuousMap.evalCLM ℝ θ).intervalIntegral_comp_comm
    ((hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨hp, hτ⟩).intervalIntegrable (μ := volume) (a := 0) (b := 1))
  have hcomp_eq : (Function.uncurry Φ ∘ fun x : ℝ ↦ (p, id x)) = Φ p :=
    funext fun _ ↦ Function.uncurry_apply_pair ..
  have hΦ_θ (τ : ℝ) : (ContinuousMap.evalCLM ℝ θ) (Φ p τ) =
      partialW f p.2.1.2 (wBar p.2.1.2 + τ * p.1 * (Y p) θ) := by
    change (pWCM.comp (periodicProdCLM (cCLM _, cCLM _ + _ • Y p))) θ = _; simp [pWCM, cCLM]
  rw [hcomp_eq, ContinuousMap.evalCLM_apply] at heval; simp_rw [hΦ_θ] at heval; rw [heval]; simp
/-- Pointwise `C¹` regularity `ContDiffAt ℝ 1` of `desingularizedMap` when `ω ≠ 0` and `ν ∈ I`. -/
theorem contDiffAt_desingularizedMap (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hEq : IsEquilibriumBranch f I wBar) {p : ℝ × ((ℝ × ℝ) × harmonicComplement)}
    (hω : p.2.1.1 ≠ 0) (hν : p.2.1.2 ∈ I) :
    ContDiffAt ℝ 1 (desingularizedMap m b hreg.integrable_kernel f hf wBar) p :=
  (contDiffOn_desingularizedMap hreg hf hEq).contDiffAt
    ((isOpen_desing_dom hEq).mem_nhds ⟨hω, hν⟩)
/-- Bounded linear operator `D_{(ω, ν, z)} h(0, 1, ν₀, 0)` (`main.tex:755-761`, `+` repair). -/
noncomputable def desingularizedLinearizedCLM (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν₀ : ℝ) : ((ℝ × ℝ) × harmonicComplement) →L[ℝ] PeriodicCont :=
  (periodicLinearizedX m b hχ f 1 ν₀ (wBar ν₀)).comp (HC.subtypeL.comp pSnd) -
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp pFst).smulRight
      (deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀ • delayAvgCLM m b hχ 1 cosMode) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp pFst).smulRight
      (partialW f ν₀ (wBar ν₀) • stieltjesDelayCLM m b 1 cosMode)
@[simp] theorem desingularizedLinearizedCLM_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν₀ : ℝ) (dω dν : ℝ) (dz : harmonicComplement) :
    desingularizedLinearizedCLM m b hχ f wBar ν₀ ((dω, dν), dz) =
      periodicLinearizedX m b hχ f 1 ν₀ (wBar ν₀) (dz : PeriodicCont) -
        (dν * deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀) • delayAvgCLM m b hχ 1 cosMode +
        (dω * partialW f ν₀ (wBar ν₀)) • stieltjesDelayCLM m b 1 cosMode := by
  simp [desingularizedLinearizedCLM, smul_smul]
/-- Fréchet derivative of `(ω, ν, z) ↦ h(0, ω, ν, z)` at `(1, ν₀, 0)` (`main.tex:744-761`). -/
theorem hasFDerivAt_desingularizedMap_snd (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hEq : IsEquilibriumBranch f I wBar) (hν₀ : ν₀ ∈ I) :
    HasFDerivAt (fun q : (ℝ × ℝ) × harmonicComplement ↦
        desingularizedMap m b hreg.integrable_kernel f hf wBar (0, q))
      (desingularizedLinearizedCLM m b hreg.integrable_kernel f wBar ν₀) ((1, ν₀), 0) := by
  let q₀ : SubDom := ((1, ν₀), 0); let zP := HC.subtypeL.comp pSnd
  let ωP := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pFst
  let νP := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pFst
  have hω_fd := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := SubDom) (F := ℝ) (x := q₀) ωP
  have hν_fd := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := SubDom) (F := ℝ) (x := q₀) νP
  have hz_fd := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := SubDom) (F := PC) (x := q₀) zP
  have hφ : HasDerivAt (fun ν ↦ partialW f ν (wBar ν))
      (deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀) (νP q₀) := hasDerivAt_partialW_wBar hf hEq hν₀
  have hp₀_ne : (ωP q₀, cosMode + zP q₀).1 ≠ 0 := one_ne_zero
  have hin := HasFDerivAt.prodMk (𝕜 := ℝ) (E := SubDom) hω_fd (hz_fd.const_add cosMode)
  refine (((hz_fd.const_add cosMode).sub
    ((hφ.hasFDerivAt.comp q₀ hν_fd).smul ((hasFDerivAt_delayAvgMap hreg hp₀_ne).comp q₀ hin)))
    |>.congr_of_eventuallyEq (evAll fun ⟨⟨ω, ν⟩, z⟩ ↦ by
      simp [desingularizedMap_zero, periodicLinearizedX_apply, delayAvgMap_def, ωP, νP, zP]))
    |>.congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dω, dν⟩, dz⟩ ↦ ContinuousMap.ext fun θ ↦ ?_)
  dsimp only [q₀, ωP, νP, zP]; simp [delayAvgMap_def]; ring

/-! ### 3. Lemma 4.4: Invertibility of `D_{(ω, ν, z)} h(0, 1, ν₀, 0)` -/
private theorem fc_ofReal_sign (g : PC) (n : ℤ) (c : ℂ)
    (hch : ∀ t : ℝ, @fourier (2 * Real.pi) (-n) (t : Circ) = cos t + c * sin t) :
    fourierCoeff (fun θ : Circ ↦ (g θ : ℂ)) n =
      (1 / (2 * Real.pi)) • ((cosFourierCLM g : ℂ) + (sinFourierCLM g : ℂ) * c) := by
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      IntervalIntegrable (fun t : ℝ ↦ ((g (t : Circ) * u t : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp ((g.continuous.comp continuous_quotient_mk').mul
      hu)).intervalIntegrable 0 _
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  simp_rw [show ∀ t : ℝ, @fourier (2 * Real.pi) (-n) (t : Circ) • (g (t : Circ) : ℂ) =
      ((g (t : Circ) * cos t : ℝ) : ℂ) + ((g (t : Circ) * sin t : ℝ) : ℂ) * c
    from fun t ↦ by rw [smul_eq_mul, hch t]; push_cast; ring]
  rw [intervalIntegral.integral_add (hi cos Real.continuous_cos)
      ((hi sin Real.continuous_sin).mul_const c), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ← cosFourierCLM_apply,
    ← sinFourierCLM_apply]
private theorem mem_hc_iff_fc {g : PC} : g ∈ HC ↔ fourierCoeff (fun θ : Circ ↦ (g θ : ℂ)) 1 = 0 ∧
    fourierCoeff (fun θ : Circ ↦ (g θ : ℂ)) (-1) = 0 := by
  have hang (t : ℝ) : 2 * Real.pi * t / (2 * Real.pi) = t := mul_div_cancel_left₀ t (by positivity)
  rw [mem_harmonicComplement_iff, fc_ofReal_sign g 1 (-Complex.I) (fun t ↦ by
      rw [TauCeti.fourier_neg_one_coe_apply, hang t]; ring),
    fc_ofReal_sign g (-1) Complex.I (fun t ↦ by
      rw [neg_neg, TauCeti.fourier_one_coe_apply, hang t]; ring)]
  refine ⟨fun ⟨hc, hs⟩ ↦ by simp [hc, hs], fun ⟨h1, _⟩ ↦ ?_⟩
  have hz := (smul_eq_zero.mp h1).resolve_left (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0)
  have hre := congrArg Complex.re hz; have him := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im] at hre him; exact ⟨by linarith, by linarith⟩
private theorem fc_delay_avg (hχ : IntegrableOn (fertilityKernel m b) Ioi0 volume)
    (ω : ℝ) (g : PC) (n : ℤ) : fourierCoeff (fun θ : Circ ↦ (delayAvgCLM m b hχ ω g θ : ℂ)) n =
      (∫ l in Ioi0, (fertilityKernel m b l : ℂ) * @fourier (2 * Real.pi) (-n) ((ω * l : ℝ) : Circ))
        * fourierCoeff (fun θ : Circ ↦ (g θ : ℂ)) n := by
  let haar := AddCircle.haarAddCircle (T := 2 * Real.pi); let S (l : ℝ) : Circ := ((ω * l : ℝ) : _)
  let F (θ : Circ) (l : ℝ) : ℂ :=
    @fourier (2 * Real.pi) (-n) θ * ((fertilityKernel m b l : ℂ) * (g (θ - S l) : ℂ))
  have hinner (θ : Circ) : @fourier (2 * Real.pi) (-n) θ • (delayAvgCLM m b hχ ω g θ : ℂ) =
      ∫ l in Ioi0, F θ l := by
    have hint_l : IntegrableOn (fun l ↦ fertilityKernel m b l * g (θ - S l)) Ioi0 volume :=
      (hχ.norm.mul_const ‖g‖).mono' (hχ.aestronglyMeasurable.mul ((g.continuous.comp
        (continuous_const.sub (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
          |>.aestronglyMeasurable)) (evAll fun _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g _) (abs_nonneg _))
    rw [smul_eq_mul, delayAvgCLM_apply, show ((∫ l in Ioi0,
        fertilityKernel m b l * g (θ - S l) : ℝ) : ℂ) = ∫ l in Ioi0,
      ((fertilityKernel m b l * g (θ - S l) : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hint_l).symm, ← integral_const_mul]
    exact integral_congr_ae (evAll fun _ ↦ by simp [F, mul_assoc])
  rw [fourierCoeff]; change (∫ θ, @fourier (2 * Real.pi) (-n) θ •
    (delayAvgCLM m b hχ ω g θ : ℂ) ∂haar) = _; simp_rw [hinner]
  have hprod : Integrable (Function.uncurry F) (haar.prod (volume.restrict Ioi0)) := by
    refine ((integrable_const ‖g‖).mul_prod hχ.norm).mono'
      ((((@fourier (2 * Real.pi) (-n)).continuous.comp continuous_fst).aestronglyMeasurable).mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hχ.aestronglyMeasurable.comp_snd).mul
          ((Complex.continuous_ofReal.comp (g.continuous.comp (continuous_fst.sub
            (continuous_quotient_mk'.comp (continuous_const.mul continuous_snd)))))
            |>.aestronglyMeasurable))) (evAll fun _ ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [fourier_apply, Circle.norm_coe, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g _) (abs_nonneg _)
  rw [MeasureTheory.integral_integral_swap hprod]
  simp_rw [show ∀ l : ℝ, (∫ θ, F θ l ∂haar) = ((fertilityKernel m b l : ℂ) *
      @fourier (2 * Real.pi) (-n) (S l)) * fourierCoeff (fun θ : Circ ↦ (g θ : ℂ)) n from fun l ↦ by
    rw [← integral_add_right_eq_self _ (S l), integral_congr_ae (evAll fun θ ↦ by
      change @fourier (2 * Real.pi) (-n) (θ + S l) *
          ((fertilityKernel m b l : ℂ) * (g ((θ + S l) - S l) : ℂ)) =
        ((fertilityKernel m b l : ℂ) * @fourier (2 * Real.pi) (-n) (S l)) *
          (@fourier (2 * Real.pi) (-n) θ • (g θ : ℂ))
      rw [add_sub_cancel_right, ← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
        TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply, smul_eq_mul]; ring),
      integral_const_mul]; rfl]; exact integral_mul_const _ _
/-- Step 1 of Lemma 4.4 (`main.tex:778-786`): `G(ω, ·)` preserves `harmonicComplement`. -/
theorem delayAvgCLM_mem_harmonicComplement (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (ω : ℝ) {z : PeriodicCont} (hz : z ∈ harmonicComplement) :
    delayAvgCLM m b hχ ω z ∈ harmonicComplement := by
  rw [mem_hc_iff_fc] at hz ⊢; rw [fc_delay_avg, fc_delay_avg, hz.1, hz.2, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩
/-- Restricted delay operator `K : X₂ →L[ℝ] X₂`, `K φ = ∂_w f(ν, w) G(ω, φ)` (`main.tex:776`). -/
noncomputable def compactDelayOnComplement (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (f : ℝ × ℝ → ℝ) (ω ν w : ℝ) :
    harmonicComplement →L[ℝ] harmonicComplement :=
  ((partialW f ν w • delayAvgCLM m b hχ ω).comp HC.subtypeL).codRestrict HC fun z ↦
    HC.smul_mem (partialW f ν w) (delayAvgCLM_mem_harmonicComplement hχ ω z.2)
@[simp] theorem coe_compactDelayOnComplement_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (ω ν w : ℝ) (z : harmonicComplement) :
    (compactDelayOnComplement m b hχ f ω ν w z : PeriodicCont) =
      partialW f ν w • delayAvgCLM m b hχ ω (z : PeriodicCont) := by rfl
private theorem star_charFun_imag (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν ω : ℝ) :
    star (charFun m b f wBar ν ((ω : ℂ) * Complex.I)) =
      charFun m b f wBar ν (-(ω : ℂ) * Complex.I) := by
  have hc := Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ := volume.restrict Ioi0)
    fun l : ℝ ↦ (b l : ℂ) * Complex.exp (-(((m : ℂ) + (ω : ℂ) * Complex.I) * (l : ℂ)))
  rw [charFun_def, charFun_def, star_sub, star_one, star_mul, mul_comm _ (star _),
    Complex.star_def, Complex.conj_ofReal]
  change 1 - (partialW f ν (wBar ν) : ℂ) * Complex.conjLIE.toLinearIsometry (∫ l in Ioi0,
    (b l : ℂ) * Complex.exp (-(((m : ℂ) + (ω : ℂ) * Complex.I) * (l : ℂ)))) = _
  rw [← hc]; congr 2; refine integral_congr_ae (evAll fun _ ↦ ?_)
  change (starRingEnd ℂ) _ = _; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp [Complex.conj_ofReal, Complex.conj_I]
/-- Step 2 of Lemma 4.4 (`main.tex:788-810`): `I - K` is injective on `X₂`. -/
theorem injective_id_sub_compactDelayOnComplement (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    Function.Injective (ContinuousLinearMap.id ℝ harmonicComplement -
      compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)) := by
  let hχ := hreg.integrable_kernel; let cw : ℂ := partialW f ν₀ (wBar ν₀)
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  have hsub : (z : PC) = partialW f ν₀ (wBar ν₀) • delayAvgCLM m b hχ 1 z.1 := by
    simpa [sub_eq_zero] using congrArg Subtype.val (LinearMap.mem_ker.mp hz)
  let gC : C(Circ, ℂ) := ⟨fun θ ↦ ((z : PC) θ : ℂ), Complex.continuous_ofReal.comp z.1.continuous⟩
  let dC : C(Circ, ℂ) := ⟨fun θ ↦ (delayAvgCLM m b hχ 1 z.1 θ : ℂ),
    Complex.continuous_ofReal.comp (delayAvgCLM m b hχ 1 z.1).continuous⟩
  have hfc (n : ℤ) : fourierCoeff (⇑gC) n = 0 := by
    if hn1 : n = 1 then exact hn1 ▸ (mem_hc_iff_fc.mp z.2).1 else
    if hnm1 : n = -1 then exact hnm1 ▸ (mem_hc_iff_fc.mp z.2).2 else
    have hfc_eq : fourierCoeff (⇑gC) n = cw * fourierCoeff (⇑dC) n := by
      rw [show (⇑gC : Circ → ℂ) = fun θ ↦ cw • dC θ by
        ext θ; simp [gC, dC, cw, DFunLike.congr_fun hsub θ]]
      simpa using (ContinuousLinearMap.lsmul ℂ ℂ cw).fourierCoeff_comp
        (dC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) n
    have hd_eq : fourierCoeff (⇑dC) n = (∫ l in Ioi0, (b l : ℂ) *
        Complex.exp (-(((m : ℂ) + (n : ℂ) * Complex.I) * (l : ℂ)))) * fourierCoeff (⇑gC) n := by
      change fourierCoeff (fun θ ↦ (delayAvgCLM m b hχ 1 z.1 θ : ℂ)) n = _
      rw [fc_delay_avg hχ 1 z.1 n]; congr 1; refine integral_congr_ae (evAll fun l ↦ ?_)
      dsimp only; rw [one_mul, fourier_coe_apply, fertilityKernel_apply]
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
      rw [show 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑l / ↑(2 * Real.pi) =
          -(n : ℂ) * Complex.I * (l : ℂ) by push_cast; field_simp [h2pi],
        Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have heq_n : charFun m b f wBar ν₀ ((n : ℂ) * Complex.I) * fourierCoeff (⇑gC) n = 0 := by
      rw [hd_eq] at hfc_eq; rw [charFun_def, sub_mul, one_mul, mul_assoc, ← hfc_eq, sub_self]
    refine (mul_eq_zero.mp heq_n).resolve_left ?_; by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0; simpa using hHopf.nonresonance n fun h ↦ hn1 (by exact_mod_cast h)
    · let k := (-n).toNat; rw [show (n : ℂ) = -((k : ℝ) : ℂ) by exact_mod_cast (by omega : n = -k),
        ← star_charFun_imag]
      exact star_ne_zero.mpr (by simpa using hHopf.nonresonance k fun h ↦ hnm1 (by omega))
  have hgC0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero gC hfc
  ext θ; simpa [gC] using DFunLike.congr_fun hgC0 θ
/-- Triviality of the kernel `N(I - K) = {0}` on `X₂` (`main.tex:809`). -/
theorem ker_id_sub_compactDelayOnComplement (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    LinearMap.ker (ContinuousLinearMap.id ℝ harmonicComplement -
      compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_id_sub_compactDelayOnComplement hreg hHopf)
private theorem exists_delta_l1 {χ₀ : ℝ → ℝ} (hχ₀ : Integrable χ₀ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, |h| < δ → (∫ u : ℝ, |χ₀ (u + h) - χ₀ u|) ≤ ε := by
  obtain ⟨φ, hφ_cs, hφ_sub, hφ_cont, hφ_int⟩ :=
    hχ₀.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 3)
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hvan (x : ℝ) (hx : max R 0 < |x|) : φ x = 0 := Function.notMem_support.mp fun hs ↦
    hx.not_ge ((by simpa [Real.dist_eq] using hR (subset_tsupport φ hs) : |x| ≤ R).trans
      (le_max_left R 0))
  let M : ℝ := max R 0 + 1; have hM_pos : 0 < 2 * M + 1 := by positivity
  let c : ℝ := (ε / 3) / (2 * M + 1); obtain ⟨δ₀, hδ₀, hφ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hφ_cs.uniformContinuous_of_continuous hφ_cont) c (div_pos (by positivity) hM_pos)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun h hh ↦ ?_⟩
  have h1 : (∫ u : ℝ, |χ₀ (u + h) - φ (u + h)|) ≤ ε / 3 := by
    rw [integral_add_right_eq_self (fun v ↦ |χ₀ v - φ v|) h]; simpa [Real.norm_eq_abs] using hφ_sub
  have h3 : (∫ u, |φ u - χ₀ u|) ≤ ε / 3 := by simpa [Real.norm_eq_abs, abs_sub_comm] using hφ_sub
  have hi1 : Integrable (fun u ↦ |χ₀ (u + h) - φ (u + h)|) volume :=
    ((hχ₀.sub hφ_int).comp_add_right h).abs
  have hi2 : Integrable (fun u ↦ |φ (u + h) - φ u|) volume :=
    ((hφ_int.comp_add_right h).sub hφ_int).abs
  have hi3 : Integrable (fun u ↦ |φ u - χ₀ u|) volume := (hφ_int.sub hχ₀).abs
  have hind : Integrable (Set.indicator (Icc (-M) M) fun _ : ℝ ↦ c) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have h2 : (∫ u : ℝ, |φ (u + h) - φ u|) ≤ ε / 3 := by
    refine (integral_mono hi2 hind fun u ↦ ?_).trans ?_
    · if hu : u ∈ Icc (-M) M then rw [indicator_of_mem hu]; exact
          (hφ_uc (by simpa [Real.dist_eq] using hh.trans_le (min_le_left _ _))).le
      else
        have huM : M < |u| := not_le.mp fun hle ↦ hu (abs_le.mp hle)
        have htri : |u| ≤ |u + h| + |h| := by simpa using abs_add_le (u + h) (-h)
        simp [indicator_of_notMem hu, hvan u (by linarith),
          hvan (u + h) (by linarith [hh.trans_le (min_le_right _ _)])]
    · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith [le_max_right R 0] : -M ≤ M),
        show (M - -M) * c = 2 * M * c by ring, show c = (ε / 3) / (2 * M + 1) from rfl,
        mul_div_assoc', div_le_iff₀ hM_pos]; linarith
  refine (integral_mono ((hχ₀.comp_add_right _).sub hχ₀).abs ((hi1.add hi2).add hi3) ?_).trans ?_
  · intro u; dsimp only [Pi.sub_apply, Pi.add_apply]; rw [show χ₀ (u + h) - χ₀ u =
      ((χ₀ (u + h) - φ (u + h)) + (φ (u + h) - φ u)) + (φ u - χ₀ u) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  · rw [Pi.add_def, integral_add (hi1.add hi2) hi3, Pi.add_def, integral_add hi1 hi2]; linarith
/-- Step 3a of Lemma 4.4 (`main.tex:812`): `G(1, ·)` is compact on `C_{2π}(ℝ)`. -/
theorem isCompactOperator_delayAvgCLM (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) :
    IsCompactOperator (delayAvgCLM m b hχ 1) := by
  rw [← ContinuousLinearMap.coe_coe,
    isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one, Set.image_eq_range]
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous (fun θ₀ ↦ ?_) fun θ ↦ ?_
  · obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀; rw [Metric.equicontinuousAt_iff_right]
    intro ε hε; let χ₀ : ℝ → ℝ := Set.indicator Ioi0 (fertilityKernel m b)
    have hχ₀ : Integrable χ₀ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hχ
    obtain ⟨δ, hδ, htrans⟩ := exists_delta_l1 hχ₀ (half_pos hε)
    filter_upwards [(QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨t₀, Metric.mem_ball_self hδ, rfl⟩] with θ ⟨t, ht, hθ⟩ ⟨x, hx⟩
    subst hθ; rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hconv (s : ℝ) : delayAvgCLM m b hχ 1 x (s : Circ) = ∫ u, χ₀ (s - u) * x (u : Circ) := by
      rw [delayAvgCLM_coe, show (∫ l in Ioi0, fertilityKernel m b l * x ((s - 1 * l : ℝ) : Circ)) =
          ∫ l : ℝ, χ₀ l * x ((s - l : ℝ) : Circ) by
        rw [← integral_indicator measurableSet_Ioi]; exact integral_congr_ae
          (evAll fun l ↦ by by_cases hl : l ∈ Ioi0 <;> simp [χ₀, hl]),
        ← integral_sub_left_eq_self _ volume s]
      exact integral_congr_ae (evAll fun _ ↦ by dsimp only; rw [sub_sub_cancel])
    have hint (s : ℝ) : Integrable (fun u : ℝ ↦ χ₀ (s - u) * x (u : Circ)) volume :=
      ((hχ₀.comp_sub_left s).norm.mul_const ‖x‖).mono' ((hχ₀.comp_sub_left s).aestronglyMeasurable
        |>.mul (x.continuous.comp continuous_quotient_mk').aestronglyMeasurable) (evAll fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (abs_nonneg _))
    dsimp only [ContinuousLinearMap.coe_coe]
    rw [dist_comm, Real.dist_eq, hconv t, hconv t₀, ← integral_sub (hint t) (hint t₀)]
    have hdiff : Integrable (fun u : ℝ ↦ |χ₀ (t - u) - χ₀ (t₀ - u)|) volume :=
      ((hχ₀.comp_sub_left t).sub (hχ₀.comp_sub_left t₀)).abs
    refine (by simpa [sub_mul] using abs_integral_le_integral_abs : _ ≤
      ∫ u : ℝ, |(χ₀ (t - u) - χ₀ (t₀ - u)) * x (u : Circ)|).trans_lt
      ((integral_mono (((hint t).sub (hint t₀)).congr (evAll fun _ ↦ (sub_mul _ _ _).symm)).abs
        hdiff fun _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
            ((ContinuousMap.norm_coe_le_norm x _).trans hx)).trans_lt ?_)
    rw [show (∫ u : ℝ, |χ₀ (t - u) - χ₀ (t₀ - u)|) = ∫ v : ℝ, |χ₀ (v + (t - t₀)) - χ₀ v| by
      rw [← integral_sub_left_eq_self (fun v ↦ |χ₀ (v + (t - t₀)) - χ₀ v|) volume t₀]
      exact integral_congr_ae (evAll fun _ ↦ by ring_nf)]
    exact (htrans (t - t₀) ht).trans_lt (half_lt_self hε)
  · refine ⟨Metric.closedBall 0 ‖delayAvgCLM m b hχ 1‖, isCompact_closedBall 0 _, fun ⟨x, hx⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (ContinuousMap.norm_coe_le_norm _ θ).trans ((ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hx))
/-- Compactness of `K : X₂ →L[ℝ] X₂` at `ω = 1` (`main.tex:812`). -/
theorem isCompactOperator_compactDelayOnComplement
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (f : ℝ × ℝ → ℝ) (ν w : ℝ) :
    IsCompactOperator (compactDelayOnComplement m b hχ f 1 ν w) :=
  (((isCompactOperator_delayAvgCLM hχ).smul (partialW f ν w)).comp_clm
    HC.subtypeL).codRestrict _ isClosed_harmonicComplement
/-- Step 3b of Lemma 4.4 (`main.tex:812-814`): `I - K ∈ 𝓛(X₂)` is invertible. -/
theorem isInvertible_id_sub_compactDelayOnComplement (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    (ContinuousLinearMap.id ℝ harmonicComplement -
      compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)).IsInvertible := by
  have : CompleteSpace HC := isClosed_harmonicComplement.completeSpace_coe
  let K := compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)
  have hK : IsCompactOperator (-K) := (isCompactOperator_compactDelayOnComplement _ f ν₀ _).neg
  have hid := ContinuousLinearMap.IsFredholm.id (𝕜 := ℝ) (E := HC)
  change (ContinuousLinearMap.id ℝ HC + (-K)).IsInvertible
  exact (ContinuousLinearMap.IsFredholm.add_of_isCompactOperator (𝕜 := ℝ) (E := HC) (F := HC)
    hid hK).isInvertible_of_injective_of_index_eq_zero
    (injective_id_sub_compactDelayOnComplement hreg hHopf)
    ((ContinuousLinearMap.index_add_of_isCompactOperator (𝕜 := ℝ) (E := HC) (F := HC) hid hK).trans
      (ContinuousLinearMap.index_id (𝕜 := ℝ) (E := HC)))
/-- Continuous linear equivalence `(I - K) : X₂ ≃L[ℝ] X₂` (`main.tex:812-814, 836`). -/
noncomputable def complementLinearizedCLE (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    harmonicComplement ≃L[ℝ] harmonicComplement :=
  let T := ContinuousLinearMap.id ℝ HC -
    compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)
  let hinv := isInvertible_id_sub_compactDelayOnComplement hreg hHopf
  ContinuousLinearEquiv.equivOfInverse T T.inverse hinv.inverse_apply_self hinv.self_apply_inverse
@[simp] theorem toContinuousLinearMap_complementLinearizedCLE (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    (complementLinearizedCLE hreg hHopf : harmonicComplement →L[ℝ] harmonicComplement) =
      ContinuousLinearMap.id ℝ harmonicComplement -
        compactDelayOnComplement m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀) := by rfl
@[simp] theorem coe_complementLinearizedCLE_apply (hreg : IsFertilityRegular m b)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) (z : harmonicComplement) :
    ((complementLinearizedCLE hreg hHopf z : harmonicComplement) : PeriodicCont) =
      periodicLinearizedX m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀) (z : PeriodicCont) := by
  change (((_ - compactDelayOnComplement m b _ f 1 ν₀ _) z : HC) : PC) = _
  simp [periodicLinearizedX_apply]
private theorem int_age_kernel (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure) :
    IntegrableOn (ageWeightedKernel m b) Ioi0 volume :=
  (integrableOn_pow_mul_fertilityKernel hm hb 1).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
private theorem stieltjes_cos_sub (μ : SignedMeasure ℝ) [IsFiniteMeasure μ.variation] (t : ℝ) :
    (∫ᵛ l, (cos t • cos l + sin t • sin l) ∂•μ) =
      cos t * (∫ᵛ l, cos l ∂•μ) + sin t * (∫ᵛ l, sin l ∂•μ) := by
  have hc : μ.Integrable cos := Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
    (evAll fun l ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one l))
  have hs : μ.Integrable sin := Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
    (evAll fun l ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one l))
  rw [VectorMeasure.integral_fun_add (hc.fun_smul _) (hs.fun_smul _),
    VectorMeasure.integral_fun_smul μ (ContinuousLinearMap.lsmul ℝ ℝ) (cos t) cos,
    VectorMeasure.integral_fun_smul μ (ContinuousLinearMap.lsmul ℝ ℝ) (sin t) sin]; rfl
/-- Trigonometric Stieltjes action `L₁(cos) = (∫ τ sin) cos - (∫ τ cos) sin` (`844-868`). -/
theorem stieltjesDelayCLM_cosMode_at_one (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hreg : IsFertilityRegular m b) : stieltjesDelayCLM m b 1 cosMode =
      (∫ l in Ioi (0 : ℝ), ageWeightedKernel m b l * Real.sin l) • cosMode -
        (∫ l in Ioi (0 : ℝ), ageWeightedKernel m b l * Real.cos l) • sinMode := by
  have := isFiniteMeasure_variation_halfLineStieltjesMeasure (ageWeightedKernel m b)
  have hτ := int_age_kernel hm hb; ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [stieltjesDelayCLM_coe, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, cosMode_coe, sinMode_coe, smul_eq_mul, smul_eq_mul,
    show (fun l : ℝ ↦ cosMode ((t - 1 * l : ℝ) : Circ)) = fun l ↦ cos t • cos l + sin t • sin l
      from funext fun l ↦ by rw [cosMode_coe, one_mul, Real.cos_sub]; rfl,
    stieltjes_cos_sub _ t, integral_cos_stieltjesMeasure_ageWeightedKernel hreg hτ,
    integral_sin_stieltjesMeasure_ageWeightedKernel hreg hτ]; ring
/-- Parameter derivative `∂_ν Δ(ν₀, i)` at `ω₀ = 1` (`main.tex:908-911`). -/
theorem deriv_charFun_nu_at_one (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b)
    (hEq : IsEquilibriumBranch f I wBar) (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    deriv (fun ν : ℝ ↦ charFun m b f wBar ν (((1 : ℝ) : ℂ) * Complex.I)) ν₀ =
      (-(deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀ *
        ∫ l in Ioi (0 : ℝ), fertilityKernel m b l * Real.cos l) : ℂ) := by
  let d : ℝ := deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀
  let J : ℂ := ∫ l in Ioi0, (b l : ℂ) * Complex.exp (-(((m : ℂ) + Complex.I) * (l : ℂ)))
  have hc : HasDerivAt (fun ν : ℝ ↦ charFun m b f wBar ν (((1 : ℝ) : ℂ) * Complex.I))
      (-((d : ℂ) * J)) ν₀ := ((hasDerivAt_const ν₀ (1 : ℂ)).sub
      ((hasDerivAt_partialW_wBar hf hEq hHopf.mem_interval).ofReal_comp.mul_const J))
      |>.congr_of_eventuallyEq (evAll fun _ ↦ by simp [charFun_def, J]) |>.congr_deriv (zero_sub _)
  rw [hc.deriv, show J = _ from int_mul_exp_neg_I hreg.integrable_kernel
    (fertilityKernel_apply m b), int_kernel_sin_zero hreg hHopf]; simp [d]
/-- Spectral derivative `∂_λ Δ(ν₀, i)` at `ω₀ = 1` (`main.tex:908-911`). -/
theorem deriv_charFun_z_at_one (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hreg : IsFertilityRegular m b) : deriv (charFun m b f wBar ν₀) (((1 : ℝ) : ℂ) * Complex.I) =
      ((partialW f ν₀ (wBar ν₀) * ∫ l in Ioi 0, ageWeightedKernel m b l * Real.cos l : ℝ) : ℂ) -
        ((partialW f ν₀ (wBar ν₀) *
          ∫ l in Ioi 0, ageWeightedKernel m b l * Real.sin l : ℝ) : ℂ) * Complex.I := by
  let μ := volume.restrict Ioi0; let cw : ℂ := partialW f ν₀ (wBar ν₀)
  let F : ℂ → ℝ → ℂ := fun z l ↦ (b l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun z l ↦ -(l : ℂ) * F z l
  have hs : {z : ℂ | -(m / 2) < z.re} ∈ 𝓝 Complex.I :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [half_pos hm])
  have hF_m (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hb.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable
  have hbnd : Integrable (fun l : ℝ ↦ |l * fertilityKernel (m / 2) b l|) μ :=
    (integrableOn_pow_mul_fertilityKernel (half_pos hm) hb 1).norm.congr (evAll fun _ ↦ by simp)
  have hparam : HasDerivAt (fun z : ℂ ↦ ∫ l, F z l ∂μ) (∫ l, F' Complex.I l ∂μ) Complex.I := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (evAll hF_m)
      (hreg.integrable_kernel.norm.mono' (hF_m Complex.I) ?_)
      ((Complex.continuous_ofReal.aestronglyMeasurable.neg).mul (hF_m Complex.I)) ?_ hbnd ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l _
      simp [F, Complex.norm_exp, add_mul, abs_of_pos (Real.exp_pos _)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl z hz
      have hl0 : 0 < l := hl; have hz' : -(m / 2) < z.re := hz
      simp only [F', F, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        fertilityKernel_apply, abs_mul, abs_of_pos hl0, abs_of_pos (Real.exp_pos _)]
      rw [show (-(((m : ℂ) + z) * (l : ℂ))).re = -(m + z.re) * l by simp [add_mul]]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)) hl0.le
    · exact evAll fun l z _ ↦ by simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using
        ((Complex.hasDerivAt_exp _).comp z
          ((((hasDerivAt_id z).const_add (m : ℂ)).mul_const (l : ℂ)).neg)).const_mul (b l : ℂ)
  have hp : HasDerivAt (fun z : ℂ ↦ cw * ∫ l, F z l ∂μ) (cw * ∫ l, F' Complex.I l ∂μ)
      (((1 : ℝ) : ℂ) * Complex.I) := by simpa using hparam.const_mul cw
  have hchar : HasDerivAt (charFun m b f wBar ν₀) (-(cw * ∫ l, F' Complex.I l ∂μ))
      (((1 : ℝ) : ℂ) * Complex.I) := ((hasDerivAt_const _ (1 : ℂ)).sub hp).congr_of_eventuallyEq
      (evAll fun _ ↦ by simp [charFun_def, F, μ, cw]) |>.congr_deriv (zero_sub _)
  rw [hchar.deriv, show (∫ l, F' Complex.I l ∂μ) =
      -(∫ l in Ioi0, ((l * b l : ℝ) : ℂ) * Complex.exp (-(((m : ℂ) + Complex.I) * (l : ℂ)))) by
        simp_rw [show ∀ l, F' Complex.I l =
            -(((l * b l : ℝ) : ℂ) * Complex.exp (-(((m : ℂ) + Complex.I) * (l : ℂ)))) from
          fun l ↦ by simp only [F', F]; push_cast; ring]; exact integral_neg _,
    int_mul_exp_neg_I (int_age_kernel hm hb)
      fun l ↦ by rw [ageWeightedKernel_apply]; ring]; simp only [cw]; push_cast; ring
private theorem transv_diag_ne_zero (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    -(deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀ * ∫ l in Ioi0, fertilityKernel m b l * cos l) ≠ 0 ∧
      -(partialW f ν₀ (wBar ν₀) * ∫ l in Ioi0, ageWeightedKernel m b l * cos l) ≠ 0 := by
  let a₁ := deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀ * ∫ l in Ioi0, fertilityKernel m b l * cos l
  let a₂ : ℝ := partialW f ν₀ (wBar ν₀) * ∫ l in Ioi0, ageWeightedKernel m b l * cos l
  have htr := hHopf.transversality
  rw [deriv_charFun_nu_at_one hf hreg hEq hHopf, deriv_charFun_z_at_one hm hb hreg] at htr
  have htr' : -(a₁ * a₂) ≠ 0 := by
    rw [← show ((-(a₁ : ℂ)) * star (((a₂ : ℂ) - ((partialW f ν₀ (wBar ν₀) *
      ∫ l in Ioi0, ageWeightedKernel m b l * sin l : ℝ) : ℂ) * Complex.I))).re = -(a₁ * a₂) by
        simp [RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re]]
    simpa [a₁, a₂] using htr
  exact ⟨fun h1 ↦ htr' (by linear_combination a₂ * h1),
    fun h2 ↦ htr' (by linear_combination a₁ * h2)⟩
/-- Lemma 4.4 (`main.tex:764-935`): CLE lifting `D_{(ω, ν, z)} h(0, 1, ν₀, 0)`. -/
noncomputable def desingularizedLinearizedCLE (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    ((ℝ × ℝ) × harmonicComplement) ≃L[ℝ] PeriodicCont := by
  let L := desingularizedLinearizedCLM m b hreg.integrable_kernel f wBar ν₀
  let E₂ := complementLinearizedCLE hreg hHopf; let c₁ : PC →L[ℝ] ℝ := Real.pi⁻¹ • cosFourierCLM
  let d₁ := -(deriv (fun ν ↦ partialW f ν (wBar ν)) ν₀ * ∫ l in Ioi0, fertilityKernel m b l * cos l)
  let b₁₂ := partialW f ν₀ (wBar ν₀) * ∫ l in Ioi0, ageWeightedKernel m b l * sin l
  let d₂ := -(partialW f ν₀ (wBar ν₀) * ∫ l in Ioi0, ageWeightedKernel m b l * cos l)
  have hd : d₁ ≠ 0 ∧ d₂ ≠ 0 := transv_diag_ne_zero hm hb hf hreg hEq hHopf
  let c₂ : PC →L[ℝ] ℝ := Real.pi⁻¹ • sinFourierCLM; let ωInv : PC →L[ℝ] ℝ := d₂⁻¹ • c₂
  let νInv : PC →L[ℝ] ℝ := d₁⁻¹ • (c₁ - b₁₂ • ωInv)
  let p₂ : PC →L[ℝ] HC := complementProjCLM.codRestrict HC complementProjCLM_mem
  let zInv : PC →L[ℝ] HC := E₂.symm.toContinuousLinearMap.comp p₂
  have hL (dω dν : ℝ) (dz : HC) : L ((dω, dν), dz) =
      (d₁ * dν + b₁₂ * dω) • cosMode + (d₂ * dω) • sinMode + ((E₂ dz : HC) : PC) := by
    simp only [L, E₂, desingularizedLinearizedCLM_apply, delayAvgCLM_cosMode_at_one hreg hHopf,
      stieltjesDelayCLM_cosMode_at_one hm hb hreg, coe_complementLinearizedCLE_apply]
    ext θ; simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, d₁, b₁₂, d₂]; ring
  refine ContinuousLinearEquiv.equivOfInverse L ((ωInv.prod νInv).prod zInv) ?_ ?_
  · rintro ⟨⟨dω, dν⟩, dz⟩; let u := L ((dω, dν), dz)
    have hw := mem_harmonicComplement_iff.mp (E₂ dz).2
    have hc₁ : c₁ u = d₁ * dν + b₁₂ * dω := by
      simp only [u, hL, c₁, smul_apply, map_add, map_smul, cosFourierCLM_cosMode, hw.1,
        cosFourierCLM_sinMode, smul_eq_mul, mul_zero, add_zero]; field_simp [Real.pi_ne_zero]
    have hc₂ : c₂ u = d₂ * dω := by
      simp only [u, hL, c₂, smul_apply, map_add, map_smul, sinFourierCLM_cosMode, hw.2, mul_zero,
        sinFourierCLM_sinMode, smul_eq_mul, zero_add, add_zero]; field_simp [Real.pi_ne_zero]
    have hp₂ : p₂ u = E₂ dz := by
      ext θ; change complementProjCLM u θ = _; rw [complementProjCLM_apply, harmonicProjCLM_apply]
      change (u - (c₁ u • cosMode + c₂ u • sinMode)) θ = _; rw [hc₁, hc₂]
      simp only [u, hL, ContinuousMap.sub_apply, ContinuousMap.add_apply]; ring
    have hω_eq : ωInv u = dω := by change d₂⁻¹ * c₂ u = dω; rw [hc₂, inv_mul_cancel_left₀ hd.2]
    refine Prod.ext (Prod.ext hω_eq ?_) (by change E₂.symm (p₂ u) = dz; rw [hp₂]; simp)
    change d₁⁻¹ * (c₁ u - b₁₂ * ωInv u) = dν
    rw [hc₁, hω_eq, add_sub_cancel_right, inv_mul_cancel_left₀ hd.1]
  · intro y; change L ((ωInv y, νInv y), zInv y) = y
    rw [hL, show d₁ * νInv y + b₁₂ * ωInv y = c₁ y by
        change d₁ * (d₁⁻¹ * (c₁ y - b₁₂ * ωInv y)) + b₁₂ * ωInv y = c₁ y
        rw [mul_inv_cancel_left₀ hd.1, sub_add_cancel],
      show d₂ * ωInv y = c₂ y from mul_inv_cancel_left₀ hd.2 (c₂ y),
      show ((E₂ (zInv y) : HC) : PC) = complementProjCLM y from
        congrArg Subtype.val (E₂.apply_symm_apply (p₂ y)),
      show c₁ y • cosMode + c₂ y • sinMode = harmonicProjCLM y by
        simp [harmonicProjCLM_apply, c₁, c₂], complementProjCLM_apply, add_sub_cancel]
@[simp] theorem toContinuousLinearMap_desingularizedLinearizedCLE (hm : 0 < m)
    (hb : MemLp b ⊤ halfLineMeasure) (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b)
    (hEq : IsEquilibriumBranch f I wBar) (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    (desingularizedLinearizedCLE hm hb hf hreg hEq hHopf :
        ((ℝ × ℝ) × harmonicComplement) →L[ℝ] PeriodicCont) =
      desingularizedLinearizedCLM m b hreg.integrable_kernel f wBar ν₀ := by rfl
@[simp] theorem desingularizedLinearizedCLE_apply (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) (q : (ℝ × ℝ) × harmonicComplement) :
    desingularizedLinearizedCLE hm hb hf hreg hEq hHopf q =
      desingularizedLinearizedCLM m b hreg.integrable_kernel f wBar ν₀ q := by rfl
/-- Lemma 4.4 (`main.tex:764`): `D_{(ω, ν, z)} h(0, 1, ν₀, 0)` is invertible. -/
theorem isInvertible_desingularizedLinearizedCLM (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure)
    (hf : ContDiff ℝ 2 f) (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    (desingularizedLinearizedCLM m b hreg.integrable_kernel f wBar ν₀).IsInvertible :=
  ⟨desingularizedLinearizedCLE hm hb hf hreg hEq hHopf, rfl⟩
end Papers.arxiv_2105_07478
