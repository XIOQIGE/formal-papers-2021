module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.GrushinDifferential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Slicewise Partial Fourier Transform on Test Functions

This module establishes the slicewise partial Fourier transform
`sliceFourierTest φ ξ ∈ 𝓓(grushinOpenPosReal, ℂ)`, its differentiation and integration-by-parts
identities in the $x$ and $y$ coordinates, and the almost-everywhere slice identification of
`grushinPartialFourierEquiv` on `TestFunction.ambientToLp 2 _ ψ` for
`ψ : 𝓓(grushinPlaneOpen, ℂ)`.

## Main definitions

* `Papers.«arxiv-2101.04412».sliceFourierTest`: slicewise partial Fourier transform
  $\xi \mapsto \mathcal{F}_2\varphi(\cdot, \xi) \in \mathcal{D}(\mathbb{R}^+, \mathbb{C})$.

## Main results

* `Papers.«arxiv-2101.04412».deriv_deriv_sliceFourierTest_eq`: differentiation under the
  $y$-Fourier integral in the $x$-variable.
* `Papers.«arxiv-2101.04412».bochnerFourier_secondDeriv_snd`: integration by parts converting
  $\partial_y^2$ into multiplication by $-\xi^2$.
* `Papers.«arxiv-2101.04412».grushinPartialFourierEquiv_ambientToLp_slice`: identification of the
  Plancherel transform $\mathcal{F}_2$ on test functions with `sliceFourierTest`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LineDeriv
  Topology

noncomputable section

namespace Papers.arxiv_2101_04412

/-- Slicewise $y$-Fourier transform of a test function $\varphi \in \mathcal{D}(\mathbb{R}^+ \times
\mathbb{R}; \mathbb{C})$, yielding a 1D test function $\mathcal{F}_2\varphi(\cdot, \xi) \in
\mathcal{D}(\mathbb{R}^+, \mathbb{C})$ for every frequency $\xi \in \mathbb{R}$. -/
def sliceFourierTest (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ : ℝ) : 𝓓(grushinOpenPosReal, ℂ) where
  toFun x := bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ
  contDiff' := by
    let K : Set (ℝ × ℝ) := tsupport (φ : ℝ × ℝ → ℂ)
    let K₂ : Set ℝ := Prod.snd '' K
    have hK₂ : IsCompact K₂ := φ.hasCompactSupport.image continuous_snd
    have heq : (fun x : ℝ ↦ bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ) =
        fun x : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
          ∫ y in K₂, Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (x, y) ∂volume := by
      funext x
      rw [bochnerFourier_def]
      simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
        mul_comm ξ _, smul_eq_mul, Complex.ofReal_mul, neg_mul]
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hy ⟨(x, y), h, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [heq]
    have hf_cd : ContDiff ℝ ∞ (Function.uncurry fun x y : ℝ ↦
        Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (x, y)) :=
      ((((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.mul contDiff_const).mul
        contDiff_const).cexp).mul φ.contDiff
    have hparam : ContDiff ℝ ∞ (fun x : ℝ ↦
        ∫ y in K₂, Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (x, y) ∂volume) :=
      ContDiff.parametric_integral hK₂ Subset.rfl hK₂.measure_lt_top.ne hf_cd
    exact (contDiff_const (c := ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))).smul hparam
  hasCompactSupport' := by
    let K : Set (ℝ × ℝ) := tsupport (φ : ℝ × ℝ → ℂ)
    let K₁ : Set ℝ := Prod.fst '' K
    have hK₁ : IsCompact K₁ := φ.hasCompactSupport.image continuous_fst
    refine IsCompact.of_isClosed_subset hK₁ isClosed_closure (closure_minimal ?_ hK₁.isClosed)
    intro x hx
    by_contra hx_not
    apply hx
    dsimp only
    rw [bochnerFourier_def]
    rw [show (fun y : ℝ ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • φ (x, y)) = fun _ ↦ 0 from
        funext fun y ↦ by
          have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hx_not ⟨(x, y), h, rfl⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero],
      integral_zero, smul_zero]
  tsupport_subset' := by
    let K : Set (ℝ × ℝ) := tsupport (φ : ℝ × ℝ → ℂ)
    let K₁ : Set ℝ := Prod.fst '' K
    have hK₁ : IsCompact K₁ := φ.hasCompactSupport.image continuous_fst
    refine (closure_minimal (fun x hx ↦ ?_) hK₁.isClosed).trans ?_
    · by_contra hx_not
      apply hx
      dsimp only
      rw [bochnerFourier_def]
      rw [show (fun y : ℝ ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • φ (x, y)) = fun _ ↦ 0 from
          funext fun y ↦ by
            have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hx_not ⟨(x, y), h, rfl⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero],
        integral_zero, smul_zero]
    · rintro x ⟨⟨x', y'⟩, hmem, rfl⟩
      exact mem_grushinOpenPosReal_iff.mpr (mem_grushinPlaneOpen_iff.mp (φ.tsupport_subset hmem))

@[simp]
theorem sliceFourierTest_apply (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ x : ℝ) :
    sliceFourierTest φ ξ x = bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ := by rfl

private lemma bochnerFourier_eq_setIntegral_snd (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ x : ℝ) :
    bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ y in Prod.snd '' tsupport (φ : ℝ × ℝ → ℂ),
          Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (x, y) ∂volume := by
  rw [bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    mul_comm ξ _, smul_eq_mul, Complex.ofReal_mul, neg_mul]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hy ⟨(x, y), h, rfl⟩
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private lemma deriv_sliceFourierTest_eq_sliceFourierTest (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ : ℝ) :
    deriv (sliceFourierTest φ ξ : ℝ → ℂ) =
      sliceFourierTest (∂_{((1, 0) : ℝ × ℝ)} φ) ξ := by
  funext x
  let K₂ : Set ℝ := Prod.snd '' tsupport (φ : ℝ × ℝ → ℂ)
  have hK₂ : IsCompact K₂ := φ.hasCompactSupport.image continuous_snd
  let g : ℝ → ℝ → ℂ := fun s y ↦ Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (s, y)
  have hf_cd : ContDiff ℝ 1 (Function.uncurry g) :=
    (((((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.mul contDiff_const).mul
      contDiff_const).cexp).mul φ.contDiff).of_le (by simp)
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    (u := univ) Filter.univ_mem hK₂ hK₂.measure_lt_top.ne Subset.rfl hf_cd.contDiffOn
  have hd_eq : (fun s : ℝ ↦ (sliceFourierTest φ ξ : ℝ → ℂ) s) =
      fun s : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ y in K₂, g s y ∂volume :=
    funext fun s ↦ bochnerFourier_eq_setIntegral_snd φ ξ s
  have hint_fderiv : Integrable (fun y : ℝ ↦ fderiv ℝ (fun s ↦ g s y) x)
      (volume.restrict K₂) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ g s p.2) p.1) (univ ×ˢ K₂) :=
      (hf_cd.contDiffOn.fderiv_left isOpen_univ (n := 0)).continuousOn
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨trivial, hy⟩).integrableOn_compact hK₂
  change deriv (fun s : ℝ ↦ (sliceFourierTest φ ξ : ℝ → ℂ) s) x = _
  rw [hd_eq]
  change deriv (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • fun s ↦ ∫ y in K₂, g s y ∂volume) x = _
  rw [(hfd.hasDerivAt.const_smul ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ)).deriv,
    ContinuousLinearMap.integral_apply hint_fderiv, sliceFourierTest_apply,
    bochnerFourier_eq_setIntegral_snd]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ φ (s, y)) x :=
      ((φ.contDiff.differentiable (by simp)).differentiableAt).comp x
        (differentiableAt_id.prodMk (differentiableAt_const y))
    have heq : (fderiv ℝ (fun s ↦ g s y) x) 1 = deriv (fun s ↦ g s y) x := rfl
    dsimp only
    rw [heq]
    change deriv (fun s ↦ Complex.exp (-(y : ℂ) * (ξ : ℂ) * Complex.I) * φ (s, y)) x = _
    rw [deriv_const_mul _ hdiff, lineDeriv_fst_eq_deriv]
  · intro y hy
    have hnot' : (x, y) ∉
        tsupport ((∂_{((1, 0) : ℝ × ℝ)} φ : 𝓓(grushinPlaneOpen, ℂ)) : ℝ × ℝ → ℂ) :=
      fun h ↦ hy ⟨(x, y), h, rfl⟩
    rw [image_eq_zero_of_notMem_tsupport hnot', mul_zero]
  · intro y hy
    have hzero : (fun s : ℝ ↦ φ (s, y)) =ᶠ[𝓝 x] 0 := by
      have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hy ⟨(x, y), h, rfl⟩
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        ((isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hzero_g : (fun s : ℝ ↦ g s y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      hzero.mono fun s hs ↦ by
        have hs' : φ (s, y) = 0 := hs
        dsimp only [g]
        rw [hs', mul_zero]
    have heq : (fderiv ℝ (fun s ↦ g s y) x) 1 = deriv (fun s ↦ g s y) x := rfl
    rw [heq, hzero_g.deriv_eq, deriv_const]

theorem deriv_deriv_sliceFourierTest_eq (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ x : ℝ) :
    deriv (deriv (sliceFourierTest φ ξ : ℝ → ℂ)) x =
      bochnerFourier (fun y : ℝ ↦ deriv (deriv (fun s ↦ φ (s, y))) x) ξ := by
  rw [deriv_sliceFourierTest_eq_sliceFourierTest, deriv_sliceFourierTest_eq_sliceFourierTest,
    sliceFourierTest_apply]
  congr 1
  funext y
  exact lineDeriv_fst_twice_eq_deriv φ (x, y)

private lemma bochnerFourier_deriv_snd (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ x : ℝ) :
    bochnerFourier (fun y : ℝ ↦ ∂_{((0, 1) : ℝ × ℝ)} φ (x, y)) ξ =
      (Complex.I * (ξ : ℂ)) * bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ := by
  let K₂ : Set ℝ := Prod.snd '' tsupport (φ : ℝ × ℝ → ℂ)
  have hK₂ : IsCompact K₂ := φ.hasCompactSupport.image continuous_snd
  obtain ⟨r, hr⟩ := hK₂.isBounded.subset_closedBall (0 : ℝ)
  let a : ℝ := -(max r 0 + 1)
  let b : ℝ := max r 0 + 1
  have ha_lt_b : a < b := by dsimp only [a, b]; linarith [le_max_right r 0]
  have hsub : K₂ ⊆ Ioo a b := fun y hy ↦ by
    have hnorm : |y| ≤ max r 0 := (mem_closedBall_zero_iff.mp (hr hy)).trans (le_max_left _ _)
    rw [abs_le] at hnorm
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hzero_outside :
      ∀ y ∉ Ioo a b, φ (x, y) = 0 ∧ ∂_{((0, 1) : ℝ × ℝ)} φ (x, y) = 0 := by
    intro y hy
    have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hy (hsub ⟨(x, y), h, rfl⟩)
    have hnot' : (x, y) ∉
        tsupport ((∂_{((0, 1) : ℝ × ℝ)} φ : 𝓓(grushinPlaneOpen, ℂ)) : ℝ × ℝ → ℂ) :=
      fun h ↦ hnot (TestFunction.tsupport_lineDerivOp_subset φ ((0, 1) : ℝ × ℝ) h)
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, image_eq_zero_of_notMem_tsupport hnot'⟩
  let u : ℝ → ℂ := fun y ↦ Complex.exp (-((y : ℂ) * (ξ : ℂ) * Complex.I))
  let u' : ℝ → ℂ := fun y ↦ (-(ξ : ℂ) * Complex.I) * u y
  let v : ℝ → ℂ := fun y ↦ φ (x, y)
  let v' : ℝ → ℂ := fun y ↦ ∂_{((0, 1) : ℝ × ℝ)} φ (x, y)
  have hu_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt u (u' y) y := fun y _ ↦ by
    have hd := ((hasDerivAt_id y).smul_const (-(ξ : ℂ) * Complex.I)).cexp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [u, id]
      rw [Complex.real_smul]
      ring_nf
    · dsimp only [u', u, id]
      rw [Complex.real_smul]
      simp only [one_smul]
      ring
  have hv_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt v (v' y) y := fun y _ ↦ by
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ φ (x, t)) y :=
      ((φ.contDiff.differentiable (by simp)).differentiableAt).comp y
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hder : deriv (fun t : ℝ ↦ φ (x, t)) y = v' y := (lineDeriv_snd_eq_deriv φ (x, y)).symm
    exact hder ▸ hdiff.hasDerivAt
  have hu_cont : Continuous u :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).neg
  have hu'_cont : Continuous u' := continuous_const.mul hu_cont
  have hv_cont : Continuous v := φ.continuous.comp (continuous_const.prodMk continuous_id)
  have hv'_cont : Continuous v' :=
    (∂_{((0, 1) : ℝ × ℝ)} φ).continuous.comp (continuous_const.prodMk continuous_id)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable a b) (hv'_cont.intervalIntegrable a b)
  have hva : v a = 0 := (hzero_outside a (fun h ↦ h.1.false)).1
  have hvb : v b = 0 := (hzero_outside b (fun h ↦ h.2.false)).1
  rw [hva, hvb, mul_zero, mul_zero, sub_zero] at hibp
  have h_int1 : ∫ y : ℝ, u y * v' y = ∫ y in a..b, u y * v' y := by
    rw [intervalIntegral.integral_of_le ha_lt_b.le,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hnot : y ∉ Ioo a b := fun h ↦ hy ⟨h.1, h.2.le⟩
    rw [show v' y = 0 from (hzero_outside y hnot).2, mul_zero]
  have h_int2 : ∫ y : ℝ, u y * v y = ∫ y in a..b, u y * v y := by
    rw [intervalIntegral.integral_of_le ha_lt_b.le,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hnot : y ∉ Ioo a b := fun h ↦ hy ⟨h.1, h.2.le⟩
    rw [show v y = 0 from (hzero_outside y hnot).1, mul_zero]
  rw [bochnerFourier_def, bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    mul_comm ξ _, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, neg_mul]
  change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ y : ℝ, u y * v' y =
    Complex.I * (ξ : ℂ) * ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ y : ℝ, u y * v y)
  rw [h_int1, hibp, h_int2]
  have hu'_mul : (fun y : ℝ ↦ u' y * v y) = fun y : ℝ ↦ (-(ξ : ℂ) * Complex.I) * (u y * v y) :=
    funext fun y ↦ by dsimp only [u']; ring
  rw [hu'_mul, intervalIntegral.integral_const_mul]
  ring

theorem bochnerFourier_secondDeriv_snd (φ : 𝓓(grushinPlaneOpen, ℂ)) (ξ x : ℝ) :
    bochnerFourier (fun y : ℝ ↦ deriv (deriv (fun t ↦ φ (x, t))) y) ξ =
      -((ξ ^ 2 : ℝ) : ℂ) * bochnerFourier (fun y : ℝ ↦ φ (x, y)) ξ := by
  have h1 : (fun y : ℝ ↦ deriv (deriv (fun t ↦ φ (x, t))) y) =
      fun y : ℝ ↦ ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ) (x, y) :=
    funext fun y ↦ (lineDeriv_snd_twice_eq_deriv φ (x, y)).symm
  rw [h1, bochnerFourier_deriv_snd (∂_{((0, 1) : ℝ × ℝ)} φ) ξ x,
    bochnerFourier_deriv_snd φ ξ x]
  push_cast
  calc
    Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * bochnerFourier (fun y ↦ φ (x, y)) ξ)
      = (Complex.I * Complex.I) * (ξ : ℂ) ^ 2 * bochnerFourier (fun y ↦ φ (x, y)) ξ := by ring
    _ = -((ξ : ℂ) ^ 2) * bochnerFourier (fun y ↦ φ (x, y)) ξ := by rw [Complex.I_mul_I]; ring

private def sliceRealTest (ψ : 𝓓(grushinPlaneOpen, ℂ)) (y : ℝ) : 𝓓(grushinOpenPosReal, ℂ) where
  toFun x := ψ (x, y)
  contDiff' := ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  hasCompactSupport' := by
    let K₁ : Set ℝ := Prod.fst '' tsupport (ψ : ℝ × ℝ → ℂ)
    have hK₁ : IsCompact K₁ := ψ.hasCompactSupport.image continuous_fst
    refine IsCompact.of_isClosed_subset hK₁ isClosed_closure (closure_minimal ?_ hK₁.isClosed)
    intro x hx
    by_contra hx_not
    exact hx (image_eq_zero_of_notMem_tsupport (fun h ↦ hx_not ⟨(x, y), h, rfl⟩))
  tsupport_subset' := by
    let K₁ : Set ℝ := Prod.fst '' tsupport (ψ : ℝ × ℝ → ℂ)
    have hK₁ : IsCompact K₁ := ψ.hasCompactSupport.image continuous_fst
    refine (closure_minimal (fun x hx ↦ ?_) hK₁.isClosed).trans ?_
    · by_contra hx_not
      exact hx (image_eq_zero_of_notMem_tsupport (fun h ↦ hx_not ⟨(x, y), h, rfl⟩))
    · rintro x ⟨⟨x', y'⟩, hmem, rfl⟩
      exact mem_grushinOpenPosReal_iff.mpr (mem_grushinPlaneOpen_iff.mp (ψ.tsupport_subset hmem))

@[simp]
private lemma sliceRealTest_apply (ψ : 𝓓(grushinPlaneOpen, ℂ)) (y x : ℝ) :
    sliceRealTest ψ y x = ψ (x, y) := rfl

private lemma continuous_ambientToLp_sliceRealTest (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    Continuous (fun y : ℝ ↦ TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
      (sliceRealTest ψ y)) := by
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K₁ : Set ℝ := Prod.fst '' tsupport (ψ : ℝ × ℝ → ℂ)
  have hK₁ : IsCompact K₁ := ψ.hasCompactSupport.image continuous_fst
  have hK₁_lt : μₓ K₁ < ⊤ := hK₁.measure_lt_top
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ((μₓ K₁).toReal ^ ((1 : ℝ) / 2)) + 1
  have hM_pos : 0 < M := by positivity
  let K : Set (ℝ × ℝ) := K₁ ×ˢ Metric.closedBall y₀ 1
  have hK_cpct : IsCompact K := hK₁.prod (isCompact_closedBall y₀ 1)
  have huc : UniformContinuousOn (ψ : ℝ × ℝ → ℂ) K := hK_cpct.uniformContinuousOn_of_continuous
    ψ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ'_pos, hδ'⟩ := huc (ε / M) (div_pos hε hM_pos)
  refine ⟨min δ' 1, lt_min hδ'_pos one_pos, fun {y} hy ↦ ?_⟩
  have hy1 : y ∈ Metric.closedBall y₀ 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    rw [Real.dist_eq] at hy
    exact (hy.trans_le (min_le_right _ _)).le
  have hbound : ∀ x : ℝ, ‖ψ (x, y) - ψ (x, y₀)‖ ≤ ε / M := fun x ↦ by
    by_cases hx : x ∈ K₁
    · have hxy : (x, y) ∈ K := ⟨hx, hy1⟩
      have hxy0 : (x, y₀) ∈ K := ⟨hx, Metric.mem_closedBall_self zero_le_one⟩
      have hdist : dist (x, y) (x, y₀) < δ' := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hy.trans_le (min_le_left _ _)
      exact (dist_eq_norm (ψ (x, y)) (ψ (x, y₀)) ▸ hδ' (x, y) hxy (x, y₀) hxy0 hdist).le
    · have h1 : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hx ⟨(x, y), h, rfl⟩
      have h2 : (x, y₀) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hx ⟨(x, y₀), h, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero,
        norm_zero]
      exact (div_pos hε hM_pos).le
  have hsupp : ∀ x ∉ K₁, ψ (x, y) - ψ (x, y₀) = 0 := fun x hx ↦ by
    have h1 : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hx ⟨(x, y), h, rfl⟩
    have h2 : (x, y₀) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hx ⟨(x, y₀), h, rfl⟩
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero]
  rw [dist_eq_norm, ← map_sub]
  have hdiff_ae : ⇑(TestFunction.ambientToLp 2 μₓ (sliceRealTest ψ y - sliceRealTest ψ y₀)) =ᵐ[μₓ]
      fun x ↦ ψ (x, y) - ψ (x, y₀) :=
    TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ) (sliceRealTest ψ y - sliceRealTest ψ y₀)
  rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
  have heLp : eLpNorm (fun x ↦ ψ (x, y) - ψ (x, y₀)) 2 μₓ ≤
      ENNReal.ofReal (ε / M) * μₓ K₁ ^ ((1 : ℝ) / 2) := by
    have h_ind : (fun x ↦ ψ (x, y) - ψ (x, y₀)) =
        K₁.indicator (fun x ↦ ψ (x, y) - ψ (x, y₀)) := by
      ext x
      by_cases hx : x ∈ K₁
      · simp [hx]
      · simp [hx, hsupp x hx]
    have hae_m : AEStronglyMeasurable (fun x ↦ ψ (x, y) - ψ (x, y₀)) (μₓ.restrict K₁) :=
      ((ψ.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (ψ.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    rw [h_ind, eLpNorm_indicator_eq_eLpNorm_restrict hK₁.measurableSet.nullMeasurableSet]
    have hle := eLpNorm_le_of_ae_bound (p := 2) hae_m (Eventually.of_forall hbound)
    simp only [Measure.restrict_apply_univ,
      show (2 : ℝ≥0∞).toReal⁻¹ = (1 : ℝ) / 2 by norm_num] at hle
    exact hle.trans_eq (mul_comm _ _)
  have htoReal : (eLpNorm (fun x ↦ ψ (x, y) - ψ (x, y₀)) 2 μₓ).toReal ≤
      (ε / M) * (μₓ K₁).toReal ^ ((1 : ℝ) / 2) := by
    calc
      (eLpNorm (fun x ↦ ψ (x, y) - ψ (x, y₀)) 2 μₓ).toReal
        ≤ (ENNReal.ofReal (ε / M) * μₓ K₁ ^ ((1 : ℝ) / 2)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₁_lt.ne)) heLp
      _ = (ε / M) * (μₓ K₁).toReal ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hε hM_pos).le,
              ENNReal.toReal_rpow]
  refine htoReal.trans_lt ?_
  calc
    (ε / M) * (μₓ K₁).toReal ^ ((1 : ℝ) / 2)
      < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private lemma hasCompactSupport_ambientToLp_sliceRealTest (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    HasCompactSupport (fun y : ℝ ↦
      TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (sliceRealTest ψ y)) := by
  let K₂ : Set ℝ := Prod.snd '' tsupport (ψ : ℝ × ℝ → ℂ)
  have hK₂ : IsCompact K₂ := ψ.hasCompactSupport.image continuous_snd
  refine HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy ↦ ?_
  by_contra hy_not
  apply hy
  have hzero : sliceRealTest ψ y = 0 := by
    ext x
    have hnot : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hy_not ⟨(x, y), h, rfl⟩
    change ψ (x, y) = 0
    exact image_eq_zero_of_notMem_tsupport hnot
  dsimp only
  rw [hzero, map_zero]

/-- Slicewise representation of the partial Fourier transform $\mathcal{F}_2$ on test functions
$\psi \in \mathcal{D}(\mathbb{R}^+ \times \mathbb{R}; \mathbb{C})$. -/
theorem grushinPartialFourierEquiv_ambientToLp_slice (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    ⇑(grushinPartialFourierEquiv (TestFunction.ambientToLp 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ)) =ᵐ[volume]
      fun ξ : ℝ ↦ TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
        (sliceFourierTest ψ ξ) := by
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let v : ℝ → GrushinFiberL2 := fun y ↦ TestFunction.ambientToLp 2 μₓ (sliceRealTest ψ y)
  have hv_cont : Continuous v := continuous_ambientToLp_sliceRealTest ψ
  have hv_supp : HasCompactSupport v := hasCompactSupport_ambientToLp_sliceRealTest ψ
  have hv_int : Integrable v (volume : Measure ℝ) :=
    hv_cont.integrable_of_hasCompactSupport hv_supp
  have hv_mem : MemLp v 2 (volume : Measure ℝ) :=
    hv_cont.memLp_of_hasCompactSupport hv_supp
  have hu_mem : MemLp (ψ : ℝ × ℝ → ℂ) 2 (μₓ.prod (volume : Measure ℝ)) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hslice : ∀ᵐ y ∂(volume : Measure ℝ), ⇑(v y) =ᵐ[μₓ] fun x ↦ ψ (x, y) :=
    Filter.Eventually.of_forall fun y ↦ TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ)
      (sliceRealTest ψ y)
  have hpf := grushinPartialFourierEquiv_apply_of_slice hu_mem hv_int hv_mem hslice
  rw [← TestFunction.ambientToLp_apply] at hpf
  filter_upwards [hpf] with ξ hξ
  rw [hξ]
  apply ext_inner_left ℂ
  intro F
  rw [bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial, mul_comm ξ _]
  let g : ℝ → GrushinFiberL2 :=
    fun y ↦ Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) • v y
  have hg_int : Integrable g (volume : Measure ℝ) := by
    have hgc : Continuous g :=
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul
          continuous_const)).smul hv_cont
    exact hgc.integrable_of_hasCompactSupport
      (hv_supp.smul_left (f := fun y : ℝ ↦ Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I)))
  have hcomm := (innerSL ℂ F).integral_comp_comm hg_int
  have hinner_lhs : ⟪F, ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ y : ℝ, g y ∂volume⟫_ℂ =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ y : ℝ, ⟪F, g y⟫_ℂ ∂volume := by
    rw [← algebraMap_smul ℂ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ), inner_smul_right]
    change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (innerSL ℂ F) (∫ y : ℝ, g y ∂volume) = _
    rw [← hcomm]
    rfl
  change ⟪F, ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ y : ℝ, g y ∂volume⟫_ℂ = _
  rw [hinner_lhs]
  have hinner_g : (fun y : ℝ ↦ ⟪F, g y⟫_ℂ) =
      fun y : ℝ ↦
        ∫ x : ℝ, ⟪F x, Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) * ψ (x, y)⟫_ℂ ∂μₓ := by
    funext y
    dsimp only [g]
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ) (sliceRealTest ψ y)]
      with x hx
    rw [hx, sliceRealTest_apply,
      show Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) * ψ (x, y) =
          Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) • ψ (x, y) from (smul_eq_mul _ _).symm,
      inner_smul_right]
  rw [hinner_g]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ ⟪F p.1, Complex.exp (-((p.2 * ξ : ℝ) : ℂ) * Complex.I) * ψ p⟫_ℂ)
      (μₓ.prod (volume : Measure ℝ)) := by
    let e : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-((p.2 * ξ : ℝ) : ℂ) * Complex.I) * ψ p
    have he_mem : MemLp e 2 (μₓ.prod (volume : Measure ℝ)) := by
      have hec : Continuous e :=
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).neg).mul
            continuous_const)).mul ψ.continuous
      exact hec.memLp_of_hasCompactSupport
        (ψ.hasCompactSupport.mul_left (f := fun p : ℝ × ℝ ↦
          Complex.exp (-((p.2 * ξ : ℝ) : ℂ) * Complex.I)))
    let K₂ : Set ℝ := Prod.snd '' tsupport (ψ : ℝ × ℝ → ℂ)
    have hK₂ : IsCompact K₂ := ψ.hasCompactSupport.image continuous_snd
    let G₂ : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 hK₂.measurableSet hK₂.measure_lt_top.ne (1 : ℂ)
    let P : Lp ℂ 2 (μₓ.prod (volume : Measure ℝ)) := Lp.prodMul F G₂
    let E₂ : Lp ℂ 2 (μₓ.prod (volume : Measure ℝ)) := he_mem.toLp e
    have hint_PE : Integrable (fun p : ℝ × ℝ ↦ ⟪P p, E₂ p⟫_ℂ)
        (μₓ.prod (volume : Measure ℝ)) :=
      (Lp.memLp P).integrable_inner (Lp.memLp E₂)
    refine hint_PE.congr ?_
    have hG₂_prod : (fun p : ℝ × ℝ ↦ G₂ p.2) =ᵐ[μₓ.prod (volume : Measure ℝ)]
        fun p : ℝ × ℝ ↦ K₂.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (μ := volume)
        (hs := hK₂.measurableSet) (hμs := hK₂.measure_lt_top.ne) (c := (1 : ℂ)))
    filter_upwards [Lp.coeFn_prodMul F G₂, he_mem.coeFn_toLp, hG₂_prod] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3]
    dsimp only [e]
    by_cases hpK₂ : p.2 ∈ K₂
    · simp [hpK₂]
    · have hnot : p ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hpK₂ ⟨p, h, rfl⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]
  have hinner_rhs : ⟪F, TestFunction.ambientToLp 2 μₓ (sliceFourierTest ψ ξ)⟫_ℂ =
      ∫ x : ℝ, ⟪F x, sliceFourierTest ψ ξ x⟫_ℂ ∂μₓ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ) (sliceFourierTest ψ ξ)]
      with x hx
    rw [hx]
  rw [hinner_rhs, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ y : ℝ, ⟪F x, Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) * ψ (x, y)⟫_ℂ ∂volume =
    ⟪F x, sliceFourierTest ψ ξ x⟫_ℂ
  let hx_fn : ℝ → ℂ := fun y ↦ Complex.exp (-((y * ξ : ℝ) : ℂ) * Complex.I) * ψ (x, y)
  have hx_int : Integrable hx_fn (volume : Measure ℝ) := by
    have hxc : Continuous hx_fn :=
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul
          continuous_const)).mul (ψ.continuous.comp (continuous_const.prodMk continuous_id))
    refine hxc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport.image continuous_snd)
      fun y hy ↦ ?_
    by_contra hy_not
    apply hy
    have hnot : (x, y) ∉ tsupport (ψ : ℝ × ℝ → ℂ) := fun h ↦ hy_not ⟨(x, y), h, rfl⟩
    simp only [hx_fn, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hcomm_x := (innerSL ℂ (F x)).integral_comp_comm hx_int
  change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ y : ℝ, (innerSL ℂ (F x)) (hx_fn y) ∂volume = _
  rw [hcomm_x]
  change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ⟪F x, ∫ y : ℝ, hx_fn y ∂volume⟫_ℂ = _
  rw [show (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ⟪F x, ∫ y : ℝ, hx_fn y ∂volume⟫_ℂ =
      ⟪F x, (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • ∫ y : ℝ, hx_fn y ∂volume⟫_ℂ by
    rw [inner_smul_right]]
  rw [sliceFourierTest_apply, bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    mul_comm ξ _, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, neg_mul]
  dsimp only [hx_fn]
  simp only [Complex.ofReal_mul, neg_mul]

end Papers.arxiv_2101_04412
