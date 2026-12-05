module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.NonVacuity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Genuine-Carrier Counterexamples for Compiled Source Discrepancies

Provides compiling genuine-carrier counterexamples for every mathematical discrepancy identified
in the compiled LaTeX source (`arXiv:2104.14068v1`), matching `README.md#formalization-notes`:

1. `background.tex:140`: Stokeslet kernel denominator `‖x‖ ^ 3` vs. `‖x - y‖ ^ 3`.
2. `Discretization.tex:21`: azimuthal quadrature node `φ_k = 2π / (2p + 2)` omitting index `k`.
3. `Discretization.tex:49, 57`: truncated SHT inner sum starting at `m = 0` instead of `m = -n`.
4. `amphiphillic.tex:12`: missing minus sign in `+ ∫_Γ φ ∂_ν φ dΓ` for `E[φ]`.
5. `Bipolar.tex:73-74, 90-91`: BIE row-1 RHS sign flip (`ℰ - Q` vs. `Q - ℰ`), omitted `ε` factors
   on `SL'_0, DL'_0`, and row-2 RHS sign / `ε`-scaling (`ε (∂_ν ℰ - ∂_ν Q)` vs.
   `ε ∂_ν Q - ∂_ν ℰ`).
6. `phoretic.tex:18, 102, 146`: nonzero-flux failure of `= 0` in the concentration compatibility
   condition, normal-sign mismatch with `A_∞ = +(4π R_∞²)⁻¹ ∑ ∫ A_k`, and reversed torque cross
   product `μ × (x - c_k)`.
7. `Appendix.tex:100, 105-106`: inverted overall signs on written `SL'_λ` and `DL'_λ` kernels.
8. `Appendix.tex:157, 178`: missing `1/2` and `I` in `T_H` (breaking `∇ · T_H = 0`) and cross
   product `∇φ' × ∇φ'` / missing `I` in `T_E`.
9. `phoretic.tex:108-109`: inverted double-layer jump signs `-(1/2) I` on `Γ_∞` and `+(1/2) I` on
   `Γ_k` producing a spurious rigid-translation nullspace in `StokesBIEsystem_Phoretic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def e0 : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
private def e1 : ℝ³ := EuclideanSpace.single (1 : Fin 3) 1
private def e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

private lemma e0_mem_unitSphere : e0 ∈ Metric.sphere (0 : ℝ³) 1 := by
  simp [norm_e0]

private def u0 : S² := ⟨e0, e0_mem_unitSphere⟩

section CompiledErrataCounterexamples

/-- Written Stokeslet formula from `background.tex:140`, using `‖x‖ ^ 3` in the second-term
denominator rather than `‖x - y‖ ^ 3`. -/
def paperStokesletKernelErr (x y : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  (8 * Real.pi)⁻¹ • (‖x - y‖⁻¹ • ContinuousLinearMap.id ℝ ℝ³ +
    InnerProductSpace.rankOne ℝ (‖x‖ ^ (-3 : ℝ) • (x - y)) (x - y))

theorem paperStokesletKernelErr_def (x y : ℝ³) :
    paperStokesletKernelErr x y =
      (8 * Real.pi)⁻¹ • (‖x - y‖⁻¹ • ContinuousLinearMap.id ℝ ℝ³ +
        InnerProductSpace.rankOne ℝ (‖x‖ ^ (-3 : ℝ) • (x - y)) (x - y)) := by
  rw [paperStokesletKernelErr]

/-- Counterexample to `background.tex:140`: replacing `‖x - y‖ ^ 3` by `‖x‖ ^ 3` breaks
translation invariance and disagrees with `stokesletKernel` (`TauCeti.PDE.stokesletVel`). -/
theorem paperStokesletKernelErr_counterexample :
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    paperStokesletKernelErr (e₀ + e₀) ((2 : ℝ) • e₀ + e₀) e₀ ≠
      paperStokesletKernelErr e₀ ((2 : ℝ) • e₀) e₀ ∧
      paperStokesletKernelErr (2 • e₀) 0 e₀ = stokesletKernel (2 • e₀) 0 e₀ ∧
      paperStokesletKernelErr (e₀ + e₀) ((2 : ℝ) • e₀ + e₀) e₀ ≠
        stokesletKernel (e₀ + e₀) ((2 : ℝ) • e₀ + e₀) e₀ := by
  intro e₀
  have he : ‖e₀‖ = 1 := by simp [e₀]
  have h2e : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
  have hsub1 : e₀ - (2 : ℝ) • e₀ = -e₀ := by module
  have hadd : (e₀ + e₀) - ((2 : ℝ) • e₀ + e₀) = -e₀ := by module
  have hnorm2 : ‖e₀ + e₀‖ = 2 := by rw [← two_smul ℝ e₀]; exact h2e
  have hval_a : paperStokesletKernelErr (e₀ + e₀) ((2 : ℝ) • e₀ + e₀) e₀ 0 =
      (8 * Real.pi)⁻¹ * (1 + (2 : ℝ) ^ (-3 : ℝ)) := by
    rw [paperStokesletKernelErr_def, hadd, norm_neg, he, hnorm2]
    simp [InnerProductSpace.rankOne_apply, e₀]; ring
  have hval_b : paperStokesletKernelErr e₀ ((2 : ℝ) • e₀) e₀ 0 = (8 * Real.pi)⁻¹ * 2 := by
    rw [paperStokesletKernelErr_def, hsub1, norm_neg, he]
    simp [InnerProductSpace.rankOne_apply, e₀]; ring
  have hst_shift : stokesletKernel (e₀ + e₀) ((2 : ℝ) • e₀ + e₀) e₀ 0 = (8 * Real.pi)⁻¹ * 2 := by
    rw [stokesletKernel_def, hadd, norm_neg, he]
    simp [InnerProductSpace.rankOne_apply, e₀]; ring
  have hpi : (8 * Real.pi)⁻¹ ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun v : ℝ³ ↦ v 0) h
    rw [hval_a, hval_b] at hc
    have h1 := mul_left_cancel₀ hpi hc
    norm_num at h1
  · simp [paperStokesletKernelErr_def, stokesletKernel_def]
  · have hc := congrArg (fun v : ℝ³ ↦ v 0) h
    rw [hval_a, hst_shift] at hc
    have h1 := mul_left_cancel₀ hpi hc
    norm_num at h1

/-- Written smooth spherical quadrature from `Discretization.tex:21`, using constant azimuthal
angle `2π / (2p + 2)` rather than `2π k / (2p + 2)`. -/
def paperSphericalQuadErr (p : ℕ) (c : ℝ³) (r : ℝ) (f : ℝ³ → ℝ) : ℝ :=
  r ^ 2 * (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) *
    ∑ j : Fin (p + 1), ∑ _k : Fin (2 * p + 2),
      sphericalGaussLegendreWeight p j *
        f (c + r • (SphericalHarmonic.colatSpherePoint
          (sphericalGaussLegendreColatNode p j)
          (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) : ℝ³))

theorem paperSphericalQuadErr_def (p : ℕ) (c : ℝ³) (r : ℝ) (f : ℝ³ → ℝ) :
    paperSphericalQuadErr p c r f =
      r ^ 2 * (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) *
        ∑ j : Fin (p + 1), ∑ _k : Fin (2 * p + 2),
          sphericalGaussLegendreWeight p j *
            f (c + r • (SphericalHarmonic.colatSpherePoint
              (sphericalGaussLegendreColatNode p j)
              (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) : ℝ³)) := by
  rw [paperSphericalQuadErr]

/-- Counterexample to `Discretization.tex:21`: for `f(x) = x 0`, the exact integral on `S²` is
`0`, whereas `paperSphericalQuadErr 2 0 1 f > 0`. -/
theorem paperSphericalQuadErr_coord0_counterexample :
    sphereIntegral 0 1 (fun x : ℝ³ ↦ x 0) = 0 ∧
      0 < paperSphericalQuadErr 2 0 1 (fun x : ℝ³ ↦ x 0) := by
  have hex : sphereIntegral 0 1 (fun x : ℝ³ ↦ x 0) = 0 := by
    rw [sphereIntegral_eq_colat_azimuth_integral 0 zero_le_one
      (by fun_prop : ContinuousOn (fun x : ℝ³ ↦ x 0) (particleSurface 0 1))]
    have hinner : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (0 + (1 : ℝ) • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0) = 0 := fun θ ↦ by
      have hfun : (fun φ : ℝ ↦ (0 + (1 : ℝ) • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0) =
          fun φ ↦ Real.sin θ * Real.cos φ := by
        ext φ; simp [SphericalHarmonic.coe_colatSpherePoint]
      rw [hfun, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
        sub_self, mul_zero]
    simp_rw [hinner, zero_mul, intervalIntegral.integral_zero, mul_zero]
  have hpos : 0 < paperSphericalQuadErr 2 0 1 (fun x : ℝ³ ↦ x 0) := by
    rw [paperSphericalQuadErr_def]
    have hsimp : (2 * Real.pi / ((2 * 2 + 2 : ℕ) : ℝ)) = Real.pi / 3 := by push_cast; ring
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hterm : ∀ j : Fin 3, ∀ k : Fin 6,
        0 < sphericalGaussLegendreWeight 2 j *
          (0 + (1 : ℝ) • (SphericalHarmonic.colatSpherePoint
            (sphericalGaussLegendreColatNode 2 j)
            (2 * Real.pi / ((2 * 2 + 2 : ℕ) : ℝ)) : ℝ³)) 0 := fun j _ ↦ by
      have hθ := sphericalGaussLegendreColatNode_mem_Ioo 2 j
      have hsin : 0 < Real.sin (sphericalGaussLegendreColatNode 2 j) :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hw : 0 < sphericalGaussLegendreWeight 2 j := sphericalGaussLegendreWeight_pos 2 j
      rw [zero_add, one_smul, SphericalHarmonic.coe_colatSpherePoint,
        SphericalHarmonic.polarPoint3D_zero, one_mul, hsimp, hcos]
      exact mul_pos hw (mul_pos hsin (by norm_num))
    have hsum : 0 < ∑ j : Fin 3, ∑ _k : Fin 6, sphericalGaussLegendreWeight 2 j *
        (0 + (1 : ℝ) • (SphericalHarmonic.colatSpherePoint
          (sphericalGaussLegendreColatNode 2 j)
          (2 * Real.pi / ((2 * 2 + 2 : ℕ) : ℝ)) : ℝ³)) 0 :=
      Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun k _ ↦ hterm j k) Finset.univ_nonempty)
        Finset.univ_nonempty
    exact mul_pos (mul_pos (by norm_num) (by positivity)) hsum
  exact ⟨hex, hpos⟩

/-- Written truncated SHT from `Discretization.tex:49, 57`, omitting negative orders `m < 0`. -/
def paperTruncatedSHTErr (p : ℕ) (coeff : ℕ → ℤ → ℂ) (θ φ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ),
    coeff n m * paperSphericalHarmonic n m θ φ

theorem paperTruncatedSHTErr_def (p : ℕ) (coeff : ℕ → ℤ → ℂ) (θ φ : ℝ) :
    paperTruncatedSHTErr p coeff θ φ =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ),
        coeff n m * paperSphericalHarmonic n m θ φ := by
  rw [paperTruncatedSHTErr]

/-- Counterexample to `Discretization.tex:49, 57`: for the unit-sphere harmonic mode
`Y_1^{-1}`, every `m ≥ 0` SHT coefficient vanishes so `paperTruncatedSHTErr` gives `0`
identically, whereas `unitSLC` and `truncatedSHT` at `(π/2, 0)` are nonzero. -/
theorem paperTruncatedSHTErr_counterexample (p : ℕ) :
    (∀ θ φ, paperTruncatedSHTErr p (fun n m ↦ paperSHTCoeff
        (truncatedSHTSolid 1 fun n m ↦ if n = 1 ∧ m = -1 then 1 else 0) n m) θ φ = 0) ∧
      unitSLC 1 (truncatedSHTSolid 1 fun n m ↦ if n = 1 ∧ m = -1 then 1 else 0)
        (SphericalHarmonic.colatSpherePoint (Real.pi / 2) 0 : ℝ³) ≠ 0 := by
  classical
  let δ : ℕ → ℤ → ℂ := fun n m ↦ if n = 1 ∧ m = -1 then 1 else 0
  have hzero : ∀ θ φ, paperTruncatedSHTErr p (fun n m ↦
      paperSHTCoeff (truncatedSHTSolid 1 δ) n m) θ φ = 0 := by
    intro θ φ
    rw [paperTruncatedSHTErr_def]
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : 0 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ (n : ℤ) := (Finset.mem_Icc.mp hm).2
    rw [paperSHTCoeff_truncatedSHTSolid 1 δ n m (abs_le.mpr ⟨by linarith, hmn⟩)]
    have hm_ne : m ≠ -1 := by omega
    simp [δ, hm_ne]
  have hY : paperSphericalHarmonic 1 (-1) (Real.pi / 2) 0 ≠ 0 := by
    rw [paperSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonicUnsigned_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (SphericalHarmonic.normFactor_pos (by decide)).ne' ?_)) (Complex.exp_ne_zero _)
    rw [Real.cos_pi_div_two, show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
      Real.assocLegendreUnsigned_neg_natCast]
    norm_num
  have hsl : unitSLC 1 (truncatedSHTSolid 1 δ)
      (SphericalHarmonic.colatSpherePoint (Real.pi / 2) 0 : ℝ³) =
      (slEvalCoeff 1 1 1 : ℂ) * paperSphericalHarmonic 1 (-1) (Real.pi / 2) 0 := by
    rw [unitSLC_truncatedSHT_on_sphere 1 δ zero_lt_one
      ⟨by positivity, by linarith [Real.pi_pos]⟩ 0]
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single (-1 : ℤ)]
      · simp [δ]
      · intro m _ hm; simp [δ, hm]
      · intro h; simp at h
    · intro n _ hn
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [δ, hn]
    · intro h; simp at h
  have hcoeff_ne : (slEvalCoeff 1 1 1 : ℂ) ≠ 0 := by
    simp only [slEvalCoeff_def, le_rfl, ↓reduceIte, mul_one, Complex.ofReal_ne_zero]
    exact (mul_pos (div_pos (mul_pos two_pos (modSphBesselI_pos 1 zero_lt_one)) Real.pi_pos)
      (modSphBesselK_pos 1 zero_lt_one)).ne'
  refine ⟨hzero, ?_⟩
  rw [hsl]
  exact mul_ne_zero hcoeff_ne hY

/-- Counterexample to `amphiphillic.tex:12` (`eq:Ifunc`): for the decaying unit-sphere screened
Laplace solution `φ(x) = exp (1 - ‖x‖) / ‖x‖` (`ρ = 1`) on `Ω_∞ = ℝ³ \ closedBall 0 1`,
`E_{Ω_∞}[φ]` is finite and strictly positive whereas `+ ∫_{Γ_0} φ ∂_{ν_0} φ dΓ = -8π < 0`. -/
theorem amphiphillic_eq12_sign_counterexample :
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let φ : ℝ³ → ℝ := fun x ↦ Real.exp (1 - ‖x‖) / ‖x‖
    ContDiffOn ℝ 2 φ (exteriorDomain c r none) ∧
      (∀ x ∈ exteriorDomain c r none, -(1 ^ 2 : ℝ) * Laplacian.laplacian φ x + φ x = 0) ∧
      Tendsto φ (Filter.cocompact ℝ³) (𝓝 0) ∧
      IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2 + (1 ^ 2 : ℝ)⁻¹ * (φ x) ^ 2)
        (exteriorDomain c r none) ∧
      0 < hydrophobicEnergyOn (exteriorDomain c r none) 1 φ ∧
      particlesIntegral c r (fun x ↦ φ x * ⟪∇ φ x, particleNormal 0 1 x⟫_ℝ) = -(8 * Real.pi) := by
  intro c r φ
  have hnorm_cd : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖) ({0}ᶜ : Set ℝ³) := by
    have hns : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ 2) ({0}ᶜ : Set ℝ³) :=
      (contDiff_id.norm_sq ℝ).contDiffOn
    exact (hns.sqrt fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).congr fun x _ ↦
      (Real.sqrt_sq (norm_nonneg x)).symm
  have hφ_cd : ContDiffOn ℝ ∞ φ ({0}ᶜ : Set ℝ³) :=
    (contDiffOn_const.sub hnorm_cd).exp.div hnorm_cd fun x hx ↦ norm_ne_zero_iff.mpr hx
  have hext_sub : exteriorDomain c r none ⊆ ({0}ᶜ : Set ℝ³) := fun x hx h0 ↦ by
    rw [exteriorDomain_def, shellInterior_none, Set.mem_sdiff, Set.mem_iUnion] at hx
    rw [Set.mem_singleton_iff] at h0
    exact hx.2 ⟨0, by simp [c, r, h0]⟩
  have hext_mem : ∀ {x : ℝ³}, x ∈ exteriorDomain c r none → 1 < ‖x‖ := fun hx ↦ by
    rw [exteriorDomain_def, shellInterior_none, Set.mem_sdiff, Set.mem_iUnion] at hx
    by_contra hle
    exact hx.2 ⟨0, by simpa [c, r, Metric.mem_closedBall, dist_zero_right] using hle⟩
  have hgrad : ∀ {x : ℝ³}, x ≠ 0 →
      ∇ φ x = (-(Real.exp (1 - ‖x‖) * (‖x‖ + 1) / ‖x‖ ^ 3)) • x := fun {x} hx ↦ by
    have hinv : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ))
        ((-1 * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x) x :=
      TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hx
    have hnorm : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have hn := TauCeti.hasFDerivAt_norm_rpow_of_ne 1 hx
      refine (hn.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Real.rpow_one ‖y‖).symm)).congr_fderiv ?_
      ext w; simp [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hexp : HasFDerivAt (fun y : ℝ³ ↦ Real.exp (1 - ‖y‖))
        ((-Real.exp (1 - ‖x‖) * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have hs := (Real.hasDerivAt_exp (1 - ‖x‖)).comp_hasFDerivAt x
        ((hasFDerivAt_const (1 : ℝ) x).sub hnorm)
      refine hs.congr_fderiv ?_
      ext w; simp; ring
    have hprod := hexp.mul hinv
    have heq : ((fun y : ℝ³ ↦ Real.exp (1 - ‖y‖)) * fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ)) = φ :=
      funext fun y ↦ by simp [φ, Real.rpow_neg_one, div_eq_mul_inv]
    rw [heq] at hprod
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hprod.congr_fderiv ?_)).gradient
    ext w
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hr3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
    simp only [add_apply, smul_apply, innerSL_apply_apply, toDual_apply_apply, smul_eq_mul,
      real_inner_smul_left, Real.rpow_neg_one, show (-1 : ℝ) - 2 = -3 by norm_num, hr3]
    field_simp [hxpos.ne']; ring
  have hpde : ∀ x ∈ exteriorDomain c r none, -(1 ^ 2 : ℝ) * Laplacian.laplacian φ x + φ x = 0 := by
    intro x hx
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans (hext_mem hx)
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
    have hn : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have h1 := TauCeti.hasFDerivAt_norm_rpow_of_ne 1 hx0
      refine (h1.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Real.rpow_one _).symm)).congr_fderiv ?_
      ext w; simp [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hexp : HasFDerivAt (fun y : ℝ³ ↦ Real.exp (1 - ‖y‖))
        ((-Real.exp (1 - ‖x‖) * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have hs := (Real.hasDerivAt_exp (1 - ‖x‖)).comp_hasFDerivAt x
        ((hasFDerivAt_const (1 : ℝ) x).sub hn)
      exact hs.congr_fderiv (by ext w; simp; ring)
    have hm1 := hexp.mul (hn.add_const 1)
    have hr3 := TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0
    have hsc := (hm1.mul hr3).neg
    have hgrad_at := (hsc.smul (hasFDerivAt_id x)).congr_of_eventuallyEq (f₁ := ∇ φ) (by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      rw [hgrad hy]
      simp [div_eq_mul_inv])
    have hdiv : divVec (∇ φ) x = φ x := by
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
      have hr5' : ‖x‖ ^ ((-3 : ℝ) - 2) = ‖x‖⁻¹ ^ 5 := by
        rw [show (-3 : ℝ) - 2 = -5 by norm_num]; simp
      rw [divVec_eq_sum_orthonormalBasis b, hgrad_at.fderiv, Fin.sum_univ_three]
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, hr5', φ]
      field_simp [hxpos.ne']
      linear_combination (‖x‖ ^ 2 + 3 * ‖x‖ + 3) * hsq
    rw [← divVec_gradient_eq_laplacian
      ((hφ_cd.contDiffAt (isOpen_ne.mem_nhds hx0)).of_le (by simp)), hdiv]
    ring
  have hdec : Tendsto φ (Filter.cocompact ℝ³) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ³ ↦ Real.exp 1 * Real.exp (-‖x‖)) (Filter.cocompact ℝ³) (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        (tendsto_norm_cocompact_atTop (E := ℝ³))).const_mul (Real.exp 1)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      show Real.exp (1 - ‖x‖) / ‖x‖ = Real.exp 1 * Real.exp (-‖x‖) * ‖x‖⁻¹ by
        rw [sub_eq_add_neg, Real.exp_add]; ring]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)
  have hpt : ∀ {x : ℝ³}, 1 < ‖x‖ →
      ‖∇ φ x‖ ^ 2 + (1 ^ 2 : ℝ)⁻¹ * (φ x) ^ 2 ≤
        5 * Real.exp 2 * Real.exp (-(2 * ‖x‖)) := fun {x} hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
    rw [hgrad hx0, norm_smul,
      show ‖-(Real.exp (1 - ‖x‖) * (‖x‖ + 1) / ‖x‖ ^ 3)‖ =
        Real.exp (1 - ‖x‖) * (‖x‖ + 1) / ‖x‖ ^ 3 by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]]
    have hlin : (Real.exp (1 - ‖x‖) * (‖x‖ + 1) / ‖x‖ ^ 3 * ‖x‖) ^ 2 +
        (1 ^ 2 : ℝ)⁻¹ * (Real.exp (1 - ‖x‖) / ‖x‖) ^ 2 =
        Real.exp (2 - 2 * ‖x‖) * ((‖x‖ + 1) ^ 2 / ‖x‖ ^ 4 + 1 / ‖x‖ ^ 2) := by
      rw [show (2 - 2 * ‖x‖) = (1 - ‖x‖) + (1 - ‖x‖) by ring, Real.exp_add]
      field_simp [hx0]
    have hexp : Real.exp (2 - 2 * ‖x‖) = Real.exp 2 * Real.exp (-(2 * ‖x‖)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hpoly : (‖x‖ + 1) ^ 2 / ‖x‖ ^ 4 + 1 / ‖x‖ ^ 2 ≤ 5 := by
      have h1 : (‖x‖ + 1) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith
      have h2 : (2 * ‖x‖) ^ 2 / ‖x‖ ^ 4 = 4 / ‖x‖ ^ 2 := by
        field_simp [norm_pos_iff.mpr hx0]; ring
      have h3 : 4 / ‖x‖ ^ 2 + 1 / ‖x‖ ^ 2 = 5 / ‖x‖ ^ 2 := by ring
      have h4 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      calc (‖x‖ + 1) ^ 2 / ‖x‖ ^ 4 + 1 / ‖x‖ ^ 2
          ≤ (2 * ‖x‖) ^ 2 / ‖x‖ ^ 4 + 1 / ‖x‖ ^ 2 := by gcongr
        _ = 5 / ‖x‖ ^ 2 := by rw [h2, h3]
        _ ≤ 5 / 1 := by gcongr
        _ = 5 := by norm_num
    rw [hlin, hexp]
    calc Real.exp 2 * Real.exp (-(2 * ‖x‖)) * ((‖x‖ + 1) ^ 2 / ‖x‖ ^ 4 + 1 / ‖x‖ ^ 2)
        ≤ Real.exp 2 * Real.exp (-(2 * ‖x‖)) * 5 :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 5 * Real.exp 2 * Real.exp (-(2 * ‖x‖)) := by ring
  have hint : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2 + (1 ^ 2 : ℝ)⁻¹ * (φ x) ^ 2)
      (exteriorDomain c r none) := by
    have hmeas : MeasurableSet (exteriorDomain c r none) :=
      (isOpen_exteriorDomain c r none).measurableSet
    have hcont : ContinuousOn (fun x ↦ ‖∇ φ x‖ ^ 2 + (1 ^ 2 : ℝ)⁻¹ * (φ x) ^ 2)
        (exteriorDomain c r none) := by
      have hg_cont : ContinuousOn (∇ φ) ({0}ᶜ : Set ℝ³) :=
        ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp_continuousOn
          (hφ_cd.continuousOn_fderivWithin isClosed_singleton.isOpen_compl.uniqueDiffOn
            (by simp))).congr
          fun x hx ↦ by
            change ∇ φ x = (toDual ℝ ℝ³).symm (fderivWithin ℝ φ {0}ᶜ x)
            rw [fderivWithin_eq_fderiv (isClosed_singleton.isOpen_compl.uniqueDiffOn x hx)
              ((hφ_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt
                (by simp))]
            rfl
      exact ((hg_cont.mono hext_sub).norm.pow 2).add
        (continuousOn_const.mul ((hφ_cd.continuousOn.mono hext_sub).pow 2))
    refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure ℝ³)
      (by norm_num : (0 : ℝ) < 2)).const_mul (5 * Real.exp 2)).integrableOn.mono'
      (hcont.aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hpt (hext_mem hx)).trans_eq (by ring)
  have hE_pos : 0 < hydrophobicEnergyOn (exteriorDomain c r none) 1 φ := by
    rw [hydrophobicEnergyOn_def, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ by positivity) hint]
    have hsub : annulusDomain 1 2 ⊆ Function.support
        (fun x ↦ ‖∇ φ x‖ ^ 2 + (1 ^ 2 : ℝ)⁻¹ * (φ x) ^ 2) ∩ exteriorDomain c r none := by
      intro x hx
      rw [annulusDomain_def, Set.mem_ofPred_eq] at hx
      have hxext : x ∈ exteriorDomain c r none := by
        rw [exteriorDomain_def, shellInterior_none, Set.mem_sdiff, Set.mem_iUnion]
        exact ⟨Set.mem_univ _, fun ⟨i, hi⟩ ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hi
          have : ‖x‖ ≤ 1 := by simpa [c, r] using hi
          linarith [hx.1]⟩
      refine ⟨?_, hxext⟩
      rw [Function.mem_support]
      have hφx : 0 < φ x := div_pos (Real.exp_pos _) (zero_lt_one.trans hx.1)
      positivity
    have hmeas_pos : 0 < volume (annulusDomain 1 2) :=
      (isOpen_annulusDomain 1 2).measure_pos volume ⟨(3 / 2 : ℝ) • e0, by
        rw [annulusDomain_def, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by norm_num),
          norm_e0, mul_one]
        norm_num⟩
    exact hmeas_pos.trans_le (measure_mono hsub)
  have hbdry : particlesIntegral c r (fun x ↦ φ x * ⟪∇ φ x, particleNormal 0 1 x⟫_ℝ) =
      -(8 * Real.pi) := by
    rw [particlesIntegral_def, Fin.sum_univ_one]
    have hcon : sphereIntegral (c 0) (r 0) (fun x ↦ φ x * ⟪∇ φ x, particleNormal 0 1 x⟫_ℝ) =
        sphereIntegral 0 1 (fun _ ↦ (-2 : ℝ)) := by
      rw [sphereIntegral_def, sphereIntegral_def]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hzn : ‖(z : ℝ³)‖ = 1 := norm_eq_of_mem_sphere z
      have hz0 : (z : ℝ³) ≠ 0 := norm_pos_iff.mp (hzn.symm ▸ zero_lt_one)
      simp only [c, r, zero_add, one_smul, φ, particleNormal_def, sub_zero, inv_one, hzn,
        sub_self, Real.exp_zero, div_one, hgrad hz0, real_inner_smul_left,
        real_inner_self_eq_norm_sq, one_pow]
      norm_num
    rw [hcon, sphereIntegral_const]
    simp; ring
  exact ⟨(hφ_cd.mono hext_sub).of_le (by simp), hpde, hdec, hint, hE_pos, hbdry⟩

/-- Written BIE system from `Bipolar.tex:73-74`. -/
def IsBipolarBIEWrittenEq73_74 {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) : Prop :=
  ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
    let ν := particleNormal (c k) (r k) x
    ((particlesSL lam c r ψ x - particlesSL 0 c r ψ x) +
        (particlesDL lam c r μ x - particlesDL 0 c r μ x) + μ x - (EField x - Q x) = 0) ∧
      ((particlesSL' lam c r ψ x ν - particlesSL' 0 c r ψ x ν) +
          (particlesHadDL' lam c r μ k x - particlesHadDL' 0 c r μ k x) -
          (1 / 2 : ℝ) * ψ x - (ε / 2) * ψ x - (fderiv ℝ EField x ν - ε * fderiv ℝ Q x ν) = 0)

theorem isBipolarBIEWrittenEq73_74_def {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) :
    IsBipolarBIEWrittenEq73_74 lam ε c r Q EField ψ μ =
      (∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        ((particlesSL lam c r ψ x - particlesSL 0 c r ψ x) +
            (particlesDL lam c r μ x - particlesDL 0 c r μ x) + μ x - (EField x - Q x) = 0) ∧
          ((particlesSL' lam c r ψ x ν - particlesSL' 0 c r ψ x ν) +
              (particlesHadDL' lam c r μ k x - particlesHadDL' 0 c r μ k x) -
              (1 / 2 : ℝ) * ψ x - (ε / 2) * ψ x -
              (fderiv ℝ EField x ν - ε * fderiv ℝ Q x ν) = 0)) := by
  rw [IsBipolarBIEWrittenEq73_74]

@[simp]
theorem isBipolarBIEWrittenEq73_74_iff {M : ℕ} {lam ε : ℝ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {Q EField ψ μ : ℝ³ → ℝ} :
    IsBipolarBIEWrittenEq73_74 lam ε c r Q EField ψ μ ↔
      ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        ((particlesSL lam c r ψ x - particlesSL 0 c r ψ x) +
            (particlesDL lam c r μ x - particlesDL 0 c r μ x) + μ x - (EField x - Q x) = 0) ∧
          ((particlesSL' lam c r ψ x ν - particlesSL' 0 c r ψ x ν) +
              (particlesHadDL' lam c r μ k x - particlesHadDL' 0 c r μ k x) -
              (1 / 2 : ℝ) * ψ x - (ε / 2) * ψ x -
              (fderiv ℝ EField x ν - ε * fderiv ℝ Q x ν) = 0) := by
  rw [isBipolarBIEWrittenEq73_74_def]

/-- Written matrix BIE system from `Bipolar.tex:90-91` (`eq:BIEbimetallic`). -/
def IsBipolarBIEWrittenEq90_91 {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) : Prop :=
  ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
    let ν := particleNormal (c k) (r k) x
    (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
        (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = EField x - Q x) ∧
      ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
          (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν - ε * particlesSL' 0 c r ψ x ν) =
        ε * (fderiv ℝ EField x ν - fderiv ℝ Q x ν))

theorem isBipolarBIEWrittenEq90_91_def {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) :
    IsBipolarBIEWrittenEq90_91 lam ε c r Q EField ψ μ =
      (∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
            (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = EField x - Q x) ∧
          ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
              (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν -
                ε * particlesSL' 0 c r ψ x ν) =
            ε * (fderiv ℝ EField x ν - fderiv ℝ Q x ν))) := by
  rw [IsBipolarBIEWrittenEq90_91]

@[simp]
theorem isBipolarBIEWrittenEq90_91_iff {M : ℕ} {lam ε : ℝ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {Q EField ψ μ : ℝ³ → ℝ} :
    IsBipolarBIEWrittenEq90_91 lam ε c r Q EField ψ μ ↔
      ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
            (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = EField x - Q x) ∧
          ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
              (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν -
                ε * particlesSL' 0 c r ψ x ν) =
            ε * (fderiv ℝ EField x ν - fderiv ℝ Q x ν)) := by
  rw [isBipolarBIEWrittenEq90_91_def]

/-- Counterexample to `Bipolar.tex:73-74` and `Bipolar.tex:90-91`:
1. With `μ = 1, ψ = 0, E = 0` and quadratic `Q` solving both written BIE systems, `bipolarPotential`
   fails `[[\phi]]_Γ = 0` (`¬ IsBipolarTransmissionBVP`).
2. With `μ = 0, ψ = 0`, `ℰ = sphereSL 1 0 5 1`, and quadratic `Q` solving
   `IsBipolarBIEWrittenEq90_91`, `bipolarPotential` fails `[[ε ∂_ν φ]]_Γ = 0`
   (`¬ IsBipolarTransmissionBVP`) due to the erroneous `ε ∂_ν ℰ` term on row 2 of `(91)`. -/
theorem bipolar_written_BIE_counterexamples :
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    let Q0 : ℝ := 1 + dlRad 0 1 1 - dlRad 0 0 1
    let Q2 : ℝ :=
      (particlesHadDL' 1 c r (fun _ ↦ 1) 0 e₀ - particlesHadDL' 0 c r (fun _ ↦ 1) 0 e₀) / 4
    let Q_a : ℝ³ → ℝ := fun x ↦ -Q0 - Q2 * (‖x‖ ^ 2 - 1)
    let E_b : ℝ³ → ℝ := sphereSL 1 0 5 (fun _ ↦ 1)
    let c0 : ℝ := E_b e₀
    let c2 : ℝ := fderiv ℝ E_b e₀ e₀ / 2
    let Q_b : ℝ³ → ℝ := fun x ↦ c0 + c2 * (‖x‖ ^ 2 - 1)
    (IsBipolarBIEWrittenEq73_74 1 2 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      IsBipolarBIEWrittenEq90_91 1 2 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ IsBipolarTransmissionBVP c r 5 1 2 (fun _ ↦ -(12 * Q2))
        (bipolarPotential 1 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1))) ∧
      (IsBipolarBIEWrittenEq90_91 1 2 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0) ∧
        ¬ IsBipolarTransmissionBVP c r 5 1 2 (fun _ ↦ 12 * c2)
          (bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0))) := by
  intro c r e₀ Q0 Q2 Q_a E_b c0 c2 Q_b
  obtain ⟨hQ0_pos, _, _, _⟩ := witness_bipolarBIE_joint
  have hQ0_ne : Q0 ≠ 0 := hQ0_pos.ne'
  have h73 : IsBipolarBIEWrittenEq73_74 1 2 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [isBipolarBIEWrittenEq73_74_iff]
    intro k x hx
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [particleSurface_def, Metric.mem_sphere, dist_zero_right] at hx
    have hx1 : ‖x‖ = 1 := by simpa [r] using hx
    let u : S² := ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩
    have hc0 : c 0 = 0 := rfl
    have hr0 : r 0 = 1 := rfl
    have hxu : x = (u : ℝ³) := rfl
    have hν : particleNormal (c 0) (r 0) x = x := by
      rw [hc0, hr0, particleNormal_def, sub_zero, inv_one, one_smul]
    have hdl1 : particlesDL 1 c r (fun _ ↦ 1) x = dlRad 0 1 1 := by
      rw [particlesDL_def, Fin.sum_univ_one, hc0, hr0, hxu, ← unitDL_def,
        unitDL_const_one_eq 1 1 zero_le_one u, one_mul]
    have hdl0 : particlesDL 0 c r (fun _ ↦ 1) x = dlRad 0 0 1 := by
      rw [particlesDL_def, Fin.sum_univ_one, hc0, hr0, hxu, ← unitDL_def,
        unitDL_const_one_eq 0 1 le_rfl u, one_mul]
    have hQa : Q_a x = -Q0 := by
      dsimp [Q_a]; rw [hx1]; ring
    have hQa_fd : fderiv ℝ Q_a x x = -(2 * Q2) := by
      have hrew : Q_a = fun y ↦ -Q0 + (-Q2) * (‖y‖ ^ 2 - 1) := by ext y; simp [Q_a]; ring
      rw [hrew, quadraticRadial_fderiv_self (-Q0) (-Q2) x, hx1]; ring
    have hhad0 := particlesHadDL'_unit_zero_const_one u
    have hhad0_e0 : particlesHadDL' 0 c r (fun _ ↦ 1) 0 e₀ = 0 :=
      particlesHadDL'_unit_zero_const_one u0
    have hhad1 := particlesHadDL'_unit_one_const_one u
    have hsl0 : ∀ lam : ℝ, particlesSL lam c r (fun _ ↦ 0) x = 0 := fun lam ↦ by
      simp [particlesSL_def, sphereSL_def, sphereIntegral_def]
    have hsl'0 : ∀ lam : ℝ, particlesSL' lam c r (fun _ ↦ 0) x x = 0 := fun lam ↦ by
      simp [particlesSL'_def, sphereSL'_def, sphereIntegral_def]
    dsimp only
    rw [hν, hsl0 1, hsl0 0, hsl'0 1, hsl'0 0, hdl1, hdl0, hQa, hQa_fd]
    rw [show particlesHadDL' 1 c r (fun _ ↦ 1) 0 x =
        particlesHadDL' 1 c r (fun _ ↦ 1) 0 e₀ from hhad1,
      show particlesHadDL' 0 c r (fun _ ↦ 1) 0 x = 0 from hhad0,
      show fderiv ℝ (0 : ℝ³ → ℝ) x = 0 from (hasFDerivAt_const (0 : ℝ) x).fderiv]
    dsimp [Q0, Q2]; rw [hhad0_e0]; constructor <;> simp <;> ring
  have h90_a : IsBipolarBIEWrittenEq90_91 1 2 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [isBipolarBIEWrittenEq90_91_iff]
    intro k x hx
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have hk := (isBipolarBIEWrittenEq73_74_iff.mp h73) 0 x hx
    let u : S² :=
      ⟨x, by simpa [particleSurface_def, Metric.mem_sphere, dist_zero_right, c, r] using hx⟩
    have hhad0 : particlesHadDL' 0 c r (fun _ ↦ 1) 0 x = 0 :=
      particlesHadDL'_unit_zero_const_one u
    dsimp only at hk ⊢
    rw [hhad0] at hk ⊢
    simp [particlesSL'_def, sphereSL'_def, sphereIntegral_def] at hk ⊢
    constructor <;> linarith [hk.1, hk.2]
  have hnot_a : ¬ IsBipolarTransmissionBVP c r 5 1 2 (fun _ ↦ -(12 * Q2))
      (bipolarPotential 1 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1)) := by
    intro hbvp
    obtain ⟨v, hv_gt, hv_lt⟩ := (isBipolarTransmissionBVP_iff.mp hbvp).2.2.1 0 u0
    have hev_gt : (fun t : ℝ ↦ bipolarPotential 1 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1)
        (0 + (t * 1) • (u0 : ℝ³))) =ᶠ[𝓝[>] 1] fun t ↦ dlRad 0 1 t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have hout : 0 + (t * 1) • (u0 : ℝ³) ∉ unionInteriors c r := by
        rw [unionInteriors_def, Set.mem_iUnion]; rintro ⟨i, hi⟩
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [particleInterior_def, Metric.mem_ball, dist_zero_right, zero_add, mul_one,
          norm_smul, Real.norm_of_nonneg (zero_lt_one.trans ht).le, norm_eq_of_mem_sphere u0,
          mul_one] at hi
        dsimp [r] at hi; linarith
      rw [bipolarPotential_eq_exterior _ _ _ _ _ _ _ hout, zero_add, mul_one]
      have hsl0 : particlesSL 1 c r (fun _ ↦ 0) (t • (u0 : ℝ³)) = 0 := by
        simp [particlesSL_def, sphereSL_def, sphereIntegral_def]
      rw [hsl0, zero_add, Pi.zero_apply, add_zero, particlesDL_def, Fin.sum_univ_one]
      have hc0 : c 0 = 0 := rfl
      have hr0 : r 0 = 1 := rfl
      rw [hc0, hr0, ← unitDL_def, unitDL_const_eq 1 1 (zero_lt_one.trans ht).le ht.ne' u0, one_mul]
    have hev_lt : (fun t : ℝ ↦ bipolarPotential 1 c r Q_a 0 (fun _ ↦ 0) (fun _ ↦ 1)
        (0 + (t * 1) • (u0 : ℝ³))) =ᶠ[𝓝[<] 1] fun t ↦ dlRad 0 0 t + Q_a (t • (u0 : ℝ³)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have hin : 0 + (t * 1) • (u0 : ℝ³) ∈ unionInteriors c r := by
        rw [unionInteriors_def, Set.mem_iUnion]; refine ⟨0, ?_⟩
        rw [particleInterior_def, Metric.mem_ball, dist_zero_right, zero_add, mul_one,
          norm_smul, Real.norm_of_nonneg ht.1.le, norm_eq_of_mem_sphere u0, mul_one]
        exact ht.2
      rw [bipolarPotential_eq_interior _ _ _ _ _ _ _ hin, zero_add, mul_one]
      have hsl0 : particlesSL 0 c r (fun _ ↦ 0) (t • (u0 : ℝ³)) = 0 := by
        simp [particlesSL_def, sphereSL_def, sphereIntegral_def]
      rw [hsl0, zero_add, particlesDL_def, Fin.sum_univ_one]
      have hc0 : c 0 = 0 := rfl
      have hr0 : r 0 = 1 := rfl
      rw [hc0, hr0, ← unitDL_def, unitDL_const_eq 0 1 ht.1.le ht.2.ne u0, one_mul]
    have hl_gt := tendsto_nhds_unique (hv_gt.congr' hev_gt) (tendsto_dlRad_nhdsGT 0 zero_le_one)
    have hQa_cont : Tendsto (fun t : ℝ ↦ Q_a (t • (u0 : ℝ³))) (𝓝[<] 1) (𝓝 (-Q0)) := by
      have hc : Continuous fun t : ℝ ↦ Q_a (t • (u0 : ℝ³)) :=
        (continuous_const.sub (continuous_const.mul
          ((continuous_norm.pow 2).sub continuous_const))).comp
          (continuous_id.smul continuous_const)
      have hv1 : Q_a ((1 : ℝ) • (u0 : ℝ³)) = -Q0 := by
        simp [Q_a, norm_eq_of_mem_sphere u0]
      exact (hv1 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hl_lt := tendsto_nhds_unique (hv_lt.congr' hev_lt)
      ((tendsto_dlRad_nhdsLT 0 le_rfl).add hQa_cont)
    have hjump : 2 * Q0 = 0 := by
      have : dlRad 0 1 1 + 1 / 2 = dlRad 0 0 1 - 1 / 2 + -Q0 := hl_gt.symm.trans hl_lt
      dsimp [Q0] at *; linarith
    exact hQ0_ne (by linarith)
  have hEb_radial : ∀ {x : ℝ³}, ‖x‖ < 5 → E_b x = 5 * slRad 0 5 (‖x‖ / 5) := fun {x} hx ↦ by
    have h5 : (0 : ℝ) < 5 := by norm_num
    have hsc := sphereSL_scaling 1 h5 (fun _ ↦ (1 : ℝ)) x
    dsimp [E_b]; rw [hsc, one_mul]
    by_cases hx0 : x = 0
    · rw [hx0, smul_zero, norm_zero, zero_div]
      have hz : (0 : ℝ³) = (0 : ℝ) • (u0 : ℝ³) := (zero_smul ℝ _).symm
      calc 5 * unitSL 5 (fun _ ↦ 1) 0
          = 5 * unitSL 5 (fun _ ↦ 1) ((0 : ℝ) • (u0 : ℝ³)) := by rw [← hz]
        _ = 5 * (1 * slRad 0 5 0) := by rw [unitSL_const_eq 5 1 le_rfl zero_ne_one u0]
        _ = 5 * slRad 0 5 0 := by ring
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : S² := ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']⟩
      have hrew : (5 : ℝ)⁻¹ • x = (‖x‖ / 5) • (u : ℝ³) := by
        simp [u, smul_smul]; congr 1; field_simp [hnx.ne']
      rw [hrew, unitSL_const_eq 5 1 (by positivity)
        ((div_lt_one (by norm_num : (0 : ℝ) < 5)).mpr hx).ne, one_mul]
  have hc2_pos : 0 < c2 := by
    have hev : (fun t : ℝ ↦ E_b (t • e₀)) =ᶠ[𝓝 1] fun t ↦ 5 * slRad 0 5 (t / 5) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)] with
        t ht
      have hnorm : ‖t • e₀‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      have hlt : ‖t • e₀‖ < 5 := by rw [hnorm]; exact ht.2
      rw [hEb_radial hlt, hnorm]
    have hcd : ContDiffAt ℝ 1 E_b e₀ := by
      have he0_not : e₀ ∉ Metric.sphere (0 : ℝ³) 5 := by
        rw [Metric.mem_sphere, dist_zero_right, show ‖e₀‖ = 1 by simp [e₀]]; norm_num
      exact ((contDiffOn_sphereSL 1 0 (by norm_num) continuousOn_const).contDiffAt
        (isClosed_sphere.isOpen_compl.mem_nhds he0_not)).of_le (by simp)
    have hγ : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const e₀
    have hfd_e : HasFDerivAt E_b (fderiv ℝ E_b ((1 : ℝ) • e₀)) ((1 : ℝ) • e₀) := by
      simpa using (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (hfd_e.comp_hasDerivAt (1 : ℝ) hγ).deriv
    have hceq := hev.deriv_eq
    have hd_ray : fderiv ℝ E_b e₀ e₀ = deriv (fun t : ℝ ↦ 5 * slRad 0 5 (t / 5)) 1 := by
      change deriv (fun t : ℝ ↦ E_b (t • e₀)) 1 = fderiv ℝ E_b ((1 : ℝ) • e₀) e₀ at hcomp
      rw [one_smul] at hcomp
      exact hcomp.symm.trans hceq
    have hlin : (fun t : ℝ ↦ 5 * slRad 0 5 (t / 5)) =ᶠ[𝓝 1]
        fun t ↦ (2 * 5 * modSphBesselK 0 5 / Real.pi) * (5 * modSphBesselI 0 t) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)] with
        t ht
      rw [slRad_eq_inner 0 (by norm_num : (0 : ℝ) < 5)
        ⟨div_pos ht.1 (by norm_num), by linarith [ht.2]⟩]
      have hmul : 5 * (t / 5) = t := by ring
      rw [hmul]; ring
    have hd_i : HasDerivAt (fun t : ℝ ↦ (2 * 5 * modSphBesselK 0 5 / Real.pi) *
        (5 * modSphBesselI 0 t))
        ((2 * 5 * modSphBesselK 0 5 / Real.pi) * (5 * deriv (modSphBesselI 0) 1)) 1 :=
      ((differentiableAt_modSphBesselI 0 zero_lt_one).hasDerivAt.const_mul 5).const_mul _
    rw [show c2 = fderiv ℝ E_b e₀ e₀ / 2 from rfl, hd_ray, (hd_i.congr_of_eventuallyEq hlin).deriv]
    exact half_pos (mul_pos (div_pos (mul_pos (mul_pos two_pos (by norm_num))
      (modSphBesselK_pos 0 (by norm_num))) Real.pi_pos)
      (mul_pos (by norm_num) deriv_modSphBesselI_zero_one_pos))
  have hEb_sphere : ∀ x ∈ Metric.sphere (0 : ℝ³) 1, E_b x = c0 ∧ fderiv ℝ E_b x x = 2 * c2 := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx_val : E_b x = 5 * slRad 0 5 (1 / 5) := by rw [hEb_radial (by linarith), hx]
    have he0_val : c0 = 5 * slRad 0 5 (1 / 5) := by
      dsimp [c0]
      have henorm : ‖e₀‖ = 1 := by simp [e₀]
      rw [hEb_radial (by rw [henorm]; norm_num), henorm]
    refine ⟨hx_val.trans he0_val.symm, ?_⟩
    have hx_not : x ∉ Metric.sphere (0 : ℝ³) 5 := by
      rw [Metric.mem_sphere, dist_zero_right, hx]; norm_num
    have he0_not : e₀ ∉ Metric.sphere (0 : ℝ³) 5 := by
      rw [Metric.mem_sphere, dist_zero_right, show ‖e₀‖ = 1 by simp [e₀]]; norm_num
    have hcd_x : ContDiffAt ℝ 1 E_b x :=
      ((contDiffOn_sphereSL 1 0 (by norm_num) continuousOn_const).contDiffAt
        (isClosed_sphere.isOpen_compl.mem_nhds hx_not)).of_le (by simp)
    have hcd_e : ContDiffAt ℝ 1 E_b e₀ :=
      ((contDiffOn_sphereSL 1 0 (by norm_num) continuousOn_const).contDiffAt
        (isClosed_sphere.isOpen_compl.mem_nhds he0_not)).of_le (by simp)
    have hev_x : (fun t : ℝ ↦ E_b (t • x)) =ᶠ[𝓝 1] fun t ↦ 5 * slRad 0 5 (t / 5) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)] with
        t ht
      have hnorm : ‖t • x‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, hx, mul_one]
      have hlt : ‖t • x‖ < 5 := by rw [hnorm]; exact ht.2
      rw [hEb_radial hlt, hnorm]
    have hev_e : (fun t : ℝ ↦ E_b (t • e₀)) =ᶠ[𝓝 1] fun t ↦ 5 * slRad 0 5 (t / 5) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)] with
        t ht
      have hnorm : ‖t • e₀‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      have hlt : ‖t • e₀‖ < 5 := by rw [hnorm]; exact ht.2
      rw [hEb_radial hlt, hnorm]
    have hγx : HasDerivAt (fun t : ℝ ↦ t • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hdx : HasFDerivAt E_b (fderiv ℝ E_b ((1 : ℝ) • x)) ((1 : ℝ) • x) := by
      simpa using (hcd_x.differentiableAt (by norm_num)).hasFDerivAt
    have hx_comp := (hdx.comp_hasDerivAt (1 : ℝ) hγx).deriv
    have hγe : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const e₀
    have hde : HasFDerivAt E_b (fderiv ℝ E_b ((1 : ℝ) • e₀)) ((1 : ℝ) • e₀) := by
      simpa using (hcd_e.differentiableAt (by norm_num)).hasFDerivAt
    have he_comp := (hde.comp_hasDerivAt (1 : ℝ) hγe).deriv
    have hx_der : fderiv ℝ E_b x x = deriv (fun t : ℝ ↦ 5 * slRad 0 5 (t / 5)) 1 := by
      change deriv (fun t : ℝ ↦ E_b (t • x)) 1 = fderiv ℝ E_b ((1 : ℝ) • x) x at hx_comp
      rw [one_smul] at hx_comp
      exact hx_comp.symm.trans hev_x.deriv_eq
    have he_der : fderiv ℝ E_b e₀ e₀ = deriv (fun t : ℝ ↦ 5 * slRad 0 5 (t / 5)) 1 := by
      change deriv (fun t : ℝ ↦ E_b (t • e₀)) 1 = fderiv ℝ E_b ((1 : ℝ) • e₀) e₀ at he_comp
      rw [one_smul] at he_comp
      exact he_comp.symm.trans hev_e.deriv_eq
    rw [hx_der, ← he_der]; dsimp [c2]; ring
  have h90_b : IsBipolarBIEWrittenEq90_91 1 2 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isBipolarBIEWrittenEq90_91_iff]
    intro k x hx
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [particleSurface_def, Metric.mem_sphere, dist_zero_right] at hx
    have hc0 : c 0 = 0 := rfl
    have hr0 : r 0 = 1 := rfl
    have hnorm : ‖x‖ = 1 := by simpa [r] using hx
    have hν : particleNormal (c 0) (r 0) x = x := by
      rw [hc0, hr0, particleNormal_def, sub_zero, inv_one, one_smul]
    obtain ⟨hE_eq, hE_fd⟩ :=
      hEb_sphere x (by simpa [Metric.mem_sphere, dist_zero_right] using hnorm)
    have hQb_val : Q_b x = c0 := by simp [Q_b, hnorm]
    have hQb_fd : fderiv ℝ Q_b x x = 2 * c2 := by
      dsimp [Q_b]; rw [quadraticRadial_fderiv_self c0 c2 x, hnorm]; ring
    dsimp only
    rw [hν, hE_eq, hE_fd, hQb_val, hQb_fd, particlesHadDL'_zero, particlesHadDL'_zero]
    simp [particlesSL_def, particlesDL_def, particlesSL'_def, sphereSL_def, sphereDL_def,
      sphereSL'_def, sphereIntegral_def]
  have hnot_b : ¬ IsBipolarTransmissionBVP c r 5 1 2 (fun _ ↦ 12 * c2)
      (bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0)) := by
    intro hbvp
    obtain ⟨q, hq_gt, hq_lt⟩ := (isBipolarTransmissionBVP_iff.mp hbvp).2.2.2 0 u0
    have hev_gt : (fun t : ℝ ↦ fderiv ℝ (bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0))
        (0 + (t * 1) • (u0 : ℝ³)) (u0 : ℝ³)) =ᶠ[𝓝[>] 1]
        fun t ↦ fderiv ℝ E_b (t • (u0 : ℝ³)) (u0 : ℝ³) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 5)] with t ht
      have hloc : bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0) =ᶠ[𝓝 (t • (u0 : ℝ³))]
          E_b := by
        have hball : t • (u0 : ℝ³) ∈ {z : ℝ³ | 1 < ‖z‖} := by
          rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans ht.1).le,
            norm_eq_of_mem_sphere u0, mul_one]
          exact ht.1
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hball] with z hz
        have hz_out : z ∉ unionInteriors c r := by
          rw [unionInteriors_def, Set.mem_iUnion]; rintro ⟨i, hi⟩
          have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          rw [particleInterior_def, Metric.mem_ball, dist_zero_right] at hi
          dsimp [r] at hi; linarith [Set.mem_ofPred_eq.mp hz]
        rw [bipolarPotential_eq_exterior _ _ _ _ _ _ _ hz_out]
        simp [particlesSL_def, particlesDL_def, sphereSL_def, sphereDL_def, sphereIntegral_def]
      rw [zero_add, mul_one, hloc.fderiv_eq]
    have hphi_lt : (fun t : ℝ ↦ fderiv ℝ (bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0))
        (0 + (t * 1) • (u0 : ℝ³)) (u0 : ℝ³)) =ᶠ[𝓝[<] 1]
        fun t ↦ fderiv ℝ Q_b (t • (u0 : ℝ³)) (u0 : ℝ³) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have hball : t • (u0 : ℝ³) ∈ Metric.ball (0 : ℝ³) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
          norm_eq_of_mem_sphere u0, mul_one]
        exact ht.2
      have hloc : bipolarPotential 1 c r Q_b E_b (fun _ ↦ 0) (fun _ ↦ 0) =ᶠ[𝓝 (t • (u0 : ℝ³))]
          Q_b := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
        have hz_in : z ∈ unionInteriors c r := by
          rw [unionInteriors_def, Set.mem_iUnion]
          exact ⟨0, by rw [particleInterior_def]; exact hz⟩
        rw [bipolarPotential_eq_interior _ _ _ _ _ _ _ hz_in]
        simp [particlesSL_def, particlesDL_def, sphereSL_def, sphereDL_def, sphereIntegral_def]
      rw [zero_add, mul_one, hloc.fderiv_eq]
    have hE_cont : Tendsto (fun t : ℝ ↦ fderiv ℝ E_b (t • (u0 : ℝ³)) (u0 : ℝ³)) (𝓝[>] 1)
        (𝓝 (2 * c2)) := by
      have he0_not : (u0 : ℝ³) ∉ Metric.sphere (0 : ℝ³) 5 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_eq_of_mem_sphere u0]; norm_num
      have hcd : ContDiffAt ℝ 1 E_b (u0 : ℝ³) :=
        ((contDiffOn_sphereSL 1 0 (by norm_num) continuousOn_const).contDiffAt
          (isClosed_sphere.isOpen_compl.mem_nhds he0_not)).of_le (by simp)
      have hfd_c0 : ContinuousAt (fderiv ℝ E_b) ((1 : ℝ) • (u0 : ℝ³)) := by
        simpa using (hcd.fderiv_right (m := 0) le_rfl).continuousAt
      have hfd_c : ContinuousAt (fun t : ℝ ↦ fderiv ℝ E_b (t • (u0 : ℝ³)) (u0 : ℝ³)) 1 :=
        (hfd_c0.comp_of_eq (continuousAt_id.smul continuousAt_const) rfl).clm_apply
          continuousAt_const
      have hval := (hEb_sphere (u0 : ℝ³) u0.2).2
      have htend : Tendsto (fun t : ℝ ↦ fderiv ℝ E_b (t • (u0 : ℝ³)) (u0 : ℝ³)) (𝓝 1)
          (𝓝 (fderiv ℝ E_b (u0 : ℝ³) (u0 : ℝ³))) := by
        simpa using hfd_c.tendsto
      rw [← hval]
      exact htend.mono_left nhdsWithin_le_nhds
    have hQ_cont : Tendsto (fun t : ℝ ↦ fderiv ℝ Q_b (t • (u0 : ℝ³)) (u0 : ℝ³)) (𝓝[<] 1)
        (𝓝 (2 * c2)) := by
      have hcd : ContDiff ℝ ∞ Q_b :=
        contDiff_const.add (contDiff_const.mul ((contDiff_id.norm_sq ℝ).sub contDiff_const))
      have hfd_c0 : ContinuousAt (fderiv ℝ Q_b) ((1 : ℝ) • (u0 : ℝ³)) := by
        simpa using ((hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.fderiv_right (m := 0)
          le_rfl).continuousAt
      have hfd_c : ContinuousAt (fun t : ℝ ↦ fderiv ℝ Q_b (t • (u0 : ℝ³)) (u0 : ℝ³)) 1 :=
        (hfd_c0.comp_of_eq (continuousAt_id.smul continuousAt_const) rfl).clm_apply
          continuousAt_const
      have hval : fderiv ℝ Q_b (u0 : ℝ³) (u0 : ℝ³) = 2 * c2 := by
        dsimp [Q_b]
        rw [quadraticRadial_fderiv_self c0 c2 (u0 : ℝ³), norm_eq_of_mem_sphere u0]
        ring
      have htend : Tendsto (fun t : ℝ ↦ fderiv ℝ Q_b (t • (u0 : ℝ³)) (u0 : ℝ³)) (𝓝 1)
          (𝓝 (fderiv ℝ Q_b (u0 : ℝ³) (u0 : ℝ³))) := by
        simpa using hfd_c.tendsto
      rw [← hval]
      exact htend.mono_left nhdsWithin_le_nhds
    have hl_gt := tendsto_nhds_unique (hq_gt.congr' hev_gt) hE_cont
    have hl_lt := tendsto_nhds_unique (hq_lt.congr' hphi_lt) hQ_cont
    linarith [hc2_pos, hl_gt, hl_lt]
  exact ⟨⟨h73, h90_a, hnot_a⟩, h90_b, hnot_b⟩

/-- Counterexamples to `phoretic.tex:18, 102, 146`:
1. `phoretic.tex:18` asserts `∫_{Γ_∞} A_∞ = ∑ ∫_{Γ_k} A_k = 0`, contradicted both by Saturn
   particles (`saturnActivity_nonzero_flux`) and by `witness_phoretic_and_saturn_joint`.
2. `phoretic.tex:146` sets `A_∞ = +(4π R_∞²)⁻¹ ∑ ∫_{Γ_k} A_k`, opposite in sign to
   `phoretic_annulus_compatibility` (`∫_{Γ_∞} A_∞ + ∑ ∫_{Γ_k} A_k = 0`) under particle-outward `ν`.
3. `phoretic.tex:102` (`eq:forcetorqueconstraints`) writes `μ × (x - c_k)`, opposite in sign to
   `(x - c_k) × μ` (`phoretic.tex:37, 94`). -/
theorem phoretic_written_errata_counterexamples :
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    let AInf_pos : ℝ := (4 * Real.pi * 4 ^ 2)⁻¹ * sphereIntegral 0 1 (fun _ ↦ (1 : ℝ))
    (sphereIntegral 0 1 (fun x : ℝ³ ↦ saturnActivity 1 (Real.arccos (x 2 / 1))) = 8 * Real.pi / 3 ∧
      sphereIntegral 0 1 (fun x : ℝ³ ↦ saturnActivity 1 (Real.arccos (x 2 / 1))) ≠ 0) ∧
      (sphereIntegral 0 4 (fun _ ↦ AInf_pos) + sphereIntegral 0 1 (fun _ ↦ (1 : ℝ)) =
        8 * Real.pi ∧
        sphereIntegral 0 4 (fun _ ↦ AInf_pos) + sphereIntegral 0 1 (fun _ ↦ (1 : ℝ)) ≠ 0) ∧
      (sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x 1 • e₀) (x - 0)) =
          WithLp.toLp 2 ![0, 0, (4 * Real.pi / 3 : ℝ)] ∧
        sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x 1 • e₀) (x - 0)) ≠
          sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x - 0) (x 1 • e₀))) := by
  intro e₀ AInf_pos
  have hsat := sphereIntegral_saturnActivity 1 one_pos
  simp only [one_pow, mul_one] at hsat
  have hsat_ne : sphereIntegral 0 1 (fun x : ℝ³ ↦ saturnActivity 1 (Real.arccos (x 2 / 1))) ≠ 0 :=
    saturnActivity_nonzero_flux one_ne_zero one_pos
  have hA_val : AInf_pos = 1 / 16 := by
    dsimp [AInf_pos]
    rw [sphereIntegral_const, one_pow, mul_one, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hsum : sphereIntegral 0 4 (fun _ ↦ AInf_pos) + sphereIntegral 0 1 (fun _ ↦ (1 : ℝ)) =
      8 * Real.pi := by
    rw [hA_val, sphereIntegral_const, sphereIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  have hcross_val : sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x 1 • e₀) (x - 0)) =
      WithLp.toLp 2 ![0, 0, (4 * Real.pi / 3 : ℝ)] := by
    have heq : (fun z : S² ↦ cross3 ((z : ℝ³) 1 • e₀) ((z : ℝ³) - 0)) =
        fun w : S² ↦ -(((w : ℝ³) 1 * (w : ℝ³) 2) • e1) + ((w : ℝ³) 1 ^ 2) • e2 :=
      funext fun w ↦ by
        ext i; fin_cases i <;>
          simp [InnerProductGeometry.cross3_def, crossProduct, e₀, e1, e2]; ring
    have hcont : Continuous (fun z : S² ↦ cross3 ((z : ℝ³) 1 • e₀) ((z : ℝ³) - 0)) := by
      rw [heq]; fun_prop
    have hint : Integrable (fun z : S² ↦ cross3 ((z : ℝ³) 1 • e₀) ((z : ℝ³) - 0))
        (volume : Measure ℝ³).toSphere :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcoord : ∀ i : Fin 3,
        sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x 1 • e₀) (x - 0)) i =
          ∫ θ in (0 : ℝ)..Real.pi,
            (∫ φ in (0 : ℝ)..(2 * Real.pi),
              cross3 (((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 1) • e₀)
                ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - 0) i) * Real.sin θ := fun i ↦ by
      rw [sphereIntegral_def, one_pow, one_smul]
      have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
      simpa [EuclideanSpace.proj] using
        hi.trans (SphericalHarmonic.integral_unitSphere3D_real
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint))
    ext i; fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hcoord 0]
      have h0 : ∀ θ φ : ℝ,
          cross3 (((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 1) • e₀)
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - 0) 0 = 0 := fun θ φ ↦ by
        simp [InnerProductGeometry.cross3_def, crossProduct, e₀]
      simp_rw [h0]
      simp
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hcoord 1]
      have h1 : ∀ θ φ : ℝ,
          cross3 (((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 1) • e₀)
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - 0) 1 =
              -(Real.sin θ * Real.cos θ * Real.sin φ) := fun θ φ ↦ by
        simp [InnerProductGeometry.cross3_def, crossProduct, e₀,
          SphericalHarmonic.coe_colatSpherePoint]
        ring
      have hinner : ∀ θ : ℝ,
          (∫ φ in (0 : ℝ)..(2 * Real.pi), -(Real.sin θ * Real.cos θ * Real.sin φ)) = 0 :=
        fun θ ↦ by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_sin,
            Real.cos_two_pi, Real.cos_zero]
          ring
      simp_rw [h1, hinner, zero_mul, intervalIntegral.integral_zero]
      simp
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hcoord 2]
      have h2 : ∀ θ φ : ℝ,
          cross3 (((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) 1) • e₀)
            ((SphericalHarmonic.colatSpherePoint θ φ : ℝ³) - 0) 2 =
              Real.sin θ ^ 2 * Real.sin φ ^ 2 := fun θ φ ↦ by
        simp [InnerProductGeometry.cross3_def, crossProduct, e₀,
          SphericalHarmonic.coe_colatSpherePoint]
        ring
      have hsin2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
        rw [integral_sin_sq]; norm_num
      simp_rw [h2, intervalIntegral.integral_const_mul, hsin2]
      have hrew : ∀ θ : ℝ, Real.sin θ ^ 2 * Real.pi * Real.sin θ =
          Real.pi * Real.sin θ ^ 3 := fun θ ↦ by ring
      simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_pow_three,
        Real.cos_zero, Real.cos_pi]
      simp; ring
  have hanti : sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x - 0) (x 1 • e₀)) =
      -(sphereIntegral 0 1 (fun x : ℝ³ ↦ cross3 (x 1 • e₀) (x - 0))) := by
    simp_rw [sphereIntegral_def, one_pow, one_smul, zero_add]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ext i; fin_cases i <;> simp [InnerProductGeometry.cross3_def, crossProduct] <;> ring
  refine ⟨⟨hsat, hsat_ne⟩, ⟨hsum, by rw [hsum]; positivity⟩, ⟨hcross_val, fun h ↦ ?_⟩⟩
  have hz2 := congrArg (fun v : ℝ³ ↦ v 2) h
  rw [hanti, PiLp.neg_apply, hcross_val] at hz2
  simp at hz2
  linarith [Real.pi_pos]

/-- Written `SL'_λ` kernel from `Appendix.tex:100` (with inverted overall sign). -/
def paperSL'KernelErr (lam : ℝ) (x y νx : ℝ³) : ℝ :=
  (⟪νx, x - y⟫_ℝ / (4 * Real.pi)) *
    (Real.exp (-lam * ‖x - y‖) / ‖x - y‖ ^ 2) * (1 / ‖x - y‖ + lam)

theorem paperSL'KernelErr_def (lam : ℝ) (x y νx : ℝ³) :
    paperSL'KernelErr lam x y νx =
      (⟪νx, x - y⟫_ℝ / (4 * Real.pi)) *
        (Real.exp (-lam * ‖x - y‖) / ‖x - y‖ ^ 2) * (1 / ‖x - y‖ + lam) := by
  rw [paperSL'KernelErr]

/-- Written `DL'_λ` kernel from `Appendix.tex:105-106` (with inverted overall sign). -/
def paperDL'KernelErr (lam : ℝ) (x y νx νy : ℝ³) : ℝ :=
  Real.exp (-lam * ‖x - y‖) / (4 * Real.pi) *
    (1 / ‖x - y‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖x - y‖ + 2 / ‖x - y‖ ^ 2) *
        (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ) -
      (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2) *
        (1 / ‖x - y‖ * ⟪νx, νy⟫_ℝ -
          1 / ‖x - y‖ ^ 3 * (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ)))

theorem paperDL'KernelErr_def (lam : ℝ) (x y νx νy : ℝ³) :
    paperDL'KernelErr lam x y νx νy =
      Real.exp (-lam * ‖x - y‖) / (4 * Real.pi) *
        (1 / ‖x - y‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖x - y‖ + 2 / ‖x - y‖ ^ 2) *
            (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ) -
          (lam / ‖x - y‖ + 1 / ‖x - y‖ ^ 2) *
            (1 / ‖x - y‖ * ⟪νx, νy⟫_ℝ -
              1 / ‖x - y‖ ^ 3 * (⟪νx, x - y⟫_ℝ * ⟪νy, x - y⟫_ℝ))) := by
  rw [paperDL'KernelErr]

/-- Counterexample to `Appendix.tex:100, 105-106`: written kernels are exact negatives of the
true outward normal derivatives, so the written `SL'` evaluates positive (`> 0`) where the true
normal derivative of `unitSL 1 1` at `r = 2` is strictly negative (`< 0`). -/
theorem appendixB_written_kernels_counterexample :
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    (∀ lam x y νx, paperSL'KernelErr lam x y νx = -screenedSL'Kernel lam x y νx) ∧
      (∀ lam x y νx νy, paperDL'KernelErr lam x y νx νy = -screenedDL'Kernel lam x y νx νy) ∧
      fderiv ℝ (unitSL 1 (fun _ ↦ 1)) ((2 : ℝ) • e₀) e₀ < 0 ∧
      0 < sphereIntegral 0 1 (fun y ↦ paperSL'KernelErr 1 ((2 : ℝ) • e₀) y e₀ * 1) := by
  intro e₀
  have hsl' : fderiv ℝ (unitSL 1 (fun _ ↦ 1)) ((2 : ℝ) • e₀) e₀ =
      unitSL' 1 (fun _ ↦ 1) ((2 : ℝ) • e₀) e₀ := by
    have hnot : (2 : ℝ) • e₀ ∉ Metric.sphere (0 : ℝ³) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        show ‖e₀‖ = 1 by simp [e₀], mul_one]
      norm_num
    obtain ⟨_, hfd⟩ := fderiv_sphereSL 1 0 zero_le_one
      (continuousOn_const : ContinuousOn (fun _ : ℝ³ ↦ (1 : ℝ)) (Metric.sphere 0 1)) hnot e₀
    rw [show unitSL 1 (fun _ ↦ 1) = sphereSL 1 0 1 (fun _ ↦ 1) from
        funext (unitSL_def 1 (fun _ ↦ 1)),
      show unitSL' 1 (fun _ ↦ 1) ((2 : ℝ) • e₀) e₀ =
        sphereSL' 1 0 1 (fun _ ↦ 1) ((2 : ℝ) • e₀) e₀ from unitSL'_def _ _ _ _]
    exact hfd
  have hval : unitSL' 1 (fun _ ↦ 1) ((2 : ℝ) • e₀) e₀ =
      (2 * 1 ^ 2 * modSphBesselI 0 1 / Real.pi) * deriv (modSphBesselK 0) (1 * 2) := by
    have hev : (fun t : ℝ ↦ unitSL 1 (fun _ ↦ 1) (t • (u0 : ℝ³))) =ᶠ[𝓝 2]
        fun t ↦ (2 * 1 * modSphBesselI 0 1 / Real.pi) * modSphBesselK 0 (1 * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with t (ht : 1 < t)
      rw [unitSL_const_eq 1 1 (zero_lt_one.trans ht).le ht.ne' u0, one_mul,
        slRad_eq_outer 0 zero_lt_one ht]
    have hnot : (2 : ℝ) • (u0 : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_eq_of_mem_sphere u0, mul_one]
      norm_num
    obtain ⟨hdiff, _⟩ := fderiv_sphereSL 1 0 zero_le_one
      (continuousOn_const : ContinuousOn (fun _ : ℝ³ ↦ (1 : ℝ)) (Metric.sphere 0 1))
      hnot (u0 : ℝ³)
    have hdiff' : DifferentiableAt ℝ (unitSL 1 (fun _ ↦ 1)) ((2 : ℝ) • (u0 : ℝ³)) := by
      rw [show unitSL 1 (fun _ ↦ 1) = sphereSL 1 0 1 (fun _ ↦ 1) from
          funext (unitSL_def 1 (fun _ ↦ 1))]
      exact hdiff
    have hγ : HasDerivAt (fun t : ℝ ↦ t • (u0 : ℝ³)) (u0 : ℝ³) 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).smul_const (u0 : ℝ³)
    have hdk : HasDerivAt (fun t : ℝ ↦ (2 * 1 * modSphBesselI 0 1 / Real.pi) *
        modSphBesselK 0 (1 * t))
        ((2 * 1 * modSphBesselI 0 1 / Real.pi) * (1 * deriv (modSphBesselK 0) (1 * 2))) 2 := by
      have hk := (differentiableAt_modSphBesselK 0 (by norm_num : (0 : ℝ) < 1 * 2)).hasDerivAt.comp
        2 ((hasDerivAt_id (2 : ℝ)).const_mul 1)
      simpa using hk.const_mul _
    rw [← hsl']
    have hcomp := (hdiff'.hasFDerivAt.comp_hasDerivAt 2 hγ).deriv
    change deriv (fun t : ℝ ↦ unitSL 1 (fun _ ↦ 1) (t • (u0 : ℝ³))) 2 =
      fderiv ℝ (unitSL 1 (fun _ ↦ 1)) ((2 : ℝ) • (u0 : ℝ³)) (u0 : ℝ³) at hcomp
    have hceq := hev.deriv_eq
    have heu : e₀ = (u0 : ℝ³) := rfl
    rw [heu, ← hcomp, hceq, hdk.deriv]; ring
  have hneg : fderiv ℝ (unitSL 1 (fun _ ↦ 1)) ((2 : ℝ) • e₀) e₀ < 0 := by
    rw [hsl', hval]
    have hdk : deriv (modSphBesselK 0) (1 * 2) < 0 := by
      rw [one_mul, deriv_modSphBesselK_zero two_pos]
      exact neg_neg_of_pos (by positivity)
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos (by norm_num) (modSphBesselI_pos 0 zero_lt_one)) Real.pi_pos) hdk
  have herr_eq : sphereIntegral 0 1 (fun y ↦ paperSL'KernelErr 1 ((2 : ℝ) • e₀) y e₀ * 1) =
      -(unitSL' 1 (fun _ ↦ 1) ((2 : ℝ) • e₀) e₀) := by
    rw [unitSL'_def, sphereSL'_def, sphereIntegral_def, sphereIntegral_def, one_pow, one_smul,
      one_smul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [paperSL'KernelErr_def, screenedSL'Kernel_def]
  refine ⟨fun _ _ _ _ ↦ by simp [paperSL'KernelErr_def, screenedSL'Kernel_def],
    fun _ _ _ _ _ ↦ by simp [paperDL'KernelErr_def, screenedDL'Kernel_def],
    hneg, ?_⟩
  rw [herr_eq]; linarith [hsl', hneg]

/-- Written hydrophobic stress tensor `T_H` from `Appendix.tex:157`, omitting `1 / 2` in front
of `‖∇ φ‖ ^ 2` (and omitting `I` visually in the written formula). -/
def paperTHErr (lam : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  ((lam ^ 2 * (φ x) ^ 2 + 2 * ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
    (2 : ℝ) • InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x))

theorem paperTHErr_def (lam : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    paperTHErr lam φ x =
      ((lam ^ 2 * (φ x) ^ 2 + 2 * ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
        (2 : ℝ) • InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x)) := by
  rw [paperTHErr]

/-- Counterexample to `Appendix.tex:157` (`T_H`) and `Appendix.tex:178` (`T_E`):
1. For `λ = 1` and `φ(x) = exp (x 0)` solving `Δ φ - φ = 0`, `divVec (y ↦ paperTHErr 1 φ y e₀) 0`
   equals `2 ≠ 0` (unlike `divVec_amphiphilicStressTensor_eq_zero`).
2. `T_E` (`Appendix.tex:178`) uses cross product `∇ φ' × ∇ φ' = 0` and omits `I`, disagreeing
   with `maxwellStress` whenever `∇ φ' ≠ 0`. -/
theorem appendixD_stress_tensors_counterexamples :
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    let φ : ℝ³ → ℝ := fun x ↦ Real.exp (x 0)
    let φ' : ℝ³ → ℝ := fun x ↦ x 0
    ((∀ x : ℝ³, Δ φ x - 1 ^ 2 * φ x = 0) ∧
      TauCeti.PDE.divVec (fun y ↦ paperTHErr 1 φ y e₀) 0 = 2 ∧
      TauCeti.PDE.divVec (fun y ↦ paperTHErr 1 φ y e₀) 0 ≠ 0) ∧
      (cross3 (∇ φ' 0) (∇ φ' 0) = 0 ∧
        maxwellStress 1 φ' 0 e₀ = (1 / 2 : ℝ) • e₀ ∧
        ((-(1 / 2 : ℝ) * ‖∇ φ' 0‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³) e₀ = -(1 / 2 : ℝ) • e₀ ∧
        maxwellStress 1 φ' 0 e₀ ≠
          ((-(1 / 2 : ℝ) * ‖∇ φ' 0‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³) e₀) := by
  intro e₀ φ φ'
  let proj0 : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have hrew : φ = fun y ↦ Real.exp (proj0 y) := funext fun y ↦ by simp [φ, proj0]
    rw [hrew]; exact proj0.contDiff.exp
  have hgrad : ∀ y : ℝ³, ∇ φ y = Real.exp (y 0) • e₀ := fun y ↦ by
    have hfd : HasFDerivAt φ (Real.exp (y 0) • proj0) y :=
      ((Real.hasDerivAt_exp (y 0)).comp_hasFDerivAt y proj0.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [φ, proj0])
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
    ext z; simp [proj0, e₀, EuclideanSpace.inner_single_left]
  have hpde : ∀ x : ℝ³, Δ φ x - 1 ^ 2 * φ x = 0 := fun x ↦ by
    have hcomp : HasFDerivAt (fun y : ℝ³ ↦ Real.exp (y 0)) (Real.exp (x 0) • proj0) x :=
      ((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [proj0])
    have hfd : HasFDerivAt (∇ φ) ((Real.exp (x 0) • proj0).smulRight e₀) x := by
      rw [funext hgrad]; exact hcomp.smul_const e₀
    have hdiv : divVec (∇ φ) x = Real.exp (x 0) := by
      rw [divVec_eq_sum_orthonormalBasis b, hfd.fderiv]
      simp [b, Fin.sum_univ_three, EuclideanSpace.basisFun_apply, proj0, e₀,
        EuclideanSpace.inner_single_right]
    rw [← divVec_gradient_eq_laplacian (hφ_cd.contDiffAt.of_le (by simp)), hdiv]
    dsimp [φ]; ring
  have hTH_eq : (fun y ↦ paperTHErr 1 φ y e₀) = fun y ↦ Real.exp (2 * y 0) • e₀ := by
    ext y i
    simp only [paperTHErr_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.rankOne_apply, hgrad y, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      show ‖e₀‖ = 1 by simp [e₀], mul_one, real_inner_smul_left, real_inner_self_eq_norm_sq,
      one_pow, one_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, φ]
    rw [show 2 * y 0 = y 0 + y 0 by ring, Real.exp_add]
    ring
  have hdiv_TH : TauCeti.PDE.divVec (fun y ↦ paperTHErr 1 φ y e₀) 0 = 2 := by
    have hcomp : HasFDerivAt (fun y : ℝ³ ↦ Real.exp (2 * y 0))
        ((2 * Real.exp (2 * (0 : ℝ³) 0)) • proj0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * 0)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp).congr_deriv (by simp)
      exact (hd.comp_hasFDerivAt 0 proj0.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [proj0])
    have hfd : HasFDerivAt (fun y ↦ Real.exp (2 * y 0) • e₀)
        (((2 * Real.exp (2 * (0 : ℝ³) 0)) • proj0).smulRight e₀) 0 := hcomp.smul_const e₀
    rw [hTH_eq, divVec_eq_sum_orthonormalBasis b, hfd.fderiv]
    simp [b, Fin.sum_univ_three, EuclideanSpace.basisFun_apply, proj0, e₀,
      EuclideanSpace.inner_single_right]
  have hgrad' : ∇ φ' 0 = e₀ := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr (proj0.hasFDerivAt.congr_fderiv ?_)).gradient
    ext z; simp [proj0, e₀, EuclideanSpace.inner_single_left]
  have hcross0 : cross3 (∇ φ' 0) (∇ φ' 0) = 0 := by
    rw [InnerProductGeometry.cross3_def, hgrad']
    ext i; fin_cases i <;> simp [crossProduct, e₀]
  have hm1 : maxwellStress 1 φ' 0 e₀ = (1 / 2 : ℝ) • e₀ := by
    ext i
    simp [maxwellStress_apply, hgrad', show ‖e₀‖ = 1 by simp [e₀]]
    ring
  have hm2 : ((-(1 / 2 : ℝ) * ‖∇ φ' 0‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³) e₀ =
      -(1 / 2 : ℝ) • e₀ := by
    simp [hgrad', show ‖e₀‖ = 1 by simp [e₀]]
  refine ⟨⟨hpde, hdiv_TH, by rw [hdiv_TH]; norm_num⟩, hcross0, hm1, hm2, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : ℝ³ ↦ v 0) h
  rw [hm1, hm2] at h0
  simp [e₀] at h0
  linarith

/-- Written 3x3 phoretic Stokes BIE block operator from `phoretic.tex:108-109` with inverted
double-layer jump signs `-(1/2) I` on `Γ_∞` and `+(1/2) I` on `Γ_k` (while keeping repaired
`stokesBIE_H`). -/
def phoreticStokesBIEOpWrittenErr {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    (ℝ³ → ℝ³) × (Fin M → ℝ³ → ℝ³) × (Fin M → ℝ³ × ℝ³) :=
  (fun x ↦ -(1 / 2 : ℝ) • μInf x + shellStokesDL RInf μInf x + shellCompletionV RInf μInf x +
      stokesDL c r μRB x + ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x,
    fun k x ↦ shellStokesDL RInf μInf x + (1 / 2 : ℝ) • μRB x + stokesDL c r μRB x +
      ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x - stokesBIE_G c v angVel k x,
    stokesBIE_H c r μRB)

theorem phoreticStokesBIEOpWrittenErr_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel =
      (fun x ↦ -(1 / 2 : ℝ) • μInf x + shellStokesDL RInf μInf x + shellCompletionV RInf μInf x +
          stokesDL c r μRB x + ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x,
        fun k x ↦ shellStokesDL RInf μInf x + (1 / 2 : ℝ) • μRB x + stokesDL c r μRB x +
          ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x - stokesBIE_G c v angVel k x,
        stokesBIE_H c r μRB) := by rw [phoreticStokesBIEOpWrittenErr]

/-- Written 3x3 phoretic Stokes BIE system from `phoretic.tex:107-116` using the inverted
`-(1/2) I` / `+(1/2) I` jump signs of `phoreticStokesBIEOpWrittenErr`. -/
def StokesBIEsystem_PhoreticWrittenErr {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (u_slip : Fin M → ℝ³ → ℝ³) (F T : Fin M → ℝ³)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) : Prop :=
  (∀ x ∈ confiningShell (some RInf),
      (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).1 x = 0) ∧
    (∀ k x, x ∈ particleSurface (c k) (r k) →
      (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).2.1 k x = u_slip k x) ∧
    (∀ k, (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).2.2 k = (F k, T k))

theorem stokesBIEsystem_PhoreticWrittenErr_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (RInf : ℝ) (u_slip : Fin M → ℝ³ → ℝ³) (F T : Fin M → ℝ³)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    StokesBIEsystem_PhoreticWrittenErr c r RInf u_slip F T μInf μRB v angVel =
      ((∀ x ∈ confiningShell (some RInf),
          (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).1 x = 0) ∧
        (∀ k x, x ∈ particleSurface (c k) (r k) →
          (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).2.1 k x = u_slip k x) ∧
        (∀ k, (phoreticStokesBIEOpWrittenErr c r RInf μInf μRB v angVel).2.2 k =
          (F k, T k))) := by rw [StokesBIEsystem_PhoreticWrittenErr]

/-- Counterexample to `phoretic.tex:108-109` (`StokesBIEsystem_Phoretic`): under the written
`-(1/2) I` (row 1) and `+(1/2) I` (row 2) double-layer jump signs with outward normals, the
single-sphere suspension `(M = 1, c = 0, r = 1/2, R_∞ = 1)` at zero `u_slip, F, T` admits the
spurious nonzero rigid-translation nullspace `(μ_∞ ≡ e₂, μ_RB = 0, v ≡ e₂, ω = 0)` (`v 0 ≠ 0`),
whereas the repaired fluid-side system `StokesBIEsystem_Phoretic` rejects it. -/
theorem phoreticStokesBIE_written_nullspace_counterexample :
    let e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let u_slip : Fin 1 → ℝ³ → ℝ³ := fun _ _ ↦ 0
    let F : Fin 1 → ℝ³ := fun _ ↦ 0
    let T : Fin 1 → ℝ³ := fun _ ↦ 0
    let μInf : ℝ³ → ℝ³ := fun _ ↦ e₂
    let μRB : ℝ³ → ℝ³ := fun _ ↦ 0
    let v : Fin 1 → ℝ³ := fun _ ↦ e₂
    let angVel : Fin 1 → ℝ³ := fun _ ↦ 0
    IsParticleSuspension c r (some 1) ∧ v 0 ≠ 0 ∧
      StokesBIEsystem_PhoreticWrittenErr c r 1 u_slip F T μInf μRB v angVel ∧
      ¬ StokesBIEsystem_Phoretic c r 1 u_slip F T μInf μRB v angVel := by
  intro e₂ c r u_slip F T μInf μRB v angVel
  have he2_eq : e₂ = e2 := rfl
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ by norm_num [r], fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hS : IsParticleSuspension c r (some 1) := by
    refine isParticleSuspension_iff.mpr ⟨hdisj, (isConfinedParticles_some c r 1).mpr
      ⟨one_pos, fun i ↦ by
        have hi0 := Subsingleton.elim i 0; subst hi0; simp [c, r]; norm_num⟩⟩
  have he2_norm : ‖e₂‖ = 1 := by simp [he2_eq, e2]
  have he2_ne : e₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he2_norm; norm_num at he2_norm
  have hshV : ∀ x : ℝ³, shellCompletionV 1 μInf x = 0 := fun x ↦ by
    have h0 : sphereIntegral 0 1 (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) = 0 := by
      have heq : sphereIntegral 0 1 (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) =
          sphereIntegral 0 1 (fun y ↦ ⟪e₂, particleNormal 0 1 y⟫_ℝ) := by
        rw [sphereIntegral_def, sphereIntegral_def]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [μInf]
        rw [zero_add, one_smul, norm_eq_of_mem_sphere z, inv_one, one_smul, particleNormal_def,
          sub_zero, inv_one, one_smul]
      rw [heq, sphereIntegral_inner_const_eq_zero]
    rw [shellCompletionV_def, h0, zero_smul, smul_zero]
  have hdl0 : ∀ x : ℝ³, stokesDL c r μRB x = 0 := fun x ↦ by
    rw [stokesDL_def, Fin.sum_univ_one]
    simp only [μRB, stressletKernel_def, inner_zero_right, mul_zero, zero_smul, sphereIntegral_def,
      integral_zero, smul_zero]
  have hpartV0 : ∀ k x, particleCompletionV (c k) (r k) μRB x = 0 := fun k x ↦ by
    rw [particleCompletionV_def]
    have h1 : sphereIntegral (c k) (r k) μRB = 0 := by
      simp [μRB, sphereIntegral_def]
    have h2 : sphereIntegral (c k) (r k) (fun y ↦ cross3 (y - c k) (μRB y)) = 0 := by
      simp [μRB, InnerProductGeometry.cross3_zero_right, sphereIntegral_def]
    rw [h1, h2, map_zero, rotletKernel_def, InnerProductGeometry.cross3_zero_left, smul_zero,
      smul_zero, zero_add]
  have hshDL_eq : ∀ x : ℝ³, shellStokesDL 1 μInf x = sphereStokesDL 0 1 (fun _ ↦ e₂) x :=
    fun x ↦ shellStokesDL_eq_sphereStokesDL 1 μInf x
  have hwritten : StokesBIEsystem_PhoreticWrittenErr c r 1 u_slip F T μInf μRB v angVel := by
    rw [stokesBIEsystem_PhoreticWrittenErr_def, phoreticStokesBIEOpWrittenErr_def]
    refine ⟨fun x hx ↦ ?_, fun k x hx ↦ ?_, fun k ↦ ?_⟩
    · rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hx
      have heq1 : ‖x - 0‖ = 1 := by simpa [sub_zero] using hx
      dsimp only
      rw [hshDL_eq, sphereStokesDL_const_of_eq 0 one_pos e₂ heq1, hshV x, add_zero, hdl0 x,
        add_zero, Fin.sum_univ_one, hpartV0 0 x, add_zero]
      dsimp [μInf]; ext i
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, show c 0 = 0 from rfl,
        show r 0 = 1 / 2 from rfl, sub_zero] at hx
      have hlt1 : ‖x - 0‖ < 1 := by rw [sub_zero, hx]; norm_num
      dsimp only
      rw [hshDL_eq, sphereStokesDL_const_of_lt 0 one_pos e₂ hlt1, hdl0 x, add_zero,
        Fin.sum_univ_one, hpartV0 0 x, add_zero, stokesBIE_G_def]
      simp [μRB, v, angVel, u_slip, InnerProductGeometry.cross3_zero_left]
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      dsimp only
      rw [stokesBIE_H_def]
      simp [μRB, F, T, sphereIntegral_def, InnerProductGeometry.cross3_zero_right]
  refine ⟨hS, he2_ne, hwritten, fun hrep ↦ ?_⟩
  rw [stokesBIEsystem_Phoretic_def, phoreticStokesBIEOp_def] at hrep
  have he2_mem : e₂ ∈ confiningShell (some 1) := by
    rw [confiningShell_some, Metric.mem_sphere, dist_zero_right, he2_norm]
  have hr1 := hrep.1 e₂ he2_mem
  dsimp only at hr1
  have heq1 : ‖e₂ - 0‖ = 1 := by simpa [sub_zero] using he2_norm
  rw [hshDL_eq, sphereStokesDL_const_of_eq 0 one_pos e₂ heq1, hshV e₂, add_zero, hdl0 e₂,
    add_zero, Fin.sum_univ_one, hpartV0 0 e₂, add_zero] at hr1
  have hsum : (1 / 2 : ℝ) • e₂ + (1 / 2 : ℝ) • e₂ = e₂ := by
    rw [← add_smul]; norm_num
  dsimp [μInf] at hr1
  rw [hsum] at hr1
  exact he2_ne hr1

end CompiledErrataCounterexamples

end Papers.arxiv_2104_14068

end
