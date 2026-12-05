module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Contour.Residue.Basic
public import Papers.arxiv_2101_05227.Defs
public import Papers.arxiv_2101_05227.HardyCorollary

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

import all Papers.arxiv_2101_05227.Defs

/-!
# Equation (4) Dual Moment Formula and Residue Identities

This module defines the right-hand side moment sequence `theorem3_2_eq4_coeff` (equation (4) of
Theorem 3(2) in Section 2.3 of A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic
Functions on the Unit Disc*, `arXiv:2101.05227`), introduces the atomic dual kernel `eq4DualAtom`
associated to each parameter $w \in \mathbb{D}$, and proves under standard Lean axioms that the
boundary Fourier coefficients of `eq4DualAtom g w` equal `theorem3_2_eq4_integrand 1 g n w`.

## Main declarations

* `Papers.«arxiv-2101.05227».theorem3_2_eq4_integrand`,
  `Papers.«arxiv-2101.05227».theorem3_2_eq4_coeff`: the integrand and integral formula (4) of
  Theorem 3(2).
* `Papers.«arxiv-2101.05227».eq4DualAtom`: the atomic dual function
  $h_w(\zeta) = \frac{g(0)}{1 - w\zeta} + \frac{(|w|^2 - 1)\zeta}{(1 - w\zeta)^2}
  \tilde{g}(\varphi_{\overline{w}}(\zeta))$, with `differentiableOn_eq4DualAtom`,
  `continuousOn_eq4DualAtom`, and `diskFourierCoeff_eq4DualAtom`.

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Theorem 3(2) eq. (4) (`main.tex:314-321`): `theorem3_2_eq4_integrand`,
    `theorem3_2_eq4_coeff`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Theorem 3(2) equation (4) definitions -/

/-- The $w$-integrand inside equation (4) of Theorem 3(2):
$K(w)\bigl(g(0)/\overline{w}^n + \mathrm{res}_{z=\overline{w}}
(((wz-1)/(z-\overline{w}))^n g(z)/z)\bigr)$. -/
noncomputable def theorem3_2_eq4_integrand (K g : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  K w * (g 0 / (starRingEnd ℂ w) ^ n +
    TauCeti.Contour.residue
      (fun z ↦ ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n * (g z / z))
      (starRingEnd ℂ w))

/-- Definitional unfolding of `theorem3_2_eq4_integrand`. -/
theorem theorem3_2_eq4_integrand_def (K g : ℂ → ℂ) (n : ℕ) :
    theorem3_2_eq4_integrand K g n = fun w ↦
      K w * (g 0 / (starRingEnd ℂ w) ^ n +
        TauCeti.Contour.residue
          (fun z ↦ ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n * (g z / z))
          (starRingEnd ℂ w)) := by
  rfl

/-- Pointwise evaluation formula for `theorem3_2_eq4_integrand`. -/
@[simp]
theorem theorem3_2_eq4_integrand_apply (K g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    theorem3_2_eq4_integrand K g n w =
      K w * (g 0 / (starRingEnd ℂ w) ^ n +
        TauCeti.Contour.residue
          (fun z ↦ ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n * (g z / z))
          (starRingEnd ℂ w)) := by
  rfl

/-- The $n$-th moment sequence $c_n$ defined in equation (4) of Theorem 3(2). -/
noncomputable def theorem3_2_eq4_coeff (K : ℂ → ℂ) (μ : Measure ℂ) (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∫ w in ball (0 : ℂ) 1, theorem3_2_eq4_integrand K g n w ∂μ

/-- Definitional unfolding of `theorem3_2_eq4_coeff`. -/
theorem theorem3_2_eq4_coeff_def (K : ℂ → ℂ) (μ : Measure ℂ) (g : ℂ → ℂ) :
    theorem3_2_eq4_coeff K μ g = fun n ↦
      ∫ w in ball (0 : ℂ) 1, theorem3_2_eq4_integrand K g n w ∂μ := by
  rfl

/-- Pointwise evaluation formula for `theorem3_2_eq4_coeff`. -/
@[simp]
theorem theorem3_2_eq4_coeff_apply (K : ℂ → ℂ) (μ : Measure ℂ) (g : ℂ → ℂ) (n : ℕ) :
    theorem3_2_eq4_coeff K μ g n =
      ∫ w in ball (0 : ℂ) 1, theorem3_2_eq4_integrand K g n w ∂μ := by
  rfl

/-! ### Atomic dual kernel and regularity -/

/-- Atomic dual kernel
$h_w(\zeta) = \frac{g(0)}{1 - w\zeta} + \frac{(|w|^2 - 1)\zeta}{(1 - w\zeta)^2}
\tilde{g}(\varphi_{\overline{w}}(\zeta))$, where $\tilde{g} = \mathrm{dslope}\,g\,0$. -/
noncomputable def eq4DualAtom (g : ℂ → ℂ) (w ζ : ℂ) : ℂ :=
  g 0 / (1 - w * ζ) +
    (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
      dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ)

/-- Definitional unfolding of `eq4DualAtom`. -/
theorem eq4DualAtom_def (g : ℂ → ℂ) (w : ℂ) :
    eq4DualAtom g w = fun ζ ↦
      g 0 / (1 - w * ζ) +
        (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ) := by
  rfl

/-- Pointwise evaluation formula for `eq4DualAtom`. -/
@[simp]
theorem eq4DualAtom_apply (g : ℂ → ℂ) (w ζ : ℂ) :
    eq4DualAtom g w ζ =
      g 0 / (1 - w * ζ) +
        (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ) := by
  rfl

private lemma diskDualLipschitzClass_half_diff_cont {g : ℂ → ℂ}
    (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ ContinuousOn g (closedBall (0 : ℂ) 1) := by
  obtain ⟨hg_diff, hg_cont, -⟩ := hg
  exact ⟨hg_diff, hg_cont⟩

private lemma one_sub_mul_ne_zero_ball {w ζ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) : 1 - w * ζ ≠ 0 := by
  simpa [starRingEnd_self_apply] using
    one_sub_star_mul_ne_zero (w := starRingEnd ℂ w) (by simpa using hw) hζ

private lemma mapsTo_diskInvolutiveMobius_closedBall {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (diskInvolutiveMobius (starRingEnd ℂ w)) (closedBall (0 : ℂ) 1)
      (closedBall (0 : ℂ) 1) := by
  intro ζ hζ
  have hden := one_sub_mul_ne_zero_ball hw hζ
  have hden' : 1 - starRingEnd ℂ (starRingEnd ℂ w) * ζ ≠ 0 := by
    simpa [starRingEnd_self_apply] using hden
  rw [mem_closedBall_zero_iff] at hζ ⊢
  rw [mem_ball_zero_iff] at hw
  have hnonneg : 0 ≤ 1 - ‖diskInvolutiveMobius (starRingEnd ℂ w) ζ‖ ^ 2 := by
    rw [one_sub_norm_sq_diskInvolutiveMobius hden', Complex.norm_conj]
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg ζ]))
      (sq_nonneg _)
  nlinarith [norm_nonneg (diskInvolutiveMobius (starRingEnd ℂ w) ζ)]

/-- Holomorphicity of `eq4DualAtom g w` on $\mathbb{D}$ for $g \in \widetilde{\Lambda}_{1/2}$
and $w \in \mathbb{D}$. -/
theorem differentiableOn_eq4DualAtom {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (eq4DualAtom g w) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
  obtain ⟨hg_diff, -⟩ := diskDualLipschitzClass_half_diff_cont hg
  have htg_diffOn : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have hden := one_sub_mul_ne_zero_ball hw (ball_subset_closedBall hζ)
  have hψ_diff : DifferentiableAt ℂ (diskInvolutiveMobius (starRingEnd ℂ w)) ζ :=
    (differentiableOn_diskInvolutiveMobius (by simpa using hw) ζ hζ).differentiableAt
      (isOpen_ball.mem_nhds hζ)
  have hψ_mem : diskInvolutiveMobius (starRingEnd ℂ w) ζ ∈ ball (0 : ℂ) 1 :=
    mapsTo_diskInvolutiveMobius (by simpa using hw) hζ
  have htg_diff : DifferentiableAt ℂ (dslope g 0) (diskInvolutiveMobius (starRingEnd ℂ w) ζ) :=
    (htg_diffOn _ hψ_mem).differentiableAt (isOpen_ball.mem_nhds hψ_mem)
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ g 0 / (1 - w * z)) ζ :=
    (differentiableAt_const _).div
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const w).mul differentiableAt_id))
      hden
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * z / (1 - w * z) ^ 2) ζ :=
    ((differentiableAt_const _).mul differentiableAt_id).div
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const w).mul differentiableAt_id)).pow 2)
      (pow_ne_zero 2 hden)
  exact (h1.add (h2.mul (htg_diff.comp ζ hψ_diff))).differentiableWithinAt

/-- Continuity of `eq4DualAtom g w` on $\overline{\mathbb{D}}$ for
$g \in \widetilde{\Lambda}_{1/2}$ and $w \in \mathbb{D}$. -/
theorem continuousOn_eq4DualAtom {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContinuousOn (eq4DualAtom g w) (closedBall (0 : ℂ) 1) := by
  obtain ⟨hg_diff, hg_cont⟩ := diskDualLipschitzClass_half_diff_cont hg
  have hd0 : DifferentiableAt ℂ g 0 :=
    hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have htg_cont : ContinuousOn (dslope g 0) (closedBall (0 : ℂ) 1) :=
    (continuousOn_dslope (closedBall_mem_nhds 0 zero_lt_one)).mpr ⟨hg_cont, hd0⟩
  have h1 : ContinuousOn (fun ζ : ℂ ↦ g 0 / (1 - w * ζ)) (closedBall (0 : ℂ) 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun ζ hζ ↦ one_sub_mul_ne_zero_ball hw hζ
  have h2 : ContinuousOn (fun ζ : ℂ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2)
      (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun ζ hζ ↦ pow_ne_zero 2 (one_sub_mul_ne_zero_ball hw hζ)
  have hψ : ContinuousOn (diskInvolutiveMobius (starRingEnd ℂ w)) (closedBall (0 : ℂ) 1) := by
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun ζ hζ ↦ ?_
    simpa [starRingEnd_self_apply] using one_sub_mul_ne_zero_ball hw hζ
  have h3 : ContinuousOn (fun ζ : ℂ ↦ dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ))
      (closedBall (0 : ℂ) 1) :=
    htg_cont.comp hψ (mapsTo_diskInvolutiveMobius_closedBall hw)
  exact h1.add (h2.mul h3)

/-! ### Cauchy-residue computation of the Fourier coefficients -/

private lemma diskFourierCoeff_eq_residue {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) (n : ℕ) :
    diskFourierCoeff f n = TauCeti.Contour.residue (fun ζ ↦ f ζ / ζ ^ (n + 1)) 0 := by
  have hc : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
    ⟨hf_diff, hf_cont.mono (by rw [closure_ball 0 one_ne_zero])⟩
  have hci := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1)
    n hc
  have hcircle_eq : (∮ (z : ℂ) in C(0, 1), (1 / (z - 0) ^ (n + 1)) • f z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ))) := by
    dsimp only [circleIntegral]
    have hfun : (fun θ : ℝ ↦ deriv (circleMap 0 1) θ •
          ((1 / (circleMap 0 1 θ - 0) ^ (n + 1)) • f (circleMap 0 1 θ))) =
        fun θ : ℝ ↦ Complex.I * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          f (Complex.exp (Complex.I * (θ : ℂ)))) := funext fun θ ↦ by
      rw [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, sub_zero, smul_eq_mul,
        smul_eq_mul, one_div]
      have hpow : (Complex.exp ((θ : ℂ) * Complex.I) ^ (n + 1))⁻¹ =
          Complex.exp (-(((n : ℂ) + 1) * ((θ : ℂ) * Complex.I))) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1; push_cast; ring
      rw [hpow, show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
      calc
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.I *
            (Complex.exp (-(((n : ℂ) + 1) * (Complex.I * (θ : ℂ)))) *
              f (Complex.exp (Complex.I * (θ : ℂ))))
          = Complex.I * ((Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (-(((n : ℂ) + 1) * (Complex.I * (θ : ℂ))))) *
              f (Complex.exp (Complex.I * (θ : ℂ)))) := by ring
        _ = Complex.I * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
              f (Complex.exp (Complex.I * (θ : ℂ)))) := by
          rw [← Complex.exp_add]; congr 2; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hf_ana : AnalyticAt ℂ f 0 :=
    hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hf_ana n
  simp only [sub_zero] at hres
  rw [hres, diskFourierCoeff_apply]
  rw [hcircle_eq, smul_eq_mul] at hci
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hid := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) hci
  have hlhs : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ)))) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          f (Complex.exp (Complex.I * (θ : ℂ))) := by
    field_simp [h2piI, hI_ne]
  have hrhs : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n f 0) =
      iteratedDeriv n f 0 / (n.factorial : ℂ) := by
    field_simp [h2piI]
  rw [hlhs, hrhs] at hid
  exact hid

private lemma prod_range_add_eq_factorial :
    ∀ k : ℕ, (∏ i ∈ Finset.range k, ((1 + i : ℕ) : ℂ)) = (k.factorial : ℂ)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, prod_range_add_eq_factorial k, Nat.factorial_succ]
    push_cast; ring

private lemma iteratedDeriv_inv_affine_pow (a b : ℂ) :
    ∀ (k m : ℕ) {z : ℂ}, a * z + b ≠ 0 →
      iteratedDeriv k (fun u : ℂ ↦ (a * u + b)⁻¹ ^ m) z =
        (-a) ^ k * (∏ i ∈ Finset.range k, ((m + i : ℕ) : ℂ)) * (a * z + b)⁻¹ ^ (m + k)
  | 0, m, z, _ => by simp
  | k + 1, m, z, hz => by
    rw [iteratedDeriv_succ']
    have hopen : IsOpen {u : ℂ | a * u + b ≠ 0} :=
      isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
    have hmem : z ∈ {u : ℂ | a * u + b ≠ 0} := hz
    have hderiv_ev : deriv (fun u : ℂ ↦ (a * u + b)⁻¹ ^ m) =ᶠ[𝓝 z]
        fun u : ℂ ↦ ((-a) * (m : ℂ)) * (a * u + b)⁻¹ ^ (m + 1) := by
      filter_upwards [hopen.mem_nhds hmem] with u hu
      have hlin : HasDerivAt (fun x : ℂ ↦ a * x + b) a u := by
        simpa using ((hasDerivAt_id u).const_mul a).add_const b
      have hpow := (hlin.inv hu).pow m
      refine hpow.deriv.trans ?_
      rcases m with _ | m
      · simp
      · rw [Nat.succ_sub_one, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
        calc
          ↑(m + 1) * (a * u + b)⁻¹ ^ m * (-a * (a * u + b)⁻¹ ^ 2)
            = (-a * ↑(m + 1)) * ((a * u + b)⁻¹ ^ m * (a * u + b)⁻¹ ^ 2) := by ring
          _ = (-a * ↑(m + 1)) * (a * u + b)⁻¹ ^ (m + 2) := by rw [← pow_add]
          _ = (-a * ↑(m + 1)) * (a * u + b)⁻¹ ^ (m + 1 + 1) := by ring_nf
    rw [hderiv_ev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      iteratedDeriv_inv_affine_pow a b k (m + 1) hz, Finset.prod_range_succ', pow_succ']
    simp only [add_zero, add_left_comm, add_comm]
    ring

private lemma diskFourierCoeff_const_div_one_sub_mul (c : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (n : ℕ) :
    diskFourierCoeff (fun ζ : ℂ ↦ c / (1 - w * ζ)) n = c * w ^ n := by
  have hf_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ c / (1 - w * ζ)) (ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ ((differentiableAt_const c).div
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const w).mul differentiableAt_id))
      (one_sub_mul_ne_zero_ball hw (ball_subset_closedBall hζ))).differentiableWithinAt
  have hf_cont : ContinuousOn (fun ζ : ℂ ↦ c / (1 - w * ζ)) (closedBall (0 : ℂ) 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun ζ hζ ↦ one_sub_mul_ne_zero_ball hw hζ
  rw [diskFourierCoeff_eq_residue hf_diff hf_cont n]
  have hf_ana : AnalyticAt ℂ (fun ζ : ℂ ↦ c / (1 - w * ζ)) 0 :=
    hf_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hf_ana n
  simp only [sub_zero] at hres
  rw [hres]
  have hfun : (fun ζ : ℂ ↦ c / (1 - w * ζ)) = fun ζ : ℂ ↦ c * ((-w) * ζ + 1)⁻¹ ^ 1 :=
    funext fun ζ ↦ by rw [pow_one, div_eq_mul_inv]; ring_nf
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_affine_pow (-w) 1 n 1 (by norm_num),
    prod_range_add_eq_factorial n]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [neg_neg, mul_zero, zero_add, inv_one, one_pow, mul_one]
  field_simp [hfac_ne]

private lemma eq4_pole_part (c : ℂ) {w : ℂ} (hw0 : w ≠ 0) (n : ℕ) :
    c * w ^ n = c / (starRingEnd ℂ w) ^ n +
      TauCeti.Contour.residue
        (fun z ↦ ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n * (c / z)) (starRingEnd ℂ w) := by
  set z₀ : ℂ := starRingEnd ℂ w
  have hz₀_ne : z₀ ≠ 0 := (map_ne_zero _).mpr hw0
  have hcongr : (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * (c / z)) =ᶠ[𝓝[≠] z₀]
      fun z ↦ ∑ k ∈ Finset.range (n + 1),
        (((Nat.choose n k : ℂ) * w ^ (n - k) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ k) * (c * z⁻¹)) /
          (z - z₀) ^ k := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mobius_numerator_pow_binomial w z hz n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv c z]; ring
  have hana_inv : AnalyticAt ℂ (fun z : ℂ ↦ c * z⁻¹) z₀ :=
    (analyticAt_const).mul (analyticAt_id.inv hz₀_ne)
  have hmero_term : ∀ k ∈ Finset.range (n + 1),
      MeromorphicAt (fun z : ℂ ↦
        (((Nat.choose n k : ℂ) * w ^ (n - k) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ k) * (c * z⁻¹)) /
          (z - z₀) ^ k) z₀ := fun k _ ↦
    ((analyticAt_const.mul hana_inv).meromorphicAt).fun_div
      ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
  have hsum_fn : (fun z ↦ ∑ k ∈ Finset.range (n + 1),
        (((Nat.choose n k : ℂ) * w ^ (n - k) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ k) * (c * z⁻¹)) /
          (z - z₀) ^ k) =
      ∑ k ∈ Finset.range (n + 1), fun z ↦
        (((Nat.choose n k : ℂ) * w ^ (n - k) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ k) * (c * z⁻¹)) /
          (z - z₀) ^ k := by
    ext z; simp
  rw [hsum_fn, TauCeti.Contour.residue_sum _ hmero_term, Finset.sum_range_succ']
  have hzero : TauCeti.Contour.residue
      (fun z ↦ (((Nat.choose n 0 : ℂ) * w ^ (n - 0) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ 0) *
        (c * z⁻¹)) / (z - z₀) ^ 0) z₀ = 0 := by
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    have h0 : AnalyticAt ℂ (fun z : ℂ ↦
        (((Nat.choose n 0 : ℂ) * w ^ (n - 0) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ 0) * (c * z⁻¹))) z₀ :=
      analyticAt_const.fun_mul hana_inv
    simpa using h0
  rw [hzero, add_zero]
  have hterm : ∀ m : ℕ, TauCeti.Contour.residue
      (fun z ↦ (((Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
        ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1)) * (c * z⁻¹)) / (z - z₀) ^ (m + 1)) z₀ =
      -(c * ((Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
        (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / z₀) ^ (m + 1))) := fun m ↦ by
    have hmul_fn : (fun z ↦ (((Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
          ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1)) * (c * z⁻¹)) / (z - z₀) ^ (m + 1)) =
        fun z ↦ ((Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
          ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1)) * ((c * z⁻¹) / (z - z₀) ^ (m + 1)) := by
      ext z; ring
    rw [hmul_fn, TauCeti.Contour.residue_const_mul,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt hana_inv m,
      iteratedDeriv_const_mul_field,
      show (Inv.inv : ℂ → ℂ) = fun u : ℂ ↦ (1 * u + 0)⁻¹ ^ 1 from funext fun u ↦ by simp,
      iteratedDeriv_inv_affine_pow 1 0 m 1 (by simpa using hz₀_ne),
      prod_range_add_eq_factorial m]
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsign : ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m =
        -(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)) := by
      rw [show ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) = -(((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        neg_pow, pow_succ]
      have h1m : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℂ) ^ m * -1 * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)) * (-1 : ℂ) ^ m
          = -(((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)) := by ring
        _ = -(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)) := by rw [h1m, one_mul]
    simp only [one_mul, add_zero, div_pow, add_comm 1 m]
    calc
      (Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) * ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1) *
          (c * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * z₀⁻¹ ^ (m + 1)) / (m.factorial : ℂ))
        = c * (Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
            (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m) *
            ((m.factorial : ℂ) / (m.factorial : ℂ)) * z₀⁻¹ ^ (m + 1) := by ring
      _ = c * (Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
            (-(((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1))) * 1 * z₀⁻¹ ^ (m + 1) := by
          rw [hsign, div_self hm_ne]
      _ = -(c * ((Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
            (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (m + 1) / z₀ ^ (m + 1)))) := by
          rw [div_eq_mul_inv, inv_pow]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum_id : (1 / z₀) ^ n = w ^ n + ∑ m ∈ Finset.range n,
      (Nat.choose n (m + 1) : ℂ) * w ^ (n - (m + 1)) *
        (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / z₀) ^ (m + 1) := by
    have hw_split : 1 / z₀ = (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / z₀) + w := by
      have hwz₀ : w * z₀ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [z₀]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hz₀_ne]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hwz₀]
      ring
    rw [hw_split, add_pow, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, tsub_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [div_eq_mul_inv, ← one_div, ← one_div_pow, hsum_id]
  ring

private lemma iteratedDeriv_one_sub_mul_pow_eq_zero (w : ℂ) :
    ∀ (m k : ℕ), m < k → ∀ ζ : ℂ, iteratedDeriv k (fun u : ℂ ↦ (1 - w * u) ^ m) ζ = 0
  | 0, k + 1, _, ζ => by
    rw [iteratedDeriv_succ']
    have hd0 : deriv (fun u : ℂ ↦ (1 - w * u) ^ 0) = fun _ ↦ 0 := by
      ext u; simp
    rw [hd0, iteratedDeriv_const]
    simp
  | m + 1, k + 1, hmk, ζ => by
    rw [iteratedDeriv_succ']
    have hd : deriv (fun u : ℂ ↦ (1 - w * u) ^ (m + 1)) =
        fun u : ℂ ↦ (-((m + 1 : ℂ) * w)) * (1 - w * u) ^ m := funext fun u ↦ by
      have h1 : HasDerivAt (fun x : ℂ ↦ 1 - w * x) (-w) u := by
        simpa using ((hasDerivAt_id u).const_mul w).const_sub (1 : ℂ)
      exact (h1.pow (m + 1)).deriv.trans (by push_cast; ring)
    rw [hd, iteratedDeriv_const_mul_field,
      iteratedDeriv_one_sub_mul_pow_eq_zero w m k (Nat.lt_of_succ_lt_succ hmk) ζ, mul_zero]

private noncomputable def dslopeRem (F : ℂ → ℂ) (z₀ : ℂ) : ℕ → ℂ → ℂ
  | 0 => F
  | k + 1 => dslope (dslopeRem F z₀ k) z₀

private lemma analyticAt_dslopeRem {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀) :
    ∀ k : ℕ, AnalyticAt ℂ (dslopeRem F z₀ k) z₀
  | 0 => hF
  | k + 1 => (analyticAt_dslopeRem hF k).dslope z₀

private lemma eq_sum_add_pow_mul_dslopeRem (F : ℂ → ℂ) (z₀ : ℂ) :
    ∀ (k : ℕ) (z : ℂ),
      F z = (∑ j ∈ Finset.range k, dslopeRem F z₀ j z₀ * (z - z₀) ^ j) +
        (z - z₀) ^ k * dslopeRem F z₀ k z
  | 0, z => by simp [dslopeRem]
  | k + 1, z => by
    have ih := eq_sum_add_pow_mul_dslopeRem F z₀ k z
    have hstep : dslopeRem F z₀ k z =
        dslopeRem F z₀ k z₀ + (z - z₀) * dslopeRem F z₀ (k + 1) z := by
      have hs := sub_smul_dslope (dslopeRem F z₀ k) z₀ z
      rw [smul_eq_mul] at hs
      change (z - z₀) * dslopeRem F z₀ (k + 1) z = dslopeRem F z₀ k z - dslopeRem F z₀ k z₀ at hs
      linear_combination -hs
    rw [Finset.sum_range_succ, ih, hstep]
    rw [pow_succ']
    ring

private lemma eq4_regular_part {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (n : ℕ) :
    TauCeti.Contour.residue
      (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
        dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ) / ζ ^ (n + 1)) 0 =
      TauCeti.Contour.residue
        (fun z ↦ ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n * dslope g 0 z) (starRingEnd ℂ w) := by
  set z₀ : ℂ := starRingEnd ℂ w
  set ψ : ℂ → ℂ := diskInvolutiveMobius z₀
  have htg_diffOn : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by simpa [z₀] using hw
  have htg_ana : AnalyticAt ℂ (dslope g 0) z₀ :=
    htg_diffOn.analyticAt (isOpen_ball.mem_nhds hz₀_mem)
  have hψ_ana : AnalyticAt ℂ ψ 0 :=
    (differentiableOn_diskInvolutiveMobius hz₀_mem).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  rcases n with _ | m
  · have hlhs_congr :
        (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
          dslope g 0 (ψ ζ) / ζ ^ (0 + 1)) =ᶠ[𝓝[≠] 0]
        fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ) := by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [zero_add, pow_one]
      calc
        (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ) / ζ
          = (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ) * (ζ / ζ) := by ring
        _ = (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ) := by
              rw [div_self hζ, mul_one]
    have hψ0 : ψ 0 = z₀ := diskInvolutiveMobius_apply_zero z₀
    have hlhs_ana : AnalyticAt ℂ
        (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ)) 0 := by
      have h1 : AnalyticAt ℂ (fun ζ : ℂ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - w * ζ) ^ 2)) 0 :=
        analyticAt_const.div ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 2)
          (by simp)
      have h2 : AnalyticAt ℂ (fun ζ ↦ dslope g 0 (ψ ζ)) 0 :=
        AnalyticAt.comp (by rwa [hψ0] : AnalyticAt ℂ (dslope g 0) (ψ 0)) hψ_ana
      exact h1.mul h2
    rw [TauCeti.Contour.residue_congr_nhdsNE hlhs_congr,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hlhs_ana,
      TauCeti.Contour.residue_eq_zero_of_analyticAt (by simpa using htg_ana)]
  · set n : ℕ := m + 1
    set A : ℂ := ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)
    have hA_ne : A ≠ 0 := by
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hneg : ‖w‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg w]
      exact Complex.ofReal_ne_zero.mpr hneg.ne
    let F : ℂ → ℂ := fun z ↦ (w * z - 1) ^ n * dslope g 0 z
    have hF_ana : AnalyticAt ℂ F z₀ :=
      (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).pow n).mul htg_ana
    have hrem_ana := analyticAt_dslopeRem hF_ana n
    have hrhs_congr : (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * dslope g 0 z) =ᶠ[𝓝[≠] z₀]
        fun z ↦ dslopeRem F z₀ n z +
          ∑ j ∈ Finset.range n, dslopeRem F z₀ j z₀ / (z - z₀) ^ (n - j) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      have hF_eq := eq_sum_add_pow_mul_dslopeRem F z₀ n z
      rw [div_pow, div_mul_eq_mul_div]
      change F z / (z - z₀) ^ n = _
      rw [hF_eq, add_div, Finset.sum_div, add_comm]
      congr 1
      · field_simp [hsub_ne]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := (Finset.mem_range.mp hj).le
        have hpow_split : (z - z₀) ^ n = (z - z₀) ^ j * (z - z₀) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjn]
        rw [hpow_split]
        field_simp [hsub_ne]
    have hmero_rhs_term : ∀ j ∈ Finset.range n,
        MeromorphicAt (fun z : ℂ ↦ dslopeRem F z₀ j z₀ / (z - z₀) ^ (n - j)) z₀ := fun j _ ↦
      analyticAt_const.meromorphicAt.fun_div
        ((analyticAt_id.sub analyticAt_const).pow (n - j)).meromorphicAt
    have hrhs_eq : TauCeti.Contour.residue
        (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * dslope g 0 z) z₀ = dslopeRem F z₀ m z₀ := by
      have hsplit_fn : (fun z ↦ dslopeRem F z₀ n z +
            ∑ j ∈ Finset.range n, dslopeRem F z₀ j z₀ / (z - z₀) ^ (n - j)) =
          dslopeRem F z₀ n +
            ∑ j ∈ Finset.range n, fun z ↦ dslopeRem F z₀ j z₀ / (z - z₀) ^ (n - j) := by
        ext z; simp
      rw [TauCeti.Contour.residue_congr_nhdsNE hrhs_congr, hsplit_fn,
        TauCeti.Contour.residue_add hrem_ana.meromorphicAt (MeromorphicAt.sum hmero_rhs_term),
        TauCeti.Contour.residue_eq_zero_of_analyticAt hrem_ana, zero_add,
        TauCeti.Contour.residue_sum _ hmero_rhs_term]
      have hterm_r : ∀ j ∈ Finset.range n,
          TauCeti.Contour.residue (fun z ↦ dslopeRem F z₀ j z₀ / (z - z₀) ^ (n - j)) z₀ =
            if j = m then dslopeRem F z₀ m z₀ else 0 := fun j hj ↦ by
        have hjn : j < n := Finset.mem_range.mp hj
        have hsub : n - j = (n - j - 1) + 1 := by omega
        rw [hsub, TauCeti.Contour.residue_const_div_sub_pow]
        split_ifs with h1 h2 h2
        · have hjm : j = m := by omega
          subst hjm; rfl
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hterm_r, Finset.sum_ite_eq']
      simp [n]
    have hψ0 : ψ 0 = z₀ := diskInvolutiveMobius_apply_zero z₀
    have hrem_comp_ana : AnalyticAt ℂ
        (fun ζ ↦ (A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ)) 0 := by
      have h1 : AnalyticAt ℂ (fun ζ : ℂ ↦ A / (1 - w * ζ) ^ 2) 0 :=
        analyticAt_const.div ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 2)
          (by simp)
      have h2 : AnalyticAt ℂ (fun ζ ↦ dslopeRem F z₀ n (ψ ζ)) 0 :=
        AnalyticAt.comp (by rwa [hψ0] : AnalyticAt ℂ (dslopeRem F z₀ n) (ψ 0)) hψ_ana
      exact h1.mul h2
    have hmid_ana : AnalyticAt ℂ (fun ζ ↦ dslopeRem F z₀ m z₀ / (1 - w * ζ)) 0 :=
      analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
    have hpoly_ana : ∀ j ∈ Finset.range m,
        AnalyticAt ℂ
          (fun ζ ↦ dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) * (1 - w * ζ) ^ (n - j - 2)) 0 :=
      fun j _ ↦ analyticAt_const.mul
        ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow (n - j - 2))
    have hmero_poly : ∀ j ∈ Finset.range m,
        MeromorphicAt (fun ζ ↦ (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
          (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j)) 0 := fun j hj ↦
      (hpoly_ana j hj).meromorphicAt.fun_div
        ((analyticAt_id.sub analyticAt_const).pow (n - j)).meromorphicAt
    have hlhs_congr :
        (fun ζ ↦ (A * ζ / (1 - w * ζ) ^ 2) * dslope g 0 (ψ ζ) / ζ ^ (n + 1)) =ᶠ[𝓝[≠] 0]
        fun ζ ↦ ((A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ) +
          (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1) +
          ∑ j ∈ Finset.range m, (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
            (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j) := by
      have hball_nhds : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      filter_upwards [self_mem_nhdsWithin, hball_nhds] with ζ hζ0 hζ_ball
      have hD_ne : 1 - w * ζ ≠ 0 := one_sub_mul_ne_zero_ball hw (ball_subset_closedBall hζ_ball)
      have hwz₀ : w * z₀ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [z₀]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hA_eq : A = w * z₀ - 1 := by
        dsimp [A]; rw [hwz₀]; push_cast; ring
      have hψ_eq1 : w * ψ ζ - 1 = A / (1 - w * ζ) := by
        dsimp only [ψ]
        rw [diskInvolutiveMobius_apply, starRingEnd_self_apply, hA_eq]
        field_simp [hD_ne]
        ring
      have hψ_eq2 : ψ ζ - z₀ = A * ζ / (1 - w * ζ) := by
        dsimp only [ψ]
        rw [diskInvolutiveMobius_apply, starRingEnd_self_apply, hA_eq, div_sub' hD_ne]
        congr 1; ring
      have hwψ_ne : w * ψ ζ - 1 ≠ 0 := by
        rw [hψ_eq1]; exact div_ne_zero hA_ne hD_ne
      have htg_eq : dslope g 0 (ψ ζ) = F (ψ ζ) / (w * ψ ζ - 1) ^ n := by
        dsimp [F]
        exact (mul_div_cancel_left₀ _ (pow_ne_zero n hwψ_ne)).symm
      rw [htg_eq, eq_sum_add_pow_mul_dslopeRem F z₀ n (ψ ζ), Finset.sum_range_succ, hψ_eq1, hψ_eq2]
      have hsum_match :
          (A / (1 - w * ζ) ^ 2) *
              ((∑ j ∈ Finset.range m, dslopeRem F z₀ j z₀ * (A * ζ / (1 - w * ζ)) ^ j) /
                (A / (1 - w * ζ)) ^ n) / ζ ^ n =
            ∑ j ∈ Finset.range m, (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
              (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j) := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        set k : ℕ := n - j - 2
        have hnk : n = j + (k + 2) := by omega
        have hnj1 : n - j - 1 = k + 1 := by omega
        have hnj : n - j = k + 2 := by omega
        rw [hnj1, hnj]
        conv_lhs => rw [hnk]
        rw [sub_zero, pow_add _ j (k + 2), pow_add _ j (k + 2)]
        have hAp : A ^ j ≠ 0 := pow_ne_zero _ hA_ne
        have hAk : A ^ (k + 2) ≠ 0 := pow_ne_zero _ hA_ne
        have hDp : (1 - w * ζ) ^ j ≠ 0 := pow_ne_zero _ hD_ne
        have hDk : (1 - w * ζ) ^ (k + 2) ≠ 0 := pow_ne_zero _ hD_ne
        have hζj : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
        have hζk : ζ ^ (k + 2) ≠ 0 := pow_ne_zero _ hζ0
        simp only [div_pow, mul_pow, inv_pow]
        rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
        field_simp [hA_ne, hD_ne, hζ0, hAp, hAk, hDp, hDk, hζj, hζk]
        ring
      have hmid_match :
          (A / (1 - w * ζ) ^ 2) *
              (dslopeRem F z₀ m z₀ * (A * ζ / (1 - w * ζ)) ^ m / (A / (1 - w * ζ)) ^ n) /
              ζ ^ n =
            (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1 := by
        change (A / (1 - w * ζ) ^ 2) *
            (dslopeRem F z₀ m z₀ * (A * ζ / (1 - w * ζ)) ^ m / (A / (1 - w * ζ)) ^ (m + 1)) /
            ζ ^ (m + 1) = _
        have hAm : A ^ m ≠ 0 := pow_ne_zero _ hA_ne
        have hDm : (1 - w * ζ) ^ m ≠ 0 := pow_ne_zero _ hD_ne
        have hζm : ζ ^ m ≠ 0 := pow_ne_zero _ hζ0
        rw [sub_zero, pow_one, pow_succ (A / (1 - w * ζ)) m, pow_succ ζ m]
        simp only [div_pow, mul_pow]
        field_simp [hA_ne, hD_ne, hζ0, hAm, hDm, hζm]
      have hrem_match :
          (A / (1 - w * ζ) ^ 2) *
              ((A * ζ / (1 - w * ζ)) ^ n * dslopeRem F z₀ n (ψ ζ) / (A / (1 - w * ζ)) ^ n) /
              ζ ^ n =
            (A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ) := by
        have hAn : A ^ n ≠ 0 := pow_ne_zero _ hA_ne
        have hDn : (1 - w * ζ) ^ n ≠ 0 := pow_ne_zero _ hD_ne
        have hζn : ζ ^ n ≠ 0 := pow_ne_zero _ hζ0
        rw [div_pow, mul_pow, div_pow]
        field_simp [hA_ne, hD_ne, hζ0, hAn, hDn, hζn]
      have hsplit_alg : ∀ x y z q : ℂ,
          (A * ζ / (1 - w * ζ) ^ 2) * ((x + y + z) / q) / (ζ ^ n * ζ) =
            (A / (1 - w * ζ) ^ 2) * (x / q) / ζ ^ n +
              (A / (1 - w * ζ) ^ 2) * (y / q) / ζ ^ n +
              (A / (1 - w * ζ) ^ 2) * (z / q) / ζ ^ n := fun x y z q ↦ by
        calc
          (A * ζ / (1 - w * ζ) ^ 2) * ((x + y + z) / q) / (ζ ^ n * ζ)
            = (A / (1 - w * ζ) ^ 2) * ((x + y + z) / q) / ζ ^ n * (ζ / ζ) := by ring
          _ = (A / (1 - w * ζ) ^ 2) * ((x + y + z) / q) / ζ ^ n := by
                rw [div_self hζ0, mul_one]
          _ = (A / (1 - w * ζ) ^ 2) * (x / q) / ζ ^ n +
                (A / (1 - w * ζ) ^ 2) * (y / q) / ζ ^ n +
                (A / (1 - w * ζ) ^ 2) * (z / q) / ζ ^ n := by
                simp only [add_div, mul_add]
      calc
        (A * ζ / (1 - w * ζ) ^ 2) *
            (((∑ j ∈ Finset.range m, dslopeRem F z₀ j z₀ * (A * ζ / (1 - w * ζ)) ^ j +
                dslopeRem F z₀ m z₀ * (A * ζ / (1 - w * ζ)) ^ m) +
              (A * ζ / (1 - w * ζ)) ^ n * dslopeRem F z₀ n (ψ ζ)) / (A / (1 - w * ζ)) ^ n) /
            ζ ^ (n + 1)
          = (A / (1 - w * ζ) ^ 2) *
              ((∑ j ∈ Finset.range m, dslopeRem F z₀ j z₀ * (A * ζ / (1 - w * ζ)) ^ j) /
                (A / (1 - w * ζ)) ^ n) / ζ ^ n +
            (A / (1 - w * ζ) ^ 2) *
              (dslopeRem F z₀ m z₀ * (A * ζ / (1 - w * ζ)) ^ m / (A / (1 - w * ζ)) ^ n) /
              ζ ^ n +
            (A / (1 - w * ζ) ^ 2) *
              ((A * ζ / (1 - w * ζ)) ^ n * dslopeRem F z₀ n (ψ ζ) / (A / (1 - w * ζ)) ^ n) /
              ζ ^ n := by
              rw [pow_succ ζ n]
              exact hsplit_alg _ _ _ _
        _ = ∑ j ∈ Finset.range m, (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
              (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j) +
            (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1 +
            (A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ) := by
              rw [hsum_match, hmid_match, hrem_match]
        _ = ((A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ) +
              (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1) +
            ∑ j ∈ Finset.range m, (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
              (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j) := by ring
    have hmero_mid : MeromorphicAt
        (fun ζ : ℂ ↦ (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1) 0 :=
      hmid_ana.meromorphicAt.fun_div ((analyticAt_id.sub analyticAt_const).pow 1).meromorphicAt
    have hlhs_eq : TauCeti.Contour.residue
        (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
          dslope g 0 (ψ ζ) / ζ ^ (n + 1)) 0 = dslopeRem F z₀ m z₀ := by
      have hsplit_fn : (fun ζ ↦ ((A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ) +
            (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1) +
            ∑ j ∈ Finset.range m, (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
              (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j)) =
          ((fun ζ ↦ (A / (1 - w * ζ) ^ 2) * dslopeRem F z₀ n (ψ ζ)) +
            (fun ζ ↦ (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1)) +
            ∑ j ∈ Finset.range m, fun ζ ↦ (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
              (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j) := by
        ext ζ; simp
      rw [TauCeti.Contour.residue_congr_nhdsNE hlhs_congr, hsplit_fn,
        TauCeti.Contour.residue_add (hrem_comp_ana.meromorphicAt.add hmero_mid)
          (MeromorphicAt.sum hmero_poly),
        TauCeti.Contour.residue_add hrem_comp_ana.meromorphicAt hmero_mid,
        TauCeti.Contour.residue_eq_zero_of_analyticAt hrem_comp_ana, zero_add]
      have hmid_res : TauCeti.Contour.residue
          (fun ζ ↦ (dslopeRem F z₀ m z₀ / (1 - w * ζ)) / (ζ - 0) ^ 1) 0 = dslopeRem F z₀ m z₀ := by
        simpa using TauCeti.Contour.residue_div_sub_pow_of_analyticAt hmid_ana 0
      have hpoly_zero : ∀ j ∈ Finset.range m,
          TauCeti.Contour.residue (fun ζ ↦ (dslopeRem F z₀ j z₀ * A⁻¹ ^ (n - j - 1) *
            (1 - w * ζ) ^ (n - j - 2)) / (ζ - 0) ^ (n - j)) 0 = 0 := fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        have hnj_eq : n - j = (n - j - 1) + 1 := by omega
        have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hpoly_ana j hj) (n - j - 1)
        rw [← hnj_eq] at hres
        rw [hres, iteratedDeriv_const_mul_field,
          iteratedDeriv_one_sub_mul_pow_eq_zero w (n - j - 2) (n - j - 1) (by omega) 0,
          mul_zero, zero_div]
      rw [hmid_res, TauCeti.Contour.residue_sum _ hmero_poly,
        Finset.sum_eq_zero hpoly_zero, add_zero]
    rw [hlhs_eq, hrhs_eq]

/-- Exact identity equating the $n$-th boundary Fourier coefficient of `eq4DualAtom g w` with the
integrand `theorem3_2_eq4_integrand 1 g n w` of equation (4) for all $w \in \mathbb{D} \setminus
\{0\}$. -/
theorem diskFourierCoeff_eq4DualAtom {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) (n : ℕ) :
    diskFourierCoeff (eq4DualAtom g w) n = theorem3_2_eq4_integrand (fun _ ↦ 1) g n w := by
  obtain ⟨hg_diff, hg_cont⟩ := diskDualLipschitzClass_half_diff_cont hg
  have h1_diff : DifferentiableOn ℂ (fun ζ ↦ g 0 / (1 - w * ζ)) (ball (0 : ℂ) 1) := fun ζ hζ ↦
    ((differentiableAt_const (g 0)).div
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const w).mul differentiableAt_id))
      (one_sub_mul_ne_zero_ball hw (ball_subset_closedBall hζ))).differentiableWithinAt
  have h1_cont : ContinuousOn (fun ζ ↦ g 0 / (1 - w * ζ)) (closedBall (0 : ℂ) 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun ζ hζ ↦ one_sub_mul_ne_zero_ball hw hζ
  have h2_diff : DifferentiableOn ℂ
      (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
        dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ)) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hsplit : (fun u ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * u / (1 - w * u) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) u)) =
        fun u ↦ eq4DualAtom g w u - g 0 / (1 - w * u) := funext fun u ↦ by
      simp only [eq4DualAtom_apply]; ring
    rw [hsplit]
    exact ((differentiableOn_eq4DualAtom hg hw ζ hζ).sub (h1_diff ζ hζ))
  have h2_cont : ContinuousOn
      (fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
        dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ)) (closedBall (0 : ℂ) 1) := by
    have hsplit : (fun u ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * u / (1 - w * u) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) u)) =
        fun u ↦ eq4DualAtom g w u - g 0 / (1 - w * u) := funext fun u ↦ by
      simp only [eq4DualAtom_apply]; ring
    rw [hsplit]
    exact (continuousOn_eq4DualAtom hg hw).sub h1_cont
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        (g 0 / (1 - w * Complex.exp (Complex.I * (θ : ℂ))))) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by
      have hc : Continuous (fun θ : ℝ ↦ g 0 / (1 - w * Complex.exp (Complex.I * (θ : ℂ)))) :=
        h1_cont.comp_continuous
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
          fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))).mul hc) 0 (2 * Real.pi))
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        ((((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w)
            (Complex.exp (Complex.I * (θ : ℂ)))))) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by
      have hc : Continuous (fun θ : ℝ ↦
          (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) *
            dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w)
              (Complex.exp (Complex.I * (θ : ℂ))))) :=
        h2_cont.comp_continuous
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
          fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))).mul hc) 0 (2 * Real.pi))
  have hsplit_fun : eq4DualAtom g w =
      (fun ζ ↦ g 0 / (1 - w * ζ)) +
        fun ζ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2) *
          dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ) := by
    ext ζ; simp [eq4DualAtom_apply]
  rw [hsplit_fun, diskFourierCoeff_add n hint1 hint2,
    diskFourierCoeff_const_div_one_sub_mul (g 0) hw n,
    diskFourierCoeff_eq_residue h2_diff h2_cont n, eq4_regular_part hg_diff hw n,
    eq4_pole_part (g 0) hw0 n, theorem3_2_eq4_integrand_apply, one_mul]
  set z₀ : ℂ := starRingEnd ℂ w
  have hz₀_ne : z₀ ≠ 0 := (map_ne_zero _).mpr hw0
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by simpa [z₀] using hw
  have htg_diffOn : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have htg_ana : AnalyticAt ℂ (dslope g 0) z₀ :=
    htg_diffOn.analyticAt (isOpen_ball.mem_nhds hz₀_mem)
  have hinv_ana : AnalyticAt ℂ (fun z : ℂ ↦ g 0 / z) z₀ :=
    analyticAt_const.div analyticAt_id hz₀_ne
  have hm1 : MeromorphicAt (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * (g 0 / z)) z₀ :=
    (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).meromorphicAt.fun_div
      (analyticAt_id.sub analyticAt_const).meromorphicAt).pow n |>.mul hinv_ana.meromorphicAt
  have hm2 : MeromorphicAt (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * dslope g 0 z) z₀ :=
    (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).meromorphicAt.fun_div
      (analyticAt_id.sub analyticAt_const).meromorphicAt).pow n |>.mul htg_ana.meromorphicAt
  have hcongr_g : (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * (g z / z)) =ᶠ[𝓝[≠] z₀]
      (fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * (g 0 / z)) +
        fun z ↦ ((w * z - 1) / (z - z₀)) ^ n * dslope g 0 z := by
    have hne0 : {z : ℂ | z ≠ 0} ∈ 𝓝[≠] z₀ :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀_ne)
    filter_upwards [hne0] with z hz0
    have hd : dslope g 0 z = (g z - g 0) / z := by
      simp [dslope_of_ne g hz0, slope, inv_mul_eq_div]
    simp only [Pi.add_apply, hd]
    field_simp [hz0]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr_g,
    TauCeti.Contour.residue_add hm1 hm2]
  ring

end Papers.arxiv_2101_05227
