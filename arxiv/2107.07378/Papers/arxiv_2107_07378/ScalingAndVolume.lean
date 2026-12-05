module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Papers.arxiv_2107_07378.BlochExamples
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Function.AreaFormula.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scaling, Image Volume, Bloch-Sphere Spiral, and Local Optimizer Initialization

Formalization of Sections 10, 11, 12, and 13 of Lena Funcke, Tobias Hartung, Karl Jansen,
Stefan Kühn, Manuel Schneider, and Paolo Stornati, *"Best-approximation error for parametric
quantum circuits"* (`arXiv:2107.07378`), from `main.tex`.

## Main definitions

- `hypersphericalCoord`, `optimalScaling`: hyperspherical coordinates on $S^{D-1}$ (Section 10,
  Eq. (45)) and optimal Voronoi scaling $\alpha_C^{\mathrm{opt}}(N)$ (Eq. (46)) using
  `TauCeti.roundSphereVolume`.
- `codimOneParam`, `greedyPathLength`, `volumeEstimateV1`, `paramSpaceSpiral`,
  `volumeEstimateV2`, `pullbackMetric`: codimension-1 circuit parametrization (Section 11,
  Eq. (48)), greedy-path and spiral volume estimates $V_1, V_2$ (Eqs. (49)–(52)), and pullback
  metric tensor $g_{jk}(\theta)$ (Eq. (56)).
- `literalSpiralCircuit`, `repairedSpiralCircuit`, `blochSpiralCurve`: Bloch-sphere spiral
  circuits $R_Z(n\theta) R_Y(\theta)|0\rangle$ and $R_Z(2n\theta) R_Y(\theta)|0\rangle$
  (Section 12, Eq. (57)).
- `energyCost`: variational quantum simulation Hamiltonian expectation value
  $\mathrm{Cost}(\psi) = \langle \psi | H | \psi \rangle$ (Section 13, Eq. (64)).

## Main results

- `norm_hypersphericalCoord`, `hypersphericalCoord_surjective`, `optimalScaling_three`,
  `sqrt_three_mul_pi_bounds`: Section 10 hyperspherical surjectivity and exact $D = 3$ scaling
  $\sqrt{3\pi} N^{-1/2}$ with $3.069 < \sqrt{3\pi} < 3.071$ (Eqs. (45)–(47)).
- `sum_sin_pi_mul_div`, `greedyPathLength_eq`, `volumeEstimateV1_eq`,
  `paramSpaceSpiral_length_eq`, `sphericalSpiralLength_eq_and_lt_paramSpace`,
  `tendsto_volumeEstimateV1_div_V2`, `tendsto_alpha_mul_volumeEstimateV1`,
  `hausdorffMeasure_image_eq_lintegral_sqrt_det_metric`,
  `det_pullbackMetric_ne_zero_iff_linearIndependent`: Section 11 exact trigonometric identities,
  $V_1 / V_2 \to 2 / \pi$, $\alpha V_1(\alpha) \to 4 \pi^{d/2+1} / \Gamma(d/2)$, the
  spherical-vs-parameter arclength comparison, and the genuine Hausdorff-measure area formula
  via `TauCeti`'s `MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`
  (Eqs. (49)–(56)).
- `deriv_blochSpiralCurve_norm_sq`, `blochSpiralCurve_arclength`,
  `blochSpiral_volume_bound_eq`, `literalSpiralCircuit_phase_counterexample`,
  `modPi_disagreement_counterexample`: Section 12 exact metric determinant $1 + 4n^2\sin^2\theta$,
  arclength $4E(-4n^2)$, volume bound $\pi / E(-4n^2)$ (Eqs. (58)–(61)), and phase and
  $\bmod\,\pi$ counterexamples for literal Eq. (57).
- `equatorial_spiral_perturbation_instability`, `energyCost_im_eq_zero`,
  `energyCost_lipschitz_on_unit_sphere`, `voronoi_multistart_selection`: Section 13 perturbation
  sensitivity, Hamiltonian cost regularity, and Voronoi multi-start selection guarantee.
-/

public section

namespace Papers.arxiv_2107_07378

open scoped RealInnerProductSpace MeasureTheory Matrix
open Cslib.Quantum

/-! ### Section 10: Hyperspherical coordinates and optimal Voronoi scaling (Eqs. (45)–(47)) -/

/-- Hyperspherical coordinate map `φ : Fin n → ℝ ↦ x ∈ ℝ^{n+1}` on the unit sphere `S^n`
(Section 10, Eq. (45), with `D = n + 1`):
`x_0 = cos φ_0`, `x_k = (∏_{j < k} sin φ_j) cos φ_k`, `x_n = ∏_{j < n} sin φ_j`. -/
noncomputable def hypersphericalCoord : (n : ℕ) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))
  | 0, _ => WithLp.toLp 2 ![1]
  | n + 1, φ =>
      WithLp.toLp 2 (Fin.cons (Real.cos (φ 0))
        (fun i : Fin (n + 1) ↦ Real.sin (φ 0) * (hypersphericalCoord n (φ ∘ Fin.succ)).ofLp i))

/-- Every hyperspherical coordinate vector has unit Euclidean norm. -/
theorem norm_hypersphericalCoord (n : ℕ) (φ : Fin n → ℝ) :
    ‖hypersphericalCoord n φ‖ = 1 := by
  induction n with
  | zero =>
    have hsq : ‖hypersphericalCoord 0 φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hypersphericalCoord]
    nlinarith [norm_nonneg (hypersphericalCoord 0 φ)]
  | succ n ih =>
    have hsq : ‖hypersphericalCoord (n + 1) φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [hypersphericalCoord, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs,
        mul_pow]
      rw [← Finset.mul_sum]
      have htail : ∑ i : Fin (n + 1), ((hypersphericalCoord n (φ ∘ Fin.succ)).ofLp i) ^ 2 = 1 := by
        have h := ih (φ ∘ Fin.succ)
        have h2 : ‖hypersphericalCoord n (φ ∘ Fin.succ)‖ ^ 2 = 1 := by rw [h]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h2
        simpa only [Real.norm_eq_abs, sq_abs] using h2
      rw [htail, mul_one]
      exact Real.cos_sq_add_sin_sq (φ 0)
    nlinarith [norm_nonneg (hypersphericalCoord (n + 1) φ)]

/-- Explicit product formula for coordinate `k < n` of `hypersphericalCoord` (Eq. (45)). -/
theorem hypersphericalCoord_apply_lt : ∀ (n : ℕ) (φ : Fin n → ℝ) (k : Fin n),
    (hypersphericalCoord n φ).ofLp k.castSucc =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), Real.sin (φ j)) * Real.cos (φ k)
  | 0, _, k => Fin.elim0 k
  | n + 1, φ, k => by
    cases k using Fin.cases with
    | zero =>
      simp [hypersphericalCoord]
    | succ k' =>
      change Real.sin (φ 0) * (hypersphericalCoord n (φ ∘ Fin.succ)).ofLp k'.castSucc = _
      rw [hypersphericalCoord_apply_lt n (φ ∘ Fin.succ) k']
      have hfilt :
          Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < k'.succ.1) =
            insert 0 ((Finset.univ.filter (fun j : Fin n ↦ j.1 < k'.1)).map
              ⟨Fin.succ, Fin.succ_injective n⟩) := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simp
      have h0not : (0 : Fin (n + 1)) ∉
          (Finset.univ.filter (fun j : Fin n ↦ j.1 < k'.1)).map
            ⟨Fin.succ, Fin.succ_injective n⟩ := by
        simp
      rw [hfilt, Finset.prod_insert h0not, Finset.prod_map]
      simp [mul_assoc]

/-- Explicit product formula for the last coordinate of `hypersphericalCoord` (Eq. (45)). -/
theorem hypersphericalCoord_apply_last : ∀ (n : ℕ) (φ : Fin n → ℝ),
    (hypersphericalCoord n φ).ofLp (Fin.last n) = ∏ j : Fin n, Real.sin (φ j)
  | 0, _ => by simp [hypersphericalCoord]
  | n + 1, φ => by
    change Real.sin (φ 0) * (hypersphericalCoord n (φ ∘ Fin.succ)).ofLp (Fin.last n) = _
    rw [hypersphericalCoord_apply_last n (φ ∘ Fin.succ), Fin.prod_univ_succ]
    rfl

/-- Section 10 (Eq. (45)): for `n ≥ 1`, `hypersphericalCoord n` maps onto the entire unit sphere
`S^n = OrthodromicSphere (EuclideanSpace ℝ (Fin (n + 1)))`. -/
theorem hypersphericalCoord_surjective : ∀ {n : ℕ}, 1 ≤ n →
    ∀ x : OrthodromicSphere (EuclideanSpace ℝ (Fin (n + 1))),
      ∃ φ : Fin n → ℝ, hypersphericalCoord n φ = x.val
  | 0, hn, _ => by omega
  | 1, _, x => by
    set a := x.val.ofLp 0
    set b := x.val.ofLp 1
    have hsq : a ^ 2 + b ^ 2 = 1 := by
      have h2 : ‖x.val‖ ^ 2 = 1 := by rw [x.norm_eq_one]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    set z : ℂ := ⟨a, b⟩
    have hz_norm : ‖z‖ = 1 := by
      have h2 : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp only [z]; linarith
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    refine ⟨fun _ ↦ z.arg, ?_⟩
    ext i
    fin_cases i
    · change Real.cos z.arg = a
      rw [Complex.cos_arg hz_ne, hz_norm, div_one]
    · change Real.sin z.arg * (1 : ℝ) = b
      rw [mul_one, Complex.sin_arg, hz_norm, div_one]
  | n + 2, _, x => by
    set x0 := x.val.ofLp 0
    set tail : EuclideanSpace ℝ (Fin (n + 2)) :=
      WithLp.toLp 2 (fun i : Fin (n + 2) ↦ x.val.ofLp i.succ)
    have hsq : x0 ^ 2 + ‖tail‖ ^ 2 = 1 := by
      have h2 : ‖x.val‖ ^ 2 = 1 := by rw [x.norm_eq_one]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h2
      have htail : ‖tail‖ ^ 2 = ∑ i : Fin (n + 2), ‖x.val.ofLp i.succ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [← htail] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    have hx0_1 : -1 ≤ x0 := by nlinarith [sq_nonneg ‖tail‖]
    have hx0_2 : x0 ≤ 1 := by nlinarith [sq_nonneg ‖tail‖]
    set φ0 := Real.arccos x0
    have hcos0 : Real.cos φ0 = x0 := Real.cos_arccos hx0_1 hx0_2
    have hsin0 : Real.sin φ0 = ‖tail‖ := by
      rw [Real.sin_arccos]
      have : 1 - x0 ^ 2 = ‖tail‖ ^ 2 := by linarith
      rw [this, Real.sqrt_sq (norm_nonneg tail)]
    by_cases htail0 : ‖tail‖ = 0
    · have htail_eq : tail = 0 := norm_eq_zero.mp htail0
      refine ⟨Fin.cons φ0 (fun _ ↦ 0), ?_⟩
      ext i
      cases i using Fin.cases with
      | zero =>
        change Real.cos φ0 = x0
        exact hcos0
      | succ j =>
        change Real.sin φ0 * _ = x.val.ofLp j.succ
        have hj : x.val.ofLp j.succ = 0 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v.ofLp j) htail_eq
          simpa [tail] using this
        rw [hsin0, htail0, zero_mul, hj]
    · have htail_pos : 0 < ‖tail‖ := lt_of_le_of_ne (norm_nonneg tail) (Ne.symm htail0)
      let y : OrthodromicSphere (EuclideanSpace ℝ (Fin (n + 2))) :=
        ⟨(‖tail‖⁻¹ : ℝ) • tail, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htail_pos.le),
            inv_mul_cancel₀ htail0]⟩
      rcases hypersphericalCoord_surjective (n := n + 1) (by omega) y with ⟨ψ, hψ⟩
      refine ⟨Fin.cons φ0 ψ, ?_⟩
      ext i
      cases i using Fin.cases with
      | zero =>
        change Real.cos φ0 = x0
        exact hcos0
      | succ j =>
        change Real.sin φ0 * (hypersphericalCoord (n + 1) (Fin.cons φ0 ψ ∘ Fin.succ)).ofLp j =
          x.val.ofLp j.succ
        have hcomp : Fin.cons φ0 ψ ∘ Fin.succ = ψ := by ext k; rfl
        rw [hcomp, hψ]
        change Real.sin φ0 * (‖tail‖⁻¹ * x.val.ofLp j.succ) = x.val.ofLp j.succ
        rw [hsin0, ← mul_assoc, mul_inv_cancel₀ htail0, one_mul]

/-- Surface area of the `(D - 1)`-dimensional unit sphere in `ℝ^D` via `TauCeti.roundSphereVolume`:
`vol(S^{D-1}) = 2 π^{D/2} / Γ(D/2)` (Section 10, line 486). -/
theorem roundSphereVolume_pred_eq {D : ℕ} (hD : 1 ≤ D) :
    TauCeti.roundSphereVolume (D - 1) =
      2 * Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2) := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : (((D - 1 : ℕ) : ℝ) + 1) = (D : ℝ) := by
    rw [Nat.cast_sub hD, Nat.cast_one]; ring
  rw [hcast]

/-- Surface area of the 2-sphere `S² ⊂ ℝ³` is `4π`. -/
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow : Real.pi ^ ((1 / 2 : ℝ) + 1) = Real.sqrt Real.pi * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne]
  ring

/-- Theoretically optimal Voronoi scaling `α_C^opt(N)` on `S^{D-1} ⊂ ℝ^D`
(Section 10, Eq. (46)). -/
noncomputable def optimalScaling (D : ℕ) (N : ℝ) : ℝ :=
  (TauCeti.roundSphereVolume (D - 1) / N) ^ ((1 : ℝ) / ((D : ℝ) - 1)) * (Real.sqrt D / 2)

/-- Section 10, Eq. (47): on the Bloch sphere (`D = 3`),
`α_C^opt(N) = √(3π) N^{-1/2}` for every `N > 0`. -/
theorem optimalScaling_three {N : ℝ} (hN : 0 < N) :
    optimalScaling 3 N = Real.sqrt (3 * Real.pi) * N ^ (-(1 / 2 : ℝ)) := by
  unfold optimalScaling
  have hsub : (3 : ℕ) - 1 = 2 := rfl
  have hexp : (1 : ℝ) / ((3 : ℕ) - 1 : ℝ) = (1 / 2 : ℝ) := by norm_num
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hsub, roundSphereVolume_two, hexp, h3, Real.div_rpow (by positivity) hN.le,
    div_eq_mul_inv, ← Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- Section 10 (Eq. (47), `≈ 3.07`): rigorous enclosure `3.069 < √(3π) < 3.071`. -/
theorem sqrt_three_mul_pi_bounds :
    3.069 < Real.sqrt (3 * Real.pi) ∧ Real.sqrt (3 * Real.pi) < 3.071 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq : Real.sqrt (3 * Real.pi) ^ 2 = 3 * Real.pi := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (3 * Real.pi) := Real.sqrt_nonneg _
  constructor
  · nlinarith only [hpi_lo, hsq, hnn]
  · nlinarith only [hpi_hi, hsq, hnn]

/-! ### Section 11: Image volume estimates and Hausdorff area formula (Eqs. (48)–(56)) -/

/-- Codimension-1 circuit parametrization from Section 11, Eq. (48):
`(cos(γ₁(θ₁)), sin(γ₁(θ₁)) cos(γ₂(θ₁)), sin(γ₁(θ₁)) sin(γ₂(θ₁)) σ(y))` in `ℝ^{d+2}`. -/
noncomputable def codimOneParam {P : Type*} {d : ℕ} (γ₁ γ₂ : ℝ → ℝ)
    (σ : P → EuclideanSpace ℝ (Fin d)) (θ₁ : ℝ) (y : P) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons (Real.cos (γ₁ θ₁))
    (Fin.cons (Real.sin (γ₁ θ₁) * Real.cos (γ₂ θ₁))
      (fun i : Fin d ↦ Real.sin (γ₁ θ₁) * Real.sin (γ₂ θ₁) * (σ y).ofLp i)))

/-- Section 11 (Eq. (48)): `codimOneParam` maps into the unit sphere whenever `‖σ y‖ = 1`. -/
theorem norm_codimOneParam {P : Type*} {d : ℕ} (γ₁ γ₂ : ℝ → ℝ)
    (σ : P → EuclideanSpace ℝ (Fin d)) (θ₁ : ℝ) {y : P} (hσ : ‖σ y‖ = 1) :
    ‖codimOneParam γ₁ γ₂ σ θ₁ y‖ = 1 := by
  have hsq : ‖codimOneParam γ₁ γ₂ σ θ₁ y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [codimOneParam, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [← Finset.mul_sum]
    have hσ_sq : ∑ i : Fin d, ((σ y).ofLp i) ^ 2 = 1 := by
      have h2 : ‖σ y‖ ^ 2 = 1 := by rw [hσ]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    rw [hσ_sq, mul_one]
    have h1 := Real.sin_sq_add_cos_sq (γ₂ θ₁)
    have h2 := Real.sin_sq_add_cos_sq (γ₁ θ₁)
    nlinarith
  nlinarith [norm_nonneg (codimOneParam γ₁ γ₂ σ θ₁ y)]

private lemma real_cot_eq_cos_div_sin (x : ℝ) : Real.cot x = Real.cos x / Real.sin x := by
  rw [← Real.tan_inv_eq_cot, Real.tan_eq_sin_div_cos, inv_div]

private lemma sum_Ico_sub_succ_eq {f : ℕ → ℝ} : ∀ {n : ℕ}, 1 ≤ n →
    ∑ j ∈ Finset.Ico 1 n, (f j - f (j + 1)) = f 1 - f n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
        sum_Ico_sub_succ_eq (by omega : 1 ≤ n + 1)]
      ring

/-- Exact trigonometric sum identity used in Section 11, Eq. (49):
`∑_{j=1}^{n-1} sin(π j / n) = cot(π / (2n))` for all `n ≥ 1`. -/
theorem sum_sin_pi_mul_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) =
      Real.cot (Real.pi / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have harg_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (n : ℝ)) < Real.pi := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hstep : ∀ j : ℕ,
      2 * Real.sin (Real.pi / (2 * (n : ℝ))) * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) =
        Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ))) -
          Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) := by
    intro j
    have h1 : Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ)) =
        Real.pi * (j : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)) := by field_simp
    have h2 : Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) =
        Real.pi * (j : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ)) := by field_simp
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have htele :
      ∑ j ∈ Finset.Ico 1 n,
          (Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ))) -
            Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)))) =
        Real.cos (Real.pi / (2 * (n : ℝ))) -
          Real.cos (Real.pi - Real.pi / (2 * (n : ℝ))) := by
    let f : ℕ → ℝ := fun j ↦ Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ)))
    have hf : ∀ j : ℕ,
        Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) = f (j + 1) := by
      intro j; dsimp only [f]; congr 1; push_cast; ring
    have hcongr : ∑ j ∈ Finset.Ico 1 n,
        (Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ))) -
          Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)))) =
        ∑ j ∈ Finset.Ico 1 n, (f j - f (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hf j]
    rw [hcongr, sum_Ico_sub_succ_eq hn]
    dsimp only [f]
    have h1 : Real.pi * (2 * ((1 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) = Real.pi / (2 * (n : ℝ)) := by
      push_cast; ring
    have h2 : Real.pi * (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) =
        Real.pi - Real.pi / (2 * (n : ℝ)) := by field_simp
    rw [h1, h2]
  have hmul :
      2 * Real.sin (Real.pi / (2 * (n : ℝ))) *
          ∑ j ∈ Finset.Ico 1 n, Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) =
        2 * Real.cos (Real.pi / (2 * (n : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.Ico 1 n,
            2 * Real.sin (Real.pi / (2 * (n : ℝ))) * Real.sin (Real.pi * (j : ℝ) / (n : ℝ))
        = ∑ j ∈ Finset.Ico 1 n,
            (Real.cos (Real.pi * (2 * (j : ℝ) - 1) / (2 * (n : ℝ))) -
              Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)))) :=
          Finset.sum_congr rfl fun j _ ↦ hstep j
      _ = Real.cos (Real.pi / (2 * (n : ℝ))) -
            Real.cos (Real.pi - Real.pi / (2 * (n : ℝ))) := htele
      _ = 2 * Real.cos (Real.pi / (2 * (n : ℝ))) := by rw [Real.cos_pi_sub]; ring
  rw [real_cot_eq_cos_div_sin, eq_div_iff hsin_pos.ne']
  linarith

/-- Greedy north-to-south latitude path length `ℓ₁` for `2 α_C = π / n` (Section 11, Eq. (49)). -/
noncomputable def greedyPathLength (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.pi / (n : ℝ)) +
    ∑ j ∈ Finset.Ico 1 n, (2 * Real.pi * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) -
      Real.pi / (n : ℝ))

/-- Section 11, Eq. (49): `ℓ₁ = 2 α_C + ∑_{j=1}^{n-1} 2π sin(πj/n) = π/n + 2π cot(π/(2n))`. -/
theorem greedyPathLength_eq {n : ℕ} (hn : 1 ≤ n) :
    greedyPathLength n = Real.pi / (n : ℝ) + 2 * Real.pi * Real.cot (Real.pi / (2 * (n : ℝ))) := by
  unfold greedyPathLength
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.mul_sum, sum_sin_pi_mul_div hn]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  field_simp [hn_pos.ne']
  ring

/-- Greedy-path lower volume estimate `V₁(d, α) = (2α + 2π cot α) vol(S^{d-1})`
(Section 11, Eq. (50), where `d = dim M ≥ 1`). -/
noncomputable def volumeEstimateV1 (d : ℕ) (α : ℝ) : ℝ :=
  (2 * α + 2 * Real.pi * Real.cot α) * TauCeti.roundSphereVolume (d - 1)

/-- Section 11, Eq. (50): `V₁ = 4 π^{d/2} (α + π cot α) / Γ(d/2)`. -/
theorem volumeEstimateV1_eq {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    volumeEstimateV1 d α =
      4 * Real.pi ^ ((d : ℝ) / 2) * (α + Real.pi * Real.cot α) / Real.Gamma ((d : ℝ) / 2) := by
  unfold volumeEstimateV1
  rw [roundSphereVolume_pred_eq hd]
  ring

/-- Spiral volume estimate `V₂(d, α)` from Section 11, Eq. (52) (`d = dim M ≥ 1`). -/
noncomputable def volumeEstimateV2 (d : ℕ) (α : ℝ) : ℝ :=
  Real.pi * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2) * TauCeti.roundSphereVolume (d - 1)

/-- Section 11, Eq. (52): `V₂ = 2 π^{d/2 + 1} √(1 + π² / α²) / Γ(d/2)`. -/
theorem volumeEstimateV2_eq {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    volumeEstimateV2 d α =
      2 * Real.pi ^ ((d : ℝ) / 2 + 1) * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2) /
        Real.Gamma ((d : ℝ) / 2) := by
  unfold volumeEstimateV2
  rw [roundSphereVolume_pred_eq hd, Real.rpow_add Real.pi_pos, Real.rpow_one]
  ring

/-- Parameter-space curve `γ(t) = (π t, 2π n t) ∈ ℝ²` from Section 11, Eq. (51). -/
noncomputable def paramSpaceSpiral (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.pi * t, 2 * Real.pi * (n : ℝ) * t]

/-- Section 11, Eq. (51): the parameter-space Euclidean length `∫_0^1 ‖γ'(t)‖ dt` equals
`√(π² + 4π² n²)`. -/
theorem paramSpaceSpiral_length_eq (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖deriv (paramSpaceSpiral n) t‖) =
      Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 2 * Real.pi * (n : ℝ)]
  have hlin : paramSpaceSpiral n = fun t : ℝ ↦ t • v := by
    ext t i
    fin_cases i
    · change Real.pi * t = t * Real.pi; ring
    · change 2 * Real.pi * (n : ℝ) * t = t * (2 * Real.pi * (n : ℝ)); ring
  have hderiv : ∀ t : ℝ, deriv (paramSpaceSpiral n) t = v := by
    intro t
    rw [hlin]
    have h := (hasDerivAt_id t).smul_const v
    simpa using h.deriv
  have hnorm : ‖v‖ = Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    have hsq : ‖v‖ ^ 2 = Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  simp only [hderiv, hnorm, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Spherical vs. parameter-space spiral arclength (Section 11, Eq. (51)): the true spherical
arclength on `S²` of the spiral `(π t, 2π n t)` is
`∫_0^1 √(π² + 4π² n² sin²(π t)) dt = 2 E(-4n²)`, which is strictly smaller than the
parameter-space length `√(π² + 4π² n²)` for every `n ≥ 1`. -/
theorem sphericalSpiralLength_eq_and_lt_paramSpace {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1,
        Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2)) =
        2 * completeEllipticE (-4 * (n : ℝ) ^ 2) ∧
      2 * completeEllipticE (-4 * (n : ℝ) ^ 2) <
        Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
  have hfactor : ∀ t : ℝ,
      Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2) =
        Real.pi * Real.sqrt (1 + 4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2) := by
    intro t
    have heq : Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2 =
        Real.pi ^ 2 * (1 + 4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hint :
      (∫ t in (0 : ℝ)..1,
          Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.sin (Real.pi * t) ^ 2)) =
        2 * completeEllipticE (-4 * (n : ℝ) ^ 2) := by
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ Real.sqrt (1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2)) Real.pi_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul,
      integral_zero_pi_sqrt_one_add_mul_sin_sq (4 * (n : ℝ) ^ 2)]
    ring_nf
  have hlt : 2 * completeEllipticE (-4 * (n : ℝ) ^ 2) <
      Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    have hc : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by positivity
    have h1 := two_mul_completeEllipticE_lt_pi_mul_sqrt hc
    have h2 : Real.pi * Real.sqrt (1 + 4 * (n : ℝ) ^ 2) =
        Real.sqrt (Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      have heq : Real.pi ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 =
          Real.pi ^ 2 * (1 + 4 * (n : ℝ) ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
    simpa only [neg_mul, h2] using h1
  exact ⟨hint, hlt⟩

private lemma tendsto_mul_cot_zero_right :
    Filter.Tendsto (fun α : ℝ ↦ α * Real.cot α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsin_div : Filter.Tendsto (fun α : ℝ ↦ Real.sin α / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx ↦ ne_of_gt hx
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).mono_left
      (nhdsWithin_mono 0 hsub)
    simpa [smul_eq_mul, div_eq_inv_mul] using hd
  have hcos : Filter.Tendsto Real.cos (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
  have hdiv : Filter.Tendsto (fun α : ℝ ↦ Real.cos α / (Real.sin α / α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 1)) :=
    hcos.div hsin_div one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [real_cot_eq_cos_div_sin]
  field_simp [hα.ne']

/-- Section 11, Eq. (53): `lim_{α → 0⁺} V₁(d, α) / V₂(d, α) = 2 / π` for every `d : ℕ`. -/
theorem tendsto_volumeEstimateV1_div_V2 (d : ℕ) :
    Filter.Tendsto (fun α : ℝ ↦ volumeEstimateV1 d α / volumeEstimateV2 d α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.pi)) := by
  have hvol_ne : TauCeti.roundSphereVolume (d - 1) ≠ 0 :=
    (TauCeti.roundSphereVolume_pos (d - 1)).ne'
  have hnum : Filter.Tendsto (fun α : ℝ ↦ 2 * α ^ 2 + 2 * Real.pi * (α * Real.cot α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    have h0 : Filter.Tendsto (fun α : ℝ ↦ 2 * α ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun α : ℝ ↦ 2 * α ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := tendsto_mul_cot_zero_right.const_mul (2 * Real.pi)
    simpa using h0.add h1
  have hden : Filter.Tendsto (fun α : ℝ ↦ Real.pi * Real.sqrt (α ^ 2 + Real.pi ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2)) := by
    have hc : Continuous (fun α : ℝ ↦ Real.pi * Real.sqrt (α ^ 2 + Real.pi ^ 2)) := by fun_prop
    have h : Filter.Tendsto (fun α : ℝ ↦ Real.pi * Real.sqrt (α ^ 2 + Real.pi ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * Real.sqrt ((0 : ℝ) ^ 2 + Real.pi ^ 2))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_den : Real.pi * Real.sqrt ((0 : ℝ) ^ 2 + Real.pi ^ 2) = Real.pi ^ 2 := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq Real.pi_pos.le, sq]
    rw [hlim_den] at h
    exact h
  have hq := hnum.div hden (pow_ne_zero 2 Real.pi_pos.ne')
  have hlim : 2 * Real.pi / Real.pi ^ 2 = 2 / Real.pi := by
    field_simp [Real.pi_pos.ne']
  rw [hlim] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp only [Pi.div_apply]
  unfold volumeEstimateV1 volumeEstimateV2
  have hsqrt : α * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2) = Real.sqrt (α ^ 2 + Real.pi ^ 2) := by
    calc α * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2)
        = Real.sqrt (α ^ 2) * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2) := by
            rw [Real.sqrt_sq hα.le]
      _ = Real.sqrt (α ^ 2 * (1 + Real.pi ^ 2 / α ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg α) _).symm
      _ = Real.sqrt (α ^ 2 + Real.pi ^ 2) := by
            congr 1; field_simp [hα.ne']
  symm
  rw [mul_div_mul_right _ _ hvol_ne, ← mul_div_mul_left _ _ hα.ne']
  have hnum_eq : α * (2 * α + 2 * Real.pi * Real.cot α) =
      2 * α ^ 2 + 2 * Real.pi * (α * Real.cot α) := by ring
  have hden_eq : α * (Real.pi * Real.sqrt (1 + Real.pi ^ 2 / α ^ 2)) =
      Real.pi * Real.sqrt (α ^ 2 + Real.pi ^ 2) := by
    rw [← mul_assoc, mul_comm α Real.pi, mul_assoc, hsqrt]
  rw [hnum_eq, hden_eq]

/-- Section 11, Eq. (54): `lim_{α → 0⁺} α · V₁(d, α) = 4 π^{d/2 + 1} / Γ(d/2)` for `d ≥ 1`. -/
theorem tendsto_alpha_mul_volumeEstimateV1 {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun α : ℝ ↦ α * volumeEstimateV1 d α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * Real.pi ^ ((d : ℝ) / 2 + 1) / Real.Gamma ((d : ℝ) / 2))) := by
  have hinner : Filter.Tendsto (fun α : ℝ ↦ 2 * α ^ 2 + 2 * Real.pi * (α * Real.cot α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    have h0 : Filter.Tendsto (fun α : ℝ ↦ 2 * α ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun α : ℝ ↦ 2 * α ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0.add (tendsto_mul_cot_zero_right.const_mul (2 * Real.pi))
  have hprod := hinner.mul_const (TauCeti.roundSphereVolume (d - 1))
  have hlim : 2 * Real.pi * TauCeti.roundSphereVolume (d - 1) =
      4 * Real.pi ^ ((d : ℝ) / 2 + 1) / Real.Gamma ((d : ℝ) / 2) := by
    rw [roundSphereVolume_pred_eq hd, Real.rpow_add Real.pi_pos, Real.rpow_one]
    ring
  rw [hlim] at hprod
  refine hprod.congr fun α ↦ ?_
  unfold volumeEstimateV1
  ring

/-- Pullback metric tensor `g_{jk}(θ) = ⟨∂_j C(θ), ∂_k C(θ)⟩_ℝ` of a differentiable map
`C : ℝ^d → ℝ^D` (Section 11, Eq. (56)). -/
noncomputable def pullbackMetric {d D : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ (fun j : Fin d ↦ fderiv ℝ C θ (EuclideanSpace.single j 1))

/-- Section 11 (line 549): `det g(θ) ≠ 0` iff the coordinate partial derivatives `∂_j C(θ)` are
linearly independent over `ℝ`. -/
theorem det_pullbackMetric_ne_zero_iff_linearIndependent {d D : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (pullbackMetric C θ).det ≠ 0 ↔
      LinearIndependent ℝ (fun j : Fin d ↦ fderiv ℝ C θ (EuclideanSpace.single j 1)) := by
  unfold pullbackMetric
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- `√(det g(θ))` equals the Euclidean area Jacobian `(fderiv ℝ C θ).normDet`. -/
theorem sqrt_det_pullbackMetric_eq_normDet {d D : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (pullbackMetric C θ).det = (fderiv ℝ C θ).toLinearMap.normDet := by
  have hsq := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ C θ).toLinearMap
    (EuclideanSpace.basisFun (Fin d) ℝ)
  have hgram : Matrix.gram ℝ (fun j : Fin d ↦ (fderiv ℝ C θ).toLinearMap
      (EuclideanSpace.basisFun (Fin d) ℝ j)) = pullbackMetric C θ := by
    unfold pullbackMetric
    congr 1
    ext j
    simp [EuclideanSpace.basisFun_apply]
  rw [hgram] at hsq
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  rw [← hsq, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- Section 11, Eq. (55): genuine `d`-dimensional Euclidean Hausdorff volume formula
`vol(C(Ω)) = ∫_Ω √(det g(θ)) dθ` via `TauCeti`'s area formula. -/
theorem hausdorffMeasure_image_eq_lintegral_sqrt_det_metric {d D : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hdiff : ∀ θ ∈ Ω, DifferentiableAt ℝ C θ)
    (hinj_df : ∀ θ ∈ Ω, Function.Injective (fderiv ℝ C θ))
    (hinj : Set.InjOn C Ω) :
    ∫⁻ θ in Ω, ENNReal.ofReal (Real.sqrt (pullbackMetric C θ).det) =
      μHE[d] (C '' Ω) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    hΩ hdiff hinj_df hinj
  rw [hfin] at harea
  rw [← harea]
  refine MeasureTheory.setLIntegral_congr_fun hΩ fun θ _ ↦ ?_
  rw [sqrt_det_pullbackMetric_eq_normDet]

/-! ### Section 12: Bloch-sphere spiral example (Eqs. (57)–(61)) -/

/-- Literal circuit expression printed in Section 12, Eq. (57) line 555:
`R_Z(n θ) R_Y(θ) |0⟩`. -/
noncomputable def literalSpiralCircuit (n : ℕ) (θ : ℝ) : Qubits 1 :=
  fullBlochCircuit θ ((n : ℝ) * θ)

/-- Repaired spiral circuit `R_Z(2 n θ) R_Y(θ) |0⟩` producing the relative phase `e^{2 i n θ}`
and Bloch curve `(sin θ cos(2nθ), sin θ sin(2nθ), cos θ)` used in Section 12, Eqs. (57)–(61). -/
noncomputable def repairedSpiralCircuit (n : ℕ) (θ : ℝ) : Qubits 1 :=
  fullBlochCircuit θ (2 * (n : ℝ) * θ)

/-- Smooth Bloch-sphere spiral curve `γ_n(θ) = (sin θ cos(2nθ), sin θ sin(2nθ), cos θ)`
associated with `repairedSpiralCircuit n θ` (Section 12). -/
noncomputable def blochSpiralCurve (n : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  blochCoord θ (2 * (n : ℝ) * θ)

theorem blochVector_repairedSpiralCircuit (n : ℕ) (θ : ℝ) :
    blochVector (repairedSpiralCircuit n θ) = blochSpiralCurve n θ :=
  blochVector_fullBlochCircuit θ (2 * (n : ℝ) * θ)

theorem blochVector_literalSpiralCircuit (n : ℕ) (θ : ℝ) :
    blochVector (literalSpiralCircuit n θ) = blochCoord θ ((n : ℝ) * θ) :=
  blochVector_fullBlochCircuit θ ((n : ℝ) * θ)

/-- Counterexample (Section 12, Eq. (57), lines 555–556): `R_Z(nθ) R_Y(θ)|0⟩` has
relative phase `e^{i n θ}` rather than `e^{2 i n θ}`. At `n = 1, θ = π / 2`, its Bloch vector is
`(0, 1, 0) ≠ (-1, 0, 0) = blochSpiralCurve 1 (π / 2)`. -/
theorem literalSpiralCircuit_phase_counterexample :
    blochVector (literalSpiralCircuit 1 (Real.pi / 2)) ≠ blochSpiralCurve 1 (Real.pi / 2) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  rw [blochVector_literalSpiralCircuit] at h0
  change (blochCoord (Real.pi / 2) ((1 : ℕ) * (Real.pi / 2))).ofLp 0 =
    (blochCoord (Real.pi / 2) (2 * (1 : ℕ) * (Real.pi / 2))).ofLp 0 at h0
  rw [blochCoord_ofLp_zero, blochCoord_ofLp_zero] at h0
  have h1 : ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by norm_num
  have h2 : 2 * ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [h1, h2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi] at h0
  norm_num at h0

/-- Counterexample (Section 12, lines 556 & 570–575): replacing `θ` by `θ mod π`
flips the sign of the Bloch `z`-coordinate `cos θ` on `(π, 2π)`: at `θ = 5π / 4`,
`cos(5π/4) = -√2/2 ≠ √2/2 = cos(5π/4 - π)`. -/
theorem modPi_disagreement_counterexample :
    (blochSpiralCurve 1 (5 * Real.pi / 4)).ofLp 2 ≠ Real.cos (5 * Real.pi / 4 - Real.pi) := by
  change (blochCoord (5 * Real.pi / 4) _).ofLp 2 ≠ Real.cos (5 * Real.pi / 4 - Real.pi)
  rw [blochCoord_ofLp_two]
  have h1 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h2 : 5 * Real.pi / 4 - Real.pi = Real.pi / 4 := by ring
  rw [h2, h1, Real.cos_add_pi, Real.cos_pi_div_four]
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-- Exact velocity vector of `blochSpiralCurve n` at any `θ : ℝ`. -/
theorem hasDerivAt_blochSpiralCurve (n : ℕ) (θ : ℝ) :
    HasDerivAt (blochSpiralCurve n)
      (WithLp.toLp 2 ![
        Real.cos θ * Real.cos (2 * (n : ℝ) * θ) -
          2 * (n : ℝ) * Real.sin θ * Real.sin (2 * (n : ℝ) * θ),
        Real.cos θ * Real.sin (2 * (n : ℝ) * θ) +
          2 * (n : ℝ) * Real.sin θ * Real.cos (2 * (n : ℝ) * θ),
        -Real.sin θ]) θ := by
  have hφ : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * t) (2 * (n : ℝ)) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * (n : ℝ))
  have h0 : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos (2 * (n : ℝ) * t))
      (Real.cos θ * Real.cos (2 * (n : ℝ) * θ) -
        2 * (n : ℝ) * Real.sin θ * Real.sin (2 * (n : ℝ) * θ)) θ := by
    have h := (Real.hasDerivAt_sin θ).mul (hφ.cos)
    convert h using 1; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sin (2 * (n : ℝ) * t))
      (Real.cos θ * Real.sin (2 * (n : ℝ) * θ) +
        2 * (n : ℝ) * Real.sin θ * Real.cos (2 * (n : ℝ) * θ)) θ := by
    have h := (Real.hasDerivAt_sin θ).mul (hφ.sin)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos t) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : blochSpiralCurve n = fun t : ℝ ↦
      (Real.sin t * Real.cos (2 * (n : ℝ) * t)) • e0 +
      (Real.sin t * Real.sin (2 * (n : ℝ) * t)) • e1 +
      (Real.cos t) • e2 := by
    ext t i
    change (blochCoord t (2 * (n : ℝ) * t)).ofLp i = _
    fin_cases i
    · simp [blochCoord_ofLp_zero, e0, e1, e2]
    · simp [blochCoord_ofLp_one, e0, e1, e2]
    · simp [blochCoord_ofLp_two, e0, e1, e2]
  rw [hfun]
  have hd := ((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)
  convert hd using 1
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- Section 12, Eq. (58): metric determinant `det g(θ) = ‖γ_n'(θ)‖² = 1 + 4n² sin² θ`. -/
theorem deriv_blochSpiralCurve_norm_sq (n : ℕ) (θ : ℝ) :
    ‖deriv (blochSpiralCurve n) θ‖ ^ 2 = 1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2 := by
  rw [(hasDerivAt_blochSpiralCurve n θ).deriv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq (2 * (n : ℝ) * θ)
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Speed of the Bloch spiral curve: `‖γ_n'(θ)‖ = √(1 + 4n² sin² θ)`. -/
theorem deriv_blochSpiralCurve_norm (n : ℕ) (θ : ℝ) :
    ‖deriv (blochSpiralCurve n) θ‖ = Real.sqrt (1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2) := by
  rw [← deriv_blochSpiralCurve_norm_sq n θ, Real.sqrt_sq (norm_nonneg _)]

/-- Section 12, Eq. (59): exact 1-dimensional volume (arclength) of the Bloch spiral over `[0, 2π]`:
`vol(M_n) = ∫_0^{2π} √(det g(θ)) dθ = 4 E(-4n²)`. -/
theorem blochSpiralCurve_arclength (n : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (blochSpiralCurve n) θ‖) =
      4 * completeEllipticE (-4 * (n : ℝ) ^ 2) := by
  simp_rw [deriv_blochSpiralCurve_norm]
  simpa [neg_mul] using integral_zero_two_pi_sqrt_one_add_mul_sin_sq (4 * (n : ℝ) ^ 2)

/-- Section 12, Eq. (61): exact simplification of the volume lower bound for `dim(M_n) = 1`:
`4 π^{3/2} / (Γ(1/2) · 4 E(-4n²)) = π / E(-4n²)`. -/
theorem blochSpiral_volume_bound_eq (n : ℕ) :
    4 * Real.pi ^ ((3 : ℝ) / 2) /
        (Real.Gamma (1 / 2) * (4 * completeEllipticE (-4 * (n : ℝ) ^ 2))) =
      Real.pi / completeEllipticE (-4 * (n : ℝ) ^ 2) := by
  have hE_pos : 0 < completeEllipticE (-4 * (n : ℝ) ^ 2) :=
    completeEllipticE_pos (by nlinarith [sq_nonneg (n : ℝ)])
  rw [Real.Gamma_one_half_eq]
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.sqrt Real.pi * Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne, hE_pos.ne']

/-! ### Section 13: Perturbation sensitivity and Voronoi multi-start VQS (Eqs. (63)–(64)) -/

/-- Section 13 (line 612): equatorial perturbation instability of the Bloch spiral `γ_n`.
For `n ≥ 1`, let `θ₁ = π/2 - π/(2n)` and `θ₂ = π/2 + π/(2n)` be two adjacent-revolution points
sharing the same azimuth (`2n θ₂ = 2n θ₁ + 2π`), and let `p` be their equatorial midpoint
`(sin(π/2) cos(2n θ₁), sin(π/2) sin(2n θ₁), 0)`. Then:
1. `p` is equidistant from `γ_n(θ₁)` and `γ_n(θ₂)` at orthodromic distance `π / (2n)`;
2. every arbitrarily small perturbation `δ ∈ (0, π / (2n))` toward `θ₁` (resp. `θ₂`) strictly
   favors `γ_n(θ₁)` (resp. `γ_n(θ₂)`);
3. the intrinsic arclength along `γ_n` between `θ₁` and `θ₂` is at least `2π cos(π / (2n))`. -/
theorem equatorial_spiral_perturbation_instability {n : ℕ} (hn : 1 ≤ n) :
    let θ₁ : ℝ := Real.pi / 2 - Real.pi / (2 * (n : ℝ))
    let θ₂ : ℝ := Real.pi / 2 + Real.pi / (2 * (n : ℝ))
    let φ : ℝ := 2 * (n : ℝ) * θ₁
    let p₁ := blochSpherePoint θ₁ (2 * (n : ℝ) * θ₁)
    let p₂ := blochSpherePoint θ₂ (2 * (n : ℝ) * θ₂)
    let mid := blochSpherePoint (Real.pi / 2) φ
    dist mid p₁ = Real.pi / (2 * (n : ℝ)) ∧
      dist mid p₂ = Real.pi / (2 * (n : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ < Real.pi / (2 * (n : ℝ)) →
        dist (blochSpherePoint (Real.pi / 2 - δ) φ) p₁ <
          dist (blochSpherePoint (Real.pi / 2 - δ) φ) p₂ ∧
        dist (blochSpherePoint (Real.pi / 2 + δ) φ) p₂ <
          dist (blochSpherePoint (Real.pi / 2 + δ) φ) p₁) ∧
      2 * Real.pi * Real.cos (Real.pi / (2 * (n : ℝ))) ≤
        ∫ θ in θ₁..θ₂, ‖deriv (blochSpiralCurve n) θ‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set θ₁ : ℝ := Real.pi / 2 - Real.pi / (2 * (n : ℝ))
  set θ₂ : ℝ := Real.pi / 2 + Real.pi / (2 * (n : ℝ))
  set φ : ℝ := 2 * (n : ℝ) * θ₁
  have hφ2 : 2 * (n : ℝ) * θ₂ = φ + 2 * Real.pi := by
    dsimp only [φ, θ₁, θ₂]; field_simp [hn_pos.ne']; ring
  have hsame_az : ∀ α β : ℝ,
      dist (blochSpherePoint α φ) (blochSpherePoint β φ) = Real.arccos (Real.cos (α - β)) := by
    intro α β
    rw [OrthodromicSphere.dist_eq_arccos, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [blochSpherePoint_val, blochCoord_ofLp_zero, blochCoord_ofLp_one,
      blochCoord_ofLp_two, RCLike.inner_apply, conj_trivial]
    congr 1
    rw [Real.cos_sub]
    have hsc := Real.sin_sq_add_cos_sq φ
    calc Real.sin β * Real.cos φ * (Real.sin α * Real.cos φ) +
          Real.sin β * Real.sin φ * (Real.sin α * Real.sin φ) +
          Real.cos β * Real.cos α
        = Real.cos α * Real.cos β +
            Real.sin α * Real.sin β * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = Real.cos α * Real.cos β + Real.sin α * Real.sin β := by rw [hsc, mul_one]
  have hp2_eq : blochSpherePoint θ₂ (2 * (n : ℝ) * θ₂) = blochSpherePoint θ₂ φ := by
    ext i
    rw [blochSpherePoint_val, blochSpherePoint_val]
    fin_cases i
    · change (blochCoord θ₂ (2 * (n : ℝ) * θ₂)).ofLp 0 = (blochCoord θ₂ φ).ofLp 0
      rw [blochCoord_ofLp_zero, blochCoord_ofLp_zero, hφ2, Real.cos_add_two_pi]
    · change (blochCoord θ₂ (2 * (n : ℝ) * θ₂)).ofLp 1 = (blochCoord θ₂ φ).ofLp 1
      rw [blochCoord_ofLp_one, blochCoord_ofLp_one, hφ2, Real.sin_add_two_pi]
    · change (blochCoord θ₂ (2 * (n : ℝ) * θ₂)).ofLp 2 = (blochCoord θ₂ φ).ofLp 2
      rw [blochCoord_ofLp_two, blochCoord_ofLp_two]
  have hstep_le : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hstep_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hd1 : dist (blochSpherePoint (Real.pi / 2) φ) (blochSpherePoint θ₁ φ) =
      Real.pi / (2 * (n : ℝ)) := by
    rw [hsame_az, show Real.pi / 2 - θ₁ = Real.pi / (2 * (n : ℝ)) by dsimp only [θ₁]; ring,
      Real.arccos_cos hstep_pos.le (by linarith [Real.pi_pos])]
  have hd2 : dist (blochSpherePoint (Real.pi / 2) φ) (blochSpherePoint θ₂ (2 * (n : ℝ) * θ₂)) =
      Real.pi / (2 * (n : ℝ)) := by
    rw [hp2_eq, hsame_az, show Real.pi / 2 - θ₂ = -(Real.pi / (2 * (n : ℝ))) by
      dsimp only [θ₂]; ring, Real.cos_neg, Real.arccos_cos hstep_pos.le (by linarith [Real.pi_pos])]
  have hpert : ∀ δ : ℝ, 0 < δ → δ < Real.pi / (2 * (n : ℝ)) →
      dist (blochSpherePoint (Real.pi / 2 - δ) φ) (blochSpherePoint θ₁ φ) <
        dist (blochSpherePoint (Real.pi / 2 - δ) φ) (blochSpherePoint θ₂ (2 * (n : ℝ) * θ₂)) ∧
      dist (blochSpherePoint (Real.pi / 2 + δ) φ) (blochSpherePoint θ₂ (2 * (n : ℝ) * θ₂)) <
        dist (blochSpherePoint (Real.pi / 2 + δ) φ) (blochSpherePoint θ₁ φ) := by
    intro δ hδ0 hδ1
    rw [hp2_eq, hsame_az, hsame_az, hsame_az, hsame_az]
    have ha1 : Real.pi / 2 - δ - θ₁ = Real.pi / (2 * (n : ℝ)) - δ := by dsimp only [θ₁]; ring
    have ha2 : Real.pi / 2 - δ - θ₂ = -(Real.pi / (2 * (n : ℝ)) + δ) := by dsimp only [θ₂]; ring
    have hb1 : Real.pi / 2 + δ - θ₂ = -(Real.pi / (2 * (n : ℝ)) - δ) := by dsimp only [θ₂]; ring
    have hb2 : Real.pi / 2 + δ - θ₁ = Real.pi / (2 * (n : ℝ)) + δ := by dsimp only [θ₁]; ring
    rw [ha1, ha2, hb1, hb2, Real.cos_neg, Real.cos_neg]
    rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos]),
      Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
    exact ⟨by linarith, by linarith⟩
  have harc : 2 * Real.pi * Real.cos (Real.pi / (2 * (n : ℝ))) ≤
      ∫ θ in θ₁..θ₂, ‖deriv (blochSpiralCurve n) θ‖ := by
    simp_rw [deriv_blochSpiralCurve_norm]
    have hle : θ₁ ≤ θ₂ := by dsimp only [θ₁, θ₂]; linarith
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦
        2 * (n : ℝ) * Real.cos (Real.pi / (2 * (n : ℝ)))) MeasureTheory.volume θ₁ θ₂ :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.sqrt (1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2))
        MeasureTheory.volume θ₁ θ₂ :=
      (by fun_prop : Continuous _).intervalIntegrable θ₁ θ₂
    have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 fun θ hθ ↦ ?_
    · have hconst : (∫ _ in θ₁..θ₂, 2 * (n : ℝ) * Real.cos (Real.pi / (2 * (n : ℝ)))) =
          2 * Real.pi * Real.cos (Real.pi / (2 * (n : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdiff : θ₂ - θ₁ = Real.pi / (n : ℝ) := by dsimp only [θ₁, θ₂]; ring
        rw [hdiff]
        field_simp [hn_pos.ne']
      linarith
    · have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 * (n : ℝ))) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hstep_le⟩
      have hsin_ge : Real.cos (Real.pi / (2 * (n : ℝ))) ≤ Real.sin θ := by
        have h1 : Real.cos (Real.pi / (2 * (n : ℝ))) = Real.sin θ₁ := by
          dsimp only [θ₁]; rw [Real.sin_pi_div_two_sub]
        rw [h1]
        by_cases hmid : θ ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by dsimp only [θ₁]; linarith [Real.pi_pos]) hmid hθ.1
        · push Not at hmid
          have hsymm : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
          rw [hsymm]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by dsimp only [θ₁]; linarith [Real.pi_pos]) (by linarith)
            (by dsimp only [θ₁, θ₂] at hθ ⊢; linarith [hθ.2])
      have hsq_le : (2 * (n : ℝ) * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2 ≤
          1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2 := by
        have hsin_sq : Real.cos (Real.pi / (2 * (n : ℝ))) ^ 2 ≤ Real.sin θ ^ 2 := by
          nlinarith
        nlinarith [sq_nonneg (n : ℝ)]
      calc 2 * (n : ℝ) * Real.cos (Real.pi / (2 * (n : ℝ)))
          = Real.sqrt ((2 * (n : ℝ) * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 + 4 * (n : ℝ) ^ 2 * Real.sin θ ^ 2) := Real.sqrt_le_sqrt hsq_le
  exact ⟨hd1, hd2, hpert, harc⟩

/-- Energy-type VQS cost function `Cost(ψ) = ⟨ψ | H | ψ⟩` for a Hamiltonian matrix `H`
(Section 13, Eq. (64)). -/
noncomputable def energyCost {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (ψ : Qubits Q) : ℂ :=
  inner ℂ ψ (matToCLM H ψ)

/-- For a Hermitian Hamiltonian `H`, `⟨ψ | H | ψ⟩` is real (`Im ⟨ψ | H | ψ⟩ = 0`). -/
theorem energyCost_im_eq_zero {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (ψ : Qubits Q) :
    (energyCost H ψ).im = 0 := by
  unfold energyCost
  have hconj : starRingEnd ℂ (inner ℂ ψ (matToCLM H ψ)) = inner ℂ ψ (matToCLM H ψ) := by
    rw [inner_conj_symm]
    have h1 : inner ℂ (matToCLM H ψ) ψ =
        ∑ x : Fin Q → Bool, star ((H *ᵥ ψ.ofLp) x) * ψ.ofLp x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [RCLike.inner_apply, matToCLM_apply_ofLp, mul_comm]
    have h2 : inner ℂ ψ (matToCLM H ψ) =
        ∑ x : Fin Q → Bool, star (ψ.ofLp x) * (H *ᵥ ψ.ofLp) x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [RCLike.inner_apply, matToCLM_apply_ofLp, mul_comm]
    rw [h1, h2]
    calc ∑ x, star ((H *ᵥ ψ.ofLp) x) * ψ.ofLp x
        = ∑ x, (∑ y, star (H x y) * star (ψ.ofLp y)) * ψ.ofLp x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
      _ = ∑ x, ∑ y, star (ψ.ofLp y) * (H y x * ψ.ofLp x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hyx : star (H x y) = H y x := by
            have := congrFun (congrFun hH y) x
            simpa [Matrix.conjTranspose_apply] using this
          rw [hyx]; ring
      _ = ∑ y, ∑ x, star (ψ.ofLp y) * (H y x * ψ.ofLp x) := Finset.sum_comm
      _ = ∑ y, star (ψ.ofLp y) * (H *ᵥ ψ.ofLp) y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]; rfl
  exact Complex.conj_eq_iff_im.mp hconj

/-- Lipschitz continuity of the energy cost function `Re ⟨ψ | H | ψ⟩` on unit states:
`|Cost(ψ) - Cost(φ)| ≤ 2 ‖H‖ ‖ψ - φ‖` (Section 13). -/
theorem energyCost_lipschitz_on_unit_sphere {Q : ℕ}
    (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) {ψ φ : Qubits Q}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖energyCost H ψ - energyCost H φ‖ ≤ 2 * ‖matToCLM H‖ * ‖ψ - φ‖ := by
  unfold energyCost
  have hdiff : inner ℂ ψ (matToCLM H ψ) - inner ℂ φ (matToCLM H φ) =
      inner ℂ (ψ - φ) (matToCLM H ψ) + inner ℂ φ (matToCLM H (ψ - φ)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hdiff]
  calc ‖inner ℂ (ψ - φ) (matToCLM H ψ) + inner ℂ φ (matToCLM H (ψ - φ))‖
      ≤ ‖inner ℂ (ψ - φ) (matToCLM H ψ)‖ + ‖inner ℂ φ (matToCLM H (ψ - φ))‖ := norm_add_le _ _
    _ ≤ ‖ψ - φ‖ * ‖matToCLM H ψ‖ + ‖φ‖ * ‖matToCLM H (ψ - φ)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖ψ - φ‖ * (‖matToCLM H‖ * ‖ψ‖) + ‖φ‖ * (‖matToCLM H‖ * ‖ψ - φ‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ((matToCLM H).le_opNorm ψ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left ((matToCLM H).le_opNorm (ψ - φ)) (norm_nonneg _))
    _ = 2 * ‖matToCLM H‖ * ‖ψ - φ‖ := by rw [hψ, hφ]; ring

/-- Section 13 (line 618): Voronoi multi-start initialization covering and minimum-selection
guarantee. For any nonempty finite initialization set `D` with covering radius
`r = sup_{x ∈ S} inf_{y ∈ D} d(x, y)`, every target state `x ∈ S` lies within distance `r` of some
initialization `δ ∈ D`, and selecting the candidate minimizing a cost function `Cost` over the
VQS runs attains `min_{δ ∈ D} Cost(run δ)`. -/
theorem voronoi_multistart_selection {S : Type*} [PseudoMetricSpace S]
    (hS : Bornology.IsBounded (Set.univ : Set S)) (D : Finset S) (hD : D.Nonempty)
    (run : S → S) (cost : S → ℝ) :
    (∀ x : S, ∃ δ ∈ D, dist x δ ≤ ⨆ y : S, Metric.infDist y (D : Set S)) ∧
      ∃ δstar ∈ D, ∀ δ ∈ D, cost (run δstar) ≤ cost (run δ) := by
  have hbdd := bddAbove_range_infDist hS hD.to_set
  constructor
  · intro x
    rcases Finset.exists_mem_eq_inf' hD (fun δ ↦ dist x δ) with ⟨δ, hδ, hmin⟩
    refine ⟨δ, hδ, ?_⟩
    rw [← hmin, ← infDist_finset_eq_inf' hD x]
    exact le_ciSup hbdd x
  · rcases Finset.exists_mem_eq_inf' hD (fun δ ↦ cost (run δ)) with ⟨δstar, hδstar, hmin⟩
    exact ⟨δstar, hδstar, fun δ hδ ↦ hmin ▸ Finset.inf'_le (fun d ↦ cost (run d)) hδ⟩

end Papers.arxiv_2107_07378
