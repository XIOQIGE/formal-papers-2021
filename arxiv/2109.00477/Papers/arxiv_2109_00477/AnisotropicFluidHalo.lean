module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.ConformalSurfaceModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Anisotropic Fluid Decomposition, Isothermal Rotation Curves, and Halo Profiles

Formalization of the latter half of Section 8 (``, lines 403–437,
including Figure 2 (``)) of `arXiv:2109.00477v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Anisotropic fluid decomposition**: comoving unit covectors `comovingTimelikeCovec` and
  `comovingRadialCovec`, trace-free anisotropic stress tensor `anisotropicStressMat` with
  `½ π_{ab} π^{ab} = S²` (`anisotropicStressMat_trace`, `anisotropicStressMat_norm_sq`), and
  mixed components `anisotropicFluidMixed_diag` (`T^0_0 = -ρ`, `T^1_1 = p + (2/√3) S`,
  `T^2_2 = T^3_3 = p - (1/√3) S`, and `T^2_2 = 0 ↔ S = √3 p`).
* **Singular isothermal sphere**: enclosed spherical mass `isothermalEnclosedMass_eq` (`4 π K r`),
  hydrostatic equilibrium characterization `isothermal_hydrostatic_equilibrium_iff`
  (`d(σ_v² ρ)/dr = -G M(r) ρ(r) / r² ↔ K = σ_v² / (2 π G)`), and flat galactic rotation curve
  `isothermal_flat_rotation_curve` (`v_c² = 2 σ_v²`).
* **Astrophysical halo density profiles**: log-log asymptotic slopes for the isothermal (`-2`),
  `β`-model (`-3β`), and NFW (`-3` outer, `-1` inner cusp) profiles (`isothermalDensity_log_slope`,
  `betaModelDensity_log_slope`, `betaModel_brackets_isothermal`, `nfwDensity_log_slope_atTop`,
  `nfwDensity_log_slope_nhdsGT_zero`).

## Main declarations

* `Papers.arxiv_2109_00477.comovingTimelikeCovec`, `Papers.arxiv_2109_00477.comovingRadialCovec`
* `Papers.arxiv_2109_00477.anisotropicStressMat`, `Papers.arxiv_2109_00477.anisotropicFluidMat`
* `Papers.arxiv_2109_00477.anisotropicStressMat_trace`,
  `Papers.arxiv_2109_00477.anisotropicStressMat_norm_sq`,
  `Papers.arxiv_2109_00477.anisotropicFluidMixed_diag`
* `Papers.arxiv_2109_00477.isothermalConst`, `Papers.arxiv_2109_00477.isothermalDensity`,
  `Papers.arxiv_2109_00477.isothermalEnclosedMass_eq`,
  `Papers.arxiv_2109_00477.isothermal_hydrostatic_equilibrium_iff`,
  `Papers.arxiv_2109_00477.isothermal_flat_rotation_curve`
* `Papers.arxiv_2109_00477.betaModelDensity`, `Papers.arxiv_2109_00477.nfwDensity`
* `Papers.arxiv_2109_00477.isothermalDensity_log_slope`,
  `Papers.arxiv_2109_00477.betaModelDensity_log_slope`,
  `Papers.arxiv_2109_00477.nfwDensity_log_slope_atTop`,
  `Papers.arxiv_2109_00477.nfwDensity_log_slope_nhdsGT_zero`
-/

public section

namespace Papers.arxiv_2109_00477

open Filter MeasureTheory Set TopologicalSpace
open scoped Interval Real Topology

noncomputable section

/-! ### 1. Anisotropic Fluid Decomposition and Singular Isothermal Sphere Rotation Curves -/

/-- Unit comoving timelike covector `u_a = (-√F, 0, 0, 0)` (`g^{ab} u_a u_b = -1`) for `F > 0`. -/
@[expose] def comovingTimelikeCovec (F : ℝ) : Fin 4 → ℝ := ![-Real.sqrt F, 0, 0, 0]

/-- Entry formula for `comovingTimelikeCovec`. -/
theorem comovingTimelikeCovec_apply (F : ℝ) (a : Fin 4) :
    comovingTimelikeCovec F a = ![-Real.sqrt F, 0, 0, 0] a := rfl

/-- Unit comoving radial spacelike covector `c_a = (0, √F, 0, 0)` (`g^{ab} c_a c_b = 1`). -/
@[expose] def comovingRadialCovec (F : ℝ) : Fin 4 → ℝ := ![0, Real.sqrt F, 0, 0]

/-- Entry formula for `comovingRadialCovec`. -/
theorem comovingRadialCovec_apply (F : ℝ) (a : Fin 4) :
    comovingRadialCovec F a = ![0, Real.sqrt F, 0, 0] a := rfl

/-- Anisotropic stress tensor `π_{ab} = √3 S (c_a c_b - ⅓ (u_a u_b + g_{ab}))` of Pawar et al. -/
@[expose] def anisotropicStressMat (F r θ S : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b : Fin 4 ↦ Real.sqrt 3 * S *
    (comovingRadialCovec F a * comovingRadialCovec F b -
      (1 / 3 : ℝ) * (comovingTimelikeCovec F a * comovingTimelikeCovec F b + surfJetG F r θ a b))

/-- Entry formula for `anisotropicStressMat`. -/
theorem anisotropicStressMat_apply (F r θ S : ℝ) (a b : Fin 4) :
    anisotropicStressMat F r θ S a b = Real.sqrt 3 * S *
      (comovingRadialCovec F a * comovingRadialCovec F b -
        (1 / 3 : ℝ) *
          (comovingTimelikeCovec F a * comovingTimelikeCovec F b + surfJetG F r θ a b)) := rfl

/-- Anisotropic fluid `(0, 2)` stress-energy `T_{ab} = (ρ + p) u_a u_b + p g_{ab} + π_{ab}`. -/
@[expose] def anisotropicFluidMat (F r θ ρ p S : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b : Fin 4 ↦ (ρ + p) * comovingTimelikeCovec F a * comovingTimelikeCovec F b +
    p * surfJetG F r θ a b + anisotropicStressMat F r θ S a b

/-- Entry formula for `anisotropicFluidMat`. -/
theorem anisotropicFluidMat_apply (F r θ ρ p S : ℝ) (a b : Fin 4) :
    anisotropicFluidMat F r θ ρ p S a b =
      (ρ + p) * comovingTimelikeCovec F a * comovingTimelikeCovec F b +
        p * surfJetG F r θ a b + anisotropicStressMat F r θ S a b := rfl

/-- Trace-free property `π^a_a = g^{ab} π_{ab} = 0` of `anisotropicStressMat`. -/
theorem anisotropicStressMat_trace {F r θ S : ℝ} (hF : 0 < F) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    ∑ a : Fin 4, ∑ b : Fin 4, surfJetInvG F r θ a b * anisotropicStressMat F r θ S a b = 0 := by
  simp only [Fin.sum_univ_four, surfJetInvG_apply, anisotropicStressMat_apply, surfJetG_apply,
    comovingTimelikeCovec_apply, comovingRadialCovec_apply, Matrix.cons_val, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  norm_num; rw [Real.mul_self_sqrt hF.le]; field_simp [hF.ne', hr, hs]; ring

private lemma anisotropicStressMat_off {F r θ S : ℝ} {a b : Fin 4} (hab : a ≠ b) :
    anisotropicStressMat F r θ S a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    simp [anisotropicStressMat, surfJetG_apply, comovingTimelikeCovec, comovingRadialCovec]

/-- Norm-squared identity `½ π_{ab} π^{ab} = S^2` and `√(½ |π_{ab} π^{ab}|) = |S|`. -/
theorem anisotropicStressMat_norm_sq {F r θ S : ℝ} (hF : 0 < F) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    let sqSum := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      surfJetInvG F r θ a c * surfJetInvG F r θ b d *
        anisotropicStressMat F r θ S a b * anisotropicStressMat F r θ S c d;
    (1 / 2 : ℝ) * sqSum = S ^ 2 ∧ Real.sqrt ((1 / 2 : ℝ) * |sqSum|) = |S| := by
  intro sqSum
  have hsq3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hdiag_sum : sqSum = ∑ a : Fin 4, surfJetInvG F r θ a a * surfJetInvG F r θ a a *
      anisotropicStressMat F r θ S a a * anisotropicStressMat F r θ S a a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a _ (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
    · rw [Finset.sum_eq_single a _ (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
      · rw [Finset.sum_eq_single a _ (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
        intro d _ hda; rw [anisotropicStressMat_off hda.symm, mul_zero]
      · intro c _ hca; simp [surfJetInvG_apply, hca.symm]
    · intro b _ hba; simp [anisotropicStressMat_off hba.symm]
  have hnorm : (1 / 2 : ℝ) * sqSum = S ^ 2 := by
    rw [hdiag_sum]
    simp only [Fin.sum_univ_four, surfJetInvG_apply, anisotropicStressMat_apply, surfJetG_apply,
      comovingTimelikeCovec_apply, comovingRadialCovec_apply, Matrix.cons_val, ↓reduceIte,
      Fin.isValue]
    norm_num; rw [Real.mul_self_sqrt hF.le]; field_simp [hF.ne', hr, hs]; ring_nf
    rw [hsq3]; ring
  have hnn : 0 ≤ sqSum := by linarith [sq_nonneg S]
  exact ⟨hnorm, by rw [abs_of_nonneg hnn, hnorm, Real.sqrt_sq_eq_abs]⟩

/-- Comoving mixed components `T^a_b = g^{ac} T_{cb}` of the anisotropic fluid:
`T^0_0 = -ρ`, `T^1_1 = p + (2 / √3) S`, `T^2_2 = T^3_3 = p - (1 / √3) S`, and
`T^2_2 = 0 ↔ S = √3 p`. -/
theorem anisotropicFluidMixed_diag {F r θ ρ p S : ℝ} (hF : 0 < F) (hr : r ≠ 0)
    (hs : Real.sin θ ≠ 0) :
    let Tmix (a b : Fin 4) :=
      ∑ c : Fin 4, surfJetInvG F r θ a c * anisotropicFluidMat F r θ ρ p S c b;
    Tmix 0 0 = -ρ ∧ Tmix 1 1 = p + (2 / Real.sqrt 3) * S ∧
      Tmix 2 2 = p - (1 / Real.sqrt 3) * S ∧ Tmix 3 3 = p - (1 / Real.sqrt 3) * S ∧
      (Tmix 2 2 = 0 ↔ S = Real.sqrt 3 * p) := by
  intro Tmix
  have hsq3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdiag (a : Fin 4) : Tmix a a =
      ![-ρ, p + (2 / Real.sqrt 3) * S, p - (1 / Real.sqrt 3) * S, p - (1 / Real.sqrt 3) * S] a := by
    dsimp only [Tmix]
    fin_cases a <;>
      simp only [Fin.sum_univ_four, surfJetInvG_apply, anisotropicFluidMat_apply,
        anisotropicStressMat_apply, surfJetG_apply, comovingTimelikeCovec_apply,
        comovingRadialCovec_apply, Matrix.cons_val, Fin.isValue] <;>
      norm_num
    · rw [Real.mul_self_sqrt hF.le]; field_simp [hF.ne']; ring_nf; rw [Real.sq_sqrt hF.le]; ring
    · rw [Real.mul_self_sqrt hF.le]; field_simp [hF.ne', h3_ne]; ring_nf; rw [hsq3]; ring
    · field_simp [hr, h3_ne]; ring_nf; rw [hsq3]; ring
    · field_simp [hr, hs, h3_ne]; ring_nf; rw [hsq3]; ring
  refine ⟨hdiag 0, hdiag 1, hdiag 2, hdiag 3, ?_⟩
  rw [hdiag 2]
  exact ⟨fun h ↦ by rw [sub_eq_zero.mp h]; field_simp [h3_ne],
    fun hS ↦ by rw [hS]; field_simp [h3_ne]; simp⟩

/-- Singular isothermal sphere constant `K = σ_v^2 / (2 π G)` from central velocity dispersion
`σ_v` and Newton's gravitational constant `G`. -/
@[expose] def isothermalConst (σv G : ℝ) : ℝ := σv ^ 2 / (2 * Real.pi * G)

/-- Singular isothermal sphere radial density profile `ρ(r) = K / r^2`. -/
@[expose] def isothermalDensity (K r : ℝ) : ℝ := K / r ^ 2

/-- Enclosed spherical mass `M(r) = ∫_0^r 4 π s^2 ρ(s) ds` of the singular isothermal sphere. -/
def isothermalEnclosedMass (K r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * isothermalDensity K s

/-- Exact enclosed mass `M(r) = 4 π K r` for all `r : ℝ` (removing the measure-zero singularity at
`s = 0`). -/
theorem isothermalEnclosedMass_eq (K r : ℝ) :
    isothermalEnclosedMass K r = 4 * Real.pi * K * r := by
  have hae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) r →
      4 * Real.pi * s ^ 2 * isothermalDensity K s = 4 * Real.pi * K := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact (Set.finite_singleton 0).measure_zero volume
    filter_upwards [h0] with s hs _
    have hs_ne : s ≠ 0 := by simpa using hs
    dsimp only [isothermalDensity]; field_simp [hs_ne]
  rw [isothermalEnclosedMass, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- **Hydrostatic equilibrium characterization of `K = σ_v^2 / (2 π G)`**: for a polytropic `γ = 1`
gas (`P(r) = σ_v^2 ρ(r)`) with singular isothermal profile `ρ(r) = K / r^2` (`K ≠ 0`) and
gravitational constant `G ≠ 0`, the Newtonian hydrostatic equilibrium ODE
`d(σ_v^2 ρ)/dr = -G M(r) ρ(r) / r^2` holds at `r ≠ 0` if and only if `K = isothermalConst σv G`. -/
theorem isothermal_hydrostatic_equilibrium_iff {σv G K r : ℝ} (hK : K ≠ 0) (hG : G ≠ 0)
    (hr : r ≠ 0) :
    deriv (fun s : ℝ ↦ σv ^ 2 * isothermalDensity K s) r =
        -G * isothermalEnclosedMass K r * isothermalDensity K r / r ^ 2 ↔
      K = isothermalConst σv G := by
  have heq : (fun s : ℝ ↦ σv ^ 2 * isothermalDensity K s) = fun s ↦ (σv ^ 2 * K) * (s ^ 2)⁻¹ := by
    ext s; simp [isothermalDensity, div_eq_mul_inv, mul_assoc]
  have hd : HasDerivAt (fun s : ℝ ↦ (σv ^ 2 * K) * (s ^ 2)⁻¹) (-2 * σv ^ 2 * K / r ^ 3) r := by
    convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (σv ^ 2 * K) using 1
    field_simp [hr]; ring
  rw [heq, hd.deriv, isothermalEnclosedMass_eq]
  dsimp only [isothermalDensity, isothermalConst]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    field_simp [hK, hr] at h
    field_simp [hG, hpi]; linarith
  · rintro rfl
    field_simp [hG, hpi, hr]; ring

/-- **Flat galactic rotation curves**: for the singular isothermal sphere `K = σ_v^2 / (2 π G)`,
the circular rotation speed squared `v_c^2(r) = G M(r) / r` equals `2 σ_v^2` independently of
radius `r ≠ 0`. -/
theorem isothermal_flat_rotation_curve {σv G r : ℝ} (hG : G ≠ 0) (hr : r ≠ 0) :
    G * isothermalEnclosedMass (isothermalConst σv G) r / r = 2 * σv ^ 2 := by
  rw [isothermalEnclosedMass_eq]; dsimp only [isothermalConst]
  field_simp [hG, hr, Real.pi_ne_zero]; ring

/-! ### 2. Astrophysical Halo Density Profiles and Asymptotic Log-Log Slopes -/

/-- Intracluster medium `β`-model density profile `ρ(r) = ρ₀ (1 + (r / r_c)^2)^(-3β/2)`. -/
@[expose] def betaModelDensity (ρ₀ rc β r : ℝ) : ℝ := ρ₀ * (1 + (r / rc) ^ 2) ^ (-3 * β / 2)

/-- Navarro--Frenk--White (NFW) halo profile `ρ(r) = ρ₀ (r / r_c)^(-1) (1 + r / r_c)^(-2)`. -/
@[expose] def nfwDensity (ρ₀ rc r : ℝ) : ℝ := ρ₀ * ((r / rc)⁻¹ * (1 + r / rc) ^ (-2 : ℝ))

/-- Asymptotic log-log slope of the singular isothermal sphere `ρ(r) = K / r^2` is `-2` as
`r → ∞`. -/
theorem isothermalDensity_log_slope {K : ℝ} (hK : 0 < K) :
    Tendsto (fun r : ℝ ↦ Real.log (isothermalDensity K r) / Real.log r) atTop (𝓝 (-2)) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.log K / Real.log r + (-2)) atTop (𝓝 (-2)) := by
    simpa using (tendsto_const_nhds (x := Real.log K) |>.div_atTop Real.tendsto_log_atTop).add
      tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
  dsimp only [isothermalDensity]
  rw [Real.log_div hK.ne' (pow_ne_zero 2 hr_pos.ne'), Real.log_pow]
  push_cast; field_simp [hlogr]; ring

/-- Asymptotic log-log slope of the `β`-model `ρ₀ (1 + (r / r_c)^2)^(-3β/2)` is `-3β` as
`r → ∞`. -/
theorem betaModelDensity_log_slope {ρ₀ rc β : ℝ} (hρ₀ : 0 < ρ₀) (hrc : 0 < rc) :
    Tendsto (fun r : ℝ ↦ Real.log (betaModelDensity ρ₀ rc β r) / Real.log r)
      atTop (𝓝 (-3 * β)) := by
  have hlog_inner : Tendsto (fun r : ℝ ↦ Real.log ((rc / r) ^ 2 + 1)) atTop (𝓝 0) := by
    have hinner : Tendsto (fun r : ℝ ↦ (rc / r) ^ 2 + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := rc).div_atTop tendsto_id).pow 2).add tendsto_const_nhds
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner)
  have hnum : Tendsto (fun r : ℝ ↦
      Real.log ρ₀ + (-3 * β / 2) * (-2 * Real.log rc + Real.log ((rc / r) ^ 2 + 1)))
      atTop (𝓝 (Real.log ρ₀ + (-3 * β / 2) * (-2 * Real.log rc + 0))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.add hlog_inner).const_mul (-3 * β / 2))
  have hlim : Tendsto (fun r : ℝ ↦
      -3 * β + (Real.log ρ₀ + (-3 * β / 2) * (-2 * Real.log rc + Real.log ((rc / r) ^ 2 + 1))) /
        Real.log r) atTop (𝓝 (-3 * β)) := by
    simpa using tendsto_const_nhds.add (hnum.div_atTop Real.tendsto_log_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
  have hbase_pos : 0 < 1 + (r / rc) ^ 2 := by positivity
  have hfac : 1 + (r / rc) ^ 2 = (r / rc) ^ 2 * ((rc / r) ^ 2 + 1) := by
    field_simp [hrc.ne', hr_pos.ne']
  dsimp only [betaModelDensity]
  rw [Real.log_mul hρ₀.ne' (Real.rpow_pos_of_pos hbase_pos _).ne', Real.log_rpow hbase_pos, hfac,
    Real.log_mul (pow_ne_zero 2 (div_pos hr_pos hrc).ne') (by positivity),
    Real.log_pow, Real.log_div hr_pos.ne' hrc.ne', add_div' _ _ _ hlogr]
  push_cast; congr 1; ring

/-- The isothermal slope `-2` lies strictly between the `β = 0.8` slope (`-2.4`) and the
`β = 0.35` slope (`-1.05`). -/
theorem betaModel_brackets_isothermal : -3 * (0.8 : ℝ) < -2 ∧ -2 < -3 * (0.35 : ℝ) := by norm_num

/-- Outer asymptotic log-log slope of the NFW profile `ρ₀ (r / r_c)^(-1) (1 + r / r_c)^(-2)` is
`-3` as `r → ∞`. -/
theorem nfwDensity_log_slope_atTop {ρ₀ rc : ℝ} (hρ₀ : 0 < ρ₀) (hrc : 0 < rc) :
    Tendsto (fun r : ℝ ↦ Real.log (nfwDensity ρ₀ rc r) / Real.log r) atTop (𝓝 (-3)) := by
  have hinner : Tendsto (fun r : ℝ ↦ rc / r + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := rc).div_atTop tendsto_id).add tendsto_const_nhds
  have hlog_inner : Tendsto (fun r : ℝ ↦ Real.log (rc / r + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner)
  have hnum : Tendsto (fun r : ℝ ↦ Real.log ρ₀ + 3 * Real.log rc - 2 * Real.log (rc / r + 1))
      atTop (𝓝 (Real.log ρ₀ + 3 * Real.log rc - 2 * 0)) :=
    tendsto_const_nhds.sub (hlog_inner.const_mul 2)
  have hlim : Tendsto (fun r : ℝ ↦
      -3 + (Real.log ρ₀ + 3 * Real.log rc - 2 * Real.log (rc / r + 1)) / Real.log r)
      atTop (𝓝 (-3)) := by
    simpa using tendsto_const_nhds.add (hnum.div_atTop Real.tendsto_log_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
  have hrrc_pos : 0 < r / rc := div_pos hr_pos hrc
  have h1r_pos : 0 < 1 + r / rc := by positivity
  have hfac : 1 + r / rc = (r / rc) * (rc / r + 1) := by field_simp [hrc.ne', hr_pos.ne']
  dsimp only [nfwDensity]
  rw [Real.log_mul hρ₀.ne' (mul_pos (inv_pos.mpr hrrc_pos) (Real.rpow_pos_of_pos h1r_pos _)).ne',
    Real.log_mul (inv_pos.mpr hrrc_pos).ne' (Real.rpow_pos_of_pos h1r_pos _).ne', Real.log_inv,
    Real.log_rpow h1r_pos, hfac, Real.log_mul hrrc_pos.ne' (by positivity),
    Real.log_div hr_pos.ne' hrc.ne', add_div' _ _ _ hlogr]
  congr 1; ring

/-- Inner asymptotic log-log cusp slope of the NFW profile is `-1` as `r → 0⁺`. -/
theorem nfwDensity_log_slope_nhdsGT_zero {ρ₀ rc : ℝ} (hρ₀ : 0 < ρ₀) (hrc : 0 < rc) :
    Tendsto (fun r : ℝ ↦ Real.log (nfwDensity ρ₀ rc r) / Real.log r) (𝓝[>] 0) (𝓝 (-1)) := by
  have h0 : Tendsto (fun r : ℝ ↦ r / rc) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.div_const rc
  have hlog_inner : Tendsto (fun r : ℝ ↦ Real.log (1 + r / rc)) (𝓝[>] 0) (𝓝 0) := by
    have hinner : Tendsto (fun r : ℝ ↦ 1 + r / rc) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add h0
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner)
  have hnum : Tendsto (fun r : ℝ ↦ Real.log ρ₀ + Real.log rc - 2 * Real.log (1 + r / rc))
      (𝓝[>] 0) (𝓝 (Real.log ρ₀ + Real.log rc - 2 * 0)) :=
    tendsto_const_nhds.sub (hlog_inner.const_mul 2)
  have hlim : Tendsto (fun r : ℝ ↦
      -1 + (Real.log ρ₀ + Real.log rc - 2 * Real.log (1 + r / rc)) / Real.log r)
      (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using tendsto_const_nhds.add (hnum.div_atBot Real.tendsto_log_nhdsGT_zero)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
  have hlogr : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  have hrrc_pos : 0 < r / rc := div_pos hr0 hrc
  have h1r_pos : 0 < 1 + r / rc := by positivity
  dsimp only [nfwDensity]
  rw [Real.log_mul hρ₀.ne' (mul_pos (inv_pos.mpr hrrc_pos) (Real.rpow_pos_of_pos h1r_pos _)).ne',
    Real.log_mul (inv_pos.mpr hrrc_pos).ne' (Real.rpow_pos_of_pos h1r_pos _).ne',
    Real.log_inv, Real.log_rpow h1r_pos, Real.log_div hr0.ne' hrc.ne', add_div' _ _ _ hlogr]
  congr 1; ring

end

end Papers.arxiv_2109_00477
