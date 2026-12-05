module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.KurthODE
public import Papers.arxiv_2107_01541.VlasovPoisson

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Steady-State and Time-Periodic Kurth Solutions of the Vlasov-Poisson System

Constructs the steady-state Kurth distribution $Q_{\mathrm{K}}$ and time-periodic family
$f_\varepsilon(t)$ of explicit solutions to the 3D gravitational Vlasov-Poisson system:

1. **Steady-state Kurth distribution and potential** (`Papers.«arxiv-2107.01541».kurthQuad`,
   `Papers.«arxiv-2107.01541».kurthDist`, `Papers.«arxiv-2107.01541».kurthReducedDist`,
   `Papers.«arxiv-2107.01541».kurthPotentialProfile`, `Papers.«arxiv-2107.01541».kurthPotential`,
   `Papers.«arxiv-2107.01541».kurthEffPotential`,
   `Papers.«arxiv-2107.01541».kurthEffPotential_sq_eq_effectivePotential`): support in
   $B_1(0) \times B_1(0)$, $\partial_e \tilde{Q}_{\mathrm{K}} > 0$ on support, Jeans
   identification, and $U_{Q_{\mathrm{K}}} \in C^1(\mathbb{R}^3) \cap C^\infty(\{\|x\| \neq 1\})$.
2. **Uniform-ball density and Newtonian potential**
   (`Papers.«arxiv-2107.01541».integrable_kurthDist`,
   `Papers.«arxiv-2107.01541».spatialDensity_kurthDist`,
   `Papers.«arxiv-2107.01541».laplacian_kurthPotential`,
   `Papers.«arxiv-2107.01541».kurthPotential_eq_newtonianPotential`,
   `Papers.«arxiv-2107.01541».gradient_kurthDist_fst`,
   `Papers.«arxiv-2107.01541».gradient_kurthDist_snd`,
   `Papers.«arxiv-2107.01541».kurthDist_isGravitationalVlasovPoissonOn`).
3. **Time-periodic Kurth family and Hamiltonian evolution**
   (`Papers.«arxiv-2107.01541».kurthShear`, `Papers.«arxiv-2107.01541».kurthFamily`,
   `Papers.«arxiv-2107.01541».kurthDensity`, `Papers.«arxiv-2107.01541».kurthFamilyPotential`,
   `Papers.«arxiv-2107.01541».spatialDensity_kurthFamily`,
   `Papers.«arxiv-2107.01541».laplacian_kurthFamilyPotential`,
   `Papers.«arxiv-2107.01541».vlasovResidual_kurthFamily_eq_zero`,
   `Papers.«arxiv-2107.01541».kurthFamily_isGravitationalVlasovPoissonOn`,
   `Papers.«arxiv-2107.01541».periodic_kurthFamily`,
   `Papers.«arxiv-2107.01541».tendsto_kurthFamily_zero`, `Papers.«arxiv-2107.01541».kurthR`,
   `Papers.«arxiv-2107.01541».kurthP`, `Papers.«arxiv-2107.01541».kurthB`,
   `Papers.«arxiv-2107.01541».kurthHam`, `Papers.«arxiv-2107.01541».kurthR_kurthP_solve_ham`,
   `Papers.«arxiv-2107.01541».det_fderiv_kurthR_kurthP`).

## Source correspondence

* `main.tex`: Sections 1 and 3 (`\label{Qdef}`, `\label{UQkurth}`,
  `\label{kurthf}`, `\label{faufMQ}`, `\label{Ueps}`, `\label{eQkurth}`, `\label{classham}`,
  `\label{Nintro}`, `\label{QeL}`, `\label{got9}`, `\label{kiv}`, `\label{R_kurth}`--
  `\label{ham_kurth}`, Lemmas `\ref{rhokurth}`, `\ref{feps_sol}`, `\ref{Zham}`, lines 145--269,
  658--767).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2107_01541
open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Matrix Real RealInnerProductSpace Topology
/-! ### 1. Kurth Steady State $Q_{\mathrm{K}}$, $\tilde{Q}_{\mathrm{K}}$, and $U_{Q_{\mathrm{K}}}$
-/
section KurthSteadyState

/-- Reduced quadratic form $F(r, p_r, \beta) = 1 - r^2 - p_r^2 - \beta / r^2 + \beta$. -/
def kurthQuad (r p_r β : ℝ) : ℝ := 1 - r ^ 2 - p_r ^ 2 - β / r ^ 2 + β
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthQuad`. -/
theorem kurthQuad_def (r p_r β : ℝ) :
    kurthQuad r p_r β = 1 - r ^ 2 - p_r ^ 2 - β / r ^ 2 + β := rfl
/-- At $\beta = 0$, `Papers.«arxiv-2107.01541».kurthQuad` reduces to $1 - r^2 - p_r^2$. -/
@[simp, grind =] theorem kurthQuad_zero_angMom (r p_r : ℝ) :
    kurthQuad r p_r 0 = 1 - r ^ 2 - p_r ^ 2 := by simp [kurthQuad_def]
/-- Phase-space identification of `Papers.«arxiv-2107.01541».kurthQuad` in spherical variables
for $x \neq 0$. -/
theorem kurthQuad_eq_phase {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    kurthQuad ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
      1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 := by
  rw [kurthQuad_def, norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div hx v,
    angMomSq_eq_norm_cross3_sq]; ring
private lemma phaseQuad_eq_product (x v : Vec3) : 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 =
    (1 - ‖x‖ ^ 2) * (1 - ‖v‖ ^ 2) - ⟪x, v⟫_ℝ ^ 2 := by rw [norm_cross3_sq]; ring
/-- Radial profile $U_{Q_{\mathrm{K}}}(r)$: $\frac{1}{2}r^2 - \frac{3}{2}$ for $r \le 1$, and
$-1/r$ for $r > 1$. -/
def kurthPotentialProfile (r : ℝ) : ℝ := if r ≤ 1 then r ^ 2 / 2 - 3 / 2 else -(r⁻¹)
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthPotentialProfile`. -/
theorem kurthPotentialProfile_def (r : ℝ) :
    kurthPotentialProfile r = if r ≤ 1 then r ^ 2 / 2 - 3 / 2 else -(r⁻¹) := rfl
/-- Value of `Papers.«arxiv-2107.01541».kurthPotentialProfile` at $r = 0$. -/
@[simp, grind =] theorem kurthPotentialProfile_zero : kurthPotentialProfile 0 = -(3 / 2) := by
  simp [kurthPotentialProfile_def]
/-- Value of `Papers.«arxiv-2107.01541».kurthPotentialProfile` at $r = 1$. -/
@[simp, grind =] theorem kurthPotentialProfile_one : kurthPotentialProfile 1 = -1 := by
  norm_num [kurthPotentialProfile_def]
/-- Evaluation of `Papers.«arxiv-2107.01541».kurthPotentialProfile` for $r \le 1$. -/
theorem kurthPotentialProfile_of_le_one {r : ℝ} (hr : r ≤ 1) :
    kurthPotentialProfile r = r ^ 2 / 2 - 3 / 2 := ite_eq_left hr
/-- Evaluation of `Papers.«arxiv-2107.01541».kurthPotentialProfile` for $1 < r$. -/
theorem kurthPotentialProfile_of_one_lt {r : ℝ} (hr : 1 < r) :
    kurthPotentialProfile r = -(r⁻¹) := ite_eq_right (not_le_of_gt hr)
private lemma kurthPotentialProfile_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    kurthPotentialProfile r = -(r⁻¹) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · norm_num [kurthPotentialProfile_def]
  · exact kurthPotentialProfile_of_one_lt hlt
/-- Everywhere differentiability of `Papers.«arxiv-2107.01541».kurthPotentialProfile`. -/
theorem hasDerivAt_kurthPotentialProfile (r : ℝ) :
    HasDerivAt kurthPotentialProfile (if r ≤ 1 then r else r⁻¹ ^ 2) r := by
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · rw [ite_eq_left hr.le]
    exact ((((hasDerivAt_pow 2 r).div_const 2).sub_const (3 / 2 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with t ht
          exact kurthPotentialProfile_of_le_one ht.le)).congr_deriv (by ring)
  · norm_num only [le_refl, ↓reduceIte]
    have hd1 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2 - 3 / 2) 1 (Set.Iic 1) 1 := by
      simpa using (((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).sub_const (3 / 2 : ℝ)).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t : ℝ ↦ -(t⁻¹)) 1 (Set.Ici 1) 1 :=
      (by convert (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).neg using 1; norm_num :
        HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) 1 1).hasDerivWithinAt
    simpa only [Set.Ici_union_Iic, hasDerivWithinAt_univ] using
      (hd2.congr (fun _ ht ↦ kurthPotentialProfile_of_one_le ht)
        (by rw [kurthPotentialProfile_one]; norm_num)).union
      (hd1.congr (fun _ ht ↦ kurthPotentialProfile_of_le_one ht)
        (by rw [kurthPotentialProfile_one]; norm_num))
  · rw [ite_eq_right (not_le_of_gt hr)]
    exact ((hasDerivAt_inv (zero_lt_one.trans hr).ne').neg).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with t ht
          exact kurthPotentialProfile_of_one_lt ht) |>.congr_deriv (by simp)
/-- `Papers.«arxiv-2107.01541».kurthPotentialProfile` is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_kurthPotentialProfile : ContDiff ℝ 1 kurthPotentialProfile := by
  let d : ℝ → ℝ := fun r ↦ if r ≤ 1 then r else r⁻¹ ^ 2
  have hd_cont : Continuous d := by
    rw [continuous_iff_continuousAt]; intro r; rcases lt_trichotomy r 1 with hr | rfl | hr
    · exact continuousAt_id.congr (by filter_upwards [Iio_mem_nhds hr] with t ht; simp [d, ht.le])
    · have h1 : ContinuousWithinAt d (Set.Iic 1) 1 := continuousAt_id.continuousWithinAt.congr
        (fun t (ht : t ≤ 1) ↦ by simp [d, ht]) (by simp [d])
      have h2 : ContinuousWithinAt d (Set.Ici 1) 1 :=
        ((continuousAt_inv₀ one_ne_zero).pow 2).continuousWithinAt.congr (fun t (ht : 1 ≤ t) ↦ by
          rcases eq_or_lt_of_le ht with rfl | hlt <;> simp [d, not_le_of_gt, *]) (by simp [d])
      simpa only [Set.Ici_union_Iic, continuousWithinAt_univ] using h2.union h1
    · exact ((continuousAt_inv₀ (zero_lt_one.trans hr).ne').pow 2).congr (by
        filter_upwards [Ioi_mem_nhds hr] with t ht; simp [d, not_le_of_gt ht])
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun r ↦ d r • (1 : ℝ →L[ℝ] ℝ), hd_cont.smul continuous_const, fun r ↦
    (hasDerivAt_kurthPotentialProfile r).hasFDerivAt.congr_fderiv
      (by ext; dsimp [d]; split_ifs <;> simp)⟩
/-- `Papers.«arxiv-2107.01541».kurthPotentialProfile` is $C^1$ on $[0, \infty)$. -/
theorem contDiffOn_one_kurthPotentialProfile_Ici :
    ContDiffOn ℝ 1 kurthPotentialProfile (Set.Ici 0) :=
  contDiff_one_kurthPotentialProfile.contDiffOn
/-- Derivative of `Papers.«arxiv-2107.01541».kurthPotentialProfile` at $r = 0$ vanishes. -/
theorem deriv_kurthPotentialProfile_zero : deriv kurthPotentialProfile 0 = 0 := by
  simpa using (hasDerivAt_kurthPotentialProfile 0).deriv
/-- Second derivative of `Papers.«arxiv-2107.01541».kurthPotentialProfile` at $r = 0$ equals $1$.
-/
theorem deriv_deriv_kurthPotentialProfile_zero : deriv (deriv kurthPotentialProfile) 0 = 1 := by
  have hev : deriv kurthPotentialProfile =ᶠ[𝓝 0] fun t : ℝ ↦ t := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    rw [(hasDerivAt_kurthPotentialProfile t).deriv, ite_eq_left ht.le]
  rw [hev.deriv_eq, deriv_id'']
/-- Away from $r = 1$, `Papers.«arxiv-2107.01541».kurthPotentialProfile` is smooth
($C^\infty$). -/
theorem contDiffAt_kurthPotentialProfile_of_ne_one {r : ℝ} (hr : r ≠ 1) :
    ContDiffAt ℝ ⊤ kurthPotentialProfile r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · refine ((((contDiff_id.pow 2).div_const 2).sub contDiff_const :
        ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 2 / 2 - 3 / 2)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht; exact kurthPotentialProfile_of_le_one ht.le
  · refine ((contDiffAt_inv ℝ (zero_lt_one.trans hgt).ne').neg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht; exact kurthPotentialProfile_of_one_lt ht
/-- Kurth gravitational potential $U_{Q_{\mathrm{K}}}(x) = U_{Q_{\mathrm{K}}}(\|x\|)$. -/
def kurthPotential (x : Vec3) : ℝ := kurthPotentialProfile ‖x‖
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthPotential`. -/
theorem kurthPotential_def (x : Vec3) : kurthPotential x = kurthPotentialProfile ‖x‖ := rfl
/-- Value of `Papers.«arxiv-2107.01541».kurthPotential` at the origin. -/
@[simp, grind =] theorem kurthPotential_zero : kurthPotential 0 = -(3 / 2) := by
  simp [kurthPotential_def]
/-- Sign-reversal symmetry of `Papers.«arxiv-2107.01541».kurthPotential`. -/
@[simp, grind =] theorem kurthPotential_neg (x : Vec3) :
    kurthPotential (-x) = kurthPotential x := by simp [kurthPotential_def]
/-- `Papers.«arxiv-2107.01541».kurthPotential` is spatially spherically symmetric. -/
theorem isSphericallySymmetricSpatial_kurthPotential :
    IsSphericallySymmetricSpatial kurthPotential :=
  isSphericallySymmetricSpatial_comp_norm kurthPotentialProfile
/-- `Papers.«arxiv-2107.01541».kurthPotential` is globally $C^1$ on $\mathbb{R}^3$. -/
theorem contDiff_one_kurthPotential : ContDiff ℝ 1 kurthPotential := by
  rw [contDiff_iff_contDiffAt]; intro x; rcases eq_or_ne x 0 with rfl | hx
  · refine ((((contDiff_norm_sq ℝ).div_const 2).sub contDiff_const :
        ContDiff ℝ 1 (fun y : Vec3 ↦ ‖y‖ ^ 2 / 2 - 3 / 2)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) zero_lt_one] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [kurthPotential_def, kurthPotentialProfile_of_le_one hy.le]
  · exact contDiff_one_kurthPotentialProfile.contDiffAt.comp x (contDiffAt_norm ℝ hx)
/-- On $\{\|x\| \neq 1\}$, `Papers.«arxiv-2107.01541».kurthPotential` is smooth ($C^\infty$). -/
theorem contDiffOn_kurthPotential_ne_one : ContDiffOn ℝ ⊤ kurthPotential {x : Vec3 | ‖x‖ ≠ 1} := by
  intro x (hx : ‖x‖ ≠ 1); refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hmem : x ∈ Metric.ball (0 : Vec3) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    refine ((((contDiff_norm_sq ℝ).div_const 2).sub contDiff_const :
        ContDiff ℝ ⊤ (fun y : Vec3 ↦ ‖y‖ ^ 2 / 2 - 3 / 2)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [kurthPotential_def, kurthPotentialProfile_of_le_one hy.le]
  · exact (contDiffAt_kurthPotentialProfile_of_ne_one hx).comp x
      (contDiffAt_norm ℝ (norm_pos_iff.mp (zero_lt_one.trans hgt)))
/-- Far-field decay `kurthPotential x → 0` along `Bornology.cobounded Vec3`. -/
theorem tendsto_kurthPotential_cobounded :
    Tendsto kurthPotential (Bornology.cobounded Vec3) (𝓝 0) := by
  have hlim : Tendsto (fun x : Vec3 ↦ -(‖x‖⁻¹)) (Bornology.cobounded Vec3) (𝓝 0) := by
    simpa using ((tendsto_norm_cobounded_atTop (E := Vec3)).inv_tendsto_atTop).neg
  refine hlim.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := Vec3)).eventually_gt_atTop 1] with x hx
  rw [kurthPotential_def, kurthPotentialProfile_of_one_lt hx]
/-- Effective radial potential $U_{\mathrm{eff, K}}(r, \beta) = U_{Q_{\mathrm{K}}}(r) +
\frac{\beta}{2 r^2}$. -/
def kurthEffPotential (r β : ℝ) : ℝ := kurthPotentialProfile r + β / (2 * r ^ 2)
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthEffPotential`. -/
theorem kurthEffPotential_def (r β : ℝ) :
    kurthEffPotential r β = kurthPotentialProfile r + β / (2 * r ^ 2) := rfl
/-- At $\beta = 0$, `Papers.«arxiv-2107.01541».kurthEffPotential` equals
`Papers.«arxiv-2107.01541».kurthPotentialProfile`. -/
@[simp, grind =] theorem kurthEffPotential_zero_angMom (r : ℝ) :
    kurthEffPotential r 0 = kurthPotentialProfile r := by simp [kurthEffPotential_def]
/-- Evaluation of `Papers.«arxiv-2107.01541».kurthEffPotential` for $r \le 1$. -/
theorem kurthEffPotential_of_le_one {r : ℝ} (hr : r ≤ 1) (β : ℝ) :
    kurthEffPotential r β = r ^ 2 / 2 - 3 / 2 + β / (2 * r ^ 2) := by
  rw [kurthEffPotential_def, kurthPotentialProfile_of_le_one hr]
/-- Bridge between `Papers.«arxiv-2107.01541».kurthEffPotential` ($\beta = \ell^2$) and
`TauCeti.effectivePotential`. -/
theorem kurthEffPotential_sq_eq_effectivePotential (r ℓ : ℝ) :
    kurthEffPotential r (ℓ ^ 2) = TauCeti.effectivePotential 1 ℓ kurthPotentialProfile r := by
  rw [kurthEffPotential_def, TauCeti.effectivePotential_apply]; ring
/-- Algebraic relation between `Papers.«arxiv-2107.01541».kurthQuad` and
`Papers.«arxiv-2107.01541».kurthEffPotential`. -/
theorem kurthQuad_eq_energy {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≤ 1) (p_r β : ℝ) :
    kurthQuad r p_r β = -2 * (1 + (p_r ^ 2 / 2 + kurthEffPotential r β)) + β := by
  rw [kurthQuad_def, kurthEffPotential_of_le_one hr1]; field_simp [hr0]; ring
/-- Steady-state Kurth distribution $Q_{\mathrm{K}}(x, v)$ on $\mathbb{R}^3 \times \mathbb{R}^3$.
-/
def kurthDist (x v : Vec3) : ℝ :=
  if 0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1 then
    (3 / (4 * π ^ 3)) * (1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2) ^ (-(1 / 2 : ℝ))
  else 0
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthDist`. -/
theorem kurthDist_def (x v : Vec3) : kurthDist x v =
    if 0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1 then
      (3 / (4 * π ^ 3)) * (1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2) ^ (-(1 / 2 : ℝ)) else 0 := rfl
/-- Spatial sign-reversal symmetry of `Papers.«arxiv-2107.01541».kurthDist`. -/
@[simp, grind =] theorem kurthDist_neg_left (x v : Vec3) :
    kurthDist (-x) v = kurthDist x v := by simp [kurthDist_def]
/-- Velocity sign-reversal symmetry of `Papers.«arxiv-2107.01541».kurthDist`. -/
@[simp, grind =] theorem kurthDist_neg_right (x v : Vec3) :
    kurthDist x (-v) = kurthDist x v := by simp [kurthDist_def]
/-- Nonnegativity of `Papers.«arxiv-2107.01541».kurthDist`. -/
theorem kurthDist_nonneg (x v : Vec3) : 0 ≤ kurthDist x v := by
  rw [kurthDist_def]; split_ifs with h
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _)
  · exact le_rfl
/-- Characterization of the strict support $\{Q_{\mathrm{K}} > 0\}$. -/
theorem kurthDist_pos_iff (x v : Vec3) : 0 < kurthDist x v ↔
    0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1 := by
  rw [kurthDist_def]; split_ifs with h
  · exact iff_of_true (mul_pos (by positivity) (Real.rpow_pos_of_pos h.1 _)) h
  · exact iff_of_false (lt_irrefl 0) h
/-- Spherical symmetry of `Papers.«arxiv-2107.01541».kurthDist` under $\mathrm{SO}(3)$. -/
theorem isSphericallySymmetricPhase_kurthDist : IsSphericallySymmetricPhase kurthDist :=
  fun A x v ↦ by rw [kurthDist_def, kurthDist_def, (so3LinearIsometry A).norm_map,
    (so3LinearIsometry A).norm_map, norm_cross3_so3LinearIsometry]
/-- Points in the support of `Papers.«arxiv-2107.01541».kurthDist` satisfy $\|x\| < 1$ and
$\|v\| < 1$. -/
theorem norm_lt_one_of_kurthDist_pos {x v : Vec3} (h : 0 < kurthDist x v) :
    ‖x‖ < 1 ∧ ‖v‖ < 1 := by
  obtain ⟨hq, _⟩ := (kurthDist_pos_iff x v).mp h
  have hprod : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    have := phaseQuad_eq_product x v; linarith [sq_nonneg ⟪x, v⟫_ℝ]
  have hcross_sq : ‖cross3 x v‖ ^ 2 < 1 := by nlinarith [norm_nonneg (cross3 x v)]
  have hsum : ‖x‖ ^ 2 + ‖v‖ ^ 2 < 2 := by linarith
  have hx_sq : ‖x‖ ^ 2 < 1 := by
    by_contra hx_ge; push Not at hx_ge; have : 1 < ‖v‖ ^ 2 := by nlinarith
    linarith
  have hv_sq : ‖v‖ ^ 2 < 1 := by nlinarith
  exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg v]⟩
/-- `Papers.«arxiv-2107.01541».kurthDist` vanishes whenever $1 \le \|x\|$. -/
theorem kurthDist_eq_zero_of_one_le_norm_left {x v : Vec3} (hx : 1 ≤ ‖x‖) : kurthDist x v = 0 := by
  by_contra hne; exact not_lt_of_ge hx (norm_lt_one_of_kurthDist_pos
    (lt_of_le_of_ne (kurthDist_nonneg x v) (Ne.symm hne))).1
/-- Reduced Jeans profile $\tilde{Q}_{\mathrm{K}}(e, \beta)$ of the Kurth solution. -/
def kurthReducedDist (e β : ℝ) : ℝ := if 0 < -2 * (1 + e) + β ∧ β < 1 then
    (3 / (4 * π ^ 3)) * (-2 * (1 + e) + β) ^ (-(1 / 2 : ℝ)) else 0
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthReducedDist`. -/
theorem kurthReducedDist_def (e β : ℝ) : kurthReducedDist e β = if 0 < -2 * (1 + e) + β ∧ β < 1 then
    (3 / (4 * π ^ 3)) * (-2 * (1 + e) + β) ^ (-(1 / 2 : ℝ)) else 0 := rfl
/-- Nonnegativity of `Papers.«arxiv-2107.01541».kurthReducedDist`. -/
theorem kurthReducedDist_nonneg (e β : ℝ) : 0 ≤ kurthReducedDist e β := by
  rw [kurthReducedDist_def]; split_ifs with h
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _)
  · exact le_rfl
/-- Characterization of the strict support $\{\tilde{Q}_{\mathrm{K}} > 0\}$. -/
theorem kurthReducedDist_pos_iff (e β : ℝ) :
    0 < kurthReducedDist e β ↔ 0 < -2 * (1 + e) + β ∧ β < 1 := by
  rw [kurthReducedDist_def]; split_ifs with h
  · exact iff_of_true (mul_pos (by positivity) (Real.rpow_pos_of_pos h.1 _)) h
  · exact iff_of_false (lt_irrefl 0) h
/-- Derivative of `s ↦ kurthReducedDist s β` on $\{-2(1 + e) + \beta > 0\} \cap \{\beta < 1\}$.
-/
theorem hasDerivAt_kurthReducedDist {e β : ℝ} (h1 : 0 < -2 * (1 + e) + β) (h2 : β < 1) :
    HasDerivAt (fun s ↦ kurthReducedDist s β)
      ((3 / (4 * π ^ 3)) * (-2 * (1 + e) + β) ^ (-(3 / 2 : ℝ))) e := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * (1 + s) + β) (-2) e := by
    simpa using (((hasDerivAt_const e (1 : ℝ)).add (hasDerivAt_id e)).const_mul (-2)).add_const β
  have hcont : Continuous fun s : ℝ ↦ -2 * (1 + s) + β :=
    (continuous_const.mul (continuous_const.add continuous_id)).add continuous_const
  refine (((hlin.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1.ne')).const_mul
    (3 / (4 * π ^ 3))).congr_of_eventuallyEq ?_).congr_deriv
    (by rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]; ring)
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h1] with s hs
  rw [kurthReducedDist_def, ite_eq_left ⟨hs, h2⟩]
/-- Nonvanishing energy derivative $\partial_e \tilde{Q}_{\mathrm{K}}(e, \beta) \neq 0$ on support.
-/
theorem deriv_kurthReducedDist_ne_zero {e β : ℝ} (h1 : 0 < -2 * (1 + e) + β) (h2 : β < 1) :
    deriv (fun s ↦ kurthReducedDist s β) e ≠ 0 := by
  rw [(hasDerivAt_kurthReducedDist h1 h2).deriv]
  exact (mul_pos (by positivity) (Real.rpow_pos_of_pos h1 _)).ne'
private lemma norm_cross3_lt_one_iff (x v : Vec3) :
    ‖cross3 x v‖ < 1 ↔ angMomSq x v < 1 := by
  rw [angMomSq_eq_norm_cross3_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (cross3 x v)],
    fun h ↦ by nlinarith [norm_nonneg (cross3 x v)]⟩
/-- Global Jeans identification $Q_{\mathrm{K}}(x, v) =
\tilde{Q}_{\mathrm{K}}(e_{Q_{\mathrm{K}}}(x, v), \ell^2(x, v))$ on $\mathbb{R}^3 \times
\mathbb{R}^3$. -/
theorem kurthDist_eq_kurthReducedDist (x v : Vec3) :
    kurthDist x v = kurthReducedDist (particleEnergy kurthPotential x v) (angMomSq x v) := by
  by_cases hx : ‖x‖ ≤ 1
  · have harg : -2 * (1 + particleEnergy kurthPotential x v) + angMomSq x v =
        1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 := by
      rw [particleEnergy_def, kurthPotential_def, kurthPotentialProfile_of_le_one hx,
        angMomSq_eq_norm_cross3_sq]; ring
    simp only [kurthDist_def, kurthReducedDist_def, harg, (norm_cross3_lt_one_iff x v).symm]
  · have hgt : 1 < ‖x‖ := lt_of_not_ge hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
    have hrhs : ¬(0 < -2 * (1 + particleEnergy kurthPotential x v) + angMomSq x v ∧
        angMomSq x v < 1) := by
      rintro ⟨hpos, hlt⟩
      rw [particleEnergy_def, kurthPotential_def, kurthPotentialProfile_of_one_lt hgt,
        norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div hx0 v] at hpos
      have hmul : 0 < ‖x‖ ^ 2 * (-2 * (1 + ((TauCeti.radialMomentum (x, v) ^ 2 +
          angMomSq x v / ‖x‖ ^ 2) / 2 + -(‖x‖⁻¹))) + angMomSq x v) :=
        mul_pos (sq_pos_of_pos (zero_lt_one.trans hgt)) hpos
      rw [show ‖x‖ ^ 2 * (-2 * (1 + ((TauCeti.radialMomentum (x, v) ^ 2 +
            angMomSq x v / ‖x‖ ^ 2) / 2 + -(‖x‖⁻¹))) + angMomSq x v) =
          -(‖x‖ - 1) ^ 2 - (1 - angMomSq x v) * (‖x‖ ^ 2 - 1) -
            ‖x‖ ^ 2 * TauCeti.radialMomentum (x, v) ^ 2 from by
        field_simp [(zero_lt_one.trans hgt).ne']; ring] at hmul
      nlinarith [sq_nonneg (‖x‖ - 1),
        mul_nonneg (sub_nonneg.mpr hlt.le) (by nlinarith : 0 ≤ ‖x‖ ^ 2 - 1),
        mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg (TauCeti.radialMomentum (x, v)))]
    rw [kurthDist_eq_zero_of_one_le_norm_left hgt.le, kurthReducedDist_def, ite_eq_right hrhs]

end KurthSteadyState

/-! ### 2. Charge Density and Poisson / Newtonian Potential of $Q_{\mathrm{K}}$ -/

section KurthDensityAndPoisson

private lemma lintegral_fin_three_radial {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ v : Vec3, H ‖v‖ =
      ENNReal.ofReal (4 * π) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * H s := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun v ↦ H ‖v‖)
    (hH.comp measurable_norm)]
  have hinner : ∀ u : Metric.sphere (0 : Vec3) 1, (∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (Module.finrank ℝ Vec3 - 1)) * H ‖s • (u : Vec3)‖) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * H s := fun u ↦
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [finrank_euclideanSpace_fin, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hs.le]
  have hvol : (volume : Measure Vec3).toSphere Set.univ = ENNReal.ofReal (4 * π) := by
    rw [← MeasureTheory.ofReal_measureReal, volume_toSphere_fin_three]
  simp_rw [hinner, lintegral_const, hvol, mul_comm]
private lemma sin_image_Ioo_pi_div_two : Real.sin '' Set.Ioo 0 (π / 2) = Set.Ioo 0 1 := by
  ext s; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (half_pos Real.pi_pos).le⟩
      ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩ hθ.1
    have h2 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
    rw [Real.sin_zero] at h1; rw [Real.sin_pi_div_two] at h2; exact ⟨h1, h2⟩
  · intro hs; exact ⟨Real.arcsin s, ⟨Real.arcsin_pos.mpr hs.1, Real.arcsin_lt_pi_div_two.mpr hs.2⟩,
      Real.sin_arcsin (by linarith [hs.1]) hs.2.le⟩
private lemma lintegral_origin_kurth :
    ∫⁻ v : Vec3, ENNReal.ofReal (kurthDist 0 v) = ENNReal.ofReal (3 / (4 * π)) := by
  let g : ℝ → ℝ :=
    (Set.Iio (1 : ℝ)).indicator fun s ↦ (3 / (4 * π ^ 3)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
  have hg_meas : Measurable g := (measurable_const.mul
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator measurableSet_Iio
  have hfun : (fun v : Vec3 ↦ ENNReal.ofReal (kurthDist 0 v)) =
      fun v : Vec3 ↦ (ENNReal.ofReal ∘ g) ‖v‖ := funext fun v ↦ by
    have hlt : 0 < 1 - ‖v‖ ^ 2 ↔ ‖v‖ < 1 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg v], fun h ↦ by nlinarith [norm_nonneg v]⟩
    simp only [Function.comp_apply, kurthDist_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, cross3_zero_left, add_zero, zero_lt_one, and_true,
      hlt, g, Set.indicator_apply, Set.mem_Iio]
  have heq : Set.EqOn (fun s ↦ ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal ∘ g) s)
      ((Set.Iio 1).indicator fun s ↦ ENNReal.ofReal
        (s ^ 2 * ((3 / (4 * π ^ 3)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))))) (Set.Ioi 0) :=
    fun s _ ↦ by by_cases hslt : s < 1 <;> simp [g, hslt, ← ENNReal.ofReal_mul (sq_nonneg s)]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioo (a := 0) (b := π / 2))
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) (Real.strictMonoOn_sin.injOn.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)))
    (fun s ↦ ENNReal.ofReal (s ^ 2 * ((3 / (4 * π ^ 3)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)))))
  rw [sin_image_Ioo_pi_div_two] at hchg
  have hcongr : Set.EqOn (fun θ : ℝ ↦ ENNReal.ofReal |Real.cos θ| * ENNReal.ofReal
      (Real.sin θ ^ 2 * ((3 / (4 * π ^ 3)) * (1 - Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ)))))
      (fun θ : ℝ ↦ ENNReal.ofReal ((3 / (4 * π ^ 3)) * Real.sin θ ^ 2)) (Set.Ioo 0 (π / 2)) :=
    fun θ hθ ↦ by
      dsimp only
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hrpow : (1 - Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.cos θ)⁻¹ := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          ← Real.rpow_natCast, ← Real.rpow_mul hcos.le]; norm_num [Real.rpow_neg_one]
      rw [abs_of_pos hcos, ← ENNReal.ofReal_mul hcos.le, hrpow]; congr 1; field_simp [hcos.ne']
  rw [hfun, lintegral_fin_three_radial (ENNReal.measurable_ofReal.comp hg_meas),
    setLIntegral_congr_fun measurableSet_Ioi heq, setLIntegral_indicator measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, hchg, setLIntegral_congr_fun measurableSet_Ioo hcongr,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.continuousOn (by fun_prop) : ContinuousOn (fun θ : ℝ ↦ (3 / (4 * π ^ 3)) *
        Real.sin θ ^ 2) (Set.Icc 0 (π / 2))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]; ring
private lemma lintegral_Ioo_mul_rpow_neg_half {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ ℓ in Set.Ioo (0 : ℝ) √(a / c), ENNReal.ofReal (ℓ * (a - c * ℓ ^ 2) ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (√a / c) := by
  let ψ : ℝ → ℝ := fun ℓ ↦ √(a - c * ℓ ^ 2); let ℓ₀ : ℝ := √(a / c)
  have hℓ₀ : 0 < ℓ₀ := Real.sqrt_pos.mpr (div_pos ha hc)
  have hpos : ∀ ℓ ∈ Set.Ioo 0 ℓ₀, 0 < a - c * ℓ ^ 2 := fun ℓ hℓ ↦ by
    have h := sq_lt_sq' (by linarith [hℓ.1, hℓ₀]) hℓ.2
    rw [Real.sq_sqrt (div_pos ha hc).le, lt_div_iff₀ hc] at h; linarith
  have himg : ψ '' Set.Ioo 0 ℓ₀ = Set.Ioo 0 √a := by
    ext u; constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨Real.sqrt_pos.mpr (hpos ℓ hℓ),
        Real.sqrt_lt_sqrt (hpos ℓ hℓ).le (by linarith [mul_pos hc (sq_pos_of_pos hℓ.1)])⟩
    · intro hu; have hu2 : u ^ 2 < a := by
        have h := sq_lt_sq' (by linarith [hu.1, Real.sqrt_nonneg a]) hu.2
        rwa [Real.sq_sqrt ha.le] at h
      refine ⟨√((a - u ^ 2) / c), ⟨Real.sqrt_pos.mpr (div_pos (by linarith) hc),
        Real.sqrt_lt_sqrt (div_pos (by linarith) hc).le
          (div_lt_div_of_pos_right (by linarith [sq_pos_of_pos hu.1]) hc)⟩, ?_⟩
      dsimp [ψ]; rw [Real.sq_sqrt (div_pos (by linarith) hc).le,
        show a - c * ((a - u ^ 2) / c) = u ^ 2 by field_simp [hc.ne']; ring]
      exact Real.sqrt_sq hu.1.le
  have hinj : Set.InjOn ψ (Set.Ioo 0 ℓ₀) := fun x hx y hy hxy ↦ by
    have hsq := congrArg (· ^ 2) hxy; dsimp [ψ] at hsq
    rw [Real.sq_sqrt (hpos x hx).le, Real.sq_sqrt (hpos y hy).le] at hsq
    nlinarith [mul_left_cancel₀ hc.ne' (by linarith : c * x ^ 2 = c * y ^ 2), hx.1, hy.1]
  have hderiv : ∀ ℓ ∈ Set.Ioo 0 ℓ₀,
      HasDerivWithinAt ψ (-c * ℓ * (a - c * ℓ ^ 2) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 ℓ₀) ℓ := by
    intro ℓ hℓ
    have hd : HasDerivAt (fun t ↦ a - c * t ^ 2) (-2 * c * ℓ) ℓ :=
      (((hasDerivAt_pow 2 ℓ).const_mul c).const_sub a).congr_deriv (by ring)
    refine (hd.sqrt (hpos ℓ hℓ).ne').hasDerivWithinAt.congr_deriv ?_
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg (hpos ℓ hℓ).le]; ring
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioo (a := 0) (b := ℓ₀))
    hderiv hinj (fun _ ↦ 1)
  have hcongr : Set.EqOn
      (fun ℓ : ℝ ↦ ENNReal.ofReal |-c * ℓ * (a - c * ℓ ^ 2) ^ (-(1 / 2 : ℝ))| * 1)
      (fun ℓ : ℝ ↦ ENNReal.ofReal c * ENNReal.ofReal (ℓ * (a - c * ℓ ^ 2) ^ (-(1 / 2 : ℝ))))
      (Set.Ioo 0 ℓ₀) := fun ℓ hℓ ↦ by
    dsimp only; rw [mul_one, neg_mul, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hc.le hℓ.1.le) (Real.rpow_nonneg (hpos ℓ hℓ).le _)),
      mul_assoc, ENNReal.ofReal_mul hc.le]
  rw [himg, setLIntegral_one, Real.volume_Ioo, sub_zero, setLIntegral_congr_fun measurableSet_Ioo
    hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  have hinv := congrArg (ENNReal.ofReal c⁻¹ * ·) hchg
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le, ← mul_assoc, ← ENNReal.ofReal_mul
    (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at hinv
  convert hinv.symm using 2; field_simp [hc.ne']
private lemma lintegral_inner_ell_kurth {r p_r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : |p_r| < √(1 - r ^ 2)) :
    (∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ *
        ENNReal.ofReal (if 0 < kurthQuad r p_r (ℓ ^ 2) ∧ ℓ ^ 2 < 1 then
          (3 / (4 * π ^ 3)) * kurthQuad r p_r (ℓ ^ 2) ^ (-(1 / 2 : ℝ)) else 0)) =
      ENNReal.ofReal ((3 / (4 * π ^ 3)) * (r ^ 2 / (1 - r ^ 2)) * √(1 - r ^ 2 - p_r ^ 2)) := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have ha : 0 < 1 - r ^ 2 - p_r ^ 2 := by
    have hsq : p_r ^ 2 < √(1 - r ^ 2) ^ 2 := by
      nlinarith [abs_lt.mp hp, Real.sqrt_nonneg (1 - r ^ 2), abs_nonneg p_r]
    rw [Real.sq_sqrt h1r.le] at hsq; linarith
  let a : ℝ := 1 - r ^ 2 - p_r ^ 2; let c : ℝ := (1 - r ^ 2) / r ^ 2
  have hc : 0 < c := div_pos h1r (sq_pos_of_pos hr0)
  let ℓ₀ : ℝ := √(a / c); have hℓ₀ : 0 < ℓ₀ := Real.sqrt_pos.mpr (div_pos ha hc)
  have hℓ₀_le : ℓ₀ ≤ r := by
    rw [← Real.sqrt_sq hr0.le]; apply Real.sqrt_le_sqrt
    rw [show a / c = a * r ^ 2 / (1 - r ^ 2) by dsimp [c]; field_simp [hr0.ne', h1r.ne'],
      div_le_iff₀ h1r]; nlinarith [sq_nonneg p_r]
  have hquad_eq : ∀ ℓ : ℝ, kurthQuad r p_r (ℓ ^ 2) = a - c * ℓ ^ 2 := fun ℓ ↦ by
    rw [kurthQuad_def]; dsimp [a, c]; field_simp [hr0.ne']; ring
  have hcond_iff : ∀ ℓ : ℝ, 0 < ℓ → (0 < kurthQuad r p_r (ℓ ^ 2) ∧ ℓ ^ 2 < 1 ↔ ℓ < ℓ₀) := by
    intro ℓ hℓ; rw [hquad_eq ℓ]; constructor
    · rintro ⟨hpos, _⟩; rw [← Real.sqrt_sq hℓ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) ((lt_div_iff₀ hc).mpr (by linarith))
    · intro hlt; have hsq : ℓ ^ 2 < a / c := by
        have h := sq_lt_sq' (by linarith [hℓ, hℓ₀]) hlt; rwa [Real.sq_sqrt (div_pos ha hc).le] at h
      exact ⟨by rw [lt_div_iff₀ hc] at hsq; linarith, by nlinarith [hℓ, hℓ₀, hℓ₀_le, hr0, hr1]⟩
  have heq : Set.EqOn
      (fun ℓ ↦ ENNReal.ofReal ℓ * ENNReal.ofReal (if 0 < kurthQuad r p_r (ℓ ^ 2) ∧ ℓ ^ 2 < 1
        then (3 / (4 * π ^ 3)) * kurthQuad r p_r (ℓ ^ 2) ^ (-(1 / 2 : ℝ)) else 0))
      ((Set.Iio ℓ₀).indicator fun ℓ ↦
        ENNReal.ofReal (3 / (4 * π ^ 3)) * ENNReal.ofReal (ℓ * (a - c * ℓ ^ 2) ^ (-(1 / 2 : ℝ))))
      (Set.Ioi 0) := fun ℓ (hℓ : 0 < ℓ) ↦ by
    dsimp only; by_cases hlt : ℓ < ℓ₀
    · rw [Set.indicator_of_mem (show ℓ ∈ Set.Iio ℓ₀ from hlt), ite_eq_left
        ((hcond_iff ℓ hℓ).mpr hlt), hquad_eq ℓ, ← ENNReal.ofReal_mul hℓ.le,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    · have hneg : ¬(0 < kurthQuad r p_r (ℓ ^ 2) ∧ ℓ ^ 2 < 1) := fun h ↦ hlt ((hcond_iff ℓ hℓ).mp h)
      rw [Set.indicator_of_notMem (show ℓ ∉ Set.Iio ℓ₀ from hlt), ite_eq_right hneg,
        ENNReal.ofReal_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, setLIntegral_indicator measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioo_mul_rpow_neg_half ha hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [a, c]; field_simp [Real.pi_ne_zero, hr0.ne', h1r.ne']
private lemma lintegral_nonzero_kurth {x : Vec3} (hx : x ≠ 0) (hx1 : ‖x‖ < 1) :
    ∫⁻ v : Vec3, ENNReal.ofReal (kurthDist x v) = ENNReal.ofReal (3 / (4 * π)) := by
  let r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  let R : ℝ := √(1 - r ^ 2); have hR : 0 < R := Real.sqrt_pos.mpr h1r
  let G : ℝ → ℝ → ℝ≥0∞ := fun p_r β ↦ ENNReal.ofReal (if 0 < kurthQuad r p_r β ∧ β < 1 then
    (3 / (4 * π ^ 3)) * kurthQuad r p_r β ^ (-(1 / 2 : ℝ)) else 0)
  have hG_meas : Measurable (Function.uncurry G) := by
    have hq : Measurable fun p : ℝ × ℝ ↦ kurthQuad r p.1 p.2 := by
      simp only [kurthQuad_def]; fun_prop
    exact ENNReal.measurable_ofReal.comp (Measurable.ite
      ((measurableSet_lt measurable_const hq).inter
        (measurableSet_lt measurable_snd measurable_const))
      (measurable_const.mul (hq.pow_const _)) measurable_const)
  have hfun : (fun v : Vec3 ↦ ENNReal.ofReal (kurthDist x v)) =
      fun v : Vec3 ↦ G (TauCeti.radialMomentum (x, v)) (angMomSq x v) := funext fun v ↦ by
    dsimp only [G]; congr 1
    rw [kurthDist_def, kurthQuad_eq_phase hx v]; simp only [norm_cross3_lt_one_iff]
  have houter : (∫⁻ p_r : ℝ, ∫⁻ ℓ in Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * G p_r (ℓ ^ 2)) =
      ∫⁻ p_r in Set.Ioo (-R) R,
        ENNReal.ofReal ((3 / (4 * π ^ 3)) * (r ^ 2 / (1 - r ^ 2)) * √(R ^ 2 - p_r ^ 2)) := by
    rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (-R), (volume : Measure ℝ).ae_ne R] with p_r _ _
    by_cases hp : |p_r| < R
    · rw [Set.indicator_of_mem (abs_lt.mp hp)]
      simpa [G, R, Real.sq_sqrt h1r.le, ENNReal.ofReal_mul (norm_nonneg _)] using
        lintegral_inner_ell_kurth hr0 hx1 hp
    · have hzero : ∀ ℓ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal ℓ * G p_r (ℓ ^ 2) = 0 := fun ℓ _ ↦ by
        have hp2 : 1 - r ^ 2 ≤ p_r ^ 2 := by
          have : R ^ 2 ≤ p_r ^ 2 := by rw [← sq_abs p_r]; nlinarith [not_lt.mp hp, hR]
          rwa [Real.sq_sqrt h1r.le] at this
        have hqle : kurthQuad r p_r (ℓ ^ 2) ≤ 0 := by
          rw [kurthQuad_def]; have hsub : ℓ ^ 2 / r ^ 2 - ℓ ^ 2 = ℓ ^ 2 * ((1 - r ^ 2) / r ^ 2) :=
            by field_simp [hr0.ne']
          linarith [mul_nonneg (sq_nonneg ℓ) (div_nonneg h1r.le (sq_nonneg r))]
        simp [G, not_lt_of_ge hqle]
      rw [Set.indicator_of_notMem (fun h ↦ hp (abs_lt.mpr h)),
        setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  rw [hfun, lintegral_radialMomentum_angMomSq_ell hx hG_meas, houter,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.continuousOn (by fun_prop) :
        ContinuousOn (fun p_r : ℝ ↦ (3 / (4 * π ^ 3)) * (r ^ 2 / (1 - r ^ 2)) *
          √(R ^ 2 - p_r ^ 2)) (Set.Icc (-R) R)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  have hsub : ∫ p_r in (-R)..R, √(R ^ 2 - p_r ^ 2) = R ^ 2 * ∫ s in (-1 : ℝ)..1, √(1 - s ^ 2) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (f := fun p_r : ℝ ↦ √(R ^ 2 - p_r ^ 2)) (c := R) (a := -1) (b := 1)
    simp only [mul_neg_one, mul_one] at hcomp; rw [← hcomp]
    have heq : ∫ s in (-1 : ℝ)..1, √(R ^ 2 - (R * s) ^ 2) =
        ∫ s in (-1 : ℝ)..1, R * √(1 - s ^ 2) := intervalIntegral.integral_congr fun s _ ↦ by
      rw [show R ^ 2 - (R * s) ^ 2 = R ^ 2 * (1 - s ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [heq, intervalIntegral.integral_const_mul]; ring
  rw [hsub, integral_sqrt_one_sub_sq, show R ^ 2 = 1 - r ^ 2 from Real.sq_sqrt h1r.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [r] at h1r ⊢; field_simp [Real.pi_ne_zero, h1r.ne', hr0.ne']

private lemma lintegral_kurthDist_of_norm_lt_one {x : Vec3} (hx : ‖x‖ < 1) :
    ∫⁻ v : Vec3, ENNReal.ofReal (kurthDist x v) = ENNReal.ofReal (3 / (4 * π)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact lintegral_origin_kurth
  · exact lintegral_nonzero_kurth hx0 hx
private lemma measurable_kurthDist (x : Vec3) : Measurable (kurthDist x) := by
  have hc : Continuous fun v : Vec3 ↦ cross3 x v :=
    isBoundedBilinearMap_cross3.continuous.comp (continuous_const.prodMk continuous_id)
  have hq : Measurable fun v : Vec3 ↦ 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 := by fun_prop
  have hcross : Measurable fun v : Vec3 ↦ ‖cross3 x v‖ := (continuous_norm.comp hc).measurable
  change Measurable fun v ↦ kurthDist x v; simp_rw [kurthDist_def]
  exact Measurable.ite ((measurableSet_lt measurable_const hq).inter
    (measurableSet_lt hcross measurable_const)) (measurable_const.mul (hq.pow_const _))
    measurable_const
/-- Velocity integrability of `Papers.«arxiv-2107.01541».kurthDist` at every spatial point
$x \in \mathbb{R}^3$. -/
theorem integrable_kurthDist (x : Vec3) : Integrable (kurthDist x) := by
  by_cases hx1 : 1 ≤ ‖x‖
  · rw [show kurthDist x = 0 from funext fun v ↦ kurthDist_eq_zero_of_one_le_norm_left hx1]
    exact integrable_zero _ _ _
  · refine ⟨(measurable_kurthDist x).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun v : Vec3 ↦ ‖kurthDist x v‖ₑ) =
        fun v : Vec3 ↦ ENNReal.ofReal (kurthDist x v) from
      funext fun v ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (kurthDist_nonneg x v)],
      lintegral_kurthDist_of_norm_lt_one (lt_of_not_ge hx1)]
    exact ENNReal.ofReal_lt_top
/-- Explicit spatial charge density:
$\int_{\mathbb{R}^3} Q_{\mathrm{K}}(x, v)\,dv = \frac{3}{4\pi}\mathbf{1}_{B_1(0)}(x)$. -/
theorem spatialDensity_kurthDist (x : Vec3) :
    ∫ v : Vec3, kurthDist x v = (3 / (4 * π)) * (Metric.ball (0 : Vec3) 1).indicator 1 x := by
  by_cases hx1 : 1 ≤ ‖x‖
  · have hz : ∀ v : Vec3, kurthDist x v = 0 := fun v ↦ kurthDist_eq_zero_of_one_le_norm_left hx1
    have hx_not : x ∉ Metric.ball (0 : Vec3) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hx1
    simp_rw [hz, integral_zero, Set.indicator_of_notMem hx_not, mul_zero]
  · have hx_mem : x ∈ Metric.ball (0 : Vec3) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hx1
    have hofReal := ofReal_integral_eq_lintegral_ofReal (integrable_kurthDist x)
      (ae_of_all _ fun v ↦ kurthDist_nonneg x v)
    rw [lintegral_kurthDist_of_norm_lt_one (lt_of_not_ge hx1)] at hofReal
    have heq := congrArg ENNReal.toReal hofReal
    rw [ENNReal.toReal_ofReal (integral_nonneg fun v ↦ kurthDist_nonneg x v),
      ENNReal.toReal_ofReal (by positivity)] at heq
    rw [heq, Set.indicator_of_mem hx_mem, Pi.one_apply, mul_one]
private lemma spatialDensity_kurthDist_eq (t : ℝ) (x : Vec3) :
    spatialDensity (fun _ ↦ kurthDist) t x =
      (3 / (4 * π)) * (Metric.ball (0 : Vec3) 1).indicator 1 x := by
  rw [spatialDensity_def, spatialDensity_kurthDist]

private lemma integrable_spatialDensity_kurthDist_div_norm (x : Vec3) :
    Integrable (fun y : Vec3 ↦ spatialDensity (fun _ ↦ kurthDist) 0 y / ‖y - x‖) := by
  have hball : IntegrableOn (fun y : Vec3 ↦ ‖x - y‖ ^ (-1 : ℝ)) (Metric.ball x (‖x‖ + 1)) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (s := -1) (by simp) x
  have hsub : Metric.ball (0 : Vec3) 1 ⊆ Metric.ball x (‖x‖ + 1) := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
      _ = ‖y‖ + ‖x‖ := by simp [dist_zero_right, dist_zero_left]
      _ < 1 + ‖x‖ := by linarith [show ‖y‖ < 1 by simpa [dist_zero_right] using hy]
      _ = ‖x‖ + 1 := add_comm _ _
  have hon : IntegrableOn (fun y : Vec3 ↦ ‖y - x‖⁻¹) (Metric.ball (0 : Vec3) 1) volume :=
    (hball.mono_set hsub).congr_fun
      (fun y _ ↦ by dsimp only; rw [norm_sub_rev x y, Real.rpow_neg_one]) measurableSet_ball
  refine (((integrable_indicator_iff measurableSet_ball).mpr hon).const_mul (3 / (4 * π))).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only [spatialDensity_kurthDist_eq, div_eq_mul_inv]
  by_cases hy : y ∈ Metric.ball (0 : Vec3) 1 <;> simp [hy]

/-- Away from $\|x\| = 1$, `Papers.«arxiv-2107.01541».kurthPotential` satisfies Poisson's
equation $\Delta U_{Q_{\mathrm{K}}}(x) = 4\pi \rho_{Q_{\mathrm{K}}}(x)$. -/
theorem laplacian_kurthPotential {x : Vec3} (hx : ‖x‖ ≠ 1) :
    Δ kurthPotential x = 4 * π * spatialDensity (fun _ ↦ kurthDist) 0 x := by
  rw [spatialDensity_kurthDist_eq]; rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hmem : x ∈ Metric.ball (0 : Vec3) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hev : kurthPotential =ᶠ[𝓝 x] fun y : Vec3 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - 3 / 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [kurthPotential_def, kurthPotentialProfile_of_le_one hy.le]; ring
    let q : Vec3 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - 3 / 2
    have hcomp : Δ q x = 3 := by
      have hρ : ContDiff ℝ 2 (fun s : ℝ ↦ s / 2 - 3 / 2) :=
        (contDiff_id.div_const 2).sub contDiff_const
      rw [show q = fun y : Vec3 ↦ (fun s : ℝ ↦ s / 2 - 3 / 2) (‖y‖ ^ 2) from
          funext fun y ↦ by dsimp [q]; ring, hρ.laplacian_comp_norm_sq x,
        show deriv (fun s : ℝ ↦ s / 2 - 3 / 2) (‖x‖ ^ 2) = 1 / 2 from
          (((hasDerivAt_id (‖x‖ ^ 2)).div_const 2).sub_const (3 / 2 : ℝ)).deriv,
        show deriv (deriv (fun s : ℝ ↦ s / 2 - 3 / 2)) (‖x‖ ^ 2) = 0 from by
          rw [show deriv (fun s : ℝ ↦ s / 2 - 3 / 2) = fun _ ↦ (1 / 2 : ℝ) from funext fun s ↦
            (((hasDerivAt_id s).div_const 2).sub_const (3 / 2 : ℝ)).deriv, deriv_const],
        finrank_euclideanSpace_fin]; norm_num
    rw [(laplacian_congr_nhds hev).eq_of_nhds, hcomp, Set.indicator_of_mem hmem,
      Pi.one_apply, mul_one]; field_simp [Real.pi_ne_zero]
  · have hev : kurthPotential =ᶠ[𝓝 x] -(fun y : Vec3 ↦ ‖y‖ ^ (-1 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with
        y (hy : 1 < ‖y‖)
      simp [kurthPotential_def, kurthPotentialProfile_of_one_lt hy, Real.rpow_neg_one]
    have hlap : Δ (fun y : Vec3 ↦ ‖y‖ ^ (-1 : ℝ)) x = 0 := by
      rw [TauCeti.laplacian_norm_rpow_of_ne (-1) (norm_pos_iff.mp (zero_lt_one.trans hgt)),
        finrank_euclideanSpace_fin]; norm_num
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_neg, Pi.neg_apply, hlap, neg_zero,
      Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hgt.le),
      mul_zero, mul_zero]
/-- Global Newtonian potential identity $U_{Q_{\mathrm{K}}}(x) =
-\int_{\mathbb{R}^3} \frac{\rho_{Q_{\mathrm{K}}}(y)}{\|y - x\|}\,dy$. -/
theorem kurthPotential_eq_newtonianPotential (x : Vec3) :
    kurthPotential x = newtonianPotential (spatialDensity (fun _ ↦ kurthDist) 0) x := by
  let ρ₀ : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator fun _ ↦ 3 / (4 * π)
  have hρ_eq : spatialDensity (fun _ ↦ kurthDist) 0 = fun y : Vec3 ↦ ρ₀ ‖y‖ := funext fun y ↦ by
    rw [spatialDensity_kurthDist_eq]; by_cases hy : ‖y‖ < 1
    · simp [ρ₀, hy, show y ∈ Metric.ball (0 : Vec3) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hy]
    · simp [ρ₀, hy, show y ∉ Metric.ball (0 : Vec3) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hy]
  have hint := integrable_spatialDensity_kurthDist_div_norm x; rw [hρ_eq] at hint ⊢
  rcases eq_or_ne x 0 with rfl | hx
  · rw [newtonianPotential_radial_eq hint, kurthPotential_zero,
      setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) ↦ by
        by_cases hslt : s < 1
        · simp [ρ₀, hslt, max_eq_left hs.le]; field_simp [hs.ne']
        · simp [ρ₀, hslt] : Set.EqOn (fun s ↦ s ^ 2 * ρ₀ s / max s ‖(0 : Vec3)‖)
          ((Set.Iio 1).indicator fun s ↦ (3 / (4 * π)) * s) (Set.Ioi 0)),
      setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]; norm_num; field_simp [Real.pi_ne_zero]
  · rw [newtonianPotential_radial_eq_split hx hint, kurthPotential_def]
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx; rcases le_or_gt ‖x‖ 1 with hle | hgt
    · rw [kurthPotentialProfile_of_le_one hle, show ∫ s in Set.Ioo (0 : ℝ) ‖x‖, s ^ 2 * ρ₀ s =
          ∫ s in (0 : ℝ)..‖x‖, (3 / (4 * π)) * s ^ 2 by
        rw [intervalIntegral.integral_of_le hr0.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [ρ₀, hs.2.trans_le hle, mul_comm],
        show ∫ s in Set.Ioi ‖x‖, s * ρ₀ s = ∫ s in ‖x‖..(1 : ℝ), (3 / (4 * π)) * s by
          rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ by
              by_cases hslt : s < 1 <;> simp [ρ₀, hslt, mul_comm] : Set.EqOn (fun s ↦ s * ρ₀ s)
                ((Set.Iio 1).indicator fun s ↦ (3 / (4 * π)) * s) (Set.Ioi ‖x‖)),
            setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle],
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
        integral_id]; norm_num; field_simp [Real.pi_ne_zero, hr0.ne']; ring
    · rw [kurthPotentialProfile_of_one_lt hgt, show ∫ s in Set.Ioo (0 : ℝ) ‖x‖, s ^ 2 * ρ₀ s =
          ∫ s in (0 : ℝ)..1, (3 / (4 * π)) * s ^ 2 by
        rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by
            by_cases hslt : s < 1 <;> simp [ρ₀, hslt, mul_comm] : Set.EqOn (fun s ↦ s ^ 2 * ρ₀ s)
              ((Set.Iio 1).indicator fun s ↦ (3 / (4 * π)) * s ^ 2) (Set.Ioo 0 ‖x‖)),
          setIntegral_indicator measurableSet_Iio, Set.Ioo_inter_Iio, min_eq_right hgt.le,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one],
        setIntegral_eq_zero_of_forall_eq_zero (fun s (hs : ‖x‖ < s) ↦ by simp [ρ₀,
          not_lt_of_gt (hgt.trans hs)]), intervalIntegral.integral_const_mul, integral_pow,
        mul_zero, sub_zero]; norm_num; field_simp [Real.pi_ne_zero]
/-- Open regular locus in $\mathbb{R}^3 \times \mathbb{R}^3$ where
`Papers.«arxiv-2107.01541».kurthDist` is
smooth. -/
def kurthRegularPhase (x v : Vec3) : Prop :=
  (0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1) ∨
    1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 < 0 ∨ 1 < ‖cross3 x v‖
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthRegularPhase`. -/
theorem kurthRegularPhase_def (x v : Vec3) : kurthRegularPhase x v ↔
    (0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1) ∨
      1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 < 0 ∨ 1 < ‖cross3 x v‖ := Iff.rfl
/-- Characterization of `Papers.«arxiv-2107.01541».kurthRegularPhase`. -/
@[simp, grind =] theorem kurthRegularPhase_iff (x v : Vec3) : kurthRegularPhase x v ↔
    (0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ∧ ‖cross3 x v‖ < 1) ∨
      1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 < 0 ∨ 1 < ‖cross3 x v‖ := Iff.rfl
/-- Openness of `{p : Vec3 × Vec3 | kurthRegularPhase p.1 p.2}`. -/
theorem isOpen_kurthRegularPhase : IsOpen {p : Vec3 × Vec3 | kurthRegularPhase p.1 p.2} := by
  have hc : Continuous fun p : Vec3 × Vec3 ↦ cross3 p.1 p.2 :=
    isBoundedBilinearMap_cross3.continuous
  have hQ : Continuous fun p : Vec3 × Vec3 ↦
      1 - ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 + ‖cross3 p.1 p.2‖ ^ 2 := by fun_prop
  have hC : Continuous fun p : Vec3 × Vec3 ↦ ‖cross3 p.1 p.2‖ := continuous_norm.comp hc
  simpa only [kurthRegularPhase_iff, Set.ofPred_or, Set.ofPred_and] using
    ((isOpen_lt continuous_const hQ).inter (isOpen_lt hC continuous_const)).union
      ((isOpen_lt hQ continuous_const).union (isOpen_lt continuous_const hC))
/-- Any point avoiding the two singular hypersurfaces lies in
`Papers.«arxiv-2107.01541».kurthRegularPhase`. -/
theorem kurthRegularPhase_of_ne {x v : Vec3}
    (hq : 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ≠ 0) (hc : ‖cross3 x v‖ ≠ 1) :
    kurthRegularPhase x v := by
  rw [kurthRegularPhase_iff]; rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_or_gt_of_ne hc with hc1 | hc2
    · exact Or.inl ⟨hgt, hc1⟩
    · exact Or.inr (Or.inr hc2)
private lemma hasFDerivAt_phaseQuad (x v : Vec3) :
    HasFDerivAt (fun q : Vec3 × Vec3 ↦ 1 - ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 + ‖cross3 q.1 q.2‖ ^ 2)
      (((-2 : ℝ) • innerSL ℝ ((1 - ‖v‖ ^ 2) • x + ⟪x, v⟫_ℝ • v)).comp
          (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        ((-2 : ℝ) • innerSL ℝ ((1 - ‖x‖ ^ 2) • v + ⟪x, v⟫_ℝ • x)).comp
          (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (x, v) := by
  refine ((((((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (x, v)).sub hasFDerivAt_fst.norm_sq).sub
    hasFDerivAt_snd.norm_sq).add (hasFDerivAt_fst.norm_sq.mul hasFDerivAt_snd.norm_sq)).sub
    ((hasFDerivAt_fst.inner ℝ hasFDerivAt_snd).pow 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        rw [norm_cross3_sq]; ring)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  simp only [sub_apply, add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    inner_add_left, inner_smul_left, real_inner_comm v x, real_inner_comm dx v, conj_trivial]; ring
/-- Joint Fr\'echet derivative of `Papers.«arxiv-2107.01541».kurthDist` on its open interior
support. -/
theorem hasFDerivAt_kurthDist {x v : Vec3}
    (hq : 0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2) (hc : ‖cross3 x v‖ < 1) :
    HasFDerivAt (fun q : Vec3 × Vec3 ↦ kurthDist q.1 q.2)
      ((innerSL ℝ (((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) •
          ((1 - ‖v‖ ^ 2) • x + ⟪x, v⟫_ℝ • v))).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (innerSL ℝ (((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) •
          ((1 - ‖x‖ ^ 2) • v + ⟪x, v⟫_ℝ • x))).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3))
      (x, v) := by
  let Q : Vec3 × Vec3 → ℝ := fun q ↦ 1 - ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 + ‖cross3 q.1 q.2‖ ^ 2
  have hc0 : Continuous fun q : Vec3 × Vec3 ↦ cross3 q.1 q.2 :=
    isBoundedBilinearMap_cross3.continuous
  have hQ_cont : Continuous Q := by fun_prop
  have hopen : IsOpen {q : Vec3 × Vec3 | 0 < Q q ∧ ‖cross3 q.1 q.2‖ < 1} :=
    (isOpen_lt continuous_const hQ_cont).inter
      (isOpen_lt (continuous_norm.comp hc0) continuous_const)
  have hev : (fun q : Vec3 × Vec3 ↦ kurthDist q.1 q.2) =ᶠ[𝓝 (x, v)]
      (fun s : ℝ ↦ (3 / (4 * π ^ 3)) * s ^ (-(1 / 2 : ℝ))) ∘ Q := by
    filter_upwards [hopen.mem_nhds ⟨hq, hc⟩] with q hmem
    dsimp only [Function.comp_def]; rw [kurthDist_def, ite_eq_left hmem]
  have hcomp := ((((hasDerivAt_id (Q (x, v))).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl hq.ne')).const_mul (3 / (4 * π ^ 3))).comp_hasFDerivAt (x, v)
    (hasFDerivAt_phaseQuad x v)).congr_of_eventuallyEq hev
  have hcoef : -2 * ((3 / (4 * π ^ 3)) * (1 * -(1 / 2 : ℝ) * Q (x, v) ^ (-(1 / 2 : ℝ) - 1))) =
      (4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3 := by
    rw [kurthDist_def, ite_eq_left ⟨hq, hc⟩]
    have hpow : (Q (x, v) ^ (-(1 / 2 : ℝ))) ^ 3 = Q (x, v) ^ (-(1 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; norm_num
    dsimp only [Q] at hpow ⊢; rw [mul_pow, hpow]; field_simp [Real.pi_ne_zero]
  refine hcomp.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, innerSL_apply_apply, inner_smul_left, smul_eq_mul,
    conj_trivial, id_eq, Q]; rw [← hcoef]; ring
/-- Spatial gradient $\nabla_x Q_{\mathrm{K}}(x, v)$ on $\{Q_{\mathrm{K}} \neq 0\}$. -/
theorem gradient_kurthDist_fst {x v : Vec3}
    (hq : 0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2) (hc : ‖cross3 x v‖ < 1) :
    gradient (fun y : Vec3 ↦ kurthDist y v) x =
      ((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) • ((1 - ‖v‖ ^ 2) • x + ⟪x, v⟫_ℝ • v) := by
  have hid : HasFDerivAt (fun y : Vec3 ↦ (y, v)) ((ContinuousLinearMap.id ℝ Vec3).prod 0) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x)
  have hg' : HasFDerivAt (fun y : Vec3 ↦ kurthDist y v) (toDual ℝ Vec3
      (((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) • ((1 - ‖v‖ ^ 2) • x + ⟪x, v⟫_ℝ • v))) x := by
    refine ((hasFDerivAt_kurthDist hq hc).comp x hid).congr_fderiv ?_; ext dx; simp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hg').gradient
/-- Velocity gradient $\nabla_v Q_{\mathrm{K}}(x, v)$ on $\{Q_{\mathrm{K}} \neq 0\}$. -/
theorem gradient_kurthDist_snd {x v : Vec3}
    (hq : 0 < 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2) (hc : ‖cross3 x v‖ < 1) :
    gradient (fun w : Vec3 ↦ kurthDist x w) v =
      ((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) • ((1 - ‖x‖ ^ 2) • v + ⟪x, v⟫_ℝ • x) := by
  have hid : HasFDerivAt (fun w : Vec3 ↦ (x, w))
      ((0 : Vec3 →L[ℝ] Vec3).prod (ContinuousLinearMap.id ℝ Vec3)) v :=
    (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  have hg' : HasFDerivAt (fun w : Vec3 ↦ kurthDist x w) (toDual ℝ Vec3
      (((4 * π ^ 3 / 3) ^ 2 * kurthDist x v ^ 3) • ((1 - ‖x‖ ^ 2) • v + ⟪x, v⟫_ℝ • x))) v := by
    refine ((hasFDerivAt_kurthDist hq hc).comp v hid).congr_fderiv ?_; ext dv; simp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hg').gradient

end KurthDensityAndPoisson

/-! ### 3. Time-Dependent Kurth Family $f_\varepsilon$, $\rho_\varepsilon$, $U_\varepsilon$, and
Hamiltonian Evolution -/

section KurthTimePeriodicFamily

/-- Symplectic shear $\Lambda_\varepsilon(t)(x, v) = (\phi_\varepsilon(t)^{-1} x,
\phi_\varepsilon(t) v - \dot{\phi}_\varepsilon(t) x)$. -/
def kurthShear (ε t : ℝ) (x v : Vec3) : Vec3 × Vec3 :=
  ((kurthScale ε t)⁻¹ • x, kurthScale ε t • v - deriv (kurthScale ε) t • x)
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthShear`. -/
theorem kurthShear_def (ε t : ℝ) (x v : Vec3) : kurthShear ε t x v =
    ((kurthScale ε t)⁻¹ • x, kurthScale ε t • v - deriv (kurthScale ε) t • x) := rfl
private lemma deriv_kurthScale_zero_eps (t : ℝ) : deriv (kurthScale 0) t = 0 := by
  rw [show kurthScale 0 = fun _ : ℝ ↦ (1 : ℝ) from funext kurthScale_zero_eq_one, deriv_const]
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthShear` reduces to `(x, v)`. -/
@[simp, grind =] theorem kurthShear_zero_eps (t : ℝ) (x v : Vec3) :
    kurthShear 0 t x v = (x, v) := by
  rw [kurthShear_def, kurthScale_zero_eq_one, deriv_kurthScale_zero_eps]; simp
/-- Angular-momentum vector invariance under `Papers.«arxiv-2107.01541».kurthShear`. -/
theorem cross3_kurthShear (ε t : ℝ) (x v : Vec3) :
    cross3 (kurthShear ε t x v).1 (kurthShear ε t x v).2 = cross3 x v := by
  rw [kurthShear_def]; dsimp only
  rw [cross3_smul_left, sub_eq_add_neg, cross3_add_right, cross3_smul_right, cross3_neg_right,
    cross3_smul_right, cross3_self, smul_zero, neg_zero, add_zero, smul_smul,
    inv_mul_cancel₀ (kurthScale_pos ε t).ne', one_smul]
private lemma angMomSq_kurthShear (ε t : ℝ) (x v : Vec3) :
    angMomSq (kurthShear ε t x v).1 (kurthShear ε t x v).2 = angMomSq x v := by
  rw [angMomSq_eq_norm_cross3_sq, angMomSq_eq_norm_cross3_sq, cross3_kurthShear]
private lemma deriv_kurthScale_periodic (ε t : ℝ) :
    deriv (kurthScale ε) (t + kurthPeriod ε) = deriv (kurthScale ε) t := by
  have hcomp : deriv (fun s ↦ kurthScale ε (s + kurthPeriod ε)) t =
      deriv (kurthScale ε) (t + kurthPeriod ε) := by
    simpa using deriv_comp_add_const (kurthScale ε) (kurthPeriod ε) t
  rw [← hcomp, show (fun s ↦ kurthScale ε (s + kurthPeriod ε)) = kurthScale ε from
    funext (periodic_kurthScale ε)]
private lemma kurthShear_add_kurthPeriod (ε t : ℝ) (x v : Vec3) :
    kurthShear ε (t + kurthPeriod ε) x v = kurthShear ε t x v := by
  rw [kurthShear_def, kurthShear_def, periodic_kurthScale ε t, deriv_kurthScale_periodic ε t]
/-- Time-periodic Kurth family $f_\varepsilon(t, x, v) = Q_{\mathrm{K}}(\Lambda_\varepsilon(t)(x,
v))$. -/
def kurthFamily (ε t : ℝ) (x v : Vec3) : ℝ :=
  kurthDist (kurthShear ε t x v).1 (kurthShear ε t x v).2
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthFamily`. -/
theorem kurthFamily_def (ε t : ℝ) (x v : Vec3) :
    kurthFamily ε t x v = kurthDist (kurthShear ε t x v).1 (kurthShear ε t x v).2 := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthFamily` reduces to
`Papers.«arxiv-2107.01541».kurthDist`. -/
@[simp, grind =] theorem kurthFamily_zero_eps (t : ℝ) (x v : Vec3) :
    kurthFamily 0 t x v = kurthDist x v := by simp [kurthFamily_def]
/-- Spherical symmetry of `Papers.«arxiv-2107.01541».kurthFamily ε t` under $\mathrm{SO}(3)$.
-/
theorem isSphericallySymmetricPhase_kurthFamily (ε t : ℝ) :
    IsSphericallySymmetricPhase (kurthFamily ε t) := fun A x v ↦ by
  rw [kurthFamily_def, kurthFamily_def, kurthShear_def, kurthShear_def,
    ← map_smul, ← map_smul, ← map_smul, ← map_sub]
  exact isSphericallySymmetricPhase_kurthDist A _ _
/-- Periodicity of `Papers.«arxiv-2107.01541».kurthFamily` with period
`Papers.«arxiv-2107.01541».kurthPeriod ε`. -/
theorem periodic_kurthFamily (ε : ℝ) (x v : Vec3) :
    Function.Periodic (fun t ↦ kurthFamily ε t x v) (kurthPeriod ε) := fun t ↦ by
  dsimp only; rw [kurthFamily_def, kurthFamily_def, kurthShear_add_kurthPeriod]
/-- Spatial density $\rho_\varepsilon(t, x) = \frac{3}{4\pi}\phi_\varepsilon(t)^{-3}
\mathbf{1}_{B_{\phi_\varepsilon(t)}(0)}(x)$ of the Kurth family. -/
def kurthDensity (ε t : ℝ) (x : Vec3) : ℝ :=
  (3 / (4 * π)) * (kurthScale ε t)⁻¹ ^ 3 * (Metric.ball (0 : Vec3) (kurthScale ε t)).indicator 1 x
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthDensity`. -/
theorem kurthDensity_def (ε t : ℝ) (x : Vec3) : kurthDensity ε t x = (3 / (4 * π)) *
    (kurthScale ε t)⁻¹ ^ 3 * (Metric.ball (0 : Vec3) (kurthScale ε t)).indicator 1 x := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthDensity` reduces to the unit-ball
density. -/
@[simp, grind =] theorem kurthDensity_zero_eps (t : ℝ) (x : Vec3) :
    kurthDensity 0 t x = (3 / (4 * π)) * (Metric.ball (0 : Vec3) 1).indicator 1 x := by
  simp [kurthDensity_def]
/-- Gravitational potential $U_\varepsilon(t, x) = \phi_\varepsilon(t)^{-1}
U_{Q_{\mathrm{K}}}(\phi_\varepsilon(t)^{-1} x)$ of the Kurth family. -/
def kurthFamilyPotential (ε t : ℝ) (x : Vec3) : ℝ :=
  (kurthScale ε t)⁻¹ * kurthPotential ((kurthScale ε t)⁻¹ • x)
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthFamilyPotential`. -/
theorem kurthFamilyPotential_def (ε t : ℝ) (x : Vec3) : kurthFamilyPotential ε t x =
    (kurthScale ε t)⁻¹ * kurthPotential ((kurthScale ε t)⁻¹ • x) := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthFamilyPotential` reduces to
`Papers.«arxiv-2107.01541».kurthPotential`. -/
@[simp, grind =] theorem kurthFamilyPotential_zero_eps (t : ℝ) (x : Vec3) :
    kurthFamilyPotential 0 t x = kurthPotential x := by simp [kurthFamilyPotential_def]
private lemma kurthShear_snd_factor (ε t : ℝ) (x v : Vec3) :
    kurthScale ε t • (v - ((kurthScale ε t)⁻¹ * deriv (kurthScale ε) t) • x) =
      kurthScale ε t • v - deriv (kurthScale ε) t • x := by
  rw [smul_sub, smul_smul, mul_inv_cancel_left₀ (kurthScale_pos ε t).ne']
/-- Velocity integrability of `Papers.«arxiv-2107.01541».kurthFamily` at all `(ε, t, x)`. -/
theorem integrable_kurthFamily (ε t : ℝ) (x : Vec3) : Integrable (kurthFamily ε t x) := by
  refine (((integrable_kurthDist ((kurthScale ε t)⁻¹ • x)).comp_smul
    (kurthScale_pos ε t).ne').comp_sub_right
    (((kurthScale ε t)⁻¹ * deriv (kurthScale ε) t) • x)).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [kurthFamily_def, kurthShear_def, kurthShear_snd_factor]
private lemma mem_ball_inv_smul_iff {φ : ℝ} (hφ : 0 < φ) (x : Vec3) :
    φ⁻¹ • x ∈ Metric.ball (0 : Vec3) 1 ↔ x ∈ Metric.ball (0 : Vec3) φ := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hφ.le), inv_mul_lt_iff₀ hφ, mul_one]
/-- Exact spatial density $\int_{\mathbb{R}^3} f_\varepsilon(t, x, v)\,dv = \rho_\varepsilon(t, x)$.
-/
theorem spatialDensity_kurthFamily (ε t : ℝ) (x : Vec3) :
    spatialDensity (kurthFamily ε) t x = kurthDensity ε t x := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  rw [spatialDensity_def, show kurthFamily ε t x = fun v : Vec3 ↦
      kurthDist ((kurthScale ε t)⁻¹ • x)
        (kurthScale ε t • (v - ((kurthScale ε t)⁻¹ * deriv (kurthScale ε) t) • x)) from
      funext fun v ↦ by rw [kurthFamily_def, kurthShear_def, kurthShear_snd_factor],
    integral_sub_right_eq_self (fun w ↦ kurthDist ((kurthScale ε t)⁻¹ • x) (kurthScale ε t • w))
      (((kurthScale ε t)⁻¹ * deriv (kurthScale ε) t) • x),
    Measure.integral_comp_smul_of_nonneg volume _ (kurthScale ε t) (hR := hφ.le),
    finrank_euclideanSpace_fin, spatialDensity_kurthDist, smul_eq_mul, ← inv_pow, kurthDensity_def]
  by_cases hx : x ∈ Metric.ball (0 : Vec3) (kurthScale ε t)
  · simp [Set.indicator_of_mem ((mem_ball_inv_smul_iff hφ x).mpr hx), Set.indicator_of_mem hx]; ring
  · simp [Set.indicator_of_notMem (fun h ↦ hx ((mem_ball_inv_smul_iff hφ x).mp h)),
      Set.indicator_of_notMem hx]

private lemma kurthDensity_scaled_div_norm (ε t : ℝ) (x y : Vec3) :
    spatialDensity (kurthFamily ε) t y / ‖y - x‖ = (kurthScale ε t)⁻¹ ^ 4 *
      (spatialDensity (fun _ ↦ kurthDist) 0 ((kurthScale ε t)⁻¹ • y) /
        ‖(kurthScale ε t)⁻¹ • y - (kurthScale ε t)⁻¹ • x‖) := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  rw [spatialDensity_kurthFamily, spatialDensity_kurthDist_eq, kurthDensity_def]
  have hnorm : ‖(kurthScale ε t)⁻¹ • y - (kurthScale ε t)⁻¹ • x‖ =
      (kurthScale ε t)⁻¹ * ‖y - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]
  by_cases hy : y ∈ Metric.ball (0 : Vec3) (kurthScale ε t)
  · simp [Set.indicator_of_mem hy,
      Set.indicator_of_mem ((mem_ball_inv_smul_iff hφ y).mpr hy), hnorm]
    field_simp [hφ.ne']
  · simp [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (fun h ↦ hy ((mem_ball_inv_smul_iff hφ y).mp h))]
private lemma integrable_kurthDensity_div_norm (ε t : ℝ) (x : Vec3) :
    Integrable (fun y : Vec3 ↦ spatialDensity (kurthFamily ε) t y / ‖y - x‖) :=
  (((integrable_spatialDensity_kurthDist_div_norm ((kurthScale ε t)⁻¹ • x)).comp_smul
    (inv_ne_zero (kurthScale_pos ε t).ne')).const_mul ((kurthScale ε t)⁻¹ ^ 4)).congr
    (ae_of_all _ fun y ↦ (kurthDensity_scaled_div_norm ε t x y).symm)
/-- `Papers.«arxiv-2107.01541».kurthFamilyPotential ε t` equals the Newtonian potential of
`spatialDensity (kurthFamily ε) t` everywhere. -/
theorem kurthFamilyPotential_eq_newtonianPotential (ε t : ℝ) (x : Vec3) :
    kurthFamilyPotential ε t x = newtonianPotential (spatialDensity (kurthFamily ε) t) x := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  rw [kurthFamilyPotential_def, kurthPotential_eq_newtonianPotential ((kurthScale ε t)⁻¹ • x),
    newtonianPotential_def, newtonianPotential_def,
    show (fun y : Vec3 ↦ spatialDensity (kurthFamily ε) t y / ‖y - x‖) = fun y : Vec3 ↦
      (kurthScale ε t)⁻¹ ^ 4 * (spatialDensity (fun _ ↦ kurthDist) 0 ((kurthScale ε t)⁻¹ • y) /
        ‖(kurthScale ε t)⁻¹ • y - (kurthScale ε t)⁻¹ • x‖) from
      funext (kurthDensity_scaled_div_norm ε t x), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun z ↦
      spatialDensity (fun _ ↦ kurthDist) 0 z / ‖z - (kurthScale ε t)⁻¹ • x‖) hφ.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hφ.ne']
/-- Global $C^1$ regularity of `Papers.«arxiv-2107.01541».kurthFamilyPotential ε t`. -/
theorem contDiff_one_kurthFamilyPotential (ε t : ℝ) : ContDiff ℝ 1 (kurthFamilyPotential ε t) := by
  rw [show kurthFamilyPotential ε t = fun x : Vec3 ↦
    (kurthScale ε t)⁻¹ * kurthPotential ((kurthScale ε t)⁻¹ • x) from
      funext (kurthFamilyPotential_def ε t)]
  exact contDiff_const.mul (contDiff_one_kurthPotential.comp
    ((contDiff_id : ContDiff ℝ 1 id).const_smul _))
/-- Smoothness ($C^\infty$) of `Papers.«arxiv-2107.01541».kurthFamilyPotential ε t` off
$\|x\| = \phi_\varepsilon(t)$. -/
theorem contDiffOn_kurthFamilyPotential_ne (ε t : ℝ) :
    ContDiffOn ℝ ⊤ (kurthFamilyPotential ε t) {x : Vec3 | ‖x‖ ≠ kurthScale ε t} := by
  intro x (hx : ‖x‖ ≠ kurthScale ε t); have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  have hne : ‖(kurthScale ε t)⁻¹ • x‖ ≠ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]
    intro heq; apply hx; field_simp [hφ.ne'] at heq; linarith
  exact (contDiffAt_const.mul ((contDiffOn_kurthPotential_ne_one.contDiffAt
    ((isOpen_ne.preimage continuous_norm).mem_nhds hne)).comp x
    (((contDiff_id : ContDiff ℝ ⊤ id).const_smul _).contDiffAt))).contDiffWithinAt
/-- Far-field decay `kurthFamilyPotential ε t x → 0` along `Bornology.cobounded Vec3`. -/
theorem tendsto_kurthFamilyPotential_cobounded (ε t : ℝ) :
    Tendsto (kurthFamilyPotential ε t) (Bornology.cobounded Vec3) (𝓝 0) := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  rw [show kurthFamilyPotential ε t = fun x : Vec3 ↦ (kurthScale ε t)⁻¹ *
      kurthPotential ((kurthScale ε t)⁻¹ • x) from funext (kurthFamilyPotential_def ε t)]
  have hsmul : Tendsto (fun x : Vec3 ↦ (kurthScale ε t)⁻¹ • x) (Bornology.cobounded Vec3)
      (Bornology.cobounded Vec3) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact ((tendsto_norm_cobounded_atTop (E := Vec3)).const_mul_atTop (inv_pos.mpr hφ)).congr
      fun x ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]
  simpa using (tendsto_kurthPotential_cobounded.comp hsmul).const_mul (kurthScale ε t)⁻¹
/-- Poisson equation $\Delta U_\varepsilon(t, x) = 4\pi \rho_\varepsilon(t, x)$ off
$\|x\| = \phi_\varepsilon(t)$. -/
theorem laplacian_kurthFamilyPotential {ε t : ℝ} {x : Vec3} (hx : ‖x‖ ≠ kurthScale ε t) :
    Δ (kurthFamilyPotential ε t) x = 4 * π * spatialDensity (kurthFamily ε) t x := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  have hne : ‖(kurthScale ε t)⁻¹ • x‖ ≠ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]
    intro heq; apply hx; field_simp [hφ.ne'] at heq; linarith
  have hcd : ContDiffAt ℝ 2 (fun y : Vec3 ↦ kurthPotential ((kurthScale ε t)⁻¹ • y)) x :=
    ((contDiffOn_kurthPotential_ne_one.contDiffAt
      ((isOpen_ne.preimage continuous_norm).mem_nhds hne)).of_le le_top).comp x
      (((contDiff_id : ContDiff ℝ 2 id).const_smul _).contDiffAt)
  rw [show kurthFamilyPotential ε t = (kurthScale ε t)⁻¹ •
        (fun y : Vec3 ↦ kurthPotential ((kurthScale ε t)⁻¹ • y)) from
        funext (kurthFamilyPotential_def ε t),
    InnerProductSpace.laplacian_smul (kurthScale ε t)⁻¹ hcd,
    TauCeti.laplacian_comp_smul_right (kurthScale ε t)⁻¹ kurthPotential]
  dsimp only; rw [smul_eq_mul, smul_eq_mul, laplacian_kurthPotential hne,
    spatialDensity_kurthFamily, spatialDensity_kurthDist_eq, kurthDensity_def]
  by_cases hbx : x ∈ Metric.ball (0 : Vec3) (kurthScale ε t)
  · simp [Set.indicator_of_mem ((mem_ball_inv_smul_iff hφ x).mpr hbx), Set.indicator_of_mem hbx]
    field_simp [Real.pi_ne_zero]
  · simp [Set.indicator_of_notMem (fun h ↦ hbx ((mem_ball_inv_smul_iff hφ x).mp h)),
      Set.indicator_of_notMem hbx]
private lemma tendsto_deriv_kurthScale_zero (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ deriv (kurthScale ε) t) (𝓝 0) (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun ε : ℝ ↦ 2 * |ε| / √(3 / 4)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ 2 * |ε| / √(3 / 4) := by fun_prop
    simpa using hc.tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hbd := abs_deriv_kurthScale_le (hε.trans (by norm_num)) t
  have hnum : |ε| * (1 + |ε|) ≤ 2 * |ε| := by nlinarith [abs_nonneg ε]
  have hsq : √(3 / 4) ≤ √(1 - ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [abs_lt.mp hε])
  simpa only [sub_zero, Real.norm_eq_abs] using
    hbd.trans (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (by norm_num)) hsq)
private lemma continuousAt_kurthDist_of_kurthRegularPhase {x v : Vec3}
    (hreg : kurthRegularPhase x v) :
    ContinuousAt (fun p : Vec3 × Vec3 ↦ kurthDist p.1 p.2) (x, v) := by
  rcases hreg with ⟨hq, hc⟩ | hq | hc
  · exact (hasFDerivAt_kurthDist hq hc).continuousAt
  · have hQ : Continuous fun p : Vec3 × Vec3 ↦
        1 - ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 + ‖cross3 p.1 p.2‖ ^ 2 := by
      have hc0 : Continuous fun p : Vec3 × Vec3 ↦ cross3 p.1 p.2 :=
        isBoundedBilinearMap_cross3.continuous
      fun_prop
    have hev : (fun _ : Vec3 × Vec3 ↦ (0 : ℝ)) =ᶠ[𝓝 (x, v)] fun p ↦ kurthDist p.1 p.2 := by
      filter_upwards [(isOpen_lt hQ continuous_const).mem_nhds hq] with p hp
      rw [kurthDist_def, ite_eq_right (fun h ↦ not_lt_of_gt hp h.1)]
    exact continuousAt_const.congr hev
  · have hC : Continuous fun p : Vec3 × Vec3 ↦ ‖cross3 p.1 p.2‖ :=
      continuous_norm.comp isBoundedBilinearMap_cross3.continuous
    have hev : (fun _ : Vec3 × Vec3 ↦ (0 : ℝ)) =ᶠ[𝓝 (x, v)] fun p ↦ kurthDist p.1 p.2 := by
      filter_upwards [(isOpen_lt continuous_const hC).mem_nhds hc] with p hp
      rw [kurthDist_def, ite_eq_right (fun h ↦ not_lt_of_gt hp h.2)]
    exact continuousAt_const.congr hev
/-- Pointwise limit $f_\varepsilon(t, x, v) \to Q_{\mathrm{K}}(x, v)$ as $\varepsilon \to 0$ on
`Papers.«arxiv-2107.01541».kurthRegularPhase`. -/
theorem tendsto_kurthFamily_zero (t : ℝ) {x v : Vec3} (hreg : kurthRegularPhase x v) :
    Tendsto (fun ε : ℝ ↦ kurthFamily ε t x v) (𝓝 0) (𝓝 (kurthDist x v)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (kurthScale ε t)⁻¹ • x) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_kurthScale_one t).inv₀ one_ne_zero).smul_const x
  have h2 : Tendsto (fun ε : ℝ ↦ kurthScale ε t • v - deriv (kurthScale ε) t • x) (𝓝 0) (𝓝 v) := by
    simpa using ((tendsto_kurthScale_one t).smul_const v).sub
      ((tendsto_deriv_kurthScale_zero t).smul_const x)
  exact (continuousAt_kurthDist_of_kurthRegularPhase hreg).tendsto.comp (h1.prodMk_nhds h2)
/-- Pointwise limit $f_\varepsilon(t, x, v) \to Q_{\mathrm{K}}(x, v)$ off the singular
hypersurfaces. -/
theorem tendsto_kurthFamily_zero_of_ne (t : ℝ) {x v : Vec3}
    (hq : 1 - ‖x‖ ^ 2 - ‖v‖ ^ 2 + ‖cross3 x v‖ ^ 2 ≠ 0) (hc : ‖cross3 x v‖ ≠ 1) :
    Tendsto (fun ε : ℝ ↦ kurthFamily ε t x v) (𝓝 0) (𝓝 (kurthDist x v)) :=
  tendsto_kurthFamily_zero t (kurthRegularPhase_of_ne hq hc)
private lemma hasDerivAt_kurthShear (ε t : ℝ) (x v : Vec3) :
    HasDerivAt (fun s ↦ kurthShear ε s x v)
      ((-deriv (kurthScale ε) t / kurthScale ε t ^ 2) • x,
        deriv (kurthScale ε) t • v - deriv (deriv (kurthScale ε)) t • x) t := by
  have hode := isKurthScaleODE_kurthScale ε
  exact (((hode.hasDerivAt t).inv (kurthScale_pos ε t).ne').smul_const x).prodMk
    (((hode.hasDerivAt t).smul_const v).sub
      (((hode.hasDerivAt_deriv t).congr_deriv (hode.deriv_deriv t).symm).smul_const x))
private lemma hasFDerivAt_kurthShear_x (ε t : ℝ) (x v : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ kurthShear ε t y v)
      (((kurthScale ε t)⁻¹ • ContinuousLinearMap.id ℝ Vec3).prod
        (-(deriv (kurthScale ε) t • ContinuousLinearMap.id ℝ Vec3))) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (kurthScale ε t)⁻¹).prodMk
    (((hasFDerivAt_const (𝕜 := ℝ) (kurthScale ε t • v) x).sub
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (deriv (kurthScale ε) t))).congr_fderiv
      (by ext u i; simp))
private lemma hasFDerivAt_kurthShear_v (ε t : ℝ) (x v : Vec3) :
    HasFDerivAt (fun w : Vec3 ↦ kurthShear ε t x w)
      ((0 : Vec3 →L[ℝ] Vec3).prod (kurthScale ε t • ContinuousLinearMap.id ℝ Vec3)) v :=
  (hasFDerivAt_const _ v).prodMk
    (((hasFDerivAt_id (𝕜 := ℝ) v).const_smul (kurthScale ε t)).sub_const _)
private lemma kurthShear_inner_ids {φ φ' : ℝ} (hφ : φ ≠ 0) (C : ℝ) (x v : Vec3) :
    let x' := φ⁻¹ • x; let v' := φ • v - φ' • x
    let gx : Vec3 := C • ((1 - ‖v'‖ ^ 2) • x' + ⟪x', v'⟫_ℝ • v')
    let gv : Vec3 := C • ((1 - ‖x'‖ ^ 2) • v' + ⟪x', v'⟫_ℝ • x')
    ⟪gx, x⟫_ℝ = C * (φ⁻¹ * ‖x‖ ^ 2 - φ * ‖x‖ ^ 2 * ‖v‖ ^ 2 + φ * ⟪x, v⟫_ℝ ^ 2) ∧
    ⟪gx, v⟫_ℝ = C * (φ⁻¹ * ⟪x, v⟫_ℝ + φ' * (⟪x, v⟫_ℝ ^ 2 - ‖x‖ ^ 2 * ‖v‖ ^ 2)) ∧
    ⟪gv, x⟫_ℝ = C * (φ * ⟪x, v⟫_ℝ - φ' * ‖x‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [inner_smul_left, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, norm_smul, norm_sub_sq_real, inner_smul_right,
      real_inner_comm v x, conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hφ]; ring
/-- Vlasov transport residual of `kurthFamily ε` and `kurthFamilyPotential ε` vanishes on the
open interior support. -/
theorem vlasovResidual_kurthFamily_eq_zero {ε t : ℝ} {x v : Vec3}
    (hq : 0 < 1 - ‖(kurthShear ε t x v).1‖ ^ 2 - ‖(kurthShear ε t x v).2‖ ^ 2 +
      ‖cross3 x v‖ ^ 2) (hc : ‖cross3 x v‖ < 1) :
    vlasovResidual (kurthFamily ε) (kurthFamilyPotential ε) t x v = 0 := by
  let x' := (kurthShear ε t x v).1; let v' := (kurthShear ε t x v).2
  let φ := kurthScale ε t; let φ' := deriv (kurthScale ε) t
  let φ'' := deriv (deriv (kurthScale ε)) t; have hφ : 0 < φ := kurthScale_pos ε t
  have hode : φ'' = -(φ⁻¹ ^ 2) + φ⁻¹ ^ 3 := by
    simpa [φ'', φ] using (isKurthScaleODE_kurthScale ε).deriv_deriv t
  have hc' : ‖cross3 x' v'‖ < 1 := by rwa [cross3_kurthShear]
  have hq' : 0 < 1 - ‖x'‖ ^ 2 - ‖v'‖ ^ 2 + ‖cross3 x' v'‖ ^ 2 := by rwa [cross3_kurthShear]
  have hfd := hasFDerivAt_kurthDist hq' hc'
  let C : ℝ := (4 * π ^ 3 / 3) ^ 2 * kurthDist x' v' ^ 3
  let gx : Vec3 := C • ((1 - ‖v'‖ ^ 2) • x' + ⟪x', v'⟫_ℝ • v')
  let gv : Vec3 := C • ((1 - ‖x'‖ ^ 2) • v' + ⟪x', v'⟫_ℝ • x')
  have hdt : deriv (fun s ↦ kurthFamily ε s x v) t =
      -(φ' / φ ^ 2) * ⟪gx, x⟫_ℝ + φ' * ⟪gv, v⟫_ℝ - φ'' * ⟪gv, x⟫_ℝ := by
    rw [((hfd.comp_hasDerivAt t (hasDerivAt_kurthShear ε t x v)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ kurthFamily_def ε s x v)).deriv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_smul_right, inner_sub_right, gx,
      gv, C, x', v', φ, φ', φ'', neg_div, inner_add_left, inner_smul_left, conj_trivial]; ring
  have hdx : ⟪v, gradient (fun y ↦ kurthFamily ε t y v) x⟫_ℝ =
      φ⁻¹ * ⟪gx, v⟫_ℝ - φ' * ⟪gv, v⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left, ((hfd.comp x (hasFDerivAt_kurthShear_x ε t x
      v)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ kurthFamily_def ε t y v)).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_apply, neg_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, gx, gv, C, x', v', φ, φ',
      inner_smul_right, inner_neg_right, inner_add_left, inner_smul_left, conj_trivial]; ring
  have hx'_lt : ‖x'‖ < 1 := (norm_lt_one_of_kurthDist_pos ((kurthDist_pos_iff x' v').mpr
    ⟨hq', hc'⟩)).1
  have hgradU : gradient (kurthFamilyPotential ε t) x = φ⁻¹ ^ 3 • x := by
    have hmem : x ∈ Metric.ball (0 : Vec3) φ := by
      rw [Metric.mem_ball, dist_zero_right, show ‖x‖ = φ * ‖x'‖ by
        dsimp [x', kurthShear]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le),
          ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul]]; nlinarith
    have hev : kurthFamilyPotential ε t =ᶠ[𝓝 x]
        fun y : Vec3 ↦ φ⁻¹ ^ 3 / 2 * ‖y‖ ^ 2 + (-(3 / 2) * φ⁻¹) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy' : ‖φ⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le), inv_mul_le_iff₀ hφ, mul_one]
        exact hy.le
      rw [kurthFamilyPotential_def, kurthPotential_def, kurthPotentialProfile_of_le_one hy',
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]; ring
    exact ((TauCeti.hasGradientAt_mul_norm_sq_add (φ⁻¹ ^ 3) (-(3 / 2) * φ⁻¹)
      x).congr_of_eventuallyEq hev).gradient
  have hdv : ⟪gradient (fun y ↦ kurthFamilyPotential ε t y) x,
      gradient (fun w ↦ kurthFamily ε t x w) v⟫_ℝ = φ⁻¹ ^ 2 * ⟪gv, x⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left, ((hfd.comp v (hasFDerivAt_kurthShear_v ε t x
      v)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ kurthFamily_def ε t x w)).fderiv,
      hgradU]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, zero_apply, map_zero,
      zero_add, smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, gv, C, x', v', φ,
      inner_smul_right, inner_add_left, inner_smul_left, conj_trivial]; field_simp [hφ.ne']
  obtain ⟨hgx_x, hgx_v, hgv_x⟩ := kurthShear_inner_ids hφ.ne' C x v
  rw [vlasovResidual_def, hdt, hdx, hdv, hode, show ⟪gx, x⟫_ℝ = _ from hgx_x,
    show ⟪gx, v⟫_ℝ = _ from hgx_v, show ⟪gv, x⟫_ℝ = _ from hgv_x]; field_simp [hφ.ne']; ring
private lemma continuous_kurthShear (ε : ℝ) :
    Continuous fun q : ℝ × Vec3 × Vec3 ↦ kurthShear ε q.1 q.2.1 q.2.2 := by
  have hφ : Continuous (kurthScale ε) := (contDiff_kurthScale ε).continuous
  have hφ' : Continuous (deriv (kurthScale ε)) := (contDiff_kurthScale ε).continuous_deriv (by simp)
  have hinv : Continuous fun t : ℝ ↦ (kurthScale ε t)⁻¹ := hφ.inv₀ fun t ↦ (kurthScale_pos ε t).ne'
  simp only [kurthShear_def]
  exact (hinv.comp continuous_fst |>.smul (continuous_fst.comp continuous_snd)).prodMk
    ((hφ.comp continuous_fst |>.smul (continuous_snd.comp continuous_snd)).sub
      (hφ'.comp continuous_fst |>.smul (continuous_fst.comp continuous_snd)))
/-- Open regular space-time phase domain on which `kurthFamily ε` solves the Vlasov equation. -/
theorem isOpen_kurthFamilyVlasovDomain (ε : ℝ) : IsOpen {q : ℝ × Vec3 × Vec3 |
    kurthRegularPhase (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2} :=
  isOpen_kurthRegularPhase.preimage (continuous_kurthShear ε)
/-- Open spatial-time domain `{(t, x) | ‖x‖ ≠ kurthScale ε t}` for Poisson's equation. -/
theorem isOpen_kurthFamilyPoisDomain (ε : ℝ) : IsOpen {q : ℝ × Vec3 | ‖q.2‖ ≠ kurthScale ε q.1} :=
  isOpen_ne_fun (continuous_norm.comp continuous_snd)
    ((contDiff_kurthScale ε).continuous.comp continuous_fst)
private lemma vlasov_of_eventually_zero {ε t : ℝ} {x v : Vec3}
    (hUdiff : DifferentiableAt ℝ (kurthFamilyPotential ε t) x)
    (hev : (fun q : ℝ × Vec3 × Vec3 ↦ kurthFamily ε q.1 q.2.1 q.2.2) =ᶠ[𝓝 (t, x, v)]
      fun _ ↦ (0 : ℝ)) :
    DifferentiableAt ℝ (fun s ↦ kurthFamily ε s x v) t ∧
      DifferentiableAt ℝ (fun y ↦ kurthFamily ε t y v) x ∧
      DifferentiableAt ℝ (fun w ↦ kurthFamily ε t x w) v ∧
      DifferentiableAt ℝ (kurthFamilyPotential ε t) x ∧
      vlasovResidual (kurthFamily ε) (kurthFamilyPotential ε) t x v = 0 := by
  have hdt : (fun s ↦ kurthFamily ε s x v) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)).eventually hev
  have hdx : (fun y ↦ kurthFamily ε t y v) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually hev
  have hdv : (fun w ↦ kurthFamily ε t x w) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually hev
  refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hdt,
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hdx,
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hdv, hUdiff, ?_⟩
  rw [vlasovResidual_def, show deriv (fun s ↦ kurthFamily ε s x v) t = 0 by
      rw [hdt.deriv_eq, deriv_const],
    show gradient (fun y ↦ kurthFamily ε t y v) x = 0 by simp [gradient, hdx.fderiv_eq],
    show gradient (fun w ↦ kurthFamily ε t x w) v = 0 by simp [gradient, hdv.fderiv_eq]]; simp
/-- **Time-dependent Kurth family solves the gravitational Vlasov-Poisson system** on its open
regular Vlasov and Poisson domains for every $\varepsilon \in \mathbb{R}$. -/
theorem kurthFamily_isGravitationalVlasovPoissonOn (ε : ℝ) :
    IsGravitationalVlasovPoissonOn (kurthFamily ε) (kurthFamilyPotential ε)
      {q : ℝ × Vec3 × Vec3 |
        kurthRegularPhase (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2}
      {q : ℝ × Vec3 | ‖q.2‖ ≠ kurthScale ε q.1} := by
  rw [isGravitationalVlasovPoissonOn_iff]
  refine ⟨fun t x v hmem ↦ ?_, fun t x hmem ↦ ?_,
    fun t ↦ tendsto_kurthFamilyPotential_cobounded ε t, fun t x ↦ ⟨integrable_kurthFamily ε t x,
      integrable_kurthDensity_div_norm ε t x, kurthFamilyPotential_eq_newtonianPotential ε t x⟩⟩
  · have hUdiff : DifferentiableAt ℝ (kurthFamilyPotential ε t) x :=
      ((contDiff_one_kurthFamilyPotential ε t).differentiable one_ne_zero) x
    rcases hmem with ⟨hq, hc⟩ | hq | hc
    · have hq' : 0 < 1 - ‖(kurthShear ε t x v).1‖ ^ 2 - ‖(kurthShear ε t x v).2‖ ^ 2 +
          ‖cross3 x v‖ ^ 2 := by simpa [cross3_kurthShear] using hq
      have hc' : ‖cross3 x v‖ < 1 := by simpa [cross3_kurthShear] using hc
      have hfd := hasFDerivAt_kurthDist hq hc
      exact ⟨((hfd.comp_hasDerivAt t (hasDerivAt_kurthShear ε t x v)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ kurthFamily_def ε s x v)).differentiableAt,
        ((hfd.comp x (hasFDerivAt_kurthShear_x ε t x v)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ kurthFamily_def ε t y v)).differentiableAt,
        ((hfd.comp v (hasFDerivAt_kurthShear_v ε t x v)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ kurthFamily_def ε t x w)).differentiableAt,
        hUdiff, vlasovResidual_kurthFamily_eq_zero hq' hc'⟩
    · have hopen0 : IsOpen {q : ℝ × Vec3 × Vec3 |
          1 - ‖(kurthShear ε q.1 q.2.1 q.2.2).1‖ ^ 2 - ‖(kurthShear ε q.1 q.2.1 q.2.2).2‖ ^ 2 +
            ‖cross3 (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2‖ ^ 2 < 0} :=
        isOpen_lt (by
          have hc0 : Continuous fun q : ℝ × Vec3 × Vec3 ↦ cross3 (kurthShear ε q.1 q.2.1 q.2.2).1
              (kurthShear ε q.1 q.2.1 q.2.2).2 :=
            isBoundedBilinearMap_cross3.continuous.comp (continuous_kurthShear ε)
          have hs := continuous_kurthShear ε; fun_prop) continuous_const
      refine vlasov_of_eventually_zero hUdiff ?_
      filter_upwards [hopen0.mem_nhds hq] with q hq0
      rw [kurthFamily_def, kurthDist_def, ite_eq_right (fun h ↦ not_lt_of_gt hq0 h.1)]
    · have hopen1 : IsOpen {q : ℝ × Vec3 × Vec3 |
          1 < ‖cross3 (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp
          (isBoundedBilinearMap_cross3.continuous.comp (continuous_kurthShear ε)))
      refine vlasov_of_eventually_zero hUdiff ?_
      filter_upwards [hopen1.mem_nhds hc] with q hq1
      rw [kurthFamily_def, kurthDist_def, ite_eq_right (fun h ↦ not_lt_of_gt hq1 h.2)]
  · exact ⟨((contDiffOn_kurthFamilyPotential_ne ε t).contDiffAt
      ((isOpen_ne.preimage continuous_norm).mem_nhds hmem)).of_le le_top,
      laplacian_kurthFamilyPotential hmem⟩
/-- **Steady-state Kurth solution solves the gravitational Vlasov-Poisson system** on the open
regular locus `kurthRegularPhase` and `‖x‖ ≠ 1`. -/
theorem kurthDist_isGravitationalVlasovPoissonOn :
    IsGravitationalVlasovPoissonOn (fun _ ↦ kurthDist) (fun _ ↦ kurthPotential)
      {q : ℝ × Vec3 × Vec3 | kurthRegularPhase q.2.1 q.2.2} {q : ℝ × Vec3 | ‖q.2‖ ≠ 1} := by
  rw [show (fun _ : ℝ ↦ kurthDist) = kurthFamily 0 from by ext t x v; simp,
    show (fun _ : ℝ ↦ kurthPotential) = kurthFamilyPotential 0 from by ext t x; simp,
    show {q : ℝ × Vec3 × Vec3 | kurthRegularPhase q.2.1 q.2.2} = {q : ℝ × Vec3 × Vec3 |
      kurthRegularPhase (kurthShear 0 q.1 q.2.1 q.2.2).1 (kurthShear 0 q.1 q.2.1 q.2.2).2} from by
      ext q; simp,
    show {q : ℝ × Vec3 | ‖q.2‖ ≠ 1} = {q : ℝ × Vec3 | ‖q.2‖ ≠ kurthScale 0 q.1} from by
      ext q; simp]; exact kurthFamily_isGravitationalVlasovPoissonOn 0
/-- Transformed radial coordinate $R_\varepsilon(t, r, p_r) = r / \phi_\varepsilon(t)$. -/
def kurthR (ε t r _p_r : ℝ) : ℝ := r / kurthScale ε t
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthR`. -/
theorem kurthR_def (ε t r p_r : ℝ) : kurthR ε t r p_r = r / kurthScale ε t := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthR` reduces to `r`. -/
@[simp, grind =] theorem kurthR_zero_eps (t r p_r : ℝ) : kurthR 0 t r p_r = r := by
  simp [kurthR_def]
/-- Transformed radial momentum
$P_\varepsilon(t, r, p_r) = \phi_\varepsilon(t) p_r - \dot{\phi}_\varepsilon(t) r$. -/
def kurthP (ε t r p_r : ℝ) : ℝ := kurthScale ε t * p_r - deriv (kurthScale ε) t * r
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthP`. -/
theorem kurthP_def (ε t r p_r : ℝ) :
    kurthP ε t r p_r = kurthScale ε t * p_r - deriv (kurthScale ε) t * r := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthP` reduces to `p_r`. -/
@[simp, grind =] theorem kurthP_zero_eps (t r p_r : ℝ) : kurthP 0 t r p_r = p_r := by
  simp [kurthP_def, deriv_kurthScale_zero_eps]
/-- Invariant angular-momentum coordinate $B_\varepsilon(t, r, p_r, \beta) = \beta$. -/
def kurthB (_ε _t _r _p_r β : ℝ) : ℝ := β
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthB`. -/
theorem kurthB_def (ε t r p_r β : ℝ) : kurthB ε t r p_r β = β := rfl
/-- Evaluation of `Papers.«arxiv-2107.01541».kurthB`. -/
@[simp, grind =] theorem kurthB_apply (ε t r p_r β : ℝ) : kurthB ε t r p_r β = β := rfl
private lemma radialMomentum_kurthShear (ε t : ℝ) {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    TauCeti.radialMomentum ((kurthShear ε t x v).1, (kurthShear ε t x v).2) =
      kurthP ε t ‖x‖ (TauCeti.radialMomentum (x, v)) := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  dsimp [kurthShear, kurthP]
  rw [TauCeti.radialMomentum_apply, TauCeti.radialMomentum_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hφ.le), inner_smul_left, inner_sub_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
  field_simp [hφ.ne', hnx]
private lemma norm_kurthShear_fst (ε t : ℝ) (x v : Vec3) :
    ‖(kurthShear ε t x v).1‖ = kurthR ε t ‖x‖ (TauCeti.radialMomentum (x, v)) := by
  dsimp [kurthShear, kurthR]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (kurthScale_pos ε t).le), div_eq_inv_mul]
/-- Spherical-coordinate representation of `Papers.«arxiv-2107.01541».kurthFamily` via
`(kurthR, kurthP, kurthB)` for $x \neq 0$. -/
theorem kurthFamily_eq_sphericalVars (ε t : ℝ) {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    kurthFamily ε t x v =
      if 0 < kurthQuad (kurthR ε t ‖x‖ (TauCeti.radialMomentum (x, v)))
          (kurthP ε t ‖x‖ (TauCeti.radialMomentum (x, v)))
          (kurthB ε t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) ∧ angMomSq x v < 1 then
        (3 / (4 * π ^ 3)) * (kurthQuad (kurthR ε t ‖x‖ (TauCeti.radialMomentum (x, v)))
          (kurthP ε t ‖x‖ (TauCeti.radialMomentum (x, v)))
          (kurthB ε t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v))) ^
            (-(1 / 2 : ℝ)) else 0 := by
  have hx' : (kurthShear ε t x v).1 ≠ 0 := smul_ne_zero (inv_ne_zero (kurthScale_pos ε t).ne') hx
  rw [kurthFamily_def, kurthDist_def, ← kurthQuad_eq_phase hx', norm_kurthShear_fst,
    radialMomentum_kurthShear ε t hx v, angMomSq_kurthShear, cross3_kurthShear, kurthB_apply]
  simp only [norm_cross3_lt_one_iff]
/-- Reduced-energy spherical representation
$f_\varepsilon = \tilde{Q}_{\mathrm{K}}(e_{Q_{\mathrm{K}}}(R_\varepsilon, P_\varepsilon,
B_\varepsilon), B_\varepsilon)$ for $x \neq 0$. -/
theorem kurthFamily_eq_kurthReducedDist_sphericalVars (ε t : ℝ) {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    kurthFamily ε t x v = kurthReducedDist
      (kurthP ε t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 2 / 2 +
        kurthEffPotential (kurthR ε t ‖x‖ (TauCeti.radialMomentum (x, v)))
          (kurthB ε t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)))
      (kurthB ε t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) := by
  have hx' : (kurthShear ε t x v).1 ≠ 0 := smul_ne_zero (inv_ne_zero (kurthScale_pos ε t).ne') hx
  rw [kurthFamily_def, kurthDist_eq_kurthReducedDist, particleEnergy_def, kurthPotential_def,
    norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div hx' _, radialMomentum_kurthShear ε t hx v,
    angMomSq_kurthShear, norm_kurthShear_fst, kurthEffPotential_def, kurthB_apply]; congr 1; ring
/-- Time-dependent Hamiltonian $H_{\varepsilon, \mathrm{K}}(t, r, p_r)$ governing the evolution
of $(R_\varepsilon, P_\varepsilon)$. -/
def kurthHam (ε t r p_r : ℝ) : ℝ := -(deriv (kurthScale ε) t / kurthScale ε t) * r * p_r -
  (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) * r ^ 2 / 2
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».kurthHam`. -/
theorem kurthHam_def (ε t r p_r : ℝ) : kurthHam ε t r p_r =
    -(deriv (kurthScale ε) t / kurthScale ε t) * r * p_r - (deriv (kurthScale ε) t ^ 2 -
      kurthScale ε t * deriv (deriv (kurthScale ε)) t) * r ^ 2 / 2 := rfl
/-- At $\varepsilon = 0$, `Papers.«arxiv-2107.01541».kurthHam` vanishes identically. -/
@[simp, grind =] theorem kurthHam_zero_eps (t r p_r : ℝ) : kurthHam 0 t r p_r = 0 := by
  have hd2 : deriv (deriv (kurthScale 0)) t = 0 := by
    rw [show deriv (kurthScale 0) = fun _ : ℝ ↦ (0 : ℝ) from funext deriv_kurthScale_zero_eps,
      deriv_const]
  simp [kurthHam_def, deriv_kurthScale_zero_eps, hd2]
/-- Canonical Hamiltonian system solved by `(kurthR, kurthP)` under `kurthHam`. -/
theorem kurthR_kurthP_solve_ham (ε t r p_r : ℝ) :
    HasDerivAt (fun s ↦ kurthR ε s r p_r)
      (deriv (fun p ↦ kurthHam ε t (kurthR ε t r p_r) p) (kurthP ε t r p_r)) t ∧
    HasDerivAt (fun s ↦ kurthP ε s r p_r)
      (-deriv (fun r' ↦ kurthHam ε t r' (kurthP ε t r p_r)) (kurthR ε t r p_r)) t := by
  have hφ : 0 < kurthScale ε t := kurthScale_pos ε t; have hode := isKurthScaleODE_kurthScale ε
  constructor
  · have hR := ((((hode.hasDerivAt t).inv hφ.ne').const_mul r).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change r / kurthScale ε s = r * (kurthScale ε s)⁻¹; rw [div_eq_mul_inv])).congr_deriv
      (show -(r * deriv (kurthScale ε) t / kurthScale ε t ^ 2) =
        r * (-deriv (kurthScale ε) t / kurthScale ε t ^ 2) from by ring).symm
    have hHp : HasDerivAt (fun p ↦ kurthHam ε t (kurthR ε t r p_r) p)
        (-(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r) (kurthP ε t r p_r) := by
      rw [show (fun p ↦ kurthHam ε t (kurthR ε t r p_r) p) = fun p ↦ -(deriv (kurthScale ε) t /
          kurthScale ε t) * kurthR ε t r p_r * p - (deriv (kurthScale ε) t ^ 2 -
          kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r ^ 2 / 2 from
        funext fun p ↦ kurthHam_def ε t _ p]
      exact ((hasDerivAt_id (kurthP ε t r p_r)).const_mul _).sub_const _ |>.congr_deriv (by ring)
    rw [hHp.deriv]; refine hR.congr_deriv ?_; rw [kurthR_def]; field_simp [hφ.ne']
  · have hP := (((hode.hasDerivAt t).mul_const p_r).sub
      (((hode.hasDerivAt_deriv t).congr_deriv (hode.deriv_deriv t).symm).mul_const r))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (kurthP_def ε s r p_r).symm)
    let c1 : ℝ := -(deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r
    let c2 : ℝ := (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) / 2
    have hHr : HasDerivAt (fun r' ↦ kurthHam ε t r' (kurthP ε t r p_r))
        (c1 - c2 * (2 * kurthR ε t r p_r)) (kurthR ε t r p_r) := by
      rw [show (fun r' ↦ kurthHam ε t r' (kurthP ε t r p_r)) = fun r' ↦ c1 * r' - c2 * r' ^ 2 from
        funext fun r' ↦ by rw [kurthHam_def]; dsimp [c1, c2]; ring]
      exact (((hasDerivAt_id (kurthR ε t r p_r)).const_mul c1).sub
        ((hasDerivAt_pow 2 (kurthR ε t r p_r)).const_mul c2)).congr_deriv (by ring)
    rw [hHr.deriv]; refine hP.congr_deriv ?_; dsimp [c1, c2]; rw [kurthR_def, kurthP_def]
    field_simp [hφ.ne']; ring
/-- The map `(r, p_r) ↦ (kurthR ε t r p_r, kurthP ε t r p_r)` has Jacobian determinant $1$. -/
theorem det_fderiv_kurthR_kurthP (ε t : ℝ) (z : ℝ × ℝ) : LinearMap.det (fderiv ℝ
    (fun w : ℝ × ℝ ↦ (kurthR ε t w.1 w.2, kurthP ε t w.1 w.2)) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((kurthScale ε t)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (kurthScale ε t • ContinuousLinearMap.snd ℝ ℝ ℝ -
      deriv (kurthScale ε) t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hfd : HasFDerivAt (fun w : ℝ × ℝ ↦ (kurthR ε t w.1 w.2, kurthP ε t w.1 w.2)) L z := by
    rw [show (fun w : ℝ × ℝ ↦ (kurthR ε t w.1 w.2, kurthP ε t w.1 w.2)) = L from funext fun w ↦
      Prod.ext (by simp [L, kurthR_def, div_eq_inv_mul]) (by simp [L, kurthP_def])]
    exact L.hasFDerivAt
  rw [hfd.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [L, LinearMap.toMatrix_apply, inv_mul_cancel₀ (kurthScale_pos ε t).ne']
/-- At $t = 0$, the Jacobian determinant of `(r, p_r) ↦ (kurthR ε 0 r p_r, kurthP ε 0 r p_r)`
equals $1$. -/
theorem det_fderiv_kurthR_kurthP_zero (ε : ℝ) (z : ℝ × ℝ) : LinearMap.det (fderiv ℝ
    (fun w : ℝ × ℝ ↦ (kurthR ε 0 w.1 w.2, kurthP ε 0 w.1 w.2)) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 :=
  det_fderiv_kurthR_kurthP ε 0 z
end KurthTimePeriodicFamily
end Papers.arxiv_2107_01541
