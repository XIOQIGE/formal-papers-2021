module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian B. M. Bosma, Francois P. Hamon,
   Brad T. Mallison, Hamdi A. Tchelepi, "Smooth Implicit Hybrid Upwinding for Compositional
   Multiphase Flow in Porous Media", arXiv:2106.03317 (v1), https://arxiv.org/abs/2106.03317,
   DOI: https://doi.org/10.1016/j.cma.2021.114288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2106_03317.FluxFormulations
public import Papers.arxiv_2106_03317.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Weighted Averaging and Flow Monotonicity

Formalization of the smooth phase-based Weighted Averaging (WA) flow discretization, reference
gravity and capillary potential normalization, bend-to-kink nonlinearity scaling factor
$\gamma_\ell$, and the Appendix A monotonicity proof for total velocity and total mass flux from
Section 4.1.2 and Appendix A of Bosma, Hamon, Mallison, and Tchelepi, *Smooth Implicit Hybrid
Upwinding for Compositional Multiphase Flow in Porous Media* (`arXiv:2106.03317v1`).

## Main declarations (`Papers.arxiv_2106_03317`)

* **Weighted-average mobility**: `waMobility`, `waMobility_half`, `waMobility_sub_right`,
  `waMobility_one_sub`, `waMobility_flux_skew`, `min_le_waMobility`, `waMobility_le_max`,
  `waMobility_nonneg`, `waMobility_pos_of_add_pos`.
* **Arctan weight and reference scales**: `refGravityDiff`, `refCapillaryDiff`, `waGammaScale`,
  `waWeightAux`, `waWeight`, `waWeightAux_neg_right`, `waWeight_neg`, `waWeightAux_mem_Ioo`,
  `waWeight_mem_Ioo`, `contDiff_waWeightAux`, `contDiff_waWeight`,
  `tendsto_waMobility_atTop_ppuMobility`, `waWeight_weak_upwind_iff`, `waWeight_strict_upwind_iff`,
  `not_waWeight_lt_half_at_zero_gamma`.
* **Bend-to-kink nonlinearity ratio**: `mobilityBendAA`, `mobilityKinkPPU`, `waScalingGamma`,
  `mobilityBendAA_phaseMobility`, `mobilityKinkPPU_phaseMobility`, `mobilityBendAA_massMobility`,
  `mobilityKinkPPU_massMobility`, `sec5_mobilityBendAA_phaseMobility_ne_printed`,
  `waScalingGamma_eq_ratio_phaseMobility`, `waScalingGamma_eq_ratio_massMobility`,
  `waScalingGamma_brooksCoreyRelPerm`, `waScalingGamma_nonneg`.
* **Appendix A monotonicity and WA total fluxes**: `waEffectiveWeightAux`, `waEffectiveWeight`,
  `hasDerivAt_waWeightAux`, `hasDerivAt_waPhaseVelocity`, `hasDerivAt_waEffectiveWeightAux`,
  `hasDerivAt_waEffectiveWeight_factored`, `hasDerivAt_waEffectiveWeight`,
  `strictMono_waEffectiveWeightAux`, `monotone_waEffectiveWeight`, `monotone_waEffectiveWeight_iff`,
  `tendsto_waEffectiveWeightAux_atBot`, `tendsto_waEffectiveWeightAux_atTop`,
  `tendsto_waEffectiveWeight_atBot`, `tendsto_waEffectiveWeight_atTop`,
  `waEffectiveWeightAux_mem_Ioo`, `waEffectiveWeight_mem_Ioo`, `waTotalVelocity`, `waTotalMassFlux`,
  `waTotalVelocity_skew`, `waTotalMassFlux_skew`, `deriv_waTotalVelocity_single_nonneg`,
  `monotone_waTotalVelocity_single`, `deriv_waTotalVelocity_coupled_nonneg`,
  `monotone_waTotalVelocity_coupled`, `deriv_waTotalVelocity_coupled_pos`,
  `strictMono_waTotalVelocity_coupled`, `hasDerivAt_waTotalMassFlux_single`,
  `deriv_waTotalMassFlux_single_nonneg`, `monotone_waTotalMassFlux_single`,
  `hasDerivAt_waTotalMassFlux_coupled`, `deriv_waTotalMassFlux_coupled_nonneg`,
  `monotone_waTotalMassFlux_coupled`, `deriv_waTotalMassFlux_coupled_pos`,
  `strictMono_waTotalMassFlux_coupled`, `abs_refCapillaryDiff_sec5CapillaryTableLaw_pos`,
  `twoPhase_wa_monotonicity_witness`.

## Source correspondence

* `4FluidPropertyTreatment.tex` (``, lines 57–103):
  weighted-average mobility (`\eqref{eq:weightedAverageMobility}`), arctan weighting coefficient
  (`\eqref{eq:beta}`), reference gravity and capillary potential differences (`g_{ij,ref}`,
  `c_{\ell,ref}`), arithmetic-averaging (`\gamma_\ell = 0`) and PPU (`\gamma_\ell \to \infty`)
  limits, bend-to-kink nonlinearity ratio `\gamma_\ell = \alpha (\mathrm{bend}^{AA}_\ell /
  \mathrm{kink}^{PPU}_\ell)`, and upwind-dominance criteria.
* `9ProofMonotonicity.tex` (``, lines 1–63):
  pressure-difference monotonicity constraint (`\eqref{eq:monotonicityConstraint}`), effective
  weight bound (`\eqref{eq:toprove}`), rescaled weight (`\eqref{eq:beta2}`), weight derivative
  (`\eqref{eq:betaderivative}`), auxiliary function $P(\Delta p_\ell)$ (`\eqref{eq:termP}`),
  asymptotic limits at $\pm \infty$, derivative factorization, and total-velocity monotonicity.

## Formalization Notes

* In `4FluidPropertyTreatment.tex` (lines 82 and 87), the formulas
  for $\mathrm{bend}^{AA}_\ell$ and $\mathrm{kink}^{PPU}_\ell$ write phase mobility
  $\lambda_\ell = k_{r,\ell} / \mu_\ell$ on the left-hand side while displaying the mass-mobility
  prefactor $\rho_\ell / \mu_\ell$ (corresponding to $\Lambda_\ell = \rho_\ell k_{r,\ell} /
  \mu_\ell$) on the right-hand side. For phase mobility $\lambda_\ell$, the exact prefactor is
  $1 / \mu_\ell$ (`mobilityBendAA_phaseMobility`, `mobilityKinkPPU_phaseMobility`, and
  `sec5_mobilityBendAA_phaseMobility_ne_printed`), whereas $\rho_\ell / \mu_\ell$ holds verbatim for
  mass mobility $\Lambda_\ell$ (`mobilityBendAA_massMobility` and `mobilityKinkPPU_massMobility`).
  In both formulations, the constant prefactor cancels in the scaling ratio $\gamma_\ell = \alpha
  (\mathrm{bend}^{AA}_\ell / \mathrm{kink}^{PPU}_\ell) = (\alpha / k_{r0,\ell})
  \max_{S_\ell} |k_{r,\ell}''|$ (line 91, `waScalingGamma_eq_ratio_phaseMobility` and
  `waScalingGamma_eq_ratio_massMobility`).
* In `4FluidPropertyTreatment.tex` (lines 98–102), the
  upwind-dominance display prints the strict inequality $\beta_{\ell,ij} < 0.5$ when
  $\Delta \Phi_{\ell,ij} < 0$ and states that this condition is equivalent to $\gamma_\ell \ge 0$.
  At the arithmetic-averaging boundary $\gamma_\ell = 0$ ($\alpha = 0$), $\beta_{\ell,ij} = 0.5$
  for all $\Delta \Phi_{\ell,ij}$ (`not_waWeight_lt_half_at_zero_gamma`). Strict downwind
  inequality $\beta_{\ell,ij} < 0.5$ for $\Delta \Phi_{\ell,ij} < 0$ is equivalent to
  $\gamma_\ell > 0$ (`waWeight_strict_upwind_iff`), whereas weak upwind dominance
  $\beta_{\ell,ij} \le 0.5$ for $\Delta \Phi_{\ell,ij} \le 0$ is equivalent to $\gamma_\ell \ge 0$
  (`waWeight_weak_upwind_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_03317

open Filter Set Topology

/-! ### 1. Weighted-average interface mobility -/

section WeightedMobility

/-- Weighted-average interface mobility $\beta \lambda_i + (1 - \beta) \lambda_j$, applicable to
both phase mobilities $\lambda_\ell$ and mass mobilities $\Lambda_\ell$. -/
def waMobility (β lamI lamJ : ℝ) : ℝ := β * lamI + (1 - β) * lamJ

theorem waMobility_def (β lamI lamJ : ℝ) :
    waMobility β lamI lamJ = β * lamI + (1 - β) * lamJ := rfl
@[simp, grind =] theorem waMobility_zero (lamI lamJ : ℝ) : waMobility 0 lamI lamJ = lamJ := by
  simp [waMobility_def]
@[simp, grind =] theorem waMobility_one (lamI lamJ : ℝ) : waMobility 1 lamI lamJ = lamI := by
  simp [waMobility_def]
@[simp, grind =] theorem waMobility_inv_two (lamI lamJ : ℝ) :
    waMobility 2⁻¹ lamI lamJ = (lamI + lamJ) / 2 := by rw [waMobility_def]; ring
@[simp, grind =] theorem waMobility_same (β lam : ℝ) : waMobility β lam lam = lam := by
  rw [waMobility_def]; ring

/-- At equal weighting $\beta = 1 / 2$, `waMobility` reduces to $(\lambda_i + \lambda_j) / 2$. -/
theorem waMobility_half (lamI lamJ : ℝ) : waMobility (1 / 2) lamI lamJ = (lamI + lamJ) / 2 := by
  rw [waMobility_def]; ring
/-- Affine difference form $\lambda^{WA} = \beta (\lambda_i - \lambda_j) + \lambda_j$. -/
theorem waMobility_sub_right (β lamI lamJ : ℝ) :
    waMobility β lamI lamJ = β * (lamI - lamJ) + lamJ := by rw [waMobility_def]; ring
/-- Cell-reversal symmetry $\mathrm{waMobility}(1 - \beta, \lambda_j, \lambda_i) =
\mathrm{waMobility}(\beta, \lambda_i, \lambda_j)$. -/
theorem waMobility_one_sub (β lamI lamJ : ℝ) :
    waMobility (1 - β) lamJ lamI = waMobility β lamI lamJ := by
  rw [waMobility_def, waMobility_def]; ring
/-- Skew-symmetry of the weighted-average Darcy flux under interface reversal. -/
theorem waMobility_flux_skew (T β ΔΦ lamI lamJ : ℝ) :
    T * waMobility (1 - β) lamJ lamI * (-ΔΦ) = -(T * waMobility β lamI lamJ * ΔΦ) := by
  rw [waMobility_one_sub]; ring

/-- Lower convex-hull bound $\min(\lambda_i, \lambda_j) \le \mathrm{waMobility}(\beta, \lambda_i,
\lambda_j)$ for $\beta \in [0, 1]$. -/
theorem min_le_waMobility {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (lamI lamJ : ℝ) :
    min lamI lamJ ≤ waMobility β lamI lamJ := by
  rw [waMobility_def]
  linarith [mul_le_mul_of_nonneg_left (min_le_left lamI lamJ) hβ0,
    mul_le_mul_of_nonneg_left (min_le_right lamI lamJ) (sub_nonneg.mpr hβ1)]
/-- Upper convex-hull bound $\mathrm{waMobility}(\beta, \lambda_i, \lambda_j) \le
\max(\lambda_i, \lambda_j)$ for $\beta \in [0, 1]$. -/
theorem waMobility_le_max {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (lamI lamJ : ℝ) :
    waMobility β lamI lamJ ≤ max lamI lamJ := by
  rw [waMobility_def]
  linarith [mul_le_mul_of_nonneg_left (le_max_left lamI lamJ) hβ0,
    mul_le_mul_of_nonneg_left (le_max_right lamI lamJ) (sub_nonneg.mpr hβ1)]
/-- Nonnegativity of `waMobility` when $\beta \in [0, 1]$ and both mobilities are nonnegative. -/
theorem waMobility_nonneg {β lamI lamJ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hI : 0 ≤ lamI) (hJ : 0 ≤ lamJ) : 0 ≤ waMobility β lamI lamJ :=
  (le_min hI hJ).trans (min_le_waMobility hβ0 hβ1 lamI lamJ)
/-- Strict positivity of `waMobility` for $\beta \in (0, 1)$ when both cell mobilities are
nonnegative and $\lambda_i + \lambda_j > 0$. -/
theorem waMobility_pos_of_add_pos {β lamI lamJ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hI : 0 ≤ lamI) (hJ : 0 ≤ lamJ) (hSum : 0 < lamI + lamJ) : 0 < waMobility β lamI lamJ := by
  rw [waMobility_def]
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · nlinarith [sub_pos.mpr hβ1]
  · nlinarith [mul_pos hβ0 hI_pos, mul_nonneg (sub_pos.mpr hβ1).le hJ]

end WeightedMobility

/-! ### 2. Arctan weighting coefficient and reference normalization -/

section ArctanWeight

/-- Reference interface gravity potential difference $g_{ij,\mathrm{ref}} =
\rho_{\mathrm{surf,max}} g \Delta z_{ij}$ computed with maximum surface phase density. -/
def refGravityDiff (ρSurfMax g Δz : ℝ) : ℝ := ρSurfMax * g * Δz

theorem refGravityDiff_def (ρSurfMax g Δz : ℝ) :
    refGravityDiff ρSurfMax g Δz = ρSurfMax * g * Δz := rfl
@[simp, grind =] theorem refGravityDiff_zero_dz (ρSurfMax g : ℝ) :
    refGravityDiff ρSurfMax g 0 = 0 := by simp [refGravityDiff_def]
/-- Antisymmetry of `refGravityDiff` under interface reversal $\Delta z \mapsto -\Delta z$. -/
theorem refGravityDiff_neg_dz (ρSurfMax g Δz : ℝ) :
    refGravityDiff ρSurfMax g (-Δz) = -refGravityDiff ρSurfMax g Δz := by
  rw [refGravityDiff_def, refGravityDiff_def]; ring
@[simp, grind =] theorem abs_refGravityDiff_neg_dz (ρSurfMax g Δz : ℝ) :
    |refGravityDiff ρSurfMax g (-Δz)| = |refGravityDiff ρSurfMax g Δz| := by
  rw [refGravityDiff_neg_dz, abs_neg]

/-- Reference capillary pressure difference $c_{\ell,\mathrm{ref}} =
p_{\ell,\mathrm{cap}}(4 / 5) - p_{\ell,\mathrm{cap}}(1 / 5)$ between saturations $0.8$ and $0.2$. -/
def refCapillaryDiff (pcap : ℝ → ℝ) : ℝ := pcap (4 / 5) - pcap (1 / 5)

theorem refCapillaryDiff_def (pcap : ℝ → ℝ) :
    refCapillaryDiff pcap = pcap (4 / 5) - pcap (1 / 5) := rfl
@[simp] theorem refCapillaryDiff_const (c : ℝ) : refCapillaryDiff (fun _ ↦ c) = 0 := by
  simp [refCapillaryDiff_def]
/-- Strict positivity of `|refCapillaryDiff pcap|` for a capillary curve strictly decreasing on
$(0, \infty)$. -/
theorem abs_refCapillaryDiff_pos_of_strictAntiOn {pcap : ℝ → ℝ}
    (hAnti : StrictAntiOn pcap (Ioi 0)) : 0 < |refCapillaryDiff pcap| :=
  abs_pos.mpr (sub_ne_zero_of_ne (hAnti (by norm_num : (1 / 5 : ℝ) ∈ Ioi 0)
    (by norm_num : (4 / 5 : ℝ) ∈ Ioi 0) (by norm_num)).ne)

/-- Rescaled WA slope parameter $\Gamma_\ell = \gamma_\ell / (|g_{\mathrm{ref}}| +
|c_{\ell,\mathrm{ref}}|)$. -/
def waGammaScale (γ refGrav refCap : ℝ) : ℝ := γ / (|refGrav| + |refCap|)

theorem waGammaScale_def (γ refGrav refCap : ℝ) :
    waGammaScale γ refGrav refCap = γ / (|refGrav| + |refCap|) := rfl
@[simp, grind =] theorem waGammaScale_zero (refGrav refCap : ℝ) :
    waGammaScale 0 refGrav refCap = 0 := by simp [waGammaScale_def]
@[simp, grind =] theorem waGammaScale_neg_grav (γ refGrav refCap : ℝ) :
    waGammaScale γ (-refGrav) refCap = waGammaScale γ refGrav refCap := by simp [waGammaScale_def]
/-- Nonnegativity of `waGammaScale` whenever $\gamma \ge 0$. -/
theorem waGammaScale_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (refGrav refCap : ℝ) :
    0 ≤ waGammaScale γ refGrav refCap := by
  rw [waGammaScale_def]; exact div_nonneg hγ (add_nonneg (abs_nonneg _) (abs_nonneg _))
/-- Strict positivity of `waGammaScale` when $\gamma > 0$ and $|g_{\mathrm{ref}}| +
|c_{\mathrm{ref}}| > 0$. -/
theorem waGammaScale_pos {γ refGrav refCap : ℝ} (hγ : 0 < γ) (hRef : 0 < |refGrav| + |refCap|) :
    0 < waGammaScale γ refGrav refCap := by rw [waGammaScale_def]; exact div_pos hγ hRef

private lemma waGammaScale_nonneg_iff {γ refGrav refCap : ℝ} (hRef : 0 < |refGrav| + |refCap|) :
    0 ≤ waGammaScale γ refGrav refCap ↔ 0 ≤ γ := by
  rw [waGammaScale_def, div_nonneg_iff]
  exact ⟨fun h ↦ h.elim And.left fun hneg ↦ absurd hneg.2 (not_le_of_gt hRef),
    fun hγ ↦ Or.inl ⟨hγ, hRef.le⟩⟩

private lemma waGammaScale_pos_iff {γ refGrav refCap : ℝ} (hRef : 0 < |refGrav| + |refCap|) :
    0 < waGammaScale γ refGrav refCap ↔ 0 < γ := by
  rw [waGammaScale_def, div_pos_iff]
  exact ⟨fun h ↦ h.elim And.left fun hneg ↦ absurd hneg.2 (not_lt_of_gt hRef),
    fun hγ ↦ Or.inl ⟨hγ, hRef⟩⟩

/-- Rescaled arctan weighting function $\beta(\Gamma, \Delta \Phi) = 1 / 2 + (1 / \pi)
\arctan(\Gamma \Delta \Phi)$. -/
def waWeightAux (Γ ΔΦ : ℝ) : ℝ := 1 / 2 + (1 / Real.pi) * Real.arctan (Γ * ΔΦ)

theorem waWeightAux_def (Γ ΔΦ : ℝ) :
    waWeightAux Γ ΔΦ = 1 / 2 + (1 / Real.pi) * Real.arctan (Γ * ΔΦ) := rfl
@[simp, grind =] theorem waWeightAux_zero_left (ΔΦ : ℝ) : waWeightAux 0 ΔΦ = 1 / 2 := by
  simp [waWeightAux_def]
@[simp, grind =] theorem waWeightAux_zero_right (Γ : ℝ) : waWeightAux Γ 0 = 1 / 2 := by
  simp [waWeightAux_def]

/-- Phase-based arctan weighting coefficient $\beta_{\ell,ij} = 1 / 2 + (1 / \pi)
\arctan(\gamma_\ell \Delta \Phi_{\ell,ij} / (|g_{ij,\mathrm{ref}}| + |c_{\ell,\mathrm{ref}}|))$. -/
def waWeight (γ refGrav refCap ΔΦ : ℝ) : ℝ := waWeightAux (waGammaScale γ refGrav refCap) ΔΦ

theorem waWeight_def (γ refGrav refCap ΔΦ : ℝ) :
    waWeight γ refGrav refCap ΔΦ = waWeightAux (waGammaScale γ refGrav refCap) ΔΦ := rfl
@[simp, grind =] theorem waWeight_zero_gamma (refGrav refCap ΔΦ : ℝ) :
    waWeight 0 refGrav refCap ΔΦ = 1 / 2 := by simp [waWeight_def]
@[simp, grind =] theorem waWeight_zero_diff (γ refGrav refCap : ℝ) :
    waWeight γ refGrav refCap 0 = 1 / 2 := by simp [waWeight_def]
/-- Explicit normalized arctan expression for `waWeight`. -/
theorem waWeight_eq_arctan (γ refGrav refCap ΔΦ : ℝ) :
    waWeight γ refGrav refCap ΔΦ =
      1 / 2 + (1 / Real.pi) * Real.arctan (γ * (ΔΦ / (|refGrav| + |refCap|))) := by
  rw [waWeight_def, waWeightAux_def, waGammaScale_def]; congr 3; ring
/-- At $\gamma = 0$, weighted-average mobility recovers $(\lambda_i + \lambda_j) / 2$. -/
theorem waMobility_waWeight_zero_gamma (refGrav refCap ΔΦ lamI lamJ : ℝ) :
    waMobility (waWeight 0 refGrav refCap ΔΦ) lamI lamJ = (lamI + lamJ) / 2 := by
  rw [waWeight_zero_gamma, waMobility_half]

/-- Antisymmetry of `waWeightAux` under potential reversal $\Delta \Phi \mapsto -\Delta \Phi$. -/
theorem waWeightAux_neg_right (Γ ΔΦ : ℝ) : waWeightAux Γ (-ΔΦ) = 1 - waWeightAux Γ ΔΦ := by
  rw [waWeightAux_def, waWeightAux_def, mul_neg, Real.arctan_neg]; ring
/-- Antisymmetry of `waWeight` under full interface reversal
$(g_{\mathrm{ref}}, \Delta \Phi) \mapsto (-g_{\mathrm{ref}}, -\Delta \Phi)$. -/
theorem waWeight_neg (γ refGrav refCap ΔΦ : ℝ) :
    waWeight γ (-refGrav) refCap (-ΔΦ) = 1 - waWeight γ refGrav refCap ΔΦ := by
  rw [waWeight_def, waWeight_def, waGammaScale_neg_grav, waWeightAux_neg_right]
/-- Cell-swap invariance of weighted-average mobility under interface orientation reversal. -/
theorem waMobility_waWeight_neg (γ refGrav refCap ΔΦ lamI lamJ : ℝ) :
    waMobility (waWeight γ (-refGrav) refCap (-ΔΦ)) lamJ lamI =
      waMobility (waWeight γ refGrav refCap ΔΦ) lamI lamJ := by
  rw [waWeight_neg, waMobility_one_sub]

/-- Strict unit-interval bound `waWeightAux Γ ΔΦ ∈ Set.Ioo 0 1` for all real inputs. -/
theorem waWeightAux_mem_Ioo (Γ ΔΦ : ℝ) : waWeightAux Γ ΔΦ ∈ Ioo 0 1 := by
  rw [waWeightAux_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_inv : 0 < 1 / Real.pi := one_div_pos.mpr hpi
  have hlo := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (Γ * ΔΦ)) hpi_inv
  have hhi := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (Γ * ΔΦ)) hpi_inv
  have hleft : (1 / Real.pi) * -(Real.pi / 2) = -(1 / 2) := by field_simp [hpi.ne']
  have hright : (1 / Real.pi) * (Real.pi / 2) = 1 / 2 := by field_simp [hpi.ne']
  rw [hleft] at hlo; rw [hright] at hhi; exact ⟨by linarith, by linarith⟩
/-- Strict unit-interval bound `waWeight γ refGrav refCap ΔΦ ∈ Set.Ioo 0 1` for all real inputs. -/
theorem waWeight_mem_Ioo (γ refGrav refCap ΔΦ : ℝ) : waWeight γ refGrav refCap ΔΦ ∈ Ioo 0 1 :=
  waWeightAux_mem_Ioo (waGammaScale γ refGrav refCap) ΔΦ

/-- Smoothness (`ContDiff ℝ ⊤`) of `waWeightAux` with respect to potential difference. -/
theorem contDiff_waWeightAux (Γ : ℝ) : ContDiff ℝ ⊤ (fun ΔΦ ↦ waWeightAux Γ ΔΦ) := by
  rw [funext (waWeightAux_def Γ)]
  have hlin : ContDiff ℝ ⊤ (fun ΔΦ : ℝ ↦ Γ * ΔΦ) := contDiff_const.mul contDiff_id
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp hlin))
/-- Smoothness (`ContDiff ℝ ⊤`) of `waWeight` with respect to potential difference. -/
theorem contDiff_waWeight (γ refGrav refCap : ℝ) :
    ContDiff ℝ ⊤ (fun ΔΦ ↦ waWeight γ refGrav refCap ΔΦ) :=
  contDiff_waWeightAux (waGammaScale γ refGrav refCap)

/-- As $\gamma \to +\infty$, `waWeight` converges to $1$ when $\Delta \Phi > 0$ and
$|g_{\mathrm{ref}}| + |c_{\mathrm{ref}}| > 0$. -/
theorem tendsto_waWeight_atTop_one {refGrav refCap ΔΦ : ℝ}
    (hRef : 0 < |refGrav| + |refCap|) (hΔΦ : 0 < ΔΦ) :
    Tendsto (fun γ ↦ waWeight γ refGrav refCap ΔΦ) atTop (𝓝 1) := by
  have harc : Tendsto (fun γ : ℝ ↦ Real.arctan (γ * (ΔΦ / (|refGrav| + |refCap|))))
      atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_mul_const (div_pos hΔΦ hRef))
  have hsum : Tendsto (fun γ : ℝ ↦
      1 / 2 + (1 / Real.pi) * Real.arctan (γ * (ΔΦ / (|refGrav| + |refCap|))))
      atTop (𝓝 (1 / 2 + (1 / Real.pi) * (Real.pi / 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul harc)
  have hlim : (1 / 2 : ℝ) + (1 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring
  rw [hlim] at hsum; exact hsum.congr fun γ ↦ (waWeight_eq_arctan γ refGrav refCap ΔΦ).symm

/-- As $\gamma \to +\infty$, `waWeight` converges to $0$ when $\Delta \Phi < 0$ and
$|g_{\mathrm{ref}}| + |c_{\mathrm{ref}}| > 0$. -/
theorem tendsto_waWeight_atTop_zero {refGrav refCap ΔΦ : ℝ}
    (hRef : 0 < |refGrav| + |refCap|) (hΔΦ : ΔΦ < 0) :
    Tendsto (fun γ ↦ waWeight γ refGrav refCap ΔΦ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun γ ↦ 1 - waWeight γ refGrav refCap (-ΔΦ)) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_waWeight_atTop_one hRef (neg_pos.mpr hΔΦ))
  rw [sub_self] at hlim
  exact hlim.congr fun γ ↦ by rw [waWeight_def, waWeight_def, waWeightAux_neg_right, sub_sub_cancel]

/-- Asymptotic PPU recovery: as $\gamma \to +\infty$, weighted-average interface mobility converges
to `ppuMobility ΔΦ lamI lamJ` whenever $|g_{\mathrm{ref}}| + |c_{\mathrm{ref}}| > 0$ and
$\Delta \Phi \ne 0$. -/
theorem tendsto_waMobility_atTop_ppuMobility {refGrav refCap ΔΦ : ℝ}
    (hRef : 0 < |refGrav| + |refCap|) (hΔΦ : ΔΦ ≠ 0) (lamI lamJ : ℝ) :
    Tendsto (fun γ ↦ waMobility (waWeight γ refGrav refCap ΔΦ) lamI lamJ)
      atTop (𝓝 (ppuMobility ΔΦ lamI lamJ)) := by
  have hcont : Continuous (fun β : ℝ ↦ waMobility β lamI lamJ) := by
    rw [funext fun β ↦ waMobility_def β lamI lamJ]; fun_prop
  rcases lt_or_gt_of_ne hΔΦ with hneg | hpos
  · rw [ppuMobility_of_neg hneg]
    have h := (hcont.tendsto 0).comp (tendsto_waWeight_atTop_zero hRef hneg)
    rwa [waMobility_zero] at h
  · rw [ppuMobility_of_nonneg hpos.le]
    have h := (hcont.tendsto 1).comp (tendsto_waWeight_atTop_one hRef hpos)
    rwa [waMobility_one] at h

/-- Weak upwind-dominance characterization: under positive reference normalization
$|g_{\mathrm{ref}}| + |c_{\mathrm{ref}}| > 0$, $\beta \ge 1 / 2$ for $\Delta \Phi \ge 0$ and
$\beta \le 1 / 2$ for $\Delta \Phi \le 0$ holds for all $\Delta \Phi$ if and only if $\gamma \ge 0$.
-/
theorem waWeight_weak_upwind_iff {γ refGrav refCap : ℝ} (hRef : 0 < |refGrav| + |refCap|) :
    (∀ ΔΦ : ℝ, (0 ≤ ΔΦ → 1 / 2 ≤ waWeight γ refGrav refCap ΔΦ) ∧
      (ΔΦ ≤ 0 → waWeight γ refGrav refCap ΔΦ ≤ 1 / 2)) ↔ 0 ≤ γ := by
  have hpi : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  constructor
  · intro h
    have h1 : 1 / 2 ≤ waWeight γ refGrav refCap 1 := (h 1).1 zero_le_one
    rw [waWeight_def, waWeightAux_def, mul_one] at h1
    have hmul : 0 ≤ (1 / Real.pi) * Real.arctan (waGammaScale γ refGrav refCap) := by linarith
    exact (waGammaScale_nonneg_iff hRef).mp
      (Real.arctan_nonneg.mp (nonneg_of_mul_nonneg_right hmul hpi))
  · intro hγ ΔΦ
    have hΓ : 0 ≤ waGammaScale γ refGrav refCap := waGammaScale_nonneg hγ refGrav refCap
    refine ⟨fun hΔΦ ↦ ?_, fun hΔΦ ↦ ?_⟩ <;> rw [waWeight_def, waWeightAux_def]
    · linarith [mul_nonneg hpi.le (Real.arctan_nonneg.mpr (mul_nonneg hΓ hΔΦ))]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hpi.le
        (Real.arctan_le_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hΓ hΔΦ))]

/-- Strict upwind-dominance characterization: under positive reference normalization
$|g_{\mathrm{ref}}| + |c_{\mathrm{ref}}| > 0$, the condition $\beta \ge 1 / 2$ for
$\Delta \Phi \ge 0$ and $\beta < 1 / 2$ for $\Delta \Phi < 0$ holds for all $\Delta \Phi$ if and
only if $\gamma > 0$. -/
theorem waWeight_strict_upwind_iff {γ refGrav refCap : ℝ} (hRef : 0 < |refGrav| + |refCap|) :
    (∀ ΔΦ : ℝ, (0 ≤ ΔΦ → 1 / 2 ≤ waWeight γ refGrav refCap ΔΦ) ∧
      (ΔΦ < 0 → waWeight γ refGrav refCap ΔΦ < 1 / 2)) ↔ 0 < γ := by
  have hpi : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  constructor
  · intro h
    have hneg1 : waWeight γ refGrav refCap (-1) < 1 / 2 := (h (-1)).2 (by norm_num)
    rw [waWeight_def, waWeightAux_def, mul_neg_one, Real.arctan_neg, mul_neg] at hneg1
    have hmul : 0 < (1 / Real.pi) * Real.arctan (waGammaScale γ refGrav refCap) := by linarith
    exact (waGammaScale_pos_iff hRef).mp
      (Real.arctan_pos.mp ((mul_pos_iff_of_pos_left hpi).mp hmul))
  · intro hγ ΔΦ
    have hΓ : 0 < waGammaScale γ refGrav refCap := waGammaScale_pos hγ hRef
    refine ⟨fun hΔΦ ↦ ?_, fun hΔΦ ↦ ?_⟩ <;> rw [waWeight_def, waWeightAux_def]
    · linarith [mul_nonneg hpi.le (Real.arctan_nonneg.mpr (mul_nonneg hΓ.le hΔΦ))]
    · linarith [mul_neg_of_pos_of_neg hpi (Real.arctan_lt_zero.mpr (mul_neg_of_pos_of_neg hΓ hΔΦ))]

/-- Boundary witness at $\gamma = 0$: although $\gamma = 0 \ge 0$, $|(1 : \mathbb{R})| +
|(0 : \mathbb{R})| > 0$, and $\Delta \Phi = -1 < 0$ all hold, `waWeight 0 1 0 (-1) = 1 / 2`, so
strict downwind inequality $\beta < 1 / 2$ fails. -/
theorem not_waWeight_lt_half_at_zero_gamma :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < |(1 : ℝ)| + |(0 : ℝ)| ∧ (-1 : ℝ) < 0 ∧
      waWeight 0 1 0 (-1) = 1 / 2 ∧ ¬ (waWeight 0 1 0 (-1) < 1 / 2) := by
  refine ⟨le_rfl, by norm_num, by norm_num, waWeight_zero_gamma 1 0 (-1), ?_⟩
  rw [waWeight_zero_gamma]; exact lt_irrefl (1 / 2 : ℝ)

end ArctanWeight

/-! ### 3. Bend-to-kink nonlinearity ratio $\gamma_\ell$ -/

section NonlinearityRatio

/-- Arithmetic-averaging curvature measure $\sup_{S \in [0, 1]} |\lambda_\ell''(S)|$. -/
def mobilityBendAA (lam : ℝ → ℝ) : ℝ := sSup ((fun S ↦ |deriv (deriv lam) S|) '' Icc 0 1)

theorem mobilityBendAA_def (lam : ℝ → ℝ) :
    mobilityBendAA lam = sSup ((fun S ↦ |deriv (deriv lam) S|) '' Icc 0 1) := rfl
@[simp] theorem mobilityBendAA_const (c : ℝ) : mobilityBendAA (fun _ ↦ c) = 0 := by
  have himg : ((fun S ↦ |deriv (deriv (fun _ : ℝ ↦ c)) S|) '' Icc 0 1) = {0} := by
    ext y; simp only [mem_image, deriv_const', abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
  rw [mobilityBendAA_def, himg, csSup_singleton]

/-- PPU switching jump measure $\sup_{(S_1, S_2) \in [0, 1]^2} |\lambda_\ell(S_1) -
\lambda_\ell(S_2)|$. -/
def mobilityKinkPPU (lam : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |lam p.1 - lam p.2|) '' (Icc 0 1 ×ˢ Icc 0 1))

theorem mobilityKinkPPU_def (lam : ℝ → ℝ) :
    mobilityKinkPPU lam =
      sSup ((fun p : ℝ × ℝ ↦ |lam p.1 - lam p.2|) '' (Icc 0 1 ×ˢ Icc 0 1)) := rfl
@[simp] theorem mobilityKinkPPU_const (c : ℝ) : mobilityKinkPPU (fun _ ↦ c) = 0 := by
  have himg : ((fun p : ℝ × ℝ ↦ |c - c|) '' (Icc 0 1 ×ˢ Icc 0 1)) = {0} := by
    ext y; simp only [mem_image, sub_self, abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
      fun hy ↦ ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, hy.symm⟩⟩
  rw [mobilityKinkPPU_def, himg, csSup_singleton]

/-- Relative-permeability WA scaling factor $\gamma_\ell = (\alpha / k_{r0,\ell})
\sup_{S \in [0, 1]} |k_{r,\ell}''(S)|$. -/
def waScalingGamma (α kr0 : ℝ) (kr : ℝ → ℝ) : ℝ := (α / kr0) * mobilityBendAA kr

theorem waScalingGamma_def (α kr0 : ℝ) (kr : ℝ → ℝ) :
    waScalingGamma α kr0 kr = (α / kr0) * mobilityBendAA kr := rfl
@[simp, grind =] theorem waScalingGamma_zero_alpha (kr0 : ℝ) (kr : ℝ → ℝ) :
    waScalingGamma 0 kr0 kr = 0 := by simp [waScalingGamma_def]
@[simp, grind =] theorem waScalingGamma_zero_kr0 (α : ℝ) (kr : ℝ → ℝ) :
    waScalingGamma α 0 kr = 0 := by simp [waScalingGamma_def]

private lemma sSup_image_const_mul_of_pos {α : Type*} {a : ℝ} (ha : 0 < a)
    (s : Set α) (hs : s.Nonempty) (f : α → ℝ) :
    sSup ((fun x ↦ a * f x) '' s) = a * sSup (f '' s) := by
  by_cases hbdd : BddAbove (f '' s)
  · refine IsLUB.csSup_eq ⟨?_, ?_⟩ (hs.image _)
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd (mem_image_of_mem f hx)) ha.le
    · intro B hB; rw [← le_div_iff₀' ha]; refine csSup_le (hs.image f) ?_
      rintro _ ⟨x, hx, rfl⟩; exact (le_div_iff₀' ha).mpr (hB (mem_image_of_mem _ hx))
  · have hnbdd : ¬ BddAbove ((fun x ↦ a * f x) '' s) := by
      rintro ⟨B, hB⟩; refine hbdd ⟨B / a, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact (le_div_iff₀' ha).mpr (hB (mem_image_of_mem _ hx))
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd, mul_zero]

private lemma mobilityBendAA_const_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    mobilityBendAA (fun S ↦ c * f S) = c * mobilityBendAA f := by
  have hderiv : deriv (deriv (fun S ↦ c * f S)) = fun S ↦ c * deriv (deriv f) S := by
    rw [deriv_const_mul_field', deriv_const_mul_field']
  have habs : (fun S ↦ |deriv (deriv (fun S ↦ c * f S)) S|) =
      fun S ↦ c * |deriv (deriv f) S| := by ext S; rw [hderiv, abs_mul, abs_of_pos hc]
  rw [mobilityBendAA_def, mobilityBendAA_def, habs]
  exact sSup_image_const_mul_of_pos hc (Icc 0 1) ⟨0, le_rfl, zero_le_one⟩ _

private lemma mobilityKinkPPU_const_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    mobilityKinkPPU (fun S ↦ c * f S) = c * mobilityKinkPPU f := by
  have habs : (fun p : ℝ × ℝ ↦ |c * f p.1 - c * f p.2|) =
      fun p : ℝ × ℝ ↦ c * |f p.1 - f p.2| := by ext p; rw [← mul_sub, abs_mul, abs_of_pos hc]
  rw [mobilityKinkPPU_def, mobilityKinkPPU_def, habs]
  exact sSup_image_const_mul_of_pos hc (Icc 0 1 ×ˢ Icc 0 1)
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ _

/-- Nonnegativity of `waScalingGamma` for $\alpha \ge 0$ and $k_{r0} \ge 0$. -/
theorem waScalingGamma_nonneg {α kr0 : ℝ} (hα : 0 ≤ α) (hkr0 : 0 ≤ kr0) (kr : ℝ → ℝ) :
    0 ≤ waScalingGamma α kr0 kr := by
  rw [waScalingGamma_def, mobilityBendAA_def]
  refine mul_nonneg (div_nonneg hα hkr0) ?_
  by_cases hbdd : BddAbove ((fun S ↦ |deriv (deriv kr) S|) '' Icc 0 1)
  · exact (abs_nonneg (deriv (deriv kr) 0)).trans
      (le_csSup hbdd (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Exact oscillation `mobilityKinkPPU kr = kr0` for any relative permeability monotone on $[0, 1]$
satisfying $k_r(0) = 0$ and $k_r(1) = k_{r0}$. -/
theorem mobilityKinkPPU_of_monotoneOn {kr : ℝ → ℝ} {kr0 : ℝ}
    (hmono : MonotoneOn kr (Icc 0 1)) (h0 : kr 0 = 0) (h1 : kr 1 = kr0) :
    mobilityKinkPPU kr = kr0 := by
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hkr0 : 0 ≤ kr0 := by have hle := hmono hmem0 hmem1 zero_le_one; rwa [h0, h1] at hle
  have hgreatest :
      IsGreatest ((fun p : ℝ × ℝ ↦ |kr p.1 - kr p.2|) '' (Icc 0 1 ×ˢ Icc 0 1)) kr0 := by
    refine ⟨⟨(1, 0), ⟨hmem1, hmem0⟩, by dsimp only; rw [h1, h0, sub_zero, abs_of_nonneg hkr0]⟩, ?_⟩
    rintro _ ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩; dsimp only
    exact abs_sub_le_iff.mpr
      ⟨by linarith [h0 ▸ hmono hmem0 hs₂ hs₂.1, h1 ▸ hmono hs₁ hmem1 hs₁.2],
       by linarith [h0 ▸ hmono hmem0 hs₁ hs₁.1, h1 ▸ hmono hs₂ hmem1 hs₂.2]⟩
  rw [mobilityKinkPPU_def]; exact hgreatest.csSup_eq

/-- For phase mobility $\lambda(S) = k_r(S) / \mu$ with $\mu > 0$, `mobilityBendAA` scales by
$1 / \mu$. -/
theorem mobilityBendAA_phaseMobility {μ : ℝ} (hμ : 0 < μ) (kr : ℝ → ℝ) :
    mobilityBendAA (fun S ↦ phaseMobility (kr S) μ) = (1 / μ) * mobilityBendAA kr := by
  have hfn : (fun S ↦ phaseMobility (kr S) μ) = fun S ↦ (1 / μ) * kr S := by
    ext S; rw [phaseMobility_def]; ring
  rw [hfn]; exact mobilityBendAA_const_mul (one_div_pos.mpr hμ) kr
/-- For phase mobility $\lambda(S) = k_r(S) / \mu$ with $\mu > 0$ and monotone $k_r$ satisfying
$k_r(0) = 0$ and $k_r(1) = k_{r0}$, `mobilityKinkPPU` equals $(1 / \mu) k_{r0}$. -/
theorem mobilityKinkPPU_phaseMobility {μ kr0 : ℝ} (hμ : 0 < μ) {kr : ℝ → ℝ}
    (hmono : MonotoneOn kr (Icc 0 1)) (h0 : kr 0 = 0) (h1 : kr 1 = kr0) :
    mobilityKinkPPU (fun S ↦ phaseMobility (kr S) μ) = (1 / μ) * kr0 := by
  have hfn : (fun S ↦ phaseMobility (kr S) μ) = fun S ↦ (1 / μ) * kr S := by
    ext S; rw [phaseMobility_def]; ring
  rw [hfn, mobilityKinkPPU_const_mul (one_div_pos.mpr hμ),
    mobilityKinkPPU_of_monotoneOn hmono h0 h1]

/-- For mass mobility $\Lambda(S) = \rho k_r(S) / \mu$ with $\rho > 0$ and $\mu > 0$,
`mobilityBendAA` scales by $\rho / \mu$. -/
theorem mobilityBendAA_massMobility {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (kr : ℝ → ℝ) :
    mobilityBendAA (fun S ↦ massMobility ρ (kr S) μ) = (ρ / μ) * mobilityBendAA kr := by
  have hfn : (fun S ↦ massMobility ρ (kr S) μ) = fun S ↦ (ρ / μ) * kr S := by
    ext S; rw [massMobility_eq_mul_div]; ring
  rw [hfn]; exact mobilityBendAA_const_mul (div_pos hρ hμ) kr
/-- For mass mobility $\Lambda(S) = \rho k_r(S) / \mu$ with $\rho > 0$, $\mu > 0$, and monotone
$k_r$ satisfying $k_r(0) = 0$ and $k_r(1) = k_{r0}$, `mobilityKinkPPU` equals
$(\rho / \mu) k_{r0}$. -/
theorem mobilityKinkPPU_massMobility {ρ μ kr0 : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) {kr : ℝ → ℝ}
    (hmono : MonotoneOn kr (Icc 0 1)) (h0 : kr 0 = 0) (h1 : kr 1 = kr0) :
    mobilityKinkPPU (fun S ↦ massMobility ρ (kr S) μ) = (ρ / μ) * kr0 := by
  have hfn : (fun S ↦ massMobility ρ (kr S) μ) = fun S ↦ (ρ / μ) * kr S := by
    ext S; rw [massMobility_eq_mul_div]; ring
  rw [hfn, mobilityKinkPPU_const_mul (div_pos hρ hμ), mobilityKinkPPU_of_monotoneOn hmono h0 h1]

/-- Quadratic Brooks–Corey benchmark ($\rho = 6$, $\mu = 1$, $k_r(S) = S^2$): for phase mobility
$\lambda(S) = S^2 / 1$, `mobilityBendAA` equals $2$, whereas $(\rho / \mu) \sup_{S \in [0, 1]}
|k_r''(S)| = 12 \ne 2$. -/
theorem sec5_mobilityBendAA_phaseMobility_ne_printed :
    mobilityBendAA (fun S ↦ phaseMobility (brooksCoreyRelPerm 1 2 S) 1) = 2 ∧
      (6 / 1 : ℝ) * mobilityBendAA (brooksCoreyRelPerm 1 2) = 12 ∧
      mobilityBendAA (fun S ↦ phaseMobility (brooksCoreyRelPerm 1 2 S) 1) ≠
        (6 / 1 : ℝ) * mobilityBendAA (brooksCoreyRelPerm 1 2) := by
  have hbend : mobilityBendAA (brooksCoreyRelPerm 1 2) = 2 := by
    rw [mobilityBendAA_def, sSup_abs_deriv_deriv_brooksCoreyRelPerm zero_le_one (by omega : 2 ≤ 2)]
    norm_num
  have hphase : mobilityBendAA (fun S ↦ phaseMobility (brooksCoreyRelPerm 1 2 S) 1) = 2 := by
    rw [mobilityBendAA_phaseMobility zero_lt_one, hbend]; norm_num
  refine ⟨hphase, by rw [hbend]; norm_num, ?_⟩
  rw [hphase, hbend]; norm_num

/-- Viscosity cancellation for phase mobility: for $\mu > 0$, $k_{r0} > 0$, and monotone $k_r$ on
$[0, 1]$ with $k_r(0) = 0$ and $k_r(1) = k_{r0}$, the bend-to-kink scaling ratio equals
`waScalingGamma α kr0 kr`. -/
theorem waScalingGamma_eq_ratio_phaseMobility (α : ℝ) {μ kr0 : ℝ} (hμ : 0 < μ) (hkr0 : 0 < kr0)
    {kr : ℝ → ℝ} (hmono : MonotoneOn kr (Icc 0 1)) (h0 : kr 0 = 0) (h1 : kr 1 = kr0) :
    α * (mobilityBendAA (fun S ↦ phaseMobility (kr S) μ) /
      mobilityKinkPPU (fun S ↦ phaseMobility (kr S) μ)) = waScalingGamma α kr0 kr := by
  rw [mobilityBendAA_phaseMobility hμ, mobilityKinkPPU_phaseMobility hμ hmono h0 h1,
    waScalingGamma_def]
  have hμ0 : μ ≠ 0 := hμ.ne'; have hkr0_ne : kr0 ≠ 0 := hkr0.ne'; field_simp [hμ0, hkr0_ne]
/-- Density-viscosity cancellation for mass mobility: for $\rho > 0$, $\mu > 0$, $k_{r0} > 0$, and
monotone $k_r$ on $[0, 1]$ with $k_r(0) = 0$ and $k_r(1) = k_{r0}$, the bend-to-kink scaling ratio
also equals `waScalingGamma α kr0 kr`. -/
theorem waScalingGamma_eq_ratio_massMobility (α : ℝ) {ρ μ kr0 : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hkr0 : 0 < kr0) {kr : ℝ → ℝ} (hmono : MonotoneOn kr (Icc 0 1)) (h0 : kr 0 = 0)
    (h1 : kr 1 = kr0) :
    α * (mobilityBendAA (fun S ↦ massMobility ρ (kr S) μ) /
      mobilityKinkPPU (fun S ↦ massMobility ρ (kr S) μ)) = waScalingGamma α kr0 kr := by
  rw [mobilityBendAA_massMobility hρ hμ, mobilityKinkPPU_massMobility hρ hμ hmono h0 h1,
    waScalingGamma_def]
  have hρ0 : ρ ≠ 0 := hρ.ne'; have hμ0 : μ ≠ 0 := hμ.ne'; have hkr0_ne : kr0 ≠ 0 := hkr0.ne'
  field_simp [hρ0, hμ0, hkr0_ne]
/-- Closed-form WA scaling factor $\gamma_\ell = \alpha n (n - 1)$ for Brooks–Corey relative
permeability $k_r(S) = k_{r0} S^n$ when $k_{r0} > 0$ and $n \ge 2$. -/
theorem waScalingGamma_brooksCoreyRelPerm (α : ℝ) {kr0 : ℝ} (hkr0 : 0 < kr0) {n : ℕ} (hn : 2 ≤ n) :
    waScalingGamma α kr0 (brooksCoreyRelPerm kr0 n) = α * n * (n - 1) := by
  rw [waScalingGamma_def, mobilityBendAA_def, sSup_abs_deriv_deriv_brooksCoreyRelPerm hkr0.le hn]
  have hne : kr0 ≠ 0 := hkr0.ne'; field_simp [hne]

end NonlinearityRatio

/-! ### 4. Appendix A: Effective weight $P$ and proof of flow monotonicity -/

section MonotonicityProof

/-- Dimensionless auxiliary effective weight
$P_{\mathrm{aux}}(x) = 1 / 2 + (1 / \pi) \arctan(x) + x / (\pi (1 + x^2))$. -/
def waEffectiveWeightAux (x : ℝ) : ℝ :=
  1 / 2 + (1 / Real.pi) * Real.arctan x + x / (Real.pi * (1 + x ^ 2))

theorem waEffectiveWeightAux_def (x : ℝ) :
    waEffectiveWeightAux x =
      1 / 2 + (1 / Real.pi) * Real.arctan x + x / (Real.pi * (1 + x ^ 2)) := rfl
@[simp, grind =] theorem waEffectiveWeightAux_zero : waEffectiveWeightAux 0 = 1 / 2 := by
  simp [waEffectiveWeightAux_def]
/-- Antisymmetry `waEffectiveWeightAux (-x) = 1 - waEffectiveWeightAux x`. -/
theorem waEffectiveWeightAux_neg (x : ℝ) :
    waEffectiveWeightAux (-x) = 1 - waEffectiveWeightAux x := by
  rw [waEffectiveWeightAux_def, waEffectiveWeightAux_def, Real.arctan_neg, neg_sq, neg_div]; ring

/-- Rescaled effective weight $P(\Gamma, \Delta \Phi) =
\mathrm{waEffectiveWeightAux}(\Gamma \Delta \Phi)$ entering the pressure-difference derivative of
weighted-average Darcy velocity. -/
def waEffectiveWeight (Γ ΔΦ : ℝ) : ℝ := waEffectiveWeightAux (Γ * ΔΦ)

theorem waEffectiveWeight_def (Γ ΔΦ : ℝ) :
    waEffectiveWeight Γ ΔΦ = waEffectiveWeightAux (Γ * ΔΦ) := rfl
@[simp, grind =] theorem waEffectiveWeight_zero_left (ΔΦ : ℝ) : waEffectiveWeight 0 ΔΦ = 1 / 2 := by
  simp [waEffectiveWeight_def]
@[simp, grind =] theorem waEffectiveWeight_zero_right (Γ : ℝ) : waEffectiveWeight Γ 0 = 1 / 2 := by
  simp [waEffectiveWeight_def]
/-- Decomposition $P(\Gamma, \Delta \Phi) = \beta(\Gamma, \Delta \Phi) +
\frac{\Gamma}{\pi (1 + (\Gamma \Delta \Phi)^2)} \Delta \Phi$. -/
theorem waEffectiveWeight_eq_add (Γ ΔΦ : ℝ) :
    waEffectiveWeight Γ ΔΦ =
      waWeightAux Γ ΔΦ + (Γ / (Real.pi * (1 + (Γ * ΔΦ) ^ 2))) * ΔΦ := by
  rw [waEffectiveWeight_def, waEffectiveWeightAux_def, waWeightAux_def]; ring
/-- Antisymmetry `waEffectiveWeight Γ (-ΔΦ) = 1 - waEffectiveWeight Γ ΔΦ`. -/
theorem waEffectiveWeight_neg_right (Γ ΔΦ : ℝ) :
    waEffectiveWeight Γ (-ΔΦ) = 1 - waEffectiveWeight Γ ΔΦ := by
  rw [waEffectiveWeight_def, waEffectiveWeight_def, mul_neg, waEffectiveWeightAux_neg]

/-- Derivative of $\beta_\ell(\Delta p_\ell) = \mathrm{waWeightAux}(\Gamma, \Delta p_\ell - c)$
with respect to $\Delta p_\ell$. -/
theorem hasDerivAt_waWeightAux (Γ c Δp : ℝ) :
    HasDerivAt (fun p ↦ waWeightAux Γ (p - c))
      (Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2))) Δp := by
  have hlin : HasDerivAt (fun p : ℝ ↦ Γ * (p - c)) Γ Δp :=
    (((hasDerivAt_id' Δp).sub_const c).const_mul Γ).congr_deriv (mul_one Γ)
  have hadd : HasDerivAt (fun p ↦ waWeightAux Γ (p - c))
      ((1 / Real.pi) * (1 / (1 + (Γ * (Δp - c)) ^ 2) * Γ)) Δp := by
    rw [funext fun p ↦ waWeightAux_def Γ (p - c)]
    exact (hlin.arctan.const_mul (1 / Real.pi)).const_add (1 / 2)
  exact hadd.congr_deriv (by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hden : 1 + (Γ * (Δp - c)) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hden])
/-- `deriv` evaluation for `fun p ↦ waWeightAux Γ (p - c)`. -/
theorem deriv_waWeightAux (Γ c Δp : ℝ) :
    deriv (fun p ↦ waWeightAux Γ (p - c)) Δp = Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2)) :=
  (hasDerivAt_waWeightAux Γ c Δp).deriv

/-- Product-rule derivative of a single phase's weighted-average Darcy velocity
$T \cdot \mathrm{waMobility}(\beta(\Gamma, \Delta p - c), \lambda_i, \lambda_j) (\Delta p - c)$. -/
theorem hasDerivAt_waPhaseVelocity (T Γ c lamI lamJ Δp : ℝ) :
    HasDerivAt (fun p ↦ standardPhaseVelocity T
      (waMobility (waWeightAux Γ (p - c)) lamI lamJ) (p - c))
      (T * waMobility (waEffectiveWeight Γ (Δp - c)) lamI lamJ) Δp := by
  have hmob : HasDerivAt (fun p ↦ waMobility (waWeightAux Γ (p - c)) lamI lamJ)
      ((Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2))) * (lamI - lamJ)) Δp := by
    rw [funext fun p ↦ waMobility_sub_right (waWeightAux Γ (p - c)) lamI lamJ]
    exact ((hasDerivAt_waWeightAux Γ c Δp).mul_const (lamI - lamJ)).add_const lamJ
  have hprod : HasDerivAt
      (fun p ↦ T * (waMobility (waWeightAux Γ (p - c)) lamI lamJ * (p - c)))
      (T * (((Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2))) * (lamI - lamJ)) * (Δp - c) +
        waMobility (waWeightAux Γ (Δp - c)) lamI lamJ * 1)) Δp :=
    (hmob.mul ((hasDerivAt_id' Δp).sub_const c)).const_mul T
  have hfn : (fun p ↦ standardPhaseVelocity T
      (waMobility (waWeightAux Γ (p - c)) lamI lamJ) (p - c)) =
      fun p ↦ T * (waMobility (waWeightAux Γ (p - c)) lamI lamJ * (p - c)) := by
    ext p; rw [standardPhaseVelocity_def, mul_assoc]
  rw [hfn]
  exact hprod.congr_deriv (by
    rw [waMobility_sub_right, waEffectiveWeight_eq_add, waMobility_sub_right]; ring)
/-- Expanded affine-difference form of the single-phase WA Darcy velocity derivative. -/
theorem deriv_waPhaseVelocity_eq_sub_right (T Γ c lamI lamJ Δp : ℝ) :
    deriv (fun p ↦ standardPhaseVelocity T
      (waMobility (waWeightAux Γ (p - c)) lamI lamJ) (p - c)) Δp =
      T * (waEffectiveWeight Γ (Δp - c) * (lamI - lamJ) + lamJ) := by
  rw [(hasDerivAt_waPhaseVelocity T Γ c lamI lamJ Δp).deriv, waMobility_sub_right]

/-- Exact derivative $\mathrm{waEffectiveWeightAux}'(x) = 2 / (\pi (1 + x^2)^2)$. -/
theorem hasDerivAt_waEffectiveWeightAux (x : ℝ) :
    HasDerivAt waEffectiveWeightAux (2 / (Real.pi * (1 + x ^ 2) ^ 2)) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden_pos : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 / 2 + (1 / Real.pi) * Real.arctan y)
      ((1 / Real.pi) * (1 / (1 + x ^ 2))) x :=
    ((Real.hasDerivAt_arctan x).const_mul (1 / Real.pi)).const_add (1 / 2)
  have hg : HasDerivAt (fun y : ℝ ↦ Real.pi * (1 + y ^ 2)) (Real.pi * (2 * x)) x :=
    (((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).const_add 1).const_mul Real.pi
  have h2 : HasDerivAt (fun y : ℝ ↦ y / (Real.pi * (1 + y ^ 2)))
      ((1 * (Real.pi * (1 + x ^ 2)) - x * (Real.pi * (2 * x))) / (Real.pi * (1 + x ^ 2)) ^ 2) x :=
    (hasDerivAt_id' x).div hg (mul_ne_zero hpi hden_pos.ne')
  have hsum : HasDerivAt waEffectiveWeightAux
      ((1 / Real.pi) * (1 / (1 + x ^ 2)) +
        (1 * (Real.pi * (1 + x ^ 2)) - x * (Real.pi * (2 * x))) /
          (Real.pi * (1 + x ^ 2)) ^ 2) x := by
    rw [funext waEffectiveWeightAux_def]; exact h1.add h2
  exact hsum.congr_deriv (by have hne : 1 + x ^ 2 ≠ 0 := hden_pos.ne'; field_simp [hpi, hne]; ring)

/-- Algebraic equivalence between the factored derivative of $P$ and
$2 \Gamma / (\pi (1 + (\Gamma \Delta \Phi)^2)^2)$. -/
theorem waEffectiveWeight_deriv_factor_eq (Γ ΔΦ : ℝ) :
    (Γ / (Real.pi * (1 + (Γ * ΔΦ) ^ 2))) * (1 + (1 - (Γ * ΔΦ) ^ 2) / (1 + (Γ * ΔΦ) ^ 2)) =
      2 * Γ / (Real.pi * (1 + (Γ * ΔΦ) ^ 2) ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden : 1 + (Γ * ΔΦ) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden]; ring
/-- Exact derivative of $P(\Delta p) = \mathrm{waEffectiveWeight}(\Gamma, \Delta p - c)$ in
compact rational form $2 \Gamma / (\pi (1 + (\Gamma (\Delta p - c))^2)^2)$. -/
theorem hasDerivAt_waEffectiveWeight (Γ c Δp : ℝ) :
    HasDerivAt (fun p ↦ waEffectiveWeight Γ (p - c))
      (2 * Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2) ^ 2)) Δp := by
  have hlin : HasDerivAt (fun p : ℝ ↦ Γ * (p - c)) Γ Δp :=
    (((hasDerivAt_id' Δp).sub_const c).const_mul Γ).congr_deriv (mul_one Γ)
  have hcomp : HasDerivAt (fun p ↦ waEffectiveWeight Γ (p - c))
      ((2 / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2) ^ 2)) * Γ) Δp := by
    rw [funext fun p ↦ waEffectiveWeight_def Γ (p - c)]
    exact (hasDerivAt_waEffectiveWeightAux (Γ * (Δp - c))).comp Δp hlin
  exact hcomp.congr_deriv (by ring)
/-- Factored derivative of $P(\Delta p) = \mathrm{waEffectiveWeight}(\Gamma, \Delta p - c)$:
$\frac{\Gamma}{\pi (1 + (\Gamma (\Delta p - c))^2)}
\left[1 + \frac{1 - (\Gamma (\Delta p - c))^2}{1 + (\Gamma (\Delta p - c))^2}\right]$. -/
theorem hasDerivAt_waEffectiveWeight_factored (Γ c Δp : ℝ) :
    HasDerivAt (fun p ↦ waEffectiveWeight Γ (p - c))
      ((Γ / (Real.pi * (1 + (Γ * (Δp - c)) ^ 2))) *
        (1 + (1 - (Γ * (Δp - c)) ^ 2) / (1 + (Γ * (Δp - c)) ^ 2))) Δp := by
  rw [waEffectiveWeight_deriv_factor_eq]; exact hasDerivAt_waEffectiveWeight Γ c Δp

/-- Strict monotonicity of `waEffectiveWeightAux` on all of `ℝ`. -/
theorem strictMono_waEffectiveWeightAux : StrictMono waEffectiveWeightAux :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_waEffectiveWeightAux x).deriv]; have hpi := Real.pi_pos; positivity
/-- For $\Gamma \ge 0$, `fun Δp ↦ waEffectiveWeight Γ (Δp - c)` is monotone nondecreasing. -/
theorem monotone_waEffectiveWeight {Γ : ℝ} (hΓ : 0 ≤ Γ) (c : ℝ) :
    Monotone (fun Δp ↦ waEffectiveWeight Γ (Δp - c)) := fun _ _ hab ↦
  strictMono_waEffectiveWeightAux.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right hab c) hΓ)
/-- For $\Gamma > 0$, `fun Δp ↦ waEffectiveWeight Γ (Δp - c)` is strictly increasing. -/
theorem strictMono_waEffectiveWeight {Γ : ℝ} (hΓ : 0 < Γ) (c : ℝ) :
    StrictMono (fun Δp ↦ waEffectiveWeight Γ (Δp - c)) := fun _ _ hab ↦
  strictMono_waEffectiveWeightAux (mul_lt_mul_of_pos_left (sub_lt_sub_right hab c) hΓ)
/-- Exact characterization: `fun Δp ↦ waEffectiveWeight Γ (Δp - c)` is monotone nondecreasing if
and only if $\Gamma \ge 0$. -/
theorem monotone_waEffectiveWeight_iff (Γ c : ℝ) :
    Monotone (fun Δp ↦ waEffectiveWeight Γ (Δp - c)) ↔ 0 ≤ Γ := by
  refine ⟨fun h ↦ ?_, fun hΓ ↦ monotone_waEffectiveWeight hΓ c⟩
  have hle : waEffectiveWeight Γ (c - c) ≤ waEffectiveWeight Γ ((c + 1) - c) := h (by linarith)
  rw [sub_self, add_sub_cancel_left, waEffectiveWeight_def, mul_zero, waEffectiveWeight_def,
    mul_one] at hle
  exact strictMono_waEffectiveWeightAux.le_iff_le.mp hle

/-- Asymptotic upper limit $\lim_{x \to +\infty} \mathrm{waEffectiveWeightAux}(x) = 1$. -/
theorem tendsto_waEffectiveWeightAux_atTop : Tendsto waEffectiveWeightAux atTop (𝓝 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc : Tendsto (fun x : ℝ ↦ 1 / 2 + (1 / Real.pi) * Real.arctan x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := 1 / Real.pi)).mul
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds))
    have hlim : (1 / 2 : ℝ) + (1 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']; ring
    rwa [hlim] at h
  have hrat : Tendsto (fun x : ℝ ↦ x / (Real.pi * (1 + x ^ 2))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦ (1 / Real.pi) * x⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := 1 / Real.pi)).mul tendsto_inv_atTop_zero
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_le_iff₀ (by positivity : 0 < Real.pi * (1 + x ^ 2))]
      have hcalc : (1 / Real.pi) * x⁻¹ * (Real.pi * (1 + x ^ 2)) = x⁻¹ + x := by
        field_simp [hpi.ne', hx.ne']
      rw [hcalc]; linarith [inv_pos.mpr hx]
  have htot := harc.add hrat; rw [add_zero] at htot
  exact htot.congr fun x ↦ (waEffectiveWeightAux_def x).symm
/-- Asymptotic lower limit $\lim_{x \to -\infty} \mathrm{waEffectiveWeightAux}(x) = 0$. -/
theorem tendsto_waEffectiveWeightAux_atBot : Tendsto waEffectiveWeightAux atBot (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_waEffectiveWeightAux_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at h
  exact h.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [waEffectiveWeightAux_neg]; ring
/-- For $\Gamma > 0$, $\lim_{\Delta p \to +\infty} \mathrm{waEffectiveWeight}(\Gamma,
\Delta p - c) = 1$. -/
theorem tendsto_waEffectiveWeight_atTop {Γ : ℝ} (hΓ : 0 < Γ) (c : ℝ) :
    Tendsto (fun Δp ↦ waEffectiveWeight Γ (Δp - c)) atTop (𝓝 1) :=
  tendsto_waEffectiveWeightAux_atTop.comp
    ((tendsto_atTop_add_const_right atTop (-c) tendsto_id).const_mul_atTop hΓ)
/-- For $\Gamma > 0$, $\lim_{\Delta p \to -\infty} \mathrm{waEffectiveWeight}(\Gamma,
\Delta p - c) = 0$. -/
theorem tendsto_waEffectiveWeight_atBot {Γ : ℝ} (hΓ : 0 < Γ) (c : ℝ) :
    Tendsto (fun Δp ↦ waEffectiveWeight Γ (Δp - c)) atBot (𝓝 0) :=
  tendsto_waEffectiveWeightAux_atBot.comp
    ((tendsto_atBot_add_const_right atBot (-c) tendsto_id).const_mul_atBot hΓ)

/-- Sharp open-interval bound `waEffectiveWeightAux x ∈ Set.Ioo 0 1` for all `x : ℝ`, deduced from
strict monotonicity and the limits $0$ and $1$ at $\mp \infty$. -/
theorem waEffectiveWeightAux_mem_Ioo (x : ℝ) : waEffectiveWeightAux x ∈ Ioo 0 1 := by
  have hlo : 0 ≤ waEffectiveWeightAux (x - 1) := by
    refine le_of_tendsto tendsto_waEffectiveWeightAux_atBot ?_
    filter_upwards [eventually_le_atBot (x - 1)] with y hy
    exact strictMono_waEffectiveWeightAux.monotone hy
  have hhi : waEffectiveWeightAux (x + 1) ≤ 1 := by
    refine ge_of_tendsto tendsto_waEffectiveWeightAux_atTop ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact strictMono_waEffectiveWeightAux.monotone hy
  exact ⟨hlo.trans_lt (strictMono_waEffectiveWeightAux (by linarith)),
    (strictMono_waEffectiveWeightAux (by linarith)).trans_le hhi⟩
/-- Sharp open-interval bound `waEffectiveWeight Γ ΔΦ ∈ Set.Ioo 0 1` for all real inputs. -/
theorem waEffectiveWeight_mem_Ioo (Γ ΔΦ : ℝ) : waEffectiveWeight Γ ΔΦ ∈ Ioo 0 1 :=
  waEffectiveWeightAux_mem_Ioo (Γ * ΔΦ)
/-- Closed-interval bound $0 \le P(\Gamma, \Delta \Phi) \le 1$. -/
theorem waEffectiveWeight_mem_Icc (Γ ΔΦ : ℝ) : waEffectiveWeight Γ ΔΦ ∈ Icc 0 1 :=
  Ioo_subset_Icc_self (waEffectiveWeight_mem_Ioo Γ ΔΦ)

/-! ### 5. Discrete WA total velocity, total mass flux, and main monotonicity theorems -/

/-- Discrete total velocity $u_t^{WA} = T \sum_{\ell \in \mathrm{phases}} \lambda_\ell^{WA}
\Delta \Phi_\ell$ using weighted-average phase mobilities. -/
def waTotalVelocity {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) : ℝ :=
  totalVelocity phases T
    (fun l ↦ waMobility (waWeight (γ l) refGrav (refCap l) (ΔΦ l)) (lamI l) (lamJ l)) ΔΦ

theorem waTotalVelocity_def {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) :
    waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ =
      totalVelocity phases T
        (fun l ↦ waMobility (waWeight (γ l) refGrav (refCap l) (ΔΦ l)) (lamI l) (lamJ l)) ΔΦ := rfl
@[simp, grind =] theorem waTotalVelocity_empty {ιP : Type*} (T refGrav : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) :
    waTotalVelocity (∅ : Finset ιP) T refGrav γ refCap lamI lamJ ΔΦ = 0 := by
  simp [waTotalVelocity_def]
@[simp, grind =] theorem waTotalVelocity_zero_trans {ιP : Type*} (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) :
    waTotalVelocity phases 0 refGrav γ refCap lamI lamJ ΔΦ = 0 := by simp [waTotalVelocity_def]

/-- Discrete total mass flux $f_t^{WA} = T \sum_{\ell \in \mathrm{phases}} \Lambda_\ell^{WA}
\Delta \Phi_\ell$ using weighted-average mass mobilities. -/
def waTotalMassFlux {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) : ℝ :=
  discreteTotalMassFlux phases T
    (fun l ↦ waMobility (waWeight (γ l) refGrav (refCap l) (ΔΦ l)) (ΛI l) (ΛJ l)) ΔΦ

theorem waTotalMassFlux_def {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) :
    waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ =
      discreteTotalMassFlux phases T
        (fun l ↦ waMobility (waWeight (γ l) refGrav (refCap l) (ΔΦ l)) (ΛI l) (ΛJ l)) ΔΦ := rfl
@[simp, grind =] theorem waTotalMassFlux_empty {ιP : Type*} (T refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) :
    waTotalMassFlux (∅ : Finset ιP) T refGrav γ refCap ΛI ΛJ ΔΦ = 0 := by
  simp [waTotalMassFlux_def]
@[simp, grind =] theorem waTotalMassFlux_zero_trans {ιP : Type*} (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) :
    waTotalMassFlux phases 0 refGrav γ refCap ΛI ΛJ ΔΦ = 0 := by simp [waTotalMassFlux_def]

private lemma waTotalMassFlux_eq_waTotalVelocity {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) :
    waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ =
      waTotalVelocity phases T refGrav γ refCap ΛI ΛJ ΔΦ := by
  rw [waTotalMassFlux_def, waTotalVelocity_def, discreteTotalMassFlux_def, totalVelocity_def]

/-- Interface skew-symmetry of `waTotalVelocity` under cell reversal. -/
theorem waTotalVelocity_skew {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) :
    waTotalVelocity phases T (-refGrav) γ refCap lamJ lamI (fun l ↦ -ΔΦ l) =
      -waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ := by
  rw [waTotalVelocity_def, waTotalVelocity_def, totalVelocity_def, totalVelocity_def,
    ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg (T * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [waMobility_waWeight_neg, mul_neg]
/-- Interface skew-symmetry of `waTotalMassFlux` under cell reversal. -/
theorem waTotalMassFlux_skew {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) :
    waTotalMassFlux phases T (-refGrav) γ refCap ΛJ ΛI (fun l ↦ -ΔΦ l) =
      -waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]; exact waTotalVelocity_skew _ _ _ _ _ _ _ _
/-- Under uniform phase density $\rho_\ell = \rho_0$, `waTotalMassFlux` equals
$\rho_0 \cdot \mathrm{waTotalVelocity}$. -/
theorem waTotalMassFlux_of_const_density {ιP : Type*} (phases : Finset ιP) (T refGrav ρ₀ : ℝ)
    (γ refCap ρ lamI lamJ ΛI ΛJ ΔΦ : ιP → ℝ) (hρ : ∀ m ∈ phases, ρ m = ρ₀)
    (hΛI : ∀ m ∈ phases, ΛI m = ρ m * lamI m) (hΛJ : ∀ m ∈ phases, ΛJ m = ρ m * lamJ m) :
    waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ =
      ρ₀ * waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ := by
  rw [waTotalMassFlux_def, waTotalVelocity_def]
  refine discreteTotalMassFlux_of_const_density phases T ρ₀ ρ
    (fun m ↦ waMobility (waWeight (γ m) refGrav (refCap m) (ΔΦ m)) (lamI m) (lamJ m))
    (fun m ↦ waMobility (waWeight (γ m) refGrav (refCap m) (ΔΦ m)) (ΛI m) (ΛJ m))
    ΔΦ hρ fun m hm ↦ ?_
  rw [waMobility_def, waMobility_def, hΛI m hm, hΛJ m hm]; ring

private lemma contDiff_waPhaseTerm (T Γ c lamI lamJ : ℝ) :
    ContDiff ℝ ⊤ (fun p ↦ standardPhaseVelocity T
      (waMobility (waWeightAux Γ (p - c)) lamI lamJ) (p - c)) := by
  have hsub : ContDiff ℝ ⊤ (fun p : ℝ ↦ p - c) := contDiff_id.sub contDiff_const
  have hw : ContDiff ℝ ⊤ (fun p : ℝ ↦ waWeightAux Γ (p - c)) := (contDiff_waWeightAux Γ).comp hsub
  have hmob : ContDiff ℝ ⊤ (fun p : ℝ ↦ waMobility (waWeightAux Γ (p - c)) lamI lamJ) := by
    rw [funext fun p ↦ waMobility_def (waWeightAux Γ (p - c)) lamI lamJ]
    exact (hw.mul contDiff_const).add ((contDiff_const.sub hw).mul contDiff_const)
  rw [funext fun p ↦ standardPhaseVelocity_def T _ (p - c)]
  exact (contDiff_const.mul hmob).mul hsub

/-- Smoothness (`ContDiff ℝ ⊤`) of `waTotalVelocity` with respect to a coupled reference pressure
difference $\Delta p$. -/
theorem contDiff_waTotalVelocity_coupled {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ pcapDiff gDiff : ιP → ℝ) :
    ContDiff ℝ ⊤ (fun Δp ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) := by
  have hfn : (fun Δp ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) =
      fun Δp ↦ ∑ m ∈ phases, standardPhaseVelocity T
        (waMobility (waWeightAux (waGammaScale (γ m) refGrav (refCap m))
          (Δp - (pcapDiff m + gDiff m))) (lamI m) (lamJ m))
        (Δp - (pcapDiff m + gDiff m)) := by
    ext Δp; rw [waTotalVelocity_def, totalVelocity_eq_sum_standardPhaseVelocity]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [waWeight_def, capillaryPotentialDiff_def, sub_sub]
  rw [hfn]
  exact ContDiff.sum fun m _ ↦ contDiff_waPhaseTerm T (waGammaScale (γ m) refGrav (refCap m))
    (pcapDiff m + gDiff m) (lamI m) (lamJ m)
/-- Smoothness (`ContDiff ℝ ⊤`) of `waTotalMassFlux` with respect to a coupled reference pressure
difference $\Delta p$. -/
theorem contDiff_waTotalMassFlux_coupled {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ pcapDiff gDiff : ιP → ℝ) :
    ContDiff ℝ ⊤ (fun Δp ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact contDiff_waTotalVelocity_coupled phases T refGrav γ refCap ΛI ΛJ pcapDiff gDiff

/-- Exact partial derivative of `waTotalVelocity` when varying a single phase pressure difference
$\Delta p_\ell$ (`l ∈ phases`) while holding all other phase potential differences fixed. -/
theorem hasDerivAt_waTotalVelocity_single {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) (T refGrav gL : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) (ΔpL : ℝ) :
    HasDerivAt (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (Function.update ΔΦ l (phasePotentialDiff p gL)))
      (T * waMobility (waEffectiveWeight (waGammaScale (γ l) refGrav (refCap l))
        (phasePotentialDiff ΔpL gL)) (lamI l) (lamJ l)) ΔpL := by
  let rest : ℝ := ∑ m ∈ phases.erase l, standardPhaseVelocity T
    (waMobility (waWeight (γ m) refGrav (refCap m) (ΔΦ m)) (lamI m) (lamJ m)) (ΔΦ m)
  have hsplit : (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) =
      fun p ↦ standardPhaseVelocity T
        (waMobility (waWeightAux (waGammaScale (γ l) refGrav (refCap l)) (p - gL))
          (lamI l) (lamJ l)) (p - gL) + rest := by
    ext p
    rw [waTotalVelocity_def, totalVelocity_eq_sum_standardPhaseVelocity,
      ← Finset.add_sum_erase _ _ hl]
    simp only [Function.update_self, waWeight_def, phasePotentialDiff_def]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun m hm ↦ by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hm).1, waWeight_def])
  rw [hsplit, phasePotentialDiff_def]
  exact (hasDerivAt_waPhaseVelocity T (waGammaScale (γ l) refGrav (refCap l)) gL
    (lamI l) (lamJ l) ΔpL).add_const rest
/-- `deriv` evaluation for `waTotalVelocity` with respect to a single phase pressure difference
$\Delta p_\ell$ (`l ∈ phases`). -/
theorem deriv_waTotalVelocity_single {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) (T refGrav gL : ℝ)
    (γ refCap lamI lamJ ΔΦ : ιP → ℝ) (ΔpL : ℝ) :
    deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) ΔpL =
      T * waMobility (waEffectiveWeight (waGammaScale (γ l) refGrav (refCap l))
        (phasePotentialDiff ΔpL gL)) (lamI l) (lamJ l) :=
  (hasDerivAt_waTotalVelocity_single hl T refGrav gL γ refCap lamI lamJ ΔΦ ΔpL).deriv
/-- **Single-phase flow monotonicity theorem**: for any phase `l ∈ phases`, nonnegative
transmissibility $T \ge 0$, and nonnegative phase mobilities $\lambda_{\ell,i} \ge 0$ and
$\lambda_{\ell,j} \ge 0$, $\partial u_t^{WA} / \partial \Delta p_\ell \ge 0$. Holds for all real
$\gamma_\ell$, strictly generalizing the Appendix A Lemma (`9ProofMonotonicity.tex`, lines 9–14),
which assumes $\gamma_\ell \ge 0$ to ensure monotonicity and upwind bias of $P$. -/
theorem deriv_waTotalVelocity_single_nonneg {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) {T : ℝ} (hT : 0 ≤ T)
    (refGrav gL : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hI : 0 ≤ lamI l) (hJ : 0 ≤ lamJ l) (ΔΦ : ιP → ℝ) (ΔpL : ℝ) :
    0 ≤ deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) ΔpL := by
  rw [deriv_waTotalVelocity_single hl T refGrav gL γ refCap lamI lamJ ΔΦ ΔpL]
  obtain ⟨hP0, hP1⟩ := waEffectiveWeight_mem_Icc
    (waGammaScale (γ l) refGrav (refCap l)) (phasePotentialDiff ΔpL gL)
  exact mul_nonneg hT (waMobility_nonneg hP0 hP1 hI hJ)
/-- Monotonicity of `waTotalVelocity` with respect to a single phase pressure difference
$\Delta p_\ell$ (`l ∈ phases`) when $T \ge 0$, $\lambda_{\ell,i} \ge 0$, and
$\lambda_{\ell,j} \ge 0$. -/
theorem monotone_waTotalVelocity_single {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) {T : ℝ} (hT : 0 ≤ T)
    (refGrav gL : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hI : 0 ≤ lamI l) (hJ : 0 ≤ lamJ l) (ΔΦ : ιP → ℝ) :
    Monotone (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) :=
  monotone_of_deriv_nonneg
    (fun p ↦ (hasDerivAt_waTotalVelocity_single hl T refGrav gL γ refCap lamI lamJ
      ΔΦ p).differentiableAt)
    (deriv_waTotalVelocity_single_nonneg hl hT refGrav gL γ refCap hI hJ ΔΦ)

/-- Exact derivative of `waTotalVelocity` with respect to a coupled reference pressure difference
$\Delta p$, where $\Delta \Phi_m(\Delta p) = \Delta p - \Delta p_{\mathrm{cap},m} - g_m$. -/
theorem hasDerivAt_waTotalVelocity_coupled {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    HasDerivAt (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m)))
      (T * ∑ m ∈ phases, waMobility
        (waEffectiveWeight (waGammaScale (γ m) refGrav (refCap m))
          (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)))
        (lamI m) (lamJ m)) Δp := by
  have hfn : (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) =
      fun p ↦ ∑ m ∈ phases, standardPhaseVelocity T
        (waMobility (waWeightAux (waGammaScale (γ m) refGrav (refCap m))
          (p - (pcapDiff m + gDiff m))) (lamI m) (lamJ m))
        (p - (pcapDiff m + gDiff m)) := by
    ext p; rw [waTotalVelocity_def, totalVelocity_eq_sum_standardPhaseVelocity]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [waWeight_def, capillaryPotentialDiff_def, sub_sub]
  rw [hfn, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  exact (hasDerivAt_waPhaseVelocity T (waGammaScale (γ m) refGrav (refCap m))
    (pcapDiff m + gDiff m) (lamI m) (lamJ m) Δp).congr_deriv
      (by rw [capillaryPotentialDiff_def, sub_sub])
/-- `deriv` evaluation for `waTotalVelocity` with respect to a coupled reference pressure
difference $\Delta p$. -/
theorem deriv_waTotalVelocity_coupled {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp =
      T * ∑ m ∈ phases, waMobility
        (waEffectiveWeight (waGammaScale (γ m) refGrav (refCap m))
          (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)))
        (lamI m) (lamJ m) :=
  (hasDerivAt_waTotalVelocity_coupled phases T refGrav γ refCap lamI lamJ pcapDiff gDiff Δp).deriv
/-- Expanded affine-difference form of the coupled total-velocity derivative
$T \sum_{m \in \mathrm{phases}} [P_m(\Delta p) (\lambda_{m,i} - \lambda_{m,j}) + \lambda_{m,j}]$. -/
theorem deriv_waTotalVelocity_coupled_eq_sum_sub_right {ιP : Type*} (phases : Finset ιP)
    (T refGrav : ℝ) (γ refCap lamI lamJ pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp =
      T * ∑ m ∈ phases,
        (waEffectiveWeight (waGammaScale (γ m) refGrav (refCap m))
          (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) * (lamI m - lamJ m) + lamJ m) := by
  rw [deriv_waTotalVelocity_coupled]
  exact congrArg (T * ·) (Finset.sum_congr rfl fun m _ ↦ waMobility_sub_right _ _ _)

/-- **Coupled reference-pressure derivative nonnegativity**: when $T \ge 0$ and all cell phase
mobilities on `phases` are nonnegative, $\partial u_t^{WA} / \partial \Delta p \ge 0$. Holds for
all real $\gamma_\ell$, strictly generalizing the Appendix A Lemma (`9ProofMonotonicity.tex`,
lines 9–14), which assumes $\gamma_\ell \ge 0$ to ensure monotonicity and upwind bias of $P$. -/
theorem deriv_waTotalVelocity_coupled_nonneg {ιP : Type*} (phases : Finset ιP)
    {T : ℝ} (hT : 0 ≤ T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hlam : ∀ m ∈ phases, 0 ≤ lamI m ∧ 0 ≤ lamJ m) (pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    0 ≤ deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp := by
  rw [deriv_waTotalVelocity_coupled]
  refine mul_nonneg hT (Finset.sum_nonneg fun m hm ↦ ?_)
  obtain ⟨hP0, hP1⟩ := waEffectiveWeight_mem_Icc
    (waGammaScale (γ m) refGrav (refCap m)) (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
  exact waMobility_nonneg hP0 hP1 (hlam m hm).1 (hlam m hm).2
/-- **Main coupled reference-pressure monotonicity theorem**: when $T \ge 0$ and all cell phase
mobilities on `phases` are nonnegative, `waTotalVelocity` is monotone nondecreasing in $\Delta p$.
-/
theorem monotone_waTotalVelocity_coupled {ιP : Type*} (phases : Finset ιP)
    {T : ℝ} (hT : 0 ≤ T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hlam : ∀ m ∈ phases, 0 ≤ lamI m ∧ 0 ≤ lamJ m) (pcapDiff gDiff : ιP → ℝ) :
    Monotone (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) :=
  monotone_of_deriv_nonneg
    (fun p ↦ (hasDerivAt_waTotalVelocity_coupled phases T refGrav γ refCap lamI lamJ
      pcapDiff gDiff p).differentiableAt)
    (deriv_waTotalVelocity_coupled_nonneg phases hT refGrav γ refCap hlam pcapDiff gDiff)

/-- **Strict positivity of coupled total-velocity derivative**: when $T > 0$, all cell phase
mobilities on `phases` are nonnegative, and at least one phase satisfies
$\lambda_{m,i} + \lambda_{m,j} > 0$, we have $\partial u_t^{WA} / \partial \Delta p > 0$. -/
theorem deriv_waTotalVelocity_coupled_pos {ιP : Type*} {phases : Finset ιP}
    {T : ℝ} (hT : 0 < T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hlam : ∀ m ∈ phases, 0 ≤ lamI m ∧ 0 ≤ lamJ m)
    (hPos : ∃ m ∈ phases, 0 < lamI m + lamJ m) (pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    0 < deriv (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp := by
  obtain ⟨m₀, hm₀, hSum₀⟩ := hPos
  rw [deriv_waTotalVelocity_coupled]
  refine mul_pos hT (Finset.sum_pos' (fun m hm ↦ ?_) ⟨m₀, hm₀, ?_⟩)
  · obtain ⟨hP0, hP1⟩ := waEffectiveWeight_mem_Icc
      (waGammaScale (γ m) refGrav (refCap m)) (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    exact waMobility_nonneg hP0 hP1 (hlam m hm).1 (hlam m hm).2
  · obtain ⟨hP0, hP1⟩ := waEffectiveWeight_mem_Ioo
      (waGammaScale (γ m₀) refGrav (refCap m₀))
      (capillaryPotentialDiff Δp (pcapDiff m₀) (gDiff m₀))
    exact waMobility_pos_of_add_pos hP0 hP1 (hlam m₀ hm₀).1 (hlam m₀ hm₀).2 hSum₀
/-- **Strict coupled reference-pressure monotonicity**: when $T > 0$, all cell phase mobilities on
`phases` are nonnegative, and at least one phase satisfies $\lambda_{m,i} + \lambda_{m,j} > 0$,
`waTotalVelocity` is strictly increasing in $\Delta p$. -/
theorem strictMono_waTotalVelocity_coupled {ιP : Type*} {phases : Finset ιP}
    {T : ℝ} (hT : 0 < T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {lamI lamJ : ιP → ℝ}
    (hlam : ∀ m ∈ phases, 0 ≤ lamI m ∧ 0 ≤ lamJ m)
    (hPos : ∃ m ∈ phases, 0 < lamI m + lamJ m) (pcapDiff gDiff : ιP → ℝ) :
    StrictMono (fun p ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) :=
  strictMono_of_deriv_pos
    (deriv_waTotalVelocity_coupled_pos hT refGrav γ refCap hlam hPos pcapDiff gDiff)
/-- Exact partial derivative of `waTotalMassFlux` when varying a single phase pressure difference
$\Delta p_\ell$ (`l ∈ phases`) while holding all other phase potential differences fixed. -/
theorem hasDerivAt_waTotalMassFlux_single {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) (T refGrav gL : ℝ)
    (γ refCap ΛI ΛJ ΔΦ : ιP → ℝ) (ΔpL : ℝ) :
    HasDerivAt (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (Function.update ΔΦ l (phasePotentialDiff p gL)))
      (T * waMobility (waEffectiveWeight (waGammaScale (γ l) refGrav (refCap l))
        (phasePotentialDiff ΔpL gL)) (ΛI l) (ΛJ l)) ΔpL := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact hasDerivAt_waTotalVelocity_single hl T refGrav gL γ refCap ΛI ΛJ ΔΦ ΔpL
/-- Single-phase flow monotonicity (derivative form) for `waTotalMassFlux`: for any phase
`l ∈ phases`, nonnegative transmissibility $T \ge 0$, and nonnegative mass mobilities
$\Lambda_{\ell,i} \ge 0$ and $\Lambda_{\ell,j} \ge 0$,
$\partial f_t^{WA} / \partial \Delta p_\ell \ge 0$. -/
theorem deriv_waTotalMassFlux_single_nonneg {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) {T : ℝ} (hT : 0 ≤ T)
    (refGrav gL : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hI : 0 ≤ ΛI l) (hJ : 0 ≤ ΛJ l) (ΔΦ : ιP → ℝ) (ΔpL : ℝ) :
    0 ≤ deriv (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) ΔpL := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact deriv_waTotalVelocity_single_nonneg hl hT refGrav gL γ refCap hI hJ ΔΦ ΔpL
/-- Monotonicity of `waTotalMassFlux` with respect to a single phase pressure difference
$\Delta p_\ell$ (`l ∈ phases`) when $T \ge 0$, $\Lambda_{\ell,i} \ge 0$, and
$\Lambda_{\ell,j} \ge 0$. -/
theorem monotone_waTotalMassFlux_single {ιP : Type*} [DecidableEq ιP]
    {phases : Finset ιP} {l : ιP} (hl : l ∈ phases) {T : ℝ} (hT : 0 ≤ T)
    (refGrav gL : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hI : 0 ≤ ΛI l) (hJ : 0 ≤ ΛJ l) (ΔΦ : ιP → ℝ) :
    Monotone (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (Function.update ΔΦ l (phasePotentialDiff p gL))) := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact monotone_waTotalVelocity_single hl hT refGrav gL γ refCap hI hJ ΔΦ
/-- Exact derivative of `waTotalMassFlux` with respect to a coupled reference pressure difference
$\Delta p$, where $\Delta \Phi_m(\Delta p) = \Delta p - \Delta p_{\mathrm{cap},m} - g_m$. -/
theorem hasDerivAt_waTotalMassFlux_coupled {ιP : Type*} (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    HasDerivAt (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m)))
      (T * ∑ m ∈ phases, waMobility
        (waEffectiveWeight (waGammaScale (γ m) refGrav (refCap m))
          (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)))
        (ΛI m) (ΛJ m)) Δp := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact hasDerivAt_waTotalVelocity_coupled phases T refGrav γ refCap ΛI ΛJ pcapDiff gDiff Δp
/-- Coupled reference-pressure derivative nonnegativity for `waTotalMassFlux`: when $T \ge 0$ and
all cell mass mobilities on `phases` are nonnegative, $\partial f_t^{WA} / \partial \Delta p \ge 0$.
-/
theorem deriv_waTotalMassFlux_coupled_nonneg {ιP : Type*} (phases : Finset ιP)
    {T : ℝ} (hT : 0 ≤ T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hΛ : ∀ m ∈ phases, 0 ≤ ΛI m ∧ 0 ≤ ΛJ m) (pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    0 ≤ deriv (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact deriv_waTotalVelocity_coupled_nonneg phases hT refGrav γ refCap hΛ pcapDiff gDiff Δp
/-- Monotonicity of `waTotalMassFlux` in $\Delta p$ when $T \ge 0$ and all cell mass mobilities on
`phases` are nonnegative. -/
theorem monotone_waTotalMassFlux_coupled {ιP : Type*} (phases : Finset ιP)
    {T : ℝ} (hT : 0 ≤ T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hΛ : ∀ m ∈ phases, 0 ≤ ΛI m ∧ 0 ≤ ΛJ m) (pcapDiff gDiff : ιP → ℝ) :
    Monotone (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact monotone_waTotalVelocity_coupled phases hT refGrav γ refCap hΛ pcapDiff gDiff
/-- Strict positivity of coupled total-mass-flux derivative: when $T > 0$, all cell mass
mobilities on `phases` are nonnegative, and at least one phase satisfies
$\Lambda_{m,i} + \Lambda_{m,j} > 0$, we have $\partial f_t^{WA} / \partial \Delta p > 0$. -/
theorem deriv_waTotalMassFlux_coupled_pos {ιP : Type*} {phases : Finset ιP}
    {T : ℝ} (hT : 0 < T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hΛ : ∀ m ∈ phases, 0 ≤ ΛI m ∧ 0 ≤ ΛJ m)
    (hPos : ∃ m ∈ phases, 0 < ΛI m + ΛJ m) (pcapDiff gDiff : ιP → ℝ) (Δp : ℝ) :
    0 < deriv (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) Δp := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact deriv_waTotalVelocity_coupled_pos hT refGrav γ refCap hΛ hPos pcapDiff gDiff Δp
/-- Strict monotonicity of `waTotalMassFlux` in $\Delta p$ when $T > 0$, all cell mass mobilities on
`phases` are nonnegative, and at least one phase satisfies $\Lambda_{m,i} + \Lambda_{m,j} > 0$. -/
theorem strictMono_waTotalMassFlux_coupled {ιP : Type*} {phases : Finset ιP}
    {T : ℝ} (hT : 0 < T) (refGrav : ℝ) (γ refCap : ιP → ℝ) {ΛI ΛJ : ιP → ℝ}
    (hΛ : ∀ m ∈ phases, 0 ≤ ΛI m ∧ 0 ≤ ΛJ m)
    (hPos : ∃ m ∈ phases, 0 < ΛI m + ΛJ m) (pcapDiff gDiff : ιP → ℝ) :
    StrictMono (fun p ↦ waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ
      (fun m ↦ capillaryPotentialDiff p (pcapDiff m) (gDiff m))) := by
  simp only [waTotalMassFlux_eq_waTotalVelocity]
  exact strictMono_waTotalVelocity_coupled hT refGrav γ refCap hΛ hPos pcapDiff gDiff

end MonotonicityProof

/-! ### 6. Non-degenerate two-phase Section 5 witness -/

section TwoPhaseWitness

/-- Strict positivity of `|refCapillaryDiff sec5CapillaryTableLaw|` for the Appendix B capillary
pressure curve $P_{\mathrm{cap}}(S) = 5 \times 10^4 (1 / S)^{1/4}$. -/
theorem abs_refCapillaryDiff_sec5CapillaryTableLaw_pos :
    0 < |refCapillaryDiff sec5CapillaryTableLaw| := by
  rw [funext sec5CapillaryTableLaw_def]
  exact abs_refCapillaryDiff_pos_of_strictAntiOn
    (strictAntiOn_brooksCoreyCapillary (by norm_num) (by norm_num))

/-- Concrete two-phase (`Fin 2`, water–gas) interface witness instantiating Brooks–Corey phase
mobilities ($S_w^2$, $S_g^3$), positive reference gravity and capillary normalization scales,
exact bend-to-kink scaling factors ($\gamma_w = 2$, $\gamma_g = 6$), $C^\infty$ smoothness, and
strict pressure-difference monotonicity of `waTotalVelocity`. -/
theorem twoPhase_wa_monotonicity_witness :
    let phases : Finset (Fin 2) := Finset.univ
    let Si : Fin 2 → ℝ := fun l ↦ if l = 0 then 2 / 5 else 3 / 5
    let Sj : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 / 5 else 4 / 5
    let kr : Fin 2 → ℝ → ℝ :=
      fun l ↦ if l = 0 then brooksCoreyRelPerm 1 2 else brooksCoreyRelPerm 1 3
    let lamI : Fin 2 → ℝ := fun l ↦ phaseMobility (kr l (Si l)) 1
    let lamJ : Fin 2 → ℝ := fun l ↦ phaseMobility (kr l (Sj l)) 1
    let γ : Fin 2 → ℝ := fun l ↦ waScalingGamma 1 1 (kr l)
    let refGrav : ℝ := refGravityDiff 6 1 (-1)
    let refCap : Fin 2 → ℝ :=
      fun l ↦ if l = 0 then refCapillaryDiff (brooksCoreyCapillary (5 / 2) (1 / 4)) else 0
    let pcapDiff : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 / 10 else 0
    let gDiff : Fin 2 → ℝ := fun l ↦ if l = 0 then -6 else -2
    IsSaturationClosure phases Si ∧ IsSaturationClosure phases Sj ∧ γ 0 = 2 ∧ γ 1 = 6 ∧
    0 < |refGrav| + |refCap 0| ∧ 0 < |refGrav| + |refCap 1| ∧
    ContDiff ℝ ⊤ (fun Δp ↦ waTotalVelocity phases 1 refGrav γ refCap lamI lamJ
      (fun l ↦ capillaryPotentialDiff Δp (pcapDiff l) (gDiff l))) ∧
    StrictMono (fun Δp ↦ waTotalVelocity phases 1 refGrav γ refCap lamI lamJ
      (fun l ↦ capillaryPotentialDiff Δp (pcapDiff l) (gDiff l))) := by
  intro phases Si Sj kr lamI lamJ γ refGrav refCap pcapDiff gDiff
  have hSi : IsSaturationClosure phases Si := by
    rw [isSaturationClosure_iff]
    refine ⟨fun l _ ↦ by fin_cases l <;> dsimp [Si] <;> norm_num, ?_⟩
    simp [phases, Fin.sum_univ_two, Si]; norm_num
  have hSj : IsSaturationClosure phases Sj := by
    rw [isSaturationClosure_iff]
    refine ⟨fun l _ ↦ by fin_cases l <;> dsimp [Sj] <;> norm_num, ?_⟩
    simp [phases, Fin.sum_univ_two, Sj]; norm_num
  have hγ0 : γ 0 = 2 := by
    dsimp [γ, kr]; rw [waScalingGamma_brooksCoreyRelPerm 1 zero_lt_one (by omega : 2 ≤ 2)]; norm_num
  have hγ1 : γ 1 = 6 := by
    dsimp [γ, kr]; rw [waScalingGamma_brooksCoreyRelPerm 1 zero_lt_one (by omega : 2 ≤ 3)]; norm_num
  have hRefGrav : |refGrav| = 6 := by dsimp [refGrav]; rw [refGravityDiff_def]; norm_num
  have hRefCap0 : 0 < |refCap 0| := by
    dsimp [refCap]
    exact abs_refCapillaryDiff_pos_of_strictAntiOn
      (strictAntiOn_brooksCoreyCapillary (by norm_num) (by norm_num))
  have hlam : ∀ m ∈ phases, 0 ≤ lamI m ∧ 0 ≤ lamJ m := fun m _ ↦ by
    fin_cases m <;>
      simp [lamI, lamJ, kr, Si, Sj, phaseMobility_def, brooksCoreyRelPerm_def] <;> norm_num
  have hPos : ∃ m ∈ phases, 0 < lamI m + lamJ m := by
    refine ⟨0, Finset.mem_univ 0, ?_⟩
    simp [lamI, lamJ, kr, Si, Sj, phaseMobility_def, brooksCoreyRelPerm_def]; norm_num
  refine ⟨hSi, hSj, hγ0, hγ1, by linarith, ?_,
    contDiff_waTotalVelocity_coupled phases 1 refGrav γ refCap lamI lamJ pcapDiff gDiff,
    strictMono_waTotalVelocity_coupled zero_lt_one refGrav γ refCap hlam hPos pcapDiff gDiff⟩
  have hcap1 : |refCap 1| = 0 := by dsimp [refCap]; norm_num
  linarith

end TwoPhaseWitness

end Papers.arxiv_2106_03317

end
