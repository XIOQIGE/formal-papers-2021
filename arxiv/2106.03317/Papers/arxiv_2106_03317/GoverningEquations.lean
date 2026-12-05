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

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Governing Equations and Capillary Constitutive Relations

Formalization of the continuous compositional multiphase flow equations and Brooks–Corey
constitutive relations from Bosma, Hamon, Mallison, and Tchelepi, *Smooth Implicit Hybrid
Upwinding for Compositional Multiphase Flow in Porous Media* (`arXiv:2106.03317v1`).

## Main declarations

* **Phase properties and closures**:
  `Papers.arxiv_2106_03317.phaseMobility`,
  `Papers.arxiv_2106_03317.massMobility`,
  `Papers.arxiv_2106_03317.phasePressure`,
  `Papers.arxiv_2106_03317.IsSaturationClosure`,
  `Papers.arxiv_2106_03317.IsCompositionClosure`.
* **Darcy's law and phase potential gradient**:
  `Papers.arxiv_2106_03317.phasePotentialGrad`,
  `Papers.arxiv_2106_03317.darcyVelocity`,
  `Papers.arxiv_2106_03317.tensorDarcyVelocity`,
  `Papers.arxiv_2106_03317.tensorDarcyVelocity_smul_one`,
  `Papers.arxiv_2106_03317.gradient_phasePressure`,
  `Papers.arxiv_2106_03317.phasePotentialGrad_phasePressure`,
  `Papers.arxiv_2106_03317.phasePotentialGrad_eq_zero_iff`,
  `Papers.arxiv_2106_03317.darcyVelocity_eq_zero_of_hydrostatic`,
  `Papers.arxiv_2106_03317.darcyVelocity_eq_zero_iff_hydrostatic`.
* **Continuous compositional and total mass conservation PDEs**:
  `Papers.arxiv_2106_03317.componentAccumulation`,
  `Papers.arxiv_2106_03317.componentAdvectiveFlux`,
  `Papers.arxiv_2106_03317.componentSourceDensity`,
  `Papers.arxiv_2106_03317.totalFluidDensity`,
  `Papers.arxiv_2106_03317.continuousTotalMassFlux`,
  `Papers.arxiv_2106_03317.totalMassSource`,
  `Papers.arxiv_2106_03317.sum_componentAccumulation_eq_totalFluidDensity`,
  `Papers.arxiv_2106_03317.sum_componentAdvectiveFlux_eq_continuousTotalMassFlux`,
  `Papers.arxiv_2106_03317.sum_componentSourceDensity_eq_totalMassSource`,
  `Papers.arxiv_2106_03317.IsCompositionalMassConservationOn`,
  `Papers.arxiv_2106_03317.IsTotalMassConservationOn`,
  `Papers.arxiv_2106_03317.IsCompositionalMassConservationOn.isTotalMassConservationOn`,
  `Papers.arxiv_2106_03317.twoPhase_darcy_conservation_witness`.
* **Brooks–Corey relative permeability and Appendix B capillary curve**:
  `Papers.arxiv_2106_03317.brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.contDiff_brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.monotoneOn_brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.deriv_brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.deriv_deriv_brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.sSup_abs_deriv_deriv_brooksCoreyRelPerm`,
  `Papers.arxiv_2106_03317.brooksCoreyRelPermReal`,
  `Papers.arxiv_2106_03317.monotoneOn_brooksCoreyRelPermReal`,
  `Papers.arxiv_2106_03317.hasDerivAt_brooksCoreyRelPermReal`,
  `Papers.arxiv_2106_03317.hasDerivAt_deriv_brooksCoreyRelPermReal`,
  `Papers.arxiv_2106_03317.brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.sec5CapillaryPrinted`,
  `Papers.arxiv_2106_03317.sec5CapillaryTableLaw`,
  `Papers.arxiv_2106_03317.sec5CapillaryTableKnots`,
  `Papers.arxiv_2106_03317.sec5CapillaryTableValues`,
  `Papers.arxiv_2106_03317.strictMono_sec5CapillaryTableKnots`,
  `Papers.arxiv_2106_03317.sec5CapillarySpline`,
  `Papers.arxiv_2106_03317.contDiff_two_sec5CapillarySpline`,
  `Papers.arxiv_2106_03317.sec5CapillarySpline_node`,
  `Papers.arxiv_2106_03317.exists_bound_on_Icc_sec5CapillarySpline`,
  `Papers.arxiv_2106_03317.not_eqOn_sec5CapillarySpline_tableLaw`,
  `Papers.arxiv_2106_03317.brooksCoreyCapillary_pos`,
  `Papers.arxiv_2106_03317.strictAntiOn_brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.convexOn_brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.contDiffOn_brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.tendsto_brooksCoreyCapillary_nhdsGT_zero`,
  `Papers.arxiv_2106_03317.exists_bound_on_Icc_of_continuousOn`,
  `Papers.arxiv_2106_03317.exists_bound_on_Icc_of_contDiffOn`,
  `Papers.arxiv_2106_03317.not_exists_continuousOn_eqOn_brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.not_exists_contDiffOn_eqOn_brooksCoreyCapillary`,
  `Papers.arxiv_2106_03317.sec5CapillaryPrinted_quarter_eq`,
  `Papers.arxiv_2106_03317.sec5CapillaryPrinted_quarter_ne`,
  `Papers.arxiv_2106_03317.sec5CapillaryTableLaw_quarter_bounds`.

## Source correspondence

* `2GoverningEquations.tex` (``):
  compositional differential mass balance (`\eqref{eq:DifferentialFormMassConservation}`), Darcy's
  law (`\eqref{eq:Darcy}`), phase potential gradient $\nabla \Phi_\ell = \nabla p_\ell -
  \rho_\ell g \nabla z$, saturation constraint $\sum_\ell S_\ell = 1$, component mass-fraction
  constraint (`\eqref{eq:compFracConstraint}`), and capillary pressure relation $p_{cap,\ell} =
  p - p_\ell$.
* `3NumericalDiscretization.tex` (Section 3.3):
  continuous total mass balance (`\eqref{eq:FlowFormMassConservation}`, with $\bar{\rho} = \sum_\ell
  \rho_\ell S_\ell$), continuous total mass flux (`\eqref{eq:totalmassflux}`), and fluid mass
  mobility $\Lambda_\ell = \rho_\ell \lambda_\ell$.
* `4FluidPropertyTreatment.tex` (``):
  Brooks–Corey relative permeability and second-derivative supremum
  $\max_{S_\ell} |k_{r,\ell}''|$ entering the weighted-averaging scaling factor $\gamma_\ell$.
* `99Capillary.tex` (``, ``):
  Brooks–Corey capillary pressure curve, $S_{wet} \to 0^+$ asymptote, impossibility of matching the
  singular law with a continuous or $C^2$ spline interpolant on $[0, 1]$, and statement-vs-table
  exponent comparison.

## Formalization Notes

* In `99Capillary.tex` (line 42), the text prints the Brooks–Corey
  capillary formula $P_{cap} = 5\mathrm{e}4\,(1 / S_{wet})^4$, whereas Table `\ref{tab:capData}`
  (lines 61–70) lists values matching exponent $1/4$, namely $P_{cap} = 5\mathrm{e}4\,(1 /
  S_{wet})^{1/4}$. At $S_{wet} = 0.25 = 1/4$, the printed formula evaluates to $12800000$, while
  Table `\ref{tab:capData}` records $7.071\mathrm{e}4$, matching $50000 \cdot 4^{1/4} \in
  (70710, 70711)$. Both curves are defined explicitly (`sec5CapillaryPrinted` and
  `sec5CapillaryTableLaw`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_03317

open Filter Set Topology

/-! ### 1. Phase properties and algebraic closures -/

section PhaseProperties

/-- Phase mobility $\lambda_\ell = k_{r,\ell} / \mu_\ell$, defined as relative permeability over
phase viscosity. -/
def phaseMobility (kr μ : ℝ) : ℝ :=
  kr / μ

/-- Definitional formula for `phaseMobility`. -/
theorem phaseMobility_def (kr μ : ℝ) : phaseMobility kr μ = kr / μ := rfl

@[simp, grind =]
theorem phaseMobility_zero_left (μ : ℝ) : phaseMobility 0 μ = 0 := by
  simp [phaseMobility_def]

@[simp, grind =]
theorem phaseMobility_zero_right (kr : ℝ) : phaseMobility kr 0 = 0 := by
  simp [phaseMobility_def]

/-- Phase mobility is nonnegative whenever relative permeability and viscosity are nonnegative. -/
theorem phaseMobility_nonneg {kr μ : ℝ} (hkr : 0 ≤ kr) (hμ : 0 ≤ μ) :
    0 ≤ phaseMobility kr μ :=
  div_nonneg hkr hμ

/-- Phase mobility is strictly positive whenever relative permeability and viscosity are strictly
positive. -/
theorem phaseMobility_pos {kr μ : ℝ} (hkr : 0 < kr) (hμ : 0 < μ) :
    0 < phaseMobility kr μ :=
  div_pos hkr hμ

/-- Multiplying phase mobility by a nonzero viscosity recovers the relative permeability. -/
theorem phaseMobility_mul_viscosity {kr μ : ℝ} (hμ : μ ≠ 0) :
    phaseMobility kr μ * μ = kr :=
  div_mul_cancel₀ kr hμ

/-- Fluid mass mobility $\Lambda_\ell = \rho_\ell \lambda_\ell$, pairing phase mass density with
phase mobility. -/
def massMobility (ρ kr μ : ℝ) : ℝ :=
  ρ * phaseMobility kr μ

/-- Definitional formula for `massMobility`. -/
theorem massMobility_def (ρ kr μ : ℝ) : massMobility ρ kr μ = ρ * phaseMobility kr μ := rfl

/-- Explicit fractional expression $\Lambda_\ell = \rho_\ell k_{r,\ell} / \mu_\ell$. -/
theorem massMobility_eq_mul_div (ρ kr μ : ℝ) : massMobility ρ kr μ = ρ * kr / μ := by
  rw [massMobility_def, phaseMobility_def, mul_div_assoc']

@[simp, grind =]
theorem massMobility_zero_left (kr μ : ℝ) : massMobility 0 kr μ = 0 := by
  simp [massMobility_def]

@[simp, grind =]
theorem massMobility_zero_middle (ρ μ : ℝ) : massMobility ρ 0 μ = 0 := by
  simp [massMobility_def]

@[simp, grind =]
theorem massMobility_zero_right (ρ kr : ℝ) : massMobility ρ kr 0 = 0 := by
  simp [massMobility_def]

/-- Fluid mass mobility is nonnegative for nonnegative density, relative permeability, and
viscosity. -/
theorem massMobility_nonneg {ρ kr μ : ℝ} (hρ : 0 ≤ ρ) (hkr : 0 ≤ kr) (hμ : 0 ≤ μ) :
    0 ≤ massMobility ρ kr μ :=
  mul_nonneg hρ (phaseMobility_nonneg hkr hμ)

/-- Fluid mass mobility is strictly positive for strictly positive density, relative permeability,
and viscosity. -/
theorem massMobility_pos {ρ kr μ : ℝ} (hρ : 0 < ρ) (hkr : 0 < kr) (hμ : 0 < μ) :
    0 < massMobility ρ kr μ :=
  mul_pos hρ (phaseMobility_pos hkr hμ)

/-- Phase pressure $p_\ell = p - p_{cap,\ell}$ determined from a reference pressure $p$ and phase
capillary pressure $p_{cap,\ell}$. -/
def phasePressure (p pcap : ℝ) : ℝ :=
  p - pcap

/-- Definitional formula for `phasePressure`. -/
theorem phasePressure_def (p pcap : ℝ) : phasePressure p pcap = p - pcap := rfl

@[simp, grind =]
theorem phasePressure_zero_right (p : ℝ) : phasePressure p 0 = p := by
  simp [phasePressure_def]

/-- Capillary pressure identity $p - p_\ell = p_{cap,\ell}$. -/
theorem sub_phasePressure_eq (p pcap : ℝ) : p - phasePressure p pcap = pcap := by
  rw [phasePressure_def, sub_sub_cancel]

/-- Reference pressure recovery $p_\ell + p_{cap,\ell} = p$. -/
theorem phasePressure_add_capillary (p pcap : ℝ) : phasePressure p pcap + pcap = p := by
  rw [phasePressure_def, sub_add_cancel]

/-- Physical saturation closure on a finite set of phases: every phase saturation is nonnegative
and the phase saturations sum to unity. -/
def IsSaturationClosure {ιP : Type*} (phases : Finset ιP) (S : ιP → ℝ) : Prop :=
  (∀ l ∈ phases, 0 ≤ S l) ∧ ∑ l ∈ phases, S l = 1

@[simp, grind =]
theorem isSaturationClosure_iff {ιP : Type*} {phases : Finset ιP} {S : ιP → ℝ} :
    IsSaturationClosure phases S ↔ (∀ l ∈ phases, 0 ≤ S l) ∧ ∑ l ∈ phases, S l = 1 :=
  Iff.rfl

/-- Each phase saturation under `IsSaturationClosure` is nonnegative. -/
theorem IsSaturationClosure.nonneg {ιP : Type*} {phases : Finset ιP} {S : ιP → ℝ}
    (hS : IsSaturationClosure phases S) {l : ιP} (hl : l ∈ phases) : 0 ≤ S l :=
  hS.1 l hl

/-- The phase saturations under `IsSaturationClosure` sum to `1`. -/
theorem IsSaturationClosure.sum_eq_one {ιP : Type*} {phases : Finset ιP} {S : ιP → ℝ}
    (hS : IsSaturationClosure phases S) : ∑ l ∈ phases, S l = 1 :=
  hS.2

/-- Each phase saturation under `IsSaturationClosure` is bounded above by `1`. -/
theorem IsSaturationClosure.le_one {ιP : Type*} {phases : Finset ιP} {S : ιP → ℝ}
    (hS : IsSaturationClosure phases S) {l : ιP} (hl : l ∈ phases) : S l ≤ 1 :=
  (Finset.single_le_sum (fun _ hm ↦ hS.nonneg hm) hl).trans_eq hS.sum_eq_one

/-- Each phase saturation under `IsSaturationClosure` lies in $[0, 1]$. -/
theorem IsSaturationClosure.mem_Icc {ιP : Type*} {phases : Finset ιP} {S : ιP → ℝ}
    (hS : IsSaturationClosure phases S) {l : ιP} (hl : l ∈ phases) : S l ∈ Icc 0 1 :=
  ⟨hS.nonneg hl, hS.le_one hl⟩

/-- Component mass-fraction closure in a single phase: every component mass fraction is nonnegative
and the mass fractions sum to unity. -/
def IsCompositionClosure {ιC : Type*} (comps : Finset ιC) (xComp : ιC → ℝ) : Prop :=
  (∀ c ∈ comps, 0 ≤ xComp c) ∧ ∑ c ∈ comps, xComp c = 1

@[simp, grind =]
theorem isCompositionClosure_iff {ιC : Type*} {comps : Finset ιC} {xComp : ιC → ℝ} :
    IsCompositionClosure comps xComp ↔
      (∀ c ∈ comps, 0 ≤ xComp c) ∧ ∑ c ∈ comps, xComp c = 1 :=
  Iff.rfl

/-- Each component mass fraction under `IsCompositionClosure` is nonnegative. -/
theorem IsCompositionClosure.nonneg {ιC : Type*} {comps : Finset ιC} {xComp : ιC → ℝ}
    (hx : IsCompositionClosure comps xComp) {c : ιC} (hc : c ∈ comps) : 0 ≤ xComp c :=
  hx.1 c hc

/-- The component mass fractions under `IsCompositionClosure` sum to `1`. -/
theorem IsCompositionClosure.sum_eq_one {ιC : Type*} {comps : Finset ιC} {xComp : ιC → ℝ}
    (hx : IsCompositionClosure comps xComp) : ∑ c ∈ comps, xComp c = 1 :=
  hx.2

/-- Each component mass fraction under `IsCompositionClosure` is bounded above by `1`. -/
theorem IsCompositionClosure.le_one {ιC : Type*} {comps : Finset ιC} {xComp : ιC → ℝ}
    (hx : IsCompositionClosure comps xComp) {c : ιC} (hc : c ∈ comps) : xComp c ≤ 1 :=
  (Finset.single_le_sum (fun _ hm ↦ hx.nonneg hm) hc).trans_eq hx.sum_eq_one

/-- Each component mass fraction under `IsCompositionClosure` lies in $[0, 1]$. -/
theorem IsCompositionClosure.mem_Icc {ιC : Type*} {comps : Finset ιC} {xComp : ιC → ℝ}
    (hx : IsCompositionClosure comps xComp) {c : ιC} (hc : c ∈ comps) : xComp c ∈ Icc 0 1 :=
  ⟨hx.nonneg hc, hx.le_one hc⟩

end PhaseProperties

/-! ### 2. Continuous Darcy's law and phase potential gradient -/

section DarcyLaw

/-- Phase potential gradient $\nabla \Phi_\ell(x) = \nabla p_\ell(x) - \rho_\ell g \nabla z(x)$
on `EuclideanSpace ℝ (Fin d)`, where $z$ is depth (positive downwards). -/
def phasePotentialGrad {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient pL x - (ρL * g) • gradient z x

/-- Definitional formula for `phasePotentialGrad`. -/
theorem phasePotentialGrad_def {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phasePotentialGrad pL ρL g z x = gradient pL x - (ρL * g) • gradient z x := rfl

@[simp, grind =]
theorem phasePotentialGrad_zero_density {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phasePotentialGrad pL 0 g z x = gradient pL x := by
  simp [phasePotentialGrad_def]

@[simp, grind =]
theorem phasePotentialGrad_zero_gravity {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phasePotentialGrad pL ρL 0 z x = gradient pL x := by
  simp [phasePotentialGrad_def]

/-- For a spatially uniform depth function $z(x) = z_0$, `phasePotentialGrad` reduces to
$\nabla p_\ell(x)$. -/
theorem phasePotentialGrad_const_depth {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g z₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phasePotentialGrad pL ρL g (fun _ ↦ z₀) x = gradient pL x := by
  simp [phasePotentialGrad_def, gradient]

/-- Continuous Darcy velocity $\boldsymbol{u}_\ell(x) = - k \lambda_\ell \nabla \Phi_\ell(x)$ with
isotropic scalar permeability $k$. -/
def darcyVelocity {d : ℕ} (k krL μL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(k * phaseMobility krL μL) • phasePotentialGrad pL ρL g z x

/-- Definitional formula for `darcyVelocity`. -/
theorem darcyVelocity_def {d : ℕ} (k krL μL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity k krL μL pL ρL g z x =
      -(k * phaseMobility krL μL) • phasePotentialGrad pL ρL g z x := rfl

@[simp, grind =]
theorem darcyVelocity_zero_perm {d : ℕ} (krL μL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity 0 krL μL pL ρL g z x = 0 := by
  simp [darcyVelocity_def]

@[simp, grind =]
theorem darcyVelocity_zero_relPerm {d : ℕ} (k μL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity k 0 μL pL ρL g z x = 0 := by
  simp [darcyVelocity_def]

@[simp, grind =]
theorem darcyVelocity_zero_viscosity {d : ℕ} (k krL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity k krL 0 pL ρL g z x = 0 := by
  simp [darcyVelocity_def]

/-- Anisotropic Darcy velocity $\boldsymbol{u}_\ell(x) = - \lambda_\ell K \nabla \Phi_\ell(x)$
with permeability tensor $K \in \mathbb{R}^{d \times d}$. -/
def tensorDarcyVelocity {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (krL μL : ℝ)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -phaseMobility krL μL • K.toEuclideanLin (phasePotentialGrad pL ρL g z x)

/-- Definitional formula for `tensorDarcyVelocity`. -/
theorem tensorDarcyVelocity_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (krL μL : ℝ)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity K krL μL pL ρL g z x =
      -phaseMobility krL μL • K.toEuclideanLin (phasePotentialGrad pL ρL g z x) := rfl

@[simp, grind =]
theorem tensorDarcyVelocity_zero_perm {d : ℕ} (krL μL : ℝ) (pL : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity 0 krL μL pL ρL g z x = 0 := by
  simp [tensorDarcyVelocity_def]

@[simp, grind =]
theorem tensorDarcyVelocity_zero_relPerm {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (μL : ℝ)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity K 0 μL pL ρL g z x = 0 := by
  simp [tensorDarcyVelocity_def]

@[simp, grind =]
theorem tensorDarcyVelocity_zero_viscosity {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (krL : ℝ)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity K krL 0 pL ρL g z x = 0 := by
  simp [tensorDarcyVelocity_def]

/-- Isotropic specialization of `tensorDarcyVelocity`: for $K = k I$, the anisotropic Darcy
velocity coincides with `darcyVelocity`. -/
theorem tensorDarcyVelocity_smul_one {d : ℕ} (k krL μL : ℝ)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDarcyVelocity (k • (1 : Matrix (Fin d) (Fin d) ℝ)) krL μL pL ρL g z x =
      darcyVelocity k krL μL pL ρL g z x := by
  rw [tensorDarcyVelocity_def, darcyVelocity_def, map_smul,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, neg_smul, neg_smul, smul_smul, mul_comm (phaseMobility krL μL) k]

/-- Gradient decomposition of phase pressure $p_\ell = p - p_{cap,\ell}$ at a point where both the
reference pressure and the capillary pressure are Fréchet differentiable. -/
theorem gradient_phasePressure {d : ℕ} {p pcapL : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x)
    (hpcap : DifferentiableAt ℝ pcapL x) :
    gradient (fun y ↦ phasePressure (p y) (pcapL y)) x = gradient p x - gradient pcapL x := by
  simp only [phasePressure_def]
  exact TauCeti.gradient_sub hp hpcap

/-- Capillary decomposition of the phase potential gradient $\nabla \Phi_\ell =
\nabla p - \nabla p_{cap,\ell} - \rho_\ell g \nabla z$. -/
theorem phasePotentialGrad_phasePressure {d : ℕ} {p pcapL : EuclideanSpace ℝ (Fin d) → ℝ}
    (ρL g : ℝ) (z : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hpcap : DifferentiableAt ℝ pcapL x) :
    phasePotentialGrad (fun y ↦ phasePressure (p y) (pcapL y)) ρL g z x =
      gradient p x - gradient pcapL x - (ρL * g) • gradient z x := by
  rw [phasePotentialGrad_def, gradient_phasePressure hp hpcap]

/-- Hydrostatic equilibrium characterization: the phase potential gradient vanishes at $x$ if and
only if the pressure gradient balances the gravity gradient $\rho_\ell g \nabla z(x)$. -/
theorem phasePotentialGrad_eq_zero_iff {d : ℕ} (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phasePotentialGrad pL ρL g z x = 0 ↔ gradient pL x = (ρL * g) • gradient z x := by
  rw [phasePotentialGrad_def, sub_eq_zero]

/-- At hydrostatic equilibrium $\nabla p_\ell(x) = \rho_\ell g \nabla z(x)$, the isotropic Darcy
velocity vanishes. -/
theorem darcyVelocity_eq_zero_of_hydrostatic {d : ℕ} (k krL μL : ℝ)
    {pL : EuclideanSpace ℝ (Fin d) → ℝ} {ρL g : ℝ} {z : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (heq : gradient pL x = (ρL * g) • gradient z x) :
    darcyVelocity k krL μL pL ρL g z x = 0 := by
  rw [darcyVelocity_def, (phasePotentialGrad_eq_zero_iff pL ρL g z x).mpr heq, smul_zero]

/-- At hydrostatic equilibrium $\nabla p_\ell(x) = \rho_\ell g \nabla z(x)$, the anisotropic Darcy
velocity vanishes. -/
theorem tensorDarcyVelocity_eq_zero_of_hydrostatic {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (krL μL : ℝ) {pL : EuclideanSpace ℝ (Fin d) → ℝ} {ρL g : ℝ}
    {z : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (heq : gradient pL x = (ρL * g) • gradient z x) :
    tensorDarcyVelocity K krL μL pL ρL g z x = 0 := by
  rw [tensorDarcyVelocity_def, (phasePotentialGrad_eq_zero_iff pL ρL g z x).mpr heq, map_zero,
    smul_zero]

/-- When permeability, relative permeability, and viscosity are all nonzero, the isotropic Darcy
velocity vanishes at $x$ if and only if the phase is in hydrostatic equilibrium at $x$. -/
theorem darcyVelocity_eq_zero_iff_hydrostatic {d : ℕ} {k krL μL : ℝ}
    (hk : k ≠ 0) (hkr : krL ≠ 0) (hμ : μL ≠ 0)
    (pL : EuclideanSpace ℝ (Fin d) → ℝ) (ρL g : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity k krL μL pL ρL g z x = 0 ↔ gradient pL x = (ρL * g) • gradient z x := by
  rw [darcyVelocity_def, smul_eq_zero, neg_eq_zero, mul_eq_zero, phaseMobility_def, div_eq_zero_iff,
    or_iff_right hk, or_iff_right (by tauto), phasePotentialGrad_eq_zero_iff]

end DarcyLaw

/-! ### 3. Continuous compositional and total mass conservation PDEs -/

section MassConservation

/-- Component mass accumulation per unit pore volume $M_c = \sum_\ell x_{c,\ell} \rho_\ell S_\ell$
summed over a finite set of phases. -/
def componentAccumulation {ιP : Type*} (phases : Finset ιP) (xComp ρ S : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, xComp l * ρ l * S l

/-- Definitional formula for `componentAccumulation`. -/
theorem componentAccumulation_def {ιP : Type*} (phases : Finset ιP) (xComp ρ S : ιP → ℝ) :
    componentAccumulation phases xComp ρ S = ∑ l ∈ phases, xComp l * ρ l * S l := rfl

@[simp, grind =]
theorem componentAccumulation_empty {ιP : Type*} (xComp ρ S : ιP → ℝ) :
    componentAccumulation (∅ : Finset ιP) xComp ρ S = 0 := by
  simp [componentAccumulation_def]

/-- Component advective mass flux $\sum_\ell x_{c,\ell} \rho_\ell \boldsymbol{u}_\ell$ summed over
a finite set of phases. -/
def componentAdvectiveFlux {ιP : Type*} {d : ℕ} (phases : Finset ιP) (xComp ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ l ∈ phases, (xComp l * ρ l) • u l

/-- Definitional formula for `componentAdvectiveFlux`. -/
theorem componentAdvectiveFlux_def {ιP : Type*} {d : ℕ} (phases : Finset ιP) (xComp ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) :
    componentAdvectiveFlux phases xComp ρ u = ∑ l ∈ phases, (xComp l * ρ l) • u l := rfl

@[simp, grind =]
theorem componentAdvectiveFlux_empty {ιP : Type*} {d : ℕ} (xComp ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) :
    componentAdvectiveFlux (∅ : Finset ιP) xComp ρ u = 0 := by
  simp [componentAdvectiveFlux_def]

@[simp, grind =]
theorem componentAdvectiveFlux_zero_vel {ιP : Type*} {d : ℕ} (phases : Finset ιP)
    (xComp ρ : ιP → ℝ) :
    componentAdvectiveFlux phases xComp ρ (0 : ιP → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [componentAdvectiveFlux_def]

/-- Component mass source density $\sum_\ell x_{c,\ell} \rho_\ell \tilde{q}^s_\ell$ summed over a
finite set of phases. -/
def componentSourceDensity {ιP : Type*} (phases : Finset ιP) (xComp ρ qSurf : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, xComp l * ρ l * qSurf l

/-- Definitional formula for `componentSourceDensity`. -/
theorem componentSourceDensity_def {ιP : Type*} (phases : Finset ιP) (xComp ρ qSurf : ιP → ℝ) :
    componentSourceDensity phases xComp ρ qSurf = ∑ l ∈ phases, xComp l * ρ l * qSurf l := rfl

@[simp, grind =]
theorem componentSourceDensity_empty {ιP : Type*} (xComp ρ qSurf : ιP → ℝ) :
    componentSourceDensity (∅ : Finset ιP) xComp ρ qSurf = 0 := by
  simp [componentSourceDensity_def]

@[simp, grind =]
theorem componentSourceDensity_zero_rate {ιP : Type*} (phases : Finset ιP) (xComp ρ : ιP → ℝ) :
    componentSourceDensity phases xComp ρ 0 = 0 := by
  simp [componentSourceDensity_def]

/-- Total fluid mass per unit pore volume $\bar{\rho} = \sum_\ell \rho_\ell S_\ell$ summed over a
finite set of phases. -/
def totalFluidDensity {ιP : Type*} (phases : Finset ιP) (ρ S : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, ρ l * S l

/-- Definitional formula for `totalFluidDensity`. -/
theorem totalFluidDensity_def {ιP : Type*} (phases : Finset ιP) (ρ S : ιP → ℝ) :
    totalFluidDensity phases ρ S = ∑ l ∈ phases, ρ l * S l := rfl

@[simp, grind =]
theorem totalFluidDensity_empty {ιP : Type*} (ρ S : ιP → ℝ) :
    totalFluidDensity (∅ : Finset ιP) ρ S = 0 := by
  simp [totalFluidDensity_def]

/-- Continuous total mass flux $\boldsymbol{f}_t = \sum_\ell \rho_\ell \boldsymbol{u}_\ell$ summed
over a finite set of phases. -/
def continuousTotalMassFlux {ιP : Type*} {d : ℕ} (phases : Finset ιP) (ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ l ∈ phases, ρ l • u l

/-- Definitional formula for `continuousTotalMassFlux`. -/
theorem continuousTotalMassFlux_def {ιP : Type*} {d : ℕ} (phases : Finset ιP) (ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) :
    continuousTotalMassFlux phases ρ u = ∑ l ∈ phases, ρ l • u l := rfl

@[simp, grind =]
theorem continuousTotalMassFlux_empty {ιP : Type*} {d : ℕ} (ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) :
    continuousTotalMassFlux (∅ : Finset ιP) ρ u = 0 := by
  simp [continuousTotalMassFlux_def]

@[simp, grind =]
theorem continuousTotalMassFlux_zero_vel {ιP : Type*} {d : ℕ} (phases : Finset ιP) (ρ : ιP → ℝ) :
    continuousTotalMassFlux phases ρ (0 : ιP → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [continuousTotalMassFlux_def]

/-- Total mass source density $q_t = \sum_\ell \rho_\ell \tilde{q}^s_\ell$ summed over a finite set
of phases. -/
def totalMassSource {ιP : Type*} (phases : Finset ιP) (ρ qSurf : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, ρ l * qSurf l

/-- Definitional formula for `totalMassSource`. -/
theorem totalMassSource_def {ιP : Type*} (phases : Finset ιP) (ρ qSurf : ιP → ℝ) :
    totalMassSource phases ρ qSurf = ∑ l ∈ phases, ρ l * qSurf l := rfl

@[simp, grind =]
theorem totalMassSource_empty {ιP : Type*} (ρ qSurf : ιP → ℝ) :
    totalMassSource (∅ : Finset ιP) ρ qSurf = 0 := by
  simp [totalMassSource_def]

@[simp, grind =]
theorem totalMassSource_zero_rate {ιP : Type*} (phases : Finset ιP) (ρ : ιP → ℝ) :
    totalMassSource phases ρ 0 = 0 := by
  simp [totalMassSource_def]

/-- Summing component accumulations over all components recovers `totalFluidDensity` when the
phase compositions sum to `1`. -/
theorem sum_componentAccumulation_eq_totalFluidDensity {ιC ιP : Type*}
    (comps : Finset ιC) (phases : Finset ιP) (xComp : ιC → ιP → ℝ) (ρ S : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xComp c l = 1) :
    ∑ c ∈ comps, componentAccumulation phases (xComp c) ρ S = totalFluidDensity phases ρ S := by
  simp only [componentAccumulation_def, totalFluidDensity_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp_rw [mul_assoc, ← Finset.sum_mul, hx l hl, one_mul]

/-- Summing component advective fluxes over all components recovers `continuousTotalMassFlux` when
the phase compositions sum to `1`. -/
theorem sum_componentAdvectiveFlux_eq_continuousTotalMassFlux {ιC ιP : Type*} {d : ℕ}
    (comps : Finset ιC) (phases : Finset ιP) (xComp : ιC → ιP → ℝ) (ρ : ιP → ℝ)
    (u : ιP → EuclideanSpace ℝ (Fin d)) (hx : ∀ l ∈ phases, ∑ c ∈ comps, xComp c l = 1) :
    ∑ c ∈ comps, componentAdvectiveFlux phases (xComp c) ρ u =
      continuousTotalMassFlux phases ρ u := by
  simp only [componentAdvectiveFlux_def, continuousTotalMassFlux_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp_rw [mul_smul, ← Finset.sum_smul, hx l hl, one_smul]

/-- Summing component mass sources over all components recovers `totalMassSource` when the phase
compositions sum to `1`. -/
theorem sum_componentSourceDensity_eq_totalMassSource {ιC ιP : Type*}
    (comps : Finset ιC) (phases : Finset ιP) (xComp : ιC → ιP → ℝ) (ρ qSurf : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xComp c l = 1) :
    ∑ c ∈ comps, componentSourceDensity phases (xComp c) ρ qSurf =
      totalMassSource phases ρ qSurf := by
  simp only [componentSourceDensity_def, totalMassSource_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp_rw [mul_assoc, ← Finset.sum_mul, hx l hl, one_mul]

/-- Classical pointwise compositional mass conservation PDE on $I \times \Omega$:
$\phi(x)\,\partial_t M_c(t,x) + \nabla \cdot \boldsymbol{F}_c(t,x) = Q_c(t,x)$ (together with time
differentiability of $M_c$ and spatial differentiability of $\boldsymbol{F}_c$) for every
component $c \in \mathrm{comps}$, $t \in I$, and $x \in \Omega$. -/
def IsCompositionalMassConservationOn {ιC ιP : Type*} {d : ℕ}
    (comps : Finset ιC) (phases : Finset ιP)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, ∀ c ∈ comps,
    DifferentiableAt ℝ (fun τ ↦ componentAccumulation phases
      (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ∧
    DifferentiableAt ℝ (fun y ↦ componentAdvectiveFlux phases
      (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ∧
    φ x * deriv (fun τ ↦ componentAccumulation phases
      (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ componentAdvectiveFlux phases
          (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
      componentSourceDensity phases
        (fun l ↦ xComp c l t x) (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x)

@[simp, grind =]
theorem isCompositionalMassConservationOn_iff {ιC ιP : Type*} {d : ℕ}
    {comps : Finset ιC} {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf I Ω ↔
      ∀ t ∈ I, ∀ x ∈ Ω, ∀ c ∈ comps,
        DifferentiableAt ℝ (fun τ ↦ componentAccumulation phases
          (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ∧
        DifferentiableAt ℝ (fun y ↦ componentAdvectiveFlux phases
          (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ∧
        φ x * deriv (fun τ ↦ componentAccumulation phases
          (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
            TauCeti.PDE.pointwiseDiv (fun y ↦ componentAdvectiveFlux phases
              (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
          componentSourceDensity phases
            (fun l ↦ xComp c l t x) (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) :=
  Iff.rfl

/-- Domain restriction for `IsCompositionalMassConservationOn`. -/
theorem IsCompositionalMassConservationOn.mono {ιC ιP : Type*} {d : ℕ}
    {comps : Finset ιC} {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf I₂ Ω₂)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf I₁ Ω₁ :=
  fun t ht x hx c hc ↦ h t (hI ht) x (hΩ hx) c hc

/-- Classical pointwise total mass conservation PDE on $I \times \Omega$:
$\phi(x)\,\partial_t \bar{\rho}(t,x) + \nabla \cdot \boldsymbol{f}_t(t,x) = q_t(t,x)$ (together
with time differentiability of $\bar{\rho}$ and spatial differentiability of $\boldsymbol{f}_t$)
for every $t \in I$ and $x \in \Omega$. -/
def IsTotalMassConservationOn {ιP : Type*} {d : ℕ}
    (phases : Finset ιP)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ totalFluidDensity phases
      (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ∧
    DifferentiableAt ℝ (fun y ↦ continuousTotalMassFlux phases
      (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ∧
    φ x * deriv (fun τ ↦ totalFluidDensity phases
      (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ continuousTotalMassFlux phases
          (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
      totalMassSource phases (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x)

@[simp, grind =]
theorem isTotalMassConservationOn_iff {ιP : Type*} {d : ℕ}
    {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTotalMassConservationOn phases φ ρ S u qSurf I Ω ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ totalFluidDensity phases
          (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ∧
        DifferentiableAt ℝ (fun y ↦ continuousTotalMassFlux phases
          (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ∧
        φ x * deriv (fun τ ↦ totalFluidDensity phases
          (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
            TauCeti.PDE.pointwiseDiv (fun y ↦ continuousTotalMassFlux phases
              (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
          totalMassSource phases (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) :=
  Iff.rfl

/-- Domain restriction for `IsTotalMassConservationOn`. -/
theorem IsTotalMassConservationOn.mono {ιP : Type*} {d : ℕ}
    {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTotalMassConservationOn phases φ ρ S u qSurf I₂ Ω₂)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsTotalMassConservationOn phases φ ρ S u qSurf I₁ Ω₁ :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

private lemma pointwiseDiv_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (f : ι → E → E) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, TauCeti.PDE.pointwiseDiv (f i) x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_sum hf]
  have hlin : ((∑ i ∈ s, fderiv ℝ (f i) x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ∑ i ∈ s, (fderiv ℝ (f i) x : E →ₗ[ℝ] E) := by
    ext y
    simp
  rw [hlin, map_sum]
  rfl

/-- Pointwise helper unifying open-domain and global-constraint conservation summation. -/
private lemma isTotalMassConservation_pointwise {ιC ιP : Type*} {d : ℕ}
    {comps : Finset ιC} {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdiff_t : ∀ c ∈ comps, DifferentiableAt ℝ (fun τ ↦ componentAccumulation phases
      (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t)
    (hdiff_x : ∀ c ∈ comps, DifferentiableAt ℝ (fun y ↦ componentAdvectiveFlux phases
      (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x)
    (hpde : ∀ c ∈ comps, φ x * deriv (fun τ ↦ componentAccumulation phases
      (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ componentAdvectiveFlux phases
        (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
      componentSourceDensity phases (fun l ↦ xComp c l t x) (fun l ↦ ρ l t x)
        (fun l ↦ qSurf l t x))
    (hx_pt : ∀ l ∈ phases, ∑ c ∈ comps, xComp c l t x = 1)
    (hev_t : (fun τ ↦ ∑ c ∈ comps, componentAccumulation phases
      (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) =ᶠ[𝓝 t]
      fun τ ↦ totalFluidDensity phases (fun l ↦ ρ l τ x) (fun l ↦ S l τ x))
    (hev_x : (fun y ↦ ∑ c ∈ comps, componentAdvectiveFlux phases
      (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) =ᶠ[𝓝 x]
      fun y ↦ continuousTotalMassFlux phases (fun l ↦ ρ l t y) (fun l ↦ u l t y)) :
    DifferentiableAt ℝ (fun τ ↦ totalFluidDensity phases
      (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ∧
    DifferentiableAt ℝ (fun y ↦ continuousTotalMassFlux phases
      (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ∧
    φ x * deriv (fun τ ↦ totalFluidDensity phases
      (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ continuousTotalMassFlux phases
        (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
      totalMassSource phases (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) := by
  refine ⟨(DifferentiableAt.fun_sum hdiff_t).congr_of_eventuallyEq hev_t.symm,
    (DifferentiableAt.fun_sum hdiff_x).congr_of_eventuallyEq hev_x.symm, ?_⟩
  have hderiv_eq : deriv (fun τ ↦ totalFluidDensity phases
      (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t =
      ∑ c ∈ comps, deriv (fun τ ↦ componentAccumulation phases
        (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t := by
    rw [← hev_t.deriv_eq, deriv_fun_sum hdiff_t]
  have hdiv_eq : TauCeti.PDE.pointwiseDiv (fun y ↦ continuousTotalMassFlux phases
      (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x =
      ∑ c ∈ comps, TauCeti.PDE.pointwiseDiv (fun y ↦ componentAdvectiveFlux phases
        (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x := by
    rw [TauCeti.PDE.pointwiseDiv_apply, ← hev_x.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply]
    exact pointwiseDiv_finset_sum comps _ x hdiff_x
  rw [hderiv_eq, hdiv_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc ∑ c ∈ comps, (φ x * deriv (fun τ ↦ componentAccumulation phases
        (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ componentAdvectiveFlux phases
          (fun l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x)
      = ∑ c ∈ comps, componentSourceDensity phases
          (fun l ↦ xComp c l t x) (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) :=
        Finset.sum_congr rfl fun c hc ↦ hpde c hc
    _ = totalMassSource phases (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) :=
        sum_componentSourceDensity_eq_totalMassSource comps phases
          (fun c l ↦ xComp c l t x) (fun l ↦ ρ l t x) (fun l ↦ qSurf l t x) hx_pt

/-- **Main continuous conservation theorem**: on open time-space domains $I \times \Omega$, summing
classical compositional mass conservation over all components under the unit mass-fraction sum
constraint $\sum_{c \in \mathrm{comps}} x_{c,\ell}(t,x) = 1$ yields the continuous total mass
conservation PDE. -/
theorem IsCompositionalMassConservationOn.isTotalMassConservationOn {ιC ιP : Type*} {d : ℕ}
    {comps : Finset ιC} {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hcons : IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf I Ω)
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hx : ∀ t ∈ I, ∀ x ∈ Ω, ∀ l ∈ phases, ∑ c ∈ comps, xComp c l t x = 1) :
    IsTotalMassConservationOn phases φ ρ S u qSurf I Ω := fun t ht x hxmem ↦
  isTotalMassConservation_pointwise
    (fun c hc ↦ (hcons t ht x hxmem c hc).1)
    (fun c hc ↦ (hcons t ht x hxmem c hc).2.1)
    (fun c hc ↦ (hcons t ht x hxmem c hc).2.2)
    (hx t ht x hxmem)
    (Filter.Eventually.mono (hI.mem_nhds ht) fun τ hτ ↦
      sum_componentAccumulation_eq_totalFluidDensity comps phases
        (fun c l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x) (hx τ hτ x hxmem))
    (Filter.Eventually.mono (hΩ.mem_nhds hxmem) fun y hy ↦
      sum_componentAdvectiveFlux_eq_continuousTotalMassFlux comps phases
        (fun c l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y) (hx t ht y hy))

/-- Global-constraint variant of `IsCompositionalMassConservationOn.isTotalMassConservationOn`
without requiring `I` or `Ω` to be open. -/
theorem IsCompositionalMassConservationOn.isTotalMassConservationOn_of_forall
    {ιC ιP : Type*} {d : ℕ}
    {comps : Finset ιC} {phases : Finset ιP}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xComp : ιC → ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ S : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ιP → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {qSurf : ιP → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hcons : IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf I Ω)
    (hx : ∀ t x, ∀ l ∈ phases, ∑ c ∈ comps, xComp c l t x = 1) :
    IsTotalMassConservationOn phases φ ρ S u qSurf I Ω := fun t ht x hxmem ↦
  isTotalMassConservation_pointwise
    (fun c hc ↦ (hcons t ht x hxmem c hc).1)
    (fun c hc ↦ (hcons t ht x hxmem c hc).2.1)
    (fun c hc ↦ (hcons t ht x hxmem c hc).2.2)
    (hx t x)
    (Filter.Eventually.of_forall fun τ ↦
      sum_componentAccumulation_eq_totalFluidDensity comps phases
        (fun c l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x) (hx τ x))
    (Filter.Eventually.of_forall fun y ↦
      sum_componentAdvectiveFlux_eq_continuousTotalMassFlux comps phases
        (fun c l ↦ xComp c l t y) (fun l ↦ ρ l t y) (fun l ↦ u l t y) (hx t y))

end MassConservation

/-! ### 4. Brooks–Corey relative permeability and Appendix B capillary curve -/

section BrooksCorey

/-- Brooks–Corey power-law relative permeability $k_{r,\ell}(S_\ell) = k_{r0,\ell} S_\ell^n$. -/
def brooksCoreyRelPerm (kr0 : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  kr0 * S ^ n

/-- Definitional formula for `brooksCoreyRelPerm`. -/
theorem brooksCoreyRelPerm_def (kr0 : ℝ) (n : ℕ) (S : ℝ) :
    brooksCoreyRelPerm kr0 n S = kr0 * S ^ n := rfl

@[simp, grind =]
theorem brooksCoreyRelPerm_one (kr0 : ℝ) (n : ℕ) : brooksCoreyRelPerm kr0 n 1 = kr0 := by
  simp [brooksCoreyRelPerm_def]

@[simp, grind =]
theorem brooksCoreyRelPerm_zero (kr0 : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    brooksCoreyRelPerm kr0 n 0 = 0 := by
  have hn0 : n ≠ 0 := by omega
  simp [brooksCoreyRelPerm_def, hn0]

/-- `brooksCoreyRelPerm kr0 n` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_brooksCoreyRelPerm (kr0 : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (brooksCoreyRelPerm kr0 n) :=
  contDiff_const.mul (contDiff_id.pow n)

/-- `brooksCoreyRelPerm kr0 n` is monotone nondecreasing on $[0, \infty)$ for $k_{r0} \ge 0$. -/
theorem monotoneOn_brooksCoreyRelPerm {kr0 : ℝ} (hkr0 : 0 ≤ kr0) (n : ℕ) :
    MonotoneOn (brooksCoreyRelPerm kr0 n) (Ici 0) := fun _ ha _ _ hab ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab n) hkr0

/-- Nonnegativity of `brooksCoreyRelPerm` for $k_{r0} \ge 0$ and $S \ge 0$. -/
theorem brooksCoreyRelPerm_nonneg {kr0 : ℝ} (hkr0 : 0 ≤ kr0) (n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ brooksCoreyRelPerm kr0 n S :=
  mul_nonneg hkr0 (pow_nonneg hS n)

/-- Endpoint upper bound $k_r(S) \le k_{r0}$ on $[0, 1]$ for $k_{r0} \ge 0$. -/
theorem brooksCoreyRelPerm_le {kr0 : ℝ} (hkr0 : 0 ≤ kr0) (n : ℕ) {S : ℝ} (hS : S ∈ Icc 0 1) :
    brooksCoreyRelPerm kr0 n S ≤ kr0 := by
  simpa only [brooksCoreyRelPerm_def, mul_one] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ hS.1 hS.2) hkr0

/-- Exact derivative of `brooksCoreyRelPerm kr0 n`. -/
theorem hasDerivAt_brooksCoreyRelPerm (kr0 : ℝ) (n : ℕ) (S : ℝ) :
    HasDerivAt (brooksCoreyRelPerm kr0 n) (kr0 * n * S ^ (n - 1)) S := by
  change HasDerivAt (fun x : ℝ ↦ kr0 * x ^ n) (kr0 * n * S ^ (n - 1)) S
  have hd : HasDerivAt (fun x : ℝ ↦ kr0 * x ^ n) (kr0 * ((n : ℝ) * S ^ (n - 1))) S :=
    (hasDerivAt_pow n S).const_mul kr0
  simpa only [mul_assoc] using hd

/-- Exact first derivative formula $k_r'(S) = k_{r0} n S^{n-1}$. -/
theorem deriv_brooksCoreyRelPerm (kr0 : ℝ) (n : ℕ) (S : ℝ) :
    deriv (brooksCoreyRelPerm kr0 n) S = kr0 * n * S ^ (n - 1) :=
  (hasDerivAt_brooksCoreyRelPerm kr0 n S).deriv

/-- Exact second derivative relation for `brooksCoreyRelPerm kr0 n` when `2 ≤ n`. -/
theorem hasDerivAt_deriv_brooksCoreyRelPerm (kr0 : ℝ) {n : ℕ} (hn : 2 ≤ n) (S : ℝ) :
    HasDerivAt (deriv (brooksCoreyRelPerm kr0 n))
      (kr0 * n * (n - 1) * S ^ (n - 2)) S := by
  have hfn : deriv (brooksCoreyRelPerm kr0 n) = fun x : ℝ ↦ kr0 * n * x ^ (n - 1) :=
    funext fun x ↦ deriv_brooksCoreyRelPerm kr0 n x
  rw [hfn]
  have hd := (hasDerivAt_pow (n - 1) S).const_mul (kr0 * n)
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simpa only [hsub, hcast, mul_assoc] using hd

/-- Exact second derivative formula $k_r''(S) = k_{r0} n (n - 1) S^{n-2}$ for `2 ≤ n`. -/
theorem deriv_deriv_brooksCoreyRelPerm (kr0 : ℝ) {n : ℕ} (hn : 2 ≤ n) (S : ℝ) :
    deriv (deriv (brooksCoreyRelPerm kr0 n)) S = kr0 * n * (n - 1) * S ^ (n - 2) :=
  (hasDerivAt_deriv_brooksCoreyRelPerm kr0 hn S).deriv

/-- Supremum of $|k_r''(S)|$ on $[0, 1]$ for Brooks–Corey relative permeability: when
$k_{r0} \ge 0$ and $n \ge 2$, $\sup_{S \in [0, 1]} |k_r''(S)| = k_{r0} n (n - 1)$. -/
theorem sSup_abs_deriv_deriv_brooksCoreyRelPerm {kr0 : ℝ} (hkr0 : 0 ≤ kr0)
    {n : ℕ} (hn : 2 ≤ n) :
    sSup ((fun S ↦ |deriv (deriv (brooksCoreyRelPerm kr0 n)) S|) '' Icc 0 1) =
      kr0 * n * (n - 1) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hgreatest :
      IsGreatest ((fun S ↦ |deriv (deriv (brooksCoreyRelPerm kr0 n)) S|) '' Icc 0 1)
        (kr0 * n * (n - 1)) := by
    refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [deriv_deriv_brooksCoreyRelPerm kr0 hn 1, one_pow, mul_one, abs_of_nonneg]
      exact mul_nonneg (mul_nonneg hkr0 (Nat.cast_nonneg n)) hn1
    · rintro y ⟨S, hS, rfl⟩
      dsimp only
      rw [deriv_deriv_brooksCoreyRelPerm kr0 hn S]
      have hnonneg : 0 ≤ kr0 * n * (n - 1) * S ^ (n - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hkr0 (Nat.cast_nonneg n)) hn1) (pow_nonneg hS.1 _)
      rw [abs_of_nonneg hnonneg]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hS.1 hS.2)
          (mul_nonneg (mul_nonneg hkr0 (Nat.cast_nonneg n)) hn1)
  exact hgreatest.csSup_eq

/-- Real-exponent Brooks–Corey relative permeability $k_{r,\ell}(S_\ell) = k_{r0,\ell} S_\ell^p$.
-/
def brooksCoreyRelPermReal (kr0 p S : ℝ) : ℝ :=
  kr0 * S ^ p

/-- Definitional formula for `brooksCoreyRelPermReal`. -/
theorem brooksCoreyRelPermReal_def (kr0 p S : ℝ) :
    brooksCoreyRelPermReal kr0 p S = kr0 * S ^ p := rfl

@[simp, grind =]
theorem brooksCoreyRelPermReal_one (kr0 p : ℝ) : brooksCoreyRelPermReal kr0 p 1 = kr0 := by
  simp [brooksCoreyRelPermReal_def]

@[simp, grind =]
theorem brooksCoreyRelPermReal_zero (kr0 : ℝ) {p : ℝ} (hp : p ≠ 0) :
    brooksCoreyRelPermReal kr0 p 0 = 0 := by
  simp [brooksCoreyRelPermReal_def, hp]

/-- `brooksCoreyRelPermReal kr0 p` is monotone nondecreasing on $[0, \infty)$ for
$k_{r0} \ge 0$ and $p \ge 0$. -/
theorem monotoneOn_brooksCoreyRelPermReal {kr0 p : ℝ} (hkr0 : 0 ≤ kr0) (hp : 0 ≤ p) :
    MonotoneOn (brooksCoreyRelPermReal kr0 p) (Ici 0) := fun _ ha _ _ hab ↦
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hp) hkr0

/-- Exact derivative of `brooksCoreyRelPermReal kr0 p` on $(0, \infty)$. -/
theorem hasDerivAt_brooksCoreyRelPermReal (kr0 p : ℝ) {S : ℝ} (hS : 0 < S) :
    HasDerivAt (brooksCoreyRelPermReal kr0 p) (kr0 * p * S ^ (p - 1)) S := by
  change HasDerivAt (fun x : ℝ ↦ kr0 * x ^ p) (kr0 * p * S ^ (p - 1)) S
  have hd : HasDerivAt (fun x : ℝ ↦ kr0 * x ^ p) (kr0 * (p * S ^ (p - 1))) S :=
    (Real.hasDerivAt_rpow_const (Or.inl hS.ne')).const_mul kr0
  simpa only [mul_assoc] using hd

/-- Exact second derivative relation for `brooksCoreyRelPermReal kr0 p` on $(0, \infty)$. -/
theorem hasDerivAt_deriv_brooksCoreyRelPermReal (kr0 p : ℝ) {S : ℝ} (hS : 0 < S) :
    HasDerivAt (deriv (brooksCoreyRelPermReal kr0 p))
      (kr0 * p * (p - 1) * S ^ (p - 2)) S := by
  have hev : deriv (brooksCoreyRelPermReal kr0 p) =ᶠ[𝓝 S]
      fun x : ℝ ↦ kr0 * p * x ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact (hasDerivAt_brooksCoreyRelPermReal kr0 p hx).deriv
  have hd : HasDerivAt (fun x : ℝ ↦ kr0 * p * x ^ (p - 1))
      (kr0 * p * ((p - 1) * S ^ ((p - 1) - 1))) S :=
    (Real.hasDerivAt_rpow_const (Or.inl hS.ne')).const_mul (kr0 * p)
  have hsub : (p - 1) - 1 = p - 2 := by ring
  have hmul : kr0 * p * ((p - 1) * S ^ (p - 2)) = kr0 * p * (p - 1) * S ^ (p - 2) := by ring
  rw [hsub, hmul] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Brooks–Corey capillary pressure curve $P_{\mathrm{cap}}(S) = P_e (1 / S)^\theta$ with entry
pressure $P_e$ and pore-size distribution exponent $\theta$. -/
def brooksCoreyCapillary (entryPressure θ S : ℝ) : ℝ :=
  entryPressure * (1 / S) ^ θ

/-- Definitional formula for `brooksCoreyCapillary`. -/
theorem brooksCoreyCapillary_def (entryPressure θ S : ℝ) :
    brooksCoreyCapillary entryPressure θ S = entryPressure * (1 / S) ^ θ := rfl

@[simp, grind =]
theorem brooksCoreyCapillary_one (entryPressure θ : ℝ) :
    brooksCoreyCapillary entryPressure θ 1 = entryPressure := by
  simp [brooksCoreyCapillary_def]

/-- Negative-exponent form $P_{cap}(S) = P_e S^{-\theta}$ for $S > 0$. -/
theorem brooksCoreyCapillary_eq_mul_rpow_neg (entryPressure θ : ℝ) {S : ℝ} (hS : 0 < S) :
    brooksCoreyCapillary entryPressure θ S = entryPressure * S ^ (-θ) := by
  rw [brooksCoreyCapillary_def, one_div, Real.inv_rpow hS.le, Real.rpow_neg hS.le]

/-- Brooks–Corey capillary pressure curve $P_{\mathrm{cap}}(S) = 5 \times 10^4 (1 / S)^4$ with
entry pressure $50000$ and exponent $4$. -/
def sec5CapillaryPrinted (S : ℝ) : ℝ :=
  brooksCoreyCapillary 50000 4 S

/-- Definitional formula for `sec5CapillaryPrinted`. -/
theorem sec5CapillaryPrinted_def (S : ℝ) :
    sec5CapillaryPrinted S = brooksCoreyCapillary 50000 4 S := rfl

/-- Brooks–Corey capillary pressure curve $P_{\mathrm{cap}}(S) = 5 \times 10^4 (1 / S)^{1/4}$ with
entry pressure $50000$ and exponent $1 / 4$. -/
def sec5CapillaryTableLaw (S : ℝ) : ℝ :=
  brooksCoreyCapillary 50000 (1 / 4) S

/-- Definitional formula for `sec5CapillaryTableLaw`. -/
theorem sec5CapillaryTableLaw_def (S : ℝ) :
    sec5CapillaryTableLaw S = brooksCoreyCapillary 50000 (1 / 4) S := rfl

/-- Strict positivity of `brooksCoreyCapillary` on $(0, \infty)$ for positive entry pressure. -/
theorem brooksCoreyCapillary_pos {entryPressure : ℝ} (hP : 0 < entryPressure) (θ : ℝ)
    {S : ℝ} (hS : 0 < S) :
    0 < brooksCoreyCapillary entryPressure θ S :=
  mul_pos hP (Real.rpow_pos_of_pos (one_div_pos.mpr hS) θ)

/-- Strict monotonicity (decreasing) of `brooksCoreyCapillary` on $(0, \infty)$ for
$P_e > 0$ and $\theta > 0$. -/
theorem strictAntiOn_brooksCoreyCapillary {entryPressure θ : ℝ}
    (hP : 0 < entryPressure) (hθ : 0 < θ) :
    StrictAntiOn (brooksCoreyCapillary entryPressure θ) (Ioi 0) := by
  intro x hx y hy hxy
  rw [brooksCoreyCapillary_def, brooksCoreyCapillary_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (one_div_pos.mpr hy).le (one_div_lt_one_div_of_lt hx hxy) hθ) hP

/-- Convexity of `brooksCoreyCapillary` on $(0, \infty)$ for $P_e > 0$ and $\theta > 0$. -/
theorem convexOn_brooksCoreyCapillary {entryPressure θ : ℝ}
    (hP : 0 < entryPressure) (hθ : 0 < θ) :
    ConvexOn ℝ (Ioi 0) (brooksCoreyCapillary entryPressure θ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      rw [zero_mul, zero_add, hab, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hneg : -θ * Real.log (a * x + b * y) ≤ a * (-θ * Real.log x) + b * (-θ * Real.log y) := by
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hθ.le)
    linarith
  have hexp_le := (Real.exp_le_exp.mpr hneg).trans (by
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
  have hexp_eq : ∀ s : ℝ, 0 < s → (1 / s) ^ θ = Real.exp (-θ * Real.log s) := fun s hs ↦ by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, Real.rpow_def_of_pos hs]
    ring_nf
  simp only [brooksCoreyCapillary_def, smul_eq_mul]
  rw [hexp_eq _ hz_pos, hexp_eq x hx, hexp_eq y hy]
  calc entryPressure * Real.exp (-θ * Real.log (a * x + b * y))
      ≤ entryPressure * (a * Real.exp (-θ * Real.log x) + b * Real.exp (-θ * Real.log y)) :=
        mul_le_mul_of_nonneg_left hexp_le hP.le
    _ = a * (entryPressure * Real.exp (-θ * Real.log x)) +
          b * (entryPressure * Real.exp (-θ * Real.log y)) := by ring

/-- Real-analyticity (`ContDiffOn ℝ ⊤`) of `brooksCoreyCapillary` on $(0, \infty)$. -/
theorem contDiffOn_brooksCoreyCapillary (entryPressure θ : ℝ) :
    ContDiffOn ℝ ⊤ (brooksCoreyCapillary entryPressure θ) (Ioi 0) := by
  have hdiv : ContDiffOn ℝ ⊤ (fun S : ℝ ↦ 1 / S) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun _ hx ↦ ne_of_gt hx
  have hrpow : ContDiffOn ℝ ⊤ (fun S : ℝ ↦ (1 / S) ^ θ) (Ioi 0) :=
    hdiv.rpow_const_of_ne fun _ hx ↦ div_ne_zero one_ne_zero (ne_of_gt hx)
  exact contDiffOn_const.mul hrpow

/-- Asymptotic blow-up of `brooksCoreyCapillary` at zero saturation: for $P_e > 0$ and
$\theta > 0$, $P_{\mathrm{cap}}(S) \to +\infty$ as $S \to 0^+$. -/
theorem tendsto_brooksCoreyCapillary_nhdsGT_zero {entryPressure θ : ℝ}
    (hP : 0 < entryPressure) (hθ : 0 < θ) :
    Tendsto (brooksCoreyCapillary entryPressure θ) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun S : ℝ ↦ 1 / S) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hrpow : Tendsto (fun S : ℝ ↦ (1 / S) ^ θ) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hθ).comp hinv
  exact hrpow.const_mul_atTop hP

/-- Every continuous spline or profile on $[0, 1]$ is bounded on $[0, 1]$. -/
theorem exists_bound_on_Icc_of_continuousOn {pInterp : ℝ → ℝ}
    (hp : ContinuousOn pInterp (Icc 0 1)) :
    ∃ M : ℝ, ∀ S ∈ Icc 0 1, |pInterp S| ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hp

/-- Every $C^2$ cubic-spline interpolant on $[0, 1]$ is bounded on $[0, 1]$. -/
theorem exists_bound_on_Icc_of_contDiffOn {pInterp : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 pInterp (Icc 0 1)) :
    ∃ M : ℝ, ∀ S ∈ Icc 0 1, |pInterp S| ≤ M :=
  exists_bound_on_Icc_of_continuousOn hp.continuousOn

/-- Impossibility of matching the analytical Brooks–Corey capillary curve on $(0, 1]$ with any
function continuous on $[0, 1]$. -/
theorem not_exists_continuousOn_eqOn_brooksCoreyCapillary {entryPressure θ : ℝ}
    (hP : 0 < entryPressure) (hθ : 0 < θ) :
    ¬ ∃ pInterp : ℝ → ℝ,
      ContinuousOn pInterp (Icc 0 1) ∧
      EqOn pInterp (brooksCoreyCapillary entryPressure θ) (Ioc 0 1) := by
  rintro ⟨pInterp, hp_cont, hp_eq⟩
  obtain ⟨M, hM⟩ := exists_bound_on_Icc_of_continuousOn hp_cont
  have hgt : ∀ᶠ S in 𝓝[>] 0, M < brooksCoreyCapillary entryPressure θ S :=
    (tendsto_brooksCoreyCapillary_nhdsGT_zero hP hθ).eventually_gt_atTop M
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iic 1, Iic_mem_nhds zero_lt_one, fun S hS ↦ ⟨hS.2, hS.1⟩⟩
  obtain ⟨S, hS_gt, hS_Ioc⟩ := (hgt.and hIoc).exists
  have hS_Icc : S ∈ Icc 0 1 := Ioc_subset_Icc_self hS_Ioc
  have hle : brooksCoreyCapillary entryPressure θ S ≤ M := by
    rw [← hp_eq hS_Ioc]
    exact (le_abs_self _).trans (hM S hS_Icc)
  linarith

/-- Impossibility of matching the analytical Brooks–Corey capillary curve on $(0, 1]$ with any
$C^2$ cubic-spline interpolant on $[0, 1]$. -/
theorem not_exists_contDiffOn_eqOn_brooksCoreyCapillary {entryPressure θ : ℝ}
    (hP : 0 < entryPressure) (hθ : 0 < θ) :
    ¬ ∃ pInterp : ℝ → ℝ,
      ContDiffOn ℝ 2 pInterp (Icc 0 1) ∧
      EqOn pInterp (brooksCoreyCapillary entryPressure θ) (Ioc 0 1) := by
  rintro ⟨pInterp, hp_cd, hp_eq⟩
  exact not_exists_continuousOn_eqOn_brooksCoreyCapillary hP hθ ⟨pInterp, hp_cd.continuousOn, hp_eq⟩

/-- Exact evaluation of `sec5CapillaryPrinted` at saturation $S = 1 / 4$:
$5 \times 10^4 \cdot 4^4 = 12800000$. -/
theorem sec5CapillaryPrinted_quarter_eq : sec5CapillaryPrinted (1 / 4) = 12800000 := by
  rw [sec5CapillaryPrinted_def, brooksCoreyCapillary_def]
  norm_num

/-- At saturation $S = 1 / 4$, `sec5CapillaryPrinted (1 / 4)` does not equal $70710$. -/
theorem sec5CapillaryPrinted_quarter_ne : sec5CapillaryPrinted (1 / 4) ≠ 70710 := by
  rw [sec5CapillaryPrinted_quarter_eq]
  norm_num

/-- Strict integer bounds on `sec5CapillaryTableLaw` at saturation $S = 1 / 4$:
$70710 < 50000 \cdot 4^{1/4} < 70711$. -/
theorem sec5CapillaryTableLaw_quarter_bounds :
    70710 < sec5CapillaryTableLaw (1 / 4) ∧ sec5CapillaryTableLaw (1 / 4) < 70711 := by
  rw [sec5CapillaryTableLaw_def, brooksCoreyCapillary_def]
  have hpos : 0 < (50000 : ℝ) * (1 / (1 / 4 : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hpow : ((50000 : ℝ) * (1 / (1 / 4 : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 =
      25000000000000000000 := by
    have h4 : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [one_div_one_div, mul_pow, h4]
    norm_num
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 70710) hpos.le (by norm_num : 4 ≠ 0), hpow]
    norm_num
  · rw [← pow_lt_pow_iff_left₀ hpos.le (by norm_num : (0 : ℝ) ≤ 70711) (by norm_num : 4 ≠ 0), hpow]
    norm_num

/-- Wetting-saturation knots $S_{\mathrm{wet}} \in \{0.05, 0.15, \dots, 0.95\}$ from Appendix B
Table `\ref{tab:capData}`. -/
def sec5CapillaryTableKnots : Fin 10 → ℝ :=
  fun k ↦ (2 * (k : ℝ) + 1) / 20

/-- Definitional formula for `sec5CapillaryTableKnots`. -/
theorem sec5CapillaryTableKnots_def (k : Fin 10) :
    sec5CapillaryTableKnots k = (2 * (k : ℝ) + 1) / 20 := rfl

/-- Tabulated capillary pressure values $p_{cap,wet}$ from Appendix B Table `\ref{tab:capData}`. -/
def sec5CapillaryTableValues : Fin 10 → ℝ :=
  ![105700, 80340, 70710, 65000, 61040, 58060, 55680, 53720, 52070, 50640]

/-- Definitional formula for `sec5CapillaryTableValues`. -/
theorem sec5CapillaryTableValues_def :
    sec5CapillaryTableValues =
      ![105700, 80340, 70710, 65000, 61040, 58060, 55680, 53720, 52070, 50640] := rfl

/-- The Appendix B capillary table knots `sec5CapillaryTableKnots` are strictly increasing. -/
theorem strictMono_sec5CapillaryTableKnots : StrictMono sec5CapillaryTableKnots := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  dsimp [sec5CapillaryTableKnots]
  linarith

/-- Clamped $C^2$ cubic spline interpolant of Appendix B Table `\ref{tab:capData}` with
endpoint slopes `df₀` and `dfN`. -/
def sec5CapillarySpline (df₀ dfN : ℝ) : ℝ → ℝ :=
  NumericalAnalysis.clampedCubicSpline sec5CapillaryTableKnots sec5CapillaryTableValues df₀ dfN

/-- Definitional formula for `sec5CapillarySpline`. -/
theorem sec5CapillarySpline_def (df₀ dfN : ℝ) :
    sec5CapillarySpline df₀ dfN =
      NumericalAnalysis.clampedCubicSpline
        sec5CapillaryTableKnots sec5CapillaryTableValues df₀ dfN := rfl

/-- `sec5CapillarySpline df₀ dfN` is globally $C^2$ on $\mathbb{R}$. -/
theorem contDiff_two_sec5CapillarySpline (df₀ dfN : ℝ) :
    ContDiff ℝ 2 (sec5CapillarySpline df₀ dfN) :=
  NumericalAnalysis.contDiff_two_clampedCubicSpline (by decide)
    strictMono_sec5CapillaryTableKnots sec5CapillaryTableValues df₀ dfN

/-- `sec5CapillarySpline df₀ dfN` interpolates every node of Appendix B Table `\ref{tab:capData}`.
-/
@[simp, grind =]
theorem sec5CapillarySpline_node (df₀ dfN : ℝ) (k : Fin 10) :
    sec5CapillarySpline df₀ dfN (sec5CapillaryTableKnots k) = sec5CapillaryTableValues k :=
  NumericalAnalysis.clampedCubicSpline_node (by decide)
    strictMono_sec5CapillaryTableKnots sec5CapillaryTableValues df₀ dfN k

/-- `sec5CapillarySpline df₀ dfN` is bounded on $[0, 1]$ for any endpoint slopes `df₀, dfN`. -/
theorem exists_bound_on_Icc_sec5CapillarySpline (df₀ dfN : ℝ) :
    ∃ M : ℝ, ∀ S ∈ Icc 0 1, |sec5CapillarySpline df₀ dfN S| ≤ M :=
  exists_bound_on_Icc_of_contDiffOn (contDiff_two_sec5CapillarySpline df₀ dfN).contDiffOn

/-- No choice of endpoint slopes allows `sec5CapillarySpline df₀ dfN` to agree with the singular
analytical curve `sec5CapillaryTableLaw` on $(0, 1]$. -/
theorem not_eqOn_sec5CapillarySpline_tableLaw (df₀ dfN : ℝ) :
    ¬ EqOn (sec5CapillarySpline df₀ dfN) sec5CapillaryTableLaw (Ioc 0 1) := fun heq ↦
  not_exists_contDiffOn_eqOn_brooksCoreyCapillary (by norm_num) (by norm_num)
    ⟨sec5CapillarySpline df₀ dfN, (contDiff_two_sec5CapillarySpline df₀ dfN).contDiffOn, heq⟩

end BrooksCorey

/-! ### 5. Unsteady d-dimensional two-phase two-component Darcy flow witness -/

section UnsteadyWitness

private def twoPhaseDepth {d : ℕ} (i₀ : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x i₀

private def twoPhaseDensity {d : ℕ} : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _, _ => 2
  | 1, _, _ => 1

private def twoPhaseSaturation {d : ℕ} : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, t, _ => (1 + t) / 4
  | 1, t, _ => (3 - t) / 4

private def twoPhaseComposition {d : ℕ} :
    Fin 2 → Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, 0, _, _ => 3 / 4
  | 1, 0, _, _ => 1 / 4
  | 0, 1, _, _ => 1 / 4
  | 1, 1, _, _ => 3 / 4

private def twoPhasePressure {d : ℕ} (i₀ : Fin d) (l : Fin 2) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ‖x‖ ^ 2 + (twoPhaseDensity l 0 x * 1) * twoPhaseDepth i₀ x

private def twoPhaseVelocity {d : ℕ} (i₀ : Fin d) (l : Fin 2) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  darcyVelocity 1 (brooksCoreyRelPerm 1 2 (twoPhaseSaturation l t x)) 1
    (twoPhasePressure i₀ l t) (twoPhaseDensity l t x) 1 (twoPhaseDepth i₀) x

private def twoPhaseSource (d : ℕ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, t, _ => (1 / 16 : ℝ) + (d : ℝ) * ((1 + t) / 4) ^ 2
  | 1, t, _ => -(1 / 16 : ℝ) + (d : ℝ) * ((3 - t) / 4) ^ 2

private lemma gradient_twoPhaseDepth {d : ℕ} (i₀ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (twoPhaseDepth i₀) x = EuclideanSpace.single i₀ 1 := by
  have hd : HasFDerivAt (twoPhaseDepth i₀) (EuclideanSpace.proj (𝕜 := ℝ) i₀) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
  rw [gradient, hd.fderiv]
  refine ext_inner_right ℝ fun y ↦ ?_
  simp [EuclideanSpace.inner_single_left]

private lemma gradient_twoPhasePressure {d : ℕ} (i₀ : Fin d) (l : Fin 2) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (twoPhasePressure i₀ l t) x =
      -x + (twoPhaseDensity l t x * 1) • gradient (twoPhaseDepth i₀) x := by
  have hf : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2 + 0)
      ((-1 : ℝ) • x) x := by
    simpa only [neg_div] using TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) 0 x
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      (twoPhaseDensity l 0 y * 1) * twoPhaseDepth i₀ y)
      ((twoPhaseDensity l t x * 1) • gradient (twoPhaseDepth i₀) x) x := by
    have hc : twoPhaseDensity (d := d) l 0 = fun _ ↦ twoPhaseDensity (d := d) l t x := by
      fin_cases l <;> rfl
    have hd : HasFDerivAt (twoPhaseDepth i₀)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (twoPhaseDepth i₀) x))
        x := by
      have hproj : HasFDerivAt (twoPhaseDepth i₀) (EuclideanSpace.proj (𝕜 := ℝ) i₀) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
      rw [gradient, hproj.fderiv, LinearIsometryEquiv.apply_symm_apply]
      exact hproj
    rw [hc, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hd.const_mul (twoPhaseDensity l t x * 1)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2 + 0) +
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (twoPhaseDensity l 0 y * 1) * twoPhaseDepth i₀ y) =
      twoPhasePressure i₀ l t := by
    ext y
    simp [twoPhasePressure]
  have hgrad := TauCeti.gradient_add hf.differentiableAt hg.differentiableAt
  rw [hfun] at hgrad
  rw [hgrad, hf.gradient, hg.gradient, neg_one_smul]

private lemma twoPhaseVelocity_eq {d : ℕ} (i₀ : Fin d) (l : Fin 2) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoPhaseVelocity i₀ l t x = (twoPhaseSaturation l t x ^ 2) • x := by
  rw [twoPhaseVelocity, darcyVelocity_def, phasePotentialGrad_def, gradient_twoPhasePressure]
  simp [brooksCoreyRelPerm_def, phaseMobility_def]

private lemma pointwiseDiv_smul_id {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ a • y) x = (d : ℝ) * a := by
  rw [TauCeti.PDE.pointwiseDiv_apply]
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ a • y) x =
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    (hasFDerivAt_id x).const_smul a |>.fderiv
  rw [hf]
  have hlin : ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      a • LinearMap.id := by
    ext y
    simp
  rw [hlin, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
  simp [smul_eq_mul, mul_comm]

private lemma twoPhase_hasDerivAt_acc {d : ℕ} (c : Fin 2) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ componentAccumulation Finset.univ
      (fun l ↦ twoPhaseComposition c l τ x) (fun l ↦ twoPhaseDensity l τ x)
      (fun l ↦ twoPhaseSaturation l τ x))
      (twoPhaseComposition c 0 t x * 2 * (1 / 4) +
        twoPhaseComposition c 1 t x * 1 * (-1 / 4)) t := by
  have hderiv_S0 : HasDerivAt (fun τ ↦ twoPhaseSaturation (d := d) 0 τ x) (1 / 4) t := by
    simpa [twoPhaseSaturation] using ((hasDerivAt_id t).const_add (1 : ℝ)).div_const (4 : ℝ)
  have hderiv_S1 : HasDerivAt (fun τ ↦ twoPhaseSaturation (d := d) 1 τ x) (-1 / 4) t := by
    simpa [twoPhaseSaturation, neg_div] using
      ((hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)).div_const (4 : ℝ)
  have hacc_fun : (fun τ ↦ componentAccumulation Finset.univ
      (fun l ↦ twoPhaseComposition c l τ x) (fun l ↦ twoPhaseDensity l τ x)
      (fun l ↦ twoPhaseSaturation l τ x)) =
      fun τ ↦ twoPhaseComposition c 0 t x * 2 * twoPhaseSaturation 0 τ x +
        twoPhaseComposition c 1 t x * 1 * twoPhaseSaturation 1 τ x := by
    ext τ
    fin_cases c <;> simp [componentAccumulation_def, Fin.sum_univ_two, twoPhaseDensity,
      twoPhaseComposition]
  rw [hacc_fun]
  exact (hderiv_S0.const_mul _).add (hderiv_S1.const_mul _)

private lemma twoPhase_isCompositionalMassConservationOn {d : ℕ} (i₀ : Fin d) :
    IsCompositionalMassConservationOn Finset.univ Finset.univ
      (fun _ ↦ (1 / 4 : ℝ)) twoPhaseComposition twoPhaseDensity twoPhaseSaturation
      (twoPhaseVelocity i₀) (twoPhaseSource d) (Ioo 0 1) univ := by
  intro t _ x _ c _
  have hacc_deriv := twoPhase_hasDerivAt_acc c t x
  have hflux_fun : (fun y ↦ componentAdvectiveFlux Finset.univ
      (fun l ↦ twoPhaseComposition c l t y) (fun l ↦ twoPhaseDensity l t y)
      (fun l ↦ twoPhaseVelocity i₀ l t y)) =
      fun y ↦ (twoPhaseComposition c 0 t x * 2 * twoPhaseSaturation (d := d) 0 t x ^ 2 +
        twoPhaseComposition c 1 t x * 1 * twoPhaseSaturation (d := d) 1 t x ^ 2) • y := by
    funext y
    simp only [componentAdvectiveFlux_def, Fin.sum_univ_two, twoPhaseVelocity_eq, smul_smul,
      ← add_smul]
    fin_cases c <;> simp [twoPhaseComposition, twoPhaseDensity, twoPhaseSaturation]
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ componentAdvectiveFlux Finset.univ
      (fun l ↦ twoPhaseComposition c l t y) (fun l ↦ twoPhaseDensity l t y)
      (fun l ↦ twoPhaseVelocity i₀ l t y)) x := by
    rw [hflux_fun]
    exact (differentiableAt_id (𝕜 := ℝ) (x := x)).const_smul (_ : ℝ)
  refine ⟨hacc_deriv.differentiableAt, hflux_diff, ?_⟩
  rw [hacc_deriv.deriv, hflux_fun, pointwiseDiv_smul_id]
  fin_cases c <;> simp [componentSourceDensity_def, Fin.sum_univ_two, twoPhaseComposition,
    twoPhaseDensity, twoPhaseSource, twoPhaseSaturation] <;> ring

/-- Non-degenerate unsteady $d$-dimensional ($d \ge 1$) two-phase, two-component Darcy flow
witness on $(0, 1) \times \mathbb{R}^d$ jointly satisfying saturation closure, composition
closure, isotropic Darcy's law with quadratic Brooks–Corey relative permeability, compositional
mass conservation, and total mass conservation, with strictly nonzero accumulation rates and total
mass flux divergence. -/
theorem twoPhase_darcy_conservation_witness (d : ℕ) (hd : 1 ≤ d) :
    ∃ (phases comps : Finset (Fin 2))
      (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (xComp : Fin 2 → Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (ρ S pL qSurf : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
        IsSaturationClosure phases (fun l ↦ S l t x)) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∀ l ∈ phases,
        IsCompositionClosure comps (fun c ↦ xComp c l t x)) ∧
      (∀ l ∈ phases, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
        u l t x = darcyVelocity 1 (brooksCoreyRelPerm 1 2 (S l t x)) 1
          (pL l t) (ρ l t x) 1 z x) ∧
      IsCompositionalMassConservationOn comps phases φ xComp ρ S u qSurf (Ioo 0 1) univ ∧
      IsTotalMassConservationOn phases φ ρ S u qSurf (Ioo 0 1) univ ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
        (∀ c ∈ comps, deriv (fun τ ↦ componentAccumulation phases
          (fun l ↦ xComp c l τ x) (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ≠ 0) ∧
        deriv (fun τ ↦ totalFluidDensity phases (fun l ↦ ρ l τ x) (fun l ↦ S l τ x)) t ≠ 0 ∧
        TauCeti.PDE.pointwiseDiv (fun y ↦ continuousTotalMassFlux phases
          (fun l ↦ ρ l t y) (fun l ↦ u l t y)) x ≠ 0) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨Finset.univ, Finset.univ, (fun _ ↦ (1 / 4 : ℝ)), twoPhaseComposition,
    twoPhaseDensity, twoPhaseSaturation, twoPhasePressure i₀, twoPhaseSource d,
    twoPhaseVelocity i₀, twoPhaseDepth i₀, ?_, ?_, ?_,
    twoPhase_isCompositionalMassConservationOn i₀, ?_, ?_⟩
  · intro t ht x
    refine ⟨fun l _ ↦ ?_, ?_⟩
    · fin_cases l <;> dsimp [twoPhaseSaturation] <;> linarith [ht.1, ht.2]
    · simp [Fin.sum_univ_two, twoPhaseSaturation]
      ring
  · intro t x l _
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · fin_cases l <;> fin_cases c <;> dsimp [twoPhaseComposition] <;> norm_num
    · fin_cases l <;> simp [Fin.sum_univ_two, twoPhaseComposition] <;> norm_num
  · intro l _ t x
    rfl
  · exact (twoPhase_isCompositionalMassConservationOn i₀).isTotalMassConservationOn
      isOpen_Ioo isOpen_univ fun t _ x _ l _ ↦ by
        fin_cases l <;> simp [Fin.sum_univ_two, twoPhaseComposition] <;> norm_num
  · intro t ht x
    have hrho_fun : (fun τ ↦ totalFluidDensity Finset.univ
        (fun l ↦ twoPhaseDensity l τ x) (fun l ↦ twoPhaseSaturation l τ x)) =
        fun τ ↦ (5 + τ) / 4 := by
      ext τ
      simp [totalFluidDensity_def, Fin.sum_univ_two, twoPhaseDensity, twoPhaseSaturation]
      ring
    have hrho_deriv : HasDerivAt (fun τ ↦ totalFluidDensity Finset.univ
        (fun l ↦ twoPhaseDensity l τ x) (fun l ↦ twoPhaseSaturation l τ x)) (1 / 4) t := by
      rw [hrho_fun]
      simpa using ((hasDerivAt_const t (5 : ℝ)).add (hasDerivAt_id t)).div_const (4 : ℝ)
    have hflux_fun : (fun y ↦ continuousTotalMassFlux Finset.univ
        (fun l ↦ twoPhaseDensity l t y) (fun l ↦ twoPhaseVelocity i₀ l t y)) =
        fun y ↦ (2 * twoPhaseSaturation (d := d) 0 t x ^ 2 +
          1 * twoPhaseSaturation (d := d) 1 t x ^ 2) • y := by
      funext y
      simp only [continuousTotalMassFlux_def, Fin.sum_univ_two, twoPhaseVelocity_eq, smul_smul,
        ← add_smul]
      simp [twoPhaseDensity, twoPhaseSaturation]
    refine ⟨fun c _ ↦ ?_, by rw [hrho_deriv.deriv]; norm_num, ?_⟩
    · rw [(twoPhase_hasDerivAt_acc c t x).deriv]
      fin_cases c <;> norm_num [twoPhaseComposition]
    · rw [hflux_fun, pointwiseDiv_smul_id]
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hS0 : 0 < twoPhaseSaturation (d := d) 0 t x := by
        dsimp [twoPhaseSaturation]; linarith [ht.1]
      have hpos : 0 < (d : ℝ) * (2 * twoPhaseSaturation (d := d) 0 t x ^ 2 +
          1 * twoPhaseSaturation (d := d) 1 t x ^ 2) := by
        positivity
      exact hpos.ne'

end UnsteadyWitness

end Papers.arxiv_2106_03317

end
