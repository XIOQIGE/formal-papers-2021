module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01141.TransportModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Low-Order Hierarchy of Equations: LOYM, LOQD, Modified LOYM, and Prolongation

Formalization of Section 2 of Dmitriy Y. Anistratov, *Multilevel Iteration Method for Binary
Stochastic Transport Problems*, arXiv:2104.01141, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01141.LOYMClosureFactors`, `PartialScalarFluxes`: half-range
  linear-fractional closure factors $(C_\ell^\pm, E_\ell^\pm)$, partial scalar fluxes
  $(\phi_\ell^+, \phi_\ell^-)$, and derived material moments.
* `Papers.arxiv_2104_01141.IsLOYMSolution`, `IsBSMTransportSolution.isLOYMSolution`: classical
  low-order Yvon–Mertens (LOYM) equations for material partial scalar fluxes and their exact
  projection derivation from the binary stochastic transport problem.
* `Papers.arxiv_2104_01141.effSigmaA`, `effSigmaT`, `effEta`, `effE`, `effCPlus`, `effCNeg`,
  `IsLOQDSolution`: low-order quasidiffusion (LOQD) equations for total ensemble-averaged scalar
  flux and current, exact projection from LOYM (`IsLOYMSolution.toLOQDSolution`) and directly from
  transport (`IsBSMTransportSolution.isLOQDSolution`), and Gol'din boundary conditions.
* `Papers.arxiv_2104_01141.effEPlus`, `effENeg`, `IsModifiedLOYMSolution`: augmented and
  decoupled modified LOYM equations (`loym0_iff_augmented0`, `loym1_iff_augmented1`,
  `isLOYMSolution_iff_forall_isModifiedLOYMSolution`).
* `Papers.arxiv_2104_01141.effBetaPlus`, `effBetaNeg`, `effGammaPlus`, `effGammaNeg`,
  `effTildeCPlus`, `effTildeCNeg`, `prolongPhiPos`, `prolongPhiNeg`, `prolongJPos`,
  `prolongJNeg`: prolongation operators mapping $(\langle\phi\rangle, \langle J\rangle)$ to
  $(\langle\phi^\pm\rangle, \langle J^\pm\rangle)$, denominator separation, and exact recovery
  theorems (`prolongPhiPos_consistent`, `prolongPhiNeg_consistent`, `prolongJPos_consistent`,
  `prolongJNeg_consistent`).
* Non-vacuity instantiations on the exact transport solutions `linearAnisotropicWitness_isSolution`
  and `heterogeneousAbsorberWitness_isSolution`.

## Source correspondence

* Section 2 (Eqs. (7a)–(7b), (11)): `LOYMClosureFactors`, `PartialScalarFluxes`, `IsLOYMSolution`,
  `IsBSMTransportSolution.isLOYMSolution`.
* Section 2 (Eqs. (13a)–(14b)): `effSigmaA`, `effSigmaT`, `effEta`, `effE`,
  `effCPlus`, `effCNeg`, `IsLOQDSolution`, `IsLOYMSolution.toLOQDSolution`,
  `IsBSMTransportSolution.isLOQDSolution`.
* Section 2 (Eqs. (18a)–(22b)): `effEPlus`, `effENeg`, `loym0_iff_augmented0`,
  `loym1_iff_augmented1`, `IsModifiedLOYMSolution`,
  `isLOYMSolution_iff_forall_isModifiedLOYMSolution`.
* Section 2 (Eq. (23)): `effBetaPlus`, `effBetaNeg`, `effGammaPlus`, `effGammaNeg`,
  `effTildeCPlus`, `effTildeCNeg`, `prolongPhiPos`, `prolongPhiNeg`, `prolongJPos`,
  `prolongJNeg`, and exact consistency theorems.

## Formalization notes

* Augmented first-moment LOYM equation (Eq. (18b) in arXiv:2104.01141v1): the
  summand inside $\sum_{\ell''=1}^2$ is written with $p_{\ell'}$ rather than the dummy summation
  index $p_{\ell''}$ (cf. Eq. (21), where $p_{\ell''}$ appears). On an exact
  anisotropic transport solution with $\lambda_1 \neq \lambda_2$, the literal $p_{\ell'}$ form
  fails (`eq18b_index_typo_counterexample`), whereas the intended $p_{\ell''}$ form is algebraically
  equivalent to Eq. (7b) (`loym1_iff_augmented1`).
* Prolongation formulas (Eq. (23) in arXiv:2104.01141v1): with $\langle\!\langle
  \tilde C^\pm \rangle\!\rangle$ defined via $C_\ell^\pm$ (Eq. (25)), Eq. (23) writes $\langle J
  \rangle - \langle\!\langle \tilde C^\pm \rangle\!\rangle \langle\phi\rangle$ instead of $\langle
  J \rangle - \langle\!\langle \tilde C^\mp \rangle\!\rangle \langle\phi\rangle$. Because $J_\ell
  = (C_\ell^\pm - C_\ell^\mp) \phi_\ell^\pm + C_\ell^\mp (\phi_\ell^+ + \phi_\ell^-)$, the
  printed same-sign factor yields negative $\langle \phi^+ \rangle$ on the positive exact
  solution `linearAnisotropicWitness_isSolution` (`eq23_tildeC_superscript_typo_counterexample`),
  while the opposite-sign pairing recovers $\langle \phi^\pm \rangle$ and $\langle J^\pm \rangle$
  identically (`prolongPhiPos_consistent`, `prolongPhiNeg_consistent`, `prolongJPos_consistent`,
  `prolongJNeg_consistent`).
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology

/-! ### LOYM Closure Factors and Partial Scalar Fluxes -/

/-- Spatial fields of half-range linear-fractional closure factors
$(C_\ell^+(x), C_\ell^-(x), E_\ell^+(x), E_\ell^-(x))$ for a binary stochastic mixture. -/
@[ext]
structure LOYMClosureFactors where
  /-- Positive half-range current factor $C_\ell^+(x)$. -/
  cPlus : BinaryMaterial → ℝ → ℝ
  /-- Negative half-range current factor $C_\ell^-(x)$. -/
  cNeg : BinaryMaterial → ℝ → ℝ
  /-- Positive half-range Eddington factor $E_\ell^+(x)$. -/
  ePlus : BinaryMaterial → ℝ → ℝ
  /-- Negative half-range Eddington factor $E_\ell^-(x)$. -/
  eNeg : BinaryMaterial → ℝ → ℝ

namespace LOYMClosureFactors

/-- Exact linear-fractional closure factors induced by an angular flux field $\psi_\ell(x, \mu)$.
-/
noncomputable def ofAngularFlux (ψ : BinaryMaterial → ℝ → ℝ → ℝ) : LOYMClosureFactors where
  cPlus ℓ x := factorCPlus (ψ ℓ x)
  cNeg ℓ x := factorCNeg (ψ ℓ x)
  ePlus ℓ x := factorEPlus (ψ ℓ x)
  eNeg ℓ x := factorENeg (ψ ℓ x)

@[simp] lemma ofAngularFlux_cPlus (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).cPlus ℓ x = factorCPlus (ψ ℓ x) := rfl
@[simp] lemma ofAngularFlux_cNeg (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).cNeg ℓ x = factorCNeg (ψ ℓ x) := rfl
@[simp] lemma ofAngularFlux_ePlus (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).ePlus ℓ x = factorEPlus (ψ ℓ x) := rfl
@[simp] lemma ofAngularFlux_eNeg (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).eNeg ℓ x = factorENeg (ψ ℓ x) := rfl

/-- Constant closure factors $(C_\ell^\pm = \pm 1/2, E_\ell^\pm = 1/3)$ corresponding to
angularly isotropic fluxes. -/
noncomputable def isotropic : LOYMClosureFactors where
  cPlus _ _ := 1 / 2
  cNeg _ _ := -(1 / 2)
  ePlus _ _ := 1 / 3
  eNeg _ _ := 1 / 3

@[simp] lemma isotropic_cPlus (ℓ : BinaryMaterial) (x : ℝ) : isotropic.cPlus ℓ x = 1 / 2 := rfl
@[simp] lemma isotropic_cNeg (ℓ : BinaryMaterial) (x : ℝ) : isotropic.cNeg ℓ x = -(1 / 2) := rfl
@[simp] lemma isotropic_ePlus (ℓ : BinaryMaterial) (x : ℝ) : isotropic.ePlus ℓ x = 1 / 3 := rfl
@[simp] lemma isotropic_eNeg (ℓ : BinaryMaterial) (x : ℝ) : isotropic.eNeg ℓ x = 1 / 3 := rfl

end LOYMClosureFactors

/-- Spatial fields of half-range partial scalar fluxes $(\phi_\ell^+(x), \phi_\ell^-(x))$ for a
binary stochastic mixture. -/
@[ext]
structure PartialScalarFluxes where
  /-- Positive half-range partial scalar flux $\phi_\ell^+(x)$. -/
  pos : BinaryMaterial → ℝ → ℝ
  /-- Negative half-range partial scalar flux $\phi_\ell^-(x)$. -/
  neg : BinaryMaterial → ℝ → ℝ

namespace PartialScalarFluxes

/-- Half-range partial scalar fluxes induced by an angular flux field $\psi_\ell(x, \mu)$. -/
noncomputable def ofAngularFlux (ψ : BinaryMaterial → ℝ → ℝ → ℝ) : PartialScalarFluxes where
  pos ℓ x := partialFluxPos (ψ ℓ x)
  neg ℓ x := partialFluxNeg (ψ ℓ x)

@[simp] lemma ofAngularFlux_pos (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).pos ℓ x = partialFluxPos (ψ ℓ x) := rfl
@[simp] lemma ofAngularFlux_neg (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (ofAngularFlux ψ).neg ℓ x = partialFluxNeg (ψ ℓ x) := rfl

/-- Reconstructed material scalar flux $\phi_\ell(x) = \phi_\ell^+(x) + \phi_\ell^-(x)$. -/
def scalarFlux (Φ : PartialScalarFluxes) (ℓ : BinaryMaterial) (x : ℝ) : ℝ :=
  Φ.pos ℓ x + Φ.neg ℓ x

/-- Reconstructed material current $J_\ell(x) = C_\ell^+(x)\phi_\ell^+(x) +
C_\ell^-(x)\phi_\ell^-(x)$. -/
def current (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial) (x : ℝ) :
    ℝ :=
  cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x

/-- Reconstructed material second angular moment $K_\ell(x) = E_\ell^+(x)\phi_\ell^+(x) +
E_\ell^-(x)\phi_\ell^-(x)$. -/
def secondMoment (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) : ℝ :=
  cf.ePlus ℓ x * Φ.pos ℓ x + cf.eNeg ℓ x * Φ.neg ℓ x

/-- Reconstructed $|\mu|$-weighted moment $J_\ell^+(x) - J_\ell^-(x) =
C_\ell^+(x)\phi_\ell^+(x) - C_\ell^-(x)\phi_\ell^-(x)$. -/
def absFirstMoment (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) : ℝ :=
  cf.cPlus ℓ x * Φ.pos ℓ x - cf.cNeg ℓ x * Φ.neg ℓ x

/-- Reconstructed $\mu|\mu|$-weighted moment $K_\ell^+(x) - K_\ell^-(x) =
E_\ell^+(x)\phi_\ell^+(x) - E_\ell^-(x)\phi_\ell^-(x)$. -/
def absSecondMoment (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) : ℝ :=
  cf.ePlus ℓ x * Φ.pos ℓ x - cf.eNeg ℓ x * Φ.neg ℓ x

lemma scalarFlux_def (Φ : PartialScalarFluxes) (ℓ : BinaryMaterial) (x : ℝ) :
    Φ.scalarFlux ℓ x = Φ.pos ℓ x + Φ.neg ℓ x := rfl
lemma current_def (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) : Φ.current cf ℓ x = cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x := rfl
lemma secondMoment_def (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) : Φ.secondMoment cf ℓ x = cf.ePlus ℓ x * Φ.pos ℓ x + cf.eNeg ℓ x * Φ.neg ℓ x := rfl
lemma absFirstMoment_def (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors) (ℓ : BinaryMaterial)
    (x : ℝ) :
    Φ.absFirstMoment cf ℓ x = cf.cPlus ℓ x * Φ.pos ℓ x - cf.cNeg ℓ x * Φ.neg ℓ x := rfl
lemma absSecondMoment_def (Φ : PartialScalarFluxes) (cf : LOYMClosureFactors)
    (ℓ : BinaryMaterial) (x : ℝ) :
    Φ.absSecondMoment cf ℓ x = cf.ePlus ℓ x * Φ.pos ℓ x - cf.eNeg ℓ x * Φ.neg ℓ x := rfl
lemma scalarFlux_ofAngularFlux {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1) :
    (ofAngularFlux ψ).scalarFlux ℓ x = scalarFluxMoment (ψ ℓ x) := by
  rw [scalarFlux_def, ofAngularFlux_pos, ofAngularFlux_neg, ← scalarFluxMoment_eq_add_partials hint]
lemma current_ofAngularFlux {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1)
    (hpos : partialFluxPos (ψ ℓ x) ≠ 0) (hneg : partialFluxNeg (ψ ℓ x) ≠ 0) :
    (ofAngularFlux ψ).current (.ofAngularFlux ψ) ℓ x = currentMoment (ψ ℓ x) := by
  rw [current_def, LOYMClosureFactors.ofAngularFlux_cPlus, LOYMClosureFactors.ofAngularFlux_cNeg,
    ofAngularFlux_pos, ofAngularFlux_neg, ← partialCurrentPos_eq_factorCPlus_mul hpos,
    ← partialCurrentNeg_eq_factorCNeg_mul hneg, ← currentMoment_eq_add_partials hint]
lemma secondMoment_ofAngularFlux {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1)
    (hpos : partialFluxPos (ψ ℓ x) ≠ 0) (hneg : partialFluxNeg (ψ ℓ x) ≠ 0) :
    (ofAngularFlux ψ).secondMoment (.ofAngularFlux ψ) ℓ x =
      Papers.arxiv_2104_01141.secondMoment (ψ ℓ x) := by
  rw [secondMoment_def, LOYMClosureFactors.ofAngularFlux_ePlus,
    LOYMClosureFactors.ofAngularFlux_eNeg, ofAngularFlux_pos, ofAngularFlux_neg,
    ← partialSecondMomentPos_eq_factorEPlus_mul hpos,
    ← partialSecondMomentNeg_eq_factorENeg_mul hneg, ← secondMoment_eq_add_partials hint]
lemma absFirstMoment_ofAngularFlux {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1)
    (hpos : partialFluxPos (ψ ℓ x) ≠ 0) (hneg : partialFluxNeg (ψ ℓ x) ≠ 0) :
    (ofAngularFlux ψ).absFirstMoment (.ofAngularFlux ψ) ℓ x =
      Papers.arxiv_2104_01141.absFirstMoment (ψ ℓ x) := by
  rw [absFirstMoment_def, LOYMClosureFactors.ofAngularFlux_cPlus,
    LOYMClosureFactors.ofAngularFlux_cNeg, ofAngularFlux_pos, ofAngularFlux_neg,
    ← partialCurrentPos_eq_factorCPlus_mul hpos, ← partialCurrentNeg_eq_factorCNeg_mul hneg,
    ← absFirstMoment_eq_sub_partialCurrents hint]
lemma absSecondMoment_ofAngularFlux {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1)
    (hpos : partialFluxPos (ψ ℓ x) ≠ 0) (hneg : partialFluxNeg (ψ ℓ x) ≠ 0) :
    (ofAngularFlux ψ).absSecondMoment (.ofAngularFlux ψ) ℓ x =
      Papers.arxiv_2104_01141.absSecondMoment (ψ ℓ x) := by
  rw [absSecondMoment_def, LOYMClosureFactors.ofAngularFlux_ePlus,
    LOYMClosureFactors.ofAngularFlux_eNeg, ofAngularFlux_pos, ofAngularFlux_neg,
    ← partialSecondMomentPos_eq_factorEPlus_mul hpos,
    ← partialSecondMomentNeg_eq_factorENeg_mul hneg,
    ← absSecondMoment_eq_sub_partialSecondMoments hint]

end PartialScalarFluxes

/-! ### Low-Order Yvon–Mertens (LOYM) Equations -/

/-- Classical solution predicate for the coupled low-order Yvon–Mertens (LOYM) equations for
material partial scalar fluxes $(\phi_\ell^+, \phi_\ell^-)$ with closure factors `cf` and boundary
conditions `bc`. -/
structure IsLOYMSolution (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) : Prop where
  /-- Interior differentiability of $p_\ell (C_\ell^+ \phi_\ell^+ + C_\ell^- \phi_\ell^-)$. -/
  diff_current : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y => M.prob ℓ * (cf.cPlus ℓ y * Φ.pos ℓ y + cf.cNeg ℓ y * Φ.neg ℓ y)) x
  /-- Interior differentiability of $p_\ell (E_\ell^+ \phi_\ell^+ + E_\ell^- \phi_\ell^-)$. -/
  diff_second : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y => M.prob ℓ * (cf.ePlus ℓ y * Φ.pos ℓ y + cf.eNeg ℓ y * Φ.neg ℓ y)) x
  /-- Zeroth-moment LOYM balance equation on $(0, X)$. -/
  loym0 : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y => M.prob ℓ * (cf.cPlus ℓ y * Φ.pos ℓ y + cf.cNeg ℓ y * Φ.neg ℓ y)) x +
      (M.sigmaA ℓ + cf.cPlus ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.pos ℓ x +
      (M.sigmaA ℓ - cf.cNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.neg ℓ x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.cPlus ℓ.other x * Φ.pos ℓ.other x - cf.cNeg ℓ.other x * Φ.neg ℓ.other x) +
        M.prob ℓ * q ℓ x
  /-- First-moment LOYM balance equation on $(0, X)$. -/
  loym1 : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y => M.prob ℓ * (cf.ePlus ℓ y * Φ.pos ℓ y + cf.eNeg ℓ y * Φ.neg ℓ y)) x +
      (M.sigmaT ℓ * cf.cPlus ℓ x + cf.ePlus ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.pos ℓ x +
      (M.sigmaT ℓ * cf.cNeg ℓ x - cf.eNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.neg ℓ x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.ePlus ℓ.other x * Φ.pos ℓ.other x - cf.eNeg ℓ.other x * Φ.neg ℓ.other x)
  /-- Left boundary condition $\phi_\ell^+(0) = \phi_\ell^{in,+}$. -/
  bc_left : ∀ ℓ, Φ.pos ℓ 0 = bc.phiInPos ℓ
  /-- Right boundary condition $\phi_\ell^-(X) = \phi_\ell^{in,-}$. -/
  bc_right : ∀ ℓ, Φ.neg ℓ M.slabWidth = bc.phiInNeg ℓ

private lemma IsBSMTransportSolution.hasDerivWithinAt_weightedMoment {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (-1) 1)) {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    HasDerivWithinAt (fun y => M.prob ℓ * ∫ μ in (-1 : ℝ)..1, w μ * ψ ℓ y μ)
      (∫ μ in (-1 : ℝ)..1, w μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x)
      (Icc 0 M.slabWidth) x := by
  have hd := (hsol.hasDerivWithinAt_weighted_integral ℓ (a := -1) (b := 1)
    (w := w) le_rfl (by norm_num) le_rfl hw hx).const_mul (M.prob ℓ)
  refine hd.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun μ _ => ?_)
  rw [deriv_const_mul_field]; ring

private lemma IsBSMTransportSolution.integral_transport_eq_zeroMoment {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {x : ℝ}
    (hx : x ∈ Icc 0 M.slabWidth) :
    (∫ μ in (-1 : ℝ)..1, μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) +
      M.sigmaA ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
      (M.prob ℓ / M.chordLength ℓ) * absFirstMoment (ψ ℓ x) =
      (M.prob ℓ.other / M.chordLength ℓ.other) * absFirstMoment (ψ ℓ.other x) +
        M.prob ℓ * q ℓ x := by
  have hflux := hsol.intervalIntegrable_flux ℓ hx
  have hflux_other := hsol.intervalIntegrable_flux ℓ.other hx
  have h1 : IntervalIntegrable (fun μ => μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) volume (-1) 1 :=
    (show (fun μ => μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) = fun μ =>
        M.prob ℓ * (μ * deriv (fun y => ψ ℓ y μ) x) from funext fun μ => by
      rw [deriv_const_mul_field]; ring) ▸
      (intervalIntegrable_mul_id (hsol.intervalIntegrable_deriv_x ℓ hx)).const_mul _
  have hb : IntervalIntegrable
      (fun μ => (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ) volume (-1) 1 :=
    (show (fun μ => (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ) = fun μ =>
        (M.prob ℓ.other / M.chordLength ℓ.other) * (|μ| * ψ ℓ.other x μ) from
        funext fun μ => by ring) ▸ (intervalIntegrable_mul_abs hflux_other).const_mul _
  have hc : IntervalIntegrable (fun μ => (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ)
      volume (-1) 1 :=
    (show (fun μ => (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ) = fun μ =>
        (M.prob ℓ / M.chordLength ℓ) * (|μ| * ψ ℓ x μ) from
        funext fun μ => by ring) ▸ (intervalIntegrable_mul_abs hflux).const_mul _
  have heq : (∫ μ in (-1 : ℝ)..1,
      (μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x + M.sigmaT ℓ * M.prob ℓ * ψ ℓ x μ)) =
      (∫ μ in (-1 : ℝ)..1, ((1 / 2 : ℝ) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
        (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ -
        (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ + (1 / 2 : ℝ) * M.prob ℓ * q ℓ x)) :=
    intervalIntegral.integral_congr fun μ hμ =>
      hsol.transport_eq ℓ x hx μ (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ)
  rw [intervalIntegral.integral_add h1 (hflux.const_mul _), intervalIntegral.integral_const_mul,
    scalarFluxMoment_def, intervalIntegral.integral_add
      ((continuousOn_const.intervalIntegrable.add hb).sub hc) continuousOn_const.intervalIntegrable,
    intervalIntegral.integral_sub (continuousOn_const.intervalIntegrable.add hb) hc,
    intervalIntegral.integral_add continuousOn_const.intervalIntegrable hb,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    at heq
  simp_rw [show ∀ μ, (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ =
      (M.prob ℓ.other / M.chordLength ℓ.other) * (|μ| * ψ ℓ.other x μ) from fun μ => by ring,
    show ∀ μ, (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ =
      (M.prob ℓ / M.chordLength ℓ) * (|μ| * ψ ℓ x μ) from fun μ => by ring] at heq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← absFirstMoment_def, ← absFirstMoment_def, M.sigmaA_def, scalarFluxMoment_def] at *; linarith

private lemma IsBSMTransportSolution.integral_transport_eq_firstMoment {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {x : ℝ}
    (hx : x ∈ Icc 0 M.slabWidth) :
    (∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) +
      M.sigmaT ℓ * M.prob ℓ * currentMoment (ψ ℓ x) +
      (M.prob ℓ / M.chordLength ℓ) * absSecondMoment (ψ ℓ x) =
      (M.prob ℓ.other / M.chordLength ℓ.other) * absSecondMoment (ψ ℓ.other x) := by
  have hflux := hsol.intervalIntegrable_flux ℓ hx
  have h1 : IntervalIntegrable (fun μ => μ ^ 2 * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x)
      volume (-1) 1 :=
    (show (fun μ => μ ^ 2 * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) = fun μ =>
        M.prob ℓ * (μ ^ 2 * deriv (fun y => ψ ℓ y μ) x) from funext fun μ => by
      rw [deriv_const_mul_field]; ring) ▸
      (intervalIntegrable_mul_sq (hsol.intervalIntegrable_deriv_x ℓ hx)).const_mul _
  have ha : IntervalIntegrable
      (fun μ : ℝ => μ * ((1 / 2 : ℝ) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x)))
      volume (-1) 1 := (continuous_id.mul continuous_const).continuousOn.intervalIntegrable
  have hd : IntervalIntegrable (fun μ : ℝ => μ * ((1 / 2 : ℝ) * M.prob ℓ * q ℓ x))
      volume (-1) 1 := (continuous_id.mul continuous_const).continuousOn.intervalIntegrable
  have hb : IntervalIntegrable (fun μ =>
      (M.prob ℓ.other / M.chordLength ℓ.other) * (μ * |μ| * ψ ℓ.other x μ)) volume (-1) 1 :=
    (intervalIntegrable_mul_abs_mul (hsol.intervalIntegrable_flux ℓ.other hx)).const_mul _
  have hc : IntervalIntegrable (fun μ => (M.prob ℓ / M.chordLength ℓ) * (μ * |μ| * ψ ℓ x μ))
      volume (-1) 1 := (intervalIntegrable_mul_abs_mul hflux).const_mul _
  have heq : (∫ μ in (-1 : ℝ)..1,
      (μ ^ 2 * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x + M.sigmaT ℓ * M.prob ℓ * (μ * ψ ℓ x μ))) =
      (∫ μ in (-1 : ℝ)..1,
      (μ * ((1 / 2 : ℝ) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x)) +
        (M.prob ℓ.other / M.chordLength ℓ.other) * (μ * |μ| * ψ ℓ.other x μ) -
        (M.prob ℓ / M.chordLength ℓ) * (μ * |μ| * ψ ℓ x μ) +
        μ * ((1 / 2 : ℝ) * M.prob ℓ * q ℓ x))) := intervalIntegral.integral_congr fun μ hμ => by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have hte := congrArg (fun z => μ * z) (hsol.transport_eq ℓ x hx μ hμ)
    linear_combination (norm := ring) hte
  rw [intervalIntegral.integral_add h1 ((intervalIntegrable_mul_id hflux).const_mul _),
    intervalIntegral.integral_const_mul, ← currentMoment_def,
    intervalIntegral.integral_add ((ha.add hb).sub hc) hd,
    intervalIntegral.integral_sub (ha.add hb) hc, intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, integral_id,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← absSecondMoment_def, ← absSecondMoment_def] at heq; linarith

/-- Projection theorem: if $\psi$ is a classical solution of the LP BSM transport problem with
nonvanishing half-range partial scalar fluxes $\phi_\ell^\pm(x) \neq 0$ on $[0, X]$, then its
half-range partial scalar fluxes and linear-fractional closure factors satisfy the coupled LOYM
equations (`IsLOYMSolution`). -/
theorem IsBSMTransportSolution.isLOYMSolution {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0)
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0) :
    IsLOYMSolution M q bc (.ofAngularFlux ψ) (.ofAngularFlux ψ) := by
  have hcur_eq : ∀ ℓ, ∀ y ∈ Icc 0 M.slabWidth,
      M.prob ℓ * ((LOYMClosureFactors.ofAngularFlux ψ).cPlus ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).pos ℓ y +
        (LOYMClosureFactors.ofAngularFlux ψ).cNeg ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).neg ℓ y) =
        M.prob ℓ * ∫ μ in (-1 : ℝ)..1, μ * ψ ℓ y μ := fun ℓ y hy => by
    rw [← PartialScalarFluxes.current_def, PartialScalarFluxes.current_ofAngularFlux
      (hsol.intervalIntegrable_flux ℓ hy) (hpos ℓ y hy) (hneg ℓ y hy), currentMoment_def]
  have hsec_eq : ∀ ℓ, ∀ y ∈ Icc 0 M.slabWidth,
      M.prob ℓ * ((LOYMClosureFactors.ofAngularFlux ψ).ePlus ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).pos ℓ y +
        (LOYMClosureFactors.ofAngularFlux ψ).eNeg ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).neg ℓ y) =
        M.prob ℓ * ∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ ℓ y μ := fun ℓ y hy => by
    rw [← PartialScalarFluxes.secondMoment_def, PartialScalarFluxes.secondMoment_ofAngularFlux
      (hsol.intervalIntegrable_flux ℓ hy) (hpos ℓ y hy) (hneg ℓ y hy), secondMoment_def]
  have hhd_cur : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
      HasDerivAt (fun y => M.prob ℓ * ((LOYMClosureFactors.ofAngularFlux ψ).cPlus ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).pos ℓ y +
        (LOYMClosureFactors.ofAngularFlux ψ).cNeg ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).neg ℓ y))
        (∫ μ in (-1 : ℝ)..1, μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) x := fun ℓ x hx =>
    (EventuallyEq.hasDerivAt_iff
      (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) (fun y hy => hcur_eq ℓ y hy))).mpr
      ((hsol.hasDerivWithinAt_weightedMoment ℓ (w := fun μ : ℝ => μ) continuousOn_id
        (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  have hhd_sec : ∀ ℓ, ∀ x ∈ Ioo 0 M.slabWidth,
      HasDerivAt (fun y => M.prob ℓ * ((LOYMClosureFactors.ofAngularFlux ψ).ePlus ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).pos ℓ y +
        (LOYMClosureFactors.ofAngularFlux ψ).eNeg ℓ y *
          (PartialScalarFluxes.ofAngularFlux ψ).neg ℓ y))
        (∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x) x := fun ℓ x hx =>
    (EventuallyEq.hasDerivAt_iff
      (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) (fun y hy => hsec_eq ℓ y hy))).mpr
      ((hsol.hasDerivWithinAt_weightedMoment ℓ (w := fun μ : ℝ => μ ^ 2) (continuousOn_id.pow 2)
        (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  refine ⟨fun ℓ x hx => (hhd_cur ℓ x hx).differentiableAt,
    fun ℓ x hx => (hhd_sec ℓ x hx).differentiableAt, ?_, ?_,
    fun ℓ => bc.partialFluxPos_eq_phiInPos (hsol.bc_left ℓ),
    fun ℓ => bc.partialFluxNeg_eq_phiInNeg (hsol.bc_right ℓ)⟩
  · intro ℓ x hx
    have hx_icc := Ioo_subset_Icc_self hx
    have h0 := hsol.integral_transport_eq_zeroMoment ℓ hx_icc
    rw [← PartialScalarFluxes.scalarFlux_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx_icc),
      PartialScalarFluxes.scalarFlux_def,
      ← PartialScalarFluxes.absFirstMoment_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx_icc)
        (hpos ℓ x hx_icc) (hneg ℓ x hx_icc), PartialScalarFluxes.absFirstMoment_def,
      ← PartialScalarFluxes.absFirstMoment_ofAngularFlux
        (hsol.intervalIntegrable_flux ℓ.other hx_icc) (hpos ℓ.other x hx_icc)
        (hneg ℓ.other x hx_icc), PartialScalarFluxes.absFirstMoment_def] at h0
    rw [(hhd_cur ℓ x hx).deriv, ← sub_eq_zero] at *; rw [← h0]; ring
  · intro ℓ x hx
    have hx_icc := Ioo_subset_Icc_self hx
    have h1 := hsol.integral_transport_eq_firstMoment ℓ hx_icc
    rw [← PartialScalarFluxes.current_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx_icc)
        (hpos ℓ x hx_icc) (hneg ℓ x hx_icc), PartialScalarFluxes.current_def,
      ← PartialScalarFluxes.absSecondMoment_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx_icc)
        (hpos ℓ x hx_icc) (hneg ℓ x hx_icc), PartialScalarFluxes.absSecondMoment_def,
      ← PartialScalarFluxes.absSecondMoment_ofAngularFlux
        (hsol.intervalIntegrable_flux ℓ.other hx_icc) (hpos ℓ.other x hx_icc)
        (hneg ℓ.other x hx_icc), PartialScalarFluxes.absSecondMoment_def] at h1
    rw [(hhd_sec ℓ x hx).deriv, ← sub_eq_zero] at *; rw [← h1]; ring

/-! ### Low-Order Quasidiffusion (LOQD) Equations -/

/-- Effective absorption cross section $\langle\!\langle\sigma_a\rangle\!\rangle(x)$ for the
LOQD equations. -/
noncomputable def effSigmaA (M : BinaryStochasticMedium) (Φ : PartialScalarFluxes)
    (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, M.sigmaA ℓ * M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x))

/-- Effective total cross section $\langle\!\langle\sigma_t\rangle\!\rangle(x)$ weighted by
$|J_\ell(x)|$ for the LOQD equations. -/
noncomputable def effSigmaT (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial,
      M.sigmaT ℓ * M.prob ℓ * |cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x|) /
    (∑ ℓ : BinaryMaterial,
      M.prob ℓ * |cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x|)

/-- Effective drift coefficient $\langle\!\langle\eta\rangle\!\rangle(x)$ for LOQD. -/
noncomputable def effEta (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial,
      (M.sigmaT ℓ - effSigmaT M cf Φ x) * M.prob ℓ *
        (cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x)) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x))
/-- Effective Eddington factor $\langle\!\langle E\rangle\!\rangle(x)$ for LOQD. -/
noncomputable def effE (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.ePlus ℓ x * Φ.pos ℓ x + cf.eNeg ℓ x * Φ.neg ℓ x)) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x))
/-- Effective positive boundary factor $\langle\!\langle C^+\rangle\!\rangle(x)$. -/
noncomputable def effCPlus (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cPlus ℓ x * M.prob ℓ * Φ.pos ℓ x) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x)
/-- Effective negative boundary factor $\langle\!\langle C^-\rangle\!\rangle(x)$. -/
noncomputable def effCNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x)

lemma effSigmaA_def (M : BinaryStochasticMedium) (Φ : PartialScalarFluxes) (x : ℝ) :
    effSigmaA M Φ x = (∑ ℓ : BinaryMaterial, M.sigmaA ℓ * M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) /
      (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) := rfl
lemma effSigmaT_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effSigmaT M cf Φ x =
      (∑ ℓ : BinaryMaterial,
          M.sigmaT ℓ * M.prob ℓ * |cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x|) /
        (∑ ℓ : BinaryMaterial,
          M.prob ℓ * |cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x|) := rfl
lemma effEta_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effEta M cf Φ x =
      (∑ ℓ : BinaryMaterial, (M.sigmaT ℓ - effSigmaT M cf Φ x) * M.prob ℓ *
          (cf.cPlus ℓ x * Φ.pos ℓ x + cf.cNeg ℓ x * Φ.neg ℓ x)) /
        (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) := rfl
lemma effE_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effE M cf Φ x =
      (∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.ePlus ℓ x * Φ.pos ℓ x + cf.eNeg ℓ x * Φ.neg ℓ x)) /
        (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) := rfl
lemma effCPlus_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effCPlus M cf Φ x = (∑ ℓ : BinaryMaterial, cf.cPlus ℓ x * M.prob ℓ * Φ.pos ℓ x) /
      (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x) := rfl
lemma effCNeg_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effCNeg M cf Φ x = (∑ ℓ : BinaryMaterial, cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) /
      (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x) := rfl

lemma effSigmaA_mul_ensembleAvg (M : BinaryStochasticMedium) (Φ : PartialScalarFluxes) {x : ℝ}
    (hne : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0) :
    effSigmaA M Φ x * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) =
      ∑ ℓ : BinaryMaterial, M.sigmaA ℓ * M.prob ℓ * Φ.scalarFlux ℓ x := by
  simp only [PartialScalarFluxes.scalarFlux_def] at hne ⊢
  rw [effSigmaA_def, M.ensembleAvg_eq_sum]
  exact div_mul_cancel₀ _ (by rwa [← M.ensembleAvg_eq_sum])
lemma effSigmaT_mul_add_effEta_mul (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ}
    (hne : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0) :
    effSigmaT M cf Φ x * M.ensembleAvg (fun ℓ => Φ.current cf ℓ x) +
      effEta M cf Φ x * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) =
      ∑ ℓ : BinaryMaterial, M.sigmaT ℓ * M.prob ℓ * Φ.current cf ℓ x := by
  simp only [PartialScalarFluxes.scalarFlux_def] at hne ⊢
  have hden : (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) ≠ 0 := by
    rwa [← M.ensembleAvg_eq_sum]
  conv_lhs => rhs; rw [effEta_def, M.ensembleAvg_eq_sum, div_mul_cancel₀ _ hden]
  simp only [M.ensembleAvg_eq_sum, PartialScalarFluxes.current_def,
    BinaryMaterial.sum_binaryMaterial]; ring
lemma effE_mul_ensembleAvg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ}
    (hne : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0) :
    effE M cf Φ x * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) =
      ∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.secondMoment cf ℓ x := by
  simp only [PartialScalarFluxes.scalarFlux_def, PartialScalarFluxes.secondMoment_def] at hne ⊢
  rw [effE_def, M.ensembleAvg_eq_sum]; exact div_mul_cancel₀ _ (by rwa [← M.ensembleAvg_eq_sum])
lemma effCPlus_mul_ensembleAvg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hne : M.ensembleAvg (fun ℓ => Φ.pos ℓ x) ≠ 0) :
    effCPlus M cf Φ x * M.ensembleAvg (fun ℓ => Φ.pos ℓ x) =
      ∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.cPlus ℓ x * Φ.pos ℓ x) := by
  rw [effCPlus_def, ← M.ensembleAvg_eq_sum, div_mul_cancel₀ _ hne]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring
lemma effCNeg_mul_ensembleAvg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hne : M.ensembleAvg (fun ℓ => Φ.neg ℓ x) ≠ 0) :
    effCNeg M cf Φ x * M.ensembleAvg (fun ℓ => Φ.neg ℓ x) =
      ∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.cNeg ℓ x * Φ.neg ℓ x) := by
  rw [effCNeg_def, ← M.ensembleAvg_eq_sum, div_mul_cancel₀ _ hne]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring

section LOQDCoeffBounds

private lemma div_sum_le_one_of_le {a b : BinaryMaterial → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hle : ∀ ℓ, a ℓ ≤ b ℓ) : (∑ ℓ, a ℓ) / (∑ ℓ, b ℓ) ≤ 1 := by
  rcases le_or_gt (∑ ℓ, b ℓ) 0 with hden | hden
  · rw [le_antisymm hden (Finset.sum_nonneg fun ℓ _ => hb ℓ), div_zero]; norm_num
  · exact (div_le_one hden).mpr (Finset.sum_le_sum fun ℓ _ => hle ℓ)

lemma effSigmaA_nonneg (M : BinaryStochasticMedium) (Φ : PartialScalarFluxes) {x : ℝ}
    (hpos : ∀ ℓ, 0 ≤ Φ.pos ℓ x) (hneg : ∀ ℓ, 0 ≤ Φ.neg ℓ x) : 0 ≤ effSigmaA M Φ x :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (M.sigmaA_nonneg ℓ)
      (M.prob_nonneg ℓ)) (add_nonneg (hpos ℓ) (hneg ℓ)))
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ) (add_nonneg (hpos ℓ) (hneg ℓ)))
lemma effSigmaT_nonneg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : 0 ≤ effSigmaT M cf Φ x :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (mul_nonneg (M.sigmaT_nonneg ℓ) (M.prob_nonneg ℓ)) (abs_nonneg _))
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ) (abs_nonneg _))
lemma effE_nonneg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hep : ∀ ℓ, 0 ≤ cf.ePlus ℓ x)
    (hen : ∀ ℓ, 0 ≤ cf.eNeg ℓ x) (hpos : ∀ ℓ, 0 ≤ Φ.pos ℓ x) (hneg : ∀ ℓ, 0 ≤ Φ.neg ℓ x) :
    0 ≤ effE M cf Φ x :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ)
      (add_nonneg (mul_nonneg (hep ℓ) (hpos ℓ)) (mul_nonneg (hen ℓ) (hneg ℓ))))
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ) (add_nonneg (hpos ℓ) (hneg ℓ)))
lemma effE_le_one (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hep : ∀ ℓ, cf.ePlus ℓ x ≤ 1)
    (hen : ∀ ℓ, cf.eNeg ℓ x ≤ 1) (hpos : ∀ ℓ, 0 ≤ Φ.pos ℓ x) (hneg : ∀ ℓ, 0 ≤ Φ.neg ℓ x) :
    effE M cf Φ x ≤ 1 :=
  div_sum_le_one_of_le (fun ℓ => mul_nonneg (M.prob_nonneg ℓ) (add_nonneg (hpos ℓ) (hneg ℓ)))
    (fun ℓ => mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (hpos ℓ) (hep ℓ))
      (mul_le_of_le_one_left (hneg ℓ) (hen ℓ))) (M.prob_nonneg ℓ))
lemma effCPlus_nonneg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcp : ∀ ℓ, 0 ≤ cf.cPlus ℓ x)
    (hpos : ∀ ℓ, 0 ≤ Φ.pos ℓ x) : 0 ≤ effCPlus M cf Φ x :=
  div_nonneg
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (hcp ℓ) (M.prob_nonneg ℓ)) (hpos ℓ))
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ) (hpos ℓ))
lemma effCPlus_le_one (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcp : ∀ ℓ, cf.cPlus ℓ x ≤ 1)
    (hpos : ∀ ℓ, 0 ≤ Φ.pos ℓ x) : effCPlus M cf Φ x ≤ 1 :=
  div_sum_le_one_of_le (fun ℓ => mul_nonneg (M.prob_nonneg ℓ) (hpos ℓ)) (fun ℓ => by
    rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg (M.prob_nonneg ℓ) (hpos ℓ)) (hcp ℓ))
lemma effCNeg_nonpos (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcn : ∀ ℓ, cf.cNeg ℓ x ≤ 0)
    (hneg : ∀ ℓ, 0 ≤ Φ.neg ℓ x) : effCNeg M cf Φ x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ℓ _ =>
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hcn ℓ) (M.prob_nonneg ℓ))
        (hneg ℓ))
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (M.prob_nonneg ℓ) (hneg ℓ))
lemma neg_one_le_effCNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcn : ∀ ℓ, -1 ≤ cf.cNeg ℓ x)
    (hneg : ∀ ℓ, 0 ≤ Φ.neg ℓ x) : -1 ≤ effCNeg M cf Φ x := by
  have h1 := div_sum_le_one_of_le (a := fun ℓ => -cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x)
    (fun ℓ => mul_nonneg (M.prob_nonneg ℓ) (hneg ℓ)) (fun ℓ => by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (M.prob_nonneg ℓ) (hneg ℓ)) (by linarith [hcn ℓ]))
  rw [effCNeg_def]
  have hneg_sum : (∑ ℓ, -cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) =
      -(∑ ℓ, cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext ℓ; ring
  rw [hneg_sum, neg_div] at h1; linarith

end LOQDCoeffBounds

/-- Classical solution predicate for the low-order quasidiffusion (LOQD) equations for the total
ensemble-averaged scalar flux $\langle\phi\rangle(x)$ and current $\langle J\rangle(x)$ with
Gol'din boundary conditions. -/
structure IsLOQDSolution (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes)
    (avgPhi avgJ : ℝ → ℝ) : Prop where
  /-- Interior spatial differentiability of $\langle J\rangle(x)$ on $(0, X)$. -/
  diff_J : ∀ x ∈ Ioo 0 M.slabWidth, DifferentiableAt ℝ avgJ x
  /-- Interior spatial differentiability of $\langle\!\langle E\rangle\!\rangle(x)
  \langle\phi\rangle(x)$ on $(0, X)$. -/
  diff_EPhi : ∀ x ∈ Ioo 0 M.slabWidth, DifferentiableAt ℝ (fun y => effE M cf Φ y * avgPhi y) x
  /-- Zeroth-moment LOQD balance equation on $(0, X)$. -/
  loqd0 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv avgJ x + effSigmaA M Φ x * avgPhi x = M.ensembleAvgSpatial q x
  /-- First-moment LOQD equation on $(0, X)$. -/
  loqd1 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y => effE M cf Φ y * avgPhi y) x +
      effSigmaT M cf Φ x * avgJ x + effEta M cf Φ x * avgPhi x = 0
  /-- Left Gol'din boundary condition at $x = 0$. -/
  qd_bc_left :
    avgJ 0 = effCNeg M cf Φ 0 * (avgPhi 0 - M.ensembleAvg bc.phiInPos) +
      M.ensembleAvg bc.jInPos
  /-- Right Gol'din boundary condition at $x = X$. -/
  qd_bc_right :
    avgJ M.slabWidth =
      effCPlus M cf Φ M.slabWidth * (avgPhi M.slabWidth - M.ensembleAvg bc.phiInNeg) +
        M.ensembleAvg bc.jInNeg

/-- Exact projection from a LOYM solution `(cf, Φ)` to the LOQD equations (`IsLOQDSolution`) for
the ensemble-averaged scalar flux $\langle\phi\rangle$ and current $\langle J\rangle$. -/
theorem IsLOYMSolution.toLOQDSolution {M : BinaryStochasticMedium} {q : BinaryMaterial → ℝ → ℝ}
    {bc : SlabBoundaryCond} {cf : LOYMClosureFactors} {Φ : PartialScalarFluxes}
    (hym : IsLOYMSolution M q bc cf Φ)
    (hsum_nz : ∀ x ∈ Icc 0 M.slabWidth, M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0)
    (hneg0_nz : M.ensembleAvg (fun ℓ => Φ.neg ℓ 0) ≠ 0)
    (hposX_nz : M.ensembleAvg (fun ℓ => Φ.pos ℓ M.slabWidth) ≠ 0)
    (hj0 : M.ensembleAvg bc.jInPos = M.ensembleAvg (fun ℓ => cf.cPlus ℓ 0 * bc.phiInPos ℓ))
    (hjX : M.ensembleAvg bc.jInNeg =
      M.ensembleAvg (fun ℓ => cf.cNeg ℓ M.slabWidth * bc.phiInNeg ℓ)) :
    IsLOQDSolution M q bc cf Φ
      (fun x => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x))
      (fun x => M.ensembleAvg (fun ℓ => Φ.current cf ℓ x)) := by
  have hcur_eq : (fun y => M.ensembleAvg (fun ℓ => Φ.current cf ℓ y)) = fun y =>
      M.prob .mat1 * (cf.cPlus .mat1 y * Φ.pos .mat1 y + cf.cNeg .mat1 y * Φ.neg .mat1 y) +
        M.prob .mat2 * (cf.cPlus .mat2 y * Φ.pos .mat2 y + cf.cNeg .mat2 y * Φ.neg .mat2 y) := by
    ext y; simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.current_def]
  have hevE : ∀ x ∈ Ioo 0 M.slabWidth,
      (fun y => effE M cf Φ y * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ y)) =ᶠ[𝓝 x] fun y =>
        M.prob .mat1 * (cf.ePlus .mat1 y * Φ.pos .mat1 y + cf.eNeg .mat1 y * Φ.neg .mat1 y) +
          M.prob .mat2 * (cf.ePlus .mat2 y * Φ.pos .mat2 y + cf.eNeg .mat2 y * Φ.neg .mat2 y) :=
    fun x hx => Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy => by
      dsimp only
      rw [effE_mul_ensembleAvg M cf Φ (hsum_nz y hy), BinaryMaterial.sum_binaryMaterial]
      simp only [PartialScalarFluxes.secondMoment_def]
  refine ⟨fun x hx => by
      rw [hcur_eq]; exact (hym.diff_current .mat1 x hx).add (hym.diff_current .mat2 x hx),
    fun x hx => ((hevE x hx).differentiableAt_iff).mpr
      ((hym.diff_second .mat1 x hx).add (hym.diff_second .mat2 x hx)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h01 := hym.loym0 .mat1 x hx; have h02 := hym.loym0 .mat2 x hx
    simp only [BinaryMaterial.other_mat1, BinaryMaterial.other_mat2] at h01 h02
    have hsa := effSigmaA_mul_ensembleAvg M Φ (hsum_nz x (Ioo_subset_Icc_self hx))
    rw [BinaryMaterial.sum_binaryMaterial] at hsa
    simp only [PartialScalarFluxes.scalarFlux_def] at hsa ⊢
    rw [hcur_eq, deriv_fun_add (hym.diff_current .mat1 x hx) (hym.diff_current .mat2 x hx),
      hsa, BinaryStochasticMedium.ensembleAvgSpatial_def]
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr h01) (sub_eq_zero.mpr h02)
    rw [add_zero] at hsum; rw [← sub_eq_zero, ← hsum]; ring
  · intro x hx
    have h11 := hym.loym1 .mat1 x hx; have h12 := hym.loym1 .mat2 x hx
    simp only [BinaryMaterial.other_mat1, BinaryMaterial.other_mat2] at h11 h12
    have hst := effSigmaT_mul_add_effEta_mul M cf Φ (hsum_nz x (Ioo_subset_Icc_self hx))
    rw [BinaryMaterial.sum_binaryMaterial] at hst
    simp only [PartialScalarFluxes.current_def] at hst ⊢
    rw [(hevE x hx).deriv_eq, deriv_fun_add (hym.diff_second .mat1 x hx)
      (hym.diff_second .mat2 x hx), add_assoc, hst]
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr h11) (sub_eq_zero.mpr h12)
    rw [add_zero] at hsum; rw [← hsum]; ring
  · have hsub : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ 0) - M.ensembleAvg bc.phiInPos =
        M.ensembleAvg (fun ℓ => Φ.neg ℓ 0) := by
      simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.scalarFlux_def,
        hym.bc_left .mat1, hym.bc_left .mat2]; ring
    rw [hsub, effCNeg_mul_ensembleAvg M cf Φ hneg0_nz, BinaryMaterial.sum_binaryMaterial, hj0]
    simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.current_def,
      hym.bc_left .mat1, hym.bc_left .mat2]; ring
  · have hsub : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ M.slabWidth) - M.ensembleAvg bc.phiInNeg =
        M.ensembleAvg (fun ℓ => Φ.pos ℓ M.slabWidth) := by
      simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.scalarFlux_def,
        hym.bc_right .mat1, hym.bc_right .mat2]; ring
    rw [hsub, effCPlus_mul_ensembleAvg M cf Φ hposX_nz, BinaryMaterial.sum_binaryMaterial, hjX]
    simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.current_def,
      hym.bc_right .mat1, hym.bc_right .mat2]; ring

/-- Direct projection theorem from an exact transport solution to `IsLOQDSolution`. -/
theorem IsBSMTransportSolution.isLOQDSolution {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0)
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0)
    (hsum_nz : ∀ x ∈ Icc 0 M.slabWidth, M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)) ≠ 0)
    (hneg0_nz : M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ 0)) ≠ 0)
    (hposX_nz : M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ M.slabWidth)) ≠ 0) :
    IsLOQDSolution M q bc (.ofAngularFlux ψ) (.ofAngularFlux ψ)
      (fun x => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)))
      (fun x => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x))) := by
  have hym := hsol.isLOYMSolution hpos hneg
  have hX_icc : M.slabWidth ∈ Icc 0 M.slabWidth := ⟨M.slabWidth_pos.le, le_rfl⟩
  have h0_icc : (0 : ℝ) ∈ Icc 0 M.slabWidth := ⟨le_rfl, M.slabWidth_pos.le⟩
  have hphi_eq : ∀ x ∈ Icc 0 M.slabWidth,
      M.ensembleAvg (fun ℓ => (PartialScalarFluxes.ofAngularFlux ψ).scalarFlux ℓ x) =
        M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)) := fun x hx =>
    congrArg M.ensembleAvg (funext fun ℓ =>
      PartialScalarFluxes.scalarFlux_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx))
  have hJ_eq : ∀ x ∈ Icc 0 M.slabWidth, M.ensembleAvg (fun ℓ =>
      (PartialScalarFluxes.ofAngularFlux ψ).current (.ofAngularFlux ψ) ℓ x) =
      M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x)) := fun x hx =>
    congrArg M.ensembleAvg (funext fun ℓ => PartialScalarFluxes.current_ofAngularFlux
      (hsol.intervalIntegrable_flux ℓ hx) (hpos ℓ x hx) (hneg ℓ x hx))
  have hj0 : M.ensembleAvg bc.jInPos =
      M.ensembleAvg (fun ℓ => (LOYMClosureFactors.ofAngularFlux ψ).cPlus ℓ 0 * bc.phiInPos ℓ) :=
    congrArg M.ensembleAvg (funext fun ℓ => by
      rw [LOYMClosureFactors.ofAngularFlux_cPlus, ← bc.partialFluxPos_eq_phiInPos (hsol.bc_left ℓ),
        ← partialCurrentPos_eq_factorCPlus_mul (hpos ℓ 0 h0_icc),
        bc.partialCurrentPos_eq_jInPos (hsol.bc_left ℓ)])
  have hjX : M.ensembleAvg bc.jInNeg = M.ensembleAvg (fun ℓ =>
      (LOYMClosureFactors.ofAngularFlux ψ).cNeg ℓ M.slabWidth * bc.phiInNeg ℓ) :=
    congrArg M.ensembleAvg (funext fun ℓ => by
      rw [LOYMClosureFactors.ofAngularFlux_cNeg, ← bc.partialFluxNeg_eq_phiInNeg (hsol.bc_right ℓ),
        ← partialCurrentNeg_eq_factorCNeg_mul (hneg ℓ M.slabWidth hX_icc),
        bc.partialCurrentNeg_eq_jInNeg (hsol.bc_right ℓ)])
  have hqd := hym.toLOQDSolution (fun x hx => by rw [hphi_eq x hx]; exact hsum_nz x hx)
    hneg0_nz hposX_nz hj0 hjX
  have hevJ : ∀ x ∈ Ioo 0 M.slabWidth,
      (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) =ᶠ[𝓝 x] (fun y => M.ensembleAvg
        fun ℓ => (PartialScalarFluxes.ofAngularFlux ψ).current (.ofAngularFlux ψ) ℓ y) :=
    fun x hx => Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy => (hJ_eq y hy).symm
  have hevE : ∀ x ∈ Ioo 0 M.slabWidth, (fun y => effE M (.ofAngularFlux ψ) (.ofAngularFlux ψ) y *
      M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y))) =ᶠ[𝓝 x] fun y =>
        effE M (.ofAngularFlux ψ) (.ofAngularFlux ψ) y *
          M.ensembleAvg (fun ℓ => (PartialScalarFluxes.ofAngularFlux ψ).scalarFlux ℓ y) :=
    fun x hx => Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy => by
      dsimp only; rw [hphi_eq y hy]
  refine ⟨fun x hx => ((hevJ x hx).differentiableAt_iff).mpr (hqd.diff_J x hx),
    fun x hx => ((hevE x hx).differentiableAt_iff).mpr (hqd.diff_EPhi x hx), fun x hx => by
      rw [(hevJ x hx).deriv_eq, ← hphi_eq x (Ioo_subset_Icc_self hx)]; exact hqd.loqd0 x hx,
    fun x hx => by
      rw [(hevE x hx).deriv_eq, ← hphi_eq x (Ioo_subset_Icc_self hx),
        ← hJ_eq x (Ioo_subset_Icc_self hx)]; exact hqd.loqd1 x hx,
    by rw [← hphi_eq 0 h0_icc, ← hJ_eq 0 h0_icc]; exact hqd.qd_bc_left,
    by rw [← hphi_eq M.slabWidth hX_icc, ← hJ_eq M.slabWidth hX_icc]; exact hqd.qd_bc_right⟩

/-- Positivity-hypothesis corollary of `IsBSMTransportSolution.isLOQDSolution`. -/
theorem IsBSMTransportSolution.isLOQDSolution_of_pos {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x))
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x)) :
    IsLOQDSolution M q bc (.ofAngularFlux ψ) (.ofAngularFlux ψ)
      (fun x => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)))
      (fun x => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x))) :=
  hsol.isLOQDSolution (fun ℓ x hx => (hpos ℓ x hx).ne') (fun ℓ x hx => (hneg ℓ x hx).ne')
    (fun x hx => (M.ensembleAvg_pos fun ℓ => by
      rw [scalarFluxMoment_eq_add_partials (hsol.intervalIntegrable_flux ℓ hx)]
      exact add_pos (hpos ℓ x hx) (hneg ℓ x hx)).ne')
    (M.ensembleAvg_pos fun ℓ => hneg ℓ 0 ⟨le_rfl, M.slabWidth_pos.le⟩).ne'
    (M.ensembleAvg_pos fun ℓ => hpos ℓ M.slabWidth ⟨M.slabWidth_pos.le, le_rfl⟩).ne'

/-! ### Augmented and Modified Decoupled LOYM Equations -/

/-- Effective positive Eddington factor $\langle\!\langle E^+\rangle\!\rangle(x)$. -/
noncomputable def effEPlus (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.ePlus ℓ x * M.prob ℓ * Φ.pos ℓ x) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x)

/-- Effective negative Eddington factor $\langle\!\langle E^-\rangle\!\rangle(x)$. -/
noncomputable def effENeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.eNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x)

lemma effEPlus_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effEPlus M cf Φ x = (∑ ℓ : BinaryMaterial, cf.ePlus ℓ x * M.prob ℓ * Φ.pos ℓ x) /
      (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x) := rfl
lemma effENeg_def (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) :
    effENeg M cf Φ x = (∑ ℓ : BinaryMaterial, cf.eNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) /
      (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x) := rfl

lemma effEPlus_mul_ensembleAvg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hne : M.ensembleAvg (fun ℓ => Φ.pos ℓ x) ≠ 0) :
    effEPlus M cf Φ x * M.ensembleAvg (fun ℓ => Φ.pos ℓ x) =
      ∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.ePlus ℓ x * Φ.pos ℓ x) := by
  rw [effEPlus_def, ← M.ensembleAvg_eq_sum, div_mul_cancel₀ _ hne]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring

lemma effENeg_mul_ensembleAvg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hne : M.ensembleAvg (fun ℓ => Φ.neg ℓ x) ≠ 0) :
    effENeg M cf Φ x * M.ensembleAvg (fun ℓ => Φ.neg ℓ x) =
      ∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.eNeg ℓ x * Φ.neg ℓ x) := by
  rw [effENeg_def, ← M.ensembleAvg_eq_sum, div_mul_cancel₀ _ hne]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring

/-- Identity $\sum_{\ell''=1}^2 p_{\ell''}(C_{\ell''}^+\phi_{\ell''}^+ -
C_{\ell''}^-\phi_{\ell''}^-) = \langle J^+\rangle - \langle J^-\rangle$. -/
lemma sum_absFirstMoment_eq_sub_ensembleAvg_currents (M : BinaryStochasticMedium)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) (x : ℝ) :
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.cPlus ℓ x * Φ.pos ℓ x - cf.cNeg ℓ x * Φ.neg ℓ x)) =
      M.ensembleAvg (fun ℓ => cf.cPlus ℓ x * Φ.pos ℓ x) -
        M.ensembleAvg (fun ℓ => cf.cNeg ℓ x * Φ.neg ℓ x) := by
  simp only [BinaryMaterial.sum_binaryMaterial, BinaryStochasticMedium.ensembleAvg_def]; ring

/-- Identity $\sum_{\ell''=1}^2 p_{\ell''}(E_{\ell''}^+\phi_{\ell''}^+ -
E_{\ell''}^-\phi_{\ell''}^-) = \langle\!\langle E^+\rangle\!\rangle\langle\phi^+\rangle -
\langle\!\langle E^-\rangle\!\rangle\langle\phi^-\rangle$. -/
lemma sum_absSecondMoment_eq_effE_sub (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ}
    (hpos : M.ensembleAvg (fun ℓ => Φ.pos ℓ x) ≠ 0)
    (hneg : M.ensembleAvg (fun ℓ => Φ.neg ℓ x) ≠ 0) :
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (cf.ePlus ℓ x * Φ.pos ℓ x - cf.eNeg ℓ x * Φ.neg ℓ x)) =
      effEPlus M cf Φ x * M.ensembleAvg (fun ℓ => Φ.pos ℓ x) -
        effENeg M cf Φ x * M.ensembleAvg (fun ℓ => Φ.neg ℓ x) := by
  rw [effEPlus_mul_ensembleAvg M cf Φ hpos, effENeg_mul_ensembleAvg M cf Φ hneg]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring

/-- Exact equivalence between the zeroth-moment LOYM equation and its augmented form. -/
theorem loym0_iff_augmented0 (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) (dJ : ℝ) (ℓ : BinaryMaterial)
    (x : ℝ) :
    (dJ + (M.sigmaA ℓ + cf.cPlus ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.pos ℓ x +
        (M.sigmaA ℓ - cf.cNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.neg ℓ x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.cPlus ℓ.other x * Φ.pos ℓ.other x - cf.cNeg ℓ.other x * Φ.neg ℓ.other x) +
        M.prob ℓ * q ℓ x) ↔
    (dJ + (M.sigmaA ℓ + cf.cPlus ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
          M.prob ℓ * Φ.pos ℓ x +
        (M.sigmaA ℓ - cf.cNeg ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
          M.prob ℓ * Φ.neg ℓ x =
      (1 / M.chordLength ℓ.other) *
          (∑ ℓ'' : BinaryMaterial,
            M.prob ℓ'' * (cf.cPlus ℓ'' x * Φ.pos ℓ'' x - cf.cNeg ℓ'' x * Φ.neg ℓ'' x)) +
        M.prob ℓ * q ℓ x) := by
  rw [BinaryMaterial.sum_binaryMaterial_add_other _ ℓ]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> ring

/-- Exact equivalence between the first-moment LOYM equation and its augmented form. -/
theorem loym1_iff_augmented1 (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (dK : ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    (dK + (M.sigmaT ℓ * cf.cPlus ℓ x + cf.ePlus ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.pos ℓ x +
        (M.sigmaT ℓ * cf.cNeg ℓ x - cf.eNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * Φ.neg ℓ x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.ePlus ℓ.other x * Φ.pos ℓ.other x - cf.eNeg ℓ.other x * Φ.neg ℓ.other x)) ↔
    (dK + (M.sigmaT ℓ * cf.cPlus ℓ x +
            cf.ePlus ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
          M.prob ℓ * Φ.pos ℓ x +
        (M.sigmaT ℓ * cf.cNeg ℓ x -
            cf.eNeg ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
          M.prob ℓ * Φ.neg ℓ x =
      (1 / M.chordLength ℓ.other) *
          (∑ ℓ'' : BinaryMaterial,
            M.prob ℓ'' * (cf.ePlus ℓ'' x * Φ.pos ℓ'' x - cf.eNeg ℓ'' x * Φ.neg ℓ'' x))) := by
  rw [BinaryMaterial.sum_binaryMaterial_add_other _ ℓ]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> ring

/-- Single-material modified LOYM equations for material $\ell$, decoupled across materials. -/
structure IsModifiedLOYMSolution (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (cf : LOYMClosureFactors)
    (avgPhiPos avgPhiNeg avgJPos avgJNeg effEp effEn : ℝ → ℝ)
    (ℓ : BinaryMaterial) (phiPos phiNeg : ℝ → ℝ) : Prop where
  /-- Interior differentiability of $p_\ell (C_\ell^+ \phi_\ell^+ + C_\ell^- \phi_\ell^-)$. -/
  diff_current : ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y => M.prob ℓ * (cf.cPlus ℓ y * phiPos y + cf.cNeg ℓ y * phiNeg y)) x
  /-- Interior differentiability of $p_\ell (E_\ell^+ \phi_\ell^+ + E_\ell^- \phi_\ell^-)$. -/
  diff_second : ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y => M.prob ℓ * (cf.ePlus ℓ y * phiPos y + cf.eNeg ℓ y * phiNeg y)) x
  /-- Zeroth-moment decoupled modified LOYM equation on $(0, X)$. -/
  mod_loym0 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y => M.prob ℓ * (cf.cPlus ℓ y * phiPos y + cf.cNeg ℓ y * phiNeg y)) x +
      (M.sigmaA ℓ + cf.cPlus ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
        M.prob ℓ * phiPos x +
      (M.sigmaA ℓ - cf.cNeg ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
        M.prob ℓ * phiNeg x =
      (1 / M.chordLength ℓ.other) * (avgJPos x - avgJNeg x) + M.prob ℓ * q ℓ x
  /-- First-moment decoupled modified LOYM equation on $(0, X)$. -/
  mod_loym1 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y => M.prob ℓ * (cf.ePlus ℓ y * phiPos y + cf.eNeg ℓ y * phiNeg y)) x +
      (M.sigmaT ℓ * cf.cPlus ℓ x +
          cf.ePlus ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
        M.prob ℓ * phiPos x +
      (M.sigmaT ℓ * cf.cNeg ℓ x -
          cf.eNeg ℓ x * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other)) *
        M.prob ℓ * phiNeg x =
      (1 / M.chordLength ℓ.other) * (effEp x * avgPhiPos x - effEn x * avgPhiNeg x)
  /-- Left boundary condition $\phi_\ell^+(0) = \phi_\ell^{in,+}$. -/
  bc_left : phiPos 0 = bc.phiInPos ℓ
  /-- Right boundary condition $\phi_\ell^-(X) = \phi_\ell^{in,-}$. -/
  bc_right : phiNeg M.slabWidth = bc.phiInNeg ℓ

/-- Equivalence between `IsLOYMSolution` and `IsModifiedLOYMSolution` for every material $\ell$. -/
theorem isLOYMSolution_iff_forall_isModifiedLOYMSolution (M : BinaryStochasticMedium)
    (q : BinaryMaterial → ℝ → ℝ) (bc : SlabBoundaryCond) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes)
    (hpos_nz : ∀ x ∈ Ioo 0 M.slabWidth, M.ensembleAvg (fun ℓ => Φ.pos ℓ x) ≠ 0)
    (hneg_nz : ∀ x ∈ Ioo 0 M.slabWidth, M.ensembleAvg (fun ℓ => Φ.neg ℓ x) ≠ 0) :
    IsLOYMSolution M q bc cf Φ ↔
      ∀ ℓ, IsModifiedLOYMSolution M q bc cf
        (fun x => M.ensembleAvg (fun m => Φ.pos m x))
        (fun x => M.ensembleAvg (fun m => Φ.neg m x))
        (fun x => M.ensembleAvg (fun m => cf.cPlus m x * Φ.pos m x))
        (fun x => M.ensembleAvg (fun m => cf.cNeg m x * Φ.neg m x))
        (effEPlus M cf Φ) (effENeg M cf Φ) ℓ (Φ.pos ℓ) (Φ.neg ℓ) := by
  constructor
  · intro h ℓ
    refine ⟨h.diff_current ℓ, h.diff_second ℓ,
      (fun x hx => by
        rw [← sum_absFirstMoment_eq_sub_ensembleAvg_currents M cf Φ x]
        exact (loym0_iff_augmented0 M q cf Φ _ ℓ x).mp (h.loym0 ℓ x hx)),
      (fun x hx => by
        rw [← sum_absSecondMoment_eq_effE_sub M cf Φ (hpos_nz x hx) (hneg_nz x hx)]
        exact (loym1_iff_augmented1 M cf Φ _ ℓ x).mp (h.loym1 ℓ x hx)),
      h.bc_left ℓ, h.bc_right ℓ⟩
  · intro h
    refine ⟨fun ℓ => (h ℓ).diff_current, fun ℓ => (h ℓ).diff_second,
      fun ℓ x hx => (loym0_iff_augmented0 M q cf Φ _ ℓ x).mpr (by
        have hm := (h ℓ).mod_loym0 x hx
        rwa [← sum_absFirstMoment_eq_sub_ensembleAvg_currents M cf Φ x] at hm),
      fun ℓ x hx => (loym1_iff_augmented1 M cf Φ _ ℓ x).mpr (by
        have hm := (h ℓ).mod_loym1 x hx
        rwa [← sum_absSecondMoment_eq_effE_sub M cf Φ (hpos_nz x hx) (hneg_nz x hx)] at hm),
      fun ℓ => (h ℓ).bc_left, fun ℓ => (h ℓ).bc_right⟩

private lemma integral_pos_of_pos_on {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ μ ∈ Icc a b, 0 ≤ f μ)
    (hpos : ∀ μ ∈ Ioo a b, 0 < f μ) : 0 < ∫ μ in a..b, f μ := by
  have h1 : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hnn_ae : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le hab.le, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun μ hμ => hnn μ (Ioc_subset_Icc_self hμ)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn_ae h1]
  refine ⟨hab, ?_⟩
  have hsub : Ioo a b ⊆ Function.support f ∩ Ioc a b := fun μ hμ =>
    ⟨(hpos μ hμ).ne', Ioo_subset_Ioc_self hμ⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (measure_mono hsub)

private lemma integral_pow_mul_linear (k : ℕ) (c b0 a b : ℝ) :
    (∫ μ in a..b, μ ^ k * (c + b0 * μ)) =
      c * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)) +
        b0 * ((b ^ (k + 2) - a ^ (k + 2)) / ((k : ℝ) + 2)) := by
  have hrw : (fun μ : ℝ => μ ^ k * (c + b0 * μ)) = fun μ => c * μ ^ k + b0 * μ ^ (k + 1) :=
    funext fun μ => by ring
  have ha : IntervalIntegrable (fun μ : ℝ => c * μ ^ k) volume a b :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable a b
  have hb : IntervalIntegrable (fun μ : ℝ => b0 * μ ^ (k + 1)) volume a b :=
    (continuous_const.mul (continuous_id.pow (k + 1))).intervalIntegrable a b
  rw [hrw, intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]; push_cast; ring

private lemma partialFluxPos_pos_of_flux_pos {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hflux : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 < ψ ℓ x μ)
    (ℓ : BinaryMaterial) {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    0 < partialFluxPos (ψ ℓ x) :=
  integral_pos_of_pos_on zero_lt_one ((hsol.continuousOn_flux ℓ).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun μ hμ => ⟨hx, by change -1 ≤ μ; linarith [hμ.1], hμ.2⟩))
    (fun μ hμ => (hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩).le)
    (fun μ hμ => hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2.le⟩)

private lemma partialFluxNeg_pos_of_flux_pos {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hflux : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 < ψ ℓ x μ)
    (ℓ : BinaryMaterial) {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    0 < partialFluxNeg (ψ ℓ x) :=
  integral_pos_of_pos_on (by norm_num) ((hsol.continuousOn_flux ℓ).comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun μ hμ => ⟨hx, hμ.1, by change μ ≤ 1; linarith [hμ.2]⟩))
    (fun μ hμ => (hflux ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩).le)
    (fun μ hμ => hflux ℓ x hx μ ⟨hμ.1.le, by linarith [hμ.2]⟩)

/-- Counterexample witnessing the index typo in the printed augmented first-moment LOYM equation
(`p_{\ell'}` instead of `p_{\ell''}` inside `\sum_{\ell''=1}^2`): on the exact anisotropic
transport solution `linearAnisotropicWitness_isSolution` with $\lambda_1 = 1 \neq 3 = \lambda_2$
and strictly positive flux, the printed RHS disagrees with the LHS for $\ell = 1$ at $x = 1$. -/
theorem eq18b_index_typo_counterexample :
    let M := linearAnisotropicWitnessMedium
    let ψ := linearAnisotropicFlux 4 1 2
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    deriv (fun y => M.prob .mat1 * (cf.ePlus .mat1 y * Φ.pos .mat1 y +
        cf.eNeg .mat1 y * Φ.neg .mat1 y)) 1 +
      (M.sigmaT .mat1 * cf.cPlus .mat1 1 + cf.ePlus .mat1 1 *
          (1 / M.chordLength .mat1 + 1 / M.chordLength BinaryMaterial.mat1.other)) *
        M.prob .mat1 * Φ.pos .mat1 1 +
      (M.sigmaT .mat1 * cf.cNeg .mat1 1 - cf.eNeg .mat1 1 *
          (1 / M.chordLength .mat1 + 1 / M.chordLength BinaryMaterial.mat1.other)) *
        M.prob .mat1 * Φ.neg .mat1 1 ≠
      (1 / M.chordLength BinaryMaterial.mat1.other) *
        ∑ ℓ'' : BinaryMaterial, M.prob BinaryMaterial.mat1.other *
          (cf.ePlus ℓ'' 1 * Φ.pos ℓ'' 1 - cf.eNeg ℓ'' 1 * Φ.neg ℓ'' 1) := by
  dsimp only; set M := linearAnisotropicWitnessMedium; set ψ := linearAnisotropicFlux 4 1 2
  have hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0 := fun ℓ _ hx =>
    (partialFluxPos_pos_of_flux_pos linearAnisotropicWitness_isSolution
      (fun ℓ _ hx _ hμ => linearAnisotropicWitness_flux_pos ℓ hx hμ) ℓ hx).ne'
  have hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0 := fun ℓ _ hx =>
    (partialFluxNeg_pos_of_flux_pos linearAnisotropicWitness_isSolution
      (fun ℓ _ hx _ hμ => linearAnisotropicWitness_flux_pos ℓ hx hμ) ℓ hx).ne'
  have hx1 : (1 : ℝ) ∈ Ioo 0 M.slabWidth := by change (1 : ℝ) ∈ Ioo 0 2; norm_num
  have hx1_icc : (1 : ℝ) ∈ Icc 0 M.slabWidth := Ioo_subset_Icc_self hx1
  rw [(loym1_iff_augmented1 M (.ofAngularFlux ψ) (.ofAngularFlux ψ) _ .mat1 1).mp
    ((linearAnisotropicWitness_isSolution.isLOYMSolution hpos hneg).loym1 .mat1 1 hx1)]
  intro heq
  have hl2 : M.chordLength BinaryMaterial.mat1.other = 3 := rfl
  have hp1 : M.prob .mat1 = 1 / 4 := by
    rw [M.prob_def]; change (1 : ℝ) / (1 + 3) = 1 / 4; norm_num
  have hp2 : M.prob .mat2 = 3 / 4 := by
    rw [M.prob_def]; change (3 : ℝ) / (1 + 3) = 3 / 4; norm_num
  have habs : (LOYMClosureFactors.ofAngularFlux ψ).ePlus .mat1 1 *
      (PartialScalarFluxes.ofAngularFlux ψ).pos .mat1 1 -
      (LOYMClosureFactors.ofAngularFlux ψ).eNeg .mat1 1 *
      (PartialScalarFluxes.ofAngularFlux ψ).neg .mat1 1 = 1 / 4 := by
    rw [← PartialScalarFluxes.absSecondMoment_def, PartialScalarFluxes.absSecondMoment_ofAngularFlux
        (linearAnisotropicWitness_isSolution.intervalIntegrable_flux .mat1 hx1_icc)
        (hpos .mat1 1 hx1_icc) (hneg .mat1 1 hx1_icc),
      absSecondMoment_eq_sub_partialSecondMoments
        (linearAnisotropicWitness_isSolution.intervalIntegrable_flux .mat1 hx1_icc),
      show (fun μ => ψ .mat1 1 μ) = fun μ => 3 + (1 / 2 : ℝ) * μ from funext fun μ => by
        change 4 - 1 * (1 : ℝ) + (1 / 2) * μ = 3 + (1 / 2) * μ; ring,
      partialSecondMomentPos_def, partialSecondMomentNeg_def,
      integral_pow_mul_linear 2 3 (1 / 2) 0 1, integral_pow_mul_linear 2 3 (1 / 2) (-1) 0]
    norm_num
  rw [BinaryMaterial.sum_binaryMaterial, BinaryMaterial.sum_binaryMaterial] at heq
  rw [BinaryMaterial.other_mat1] at hl2 heq; rw [hl2, hp1, hp2, habs] at heq; linarith

/-- Direct projection from an exact transport solution to the decoupled modified LOYM equations
(`IsModifiedLOYMSolution`) for every material $\ell$. -/
theorem IsBSMTransportSolution.isModifiedLOYMSolution {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0)
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0)
    (hpos_nz : ∀ x ∈ Ioo 0 M.slabWidth, M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) ≠ 0)
    (hneg_nz : ∀ x ∈ Ioo 0 M.slabWidth, M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) ≠ 0) :
    ∀ ℓ, IsModifiedLOYMSolution M q bc (.ofAngularFlux ψ)
      (fun x => M.ensembleAvg (fun m => partialFluxPos (ψ m x)))
      (fun x => M.ensembleAvg (fun m => partialFluxNeg (ψ m x)))
      (fun x => M.ensembleAvg (fun m => factorCPlus (ψ m x) * partialFluxPos (ψ m x)))
      (fun x => M.ensembleAvg (fun m => factorCNeg (ψ m x) * partialFluxNeg (ψ m x)))
      (effEPlus M (.ofAngularFlux ψ) (.ofAngularFlux ψ))
      (effENeg M (.ofAngularFlux ψ) (.ofAngularFlux ψ)) ℓ
      (fun x => partialFluxPos (ψ ℓ x)) (fun x => partialFluxNeg (ψ ℓ x)) :=
  (isLOYMSolution_iff_forall_isModifiedLOYMSolution M q bc (.ofAngularFlux ψ)
    (.ofAngularFlux ψ) hpos_nz hneg_nz).mp (hsol.isLOYMSolution hpos hneg)

/-! ### Prolongation Operators -/

/-- Prolongation factor $\langle\!\langle\beta^+\rangle\!\rangle(x)$. -/
noncomputable def effBetaPlus (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x) /
    (∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x)
/-- Prolongation factor $\langle\!\langle\beta^-\rangle\!\rangle(x)$. -/
noncomputable def effBetaNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x) /
    (∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x)
/-- Prolongation factor $\langle\!\langle\gamma^+\rangle\!\rangle(x)$. -/
noncomputable def effGammaPlus (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cPlus ℓ x * M.prob ℓ * Φ.pos ℓ x) /
    (∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x)
/-- Prolongation factor $\langle\!\langle\gamma^-\rangle\!\rangle(x)$. -/
noncomputable def effGammaNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cNeg ℓ x * M.prob ℓ * Φ.neg ℓ x) /
    (∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x)
/-- Effective total-flux-weighted factor $\langle\!\langle\tilde C^+\rangle\!\rangle(x)$. -/
noncomputable def effTildeCPlus (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cPlus ℓ x * M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x))
/-- Effective total-flux-weighted factor $\langle\!\langle\tilde C^-\rangle\!\rangle(x)$. -/
noncomputable def effTildeCNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (x : ℝ) : ℝ :=
  (∑ ℓ : BinaryMaterial, cf.cNeg ℓ x * M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) /
    (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x))
/-- Prolongation operator for $\langle\phi^+\rangle(x)$. -/
noncomputable def prolongPhiPos (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) (x : ℝ) : ℝ :=
  effBetaPlus M cf Φ x * (avgJ x - effTildeCNeg M cf Φ x * avgPhi x)
/-- Prolongation operator for $\langle\phi^-\rangle(x)$. -/
noncomputable def prolongPhiNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) (x : ℝ) : ℝ :=
  effBetaNeg M cf Φ x * (avgJ x - effTildeCPlus M cf Φ x * avgPhi x)
/-- Prolongation operator for $\langle J^+\rangle(x)$. -/
noncomputable def prolongJPos (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) (x : ℝ) : ℝ :=
  effGammaPlus M cf Φ x * (avgJ x - effTildeCNeg M cf Φ x * avgPhi x)
/-- Prolongation operator for $\langle J^-\rangle(x)$. -/
noncomputable def prolongJNeg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) (x : ℝ) : ℝ :=
  effGammaNeg M cf Φ x * (avgJ x - effTildeCPlus M cf Φ x * avgPhi x)

lemma effBetaPlus_denom_pos (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcp : ∀ ℓ, 0 < cf.cPlus ℓ x)
    (hcn : ∀ ℓ, cf.cNeg ℓ x ≤ 0) (hpos : ∀ ℓ, 0 < Φ.pos ℓ x) :
    0 < ∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x := by
  have ht : ∀ ℓ, 0 < (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x := fun ℓ =>
    mul_pos (mul_pos (sub_pos.mpr (lt_of_le_of_lt (hcn ℓ) (hcp ℓ))) (M.prob_pos ℓ)) (hpos ℓ)
  rw [BinaryMaterial.sum_binaryMaterial]; exact add_pos (ht .mat1) (ht .mat2)

lemma effBetaNeg_denom_neg (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hcp : ∀ ℓ, 0 ≤ cf.cPlus ℓ x)
    (hcn : ∀ ℓ, cf.cNeg ℓ x < 0) (hneg : ∀ ℓ, 0 < Φ.neg ℓ x) :
    (∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x) < 0 := by
  have ht : ∀ ℓ, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x < 0 := fun ℓ =>
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_lt_of_le (hcn ℓ) (hcp ℓ)))
      (M.prob_pos ℓ)) (hneg ℓ)
  rw [BinaryMaterial.sum_binaryMaterial]; exact add_neg (ht .mat1) (ht .mat2)

/-- Positivity criterion for $\langle\phi^+\rangle(x) = \langle\!\langle\beta^+\rangle\!\rangle
(\langle J\rangle - \langle\!\langle\tilde C^-\rangle\!\rangle\langle\phi\rangle)$. -/
lemma prolongPhiPos_pos_of_current_bounds (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) {x : ℝ}
    (hcp : ∀ ℓ, 0 < cf.cPlus ℓ x) (hcn : ∀ ℓ, cf.cNeg ℓ x < 0) (hpos : ∀ ℓ, 0 < Φ.pos ℓ x)
    (hJ : effTildeCNeg M cf Φ x * avgPhi x < avgJ x) :
    0 < prolongPhiPos M cf Φ avgPhi avgJ x := by
  rw [prolongPhiPos]
  have hnum : 0 < ∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x := by
    rw [← M.ensembleAvg_eq_sum]; exact M.ensembleAvg_pos hpos
  exact mul_pos (div_pos hnum (effBetaPlus_denom_pos M cf Φ hcp (fun ℓ => (hcn ℓ).le) hpos))
    (sub_pos.mpr hJ)

/-- Positivity criterion for $\langle\phi^-\rangle(x) = \langle\!\langle\beta^-\rangle\!\rangle
(\langle J\rangle - \langle\!\langle\tilde C^+\rangle\!\rangle\langle\phi\rangle)$. -/
lemma prolongPhiNeg_pos_of_current_bounds (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) (avgPhi avgJ : ℝ → ℝ) {x : ℝ}
    (hcp : ∀ ℓ, 0 < cf.cPlus ℓ x) (hcn : ∀ ℓ, cf.cNeg ℓ x < 0) (hneg : ∀ ℓ, 0 < Φ.neg ℓ x)
    (hJ : avgJ x < effTildeCPlus M cf Φ x * avgPhi x) :
    0 < prolongPhiNeg M cf Φ avgPhi avgJ x := by
  rw [prolongPhiNeg]
  have hnum : 0 < ∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x := by
    rw [← M.ensembleAvg_eq_sum]; exact M.ensembleAvg_pos hneg
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hnum
    (effBetaNeg_denom_neg M cf Φ (fun ℓ => (hcp ℓ).le) hcn hneg)) (sub_neg.mpr hJ)

lemma effGammaPlus_eq_effCPlus_mul_effBetaPlus (M : BinaryStochasticMedium)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) {x : ℝ}
    (hpos : ∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.pos ℓ x ≠ 0) :
    effGammaPlus M cf Φ x = effCPlus M cf Φ x * effBetaPlus M cf Φ x := by
  simp only [effGammaPlus, effCPlus, effBetaPlus]; rw [div_mul_div_cancel₀ hpos]

lemma effGammaNeg_eq_effCNeg_mul_effBetaNeg (M : BinaryStochasticMedium)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) {x : ℝ}
    (hneg : ∑ ℓ : BinaryMaterial, M.prob ℓ * Φ.neg ℓ x ≠ 0) :
    effGammaNeg M cf Φ x = effCNeg M cf Φ x * effBetaNeg M cf Φ x := by
  simp only [effGammaNeg, effCNeg, effBetaNeg]; rw [div_mul_div_cancel₀ hneg]

private lemma current_sub_effTildeCNeg_mul_scalarFlux (M : BinaryStochasticMedium)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) {x : ℝ}
    (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0) :
    M.ensembleAvg (fun ℓ => Φ.current cf ℓ x) -
        effTildeCNeg M cf Φ x * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) =
      ∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x := by
  have hden : (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) ≠ 0 := by
    simpa only [PartialScalarFluxes.scalarFlux_def, M.ensembleAvg_eq_sum] using hsum
  simp only [effTildeCNeg, PartialScalarFluxes.scalarFlux_def, PartialScalarFluxes.current_def,
    M.ensembleAvg_eq_sum]
  rw [div_mul_cancel₀ _ hden]; simp only [BinaryMaterial.sum_binaryMaterial]; ring

private lemma current_sub_effTildeCPlus_mul_scalarFlux (M : BinaryStochasticMedium)
    (cf : LOYMClosureFactors) (Φ : PartialScalarFluxes) {x : ℝ}
    (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0) :
    M.ensembleAvg (fun ℓ => Φ.current cf ℓ x) -
        effTildeCPlus M cf Φ x * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) =
      ∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x := by
  have hden : (∑ ℓ : BinaryMaterial, M.prob ℓ * (Φ.pos ℓ x + Φ.neg ℓ x)) ≠ 0 := by
    simpa only [PartialScalarFluxes.scalarFlux_def, M.ensembleAvg_eq_sum] using hsum
  simp only [effTildeCPlus, PartialScalarFluxes.scalarFlux_def, PartialScalarFluxes.current_def,
    M.ensembleAvg_eq_sum]
  rw [div_mul_cancel₀ _ hden]; simp only [BinaryMaterial.sum_binaryMaterial]; ring

theorem prolongPhiPos_consistent (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0)
    (hden : ∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x ≠ 0) :
    prolongPhiPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ y))
      (fun y => M.ensembleAvg (fun ℓ => Φ.current cf ℓ y)) x =
      M.ensembleAvg (fun ℓ => Φ.pos ℓ x) := by
  rw [prolongPhiPos, current_sub_effTildeCNeg_mul_scalarFlux M cf Φ hsum, effBetaPlus,
    div_mul_cancel₀ _ hden, M.ensembleAvg_eq_sum]
theorem prolongPhiNeg_consistent (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0)
    (hden : ∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x ≠ 0) :
    prolongPhiNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ y))
      (fun y => M.ensembleAvg (fun ℓ => Φ.current cf ℓ y)) x =
      M.ensembleAvg (fun ℓ => Φ.neg ℓ x) := by
  rw [prolongPhiNeg, current_sub_effTildeCPlus_mul_scalarFlux M cf Φ hsum, effBetaNeg,
    div_mul_cancel₀ _ hden, M.ensembleAvg_eq_sum]
theorem prolongJPos_consistent (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0)
    (hden : ∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x ≠ 0) :
    prolongJPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ y))
      (fun y => M.ensembleAvg (fun ℓ => Φ.current cf ℓ y)) x =
      M.ensembleAvg (fun ℓ => cf.cPlus ℓ x * Φ.pos ℓ x) := by
  rw [prolongJPos, current_sub_effTildeCNeg_mul_scalarFlux M cf Φ hsum, effGammaPlus,
    div_mul_cancel₀ _ hden, M.ensembleAvg_eq_sum]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring
theorem prolongJNeg_consistent (M : BinaryStochasticMedium) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) {x : ℝ} (hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0)
    (hden : ∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x ≠ 0) :
    prolongJNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ y))
      (fun y => M.ensembleAvg (fun ℓ => Φ.current cf ℓ y)) x =
      M.ensembleAvg (fun ℓ => cf.cNeg ℓ x * Φ.neg ℓ x) := by
  rw [prolongJNeg, current_sub_effTildeCPlus_mul_scalarFlux M cf Φ hsum, effGammaNeg,
    div_mul_cancel₀ _ hden, M.ensembleAvg_eq_sum]
  simp only [BinaryMaterial.sum_binaryMaterial]; ring

/-- Counterexample witnessing the superscript slip in the printed prolongation formula
(`effTildeCPlus` instead of `effTildeCNeg` for $\langle\phi^+\rangle$): on
`linearAnisotropicWitness_isSolution` at $x = 0$, it yields a negative value while
$\langle\phi^+(0)\rangle > 0$. -/
theorem eq23_tildeC_superscript_typo_counterexample :
    let M := linearAnisotropicWitnessMedium
    let ψ := linearAnisotropicFlux 4 1 2
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    let avgPhi := fun x => M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x)
    let avgJ := fun x => M.ensembleAvg (fun ℓ => Φ.current cf ℓ x)
    effBetaPlus M cf Φ 0 * (avgJ 0 - effTildeCPlus M cf Φ 0 * avgPhi 0) ≠
      M.ensembleAvg (fun ℓ => Φ.pos ℓ 0) := by
  dsimp only; set M := linearAnisotropicWitnessMedium; set ψ := linearAnisotropicFlux 4 1 2
  set cf := LOYMClosureFactors.ofAngularFlux ψ; set Φ := PartialScalarFluxes.ofAngularFlux ψ
  have hpsi : ∀ ℓ, ψ ℓ 0 = fun μ => 4 + (1 / 2 : ℝ) * μ := fun ℓ => by
    ext μ; change 4 - 1 * (0 : ℝ) + (1 / 2) * μ = 4 + (1 / 2) * μ; ring
  have hp_val : ∀ ℓ, Φ.pos ℓ 0 = 17 / 4 := fun ℓ => by
    rw [PartialScalarFluxes.ofAngularFlux_pos, partialFluxPos_def, hpsi ℓ]
    simpa only [pow_zero, one_mul] using
      (integral_pow_mul_linear 0 4 (1 / 2) 0 1).trans (by norm_num)
  have hn_val : ∀ ℓ, Φ.neg ℓ 0 = 15 / 4 := fun ℓ => by
    rw [PartialScalarFluxes.ofAngularFlux_neg, partialFluxNeg_def, hpsi ℓ]
    simpa only [pow_zero, one_mul] using
      (integral_pow_mul_linear 0 4 (1 / 2) (-1) 0).trans (by norm_num)
  have hjp_val : ∀ ℓ, partialCurrentPos (ψ ℓ 0) = 13 / 6 := fun ℓ => by
    rw [partialCurrentPos_def, hpsi ℓ]
    simpa only [pow_one] using (integral_pow_mul_linear 1 4 (1 / 2) 0 1).trans (by norm_num)
  have hjn_val : ∀ ℓ, partialCurrentNeg (ψ ℓ 0) = -(11 / 6) := fun ℓ => by
    rw [partialCurrentNeg_def, hpsi ℓ]
    simpa only [pow_one] using (integral_pow_mul_linear 1 4 (1 / 2) (-1) 0).trans (by norm_num)
  have hcp_val : ∀ ℓ, cf.cPlus ℓ 0 = 26 / 51 := fun ℓ => by
    rw [LOYMClosureFactors.ofAngularFlux_cPlus, factorCPlus_def, hjp_val ℓ,
      show partialFluxPos (ψ ℓ 0) = 17 / 4 from hp_val ℓ]; norm_num
  have hcn_val : ∀ ℓ, cf.cNeg ℓ 0 = -(22 / 45) := fun ℓ => by
    rw [LOYMClosureFactors.ofAngularFlux_cNeg, factorCNeg_def, hjn_val ℓ,
      show partialFluxNeg (ψ ℓ 0) = 15 / 4 from hn_val ℓ]; norm_num
  have hpos_avg : 0 < M.ensembleAvg (fun ℓ => Φ.pos ℓ 0) :=
    M.ensembleAvg_pos (fun ℓ => by rw [hp_val ℓ]; norm_num)
  have hbeta_pos : 0 < effBetaPlus M cf Φ 0 :=
    div_pos (by rw [← M.ensembleAvg_eq_sum]; exact hpos_avg)
      (effBetaPlus_denom_pos M _ _ (fun ℓ => by rw [hcp_val ℓ]; norm_num)
        (fun ℓ => by rw [hcn_val ℓ]; norm_num) (fun ℓ => by rw [hp_val ℓ]; norm_num))
  have hsum1 := M.sum_prob; rw [BinaryMaterial.sum_binaryMaterial] at hsum1
  have htc : effTildeCPlus M cf Φ 0 = 26 / 51 := by
    rw [effTildeCPlus, BinaryMaterial.sum_binaryMaterial, BinaryMaterial.sum_binaryMaterial,
      hcp_val .mat1, hcp_val .mat2, hp_val .mat1, hp_val .mat2, hn_val .mat1, hn_val .mat2,
      show M.prob .mat1 * (17 / 4 + 15 / 4) + M.prob .mat2 * (17 / 4 + 15 / 4) = 8 by linarith,
      show 26 / 51 * M.prob .mat1 * (17 / 4 + 15 / 4) +
        26 / 51 * M.prob .mat2 * (17 / 4 + 15 / 4) = 26 / 51 * 8 by linarith]; norm_num
  have hdiff_neg : M.ensembleAvg (fun ℓ => Φ.current cf ℓ 0) -
      effTildeCPlus M cf Φ 0 * M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ 0) < 0 := by
    rw [htc]; simp only [BinaryStochasticMedium.ensembleAvg_def, PartialScalarFluxes.scalarFlux_def,
      PartialScalarFluxes.current_def, hcp_val, hcn_val, hp_val, hn_val]; linarith
  linarith [mul_neg_of_pos_of_neg hbeta_pos hdiff_neg]

/-- Exact prolongation recovery on a transport solution with positive half-range partial fluxes and
strictly separated half-range current factors ($C_\ell^- < C_\ell^+$). -/
theorem IsBSMTransportSolution.prolong_recovery {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x))
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x))
    (hcp : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < factorCPlus (ψ ℓ x))
    (hcn : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, factorCNeg (ψ ℓ x) < 0)
    {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    let avgPhi := fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y))
    let avgJ := fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))
    prolongPhiPos M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) ∧
      prolongPhiNeg M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) ∧
      prolongJPos M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) ∧
      prolongJNeg M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x)) := by
  dsimp only; set cf := LOYMClosureFactors.ofAngularFlux ψ
  set Φ := PartialScalarFluxes.ofAngularFlux ψ
  have hsum : M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) ≠ 0 := (M.ensembleAvg_pos fun ℓ => by
    simp only [Φ, PartialScalarFluxes.scalarFlux_def, PartialScalarFluxes.ofAngularFlux_pos,
      PartialScalarFluxes.ofAngularFlux_neg]; exact add_pos (hpos ℓ x hx) (hneg ℓ x hx)).ne'
  have hdp : ∑ ℓ : BinaryMaterial, (cf.cPlus ℓ x - cf.cNeg ℓ x) * M.prob ℓ * Φ.pos ℓ x ≠ 0 :=
    (effBetaPlus_denom_pos M cf Φ (fun ℓ => hcp ℓ x hx) (fun ℓ => (hcn ℓ x hx).le)
      (fun ℓ => hpos ℓ x hx)).ne'
  have hdn : ∑ ℓ : BinaryMaterial, (cf.cNeg ℓ x - cf.cPlus ℓ x) * M.prob ℓ * Φ.neg ℓ x ≠ 0 :=
    (effBetaNeg_denom_neg M cf Φ (fun ℓ => (hcp ℓ x hx).le) (fun ℓ => hcn ℓ x hx)
      (fun ℓ => hneg ℓ x hx)).ne
  have hphi_eq : (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y))) x =
      M.ensembleAvg (fun ℓ => Φ.scalarFlux ℓ x) := congrArg M.ensembleAvg
    (funext fun ℓ => (PartialScalarFluxes.scalarFlux_ofAngularFlux
      (hsol.intervalIntegrable_flux ℓ hx)).symm)
  have hJ_eq : (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
      M.ensembleAvg (fun ℓ => Φ.current cf ℓ x) := congrArg M.ensembleAvg
    (funext fun ℓ => (PartialScalarFluxes.current_ofAngularFlux (hsol.intervalIntegrable_flux ℓ hx)
      (hpos ℓ x hx).ne' (hneg ℓ x hx).ne').symm)
  have hjp : M.ensembleAvg (fun ℓ => cf.cPlus ℓ x * Φ.pos ℓ x) =
      M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) := congrArg M.ensembleAvg
    (funext fun ℓ => by
      simp only [cf, Φ, LOYMClosureFactors.ofAngularFlux_cPlus,
        PartialScalarFluxes.ofAngularFlux_pos, ← partialCurrentPos_eq_factorCPlus_mul
          (hpos ℓ x hx).ne'])
  have hjn : M.ensembleAvg (fun ℓ => cf.cNeg ℓ x * Φ.neg ℓ x) =
      M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x)) := congrArg M.ensembleAvg
    (funext fun ℓ => by
      simp only [cf, Φ, LOYMClosureFactors.ofAngularFlux_cNeg,
        PartialScalarFluxes.ofAngularFlux_neg, ← partialCurrentNeg_eq_factorCNeg_mul
          (hneg ℓ x hx).ne'])
  exact ⟨by simpa only [prolongPhiPos, hphi_eq, hJ_eq, Φ,
      PartialScalarFluxes.ofAngularFlux_pos] using prolongPhiPos_consistent M cf Φ hsum hdp,
    by simpa only [prolongPhiNeg, hphi_eq, hJ_eq, Φ,
      PartialScalarFluxes.ofAngularFlux_neg] using prolongPhiNeg_consistent M cf Φ hsum hdn,
    by simpa only [prolongJPos, hphi_eq, hJ_eq, hjp] using prolongJPos_consistent M cf Φ hsum hdp,
    by simpa only [prolongJNeg, hphi_eq, hJ_eq, hjn] using prolongJNeg_consistent M cf Φ hsum hdn⟩

/-! ### Joint Non-Vacuity Verification on Exact Solutions -/

/-- Any classical LP BSM transport solution whose angular flux is strictly positive on
$[0, X] \times [-1, 1]$ jointly satisfies `IsLOYMSolution`, `IsLOQDSolution`,
`IsModifiedLOYMSolution`, and exact prolongation recovery everywhere on $[0, X]$. -/
theorem IsBSMTransportSolution.hierarchy_of_flux_pos {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hflux : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 < ψ ℓ x μ) :
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    let avgPhi := fun x => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x))
    let avgJ := fun x => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x))
    IsLOYMSolution M q bc cf Φ ∧ IsLOQDSolution M q bc cf Φ avgPhi avgJ ∧
      (∀ ℓ, IsModifiedLOYMSolution M q bc cf
        (fun x => M.ensembleAvg (fun m => partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => partialFluxNeg (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCPlus (ψ m x) * partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCNeg (ψ m x) * partialFluxNeg (ψ m x)))
        (effEPlus M cf Φ) (effENeg M cf Φ) ℓ (fun x => partialFluxPos (ψ ℓ x))
        (fun x => partialFluxNeg (ψ ℓ x))) ∧
      (∀ x ∈ Icc 0 M.slabWidth,
        prolongPhiPos M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) ∧
        prolongPhiNeg M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) ∧
        prolongJPos M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) ∧
        prolongJNeg M cf Φ avgPhi avgJ x = M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x))) := by
  have hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x) :=
    fun ℓ _ hx => partialFluxPos_pos_of_flux_pos hsol hflux ℓ hx
  have hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x) :=
    fun ℓ _ hx => partialFluxNeg_pos_of_flux_pos hsol hflux ℓ hx
  have hjp : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialCurrentPos (ψ ℓ x) := fun ℓ x hx =>
    integral_pos_of_pos_on zero_lt_one (continuousOn_id.mul ((hsol.continuousOn_flux ℓ).comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun μ hμ => ⟨hx, by change -1 ≤ μ; linarith [hμ.1], hμ.2⟩)))
      (fun μ hμ => mul_nonneg hμ.1 (hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩).le)
      (fun μ hμ => mul_pos hμ.1 (hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2.le⟩))
  have hjn : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialCurrentNeg (ψ ℓ x) < 0 := fun ℓ x hx => by
    have hpn : 0 < ∫ μ in (-1 : ℝ)..0, (-μ) * ψ ℓ x μ :=
      integral_pos_of_pos_on (by norm_num) (continuousOn_id.neg.mul
          ((hsol.continuousOn_flux ℓ).comp (continuousOn_const.prodMk continuousOn_id)
            (fun μ hμ => ⟨hx, hμ.1, by change μ ≤ 1; linarith [hμ.2]⟩)))
        (fun μ hμ => mul_nonneg (by linarith [hμ.2]) (hflux ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩).le)
        (fun μ hμ => mul_pos (by linarith [hμ.2]) (hflux ℓ x hx μ ⟨hμ.1.le, by linarith [hμ.2]⟩))
    rw [show (∫ μ in (-1 : ℝ)..0, (-μ) * ψ ℓ x μ) = -partialCurrentNeg (ψ ℓ x) by
      rw [partialCurrentNeg_def, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun μ _ => by ring] at hpn
    linarith
  exact ⟨hsol.isLOYMSolution (fun ℓ x hx => (hpos ℓ x hx).ne') (fun ℓ x hx => (hneg ℓ x hx).ne'),
    hsol.isLOQDSolution_of_pos hpos hneg,
    hsol.isModifiedLOYMSolution (fun ℓ x hx => (hpos ℓ x hx).ne') (fun ℓ x hx => (hneg ℓ x hx).ne')
      (fun x hx => (M.ensembleAvg_pos fun ℓ => hpos ℓ x (Ioo_subset_Icc_self hx)).ne')
      (fun x hx => (M.ensembleAvg_pos fun ℓ => hneg ℓ x (Ioo_subset_Icc_self hx)).ne'),
    fun x hx => hsol.prolong_recovery hpos hneg (fun ℓ x hx => div_pos (hjp ℓ x hx) (hpos ℓ x hx))
      (fun ℓ x hx => div_neg_of_neg_of_pos (hjn ℓ x hx) (hneg ℓ x hx)) hx⟩

/-- Joint non-vacuity of the coupled low-order hierarchy on `linearAnisotropicWitness_isSolution`.
-/
theorem linearAnisotropicWitness_hierarchy_nonvacuity :
    let M := linearAnisotropicWitnessMedium
    let ψ := linearAnisotropicFlux 4 1 2
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    IsLOYMSolution M (linearAnisotropicSource 2 (1 / 2) (3 / 2) 4 1)
        (linearAnisotropicBC 4 1 2 2) cf Φ ∧
      IsLOQDSolution M (linearAnisotropicSource 2 (1 / 2) (3 / 2) 4 1)
        (linearAnisotropicBC 4 1 2 2) cf Φ
        (fun x => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)))
        (fun x => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x))) ∧
      (∀ ℓ, IsModifiedLOYMSolution M (linearAnisotropicSource 2 (1 / 2) (3 / 2) 4 1)
        (linearAnisotropicBC 4 1 2 2) cf
        (fun x => M.ensembleAvg (fun m => partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => partialFluxNeg (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCPlus (ψ m x) * partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCNeg (ψ m x) * partialFluxNeg (ψ m x)))
        (effEPlus M cf Φ) (effENeg M cf Φ) ℓ
        (fun x => partialFluxPos (ψ ℓ x)) (fun x => partialFluxNeg (ψ ℓ x))) ∧
      (∀ x ∈ Icc 0 M.slabWidth,
        prolongPhiPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) ∧
        prolongPhiNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) ∧
        prolongJPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) ∧
        prolongJNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x))) :=
  linearAnisotropicWitness_isSolution.hierarchy_of_flux_pos
    (fun ℓ _ hx _ hμ => linearAnisotropicWitness_flux_pos ℓ hx hμ)

/-- Joint non-vacuity of the coupled low-order hierarchy on
`heterogeneousAbsorberWitness_isSolution`. -/
theorem heterogeneousAbsorberWitness_hierarchy_nonvacuity :
    let M := heterogeneousAbsorberWitnessMedium
    let ψ := heterogeneousAbsorberFlux 1 2 1 3 1 2
    let cf := LOYMClosureFactors.ofAngularFlux ψ
    let Φ := PartialScalarFluxes.ofAngularFlux ψ
    IsLOYMSolution M (heterogeneousAbsorberSource 1 2)
        (heterogeneousAbsorberBC 1 2 1 3 1 2) cf Φ ∧
      IsLOQDSolution M (heterogeneousAbsorberSource 1 2)
        (heterogeneousAbsorberBC 1 2 1 3 1 2) cf Φ
        (fun x => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)))
        (fun x => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x))) ∧
      (∀ ℓ, IsModifiedLOYMSolution M (heterogeneousAbsorberSource 1 2)
        (heterogeneousAbsorberBC 1 2 1 3 1 2) cf
        (fun x => M.ensembleAvg (fun m => partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => partialFluxNeg (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCPlus (ψ m x) * partialFluxPos (ψ m x)))
        (fun x => M.ensembleAvg (fun m => factorCNeg (ψ m x) * partialFluxNeg (ψ m x)))
        (effEPlus M cf Φ) (effENeg M cf Φ) ℓ
        (fun x => partialFluxPos (ψ ℓ x)) (fun x => partialFluxNeg (ψ ℓ x))) ∧
      (∀ x ∈ Icc 0 M.slabWidth,
        prolongPhiPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) ∧
        prolongPhiNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) ∧
        prolongJPos M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) ∧
        prolongJNeg M cf Φ (fun y => M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ y)))
          (fun y => M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ y))) x =
          M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x))) :=
  heterogeneousAbsorberWitness_isSolution.hierarchy_of_flux_pos
    (fun ℓ x _ μ _ => heterogeneousAbsorberWitness_flux_pos ℓ x μ)

end Papers.arxiv_2104_01141
