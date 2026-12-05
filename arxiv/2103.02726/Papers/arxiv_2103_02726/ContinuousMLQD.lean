module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, Joseph M. Coale,
   "Implicit Methods with Reduced Memory for Thermal Radiative Transfer", arXiv:2103.02726 (v1),
   https://arxiv.org/abs/2103.02726. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous and Semi-Discrete Multilevel Quasidiffusion Equations

Formalization of the 1D slab multigroup thermal radiative transfer (TRT) governing equations,
angular moment reductions to multigroup and effective grey low-order quasidiffusion (LOQD / VEF)
equations, grey material energy balance (MEB), backward Euler (BE) semi-discrete counterparts,
exact total energy conservation laws, and a concrete two-group radiative-equilibrium witness from
Anistratov and Coale (`arXiv:2103.02726v1`, Sections 1 and 2.1).

## Main declarations

* **Slab domains and continuous TRT equations (Sec. 1)**:
  `Papers.«arxiv-2103.02726».slabDomain`, `Papers.«arxiv-2103.02726».angleDomain`,
  `Papers.«arxiv-2103.02726».timeDomain`,
  `Papers.«arxiv-2103.02726».SatisfiesRTEAt`, `Papers.«arxiv-2103.02726».SatisfiesRTEOnSlab`,
  `Papers.«arxiv-2103.02726».SatisfiesInflowLeftBC`,
  `Papers.«arxiv-2103.02726».SatisfiesInflowRightBC`,
  `Papers.«arxiv-2103.02726».SatisfiesRTEInitialCond`,
  `Papers.«arxiv-2103.02726».SatisfiesMEBInitialCond`,
  `Papers.«arxiv-2103.02726».SatisfiesMEBAt`.
* **Angular moments and multigroup LOQD equations (Sec. 2.1)**:
  `Papers.«arxiv-2103.02726».groupEnergyDensity`, `Papers.«arxiv-2103.02726».groupFlux`,
  `Papers.«arxiv-2103.02726».eddingtonFactor`, `Papers.«arxiv-2103.02726».eddingtonFactor_mem_Icc`,
  `Papers.«arxiv-2103.02726».eddingtonFactor_const`,
  `Papers.«arxiv-2103.02726».eddingtonFactor_mul_groupEnergyDensity`,
  `Papers.«arxiv-2103.02726».SatisfiesMultigroupLOQDEnergyAt`,
  `Papers.«arxiv-2103.02726».SatisfiesMultigroupLOQDFluxAt`,
  `Papers.«arxiv-2103.02726».satisfiesMultigroupLOQDEnergyAt_of_satisfiesRTEAt`,
  `Papers.«arxiv-2103.02726».satisfiesMultigroupLOQDFluxAt_of_satisfiesRTEAt`.
* **Effective grey LOQD and grey MEB equations (Sec. 2.1)**:
  `Papers.«arxiv-2103.02726».spectrumAvg`, `Papers.«arxiv-2103.02726».greyConsistencyFactor`,
  `Papers.«arxiv-2103.02726».totalEnergyDensity`, `Papers.«arxiv-2103.02726».totalFlux`,
  `Papers.«arxiv-2103.02726».spectrumAvg_const`, `Papers.«arxiv-2103.02726».le_spectrumAvg`,
  `Papers.«arxiv-2103.02726».spectrumAvg_le`, `Papers.«arxiv-2103.02726».min'_le_spectrumAvg`,
  `Papers.«arxiv-2103.02726».spectrumAvg_le_max'`,
  `Papers.«arxiv-2103.02726».SatisfiesGreyLOQDEnergyAt`,
  `Papers.«arxiv-2103.02726».SatisfiesGreyLOQDFluxAt`,
  `Papers.«arxiv-2103.02726».SatisfiesGreyMEBAt`,
  `Papers.«arxiv-2103.02726».satisfiesGreyLOQDEnergyAt_of_multigroup`,
  `Papers.«arxiv-2103.02726».satisfiesGreyLOQDFluxAt_of_multigroup`,
  `Papers.«arxiv-2103.02726».satisfiesMEBAt_iff_satisfiesGreyMEBAt`,
  `Papers.«arxiv-2103.02726».totalEnergyConservation_of_grey`.
* **Backward Euler semi-discrete equations (Sec. 2.1)**:
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteRTEAt`,
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteMLOQDEnergyAt`,
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteMLOQDFluxAt`,
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteGLOQDEnergyAt`,
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteGLOQDFluxAt`,
  `Papers.«arxiv-2103.02726».SatisfiesSemiDiscreteGreyMEBAt`,
  `Papers.«arxiv-2103.02726».satisfiesSemiDiscreteMLOQDEnergyAt_of_rte`,
  `Papers.«arxiv-2103.02726».satisfiesSemiDiscreteMLOQDFluxAt_of_rte`,
  `Papers.«arxiv-2103.02726».satisfiesSemiDiscreteGLOQDEnergyAt_of_multigroup`,
  `Papers.«arxiv-2103.02726».satisfiesSemiDiscreteGLOQDFluxAt_of_multigroup`,
  `Papers.«arxiv-2103.02726».semiDiscreteTotalEnergyConservation_of_grey`.
* **Concrete non-vacuity witness**:
  `Papers.«arxiv-2103.02726».eqKappa`, `Papers.«arxiv-2103.02726».eqPlanck`,
  `Papers.«arxiv-2103.02726».eqIntensity`,
  `Papers.«arxiv-2103.02726».eqTemp`, `Papers.«arxiv-2103.02726».eqMatEnergy`,
  `Papers.«arxiv-2103.02726».equilibriumWitness_continuous`,
  `Papers.«arxiv-2103.02726».equilibriumWitness_semiDiscrete`.

## Source correspondence

Corresponds to `IMRM-for-TRT-preprint-arXiv.tex`
(`arXiv:2103.02726v1`):

* Section 1 (`\label{rte}`, Eq. (2), `\label{meb}`): 1D slab domain `[0, X]`, angle domain
  `[-1, 1]`, time domain `[t₀, ∞)`, continuous multigroup RTE, inflow boundary and initial
  conditions, and material energy balance (MEB).
* Section 2.1 (`\label{rte-a}`, `\label{mloqd-a}`, `\label{gloqd-a}`, Eq. (7),
  `\label{meb-grey-a}`): angular moments, Eddington factor, multigroup LOQD equations,
  spectrum-averaged opacities and consistency factor, effective grey LOQD equations, and grey MEB
  equation.
* Section 2.1 (`\label{rte-be}`, `\label{mloqd}`, `\label{f}`, `\label{gloqd}`,
  `\label{meb-grey}`): backward Euler semi-discrete RTE, multigroup LOQD, Eddington factor,
  grey LOQD, and grey MEB equations.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_02726

open MeasureTheory

/-! ### Continuous 1D slab TRT domains and governing equations -/

section ContinuousGoverning

/-- Spatial domain `[0, X]` of the 1D slab geometry. -/
def slabDomain (X : ℝ) : Set ℝ := Set.Icc 0 X

lemma slabDomain_def (X : ℝ) : slabDomain X = Set.Icc 0 X := rfl

@[simp, grind =]
lemma mem_slabDomain_iff (x X : ℝ) : x ∈ slabDomain X ↔ 0 ≤ x ∧ x ≤ X := Iff.rfl

/-- Direction cosine domain `[-1, 1]` for 1D slab angular transport. -/
def angleDomain : Set ℝ := Set.Icc (-1) 1

lemma angleDomain_def : angleDomain = Set.Icc (-1 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_angleDomain_iff (μ : ℝ) : μ ∈ angleDomain ↔ -1 ≤ μ ∧ μ ≤ 1 := Iff.rfl

/-- Time interval `[t₀, ∞)` starting at initial time `t₀`. -/
def timeDomain (t₀ : ℝ) : Set ℝ := Set.Ici t₀

lemma timeDomain_def (t₀ : ℝ) : timeDomain t₀ = Set.Ici t₀ := rfl

@[simp, grind =]
lemma mem_timeDomain_iff (t t₀ : ℝ) : t ∈ timeDomain t₀ ↔ t₀ ≤ t := Iff.rfl

section ContinuousDefs

variable {G : ℕ} (c : ℝ) (I : Fin G → ℝ → ℝ → ℝ → ℝ) (κ B : Fin G → ℝ → ℝ) (T : ℝ → ℝ → ℝ)

/-- Pointwise 1D slab multigroup radiative transfer equation (RTE) at `(g, x, μ, t)`:
`(1 / c) ∂_t I_g + μ ∂_x I_g + κ_g(T) I_g = κ_g(T) B_g(T)`. -/
noncomputable def SatisfiesRTEAt (g : Fin G) (x μ t : ℝ) : Prop :=
  (1 / c) * deriv (fun s ↦ I g x μ s) t + μ * deriv (fun y ↦ I g y μ t) x +
    κ g (T x t) * I g x μ t = κ g (T x t) * B g (T x t)

lemma satisfiesRTEAt_def (g : Fin G) (x μ t : ℝ) :
    SatisfiesRTEAt c I κ B T g x μ t = ((1 / c) * deriv (fun s ↦ I g x μ s) t +
      μ * deriv (fun y ↦ I g y μ t) x + κ g (T x t) * I g x μ t = κ g (T x t) * B g (T x t)) :=
  rfl

@[simp, grind =]
lemma satisfiesRTEAt_iff (g : Fin G) (x μ t : ℝ) :
    SatisfiesRTEAt c I κ B T g x μ t ↔ ((1 / c) * deriv (fun s ↦ I g x μ s) t +
      μ * deriv (fun y ↦ I g y μ t) x + κ g (T x t) * I g x μ t = κ g (T x t) * B g (T x t)) :=
  Iff.rfl

/-- Pointwise RTE holds over all groups `g : Fin G`, `x ∈ [0, X]`, `μ ∈ [-1, 1]`, `t ≥ t₀`. -/
def SatisfiesRTEOnSlab (X t₀ : ℝ) : Prop :=
  ∀ g x, x ∈ slabDomain X → ∀ μ, μ ∈ angleDomain → ∀ t, t ∈ timeDomain t₀ →
    SatisfiesRTEAt c I κ B T g x μ t

lemma satisfiesRTEOnSlab_def (X t₀ : ℝ) :
    SatisfiesRTEOnSlab c I κ B T X t₀ =
      (∀ g x, x ∈ slabDomain X → ∀ μ, μ ∈ angleDomain → ∀ t, t ∈ timeDomain t₀ →
        SatisfiesRTEAt c I κ B T g x μ t) := rfl

@[simp, grind =]
lemma satisfiesRTEOnSlab_iff (X t₀ : ℝ) :
    SatisfiesRTEOnSlab c I κ B T X t₀ ↔
      ∀ (g : Fin G) (x : ℝ), 0 ≤ x → x ≤ X → ∀ (μ : ℝ), -1 ≤ μ → μ ≤ 1 →
        ∀ (t : ℝ), t₀ ≤ t → SatisfiesRTEAt c I κ B T g x μ t := by
  simp [SatisfiesRTEOnSlab]

end ContinuousDefs

/-- Left boundary inflow condition at `x = 0` for `μ ∈ [-1, 1]` with `μ > 0` and `t ≥ t₀`. -/
def SatisfiesInflowLeftBC {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinPos : Fin G → ℝ → ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∀ g μ, μ ∈ angleDomain → 0 < μ → ∀ t, t ∈ timeDomain t₀ → I g 0 μ t = IinPos g μ t

lemma satisfiesInflowLeftBC_def {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinPos : Fin G → ℝ → ℝ → ℝ) (t₀ : ℝ) :
    SatisfiesInflowLeftBC I IinPos t₀ =
      (∀ g μ, μ ∈ angleDomain → 0 < μ → ∀ t, t ∈ timeDomain t₀ → I g 0 μ t = IinPos g μ t) := rfl

@[simp, grind =]
lemma satisfiesInflowLeftBC_iff {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinPos : Fin G → ℝ → ℝ → ℝ) (t₀ : ℝ) :
    SatisfiesInflowLeftBC I IinPos t₀ ↔
      ∀ (g : Fin G) (μ : ℝ), -1 ≤ μ → μ ≤ 1 → 0 < μ →
        ∀ (t : ℝ), t₀ ≤ t → I g 0 μ t = IinPos g μ t := by
  simp [SatisfiesInflowLeftBC]

/-- Right boundary inflow condition at `x = X` for `μ ∈ [-1, 1]` with `μ < 0` and `t ≥ t₀`. -/
def SatisfiesInflowRightBC {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinNeg : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) : Prop :=
  ∀ g μ, μ ∈ angleDomain → μ < 0 → ∀ t, t ∈ timeDomain t₀ → I g X μ t = IinNeg g μ t

lemma satisfiesInflowRightBC_def {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinNeg : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesInflowRightBC I IinNeg X t₀ =
      (∀ g μ, μ ∈ angleDomain → μ < 0 → ∀ t, t ∈ timeDomain t₀ → I g X μ t = IinNeg g μ t) := rfl

@[simp, grind =]
lemma satisfiesInflowRightBC_iff {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (IinNeg : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesInflowRightBC I IinNeg X t₀ ↔
      ∀ (g : Fin G) (μ : ℝ), -1 ≤ μ → μ ≤ 1 → μ < 0 →
        ∀ (t : ℝ), t₀ ≤ t → I g X μ t = IinNeg g μ t := by
  simp [SatisfiesInflowRightBC]

/-- Initial condition for the specific intensity at `t = t₀` on `x ∈ [0, X]` and `μ ∈ [-1, 1]`. -/
def SatisfiesRTEInitialCond {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (I₀ : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) : Prop :=
  ∀ g x, x ∈ slabDomain X → ∀ μ, μ ∈ angleDomain → I g x μ t₀ = I₀ g x μ

lemma satisfiesRTEInitialCond_def {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (I₀ : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesRTEInitialCond I I₀ X t₀ =
      (∀ g x, x ∈ slabDomain X → ∀ μ, μ ∈ angleDomain → I g x μ t₀ = I₀ g x μ) := rfl

@[simp, grind =]
lemma satisfiesRTEInitialCond_iff {G : ℕ} (I : Fin G → ℝ → ℝ → ℝ → ℝ)
    (I₀ : Fin G → ℝ → ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesRTEInitialCond I I₀ X t₀ ↔
      ∀ (g : Fin G) (x : ℝ), 0 ≤ x → x ≤ X → ∀ (μ : ℝ), -1 ≤ μ → μ ≤ 1 →
        I g x μ t₀ = I₀ g x μ := by
  simp [SatisfiesRTEInitialCond]

/-- Initial condition for the material temperature at `t = t₀` on `x ∈ [0, X]`. -/
def SatisfiesMEBInitialCond (T : ℝ → ℝ → ℝ) (T₀ : ℝ → ℝ) (X t₀ : ℝ) : Prop :=
  ∀ x, x ∈ slabDomain X → T x t₀ = T₀ x

lemma satisfiesMEBInitialCond_def (T : ℝ → ℝ → ℝ) (T₀ : ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesMEBInitialCond T T₀ X t₀ = (∀ x, x ∈ slabDomain X → T x t₀ = T₀ x) := rfl

@[simp, grind =]
lemma satisfiesMEBInitialCond_iff (T : ℝ → ℝ → ℝ) (T₀ : ℝ → ℝ) (X t₀ : ℝ) :
    SatisfiesMEBInitialCond T T₀ X t₀ ↔ ∀ (x : ℝ), 0 ≤ x → x ≤ X → T x t₀ = T₀ x := by
  simp [SatisfiesMEBInitialCond]

/-- Pointwise material energy balance (MEB) equation at position `x` and time `t`:
`∂_t ε(T) = ∑_g κ_g(T) (∫_{-1}^1 I_g dμ - 2 B_g(T))`. -/
noncomputable def SatisfiesMEBAt {G : ℕ} (ε : ℝ → ℝ) (κ B : Fin G → ℝ → ℝ)
    (I : Fin G → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun s ↦ ε (T x s)) t =
    ∑ g : Fin G, κ g (T x t) * ((∫ μ in (-1 : ℝ)..1, I g x μ t) - 2 * B g (T x t))

lemma satisfiesMEBAt_def {G : ℕ} (ε : ℝ → ℝ) (κ B : Fin G → ℝ → ℝ)
    (I : Fin G → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesMEBAt ε κ B I T x t = (deriv (fun s ↦ ε (T x s)) t =
      ∑ g : Fin G, κ g (T x t) * ((∫ μ in (-1 : ℝ)..1, I g x μ t) - 2 * B g (T x t))) := rfl

@[simp, grind =]
lemma satisfiesMEBAt_iff {G : ℕ} (ε : ℝ → ℝ) (κ B : Fin G → ℝ → ℝ)
    (I : Fin G → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesMEBAt ε κ B I T x t ↔ deriv (fun s ↦ ε (T x s)) t =
      ∑ g : Fin G, κ g (T x t) * ((∫ μ in (-1 : ℝ)..1, I g x μ t) - 2 * B g (T x t)) := Iff.rfl

end ContinuousGoverning

/-! ### Angular moments and multigroup LOQD equations -/

section MultigroupLOQD

/-- Group radiation energy density `E_g = (1 / c) ∫_{-1}^1 I_g dμ`. -/
noncomputable def groupEnergyDensity (c : ℝ) (I : ℝ → ℝ) : ℝ :=
  (1 / c) * ∫ μ in (-1 : ℝ)..1, I μ

lemma groupEnergyDensity_def (c : ℝ) (I : ℝ → ℝ) :
    groupEnergyDensity c I = (1 / c) * ∫ μ in (-1 : ℝ)..1, I μ := rfl

@[simp, grind =]
lemma groupEnergyDensity_apply (c : ℝ) (I : ℝ → ℝ) :
    groupEnergyDensity c I = (1 / c) * ∫ μ in (-1 : ℝ)..1, I μ := rfl

/-- Multiplying the group radiation energy density by nonzero `c` recovers `∫_{-1}^1 I_g dμ`. -/
lemma c_mul_groupEnergyDensity {c : ℝ} (hc : c ≠ 0) (I : ℝ → ℝ) :
    c * groupEnergyDensity c I = ∫ μ in (-1 : ℝ)..1, I μ := by
  rw [groupEnergyDensity_def]
  field_simp

/-- Group radiation flux `F_g = ∫_{-1}^1 μ I_g dμ`. -/
noncomputable def groupFlux (I : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, μ * I μ

lemma groupFlux_def (I : ℝ → ℝ) : groupFlux I = ∫ μ in (-1 : ℝ)..1, μ * I μ := rfl

@[simp, grind =]
lemma groupFlux_apply (I : ℝ → ℝ) : groupFlux I = ∫ μ in (-1 : ℝ)..1, μ * I μ := rfl

/-- Group quasidiffusion (Eddington) factor `f_g = (∫_{-1}^1 μ^2 I dμ) / (∫_{-1}^1 I dμ)`. -/
noncomputable def eddingtonFactor (I : ℝ → ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ) / ∫ μ in (-1 : ℝ)..1, I μ

lemma eddingtonFactor_def (I : ℝ → ℝ) :
    eddingtonFactor I = (∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ) / ∫ μ in (-1 : ℝ)..1, I μ := rfl

@[simp, grind =]
lemma eddingtonFactor_apply (I : ℝ → ℝ) :
    eddingtonFactor I = (∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ) / ∫ μ in (-1 : ℝ)..1, I μ := rfl

/-- For nonnegative integrable intensity `I` on `[-1, 1]` with strictly positive zeroth moment,
the Eddington factor lies in `[0, 1]`. -/
theorem eddingtonFactor_mem_Icc {I : ℝ → ℝ}
    (hInt : IntervalIntegrable I volume (-1) 1)
    (hIntSq : IntervalIntegrable (fun μ ↦ μ ^ 2 * I μ) volume (-1) 1)
    (hNonneg : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ I μ)
    (hPos : 0 < ∫ μ in (-1 : ℝ)..1, I μ) :
    eddingtonFactor I ∈ Set.Icc 0 1 := by
  rw [eddingtonFactor_def, Set.mem_Icc]
  have hNumNonneg : 0 ≤ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ :=
    intervalIntegral.integral_nonneg (by norm_num) fun μ hμ ↦
      mul_nonneg (sq_nonneg μ) (hNonneg μ hμ)
  have hNumLeDen : (∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ) ≤ ∫ μ in (-1 : ℝ)..1, I μ := by
    refine intervalIntegral.integral_mono_on (by norm_num) hIntSq hInt fun μ hμ ↦ ?_
    have hμSq : μ ^ 2 ≤ 1 := by
      have hBounds : -1 ≤ μ ∧ μ ≤ 1 := hμ
      nlinarith
    calc
      μ ^ 2 * I μ ≤ 1 * I μ := mul_le_mul_of_nonneg_right hμSq (hNonneg μ hμ)
      _ = I μ := one_mul (I μ)
  exact ⟨div_nonneg hNumNonneg hPos.le, (div_le_one hPos).2 hNumLeDen⟩

/-- For any nonzero constant intensity, the Eddington factor equals `1 / 3`. -/
theorem eddingtonFactor_const {a : ℝ} (ha : a ≠ 0) :
    eddingtonFactor (fun _ ↦ a) = 1 / 3 := by
  rw [eddingtonFactor_def]
  have hNum : (∫ μ : ℝ in (-1 : ℝ)..1, μ ^ 2 * a) = 2 / 3 * a := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  have hDen : (∫ _ : ℝ in (-1 : ℝ)..1, a) = 2 * a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hNum, hDen]
  field_simp

/-- Multiplying the Eddington factor by `c` and the group energy density recovers the second
angular moment `∫_{-1}^1 μ^2 I_g dμ` when `c ≠ 0` and `∫_{-1}^1 I_g dμ ≠ 0`. -/
theorem eddingtonFactor_mul_groupEnergyDensity {c : ℝ} {I : ℝ → ℝ}
    (hc : c ≠ 0) (hI : (∫ μ in (-1 : ℝ)..1, I μ) ≠ 0) :
    c * eddingtonFactor I * groupEnergyDensity c I = ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ := by
  rw [eddingtonFactor_def, groupEnergyDensity_def]
  field_simp

section MLOQDDefs

variable {G : ℕ} (c : ℝ) (E F f : Fin G → ℝ → ℝ → ℝ) (κ B : Fin G → ℝ → ℝ) (T : ℝ → ℝ → ℝ)

/-- Pointwise multigroup LOQD energy equation for group `g` at `(x, t)`:
`∂_t E_g + ∂_x F_g + c κ_g(T) E_g = 2 κ_g(T) B_g(T)`. -/
noncomputable def SatisfiesMultigroupLOQDEnergyAt (g : Fin G) (x t : ℝ) : Prop :=
  deriv (fun s ↦ E g x s) t + deriv (fun y ↦ F g y t) x +
    c * κ g (T x t) * E g x t = 2 * κ g (T x t) * B g (T x t)

lemma satisfiesMultigroupLOQDEnergyAt_def (g : Fin G) (x t : ℝ) :
    SatisfiesMultigroupLOQDEnergyAt c E F κ B T g x t = (deriv (fun s ↦ E g x s) t +
      deriv (fun y ↦ F g y t) x + c * κ g (T x t) * E g x t = 2 * κ g (T x t) * B g (T x t)) :=
  rfl

@[simp, grind =]
lemma satisfiesMultigroupLOQDEnergyAt_iff (g : Fin G) (x t : ℝ) :
    SatisfiesMultigroupLOQDEnergyAt c E F κ B T g x t ↔ (deriv (fun s ↦ E g x s) t +
      deriv (fun y ↦ F g y t) x + c * κ g (T x t) * E g x t = 2 * κ g (T x t) * B g (T x t)) :=
  Iff.rfl

/-- Pointwise multigroup LOQD flux equation for group `g` at `(x, t)`:
`(1 / c) ∂_t F_g + c ∂_x (f_g E_g) + κ_g(T) F_g = 0`. -/
noncomputable def SatisfiesMultigroupLOQDFluxAt (g : Fin G) (x t : ℝ) : Prop :=
  (1 / c) * deriv (fun s ↦ F g x s) t + c * deriv (fun y ↦ f g y t * E g y t) x +
    κ g (T x t) * F g x t = 0

lemma satisfiesMultigroupLOQDFluxAt_def (g : Fin G) (x t : ℝ) :
    SatisfiesMultigroupLOQDFluxAt c E F f κ T g x t = ((1 / c) * deriv (fun s ↦ F g x s) t +
      c * deriv (fun y ↦ f g y t * E g y t) x + κ g (T x t) * F g x t = 0) := rfl

@[simp, grind =]
lemma satisfiesMultigroupLOQDFluxAt_iff (g : Fin G) (x t : ℝ) :
    SatisfiesMultigroupLOQDFluxAt c E F f κ T g x t ↔ ((1 / c) * deriv (fun s ↦ F g x s) t +
      c * deriv (fun y ↦ f g y t * E g y t) x + κ g (T x t) * F g x t = 0) := Iff.rfl

end MLOQDDefs

private lemma deriv_eddington_mul_energy_eq {c : ℝ} {I : ℝ → ℝ → ℝ} {x dI2 : ℝ}
    (hc : c ≠ 0) (hI : (∫ μ in (-1 : ℝ)..1, I x μ) ≠ 0)
    (hDerivX : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I y μ) dI2 x)
    (hContI : ContinuousAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, I y μ) x) :
    c * deriv (fun y ↦ eddingtonFactor (I y) * groupEnergyDensity c (I y)) x = dI2 := by
  have hEvNe : ∀ᶠ y in nhds x, (∫ μ in (-1 : ℝ)..1, I y μ) ≠ 0 := hContI.eventually_ne hI
  have hEvEq : (fun y ↦ eddingtonFactor (I y) * groupEnergyDensity c (I y)) =ᶠ[nhds x]
      fun y ↦ (1 / c) * ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I y μ := by
    filter_upwards [hEvNe] with y hy
    rw [eddingtonFactor_def, groupEnergyDensity_def]
    field_simp
  rw [hEvEq.deriv_eq, deriv_const_mul_field, hDerivX.deriv]
  field_simp

/-- Integrating the continuous RTE over `μ ∈ [-1, 1]` yields the multigroup LOQD energy
equation when differentiation in `t` and `x` commutes with the angular integral and `c ≠ 0`. -/
theorem satisfiesMultigroupLOQDEnergyAt_of_satisfiesRTEAt {G : ℕ} {c : ℝ}
    {I : Fin G → ℝ → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {g : Fin G} {x t : ℝ} (hc : c ≠ 0)
    (hRTE : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, SatisfiesRTEAt c I κ B T g x μ t)
    (hIntT : IntervalIntegrable (fun μ ↦ deriv (fun s ↦ I g x μ s) t) volume (-1) 1)
    (hIntX : IntervalIntegrable (fun μ ↦ μ * deriv (fun y ↦ I g y μ t) x) volume (-1) 1)
    (hIntI : IntervalIntegrable (fun μ ↦ I g x μ t) volume (-1) 1)
    (hDerivT : HasDerivAt (fun s ↦ ∫ μ in (-1 : ℝ)..1, I g x μ s)
      (∫ μ in (-1 : ℝ)..1, deriv (fun u ↦ I g x μ u) t) t)
    (hDerivX : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * I g y μ t)
      (∫ μ in (-1 : ℝ)..1, μ * deriv (fun z ↦ I g z μ t) x) x) :
    SatisfiesMultigroupLOQDEnergyAt c (fun g y s ↦ groupEnergyDensity c (fun μ ↦ I g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ I g y μ s)) κ B T g x t := by
  rw [satisfiesMultigroupLOQDEnergyAt_iff]
  have hLHS :
      (∫ μ in (-1 : ℝ)..1, (1 / c) * deriv (fun s ↦ I g x μ s) t +
          μ * deriv (fun y ↦ I g y μ t) x + κ g (T x t) * I g x μ t) =
      ∫ μ in (-1 : ℝ)..1, κ g (T x t) * B g (T x t) := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    exact (satisfiesRTEAt_iff ..).mp (hRTE μ hμ)
  rw [intervalIntegral.integral_add ((hIntT.const_mul (1 / c)).add hIntX)
      (hIntI.const_mul (κ g (T x t))),
    intervalIntegral.integral_add (hIntT.const_mul (1 / c)) hIntX,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hLHS
  have hdt : deriv (fun s ↦ groupEnergyDensity c (fun μ ↦ I g x μ s)) t =
      (1 / c) * ∫ μ in (-1 : ℝ)..1, deriv (fun s ↦ I g x μ s) t := by
    simp only [groupEnergyDensity_apply, deriv_const_mul_field]
    rw [hDerivT.deriv]
  have hdx : deriv (fun y ↦ groupFlux (fun μ ↦ I g y μ t)) x =
      ∫ μ in (-1 : ℝ)..1, μ * deriv (fun y ↦ I g y μ t) x := by
    simp only [groupFlux_apply]
    exact hDerivX.deriv
  rw [hdt, hdx, groupEnergyDensity_apply]
  have hAbsorb : c * κ g (T x t) * ((1 / c) * ∫ μ in (-1 : ℝ)..1, I g x μ t) =
      κ g (T x t) * ∫ μ in (-1 : ℝ)..1, I g x μ t := by field_simp
  rw [hAbsorb]
  linarith

/-- Integrating `μ` times the continuous RTE over `μ ∈ [-1, 1]` yields the multigroup LOQD flux
equation when `c ≠ 0`, `∫_{-1}^1 I_g dμ ≠ 0` continuously at `x`, and differentiation commutes
with the angular integrals. -/
theorem satisfiesMultigroupLOQDFluxAt_of_satisfiesRTEAt {G : ℕ} {c : ℝ}
    {I : Fin G → ℝ → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {g : Fin G} {x t : ℝ}
    (hc : c ≠ 0) (hI : (∫ μ in (-1 : ℝ)..1, I g x μ t) ≠ 0)
    (hRTE : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, SatisfiesRTEAt c I κ B T g x μ t)
    (hIntT : IntervalIntegrable (fun μ ↦ μ * deriv (fun s ↦ I g x μ s) t) volume (-1) 1)
    (hIntX : IntervalIntegrable (fun μ ↦ μ ^ 2 * deriv (fun y ↦ I g y μ t) x) volume (-1) 1)
    (hIntF : IntervalIntegrable (fun μ ↦ μ * I g x μ t) volume (-1) 1)
    (hDerivT : HasDerivAt (fun s ↦ ∫ μ in (-1 : ℝ)..1, μ * I g x μ s)
      (∫ μ in (-1 : ℝ)..1, μ * deriv (fun u ↦ I g x μ u) t) t)
    (hDerivX : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I g y μ t)
      (∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun z ↦ I g z μ t) x) x)
    (hContI : ContinuousAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, I g y μ t) x) :
    SatisfiesMultigroupLOQDFluxAt c (fun g y s ↦ groupEnergyDensity c (fun μ ↦ I g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ I g y μ s))
      (fun g y s ↦ eddingtonFactor (fun μ ↦ I g y μ s)) κ T g x t := by
  rw [satisfiesMultigroupLOQDFluxAt_iff]
  have hEq :
      (∫ μ in (-1 : ℝ)..1, (1 / c) * (μ * deriv (fun s ↦ I g x μ s) t) +
          μ ^ 2 * deriv (fun y ↦ I g y μ t) x + κ g (T x t) * (μ * I g x μ t)) =
      ∫ μ in (-1 : ℝ)..1, (κ g (T x t) * B g (T x t)) * μ := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have hpt := congrArg (fun z ↦ μ * z) ((satisfiesRTEAt_iff ..).mp (hRTE μ hμ))
    linarith
  have hRHSZero : (∫ μ in (-1 : ℝ)..1, (κ g (T x t) * B g (T x t)) * μ) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hRHSZero,
    intervalIntegral.integral_add ((hIntT.const_mul (1 / c)).add hIntX)
      (hIntF.const_mul (κ g (T x t))),
    intervalIntegral.integral_add (hIntT.const_mul (1 / c)) hIntX,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hEq
  have hdt : deriv (fun s ↦ groupFlux (fun μ ↦ I g x μ s)) t =
      ∫ μ in (-1 : ℝ)..1, μ * deriv (fun s ↦ I g x μ s) t := by
    simp only [groupFlux_apply]
    exact hDerivT.deriv
  have hdx : c * deriv (fun y ↦ eddingtonFactor (fun μ ↦ I g y μ t) *
        groupEnergyDensity c (fun μ ↦ I g y μ t)) x =
      ∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun y ↦ I g y μ t) x :=
    deriv_eddington_mul_energy_eq (I := fun y μ ↦ I g y μ t) hc hI hDerivX hContI
  rw [hdt, hdx, groupFlux_apply]
  exact hEq

end MultigroupLOQD

/-! ### Effective grey LOQD and grey MEB equations -/

section GreyLOQD

/-- Spectrum-averaged factor `ᾱ_H = (∑_g α_g H_g) / (∑_g H_g)`. -/
noncomputable def spectrumAvg {G : ℕ} (α H : Fin G → ℝ) : ℝ :=
  (∑ g : Fin G, α g * H g) / ∑ g : Fin G, H g

lemma spectrumAvg_def {G : ℕ} (α H : Fin G → ℝ) :
    spectrumAvg α H = (∑ g : Fin G, α g * H g) / ∑ g : Fin G, H g := rfl

@[simp, grind =]
lemma spectrumAvg_apply {G : ℕ} (α H : Fin G → ℝ) :
    spectrumAvg α H = (∑ g : Fin G, α g * H g) / ∑ g : Fin G, H g := rfl

/-- Clearing the denominator in `spectrumAvg α H` when `∑_g H_g ≠ 0`. -/
lemma spectrumAvg_mul_sum {G : ℕ} (α H : Fin G → ℝ) (hH : ∑ g : Fin G, H g ≠ 0) :
    spectrumAvg α H * ∑ g : Fin G, H g = ∑ g : Fin G, α g * H g := by
  rw [spectrumAvg_def, div_mul_cancel₀ _ hH]

/-- Group-independent collapse: when `α_g = α₀` for all `g` and `∑_g H_g ≠ 0`, `ᾱ_H = α₀`. -/
theorem spectrumAvg_eq_of_forall_eq {G : ℕ} {α H : Fin G → ℝ} {α₀ : ℝ}
    (hα : ∀ g, α g = α₀) (hH : ∑ g : Fin G, H g ≠ 0) : spectrumAvg α H = α₀ := by
  rw [spectrumAvg_def]
  have hNum : ∑ g : Fin G, α g * H g = α₀ * ∑ g : Fin G, H g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hα g]
  rw [hNum, mul_div_cancel_right₀ _ hH]

/-- Group-independent collapse for a constant function `fun _ ↦ α₀` when `∑_g H_g ≠ 0`. -/
theorem spectrumAvg_const {G : ℕ} (α₀ : ℝ) {H : Fin G → ℝ} (hH : ∑ g : Fin G, H g ≠ 0) :
    spectrumAvg (fun _ ↦ α₀) H = α₀ :=
  spectrumAvg_eq_of_forall_eq (fun _ ↦ rfl) hH

/-- Lower convex bound for `spectrumAvg` with nonnegative weights of positive total sum. -/
theorem le_spectrumAvg {G : ℕ} {α H : Fin G → ℝ} {m : ℝ}
    (hm : ∀ g, m ≤ α g) (hH_nonneg : ∀ g, 0 ≤ H g) (hH_pos : 0 < ∑ g : Fin G, H g) :
    m ≤ spectrumAvg α H := by
  rw [spectrumAvg_def, le_div_iff₀ hH_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hm g) (hH_nonneg g)

/-- Upper convex bound for `spectrumAvg` with nonnegative weights of positive total sum. -/
theorem spectrumAvg_le {G : ℕ} {α H : Fin G → ℝ} {M : ℝ}
    (hM : ∀ g, α g ≤ M) (hH_nonneg : ∀ g, 0 ≤ H g) (hH_pos : 0 < ∑ g : Fin G, H g) :
    spectrumAvg α H ≤ M := by
  rw [spectrumAvg_def, div_le_iff₀ hH_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hM g) (hH_nonneg g)

/-- On nonempty group sets (`[NeZero G]`), `spectrumAvg` is bounded below by `min_g α_g`. -/
theorem min'_le_spectrumAvg {G : ℕ} [NeZero G] {α H : Fin G → ℝ}
    (hH_nonneg : ∀ g, 0 ≤ H g) (hH_pos : 0 < ∑ g : Fin G, H g) :
    Finset.univ.inf' Finset.univ_nonempty α ≤ spectrumAvg α H :=
  le_spectrumAvg (fun g ↦ Finset.inf'_le α (Finset.mem_univ g)) hH_nonneg hH_pos

/-- On nonempty group sets (`[NeZero G]`), `spectrumAvg` is bounded above by `max_g α_g`. -/
theorem spectrumAvg_le_max' {G : ℕ} [NeZero G] {α H : Fin G → ℝ}
    (hH_nonneg : ∀ g, 0 ≤ H g) (hH_pos : 0 < ∑ g : Fin G, H g) :
    spectrumAvg α H ≤ Finset.univ.sup' Finset.univ_nonempty α :=
  spectrumAvg_le (fun g ↦ Finset.le_sup' α (Finset.mem_univ g)) hH_nonneg hH_pos

/-- Grey consistency factor `η̄ = (∑_g (κ_g - κ̄_{|F|}) F_g) / (∑_g E_g)`. -/
noncomputable def greyConsistencyFactor {G : ℕ} (κ E F : Fin G → ℝ) : ℝ :=
  (∑ g : Fin G, (κ g - spectrumAvg κ (fun g' ↦ |F g'|)) * F g) / ∑ g : Fin G, E g

lemma greyConsistencyFactor_def {G : ℕ} (κ E F : Fin G → ℝ) :
    greyConsistencyFactor κ E F =
      (∑ g : Fin G, (κ g - spectrumAvg κ (fun g' ↦ |F g'|)) * F g) / ∑ g : Fin G, E g := rfl

@[simp, grind =]
lemma greyConsistencyFactor_apply {G : ℕ} (κ E F : Fin G → ℝ) :
    greyConsistencyFactor κ E F =
      (∑ g : Fin G, (κ g - spectrumAvg κ (fun g' ↦ |F g'|)) * F g) / ∑ g : Fin G, E g := rfl

/-- Total grey radiation energy density `E = ∑_g E_g`. -/
def totalEnergyDensity {G : ℕ} (E : Fin G → ℝ) : ℝ := ∑ g : Fin G, E g

lemma totalEnergyDensity_def {G : ℕ} (E : Fin G → ℝ) :
    totalEnergyDensity E = ∑ g : Fin G, E g := rfl

@[simp, grind =]
lemma totalEnergyDensity_apply {G : ℕ} (E : Fin G → ℝ) :
    totalEnergyDensity E = ∑ g : Fin G, E g := rfl

/-- Total grey radiation flux `F = ∑_g F_g`. -/
def totalFlux {G : ℕ} (F : Fin G → ℝ) : ℝ := ∑ g : Fin G, F g

lemma totalFlux_def {G : ℕ} (F : Fin G → ℝ) : totalFlux F = ∑ g : Fin G, F g := rfl

@[simp, grind =]
lemma totalFlux_apply {G : ℕ} (F : Fin G → ℝ) : totalFlux F = ∑ g : Fin G, F g := rfl

/-- Cancellation identity for the grey flux absorption and consistency terms when `∑_g E_g ≠ 0`:
`κ̄_{|F|} (∑_g F_g) + η̄ (∑_g E_g) = ∑_g κ_g F_g`. -/
lemma greyConsistencyFactor_mul_sum {G : ℕ} (κ E F : Fin G → ℝ) (hE : ∑ g : Fin G, E g ≠ 0) :
    spectrumAvg κ (fun g' ↦ |F g'|) * ∑ g : Fin G, F g +
        greyConsistencyFactor κ E F * ∑ g : Fin G, E g = ∑ g : Fin G, κ g * F g := by
  rw [greyConsistencyFactor_def, div_mul_cancel₀ _ hE]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma grey_absorption_eq {G : ℕ} (c : ℝ) (κ E : Fin G → ℝ) (hE : ∑ g : Fin G, E g ≠ 0) :
    c * spectrumAvg κ E * ∑ g : Fin G, E g = ∑ g : Fin G, c * κ g * E g := by
  calc
    c * spectrumAvg κ E * ∑ g : Fin G, E g = c * (spectrumAvg κ E * ∑ g : Fin G, E g) := by ring
    _ = c * ∑ g : Fin G, κ g * E g := by rw [spectrumAvg_mul_sum _ _ hE]
    _ = ∑ g : Fin G, c * κ g * E g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring

private lemma grey_planck_emission_eq {G : ℕ} {c a_R Tval : ℝ} {κ B : Fin G → ℝ}
    (hPlanck : 2 * ∑ g : Fin G, B g = c * a_R * Tval ^ 4) (hB : ∑ g : Fin G, B g ≠ 0) :
    c * spectrumAvg κ B * a_R * Tval ^ 4 = ∑ g : Fin G, 2 * κ g * B g := by
  rw [spectrumAvg_def]
  have hNum : ∑ g : Fin G, 2 * κ g * B g = 2 * ∑ g : Fin G, κ g * B g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hNum]
  calc
    c * ((∑ g : Fin G, κ g * B g) / ∑ g : Fin G, B g) * a_R * Tval ^ 4
        = ((∑ g : Fin G, κ g * B g) / ∑ g : Fin G, B g) * (c * a_R * Tval ^ 4) := by ring
    _ = ((∑ g : Fin G, κ g * B g) / ∑ g : Fin G, B g) * (2 * ∑ g : Fin G, B g) := by rw [hPlanck]
    _ = 2 * (((∑ g : Fin G, κ g * B g) / ∑ g : Fin G, B g) * ∑ g : Fin G, B g) := by ring
    _ = 2 * ∑ g : Fin G, κ g * B g := by rw [div_mul_cancel₀ _ hB]

private lemma deriv_spectrumAvg_mul_totalEnergy_eq {G : ℕ} {E f : Fin G → ℝ → ℝ} {x : ℝ}
    (hE : ∑ g : Fin G, E g x ≠ 0)
    (hEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ E g y) x)
    (hfEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ f g y * E g y) x) :
    deriv (fun y ↦ spectrumAvg (fun g ↦ f g y) (fun g ↦ E g y) *
        totalEnergyDensity (fun g ↦ E g y)) x = ∑ g : Fin G, deriv (fun y ↦ f g y * E g y) x := by
  have hContSum : ContinuousAt (fun y ↦ ∑ g : Fin G, E g y) x :=
    (DifferentiableAt.fun_sum fun g _ ↦ hEdiff g).continuousAt
  have hEvNe : ∀ᶠ y in nhds x, ∑ g : Fin G, E g y ≠ 0 := hContSum.eventually_ne hE
  have hEvEq :
      (fun y ↦ spectrumAvg (fun g ↦ f g y) (fun g ↦ E g y) *
          totalEnergyDensity (fun g ↦ E g y)) =ᶠ[nhds x] fun y ↦ ∑ g : Fin G, f g y * E g y := by
    filter_upwards [hEvNe] with y hy
    rw [totalEnergyDensity_apply, spectrumAvg_mul_sum _ _ hy]
  rw [hEvEq.deriv_eq, deriv_fun_sum fun g _ ↦ hfEdiff g]

section GreyDefs

variable {G : ℕ} (c a_R : ℝ) (ε : ℝ → ℝ) (E F f : Fin G → ℝ → ℝ → ℝ)
  (κ B : Fin G → ℝ → ℝ) (T : ℝ → ℝ → ℝ)

/-- Effective grey LOQD energy equation at `(x, t)`:
`∂_t E + ∂_x F + c κ̄_E E = c κ̄_B a_R T^4`. -/
noncomputable def SatisfiesGreyLOQDEnergyAt (x t : ℝ) : Prop :=
  deriv (fun s ↦ totalEnergyDensity (fun g ↦ E g x s)) t +
      deriv (fun y ↦ totalFlux (fun g ↦ F g y t)) x +
      c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
        totalEnergyDensity (fun g ↦ E g x t) =
    c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4

lemma satisfiesGreyLOQDEnergyAt_def (x t : ℝ) :
    SatisfiesGreyLOQDEnergyAt c a_R E F κ B T x t =
      (deriv (fun s ↦ totalEnergyDensity (fun g ↦ E g x s)) t +
        deriv (fun y ↦ totalFlux (fun g ↦ F g y t)) x +
        c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
          totalEnergyDensity (fun g ↦ E g x t) =
        c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4) := rfl

@[simp, grind =]
lemma satisfiesGreyLOQDEnergyAt_iff (x t : ℝ) :
    SatisfiesGreyLOQDEnergyAt c a_R E F κ B T x t ↔
      (deriv (fun s ↦ totalEnergyDensity (fun g ↦ E g x s)) t +
        deriv (fun y ↦ totalFlux (fun g ↦ F g y t)) x +
        c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
          totalEnergyDensity (fun g ↦ E g x t) =
        c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4) :=
  Iff.rfl

/-- Effective grey LOQD flux equation at `(x, t)`:
`(1 / c) ∂_t F + c ∂_x (f̄_E E) + κ̄_{|F|} F + η̄ E = 0`. -/
noncomputable def SatisfiesGreyLOQDFluxAt (x t : ℝ) : Prop :=
  (1 / c) * deriv (fun s ↦ totalFlux (fun g ↦ F g x s)) t +
      c * deriv (fun y ↦ spectrumAvg (fun g ↦ f g y t) (fun g ↦ E g y t) *
        totalEnergyDensity (fun g ↦ E g y t)) x +
      spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ |F g x t|) * totalFlux (fun g ↦ F g x t) +
      greyConsistencyFactor (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) (fun g ↦ F g x t) *
        totalEnergyDensity (fun g ↦ E g x t) = 0

lemma satisfiesGreyLOQDFluxAt_def (x t : ℝ) :
    SatisfiesGreyLOQDFluxAt c E F f κ T x t =
      ((1 / c) * deriv (fun s ↦ totalFlux (fun g ↦ F g x s)) t +
        c * deriv (fun y ↦ spectrumAvg (fun g ↦ f g y t) (fun g ↦ E g y t) *
          totalEnergyDensity (fun g ↦ E g y t)) x +
        spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ |F g x t|) * totalFlux (fun g ↦ F g x t) +
        greyConsistencyFactor (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) (fun g ↦ F g x t) *
          totalEnergyDensity (fun g ↦ E g x t) = 0) := rfl

@[simp, grind =]
lemma satisfiesGreyLOQDFluxAt_iff (x t : ℝ) :
    SatisfiesGreyLOQDFluxAt c E F f κ T x t ↔
      ((1 / c) * deriv (fun s ↦ totalFlux (fun g ↦ F g x s)) t +
        c * deriv (fun y ↦ spectrumAvg (fun g ↦ f g y t) (fun g ↦ E g y t) *
          totalEnergyDensity (fun g ↦ E g y t)) x +
        spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ |F g x t|) * totalFlux (fun g ↦ F g x t) +
        greyConsistencyFactor (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) (fun g ↦ F g x t) *
          totalEnergyDensity (fun g ↦ E g x t) = 0) := Iff.rfl

/-- Grey form of the material energy balance (MEB) equation at `(x, t)`:
`∂_t ε(T) = c (κ̄_E E - κ̄_B a_R T^4)`. -/
noncomputable def SatisfiesGreyMEBAt (x t : ℝ) : Prop :=
  deriv (fun s ↦ ε (T x s)) t =
    c * (spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
        totalEnergyDensity (fun g ↦ E g x t) -
      spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4)

lemma satisfiesGreyMEBAt_def (x t : ℝ) :
    SatisfiesGreyMEBAt c a_R ε E κ B T x t = (deriv (fun s ↦ ε (T x s)) t =
      c * (spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
          totalEnergyDensity (fun g ↦ E g x t) -
        spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4)) := rfl

@[simp, grind =]
lemma satisfiesGreyMEBAt_iff (x t : ℝ) :
    SatisfiesGreyMEBAt c a_R ε E κ B T x t ↔ (deriv (fun s ↦ ε (T x s)) t =
      c * (spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) *
          totalEnergyDensity (fun g ↦ E g x t) -
        spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4)) := Iff.rfl

end GreyDefs

/-- Summing the multigroup LOQD energy equations over all groups `g : Fin G` produces the
effective grey LOQD energy equation under Planck normalization and nonvanishing totals. -/
theorem satisfiesGreyLOQDEnergyAt_of_multigroup {G : ℕ} {c a_R : ℝ}
    {E F : Fin G → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {x t : ℝ}
    (hMLOQD : ∀ g : Fin G, SatisfiesMultigroupLOQDEnergyAt c E F κ B T g x t)
    (hPlanck : 2 * ∑ g : Fin G, B g (T x t) = c * a_R * T x t ^ 4)
    (hE : ∑ g : Fin G, E g x t ≠ 0) (hB : ∑ g : Fin G, B g (T x t) ≠ 0)
    (hEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun s ↦ E g x s) t)
    (hFdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ F g y t) x) :
    SatisfiesGreyLOQDEnergyAt c a_R E F κ B T x t := by
  rw [satisfiesGreyLOQDEnergyAt_iff]
  simp_rw [totalEnergyDensity_apply, totalFlux_apply]
  rw [deriv_fun_sum fun g _ ↦ hEdiff g, deriv_fun_sum fun g _ ↦ hFdiff g]
  have hSum :
      ∑ g : Fin G, (deriv (fun s ↦ E g x s) t + deriv (fun y ↦ F g y t) x +
        c * κ g (T x t) * E g x t) = ∑ g : Fin G, 2 * κ g (T x t) * B g (T x t) :=
    Finset.sum_congr rfl fun g _ ↦ (satisfiesMultigroupLOQDEnergyAt_iff ..).mp (hMLOQD g)
  simp only [Finset.sum_add_distrib] at hSum
  rw [grey_absorption_eq c (fun g ↦ κ g (T x t)) (fun g ↦ E g x t) hE,
    grey_planck_emission_eq hPlanck hB]
  exact hSum

/-- Summing the multigroup LOQD flux equations over all groups `g : Fin G` produces the
effective grey LOQD flux equation under differentiability of `E_g`, `F_g`, `f_g E_g` and
nonvanishing total energy density. -/
theorem satisfiesGreyLOQDFluxAt_of_multigroup {G : ℕ} {c : ℝ}
    {E F f : Fin G → ℝ → ℝ → ℝ} {κ : Fin G → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {x t : ℝ}
    (hMLOQD : ∀ g : Fin G, SatisfiesMultigroupLOQDFluxAt c E F f κ T g x t)
    (hE : ∑ g : Fin G, E g x t ≠ 0)
    (hFdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun s ↦ F g x s) t)
    (hEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ E g y t) x)
    (hfEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ f g y t * E g y t) x) :
    SatisfiesGreyLOQDFluxAt c E F f κ T x t := by
  rw [satisfiesGreyLOQDFluxAt_iff]
  have hSum :
      ∑ g : Fin G, ((1 / c) * deriv (fun s ↦ F g x s) t +
        c * deriv (fun y ↦ f g y t * E g y t) x + κ g (T x t) * F g x t) = 0 := by
    calc
      ∑ g : Fin G, ((1 / c) * deriv (fun s ↦ F g x s) t +
          c * deriv (fun y ↦ f g y t * E g y t) x + κ g (T x t) * F g x t)
          = ∑ _ : Fin G, (0 : ℝ) :=
            Finset.sum_congr rfl fun g _ ↦ (satisfiesMultigroupLOQDFluxAt_iff ..).mp (hMLOQD g)
      _ = 0 := Finset.sum_const_zero
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  simp_rw [totalFlux_apply]
  rw [deriv_fun_sum fun g _ ↦ hFdiff g,
    deriv_spectrumAvg_mul_totalEnergy_eq (E := fun g y ↦ E g y t) (f := fun g y ↦ f g y t)
      hE hEdiff hfEdiff,
    totalEnergyDensity_apply, add_assoc, greyConsistencyFactor_mul_sum _ _ _ hE]
  exact hSum

/-- Equivalence between the multigroup MEB equation and the grey MEB equation evaluated on
`E_g = groupEnergyDensity c (I_g · x · t)`. -/
theorem satisfiesMEBAt_iff_satisfiesGreyMEBAt {G : ℕ} {c a_R : ℝ} {ε : ℝ → ℝ}
    {κ B : Fin G → ℝ → ℝ} {I : Fin G → ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {x t : ℝ}
    (hc : c ≠ 0) (hPlanck : 2 * ∑ g : Fin G, B g (T x t) = c * a_R * T x t ^ 4)
    (hE : ∑ g : Fin G, groupEnergyDensity c (fun μ ↦ I g x μ t) ≠ 0)
    (hB : ∑ g : Fin G, B g (T x t) ≠ 0) :
    SatisfiesMEBAt ε κ B I T x t ↔ SatisfiesGreyMEBAt c a_R ε
      (fun g y s ↦ groupEnergyDensity c (fun μ ↦ I g y μ s)) κ B T x t := by
  rw [satisfiesMEBAt_iff, satisfiesGreyMEBAt_iff]
  have hLHS :
      (∑ g : Fin G, κ g (T x t) * ((∫ μ in (-1 : ℝ)..1, I g x μ t) - 2 * B g (T x t))) =
      (∑ g : Fin G, c * κ g (T x t) * groupEnergyDensity c (fun μ ↦ I g x μ t)) -
        ∑ g : Fin G, 2 * κ g (T x t) * B g (T x t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← c_mul_groupEnergyDensity hc (fun μ ↦ I g x μ t)]
    ring
  have hAbs :
      c * (spectrumAvg (fun g ↦ κ g (T x t))
          (fun g ↦ groupEnergyDensity c (fun μ ↦ I g x μ t)) *
        totalEnergyDensity (fun g ↦ groupEnergyDensity c (fun μ ↦ I g x μ t))) =
      ∑ g : Fin G, c * κ g (T x t) * groupEnergyDensity c (fun μ ↦ I g x μ t) := by
    rw [totalEnergyDensity_apply, ← mul_assoc, grey_absorption_eq c _ _ hE]
  have hEm :
      c * (spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4) =
      ∑ g : Fin G, 2 * κ g (T x t) * B g (T x t) := by
    calc
      c * (spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4)
          = c * spectrumAvg (fun g ↦ κ g (T x t)) (fun g ↦ B g (T x t)) * a_R * T x t ^ 4 := by
            ring
      _ = ∑ g : Fin G, 2 * κ g (T x t) * B g (T x t) := grey_planck_emission_eq hPlanck hB
  rw [hLHS, mul_sub, hAbs, hEm]

/-- Total energy conservation law: combining the grey LOQD energy equation and the grey MEB
equation gives `∂_t (E + ε(T)) + ∂_x F = 0`. -/
theorem totalEnergyConservation_of_grey {G : ℕ} {c a_R : ℝ} {ε : ℝ → ℝ}
    {E F : Fin G → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {x t : ℝ}
    (hEnergy : SatisfiesGreyLOQDEnergyAt c a_R E F κ B T x t)
    (hMEB : SatisfiesGreyMEBAt c a_R ε E κ B T x t)
    (hEdiff : DifferentiableAt ℝ (fun s ↦ totalEnergyDensity (fun g ↦ E g x s)) t)
    (hTdiff : DifferentiableAt ℝ (fun s ↦ ε (T x s)) t) :
    deriv (fun s ↦ totalEnergyDensity (fun g ↦ E g x s) + ε (T x s)) t +
        deriv (fun y ↦ totalFlux (fun g ↦ F g y t)) x = 0 := by
  rw [satisfiesGreyLOQDEnergyAt_iff] at hEnergy
  rw [satisfiesGreyMEBAt_iff] at hMEB
  rw [deriv_fun_add hEdiff hTdiff]
  linarith

end GreyLOQD

/-! ### Backward Euler semi-discrete equations -/

section SemiDiscreteBE

section SemiDiscreteDefs

variable {G : ℕ} (c Δt a_R : ℝ) (ε : ℝ → ℝ) (Icurr Iprev : Fin G → ℝ → ℝ → ℝ)
  (Ecurr Eprev Fcurr Fprev fcurr : Fin G → ℝ → ℝ) (κ B : Fin G → ℝ → ℝ) (Tcurr Tprev : ℝ → ℝ)

/-- Backward Euler (BE) semi-discrete RTE at `(g, x, μ)`:
`(1 / (c Δt)) (I_g^n - I_g^{n-1}) + μ ∂_x I_g^n + κ_g(T^n) I_g^n = κ_g(T^n) B_g(T^n)`. -/
noncomputable def SatisfiesSemiDiscreteRTEAt (g : Fin G) (x μ : ℝ) : Prop :=
  (1 / (c * Δt)) * (Icurr g x μ - Iprev g x μ) + μ * deriv (fun y ↦ Icurr g y μ) x +
    κ g (Tcurr x) * Icurr g x μ = κ g (Tcurr x) * B g (Tcurr x)

lemma satisfiesSemiDiscreteRTEAt_def (g : Fin G) (x μ : ℝ) :
    SatisfiesSemiDiscreteRTEAt c Δt Icurr Iprev κ B Tcurr g x μ =
      ((1 / (c * Δt)) * (Icurr g x μ - Iprev g x μ) + μ * deriv (fun y ↦ Icurr g y μ) x +
        κ g (Tcurr x) * Icurr g x μ = κ g (Tcurr x) * B g (Tcurr x)) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteRTEAt_iff (g : Fin G) (x μ : ℝ) :
    SatisfiesSemiDiscreteRTEAt c Δt Icurr Iprev κ B Tcurr g x μ ↔
      ((1 / (c * Δt)) * (Icurr g x μ - Iprev g x μ) + μ * deriv (fun y ↦ Icurr g y μ) x +
        κ g (Tcurr x) * Icurr g x μ = κ g (Tcurr x) * B g (Tcurr x)) := Iff.rfl

/-- BE semi-discrete multigroup LOQD energy equation for group `g` at `x`:
`(1 / Δt) (E_g^n - E_g^{n-1}) + ∂_x F_g^n + c κ_g(T^n) E_g^n = 2 κ_g(T^n) B_g(T^n)`. -/
noncomputable def SatisfiesSemiDiscreteMLOQDEnergyAt (g : Fin G) (x : ℝ) : Prop :=
  (1 / Δt) * (Ecurr g x - Eprev g x) + deriv (fun y ↦ Fcurr g y) x +
    c * κ g (Tcurr x) * Ecurr g x = 2 * κ g (Tcurr x) * B g (Tcurr x)

lemma satisfiesSemiDiscreteMLOQDEnergyAt_def (g : Fin G) (x : ℝ) :
    SatisfiesSemiDiscreteMLOQDEnergyAt c Δt Ecurr Eprev Fcurr κ B Tcurr g x =
      ((1 / Δt) * (Ecurr g x - Eprev g x) + deriv (fun y ↦ Fcurr g y) x +
        c * κ g (Tcurr x) * Ecurr g x = 2 * κ g (Tcurr x) * B g (Tcurr x)) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteMLOQDEnergyAt_iff (g : Fin G) (x : ℝ) :
    SatisfiesSemiDiscreteMLOQDEnergyAt c Δt Ecurr Eprev Fcurr κ B Tcurr g x ↔
      ((1 / Δt) * (Ecurr g x - Eprev g x) + deriv (fun y ↦ Fcurr g y) x +
        c * κ g (Tcurr x) * Ecurr g x = 2 * κ g (Tcurr x) * B g (Tcurr x)) := Iff.rfl

/-- BE semi-discrete multigroup LOQD flux equation for group `g` at `x`:
`(1 / (c Δt)) (F_g^n - F_g^{n-1}) + c ∂_x (f_g^n E_g^n) + κ_g(T^n) F_g^n = 0`. -/
noncomputable def SatisfiesSemiDiscreteMLOQDFluxAt (g : Fin G) (x : ℝ) : Prop :=
  (1 / (c * Δt)) * (Fcurr g x - Fprev g x) + c * deriv (fun y ↦ fcurr g y * Ecurr g y) x +
    κ g (Tcurr x) * Fcurr g x = 0

lemma satisfiesSemiDiscreteMLOQDFluxAt_def (g : Fin G) (x : ℝ) :
    SatisfiesSemiDiscreteMLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr g x =
      ((1 / (c * Δt)) * (Fcurr g x - Fprev g x) + c * deriv (fun y ↦ fcurr g y * Ecurr g y) x +
        κ g (Tcurr x) * Fcurr g x = 0) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteMLOQDFluxAt_iff (g : Fin G) (x : ℝ) :
    SatisfiesSemiDiscreteMLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr g x ↔
      ((1 / (c * Δt)) * (Fcurr g x - Fprev g x) + c * deriv (fun y ↦ fcurr g y * Ecurr g y) x +
        κ g (Tcurr x) * Fcurr g x = 0) := Iff.rfl

/-- BE semi-discrete effective grey LOQD energy equation at `x`:
`(1 / Δt) (E^n - E^{n-1}) + ∂_x F^n + c κ̄_E^n E^n = c κ̄_B^n a_R (T^n)^4`. -/
noncomputable def SatisfiesSemiDiscreteGLOQDEnergyAt (x : ℝ) : Prop :=
  (1 / Δt) * (totalEnergyDensity (fun g ↦ Ecurr g x) - totalEnergyDensity (fun g ↦ Eprev g x)) +
      deriv (fun y ↦ totalFlux (fun g ↦ Fcurr g y)) x +
      c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
        totalEnergyDensity (fun g ↦ Ecurr g x) =
    c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R * Tcurr x ^ 4

lemma satisfiesSemiDiscreteGLOQDEnergyAt_def (x : ℝ) :
    SatisfiesSemiDiscreteGLOQDEnergyAt c Δt a_R Ecurr Eprev Fcurr κ B Tcurr x =
      ((1 / Δt) * (totalEnergyDensity (fun g ↦ Ecurr g x) -
          totalEnergyDensity (fun g ↦ Eprev g x)) +
        deriv (fun y ↦ totalFlux (fun g ↦ Fcurr g y)) x +
        c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
          totalEnergyDensity (fun g ↦ Ecurr g x) =
        c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R *
          Tcurr x ^ 4) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteGLOQDEnergyAt_iff (x : ℝ) :
    SatisfiesSemiDiscreteGLOQDEnergyAt c Δt a_R Ecurr Eprev Fcurr κ B Tcurr x ↔
      ((1 / Δt) * (totalEnergyDensity (fun g ↦ Ecurr g x) -
          totalEnergyDensity (fun g ↦ Eprev g x)) +
        deriv (fun y ↦ totalFlux (fun g ↦ Fcurr g y)) x +
        c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
          totalEnergyDensity (fun g ↦ Ecurr g x) =
        c * spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R *
          Tcurr x ^ 4) := Iff.rfl

/-- BE semi-discrete effective grey LOQD flux equation at `x`:
`(1 / (c Δt)) (F^n - F^{n-1}) + c ∂_x (f̄_E^n E^n) + κ̄_{|F|}^n F^n + η̄^n E^n = 0`. -/
noncomputable def SatisfiesSemiDiscreteGLOQDFluxAt (x : ℝ) : Prop :=
  (1 / (c * Δt)) * (totalFlux (fun g ↦ Fcurr g x) - totalFlux (fun g ↦ Fprev g x)) +
      c * deriv (fun y ↦ spectrumAvg (fun g ↦ fcurr g y) (fun g ↦ Ecurr g y) *
        totalEnergyDensity (fun g ↦ Ecurr g y)) x +
      spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ |Fcurr g x|) * totalFlux (fun g ↦ Fcurr g x) +
      greyConsistencyFactor (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) (fun g ↦ Fcurr g x) *
        totalEnergyDensity (fun g ↦ Ecurr g x) = 0

lemma satisfiesSemiDiscreteGLOQDFluxAt_def (x : ℝ) :
    SatisfiesSemiDiscreteGLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr x =
      ((1 / (c * Δt)) * (totalFlux (fun g ↦ Fcurr g x) - totalFlux (fun g ↦ Fprev g x)) +
        c * deriv (fun y ↦ spectrumAvg (fun g ↦ fcurr g y) (fun g ↦ Ecurr g y) *
          totalEnergyDensity (fun g ↦ Ecurr g y)) x +
        spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ |Fcurr g x|) * totalFlux (fun g ↦ Fcurr g x) +
        greyConsistencyFactor (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) (fun g ↦ Fcurr g x) *
          totalEnergyDensity (fun g ↦ Ecurr g x) = 0) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteGLOQDFluxAt_iff (x : ℝ) :
    SatisfiesSemiDiscreteGLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr x ↔
      ((1 / (c * Δt)) * (totalFlux (fun g ↦ Fcurr g x) - totalFlux (fun g ↦ Fprev g x)) +
        c * deriv (fun y ↦ spectrumAvg (fun g ↦ fcurr g y) (fun g ↦ Ecurr g y) *
          totalEnergyDensity (fun g ↦ Ecurr g y)) x +
        spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ |Fcurr g x|) * totalFlux (fun g ↦ Fcurr g x) +
        greyConsistencyFactor (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) (fun g ↦ Fcurr g x) *
          totalEnergyDensity (fun g ↦ Ecurr g x) = 0) := Iff.rfl

/-- BE semi-discrete grey MEB equation at `x`:
`(1 / Δt) (ε(T^n) - ε(T^{n-1})) = c (κ̄_E^n E^n - κ̄_B^n a_R (T^n)^4)`. -/
def SatisfiesSemiDiscreteGreyMEBAt (x : ℝ) : Prop :=
  (1 / Δt) * (ε (Tcurr x) - ε (Tprev x)) =
    c * (spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
        totalEnergyDensity (fun g ↦ Ecurr g x) -
      spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R * Tcurr x ^ 4)

lemma satisfiesSemiDiscreteGreyMEBAt_def (x : ℝ) :
    SatisfiesSemiDiscreteGreyMEBAt c Δt a_R ε Ecurr κ B Tcurr Tprev x =
      ((1 / Δt) * (ε (Tcurr x) - ε (Tprev x)) =
        c * (spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
            totalEnergyDensity (fun g ↦ Ecurr g x) -
          spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R *
            Tcurr x ^ 4)) := rfl

@[simp, grind =]
lemma satisfiesSemiDiscreteGreyMEBAt_iff (x : ℝ) :
    SatisfiesSemiDiscreteGreyMEBAt c Δt a_R ε Ecurr κ B Tcurr Tprev x ↔
      ((1 / Δt) * (ε (Tcurr x) - ε (Tprev x)) =
        c * (spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) *
            totalEnergyDensity (fun g ↦ Ecurr g x) -
          spectrumAvg (fun g ↦ κ g (Tcurr x)) (fun g ↦ B g (Tcurr x)) * a_R *
            Tcurr x ^ 4)) := Iff.rfl

end SemiDiscreteDefs

/-- Integrating the BE semi-discrete RTE over `μ ∈ [-1, 1]` yields the BE semi-discrete
multigroup LOQD energy equation. -/
theorem satisfiesSemiDiscreteMLOQDEnergyAt_of_rte {G : ℕ} {c Δt : ℝ}
    {Icurr Iprev : Fin G → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {Tcurr : ℝ → ℝ}
    {g : Fin G} {x : ℝ} (hc : c ≠ 0)
    (hRTE : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, SatisfiesSemiDiscreteRTEAt c Δt Icurr Iprev κ B Tcurr g x μ)
    (hIntCurr : IntervalIntegrable (fun μ ↦ Icurr g x μ) volume (-1) 1)
    (hIntPrev : IntervalIntegrable (fun μ ↦ Iprev g x μ) volume (-1) 1)
    (hIntX : IntervalIntegrable (fun μ ↦ μ * deriv (fun y ↦ Icurr g y μ) x) volume (-1) 1)
    (hDerivX : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * Icurr g y μ)
      (∫ μ in (-1 : ℝ)..1, μ * deriv (fun z ↦ Icurr g z μ) x) x) :
    SatisfiesSemiDiscreteMLOQDEnergyAt c Δt
      (fun g y ↦ groupEnergyDensity c (fun μ ↦ Icurr g y μ))
      (fun g y ↦ groupEnergyDensity c (fun μ ↦ Iprev g y μ))
      (fun g y ↦ groupFlux (fun μ ↦ Icurr g y μ)) κ B Tcurr g x := by
  rw [satisfiesSemiDiscreteMLOQDEnergyAt_iff]
  have hEq :
      (∫ μ in (-1 : ℝ)..1,
        (1 / (c * Δt)) * (Icurr g x μ - Iprev g x μ) +
          μ * deriv (fun y ↦ Icurr g y μ) x + κ g (Tcurr x) * Icurr g x μ) =
      ∫ μ in (-1 : ℝ)..1, κ g (Tcurr x) * B g (Tcurr x) := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    exact (satisfiesSemiDiscreteRTEAt_iff ..).mp (hRTE μ hμ)
  rw [intervalIntegral.integral_add
      (((hIntCurr.sub hIntPrev).const_mul (1 / (c * Δt))).add hIntX)
      (hIntCurr.const_mul (κ g (Tcurr x))),
    intervalIntegral.integral_add ((hIntCurr.sub hIntPrev).const_mul (1 / (c * Δt))) hIntX,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hIntCurr hIntPrev,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hEq
  have hdx : deriv (fun y ↦ groupFlux (fun μ ↦ Icurr g y μ)) x =
      ∫ μ in (-1 : ℝ)..1, μ * deriv (fun y ↦ Icurr g y μ) x := by
    simp only [groupFlux_apply]
    exact hDerivX.deriv
  rw [hdx, groupEnergyDensity_apply, groupEnergyDensity_apply]
  have hTime :
      (1 / Δt) * ((1 / c) * (∫ μ in (-1 : ℝ)..1, Icurr g x μ) -
          (1 / c) * (∫ μ in (-1 : ℝ)..1, Iprev g x μ)) =
        (1 / (c * Δt)) * ((∫ μ in (-1 : ℝ)..1, Icurr g x μ) -
          ∫ μ in (-1 : ℝ)..1, Iprev g x μ) := by ring
  have hAbs :
      c * κ g (Tcurr x) * ((1 / c) * ∫ μ in (-1 : ℝ)..1, Icurr g x μ) =
        κ g (Tcurr x) * ∫ μ in (-1 : ℝ)..1, Icurr g x μ := by field_simp
  rw [hTime, hAbs]
  linarith

/-- Integrating `μ` times the BE semi-discrete RTE over `μ ∈ [-1, 1]` yields the BE semi-discrete
multigroup LOQD flux equation. -/
theorem satisfiesSemiDiscreteMLOQDFluxAt_of_rte {G : ℕ} {c Δt : ℝ}
    {Icurr Iprev : Fin G → ℝ → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {Tcurr : ℝ → ℝ}
    {g : Fin G} {x : ℝ} (hc : c ≠ 0) (hI : (∫ μ in (-1 : ℝ)..1, Icurr g x μ) ≠ 0)
    (hRTE : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, SatisfiesSemiDiscreteRTEAt c Δt Icurr Iprev κ B Tcurr g x μ)
    (hIntCurr : IntervalIntegrable (fun μ ↦ μ * Icurr g x μ) volume (-1) 1)
    (hIntPrev : IntervalIntegrable (fun μ ↦ μ * Iprev g x μ) volume (-1) 1)
    (hIntX : IntervalIntegrable (fun μ ↦ μ ^ 2 * deriv (fun y ↦ Icurr g y μ) x) volume (-1) 1)
    (hDerivX : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * Icurr g y μ)
      (∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun z ↦ Icurr g z μ) x) x)
    (hContI : ContinuousAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, Icurr g y μ) x) :
    SatisfiesSemiDiscreteMLOQDFluxAt c Δt
      (fun g y ↦ groupEnergyDensity c (fun μ ↦ Icurr g y μ))
      (fun g y ↦ groupFlux (fun μ ↦ Icurr g y μ))
      (fun g y ↦ groupFlux (fun μ ↦ Iprev g y μ))
      (fun g y ↦ eddingtonFactor (fun μ ↦ Icurr g y μ)) κ Tcurr g x := by
  rw [satisfiesSemiDiscreteMLOQDFluxAt_iff]
  have hEq :
      (∫ μ in (-1 : ℝ)..1,
        (1 / (c * Δt)) * (μ * Icurr g x μ - μ * Iprev g x μ) +
          μ ^ 2 * deriv (fun y ↦ Icurr g y μ) x + κ g (Tcurr x) * (μ * Icurr g x μ)) =
      ∫ μ in (-1 : ℝ)..1, (κ g (Tcurr x) * B g (Tcurr x)) * μ := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have hpt := congrArg (fun z ↦ μ * z) ((satisfiesSemiDiscreteRTEAt_iff ..).mp (hRTE μ hμ))
    linarith
  have hRHSZero : (∫ μ in (-1 : ℝ)..1, (κ g (Tcurr x) * B g (Tcurr x)) * μ) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hRHSZero,
    intervalIntegral.integral_add
      (((hIntCurr.sub hIntPrev).const_mul (1 / (c * Δt))).add hIntX)
      (hIntCurr.const_mul (κ g (Tcurr x))),
    intervalIntegral.integral_add ((hIntCurr.sub hIntPrev).const_mul (1 / (c * Δt))) hIntX,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hIntCurr hIntPrev,
    intervalIntegral.integral_const_mul] at hEq
  have hdx : c * deriv (fun y ↦ eddingtonFactor (fun μ ↦ Icurr g y μ) *
        groupEnergyDensity c (fun μ ↦ Icurr g y μ)) x =
      ∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun y ↦ Icurr g y μ) x :=
    deriv_eddington_mul_energy_eq (I := fun y μ ↦ Icurr g y μ) hc hI hDerivX hContI
  rw [hdx, groupFlux_apply, groupFlux_apply]
  exact hEq

/-- Summing the BE semi-discrete multigroup LOQD energy equations yields the BE semi-discrete
effective grey LOQD energy equation. -/
theorem satisfiesSemiDiscreteGLOQDEnergyAt_of_multigroup {G : ℕ} {c Δt a_R : ℝ}
    {Ecurr Eprev Fcurr : Fin G → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {Tcurr : ℝ → ℝ} {x : ℝ}
    (hMLOQD : ∀ g : Fin G, SatisfiesSemiDiscreteMLOQDEnergyAt c Δt Ecurr Eprev Fcurr κ B Tcurr g x)
    (hPlanck : 2 * ∑ g : Fin G, B g (Tcurr x) = c * a_R * Tcurr x ^ 4)
    (hE : ∑ g : Fin G, Ecurr g x ≠ 0) (hB : ∑ g : Fin G, B g (Tcurr x) ≠ 0)
    (hFdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ Fcurr g y) x) :
    SatisfiesSemiDiscreteGLOQDEnergyAt c Δt a_R Ecurr Eprev Fcurr κ B Tcurr x := by
  rw [satisfiesSemiDiscreteGLOQDEnergyAt_iff]
  simp_rw [totalEnergyDensity_apply, totalFlux_apply]
  rw [deriv_fun_sum fun g _ ↦ hFdiff g]
  have hSum :
      ∑ g : Fin G, ((1 / Δt) * (Ecurr g x - Eprev g x) + deriv (fun y ↦ Fcurr g y) x +
        c * κ g (Tcurr x) * Ecurr g x) = ∑ g : Fin G, 2 * κ g (Tcurr x) * B g (Tcurr x) :=
    Finset.sum_congr rfl fun g _ ↦ (satisfiesSemiDiscreteMLOQDEnergyAt_iff ..).mp (hMLOQD g)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hSum
  rw [grey_absorption_eq c (fun g ↦ κ g (Tcurr x)) (fun g ↦ Ecurr g x) hE,
    grey_planck_emission_eq hPlanck hB]
  exact hSum

/-- Summing the BE semi-discrete multigroup LOQD flux equations yields the BE semi-discrete
effective grey LOQD flux equation. -/
theorem satisfiesSemiDiscreteGLOQDFluxAt_of_multigroup {G : ℕ} {c Δt : ℝ}
    {Ecurr Fcurr Fprev fcurr : Fin G → ℝ → ℝ} {κ : Fin G → ℝ → ℝ} {Tcurr : ℝ → ℝ} {x : ℝ}
    (hMLOQD : ∀ g : Fin G,
      SatisfiesSemiDiscreteMLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr g x)
    (hE : ∑ g : Fin G, Ecurr g x ≠ 0)
    (hEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ Ecurr g y) x)
    (hfEdiff : ∀ g : Fin G, DifferentiableAt ℝ (fun y ↦ fcurr g y * Ecurr g y) x) :
    SatisfiesSemiDiscreteGLOQDFluxAt c Δt Ecurr Fcurr Fprev fcurr κ Tcurr x := by
  rw [satisfiesSemiDiscreteGLOQDFluxAt_iff]
  have hSum :
      ∑ g : Fin G, ((1 / (c * Δt)) * (Fcurr g x - Fprev g x) +
        c * deriv (fun y ↦ fcurr g y * Ecurr g y) x + κ g (Tcurr x) * Fcurr g x) = 0 := by
    calc
      ∑ g : Fin G, ((1 / (c * Δt)) * (Fcurr g x - Fprev g x) +
          c * deriv (fun y ↦ fcurr g y * Ecurr g y) x + κ g (Tcurr x) * Fcurr g x)
          = ∑ _ : Fin G, (0 : ℝ) :=
            Finset.sum_congr rfl fun g _ ↦ (satisfiesSemiDiscreteMLOQDFluxAt_iff ..).mp (hMLOQD g)
      _ = 0 := Finset.sum_const_zero
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hSum
  simp_rw [totalFlux_apply]
  rw [deriv_spectrumAvg_mul_totalEnergy_eq (E := Ecurr) (f := fcurr) hE hEdiff hfEdiff,
    totalEnergyDensity_apply, add_assoc, greyConsistencyFactor_mul_sum _ _ _ hE]
  exact hSum

/-- Semi-discrete total energy balance: combining the BE grey LOQD energy equation and the BE
grey MEB equation gives `(1 / Δt) ((E^n + ε(T^n)) - (E^{n-1} + ε(T^{n-1}))) + ∂_x F^n = 0`. -/
theorem semiDiscreteTotalEnergyConservation_of_grey {G : ℕ} {c Δt a_R : ℝ} {ε : ℝ → ℝ}
    {Ecurr Eprev Fcurr : Fin G → ℝ → ℝ} {κ B : Fin G → ℝ → ℝ} {Tcurr Tprev : ℝ → ℝ} {x : ℝ}
    (hEnergy : SatisfiesSemiDiscreteGLOQDEnergyAt c Δt a_R Ecurr Eprev Fcurr κ B Tcurr x)
    (hMEB : SatisfiesSemiDiscreteGreyMEBAt c Δt a_R ε Ecurr κ B Tcurr Tprev x) :
    (1 / Δt) * ((totalEnergyDensity (fun g ↦ Ecurr g x) + ε (Tcurr x)) -
        (totalEnergyDensity (fun g ↦ Eprev g x) + ε (Tprev x))) +
        deriv (fun y ↦ totalFlux (fun g ↦ Fcurr g y)) x = 0 := by
  rw [satisfiesSemiDiscreteGLOQDEnergyAt_iff] at hEnergy
  rw [satisfiesSemiDiscreteGreyMEBAt_iff] at hMEB
  linarith

end SemiDiscreteBE

/-! ### Concrete two-group radiative-equilibrium witness -/

section Witness

/-- Two-group constant opacities `κ 0 = 1`, `κ 1 = 2`. -/
def eqKappa : Fin 2 → ℝ → ℝ := fun g _ ↦ if g = 0 then 1 else 2

lemma eqKappa_def (g : Fin 2) (T : ℝ) : eqKappa g T = if g = 0 then 1 else 2 := rfl

@[simp, grind =]
lemma eqKappa_apply (g : Fin 2) (T : ℝ) : eqKappa g T = if g = 0 then 1 else 2 := rfl

/-- Two-group positive constant Planck emissions `B 0 = 3`, `B 1 = 5`. -/
def eqPlanck : Fin 2 → ℝ → ℝ := fun g _ ↦ if g = 0 then 3 else 5

lemma eqPlanck_def (g : Fin 2) (T : ℝ) : eqPlanck g T = if g = 0 then 3 else 5 := rfl

@[simp, grind =]
lemma eqPlanck_apply (g : Fin 2) (T : ℝ) : eqPlanck g T = if g = 0 then 3 else 5 := rfl

/-- Spatially, angularly, and temporally uniform equilibrium intensity `I_g(x, μ, t) = B_g`. -/
def eqIntensity : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun g _ _ _ ↦ if g = 0 then 3 else 5

lemma eqIntensity_def (g : Fin 2) (x μ t : ℝ) :
    eqIntensity g x μ t = if g = 0 then 3 else 5 := rfl

@[simp, grind =]
lemma eqIntensity_apply (g : Fin 2) (x μ t : ℝ) :
    eqIntensity g x μ t = if g = 0 then 3 else 5 := rfl

/-- Uniform material temperature `T(x, t) = 2`. -/
def eqTemp : ℝ → ℝ → ℝ := fun _ _ ↦ 2

lemma eqTemp_def (x t : ℝ) : eqTemp x t = 2 := rfl

@[simp, grind =]
lemma eqTemp_apply (x t : ℝ) : eqTemp x t = 2 := rfl

/-- Linear material energy density `ε(T) = T`. -/
def eqMatEnergy : ℝ → ℝ := fun T ↦ T

lemma eqMatEnergy_def (T : ℝ) : eqMatEnergy T = T := rfl

@[simp, grind =]
lemma eqMatEnergy_apply (T : ℝ) : eqMatEnergy T = T := rfl

/-- Group radiation energy density of `eqIntensity` at light speed `c = 2`. -/
lemma groupEnergyDensity_eqIntensity (g : Fin 2) (x t : ℝ) :
    groupEnergyDensity 2 (fun μ ↦ eqIntensity g x μ t) = if g = 0 then 3 else 5 := by
  rw [groupEnergyDensity_apply]
  simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul]
  fin_cases g <;> norm_num

/-- Group radiation flux of `eqIntensity`. -/
lemma groupFlux_eqIntensity (g : Fin 2) (x t : ℝ) :
    groupFlux (fun μ ↦ eqIntensity g x μ t) = 0 := by
  rw [groupFlux_apply]
  simp only [eqIntensity_apply, intervalIntegral.integral_mul_const, integral_id]
  norm_num

/-- Group Eddington factor of `eqIntensity`. -/
lemma eddingtonFactor_eqIntensity (g : Fin 2) (x t : ℝ) :
    eddingtonFactor (fun μ ↦ eqIntensity g x μ t) = 1 / 3 := by
  simp only [eqIntensity_apply]
  fin_cases g
  · exact eddingtonFactor_const (a := 3) (by norm_num)
  · exact eddingtonFactor_const (a := 5) (by norm_num)

private lemma hasDerivAt_integral_mul_sq_eqIntensity (g : Fin 2) (x t : ℝ) :
    HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * eqIntensity g y μ t)
      (∫ μ in (-1 : ℝ)..1, μ ^ 2 * deriv (fun z ↦ eqIntensity g z μ t) x) x := by
  simp only [eqIntensity_apply, intervalIntegral.integral_mul_const, integral_pow, deriv_const,
    mul_zero]
  norm_num
  exact hasDerivAt_const x _

private lemma hasDerivAt_integral_mul_eqIntensity (g : Fin 2) (x t : ℝ) :
    HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * eqIntensity g y μ t)
      (∫ μ in (-1 : ℝ)..1, μ * deriv (fun z ↦ eqIntensity g z μ t) x) x := by
  simp only [eqIntensity_apply, intervalIntegral.integral_mul_const, integral_id, deriv_const,
    mul_zero]
  norm_num
  exact hasDerivAt_const x 0

/-- The two-group radiative-equilibrium witness satisfies distinct opacities (`κ 0 ≠ κ 1`),
positive Planck emissions, strictly positive total radiation energy density `E = 8`, Eddington
factor `f_g = 1 / 3`, and simultaneously solves the continuous RTE (with boundary/initial
conditions), MEB, multigroup LOQD, grey LOQD, and grey MEB equations at `c = 2`, `a_R = 1 / 2`,
`T = 2` (matching Planck normalization `2 (B₀ + B₁) = 16 = c a_R T^4`). -/
theorem equilibriumWitness_continuous (X t₀ x t : ℝ) :
    eqKappa 0 (eqTemp x t) ≠ eqKappa 1 (eqTemp x t) ∧
    (∀ g : Fin 2, 0 < eqPlanck g (eqTemp x t)) ∧
    (∀ g : Fin 2, eddingtonFactor (fun μ ↦ eqIntensity g x μ t) = 1 / 3) ∧
    0 < totalEnergyDensity (fun g ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g x μ t)) ∧
    SatisfiesRTEOnSlab 2 eqIntensity eqKappa eqPlanck eqTemp X t₀ ∧
    SatisfiesInflowLeftBC eqIntensity (fun g μ _ ↦ eqIntensity g 0 μ 0) t₀ ∧
    SatisfiesInflowRightBC eqIntensity (fun g μ _ ↦ eqIntensity g X μ 0) X t₀ ∧
    SatisfiesRTEInitialCond eqIntensity (fun g y μ ↦ eqIntensity g y μ t₀) X t₀ ∧
    SatisfiesMEBInitialCond eqTemp (fun y ↦ eqTemp y t₀) X t₀ ∧
    SatisfiesMEBAt eqMatEnergy eqKappa eqPlanck eqIntensity eqTemp x t ∧
    (∀ g : Fin 2, SatisfiesMultigroupLOQDEnergyAt 2
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s)) eqKappa eqPlanck eqTemp g x t) ∧
    (∀ g : Fin 2, SatisfiesMultigroupLOQDFluxAt 2
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ s)) eqKappa eqTemp g x t) ∧
    SatisfiesGreyLOQDEnergyAt 2 (1 / 2)
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s)) eqKappa eqPlanck eqTemp x t ∧
    SatisfiesGreyLOQDFluxAt 2
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ s)) eqKappa eqTemp x t ∧
    SatisfiesGreyMEBAt 2 (1 / 2) eqMatEnergy
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      eqKappa eqPlanck eqTemp x t := by
  have hPlanck : 2 * ∑ g : Fin 2, eqPlanck g (eqTemp x t) = 2 * (1 / 2) * eqTemp x t ^ 4 := by
    norm_num [Fin.sum_univ_two]
  have hESum : ∑ g : Fin 2, groupEnergyDensity 2 (fun μ ↦ eqIntensity g x μ t) ≠ 0 := by
    norm_num [Fin.sum_univ_two, groupEnergyDensity_eqIntensity]
  have hBSum : ∑ g : Fin 2, eqPlanck g (eqTemp x t) ≠ 0 := by
    norm_num [Fin.sum_univ_two]
  have hRTE : SatisfiesRTEOnSlab 2 eqIntensity eqKappa eqPlanck eqTemp X t₀ := by
    rw [satisfiesRTEOnSlab_iff]
    intro g y _ _ μ _ _ s _
    rw [satisfiesRTEAt_iff]
    simp only [eqIntensity_apply, deriv_const, mul_zero, add_zero, zero_add, eqKappa_apply,
      eqPlanck_apply]
  have hMEB : SatisfiesMEBAt eqMatEnergy eqKappa eqPlanck eqIntensity eqTemp x t := by
    rw [satisfiesMEBAt_iff]
    simp only [eqMatEnergy_apply, eqTemp_apply, deriv_const, eqKappa_apply, eqIntensity_apply,
      eqPlanck_apply, intervalIntegral.integral_const, smul_eq_mul]
    norm_num [Fin.sum_univ_two]
  have hMLOQDEnergy : ∀ g : Fin 2, SatisfiesMultigroupLOQDEnergyAt 2
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s)) eqKappa eqPlanck eqTemp g x t := by
    intro g
    refine satisfiesMultigroupLOQDEnergyAt_of_satisfiesRTEAt (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    · intro μ _
      rw [satisfiesRTEAt_iff]
      simp only [eqIntensity_apply, deriv_const, mul_zero, add_zero, zero_add, eqKappa_apply,
        eqPlanck_apply]
    · simp only [eqIntensity_apply, deriv_const]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply, deriv_const, mul_zero]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul, deriv_const,
        mul_zero]
      exact hasDerivAt_const t _
    · exact hasDerivAt_integral_mul_eqIntensity g x t
  have hMLOQDFlux : ∀ g : Fin 2, SatisfiesMultigroupLOQDFluxAt 2
      (fun g y s ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ groupFlux (fun μ ↦ eqIntensity g y μ s))
      (fun g y s ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ s)) eqKappa eqTemp g x t := by
    intro g
    refine satisfiesMultigroupLOQDFluxAt_of_satisfiesRTEAt (B := eqPlanck) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul]
      fin_cases g <;> norm_num
    · intro μ _
      rw [satisfiesRTEAt_iff]
      simp only [eqIntensity_apply, deriv_const, mul_zero, add_zero, zero_add, eqKappa_apply,
        eqPlanck_apply]
    · simp only [eqIntensity_apply, deriv_const, mul_zero]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply, deriv_const, mul_zero]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply]
      exact (continuous_id.mul continuous_const).intervalIntegrable (-1) 1
    · simp only [eqIntensity_apply, intervalIntegral.integral_mul_const, integral_id, deriv_const,
        mul_zero]
      norm_num
      exact hasDerivAt_const t 0
    · exact hasDerivAt_integral_mul_sq_eqIntensity g x t
    · simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul]
      exact continuousAt_const
  refine ⟨by norm_num, fun g ↦ by fin_cases g <;> norm_num,
    fun g ↦ eddingtonFactor_eqIntensity g x t,
    by norm_num [Fin.sum_univ_two, groupEnergyDensity_eqIntensity], hRTE, ?_, ?_, ?_, ?_, hMEB,
    hMLOQDEnergy, hMLOQDFlux, ?_, ?_, ?_⟩
  · intro g μ _ _ s _; rfl
  · intro g μ _ _ s _; rfl
  · intro g y _ μ _; rfl
  · intro y _; rfl
  · exact satisfiesGreyLOQDEnergyAt_of_multigroup hMLOQDEnergy hPlanck hESum hBSum
      (fun g ↦ by simp only [groupEnergyDensity_eqIntensity]; exact differentiableAt_const _)
      (fun g ↦ by simp only [groupFlux_eqIntensity]; exact differentiableAt_const _)
  · exact satisfiesGreyLOQDFluxAt_of_multigroup hMLOQDFlux hESum
      (fun g ↦ by simp only [groupFlux_eqIntensity]; exact differentiableAt_const _)
      (fun g ↦ by simp only [groupEnergyDensity_eqIntensity]; exact differentiableAt_const _)
      (fun g ↦ by
        simp only [eddingtonFactor_eqIntensity, groupEnergyDensity_eqIntensity]
        exact differentiableAt_const _)
  · exact (satisfiesMEBAt_iff_satisfiesGreyMEBAt (by norm_num) hPlanck hESum hBSum).mp hMEB

/-- The two-group radiative-equilibrium witness simultaneously solves all backward Euler
semi-discrete equations (RTE, multigroup LOQD, grey LOQD, and grey MEB) for any `Δt : ℝ`. -/
theorem equilibriumWitness_semiDiscrete (Δt x : ℝ) :
    (∀ g : Fin 2, ∀ μ : ℝ, SatisfiesSemiDiscreteRTEAt 2 Δt
      (fun g y μ ↦ eqIntensity g y μ 0) (fun g y μ ↦ eqIntensity g y μ 0)
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) g x μ) ∧
    (∀ g : Fin 2, SatisfiesSemiDiscreteMLOQDEnergyAt 2 Δt
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) g x) ∧
    (∀ g : Fin 2, SatisfiesSemiDiscreteMLOQDFluxAt 2 Δt
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ 0))
      eqKappa (fun y ↦ eqTemp y 0) g x) ∧
    SatisfiesSemiDiscreteGLOQDEnergyAt 2 Δt (1 / 2)
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) x ∧
    SatisfiesSemiDiscreteGLOQDFluxAt 2 Δt
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ 0))
      eqKappa (fun y ↦ eqTemp y 0) x ∧
    SatisfiesSemiDiscreteGreyMEBAt 2 Δt (1 / 2) eqMatEnergy
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) (fun y ↦ eqTemp y 0) x := by
  have hPlanck : 2 * ∑ g : Fin 2, eqPlanck g (eqTemp x 0) = 2 * (1 / 2) * eqTemp x 0 ^ 4 := by
    norm_num [Fin.sum_univ_two]
  have hESum : ∑ g : Fin 2, groupEnergyDensity 2 (fun μ ↦ eqIntensity g x μ 0) ≠ 0 := by
    norm_num [Fin.sum_univ_two, groupEnergyDensity_eqIntensity]
  have hBSum : ∑ g : Fin 2, eqPlanck g (eqTemp x 0) ≠ 0 := by
    norm_num [Fin.sum_univ_two]
  have hRTE : ∀ g : Fin 2, ∀ μ : ℝ, SatisfiesSemiDiscreteRTEAt 2 Δt
      (fun g y μ ↦ eqIntensity g y μ 0) (fun g y μ ↦ eqIntensity g y μ 0)
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) g x μ := by
    intro g μ
    rw [satisfiesSemiDiscreteRTEAt_iff]
    simp only [eqIntensity_apply, sub_self, mul_zero, deriv_const, zero_add, eqKappa_apply,
      eqPlanck_apply]
  have hMLOQDEnergy : ∀ g : Fin 2, SatisfiesSemiDiscreteMLOQDEnergyAt 2 Δt
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      eqKappa eqPlanck (fun y ↦ eqTemp y 0) g x := by
    intro g
    refine satisfiesSemiDiscreteMLOQDEnergyAt_of_rte (by norm_num) (fun μ _ ↦ hRTE g μ) ?_ ?_ ?_ ?_
    · simp only [eqIntensity_apply]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply]
      exact intervalIntegrable_const
    · simp only [eqIntensity_apply, deriv_const, mul_zero]
      exact intervalIntegrable_const
    · exact hasDerivAt_integral_mul_eqIntensity g x 0
  have hMLOQDFlux : ∀ g : Fin 2, SatisfiesSemiDiscreteMLOQDFluxAt 2 Δt
      (fun g y ↦ groupEnergyDensity 2 (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ groupFlux (fun μ ↦ eqIntensity g y μ 0))
      (fun g y ↦ eddingtonFactor (fun μ ↦ eqIntensity g y μ 0))
      eqKappa (fun y ↦ eqTemp y 0) g x := by
    intro g
    refine satisfiesSemiDiscreteMLOQDFluxAt_of_rte (B := eqPlanck) (by norm_num) ?_
      (fun μ _ ↦ hRTE g μ) ?_ ?_ ?_ ?_ ?_
    · simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul]
      fin_cases g <;> norm_num
    · simp only [eqIntensity_apply]
      exact (continuous_id.mul continuous_const).intervalIntegrable (-1) 1
    · simp only [eqIntensity_apply]
      exact (continuous_id.mul continuous_const).intervalIntegrable (-1) 1
    · simp only [eqIntensity_apply, deriv_const, mul_zero]
      exact intervalIntegrable_const
    · exact hasDerivAt_integral_mul_sq_eqIntensity g x 0
    · simp only [eqIntensity_apply, intervalIntegral.integral_const, smul_eq_mul]
      exact continuousAt_const
  refine ⟨hRTE, hMLOQDEnergy, hMLOQDFlux, ?_, ?_, ?_⟩
  · exact satisfiesSemiDiscreteGLOQDEnergyAt_of_multigroup hMLOQDEnergy hPlanck hESum hBSum
      (fun g ↦ by simp only [groupFlux_eqIntensity]; exact differentiableAt_const _)
  · exact satisfiesSemiDiscreteGLOQDFluxAt_of_multigroup hMLOQDFlux hESum
      (fun g ↦ by simp only [groupEnergyDensity_eqIntensity]; exact differentiableAt_const _)
      (fun g ↦ by
        simp only [eddingtonFactor_eqIntensity, groupEnergyDensity_eqIntensity]
        exact differentiableAt_const _)
  · rw [satisfiesSemiDiscreteGreyMEBAt_iff]
    simp only [eqMatEnergy_apply, eqTemp_apply, sub_self, mul_zero, eqKappa_apply,
      groupEnergyDensity_eqIntensity, eqPlanck_apply, totalEnergyDensity_apply, spectrumAvg_apply]
    norm_num [Fin.sum_univ_two]

end Witness

end Papers.arxiv_2103_02726
