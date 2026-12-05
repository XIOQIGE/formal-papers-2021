module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Legatiuk, "Mathematical modelling by
   help of category theory: models and relations between them", arXiv:2108.06288 (v1),
   https://arxiv.org/abs/2108.06288. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2108_06288.Convertible
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Illustrative Examples: Beam Theories and Bridge Aerodynamic Models

This module formalizes Section 5 of Dmitrii Legatiuk,
*"Mathematical modelling by help of category theory: models and relations between them"*
(`arXiv:2108.06288` v1, lines 394–613), covering both illustrative engineering model categories:

1. **Beam theories (`Beam` category, Section 5.1, Table 1, lines 398–501)**:
   - Models the six physical modelling assumptions (`BeamAssumption`, indexed by the 6 rows of
     Table 1):
     - Timoshenko theory (`setT`: assumptions `{1, 2, 3, 4}`),
     - Rayleigh theory (`setR`: assumptions `{1, 2, 3, 4, 5}`),
     - Bernoulli–Euler theory (`setBE`: all 6 assumptions `{1, 2, 3, 4, 5, 6}`).
   - Defines the actual 1D dynamic PDE operators on `ℝ × ℝ` (`(x, t)` space–time) for:
     - Bernoulli–Euler equation (`A`: `ρ F ∂²u/∂t² + E I_y ∂⁴u/∂x⁴ = 0`),
     - Rayleigh equation (`B`: `ρ F ∂²u/∂t² + E I_y ∂⁴u/∂x⁴ - ρ I_y ∂⁴u/(∂x²∂t²) = 0`),
     - Timoshenko fourth-order scalar PDE (`C₁`), and
     - Timoshenko coupled two-field PDE system (`C₂`: `u(x, t)` and `φ(x, t)`).
   - Proves the exact PDE elimination theorem (`timoshenkoSystem_implies_scalar`): every `C⁴`
     solution `(u, φ)` of the coupled Timoshenko system `C₂` with nonzero `κ, μ, F` solves the
     fourth-order scalar Timoshenko PDE `C₁`, yielding a genuine natural transformation between
     solution-set functors (`timoshenko_convertibleFormulations`) over `setT`.
   - Proves `beam_properties`: `beamCategory` is finite (3 objects), totally ordered
     (`setT < setR < setBE`), with unique most complex object `setT` (initial under `⊆`, terminal
     under `⊇`) and unique simplest object `setBE` (terminal under `⊆`, initial under `⊇`).

2. **Bridge aerodynamic models (`AeroModel` category, Section 5.2, lines 502–612)**:
   - Models the exact 11 aerodynamic model objects (`AeroModelId`: `LST`, `ST`, `QS`, `LQS`, `LU`,
     `MQS`, `MBM`, `CQS`, `HNL`, `MNL`, `NLU`) with concrete finite assumption sets realizing the
     exact comparability Hasse diagram from lines 511–539 (all 14 generating edges `f₁, ..., f₁₄`).
   - Proves `aero_properties`: `aeroModelCategory` has cardinality 11, is strictly partially
     ordered (`IsPartiallyOrderedOnly`), has unique most complex object `NLU` and unique simplest
     object `LST`, and realizes all 14 diagram arrows `f₁..f₁₄` in `aeroModelCategory.Objᵒᵖ`.
   - Proves `aero_five_chains`: exhibits the exact 5 totally ordered maximal subcategories from
     lines 548–608 (chains `1.` through `5.`), proving they are pairwise distinct totally ordered
     subcategories of `aeroModelCategory`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_06288.ModellingExamples`:

- `ModellingExamples.BeamAssumption`, `ModellingExamples.setT`, `ModellingExamples.setR`,
  `ModellingExamples.setBE`, `ModellingExamples.beamCategory`: the three beam-theory assumption sets
  and `ModelCategory` from Table 1.
- `ModellingExamples.SatisfiesBernoulliEuler`, `ModellingExamples.SatisfiesRayleigh`,
  `ModellingExamples.SatisfiesTimoshenkoScalar`, `ModellingExamples.SatisfiesTimoshenkoSystem`:
  the actual space–time PDEs for models `A`, `B`, `C₁`, and `C₂`.
- `ModellingExamples.timoshenkoSystem_implies_scalar`, `ModellingExamples.beam_properties`,
  `ModellingExamples.timoshenko_convertibleFormulations`: PDE elimination from `C₂` to `C₁`,
  total-order / extremal verification, and one-way convertible-models natural transformation
  `C₂ → C₁` over `setT`.
- `ModellingExamples.AeroModelId`, `ModellingExamples.aeroSet`,
  `ModellingExamples.aeroModelCategory`: the 11-object bridge aerodynamic model category from
  Section 5.2.
- `ModellingExamples.aero_properties`, `ModellingExamples.aero_diagram_arrows`,
  `ModellingExamples.aero_five_chains`: proof that `aeroModelCategory` is properly partially ordered
  with extrema `NLU` and `LST`, realizes all 14 generating morphisms `f₁..f₁₄`, and contains the
  exact 5 totally ordered subcategories.

## Source correspondence

Compiled source: `Mathematics_Legatiuk.tex` (`arXiv:2108.06288` v1).

- Section 5.1 (lines 398–501, Table 1):
  `ModellingExamples.BeamAssumption`, `ModellingExamples.beamCategory`,
  `ModellingExamples.SatisfiesBernoulliEuler`, `ModellingExamples.SatisfiesRayleigh`,
  `ModellingExamples.SatisfiesTimoshenkoScalar`, `ModellingExamples.SatisfiesTimoshenkoSystem`,
  `ModellingExamples.timoshenkoSystem_implies_scalar`, `ModellingExamples.beam_properties`,
  `ModellingExamples.timoshenko_convertibleFormulations`.
- Section 5.2 (lines 502–612):
  `ModellingExamples.AeroModelId`, `ModellingExamples.aeroSet`,
  `ModellingExamples.aeroModelCategory`, `ModellingExamples.aero_properties`,
  `ModellingExamples.aero_diagram_arrows`, `ModellingExamples.aero_five_chains`.

## Formalization notes

See `README.md#formalization-notes` regarding the dual arrow orientation in Section 5 vs.
Section 3 (`⊆` vs. `⊇`), the one-way convertibility witness `C₂ → C₁`, and the harmless `$rho$`
typo at line 423.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Papers.arxiv_2108_06288

namespace ModellingExamples

/-! ### 1. Section 5.1: Beam Theories (`Beam`) -/

/-- The six modelling assumptions of 1D transverse beam vibration theories listed in Table 1
(`\label{table_assumptions_beams}`). -/
inductive BeamAssumption : Type
  | planeCrossSections
  | infinitesimalNormalStress
  | constantCrossSection
  | homogeneousIsotropic
  | perpendicularAfterDeformation
  | omitRotationInertia
  deriving DecidableEq

/-- Assumption set of Timoshenko beam theory (`{1, 2, 3, 4}` in Table 1). -/
def setT : AssumptionSet BeamAssumption :=
  ⟨{ .planeCrossSections, .infinitesimalNormalStress, .constantCrossSection,
     .homogeneousIsotropic }, by simp⟩

/-- Assumption set of Rayleigh beam theory (`{1, 2, 3, 4, 5}` in Table 1). -/
def setR : AssumptionSet BeamAssumption :=
  ⟨{ .planeCrossSections, .infinitesimalNormalStress, .constantCrossSection,
     .homogeneousIsotropic, .perpendicularAfterDeformation }, by simp⟩

/-- Assumption set of Bernoulli–Euler beam theory (`{1, 2, 3, 4, 5, 6}` in Table 1). -/
def setBE : AssumptionSet BeamAssumption :=
  ⟨{ .planeCrossSections, .infinitesimalNormalStress, .constantCrossSection,
     .homogeneousIsotropic, .perpendicularAfterDeformation, .omitRotationInertia }, by simp⟩

/-- The strict assumption-inclusion chain `setT < setR < setBE` (so Timoshenko has the highest
complexity, Rayleigh is intermediate, and Bernoulli–Euler is the simplest). -/
theorem beam_strict_order :
    AssumptionSet.MoreComplex setT setR ∧ AssumptionSet.MoreComplex setR setBE := by
  refine ⟨?_, ?_⟩
  · rw [AssumptionSet.moreComplex_iff_subset_not_subset]
    refine ⟨by intro a ha; simp [setT, setR] at ha ⊢; tauto, fun h ↦ ?_⟩
    have : BeamAssumption.perpendicularAfterDeformation ∈ setT.assumptions :=
      h (by simp [setR])
    simp [setT] at this
  · rw [AssumptionSet.moreComplex_iff_subset_not_subset]
    refine ⟨by intro a ha; simp [setR, setBE] at ha ⊢; tauto, fun h ↦ ?_⟩
    have : BeamAssumption.omitRotationInertia ∈ setR.assumptions :=
      h (by simp [setBE])
    simp [setR] at this

/-- Label of a beam PDE formulation (`A`, `B`, `C₁`, `C₂`). -/
inductive BeamFormulationTag : Type
  | bernoulliEuler
  | rayleigh
  | timoshenkoScalar
  | timoshenkoSystem
  deriving DecidableEq

/-- The category `Beam` of 1D transverse beam models (dimension `1`), with objects
`{setBE, setR, setT}`. -/
noncomputable def beamCategory : ModelCategory BeamAssumption BeamFormulationTag where
  dimension := 1
  objs := { setBE, setR, setT }
  formalization A :=
    let _ := Classical.propDecidable
    if A.1 = setBE then .bernoulliEuler
    else if A.1 = setR then .rayleigh
    else .timoshenkoScalar

/-- Space–time domain `ℝ × ℝ` represented as `CoordinateSpace 2` (`z 0 = x`, `z 1 = t`). -/
abbrev BeamDomain := CoordinateSpace 2

/-- Fourth-order partial derivative `∂_x^4 u`. -/
noncomputable def dx4 (u : BeamDomain → ℝ) (z : BeamDomain) : ℝ :=
  coordinateDeriv [0, 0, 0, 0] u z

/-- Mixed fourth-order partial derivative `∂_x^2 ∂_t^2 u`. -/
noncomputable def dx2dt2 (u : BeamDomain → ℝ) (z : BeamDomain) : ℝ :=
  coordinateDeriv [0, 0, 1, 1] u z

/-- Fourth-order time derivative `∂_t^4 u`. -/
noncomputable def dt4 (u : BeamDomain → ℝ) (z : BeamDomain) : ℝ :=
  coordinateDeriv [1, 1, 1, 1] u z

/-- **Bernoulli–Euler beam equation** (`A`, line 421): `ρ F u_tt + E I_y u_xxxx = 0`. -/
def SatisfiesBernoulliEuler (ρ F E Iy : ℝ) (u : BeamDomain → ℝ) : Prop :=
  ∀ z : BeamDomain,
    ρ * F * coordinateDeriv [1, 1] u z + E * Iy * dx4 u z = 0

/-- **Rayleigh beam equation** (`B`, line 425):
`ρ F u_tt + E I_y u_xxxx - ρ I_y u_xxtt = 0`. -/
def SatisfiesRayleigh (ρ F E Iy : ℝ) (u : BeamDomain → ℝ) : Prop :=
  ∀ z : BeamDomain,
    ρ * F * coordinateDeriv [1, 1] u z + E * Iy * dx4 u z - ρ * Iy * dx2dt2 u z = 0

/-- **Timoshenko scalar fourth-order beam equation** (`C₁`, line 437):
`ρ F u_tt + E I_y u_xxxx - ρ I_y (1 + E / (κ μ)) u_xxtt + (ρ² I_y / (κ μ)) u_tttt = 0`. -/
def SatisfiesTimoshenkoScalar (ρ F E Iy κ μ : ℝ) (u : BeamDomain → ℝ) : Prop :=
  ∀ z : BeamDomain,
    ρ * F * coordinateDeriv [1, 1] u z + E * Iy * dx4 u z -
      ρ * Iy * (1 + E / (κ * μ)) * dx2dt2 u z +
      (ρ ^ 2 * Iy / (κ * μ)) * dt4 u z = 0

/-- **Timoshenko coupled two-field system** (`C₂`, lines 429–433):
`ρ F u_tt - κ μ F u_xx + κ μ F φ_x = 0` and
`ρ I_y φ_tt - E I_y φ_xx + κ μ F (φ - u_x) = 0`. -/
def SatisfiesTimoshenkoSystem (ρ F E Iy κ μ : ℝ) (u φ : BeamDomain → ℝ) : Prop :=
  ∀ z : BeamDomain,
    ρ * F * coordinateDeriv [1, 1] u z - κ * μ * F * coordinateDeriv [0, 0] u z +
      κ * μ * F * coordinateDeriv [0] φ z = 0 ∧
    ρ * Iy * coordinateDeriv [1, 1] φ z - E * Iy * coordinateDeriv [0, 0] φ z +
      κ * μ * F * (φ z - coordinateDeriv [0] u z) = 0

private lemma contDiff_coordDeriv_of_succ {k : ℕ} (j : Fin 2) {f : BeamDomain → ℝ}
    (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (coordinateDeriv [j] f) := by
  have h : ContDiff ℝ (k + ([j] : List (Fin 2)).length) f := by simpa using hf
  exact h.coordinateDeriv_of_le [j] le_rfl

private lemma coordDeriv_cons (j : Fin 2) (l : List (Fin 2)) (f : BeamDomain → ℝ) :
    coordinateDeriv (j :: l) f = coordinateDeriv [j] (coordinateDeriv l f) := by
  simpa using coordinateDeriv_append [j] l f

private lemma coordDeriv_add {f g : BeamDomain → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 2) (z : BeamDomain) :
    coordinateDeriv [j] (fun y ↦ f y + g y) z =
      coordinateDeriv [j] f z + coordinateDeriv [j] g z :=
  congrFun (coordinateDeriv_add [j] (by simpa using hf) (by simpa using hg)) z

private lemma coordDeriv_sub {f g : BeamDomain → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 2) (z : BeamDomain) :
    coordinateDeriv [j] (fun y ↦ f y - g y) z =
      coordinateDeriv [j] f z - coordinateDeriv [j] g z := by
  have hfun : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; ring
  have hg' : ContDiff ℝ 1 (fun y ↦ (-1 : ℝ) * g y) := by
    simpa [smul_eq_mul] using hg.const_smul (-1 : ℝ)
  rw [hfun, coordDeriv_add hf hg']
  have hsmul : coordinateDeriv [j] (fun y ↦ (-1 : ℝ) * g y) z =
      (-1 : ℝ) * coordinateDeriv [j] g z :=
    congrFun (coordinateDeriv_const_smul [j] g (-1 : ℝ)) z
  rw [hsmul]; ring

private lemma coordDeriv_smul (c : ℝ) (f : BeamDomain → ℝ) (j : Fin 2) (z : BeamDomain) :
    coordinateDeriv [j] (fun y ↦ c * f y) z = c * coordinateDeriv [j] f z :=
  congrFun (coordinateDeriv_const_smul [j] f c) z

private lemma coordDeriv_zero (j : Fin 2) (z : BeamDomain) :
    coordinateDeriv [j] (fun _ : BeamDomain ↦ (0 : ℝ)) z = 0 :=
  congrFun (coordinateDeriv_zero (n := 2) (A := ℝ) [j]) z

private lemma coordDeriv_comm2 {f : BeamDomain → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin 2)
    (z : BeamDomain) :
    coordinateDeriv [a, b] f z = coordinateDeriv [b, a] f z :=
  coordinateDeriv_pair_comm hf a b z

/-- **Timoshenko System Elimination Theorem** (Section 5.1, lines 427–438):
every `C⁴` solution `(u, φ)` of the coupled Timoshenko PDE system (`C₂`) with `κ ≠ 0`, `μ ≠ 0`,
and `F ≠ 0` satisfies the scalar fourth-order Timoshenko beam PDE (`C₁`). -/
theorem timoshenkoSystem_implies_scalar {ρ F E Iy κ μ : ℝ}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hF : F ≠ 0)
    {u φ : BeamDomain → ℝ} (hu : ContDiff ℝ 4 u) (hφ : ContDiff ℝ 4 φ)
    (hSys : SatisfiesTimoshenkoSystem ρ F E Iy κ μ u φ) :
    SatisfiesTimoshenkoScalar ρ F E Iy κ μ u := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφx : (coordinateDeriv [0] φ) = fun y ↦
      coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y := by
    ext y
    have h1 := (hSys y).1
    have hmul : κ * μ * F ≠ 0 := mul_ne_zero (mul_ne_zero hκ hμ) hF
    have hdiv : κ * μ * F * (ρ / (κ * μ)) = ρ * F := by field_simp [hκ, hμ]
    have hlin : κ * μ * F * coordinateDeriv [0] φ y =
        κ * μ * F * (coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) := by
      rw [mul_sub, ← mul_assoc, hdiv]
      linarith
    exact mul_left_cancel₀ hmul hlin
  have hu_t1 : ContDiff ℝ 3 (coordinateDeriv [1] u) := contDiff_coordDeriv_of_succ 1 hu
  have hu_tt : ContDiff ℝ 2 (coordinateDeriv [1, 1] u) := by
    rw [coordDeriv_cons]; exact contDiff_coordDeriv_of_succ 1 hu_t1
  have hu_x1 : ContDiff ℝ 3 (coordinateDeriv [0] u) := contDiff_coordDeriv_of_succ 0 hu
  have hu_xx : ContDiff ℝ 2 (coordinateDeriv [0, 0] u) := by
    rw [coordDeriv_cons]; exact contDiff_coordDeriv_of_succ 0 hu_x1
  have hφ_t1 : ContDiff ℝ 3 (coordinateDeriv [1] φ) := contDiff_coordDeriv_of_succ 1 hφ
  have hφ_tt : ContDiff ℝ 2 (coordinateDeriv [1, 1] φ) := by
    rw [coordDeriv_cons]; exact contDiff_coordDeriv_of_succ 1 hφ_t1
  have hφ_x1 : ContDiff ℝ 3 (coordinateDeriv [0] φ) := contDiff_coordDeriv_of_succ 0 hφ
  have hφ_xx : ContDiff ℝ 2 (coordinateDeriv [0, 0] φ) := by
    rw [coordDeriv_cons]; exact contDiff_coordDeriv_of_succ 0 hφ_x1
  have hdiff_eq2 : coordinateDeriv [0] (fun y ↦
      ρ * Iy * coordinateDeriv [1, 1] φ y - E * Iy * coordinateDeriv [0, 0] φ y +
        κ * μ * F * (φ y - coordinateDeriv [0] u y)) = fun _ ↦ 0 := by
    ext y
    have hfun : (fun w ↦ ρ * Iy * coordinateDeriv [1, 1] φ w -
        E * Iy * coordinateDeriv [0, 0] φ w +
        κ * μ * F * (φ w - coordinateDeriv [0] u w)) = fun _ ↦ 0 := by
      ext w; exact (hSys w).2
    rw [hfun]
    exact coordDeriv_zero 0 y
  intro z
  have hz : coordinateDeriv [0] (fun y ↦
      ρ * Iy * coordinateDeriv [1, 1] φ y - E * Iy * coordinateDeriv [0, 0] φ y +
        κ * μ * F * (φ y - coordinateDeriv [0] u y)) z = 0 :=
    congrFun hdiff_eq2 z
  have h1 : ContDiff ℝ 1 (fun y ↦ ρ * Iy * coordinateDeriv [1, 1] φ y) := by
    simpa [smul_eq_mul] using (hφ_tt.of_le (by norm_num)).const_smul (ρ * Iy)
  have h2 : ContDiff ℝ 1 (fun y ↦ E * Iy * coordinateDeriv [0, 0] φ y) := by
    simpa [smul_eq_mul] using (hφ_xx.of_le (by norm_num)).const_smul (E * Iy)
  have h3 : ContDiff ℝ 1 (fun y ↦ κ * μ * F * (φ y - coordinateDeriv [0] u y)) := by
    simpa [smul_eq_mul] using (hφ1.sub (hu_x1.of_le (by norm_num))).const_smul (κ * μ * F)
  rw [coordDeriv_add (h1.sub h2) h3, coordDeriv_sub h1 h2,
    coordDeriv_smul (ρ * Iy), coordDeriv_smul (E * Iy), coordDeriv_smul (κ * μ * F),
    coordDeriv_sub hφ1 (hu_x1.of_le (by norm_num))] at hz
  have hφ_xtt : coordinateDeriv [0] (coordinateDeriv [1, 1] φ) z =
      coordinateDeriv [1, 1] (coordinateDeriv [0] φ) z := by
    have hs1 : coordinateDeriv [0] (coordinateDeriv [1] (coordinateDeriv [1] φ)) z =
        coordinateDeriv [1] (coordinateDeriv [0] (coordinateDeriv [1] φ)) z := by
      have := coordDeriv_comm2 (hφ_t1.of_le (by norm_num)) 0 1 z
      simpa [coordDeriv_cons] using this
    have hs2 : coordinateDeriv [0] (coordinateDeriv [1] φ) =
        coordinateDeriv [1] (coordinateDeriv [0] φ) := by
      ext y
      have := coordDeriv_comm2 hφ2 0 1 y
      simpa [coordDeriv_cons] using this
    rw [coordDeriv_cons 1 [1] φ, hs1, hs2, ← coordDeriv_cons 1 [1] (coordinateDeriv [0] φ)]
  have hφ_xxx : coordinateDeriv [0] (coordinateDeriv [0, 0] φ) z =
      coordinateDeriv [0, 0] (coordinateDeriv [0] φ) z := by
    rw [← coordinateDeriv_append [0] [0, 0] φ,
      show ([0] ++ [0, 0] : List (Fin 2)) = [0, 0] ++ [0] from rfl,
      coordinateDeriv_append [0, 0] [0] φ]
  rw [hφ_xtt, hφ_xxx, hφx] at hz
  have hdt1_uxx : ContDiff ℝ 1 (coordinateDeriv [1] (coordinateDeriv [0, 0] u)) :=
    hu_xx.coordinateDeriv_of_le [1] (by norm_num)
  have hdt1_utt : ContDiff ℝ 1 (coordinateDeriv [1] (coordinateDeriv [1, 1] u)) :=
    hu_tt.coordinateDeriv_of_le [1] (by norm_num)
  have hdx1_uxx : ContDiff ℝ 1 (coordinateDeriv [0] (coordinateDeriv [0, 0] u)) :=
    hu_xx.coordinateDeriv_of_le [0] (by norm_num)
  have hdx1_utt : ContDiff ℝ 1 (coordinateDeriv [0] (coordinateDeriv [1, 1] u)) :=
    hu_tt.coordinateDeriv_of_le [0] (by norm_num)
  have hdt2 : coordinateDeriv [1, 1] (fun y ↦
      coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) z =
      coordinateDeriv [1, 1] (coordinateDeriv [0, 0] u) z -
        (ρ / (κ * μ)) * coordinateDeriv [1, 1] (coordinateDeriv [1, 1] u) z := by
    rw [coordDeriv_cons 1 [1]]
    have hsm1 : ContDiff ℝ 1 (fun y ↦ (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) := by
      simpa [smul_eq_mul] using (hu_tt.of_le (by norm_num)).const_smul (ρ / (κ * μ))
    have hsm2 : ContDiff ℝ 1 (fun y ↦ (ρ / (κ * μ)) *
        coordinateDeriv [1] (coordinateDeriv [1, 1] u) y) := by
      simpa [smul_eq_mul] using hdt1_utt.const_smul (ρ / (κ * μ))
    have hstep1 : coordinateDeriv [1] (fun y ↦
        coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) =
        fun y ↦ coordinateDeriv [1] (coordinateDeriv [0, 0] u) y -
          (ρ / (κ * μ)) * coordinateDeriv [1] (coordinateDeriv [1, 1] u) y := by
      ext y
      rw [coordDeriv_sub (hu_xx.of_le (by norm_num)) hsm1, coordDeriv_smul (ρ / (κ * μ))]
    rw [hstep1, coordDeriv_sub hdt1_uxx hsm2, coordDeriv_smul (ρ / (κ * μ)),
      ← coordDeriv_cons 1 [1] (coordinateDeriv [0, 0] u),
      ← coordDeriv_cons 1 [1] (coordinateDeriv [1, 1] u)]
  have hdx2 : coordinateDeriv [0, 0] (fun y ↦
      coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) z =
      coordinateDeriv [0, 0] (coordinateDeriv [0, 0] u) z -
        (ρ / (κ * μ)) * coordinateDeriv [0, 0] (coordinateDeriv [1, 1] u) z := by
    rw [coordDeriv_cons 0 [0]]
    have hsm1 : ContDiff ℝ 1 (fun y ↦ (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) := by
      simpa [smul_eq_mul] using (hu_tt.of_le (by norm_num)).const_smul (ρ / (κ * μ))
    have hsm2 : ContDiff ℝ 1 (fun y ↦ (ρ / (κ * μ)) *
        coordinateDeriv [0] (coordinateDeriv [1, 1] u) y) := by
      simpa [smul_eq_mul] using hdx1_utt.const_smul (ρ / (κ * μ))
    have hstep1 : coordinateDeriv [0] (fun y ↦
        coordinateDeriv [0, 0] u y - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u y) =
        fun y ↦ coordinateDeriv [0] (coordinateDeriv [0, 0] u) y -
          (ρ / (κ * μ)) * coordinateDeriv [0] (coordinateDeriv [1, 1] u) y := by
      ext y
      rw [coordDeriv_sub (hu_xx.of_le (by norm_num)) hsm1, coordDeriv_smul (ρ / (κ * μ))]
    rw [hstep1, coordDeriv_sub hdx1_uxx hsm2, coordDeriv_smul (ρ / (κ * μ)),
      ← coordDeriv_cons 0 [0] (coordinateDeriv [0, 0] u),
      ← coordDeriv_cons 0 [0] (coordinateDeriv [1, 1] u)]
  rw [hdt2, hdx2] at hz
  have hcomm_ttxx : coordinateDeriv [1, 1] (coordinateDeriv [0, 0] u) z = dx2dt2 u z := by
    have h1 : coordinateDeriv [1] (coordinateDeriv [0, 0] u) =
        coordinateDeriv [0] (coordinateDeriv [1] (coordinateDeriv [0] u)) := by
      ext y
      have := coordDeriv_comm2 (hu_x1.of_le (by norm_num)) 1 0 y
      simpa [coordDeriv_cons] using this
    have h2 : coordinateDeriv [1]
        (coordinateDeriv [0] (coordinateDeriv [1] (coordinateDeriv [0] u))) z =
        coordinateDeriv [0]
          (coordinateDeriv [1] (coordinateDeriv [1] (coordinateDeriv [0] u))) z := by
      have hsub : ContDiff ℝ 2 (coordinateDeriv [1] (coordinateDeriv [0] u)) :=
        contDiff_coordDeriv_of_succ 1 hu_x1
      have := coordDeriv_comm2 hsub 1 0 z
      simpa [coordDeriv_cons] using this
    have h3 : coordinateDeriv [1] (coordinateDeriv [0] u) =
        coordinateDeriv [0] (coordinateDeriv [1] u) := by
      ext y
      have := coordDeriv_comm2 hu2 1 0 y
      simpa [coordDeriv_cons] using this
    have h4 : coordinateDeriv [1] (coordinateDeriv [0] (coordinateDeriv [1] u)) =
        coordinateDeriv [0] (coordinateDeriv [1] (coordinateDeriv [1] u)) := by
      ext y
      have := coordDeriv_comm2 (hu_t1.of_le (by norm_num)) 1 0 y
      simpa [coordDeriv_cons] using this
    rw [coordDeriv_cons 1 [1] (coordinateDeriv [0, 0] u), h1, h2, h3, h4]
    unfold dx2dt2
    rw [← coordDeriv_cons 1 [1] u, ← coordDeriv_cons 0 [1, 1] u, ← coordDeriv_cons 0 [0, 1, 1] u]
  have hdx4_eq : coordinateDeriv [0, 0] (coordinateDeriv [0, 0] u) z = dx4 u z :=
    congrFun (coordinateDeriv_append [0, 0] [0, 0] u).symm z
  have hdt4_eq : coordinateDeriv [1, 1] (coordinateDeriv [1, 1] u) z = dt4 u z :=
    congrFun (coordinateDeriv_append [1, 1] [1, 1] u).symm z
  have hdx2dt2_eq : coordinateDeriv [0, 0] (coordinateDeriv [1, 1] u) z = dx2dt2 u z :=
    congrFun (coordinateDeriv_append [0, 0] [1, 1] u).symm z
  have hφx_z : coordinateDeriv [0] φ z =
      coordinateDeriv [0, 0] u z - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u z :=
    congrFun hφx z
  have hdiff_ux : coordinateDeriv [0] (coordinateDeriv [0] u) z =
      coordinateDeriv [0, 0] u z :=
    congrFun (coordDeriv_cons 0 [0] u).symm z
  rw [hcomm_ttxx, hdx4_eq, hdt4_eq, hdx2dt2_eq, hdiff_ux] at hz
  have hsub_eq : (coordinateDeriv [0, 0] u z - (ρ / (κ * μ)) * coordinateDeriv [1, 1] u z) -
      coordinateDeriv [0, 0] u z = -(ρ / (κ * μ)) * coordinateDeriv [1, 1] u z := by ring
  rw [hsub_eq] at hz
  field_simp [hκ, hμ] at hz ⊢
  linarith

/-- Structural properties of the `Beam` category (`\label{table_assumptions_beams}`, lines
473–479):
- `beamCategory` is totally ordered;
- `setT` (Timoshenko) is the unique most complex object (initial under `⊆`, terminal under `⊇`);
- `setBE` (Bernoulli–Euler) is the unique simplest object (terminal under `⊆`, initial under `⊇`).
-/
theorem beam_properties :
    beamCategory.IsTotallyOrdered ∧
      (∃! A : beamCategory.Obj, beamCategory.IsMostComplex A) ∧
      (∃! B : beamCategory.Obj, beamCategory.IsSimplest B) ∧
      beamCategory.IsMostComplex ⟨setT, by simp [beamCategory]⟩ ∧
      beamCategory.IsSimplest ⟨setBE, by simp [beamCategory]⟩ := by
  have hMost : beamCategory.IsMostComplex ⟨setT, by simp [beamCategory]⟩ := by
    intro B
    rcases B.2 with h | h | h
    · rw [ModelCategory.obj_le_iff, h]
      exact le_of_lt (beam_strict_order.1.trans beam_strict_order.2)
    · rw [ModelCategory.obj_le_iff, h]; exact le_of_lt beam_strict_order.1
    · rw [ModelCategory.obj_le_iff, h]
  have hSimp : beamCategory.IsSimplest ⟨setBE, by simp [beamCategory]⟩ := by
    intro B
    rcases B.2 with h | h | h
    · rw [ModelCategory.obj_le_iff, h]
    · rw [ModelCategory.obj_le_iff, h]; exact le_of_lt beam_strict_order.2
    · rw [ModelCategory.obj_le_iff, h]
      exact le_of_lt (beam_strict_order.1.trans beam_strict_order.2)
  have hTot : beamCategory.IsTotallyOrdered := by
    intro A B
    rcases A.2 with hA | hA | hA <;> rcases B.2 with hB | hB | hB
    · left; rw [ModelCategory.obj_le_iff, hA, hB]
    · right; rw [ModelCategory.obj_le_iff, hA, hB]; exact le_of_lt beam_strict_order.2
    · right; rw [ModelCategory.obj_le_iff, hA, hB]
      exact le_of_lt (beam_strict_order.1.trans beam_strict_order.2)
    · left; rw [ModelCategory.obj_le_iff, hA, hB]; exact le_of_lt beam_strict_order.2
    · left; rw [ModelCategory.obj_le_iff, hA, hB]
    · right; rw [ModelCategory.obj_le_iff, hA, hB]; exact le_of_lt beam_strict_order.1
    · left; rw [ModelCategory.obj_le_iff, hA, hB]
      exact le_of_lt (beam_strict_order.1.trans beam_strict_order.2)
    · left; rw [ModelCategory.obj_le_iff, hA, hB]; exact le_of_lt beam_strict_order.1
    · left; rw [ModelCategory.obj_le_iff, hA, hB]
  exact ⟨hTot, ⟨_, hMost, fun _ h ↦ h.unique hMost⟩, ⟨_, hSimp, fun _ h ↦ h.unique hSimp⟩,
    hMost, hSimp⟩

/-- Full subcategory of `beamCategory` focused on Timoshenko theory `{setT}` for comparing its two
convertible PDE formulations `C₁` and `C₂`. -/
noncomputable def timoshenkoSubcategory : ModelCategory BeamAssumption BeamFormulationTag :=
  beamCategory.restrict { setT } (by intro x hx; simp [beamCategory, hx])

/-- Unique object `setT` of `timoshenkoSubcategory`. -/
def timoshenkoObj : timoshenkoSubcategory.Obj :=
  ⟨setT, rfl⟩

/-- Solution-set functor sending `setT` to `C⁴` solutions `(u, φ)` of the coupled Timoshenko
system `C₂`. -/
def timoshenkoSystemFunctor (ρ F E Iy κ μ : ℝ) :
    CategoryTheory.Functor timoshenkoSubcategory.Obj Type where
  obj _ :=
    { p : (BeamDomain → ℝ) × (BeamDomain → ℝ) //
      ContDiff ℝ 4 p.1 ∧ ContDiff ℝ 4 p.2 ∧ SatisfiesTimoshenkoSystem ρ F E Iy κ μ p.1 p.2 }
  map _ := TypeCat.ofHom id

/-- Solution-set functor sending `setT` to `C⁴` solutions `u` of the fourth-order scalar
Timoshenko beam equation `C₁`. -/
def timoshenkoScalarFunctor (ρ F E Iy κ μ : ℝ) :
    CategoryTheory.Functor timoshenkoSubcategory.Obj Type where
  obj _ :=
    { u : BeamDomain → ℝ // ContDiff ℝ 4 u ∧ SatisfiesTimoshenkoScalar ρ F E Iy κ μ u }
  map _ := TypeCat.ofHom id

/-- **Convertibility of Timoshenko Beam Formulations `C₂` and `C₁`** (Section 5.1, lines 478–500):
for `κ ≠ 0`, `μ ≠ 0`, `F ≠ 0`, the projection `(u, φ) ↦ u` defines a natural transformation from
the `C⁴` coupled-system solution functor `C₂` to the `C⁴` scalar-PDE solution functor `C₁`,
witnessing `ConvertibleFormulations` over `setT`. -/
theorem timoshenko_convertibleFormulations {ρ F E Iy κ μ : ℝ}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hF : F ≠ 0) :
    ModelCategory.ConvertibleFormulations
      (timoshenkoSystemFunctor ρ F E Iy κ μ) (timoshenkoScalarFunctor ρ F E Iy κ μ)
      timoshenkoObj
      ((timoshenkoSystemFunctor ρ F E Iy κ μ).obj timoshenkoObj)
      ((timoshenkoScalarFunctor ρ F E Iy κ μ).obj timoshenkoObj) := by
  refine ⟨rfl, rfl, ⟨?_⟩⟩
  exact
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨p.1.1, p.2.1,
        timoshenkoSystem_implies_scalar hκ hμ hF p.2.1 p.2.2.1 p.2.2.2⟩
      naturality := fun _ _ _ ↦ rfl }

/-- Intended-domain witness: the non-constant smooth pair `u(x, t) = x + t`, `φ(x, t) = 1`
satisfies the coupled Timoshenko system `C₂` (and hence also the scalar fourth-order Timoshenko
PDE `C₁` via `timoshenkoSystem_implies_scalar`) for valid physical beam parameters. -/
theorem timoshenko_nontrivial_witness :
    ∃ p : (timoshenkoSystemFunctor 1 1 1 1 1 1).obj timoshenkoObj, p.1.1 ≠ 0 := by
  let L : BeamDomain →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine ⟨⟨(fun z ↦ z 0 + z 1, fun _ ↦ 1), L.contDiff, contDiff_const, fun z ↦ ?_⟩, ?_⟩
  · have hfn : (fun y : BeamDomain ↦ y 0 + y 1) = L := rfl
    have hL0 : coordinateDeriv [0] L = fun _ ↦ 1 := by
      ext w
      rw [coordinateDeriv_cons, coordinateDeriv_nil, L.hasFDerivAt.fderiv]
      simp [L, EuclideanSpace.single]
    have hL1 : coordinateDeriv [1] L = fun _ ↦ 1 := by
      ext w
      rw [coordinateDeriv_cons, coordinateDeriv_nil, L.hasFDerivAt.fderiv]
      simp [L, EuclideanSpace.single]
    have h00 : coordinateDeriv [0, 0] L z = 0 := by
      rw [coordDeriv_cons, hL0]
      exact congrFun (coordinateDeriv_const (n := 2) (1 : ℝ) (α := [0]) (by simp)) z
    have h11 : coordinateDeriv [1, 1] L z = 0 := by
      rw [coordDeriv_cons, hL1]
      exact congrFun (coordinateDeriv_const (n := 2) (1 : ℝ) (α := [1]) (by simp)) z
    rw [hfn, h00, h11, congrFun hL0 z]
    simp [coordinateDeriv_const]
  · intro h
    have h1 := congrFun h (EuclideanSpace.single 0 1)
    simp [EuclideanSpace.single] at h1

/-! ### 2. Section 5.2: Bridge Aerodynamic Models (`AeroModel`) -/

/-- The eleven bridge aerodynamic models listed in Section 5.2 (lines 504–539). -/
inductive AeroModelId : Type
  | LST | ST | QS | LQS | LU | MQS | MBM | CQS | HNL | MNL | NLU
  deriving DecidableEq

/-- Finite generating assumption set assigned to each of the 11 aerodynamic models so that
subset inclusion `aeroSet A ⊆ aeroSet B` realizes the exact partial order depicted by the
arrow-reversed diagram on lines 511–539 (where `NLU` has the fewest assumptions and `LST` has
all assumptions). -/
def aeroReachable : AeroModelId → Finset AeroModelId
  | .NLU => { .NLU }
  | .HNL => { .HNL, .NLU }
  | .MNL => { .MNL, .NLU }
  | .LU  => { .LU, .NLU }
  | .CQS => { .CQS, .MNL, .NLU }
  | .QS  => { .QS, .CQS, .MNL, .NLU }
  | .ST  => { .ST, .QS, .CQS, .MNL, .NLU }
  | .MQS => { .MQS, .LU, .NLU }
  | .MBM => { .MBM, .LU, .NLU }
  | .LQS => { .LQS, .QS, .CQS, .HNL, .MQS, .LU, .MNL, .NLU }
  | .LST => { .LST, .ST, .QS, .LQS, .LU, .MQS, .MBM, .CQS, .HNL, .MNL, .NLU }

/-- Nonemptiness of every aerodynamic model assumption set `aeroReachable m`. -/
lemma aeroReachable_nonempty (m : AeroModelId) : (aeroReachable m).Nonempty := by
  cases m <;> simp [aeroReachable]

/-- The `AssumptionSet` of an aerodynamic model `m : AeroModelId`. -/
def aeroSet (m : AeroModelId) : AssumptionSet AeroModelId :=
  ⟨aeroReachable m, aeroReachable_nonempty m⟩

private lemma aeroSet_injective : Function.Injective aeroSet := by
  intro a b h
  have : aeroReachable a = aeroReachable b := congrArg AssumptionSet.assumptions h
  cases a <;> cases b <;> first | rfl | exact absurd this (by decide)

/-- The 11-object category `AeroModel` of bridge aerodynamic models (Section 5.2, lines 504–611).
-/
noncomputable def aeroModelCategory : ModelCategory AeroModelId AeroModelId where
  dimension := 2
  objs := Set.range aeroSet
  formalization A := Classical.choose A.2

/-- The object of `aeroModelCategory` corresponding to model `m : AeroModelId`. -/
def aeroObj (m : AeroModelId) : aeroModelCategory.Obj :=
  ⟨aeroSet m, ⟨m, rfl⟩⟩

private lemma aeroReachable_subset_iff (a b : AeroModelId) :
    aeroSet a ≤ aeroSet b ↔ aeroReachable a ⊆ aeroReachable b := Iff.rfl

/-- All 14 generating arrows `f₁..f₁₄` from the `AeroModel` diagram (lines 522–536) exist in
`aeroModelCategory.Objᵒᵖ` (and therefore as subset inclusions in `aeroModelCategory.Obj`). -/
theorem aero_diagram_arrows :
    (aeroSet .MBM ≤ aeroSet .LST) ∧ -- f₁: LST -> MBM
    (aeroSet .ST  ≤ aeroSet .LST) ∧ -- f₂: LST -> ST
    (aeroSet .LQS ≤ aeroSet .LST) ∧ -- f₃: LST -> LQS
    (aeroSet .QS  ≤ aeroSet .ST)  ∧ -- f₄: ST -> QS
    (aeroSet .MQS ≤ aeroSet .LQS) ∧ -- f₅: LQS -> MQS
    (aeroSet .QS  ≤ aeroSet .LQS) ∧ -- f₆: LQS -> QS
    (aeroSet .LU  ≤ aeroSet .MQS) ∧ -- f₇: MQS -> LU
    (aeroSet .HNL ≤ aeroSet .LQS) ∧ -- f₈: LQS -> HNL
    (aeroSet .CQS ≤ aeroSet .QS)  ∧ -- f₉: QS -> CQS
    (aeroSet .LU  ≤ aeroSet .MBM) ∧ -- f₁₀: MBM -> LU
    (aeroSet .NLU ≤ aeroSet .LU)  ∧ -- f₁₁: LU -> NLU
    (aeroSet .NLU ≤ aeroSet .HNL) ∧ -- f₁₂: HNL -> NLU
    (aeroSet .MNL ≤ aeroSet .CQS) ∧ -- f₁₃: CQS -> MNL
    (aeroSet .NLU ≤ aeroSet .MNL)   -- f₁₄: MNL -> NLU
    := by
  simp only [aeroReachable_subset_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Structural properties of `aeroModelCategory` (Section 5.2, lines 541–546):
- `aeroModelCategory` has `11` objects (`Equiv` with `AeroModelId`);
- it is strictly partially ordered (`IsPartiallyOrderedOnly`);
- `NLU` is the unique most complex object (initial under `⊆`, terminal under `⊇`);
- `LST` is the unique simplest object (terminal under `⊆`, initial under `⊇`). -/
theorem aero_properties :
    Nonempty (aeroModelCategory.Obj ≃ AeroModelId) ∧
      aeroModelCategory.IsPartiallyOrderedOnly ∧
      (∃! A : aeroModelCategory.Obj, aeroModelCategory.IsMostComplex A) ∧
      (∃! B : aeroModelCategory.Obj, aeroModelCategory.IsSimplest B) ∧
      aeroModelCategory.IsMostComplex (aeroObj .NLU) ∧
      aeroModelCategory.IsSimplest (aeroObj .LST) := by
  have hEquiv : Nonempty (aeroModelCategory.Obj ≃ AeroModelId) :=
    ⟨{ toFun := fun A ↦ Classical.choose A.2
       invFun := aeroObj
       left_inv := fun A ↦ Subtype.ext (Classical.choose_spec A.2)
       right_inv := fun m ↦ aeroSet_injective (Classical.choose_spec (aeroObj m).2) }⟩
  have hPart : aeroModelCategory.IsPartiallyOrderedOnly := by
    rw [ModelCategory.isPartiallyOrderedOnly_iff_exists_incomparable]
    refine ⟨aeroObj .ST, aeroObj .LQS, ?_, ?_⟩
    · intro h
      have : AeroModelId.ST ∈ aeroReachable .LQS :=
        h (by simp [aeroObj, aeroSet, aeroReachable])
      simp [aeroReachable] at this
    · intro h
      have : AeroModelId.LQS ∈ aeroReachable .ST :=
        h (by simp [aeroObj, aeroSet, aeroReachable])
      simp [aeroReachable] at this
  have hMost : aeroModelCategory.IsMostComplex (aeroObj .NLU) := by
    intro B
    obtain ⟨m, hm⟩ := B.2
    rw [ModelCategory.obj_le_iff, ← hm]
    intro x hx
    have hxn : x = .NLU := by simpa [aeroObj, aeroSet, aeroReachable] using hx
    subst hxn
    cases m <;> simp [aeroSet, aeroReachable]
  have hSimp : aeroModelCategory.IsSimplest (aeroObj .LST) := by
    intro B
    obtain ⟨m, hm⟩ := B.2
    rw [ModelCategory.obj_le_iff, ← hm]
    intro x _
    cases x <;> simp [aeroObj, aeroSet, aeroReachable]
  exact ⟨hEquiv, hPart, ⟨_, hMost, fun _ h ↦ h.unique hMost⟩,
    ⟨_, hSimp, fun _ h ↦ h.unique hSimp⟩, hMost, hSimp⟩

/-- The set of `AssumptionSet` objects spanned by a list of aerodynamic models. -/
def chainSet (l : List AeroModelId) : Set (AssumptionSet AeroModelId) :=
  aeroSet '' { m | m ∈ l }

/-- Every model in a chain list belongs to `aeroModelCategory.objs`. -/
lemma chainSet_subset (l : List AeroModelId) :
    chainSet l ⊆ aeroModelCategory.objs := by
  rintro x ⟨m, _, rfl⟩
  exact ⟨m, rfl⟩

private lemma aero_chain_isTotallyOrdered (l : List AeroModelId)
    (hl : ∀ x ∈ l, ∀ y ∈ l, aeroReachable x ⊆ aeroReachable y ∨ aeroReachable y ⊆ aeroReachable x) :
    (aeroModelCategory.restrict (chainSet l) (chainSet_subset l)).IsTotallyOrdered := by
  intro U V
  obtain ⟨m₁, hm₁, hU⟩ := U.2
  obtain ⟨m₂, hm₂, hV⟩ := V.2
  rcases hl m₁ hm₁ m₂ hm₂ with h | h
  · left; rw [ModelCategory.obj_le_iff, ← hU, ← hV]; exact h
  · right; rw [ModelCategory.obj_le_iff, ← hU, ← hV]; exact h

/-- **Five Totally Ordered Subcategories of `AeroModel`** (Section 5.2, lines 546–609):
the five chains listed in the paper (`1. LST-ST-QS-CQS-MNL-NLU`, `2. LST-LQS-QS-CQS-MNL-NLU`,
`3. LST-LQS-HNL-NLU`, `4. LST-LQS-MQS-LU-NLU`, `5. LST-MBM-LU-NLU`) are five pairwise distinct
totally ordered subcategories of `aeroModelCategory`, all containing both extrema `LST` and `NLU`.
-/
theorem aero_five_chains :
    let c1 : List AeroModelId := [.LST, .ST, .QS, .CQS, .MNL, .NLU]
    let c2 : List AeroModelId := [.LST, .LQS, .QS, .CQS, .MNL, .NLU]
    let c3 : List AeroModelId := [.LST, .LQS, .HNL, .NLU]
    let c4 : List AeroModelId := [.LST, .LQS, .MQS, .LU, .NLU]
    let c5 : List AeroModelId := [.LST, .MBM, .LU, .NLU]
    let cs := [c1, c2, c3, c4, c5]
    (∀ c ∈ cs, (aeroModelCategory.restrict (chainSet c) (chainSet_subset c)).IsTotallyOrdered) ∧
    (∀ c ∈ cs, aeroSet .LST ∈ chainSet c ∧ aeroSet .NLU ∈ chainSet c) ∧
    List.Pairwise (fun a b ↦ chainSet a ≠ chainSet b) cs := by
  have h1 : (aeroModelCategory.restrict (chainSet [.LST, .ST, .QS, .CQS, .MNL, .NLU])
      (chainSet_subset _)).IsTotallyOrdered := by
    apply aero_chain_isTotallyOrdered
    decide
  have h2 : (aeroModelCategory.restrict (chainSet [.LST, .LQS, .QS, .CQS, .MNL, .NLU])
      (chainSet_subset _)).IsTotallyOrdered := by
    apply aero_chain_isTotallyOrdered
    decide
  have h3 : (aeroModelCategory.restrict (chainSet [.LST, .LQS, .HNL, .NLU])
      (chainSet_subset _)).IsTotallyOrdered := by
    apply aero_chain_isTotallyOrdered
    decide
  have h4 : (aeroModelCategory.restrict (chainSet [.LST, .LQS, .MQS, .LU, .NLU])
      (chainSet_subset _)).IsTotallyOrdered := by
    apply aero_chain_isTotallyOrdered
    decide
  have h5 : (aeroModelCategory.restrict (chainSet [.LST, .MBM, .LU, .NLU])
      (chainSet_subset _)).IsTotallyOrdered := by
    apply aero_chain_isTotallyOrdered
    decide
  have ne_of_witness : ∀ {c₁ c₂ : List AeroModelId} (m : AeroModelId),
      m ∈ c₁ → m ∉ c₂ → chainSet c₁ ≠ chainSet c₂ := by
    intro c₁ c₂ m hm₁ hm₂ heq
    have : aeroSet m ∈ chainSet c₂ := heq ▸ ⟨m, hm₁, rfl⟩
    obtain ⟨m', hm', hmm'⟩ := this
    have := aeroSet_injective hmm'
    subst this
    exact hm₂ hm'
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨.LST, by simp, rfl⟩, ⟨.NLU, by simp, rfl⟩⟩
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;>
        exact ne_of_witness .ST (by decide) (by decide)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;>
        exact ne_of_witness .QS (by decide) (by decide)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
        exact ne_of_witness .HNL (by decide) (by decide)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl
      exact ne_of_witness .MQS (by decide) (by decide)
    · intro b hb; nomatch hb

end ModellingExamples

end Papers.arxiv_2108_06288
