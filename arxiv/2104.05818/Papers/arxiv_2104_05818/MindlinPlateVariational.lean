module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.MindlinPlateConvexity

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlocal Mindlin Plate: Weak Variational Equilibrium and Joint Non-Vacuity Benchmark

Total potential energy `Π_{\text{plate}} - V_{\text{plate}}`, bilinear first-variation
integrands, Gateaux directional derivative `hasDerivAt_nonlocalMindlinPotential` yielding the
weak variational equilibrium `δ(Π - V) = 0`, and the intended-domain joint non-vacuity benchmarks
`benchmark_beam_plate_joint_nonvacuity` and `benchmark_beam_plate_variational_joint_nonvacuity`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: application}`:
  - `\label{sec: plates}`, Eq. (46) (`Main.tex:580–615`):
    `nonlocalMindlinPotential`, `mindlinMembraneBilinear`, `mindlinBendingBilinear`,
    `mindlinShearBilinear`, `mindlinBilinearIntegrand`, `mindlinFirstVariation`,
    `hasDerivAt_nonlocalMindlinPotential`.
  - Benchmark material, geometric, and kernel parameters (`Main.tex:484–491`, `Main.tex:587–615`):
    `benchmark_beam_plate_joint_nonvacuity`, `benchmark_beam_plate_variational_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity MeasureTheory

private lemma intervalIntegrable_plateX_smul {K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (c x y : ℝ)
    (hi : IntervalIntegrable
      (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) volume a b) :
    IntervalIntegrable
      (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (c • f) t y) s) volume a b := by
  have hfn : (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (c • f) t y) s) =
      fun s ↦ c * (K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (s, y) * deriv (fun t ↦ c * f t y) s = _
      rw [deriv_const_mul_field c]; ring
  rw [hfn]; exact hi.const_mul c

private lemma intervalIntegrable_plateY_smul {K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (c x y : ℝ)
    (hi : IntervalIntegrable
      (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) volume a b) :
    IntervalIntegrable
      (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (c • f) x t) s) volume a b := by
  have hfn : (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (c • f) x t) s) =
      fun s ↦ c * (K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (x, s) * deriv (fun t ↦ c * f x t) s = _
      rw [deriv_const_mul_field c]; ring
  rw [hfn]; exact hi.const_mul c

section MindlinPlateVariational

/-- Total potential energy `Π_{\text{plate}} - V_{\text{plate}}` of the nonlocal Mindlin plate
(`Main.tex:584`). -/
noncomputable def nonlocalMindlinPotential (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) : ℝ :=
  nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
      lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q -
    mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

theorem nonlocalMindlinPotential_def (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :
    nonlocalMindlinPotential E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY Fₓ Fᵧ F_z M_θₓ M_θᵧ q =
      nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q -
        mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by rfl

/-- Pointwise bilinear membrane variation integrand `δU_{\text{mem}}(q; δq)(x, y)`. -/
noncomputable def mindlinMembraneBilinear (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateExtensionalRigidity E ν h_p *
    (Dx q.1 x y * Dx δq.1 x y +
      ν * (Dx q.1 x y * Dy δq.2.1 x y + Dx δq.1 x y * Dy q.2.1 x y) +
      Dy q.2.1 x y * Dy δq.2.1 x y +
      (1 - ν) / 2 * (Dy q.1 x y + Dx q.2.1 x y) * (Dy δq.1 x y + Dx δq.2.1 x y))

theorem mindlinMembraneBilinear_def (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinMembraneBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateExtensionalRigidity E ν h_p *
        (Dx q.1 x y * Dx δq.1 x y +
          ν * (Dx q.1 x y * Dy δq.2.1 x y + Dx δq.1 x y * Dy q.2.1 x y) +
          Dy q.2.1 x y * Dy δq.2.1 x y +
          (1 - ν) / 2 * (Dy q.1 x y + Dx q.2.1 x y) * (Dy δq.1 x y + Dx δq.2.1 x y)) := by rfl

/-- Pointwise bilinear bending variation integrand `δU_{\text{bend}}(q; δq)(x, y)`. -/
noncomputable def mindlinBendingBilinear (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateFlexuralRigidity E ν h_p *
    (Dx q.2.2.2.1 x y * Dx δq.2.2.2.1 x y +
      ν * (Dx q.2.2.2.1 x y * Dy δq.2.2.2.2 x y + Dx δq.2.2.2.1 x y * Dy q.2.2.2.2 x y) +
      Dy q.2.2.2.2 x y * Dy δq.2.2.2.2 x y +
      (1 - ν) / 2 * (Dy q.2.2.2.1 x y + Dx q.2.2.2.2 x y) *
        (Dy δq.2.2.2.1 x y + Dx δq.2.2.2.2 x y))

theorem mindlinBendingBilinear_def (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinBendingBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateFlexuralRigidity E ν h_p *
        (Dx q.2.2.2.1 x y * Dx δq.2.2.2.1 x y +
          ν * (Dx q.2.2.2.1 x y * Dy δq.2.2.2.2 x y + Dx δq.2.2.2.1 x y * Dy q.2.2.2.2 x y) +
          Dy q.2.2.2.2 x y * Dy δq.2.2.2.2 x y +
          (1 - ν) / 2 * (Dy q.2.2.2.1 x y + Dx q.2.2.2.2 x y) *
            (Dy δq.2.2.2.1 x y + Dx δq.2.2.2.2 x y)) := by rfl

/-- Pointwise bilinear transverse-shear variation integrand `δU_{\text{shear}}(q; δq)(x, y)`. -/
noncomputable def mindlinShearBilinear (G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateShearRigidity G κ_s h_p *
    ((Dx q.2.2.1 x y - q.2.2.2.1 x y) * (Dx δq.2.2.1 x y - δq.2.2.2.1 x y) +
      (Dy q.2.2.1 x y - q.2.2.2.2 x y) * (Dy δq.2.2.1 x y - δq.2.2.2.2 x y))

theorem mindlinShearBilinear_def (G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinShearBilinear G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateShearRigidity G κ_s h_p *
        ((Dx q.2.2.1 x y - q.2.2.2.1 x y) * (Dx δq.2.2.1 x y - δq.2.2.2.1 x y) +
          (Dy q.2.2.1 x y - q.2.2.2.2 x y) * (Dy δq.2.2.1 x y - δq.2.2.2.2 x y)) := by rfl

/-- Pointwise bilinear variation integrand `δU_{\text{plate}}(q; δq)(x, y)` of the nonlocal
Mindlin plate strain energy. -/
noncomputable def mindlinBilinearIntegrand (E ν G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  mindlinMembraneBilinear E ν h_p K₂
      lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
    mindlinBendingBilinear E ν h_p K₂
      lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
    mindlinShearBilinear G κ_s h_p K₂
      lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y

theorem mindlinBilinearIntegrand_def (E ν G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinBilinearIntegrand E ν G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y =
      mindlinMembraneBilinear E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
        mindlinBendingBilinear E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
        mindlinShearBilinear G κ_s h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y := by rfl

/-- Weak first variation `δ(Π_{\text{plate}} - V_{\text{plate}})(q; δq)` of the nonlocal
Mindlin plate potential energy (`Main.tex:584`). -/
noncomputable def mindlinFirstVariation (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
      mindlinBilinearIntegrand E ν G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) -
    h_p * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
      (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
        M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y)

theorem mindlinFirstVariation_def (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :
    mindlinFirstVariation E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY Fₓ Fᵧ F_z M_θₓ M_θᵧ q δq =
      (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinBilinearIntegrand E ν G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) -
        h_p * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
            M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y) := by rfl

/-- Gateaux directional derivative of `nonlocalMindlinPotential` at `q` along `δq`, yielding
the weak variational governing equation `mindlinFirstVariation ... q δq = 0` (`Main.tex:584`). -/
theorem hasDerivAt_nonlocalMindlinPotential {E ν G κ_s L_p B_p h_p : ℝ}
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ : ℝ → ℝ → ℝ)
    (q δq : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (hDiffqX : ∀ y s,
      DifferentiableAt ℝ (fun t ↦ q.1 t y) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.1 t y) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.2.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.2.2 t y) s)
    (hDiffqY : ∀ x s,
      DifferentiableAt ℝ (fun t ↦ q.1 x t) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.1 x t) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.2.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.2.2 x t) s)
    (hDiffδX : ∀ y s,
      DifferentiableAt ℝ (fun t ↦ δq.1 t y) s ∧ DifferentiableAt ℝ (fun t ↦ δq.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.2.2 t y) s)
    (hDiffδY : ∀ x s,
      DifferentiableAt ℝ (fun t ↦ δq.1 x t) s ∧ DifferentiableAt ℝ (fun t ↦ δq.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ δq.2.2.2.2 x t) s)
    (hIntqXM : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.2 t y) s)
        volume (x - lMinusX x y) x)
    (hIntqXP : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.2 t y) s)
        volume x (x + lPlusX x y))
    (hIntqYM : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.2 x t) s)
        volume (y - lMinusY x y) y)
    (hIntqYP : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.2 x t) s)
        volume y (y + lPlusY x y))
    (hIntδXM : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.2.2 t y) s)
        volume (x - lMinusX x y) x)
    (hIntδXP : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ δq.2.2.2.2 t y) s)
        volume x (x + lPlusX x y))
    (hIntδYM : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.2.2 x t) s)
        volume (y - lMinusY x y) y)
    (hIntδYP : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ δq.2.2.2.2 x t) s)
        volume y (y + lPlusY x y))
    (hIntMqy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntBqy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntSqy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntMδy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x) volume 0 B_p)
    (hIntBδy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x) volume 0 B_p)
    (hIntSδy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x) volume 0 B_p)
    (hIntCrossMy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinMembraneBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x) volume 0 B_p)
    (hIntCrossBy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinBendingBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x) volume 0 B_p)
    (hIntCrossSy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (mindlinShearBilinear G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x) volume 0 B_p)
    (hIntMqx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p)
    (hIntBqx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p)
    (hIntSqx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p)
    (hIntMδx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) volume 0 L_p)
    (hIntBδx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) volume 0 L_p)
    (hIntSδx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) volume 0 L_p)
    (hIntCrossMx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinMembraneBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) volume 0 L_p)
    (hIntCrossBx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinBendingBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) volume 0 L_p)
    (hIntCrossSx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinShearBilinear G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) volume 0 L_p)
    (hIntWorkqy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (fun y ↦ Fₓ x y * q.1 x y + Fᵧ x y * q.2.1 x y + F_z x y * q.2.2.1 x y +
        M_θₓ x y * q.2.2.2.1 x y + M_θᵧ x y * q.2.2.2.2 x y) volume 0 B_p)
    (hIntWorkδy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, IntervalIntegrable
      (fun y ↦ Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
        M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y) volume 0 B_p)
    (hIntWorkqx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      (Fₓ x y * q.1 x y + Fᵧ x y * q.2.1 x y + F_z x y * q.2.2.1 x y +
        M_θₓ x y * q.2.2.2.1 x y + M_θᵧ x y * q.2.2.2.2 x y)) volume 0 L_p)
    (hIntWorkδx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
        M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y)) volume 0 L_p) :
    HasDerivAt
      (fun ε : ℝ ↦ nonlocalMindlinPotential E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY
        Fₓ Fᵧ F_z M_θₓ M_θᵧ (q + ε • δq))
      (mindlinFirstVariation E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY
        Fₓ Fᵧ F_z M_θₓ M_θᵧ q δq) 0 := by
  set E₀ := nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
    lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q
  set E₂ := nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
    lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq
  set B₁ := ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
    mindlinBilinearIntegrand E ν G κ_s h_p K₂
      lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y
  set W₀ := mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ
    q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  set W₁ := h_p * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
    (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
      M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y)
  have hB₁_split : B₁ =
      (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinMembraneBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
      (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinBendingBilinear E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
      (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinShearBilinear G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) := by
    have hy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p,
        (∫ y in (0 : ℝ)..B_p, mindlinBilinearIntegrand E ν G κ_s h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) =
        (∫ y in (0 : ℝ)..B_p, mindlinMembraneBilinear E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
        (∫ y in (0 : ℝ)..B_p, mindlinBendingBilinear E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
        (∫ y in (0 : ℝ)..B_p, mindlinShearBilinear G κ_s h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) := fun x hx ↦ by
      simp_rw [mindlinBilinearIntegrand_def]
      rw [intervalIntegral.integral_add
          ((hIntCrossMy x hx).add (hIntCrossBy x hx)) (hIntCrossSy x hx),
        intervalIntegral.integral_add (hIntCrossMy x hx) (hIntCrossBy x hx)]
    dsimp [B₁]
    rw [intervalIntegral.integral_congr hy,
      intervalIntegral.integral_add (hIntCrossMx.add hIntCrossBx) hIntCrossSx,
      intervalIntegral.integral_add hIntCrossMx hIntCrossBx]
  have hpoly : (fun ε : ℝ ↦ nonlocalMindlinPotential E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY
        Fₓ Fᵧ F_z M_θₓ M_θᵧ (q + ε • δq)) =
      fun ε : ℝ ↦ (E₀ - W₀) + (B₁ - W₁) * ε + E₂ * ε ^ 2 := funext fun ε ↦ by
    have hptAll : ∀ x ∈ Set.uIcc (0 : ℝ) L_p, ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
        (mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y =
          mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y +
          2 * ε * mindlinMembraneBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
          ε ^ 2 * mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) ∧
        (mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y =
          mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y +
          2 * ε * mindlinBendingBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
          ε ^ 2 * mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) ∧
        (mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y =
          mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y +
          2 * ε * mindlinShearBilinear G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y +
          ε ^ 2 * mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := by
      intro x hx y hy
      have hDx1 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX (q.1 + ε • δq.1) x y =
          plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.1 x y +
            ε * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX δq.1 x y := by
        rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
          (f := q.1) (g := ε • δq.1) (fun s ↦ (hDiffqX y s).1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδX y s).1 ε) (hIntqXM x hx y hy).1
          (intervalIntegrable_plateX_smul ε x y (hIntδXM x hx y hy).1)
          (hIntqXP x hx y hy).1
          (intervalIntegrable_plateX_smul ε x y (hIntδXP x hx y hy).1),
          plateNonlocalDerivX_smul]
      have hDy1 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY (q.1 + ε • δq.1) x y =
          plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.1 x y +
            ε * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY δq.1 x y := by
        rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
          (f := q.1) (g := ε • δq.1) (fun s ↦ (hDiffqY x s).1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδY x s).1 ε) (hIntqYM x hx y hy).1
          (intervalIntegrable_plateY_smul ε x y (hIntδYM x hx y hy).1)
          (hIntqYP x hx y hy).1
          (intervalIntegrable_plateY_smul ε x y (hIntδYP x hx y hy).1),
          plateNonlocalDerivY_smul]
      have hDx2 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
          (q.2.1 + ε • δq.2.1) x y =
          plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.1 x y +
            ε * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX δq.2.1 x y := by
        rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
          (f := q.2.1) (g := ε • δq.2.1) (fun s ↦ (hDiffqX y s).2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδX y s).2.1 ε) (hIntqXM x hx y hy).2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXM x hx y hy).2.1)
          (hIntqXP x hx y hy).2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXP x hx y hy).2.1),
          plateNonlocalDerivX_smul]
      have hDy2 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
          (q.2.1 + ε • δq.2.1) x y =
          plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.1 x y +
            ε * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY δq.2.1 x y := by
        rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
          (f := q.2.1) (g := ε • δq.2.1) (fun s ↦ (hDiffqY x s).2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδY x s).2.1 ε) (hIntqYM x hx y hy).2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYM x hx y hy).2.1)
          (hIntqYP x hx y hy).2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYP x hx y hy).2.1),
          plateNonlocalDerivY_smul]
      have hDx3 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
          (q.2.2.1 + ε • δq.2.2.1) x y =
          plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.1 x y +
            ε * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX δq.2.2.1 x y := by
        rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
          (f := q.2.2.1) (g := ε • δq.2.2.1) (fun s ↦ (hDiffqX y s).2.2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδX y s).2.2.1 ε) (hIntqXM x hx y hy).2.2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXM x hx y hy).2.2.1)
          (hIntqXP x hx y hy).2.2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXP x hx y hy).2.2.1),
          plateNonlocalDerivX_smul]
      have hDy3 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
          (q.2.2.1 + ε • δq.2.2.1) x y =
          plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.1 x y +
            ε * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY δq.2.2.1 x y := by
        rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
          (f := q.2.2.1) (g := ε • δq.2.2.1) (fun s ↦ (hDiffqY x s).2.2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδY x s).2.2.1 ε) (hIntqYM x hx y hy).2.2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYM x hx y hy).2.2.1)
          (hIntqYP x hx y hy).2.2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYP x hx y hy).2.2.1),
          plateNonlocalDerivY_smul]
      have hDx4 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
          (q.2.2.2.1 + ε • δq.2.2.2.1) x y =
          plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.1 x y +
            ε * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX δq.2.2.2.1 x y := by
        rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
          (f := q.2.2.2.1) (g := ε • δq.2.2.2.1) (fun s ↦ (hDiffqX y s).2.2.2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδX y s).2.2.2.1 ε)
          (hIntqXM x hx y hy).2.2.2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXM x hx y hy).2.2.2.1)
          (hIntqXP x hx y hy).2.2.2.1
          (intervalIntegrable_plateX_smul ε x y (hIntδXP x hx y hy).2.2.2.1),
          plateNonlocalDerivX_smul]
      have hDy4 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
          (q.2.2.2.1 + ε • δq.2.2.2.1) x y =
          plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.1 x y +
            ε * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY δq.2.2.2.1 x y := by
        rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
          (f := q.2.2.2.1) (g := ε • δq.2.2.2.1) (fun s ↦ (hDiffqY x s).2.2.2.1)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδY x s).2.2.2.1 ε)
          (hIntqYM x hx y hy).2.2.2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYM x hx y hy).2.2.2.1)
          (hIntqYP x hx y hy).2.2.2.1
          (intervalIntegrable_plateY_smul ε x y (hIntδYP x hx y hy).2.2.2.1),
          plateNonlocalDerivY_smul]
      have hDx5 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
          (q.2.2.2.2 + ε • δq.2.2.2.2) x y =
          plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.2 x y +
            ε * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX δq.2.2.2.2 x y := by
        rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
          (f := q.2.2.2.2) (g := ε • δq.2.2.2.2) (fun s ↦ (hDiffqX y s).2.2.2.2)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδX y s).2.2.2.2 ε)
          (hIntqXM x hx y hy).2.2.2.2
          (intervalIntegrable_plateX_smul ε x y (hIntδXM x hx y hy).2.2.2.2)
          (hIntqXP x hx y hy).2.2.2.2
          (intervalIntegrable_plateX_smul ε x y (hIntδXP x hx y hy).2.2.2.2),
          plateNonlocalDerivX_smul]
      have hDy5 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
          (q.2.2.2.2 + ε • δq.2.2.2.2) x y =
          plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.2 x y +
            ε * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY δq.2.2.2.2 x y := by
        rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
          (f := q.2.2.2.2) (g := ε • δq.2.2.2.2) (fun s ↦ (hDiffqY x s).2.2.2.2)
          (fun s ↦ DifferentiableAt.const_smul (hDiffδY x s).2.2.2.2 ε)
          (hIntqYM x hx y hy).2.2.2.2
          (intervalIntegrable_plateY_smul ε x y (hIntδYM x hx y hy).2.2.2.2)
          (hIntqYP x hx y hy).2.2.2.2
          (intervalIntegrable_plateY_smul ε x y (hIntδYP x hx y hy).2.2.2.2),
          plateNonlocalDerivY_smul]
      refine ⟨?_, ?_, ?_⟩
      · simp only [mindlinMembraneIntegrand_def, mindlinMembraneBilinear_def,
          Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
        rw [hDx1, hDy1, hDx2, hDy2]; ring
      · simp only [mindlinBendingIntegrand_def, mindlinBendingBilinear_def,
          Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
        rw [hDx4, hDy4, hDx5, hDy5]; ring
      · simp only [mindlinShearIntegrand_def, mindlinShearBilinear_def,
          Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
        rw [hDx3, hDy3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hMemExp : (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
        (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
        2 * ε * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinMembraneBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
        ε ^ 2 * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := by
      have hy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p,
          (∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
          (∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
          2 * ε * (∫ y in (0 : ℝ)..B_p, mindlinMembraneBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
          ε ^ 2 * (∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := fun x hx ↦ by
        have h1 := intervalIntegral.integral_add
          (hIntMqy x hx) ((hIntCrossMy x hx).const_mul (2 * ε))
        have h2 := intervalIntegral.integral_add
          ((hIntMqy x hx).add ((hIntCrossMy x hx).const_mul (2 * ε)))
          ((hIntMδy x hx).const_mul (ε ^ 2))
        rw [intervalIntegral.integral_const_mul] at h1 h2
        rw [intervalIntegral.integral_congr fun y hy ↦ (hptAll x hx y hy).1, h2, h1]
      have hx1 := intervalIntegral.integral_add hIntMqx (hIntCrossMx.const_mul (2 * ε))
      have hx2 := intervalIntegral.integral_add
        (hIntMqx.add (hIntCrossMx.const_mul (2 * ε))) (hIntMδx.const_mul (ε ^ 2))
      rw [intervalIntegral.integral_const_mul] at hx1 hx2
      rw [intervalIntegral.integral_congr hy, hx2, hx1]
    have hBendExp : (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
        (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
        2 * ε * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinBendingBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
        ε ^ 2 * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := by
      have hy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p,
          (∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
          (∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
          2 * ε * (∫ y in (0 : ℝ)..B_p, mindlinBendingBilinear E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
          ε ^ 2 * (∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := fun x hx ↦ by
        have h1 := intervalIntegral.integral_add
          (hIntBqy x hx) ((hIntCrossBy x hx).const_mul (2 * ε))
        have h2 := intervalIntegral.integral_add
          ((hIntBqy x hx).add ((hIntCrossBy x hx).const_mul (2 * ε)))
          ((hIntBδy x hx).const_mul (ε ^ 2))
        rw [intervalIntegral.integral_const_mul] at h1 h2
        rw [intervalIntegral.integral_congr fun y hy ↦ (hptAll x hx y hy).2.1, h2, h1]
      have hx1 := intervalIntegral.integral_add hIntBqx (hIntCrossBx.const_mul (2 * ε))
      have hx2 := intervalIntegral.integral_add
        (hIntBqx.add (hIntCrossBx.const_mul (2 * ε))) (hIntBδx.const_mul (ε ^ 2))
      rw [intervalIntegral.integral_const_mul] at hx1 hx2
      rw [intervalIntegral.integral_congr hy, hx2, hx1]
    have hShearExp : (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
        (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
        2 * ε * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinShearBilinear G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
        ε ^ 2 * (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
          mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := by
      have hy : ∀ x ∈ Set.uIcc (0 : ℝ) L_p,
          (∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) =
          (∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
          2 * ε * (∫ y in (0 : ℝ)..B_p, mindlinShearBilinear G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q δq x y) +
          ε ^ 2 * (∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY δq x y) := fun x hx ↦ by
        have h1 := intervalIntegral.integral_add
          (hIntSqy x hx) ((hIntCrossSy x hx).const_mul (2 * ε))
        have h2 := intervalIntegral.integral_add
          ((hIntSqy x hx).add ((hIntCrossSy x hx).const_mul (2 * ε)))
          ((hIntSδy x hx).const_mul (ε ^ 2))
        rw [intervalIntegral.integral_const_mul] at h1 h2
        rw [intervalIntegral.integral_congr fun y hy ↦ (hptAll x hx y hy).2.2, h2, h1]
      have hx1 := intervalIntegral.integral_add hIntSqx (hIntCrossSx.const_mul (2 * ε))
      have hx2 := intervalIntegral.integral_add
        (hIntSqx.add (hIntCrossSx.const_mul (2 * ε))) (hIntSδx.const_mul (ε ^ 2))
      rw [intervalIntegral.integral_const_mul] at hx1 hx2
      rw [intervalIntegral.integral_congr hy, hx2, hx1]
    have hEexp : nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) =
          E₀ + B₁ * ε + E₂ * ε ^ 2 := by
      have hLHS : nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) =
          (1 / 2 : ℝ) *
            ((∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
                lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) +
              (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
                lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y) +
              (∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
                lMinusX lPlusX cMinusX cPlusX
                lMinusY lPlusY cMinusY cPlusY (q + ε • δq) x y)) := by
        simp only [nonlocalMindlinEnergy_def, mindlinPlateEnergy_def, mindlinMembraneEnergy_def,
          mindlinBendingEnergy_def, mindlinShearEnergy_def, mindlinMembraneIntegrand_def,
          mindlinBendingIntegrand_def, mindlinShearIntegrand_def]
        ring
      rw [hLHS, hMemExp, hBendExp, hShearExp, hB₁_split]
      simp only [E₀, E₂, nonlocalMindlinEnergy_def, mindlinPlateEnergy_def,
        mindlinMembraneEnergy_def, mindlinBendingEnergy_def, mindlinShearEnergy_def,
        mindlinMembraneIntegrand_def, mindlinBendingIntegrand_def, mindlinShearIntegrand_def]
      ring
    have hWexp : mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ
        (q.1 + ε • δq.1) (q.2.1 + ε • δq.2.1) (q.2.2.1 + ε • δq.2.2.1)
        (q.2.2.2.1 + ε • δq.2.2.2.1) (q.2.2.2.2 + ε • δq.2.2.2.2) = W₀ + W₁ * ε := by
      dsimp [W₀, W₁]
      rw [mindlin3DExternalWork_eq, mindlin3DExternalWork_eq]
      have hyW : ∀ x ∈ Set.uIcc (0 : ℝ) L_p,
          (∫ y in (0 : ℝ)..B_p,
            (Fₓ x y * (q.1 + ε • δq.1) x y + Fᵧ x y * (q.2.1 + ε • δq.2.1) x y +
              F_z x y * (q.2.2.1 + ε • δq.2.2.1) x y +
              M_θₓ x y * (q.2.2.2.1 + ε • δq.2.2.2.1) x y +
              M_θᵧ x y * (q.2.2.2.2 + ε • δq.2.2.2.2) x y)) =
          (∫ y in (0 : ℝ)..B_p,
            (Fₓ x y * q.1 x y + Fᵧ x y * q.2.1 x y + F_z x y * q.2.2.1 x y +
              M_θₓ x y * q.2.2.2.1 x y + M_θᵧ x y * q.2.2.2.2 x y)) +
            ε * (∫ y in (0 : ℝ)..B_p,
              (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
                M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y)) := fun x hx ↦ by
        have h1 := intervalIntegral.integral_add (hIntWorkqy x hx) ((hIntWorkδy x hx).const_mul ε)
        rw [intervalIntegral.integral_const_mul] at h1
        have hfn : ∀ y ∈ Set.uIcc (0 : ℝ) B_p,
            Fₓ x y * (q.1 + ε • δq.1) x y + Fᵧ x y * (q.2.1 + ε • δq.2.1) x y +
              F_z x y * (q.2.2.1 + ε • δq.2.2.1) x y +
              M_θₓ x y * (q.2.2.2.1 + ε • δq.2.2.2.1) x y +
              M_θᵧ x y * (q.2.2.2.2 + ε • δq.2.2.2.2) x y =
            (Fₓ x y * q.1 x y + Fᵧ x y * q.2.1 x y + F_z x y * q.2.2.1 x y +
                M_θₓ x y * q.2.2.2.1 x y + M_θᵧ x y * q.2.2.2.2 x y) +
              ε * (Fₓ x y * δq.1 x y + Fᵧ x y * δq.2.1 x y + F_z x y * δq.2.2.1 x y +
                M_θₓ x y * δq.2.2.2.1 x y + M_θᵧ x y * δq.2.2.2.2 x y) := fun y _ ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [intervalIntegral.integral_congr hfn, h1]
      have hx1 := intervalIntegral.integral_add hIntWorkqx (hIntWorkδx.const_mul ε)
      rw [intervalIntegral.integral_const_mul] at hx1
      rw [intervalIntegral.integral_congr hyW, hx1]; ring
    simp only [nonlocalMindlinPotential_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd]
    rw [hEexp, hWexp]; ring
  rw [hpoly]
  have hd : HasDerivAt (fun ε : ℝ ↦ (E₀ - W₀) + (B₁ - W₁) * ε + E₂ * ε ^ 2)
      ((B₁ - W₁) * 1 + E₂ * (2 * 0 ^ (2 - 1))) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (B₁ - W₁)).const_add (E₀ - W₀)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul E₂)
  simpa [mindlinFirstVariation_def, B₁, W₁] using hd

end MindlinPlateVariational

/-! ### Intended-Domain Joint Non-Vacuity Benchmark (`Main.tex:484–491, 587–615`) -/

section BenchmarkNonVacuity

/-- Intended-domain joint non-vacuity benchmark instantiating the paper's isotropic material
(`E = 30 × 10^9`, `ν = 0.3`), beam/plate dimensions (`L = B = 1`, `h = 1 / 10`, `κ_s = 5 / 6`),
and exponential/power-law kernel parameters (`l₀ = 1 / 200`, `l_f = 1 / 2`, `α = 7 / 10`),
verifying that elasticity symmetry/positive-definiteness, kernel positivity, canonical
frame-invariance multipliers, rigid-body objectivity, stored-energy positivity, and beam/plate
energy nonnegativity all hold jointly. -/
theorem benchmark_beam_plate_joint_nonvacuity :
    let E : ℝ := 30 * 10 ^ 9
    let ν : ℝ := 3 / 10
    let κ : ℝ := E / (3 * (1 - 2 * ν))
    let μ : ℝ := E / (2 * (1 + ν))
    let L : ℝ := 1
    let B : ℝ := 1
    let h : ℝ := 1 / 10
    let κ_s : ℝ := 5 / 6
    let l₀ : ℝ := 1 / 200
    let l_f : ℝ := 1 / 2
    let α : ℝ := 7 / 10
    let C : FourthOrderTensor (Fin 3) := isotropicElasticity κ μ
    let K_exp := expNonlocalKernel (d := 3) l₀
    let K_pl := powerLawNonlocalKernel (d := 3) α
    let lHor : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ l_f
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
    (0 < E ∧ |ν| < 1 ∧ 0 < κ ∧ 0 < μ ∧ 0 < κ_s ∧ 0 < L ∧ 0 < B ∧ 0 < h ∧
      0 < l₀ ∧ 0 < l_f ∧ 0 < α ∧ α < 1) ∧
    (IsHookeTensor C ∧ IsSymmPosDefTensor C) ∧
    (∀ j : Fin 3,
      frameInvMultiplierMinus K_exp (lHor j) j x₀ = frameInvMultiplierPlus K_exp (lHor j) j x₀ ∧
      frameInvMultiplierMinus K_pl (lHor j) j x₀ = frameInvMultiplierPlus K_pl (lHor j) j x₀) ∧
    (∀ (c : EuclideanSpace ℝ (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      nonlocalGradMat K_exp lHor lHor
        (fun j ↦ frameInvMultiplierMinus K_exp (lHor j) j)
        (fun j ↦ frameInvMultiplierPlus K_exp (lHor j) j) (rigidMotion c Q) x₀ = Q) ∧
    (0 < nonlocalEnergyDensity C K_exp lHor lHor
      (fun j ↦ frameInvMultiplierMinus K_exp (lHor j) j)
      (fun j ↦ frameInvMultiplierPlus K_exp (lHor j) j)
      (fun y ↦ EuclideanSpace.single 0 (y 0)) x₀) ∧
    (∀ Dₓu₀ Dₓw₀ Dₓθₓ θₓ,
      0 ≤ timoshenkoBeamEnergy E μ κ_s L h h Dₓu₀ Dₓw₀ Dₓθₓ θₓ) ∧
    (∀ Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ,
      0 ≤ mindlinPlateEnergy E ν μ κ_s L B h
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ) := by
  intro E ν κ μ L B h κ_s l₀ l_f α C K_exp K_pl lHor x₀
  have hparams : 0 < E ∧ |ν| < 1 ∧ 0 < κ ∧ 0 < μ ∧ 0 < κ_s ∧ 0 < L ∧ 0 < B ∧ 0 < h ∧
      0 < l₀ ∧ 0 < l_f ∧ 0 < α ∧ α < 1 := by
    dsimp [E, ν, κ, μ, L, B, h, κ_s, l₀, l_f, α]; norm_num
  rcases hparams with ⟨hE, hν, hκ, hμ, hκs, hL, hB, hh, hl₀, hlf, hα0, hα1⟩
  refine ⟨⟨hE, hν, hκ, hμ, hκs, hL, hB, hh, hl₀, hlf, hα0, hα1⟩,
    ⟨isHookeTensor_iff.mpr (by
        change HasMinorSymm (isotropicElasticity κ μ : FourthOrderTensor (Fin 3)) ∧
          HasMajorSymm (isotropicElasticity κ μ : FourthOrderTensor (Fin 3))
        rw [isotropicElasticity_def]
        exact ⟨hasMinorSymm_isotropicTensor ((Fintype.card (Fin 3) : ℝ) * κ) (2 * μ),
         hasMajorSymm_isotropicTensor ((Fintype.card (Fin 3) : ℝ) * κ) (2 * μ)⟩),
      isSymmPosDefTensor_isotropicElasticity hκ hμ⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · exact frameInvMultiplier_eq_of_symm_eq_horizon hlf.le (fun u _ ↦ by
        simp [K_exp, expNonlocalKernel_updateCoord_right]) rfl rfl
    · exact frameInvMultiplier_eq_of_symm_eq_horizon hlf.le (fun u _ ↦ by
        simp [K_pl, powerLawNonlocalKernel_updateCoord_right]) rfl rfl
  · intro c Q
    refine nonlocalGradMat_rigidMotion c Q (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [integral_expNonlocalKernel_left hl₀ hlf.le]
      exact (mul_pos hl₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlf) hl₀)))).ne'
    · rw [integral_expNonlocalKernel_right hl₀ hlf.le]
      exact (mul_pos hl₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlf) hl₀)))).ne'
  · exact (printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity hκ hμ hl₀
      (fun _ ↦ hlf) (fun _ ↦ hlf) (x := x₀)).1
  · intro Dₓu₀ Dₓw₀ Dₓθₓ θₓ
    rw [timoshenkoBeamEnergy_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun x _ ↦ ?_)
    have hA : 0 ≤ rectBeamArea h h := by
      rw [rectBeamArea_def]; exact mul_nonneg hh.le hh.le
    have hI : 0 ≤ rectBeamInertia h h := by
      rw [rectBeamInertia_def]; positivity
    positivity
  · intro Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ
    exact mindlinPlateEnergy_nonneg hE.le hν.le hμ.le hκs.le hL.le hB.le hh.le
      Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ

/-- Joint variational non-vacuity benchmark establishing simultaneously that non-trivial
cantilever beam (`q₁ ∈ cantileverBeamSubspace`) and clamped plate (`q₂ ∈ clampedPlateSubspace`)
displacement tuples under nonzero loading satisfy all regularity, integrability, and Gateaux
first-variation hypotheses of `hasDerivAt_nonlocalTimoshenkoPotential` and
`hasDerivAt_nonlocalMindlinPotential`. -/
theorem benchmark_beam_plate_variational_joint_nonvacuity :
    let E : ℝ := 30 * 10 ^ 9
    let ν : ℝ := 3 / 10
    let G : ℝ := E / (2 * (1 + ν))
    let κ_s : ℝ := 5 / 6
    let L : ℝ := 1
    let B : ℝ := 1
    let h : ℝ := 1 / 10
    let K₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let l₁ : ℝ → ℝ := fun _ ↦ 1 / 2
    let c₁ : ℝ → ℝ := fun _ ↦ 1 / 2
    let F₁ : ℝ → ℝ := fun _ ↦ 1
    let q₁ : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) := (fun x ↦ x, fun x ↦ x, fun x ↦ x)
    let K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ _ ↦ 1
    let l₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let c₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let F₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let φ : ℝ → ℝ → ℝ := fun x y ↦ x * (L - x) * (y * (B - y))
    let q₂ : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
      (φ, φ, φ, φ, φ)
    (q₁ ≠ 0 ∧ q₁ ∈ cantileverBeamSubspace) ∧
    (q₂ ≠ 0 ∧ q₂ ∈ clampedPlateSubspace L B) ∧
    HasDerivAt
      (fun ε : ℝ ↦ nonlocalTimoshenkoPotential E G κ_s L h h K₁ l₁ l₁ c₁ c₁ F₁ F₁ F₁
        (q₁ + ε • q₁))
      (timoshenkoFirstVariation E G κ_s L h h K₁ l₁ l₁ c₁ c₁ F₁ F₁ F₁ q₁ q₁) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦ nonlocalMindlinPotential E ν G κ_s L B h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂
        F₂ F₂ F₂ F₂ F₂ (q₂ + ε • q₂))
      (mindlinFirstVariation E ν G κ_s L B h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂
        F₂ F₂ F₂ F₂ F₂ q₂ q₂) 0 := by
  intro E ν G κ_s L B h K₁ l₁ c₁ F₁ q₁ K₂ l₂ c₂ F₂ φ q₂
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg Prod.fst h0) 1
    norm_num [q₁] at this
  have hq₁_mem : q₁ ∈ cantileverBeamSubspace := by
    rw [mem_cantileverBeamSubspace_iff]; simp [q₁]
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun (congrArg Prod.fst h0) (1 / 2)) (1 / 2)
    norm_num [q₂, φ, L, B] at this
  have hq₂_mem : q₂ ∈ clampedPlateSubspace L B := by
    rw [mem_clampedPlateSubspace_iff]
    refine ⟨fun y ↦ ⟨?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩⟩ <;> simp [q₂, φ]
  have hDeriv_id (s : ℝ) : deriv (fun t : ℝ ↦ t) s = 1 := (hasDerivAt_id s).deriv
  have hbeamDeriv : beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ (fun x : ℝ ↦ x) = fun _ ↦ 1 / 2 := by
    ext x
    rw [beamNonlocalDeriv_def]
    simp only [K₁, l₁, c₁, hDeriv_id, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hq₁_int (x a b : ℝ) :
      IntervalIntegrable (fun s ↦ K₁ x s * deriv (fun t : ℝ ↦ t) s) volume a b := by
    simp [K₁, hDeriv_id]
  have htimoshenko_cont : Continuous
      (timoshenkoIntegrand E G κ_s h h K₁ l₁ l₁ c₁ c₁ q₁) := by
    have hfn : timoshenkoIntegrand E G κ_s h h K₁ l₁ l₁ c₁ c₁ q₁ = fun x ↦
        E * rectBeamArea h h * (1 / 2) ^ 2 + E * rectBeamInertia h h * (1 / 2) ^ 2 +
          κ_s * G * rectBeamArea h h * (1 / 2 - x) ^ 2 := funext fun x ↦ by
      simp [timoshenkoIntegrand_def, q₁, hbeamDeriv]
    rw [hfn]; fun_prop
  have hBeamVar : HasDerivAt
      (fun ε : ℝ ↦ nonlocalTimoshenkoPotential E G κ_s L h h K₁ l₁ l₁ c₁ c₁ F₁ F₁ F₁
        (q₁ + ε • q₁))
      (timoshenkoFirstVariation E G κ_s L h h K₁ l₁ l₁ c₁ c₁ F₁ F₁ F₁ q₁ q₁) 0 := by
    refine hasDerivAt_nonlocalTimoshenkoPotential K₁ l₁ l₁ c₁ c₁ F₁ F₁ F₁ q₁ q₁
      (fun s ↦ ⟨differentiableAt_id, differentiableAt_id, differentiableAt_id⟩)
      (fun s ↦ ⟨differentiableAt_id, differentiableAt_id, differentiableAt_id⟩)
      (fun x _ ↦ ⟨hq₁_int x _ _, hq₁_int x _ _, hq₁_int x _ _⟩)
      (fun x _ ↦ ⟨hq₁_int x _ _, hq₁_int x _ _, hq₁_int x _ _⟩)
      (fun x _ ↦ ⟨hq₁_int x _ _, hq₁_int x _ _, hq₁_int x _ _⟩)
      (fun x _ ↦ ⟨hq₁_int x _ _, hq₁_int x _ _, hq₁_int x _ _⟩)
      (htimoshenko_cont.intervalIntegrable 0 L) (htimoshenko_cont.intervalIntegrable 0 L)
      ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ 0 L
      have hfn : (fun x ↦
          E * rectBeamArea h h *
            beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.1 x *
            beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.1 x +
          E * rectBeamInertia h h *
            beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.2.2 x *
            beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.2.2 x +
          κ_s * G * rectBeamArea h h *
            (beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.2.1 x - q₁.2.2 x) *
            (beamNonlocalDeriv K₁ l₁ l₁ c₁ c₁ q₁.2.1 x - q₁.2.2 x)) =
          fun x ↦ E * rectBeamArea h h * (1 / 2) * (1 / 2) +
            E * rectBeamInertia h h * (1 / 2) * (1 / 2) +
            κ_s * G * rectBeamArea h h * (1 / 2 - x) * (1 / 2 - x) := funext fun x ↦ by
        simp [q₁, hbeamDeriv]
      rw [hfn]; fun_prop
    · exact Continuous.intervalIntegrable (by dsimp only [q₁, F₁]; fun_prop) 0 L
    · exact Continuous.intervalIntegrable (by dsimp only [q₁, F₁]; fun_prop) 0 L
  have hDeriv_φX (y s : ℝ) :
      HasDerivAt (fun t ↦ φ t y) ((L - 2 * s) * (y * (B - y))) s := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ L - t) (-1) s := by
      simpa using (hasDerivAt_const s L).fun_sub (hasDerivAt_id s)
    have ht : HasDerivAt (fun t : ℝ ↦ t * (L - t)) (1 * (L - s) + s * (-1)) s :=
      (hasDerivAt_id s).mul hd1
    have ht' : HasDerivAt (fun t : ℝ ↦ t * (L - t)) (L - 2 * s) s := by
      convert ht using 1; ring
    exact ht'.mul_const (y * (B - y))
  have hDeriv_φY (x s : ℝ) :
      HasDerivAt (fun t ↦ φ x t) ((x * (L - x)) * (B - 2 * s)) s := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ B - t) (-1) s := by
      simpa using (hasDerivAt_const s B).fun_sub (hasDerivAt_id s)
    have ht : HasDerivAt (fun t : ℝ ↦ t * (B - t)) (1 * (B - s) + s * (-1)) s :=
      (hasDerivAt_id s).mul hd1
    have ht' : HasDerivAt (fun t : ℝ ↦ t * (B - t)) (B - 2 * s) s := by
      convert ht using 1; ring
    exact ht'.const_mul (x * (L - x))
  have hFTC_L (a b : ℝ) : ∫ s in a..b, (L - 2 * s) = (L * b - b ^ 2) - (L * a - a ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ L * s - s ^ 2)
      (fun s _ ↦ by
        have hs := ((hasDerivAt_id s).const_mul L).fun_sub (hasDerivAt_pow 2 s)
        simpa using hs.congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have hFTC_B (a b : ℝ) : ∫ s in a..b, (B - 2 * s) = (B * b - b ^ 2) - (B * a - a ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ B * s - s ^ 2)
      (fun s _ ↦ by
        have hs := ((hasDerivAt_id s).const_mul B).fun_sub (hasDerivAt_pow 2 s)
        simpa using hs.congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have hplateDX : plateNonlocalDerivX K₂ l₂ l₂ c₂ c₂ φ =
      fun x y ↦ (y * (B - y)) * (1 / 2 * (L - 2 * x)) := by
    ext x y
    rw [plateNonlocalDerivX_def]
    have hd : (fun s ↦ deriv (fun t ↦ φ t y) s) =
        fun s ↦ (L - 2 * s) * (y * (B - y)) :=
      funext fun s ↦ (hDeriv_φX y s).deriv
    simp only [K₂, l₂, c₂, one_mul, hd, intervalIntegral.integral_mul_const, hFTC_L]
    ring
  have hplateDY : plateNonlocalDerivY K₂ l₂ l₂ c₂ c₂ φ =
      fun x y ↦ (x * (L - x)) * (1 / 2 * (B - 2 * y)) := by
    ext x y
    rw [plateNonlocalDerivY_def]
    have hd : (fun s ↦ deriv (fun t ↦ φ x t) s) =
        fun s ↦ (x * (L - x)) * (B - 2 * s) :=
      funext fun s ↦ (hDeriv_φY x s).deriv
    simp only [K₂, l₂, c₂, one_mul, hd, intervalIntegral.integral_const_mul, hFTC_B]
    ring
  have hcont_poly {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
      ∀ x : ℝ, IntervalIntegrable (f x) volume 0 B :=
    fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 B
  have hcont_intY {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B, f x y) volume 0 L :=
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 B
    hc.intervalIntegrable 0 L
  have hM_cont : Continuous (Function.uncurry
      (mindlinMembraneIntegrand E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinMembraneIntegrand E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ p.1 p.2
    simp only [mindlinMembraneIntegrand_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hB_cont : Continuous (Function.uncurry
      (mindlinBendingIntegrand E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinBendingIntegrand E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ p.1 p.2
    simp only [mindlinBendingIntegrand_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hS_cont : Continuous (Function.uncurry
      (mindlinShearIntegrand G κ_s h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinShearIntegrand G κ_s h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ p.1 p.2
    simp only [mindlinShearIntegrand_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hMB_cont : Continuous (Function.uncurry
      (mindlinMembraneBilinear E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinMembraneBilinear E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂ p.1 p.2
    simp only [mindlinMembraneBilinear_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hBB_cont : Continuous (Function.uncurry
      (mindlinBendingBilinear E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinBendingBilinear E ν h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂ p.1 p.2
    simp only [mindlinBendingBilinear_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hSB_cont : Continuous (Function.uncurry
      (mindlinShearBilinear G κ_s h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂)) := by
    change Continuous fun p : ℝ × ℝ ↦
      mindlinShearBilinear G κ_s h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ q₂ q₂ p.1 p.2
    simp only [mindlinShearBilinear_def]
    dsimp only [q₂]
    simp only [hplateDX, hplateDY]
    fun_prop
  have hW_cont : Continuous (Function.uncurry fun x y ↦
      F₂ x y * q₂.1 x y + F₂ x y * q₂.2.1 x y + F₂ x y * q₂.2.2.1 x y +
        F₂ x y * q₂.2.2.2.1 x y + F₂ x y * q₂.2.2.2.2 x y) := by
    change Continuous fun p : ℝ × ℝ ↦
      F₂ p.1 p.2 * q₂.1 p.1 p.2 + F₂ p.1 p.2 * q₂.2.1 p.1 p.2 +
        F₂ p.1 p.2 * q₂.2.2.1 p.1 p.2 + F₂ p.1 p.2 * q₂.2.2.2.1 p.1 p.2 +
        F₂ p.1 p.2 * q₂.2.2.2.2 p.1 p.2
    dsimp only [q₂, F₂, φ]
    fun_prop
  have hIntX (x y a b : ℝ) :
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ φ t y) s) volume a b := by
    have hfn : (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ φ t y) s) =
        fun s ↦ (L - 2 * s) * (y * (B - y)) :=
      funext fun s ↦ by simp [K₂, (hDeriv_φX y s).deriv]
    rw [hfn]; exact Continuous.intervalIntegrable (by fun_prop) a b
  have hIntY (x y a b : ℝ) :
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ φ x t) s) volume a b := by
    have hfn : (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ φ x t) s) =
        fun s ↦ (x * (L - x)) * (B - 2 * s) :=
      funext fun s ↦ by simp [K₂, (hDeriv_φY x s).deriv]
    rw [hfn]; exact Continuous.intervalIntegrable (by fun_prop) a b
  have hMindlinVar : HasDerivAt
      (fun ε : ℝ ↦ nonlocalMindlinPotential E ν G κ_s L B h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂
        F₂ F₂ F₂ F₂ F₂ (q₂ + ε • q₂))
      (mindlinFirstVariation E ν G κ_s L B h K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂
        F₂ F₂ F₂ F₂ F₂ q₂ q₂) 0 := by
    refine hasDerivAt_nonlocalMindlinPotential K₂ l₂ l₂ c₂ c₂ l₂ l₂ c₂ c₂ F₂ F₂ F₂ F₂ F₂ q₂ q₂
      (fun y s ↦ ⟨(hDeriv_φX y s).differentiableAt, (hDeriv_φX y s).differentiableAt,
        (hDeriv_φX y s).differentiableAt, (hDeriv_φX y s).differentiableAt,
        (hDeriv_φX y s).differentiableAt⟩)
      (fun x s ↦ ⟨(hDeriv_φY x s).differentiableAt, (hDeriv_φY x s).differentiableAt,
        (hDeriv_φY x s).differentiableAt, (hDeriv_φY x s).differentiableAt,
        (hDeriv_φY x s).differentiableAt⟩)
      (fun y s ↦ ⟨(hDeriv_φX y s).differentiableAt, (hDeriv_φX y s).differentiableAt,
        (hDeriv_φX y s).differentiableAt, (hDeriv_φX y s).differentiableAt,
        (hDeriv_φX y s).differentiableAt⟩)
      (fun x s ↦ ⟨(hDeriv_φY x s).differentiableAt, (hDeriv_φY x s).differentiableAt,
        (hDeriv_φY x s).differentiableAt, (hDeriv_φY x s).differentiableAt,
        (hDeriv_φY x s).differentiableAt⟩)
      (fun x _ y _ ↦ ⟨hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _, hIntX x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _⟩)
      (fun x _ y _ ↦ ⟨hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _, hIntY x y _ _⟩)
      (fun x _ ↦ hcont_poly hM_cont x) (fun x _ ↦ hcont_poly hB_cont x)
      (fun x _ ↦ hcont_poly hS_cont x) (fun x _ ↦ hcont_poly hM_cont x)
      (fun x _ ↦ hcont_poly hB_cont x) (fun x _ ↦ hcont_poly hS_cont x)
      (fun x _ ↦ hcont_poly hMB_cont x) (fun x _ ↦ hcont_poly hBB_cont x)
      (fun x _ ↦ hcont_poly hSB_cont x) (hcont_intY hM_cont) (hcont_intY hB_cont)
      (hcont_intY hS_cont) (hcont_intY hM_cont) (hcont_intY hB_cont) (hcont_intY hS_cont)
      (hcont_intY hMB_cont) (hcont_intY hBB_cont) (hcont_intY hSB_cont)
      (fun x _ ↦ hcont_poly hW_cont x) (fun x _ ↦ hcont_poly hW_cont x)
      (hcont_intY hW_cont) (hcont_intY hW_cont)
  exact ⟨⟨hq₁_ne, hq₁_mem⟩, ⟨hq₂_ne, hq₂_mem⟩, hBeamVar, hMindlinVar⟩

end BenchmarkNonVacuity

end Papers.arxiv_2104_05818
