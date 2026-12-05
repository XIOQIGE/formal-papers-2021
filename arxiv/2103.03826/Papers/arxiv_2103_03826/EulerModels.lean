module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03826.Defs
public import PaperLib.Analysis.CompressibleEuler.EntropyPair

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Canonical 2D Compressible Euler Equations and Printed y-Flux Non-Symmetrizability

Formalization of the 2D compressible Euler equations, entropy pair, entropy-variable inverse map,
and analysis of the printed $y$-direction flux from Section 5.2 of `arXiv:2103.03826v1`:

1. **Canonical 2D Compressible Euler System & Entropy Pair (§5.2)**: `euler2DAdmissibleSet`,
   `euler2DPressure`, `euler2DFluxX`, `euler2DFluxY`, `euler2DThermoEntropy`, `euler2DEntropy`,
   `euler2DEntropyVar`, `euler2DEntropyFluxX`, `euler2DEntropyFluxY`, and inverse map
   `euler2DConsOfEntropyVar` on `euler2DEntropyVarDom = {w | w 3 < 0}`.
2. **Printed $y$-Flux Analysis (`\label{eq:euler_fluxes}`, §5.2)**: `euler2DFluxYPrinted`,
   `not_isEntropySymmetrized_euler2DFluxYPrinted`, `not_exists_isEntropyFlux_euler2DFluxYPrinted`.

## Main declarations

- `Papers.«arxiv-2103.03826».euler2DAdmissibleSet`, `euler2DPressure`, `euler2DFluxX`,
  `euler2DFluxY`, `euler2DEntropy`, `euler2DEntropyVar`, `differentiableAt_euler2DEntropy`,
  `scalarGrad_euler2DEntropy`, `euler2DConsOfEntropyVar`,
  `isEntropySymmetrized_euler2DFluxX`, `isEntropySymmetrized_euler2DFluxY`.
- `Papers.«arxiv-2103.03826».euler2DFluxYPrinted`, `not_isEntropySymmetrized_euler2DFluxYPrinted`,
  `not_exists_isEntropyFlux_euler2DFluxYPrinted`, `not_isEntropyFlux_euler2DFluxYPrinted`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`): Section 4.1
  (`\label{eq:symmetrize}`, `\label{eq:entropy_flux}`) and Section 5.2 (`\label{eq:euler_fluxes}`,
  `template.tex:730-761`).

## Formalization notes

- In `\label{eq:euler_fluxes}` (`template.tex:751`), the fourth component of $\bm{\mathcal{F}}_y$
  is printed as $(e + p) u$ rather than $(e + p) v$; `euler2DFluxYPrinted` fails
  `\label{eq:symmetrize}` and `\label{eq:entropy_flux}`, while `euler2DFluxY` satisfies both.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03826

open CompressibleEuler
open scoped Matrix Topology

/-! ### 1. Canonical 2D Compressible Euler System, Entropy Pair, and Inverse Mapping (§5.2) -/

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private abbrev coordCLM (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private lemma finToCons_two_m0 (u : Fin 4 → ℝ) : (finToCons (d := 2) u).2.1 0 = u 1 := rfl
private lemma finToCons_two_m1 (u : Fin 4 → ℝ) : (finToCons (d := 2) u).2.1 1 = u 2 := rfl
private lemma finToCons_two_e (u : Fin 4 → ℝ) : (finToCons (d := 2) u).2.2 = u 3 := rfl
private lemma consToFin_two_1 (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consToFin U 1 = U.2.1 0 := consToFin_momentum_idx U 0
private lemma consToFin_two_2 (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consToFin U 2 = U.2.1 1 := consToFin_momentum_idx U 1
private lemma consToFin_two_3 (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consToFin U 3 = U.2.2 := consToFin_last_idx U

private lemma norm_sq_euclideanSpace_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma fin4_ext_iff {u v : Fin 4 → ℝ} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

/-- Physically admissible conservative state space $\mathcal{D} \subseteq \mathbb{R}^4$ for the
2D compressible Euler equations (`template.tex:733-754`). -/
def euler2DAdmissibleSet : Set (Fin 4 → ℝ) := {u | finToCons u ∈ eulerAdmissibleSet 2}
theorem euler2DAdmissibleSet_def :
    euler2DAdmissibleSet = {u | finToCons u ∈ eulerAdmissibleSet 2} := by rfl

/-- Calorically perfect gas pressure $p(\bm{\mathcal{U}})$ (`template.tex:754`). -/
def euler2DPressure (γ : ℝ) (u : Fin 4 → ℝ) : ℝ := eulerPressureOfCons γ (finToCons u)
theorem euler2DPressure_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DPressure γ u = eulerPressureOfCons γ (finToCons u) := by rfl

/-- Explicit 4-component formula for `euler2DPressure` matching `template.tex:754`. -/
theorem euler2DPressure_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DPressure γ u = (γ - 1) * (u 3 - ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0)) := by
  rw [euler2DPressure_def, eulerPressureOfCons_def, norm_sq_euclideanSpace_two,
    finToCons_fst, finToCons_two_m0, finToCons_two_m1, finToCons_two_e]

/-- Internal-energy characterization of `euler2DAdmissibleSet`. -/
@[simp, grind =] theorem mem_euler2DAdmissibleSet_iff_internal (u : Fin 4 → ℝ) :
    u ∈ euler2DAdmissibleSet ↔ 0 < u 0 ∧ 0 < u 3 - ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0) := by
  change finToCons u ∈ eulerAdmissibleSet 2 ↔ _
  rw [mem_eulerAdmissibleSet_iff, norm_sq_euclideanSpace_two, finToCons_fst, finToCons_two_m0,
    finToCons_two_m1, finToCons_two_e]

/-- Positive-density and positive-pressure characterization of `euler2DAdmissibleSet`. -/
theorem mem_euler2DAdmissibleSet_iff {γ : ℝ} (hγ : 1 < γ) (u : Fin 4 → ℝ) :
    u ∈ euler2DAdmissibleSet ↔ 0 < u 0 ∧ 0 < euler2DPressure γ u := by
  rw [mem_euler2DAdmissibleSet_iff_internal, euler2DPressure_eq,
    mul_pos_iff_of_pos_left (sub_pos.mpr hγ)]

theorem euler2DPressure_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) : 0 < euler2DPressure γ u :=
  ((mem_euler2DAdmissibleSet_iff hγ u).mp hu).2

/-- Openness of `euler2DAdmissibleSet`. -/
theorem isOpen_euler2DAdmissibleSet : IsOpen euler2DAdmissibleSet :=
  (isOpen_eulerAdmissibleSet 2).preimage (finToCons (d := 2)).toContinuousLinearEquiv.continuous

/-- Convexity of `euler2DAdmissibleSet`. -/
theorem convex_euler2DAdmissibleSet : Convex ℝ euler2DAdmissibleSet :=
  (convex_eulerAdmissibleSet 2).linear_preimage (finToCons (d := 2)).toLinearMap

/-- 2D compressible Euler flux $\bm{\mathcal{F}}_x$ (`\label{eq:euler_fluxes}`). -/
def euler2DFluxX (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  consToFin (eulerFlux γ (0 : Fin 2) (finToCons u))
theorem euler2DFluxX_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxX γ u = consToFin (eulerFlux γ (0 : Fin 2) (finToCons u)) := by rfl

/-- Explicit 4-component formula for `euler2DFluxX` matching `\label{eq:euler_fluxes}`. -/
theorem euler2DFluxX_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxX γ u = ![u 1, (u 1 / u 0) * u 1 + euler2DPressure γ u, (u 1 / u 0) * u 2,
      (u 3 + euler2DPressure γ u) * (u 1 / u 0)] := by
  rw [fin4_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euler2DFluxX_def, consToFin_zero_idx, eulerFlux_fst, finToCons_two_m0]; rfl
  · rw [euler2DFluxX_def, consToFin_two_1, eulerFlux_momentum]
    simp [finToCons_fst, euler2DPressure_def, EuclideanSpace.single]
  · rw [euler2DFluxX_def, consToFin_two_2, eulerFlux_momentum]
    simp [finToCons_fst, EuclideanSpace.single]
  · rw [euler2DFluxX_def, consToFin_two_3, eulerFlux_energy, finToCons_fst,
      finToCons_two_m0, finToCons_two_e, ← euler2DPressure_def]; rfl

/-- 2D compressible Euler flux $\bm{\mathcal{F}}_y$ (`\label{eq:euler_fluxes}` repaired). -/
def euler2DFluxY (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  consToFin (eulerFlux γ (1 : Fin 2) (finToCons u))
theorem euler2DFluxY_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxY γ u = consToFin (eulerFlux γ (1 : Fin 2) (finToCons u)) := by rfl

/-- Explicit 4-component formula for `euler2DFluxY`. -/
theorem euler2DFluxY_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxY γ u = ![u 2, (u 2 / u 0) * u 1, (u 2 / u 0) * u 2 + euler2DPressure γ u,
      (u 3 + euler2DPressure γ u) * (u 2 / u 0)] := by
  rw [fin4_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euler2DFluxY_def, consToFin_zero_idx, eulerFlux_fst, finToCons_two_m1]; rfl
  · rw [euler2DFluxY_def, consToFin_two_1, eulerFlux_momentum]
    simp [finToCons_fst, EuclideanSpace.single]
  · rw [euler2DFluxY_def, consToFin_two_2, eulerFlux_momentum]
    simp [finToCons_fst, euler2DPressure_def, EuclideanSpace.single]
  · rw [euler2DFluxY_def, consToFin_two_3, eulerFlux_energy, finToCons_fst,
      finToCons_two_m1, finToCons_two_e, ← euler2DPressure_def]; rfl

/-- Dimensionless thermodynamic entropy $s = \ln(p / \rho^\gamma)$ (`template.tex:760`). -/
def euler2DThermoEntropy (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  thermoEntropy γ 1 1 (u 0) (euler2DPressure γ u)
theorem euler2DThermoEntropy_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DThermoEntropy γ u = thermoEntropy γ 1 1 (u 0) (euler2DPressure γ u) := by rfl

/-- For $\rho > 0$ and $p > 0$, `euler2DThermoEntropy` equals $\ln(p / \rho^\gamma)$. -/
theorem euler2DThermoEntropy_eq_log {γ : ℝ} {u : Fin 4 → ℝ}
    (hρ : 0 < u 0) (hp : 0 < euler2DPressure γ u) :
    euler2DThermoEntropy γ u = Real.log (euler2DPressure γ u / (u 0) ^ γ) := by
  rw [euler2DThermoEntropy_def, thermoEntropy_def, div_one, div_one,
    Real.log_div hp.ne' (Real.rpow_pos_of_pos hρ γ).ne', Real.log_rpow hρ]

/-- Mathematical entropy $\mathcal{S} = -\rho s / (\gamma - 1)$ (`template.tex:758`). -/
def euler2DEntropy (γ : ℝ) (u : Fin 4 → ℝ) : ℝ := tadmorEntropy γ 1 1 (finToCons u)
theorem euler2DEntropy_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropy γ u = tadmorEntropy γ 1 1 (finToCons u) := by rfl
theorem euler2DEntropy_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropy γ u = -(u 0) * euler2DThermoEntropy γ u / (γ - 1) := by rfl

/-- Strict convexity of `euler2DEntropy γ` on `euler2DAdmissibleSet` for $\gamma > 1$. -/
theorem strictConvexOn_euler2DEntropy {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ euler2DAdmissibleSet (euler2DEntropy γ) := by
  refine ⟨convex_euler2DAdmissibleSet, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
  have hne' : finToCons u₁ ≠ finToCons u₂ := fun h ↦ hne (finToCons.injective h)
  simpa only [euler2DEntropy_def, map_add, map_smul] using
    (strictConvexOn_tadmorEntropy (d := 2) hγ zero_lt_one zero_lt_one).2 hu₁ hu₂ hne' ha hb hab

/-- Entropy variable vector $\bm{\mathcal{W}}(\bm{\mathcal{U}})$ (`template.tex:508, 758`). -/
def euler2DEntropyVar (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  consToFin (tadmorEntropyVar γ 1 1 (finToCons u))
theorem euler2DEntropyVar_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropyVar γ u = consToFin (tadmorEntropyVar γ 1 1 (finToCons u)) := by rfl

/-- Explicit 4-component formula for `euler2DEntropyVar` whenever $\rho \ne 0$. -/
theorem euler2DEntropyVar_eq {γ : ℝ} {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    euler2DEntropyVar γ u =
      ![(γ - euler2DThermoEntropy γ u) / (γ - 1) -
          ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0 * euler2DPressure γ u),
        u 1 / euler2DPressure γ u, u 2 / euler2DPressure γ u, -(u 0 / euler2DPressure γ u)] := by
  rw [fin4_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euler2DEntropyVar_def, consToFin_zero_idx, tadmorEntropyVar_fst, norm_sq_euclideanSpace_two,
      velocityOfCons_apply, velocityOfCons_apply, finToCons_fst, finToCons_two_m0,
      finToCons_two_m1, ← euler2DPressure_def, ← euler2DThermoEntropy_def, vec4_zero]
    congr 1; field_simp [hρ]
  · rw [euler2DEntropyVar_def, consToFin_two_1, tadmorEntropyVar_momentum_eq_inv_pressure_smul hρ,
      PiLp.smul_apply, smul_eq_mul, finToCons_two_m0, ← euler2DPressure_def, inv_mul_eq_div,
      vec4_one]
  · rw [euler2DEntropyVar_def, consToFin_two_2, tadmorEntropyVar_momentum_eq_inv_pressure_smul hρ,
      PiLp.smul_apply, smul_eq_mul, finToCons_two_m1, ← euler2DPressure_def, inv_mul_eq_div,
      vec4_two]
  · rw [euler2DEntropyVar_def, consToFin_two_3, tadmorEntropyVar_energy, finToCons_fst,
      ← euler2DPressure_def, vec4_three]

/-- Mathematical entropy flux $\mathcal{G}_x(\bm{\mathcal{U}})$ (`template.tex:505-507`). -/
def euler2DEntropyFluxX (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  tadmorEntropyFlux γ 1 1 (0 : Fin 2) (finToCons u)
theorem euler2DEntropyFluxX_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropyFluxX γ u = tadmorEntropyFlux γ 1 1 (0 : Fin 2) (finToCons u) := by rfl
theorem euler2DEntropyFluxX_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropyFluxX γ u = euler2DEntropy γ u * (u 1 / u 0) := by
  rw [euler2DEntropyFluxX_def, tadmorEntropyFlux_def, velocityOfCons_apply, finToCons_fst,
    finToCons_two_m0, euler2DEntropy_def]

/-- Mathematical entropy flux $\mathcal{G}_y(\bm{\mathcal{U}})$ (`template.tex:505-507`). -/
def euler2DEntropyFluxY (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  tadmorEntropyFlux γ 1 1 (1 : Fin 2) (finToCons u)
theorem euler2DEntropyFluxY_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropyFluxY γ u = tadmorEntropyFlux γ 1 1 (1 : Fin 2) (finToCons u) := by rfl
theorem euler2DEntropyFluxY_eq (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DEntropyFluxY γ u = euler2DEntropy γ u * (u 2 / u 0) := by
  rw [euler2DEntropyFluxY_def, tadmorEntropyFlux_def, velocityOfCons_apply, finToCons_fst,
    finToCons_two_m1, euler2DEntropy_def]

private lemma contDiffOn_coord (i : Fin 4) {s : Set (Fin 4 → ℝ)} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun u : Fin 4 → ℝ ↦ u i) s := (coordCLM i).contDiff.contDiffOn
private lemma contDiffOn_euler2DPressure (γ : ℝ) :
    ContDiffOn ℝ 2 (euler2DPressure γ) euler2DAdmissibleSet := by
  rw [funext (euler2DPressure_eq γ)]
  exact contDiffOn_const.mul ((contDiffOn_coord 3).sub
    ((((contDiffOn_coord 1).pow 2).add ((contDiffOn_coord 2).pow 2)).div
      (contDiffOn_const.mul (contDiffOn_coord 0)) fun u hu ↦
        mul_ne_zero two_ne_zero ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne'))
private lemma contDiffOn_euler2DThermoEntropy {γ : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 2 (euler2DThermoEntropy γ) euler2DAdmissibleSet := by
  have heq : euler2DThermoEntropy γ =
      fun u ↦ Real.log (euler2DPressure γ u) - γ * Real.log (u 0) := by
    ext u; rw [euler2DThermoEntropy_def, thermoEntropy_def, div_one, div_one]
  rw [heq]
  exact ((contDiffOn_euler2DPressure γ).log fun _ hu ↦ (euler2DPressure_pos hγ hu).ne').sub
    (contDiffOn_const.mul ((contDiffOn_coord 0).log
      fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne'))
private lemma contDiffOn_euler2DEntropy {γ : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 2 (euler2DEntropy γ) euler2DAdmissibleSet := by
  rw [funext (euler2DEntropy_eq γ)]
  exact ((contDiffOn_coord 0).neg.mul (contDiffOn_euler2DThermoEntropy hγ)).div_const (γ - 1)
private lemma contDiffOn_fin4_vec {f₀ f₁ f₂ f₃ : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (h0 : ContDiffOn ℝ 2 f₀ s) (h1 : ContDiffOn ℝ 2 f₁ s)
    (h2 : ContDiffOn ℝ 2 f₂ s) (h3 : ContDiffOn ℝ 2 f₃ s) :
    ContDiffOn ℝ 2 (fun u ↦ ![f₀ u, f₁ u, f₂ u, f₃ u]) s := by
  rw [contDiffOn_pi]; intro i; fin_cases i <;> assumption
private lemma contDiffOn_euler2DFluxX (γ : ℝ) :
    ContDiffOn ℝ 2 (euler2DFluxX γ) euler2DAdmissibleSet := by
  have hvx := (contDiffOn_coord 1).div (s := euler2DAdmissibleSet) (n := 2) (contDiffOn_coord 0)
    fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne'
  exact (contDiffOn_fin4_vec (contDiffOn_coord 1)
    ((hvx.mul (contDiffOn_coord 1)).add (contDiffOn_euler2DPressure γ))
    (hvx.mul (contDiffOn_coord 2))
    (((contDiffOn_coord 3).add (contDiffOn_euler2DPressure γ)).mul hvx)).congr
      fun u _ ↦ euler2DFluxX_eq γ u
private lemma contDiffOn_euler2DFluxY (γ : ℝ) :
    ContDiffOn ℝ 2 (euler2DFluxY γ) euler2DAdmissibleSet := by
  have hvy := (contDiffOn_coord 2).div (s := euler2DAdmissibleSet) (n := 2) (contDiffOn_coord 0)
    fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne'
  exact (contDiffOn_fin4_vec (contDiffOn_coord 2) (hvy.mul (contDiffOn_coord 1))
    ((hvy.mul (contDiffOn_coord 2)).add (contDiffOn_euler2DPressure γ))
    (((contDiffOn_coord 3).add (contDiffOn_euler2DPressure γ)).mul hvy)).congr
      fun u _ ↦ euler2DFluxY_eq γ u
private lemma contDiffOn_euler2DEntropyFluxX {γ : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 2 (euler2DEntropyFluxX γ) euler2DAdmissibleSet := by
  rw [funext (euler2DEntropyFluxX_eq γ)]
  exact (contDiffOn_euler2DEntropy hγ).mul ((contDiffOn_coord 1).div (contDiffOn_coord 0)
    fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne')
private lemma contDiffOn_euler2DEntropyFluxY {γ : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 2 (euler2DEntropyFluxY γ) euler2DAdmissibleSet := by
  rw [funext (euler2DEntropyFluxY_eq γ)]
  exact (contDiffOn_euler2DEntropy hγ).mul ((contDiffOn_coord 2).div (contDiffOn_coord 0)
    fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne')

private lemma hasFDerivAt_scalarGrad_apply {s : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hg : ContDiffAt ℝ 2 g u) (i : Fin s) :
    HasFDerivAt (fun v ↦ scalarGrad g v i)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (fderiv ℝ (fderiv ℝ g) u)) u := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) u :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : ((Fin s → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin s ↦ ℝ) i (1 : ℝ))
  exact (ev.hasFDerivAt.comp u hdf.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ scalarGrad_apply g v i)

private lemma scalarHessian_eq_sndFDeriv {s : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hg : ContDiffAt ℝ 2 g u) (i j : Fin s) :
    scalarHessian g u i j = fderiv ℝ (fderiv ℝ g) u (Pi.single j 1) (Pi.single i 1) := by
  rw [scalarHessian_apply, (hasFDerivAt_scalarGrad_apply hg i).fderiv]; rfl

private lemma scalarHessian_symm {s : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hg : ContDiffAt ℝ 2 g u) (i j : Fin s) :
    scalarHessian g u i j = scalarHessian g u j i := by
  rw [scalarHessian_eq_sndFDeriv hg i j, scalarHessian_eq_sndFDeriv hg j i]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single i 1)

/-- General Tadmor implication (`template.tex:498-507`): on an open domain $\mathcal{D}$, if a
$C^2$ entropy $\mathcal{S}$ with $\nabla \mathcal{S} = \bm{\mathcal{W}}$ and a $C^2$ flux $F$ admit
a $C^2$ entropy flux $\mathcal{G}$ obeying $\nabla \mathcal{G} = (DF)^\top \bm{\mathcal{W}}$, then
$(\nabla^2 \mathcal{S})(DF)$ is symmetric on $\mathcal{D}$. -/
theorem isEntropySymmetrized_of_isEntropyFlux_of_grad {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    {S G : (Fin s → ℝ) → ℝ} {W F : (Fin s → ℝ) → (Fin s → ℝ)}
    (h𝒟 : IsOpen 𝒟) (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟)
    (hG : ContDiffOn ℝ 2 G 𝒟) (hW : ∀ u ∈ 𝒟, scalarGrad S u = W u)
    (hEF : IsEntropyFlux 𝒟 W F G) : IsEntropySymmetrized 𝒟 S F := by
  rw [isEntropySymmetrized_iff]; intro u hu
  have hnhds : 𝒟 ∈ 𝓝 u := h𝒟.mem_nhds hu
  have hSu : ContDiffAt ℝ 2 S u := hS.contDiffAt hnhds
  have hGu : ContDiffAt ℝ 2 G u := hG.contDiffAt hnhds
  have hFu : ∀ k : Fin s, ContDiffAt ℝ 2 (fun v ↦ F v k) u := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) k).contDiff.contDiffAt
      (x := F u)).comp u (hF.contDiffAt hnhds)
  have hprod_deriv : ∀ i j : Fin s, scalarHessian G u i j =
      ∑ k : Fin s, (scalarHessian (fun v ↦ F v k) u i j * scalarGrad S u k +
        vecJacobian F u k i * scalarHessian S u k j) := by
    intro i j
    have hev : (fun v ↦ scalarGrad G v i) =ᶠ[𝓝 u]
        (∑ k : Fin s, fun v ↦ vecJacobian F v k i * scalarGrad S v k) := by
      filter_upwards [hnhds] with v hv
      rw [Finset.sum_apply, congr_fun ((isEntropyFlux_iff 𝒟 W F G).mp hEF v hv) i, ← hW v hv,
        Matrix.mulVec, dotProduct]; rfl
    let dTerm (k : Fin s) :=
      vecJacobian F u k i •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ S) u)) +
        scalarGrad S u k •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp
            (fderiv ℝ (fderiv ℝ (fun v ↦ F v k)) u))
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin s)),
        HasFDerivAt (fun v ↦ vecJacobian F v k i * scalarGrad S v k) (dTerm k) u := by
      intro k _
      have hFk_fd : HasFDerivAt (fun v ↦ vecJacobian F v k i)
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp
            (fderiv ℝ (fderiv ℝ (fun v ↦ F v k)) u)) u :=
        (hasFDerivAt_scalarGrad_apply (hFu k) i).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v ↦
            (vecJacobian_apply F v k i).trans (scalarGrad_apply (fun w ↦ F w k) v i).symm)
      exact (hFk_fd.mul (hasFDerivAt_scalarGrad_apply hSu k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hG_fd := (HasFDerivAt.sum hterm).congr_of_eventuallyEq hev
    rw [scalarHessian_apply, hG_fd.fderiv,
      show (∑ k : Fin s, dTerm k) (Pi.single j 1) = ∑ k : Fin s, dTerm k (Pi.single j 1) by simp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : dTerm k (Pi.single j 1) =
        vecJacobian F u k i * fderiv ℝ (fderiv ℝ S) u (Pi.single j 1) (Pi.single k 1) +
          scalarGrad S u k *
            fderiv ℝ (fderiv ℝ (fun v ↦ F v k)) u (Pi.single j 1) (Pi.single i 1) := by
      simp [dTerm]
    rw [hd, ← scalarHessian_eq_sndFDeriv hSu k j, ← scalarHessian_eq_sndFDeriv (hFu k) i j]; ring
  ext i j; rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 := hprod_deriv i j; have h2 := hprod_deriv j i
  rw [scalarHessian_symm hGu i j] at h1
  have hFsym : ∑ k : Fin s, scalarHessian (fun v ↦ F v k) u i j * scalarGrad S u k =
      ∑ k : Fin s, scalarHessian (fun v ↦ F v k) u j i * scalarGrad S u k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [scalarHessian_symm (hFu k) i j]
  have hkey : ∑ k : Fin s, vecJacobian F u k i * scalarHessian S u k j =
      ∑ k : Fin s, vecJacobian F u k j * scalarHessian S u k i := by
    rw [Finset.sum_add_distrib] at h1 h2; linarith
  calc ∑ k : Fin s, scalarHessian S u j k * vecJacobian F u k i
      = ∑ k : Fin s, vecJacobian F u k i * scalarHessian S u k j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [scalarHessian_symm hSu j k, mul_comm]
    _ = ∑ k : Fin s, vecJacobian F u k j * scalarHessian S u k i := hkey
    _ = ∑ k : Fin s, scalarHessian S u i k * vecJacobian F u k j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [scalarHessian_symm hSu i k, mul_comm]

/-- Differentiability of `euler2DEntropy γ` on `euler2DAdmissibleSet` for $\gamma > 1$. -/
theorem differentiableAt_euler2DEntropy {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) : DifferentiableAt ℝ (euler2DEntropy γ) u :=
  ((hasFDerivAt_tadmorEntropy (d := 2) hγ zero_lt_one zero_lt_one hu).comp u
    (finToCons (d := 2)).toContinuousLinearEquiv.hasFDerivAt).differentiableAt

/-- Gradient identity $\nabla \mathcal{S} = \bm{\mathcal{W}}$ on `euler2DAdmissibleSet`. -/
theorem scalarGrad_euler2DEntropy {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) : scalarGrad (euler2DEntropy γ) u = euler2DEntropyVar γ u := by
  have hfd := (hasFDerivAt_tadmorEntropy (d := 2) hγ zero_lt_one zero_lt_one hu).comp u
    (finToCons (d := 2)).toContinuousLinearEquiv.hasFDerivAt
  ext i
  rw [scalarGrad_apply, show euler2DEntropy γ = (tadmorEntropy γ 1 1) ∘ finToCons from rfl,
    hfd.fderiv, ContinuousLinearMap.comp_apply, consInnerCLM_apply]
  change consInner (tadmorEntropyVar γ 1 1 (finToCons u)) (finToCons (Pi.single i 1)) = _
  rw [← consToFin_dotProduct, consToFin_finToCons, ← euler2DEntropyVar_def, dotProduct_single,
    mul_one]

private lemma isEntropyFlux_euler2D_dir {γ : ℝ} (hγ : 1 < γ) (j : Fin 2) :
    IsEntropyFlux euler2DAdmissibleSet (euler2DEntropyVar γ)
      (fun u ↦ consToFin (eulerFlux γ j (finToCons u)))
      (fun u ↦ tadmorEntropyFlux γ 1 1 j (finToCons u)) := by
  rw [isEntropyFlux_iff]; intro u hu
  rcases hasFDerivAt_tadmorEntropyFlux (d := 2) hγ zero_lt_one zero_lt_one j hu with ⟨DF, hDF, hG⟩
  let eIn := (finToCons (d := 2)).toContinuousLinearEquiv
  let eOut := (consToFin (d := 2)).toContinuousLinearEquiv
  have hF_fd : HasFDerivAt (fun v ↦ consToFin (eulerFlux γ j (finToCons v)))
      ((eOut.toContinuousLinearMap.comp DF).comp eIn.toContinuousLinearMap) u :=
    (eOut.hasFDerivAt.comp (finToCons u) hDF).comp u eIn.hasFDerivAt
  have hG_fd : HasFDerivAt (fun v ↦ tadmorEntropyFlux γ 1 1 j (finToCons v))
      (((consInnerCLM (tadmorEntropyVar γ 1 1 (finToCons u))).comp DF).comp
        eIn.toContinuousLinearMap) u := hG.comp u eIn.hasFDerivAt
  ext i; rw [scalarGrad_apply, hG_fd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, consInnerCLM_apply]
  change consInner (tadmorEntropyVar γ 1 1 (finToCons u)) (DF (finToCons (Pi.single i 1))) = _
  rw [← consToFin_dotProduct, ← euler2DEntropyVar_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let proj_k : (Fin (2 + 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 + 2) ↦ ℝ) k
  have hcomp_fd : HasFDerivAt (fun v ↦ consToFin (eulerFlux γ j (finToCons v)) k)
      (proj_k.comp ((eOut.toContinuousLinearMap.comp DF).comp eIn.toContinuousLinearMap)) u :=
    ((proj_k.hasFDerivAt (x := consToFin (eulerFlux γ j (finToCons u)))).comp u
      hF_fd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [Matrix.transpose_apply, vecJacobian_apply, hcomp_fd.fderiv]
  simp only [proj_k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change euler2DEntropyVar γ u k * consToFin (DF (finToCons (Pi.single i 1))) k =
    consToFin (DF (finToCons (Pi.single i 1))) k * euler2DEntropyVar γ u k
  ring

/-- Entropy-flux compatibility for `euler2DFluxX γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropyFlux_euler2DFluxX {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyFlux euler2DAdmissibleSet (euler2DEntropyVar γ) (euler2DFluxX γ)
      (euler2DEntropyFluxX γ) := isEntropyFlux_euler2D_dir hγ 0

/-- Entropy-flux compatibility for `euler2DFluxY γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropyFlux_euler2DFluxY {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyFlux euler2DAdmissibleSet (euler2DEntropyVar γ) (euler2DFluxY γ)
      (euler2DEntropyFluxY γ) := isEntropyFlux_euler2D_dir hγ 1

/-- Hessian-Jacobian symmetrization of `euler2DFluxX γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropySymmetrized_euler2DFluxX {γ : ℝ} (hγ : 1 < γ) :
    IsEntropySymmetrized euler2DAdmissibleSet (euler2DEntropy γ) (euler2DFluxX γ) :=
  isEntropySymmetrized_of_isEntropyFlux_of_grad isOpen_euler2DAdmissibleSet
    (contDiffOn_euler2DEntropy hγ) (contDiffOn_euler2DFluxX γ)
    (contDiffOn_euler2DEntropyFluxX hγ) (fun _ hu ↦ scalarGrad_euler2DEntropy hγ hu)
    (isEntropyFlux_euler2DFluxX hγ)

/-- Hessian-Jacobian symmetrization of `euler2DFluxY γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropySymmetrized_euler2DFluxY {γ : ℝ} (hγ : 1 < γ) :
    IsEntropySymmetrized euler2DAdmissibleSet (euler2DEntropy γ) (euler2DFluxY γ) :=
  isEntropySymmetrized_of_isEntropyFlux_of_grad isOpen_euler2DAdmissibleSet
    (contDiffOn_euler2DEntropy hγ) (contDiffOn_euler2DFluxY γ)
    (contDiffOn_euler2DEntropyFluxY hγ) (fun _ hu ↦ scalarGrad_euler2DEntropy hγ hu)
    (isEntropyFlux_euler2DFluxY hγ)

/-- Air specialization ($\gamma = 7 / 5$) of $x$-flux symmetrization (`template.tex:754`). -/
theorem isEntropySymmetrized_euler2DFluxX_air :
    IsEntropySymmetrized euler2DAdmissibleSet (euler2DEntropy (7 / 5)) (euler2DFluxX (7 / 5)) :=
  isEntropySymmetrized_euler2DFluxX (by norm_num)

/-- Air specialization ($\gamma = 7 / 5$) of $y$-flux symmetrization (`template.tex:754`). -/
theorem isEntropySymmetrized_euler2DFluxY_air :
    IsEntropySymmetrized euler2DAdmissibleSet (euler2DEntropy (7 / 5)) (euler2DFluxY (7 / 5)) :=
  isEntropySymmetrized_euler2DFluxY (by norm_num)

/-- Physical domain $\mathcal{D}_w = \{w \in \mathbb{R}^4 \mid w_4 < 0\}$ (`template.tex:596`). -/
def euler2DEntropyVarDom : Set (Fin 4 → ℝ) := {w | w 3 < 0}
theorem euler2DEntropyVarDom_def : euler2DEntropyVarDom = {w | w 3 < 0} := by rfl
@[simp, grind =] theorem mem_euler2DEntropyVarDom_iff (w : Fin 4 → ℝ) :
    w ∈ euler2DEntropyVarDom ↔ w 3 < 0 := by rfl
theorem isOpen_euler2DEntropyVarDom : IsOpen euler2DEntropyVarDom :=
  isOpen_lt (coordCLM 3).continuous continuous_const

/-- Convexity of `euler2DEntropyVarDom`. -/
theorem convex_euler2DEntropyVarDom : Convex ℝ euler2DEntropyVarDom := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_euler2DEntropyVarDom_iff] at hw₁ hw₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hw₂
  · rcases hb.eq_or_lt with rfl | hb'
    · simpa [show a = 1 by linarith] using hw₁
    · exact add_neg (mul_neg_of_pos_of_neg ha' hw₁) (mul_neg_of_pos_of_neg hb' hw₂)

/-- Every admissible 2D conservative state maps into `euler2DEntropyVarDom` when $\gamma > 1$. -/
theorem euler2DEntropyVar_mem_dom {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) : euler2DEntropyVar γ u ∈ euler2DEntropyVarDom := by
  rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, hp⟩
  rw [mem_euler2DEntropyVarDom_iff, euler2DEntropyVar_eq hρ.ne', vec4_three]
  exact neg_neg_of_pos (div_pos hρ hp)

private def sOfEntropyVar (γ : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  γ - (γ - 1) * (w 0 - ((w 1) ^ 2 + (w 2) ^ 2) / (2 * w 3))
private def rhoOfEntropyVar (γ : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  Real.exp (-(sOfEntropyVar γ w + Real.log (-w 3)) / (γ - 1))
private def pOfEntropyVar (γ : ℝ) (w : Fin 4 → ℝ) : ℝ := rhoOfEntropyVar γ w / (-w 3)

/-- Inverse transformation $\bm{\mathcal{U}}(\bm{w})$ from entropy variables to conservative
variables (`template.tex:595-598`). -/
def euler2DConsOfEntropyVar (γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := rhoOfEntropyVar γ w; let p := pOfEntropyVar γ w
  ![ρ, p * w 1, p * w 2, p / (γ - 1) + ((p * w 1) ^ 2 + (p * w 2) ^ 2) / (2 * ρ)]
theorem euler2DConsOfEntropyVar_def (γ : ℝ) (w : Fin 4 → ℝ) :
    euler2DConsOfEntropyVar γ w =
      let s := γ - (γ - 1) * (w 0 - ((w 1) ^ 2 + (w 2) ^ 2) / (2 * w 3))
      let ρ := Real.exp (-(s + Real.log (-w 3)) / (γ - 1)); let p := ρ / (-w 3)
      ![ρ, p * w 1, p * w 2, p / (γ - 1) + ((p * w 1) ^ 2 + (p * w 2) ^ 2) / (2 * ρ)] := by rfl

/-- `euler2DConsOfEntropyVar γ` maps `euler2DEntropyVarDom` into `euler2DAdmissibleSet`. -/
theorem euler2DConsOfEntropyVar_mem_admissible {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) : euler2DConsOfEntropyVar γ w ∈ euler2DAdmissibleSet := by
  have hρ : 0 < rhoOfEntropyVar γ w := Real.exp_pos _
  have hp : 0 < pOfEntropyVar γ w := div_pos hρ (neg_pos.mpr hw)
  rw [mem_euler2DAdmissibleSet_iff_internal]
  simp only [euler2DConsOfEntropyVar, vec4_zero, vec4_one, vec4_two, vec4_three,
    add_sub_cancel_right]
  exact ⟨hρ, div_pos hp (sub_pos.mpr hγ)⟩

/-- Right-inverse identity $\bm{\mathcal{W}}(\bm{\mathcal{U}}(\bm{w})) = \bm{w}$ on
`euler2DEntropyVarDom`. -/
theorem euler2DEntropyVar_consOfEntropyVar {γ : ℝ} (hγ : 1 < γ) {w : Fin 4 → ℝ}
    (hw : w ∈ euler2DEntropyVarDom) :
    euler2DEntropyVar γ (euler2DConsOfEntropyVar γ w) = w := by
  have hw3_neg : w 3 < 0 := hw; have hw3 : 0 < -w 3 := neg_pos.mpr hw3_neg
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  set ρ := rhoOfEntropyVar γ w; set p := pOfEntropyVar γ w
  have hρ : 0 < ρ := Real.exp_pos _; have hp : 0 < p := div_pos hρ hw3
  have hp_eq : euler2DPressure γ (euler2DConsOfEntropyVar γ w) = p := by
    rw [euler2DPressure_eq]
    dsimp only [euler2DConsOfEntropyVar, vec4_zero, vec4_one, vec4_two, vec4_three]
    change (γ - 1) * ((p / (γ - 1) + ((p * w 1) ^ 2 + (p * w 2) ^ 2) / (2 * ρ)) -
      ((p * w 1) ^ 2 + (p * w 2) ^ 2) / (2 * ρ)) = p
    field_simp [hγ1]; ring
  have hs_eq : euler2DThermoEntropy γ (euler2DConsOfEntropyVar γ w) = sOfEntropyVar γ w := by
    rw [euler2DThermoEntropy_def, hp_eq, thermoEntropy_def, div_one, div_one]
    change Real.log (ρ / (-w 3)) - γ * Real.log ρ = sOfEntropyVar γ w
    rw [Real.log_div hρ.ne' hw3.ne', show Real.log ρ = _ from Real.log_exp _]
    field_simp [hγ1]; ring
  rw [euler2DEntropyVar_eq (show euler2DConsOfEntropyVar γ w 0 ≠ 0 from hρ.ne'), hp_eq, hs_eq,
    fin4_ext_iff]
  dsimp only [euler2DConsOfEntropyVar, vec4_zero, vec4_one, vec4_two, vec4_three]
  refine ⟨?_, mul_div_cancel_left₀ (w 1) hp.ne', mul_div_cancel_left₀ (w 2) hp.ne', ?_⟩
  · change (γ - sOfEntropyVar γ w) / (γ - 1) - ((p * w 1) ^ 2 + (p * w 2) ^ 2) / (2 * ρ * p) = w 0
    rw [sOfEntropyVar, show p = ρ / (-w 3) from rfl]; field_simp [hγ1, hρ.ne', hw3_neg.ne]; ring
  · change -(ρ / p) = w 3; rw [show p = ρ / (-w 3) from rfl]; field_simp [hρ.ne', hw3_neg.ne]

/-- Left-inverse identity $\bm{\mathcal{U}}(\bm{\mathcal{W}}(\bm{u})) = \bm{u}$ on
`euler2DAdmissibleSet`. -/
theorem euler2DConsOfEntropyVar_entropyVar {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) :
    euler2DConsOfEntropyVar γ (euler2DEntropyVar γ u) = u := by
  rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, hp⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  set w := euler2DEntropyVar γ u; have hw_eq := euler2DEntropyVar_eq (γ := γ) hρ.ne'
  have hw0 : w 0 = (γ - euler2DThermoEntropy γ u) / (γ - 1) -
      ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0 * euler2DPressure γ u) := by
    rw [show w = _ from hw_eq, vec4_zero]
  have hw1 : w 1 = u 1 / euler2DPressure γ u := by rw [show w = _ from hw_eq, vec4_one]
  have hw2 : w 2 = u 2 / euler2DPressure γ u := by rw [show w = _ from hw_eq, vec4_two]
  have hw3 : w 3 = -(u 0 / euler2DPressure γ u) := by rw [show w = _ from hw_eq, vec4_three]
  have hs : sOfEntropyVar γ w = euler2DThermoEntropy γ u := by
    rw [sOfEntropyVar, hw0, hw1, hw2, hw3]; field_simp [hγ1, hρ.ne', hp.ne']; ring
  have hρ_rec : rhoOfEntropyVar γ w = u 0 := by
    rw [rhoOfEntropyVar, hs, hw3, neg_neg, euler2DThermoEntropy_def, thermoEntropy_def,
      div_one, div_one, Real.log_div hρ.ne' hp.ne']
    have hexp : -((Real.log (euler2DPressure γ u) - γ * Real.log (u 0)) +
        (Real.log (u 0) - Real.log (euler2DPressure γ u))) / (γ - 1) = Real.log (u 0) := by
      field_simp [hγ1]; ring
    rw [hexp, Real.exp_log hρ]
  have hp_rec : pOfEntropyVar γ w = euler2DPressure γ u := by
    rw [pOfEntropyVar, hρ_rec, hw3, neg_neg]; field_simp [hρ.ne', hp.ne']
  rw [fin4_ext_iff]
  dsimp only [euler2DConsOfEntropyVar, vec4_zero, vec4_one, vec4_two, vec4_three]
  rw [hρ_rec, hp_rec, hw1, hw2, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  refine ⟨rfl, rfl, rfl, ?_⟩; rw [euler2DPressure_eq]; field_simp [hγ1, hρ.ne']; ring

/-! ### 2. Printed 2D y-Flux Formula and Non-Symmetrizability (§5.2) -/

/-- Literal printed $y$-direction Euler flux from `\label{eq:euler_fluxes}` (`template.tex:751`),
whose fourth component is printed as $(e + p) u$ rather than $(e + p) v$. -/
def euler2DFluxYPrinted (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 2, u 2 * (u 1 / u 0), u 2 * (u 2 / u 0) + euler2DPressure γ u,
    (u 3 + euler2DPressure γ u) * (u 1 / u 0)]
theorem euler2DFluxYPrinted_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxYPrinted γ u = ![u 2, u 2 * (u 1 / u 0), u 2 * (u 2 / u 0) + euler2DPressure γ u,
      (u 3 + euler2DPressure γ u) * (u 1 / u 0)] := by rfl

private lemma contDiffOn_euler2DFluxYPrinted (γ : ℝ) :
    ContDiffOn ℝ 2 (euler2DFluxYPrinted γ) euler2DAdmissibleSet := by
  have hρ_ne : ∀ u ∈ euler2DAdmissibleSet, u 0 ≠ 0 :=
    fun u hu ↦ ((mem_euler2DAdmissibleSet_iff_internal u).mp hu).1.ne'
  have hvx := (contDiffOn_coord 1).div (s := euler2DAdmissibleSet) (n := 2) (contDiffOn_coord 0)
    hρ_ne
  have hvy := (contDiffOn_coord 2).div (s := euler2DAdmissibleSet) (n := 2) (contDiffOn_coord 0)
    hρ_ne
  exact contDiffOn_fin4_vec (contDiffOn_coord 2) ((contDiffOn_coord 2).mul hvx)
    (((contDiffOn_coord 2).mul hvy).add (contDiffOn_euler2DPressure γ))
    (((contDiffOn_coord 3).add (contDiffOn_euler2DPressure γ)).mul hvx)

/-- Concrete admissible 2D air state $[1, 0, 1, 3]^\top$ ($p = 1$ at $\gamma = 7 / 5$). -/
def euler2DCounterexampleState : Fin 4 → ℝ := ![1, 0, 1, 3]

/-- Admissibility of `euler2DCounterexampleState`. -/
theorem euler2DCounterexampleState_mem : euler2DCounterexampleState ∈ euler2DAdmissibleSet := by
  rw [mem_euler2DAdmissibleSet_iff_internal]; norm_num [euler2DCounterexampleState]

private def single4 (j : Fin 4) : Fin 4 → ℝ := Pi.single (M := fun _ : Fin 4 ↦ ℝ) j (1 : ℝ)
private lemma single4_apply (j i : Fin 4) : single4 j i = if i = j then 1 else 0 :=
  Pi.single_apply j (1 : ℝ) i

private lemma fderiv_apply_single_eq_deriv {f : (Fin 4 → ℝ) → ℝ} {u : Fin 4 → ℝ} (j : Fin 4)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ f (u + t • single4 j)) d 0)
    (hf : DifferentiableAt ℝ f u) : fderiv ℝ f u (single4 j) = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • single4 j) (single4 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (single4 j)).const_add u
  have hfd : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • single4 j) := by simpa using hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).unique hd

private lemma hessian_entry_u0 (i j : Fin 4) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦
      euler2DEntropyVar (7 / 5) (euler2DCounterexampleState + t • single4 j) i) d 0) :
    scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState i j = d := by
  have hSu : ContDiffAt ℝ 2 (euler2DEntropy (7 / 5)) euler2DCounterexampleState :=
    (contDiffOn_euler2DEntropy (by norm_num)).contDiffAt
      (isOpen_euler2DAdmissibleSet.mem_nhds euler2DCounterexampleState_mem)
  have hev : (fun v ↦ scalarGrad (euler2DEntropy (7 / 5)) v i) =ᶠ[𝓝 euler2DCounterexampleState]
      fun v ↦ euler2DEntropyVar (7 / 5) v i := by
    filter_upwards [isOpen_euler2DAdmissibleSet.mem_nhds euler2DCounterexampleState_mem] with v hv
    rw [scalarGrad_euler2DEntropy (by norm_num) hv]
  have hline : ContinuousAt (fun t : ℝ ↦ euler2DCounterexampleState + t • single4 j) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have htend : Filter.Tendsto (fun t : ℝ ↦ euler2DCounterexampleState + t • single4 j)
      (𝓝 0) (𝓝 euler2DCounterexampleState) := by simpa using hline.tendsto
  rw [scalarHessian_apply]
  exact fderiv_apply_single_eq_deriv j (hd.congr_of_eventuallyEq (htend.eventually hev))
    (hasFDerivAt_scalarGrad_apply hSu i).differentiableAt

private lemma hessian_entries_u0 :
    scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState 1 2 = 0 ∧
    scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState 1 3 = 0 ∧
    scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState 3 3 = 2 / 5 := by
  refine ⟨hessian_entry_u0 1 2 ?_, hessian_entry_u0 1 3 ?_, hessian_entry_u0 3 3 ?_⟩
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hρ : (euler2DCounterexampleState + t • single4 2) 0 ≠ 0 := by
      simp [euler2DCounterexampleState, single4_apply]
    dsimp only; rw [euler2DEntropyVar_eq hρ, vec4_one]
    simp [euler2DCounterexampleState, single4_apply]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hρ : (euler2DCounterexampleState + t • single4 3) 0 ≠ 0 := by
      simp [euler2DCounterexampleState, single4_apply]
    dsimp only; rw [euler2DEntropyVar_eq hρ, vec4_one]
    simp [euler2DCounterexampleState, single4_apply]
  · have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (2 / 5 : ℝ) * t) (2 / 5) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 5 : ℝ)).const_add 1
    refine (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hlin (by norm_num)).neg).congr_deriv
      (by norm_num) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have hρ : (euler2DCounterexampleState + t • single4 3) 0 ≠ 0 := by
      simp [euler2DCounterexampleState, single4_apply]
    dsimp only; rw [euler2DEntropyVar_eq hρ, vec4_three, euler2DPressure_eq]
    simp only [euler2DCounterexampleState, single4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vec4_zero, vec4_one, vec4_two, vec4_three]
    norm_num; field_simp; ring

private lemma printed_jacobian_entries_u0 :
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 0 1 = 0 ∧
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 2 1 = 0 ∧
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 3 1 = 4 ∧
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 0 3 = 0 ∧
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 1 3 = 0 ∧
    vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState 3 3 = 0 := by
  have hJ : ∀ (k j : Fin 4) {d : ℝ},
      HasDerivAt (fun t : ℝ ↦
        euler2DFluxYPrinted (7 / 5) (euler2DCounterexampleState + t • single4 j) k) d 0 →
      vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState k j = d := by
    intro k j d hd; rw [vecJacobian_apply]
    have hcd := ((coordCLM k).contDiff.contDiffAt (x := euler2DFluxYPrinted (7 / 5)
      euler2DCounterexampleState)).comp euler2DCounterexampleState
        ((contDiffOn_euler2DFluxYPrinted (7 / 5)).contDiffAt
          (isOpen_euler2DAdmissibleSet.mem_nhds euler2DCounterexampleState_mem))
    exact fderiv_apply_single_eq_deriv j hd (hcd.differentiableAt (by norm_num))
  refine ⟨hJ 0 1 ?_, hJ 2 1 ?_, hJ 3 1 ?_, hJ 0 3 ?_, hJ 1 3 ?_, hJ 3 3 ?_⟩
  · exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [euler2DFluxYPrinted, euler2DCounterexampleState, single4_apply])
  · refine ((hasDerivAt_const 0 2).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 5))).congr_deriv (by norm_num)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [euler2DFluxYPrinted, euler2DPressure_eq, euler2DCounterexampleState,
      vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      single4_apply]; norm_num; ring
  · refine (((hasDerivAt_id (0 : ℝ)).const_mul 4).sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (1 / 5))).congr_deriv (by norm_num)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [euler2DFluxYPrinted, euler2DPressure_eq, euler2DCounterexampleState,
      vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      single4_apply]; norm_num; ring
  · exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [euler2DFluxYPrinted, euler2DCounterexampleState, single4_apply])
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [euler2DFluxYPrinted, euler2DCounterexampleState, single4_apply])
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [euler2DFluxYPrinted, euler2DCounterexampleState, single4_apply])

/-- Non-symmetrizability of the printed $y$-flux `euler2DFluxYPrinted` in `\label{eq:euler_fluxes}`
(`template.tex:751`) at $\gamma = 7 / 5$. -/
theorem not_isEntropySymmetrized_euler2DFluxYPrinted :
    ¬ IsEntropySymmetrized euler2DAdmissibleSet (euler2DEntropy (7 / 5))
        (euler2DFluxYPrinted (7 / 5)) := by
  intro hsym
  have hmat := (isEntropySymmetrized_iff _ _ _).mp hsym euler2DCounterexampleState
    euler2DCounterexampleState_mem
  have hentry :
      (scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState *
          vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState) 3 1 =
        (scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState *
          vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState) 1 3 := by
    simpa [Matrix.transpose_apply] using congr_arg (fun M ↦ M 1 3) hmat
  have hSu : ContDiffAt ℝ 2 (euler2DEntropy (7 / 5)) euler2DCounterexampleState :=
    (contDiffOn_euler2DEntropy (by norm_num)).contDiffAt
      (isOpen_euler2DAdmissibleSet.mem_nhds euler2DCounterexampleState_mem)
  rcases hessian_entries_u0 with ⟨hH12, hH13, hH33⟩
  have hH31 : scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState 3 1 = 0 := by
    rw [scalarHessian_symm hSu 3 1, hH13]
  rcases printed_jacobian_entries_u0 with ⟨hJ01, hJ21, hJ31, hJ03, hJ13, hJ33⟩
  have hlhs : (scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState *
      vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState) 3 1 = 8 / 5 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, hJ01, hJ21, hJ31, hH31, hH33]; norm_num
  have hrhs : (scalarHessian (euler2DEntropy (7 / 5)) euler2DCounterexampleState *
      vecJacobian (euler2DFluxYPrinted (7 / 5)) euler2DCounterexampleState) 1 3 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, hJ03, hJ13, hJ33, hH12, hH13]; norm_num
  linarith

/-- Non-existence of any $C^2$ entropy flux for `euler2DFluxYPrinted (7 / 5)`. -/
theorem not_exists_isEntropyFlux_euler2DFluxYPrinted :
    ¬ ∃ Gy : (Fin 4 → ℝ) → ℝ, ContDiffOn ℝ 2 Gy euler2DAdmissibleSet ∧
        IsEntropyFlux euler2DAdmissibleSet (euler2DEntropyVar (7 / 5))
          (euler2DFluxYPrinted (7 / 5)) Gy := by
  rintro ⟨Gy, hGy, hEF⟩
  exact not_isEntropySymmetrized_euler2DFluxYPrinted
    (isEntropySymmetrized_of_isEntropyFlux_of_grad isOpen_euler2DAdmissibleSet
      (contDiffOn_euler2DEntropy (by norm_num)) (contDiffOn_euler2DFluxYPrinted (7 / 5)) hGy
      (fun _ hu ↦ scalarGrad_euler2DEntropy (by norm_num) hu) hEF)

/-- `euler2DEntropyFluxY (7 / 5)` does not satisfy `IsEntropyFlux` with `euler2DFluxYPrinted`. -/
theorem not_isEntropyFlux_euler2DFluxYPrinted :
    ¬ IsEntropyFlux euler2DAdmissibleSet (euler2DEntropyVar (7 / 5))
        (euler2DFluxYPrinted (7 / 5)) (euler2DEntropyFluxY (7 / 5)) :=
  fun hEF ↦ not_exists_isEntropyFlux_euler2DFluxYPrinted
    ⟨euler2DEntropyFluxY (7 / 5), contDiffOn_euler2DEntropyFluxY (by norm_num), hEF⟩

end Papers.arxiv_2103_03826
