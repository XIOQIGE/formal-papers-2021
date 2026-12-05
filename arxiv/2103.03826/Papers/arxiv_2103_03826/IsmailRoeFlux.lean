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

public import Papers.arxiv_2103_03826.EulerModels
public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import PaperLib.Analysis.CompressibleEuler.EntropyPair

/-!
# Ismail–Roe Two-Point Entropy-Conservative and Entropy-Stable 2D Euler Fluxes

Formalization of the Ismail–Roe parameter vector and two-point entropy-conservative and
entropy-stable numerical flux functions for the 2D compressible Euler equations from Section 5.2
of `arXiv:2103.03826v1`:
- Parameter vector $\bm{z}(\bm{\mathcal{U}})$ and algebraic entropy-variable identities.
- Two-point $x$- and $y$-direction Ismail–Roe fluxes `ismailRoe2DFluxX` and `ismailRoe2DFluxY`.
- Symmetry, consistency with `euler2DFluxX` / `euler2DFluxY`, and Tadmor entropy conservation on
  `euler2DAdmissibleSet` for all $\gamma > 1$.
- Matrix-dissipation entropy-stable extensions (`IsEntropyStableFlux`) via scalar dissipation
  `τ • 1` (`0 ≤ τ`).

## Main declarations

- `Papers.«arxiv-2103.03826».ismailRoeParam`, `ismailRoe2DFluxX`, `ismailRoe2DFluxY`.
- `Papers.«arxiv-2103.03826».isSymmetricFlux_ismailRoe2DFluxX`,
  `isSymmetricFlux_ismailRoe2DFluxY`, `isConsistentFlux_ismailRoe2DFluxX`,
  `isConsistentFlux_ismailRoe2DFluxY`.
- `Papers.«arxiv-2103.03826».isEntropyConservativeFlux_ismailRoe2DFluxX`,
  `isEntropyConservativeFlux_ismailRoe2DFluxY`,
  `isEntropyStableFlux_ismailRoe2DFluxX_smul_one`,
  `isEntropyStableFlux_ismailRoe2DFluxY_smul_one`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`): Section 5.2
  (`template.tex:756-760`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03826

open CompressibleEuler NumericalAnalysis.SummationByParts
open scoped Matrix

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma finToCons_two_m0 (u : Fin 4 → ℝ) : (finToCons (d := 2) u).2.1 0 = u 1 := rfl
private lemma finToCons_two_m1 (u : Fin 4 → ℝ) : (finToCons (d := 2) u).2.1 1 = u 2 := rfl

private lemma fin4_ext_iff {u v : Fin 4 → ℝ} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

/-- Ismail–Roe parameter vector $\bm{z}(\bm{\mathcal{U}})$ (`template.tex:756-760`). -/
def ismailRoeParam (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let z₁ := Real.sqrt (u 0 / euler2DPressure γ u)
  ![z₁, z₁ * (u 1 / u 0), z₁ * (u 2 / u 0), Real.sqrt (u 0 * euler2DPressure γ u)]

theorem ismailRoeParam_def (γ : ℝ) (u : Fin 4 → ℝ) :
    ismailRoeParam γ u =
      ![Real.sqrt (u 0 / euler2DPressure γ u),
        Real.sqrt (u 0 / euler2DPressure γ u) * (u 1 / u 0),
        Real.sqrt (u 0 / euler2DPressure γ u) * (u 2 / u 0),
        Real.sqrt (u 0 * euler2DPressure γ u)] := by rfl

private lemma ismailRoeParam_identities {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) :
    let z := ismailRoeParam γ u; let p := euler2DPressure γ u
    0 < z 0 ∧ 0 < z 3 ∧ z 0 * z 3 = u 0 ∧ z 3 / z 0 = p ∧ z 1 * z 3 = u 1 ∧ z 2 * z 3 = u 2 ∧
      euler2DEntropyVar γ u 0 =
        γ / (γ - 1) + ((γ + 1) / (γ - 1)) * Real.log (z 0) + Real.log (z 3) -
          ((z 1) ^ 2 + (z 2) ^ 2) / 2 ∧
      euler2DEntropyVar γ u 1 = z 0 * z 1 ∧
      euler2DEntropyVar γ u 2 = z 0 * z 2 ∧
      euler2DEntropyVar γ u 3 = -(z 0) ^ 2 := by
  rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, hp⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  set p := euler2DPressure γ u; set z := ismailRoeParam γ u
  have hz0 : 0 < z 0 := Real.sqrt_pos.mpr (div_pos hρ hp)
  have hz3 : 0 < z 3 := Real.sqrt_pos.mpr (mul_pos hρ hp)
  have hz0_sq : (z 0) ^ 2 = u 0 / p := Real.sq_sqrt (div_pos hρ hp).le
  have hz03 : z 0 * z 3 = u 0 := by
    change Real.sqrt (u 0 / p) * Real.sqrt (u 0 * p) = u 0
    rw [← Real.sqrt_mul (div_pos hρ hp).le, show u 0 / p * (u 0 * p) = (u 0) ^ 2 by
      field_simp [hp.ne'], Real.sqrt_sq hρ.le]
  have hz30 : z 3 / z 0 = p := by
    have hmul : z 0 * p = z 3 := by nlinarith [hz0_sq, hz03, mul_div_cancel₀ (u 0) hp.ne']
    exact (div_eq_iff hz0.ne').mpr (by linarith)
  have hz1_def : z 1 = z 0 * (u 1 / u 0) := rfl
  have hz2_def : z 2 = z 0 * (u 2 / u 0) := rfl
  have hz13 : z 1 * z 3 = u 1 := by rw [hz1_def, mul_right_comm, hz03, mul_div_cancel₀ _ hρ.ne']
  have hz23 : z 2 * z 3 = u 2 := by rw [hz2_def, mul_right_comm, hz03, mul_div_cancel₀ _ hρ.ne']
  have hw := euler2DEntropyVar_eq (γ := γ) hρ.ne'
  refine ⟨hz0, hz3, hz03, hz30, hz13, hz23, ?_, ?_, ?_, ?_⟩
  · rw [hw, vec4_zero, euler2DThermoEntropy_def, thermoEntropy_def, div_one, div_one]
    change (γ - (Real.log p - γ * Real.log (u 0))) / (γ - 1) -
        ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0 * p) = _
    have hkin : ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0 * p) = ((z 1) ^ 2 + (z 2) ^ 2) / 2 := by
      rw [hz1_def, hz2_def, ← hz30, ← hz03]; field_simp [hz0.ne', hz3.ne']
    rw [hkin, ← hz03, ← hz30, Real.log_mul hz0.ne' hz3.ne', Real.log_div hz3.ne' hz0.ne']
    field_simp [hγ1]; ring
  · rw [hw, vec4_one]; change u 1 / p = z 0 * z 1
    rw [hz1_def, show z 0 * (z 0 * (u 1 / u 0)) = (z 0) ^ 2 * (u 1 / u 0) by ring, hz0_sq]
    field_simp [hρ.ne', hp.ne']
  · rw [hw, vec4_two]; change u 2 / p = z 0 * z 2
    rw [hz2_def, show z 0 * (z 0 * (u 2 / u 0)) = (z 0) ^ 2 * (u 2 / u 0) by ring, hz0_sq]
    field_simp [hρ.ne', hp.ne']
  · rw [hw, vec4_three]; change -(u 0 / p) = -(z 0) ^ 2; rw [hz0_sq]

/-- Ismail–Roe two-point entropy-conservative $x$-flux (`template.tex:756-760`). -/
def ismailRoe2DFluxX (γ : ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
  let zbar : Fin 4 → ℝ := fun i ↦ (zL i + zR i) / 2
  let z1ln := Real.logarithmicMean (zL 0) (zR 0); let z4ln := Real.logarithmicMean (zL 3) (zR 3)
  let ρhat := zbar 0 * z4ln; let uhat := zbar 1 / zbar 0; let vhat := zbar 2 / zbar 0
  let p1hat := zbar 3 / zbar 0
  let p2hat := ((γ + 1) / (2 * γ)) * (z4ln / z1ln) + ((γ - 1) / (2 * γ)) * (zbar 3 / zbar 0)
  let hhat := (γ / (γ - 1)) * (p2hat / ρhat) + (uhat ^ 2 + vhat ^ 2) / 2
  ![ρhat * uhat, ρhat * uhat ^ 2 + p1hat, ρhat * uhat * vhat, ρhat * uhat * hhat]

theorem ismailRoe2DFluxX_def (γ : ℝ) (uL uR : Fin 4 → ℝ) :
    ismailRoe2DFluxX γ uL uR =
      let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
      let zbar : Fin 4 → ℝ := fun i ↦ (zL i + zR i) / 2
      let z1ln := Real.logarithmicMean (zL 0) (zR 0); let z4ln := Real.logarithmicMean (zL 3) (zR 3)
      let ρhat := zbar 0 * z4ln; let uhat := zbar 1 / zbar 0; let vhat := zbar 2 / zbar 0
      let p1hat := zbar 3 / zbar 0
      let p2hat := ((γ + 1) / (2 * γ)) * (z4ln / z1ln) + ((γ - 1) / (2 * γ)) * (zbar 3 / zbar 0)
      let hhat := (γ / (γ - 1)) * (p2hat / ρhat) + (uhat ^ 2 + vhat ^ 2) / 2
      ![ρhat * uhat, ρhat * uhat ^ 2 + p1hat, ρhat * uhat * vhat, ρhat * uhat * hhat] := by rfl

/-- Ismail–Roe two-point entropy-conservative $y$-flux (`template.tex:756-760`). -/
def ismailRoe2DFluxY (γ : ℝ) (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
  let zbar : Fin 4 → ℝ := fun i ↦ (zL i + zR i) / 2
  let z1ln := Real.logarithmicMean (zL 0) (zR 0); let z4ln := Real.logarithmicMean (zL 3) (zR 3)
  let ρhat := zbar 0 * z4ln; let uhat := zbar 1 / zbar 0; let vhat := zbar 2 / zbar 0
  let p1hat := zbar 3 / zbar 0
  let p2hat := ((γ + 1) / (2 * γ)) * (z4ln / z1ln) + ((γ - 1) / (2 * γ)) * (zbar 3 / zbar 0)
  let hhat := (γ / (γ - 1)) * (p2hat / ρhat) + (uhat ^ 2 + vhat ^ 2) / 2
  ![ρhat * vhat, ρhat * vhat * uhat, ρhat * vhat ^ 2 + p1hat, ρhat * vhat * hhat]

theorem ismailRoe2DFluxY_def (γ : ℝ) (uL uR : Fin 4 → ℝ) :
    ismailRoe2DFluxY γ uL uR =
      let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
      let zbar : Fin 4 → ℝ := fun i ↦ (zL i + zR i) / 2
      let z1ln := Real.logarithmicMean (zL 0) (zR 0); let z4ln := Real.logarithmicMean (zL 3) (zR 3)
      let ρhat := zbar 0 * z4ln; let uhat := zbar 1 / zbar 0; let vhat := zbar 2 / zbar 0
      let p1hat := zbar 3 / zbar 0
      let p2hat := ((γ + 1) / (2 * γ)) * (z4ln / z1ln) + ((γ - 1) / (2 * γ)) * (zbar 3 / zbar 0)
      let hhat := (γ / (γ - 1)) * (p2hat / ρhat) + (uhat ^ 2 + vhat ^ 2) / 2
      ![ρhat * vhat, ρhat * vhat * uhat, ρhat * vhat ^ 2 + p1hat, ρhat * vhat * hhat] := by rfl

private def swap12 (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0, v 2, v 1, v 3]
private lemma swap12_swap12 (v : Fin 4 → ℝ) : swap12 (swap12 v) = v := by
  rw [fin4_ext_iff]; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma swap12_dotProduct (a b : Fin 4 → ℝ) : swap12 a ⬝ᵥ swap12 b = a ⬝ᵥ b := by
  simp only [dotProduct, Fin.sum_univ_four, swap12, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
private lemma swap12_sub (a b : Fin 4 → ℝ) : swap12 (a - b) = swap12 a - swap12 b := by
  rw [fin4_ext_iff]; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma euler2DPressure_swap12 (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DPressure γ (swap12 u) = euler2DPressure γ u := by
  simp only [euler2DPressure_eq, swap12, vec4_zero, vec4_one, vec4_two, vec4_three]; ring
private lemma swap12_mem_admissible {u : Fin 4 → ℝ} (hu : u ∈ euler2DAdmissibleSet) :
    swap12 u ∈ euler2DAdmissibleSet := by
  rw [mem_euler2DAdmissibleSet_iff_internal] at hu ⊢
  dsimp only [swap12, vec4_zero, vec4_one, vec4_two, vec4_three]
  rw [add_comm ((u 2) ^ 2)]; exact hu
private lemma ismailRoeParam_swap12 (γ : ℝ) (u : Fin 4 → ℝ) :
    ismailRoeParam γ (swap12 u) = swap12 (ismailRoeParam γ u) := by
  rw [ismailRoeParam_def, ismailRoeParam_def, euler2DPressure_swap12, fin4_ext_iff]
  dsimp only [swap12, vec4_zero, vec4_one, vec4_two, vec4_three]; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma ismailRoe2DFluxY_eq_swap12 (γ : ℝ) (uL uR : Fin 4 → ℝ) :
    ismailRoe2DFluxY γ uL uR = swap12 (ismailRoe2DFluxX γ (swap12 uL) (swap12 uR)) := by
  rw [ismailRoe2DFluxY_def, ismailRoe2DFluxX_def, ismailRoeParam_swap12, ismailRoeParam_swap12,
    fin4_ext_iff]
  dsimp only [swap12, vec4_zero, vec4_one, vec4_two, vec4_three]
  exact ⟨by ring, by ring, by ring, by ring⟩
private lemma euler2DFluxY_eq_swap12 (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxY γ u = swap12 (euler2DFluxX γ (swap12 u)) := by
  rw [euler2DFluxY_eq, euler2DFluxX_eq, euler2DPressure_swap12, fin4_ext_iff]
  dsimp only [swap12, vec4_zero, vec4_one, vec4_two, vec4_three]; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma euler2DEntropyVar_swap12 {γ : ℝ} {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    euler2DEntropyVar γ (swap12 u) = swap12 (euler2DEntropyVar γ u) := by
  have hs : euler2DThermoEntropy γ (swap12 u) = euler2DThermoEntropy γ u := by
    rw [euler2DThermoEntropy_def, euler2DThermoEntropy_def, euler2DPressure_swap12]; rfl
  rw [euler2DEntropyVar_eq (show (swap12 u) 0 ≠ 0 from hρ), euler2DEntropyVar_eq hρ, hs,
    euler2DPressure_swap12, fin4_ext_iff]
  dsimp only [swap12, vec4_zero, vec4_one, vec4_two, vec4_three]; exact ⟨by ring, rfl, rfl, rfl⟩

/-- Symmetry of `ismailRoe2DFluxX γ` on `euler2DAdmissibleSet`. -/
theorem isSymmetricFlux_ismailRoe2DFluxX (γ : ℝ) :
    IsSymmetricFlux euler2DAdmissibleSet (ismailRoe2DFluxX γ) := by
  intro uL _ uR _; rw [ismailRoe2DFluxX_def, ismailRoe2DFluxX_def]
  simp only [add_comm (ismailRoeParam γ uL _), Real.logarithmicMean_comm (ismailRoeParam γ uL _)]

/-- Symmetry of `ismailRoe2DFluxY γ` on `euler2DAdmissibleSet`. -/
theorem isSymmetricFlux_ismailRoe2DFluxY (γ : ℝ) :
    IsSymmetricFlux euler2DAdmissibleSet (ismailRoe2DFluxY γ) := by
  intro uL huL uR huR
  rw [ismailRoe2DFluxY_eq_swap12, ismailRoe2DFluxY_eq_swap12,
    isSymmetricFlux_ismailRoe2DFluxX γ _ (swap12_mem_admissible huL) _ (swap12_mem_admissible huR)]

/-- Consistency of `ismailRoe2DFluxX γ` with `euler2DFluxX γ` on `euler2DAdmissibleSet`. -/
theorem isConsistentFlux_ismailRoe2DFluxX {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux euler2DAdmissibleSet (euler2DFluxX γ) (ismailRoe2DFluxX γ) := by
  intro u hu; rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, _⟩
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rcases ismailRoeParam_identities hγ hu with ⟨hz0, hz3, hz03, hz30, hz13, hz23, _, _, _, _⟩
  set z := ismailRoeParam γ u
  rw [ismailRoe2DFluxX_def, euler2DFluxX_eq, fin4_ext_iff]
  simp only [show ismailRoeParam γ u = z from rfl, add_self_div_two, Real.logarithmicMean_self
    hz0.le, Real.logarithmicMean_self hz3.le, vec4_zero, vec4_one, vec4_two, vec4_three]
  have hu1 : z 1 / z 0 = u 1 / u 0 := by rw [← hz03, ← hz13]; field_simp [hz0.ne', hz3.ne']
  have hu2 : z 2 / z 0 = u 2 / u 0 := by rw [← hz03, ← hz23]; field_simp [hz0.ne', hz3.ne']
  have hp_e : u 3 = euler2DPressure γ u / (γ - 1) + ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0) := by
    rw [euler2DPressure_eq]; field_simp [hγ1]; ring
  refine ⟨by rw [hz03, hu1]; field_simp [hρ.ne'], by rw [hz03, hu1, hz30]; field_simp [hρ.ne'],
    by rw [hz03, hu1, hu2]; field_simp [hρ.ne'], ?_⟩
  rw [hz03, hu1, hu2, hz30, hp_e]; field_simp [hγ0, hγ1, hρ.ne']; ring

/-- Consistency of `ismailRoe2DFluxY γ` with `euler2DFluxY γ` on `euler2DAdmissibleSet`. -/
theorem isConsistentFlux_ismailRoe2DFluxY {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux euler2DAdmissibleSet (euler2DFluxY γ) (ismailRoe2DFluxY γ) := by
  intro u hu; rw [ismailRoe2DFluxY_eq_swap12, euler2DFluxY_eq_swap12,
    isConsistentFlux_ismailRoe2DFluxX hγ _ (swap12_mem_admissible hu)]

private lemma fluxPotential_euler2DFluxX_eq {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) :
    fluxPotential (euler2DFluxX γ) (euler2DEntropyFluxX γ) (euler2DEntropyVar γ) u = u 1 := by
  rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, hp⟩
  rw [euler2DPressure_def] at hp
  simpa [euler2DFluxX_def, euler2DEntropyFluxX_def, euler2DEntropyVar_def,
    tadmorEntropyPotential_def, finToCons_two_m0] using
    fluxPotential_eulerFlux_eq_tadmorEntropyPotential (d := 2) (ρRef := 1) (pRef := 1)
      hγ.ne' 0 hρ.ne' hp.ne'

private lemma fluxPotential_euler2DFluxY_eq {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ euler2DAdmissibleSet) :
    fluxPotential (euler2DFluxY γ) (euler2DEntropyFluxY γ) (euler2DEntropyVar γ) u = u 2 := by
  rcases (mem_euler2DAdmissibleSet_iff hγ u).mp hu with ⟨hρ, hp⟩
  rw [euler2DPressure_def] at hp
  simpa [euler2DFluxY_def, euler2DEntropyFluxY_def, euler2DEntropyVar_def,
    tadmorEntropyPotential_def, finToCons_two_m1] using
    fluxPotential_eulerFlux_eq_tadmorEntropyPotential (d := 2) (ρRef := 1) (pRef := 1)
      hγ.ne' 1 hρ.ne' hp.ne'

/-- Tadmor entropy conservation of `ismailRoe2DFluxX γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropyConservativeFlux_ismailRoe2DFluxX {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeFlux euler2DAdmissibleSet (euler2DFluxX γ) (euler2DEntropyFluxX γ)
      (euler2DEntropyVar γ) (ismailRoe2DFluxX γ) := by
  refine ⟨isConsistentFlux_ismailRoe2DFluxX hγ, isSymmetricFlux_ismailRoe2DFluxX γ, ?_⟩
  intro uL huL uR huR
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rcases ismailRoeParam_identities hγ huL with ⟨hzL0, hzL3, _, _, hzL13, _, hwL0, hwL1, hwL2, hwL3⟩
  rcases ismailRoeParam_identities hγ huR with ⟨hzR0, hzR3, _, _, hzR13, _, hwR0, hwR1, hwR2, hwR3⟩
  set zL := ismailRoeParam γ uL; set zR := ismailRoeParam γ uR
  set z1ln := Real.logarithmicMean (zL 0) (zR 0); set z4ln := Real.logarithmicMean (zL 3) (zR 3)
  have hz1ln_pos : 0 < z1ln := Real.logarithmicMean_pos hzL0 hzR0
  have hz4ln_pos : 0 < z4ln := Real.logarithmicMean_pos hzL3 hzR3
  have hzbar0_pos : 0 < (zL 0 + zR 0) / 2 := by linarith
  have hzsum_ne : zL 0 + zR 0 ≠ 0 := by linarith
  have hlog1 : Real.log (zL 0) - Real.log (zR 0) = (zL 0 - zR 0) / z1ln :=
    (eq_div_iff hz1ln_pos.ne').mpr
      (by rw [mul_comm]; exact Real.logarithmicMean_mul_sub_log hzL0 hzR0)
  have hlog4 : Real.log (zL 3) - Real.log (zR 3) = (zL 3 - zR 3) / z4ln :=
    (eq_div_iff hz4ln_pos.ne').mpr
      (by rw [mul_comm]; exact Real.logarithmicMean_mul_sub_log hzL3 hzR3)
  have hw0_sub : (γ / (γ - 1) + (γ + 1) / (γ - 1) * Real.log (zL 0) + Real.log (zL 3) -
        ((zL 1) ^ 2 + (zL 2) ^ 2) / 2) -
      (γ / (γ - 1) + (γ + 1) / (γ - 1) * Real.log (zR 0) + Real.log (zR 3) -
        ((zR 1) ^ 2 + (zR 2) ^ 2) / 2) =
      (γ + 1) / (γ - 1) * ((zL 0 - zR 0) / z1ln) + (zL 3 - zR 3) / z4ln -
        (((zL 1) ^ 2 - (zR 1) ^ 2) + ((zL 2) ^ 2 - (zR 2) ^ 2)) / 2 := by
    rw [← hlog1, ← hlog4]; ring
  rw [fluxPotential_euler2DFluxX_eq hγ huL, fluxPotential_euler2DFluxX_eq hγ huR, ← hzL13, ← hzR13,
    dotProduct, Fin.sum_univ_four, ismailRoe2DFluxX_def]
  simp only [Pi.sub_apply, hwL0, hwL1, hwL2, hwL3, hwR0, hwR1, hwR2, hwR3,
    show ismailRoeParam γ uL = zL from rfl, show ismailRoeParam γ uR = zR from rfl,
    show Real.logarithmicMean (zL 0) (zR 0) = z1ln from rfl,
    show Real.logarithmicMean (zL 3) (zR 3) = z4ln from rfl,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  rw [hw0_sub]; field_simp [hγ0, hγ1, hz1ln_pos.ne', hz4ln_pos.ne', hzbar0_pos.ne', hzsum_ne]; ring

/-- Tadmor entropy conservation of `ismailRoe2DFluxY γ` on `euler2DAdmissibleSet` ($\gamma > 1$). -/
theorem isEntropyConservativeFlux_ismailRoe2DFluxY {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeFlux euler2DAdmissibleSet (euler2DFluxY γ) (euler2DEntropyFluxY γ)
      (euler2DEntropyVar γ) (ismailRoe2DFluxY γ) := by
  refine ⟨isConsistentFlux_ismailRoe2DFluxY hγ, isSymmetricFlux_ismailRoe2DFluxY γ, ?_⟩
  intro uL huL uR huR
  have hρL := ((mem_euler2DAdmissibleSet_iff hγ uL).mp huL).1
  have hρR := ((mem_euler2DAdmissibleSet_iff hγ uR).mp huR).1
  have hX := (isEntropyConservativeFlux_ismailRoe2DFluxX hγ).tadmor_eq
    (swap12_mem_admissible huL) (swap12_mem_admissible huR)
  rw [euler2DEntropyVar_swap12 hρL.ne', euler2DEntropyVar_swap12 hρR.ne', ← swap12_sub,
    fluxPotential_euler2DFluxX_eq hγ (swap12_mem_admissible huL),
    fluxPotential_euler2DFluxX_eq hγ (swap12_mem_admissible huR)] at hX
  rw [ismailRoe2DFluxY_eq_swap12, ← swap12_dotProduct, swap12_swap12, hX,
    fluxPotential_euler2DFluxY_eq hγ huL, fluxPotential_euler2DFluxY_eq hγ huR]; rfl

/-- Entropy stability of `ismailRoe2DFluxX γ` with scalar dissipation `τ • 1` (`0 ≤ τ`). -/
theorem isEntropyStableFlux_ismailRoe2DFluxX_smul_one {γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 ≤ τ) :
    IsEntropyStableFlux euler2DAdmissibleSet (euler2DFluxX γ) (euler2DEntropyFluxX γ)
      (euler2DEntropyVar γ)
      (entropyStableFlux (euler2DEntropyVar γ) (ismailRoe2DFluxX γ)
        (fun _ _ ↦ τ • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
  refine isEntropyStableFlux_entropyStableFlux_of_quad_nonneg
    (isEntropyConservativeFlux_ismailRoe2DFluxX hγ) fun _ _ _ _ v ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hτ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

/-- Entropy stability of `ismailRoe2DFluxY γ` with scalar dissipation `τ • 1` (`0 ≤ τ`). -/
theorem isEntropyStableFlux_ismailRoe2DFluxY_smul_one {γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 ≤ τ) :
    IsEntropyStableFlux euler2DAdmissibleSet (euler2DFluxY γ) (euler2DEntropyFluxY γ)
      (euler2DEntropyVar γ)
      (entropyStableFlux (euler2DEntropyVar γ) (ismailRoe2DFluxY γ)
        (fun _ _ ↦ τ • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
  refine isEntropyStableFlux_entropyStableFlux_of_quad_nonneg
    (isEntropyConservativeFlux_ismailRoe2DFluxY hγ) fun _ _ _ _ v ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hτ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

end Papers.arxiv_2103_03826
