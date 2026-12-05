module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, Ann S. Almgren, John B.
   Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan, "A Weighted State
   Redistribution Algorithm for Embedded Boundary Grids", arXiv:2112.12360v2,
   https://arxiv.org/abs/2112.12360v2, DOI: https://doi.org/10.1016/j.jcp.2022.111305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2112_12360.Defs
import Mathlib.Tactic.Ring

/-!
# Parallel Halo Bounds and Multi-Physics Time-Stepping Conservation

This module formalizes:
1. The worst-case parallel ghost-cell (halo) stencil radius bounds (`3` cells for postprocessing
   and `5` cells for preprocessing under `3 × 3 × 3` neighborhood and slope stencils) from
   Section 4 of `main.tex`.
2. Discrete conservation of the SRD advection-diffusion increment and multi-stage
   predictor-corrector update for compressible reacting flows from Section 5.1 of `main.tex`.
3. Discrete conservation of the SRD convective tendency and interior Cartesian flux
   telescoping for low Mach number flows from Section 5.2 of `main.tex`.

## Main declarations

- `Grid3D`, `gridDist`: 3D Cartesian integer grid indices and `ℓ∞` Chebyshev cell distance.
- `postprocess_halo_radius_three`: postprocessing at cell `p` depends only on cells within
  `gridDist p q ≤ 3`.
- `preprocess_halo_radius_five`: preprocessing of all cells needed to postprocess cell `p`
  depends only on cell volumes within `gridDist p t ≤ 5`.
- `advDiffTendency`, `compStageZero`, `compStageCorr`, `advDiffTendency_conserves`,
  `compStageCorr_conserves`: compressible reacting flow SRD update and conservation.
- `convectiveDivergence3D`, `convectiveSRDTendency`, `convectiveSRDTendency_conserves`,
  `telescoping_flux_sum`: low Mach number convective SRD tendency conservation.

## Source correspondence

- `main.tex` (`arXiv:2112.12360v2`), Section 4 (Figure 7): halo cell counts for postprocessing
  (`3`) and preprocessing (`5`).
- `main.tex` (`arXiv:2112.12360v2`), Section 5.1 (Steps 1–7): compressible reacting flow
  predictor-corrector time integration with SRD.
- `main.tex` (`arXiv:2112.12360v2`), Section 5.2 (Steps 4–5): low Mach number convective SRD
  update.
-/

public section

namespace Papers.arxiv_2112_12360

section ParallelHalo

/-- Three-dimensional Cartesian grid cell index `(i, j, k) ∈ ℤ × ℤ × ℤ`. -/
abbrev Grid3D := ℤ × ℤ × ℤ

/-- Chebyshev (`ℓ∞`) cell distance `max(|i₁ - i₂|, |j₁ - j₂|, |k₁ - k₂|)` on `Grid3D`. -/
def gridDist (p q : Grid3D) : ℕ :=
  max (max (Int.natAbs (p.1 - q.1)) (Int.natAbs (p.2.1 - q.2.1)))
    (Int.natAbs (p.2.2 - q.2.2))

theorem gridDist_def (p q : Grid3D) :
    gridDist p q =
      max (max (Int.natAbs (p.1 - q.1)) (Int.natAbs (p.2.1 - q.2.1)))
        (Int.natAbs (p.2.2 - q.2.2)) := by
  unfold gridDist; rfl

@[simp]
theorem gridDist_self (p : Grid3D) : gridDist p p = 0 := by
  simp [gridDist]

theorem gridDist_symm (p q : Grid3D) : gridDist p q = gridDist q p := by
  simp only [gridDist]
  rw [← Int.natAbs_neg (p.1 - q.1), neg_sub,
    ← Int.natAbs_neg (p.2.1 - q.2.1), neg_sub,
    ← Int.natAbs_neg (p.2.2 - q.2.2), neg_sub]

private lemma natAbs_sub_triangle (a b c : ℤ) :
    Int.natAbs (a - c) ≤ Int.natAbs (a - b) + Int.natAbs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact Int.natAbs_add_le (a - b) (b - c)

theorem gridDist_triangle (p q r : Grid3D) :
    gridDist p r ≤ gridDist p q + gridDist q r := by
  simp only [gridDist, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact le_trans (natAbs_sub_triangle p.1 q.1 r.1) (by omega)
  · exact le_trans (natAbs_sub_triangle p.2.1 q.2.1 r.2.1) (by omega)
  · exact le_trans (natAbs_sub_triangle p.2.2 q.2.2 r.2.2) (by omega)

/-- General stencil-radius bound for SRD postprocessing: if merging neighborhoods have radius
`≤ R_m` and slope stencils have radius `≤ R_s`, then updating cell `p` only depends on cells
`q` with `gridDist p q ≤ 2 * R_m + R_s`. -/
theorem postprocess_halo_radius_general {M S : Grid3D → Finset Grid3D}
    {Rm Rs : ℕ} (hM : ∀ u v, v ∈ M u → gridDist u v ≤ Rm)
    (hS : ∀ r s, s ∈ S r → gridDist r s ≤ Rs)
    {p r s q : Grid3D} (hpr : p ∈ M r) (hrs : s ∈ S r) (hsq : q ∈ M s) :
    gridDist p q ≤ 2 * Rm + Rs := by
  have h1 : gridDist p r ≤ Rm := by
    rw [gridDist_symm]
    exact hM r p hpr
  have h2 : gridDist r s ≤ Rs := hS r s hrs
  have h3 : gridDist s q ≤ Rm := hM s q hsq
  calc
    gridDist p q ≤ gridDist p r + gridDist r q := gridDist_triangle p r q
    _ ≤ gridDist p r + (gridDist r s + gridDist s q) :=
        Nat.add_le_add_left (gridDist_triangle r s q) _
    _ ≤ Rm + (Rs + Rm) := Nat.add_le_add h1 (Nat.add_le_add h2 h3)
    _ = 2 * Rm + Rs := by omega

/-- Postprocessing halo bound (Section 4, Figure 7 of `main.tex`): for `3 × 3 × 3` merging
neighborhoods (`R_m = 1`) and `3 × 3 × 3` slope stencils (`R_s = 1`), updating cell `p` depends
only on cells `q` within Chebyshev distance `3`. -/
theorem postprocess_halo_radius_three {M S : Grid3D → Finset Grid3D}
    (hM : ∀ u v, v ∈ M u → gridDist u v ≤ 1)
    (hS : ∀ r s, s ∈ S r → gridDist r s ≤ 1)
    {p r s q : Grid3D} (hpr : p ∈ M r) (hrs : s ∈ S r) (hsq : q ∈ M s) :
    gridDist p q ≤ 3 :=
  postprocess_halo_radius_general hM hS hpr hrs hsq

/-- Preprocessing halo bound (Section 4, Figure 7 of `main.tex`): determining the overlap count
`N_q` and neighborhood geometry for every cell `q` needed in postprocessing of cell `p`
(`gridDist p q ≤ 3`) depends only on cell volumes `V_t` within Chebyshev distance `5`. -/
theorem preprocess_halo_radius_five {M S : Grid3D → Finset Grid3D}
    (hM : ∀ u v, v ∈ M u → gridDist u v ≤ 1)
    (hS : ∀ r s, s ∈ S r → gridDist r s ≤ 1)
    {p r s q u t : Grid3D} (hpr : p ∈ M r) (hrs : s ∈ S r) (hsq : q ∈ M s)
    (hqu : q ∈ M u) (hut : t ∈ M u) :
    gridDist p t ≤ 5 := by
  have hpq : gridDist p q ≤ 3 := postprocess_halo_radius_three hM hS hpr hrs hsq
  have hqu' : gridDist q u ≤ 1 := by
    rw [gridDist_symm]
    exact hM u q hqu
  have hut' : gridDist u t ≤ 1 := hM u t hut
  calc
    gridDist p t ≤ gridDist p q + gridDist q t := gridDist_triangle p q t
    _ ≤ gridDist p q + (gridDist q u + gridDist u t) :=
        Nat.add_le_add_left (gridDist_triangle q u t) _
    _ ≤ 3 + (1 + 1) := Nat.add_le_add hpq (Nat.add_le_add hqu' hut')
    _ = 5 := rfl

end ParallelHalo

section CompressibleReacting

/-- SRD advection-diffusion tendency `I_{AD} = (SRD(Û) - U) / Δt`
(Section 5.1, Steps 3 and 5 of `main.tex`). -/
noncomputable def advDiffTendency {ι : Type*} (dt : ℝ) (uCurr uSRD : ι → ℝ) (i : ι) : ℝ :=
  (uSRD i - uCurr i) / dt

theorem advDiffTendency_def {ι : Type*} (dt : ℝ) (uCurr uSRD : ι → ℝ) (i : ι) :
    advDiffTendency dt uCurr uSRD i = (uSRD i - uCurr i) / dt := by
  unfold advDiffTendency; rfl

/-- Initial predictor update `U^{n+1,0} = U^n + Δt (I_{AD}^n + I_R^{n,0})`
(Section 5.1, Step 4 of `main.tex`). -/
noncomputable def compStageZero {ι : Type*} (dt : ℝ) (uN iAD0 iR0 : ι → ℝ) (i : ι) : ℝ :=
  uN i + dt * (iAD0 i + iR0 i)

/-- Iterative corrector update `U^{n+1,m} = U^n + Δt (I_R^{n,m} + (I_{AD}^n + I_{AD}^{n+1,m}) / 2)`
(Section 5.1, Step 7 of `main.tex`). -/
noncomputable def compStageCorr {ι : Type*} (dt : ℝ) (uN iAD0 iADm iRm : ι → ℝ) (i : ι) : ℝ :=
  uN i + dt * (iRm i + (iAD0 i + iADm i) / 2)

/-- Discrete conservation of the SRD advection-diffusion tendency: whenever `SRD` conserves
volume-weighted state (`Vᵀ U_{SRD} = Vᵀ Û`), `Vᵀ I_{AD} = - ∑_i netFlux_i`. -/
theorem advDiffTendency_conserves {ι : Type*} [Fintype ι] (dt : ℝ)
    (V uCurr uProv uSRD netFlux : ι → ℝ)
    (hdt : dt ≠ 0) (hV : ∀ i, V i ≠ 0)
    (hprov : ∀ i, uProv i = provisionalUpdate (uCurr i) dt (V i) (netFlux i))
    (hcons : dotProduct V uSRD = dotProduct V uProv) :
    dotProduct V (advDiffTendency dt uCurr uSRD) = -∑ i, netFlux i := by
  have h1 : dotProduct V (advDiffTendency dt uCurr uSRD) =
      (dotProduct V uSRD - dotProduct V uCurr) / dt := by
    simp only [dotProduct, advDiffTendency_def, div_eq_inv_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hcons]
  have h2 : dotProduct V uProv - dotProduct V uCurr = -dt * ∑ i, netFlux i := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, hprov, provisionalUpdate_def]
    have hterm : ∀ i, V i * (uCurr i - dt / V i * netFlux i - uCurr i) = -dt * netFlux i := by
      intro i
      have hdiv : V i * (dt / V i) = dt := mul_div_cancel₀ dt (hV i)
      calc
        V i * (uCurr i - dt / V i * netFlux i - uCurr i) =
            -(V i * (dt / V i)) * netFlux i := by ring
        _ = -dt * netFlux i := by rw [hdiv]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [h2, neg_mul, neg_div, mul_div_cancel_left₀ _ hdt]

/-- Discrete conservation of the compressible reacting predictor-corrector update (`Step 7`):
`Vᵀ U^{n+1,m} = Vᵀ U^n + Δt Vᵀ I_R^{n,m} - (Δt / 2) ∑_i (netFlux^0_i + netFlux^m_i)`. -/
theorem compStageCorr_conserves {ι : Type*} [Fintype ι] (dt : ℝ)
    (V uN iAD0 iADm iRm netFlux0 netFluxM : ι → ℝ)
    (hAD0 : dotProduct V iAD0 = -∑ i, netFlux0 i)
    (hADm : dotProduct V iADm = -∑ i, netFluxM i) :
    dotProduct V (compStageCorr dt uN iAD0 iADm iRm) =
      dotProduct V uN + dt * dotProduct V iRm -
        (dt / 2) * (∑ i, netFlux0 i + ∑ i, netFluxM i) := by
  have hexpand : dotProduct V (compStageCorr dt uN iAD0 iADm iRm) =
      dotProduct V uN + dt * dotProduct V iRm +
        (dt / 2) * (dotProduct V iAD0 + dotProduct V iADm) := by
    simp only [dotProduct, compStageCorr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexpand, hAD0, hADm]
  ring

end CompressibleReacting

section LowMach

/-- Three-dimensional cut-cell convective flux divergence `A_s^*`
(Section 5.2, Step 4 of `main.tex`). -/
noncomputable def convectiveDivergence3D {ι : Type*} (dx dy dz : ℝ) (V : ι → ℝ)
    (fluxXLo fluxXHi fluxYLo fluxYHi fluxZLo fluxZHi : ι → ℝ) (i : ι) : ℝ :=
  ((fluxXHi i - fluxXLo i) * (dy * dz) +
    (fluxYHi i - fluxYLo i) * (dx * dz) +
    (fluxZHi i - fluxZLo i) * (dx * dy)) / V i

/-- SRD-stabilized convective tendency `A_s = -(SRD(s^n - Δt A_s^*) - s^n) / Δt`
(Section 5.2, Step 5 of `main.tex`). -/
noncomputable def convectiveSRDTendency {ι : Type*} (dt : ℝ) (sN sSRD : ι → ℝ) (i : ι) : ℝ :=
  -((sSRD i - sN i) / dt)

/-- Exact discrete conservation of the low Mach convective SRD tendency: whenever `SRD`
conserves volume-weighted state, `Vᵀ A_s = Vᵀ A_s^*`. -/
theorem convectiveSRDTendency_conserves {ι : Type*} [Fintype ι] (dt : ℝ)
    (V sN aStar sSRD : ι → ℝ) (hdt : dt ≠ 0)
    (hcons : dotProduct V sSRD = dotProduct V (fun i => sN i - dt * aStar i)) :
    dotProduct V (convectiveSRDTendency dt sN sSRD) = dotProduct V aStar := by
  have h1 : dotProduct V (convectiveSRDTendency dt sN sSRD) =
      -((dotProduct V sSRD - dotProduct V sN) / dt) := by
    simp only [dotProduct, convectiveSRDTendency, div_eq_inv_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hcons]
  have h2 : dotProduct V (fun i => sN i - dt * aStar i) - dotProduct V sN =
      -dt * dotProduct V aStar := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, sub_sub_cancel_left,
      mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hdt]

/-- Telescoping cancellation of interior 1D/3D face fluxes on `[0, n)`: when adjacent cells
share interior face fluxes (`fluxHi i = fluxLo (i + 1)`) and outer boundary fluxes vanish,
the discrete flux sum vanishes identically. -/
theorem telescoping_flux_sum (n : ℕ) (fluxLo fluxHi : ℕ → ℝ)
    (hboundLo : fluxLo 0 = 0) (hboundHi : fluxLo n = 0)
    (hmatch : ∀ i, fluxHi i = fluxLo (i + 1)) :
    ∑ i ∈ Finset.range n, (fluxHi i - fluxLo i) = 0 := by
  have hrew : ∑ i ∈ Finset.range n, (fluxHi i - fluxLo i) =
      ∑ i ∈ Finset.range n, (fluxLo (i + 1) - fluxLo i) :=
    Finset.sum_congr rfl fun i _ => by rw [hmatch i]
  rw [hrew, Finset.sum_range_sub fluxLo n, hboundHi, hboundLo, sub_zero]

end LowMach

end Papers.arxiv_2112_12360
