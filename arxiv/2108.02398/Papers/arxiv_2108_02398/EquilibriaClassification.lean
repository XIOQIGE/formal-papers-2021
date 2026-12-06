module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.VectorFieldAndEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification and Energy Ordering of All Nine Equilibria

This module formalizes the nine equilibrium points of the three-degree-of-freedom double proton
transfer (DPT) Hamiltonian vector field, their closed-form and benchmark energies, completeness
and pairwise distinctness of the classification, the boundary bifurcation when `D ≤ 2 G - 1`, and
strict energy ordering.

## Main declarations

- `index2Saddle`, `reactantMin`, `productMin`, `intermediateMin1`, `intermediateMin2`,
  `index1Saddle`: all nine equilibria from Table 1 and Appendix B, Eq. (B.2).
- `ham3D_index2Saddle`, `ham3D_reactantMin_eq`, `ham3D_intermediateMin1_eq`,
  `ham3D_index1Saddle_eq`, `benchmark_equilibrium_energies`: exact equilibrium energies.
- `index1SaddleEnergy_ne_erratum`: disproof witness for the extraneous `1 / M^2` factor in
  Appendix B, Eq. (B.3) (`123 / 230 ≠ -14883 / 15640`).
- `isEquilibrium_iff_nineEquilibria`, `nineEquilibria_pairwise_ne`,
  `no_index1Saddle_when_D_le_twoG_sub_one`, `isEquilibrium_iff_fiveEquilibria_of_D_le_twoG_sub_one`:
  complete equilibrium classification and boundary.
- `ham3D_reactantMin_lt_intermediateMin1`, `ham3D_intermediateMin1_lt_index1Saddle`,
  `ham3D_index1Saddle_lt_index2Saddle`: strict energy ordering across minima and saddles.

## Source correspondence

- `manuscript.tex`, Section 2 (Table 1) and Appendix B (Eqs. (B.2)–(B.3)).

## Formalization Notes

- In Appendix B (`manuscript.tex`, Eq. (B.3)), the index-1 saddle energy `H^‡` is printed with an
  extraneous prefactor `1 / M^2` outside the bracket; evaluating `ham3D` gives
  `(1 + D + 2 G^2) / (2 (1 + D))`, differing from Eq. (B.3) whenever `M ≠ 1` (at benchmark
  parameters `M = 2`, `123 / 230 ≠ -14883 / 15640`; see `index1SaddleEnergy_ne_erratum`).
- In Section 2 (`manuscript.tex`), `0 < G < 1 / 2` and `|D| < 2 G` yields nine critical points
  only when `2 G - 1 < D` (automatic for `G ≤ 1 / 4`); for `1 / 4 < G < 1 / 2` and
  `-2 G < D ≤ 2 G - 1`, only five equilibria exist (`no_index1Saddle_when_D_le_twoG_sub_one`,
  `isEquilibrium_iff_fiveEquilibria_of_D_le_twoG_sub_one`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-- Index-2 saddle equilibrium at the origin `(0, 0, 0, 0, 0, 0)` (Table 1). -/
def index2Saddle (_p : DptParameters) : PhasePoint := ⟨0, 0, 0, 0, 0, 0⟩

theorem index2Saddle_def (p : DptParameters) : index2Saddle p = ⟨0, 0, 0, 0, 0, 0⟩ := by
  cases p; unfold index2Saddle; rfl

/-- Total energy of the index-2 saddle equals `1` (Table 1). -/
theorem ham3D_index2Saddle (p : DptParameters) : ham3D p (index2Saddle p) = 1 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, index2Saddle_def,
    DptParameters.energyShift_eq]
  ring

/-- Reactant minimum `(-ΔX_s, 0, (λ / ω_Y^2) (ΔX_s)^2, 0, 0, 0)` (Table 1). -/
def reactantMin (p : DptParameters) : PhasePoint :=
  ⟨-p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩

theorem reactantMin_def (p : DptParameters) :
    reactantMin p = ⟨-p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩ := by
  cases p; unfold reactantMin; rfl

/-- Product minimum `(ΔX_s, 0, (λ / ω_Y^2) (ΔX_s)^2, 0, 0, 0)` (Table 1). -/
def productMin (p : DptParameters) : PhasePoint :=
  ⟨p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩

theorem productMin_def (p : DptParameters) :
    productMin p = ⟨p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩ := by
  cases p; unfold productMin; rfl

/-- Total energy of the reactant minimum equals `1 - ᾱ_s (ΔX_s)^4` (Table 1). -/
theorem ham3D_reactantMin (p : DptParameters) :
    ham3D p (reactantMin p) = 1 - p.alphaBarS * p.deltaXs ^ 4 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, reactantMin_def,
    DptParameters.energyShift_eq]
  ring

/-- Total energy of the product minimum equals `1 - ᾱ_s (ΔX_s)^4` (Table 1). -/
theorem ham3D_productMin (p : DptParameters) :
    ham3D p (productMin p) = 1 - p.alphaBarS * p.deltaXs ^ 4 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, productMin_def,
    DptParameters.energyShift_eq]
  ring

/-- Closed-form energy of the reactant and product minima in terms of `G` and `D`. -/
theorem ham3D_reactantMin_eq {p : DptParameters} (ha : p.IsAdmissible) :
    ham3D p (reactantMin p) = 1 - (1 + p.G) ^ 2 / (1 - p.D) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have hD : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have hs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  rw [ham3D_reactantMin, hs4, ha.deltaXs_sq, DptParameters.alphaBarS_eq]
  field_simp [hM, hD]

/-- First intermediate minimum `(0, ΔX_a, (λ' / ω_Y^2) (ΔX_a)^2, 0, 0, 0)` (Table 1). -/
def intermediateMin1 (p : DptParameters) : PhasePoint :=
  ⟨0, p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩

theorem intermediateMin1_def (p : DptParameters) :
    intermediateMin1 p = ⟨0, p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩ := by
  cases p; unfold intermediateMin1; rfl

/-- Second intermediate minimum `(0, -ΔX_a, (λ' / ω_Y^2) (ΔX_a)^2, 0, 0, 0)` (Table 1). -/
def intermediateMin2 (p : DptParameters) : PhasePoint :=
  ⟨0, -p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩

theorem intermediateMin2_def (p : DptParameters) :
    intermediateMin2 p = ⟨0, -p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩ := by
  cases p; unfold intermediateMin2; rfl

/-- Total energy of `intermediateMin1` equals `1 - ᾱ_a (ΔX_a)^4` (Table 1). -/
theorem ham3D_intermediateMin1 (p : DptParameters) :
    ham3D p (intermediateMin1 p) = 1 - p.alphaBarA * p.deltaXa ^ 4 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, intermediateMin1_def,
    DptParameters.energyShift_eq]
  ring

/-- Total energy of `intermediateMin2` equals `1 - ᾱ_a (ΔX_a)^4` (Table 1). -/
theorem ham3D_intermediateMin2 (p : DptParameters) :
    ham3D p (intermediateMin2 p) = 1 - p.alphaBarA * p.deltaXa ^ 4 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, intermediateMin2_def,
    DptParameters.energyShift_eq]
  ring

/-- Closed-form energy of the intermediate minima in terms of `G` and `D`. -/
theorem ham3D_intermediateMin1_eq {p : DptParameters} (ha : p.IsAdmissible) :
    ham3D p (intermediateMin1 p) = 1 - (1 - p.G) ^ 2 / (1 - p.D) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have hD : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have ha4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  rw [ham3D_intermediateMin1, ha4, ha.deltaXa_sq, DptParameters.alphaBarA_eq]
  field_simp [hM, hD]

namespace DptParameters

/-- Positive symmetric coordinate magnitude `X_s^‡` of the four index-1 saddles (Eq. (B.2)). -/
def saddle1Xs (p : DptParameters) : ℝ :=
  Real.sqrt
    ((p.alphaBarS * p.alphaBarA * p.deltaXs ^ 2 - p.alphaBarA * p.rBar * p.deltaXa ^ 2) /
      (p.alphaBarS * p.alphaBarA - p.rBar ^ 2))

theorem saddle1Xs_def (p : DptParameters) :
    p.saddle1Xs =
      Real.sqrt
        ((p.alphaBarS * p.alphaBarA * p.deltaXs ^ 2 - p.alphaBarA * p.rBar * p.deltaXa ^ 2) /
          (p.alphaBarS * p.alphaBarA - p.rBar ^ 2)) := by
  cases p; unfold saddle1Xs; rfl

/-- Positive antisymmetric coordinate magnitude `X_a^‡` of the four index-1 saddles (Eq. (B.2)). -/
def saddle1Xa (p : DptParameters) : ℝ :=
  Real.sqrt
    ((p.alphaBarS * p.alphaBarA * p.deltaXa ^ 2 - p.alphaBarS * p.rBar * p.deltaXs ^ 2) /
      (p.alphaBarS * p.alphaBarA - p.rBar ^ 2))

theorem saddle1Xa_def (p : DptParameters) :
    p.saddle1Xa =
      Real.sqrt
        ((p.alphaBarS * p.alphaBarA * p.deltaXa ^ 2 - p.alphaBarS * p.rBar * p.deltaXs ^ 2) /
          (p.alphaBarS * p.alphaBarA - p.rBar ^ 2)) := by
  cases p; unfold saddle1Xa; rfl

end DptParameters

/-- Index-1 saddle point `(σ_s X_s^‡, σ_a X_a^‡, Y^‡, 0, 0, 0)` parameterized by signs
`σ_s, σ_a ∈ {-1, 1}` (Table 1 and Eq. (B.2)). -/
def index1Saddle (p : DptParameters) (σs σa : ℝ) : PhasePoint :=
  ⟨σs * p.saddle1Xs, σa * p.saddle1Xa,
    p.lam / p.ωY ^ 2 * (σs * p.saddle1Xs) ^ 2 + p.lam' / p.ωY ^ 2 * (σa * p.saddle1Xa) ^ 2,
    0, 0, 0⟩

theorem index1Saddle_def (p : DptParameters) (σs σa : ℝ) :
    index1Saddle p σs σa =
      ⟨σs * p.saddle1Xs, σa * p.saddle1Xa,
        p.lam / p.ωY ^ 2 * (σs * p.saddle1Xs) ^ 2 + p.lam' / p.ωY ^ 2 * (σa * p.saddle1Xa) ^ 2,
        0, 0, 0⟩ := by
  cases p; unfold index1Saddle; rfl

private theorem alphaBar_det_eq {p : DptParameters} (ha : p.IsAdmissible) :
    p.alphaBarS * p.alphaBarA - p.rBar ^ 2 = -(8 * (1 + p.D)) / p.totalMass ^ 4 := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq]
  field_simp [hM]
  ring

private theorem saddle1Xs_radicand_eq {p : DptParameters} (ha : p.IsAdmissible) :
    (p.alphaBarS * p.alphaBarA * p.deltaXs ^ 2 - p.alphaBarA * p.rBar * p.deltaXa ^ 2) /
      (p.alphaBarS * p.alphaBarA - p.rBar ^ 2) =
      p.totalMass * (1 + p.D - 2 * p.G) / (4 * (1 + p.D)) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  rw [alphaBar_det_eq ha]
  simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
    ha.deltaXs_sq, ha.deltaXa_sq]
  field_simp [hM, h1D, h1pD]
  ring

private theorem saddle1Xa_radicand_eq {p : DptParameters} (ha : p.IsAdmissible) :
    (p.alphaBarS * p.alphaBarA * p.deltaXa ^ 2 - p.alphaBarS * p.rBar * p.deltaXs ^ 2) /
      (p.alphaBarS * p.alphaBarA - p.rBar ^ 2) =
      p.totalMass * (1 + p.D + 2 * p.G) / (4 * (1 + p.D)) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  rw [alphaBar_det_eq ha]
  simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
    ha.deltaXs_sq, ha.deltaXa_sq]
  field_simp [hM, h1D, h1pD]
  ring

/-- For `p.G ≤ 1 / 4`, `p.IsAdmissible` automatically implies `2 * p.G - 1 < p.D`. -/
theorem DptParameters.IsAdmissible.twoG_sub_one_lt_D_of_G_le_quarter {p : DptParameters}
    (ha : p.IsAdmissible) (hG : p.G ≤ 1 / 4) : 2 * p.G - 1 < p.D := by
  have hD' := (abs_lt.mp ha.abs_D_lt).1
  linarith

/-- Squared symmetric coordinate `(X_s^‡)^2 = M (1 + D - 2 G) / (4 (1 + D))` of the index-1
saddles whenever `2 G - 1 < D`. -/
theorem saddle1Xs_sq_eq {p : DptParameters} (ha : p.IsAdmissible) (hD : 2 * p.G - 1 < p.D) :
    p.saddle1Xs ^ 2 = p.totalMass * (1 + p.D - 2 * p.G) / (4 * (1 + p.D)) := by
  rw [DptParameters.saddle1Xs_def, saddle1Xs_radicand_eq ha]
  refine Real.sq_sqrt (div_nonneg ?_ ?_)
  · exact mul_nonneg (le_of_lt ha.totalMass_pos) (by linarith)
  · have := ha.one_add_D_pos; linarith

/-- Squared antisymmetric coordinate `(X_a^‡)^2 = M (1 + D + 2 G) / (4 (1 + D))` of the index-1
saddles. -/
theorem saddle1Xa_sq_eq {p : DptParameters} (ha : p.IsAdmissible) :
    p.saddle1Xa ^ 2 = p.totalMass * (1 + p.D + 2 * p.G) / (4 * (1 + p.D)) := by
  rw [DptParameters.saddle1Xa_def, saddle1Xa_radicand_eq ha]
  have hM : 0 < p.totalMass := ha.totalMass_pos
  have h1pD : 0 < 1 + p.D := ha.one_add_D_pos
  have hD1 : -(2 * p.G) < p.D := (abs_lt.mp ha.abs_D_lt).1
  refine Real.sq_sqrt (div_nonneg ?_ ?_)
  · exact mul_nonneg (le_of_lt hM) (by linarith)
  · linarith

/-- Positivity `0 < X_s^‡` of the symmetric index-1 saddle coordinate whenever `2 G - 1 < D`. -/
theorem saddle1Xs_pos {p : DptParameters} (ha : p.IsAdmissible) (hD : 2 * p.G - 1 < p.D) :
    0 < p.saddle1Xs := by
  rw [DptParameters.saddle1Xs_def, saddle1Xs_radicand_eq ha]
  refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
  · exact mul_pos ha.totalMass_pos (by linarith)
  · have := ha.one_add_D_pos; linarith

/-- Positivity `0 < X_a^‡` of the antisymmetric index-1 saddle coordinate under
`p.IsAdmissible`. -/
theorem saddle1Xa_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.saddle1Xa := by
  rw [DptParameters.saddle1Xa_def, saddle1Xa_radicand_eq ha]
  have hM := ha.totalMass_pos
  have h1pD := ha.one_add_D_pos
  have hD1 : -(2 * p.G) < p.D := (abs_lt.mp ha.abs_D_lt).1
  refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
  · exact mul_pos hM (by linarith)
  · linarith

/-- Exact energy formula for the four index-1 saddles `(σ_s X_s^‡, σ_a X_a^‡, Y^‡)` with
`σ_s^2 = 1` and `σ_a^2 = 1` (correcting the extraneous `1 / M^2` factor in Eq. (B.3)). -/
theorem ham3D_index1Saddle {p : DptParameters} (ha : p.IsAdmissible) (hD : 2 * p.G - 1 < p.D)
    {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) :
    ham3D p (index1Saddle p σs σa) =
      ((p.rBar ^ 2 * p.alphaBarS * p.deltaXs ^ 4 + p.rBar ^ 2 * p.alphaBarA * p.deltaXa ^ 4 -
        2 * p.rBar * (p.deltaXs * p.deltaXa) ^ 2 * p.alphaBarS * p.alphaBarA) /
        (p.rBar ^ 2 - p.alphaBarA * p.alphaBarS)) + p.energyShift := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  have hdet : p.rBar ^ 2 - p.alphaBarA * p.alphaBarS = 8 * (1 + p.D) / p.totalMass ^ 4 := by
    calc
      p.rBar ^ 2 - p.alphaBarA * p.alphaBarS =
          -(p.alphaBarS * p.alphaBarA - p.rBar ^ 2) := by ring
      _ = 8 * (1 + p.D) / p.totalMass ^ 4 := by rw [alphaBar_det_eq ha]; ring
  have hXs2 : (σs * p.saddle1Xs) ^ 2 = p.saddle1Xs ^ 2 := by
    calc
      (σs * p.saddle1Xs) ^ 2 = σs ^ 2 * p.saddle1Xs ^ 2 := by ring
      _ = 1 * p.saddle1Xs ^ 2 := by rw [hσs]
      _ = p.saddle1Xs ^ 2 := one_mul _
  have hXa2 : (σa * p.saddle1Xa) ^ 2 = p.saddle1Xa ^ 2 := by
    calc
      (σa * p.saddle1Xa) ^ 2 = σa ^ 2 * p.saddle1Xa ^ 2 := by ring
      _ = 1 * p.saddle1Xa ^ 2 := by rw [hσa]
      _ = p.saddle1Xa ^ 2 := one_mul _
  have hXs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  have hXa4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  have hmul2 : (p.deltaXs * p.deltaXa) ^ 2 = p.deltaXs ^ 2 * p.deltaXa ^ 2 := by ring
  rw [hdet]
  simp only [ham3D_def, potential3D_def, potential2D_def, index1Saddle_def, hXs2, hXa2,
    saddle1Xs_sq_eq ha hD, saddle1Xa_sq_eq ha, hXs4, hXa4, hmul2, ha.deltaXs_sq, ha.deltaXa_sq,
    DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
    DptParameters.energyShift_eq]
  field_simp [hM, h1D, h1pD]
  ring

/-- Simplified closed form `H^‡ = (1 + D + 2 G^2) / (2 (1 + D))` for the index-1 saddle energy. -/
theorem ham3D_index1Saddle_eq {p : DptParameters} (ha : p.IsAdmissible) (hD : 2 * p.G - 1 < p.D)
    {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) :
    ham3D p (index1Saddle p σs σa) = (1 + p.D + 2 * p.G ^ 2) / (2 * (1 + p.D)) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  have hdet : p.rBar ^ 2 - p.alphaBarA * p.alphaBarS = 8 * (1 + p.D) / p.totalMass ^ 4 := by
    calc
      p.rBar ^ 2 - p.alphaBarA * p.alphaBarS =
          -(p.alphaBarS * p.alphaBarA - p.rBar ^ 2) := by ring
      _ = 8 * (1 + p.D) / p.totalMass ^ 4 := by rw [alphaBar_det_eq ha]; ring
  have hXs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  have hXa4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  have hmul2 : (p.deltaXs * p.deltaXa) ^ 2 = p.deltaXs ^ 2 * p.deltaXa ^ 2 := by ring
  rw [ham3D_index1Saddle ha hD hσs hσa, hdet]
  simp only [hXs4, hXa4, hmul2, ha.deltaXs_sq, ha.deltaXa_sq, DptParameters.alphaBarS_eq,
    DptParameters.alphaBarA_eq, DptParameters.rBar_eq, DptParameters.energyShift_eq]
  field_simp [hM, h1D, h1pD]
  ring

/-- At `benchmarkParameters` (`M = 2`), the true index-1 saddle energy
`ham3D benchmarkParameters (index1Saddle benchmarkParameters 1 1) = 123 / 230` differs from
Appendix B, Eq. (B.3), which prints an extraneous factor of `1 / M^2` outside the bracket
(evaluating to `-14883 / 15640`). -/
theorem index1SaddleEnergy_ne_erratum :
    let p := benchmarkParameters
    let printedEq487 :=
      (1 / (p.totalMass ^ 2 * (p.rBar ^ 2 - p.alphaBarA * p.alphaBarS))) *
        (p.rBar ^ 2 * p.alphaBarS * p.deltaXs ^ 4 + p.rBar ^ 2 * p.alphaBarA * p.deltaXa ^ 4 -
          2 * p.rBar * (p.deltaXs * p.deltaXa) ^ 2 * p.alphaBarS * p.alphaBarA) + p.energyShift
    ham3D p (index1Saddle p 1 1) ≠ printedEq487 := by
  intro p printedEq487
  have ha : p.IsAdmissible := benchmarkParameters_isAdmissible
  have hD : 2 * p.G - 1 < p.D := by
    simp only [p, benchmarkParameters_G, benchmarkParameters_D]
    norm_num
  have htrue : ham3D p (index1Saddle p 1 1) = 123 / 230 := by
    rw [ham3D_index1Saddle_eq ha hD (by norm_num) (by norm_num)]
    simp only [p, benchmarkParameters_G, benchmarkParameters_D]
    norm_num
  have hXs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  have hXa4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  have hmul2 : (p.deltaXs * p.deltaXa) ^ 2 = p.deltaXs ^ 2 * p.deltaXa ^ 2 := by ring
  have herr : printedEq487 = -14883 / 15640 := by
    simp only [printedEq487, hXs4, hXa4, hmul2, ha.deltaXs_sq, ha.deltaXa_sq,
      DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
      DptParameters.energyShift_eq, DptParameters.totalMass_eq]
    simp only [p, benchmarkParameters_m1, benchmarkParameters_m2, benchmarkParameters_G,
      benchmarkParameters_D]
    norm_num
  rw [htrue, herr]
  norm_num

/-- The index-2 saddle `(0, 0, 0, 0, 0, 0)` is an equilibrium for all parameters. -/
theorem index2Saddle_isEquilibrium (p : DptParameters) : IsEquilibrium p (index2Saddle p) := by
  simp [index2Saddle_def p]

/-- The reactant minimum is an equilibrium for all parameters. -/
theorem reactantMin_isEquilibrium (p : DptParameters) : IsEquilibrium p (reactantMin p) := by
  simp only [isEquilibrium_iff, reactantMin_def, vectorField3D_Xs, vectorField3D_Xa,
    vectorField3D_Y, vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  refine ⟨by ring, by ring, trivial, ?_, by ring, by ring⟩
  ring

/-- The product minimum is an equilibrium for all parameters. -/
theorem productMin_isEquilibrium (p : DptParameters) : IsEquilibrium p (productMin p) := by
  simp only [isEquilibrium_iff, productMin_def, vectorField3D_Xs, vectorField3D_Xa,
    vectorField3D_Y, vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  refine ⟨by ring, by ring, trivial, ?_, by ring, by ring⟩
  ring

/-- The first intermediate minimum is an equilibrium for all parameters. -/
theorem intermediateMin1_isEquilibrium (p : DptParameters) :
    IsEquilibrium p (intermediateMin1 p) := by
  simp only [isEquilibrium_iff, intermediateMin1_def, vectorField3D_Xs, vectorField3D_Xa,
    vectorField3D_Y, vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  refine ⟨by ring, by ring, trivial, by ring, ?_, by ring⟩
  ring

/-- The second intermediate minimum is an equilibrium for all parameters. -/
theorem intermediateMin2_isEquilibrium (p : DptParameters) :
    IsEquilibrium p (intermediateMin2 p) := by
  simp only [isEquilibrium_iff, intermediateMin2_def, vectorField3D_Xs, vectorField3D_Xa,
    vectorField3D_Y, vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  refine ⟨by ring, by ring, trivial, by ring, ?_, by ring⟩
  ring

/-- Each of the four index-1 saddles (`σ_s^2 = 1`, `σ_a^2 = 1`) is an equilibrium under
`p.IsAdmissible` and `2 * p.G - 1 < p.D`. -/
theorem index1Saddle_isEquilibrium {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) :
    IsEquilibrium p (index1Saddle p σs σa) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
  have hXs2 : (σs * p.saddle1Xs) ^ 2 = p.saddle1Xs ^ 2 := by
    calc
      (σs * p.saddle1Xs) ^ 2 = σs ^ 2 * p.saddle1Xs ^ 2 := by ring
      _ = 1 * p.saddle1Xs ^ 2 := by rw [hσs]
      _ = p.saddle1Xs ^ 2 := one_mul _
  have hXa2 : (σa * p.saddle1Xa) ^ 2 = p.saddle1Xa ^ 2 := by
    calc
      (σa * p.saddle1Xa) ^ 2 = σa ^ 2 * p.saddle1Xa ^ 2 := by ring
      _ = 1 * p.saddle1Xa ^ 2 := by rw [hσa]
      _ = p.saddle1Xa ^ 2 := one_mul _
  simp only [isEquilibrium_iff, index1Saddle_def, vectorField3D_Xs, vectorField3D_Xa,
    vectorField3D_Y, vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  refine ⟨by ring, by ring, trivial, ?_, ?_, by ring⟩
  · have hcube : (σs * p.saddle1Xs) ^ 3 = (σs * p.saddle1Xs) * (σs * p.saddle1Xs) ^ 2 := by ring
    rw [hcube, hXs2, hXa2, saddle1Xs_sq_eq ha hD, saddle1Xa_sq_eq ha, ha.deltaXs_sq,
      DptParameters.alphaBarS_eq, DptParameters.rBar_eq]
    field_simp [hM, h1D, h1pD]
    ring
  · have hcube : (σa * p.saddle1Xa) ^ 3 = (σa * p.saddle1Xa) * (σa * p.saddle1Xa) ^ 2 := by ring
    rw [hcube, hXs2, hXa2, saddle1Xs_sq_eq ha hD, saddle1Xa_sq_eq ha, ha.deltaXa_sq,
      DptParameters.alphaBarA_eq, DptParameters.rBar_eq]
    field_simp [hM, h1D, h1pD]
    ring

/-- Complete classification of equilibria for symmetric proton masses: under `p.IsAdmissible`
and `2 * p.G - 1 < p.D`, `IsEquilibrium p z` holds if and only if `z` is one of the nine
critical points in Table 1. -/
theorem isEquilibrium_iff_nineEquilibria {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (hD : 2 * p.G - 1 < p.D) (z : PhasePoint) :
    IsEquilibrium p z ↔
      z = index2Saddle p ∨
        z = reactantMin p ∨
        z = productMin p ∨
        z = intermediateMin1 p ∨
        z = intermediateMin2 p ∨
        z = index1Saddle p 1 1 ∨
        z = index1Saddle p 1 (-1) ∨
        z = index1Saddle p (-1) 1 ∨
        z = index1Saddle p (-1) (-1) := by
  constructor
  · intro heq
    rw [isEquilibrium_iff] at heq
    rcases heq with ⟨hXs, hXa, hY, hPs, hPa, hPy⟩
    have hω : p.ωY ≠ 0 := ha.ωY_ne_zero
    simp only [vectorField3D_Xs, vectorField3D_Xa, vectorField3D_Y, vectorField3D_Ps,
      vectorField3D_Pa, vectorField3D_Py, hs.massDiff_eq_zero, zero_div, zero_mul, add_zero]
      at hXs hXa hY hPs hPa hPy
    have hY_eq : z.Y = p.lam / p.ωY ^ 2 * z.Xs ^ 2 + p.lam' / p.ωY ^ 2 * z.Xa ^ 2 := by
      have hω2 : -p.ωY ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hω)
      have h0 := (mul_eq_zero.mp hPy).resolve_left hω2
      linarith
    have hsub : z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2 = 0 := by
      linarith
    have hPs0 : z.Xs * (p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) = 0 := by
      rw [hsub, mul_zero, add_zero] at hPs; linarith
    have hPa0 : z.Xa * (p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) = 0 := by
      rw [hsub, mul_zero, add_zero] at hPa; linarith
    rcases mul_eq_zero.mp hPs0 with hXs0 | hS_eq <;> rcases mul_eq_zero.mp hPa0 with hXa0 | hA_eq
    · apply Or.inl
      ext <;> simp [index2Saddle_def, hXs0, hXa0, hY_eq, hXs, hXa, hY]
    · have haA : p.alphaBarA ≠ 0 := ne_of_gt ha.alphaBarA_pos
      rw [hXs0] at hA_eq
      have hXa_sq : z.Xa ^ 2 = p.deltaXa ^ 2 := by
        have h1 : p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h1).resolve_left haA]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXa_sq with hpos | hneg
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [intermediateMin1_def, hXs0, hpos, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [intermediateMin2_def, hXs0, hneg, hY_eq, hXs, hXa, hY]
    · have haS : p.alphaBarS ≠ 0 := ne_of_gt ha.alphaBarS_pos
      rw [hXa0] at hS_eq
      have hXs_sq : z.Xs ^ 2 = p.deltaXs ^ 2 := by
        have h1 : p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h1).resolve_left haS]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXs_sq with hpos | hneg
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [productMin_def, hpos, hXa0, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inl
        ext <;> simp [reactantMin_def, hneg, hXa0, hY_eq, hXs, hXa, hY]
    · have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
      have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
      have h1pD : 1 + p.D ≠ 0 := ne_of_gt ha.one_add_D_pos
      simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
        ha.deltaXs_sq, ha.deltaXa_sq] at hS_eq hA_eq
      have hXa_sq : z.Xa ^ 2 = p.saddle1Xa ^ 2 := by
        rw [saddle1Xa_sq_eq ha]
        have hmul : p.totalMass ^ 2 * ((3 + p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
            (1 - p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) = 0 := by
          rw [hS_eq, hA_eq]; ring
        have hid : p.totalMass ^ 2 * ((3 + p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
            (1 - p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) =
            8 * (1 + p.D) * z.Xa ^ 2 - 2 * p.totalMass * (1 + p.D + 2 * p.G) := by
          field_simp [hM, h1D]; ring
        exact (eq_div_iff (by positivity)).mpr (by linarith)
      have hXs_sq : z.Xs ^ 2 = p.saddle1Xs ^ 2 := by
        rw [saddle1Xs_sq_eq ha hD]
        have hmul : p.totalMass ^ 2 * ((3 + p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2) -
            (1 - p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2)) = 0 := by
          rw [hS_eq, hA_eq]; ring
        have hid : p.totalMass ^ 2 * ((3 + p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2) -
            (1 - p.D) *
            ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
              (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2)) =
            8 * (1 + p.D) * z.Xs ^ 2 - 2 * p.totalMass * (1 + p.D - 2 * p.G) := by
          field_simp [hM, h1D]; ring
        exact (eq_div_iff (by positivity)).mpr (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXs_sq with hsp | hsn <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXa_sq with hap | han
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [index1Saddle_def, hsp, hap, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [index1Saddle_def, hsp, han, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [index1Saddle_def, hsn, hap, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
        ext <;> simp [index1Saddle_def, hsn, han, hY_eq, hXs, hXa, hY]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact index2Saddle_isEquilibrium p
    · exact reactantMin_isEquilibrium p
    · exact productMin_isEquilibrium p
    · exact intermediateMin1_isEquilibrium p
    · exact intermediateMin2_isEquilibrium p
    · exact index1Saddle_isEquilibrium ha hD (by norm_num) (by norm_num)
    · exact index1Saddle_isEquilibrium ha hD (by norm_num) (by norm_num)
    · exact index1Saddle_isEquilibrium ha hD (by norm_num) (by norm_num)
    · exact index1Saddle_isEquilibrium ha hD (by norm_num) (by norm_num)

/-- All nine equilibria are pairwise distinct whenever `p.IsAdmissible` and `2 * p.G - 1 < p.D`. -/
theorem nineEquilibria_pairwise_ne {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) :
    let pts : List PhasePoint :=
      [index2Saddle p, reactantMin p, productMin p, intermediateMin1 p, intermediateMin2 p,
        index1Saddle p 1 1, index1Saddle p 1 (-1), index1Saddle p (-1) 1, index1Saddle p (-1) (-1)]
    pts.Nodup := by
  intro pts
  have hxs : 0 < p.deltaXs := ha.deltaXs_pos
  have hxa : 0 < p.deltaXa := ha.deltaXa_pos
  have hs1 : 0 < p.saddle1Xs := saddle1Xs_pos ha hD
  have ha1 : 0 < p.saddle1Xa := saddle1Xa_pos ha
  simp only [pts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    intro h <;>
    have h1 := congr_arg PhasePoint.Xs h <;>
    have h2 := congr_arg PhasePoint.Xa h <;>
    simp only [index2Saddle_def, reactantMin_def, productMin_def, intermediateMin1_def,
      intermediateMin2_def, index1Saddle_def] at h1 h2 <;>
    linarith

/-- Sharp boundary behavior of the nine-equilibrium region (`0 < G < 1/2`, `|D| < 2 G`): for
`1/4 < G < 1/2` and `-2 G < D ≤ 2 G - 1`, `IsAdmissible` holds yet `1 + D - 2 G ≤ 0`, so no
real index-1 saddle exists. -/
theorem no_index1Saddle_when_D_le_twoG_sub_one :
    let p : DptParameters := ⟨1, 1, 2 / 5, -7 / 10, 3 / 10, 0, 0⟩
    p.IsAdmissible ∧ p.IsSymmetricMass ∧ 1 + p.D - 2 * p.G < 0 ∧
      ∀ z : PhasePoint, IsEquilibrium p z → z.Xs = 0 ∨ z.Xa = 0 := by
  intro p
  have ha : p.IsAdmissible := by
    simp only [p, DptParameters.isAdmissible_iff]; norm_num
  have hs : p.IsSymmetricMass := by rw [DptParameters.isSymmetricMass_iff]
  have hneg : 1 + p.D - 2 * p.G < 0 := by simp [p]; norm_num
  refine ⟨ha, hs, hneg, ?_⟩
  intro z heq
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hXs0, hXa0⟩
  rw [isEquilibrium_iff] at heq
  rcases heq with ⟨_, _, _, hPs, hPa, hPy⟩
  simp only [vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py] at hPs hPa hPy
  have hω : p.ωY ≠ 0 := ha.ωY_ne_zero
  have hsub : z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2 = 0 := by
    have h0 := (mul_eq_zero.mp hPy).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hω))
    linarith
  rw [hsub, mul_zero, add_zero] at hPs hPa
  have hS : p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : z.Xs * _ = 0)).resolve_left hXs0
  have hA : p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : z.Xa * _ = 0)).resolve_left hXa0
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
    ha.deltaXs_sq, ha.deltaXa_sq] at hS hA
  have hcomb : p.totalMass ^ 2 * ((1 - p.D) *
      ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
        (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
      (3 + p.D) *
      ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
        (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) = 0 := by
    rw [hS, hA]; ring
  have hid : p.totalMass ^ 2 * ((1 - p.D) *
      ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
        (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
      (3 + p.D) *
      ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
        (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) =
      -8 * (1 + p.D) * z.Xs ^ 2 + 2 * p.totalMass * (1 + p.D - 2 * p.G) := by
    field_simp [hM, h1D]; ring
  rw [hid] at hcomb
  have hsq_nonneg : 0 ≤ z.Xs ^ 2 := sq_nonneg z.Xs
  have hM2 : p.totalMass = 2 := by simp [p, DptParameters.totalMass_eq]; norm_num
  have hD7 : p.D = -7 / 10 := rfl
  have hG2 : p.G = 2 / 5 := rfl
  rw [hM2, hD7, hG2] at hcomb
  linarith

/-- Universal boundary classification for `0 < G < 1/2`, `|D| < 2 G`: whenever `D ≤ 2 G - 1`
(which occurs for `1/4 < G < 1/2` and `-2 G < D ≤ 2 G - 1`), no off-axis equilibria (hence no
real index-1 saddles) exist, and the equilibrium set reduces to the five on-axis equilibria. -/
theorem isEquilibrium_iff_fiveEquilibria_of_D_le_twoG_sub_one {p : DptParameters}
    (ha : p.IsAdmissible) (hs : p.IsSymmetricMass) (hD : p.D ≤ 2 * p.G - 1) (z : PhasePoint) :
    IsEquilibrium p z ↔
      z = index2Saddle p ∨
        z = reactantMin p ∨
        z = productMin p ∨
        z = intermediateMin1 p ∨
        z = intermediateMin2 p := by
  constructor
  · intro heq
    rw [isEquilibrium_iff] at heq
    rcases heq with ⟨hXs, hXa, hY, hPs, hPa, hPy⟩
    have hω : p.ωY ≠ 0 := ha.ωY_ne_zero
    simp only [vectorField3D_Xs, vectorField3D_Xa, vectorField3D_Y, vectorField3D_Ps,
      vectorField3D_Pa, vectorField3D_Py, hs.massDiff_eq_zero, zero_div, zero_mul, add_zero]
      at hXs hXa hY hPs hPa hPy
    have hY_eq : z.Y = p.lam / p.ωY ^ 2 * z.Xs ^ 2 + p.lam' / p.ωY ^ 2 * z.Xa ^ 2 := by
      have hω2 : -p.ωY ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hω)
      have h0 := (mul_eq_zero.mp hPy).resolve_left hω2
      linarith
    have hsub : z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2 = 0 := by
      linarith
    have hPs0 : z.Xs * (p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) = 0 := by
      rw [hsub, mul_zero, add_zero] at hPs; linarith
    have hPa0 : z.Xa * (p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) = 0 := by
      rw [hsub, mul_zero, add_zero] at hPa; linarith
    rcases (em (z.Xs = 0)) with hXs0 | hXs_ne <;> rcases (em (z.Xa = 0)) with hXa0 | hXa_ne
    · apply Or.inl
      ext <;> simp [index2Saddle_def, hXs0, hXa0, hY_eq, hXs, hXa, hY]
    · have hA_eq : p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2 = 0 :=
        (mul_eq_zero.mp hPa0).resolve_left hXa_ne
      have haA : p.alphaBarA ≠ 0 := ne_of_gt ha.alphaBarA_pos
      rw [hXs0] at hA_eq
      have hXa_sq : z.Xa ^ 2 = p.deltaXa ^ 2 := by
        have h1 : p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h1).resolve_left haA]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXa_sq with hpos | hneg
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [intermediateMin1_def, hXs0, hpos, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
        ext <;> simp [intermediateMin2_def, hXs0, hneg, hY_eq, hXs, hXa, hY]
    · have hS_eq : p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2 = 0 :=
        (mul_eq_zero.mp hPs0).resolve_left hXs_ne
      have haS : p.alphaBarS ≠ 0 := ne_of_gt ha.alphaBarS_pos
      rw [hXa0] at hS_eq
      have hXs_sq : z.Xs ^ 2 = p.deltaXs ^ 2 := by
        have h1 : p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h1).resolve_left haS]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXs_sq with hpos | hneg
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        ext <;> simp [productMin_def, hpos, hXa0, hY_eq, hXs, hXa, hY]
      · apply Or.inr ∘ Or.inl
        ext <;> simp [reactantMin_def, hneg, hXa0, hY_eq, hXs, hXa, hY]
    · exfalso
      have hS_eq : p.alphaBarS * (z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2 = 0 :=
        (mul_eq_zero.mp hPs0).resolve_left hXs_ne
      have hA_eq : p.alphaBarA * (z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2 = 0 :=
        (mul_eq_zero.mp hPa0).resolve_left hXa_ne
      have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
      have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
      simp only [DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, DptParameters.rBar_eq,
        ha.deltaXs_sq, ha.deltaXa_sq] at hS_eq hA_eq
      have hcomb : p.totalMass ^ 2 * ((1 - p.D) *
          ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
            (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
          (3 + p.D) *
          ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
            (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) = 0 := by
        rw [hS_eq, hA_eq]; ring
      have hid : p.totalMass ^ 2 * ((1 - p.D) *
          ((1 - p.D) / p.totalMass ^ 2 * (z.Xs ^ 2 - p.totalMass * (1 + p.G) / (1 - p.D)) +
            (3 + p.D) / p.totalMass ^ 2 * z.Xa ^ 2) -
          (3 + p.D) *
          ((1 - p.D) / p.totalMass ^ 2 * (z.Xa ^ 2 - p.totalMass * (1 - p.G) / (1 - p.D)) +
            (3 + p.D) / p.totalMass ^ 2 * z.Xs ^ 2)) =
          -8 * (1 + p.D) * z.Xs ^ 2 + 2 * p.totalMass * (1 + p.D - 2 * p.G) := by
        field_simp [hM, h1D]; ring
      rw [hid] at hcomb
      have hXs_sq_pos : 0 < z.Xs ^ 2 := sq_pos_of_ne_zero hXs_ne
      have h1pD : 0 < 1 + p.D := ha.one_add_D_pos
      have hM_pos : 0 < p.totalMass := ha.totalMass_pos
      have hterm1 : -8 * (1 + p.D) * z.Xs ^ 2 < 0 := by nlinarith
      have hterm2 : 2 * p.totalMass * (1 + p.D - 2 * p.G) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact index2Saddle_isEquilibrium p
    · exact reactantMin_isEquilibrium p
    · exact productMin_isEquilibrium p
    · exact intermediateMin1_isEquilibrium p
    · exact intermediateMin2_isEquilibrium p

/-- Strict energy ordering `H(R) < H(I_1)` under `p.IsAdmissible`. -/
theorem ham3D_reactantMin_lt_intermediateMin1 {p : DptParameters} (ha : p.IsAdmissible) :
    ham3D p (reactantMin p) < ham3D p (intermediateMin1 p) := by
  rw [ham3D_reactantMin_eq ha, ham3D_intermediateMin1_eq ha]
  have h1D : 0 < 1 - p.D := ha.one_sub_D_pos
  have hG : 0 < p.G := ha.G_pos
  have hsq : (1 - p.G) ^ 2 < (1 + p.G) ^ 2 := by nlinarith
  have hdiv : (1 - p.G) ^ 2 / (1 - p.D) < (1 + p.G) ^ 2 / (1 - p.D) :=
    div_lt_div_of_pos_right hsq h1D
  linarith

/-- Strict energy ordering `H(I_1) < H^‡` under `p.IsAdmissible` and `2 * p.G - 1 < p.D`. -/
theorem ham3D_intermediateMin1_lt_index1Saddle {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) :
    ham3D p (intermediateMin1 p) < ham3D p (index1Saddle p 1 1) := by
  rw [ham3D_intermediateMin1_eq ha, ham3D_index1Saddle_eq ha hD (by norm_num) (by norm_num)]
  have h1D : 0 < 1 - p.D := ha.one_sub_D_pos
  have h1pD : 0 < 1 + p.D := ha.one_add_D_pos
  have hden : 0 < 2 * (1 - p.D) * (1 + p.D) := by positivity
  have hdiff : (1 + p.D + 2 * p.G ^ 2) / (2 * (1 + p.D)) -
      (1 - (1 - p.G) ^ 2 / (1 - p.D)) =
      (1 + p.D - 2 * p.G) ^ 2 / (2 * (1 - p.D) * (1 + p.D)) := by
    have h1D0 : 1 - p.D ≠ 0 := ne_of_gt h1D
    have h1pD0 : 1 + p.D ≠ 0 := ne_of_gt h1pD
    field_simp [h1D0, h1pD0]
    ring
  have hpos : 0 < (1 + p.D - 2 * p.G) ^ 2 / (2 * (1 - p.D) * (1 + p.D)) :=
    div_pos (sq_pos_of_pos (by linarith)) hden
  linarith

/-- Strict energy ordering `H^‡ < E_s = 1` under `p.IsAdmissible` and `2 * p.G - 1 < p.D`. -/
theorem ham3D_index1Saddle_lt_index2Saddle {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) :
    ham3D p (index1Saddle p 1 1) < ham3D p (index2Saddle p) := by
  rw [ham3D_index1Saddle_eq ha hD (by norm_num) (by norm_num), ham3D_index2Saddle]
  have h1pD : 0 < 1 + p.D := ha.one_add_D_pos
  have hG1 : 0 < p.G := ha.G_pos
  have hG2 : p.G < 1 / 2 := ha.G_lt_half
  have hnum : 0 < 1 + p.D - 2 * p.G ^ 2 := by nlinarith
  have hdiff : 1 - (1 + p.D + 2 * p.G ^ 2) / (2 * (1 + p.D)) =
      (1 + p.D - 2 * p.G ^ 2) / (2 * (1 + p.D)) := by
    have h1pD0 : 1 + p.D ≠ 0 := ne_of_gt h1pD
    field_simp [h1pD0]
    ring
  have hpos : 0 < (1 + p.D - 2 * p.G ^ 2) / (2 * (1 + p.D)) := div_pos hnum (by linarith)
  linarith

/-- Exact benchmark equilibrium energies and strict ordering below `E = 1.1`. -/
theorem benchmark_equilibrium_energies :
    ham3D benchmarkParameters (reactantMin benchmarkParameters) = -59 / 85 ∧
      ham3D benchmarkParameters (intermediateMin1 benchmarkParameters) = 21 / 85 ∧
      ham3D benchmarkParameters (index1Saddle benchmarkParameters 1 1) = 123 / 230 ∧
      ham3D benchmarkParameters (index2Saddle benchmarkParameters) = 1 ∧
      ham3D benchmarkParameters (index2Saddle benchmarkParameters) < 11 / 10 := by
  have ha := benchmarkParameters_isAdmissible
  have hD : 2 * benchmarkParameters.G - 1 < benchmarkParameters.D := by
    simp only [benchmarkParameters_G, benchmarkParameters_D]; norm_num
  rw [ham3D_reactantMin_eq ha, ham3D_intermediateMin1_eq ha,
    ham3D_index1Saddle_eq ha hD (by norm_num) (by norm_num), ham3D_index2Saddle]
  simp only [benchmarkParameters_G, benchmarkParameters_D]
  norm_num

end

end

end Papers.arxiv_2108_02398
