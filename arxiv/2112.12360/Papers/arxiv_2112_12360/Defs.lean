module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, Ann S. Almgren, John B.
   Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan, "A Weighted State
   Redistribution Algorithm for Embedded Boundary Grids", arXiv:2112.12360,
   https://arxiv.org/abs/2112.12360, DOI: https://doi.org/10.1016/j.jcp.2022.111305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Embedded Boundary Cut-Cell Grids and Weighted State Redistribution Operators

This module formalizes the geometric setup, preprocessing quantities, and postprocessing
operators for both the three-dimensional State Redistribution (SRD) algorithm and the
Weighted State Redistribution (WSRD) algorithm on embedded boundary cut-cell grids.

## Main declarations

- `CutCellGrid`: active fluid cut-cell mesh with positive cell volumes `V`, cell centroids,
  target volume `V_target`, and merging neighborhoods `M` satisfying self-membership and the
  minimum neighborhood volume threshold `V_target ≤ ∑ j ∈ M i, V j`.
- `puncturedNbhd`, `overlapSet`, `puncturedOverlapSet`, `overlapCount`: neighborhood combinatorics
  `M⁻`, `W`, `W⁻`, and overlap counts `N`.
- `VhatOrig`, `centroidHatOrig`, `provisionalUpdate`, `QhatOrig`, `qRecon`, `updateOrig`:
  three-dimensional original SRD preprocessing and postprocessing operators.
- `beta`, `alpha`, `VhatWght`, `centroidHatWght`, `QhatWght`, `updateWght`: weighted SRD blend
  weights and preprocessing/postprocessing operators.
- `beta_nonneg`, `beta_le_one`, `alpha_ge_inv_overlapCount`, `alpha_nonneg`, `alpha_le_one`:
  sharp bounds `0 ≤ α, β ≤ 1` for the weighted SRD weights.
- `VhatOrig_pos`, `VhatWght_pos`: strict positivity of weighted neighborhood volumes.

## Source correspondence

- `eb.tex` (`sec:prelim`): active fluid cells, volumes, centroids.
- `srd.tex` (`sec:srdAlg`, `eqn:voldef`, `eqn:centroiddef`,
  `eq:eb_update`, `eqn:qhat`, `eq:qrecon`, `eqn:final_update_linear2`): 3D SRD algorithm.
- `alpha.tex` (`sec:alphabeta`, `eqn:beta`, `eqn:alpha`,
  `eqn:nbhd_alpha`, `eqn:qhat_alpha`, `eqn:final_update_alpha`): weighted SRD weights and bounds.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for a minor index-order typo in the
verbal description of matrix entries in `alpha.tex:103`.
-/

public section

namespace Papers.arxiv_2112_12360

/-- Target neighborhood volume `V_target = Δx * Δy * Δz / 2` for Cartesian mesh widths
`(Δx, Δy, Δz)`. -/
noncomputable def targetVolume (dx dy dz : ℝ) : ℝ :=
  dx * dy * dz / 2

theorem targetVolume_def (dx dy dz : ℝ) :
    targetVolume dx dy dz = dx * dy * dz / 2 := by
  unfold targetVolume; rfl

theorem targetVolume_pos {dx dy dz : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    0 < targetVolume dx dy dz := by
  unfold targetVolume
  positivity

/-- An embedded boundary active fluid-cell grid indexed by `ι`, recording cell volumes `V`,
cell centroids in `ℝ³`, target merging volume `targetVol`, and merging neighborhoods `nbhd`
such that every active cell lies in its own neighborhood and every neighborhood achieves at
least the target volume. -/
structure CutCellGrid (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Active fluid volume `V_i > 0` of cell `i`. -/
  vol : ι → ℝ
  /-- Every active fluid cell has strictly positive volume. -/
  vol_pos : ∀ i, 0 < vol i
  /-- Cell centroid `(x_i, y_i, z_i)` in `ℝ³`. -/
  centroid : ι → Fin 3 → ℝ
  /-- Target volume threshold `V_target > 0`. -/
  targetVol : ℝ
  /-- Target volume threshold is strictly positive. -/
  targetVol_pos : 0 < targetVol
  /-- Merging neighborhood `M_i` of active fluid cells associated with cell `i`. -/
  nbhd : ι → Finset ι
  /-- Every active cell belongs to its own merging neighborhood (`i ∈ M_i`). -/
  self_mem_nbhd : ∀ i, i ∈ nbhd i
  /-- Each merging neighborhood has total cell volume at least `targetVol`. -/
  nbhd_vol_ge : ∀ i, targetVol ≤ ∑ j ∈ nbhd i, vol j

section Punctured

variable {ι : Type*} [DecidableEq ι]

/-- Punctured merging neighborhood `M⁻_i = M_i \ {i}`. -/
def puncturedNbhd (M : ι → Finset ι) (i : ι) : Finset ι :=
  (M i).erase i

theorem puncturedNbhd_def (M : ι → Finset ι) (i : ι) :
    puncturedNbhd M i = (M i).erase i := by
  unfold puncturedNbhd; rfl

@[simp]
theorem mem_puncturedNbhd {M : ι → Finset ι} {i j : ι} :
    j ∈ puncturedNbhd M i ↔ j ≠ i ∧ j ∈ M i :=
  Finset.mem_erase

theorem sum_nbhd_eq_vol_add_punctured {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    (V : ι → ℝ) (i : ι) :
    ∑ j ∈ M i, V j = V i + ∑ j ∈ puncturedNbhd M i, V j := by
  rw [puncturedNbhd, Finset.add_sum_erase _ _ (hself i)]

end Punctured

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set `W_i = {r | i ∈ M_r}` of neighborhood indices containing cell `i`. -/
def overlapSet (M : ι → Finset ι) (i : ι) : Finset ι :=
  Finset.univ.filter (fun r => i ∈ M r)

theorem overlapSet_def (M : ι → Finset ι) (i : ι) :
    overlapSet M i = Finset.univ.filter (fun r => i ∈ M r) := by
  unfold overlapSet; rfl

@[simp]
theorem mem_overlapSet {M : ι → Finset ι} {i r : ι} :
    r ∈ overlapSet M i ↔ i ∈ M r := by
  simp [overlapSet]

/-- Punctured overlap set `W⁻_i = W_i \ {i}`. -/
def puncturedOverlapSet (M : ι → Finset ι) (i : ι) : Finset ι :=
  (overlapSet M i).erase i

theorem puncturedOverlapSet_def (M : ι → Finset ι) (i : ι) :
    puncturedOverlapSet M i = (overlapSet M i).erase i := by
  unfold puncturedOverlapSet; rfl

@[simp]
theorem mem_puncturedOverlapSet {M : ι → Finset ι} {i r : ι} :
    r ∈ puncturedOverlapSet M i ↔ r ≠ i ∧ i ∈ M r := by
  simp [puncturedOverlapSet]

theorem mem_puncturedOverlapSet_iff_mem_puncturedNbhd {M : ι → Finset ι} {i r : ι} :
    r ∈ puncturedOverlapSet M i ↔ i ∈ puncturedNbhd M r := by
  simp only [mem_puncturedOverlapSet, mem_puncturedNbhd]
  exact ⟨fun ⟨hri, hir⟩ => ⟨hri.symm, hir⟩, fun ⟨hir_ne, hir⟩ => ⟨hir_ne.symm, hir⟩⟩

/-- Overlap count `N_i = |W_i|`, the number of merging neighborhoods containing cell `i`. -/
def overlapCount (M : ι → Finset ι) (i : ι) : ℕ :=
  (overlapSet M i).card

theorem overlapCount_def (M : ι → Finset ι) (i : ι) :
    overlapCount M i = (overlapSet M i).card := by
  unfold overlapCount; rfl

theorem self_mem_overlapSet {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (i : ι) :
    i ∈ overlapSet M i :=
  mem_overlapSet.mpr (hself i)

theorem one_le_overlapCount {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (i : ι) :
    1 ≤ overlapCount M i :=
  Finset.one_le_card.mpr ⟨i, self_mem_overlapSet hself i⟩

theorem overlapCount_pos {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (i : ι) :
    0 < (overlapCount M i : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_overlapCount hself i)

theorem overlapCount_ne_zero {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (i : ι) :
    (overlapCount M i : ℝ) ≠ 0 :=
  ne_of_gt (overlapCount_pos hself i)

theorem card_puncturedOverlapSet {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (i : ι) :
    (puncturedOverlapSet M i).card = overlapCount M i - 1 := by
  rw [puncturedOverlapSet, overlapCount, Finset.card_erase_of_mem (self_mem_overlapSet hself i)]

end Combinatorics

section Reconstruction

/-- Provisional finite-volume update `Û_i = U^n_i - (Δt / V_i) * netFlux_i`. -/
noncomputable def provisionalUpdate (uCurr dt volCell netFlux : ℝ) : ℝ :=
  uCurr - (dt / volCell) * netFlux

theorem provisionalUpdate_def (uCurr dt volCell netFlux : ℝ) :
    provisionalUpdate uCurr dt volCell netFlux = uCurr - (dt / volCell) * netFlux := by
  unfold provisionalUpdate; rfl

/-- Reconstructed linear polynomial `q̂_r(x, y, z) = Q̂_r + σ_r · (x - x̂_r)` on merging
neighborhood `r`. -/
noncomputable def qRecon {ι : Type*} (Qhat : ι → ℝ) (centroidHat σ : ι → Fin 3 → ℝ)
    (r : ι) (x : Fin 3 → ℝ) : ℝ :=
  Qhat r + ∑ d : Fin 3, σ r d * (x d - centroidHat r d)

theorem qRecon_def {ι : Type*} (Qhat : ι → ℝ) (centroidHat σ : ι → Fin 3 → ℝ)
    (r : ι) (x : Fin 3 → ℝ) :
    qRecon Qhat centroidHat σ r x =
      Qhat r + ∑ d : Fin 3, σ r d * (x d - centroidHat r d) := by
  unfold qRecon; rfl

end Reconstruction

section OriginalSRD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted neighborhood volume `V̂_i = ∑_{j ∈ M_i} V_j / N_j` in the original 3D SRD
algorithm. -/
noncomputable def VhatOrig (M : ι → Finset ι) (V : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ M i, V j / (overlapCount M j : ℝ)

theorem VhatOrig_def (M : ι → Finset ι) (V : ι → ℝ) (i : ι) :
    VhatOrig M V i = ∑ j ∈ M i, V j / (overlapCount M j : ℝ) := by
  unfold VhatOrig; rfl

theorem VhatOrig_pos {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    {V : ι → ℝ} (hV : ∀ i, 0 < V i) (i : ι) :
    0 < VhatOrig M V i := by
  unfold VhatOrig
  refine Finset.sum_pos' (fun j _ => div_nonneg (le_of_lt (hV j)) (Nat.cast_nonneg _)) ?_
  exact ⟨i, hself i, div_pos (hV i) (overlapCount_pos hself i)⟩

/-- Weighted neighborhood centroid `(x̂_i, ŷ_i, ẑ_i)` in the original 3D SRD algorithm. -/
noncomputable def centroidHatOrig (M : ι → Finset ι) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ)
    (i : ι) (d : Fin 3) : ℝ :=
  (∑ j ∈ M i, (V j / (overlapCount M j : ℝ)) * centroid j d) / VhatOrig M V i

theorem centroidHatOrig_def (M : ι → Finset ι) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ)
    (i : ι) (d : Fin 3) :
    centroidHatOrig M V centroid i d =
      (∑ j ∈ M i, (V j / (overlapCount M j : ℝ)) * centroid j d) / VhatOrig M V i := by
  unfold centroidHatOrig; rfl

/-- Weighted neighborhood solution average `Q̂_i` in the original 3D SRD algorithm. -/
noncomputable def QhatOrig (M : ι → Finset ι) (V Uhat : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ M i, (V j / (overlapCount M j : ℝ)) * Uhat j) / VhatOrig M V i

theorem QhatOrig_def (M : ι → Finset ι) (V Uhat : ι → ℝ) (i : ι) :
    QhatOrig M V Uhat i =
      (∑ j ∈ M i, (V j / (overlapCount M j : ℝ)) * Uhat j) / VhatOrig M V i := by
  unfold QhatOrig; rfl

/-- Final redistributed cell update `U^{n+1}_i = (1 / N_i) ∑_{r ∈ W_i} q̂_r(x_i, y_i, z_i)` in
the original 3D SRD algorithm. -/
noncomputable def updateOrig (M : ι → Finset ι) (Qhat : ι → ℝ)
    (centroidHat centroid σ : ι → Fin 3 → ℝ) (i : ι) : ℝ :=
  (∑ r ∈ overlapSet M i, qRecon Qhat centroidHat σ r (centroid i)) / (overlapCount M i : ℝ)

theorem updateOrig_def (M : ι → Finset ι) (Qhat : ι → ℝ)
    (centroidHat centroid σ : ι → Fin 3 → ℝ) (i : ι) :
    updateOrig M Qhat centroidHat centroid σ i =
      (∑ r ∈ overlapSet M i, qRecon Qhat centroidHat σ r (centroid i)) /
        (overlapCount M i : ℝ) := by
  unfold updateOrig; rfl

end OriginalSRD

section BetaBounds

variable {ι : Type*} [DecidableEq ι]

/-- Neighborhood blend weight `β_i` for weighted SRD: `0` when `V_i ≥ V_target`, and
`(V_target - V_i) / ∑_{j ∈ M⁻_i} V_j` when `V_i < V_target`. -/
noncomputable def beta (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) : ℝ :=
  if V i < vTarget then (vTarget - V i) / ∑ j ∈ puncturedNbhd M i, V j else 0

theorem beta_def (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) :
    beta vTarget M V i =
      if V i < vTarget then (vTarget - V i) / ∑ j ∈ puncturedNbhd M i, V j else 0 := by
  unfold beta; rfl

theorem beta_eq_zero_of_ge {vTarget : ℝ} {M : ι → Finset ι} {V : ι → ℝ} {i : ι}
    (h : vTarget ≤ V i) :
    beta vTarget M V i = 0 := by
  simp [beta, not_lt.mpr h]

theorem beta_nonneg {vTarget : ℝ} {M : ι → Finset ι} {V : ι → ℝ}
    (hV : ∀ j, 0 < V j) (i : ι) :
    0 ≤ beta vTarget M V i := by
  unfold beta
  split_ifs with hlt
  · refine div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) ?_
    exact Finset.sum_nonneg (fun j _ => le_of_lt (hV j))
  · exact le_rfl

theorem beta_le_one {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ j, j ∈ M j)
    {V : ι → ℝ} (hvol : ∀ j, vTarget ≤ ∑ k ∈ M j, V k) (i : ι) :
    beta vTarget M V i ≤ 1 := by
  unfold beta
  split_ifs with hlt
  · have hsum_ge : vTarget ≤ V i + ∑ j ∈ puncturedNbhd M i, V j := by
      rw [← sum_nbhd_eq_vol_add_punctured hself]
      exact hvol i
    have hdiff_le : vTarget - V i ≤ ∑ j ∈ puncturedNbhd M i, V j := by linarith
    have hnum_pos : 0 < vTarget - V i := sub_pos.mpr hlt
    have hden_pos : 0 < ∑ j ∈ puncturedNbhd M i, V j := lt_of_lt_of_le hnum_pos hdiff_le
    exact (div_le_one hden_pos).mpr hdiff_le
  · exact zero_le_one

end BetaBounds

section WeightedSRD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Self-retention weight `α_i = 1 - (1 / N_i) ∑_{r ∈ W⁻_i} β_r` for weighted SRD. -/
noncomputable def alpha (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) : ℝ :=
  1 - (∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r) / (overlapCount M i : ℝ)

theorem alpha_def (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) :
    alpha vTarget M V i =
      1 - (∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r) / (overlapCount M i : ℝ) := by
  unfold alpha; rfl

theorem alpha_le_one {vTarget : ℝ} {M : ι → Finset ι}
    {V : ι → ℝ} (hV : ∀ j, 0 < V j) (i : ι) :
    alpha vTarget M V i ≤ 1 := by
  unfold alpha
  have hsum_nonneg : 0 ≤ ∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r :=
    Finset.sum_nonneg (fun r _ => beta_nonneg hV r)
  have hdiv_nonneg :
      0 ≤ (∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r) / (overlapCount M i : ℝ) :=
    div_nonneg hsum_nonneg (Nat.cast_nonneg _)
  linarith

theorem alpha_ge_inv_overlapCount {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ j, j ∈ M j)
    {V : ι → ℝ} (hvol : ∀ j, vTarget ≤ ∑ k ∈ M j, V k) (i : ι) :
    (1 : ℝ) / (overlapCount M i : ℝ) ≤ alpha vTarget M V i := by
  unfold alpha
  have hN1 : 1 ≤ overlapCount M i := one_le_overlapCount hself i
  have hNpos : 0 < (overlapCount M i : ℝ) := overlapCount_pos hself i
  have hsum_le : ∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r ≤
      ((puncturedOverlapSet M i).card : ℝ) := by
    calc
      ∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r ≤
          ∑ _r ∈ puncturedOverlapSet M i, (1 : ℝ) :=
        Finset.sum_le_sum (fun r _ => beta_le_one hself hvol r)
      _ = ((puncturedOverlapSet M i).card : ℝ) := by simp
  have hcard : ((puncturedOverlapSet M i).card : ℝ) = (overlapCount M i : ℝ) - 1 := by
    rw [card_puncturedOverlapSet hself i, Nat.cast_sub hN1, Nat.cast_one]
  rw [hcard] at hsum_le
  have hdiv : (∑ r ∈ puncturedOverlapSet M i, beta vTarget M V r) / (overlapCount M i : ℝ) ≤
      ((overlapCount M i : ℝ) - 1) / (overlapCount M i : ℝ) :=
    div_le_div_of_nonneg_right hsum_le (le_of_lt hNpos)
  have hsplit : ((overlapCount M i : ℝ) - 1) / (overlapCount M i : ℝ) =
      1 - 1 / (overlapCount M i : ℝ) := by
    rw [sub_div, div_self (ne_of_gt hNpos)]
  linarith

theorem alpha_pos {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ j, j ∈ M j)
    {V : ι → ℝ} (hvol : ∀ j, vTarget ≤ ∑ k ∈ M j, V k) (i : ι) :
    0 < alpha vTarget M V i :=
  lt_of_lt_of_le (div_pos zero_lt_one (overlapCount_pos hself i))
    (alpha_ge_inv_overlapCount hself hvol i)

theorem alpha_nonneg {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ j, j ∈ M j)
    {V : ι → ℝ} (hvol : ∀ j, vTarget ≤ ∑ k ∈ M j, V k) (i : ι) :
    0 ≤ alpha vTarget M V i :=
  le_of_lt (alpha_pos hself hvol i)

/-- Weighted neighborhood volume `V̂_i = α_i V_i + β_i ∑_{j ∈ M⁻_i} V_j / N_j` in weighted
SRD. -/
noncomputable def VhatWght (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) : ℝ :=
  alpha vTarget M V i * V i +
    beta vTarget M V i * ∑ j ∈ puncturedNbhd M i, V j / (overlapCount M j : ℝ)

theorem VhatWght_def (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i : ι) :
    VhatWght vTarget M V i =
      alpha vTarget M V i * V i +
        beta vTarget M V i * ∑ j ∈ puncturedNbhd M i, V j / (overlapCount M j : ℝ) := by
  unfold VhatWght; rfl

theorem VhatWght_pos {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ j, j ∈ M j)
    {V : ι → ℝ} (hV : ∀ j, 0 < V j) (hvol : ∀ j, vTarget ≤ ∑ k ∈ M j, V k) (i : ι) :
    0 < VhatWght vTarget M V i := by
  unfold VhatWght
  have h1 : 0 < alpha vTarget M V i * V i :=
    mul_pos (alpha_pos hself hvol i) (hV i)
  have h2 : 0 ≤ beta vTarget M V i * ∑ j ∈ puncturedNbhd M i, V j / (overlapCount M j : ℝ) := by
    refine mul_nonneg (beta_nonneg hV i) ?_
    exact Finset.sum_nonneg (fun j _ => div_nonneg (le_of_lt (hV j)) (Nat.cast_nonneg _))
  linarith

/-- Weighted neighborhood centroid `(x̂_i, ŷ_i, ẑ_i)` in weighted SRD. -/
noncomputable def centroidHatWght (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (centroid : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) : ℝ :=
  (alpha vTarget M V i * V i * centroid i d +
    beta vTarget M V i * ∑ j ∈ puncturedNbhd M i,
      (V j / (overlapCount M j : ℝ)) * centroid j d) / VhatWght vTarget M V i

theorem centroidHatWght_def (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (centroid : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) :
    centroidHatWght vTarget M V centroid i d =
      (alpha vTarget M V i * V i * centroid i d +
        beta vTarget M V i * ∑ j ∈ puncturedNbhd M i,
          (V j / (overlapCount M j : ℝ)) * centroid j d) / VhatWght vTarget M V i := by
  unfold centroidHatWght; rfl

/-- Weighted neighborhood solution average `Q̂_i` in weighted SRD. -/
noncomputable def QhatWght (vTarget : ℝ) (M : ι → Finset ι) (V Uhat : ι → ℝ) (i : ι) : ℝ :=
  (alpha vTarget M V i * V i * Uhat i +
    beta vTarget M V i * ∑ j ∈ puncturedNbhd M i,
      (V j / (overlapCount M j : ℝ)) * Uhat j) / VhatWght vTarget M V i

theorem QhatWght_def (vTarget : ℝ) (M : ι → Finset ι) (V Uhat : ι → ℝ) (i : ι) :
    QhatWght vTarget M V Uhat i =
      (alpha vTarget M V i * V i * Uhat i +
        beta vTarget M V i * ∑ j ∈ puncturedNbhd M i,
          (V j / (overlapCount M j : ℝ)) * Uhat j) / VhatWght vTarget M V i := by
  unfold QhatWght; rfl

/-- Final redistributed cell update `U^{n+1}_i` in weighted SRD. -/
noncomputable def updateWght (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (Qhat : ι → ℝ) (centroidHat centroid σ : ι → Fin 3 → ℝ) (i : ι) : ℝ :=
  alpha vTarget M V i * qRecon Qhat centroidHat σ i (centroid i) +
    (∑ r ∈ puncturedOverlapSet M i,
      beta vTarget M V r * qRecon Qhat centroidHat σ r (centroid i)) / (overlapCount M i : ℝ)

theorem updateWght_def (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (Qhat : ι → ℝ) (centroidHat centroid σ : ι → Fin 3 → ℝ) (i : ι) :
    updateWght vTarget M V Qhat centroidHat centroid σ i =
      alpha vTarget M V i * qRecon Qhat centroidHat σ i (centroid i) +
        (∑ r ∈ puncturedOverlapSet M i,
          beta vTarget M V r * qRecon Qhat centroidHat σ r (centroid i)) /
          (overlapCount M i : ℝ) := by
  unfold updateWght; rfl

end WeightedSRD

end Papers.arxiv_2112_12360
