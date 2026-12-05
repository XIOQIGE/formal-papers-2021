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

public import Papers.arxiv_2103_02726.ContinuousMLQD
public import Papers.arxiv_2103_02726.PODRemainder
public import Papers.arxiv_2103_02726.StepCharacteristic

/-!
# End-to-End MLQD Scheme, Error Bounds, and Storage Analysis

Formalization of the end-to-end multilevel quasidiffusion (MLQD) discretization, coupled MBE-SC
sweep bounds, discrete $\ell^\infty$ relative error metrics, Fleck–Cummings constitutive laws, and
between-step storage analysis from Dmitriy Y. Anistratov and Joseph M. Coale,
*Implicit Methods with Reduced Memory for Thermal Radiative Transfer*, `arXiv:2103.02726v1`:

1. **Discrete Finite-Volume Multigroup and Grey LOQD + MEB (Sec. 2.1)**: `fvCellDiv`,
   `SatisfiesFVMultigroupLOQDEnergy`, `SatisfiesFVGreyLOQDEnergy`, `SatisfiesFVGreyMEB`, algebraic
   consistency of multigroup and grey LOQD discretizations, exact global slab total energy
   conservation, and the quadrature bridge from `SatisfiesSCBalance`.
2. **Coupled MBE-SC Sweep and POD-I / POD-RT Error Bounds (Secs. 2.2, 3.1, 3.2, 4)**:
   `mbeSCSlabSweepAvg` and `mbeSCSlabSweepEdge` uniting `scSlabSweepRight` and `scSlabSweepLeft`,
   full-slab $\ell^\infty$ contraction bounds under `podRankTrunc` (POD-I) and
   `podRemainderApproxMatrix` (POD-RT), full-rank BE-SC and Eddington recovery, and exact
   zero-error recovery at rank `5 ≤ r` on the 8-point double-$S_4$ quadrature set for POD-RT.
3. **Discrete $\ell^\infty$ Relative Error Metrics (Sec. 4, Figs. 1–6)**: `gridLInfNorm`,
   `relLInfError`, `errorRatio`, `groupEnergyOfSweep`, intensity and energy density bounds, and
   exact vanishing at full rank and at double-$S_4$ POD-RT rank `r ≥ 5`.
4. **Fleck–Cummings Setup, MLQD Storage, and Table 1 (Sec. 4)**: `fleckCummingsOpacity`,
   `fleckCummingsHeatCapacity`, `fleckCummingsEnergyDensity`, total storage formulas
   (`mlqdBESCStorage`, `mlqdPODIStorage`, `mlqdPODRTStorage`) and percentage reductions,
   `D = 17218`, storage-saving rank thresholds (`r < 8` for POD-I, `r ≤ 5` for POD-RT),
   1-decimal verification of all 14 entries of Table 1, and a joint Fleck–Cummings witness on
   `(G = 17, J = 100, M = 8)`.

## Main declarations

* `fvCellDiv`, `SatisfiesFVMultigroupLOQDEnergy`, `SatisfiesFVGreyLOQDEnergy`,
  `SatisfiesFVGreyMEB`, `satisfiesFVGreyLOQDEnergy_of_multigroup`,
  `fvGlobalTotalEnergyConservation_of_grey`, `satisfiesFVMultigroupLOQDEnergy_of_scBalance`.
* `mbeSCSlabSweepAvg`, `mbeSCSlabSweepEdge`, `mbeSCSlabSweepAvg_contraction`,
  `mbeSCSlabSweepAvg_podI_sub_le`, `mbeSCSlabSweepAvg_podI_eq_of_ge`,
  `mbeSCSlabSweepAvg_podRT_sub_le`, `mbeSCSlabSweepAvg_podRT_eq_of_ge`,
  `mbeSCSlabSweepAvg_podRT_doubleS4_sub_le`, `mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le`.
* `gridLInfNorm`, `relLInfError`, `errorRatio`, `groupEnergyOfSweep`,
  `relLInfError_mbeSCSlabSweepAvg_podI_le`, `relLInfError_mbeSCSlabSweepAvg_podI_eq_zero`,
  `relLInfError_groupEnergy_podI_le`, `relLInfError_mbeSCSlabSweepAvg_podRT_le`,
  `relLInfError_mbeSCSlabSweepAvg_podRT_eq_zero`, `relLInfError_groupEnergy_podRT_le`,
  `relLInfError_mbeSCSlabSweepAvg_podRT_doubleS4_eq_zero`.
* `fleckCummingsOpacity`, `fleckCummingsHeatCapacity`, `fleckCummingsEnergyDensity`,
  `mlqdBESCStorage`, `mlqdPODIStorage`, `mlqdPODRTStorage`, `mlqdPODIReductionPct`,
  `mlqdPODRTReductionPct`, `mlqdBESCStorage_fleckCummings`,
  `mlqdPODIStorage_lt_fleckCummings_iff`, `mlqdPODRTStorage_lt_fleckCummings_iff`,
  `table1_fleckCummings_reduction_bounds`, `fleckCummings_mlqd_witness`.

## Source correspondence

* `IMRM-for-TRT-preprint-arXiv.tex` (`arXiv:2103.02726v1`):
  - Sec. 2.1 (`\eqref{mloqd}`, `\eqref{f}`, `\eqref{gloqd}`, `\eqref{meb-grey}`, lines 346–380):
    `fvCellDiv`, `SatisfiesFVMultigroupLOQDEnergy`, `SatisfiesFVGreyLOQDEnergy`,
    `SatisfiesFVGreyMEB`, `satisfiesFVGreyLOQDEnergy_of_multigroup`,
    `fvGlobalTotalEnergyConservation_of_grey`.
  - Secs. 2.2, 3.1, 3.2, 4 (`\eqref{mbe-sc}`, `\eqref{POD-I}`, `\eqref{POD-delta-I}`, lines
    386–515, 569–574): `mbeSCSlabSweepAvg`, `mbeSCSlabSweepEdge`,
    `mbeSCSlabSweepAvg_podI_sub_le`, `mbeSCSlabSweepAvg_podI_eq_of_ge`,
    `mbeSCSlabSweepAvg_podRT_sub_le`, `mbeSCSlabSweepAvg_podRT_eq_of_ge`,
    `mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le`.
  - Sec. 4 (lines 520–615, `\label{data-POD}`): `fleckCummingsOpacity`,
    `fleckCummingsHeatCapacity`, `fleckCummingsEnergyDensity`, `gridLInfNorm`, `relLInfError`,
    `errorRatio`, `mlqdBESCStorage`, `mlqdPODIStorage`, `mlqdPODRTStorage`,
    `mlqdPODIReductionPct`, `mlqdPODRTReductionPct`, `mlqdBESCStorage_fleckCummings`,
    `mlqdPODIStorage_lt_fleckCummings_iff`, `mlqdPODRTStorage_lt_fleckCummings_iff`,
    `table1_fleckCummings_reduction_bounds`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_02726

/-! ### 1. Discrete Finite-Volume Multigroup and Grey LOQD + MEB Equations (Sec. 2.1) -/

section DiscreteFVLOQD

/-- Cell-centered 1D finite-volume divergence `(F_edge j.succ - F_edge j.castSucc) / Δx j`
on cell `j : Fin J`. -/
noncomputable def fvCellDiv {J : ℕ} (Δx : Fin J → ℝ) (F_edge : Fin (J + 1) → ℝ)
    (j : Fin J) : ℝ :=
  (F_edge j.succ - F_edge j.castSucc) / Δx j

/-- Unfolding identity for `Papers.«arxiv-2103.02726».fvCellDiv`. -/
theorem fvCellDiv_def {J : ℕ} (Δx : Fin J → ℝ) (F_edge : Fin (J + 1) → ℝ) :
    fvCellDiv Δx F_edge = fun j ↦ (F_edge j.succ - F_edge j.castSucc) / Δx j := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».fvCellDiv`. -/
@[simp, grind =]
theorem fvCellDiv_apply {J : ℕ} (Δx : Fin J → ℝ) (F_edge : Fin (J + 1) → ℝ) (j : Fin J) :
    fvCellDiv Δx F_edge j = (F_edge j.succ - F_edge j.castSucc) / Δx j := rfl

/-- Multiplying the cell-centered finite-volume divergence by nonzero cell width `Δx j` recovers
the face-flux difference `F_edge j.succ - F_edge j.castSucc`. -/
theorem fvCellDiv_mul_dx {J : ℕ} {Δx : Fin J → ℝ} (F_edge : Fin (J + 1) → ℝ) {j : Fin J}
    (hΔx : Δx j ≠ 0) :
    Δx j * fvCellDiv Δx F_edge j = F_edge j.succ - F_edge j.castSucc := by
  rw [fvCellDiv_apply, mul_div_cancel₀ _ hΔx]

/-- Additivity of the finite-volume divergence across photon frequency groups. -/
theorem fvCellDiv_sum {G J : ℕ} (Δx : Fin J → ℝ) (F_edge : Fin G → Fin (J + 1) → ℝ)
    (j : Fin J) :
    ∑ g : Fin G, fvCellDiv Δx (F_edge g) j =
      fvCellDiv Δx (fun k ↦ ∑ g : Fin G, F_edge g k) j := by
  simp only [fvCellDiv_apply, ← Finset.sum_div, Finset.sum_sub_distrib]

private lemma sum_fin_succ_sub_castSucc_fv :
    ∀ {J : ℕ} (f : Fin (J + 1) → ℝ),
      ∑ j : Fin J, (f j.succ - f j.castSucc) = f (Fin.last J) - f 0
  | 0, _ => by simp
  | J + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have hsub := sum_fin_succ_sub_castSucc_fv (fun k : Fin (J + 1) ↦ f k.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hsub
      have hlast : (Fin.last J).succ = Fin.last (J + 1) := rfl
      rw [hlast]
      linarith

/-- Telescoping of the width-weighted finite-volume divergence across all cells `j : Fin J` into
the slab boundary flux difference `F_edge (Fin.last J) - F_edge 0`. -/
theorem sum_dx_mul_fvCellDiv {J : ℕ} {Δx : Fin J → ℝ} (F_edge : Fin (J + 1) → ℝ)
    (hΔx : ∀ j, Δx j ≠ 0) :
    ∑ j : Fin J, Δx j * fvCellDiv Δx F_edge j = F_edge (Fin.last J) - F_edge 0 := by
  have hcongr :
      ∑ j : Fin J, Δx j * fvCellDiv Δx F_edge j =
        ∑ j : Fin J, (F_edge j.succ - F_edge j.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ fvCellDiv_mul_dx F_edge (hΔx j)
  rw [hcongr, sum_fin_succ_sub_castSucc_fv]

/-- Discrete BE-FV multigroup LOQD energy balance for group `g` on spatial cell `j`:
`(1 / Δt) * (E_curr g j - E_prev g j) + fvCellDiv Δx (F_edge g) j + c * κ g j * E_curr g j =`
`2 * Q g j`. -/
def SatisfiesFVMultigroupLOQDEnergy {G J : ℕ} (c Δt : ℝ) (Δx : Fin J → ℝ)
    (E_curr E_prev : Fin G → Fin J → ℝ) (F_edge : Fin G → Fin (J + 1) → ℝ)
    (κ Q : Fin G → Fin J → ℝ) (g : Fin G) (j : Fin J) : Prop :=
  (1 / Δt) * (E_curr g j - E_prev g j) + fvCellDiv Δx (F_edge g) j +
      c * κ g j * E_curr g j = 2 * Q g j

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesFVMultigroupLOQDEnergy`. -/
theorem satisfiesFVMultigroupLOQDEnergy_def {G J : ℕ} (c Δt : ℝ) (Δx : Fin J → ℝ)
    (E_curr E_prev : Fin G → Fin J → ℝ) (F_edge : Fin G → Fin (J + 1) → ℝ)
    (κ Q : Fin G → Fin J → ℝ) (g : Fin G) (j : Fin J) :
    SatisfiesFVMultigroupLOQDEnergy c Δt Δx E_curr E_prev F_edge κ Q g j =
      ((1 / Δt) * (E_curr g j - E_prev g j) + fvCellDiv Δx (F_edge g) j +
        c * κ g j * E_curr g j = 2 * Q g j) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesFVMultigroupLOQDEnergy`. -/
@[simp, grind =]
theorem satisfiesFVMultigroupLOQDEnergy_iff {G J : ℕ} (c Δt : ℝ) (Δx : Fin J → ℝ)
    (E_curr E_prev : Fin G → Fin J → ℝ) (F_edge : Fin G → Fin (J + 1) → ℝ)
    (κ Q : Fin G → Fin J → ℝ) (g : Fin G) (j : Fin J) :
    SatisfiesFVMultigroupLOQDEnergy c Δt Δx E_curr E_prev F_edge κ Q g j ↔
      (1 / Δt) * (E_curr g j - E_prev g j) + fvCellDiv Δx (F_edge g) j +
        c * κ g j * E_curr g j = 2 * Q g j := Iff.rfl

/-- Discrete BE-FV effective grey LOQD energy balance on spatial cell `j`:
`(1 / Δt) * (E_tot_curr j - E_tot_prev j) + fvCellDiv Δx F_tot_edge j +`
`c * κ̄_E * E_tot_curr j = c * κ̄_B * a_R * (T_curr j) ^ 4`. -/
noncomputable def SatisfiesFVGreyLOQDEnergy {G J : ℕ} (c Δt a_R : ℝ) (Δx : Fin J → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr E_tot_prev : Fin J → ℝ)
    (F_tot_edge : Fin (J + 1) → ℝ) (κ B : Fin G → Fin J → ℝ)
    (T_curr : Fin J → ℝ) (j : Fin J) : Prop :=
  (1 / Δt) * (E_tot_curr j - E_tot_prev j) + fvCellDiv Δx F_tot_edge j +
      c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j =
    c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesFVGreyLOQDEnergy`. -/
theorem satisfiesFVGreyLOQDEnergy_def {G J : ℕ} (c Δt a_R : ℝ) (Δx : Fin J → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr E_tot_prev : Fin J → ℝ)
    (F_tot_edge : Fin (J + 1) → ℝ) (κ B : Fin G → Fin J → ℝ)
    (T_curr : Fin J → ℝ) (j : Fin J) :
    SatisfiesFVGreyLOQDEnergy c Δt a_R Δx E_curr E_tot_curr E_tot_prev F_tot_edge κ B T_curr j =
      ((1 / Δt) * (E_tot_curr j - E_tot_prev j) + fvCellDiv Δx F_tot_edge j +
          c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j =
        c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesFVGreyLOQDEnergy`. -/
@[simp, grind =]
theorem satisfiesFVGreyLOQDEnergy_iff {G J : ℕ} (c Δt a_R : ℝ) (Δx : Fin J → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr E_tot_prev : Fin J → ℝ)
    (F_tot_edge : Fin (J + 1) → ℝ) (κ B : Fin G → Fin J → ℝ)
    (T_curr : Fin J → ℝ) (j : Fin J) :
    SatisfiesFVGreyLOQDEnergy c Δt a_R Δx E_curr E_tot_curr E_tot_prev F_tot_edge κ B T_curr j ↔
      (1 / Δt) * (E_tot_curr j - E_tot_prev j) + fvCellDiv Δx F_tot_edge j +
          c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j =
        c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4 := Iff.rfl

/-- Discrete backward-Euler grey material energy balance (MEB) equation on spatial cell `j`:
`(1 / Δt) * (ε (T_curr j) - ε (T_prev j)) =`
`c * (κ̄_E * E_tot_curr j - κ̄_B * a_R * (T_curr j) ^ 4)`. -/
noncomputable def SatisfiesFVGreyMEB {G J : ℕ} (c Δt a_R : ℝ) (ε : ℝ → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr : Fin J → ℝ)
    (κ B : Fin G → Fin J → ℝ) (T_curr T_prev : Fin J → ℝ) (j : Fin J) : Prop :=
  (1 / Δt) * (ε (T_curr j) - ε (T_prev j)) =
    c * (spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j -
      spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».SatisfiesFVGreyMEB`. -/
theorem satisfiesFVGreyMEB_def {G J : ℕ} (c Δt a_R : ℝ) (ε : ℝ → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr : Fin J → ℝ)
    (κ B : Fin G → Fin J → ℝ) (T_curr T_prev : Fin J → ℝ) (j : Fin J) :
    SatisfiesFVGreyMEB c Δt a_R ε E_curr E_tot_curr κ B T_curr T_prev j =
      ((1 / Δt) * (ε (T_curr j) - ε (T_prev j)) =
        c * (spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j -
          spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4)) := rfl

/-- Characterization of `Papers.«arxiv-2103.02726».SatisfiesFVGreyMEB`. -/
@[simp, grind =]
theorem satisfiesFVGreyMEB_iff {G J : ℕ} (c Δt a_R : ℝ) (ε : ℝ → ℝ)
    (E_curr : Fin G → Fin J → ℝ) (E_tot_curr : Fin J → ℝ)
    (κ B : Fin G → Fin J → ℝ) (T_curr T_prev : Fin J → ℝ) (j : Fin J) :
    SatisfiesFVGreyMEB c Δt a_R ε E_curr E_tot_curr κ B T_curr T_prev j ↔
      (1 / Δt) * (ε (T_curr j) - ε (T_prev j)) =
        c * (spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j -
          spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4) := Iff.rfl

/-- **Algebraic consistency of FV multigroup and grey LOQD energy equations**: summing
`SatisfiesFVMultigroupLOQDEnergy` over all photon groups `g : Fin G` with consistent total
energy densities, summed face fluxes, `Q g j = κ g j * B g j`, Planck normalization, and
nonvanishing spectral denominators yields `SatisfiesFVGreyLOQDEnergy`. -/
theorem satisfiesFVGreyLOQDEnergy_of_multigroup {G J : ℕ} {c Δt a_R : ℝ} {Δx : Fin J → ℝ}
    {E_curr E_prev : Fin G → Fin J → ℝ} {E_tot_curr E_tot_prev : Fin J → ℝ}
    {F_edge : Fin G → Fin (J + 1) → ℝ} {F_tot_edge : Fin (J + 1) → ℝ}
    {κ B Q : Fin G → Fin J → ℝ} {T_curr : Fin J → ℝ} {j : Fin J}
    (hMLOQD : ∀ g : Fin G,
      SatisfiesFVMultigroupLOQDEnergy c Δt Δx E_curr E_prev F_edge κ Q g j)
    (hE_curr : E_tot_curr j = ∑ g : Fin G, E_curr g j)
    (hE_prev : E_tot_prev j = ∑ g : Fin G, E_prev g j)
    (hF : ∀ k : Fin (J + 1), F_tot_edge k = ∑ g : Fin G, F_edge g k)
    (hQ : ∀ g : Fin G, Q g j = κ g j * B g j)
    (hPlanck : 2 * ∑ g : Fin G, B g j = c * a_R * (T_curr j) ^ 4)
    (hE : ∑ g : Fin G, E_curr g j ≠ 0) (hB : ∑ g : Fin G, B g j ≠ 0) :
    SatisfiesFVGreyLOQDEnergy c Δt a_R Δx E_curr E_tot_curr E_tot_prev F_tot_edge κ B T_curr j := by
  rw [satisfiesFVGreyLOQDEnergy_iff]
  have hSum :
      ∑ g : Fin G, ((1 / Δt) * (E_curr g j - E_prev g j) + fvCellDiv Δx (F_edge g) j +
          c * κ g j * E_curr g j) =
        ∑ g : Fin G, 2 * Q g j :=
    Finset.sum_congr rfl fun g _ ↦ (satisfiesFVMultigroupLOQDEnergy_iff ..).mp (hMLOQD g)
  have hTime :
      ∑ g : Fin G, (1 / Δt) * (E_curr g j - E_prev g j) =
        (1 / Δt) * (E_tot_curr j - E_tot_prev j) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hE_curr, hE_prev]
  have hDiv : ∑ g : Fin G, fvCellDiv Δx (F_edge g) j = fvCellDiv Δx F_tot_edge j := by
    rw [fvCellDiv_sum]
    simp_rw [fvCellDiv_apply, hF]
  have hAbs :
      ∑ g : Fin G, c * κ g j * E_curr g j =
        c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j := by
    calc
      ∑ g : Fin G, c * κ g j * E_curr g j
          = c * ∑ g : Fin G, κ g j * E_curr g j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ = c * (spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * ∑ g : Fin G, E_curr g j) := by
          rw [spectrumAvg_mul_sum _ _ hE]
      _ = c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ E_curr g j) * E_tot_curr j := by
          rw [hE_curr, mul_assoc]
  have hEm :
      ∑ g : Fin G, 2 * Q g j =
        c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4 := by
    calc
      ∑ g : Fin G, 2 * Q g j = 2 * ∑ g : Fin G, κ g j * B g j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [hQ g]
      _ = (spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * ∑ g : Fin G, B g j) * 2 := by
          rw [spectrumAvg_mul_sum _ _ hB]; ring
      _ = spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * (2 * ∑ g : Fin G, B g j) := by ring
      _ = spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * (c * a_R * (T_curr j) ^ 4) := by
          rw [hPlanck]
      _ = c * spectrumAvg (fun g ↦ κ g j) (fun g ↦ B g j) * a_R * (T_curr j) ^ 4 := by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hTime, hDiv, hAbs, hEm] at hSum
  exact hSum

/-- Cellwise discrete total energy balance obtained by combining `SatisfiesFVGreyLOQDEnergy` and
`SatisfiesFVGreyMEB` on cell `j`. -/
theorem fvCellTotalEnergyBalance_of_grey {G J : ℕ} {c Δt a_R : ℝ} {Δx : Fin J → ℝ}
    {ε : ℝ → ℝ} {E_curr : Fin G → Fin J → ℝ} {E_tot_curr E_tot_prev : Fin J → ℝ}
    {F_tot_edge : Fin (J + 1) → ℝ} {κ B : Fin G → Fin J → ℝ}
    {T_curr T_prev : Fin J → ℝ} {j : Fin J}
    (hGrey : SatisfiesFVGreyLOQDEnergy c Δt a_R Δx E_curr E_tot_curr E_tot_prev F_tot_edge κ B
      T_curr j)
    (hMEB : SatisfiesFVGreyMEB c Δt a_R ε E_curr E_tot_curr κ B T_curr T_prev j) :
    (1 / Δt) * ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
      fvCellDiv Δx F_tot_edge j = 0 := by
  rw [satisfiesFVGreyLOQDEnergy_iff] at hGrey
  rw [satisfiesFVGreyMEB_iff] at hMEB
  linarith

/-- **Discrete FV global total energy conservation**: summing the cellwise grey LOQD energy and
grey MEB equations weighted by `Δx j > 0` telescopes all interior face fluxes and gives exact
slab conservation with boundary flux leakage `F_tot_edge (Fin.last J) - F_tot_edge 0`. -/
theorem fvGlobalTotalEnergyConservation_of_grey {G J : ℕ} {c Δt a_R : ℝ} {Δx : Fin J → ℝ}
    {ε : ℝ → ℝ} {E_curr : Fin G → Fin J → ℝ} {E_tot_curr E_tot_prev : Fin J → ℝ}
    {F_tot_edge : Fin (J + 1) → ℝ} {κ B : Fin G → Fin J → ℝ}
    {T_curr T_prev : Fin J → ℝ}
    (hGrey : ∀ j : Fin J,
      SatisfiesFVGreyLOQDEnergy c Δt a_R Δx E_curr E_tot_curr E_tot_prev F_tot_edge κ B T_curr j)
    (hMEB : ∀ j : Fin J,
      SatisfiesFVGreyMEB c Δt a_R ε E_curr E_tot_curr κ B T_curr T_prev j)
    (hΔx : ∀ j : Fin J, 0 < Δx j) :
    ∑ j : Fin J, (Δx j / Δt) * ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
      (F_tot_edge (Fin.last J) - F_tot_edge 0) = 0 := by
  have hcell :
      ∀ j : Fin J,
        (Δx j / Δt) * ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
          Δx j * fvCellDiv Δx F_tot_edge j = 0 := by
    intro j
    have hbal := fvCellTotalEnergyBalance_of_grey (hGrey j) (hMEB j)
    have hmul := congrArg (fun z ↦ Δx j * z) hbal
    rw [mul_zero] at hmul
    linarith [show Δx j * ((1 / Δt) *
        ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
        fvCellDiv Δx F_tot_edge j) =
      (Δx j / Δt) * ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
        Δx j * fvCellDiv Δx F_tot_edge j by ring]
  have hsum :
      ∑ j : Fin J,
        ((Δx j / Δt) * ((E_tot_curr j + ε (T_curr j)) - (E_tot_prev j + ε (T_prev j))) +
          Δx j * fvCellDiv Δx F_tot_edge j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcell j
  rw [Finset.sum_add_distrib, sum_dx_mul_fvCellDiv F_tot_edge (fun j ↦ (hΔx j).ne')] at hsum
  exact hsum

/-- **Quadrature moment bridge from SC cell balance to BE-FV multigroup LOQD energy**:
summing `SatisfiesSCBalance` across angular quadrature directions `(μ, w)` (with `∑ m, w m = 2`,
`c ≠ 0`, and `Δx j ≠ 0`) produces `SatisfiesFVMultigroupLOQDEnergy` for the discrete radiation
energy density `(1 / c) * discreteScalarFlux w (I_curr g · j)` and face flux
`discreteCurrent μ w (I_edge g · k)`. -/
theorem satisfiesFVMultigroupLOQDEnergy_of_scBalance {G J M : ℕ} {c Δt : ℝ}
    {μ w : Fin M → ℝ} {Δx : Fin J → ℝ} {κ Q : Fin G → Fin J → ℝ}
    {I_curr I_hat_prev : Fin G → Fin M → Fin J → ℝ}
    {I_edge : Fin G → Fin M → Fin (J + 1) → ℝ}
    (hc : c ≠ 0) (hw : ∑ m : Fin M, w m = 2) (hΔx : ∀ j : Fin J, Δx j ≠ 0)
    (hSC : ∀ (g : Fin G) (m : Fin M) (j : Fin J),
      SatisfiesSCBalance c Δt (μ m) (κ g j) (Δx j) (Q g j) (I_hat_prev g m j)
        (I_curr g m j) (I_edge g m j.castSucc) (I_edge g m j.succ))
    (g : Fin G) (j : Fin J) :
    SatisfiesFVMultigroupLOQDEnergy c Δt Δx
      (fun g' j' ↦ (1 / c) * discreteScalarFlux w (fun m ↦ I_curr g' m j'))
      (fun g' j' ↦ (1 / c) * discreteScalarFlux w (fun m ↦ I_hat_prev g' m j'))
      (fun g' k ↦ discreteCurrent μ w (fun m ↦ I_edge g' m k)) κ Q g j := by
  rw [satisfiesFVMultigroupLOQDEnergy_iff]
  have hsum :
      ∑ m : Fin M,
        ((Δx j / (c * Δt)) * (I_curr g m j - I_hat_prev g m j) +
          μ m * (I_edge g m j.succ - I_edge g m j.castSucc) + κ g j * I_curr g m j * Δx j) *
          w m =
      ∑ m : Fin M, (Q g j * Δx j) * w m :=
    Finset.sum_congr rfl fun m _ ↦
      congrArg (fun z ↦ z * w m) ((satisfiesSCBalance_iff ..).mp (hSC g m j))
  have hTime :
      ∑ m : Fin M, (Δx j / (c * Δt)) * (I_curr g m j - I_hat_prev g m j) * w m =
        Δx j * ((1 / Δt) * ((1 / c) * discreteScalarFlux w (fun m ↦ I_curr g m j) -
          (1 / c) * discreteScalarFlux w (fun m ↦ I_hat_prev g m j))) := by
    rw [discreteScalarFlux_def, discreteScalarFlux_def]
    have hterm : ∀ m : Fin M,
        (Δx j / (c * Δt)) * (I_curr g m j - I_hat_prev g m j) * w m =
          (Δx j / (c * Δt)) * (I_curr g m j * w m - I_hat_prev g m j * w m) :=
      fun m ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hFlux :
      ∑ m : Fin M, μ m * (I_edge g m j.succ - I_edge g m j.castSucc) * w m =
        Δx j * fvCellDiv Δx (fun k ↦ discreteCurrent μ w (fun m ↦ I_edge g m k)) j := by
    rw [fvCellDiv_mul_dx _ (hΔx j), discreteCurrent_def, discreteCurrent_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hAbs :
      ∑ m : Fin M, κ g j * I_curr g m j * Δx j * w m =
        Δx j * (c * κ g j * ((1 / c) * discreteScalarFlux w (fun m ↦ I_curr g m j))) := by
    rw [discreteScalarFlux_def]
    have hmul :
        c * κ g j * ((1 / c) * ∑ m : Fin M, I_curr g m j * w m) =
          κ g j * ∑ m : Fin M, I_curr g m j * w m := by
      field_simp [hc]
    rw [hmul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hRHS : ∑ m : Fin M, (Q g j * Δx j) * w m = Δx j * (2 * Q g j) := by
    rw [← Finset.mul_sum, hw]
    ring
  have hexp :
      ∀ m : Fin M,
        ((Δx j / (c * Δt)) * (I_curr g m j - I_hat_prev g m j) +
            μ m * (I_edge g m j.succ - I_edge g m j.castSucc) + κ g j * I_curr g m j * Δx j) *
            w m =
          (Δx j / (c * Δt)) * (I_curr g m j - I_hat_prev g m j) * w m +
            μ m * (I_edge g m j.succ - I_edge g m j.castSucc) * w m +
            κ g j * I_curr g m j * Δx j * w m := fun m ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib] at hsum
  rw [hTime, hFlux, hAbs, hRHS] at hsum
  exact mul_left_cancel₀ (hΔx j) (by linear_combination hsum)

end DiscreteFVLOQD

/-! ### 2. Coupled MBE-SC Sweep and POD-I / POD-RT Error Bounds (Secs. 2.2, 3.1, 3.2, 4) -/

section CoupledSweepAndPOD

/-- Directional MBE-SC cell-average slab sweep across all angles `m : Fin M` and cells `j : Fin J`:
forward sweep `scSlabSweepRight` for `0 < μ m` (with left inflow `I_in_left m`) and backward sweep
`scSlabSweepLeft` for `μ m < 0` (with right inflow `I_in_right m`). -/
noncomputable def mbeSCSlabSweepAvg {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) (m : Fin M) (j : Fin J) : ℝ :=
  if 0 < μ m then
    (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).1 j
  else if μ m < 0 then
    (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).1 j
  else 0

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mbeSCSlabSweepAvg`. -/
theorem mbeSCSlabSweepAvg_def {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) (m : Fin M) (j : Fin J) :
    mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j =
      if 0 < μ m then
        (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).1 j
      else if μ m < 0 then
        (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).1 j
      else 0 := rfl

/-- Forward (`0 < μ m`) evaluation of `mbeSCSlabSweepAvg`. -/
theorem mbeSCSlabSweepAvg_of_pos {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) {m : Fin M} (hμ : 0 < μ m) (j : Fin J) :
    mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j =
      (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).1 j := by
  rw [mbeSCSlabSweepAvg_def]
  simp only [hμ, ↓reduceIte]

/-- Backward (`μ m < 0`) evaluation of `mbeSCSlabSweepAvg`. -/
theorem mbeSCSlabSweepAvg_of_neg {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) {m : Fin M} (hμ : μ m < 0) (j : Fin J) :
    mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j =
      (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).1 j := by
  rw [mbeSCSlabSweepAvg_def]
  simp only [not_lt.mpr hμ.le, hμ, ↓reduceIte]

/-- Directional MBE-SC cell-edge slab sweep across all angles `m : Fin M` and edges
`k : Fin (J + 1)`: forward sweep `scSlabSweepRight` for `0 < μ m` and backward sweep
`scSlabSweepLeft` for `μ m < 0`. -/
noncomputable def mbeSCSlabSweepEdge {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) (m : Fin M) (k : Fin (J + 1)) : ℝ :=
  if 0 < μ m then
    (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).2 k
  else if μ m < 0 then
    (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).2 k
  else 0

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mbeSCSlabSweepEdge`. -/
theorem mbeSCSlabSweepEdge_def {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) (m : Fin M) (k : Fin (J + 1)) :
    mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m k =
      if 0 < μ m then
        (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).2 k
      else if μ m < 0 then
        (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).2 k
      else 0 := rfl

/-- Forward (`0 < μ m`) evaluation of `mbeSCSlabSweepEdge`. -/
theorem mbeSCSlabSweepEdge_of_pos {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) {m : Fin M} (hμ : 0 < μ m) (k : Fin (J + 1)) :
    mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m k =
      (scSlabSweepRight c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_left m)).2 k := by
  rw [mbeSCSlabSweepEdge_def]
  simp only [hμ, ↓reduceIte]

/-- Backward (`μ m < 0`) evaluation of `mbeSCSlabSweepEdge`. -/
theorem mbeSCSlabSweepEdge_of_neg {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ) {m : Fin M} (hμ : μ m < 0) (k : Fin (J + 1)) :
    mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m k =
      (scSlabSweepLeft c Δt (μ m) κ Δx Q (I_hat_prev m) (I_in_right m)).2 k := by
  rw [mbeSCSlabSweepEdge_def]
  simp only [not_lt.mpr hμ.le, hμ, ↓reduceIte]

/-- Every cell `(m, j)` with `μ m ≠ 0` of `(mbeSCSlabSweepAvg, mbeSCSlabSweepEdge)` satisfies
`SatisfiesMBESCCell`. -/
theorem satisfiesMBESCCell_mbeSCSlabSweep {J M : ℕ} {c Δt : ℝ} {μ : Fin M → ℝ}
    (κ Δx Q : Fin J → ℝ) (I_hat_prev : Fin M → Fin J → ℝ)
    (I_in_left I_in_right : Fin M → ℝ)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    {m : Fin M} (hμ : μ m ≠ 0) (j : Fin J) :
    SatisfiesMBESCCell c Δt (μ m) (κ j) (Δx j) (Q j) (I_hat_prev m j)
      (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j)
      (mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j.castSucc)
      (mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j.succ) := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · rw [mbeSCSlabSweepAvg_of_neg _ _ _ _ _ _ _ _ _ hneg,
      mbeSCSlabSweepEdge_of_neg _ _ _ _ _ _ _ _ _ hneg,
      mbeSCSlabSweepEdge_of_neg _ _ _ _ _ _ _ _ _ hneg]
    exact satisfiesMBESCCell_scSlabSweepLeft κ Δx Q (I_hat_prev m) (I_in_right m)
      hc hΔt hneg hκ hΔx j
  · rw [mbeSCSlabSweepAvg_of_pos _ _ _ _ _ _ _ _ _ hpos,
      mbeSCSlabSweepEdge_of_pos _ _ _ _ _ _ _ _ _ hpos,
      mbeSCSlabSweepEdge_of_pos _ _ _ _ _ _ _ _ _ hpos]
    exact satisfiesMBESCCell_scSlabSweepRight κ Δx Q (I_hat_prev m) (I_in_left m)
      hc hΔt hpos hκ hΔx j

/-- Nonnegativity preservation for the directional MBE-SC sweep when `μ m ≠ 0`. -/
theorem mbeSCSlabSweep_nonneg {J M : ℕ} {c Δt : ℝ} {μ : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_hat_prev : Fin M → Fin J → ℝ}
    {I_in_left I_in_right : Fin M → ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    (hQ : ∀ j, 0 ≤ Q j) (hhat : ∀ m j, 0 ≤ I_hat_prev m j)
    (hleft : ∀ m, 0 ≤ I_in_left m) (hright : ∀ m, 0 ≤ I_in_right m)
    {m : Fin M} (hμ : μ m ≠ 0) :
    (∀ j : Fin J, 0 ≤ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m j) ∧
      (∀ k : Fin (J + 1),
        0 ≤ mbeSCSlabSweepEdge c Δt μ κ Δx Q I_hat_prev I_in_left I_in_right m k) := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · have h := scSlabSweepLeft_nonneg hc hΔt hneg hκ hΔx hQ (hhat m) (hright m)
    exact ⟨fun j ↦ by simpa only [mbeSCSlabSweepAvg_of_neg _ _ _ _ _ _ _ _ _ hneg] using h.1 j,
      fun k ↦ by simpa only [mbeSCSlabSweepEdge_of_neg _ _ _ _ _ _ _ _ _ hneg] using h.2 k⟩
  · have h := scSlabSweepRight_nonneg hc hΔt hpos hκ hΔx hQ (hhat m) (hleft m)
    exact ⟨fun j ↦ by simpa only [mbeSCSlabSweepAvg_of_pos _ _ _ _ _ _ _ _ _ hpos] using h.1 j,
      fun k ↦ by simpa only [mbeSCSlabSweepEdge_of_pos _ _ _ _ _ _ _ _ _ hpos] using h.2 k⟩

/-- Radiative-equilibrium preservation: when `Q j = κ j * B` and previous-step and inflow
intensities all equal `B`, every nonzero-angle directional MBE-SC sweep returns `B` identically. -/
theorem mbeSCSlabSweep_eq_const {J M : ℕ} {c Δt B : ℝ} {μ : Fin M → ℝ} {κ Δx : Fin J → ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ : ∀ j, 0 ≤ κ j) (hΔx : ∀ j, 0 < Δx j)
    {m : Fin M} (hμ : μ m ≠ 0) :
    (∀ j : Fin J,
      mbeSCSlabSweepAvg c Δt μ κ Δx (fun j' ↦ κ j' * B) (fun _ _ ↦ B)
        (fun _ ↦ B) (fun _ ↦ B) m j = B) ∧
      (∀ k : Fin (J + 1),
        mbeSCSlabSweepEdge c Δt μ κ Δx (fun j' ↦ κ j' * B) (fun _ _ ↦ B)
          (fun _ ↦ B) (fun _ ↦ B) m k = B) := by
  have hcell : ∀ j : Fin J, SatisfiesMBESCCell c Δt (μ m) (κ j) (Δx j) (κ j * B) B B B B := by
    intro j
    rw [satisfiesMBESCCell_iff, satisfiesSCBalance_iff, satisfiesSCAux_iff]
    refine ⟨by ring, by ring⟩
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · have heq := eq_scSlabSweepLeft_of_satisfiesMBESCCell
      (κ := κ) (Δx := Δx) (Q := fun j' ↦ κ j' * B) (I_hat_prev := fun _ ↦ B) (I_in := B)
      (I_avg := fun _ ↦ B) (I_edge := fun _ ↦ B) hc hΔt hneg hκ hΔx rfl hcell
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · rw [mbeSCSlabSweepAvg_of_neg _ _ _ _ _ _ _ _ _ hneg]
      exact (congrFun (congrArg Prod.fst heq) j).symm
    · rw [mbeSCSlabSweepEdge_of_neg _ _ _ _ _ _ _ _ _ hneg]
      exact (congrFun (congrArg Prod.snd heq) k).symm
  · have heq := eq_scSlabSweepRight_of_satisfiesMBESCCell
      (κ := κ) (Δx := Δx) (Q := fun j' ↦ κ j' * B) (I_hat_prev := fun _ ↦ B) (I_in := B)
      (I_avg := fun _ ↦ B) (I_edge := fun _ ↦ B) hc hΔt hpos hκ hΔx rfl hcell
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · rw [mbeSCSlabSweepAvg_of_pos _ _ _ _ _ _ _ _ _ hpos]
      exact (congrFun (congrArg Prod.fst heq) j).symm
    · rw [mbeSCSlabSweepEdge_of_pos _ _ _ _ _ _ _ _ _ hpos]
      exact (congrFun (congrArg Prod.snd heq) k).symm

/-- Full-slab $\ell^\infty$ contraction bound for `mbeSCSlabSweepAvg` with respect to
perturbations of the previous-step intensity along any nonzero direction `μ m ≠ 0`. -/
theorem mbeSCSlabSweepAvg_contraction {J M : ℕ} {c Δt κ_min : ℝ} {μ : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_hat I'_hat : Fin M → Fin J → ℝ}
    {I_in_left I_in_right : Fin M → ℝ} {ε_prev : ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) (hε0 : 0 ≤ ε_prev)
    {m : Fin M} (hμ : μ m ≠ 0) (hε_prev : ∀ j, |I_hat m j - I'_hat m j| ≤ ε_prev)
    (j : Fin J) :
    |mbeSCSlabSweepAvg c Δt μ κ Δx Q I_hat I_in_left I_in_right m j -
        mbeSCSlabSweepAvg c Δt μ κ Δx Q I'_hat I_in_left I_in_right m j| ≤
      (1 / (1 + c * Δt * κ_min)) * ε_prev := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · rw [mbeSCSlabSweepAvg_of_neg _ _ _ _ _ _ _ _ _ hneg,
      mbeSCSlabSweepAvg_of_neg _ _ _ _ _ _ _ _ _ hneg]
    exact (scSlabSweepLeft_contraction hc hΔt hneg hκ_min hκ hΔx hε0 hε_prev).1 j
  · rw [mbeSCSlabSweepAvg_of_pos _ _ _ _ _ _ _ _ _ hpos,
      mbeSCSlabSweepAvg_of_pos _ _ _ _ _ _ _ _ _ hpos]
    exact (scSlabSweepRight_contraction hc hΔt hpos hκ_min hκ hΔx hε0 hε_prev).1 j

/-- Coupling a multigroup family of directional MBE-SC sweeps across nonzero angles `(μ, w)` (with
`∑ m, w m = 2`) yields the BE-FV multigroup LOQD energy balance for the sweep moments (with
previous-step energy computed from `I_hat_prev`). -/
theorem mbeSCSlabSweep_satisfiesFVMultigroupLOQDEnergy {G J M : ℕ} {c Δt : ℝ}
    {μ w : Fin M → ℝ} {Δx : Fin J → ℝ} {κ Q : Fin G → Fin J → ℝ}
    {I_hat_prev : Fin G → Fin M → Fin J → ℝ}
    {I_in_left I_in_right : Fin G → Fin M → ℝ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hμ : ∀ m : Fin M, μ m ≠ 0)
    (hw : ∑ m : Fin M, w m = 2) (hκ : ∀ g j, 0 ≤ κ g j) (hΔx : ∀ j : Fin J, 0 < Δx j)
    (g : Fin G) (j : Fin J) :
    SatisfiesFVMultigroupLOQDEnergy c Δt Δx
      (fun g' j' ↦ (1 / c) * discreteScalarFlux w
        (fun m ↦ mbeSCSlabSweepAvg c Δt μ (κ g') Δx (Q g') (I_hat_prev g')
          (I_in_left g') (I_in_right g') m j'))
      (fun g' j' ↦ (1 / c) * discreteScalarFlux w (fun m ↦ I_hat_prev g' m j'))
      (fun g' k ↦ discreteCurrent μ w
        (fun m ↦ mbeSCSlabSweepEdge c Δt μ (κ g') Δx (Q g') (I_hat_prev g')
          (I_in_left g') (I_in_right g') m k))
      κ Q g j := by
  refine satisfiesFVMultigroupLOQDEnergy_of_scBalance hc.ne' hw (fun j' ↦ (hΔx j').ne') ?_ g j
  intro g' m j'
  exact (satisfiesMBESCCell_mbeSCSlabSweep (κ g') Δx (Q g') (I_hat_prev g')
    (I_in_left g') (I_in_right g') hc hΔt (hκ g') hΔx (hμ m) j').1

/-- **End-to-End POD-I Sweep Error Bound**: when the previous-step intensity matrix
`intensityMatrix I_prev` is replaced by its rank-`r` POD truncation `podRankTrunc D r`
(`r < min J M`), the MBE-SC cell-average intensity differs from the exact BE-SC sweep by at most
`(1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩` at every cell and nonzero angle. -/
theorem mbeSCSlabSweepAvg_podI_sub_le {J M : ℕ} {c Δt κ_min : ℝ} {μ : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) {m : Fin M} (hμ : μ m ≠ 0) (j : Fin J) :
    |mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
        I_in_left I_in_right m j -
        mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j| ≤
      (1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩ := by
  have hbound : ∀ j' : Fin J, |podRankTrunc D r j' m - I_prev m j'| ≤ D.s ⟨r, hr⟩ := fun j' ↦ by
    rw [abs_sub_comm, ← intensityMatrix_apply I_prev j' m]
    exact abs_sub_podRankTrunc_le_singularValue hD hr j' m
  have hs0 : 0 ≤ D.s ⟨r, hr⟩ := (abs_nonneg _).trans (hbound j)
  exact mbeSCSlabSweepAvg_contraction hc hΔt hκ_min hκ hΔx hs0 hμ hbound j

/-- **Full-Rank Exact Recovery for POD-I (`min J M ≤ r`)**: at full POD rank, the MBE-SC sweep
reproduces the exact BE-SC cell-average and cell-edge intensities identically. -/
theorem mbeSCSlabSweepAvg_podI_eq_of_ge {J M : ℕ} (c Δt : ℝ) (μ : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ} (I_in_left I_in_right : Fin M → ℝ)
    {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
        I_in_left I_in_right =
      mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right := by
  have hgrid : (fun m' j' ↦ podRankTrunc D r j' m') = I_prev := by
    ext m' j'
    rw [podRankTrunc_eq_self_of_ge hD hr, intensityMatrix_apply]
  rw [hgrid]

/-- Full-rank exact recovery of cell-edge intensities and discrete Eddington factors for POD-I
(`min J M ≤ r`). -/
theorem mbeSCSlabSweepEdge_and_eddington_podI_eq_of_ge {J M : ℕ} (c Δt : ℝ)
    (μ w : Fin M → ℝ) (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ}
    (I_in_left I_in_right : Fin M → ℝ) {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    mbeSCSlabSweepEdge c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
        I_in_left I_in_right =
      mbeSCSlabSweepEdge c Δt μ κ Δx Q I_prev I_in_left I_in_right ∧
    ∀ j : Fin J,
      discreteEddingtonFactor μ w
        (fun m ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRankTrunc D r j' m') I_in_left I_in_right m j) =
      discreteEddingtonFactor μ w
        (fun m ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j) := by
  have hgrid : (fun m' j' ↦ podRankTrunc D r j' m') = I_prev := by
    ext m' j'
    rw [podRankTrunc_eq_self_of_ge hD hr, intensityMatrix_apply]
  exact ⟨by rw [hgrid], fun j ↦ by rw [hgrid]⟩

open scoped Matrix.Norms.L2Operator in
/-- **End-to-End POD-RT Sweep Error Bound**: when the previous-step intensity is compressed by
`podRemainderApproxMatrix μ w I_prev D' r` (`r < min J M`), the MBE-SC cell-average intensity
differs from the exact BE-SC sweep by at most `(1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩`. -/
theorem mbeSCSlabSweepAvg_podRT_sub_le {J M : ℕ} {c Δt κ_min : ℝ} {μ w : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) {m : Fin M} (hμ : μ m ≠ 0) (j : Fin J) :
    |mbeSCSlabSweepAvg c Δt μ κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m') I_in_left I_in_right m j -
        mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j| ≤
      (1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩ := by
  have hbound : ∀ j' : Fin J,
      |podRemainderApproxMatrix μ w I_prev D' r j' m - I_prev m j'| ≤ D'.s ⟨r, hr⟩ := by
    intro j'
    rw [abs_sub_comm, ← intensityMatrix_apply I_prev j' m]
    exact (abs_sub_podRemainderApproxMatrix_le_l2_opNorm μ w I_prev D' r j' m).trans_eq
      (l2_opNorm_sub_podRemainderApproxMatrix_of_lt hD' hr)
  have hs0 : 0 ≤ D'.s ⟨r, hr⟩ := (abs_nonneg _).trans (hbound j)
  exact mbeSCSlabSweepAvg_contraction hc hΔt hκ_min hκ hΔx hs0 hμ hbound j

/-- **Full-Rank Exact Recovery for POD-RT (`min J M ≤ r`)**: at full rank, the MBE-SC + POD-RT
sweep reproduces the exact BE-SC cell-average intensities identically. -/
theorem mbeSCSlabSweepAvg_podRT_eq_of_ge {J M : ℕ} (c Δt : ℝ) (μ w : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ} (I_in_left I_in_right : Fin M → ℝ)
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    mbeSCSlabSweepAvg c Δt μ κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m') I_in_left I_in_right =
      mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right := by
  have hgrid : (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m') = I_prev := by
    ext m' j'
    rw [podRemainderApproxMatrix_eq_self_of_ge hD' hr, intensityMatrix_apply]
  rw [hgrid]

/-- Full-rank exact recovery of cell-edge intensities and discrete Eddington factors for POD-RT
(`min J M ≤ r`). -/
theorem mbeSCSlabSweepEdge_and_eddington_podRT_eq_of_ge {J M : ℕ} (c Δt : ℝ)
    (μ w : Fin M → ℝ) (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ}
    (I_in_left I_in_right : Fin M → ℝ) {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    mbeSCSlabSweepEdge c Δt μ κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m') I_in_left I_in_right =
      mbeSCSlabSweepEdge c Δt μ κ Δx Q I_prev I_in_left I_in_right ∧
    ∀ j : Fin J,
      discreteEddingtonFactor μ w
        (fun m ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
          I_in_left I_in_right m j) =
      discreteEddingtonFactor μ w
        (fun m ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j) := by
  have hgrid : (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m') = I_prev := by
    ext m' j'
    rw [podRemainderApproxMatrix_eq_self_of_ge hD' hr, intensityMatrix_apply]
  exact ⟨by rw [hgrid], fun j ↦ by rw [hgrid]⟩

/-- **Double-$S_4$ POD-RT Sweep Bound**: on the 8-point double-$S_4$ quadrature set, every
direction `m : Fin 8` is nonzero (`doubleS4Nodes_ne_zero`), so the MBE-SC + POD-RT error bound
holds unconditionally across all 8 angles for `r < min J 8`. -/
theorem mbeSCSlabSweepAvg_podRT_doubleS4_sub_le {J : ℕ} {c Δt κ_min : ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin 8 → Fin J → ℝ} {I_in_left I_in_right : Fin 8 → ℝ}
    {D' : Matrix.CompactSVD J 8 (min J 8)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix doubleS4Nodes doubleS4Weights I_prev))
    {r : ℕ} (hr : r < min J 8) (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min)
    (hκ : ∀ j, κ_min ≤ κ j) (hΔx : ∀ j, 0 < Δx j) (m : Fin 8) (j : Fin J) :
    |mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
        I_in_left I_in_right m j -
        mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right m j| ≤
      (1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩ :=
  mbeSCSlabSweepAvg_podRT_sub_le hD' hr hc hΔt hκ_min hκ hΔx (doubleS4Nodes_ne_zero m) j

/-- **Double-$S_4$ Rank-5 Exactness Theorem**: on `(doubleS4Nodes, doubleS4Weights)` (`M = 8`), if
every spatial cell has nonzero scalar flux or identically zero intensity, then already for every
`r ≥ 5` (`r = 5, 6, 7, 8`), the MBE-SC + POD-RT sweep reproduces the exact BE-SC cell-average and
edge intensities (and discrete Eddington factors) with zero error. -/
theorem mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le {J : ℕ} (c Δt : ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin 8 → Fin J → ℝ} (I_in_left I_in_right : Fin 8 → ℝ)
    (hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ I_prev m j) ≠ 0 ∨ ∀ m, I_prev m j = 0)
    {D' : Matrix.CompactSVD J 8 (min J 8)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix doubleS4Nodes doubleS4Weights I_prev))
    {r : ℕ} (hr : 5 ≤ r) :
    mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
        I_in_left I_in_right =
      mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right ∧
    mbeSCSlabSweepEdge c Δt doubleS4Nodes κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
        I_in_left I_in_right =
      mbeSCSlabSweepEdge c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right ∧
    ∀ j : Fin J,
      discreteEddingtonFactor doubleS4Nodes doubleS4Weights
        (fun m ↦ mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
          I_in_left I_in_right m j) =
      discreteEddingtonFactor doubleS4Nodes doubleS4Weights
        (fun m ↦ mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right m j) := by
  have hgrid :
      (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m') =
        I_prev := by
    ext m' j'
    rw [podRemainderApproxMatrix_doubleS4_eq_self_of_five_le hφ hD' hr, intensityMatrix_apply]
  exact ⟨by rw [hgrid], by rw [hgrid], fun j ↦ by rw [hgrid]⟩

end CoupledSweepAndPOD

/-! ### 3. Discrete $\ell^\infty$ Relative Error Metrics (Sec. 4, Figs. 1–6) -/

section RelativeLInfErrors

/-- Discrete spatial grid $\ell^\infty$ norm `‖u‖_∞ = max_{j : Fin J} |u j|`, returning `0` when
`J = 0`. -/
noncomputable def gridLInfNorm {J : ℕ} (u : Fin J → ℝ) : ℝ :=
  ((Finset.univ.sup fun j : Fin J ↦ ‖u j‖₊ : NNReal) : ℝ)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».gridLInfNorm`. -/
theorem gridLInfNorm_def {J : ℕ} (u : Fin J → ℝ) :
    gridLInfNorm u = ((Finset.univ.sup fun j : Fin J ↦ ‖u j‖₊ : NNReal) : ℝ) := rfl

/-- Nonnegativity of the discrete grid $\ell^\infty$ norm. -/
theorem gridLInfNorm_nonneg {J : ℕ} (u : Fin J → ℝ) : 0 ≤ gridLInfNorm u :=
  NNReal.coe_nonneg _

/-- Entrywise bound `|u j| ≤ gridLInfNorm u` for every spatial cell `j : Fin J`. -/
theorem abs_apply_le_gridLInfNorm {J : ℕ} (u : Fin J → ℝ) (j : Fin J) :
    |u j| ≤ gridLInfNorm u := by
  have hle : ‖u j‖₊ ≤ Finset.univ.sup fun i : Fin J ↦ ‖u i‖₊ :=
    Finset.le_sup (f := fun i : Fin J ↦ ‖u i‖₊) (Finset.mem_univ j)
  rw [← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr hle

/-- Universal characterization of upper bounds on `gridLInfNorm u` for `0 ≤ M`. -/
theorem gridLInfNorm_le_iff {J : ℕ} {u : Fin J → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    gridLInfNorm u ≤ M ↔ ∀ j : Fin J, |u j| ≤ M := by
  constructor
  · intro h j
    exact (abs_apply_le_gridLInfNorm u j).trans h
  · intro h
    rw [gridLInfNorm_def]
    have hle : (Finset.univ.sup fun j : Fin J ↦ ‖u j‖₊) ≤ Real.toNNReal M := by
      refine Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.mp ?_
      rw [Real.coe_toNNReal M hM, coe_nnNorm, Real.norm_eq_abs]
      exact h j
    exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal M hM)

/-- Vanishing of `gridLInfNorm` on the zero grid function. -/
@[simp, grind =]
theorem gridLInfNorm_zero {J : ℕ} : gridLInfNorm (0 : Fin J → ℝ) = 0 := by
  rw [gridLInfNorm_def]
  simp

/-- Definiteness of `gridLInfNorm`: `gridLInfNorm u = 0 ↔ u = 0`. -/
theorem gridLInfNorm_eq_zero_iff {J : ℕ} (u : Fin J → ℝ) : gridLInfNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext j
    have h0 : |u j| ≤ 0 := (abs_apply_le_gridLInfNorm u j).trans_eq h
    exact abs_nonpos_iff.mp h0
  · rintro rfl
    exact gridLInfNorm_zero

/-- Symmetry of `gridLInfNorm` under negation. -/
@[simp, grind =]
theorem gridLInfNorm_neg {J : ℕ} (u : Fin J → ℝ) : gridLInfNorm (-u) = gridLInfNorm u := by
  refine le_antisymm ((gridLInfNorm_le_iff (gridLInfNorm_nonneg u)).mpr fun j ↦ ?_)
    ((gridLInfNorm_le_iff (gridLInfNorm_nonneg (-u))).mpr fun j ↦ ?_)
  · simpa only [Pi.neg_apply, abs_neg] using abs_apply_le_gridLInfNorm u j
  · simpa only [Pi.neg_apply, abs_neg] using abs_apply_le_gridLInfNorm (-u) j

/-- Triangle inequality for `gridLInfNorm`. -/
theorem gridLInfNorm_add_le {J : ℕ} (u v : Fin J → ℝ) :
    gridLInfNorm (u + v) ≤ gridLInfNorm u + gridLInfNorm v :=
  (gridLInfNorm_le_iff (add_nonneg (gridLInfNorm_nonneg u) (gridLInfNorm_nonneg v))).mpr fun j ↦
    (abs_add_le (u j) (v j)).trans
      (add_le_add (abs_apply_le_gridLInfNorm u j) (abs_apply_le_gridLInfNorm v j))

/-- Relative $\ell^\infty$ error `‖u - u_r‖_∞ / ‖u‖_∞` between reference grid function `u` and
reduced-rank approximation `u_r`. -/
noncomputable def relLInfError {J : ℕ} (u u_r : Fin J → ℝ) : ℝ :=
  gridLInfNorm (u - u_r) / gridLInfNorm u

/-- Unfolding identity for `Papers.«arxiv-2103.02726».relLInfError`. -/
theorem relLInfError_def {J : ℕ} (u u_r : Fin J → ℝ) :
    relLInfError u u_r = gridLInfNorm (u - u_r) / gridLInfNorm u := rfl

/-- Zero relative $\ell^\infty$ error against itself. -/
@[simp, grind =]
theorem relLInfError_self {J : ℕ} (u : Fin J → ℝ) : relLInfError u u = 0 := by
  rw [relLInfError_def, sub_self, gridLInfNorm_zero, zero_div]

/-- Nonnegativity of `relLInfError`. -/
theorem relLInfError_nonneg {J : ℕ} (u u_r : Fin J → ℝ) : 0 ≤ relLInfError u u_r :=
  div_nonneg (gridLInfNorm_nonneg _) (gridLInfNorm_nonneg _)

/-- For a nonzero reference grid function `u ≠ 0`, `relLInfError u u_r = 0 ↔ u_r = u`. -/
theorem relLInfError_eq_zero_iff {J : ℕ} {u u_r : Fin J → ℝ} (hu : u ≠ 0) :
    relLInfError u u_r = 0 ↔ u_r = u := by
  have hnorm : gridLInfNorm u ≠ 0 := mt (gridLInfNorm_eq_zero_iff u).mp hu
  rw [relLInfError_def, div_eq_zero_iff, or_iff_left hnorm, gridLInfNorm_eq_zero_iff,
    sub_eq_zero, eq_comm]

/-- Pointwise bound transfer to `relLInfError`: if `∀ j, |u j - u_r j| ≤ ε` with `0 ≤ ε`, then
`relLInfError u u_r ≤ ε / gridLInfNorm u`. -/
theorem relLInfError_le_of_pointwise {J : ℕ} {u u_r : Fin J → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ j : Fin J, |u j - u_r j| ≤ ε) :
    relLInfError u u_r ≤ ε / gridLInfNorm u :=
  div_le_div_of_nonneg_right ((gridLInfNorm_le_iff hε).mpr hdiff) (gridLInfNorm_nonneg u)

/-- Ratio of POD-RT relative error to POD-I relative error (`err_rt / err_i`). -/
noncomputable def errorRatio (err_rt err_i : ℝ) : ℝ := err_rt / err_i

/-- Unfolding identity for `Papers.«arxiv-2103.02726».errorRatio`. -/
theorem errorRatio_def (err_rt err_i : ℝ) : errorRatio err_rt err_i = err_rt / err_i := rfl

/-- Zero error ratio when the POD-RT error vanishes. -/
@[simp, grind =]
theorem errorRatio_zero_left (err_i : ℝ) : errorRatio 0 err_i = 0 := by
  rw [errorRatio_def, zero_div]

/-- Nonnegativity of `errorRatio` for nonnegative errors. -/
theorem errorRatio_nonneg {err_rt err_i : ℝ} (hrt : 0 ≤ err_rt) (hi : 0 ≤ err_i) :
    0 ≤ errorRatio err_rt err_i :=
  div_nonneg hrt hi

/-- When `0 < err_i`, `errorRatio err_rt err_i ≤ 1 ↔ err_rt ≤ err_i`. -/
theorem errorRatio_le_one_iff {err_rt err_i : ℝ} (hi : 0 < err_i) :
    errorRatio err_rt err_i ≤ 1 ↔ err_rt ≤ err_i := by
  rw [errorRatio_def, div_le_one hi]

/-- Discrete cell group radiation energy density `(1 / c) * discreteScalarFlux w (I · j)`
induced by a discrete angular-spatial intensity grid `I : Fin M → Fin J → ℝ`. -/
noncomputable def groupEnergyOfSweep {J M : ℕ} (c : ℝ) (w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (j : Fin J) : ℝ :=
  (1 / c) * discreteScalarFlux w (fun m ↦ I m j)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».groupEnergyOfSweep`. -/
theorem groupEnergyOfSweep_def {J M : ℕ} (c : ℝ) (w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    groupEnergyOfSweep c w I = fun j ↦ (1 / c) * discreteScalarFlux w (fun m ↦ I m j) := rfl

/-- Cellwise bound on `groupEnergyOfSweep` induced by a uniform entrywise intensity bound. -/
theorem abs_groupEnergyOfSweep_sub_le {J M : ℕ} {c ε : ℝ} {w : Fin M → ℝ}
    {I I' : Fin M → Fin J → ℝ} (hc : 0 < c) (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : ∑ m : Fin M, w m = 2) (hdiff : ∀ m j, |I m j - I' m j| ≤ ε) (j : Fin J) :
    |groupEnergyOfSweep c w I j - groupEnergyOfSweep c w I' j| ≤ (2 / c) * ε := by
  rw [groupEnergyOfSweep_def, groupEnergyOfSweep_def]
  dsimp only
  have hsub :
      (1 / c) * discreteScalarFlux w (fun m ↦ I m j) -
          (1 / c) * discreteScalarFlux w (fun m ↦ I' m j) =
        (1 / c) * ∑ m : Fin M, (I m j - I' m j) * w m := by
    rw [discreteScalarFlux_def, discreteScalarFlux_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun z ↦ (1 / c) * z) (Finset.sum_congr rfl fun m _ ↦ ?_)
    ring
  rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hc)]
  calc
    (1 / c) * |∑ m : Fin M, (I m j - I' m j) * w m|
        ≤ (1 / c) * ∑ m : Fin M, |(I m j - I' m j) * w m| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hc.le)
    _ = (1 / c) * ∑ m : Fin M, |I m j - I' m j| * w m := by
        refine congrArg (fun z ↦ (1 / c) * z) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw_nonneg m)]
    _ ≤ (1 / c) * ∑ m : Fin M, ε * w m := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hdiff m j) (hw_nonneg m))
          (one_div_nonneg.mpr hc.le)
    _ = (2 / c) * ε := by
        rw [← Finset.mul_sum, hw_sum]
        ring

/-- Relative $\ell^\infty$ intensity error bound for the MBE-SC + POD-I sweep along direction
`μ m ≠ 0` when `r < min J M`. -/
theorem relLInfError_mbeSCSlabSweepAvg_podI_le {J M : ℕ} {c Δt κ_min : ℝ} {μ : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) {m : Fin M} (hμ : μ m ≠ 0) :
    relLInfError
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j)
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
          I_in_left I_in_right m j) ≤
      ((1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩) /
        gridLInfNorm (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j) := by
  have hdiff : ∀ j : Fin J,
      |mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j -
          mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
            I_in_left I_in_right m j| ≤
        (1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩ := fun j ↦ by
    rw [abs_sub_comm]
    exact mbeSCSlabSweepAvg_podI_sub_le hD hr hc hΔt hκ_min hκ hΔx hμ j
  have j0 : Fin J := ⟨0, lt_of_le_of_lt (Nat.zero_le r) (hr.trans_le (min_le_left J M))⟩
  exact relLInfError_le_of_pointwise ((abs_nonneg _).trans (hdiff j0)) hdiff

/-- Zero relative $\ell^\infty$ error of the MBE-SC + POD-I intensity and group energy density at
full rank (`min J M ≤ r`). -/
theorem relLInfError_mbeSCSlabSweepAvg_podI_eq_zero {J M : ℕ} (c Δt : ℝ) (μ w : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ} (I_in_left I_in_right : Fin M → ℝ)
    {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    (∀ m : Fin M,
      relLInfError
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j)
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
          I_in_left I_in_right m j) = 0) ∧
    relLInfError
      (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right))
      (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q
        (fun m' j' ↦ podRankTrunc D r j' m') I_in_left I_in_right)) = 0 := by
  have heq := mbeSCSlabSweepAvg_podI_eq_of_ge c Δt μ κ Δx Q I_in_left I_in_right hD hr
  exact ⟨fun m ↦ by rw [heq, relLInfError_self], by rw [heq, relLInfError_self]⟩

/-- Relative $\ell^\infty$ group radiation energy density error bound for the MBE-SC + POD-I
sweep when `r < min J M`. -/
theorem relLInfError_groupEnergy_podI_le {J M : ℕ} {c Δt κ_min : ℝ} {μ w : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D : Matrix.CompactSVD J M (min J M)}
    (hD : D.IsOrderedThinSVD (intensityMatrix I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) (hμ : ∀ m, μ m ≠ 0) (hw_nn : ∀ m, 0 ≤ w m)
    (hw_sum : ∑ m : Fin M, w m = 2) :
    relLInfError
        (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right))
        (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRankTrunc D r j' m') I_in_left I_in_right)) ≤
      ((2 / c) * ((1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩)) /
        gridLInfNorm (groupEnergyOfSweep c w
          (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right)) := by
  have hint : ∀ m j,
      |mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j -
          mbeSCSlabSweepAvg c Δt μ κ Δx Q (fun m' j' ↦ podRankTrunc D r j' m')
            I_in_left I_in_right m j| ≤
        (1 / (1 + c * Δt * κ_min)) * D.s ⟨r, hr⟩ := fun m j ↦ by
    rw [abs_sub_comm]
    exact mbeSCSlabSweepAvg_podI_sub_le hD hr hc hΔt hκ_min hκ hΔx (hμ m) j
  have hE := abs_groupEnergyOfSweep_sub_le hc hw_nn hw_sum hint
  have j0 : Fin J := ⟨0, lt_of_le_of_lt (Nat.zero_le r) (hr.trans_le (min_le_left J M))⟩
  exact relLInfError_le_of_pointwise ((abs_nonneg _).trans (hE j0)) hE

/-- Relative $\ell^\infty$ intensity error bound for the MBE-SC + POD-RT sweep along direction
`μ m ≠ 0` when `r < min J M`. -/
theorem relLInfError_mbeSCSlabSweepAvg_podRT_le {J M : ℕ} {c Δt κ_min : ℝ} {μ w : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) {m : Fin M} (hμ : μ m ≠ 0) :
    relLInfError
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j)
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
          I_in_left I_in_right m j) ≤
      ((1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩) /
        gridLInfNorm (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j) := by
  have hdiff : ∀ j : Fin J,
      |mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j -
          mbeSCSlabSweepAvg c Δt μ κ Δx Q
            (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
            I_in_left I_in_right m j| ≤
        (1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩ := fun j ↦ by
    rw [abs_sub_comm]
    exact mbeSCSlabSweepAvg_podRT_sub_le hD' hr hc hΔt hκ_min hκ hΔx hμ j
  have j0 : Fin J := ⟨0, lt_of_le_of_lt (Nat.zero_le r) (hr.trans_le (min_le_left J M))⟩
  exact relLInfError_le_of_pointwise ((abs_nonneg _).trans (hdiff j0)) hdiff

/-- Zero relative $\ell^\infty$ error of the MBE-SC + POD-RT intensity and group energy density at
full rank (`min J M ≤ r`). -/
theorem relLInfError_mbeSCSlabSweepAvg_podRT_eq_zero {J M : ℕ} (c Δt : ℝ) (μ w : Fin M → ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin M → Fin J → ℝ} (I_in_left I_in_right : Fin M → ℝ)
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : min J M ≤ r) :
    (∀ m : Fin M,
      relLInfError
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j)
        (fun j ↦ mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
          I_in_left I_in_right m j) = 0) ∧
    relLInfError
      (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right))
      (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q
        (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
        I_in_left I_in_right)) = 0 := by
  have heq := mbeSCSlabSweepAvg_podRT_eq_of_ge c Δt μ w κ Δx Q I_in_left I_in_right hD' hr
  exact ⟨fun m ↦ by rw [heq, relLInfError_self], by rw [heq, relLInfError_self]⟩

/-- Relative $\ell^\infty$ group radiation energy density error bound for the MBE-SC + POD-RT
sweep when `r < min J M`. -/
theorem relLInfError_groupEnergy_podRT_le {J M : ℕ} {c Δt κ_min : ℝ} {μ w : Fin M → ℝ}
    {κ Δx Q : Fin J → ℝ} {I_prev : Fin M → Fin J → ℝ} {I_in_left I_in_right : Fin M → ℝ}
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I_prev)) {r : ℕ} (hr : r < min J M)
    (hc : 0 < c) (hΔt : 0 < Δt) (hκ_min : 0 ≤ κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hΔx : ∀ j, 0 < Δx j) (hμ : ∀ m, μ m ≠ 0) (hw_nn : ∀ m, 0 ≤ w m)
    (hw_sum : ∑ m : Fin M, w m = 2) :
    relLInfError
        (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right))
        (groupEnergyOfSweep c w (mbeSCSlabSweepAvg c Δt μ κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
          I_in_left I_in_right)) ≤
      ((2 / c) * ((1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩)) /
        gridLInfNorm (groupEnergyOfSweep c w
          (mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right)) := by
  have hint : ∀ m j,
      |mbeSCSlabSweepAvg c Δt μ κ Δx Q I_prev I_in_left I_in_right m j -
          mbeSCSlabSweepAvg c Δt μ κ Δx Q
            (fun m' j' ↦ podRemainderApproxMatrix μ w I_prev D' r j' m')
            I_in_left I_in_right m j| ≤
        (1 / (1 + c * Δt * κ_min)) * D'.s ⟨r, hr⟩ := fun m j ↦ by
    rw [abs_sub_comm]
    exact mbeSCSlabSweepAvg_podRT_sub_le hD' hr hc hΔt hκ_min hκ hΔx (hμ m) j
  have hE := abs_groupEnergyOfSweep_sub_le hc hw_nn hw_sum hint
  have j0 : Fin J := ⟨0, lt_of_le_of_lt (Nat.zero_le r) (hr.trans_le (min_le_left J M))⟩
  exact relLInfError_le_of_pointwise ((abs_nonneg _).trans (hE j0)) hE

/-- Zero relative $\ell^\infty$ error of double-$S_4$ MBE-SC + POD-RT intensity and group energy
density already for all ranks `5 ≤ r` (`r = 5, 6, 7, 8`). -/
theorem relLInfError_mbeSCSlabSweepAvg_podRT_doubleS4_eq_zero {J : ℕ} (c Δt : ℝ)
    (κ Δx Q : Fin J → ℝ) {I_prev : Fin 8 → Fin J → ℝ} (I_in_left I_in_right : Fin 8 → ℝ)
    (hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ I_prev m j) ≠ 0 ∨ ∀ m, I_prev m j = 0)
    {D' : Matrix.CompactSVD J 8 (min J 8)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix doubleS4Nodes doubleS4Weights I_prev))
    {r : ℕ} (hr : 5 ≤ r) :
    (∀ m : Fin 8,
      relLInfError
        (fun j ↦ mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right m j)
        (fun j ↦ mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
          I_in_left I_in_right m j) = 0) ∧
    relLInfError
      (groupEnergyOfSweep c doubleS4Weights
        (mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q I_prev I_in_left I_in_right))
      (groupEnergyOfSweep c doubleS4Weights
        (mbeSCSlabSweepAvg c Δt doubleS4Nodes κ Δx Q
          (fun m' j' ↦ podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I_prev D' r j' m')
          I_in_left I_in_right)) = 0 := by
  have heq := (mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le c Δt κ Δx Q I_in_left I_in_right
    hφ hD' hr).1
  exact ⟨fun m ↦ by rw [heq, relLInfError_self], by rw [heq, relLInfError_self]⟩

end RelativeLInfErrors

/-! ### 4. Fleck–Cummings Test Problem, MLQD Storage Analysis & Table 1 (Sec. 4) -/

section FleckCummingsAndStorage

/-- Fleck–Cummings spectral opacity `κ_ν = (27 / (hν)^3) * (1 - exp (-hν / kT))`. -/
noncomputable def fleckCummingsOpacity (hν kT : ℝ) : ℝ :=
  (27 / hν ^ 3) * (1 - Real.exp (-hν / kT))

/-- Unfolding identity for `Papers.«arxiv-2103.02726».fleckCummingsOpacity`. -/
theorem fleckCummingsOpacity_def (hν kT : ℝ) :
    fleckCummingsOpacity hν kT = (27 / hν ^ 3) * (1 - Real.exp (-hν / kT)) := rfl

/-- Strict positivity of `fleckCummingsOpacity` for positive photon energy `hν > 0` and
positive temperature `kT > 0`. -/
theorem fleckCummingsOpacity_pos {hν kT : ℝ} (hhν : 0 < hν) (hkT : 0 < kT) :
    0 < fleckCummingsOpacity hν kT := by
  rw [fleckCummingsOpacity_def]
  have hlt : Real.exp (-hν / kT) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hhν) hkT)
  exact mul_pos (div_pos (by norm_num) (pow_pos hhν 3)) (sub_pos.mpr hlt)

/-- Antitonicity of `fleckCummingsOpacity hν` in positive temperature `kT`. -/
theorem fleckCummingsOpacity_antitoneOn {hν : ℝ} (hhν : 0 < hν) :
    AntitoneOn (fleckCummingsOpacity hν) (Set.Ioi 0) := by
  intro kT₁ hkT₁ kT₂ hkT₂ hle
  rw [fleckCummingsOpacity_def, fleckCummingsOpacity_def]
  have hdiv : -hν / kT₁ ≤ -hν / kT₂ := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hhν.le hkT₁ hle
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr hdiv) 1)
    (div_nonneg (by norm_num) (pow_pos hhν 3).le)

/-- Fleck–Cummings material heat capacity `c_ν = 0.5917 * a_R * T_in^3`. -/
noncomputable def fleckCummingsHeatCapacity (a_R T_in : ℝ) : ℝ :=
  (5917 / 10000) * a_R * T_in ^ 3

/-- Unfolding identity for `Papers.«arxiv-2103.02726».fleckCummingsHeatCapacity`. -/
theorem fleckCummingsHeatCapacity_def (a_R T_in : ℝ) :
    fleckCummingsHeatCapacity a_R T_in = (5917 / 10000) * a_R * T_in ^ 3 := rfl

/-- Strict positivity of `fleckCummingsHeatCapacity` for `a_R > 0` and `T_in > 0`. -/
theorem fleckCummingsHeatCapacity_pos {a_R T_in : ℝ} (ha : 0 < a_R) (hT : 0 < T_in) :
    0 < fleckCummingsHeatCapacity a_R T_in := by
  rw [fleckCummingsHeatCapacity_def]
  positivity

/-- Fleck–Cummings linear material energy density `ε(T) = c_ν * T`. -/
noncomputable def fleckCummingsEnergyDensity (a_R T_in T : ℝ) : ℝ :=
  fleckCummingsHeatCapacity a_R T_in * T

/-- Unfolding identity for `Papers.«arxiv-2103.02726».fleckCummingsEnergyDensity`. -/
theorem fleckCummingsEnergyDensity_def (a_R T_in T : ℝ) :
    fleckCummingsEnergyDensity a_R T_in T = fleckCummingsHeatCapacity a_R T_in * T := rfl

/-- Strict positivity of `fleckCummingsEnergyDensity` for `a_R > 0`, `T_in > 0`, `T > 0`. -/
theorem fleckCummingsEnergyDensity_pos {a_R T_in T : ℝ}
    (ha : 0 < a_R) (hTin : 0 < T_in) (hT : 0 < T) :
    0 < fleckCummingsEnergyDensity a_R T_in T :=
  mul_pos (fleckCummingsHeatCapacity_pos ha hTin) hT

/-- Strict monotonicity of `fleckCummingsEnergyDensity a_R T_in` in temperature `T` when
`a_R > 0` and `T_in > 0`. -/
theorem fleckCummingsEnergyDensity_strictMono {a_R T_in : ℝ} (ha : 0 < a_R) (hTin : 0 < T_in) :
    StrictMono (fleckCummingsEnergyDensity a_R T_in) := fun _ _ h ↦
  mul_lt_mul_of_pos_left h (fleckCummingsHeatCapacity_pos ha hTin)

/-- Total between-step data storage size for the MLQD method with the full BE-SC scheme:
`D = G * (J * M + 2 * J + 1) + 2 * J + 1`. -/
def mlqdBESCStorage (G J M : ℕ) : ℕ :=
  G * (J * M + 2 * J + 1) + 2 * J + 1

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mlqdBESCStorage`. -/
theorem mlqdBESCStorage_def (G J M : ℕ) :
    mlqdBESCStorage G J M = G * (J * M + 2 * J + 1) + 2 * J + 1 := rfl

/-- Total between-step data storage size for the MLQD method with MBE-SC and rank-`r` POD-I:
`G * (podIntensityGroupStorage J M r + 2 * J + 1) + 2 * J + 1`. -/
def mlqdPODIStorage (G J M r : ℕ) : ℕ :=
  G * (podIntensityGroupStorage J M r + 2 * J + 1) + 2 * J + 1

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mlqdPODIStorage`. -/
theorem mlqdPODIStorage_def (G J M r : ℕ) :
    mlqdPODIStorage G J M r = G * (podIntensityGroupStorage J M r + 2 * J + 1) + 2 * J + 1 := rfl

/-- Total between-step data storage size for the MLQD method with MBE-SC and rank-`r` POD-RT:
`G * (podRemainderGroupStorage J M r + 2 * J + 1) + 2 * J + 1`. -/
def mlqdPODRTStorage (G J M r : ℕ) : ℕ :=
  G * (podRemainderGroupStorage J M r + 2 * J + 1) + 2 * J + 1

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mlqdPODRTStorage`. -/
theorem mlqdPODRTStorage_def (G J M r : ℕ) :
    mlqdPODRTStorage G J M r = G * (podRemainderGroupStorage J M r + 2 * J + 1) + 2 * J + 1 := rfl

/-- Percentage storage reduction of rank-`r` POD-I relative to BE-SC
(negative values indicate an increase in storage). -/
noncomputable def mlqdPODIReductionPct (G J M r : ℕ) : ℝ :=
  100 * ((mlqdBESCStorage G J M : ℝ) - (mlqdPODIStorage G J M r : ℝ)) /
    (mlqdBESCStorage G J M : ℝ)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mlqdPODIReductionPct`. -/
theorem mlqdPODIReductionPct_def (G J M r : ℕ) :
    mlqdPODIReductionPct G J M r =
      100 * ((mlqdBESCStorage G J M : ℝ) - (mlqdPODIStorage G J M r : ℝ)) /
        (mlqdBESCStorage G J M : ℝ) := rfl

/-- Percentage storage reduction of rank-`r` POD-RT relative to BE-SC
(negative values indicate an increase in storage). -/
noncomputable def mlqdPODRTReductionPct (G J M r : ℕ) : ℝ :=
  100 * ((mlqdBESCStorage G J M : ℝ) - (mlqdPODRTStorage G J M r : ℝ)) /
    (mlqdBESCStorage G J M : ℝ)

/-- Unfolding identity for `Papers.«arxiv-2103.02726».mlqdPODRTReductionPct`. -/
theorem mlqdPODRTReductionPct_def (G J M r : ℕ) :
    mlqdPODRTReductionPct G J M r =
      100 * ((mlqdBESCStorage G J M : ℝ) - (mlqdPODRTStorage G J M r : ℝ)) /
        (mlqdBESCStorage G J M : ℝ) := rfl

/-- Strict monotonicity of `mlqdPODIStorage G J M` in the POD rank `r` when `0 < G`. -/
theorem mlqdPODIStorage_strictMono {G : ℕ} (hG : 0 < G) (J M : ℕ) :
    StrictMono (mlqdPODIStorage G J M) := fun _ _ h ↦ by
  rw [mlqdPODIStorage_def, mlqdPODIStorage_def]
  have hlt := podIntensityGroupStorage_strictMono J M h
  nlinarith

/-- Strict monotonicity of `mlqdPODRTStorage G J M` in the POD rank `r` when `0 < G`. -/
theorem mlqdPODRTStorage_strictMono {G : ℕ} (hG : 0 < G) (J M : ℕ) :
    StrictMono (mlqdPODRTStorage G J M) := fun _ _ h ↦ by
  rw [mlqdPODRTStorage_def, mlqdPODRTStorage_def]
  have hlt := podRemainderGroupStorage_strictMono J M h
  nlinarith

/-- For `0 < G` and `0 < J`, rank-`r` POD-RT always stores strictly more data than rank-`r` POD-I
(due to the additional `2 * G * J` elements for $\tilde{\boldsymbol{\phi}}$ and
$\tilde{\boldsymbol{F}}$). -/
theorem mlqdPODIStorage_lt_PODRTStorage {G J : ℕ} (hG : 0 < G) (hJ : 0 < J) (M r : ℕ) :
    mlqdPODIStorage G J M r < mlqdPODRTStorage G J M r := by
  rw [mlqdPODIStorage_def, mlqdPODRTStorage_def, podRemainderGroupStorage_eq_podIntensity_add]
  nlinarith

/-- Characterization of strict total memory reduction for POD-I (`0 < G`). -/
theorem mlqdPODIStorage_lt_BESC_iff {G : ℕ} (hG : 0 < G) (J M r : ℕ) :
    mlqdPODIStorage G J M r < mlqdBESCStorage G J M ↔ podIntensityGroupStorage J M r < J * M := by
  rw [mlqdPODIStorage_def, mlqdBESCStorage_def]
  constructor <;> intro h
  · nlinarith
  · exact Nat.add_lt_add_right
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) hG) (2 * J)) 1

/-- Characterization of strict total memory reduction for POD-RT (`0 < G`). -/
theorem mlqdPODRTStorage_lt_BESC_iff {G : ℕ} (hG : 0 < G) (J M r : ℕ) :
    mlqdPODRTStorage G J M r < mlqdBESCStorage G J M ↔ podRemainderGroupStorage J M r < J * M := by
  rw [mlqdPODRTStorage_def, mlqdBESCStorage_def]
  constructor <;> intro h
  · nlinarith
  · exact Nat.add_lt_add_right
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) hG) (2 * J)) 1

/-- Exact BE-SC between-step storage count on the Fleck–Cummings grid (`G = 17, J = 100, M = 8`):
`mlqdBESCStorage 17 100 8 = 17218`. -/
theorem mlqdBESCStorage_fleckCummings : mlqdBESCStorage 17 100 8 = 17218 := by
  rw [mlqdBESCStorage_def]

/-- Exact Fleck–Cummings rank range for POD-I memory reduction: `r < 8` (`r = 1, ..., 7`). -/
theorem mlqdPODIStorage_lt_fleckCummings_iff (r : ℕ) :
    mlqdPODIStorage 17 100 8 r < mlqdBESCStorage 17 100 8 ↔ r < 8 :=
  (mlqdPODIStorage_lt_BESC_iff (by omega) 100 8 r).trans
    (podIntensityGroupStorage_lt_full_fleckCummings_iff r)

/-- Exact Fleck–Cummings rank range for POD-RT memory reduction: `r ≤ 5` (`r = 1, ..., 5`),
whereas `r = 6, 7` increase storage relative to BE-SC. -/
theorem mlqdPODRTStorage_lt_fleckCummings_iff (r : ℕ) :
    mlqdPODRTStorage 17 100 8 r < mlqdBESCStorage 17 100 8 ↔ r ≤ 5 :=
  (mlqdPODRTStorage_lt_BESC_iff (by omega) 100 8 r).trans
    (podRemainderGroupStorage_lt_full_fleckCummings_iff r)

/-- One-decimal verification of the POD-I and POD-RT percentage storage reductions on the
Fleck–Cummings grid (`G = 17, J = 100, M = 8`) across all ranks `r ∈ {1, ..., 7}` within
`< 1 / 20` (`0.05` percentage points). -/
theorem table1_fleckCummings_reduction_bounds :
    (|mlqdPODIReductionPct 17 100 8 1 - 68.2| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 2 - 57.5| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 3 - 46.7| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 4 - 35.9| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 5 - 25.2| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 6 - 14.4| < 1 / 20 ∧
     |mlqdPODIReductionPct 17 100 8 7 - 3.7| < 1 / 20) ∧
    (|mlqdPODRTReductionPct 17 100 8 1 - 48.5| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 2 - 37.7| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 3 - 27.0| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 4 - 16.2| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 5 - 5.4| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 6 - (-5.3)| < 1 / 20 ∧
     |mlqdPODRTReductionPct 17 100 8 7 - (-16.1)| < 1 / 20) := by
  simp only [mlqdPODIReductionPct_def, mlqdPODRTReductionPct_def, mlqdBESCStorage_def,
    mlqdPODIStorage_def, mlqdPODRTStorage_def, podIntensityGroupStorage_def,
    podRemainderGroupStorage_def]
  norm_num

/-- 17-group Fleck–Cummings test opacities at reference temperature `kT = 1` across frequency
groups `hν_g = g + 1`. -/
noncomputable def fcTestKappa (g : Fin 17) (_ : Fin 100) : ℝ :=
  fleckCummingsOpacity ((g : ℝ) + 1) 1

/-- 17-group positive Planck emission distribution normalized to `2 * ∑_g B_g = 30 = c * a_R * T^4`
at `c = 30`, `a_R = 1`, `T = 1`. -/
noncomputable def fcTestPlanck (g : Fin 17) (_ : Fin 100) : ℝ :=
  ((g : ℝ) + 1) * (30 / 306)

/-- Concrete 17-group non-quadratic strictly positive angular-spatial intensity field on the
Fleck–Cummings grid (`G = 17, M = 8, J = 100`) using `doubleS4Nodes`. -/
noncomputable def fcNonQuadIntensity (g : Fin 17) (m : Fin 8) (j : Fin 100) : ℝ :=
  ((g : ℝ) + 1) * (2 + ((j : ℝ) + 1) * (doubleS4Nodes m) ^ 4)

private lemma spectrumAvg_const_mul_right {G : ℕ} {a : ℝ} (ha : a ≠ 0) (α H : Fin G → ℝ) :
    spectrumAvg α (fun g ↦ a * H g) = spectrumAvg α H := by
  rw [spectrumAvg_def, spectrumAvg_def]
  have hnum : ∑ g : Fin G, α g * (a * H g) = a * ∑ g : Fin G, α g * H g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  have hden : ∑ g : Fin G, a * H g = a * ∑ g : Fin G, H g := (Finset.mul_sum _ _ _).symm
  rw [hnum, hden, mul_div_mul_left _ _ ha]

/-- **Joint Non-Vacuity Witness on the Fleck–Cummings Grid (`G = 17, J = 100, M = 8`)**:
verifies simultaneously on the physical 6 cm uniform slab (`Δx = 0.06` cm, `Δt = 0.02` ns, `c = 30`,
double-$S_4$ quadrature):
1. positive distinct Fleck–Cummings opacities and positive monotone material energy density;
2. exact storage counts `mlqdBESCStorage 17 100 8 = 17218` with POD-I and POD-RT reduction
   thresholds (`r = 5` reduces, `r = 6` increases for POD-RT);
3. simultaneous satisfaction of BE-FV multigroup LOQD, BE-FV grey LOQD, BE grey MEB, global slab
   total energy conservation, and exact MBE-SC radiative equilibrium;
4. for the non-quadratic 17-group intensity field `fcNonQuadIntensity`, positive scalar fluxes,
   nonzero $P_2$ remainder matrix, remainder rank `≤ 5`, and exact zero-error MBE-SC + POD-RT
   recovery at `r = 5`. -/
theorem fleckCummings_mlqd_witness :
    let Δx : Fin 100 → ℝ := fun _ ↦ 3 / 50
    let T_eq : Fin 100 → ℝ := fun _ ↦ 1
    let E_eq : Fin 17 → Fin 100 → ℝ := fun g j ↦ (2 / 30) * fcTestPlanck g j
    let E_tot_eq : Fin 100 → ℝ := fun j ↦ ∑ g : Fin 17, E_eq g j
    let F_edge_zero : Fin 17 → Fin 101 → ℝ := fun _ _ ↦ 0
    let F_tot_zero : Fin 101 → ℝ := fun _ ↦ 0
    let I_pod : Fin 17 → Fin 8 → Fin 100 → ℝ := fun g m' j' ↦
      podRemainderApproxMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity g)
        (Matrix.canonicalThinSVD
          (p2RemainderMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity g))) 5 j' m'
    (∑ j : Fin 100, Δx j = 6) ∧
    (∀ m : Fin 8, doubleS4Nodes m ≠ 0 ∧ 0 < doubleS4Weights m) ∧
    (∀ g j, 0 < fcTestKappa g j) ∧ fcTestKappa 0 0 ≠ fcTestKappa 1 0 ∧
    0 < fleckCummingsHeatCapacity 1 1 ∧ StrictMono (fleckCummingsEnergyDensity 1 1) ∧
    mlqdBESCStorage 17 100 8 = 17218 ∧
    mlqdPODIStorage 17 100 8 5 < mlqdBESCStorage 17 100 8 ∧
    mlqdPODRTStorage 17 100 8 5 < mlqdBESCStorage 17 100 8 ∧
    mlqdBESCStorage 17 100 8 < mlqdPODRTStorage 17 100 8 6 ∧
    (∀ g j, SatisfiesFVMultigroupLOQDEnergy 30 (1 / 50) Δx E_eq E_eq F_edge_zero fcTestKappa
      (fun g j ↦ fcTestKappa g j * fcTestPlanck g j) g j) ∧
    (∀ j, SatisfiesFVGreyLOQDEnergy 30 (1 / 50) 1 Δx E_eq E_tot_eq E_tot_eq F_tot_zero
      fcTestKappa fcTestPlanck T_eq j) ∧
    (∀ j, SatisfiesFVGreyMEB 30 (1 / 50) 1 (fleckCummingsEnergyDensity 1 1) E_eq E_tot_eq
      fcTestKappa fcTestPlanck T_eq T_eq j) ∧
    (∑ j : Fin 100,
      (Δx j / (1 / 50)) * ((E_tot_eq j + fleckCummingsEnergyDensity 1 1 (T_eq j)) -
        (E_tot_eq j + fleckCummingsEnergyDensity 1 1 (T_eq j))) +
      (F_tot_zero (Fin.last 100) - F_tot_zero 0) = 0) ∧
    p2RemainderMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity 0) ≠ 0 ∧
    (∀ g : Fin 17,
      (∀ j, 0 < discreteScalarFlux doubleS4Weights (fun m ↦ fcNonQuadIntensity g m j)) ∧
      (p2RemainderMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity g)).rank ≤ 5 ∧
      mbeSCSlabSweepAvg 30 (1 / 50) doubleS4Nodes (fcTestKappa g) Δx
          (fun j ↦ fcTestKappa g j * fcTestPlanck g j) (I_pod g)
          (fun m ↦ fcNonQuadIntensity g m 0) (fun m ↦ fcNonQuadIntensity g m 99) =
        mbeSCSlabSweepAvg 30 (1 / 50) doubleS4Nodes (fcTestKappa g) Δx
          (fun j ↦ fcTestKappa g j * fcTestPlanck g j) (fcNonQuadIntensity g)
          (fun m ↦ fcNonQuadIntensity g m 0) (fun m ↦ fcNonQuadIntensity g m 99) ∧
      (∀ m : Fin 8,
        relLInfError
          (fun j ↦ mbeSCSlabSweepAvg 30 (1 / 50) doubleS4Nodes (fcTestKappa g) Δx
            (fun j' ↦ fcTestKappa g j' * fcTestPlanck g j') (fcNonQuadIntensity g)
            (fun m' ↦ fcNonQuadIntensity g m' 0) (fun m' ↦ fcNonQuadIntensity g m' 99) m j)
          (fun j ↦ mbeSCSlabSweepAvg 30 (1 / 50) doubleS4Nodes (fcTestKappa g) Δx
            (fun j' ↦ fcTestKappa g j' * fcTestPlanck g j') (I_pod g)
            (fun m' ↦ fcNonQuadIntensity g m' 0)
            (fun m' ↦ fcNonQuadIntensity g m' 99) m j) = 0)) := by
  dsimp only
  have hdx_sum : ∑ _j : Fin 100, (3 / 50 : ℝ) = 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hkappa_pos : ∀ g j, 0 < fcTestKappa g j := fun g j ↦
    fleckCummingsOpacity_pos (by positivity) zero_lt_one
  have hkappa_ne : fcTestKappa 0 0 ≠ fcTestKappa 1 0 := by
    rw [fcTestKappa, fcTestKappa, fleckCummingsOpacity_def, fleckCummingsOpacity_def]; norm_num
    have hexp1 : 2 < Real.exp (1 : ℝ) := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hinv1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt zero_lt_two hexp1
    linarith [Real.exp_pos (-2 : ℝ)]
  have hsum_idx : (∑ g : Fin 17, ((g : ℝ) + 1)) = 153 := by norm_num [Fin.sum_univ_succ]
  have hPlanck : ∀ j : Fin 100, 2 * ∑ g : Fin 17, fcTestPlanck g j = 30 * 1 * (1 : ℝ) ^ 4 :=
    fun j ↦ by simp only [fcTestPlanck, ← Finset.sum_mul, hsum_idx]; norm_num
  have hB_ne : ∀ j : Fin 100, ∑ g : Fin 17, fcTestPlanck g j ≠ 0 := fun j h0 ↦ by
    have hp := hPlanck j; rw [h0] at hp; norm_num at hp
  have hE_ne : ∀ j : Fin 100, ∑ g : Fin 17, (2 / 30 : ℝ) * fcTestPlanck g j ≠ 0 := fun j ↦ by
    rw [← Finset.mul_sum]; exact mul_ne_zero (by norm_num) (hB_ne j)
  have hMLOQD : ∀ g j, SatisfiesFVMultigroupLOQDEnergy 30 (1 / 50) (fun _ ↦ 3 / 50)
      (fun g j ↦ (2 / 30) * fcTestPlanck g j) (fun g j ↦ (2 / 30) * fcTestPlanck g j)
      (fun _ _ ↦ 0) fcTestKappa (fun g j ↦ fcTestKappa g j * fcTestPlanck g j) g j :=
    fun g j ↦ by rw [satisfiesFVMultigroupLOQDEnergy_iff, fvCellDiv_apply]; ring
  have hGrey : ∀ j, SatisfiesFVGreyLOQDEnergy 30 (1 / 50) 1 (fun _ ↦ 3 / 50)
      (fun g j ↦ (2 / 30) * fcTestPlanck g j)
      (fun j ↦ ∑ g : Fin 17, (2 / 30) * fcTestPlanck g j)
      (fun j ↦ ∑ g : Fin 17, (2 / 30) * fcTestPlanck g j)
      (fun _ ↦ 0) fcTestKappa fcTestPlanck (fun _ ↦ 1) j := fun j ↦
    satisfiesFVGreyLOQDEnergy_of_multigroup (fun g ↦ hMLOQD g j) rfl rfl (fun _ ↦ by simp)
      (fun _ ↦ rfl) (hPlanck j) (hE_ne j) (hB_ne j)
  have hMEB : ∀ j, SatisfiesFVGreyMEB 30 (1 / 50) 1 (fleckCummingsEnergyDensity 1 1)
      (fun g j ↦ (2 / 30) * fcTestPlanck g j)
      (fun j ↦ ∑ g : Fin 17, (2 / 30) * fcTestPlanck g j)
      fcTestKappa fcTestPlanck (fun _ ↦ 1) (fun _ ↦ 1) j := fun j ↦ by
    rw [satisfiesFVGreyMEB_iff, sub_self, mul_zero,
      spectrumAvg_const_mul_right (by norm_num : (2 / 30 : ℝ) ≠ 0), ← Finset.mul_sum]
    have hE1 : (2 / 30 : ℝ) * ∑ g : Fin 17, fcTestPlanck g j = 1 := by linarith [hPlanck j]
    rw [hE1]; ring
  have hRemNe : p2RemainderMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity 0) ≠ 0 := by
    intro h0; apply p2RemainderMatrix_witnessDoubleS4Intensity_ne_zero; ext j m
    have hj := congrFun (congrFun h0 ⟨j.val, by omega⟩) m
    have heqI : (fun m' ↦ witnessDoubleS4Intensity m' j) =
        fun m' ↦ fcNonQuadIntensity 0 m' ⟨j.val, by omega⟩ := by
      ext m'; rw [witnessDoubleS4Intensity_def, fcNonQuadIntensity]; simp
    rw [p2RemainderMatrix_apply, p2RemainderGrid_def, heqI]
    simpa only [p2RemainderMatrix_apply, p2RemainderGrid_def, Matrix.zero_apply] using hj
  refine ⟨hdx_sum, fun m ↦ ⟨doubleS4Nodes_ne_zero m, doubleS4Weights_pos m⟩,
    hkappa_pos, hkappa_ne, fleckCummingsHeatCapacity_pos one_pos one_pos,
    fleckCummingsEnergyDensity_strictMono one_pos one_pos, mlqdBESCStorage_fleckCummings,
    (mlqdPODIStorage_lt_fleckCummings_iff 5).mpr (by decide),
    (mlqdPODRTStorage_lt_fleckCummings_iff 5).mpr (by decide),
    by rw [mlqdPODRTStorage_def, mlqdBESCStorage_def, podRemainderGroupStorage_def]; omega,
    hMLOQD, hGrey, hMEB, fvGlobalTotalEnergyConservation_of_grey hGrey hMEB (fun _ ↦ by norm_num),
    hRemNe, fun g ↦ ?_⟩
  have hpos : ∀ j m, 0 < fcNonQuadIntensity g m j := fun j m ↦ by
    rw [fcNonQuadIntensity]
    have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) ≤ ((j : ℝ) + 1) * (doubleS4Nodes m) ^ 4 := by positivity
    linarith [mul_pos hg (by linarith : (0 : ℝ) < 2 + ((j : ℝ) + 1) * (doubleS4Nodes m) ^ 4)]
  have hflux : ∀ j, 0 < discreteScalarFlux doubleS4Weights (fun m ↦ fcNonQuadIntensity g m j) :=
    fun j ↦ by
      rw [discreteScalarFlux_def]
      exact Finset.sum_pos (fun m _ ↦ mul_pos (hpos j m) (doubleS4Weights_pos m))
        Finset.univ_nonempty
  have hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ fcNonQuadIntensity g m j) ≠ 0 ∨
      ∀ m, fcNonQuadIntensity g m j = 0 := fun j ↦ Or.inl (hflux j).ne'
  have hD' := Matrix.isOrderedThinSVD_canonicalThinSVD
    (p2RemainderMatrix doubleS4Nodes doubleS4Weights (fcNonQuadIntensity g))
  exact ⟨hflux, rank_p2RemainderMatrix_doubleS4_le_five hφ,
    (mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le 30 (1 / 50) (fcTestKappa g)
      (fun _ ↦ 3 / 50) (fun j ↦ fcTestKappa g j * fcTestPlanck g j)
      (fun m ↦ fcNonQuadIntensity g m 0) (fun m ↦ fcNonQuadIntensity g m 99) hφ hD' le_rfl).1,
    (relLInfError_mbeSCSlabSweepAvg_podRT_doubleS4_eq_zero 30 (1 / 50) (fcTestKappa g)
      (fun _ ↦ 3 / 50) (fun j ↦ fcTestKappa g j * fcTestPlanck g j)
      (fun m ↦ fcNonQuadIntensity g m 0) (fun m ↦ fcNonQuadIntensity g m 99) hφ hD' le_rfl).1⟩

end FleckCummingsAndStorage

end Papers.arxiv_2103_02726
