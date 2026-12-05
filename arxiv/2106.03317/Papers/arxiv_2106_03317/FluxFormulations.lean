module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian B. M. Bosma, Francois P. Hamon,
   Brad T. Mallison, Hamdi A. Tchelepi, "Smooth Implicit Hybrid Upwinding for Compositional
   Multiphase Flow in Porous Media", arXiv:2106.03317 (v1), https://arxiv.org/abs/2106.03317,
   DOI: https://doi.org/10.1016/j.cma.2021.114288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Discrete Finite-Volume Flux Formulations

Formalization of the discrete control-volume mass balance, saturation-weighted interface density,
two-point phase potential upwinding (PPU), standard Darcy flux, Total Velocity (TV), Total Mass
Flux (TM), and Modified Appleyard saturation chopping from Sections 3 and 4.1.1 of
Sebastian B. M. Bosma, François P. Hamon, Brad T. Mallison, and Hamdi A. Tchelepi,
*Smooth Implicit Hybrid Upwinding for Compositional Multiphase Flow in Porous Media*
(`arXiv:2106.03317v1`).

## Main declarations (`Papers.arxiv_2106_03317`)

- **Discrete balance**: `discreteMassResidual`, `IsDiscreteMassBalanced`,
  `isDiscreteMassBalanced_iff`, `sum_flux_eq_zero_of_skew`,
  `sum_accumulation_step_eq_sum_source`, `sum_accumulation_eq_dt_mul_sum_source`,
  `sum_components_sum_accumulation_step_eq_sum_source`,
  `sum_components_sum_accumulation_eq_dt_mul_sum_source`.
- **Interface density & potentials**: `satWeightedDensity`, `satWeightedDensity_symm`,
  `satWeightedDensity_zero_right`, `satWeightedDensity_zero_left`,
  `satWeightedDensity_tendsto_zero_right`, `min_le_satWeightedDensity`,
  `satWeightedDensity_le_max`, `regSatWeightedDensity`, `regSatWeightedDensity_symm`,
  `min_le_regSatWeightedDensity`, `regSatWeightedDensity_le_max`,
  `regSatWeightedDensity_tendsto_zero`, `gravityHeadDiff`, `phasePotentialDiff`,
  `capillaryPotentialDiff`.
- **Two-point upwinding**: `upwindSelect`, `ppuMobility`, `ppuMobility_flux_skew`.
- **Standard, TV, and TM fluxes**: `standardPhaseVelocity`, `standardComponentFlux`,
  `totalMobility`, `fractionalFlow`, `sum_fractionalFlow_eq_one`, `totalVelocity`,
  `tvPhaseVelocity`, `tvComponentFlux`, `sum_tvPhaseVelocity_eq_totalVelocity`,
  `tvPhaseVelocity_eq_standardPhaseVelocity`, `ppu_tvPhaseVelocity_eq_standardPhaseVelocity`,
  `ppu_tvComponentFlux_eq_standardComponentFlux`, `sum_tvComponentFlux_eq_sum_phaseMassFlux`,
  `sum_tvComponentFlux_eq_mul_totalVelocity`, `totalMassMobility`, `massFractionalFlow`,
  `discreteTotalMassFlux`, `tmPhaseMassFlux`, `tmComponentFlux`, `sum_tmPhaseMassFlux_eq`,
  `tmPhaseMassFlux_eq_standard`, `sum_tmComponentFlux_eq_sum_phaseMassFlux`,
  `sum_tmComponentFlux_eq_totalMassFlux`, `discreteTotalMassFlux_of_const_density`,
  `tmPhaseMassFlux_of_const_density`.
- **Modified Appleyard chopping**: `choppedStep`, `choppedSaturation`,
  `choppedSaturation_mem_Ioo`, `abs_choppedSaturation_sub_le`, `choppedSaturation_eq_add`.

## Source correspondence

- `3NumericalDiscretization.tex` (``):
  `\eqref{eq:DiscreteSystem}`, `\eqref{eq:FcDiscrete}`, §3.1 (`\eqref{eq:standardMassFlux}`,
  `\eqref{eq:standardPhaseVelocity}`, `\eqref{eq:SaturationAverageDensity}`), §3.2
  (`\eqref{eq:componentFluxTV}`, `\eqref{eq:totalvelocity}`,
  `\eqref{eq:totalVelocityPhaseVelocity}`), §3.3 (`\eqref{eq:phasemassfluxTotForm}`,
  `\eqref{eq:totalmassflux_discretized}`, `\eqref{eq:componentflux_TM}`, `\eqref{eq:TMEqualsTV}`),
  and §3.4 (``).
- `4FluidPropertyTreatment.tex`
  (``, §4.1.1, lines 45–54): `upwindSelect`, `ppuMobility`,
  `ppuMobility_flux_skew`, `ppu_tvPhaseVelocity_eq_standardPhaseVelocity`,
  `ppu_tvComponentFlux_eq_standardComponentFlux`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_03317

open scoped Topology

/-! ### Discrete Backward-Euler Control-Volume Conservation -/

section DiscreteConservation

/-- Backward-Euler control-volume mass balance residual
`V * φ * ((MNew - MOld) / Δt) + (∑ j ∈ neighbors, F j) - V * QNew`. -/
noncomputable def discreteMassResidual {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) : ℝ :=
  V * φ * ((MNew - MOld) / Δt) + (∑ j ∈ neighbors, F j) - V * QNew

theorem discreteMassResidual_def {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) :
    discreteMassResidual V φ Δt MNew MOld neighbors F QNew =
      V * φ * ((MNew - MOld) / Δt) + (∑ j ∈ neighbors, F j) - V * QNew := rfl
@[simp, grind =] theorem discreteMassResidual_empty {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (F : ιCell → ℝ) (QNew : ℝ) :
    discreteMassResidual V φ Δt MNew MOld (∅ : Finset ιCell) F QNew =
      V * φ * ((MNew - MOld) / Δt) - V * QNew := by simp [discreteMassResidual_def]

/-- Predicate asserting that the backward-Euler control-volume mass balance holds on a cell. -/
def IsDiscreteMassBalanced {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) : Prop :=
  discreteMassResidual V φ Δt MNew MOld neighbors F QNew = 0

theorem isDiscreteMassBalanced_def {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) :
    IsDiscreteMassBalanced V φ Δt MNew MOld neighbors F QNew ↔
      discreteMassResidual V φ Δt MNew MOld neighbors F QNew = 0 := Iff.rfl
theorem discreteMassResidual_eq_zero_iff {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) :
    discreteMassResidual V φ Δt MNew MOld neighbors F QNew = 0 ↔
      V * φ * ((MNew - MOld) / Δt) + (∑ j ∈ neighbors, F j) = V * QNew := by
  rw [discreteMassResidual_def, sub_eq_zero]
@[simp, grind =] theorem isDiscreteMassBalanced_iff {ιCell : Type*} (V φ Δt MNew MOld : ℝ)
    (neighbors : Finset ιCell) (F : ιCell → ℝ) (QNew : ℝ) :
    IsDiscreteMassBalanced V φ Δt MNew MOld neighbors F QNew ↔
      V * φ * ((MNew - MOld) / Δt) + (∑ j ∈ neighbors, F j) = V * QNew :=
  (isDiscreteMassBalanced_def _ _ _ _ _ _ _ _).trans
    (discreteMassResidual_eq_zero_iff _ _ _ _ _ _ _ _)

/-- Global cancellation of conservative interface fluxes across a closed, symmetric control-volume
network with skew-symmetric interface fluxes `F j i = -F i j`. -/
theorem sum_flux_eq_zero_of_skew {ιCell : Type*} (cells : Finset ιCell)
    (neighbors : ιCell → Finset ιCell) (F : ιCell → ιCell → ℝ)
    (hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells)
    (hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hSkew : ∀ i ∈ cells, ∀ j ∈ neighbors i, F j i = -F i j) :
    ∑ i ∈ cells, ∑ j ∈ neighbors i, F i j = 0 := by
  classical
  have hSwap :
      ∑ i ∈ cells, ∑ j ∈ neighbors i, F i j = -(∑ i ∈ cells, ∑ j ∈ neighbors i, F i j) := by
    calc
      ∑ i ∈ cells, ∑ j ∈ neighbors i, F i j
          = ∑ i ∈ cells, ∑ j ∈ cells, if j ∈ neighbors i then F i j else 0 :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hClosed i hi)]
      _ = ∑ j ∈ cells, ∑ i ∈ cells, if j ∈ neighbors i then F i j else 0 := Finset.sum_comm
      _ = ∑ j ∈ cells, ∑ i ∈ cells, if i ∈ neighbors j then -F j i else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hij : i ∈ neighbors j
          · have hji : j ∈ neighbors i := (hSymm i hi j hj).mpr hij
            simp [hij, hji, hSkew i hi j hji]
          · have hji : j ∉ neighbors i := fun h ↦ hij ((hSymm i hi j hj).mp h)
            simp [hij, hji]
      _ = ∑ j ∈ cells, -(∑ i ∈ neighbors j, F j i) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hClosed j hj),
              Finset.sum_neg_distrib]
      _ = -(∑ j ∈ cells, ∑ i ∈ neighbors j, F j i) := by rw [Finset.sum_neg_distrib]
  linarith

/-- Global discrete mass conservation: if every cell in `cells` satisfies `IsDiscreteMassBalanced`
under closed, symmetric connectivity and skew-symmetric fluxes, then total accumulation equals
total source. -/
theorem sum_accumulation_step_eq_sum_source {ιCell : Type*} (cells : Finset ιCell)
    (neighbors : ιCell → Finset ιCell) (V φ : ιCell → ℝ) (Δt : ℝ)
    (MNew MOld : ιCell → ℝ) (F : ιCell → ιCell → ℝ) (QNew : ιCell → ℝ)
    (hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells)
    (hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hSkew : ∀ i ∈ cells, ∀ j ∈ neighbors i, F j i = -F i j)
    (hBal : ∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew i) (MOld i) (neighbors i) (F i) (QNew i)) :
    ∑ i ∈ cells, V i * φ i * ((MNew i - MOld i) / Δt) = ∑ i ∈ cells, V i * QNew i := by
  have hSum : (∑ i ∈ cells, V i * φ i * ((MNew i - MOld i) / Δt)) +
      (∑ i ∈ cells, ∑ j ∈ neighbors i, F i j) = ∑ i ∈ cells, V i * QNew i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      (isDiscreteMassBalanced_iff _ _ _ _ _ _ _ _).mp (hBal i hi)
  rw [sum_flux_eq_zero_of_skew cells neighbors F hClosed hSymm hSkew, add_zero] at hSum
  exact hSum

/-- Global discrete mass change over a nonzero time step `Δt ≠ 0`. -/
theorem sum_accumulation_eq_dt_mul_sum_source {ιCell : Type*} (cells : Finset ιCell)
    (neighbors : ιCell → Finset ιCell) (V φ : ιCell → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (MNew MOld : ιCell → ℝ) (F : ιCell → ιCell → ℝ) (QNew : ιCell → ℝ)
    (hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells)
    (hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hSkew : ∀ i ∈ cells, ∀ j ∈ neighbors i, F j i = -F i j)
    (hBal : ∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew i) (MOld i) (neighbors i) (F i) (QNew i)) :
    ∑ i ∈ cells, V i * φ i * (MNew i - MOld i) = Δt * ∑ i ∈ cells, V i * QNew i := by
  have hStep := sum_accumulation_step_eq_sum_source cells neighbors V φ Δt MNew MOld F QNew
    hClosed hSymm hSkew hBal
  calc ∑ i ∈ cells, V i * φ i * (MNew i - MOld i)
      = ∑ i ∈ cells, Δt * (V i * φ i * ((MNew i - MOld i) / Δt)) :=
        Finset.sum_congr rfl fun i _ ↦ by field_simp [hΔt]
    _ = Δt * ∑ i ∈ cells, V i * φ i * ((MNew i - MOld i) / Δt) := (Finset.mul_sum _ _ _).symm
    _ = Δt * ∑ i ∈ cells, V i * QNew i := by rw [hStep]

/-- Coupled multi-component global discrete mass conservation: if every component `c ∈ comps`
and every cell `i ∈ cells` satisfies `IsDiscreteMassBalanced` under closed, symmetric
connectivity and per-component skew-symmetric fluxes, then total accumulation across all
components and cells equals total source. -/
theorem sum_components_sum_accumulation_step_eq_sum_source {ιC ιCell : Type*}
    (comps : Finset ιC) (cells : Finset ιCell) (neighbors : ιCell → Finset ιCell)
    (V φ : ιCell → ℝ) (Δt : ℝ) (MNew MOld : ιC → ιCell → ℝ)
    (F : ιC → ιCell → ιCell → ℝ) (QNew : ιC → ιCell → ℝ)
    (hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells)
    (hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hSkew : ∀ c ∈ comps, ∀ i ∈ cells, ∀ j ∈ neighbors i, F c j i = -F c i j)
    (hBal : ∀ c ∈ comps, ∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew c i) (MOld c i) (neighbors i) (F c i)
        (QNew c i)) :
    ∑ c ∈ comps, ∑ i ∈ cells, V i * φ i * ((MNew c i - MOld c i) / Δt) =
      ∑ c ∈ comps, ∑ i ∈ cells, V i * QNew c i :=
  Finset.sum_congr rfl fun c hc ↦
    sum_accumulation_step_eq_sum_source cells neighbors V φ Δt (MNew c) (MOld c) (F c) (QNew c)
      hClosed hSymm (hSkew c hc) (hBal c hc)

/-- Coupled multi-component global discrete mass change over a nonzero time step `Δt ≠ 0`. -/
theorem sum_components_sum_accumulation_eq_dt_mul_sum_source {ιC ιCell : Type*}
    (comps : Finset ιC) (cells : Finset ιCell) (neighbors : ιCell → Finset ιCell)
    (V φ : ιCell → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (MNew MOld : ιC → ιCell → ℝ)
    (F : ιC → ιCell → ιCell → ℝ) (QNew : ιC → ιCell → ℝ)
    (hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells)
    (hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j)
    (hSkew : ∀ c ∈ comps, ∀ i ∈ cells, ∀ j ∈ neighbors i, F c j i = -F c i j)
    (hBal : ∀ c ∈ comps, ∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew c i) (MOld c i) (neighbors i) (F c i)
        (QNew c i)) :
    ∑ c ∈ comps, ∑ i ∈ cells, V i * φ i * (MNew c i - MOld c i) =
      Δt * ∑ c ∈ comps, ∑ i ∈ cells, V i * QNew c i := by
  calc ∑ c ∈ comps, ∑ i ∈ cells, V i * φ i * (MNew c i - MOld c i)
      = ∑ c ∈ comps, Δt * ∑ i ∈ cells, V i * QNew c i :=
        Finset.sum_congr rfl fun c hc ↦
          sum_accumulation_eq_dt_mul_sum_source cells neighbors V φ hΔt (MNew c) (MOld c) (F c)
            (QNew c) hClosed hSymm (hSkew c hc) (hBal c hc)
    _ = Δt * ∑ c ∈ comps, ∑ i ∈ cells, V i * QNew c i := (Finset.mul_sum _ _ _).symm

end DiscreteConservation

/-! ### Saturation-Weighted Interface Density and Potential Differences -/

section InterfaceQuantities

/-- Saturation-weighted interface phase density `(Si * ρi + Sj * ρj) / (Si + Sj)`. -/
noncomputable def satWeightedDensity (Si Sj ρi ρj : ℝ) : ℝ := (Si * ρi + Sj * ρj) / (Si + Sj)

theorem satWeightedDensity_def (Si Sj ρi ρj : ℝ) :
    satWeightedDensity Si Sj ρi ρj = (Si * ρi + Sj * ρj) / (Si + Sj) := rfl
@[simp, grind =] theorem satWeightedDensity_zero_right {Si : ℝ} (hSi : Si ≠ 0) (ρi ρj : ℝ) :
    satWeightedDensity Si 0 ρi ρj = ρi := by simp [satWeightedDensity_def, hSi]
@[simp, grind =] theorem satWeightedDensity_zero_left {Sj : ℝ} (hSj : Sj ≠ 0) (ρi ρj : ℝ) :
    satWeightedDensity 0 Sj ρi ρj = ρj := by simp [satWeightedDensity_def, hSj]

/-- Symmetry of `satWeightedDensity` under swapping cells $i$ and $j$. -/
theorem satWeightedDensity_symm (Si Sj ρi ρj : ℝ) :
    satWeightedDensity Sj Si ρj ρi = satWeightedDensity Si Sj ρi ρj := by
  rw [satWeightedDensity_def, satWeightedDensity_def, add_comm (Sj * ρj), add_comm Sj]

/-- Reduction of `satWeightedDensity` to a shared density `ρ` when `Si + Sj ≠ 0`. -/
theorem satWeightedDensity_same {Si Sj : ℝ} (hS : Si + Sj ≠ 0) (ρ : ℝ) :
    satWeightedDensity Si Sj ρ ρ = ρ := by rw [satWeightedDensity_def]; field_simp [hS]

/-- Continuity of `satWeightedDensity` as `Sj → 0` while `Si ≠ 0`. -/
theorem satWeightedDensity_tendsto_zero_right {Si : ℝ} (hSi : Si ≠ 0) (ρi ρj : ℝ) :
    Filter.Tendsto (fun Sj ↦ satWeightedDensity Si Sj ρi ρj) (𝓝 0) (𝓝 ρi) := by
  have hNum : Filter.Tendsto (fun Sj : ℝ ↦ Si * ρi + Sj * ρj) (𝓝 0) (𝓝 (Si * ρi + 0 * ρj)) :=
    tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds)
  have hDen : Filter.Tendsto (fun Sj : ℝ ↦ Si + Sj) (𝓝 0) (𝓝 (Si + 0)) :=
    tendsto_const_nhds.add Filter.tendsto_id
  have hDiv : Filter.Tendsto (fun Sj : ℝ ↦ (Si * ρi + Sj * ρj) / (Si + Sj)) (𝓝 0)
      (𝓝 ((Si * ρi + 0 * ρj) / (Si + 0))) := hNum.div hDen (by simpa using hSi)
  simpa [satWeightedDensity_def, hSi] using hDiv

/-- Continuity of `satWeightedDensity` as `Si → 0` while `Sj ≠ 0`. -/
theorem satWeightedDensity_tendsto_zero_left {Sj : ℝ} (hSj : Sj ≠ 0) (ρi ρj : ℝ) :
    Filter.Tendsto (fun Si ↦ satWeightedDensity Si Sj ρi ρj) (𝓝 0) (𝓝 ρj) := by
  simpa [satWeightedDensity_symm] using satWeightedDensity_tendsto_zero_right hSj ρj ρi

/-- Whenever `Si ≠ 0` and `ρi ≠ ρj`, `satWeightedDensity Si 0 ρi ρj` avoids `(ρi + ρj) / 2`. -/
theorem satWeightedDensity_zero_right_ne_arithMean {Si : ℝ} (hSi : Si ≠ 0)
    {ρi ρj : ℝ} (hρ : ρi ≠ ρj) : satWeightedDensity Si 0 ρi ρj ≠ (ρi + ρj) / 2 := by
  rw [satWeightedDensity_zero_right hSi]; exact fun hEq ↦ hρ (by linarith)

/-- Lower convex-hull bound `min ρi ρj ≤ satWeightedDensity Si Sj ρi ρj`. -/
theorem min_le_satWeightedDensity {Si Sj : ℝ} (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hSum : 0 < Si + Sj) (ρi ρj : ℝ) : min ρi ρj ≤ satWeightedDensity Si Sj ρi ρj := by
  rw [satWeightedDensity_def, le_div_iff₀ hSum]
  linarith [mul_le_mul_of_nonneg_right (min_le_left ρi ρj) hSi,
    mul_le_mul_of_nonneg_right (min_le_right ρi ρj) hSj]

/-- Upper convex-hull bound `satWeightedDensity Si Sj ρi ρj ≤ max ρi ρj`. -/
theorem satWeightedDensity_le_max {Si Sj : ℝ} (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hSum : 0 < Si + Sj) (ρi ρj : ℝ) : satWeightedDensity Si Sj ρi ρj ≤ max ρi ρj := by
  rw [satWeightedDensity_def, div_le_iff₀ hSum]
  linarith [mul_le_mul_of_nonneg_right (le_max_left ρi ρj) hSi,
    mul_le_mul_of_nonneg_right (le_max_right ρi ρj) hSj]

/-- Nonnegativity of `satWeightedDensity` for nonnegative saturations and densities. -/
theorem satWeightedDensity_nonneg {Si Sj ρi ρj : ℝ} (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hρi : 0 ≤ ρi) (hρj : 0 ≤ ρj) : 0 ≤ satWeightedDensity Si Sj ρi ρj :=
  div_nonneg (add_nonneg (mul_nonneg hSi hρi) (mul_nonneg hSj hρj)) (add_nonneg hSi hSj)

/-- Positivity of `satWeightedDensity` for nonnegative saturations with positive sum and positive
densities. -/
theorem satWeightedDensity_pos {Si Sj ρi ρj : ℝ} (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hSum : 0 < Si + Sj) (hρi : 0 < ρi) (hρj : 0 < ρj) :
    0 < satWeightedDensity Si Sj ρi ρj :=
  (lt_min hρi hρj).trans_le (min_le_satWeightedDensity hSi hSj hSum ρi ρj)

/-- Regularized saturation-weighted interface density
`((Si + ε) * ρi + (Sj + ε) * ρj) / (Si + Sj + 2 * ε)`. -/
noncomputable def regSatWeightedDensity (ε Si Sj ρi ρj : ℝ) : ℝ :=
  ((Si + ε) * ρi + (Sj + ε) * ρj) / (Si + Sj + 2 * ε)

theorem regSatWeightedDensity_def (ε Si Sj ρi ρj : ℝ) :
    regSatWeightedDensity ε Si Sj ρi ρj =
      ((Si + ε) * ρi + (Sj + ε) * ρj) / (Si + Sj + 2 * ε) := rfl
/-- Identification of `regSatWeightedDensity` with `satWeightedDensity` at shifted weights. -/
theorem regSatWeightedDensity_eq_satWeightedDensity (ε Si Sj ρi ρj : ℝ) :
    regSatWeightedDensity ε Si Sj ρi ρj = satWeightedDensity (Si + ε) (Sj + ε) ρi ρj := by
  rw [regSatWeightedDensity_def, satWeightedDensity_def]; ring
/-- Symmetry of `regSatWeightedDensity` under swapping cells $i$ and $j$. -/
theorem regSatWeightedDensity_symm (ε Si Sj ρi ρj : ℝ) :
    regSatWeightedDensity ε Sj Si ρj ρi = regSatWeightedDensity ε Si Sj ρi ρj := by
  simp only [regSatWeightedDensity_eq_satWeightedDensity, satWeightedDensity_symm]
/-- At `Si = 0, Sj = 0` with `ε ≠ 0`, `regSatWeightedDensity` reduces to `(ρi + ρj) / 2`. -/
theorem regSatWeightedDensity_zero_zero {ε : ℝ} (hε : ε ≠ 0) (ρi ρj : ℝ) :
    regSatWeightedDensity ε 0 0 ρi ρj = (ρi + ρj) / 2 := by
  rw [regSatWeightedDensity_def]; field_simp [hε]; ring
/-- Lower convex-hull bound `min ρi ρj ≤ regSatWeightedDensity ε Si Sj ρi ρj`. -/
theorem min_le_regSatWeightedDensity {ε Si Sj : ℝ} (hε : 0 < ε) (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (ρi ρj : ℝ) : min ρi ρj ≤ regSatWeightedDensity ε Si Sj ρi ρj := by
  rw [regSatWeightedDensity_eq_satWeightedDensity]
  exact min_le_satWeightedDensity (by linarith) (by linarith) (by linarith) ρi ρj
/-- Upper convex-hull bound `regSatWeightedDensity ε Si Sj ρi ρj ≤ max ρi ρj`. -/
theorem regSatWeightedDensity_le_max {ε Si Sj : ℝ} (hε : 0 < ε) (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (ρi ρj : ℝ) : regSatWeightedDensity ε Si Sj ρi ρj ≤ max ρi ρj := by
  rw [regSatWeightedDensity_eq_satWeightedDensity]
  exact satWeightedDensity_le_max (by linarith) (by linarith) (by linarith) ρi ρj

/-- Convergence of `regSatWeightedDensity` to `satWeightedDensity` as `ε → 0` when
`Si + Sj ≠ 0`. -/
theorem regSatWeightedDensity_tendsto_zero {Si Sj : ℝ} (hS : Si + Sj ≠ 0) (ρi ρj : ℝ) :
    Filter.Tendsto (fun ε ↦ regSatWeightedDensity ε Si Sj ρi ρj) (𝓝 0)
      (𝓝 (satWeightedDensity Si Sj ρi ρj)) := by
  have hNum : Filter.Tendsto (fun ε : ℝ ↦ (Si + ε) * ρi + (Sj + ε) * ρj) (𝓝 0)
      (𝓝 ((Si + 0) * ρi + (Sj + 0) * ρj)) :=
    ((tendsto_const_nhds.add Filter.tendsto_id).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.add Filter.tendsto_id).mul tendsto_const_nhds)
  have hDen : Filter.Tendsto (fun ε : ℝ ↦ Si + Sj + 2 * ε) (𝓝 0) (𝓝 (Si + Sj + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul Filter.tendsto_id)
  have hDiv : Filter.Tendsto (fun ε : ℝ ↦ ((Si + ε) * ρi + (Sj + ε) * ρj) / (Si + Sj + 2 * ε))
      (𝓝 0) (𝓝 (((Si + 0) * ρi + (Sj + 0) * ρj) / (Si + Sj + 2 * 0))) :=
    hNum.div hDen (by simpa using hS)
  simpa [regSatWeightedDensity_def, satWeightedDensity_def] using hDiv

/-- Discrete interface gravity potential difference `ρij * g * Δz`. -/
noncomputable def gravityHeadDiff (ρij g Δz : ℝ) : ℝ := ρij * g * Δz
theorem gravityHeadDiff_def (ρij g Δz : ℝ) : gravityHeadDiff ρij g Δz = ρij * g * Δz := rfl
@[simp, grind =] theorem gravityHeadDiff_zero_dz (ρij g : ℝ) : gravityHeadDiff ρij g 0 = 0 := by
  simp [gravityHeadDiff_def]
/-- Antisymmetry of `gravityHeadDiff` under interface reversal `Δz ↦ -Δz`. -/
theorem gravityHeadDiff_neg_dz (ρij g Δz : ℝ) :
    gravityHeadDiff ρij g (-Δz) = -gravityHeadDiff ρij g Δz := by
  rw [gravityHeadDiff_def, gravityHeadDiff_def]; ring

/-- Discrete phase potential difference `ΔpL - gL`. -/
noncomputable def phasePotentialDiff (ΔpL gL : ℝ) : ℝ := ΔpL - gL
theorem phasePotentialDiff_def (ΔpL gL : ℝ) : phasePotentialDiff ΔpL gL = ΔpL - gL := rfl
@[simp, grind =] theorem phasePotentialDiff_zero : phasePotentialDiff 0 0 = 0 := by
  simp [phasePotentialDiff_def]
/-- Antisymmetry of `phasePotentialDiff` under interface reversal. -/
theorem phasePotentialDiff_neg (ΔpL gL : ℝ) :
    phasePotentialDiff (-ΔpL) (-gL) = -phasePotentialDiff ΔpL gL := by
  rw [phasePotentialDiff_def, phasePotentialDiff_def]; ring

/-- Discrete phase potential difference `(Δp - ΔpcapL) - gL` with capillary pressure difference. -/
noncomputable def capillaryPotentialDiff (Δp ΔpcapL gL : ℝ) : ℝ := (Δp - ΔpcapL) - gL
theorem capillaryPotentialDiff_def (Δp ΔpcapL gL : ℝ) :
    capillaryPotentialDiff Δp ΔpcapL gL = (Δp - ΔpcapL) - gL := rfl
@[simp, grind =] theorem capillaryPotentialDiff_zero : capillaryPotentialDiff 0 0 0 = 0 := by
  simp [capillaryPotentialDiff_def]
/-- Identification of `capillaryPotentialDiff` with `phasePotentialDiff (Δp - ΔpcapL) gL`. -/
theorem capillaryPotentialDiff_eq_phasePotentialDiff (Δp ΔpcapL gL : ℝ) :
    capillaryPotentialDiff Δp ΔpcapL gL = phasePotentialDiff (Δp - ΔpcapL) gL := rfl
/-- Antisymmetry of `capillaryPotentialDiff` under interface reversal. -/
theorem capillaryPotentialDiff_neg (Δp ΔpcapL gL : ℝ) :
    capillaryPotentialDiff (-Δp) (-ΔpcapL) (-gL) = -capillaryPotentialDiff Δp ΔpcapL gL := by
  rw [capillaryPotentialDiff_def, capillaryPotentialDiff_def]; ring
/-- Difference of two capillary phase potential differences eliminates `Δp`. -/
theorem capillaryPotentialDiff_sub_capillaryPotentialDiff (Δp ΔpcapM ΔpcapL gM gL : ℝ) :
    capillaryPotentialDiff Δp ΔpcapM gM - capillaryPotentialDiff Δp ΔpcapL gL =
      -(gM - gL) - (ΔpcapM - ΔpcapL) := by
  rw [capillaryPotentialDiff_def, capillaryPotentialDiff_def]; ring

end InterfaceQuantities

/-! ### Two-Point Upstream Selector and PPU Mobility -/

section UpwindAndPPU

/-- Two-point upstream selector choosing `valI` when `0 ≤ ω` and `valJ` when `ω < 0`. -/
noncomputable def upwindSelect (ω valI valJ : ℝ) : ℝ := if 0 ≤ ω then valI else valJ

theorem upwindSelect_def (ω valI valJ : ℝ) :
    upwindSelect ω valI valJ = if 0 ≤ ω then valI else valJ := rfl
@[simp, grind =] theorem upwindSelect_of_nonneg {ω : ℝ} (hω : 0 ≤ ω) (valI valJ : ℝ) :
    upwindSelect ω valI valJ = valI := by simp [upwindSelect_def, hω]
@[simp, grind =] theorem upwindSelect_of_neg {ω : ℝ} (hω : ω < 0) (valI valJ : ℝ) :
    upwindSelect ω valI valJ = valJ := by simp [upwindSelect_def, not_le.mpr hω]
@[simp, grind =] theorem upwindSelect_same (ω val : ℝ) : upwindSelect ω val val = val := by
  rw [upwindSelect_def]; split_ifs <;> rfl
/-- Lower bound `min valI valJ ≤ upwindSelect ω valI valJ`. -/
theorem min_le_upwindSelect (ω valI valJ : ℝ) : min valI valJ ≤ upwindSelect ω valI valJ := by
  by_cases hω : 0 ≤ ω <;> simp [upwindSelect_def, hω]
/-- Upper bound `upwindSelect ω valI valJ ≤ max valI valJ`. -/
theorem upwindSelect_le_max (ω valI valJ : ℝ) : upwindSelect ω valI valJ ≤ max valI valJ := by
  by_cases hω : 0 ≤ ω <;> simp [upwindSelect_def, hω]
/-- Nonnegativity of `upwindSelect` when both cell values are nonnegative. -/
theorem upwindSelect_nonneg {ω valI valJ : ℝ} (hI : 0 ≤ valI) (hJ : 0 ≤ valJ) :
    0 ≤ upwindSelect ω valI valJ := (le_min hI hJ).trans (min_le_upwindSelect ω valI valJ)
/-- Strict positivity of `upwindSelect` when both cell values are strictly positive. -/
theorem upwindSelect_pos {ω valI valJ : ℝ} (hI : 0 < valI) (hJ : 0 < valJ) :
    0 < upwindSelect ω valI valJ := (lt_min hI hJ).trans_le (min_le_upwindSelect ω valI valJ)

/-- Skew-symmetry of `upwindSelect (-ω) valJ valI * (-ω)` for all `ω : ℝ`. -/
theorem upwindSelect_mul_neg (ω valI valJ : ℝ) :
    upwindSelect (-ω) valJ valI * (-ω) = -(upwindSelect ω valI valJ * ω) := by
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · simp [hω, (by linarith : 0 ≤ -ω)]
  · simp
  · simp [hω.le, (by linarith : -ω < 0)]

/-- Phase Potential Upwinding (PPU) mobility selecting `lamI` when `0 ≤ ΔΦ` and `lamJ` when
`ΔΦ < 0`. -/
noncomputable def ppuMobility (ΔΦ lamI lamJ : ℝ) : ℝ := upwindSelect ΔΦ lamI lamJ

theorem ppuMobility_def (ΔΦ lamI lamJ : ℝ) :
    ppuMobility ΔΦ lamI lamJ = upwindSelect ΔΦ lamI lamJ := rfl
@[simp, grind =] theorem ppuMobility_of_nonneg {ΔΦ : ℝ} (h : 0 ≤ ΔΦ) (lamI lamJ : ℝ) :
    ppuMobility ΔΦ lamI lamJ = lamI := by rw [ppuMobility_def, upwindSelect_of_nonneg h]
@[simp, grind =] theorem ppuMobility_of_neg {ΔΦ : ℝ} (h : ΔΦ < 0) (lamI lamJ : ℝ) :
    ppuMobility ΔΦ lamI lamJ = lamJ := by rw [ppuMobility_def, upwindSelect_of_neg h]
@[simp, grind =] theorem ppuMobility_same (ΔΦ val : ℝ) : ppuMobility ΔΦ val val = val := by
  rw [ppuMobility_def, upwindSelect_same]
/-- Lower bound `min lamI lamJ ≤ ppuMobility ΔΦ lamI lamJ`. -/
theorem min_le_ppuMobility (ΔΦ lamI lamJ : ℝ) : min lamI lamJ ≤ ppuMobility ΔΦ lamI lamJ :=
  min_le_upwindSelect ΔΦ lamI lamJ
/-- Upper bound `ppuMobility ΔΦ lamI lamJ ≤ max lamI lamJ`. -/
theorem ppuMobility_le_max (ΔΦ lamI lamJ : ℝ) : ppuMobility ΔΦ lamI lamJ ≤ max lamI lamJ :=
  upwindSelect_le_max ΔΦ lamI lamJ
/-- Nonnegativity of `ppuMobility` when both cell mobilities are nonnegative. -/
theorem ppuMobility_nonneg {ΔΦ lamI lamJ : ℝ} (hi : 0 ≤ lamI) (hj : 0 ≤ lamJ) :
    0 ≤ ppuMobility ΔΦ lamI lamJ := upwindSelect_nonneg hi hj
/-- Strict positivity of `ppuMobility` when both cell mobilities are strictly positive. -/
theorem ppuMobility_pos {ΔΦ lamI lamJ : ℝ} (hi : 0 < lamI) (hj : 0 < lamJ) :
    0 < ppuMobility ΔΦ lamI lamJ := upwindSelect_pos hi hj

/-- Skew-symmetry of the PPU Darcy flux `T * ppuMobility ΔΦ lamI lamJ * ΔΦ` under cell reversal. -/
theorem ppuMobility_flux_skew (T ΔΦ lamI lamJ : ℝ) :
    T * ppuMobility (-ΔΦ) lamJ lamI * (-ΔΦ) = -(T * ppuMobility ΔΦ lamI lamJ * ΔΦ) := by
  rw [ppuMobility_def, ppuMobility_def]
  calc T * upwindSelect (-ΔΦ) lamJ lamI * (-ΔΦ)
      = T * (upwindSelect (-ΔΦ) lamJ lamI * (-ΔΦ)) := by ring
    _ = T * -(upwindSelect ΔΦ lamI lamJ * ΔΦ) := by rw [upwindSelect_mul_neg]
    _ = -(T * upwindSelect ΔΦ lamI lamJ * ΔΦ) := by ring

end UpwindAndPPU

/-! ### Standard, Total Velocity (TV), and Total Mass Flux (TM) Formulations -/

section FluxFormulations

/-! #### Standard Darcy Flux Formulation -/

/-- Standard Darcy discrete phase velocity `T * lamSt * ΔΦ`. -/
noncomputable def standardPhaseVelocity (T lamSt ΔΦ : ℝ) : ℝ := T * lamSt * ΔΦ

theorem standardPhaseVelocity_def (T lamSt ΔΦ : ℝ) :
    standardPhaseVelocity T lamSt ΔΦ = T * lamSt * ΔΦ := rfl
@[simp, grind =] theorem standardPhaseVelocity_zero_trans (lamSt ΔΦ : ℝ) :
    standardPhaseVelocity 0 lamSt ΔΦ = 0 := by simp [standardPhaseVelocity_def]
@[simp, grind =] theorem standardPhaseVelocity_zero_mob (T ΔΦ : ℝ) :
    standardPhaseVelocity T 0 ΔΦ = 0 := by simp [standardPhaseVelocity_def]
@[simp, grind =] theorem standardPhaseVelocity_zero_diff (T lamSt : ℝ) :
    standardPhaseVelocity T lamSt 0 = 0 := by simp [standardPhaseVelocity_def]

/-- Sign reversal of `standardPhaseVelocity` under `ΔΦ ↦ -ΔΦ`. -/
theorem standardPhaseVelocity_neg_diff (T lamSt ΔΦ : ℝ) :
    standardPhaseVelocity T lamSt (-ΔΦ) = -standardPhaseVelocity T lamSt ΔΦ := by
  rw [standardPhaseVelocity_def, standardPhaseVelocity_def]; ring

/-- Skew-symmetry of `standardPhaseVelocity` with PPU mobility under cell reversal. -/
theorem standardPhaseVelocity_ppu_skew (T ΔΦ lamI lamJ : ℝ) :
    standardPhaseVelocity T (ppuMobility (-ΔΦ) lamJ lamI) (-ΔΦ) =
      -standardPhaseVelocity T (ppuMobility ΔΦ lamI lamJ) ΔΦ := by
  rw [standardPhaseVelocity_def, standardPhaseVelocity_def]
  exact ppuMobility_flux_skew T ΔΦ lamI lamJ

/-- Standard discrete component mass flux
`∑ l ∈ phases, xSt l * ρSt l * standardPhaseVelocity T (lamSt l) (ΔΦ l)`. -/
noncomputable def standardComponentFlux {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (xSt ρSt lamSt ΔΦ : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, xSt l * ρSt l * standardPhaseVelocity T (lamSt l) (ΔΦ l)

theorem standardComponentFlux_def {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (xSt ρSt lamSt ΔΦ : ιP → ℝ) :
    standardComponentFlux phases T xSt ρSt lamSt ΔΦ =
      ∑ l ∈ phases, xSt l * ρSt l * standardPhaseVelocity T (lamSt l) (ΔΦ l) := rfl
@[simp, grind =] theorem standardComponentFlux_empty {ιP : Type*} (T : ℝ)
    (xSt ρSt lamSt ΔΦ : ιP → ℝ) :
    standardComponentFlux (∅ : Finset ιP) T xSt ρSt lamSt ΔΦ = 0 := by
  simp [standardComponentFlux_def]
@[simp, grind =] theorem standardComponentFlux_zero_trans {ιP : Type*} (phases : Finset ιP)
    (xSt ρSt lamSt ΔΦ : ιP → ℝ) :
    standardComponentFlux phases 0 xSt ρSt lamSt ΔΦ = 0 := by simp [standardComponentFlux_def]

/-- Skew-symmetry of `standardComponentFlux` when `x`, `ρ`, and `lam` are upwinded by `ΔΦ`. -/
theorem standardComponentFlux_ppu_skew {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (xi xj ρi ρj lamI lamJ ΔΦ : ιP → ℝ) :
    standardComponentFlux phases T
      (fun l ↦ upwindSelect (-ΔΦ l) (xj l) (xi l))
      (fun l ↦ upwindSelect (-ΔΦ l) (ρj l) (ρi l))
      (fun l ↦ ppuMobility (-ΔΦ l) (lamJ l) (lamI l)) (fun l ↦ -ΔΦ l) =
      -standardComponentFlux phases T
        (fun l ↦ upwindSelect (ΔΦ l) (xi l) (xj l))
        (fun l ↦ upwindSelect (ΔΦ l) (ρi l) (ρj l))
        (fun l ↦ ppuMobility (ΔΦ l) (lamI l) (lamJ l)) ΔΦ := by
  rw [standardComponentFlux_def, standardComponentFlux_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases lt_trichotomy (ΔΦ l) 0 with h | h | h
  · simp [standardPhaseVelocity_def, h, (by linarith : 0 ≤ -ΔΦ l)]
  · simp [standardPhaseVelocity_def, h]
  · simp [standardPhaseVelocity_def, h.le, (by linarith : -ΔΦ l < 0)]

/-! #### Total Velocity (TV) Formulation -/

/-- Total phase mobility `∑ l ∈ phases, lam l`. -/
noncomputable def totalMobility {ιP : Type*} (phases : Finset ιP) (lam : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, lam l

theorem totalMobility_def {ιP : Type*} (phases : Finset ιP) (lam : ιP → ℝ) :
    totalMobility phases lam = ∑ l ∈ phases, lam l := rfl
@[simp, grind =] theorem totalMobility_empty {ιP : Type*} (lam : ιP → ℝ) :
    totalMobility (∅ : Finset ιP) lam = 0 := by simp [totalMobility_def]
/-- Nonnegativity of `totalMobility` for nonnegative phase mobilities on `phases`. -/
theorem totalMobility_nonneg {ιP : Type*} {phases : Finset ιP} {lam : ιP → ℝ}
    (hlam : ∀ l ∈ phases, 0 ≤ lam l) : 0 ≤ totalMobility phases lam := Finset.sum_nonneg hlam
/-- Positivity of `totalMobility` when mobilities are nonnegative and one phase is positive. -/
theorem totalMobility_pos {ιP : Type*} {phases : Finset ιP} {lam : ιP → ℝ}
    (hNonneg : ∀ l ∈ phases, 0 ≤ lam l) (hPos : ∃ l ∈ phases, 0 < lam l) :
    0 < totalMobility phases lam := by
  obtain ⟨l₀, hl₀, hlam₀⟩ := hPos
  rw [totalMobility_def]
  exact Finset.sum_pos' hNonneg ⟨l₀, hl₀, hlam₀⟩

/-- Fractional flow function `lam l / totalMobility phases lam` for phase `l`. -/
noncomputable def fractionalFlow {ιP : Type*} (phases : Finset ιP) (lam : ιP → ℝ) (l : ιP) : ℝ :=
  lam l / totalMobility phases lam

theorem fractionalFlow_def {ιP : Type*} (phases : Finset ιP) (lam : ιP → ℝ) (l : ιP) :
    fractionalFlow phases lam l = lam l / totalMobility phases lam := rfl
/-- Vanishing of `fractionalFlow phases lam l` when `lam l = 0`. -/
theorem fractionalFlow_eq_zero_of_eq_zero {ιP : Type*} (phases : Finset ιP) {lam : ιP → ℝ}
    {l : ιP} (h : lam l = 0) : fractionalFlow phases lam l = 0 := by simp [fractionalFlow_def, h]
/-- Nonnegativity of `fractionalFlow` when all mobilities on `phases` and `lam l` are
nonnegative. -/
theorem fractionalFlow_nonneg {ιP : Type*} {phases : Finset ιP} {lam : ιP → ℝ}
    (hNonneg : ∀ m ∈ phases, 0 ≤ lam m) {l : ιP} (hl : 0 ≤ lam l) :
    0 ≤ fractionalFlow phases lam l := by
  rw [fractionalFlow_def]; exact div_nonneg hl (totalMobility_nonneg hNonneg)
/-- Upper bound `fractionalFlow phases lam l ≤ 1` for `l ∈ phases` under nonnegative phase
mobilities. -/
theorem fractionalFlow_le_one {ιP : Type*} {phases : Finset ιP} {lam : ιP → ℝ}
    (hNonneg : ∀ m ∈ phases, 0 ≤ lam m) {l : ιP} (hl : l ∈ phases) :
    fractionalFlow phases lam l ≤ 1 := by
  rw [fractionalFlow_def]
  rcases eq_or_lt_of_le (totalMobility_nonneg hNonneg) with hZero | hPos
  · simp [← hZero]
  · rw [div_le_one hPos, totalMobility_def]; exact Finset.single_le_sum hNonneg hl

/-- Partition-of-unity identity `∑ l ∈ phases, fractionalFlow phases lam l = 1`. -/
theorem sum_fractionalFlow_eq_one {ιP : Type*} (phases : Finset ιP) (lam : ιP → ℝ)
    (hlam : totalMobility phases lam ≠ 0) :
    ∑ l ∈ phases, fractionalFlow phases lam l = 1 := by
  rw [totalMobility_def] at hlam
  simp only [fractionalFlow_def, totalMobility_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hlam

/-- Discrete total velocity `T * ∑ l ∈ phases, lamF l * ΔΦ l`. -/
noncomputable def totalVelocity {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (lamF ΔΦ : ιP → ℝ) : ℝ := T * ∑ l ∈ phases, lamF l * ΔΦ l

theorem totalVelocity_def {ιP : Type*} (phases : Finset ιP) (T : ℝ) (lamF ΔΦ : ιP → ℝ) :
    totalVelocity phases T lamF ΔΦ = T * ∑ l ∈ phases, lamF l * ΔΦ l := rfl
@[simp, grind =] theorem totalVelocity_empty {ιP : Type*} (T : ℝ) (lamF ΔΦ : ιP → ℝ) :
    totalVelocity (∅ : Finset ιP) T lamF ΔΦ = 0 := by simp [totalVelocity_def]
@[simp, grind =] theorem totalVelocity_zero_trans {ιP : Type*} (phases : Finset ιP)
    (lamF ΔΦ : ιP → ℝ) : totalVelocity phases 0 lamF ΔΦ = 0 := by simp [totalVelocity_def]

/-- Expression of `totalVelocity` as the sum of standard Darcy phase velocities. -/
theorem totalVelocity_eq_sum_standardPhaseVelocity {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (lamF ΔΦ : ιP → ℝ) :
    totalVelocity phases T lamF ΔΦ = ∑ l ∈ phases, standardPhaseVelocity T (lamF l) (ΔΦ l) := by
  rw [totalVelocity_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [standardPhaseVelocity_def]; ring

/-- Total Velocity (TV) phase velocity combining fractional total velocity with buoyancy and
capillary counter-current differences. -/
noncomputable def tvPhaseVelocity {ιP : Type*} (phases : Finset ιP) (T ut : ℝ)
    (lamT gDiff pcapDiff : ιP → ℝ) (l : ιP) : ℝ :=
  fractionalFlow phases lamT l * ut +
    T * (∑ m ∈ phases, (lamT l * lamT m / totalMobility phases lamT) * (gDiff m - gDiff l)) +
    T * (∑ m ∈ phases, (lamT l * lamT m / totalMobility phases lamT) * (pcapDiff m - pcapDiff l))

theorem tvPhaseVelocity_def {ιP : Type*} (phases : Finset ιP) (T ut : ℝ)
    (lamT gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    tvPhaseVelocity phases T ut lamT gDiff pcapDiff l =
      fractionalFlow phases lamT l * ut +
        T * (∑ m ∈ phases, (lamT l * lamT m / totalMobility phases lamT) * (gDiff m - gDiff l)) +
        T * (∑ m ∈ phases,
          (lamT l * lamT m / totalMobility phases lamT) * (pcapDiff m - pcapDiff l)) := rfl

/-- Total Velocity (TV) discrete component mass flux `∑ l ∈ phases, xT l * ρT l * uTV l`. -/
noncomputable def tvComponentFlux {ιP : Type*} (phases : Finset ιP)
    (xT ρT uTV : ιP → ℝ) : ℝ := ∑ l ∈ phases, xT l * ρT l * uTV l

theorem tvComponentFlux_def {ιP : Type*} (phases : Finset ιP) (xT ρT uTV : ιP → ℝ) :
    tvComponentFlux phases xT ρT uTV = ∑ l ∈ phases, xT l * ρT l * uTV l := rfl
@[simp, grind =] theorem tvComponentFlux_empty {ιP : Type*} (xT ρT uTV : ιP → ℝ) :
    tvComponentFlux (∅ : Finset ιP) xT ρT uTV = 0 := by simp [tvComponentFlux_def]

private lemma sum_sum_symm_mul_sub_eq_zero {ιP : Type*} (s : Finset ιP)
    (w f : ιP → ℝ) (C : ℝ) : ∑ l ∈ s, ∑ m ∈ s, (w l * w m / C) * (f m - f l) = 0 := by
  have hSwap : ∑ l ∈ s, ∑ m ∈ s, (w l * w m / C) * (f m - f l) =
      -(∑ l ∈ s, ∑ m ∈ s, (w l * w m / C) * (f m - f l)) := by
    calc ∑ l ∈ s, ∑ m ∈ s, (w l * w m / C) * (f m - f l)
        = ∑ m ∈ s, ∑ l ∈ s, (w l * w m / C) * (f m - f l) := Finset.sum_comm
      _ = ∑ m ∈ s, ∑ l ∈ s, -((w m * w l / C) * (f l - f m)) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = -(∑ m ∈ s, ∑ l ∈ s, (w m * w l / C) * (f l - f m)) := by
          simp only [Finset.sum_neg_distrib]
  linarith

/-- Redistribution identity: when `totalMobility phases lamT ≠ 0`, TV phase velocities sum to
`ut`. -/
theorem sum_tvPhaseVelocity_eq_totalVelocity {ιP : Type*} (phases : Finset ιP) (T ut : ℝ)
    (lamT gDiff pcapDiff : ιP → ℝ) (hlam : totalMobility phases lamT ≠ 0) :
    ∑ l ∈ phases, tvPhaseVelocity phases T ut lamT gDiff pcapDiff l = ut := by
  simp only [tvPhaseVelocity_def, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_fractionalFlow_eq_one phases lamT hlam,
    sum_sum_symm_mul_sub_eq_zero phases lamT gDiff (totalMobility phases lamT),
    sum_sum_symm_mul_sub_eq_zero phases lamT pcapDiff (totalMobility phases lamT)]
  ring

/-- Equivalence between `tvPhaseVelocity` (with shared mobility `lam`) and `standardPhaseVelocity`
when `totalMobility phases lam ≠ 0` and potentials share a reference pressure difference `Δp`. -/
theorem tvPhaseVelocity_eq_standardPhaseVelocity {ιP : Type*} (phases : Finset ιP)
    (T Δp : ℝ) (lam gDiff pcapDiff ΔΦ : ιP → ℝ) (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    tvPhaseVelocity phases T (totalVelocity phases T lam ΔΦ) lam gDiff pcapDiff l =
      standardPhaseVelocity T (lam l) (ΔΦ l) := by
  rw [tvPhaseVelocity_def, fractionalFlow_def, totalVelocity_def, standardPhaseVelocity_def]
  set Λt := totalMobility phases lam
  have hCombine : (lam l / Λt) * (T * ∑ m ∈ phases, lam m * ΔΦ m) +
      T * ∑ m ∈ phases, (lam l * lam m / Λt) * (gDiff m - gDiff l) +
      T * ∑ m ∈ phases, (lam l * lam m / Λt) * (pcapDiff m - pcapDiff l) =
      T * (lam l / Λt) *
        ∑ m ∈ phases, lam m * (ΔΦ m + (gDiff m - gDiff l) + (pcapDiff m - pcapDiff l)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hInner : ∑ m ∈ phases, lam m * (ΔΦ m + (gDiff m - gDiff l) + (pcapDiff m - pcapDiff l)) =
      ∑ m ∈ phases, lam m * ΔΦ l :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [hΦ m hm, hΦ l hl, capillaryPotentialDiff_def, capillaryPotentialDiff_def]; ring
  rw [hCombine, hInner, ← Finset.sum_mul, ← totalMobility_def phases lam]
  change T * (lam l / Λt) * (Λt * ΔΦ l) = T * lam l * ΔΦ l
  field_simp [hlam]

/-- Equivalence between `tvComponentFlux` and `standardComponentFlux` for shared mobilities `lam`.
-/
theorem tvComponentFlux_eq_standardComponentFlux {ιP : Type*} (phases : Finset ιP)
    (T Δp : ℝ) (xT ρT lam gDiff pcapDiff ΔΦ : ιP → ℝ) (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    tvComponentFlux phases xT ρT
      (tvPhaseVelocity phases T (totalVelocity phases T lam ΔΦ) lam gDiff pcapDiff) =
      standardComponentFlux phases T xT ρT lam ΔΦ := by
  rw [tvComponentFlux_def, standardComponentFlux_def]
  exact Finset.sum_congr rfl fun l hl ↦ congrArg (fun u ↦ xT l * ρT l * u)
    (tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lam gDiff pcapDiff ΔΦ hlam hΦ hl)

/-- `PPU-PPU = PPU` phase-velocity equivalence whenever total PPU mobility is nonzero. -/
theorem ppu_tvPhaseVelocity_eq_standardPhaseVelocity {ιP : Type*} (phases : Finset ιP)
    (T Δp : ℝ) (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hlam : totalMobility phases (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    tvPhaseVelocity phases T
      (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) gDiff pcapDiff l =
      standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l) :=
  tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp
    (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) gDiff pcapDiff ΔΦ hlam hΦ hl

/-- `PPU-PPU = PPU` component-flux equivalence whenever total PPU mobility is nonzero. -/
theorem ppu_tvComponentFlux_eq_standardComponentFlux {ιP : Type*} (phases : Finset ιP)
    (T Δp : ℝ) (xT ρT lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hlam : totalMobility phases (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    tvComponentFlux phases xT ρT
      (tvPhaseVelocity phases T
        (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
        (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) gDiff pcapDiff) =
      standardComponentFlux phases T xT ρT
        (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ :=
  tvComponentFlux_eq_standardComponentFlux phases T Δp xT ρT
    (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) gDiff pcapDiff ΔΦ hlam hΦ

/-- Component-sum conservation in the TV formulation: whenever phase mass fractions sum to `1`
across `comps`, the sum of TV component fluxes equals the sum of phase mass fluxes
`ρT l * uTV l`. -/
theorem sum_tvComponentFlux_eq_sum_phaseMassFlux {ιP ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (xT : ιC → ιP → ℝ) (ρT uTV : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xT c l = 1) :
    ∑ c ∈ comps, tvComponentFlux phases (xT c) ρT uTV = ∑ l ∈ phases, ρT l * uTV l := by
  simp only [tvComponentFlux_def, mul_assoc]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [← Finset.sum_mul, hx l hl, one_mul]

/-- Incompressible total-velocity conservation across components: under unity composition
constraints, uniform phase density `ρT l = ρ₀`, nonzero total mobility, and TV phase velocities
`uTV = tvPhaseVelocity phases T ut lamT gDiff pcapDiff`, the sum of TV component fluxes equals
`ρ₀ * ut`. -/
theorem sum_tvComponentFlux_eq_mul_totalVelocity {ιP ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (T ut ρ₀ : ℝ) (xT : ιC → ιP → ℝ)
    (ρT uTV lamT gDiff pcapDiff : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xT c l = 1)
    (hρ : ∀ l ∈ phases, ρT l = ρ₀)
    (hlam : totalMobility phases lamT ≠ 0)
    (huTV : uTV = tvPhaseVelocity phases T ut lamT gDiff pcapDiff) :
    ∑ c ∈ comps, tvComponentFlux phases (xT c) ρT uTV = ρ₀ * ut := by
  rw [sum_tvComponentFlux_eq_sum_phaseMassFlux comps phases xT ρT uTV hx]
  calc ∑ l ∈ phases, ρT l * uTV l
      = ∑ l ∈ phases, ρ₀ * uTV l := Finset.sum_congr rfl fun l hl ↦ by rw [hρ l hl]
    _ = ρ₀ * ∑ l ∈ phases, uTV l := (Finset.mul_sum _ _ _).symm
    _ = ρ₀ * ut := by
        rw [huTV, sum_tvPhaseVelocity_eq_totalVelocity phases T ut lamT gDiff pcapDiff hlam]

/-! #### Total Mass Flux (TM) Formulation -/

/-- Total fluid mass mobility `∑ l ∈ phases, Λ l`. -/
noncomputable def totalMassMobility {ιP : Type*} (phases : Finset ιP) (Λ : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, Λ l
theorem totalMassMobility_def {ιP : Type*} (phases : Finset ιP) (Λ : ιP → ℝ) :
    totalMassMobility phases Λ = ∑ l ∈ phases, Λ l := rfl
@[simp, grind =] theorem totalMassMobility_empty {ιP : Type*} (Λ : ιP → ℝ) :
    totalMassMobility (∅ : Finset ιP) Λ = 0 := by simp [totalMassMobility_def]
/-- Nonnegativity of `totalMassMobility` for nonnegative phase mass mobilities on `phases`. -/
theorem totalMassMobility_nonneg {ιP : Type*} {phases : Finset ιP} {Λ : ιP → ℝ}
    (hΛ : ∀ l ∈ phases, 0 ≤ Λ l) : 0 ≤ totalMassMobility phases Λ := Finset.sum_nonneg hΛ

/-- Mass fractional flow `Λ l / totalMassMobility phases Λ` for phase `l`. -/
noncomputable def massFractionalFlow {ιP : Type*} (phases : Finset ιP) (Λ : ιP → ℝ) (l : ιP) : ℝ :=
  Λ l / totalMassMobility phases Λ
theorem massFractionalFlow_def {ιP : Type*} (phases : Finset ιP) (Λ : ιP → ℝ) (l : ιP) :
    massFractionalFlow phases Λ l = Λ l / totalMassMobility phases Λ := rfl
/-- Vanishing of `massFractionalFlow phases Λ l` when `Λ l = 0`. -/
theorem massFractionalFlow_eq_zero_of_eq_zero {ιP : Type*} (phases : Finset ιP) {Λ : ιP → ℝ}
    {l : ιP} (h : Λ l = 0) : massFractionalFlow phases Λ l = 0 := by
  simp [massFractionalFlow_def, h]
/-- Partition-of-unity identity `∑ l ∈ phases, massFractionalFlow phases Λ l = 1`. -/
theorem sum_massFractionalFlow_eq_one {ιP : Type*} (phases : Finset ιP) (Λ : ιP → ℝ)
    (hΛ : totalMassMobility phases Λ ≠ 0) :
    ∑ l ∈ phases, massFractionalFlow phases Λ l = 1 := sum_fractionalFlow_eq_one phases Λ hΛ

/-- Discrete total mass flux `T * ∑ l ∈ phases, ΛF l * ΔΦ l`. -/
noncomputable def discreteTotalMassFlux {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    (ΛF ΔΦ : ιP → ℝ) : ℝ := T * ∑ l ∈ phases, ΛF l * ΔΦ l
theorem discreteTotalMassFlux_def {ιP : Type*} (phases : Finset ιP) (T : ℝ) (ΛF ΔΦ : ιP → ℝ) :
    discreteTotalMassFlux phases T ΛF ΔΦ = T * ∑ l ∈ phases, ΛF l * ΔΦ l := rfl
@[simp, grind =] theorem discreteTotalMassFlux_empty {ιP : Type*} (T : ℝ) (ΛF ΔΦ : ιP → ℝ) :
    discreteTotalMassFlux (∅ : Finset ιP) T ΛF ΔΦ = 0 := by simp [discreteTotalMassFlux_def]
@[simp, grind =] theorem discreteTotalMassFlux_zero_trans {ιP : Type*} (phases : Finset ιP)
    (ΛF ΔΦ : ιP → ℝ) : discreteTotalMassFlux phases 0 ΛF ΔΦ = 0 := by
  simp [discreteTotalMassFlux_def]

/-- Total Mass Flux (TM) phase mass flux combining mass fractional total flux with buoyancy and
capillary counter-current differences. -/
noncomputable def tmPhaseMassFlux {ιP : Type*} (phases : Finset ιP) (T ft : ℝ)
    (ΛT gDiff pcapDiff : ιP → ℝ) (l : ιP) : ℝ :=
  massFractionalFlow phases ΛT l * ft +
    T * (∑ m ∈ phases, (ΛT l * ΛT m / totalMassMobility phases ΛT) * (gDiff m - gDiff l)) +
    T * (∑ m ∈ phases, (ΛT l * ΛT m / totalMassMobility phases ΛT) * (pcapDiff m - pcapDiff l))

theorem tmPhaseMassFlux_def {ιP : Type*} (phases : Finset ιP) (T ft : ℝ)
    (ΛT gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    tmPhaseMassFlux phases T ft ΛT gDiff pcapDiff l =
      massFractionalFlow phases ΛT l * ft +
        T * (∑ m ∈ phases, (ΛT l * ΛT m / totalMassMobility phases ΛT) * (gDiff m - gDiff l)) +
        T * (∑ m ∈ phases,
          (ΛT l * ΛT m / totalMassMobility phases ΛT) * (pcapDiff m - pcapDiff l)) := rfl

/-- Total Mass Flux (TM) discrete component mass flux `∑ l ∈ phases, xT l * fTM l`. -/
noncomputable def tmComponentFlux {ιP : Type*} (phases : Finset ιP) (xT fTM : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, xT l * fTM l
theorem tmComponentFlux_def {ιP : Type*} (phases : Finset ιP) (xT fTM : ιP → ℝ) :
    tmComponentFlux phases xT fTM = ∑ l ∈ phases, xT l * fTM l := rfl
@[simp, grind =] theorem tmComponentFlux_empty {ιP : Type*} (xT fTM : ιP → ℝ) :
    tmComponentFlux (∅ : Finset ιP) xT fTM = 0 := by simp [tmComponentFlux_def]

private lemma tmPhaseMassFlux_eq_tvPhaseVelocity {ιP : Type*} (phases : Finset ιP) (T ft : ℝ)
    (ΛT gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    tmPhaseMassFlux phases T ft ΛT gDiff pcapDiff l =
      tvPhaseVelocity phases T ft ΛT gDiff pcapDiff l := rfl

/-- Phase mass flux sum conservation: when `totalMassMobility phases ΛT ≠ 0`, TM phase mass
fluxes sum to `ft`. -/
theorem sum_tmPhaseMassFlux_eq {ιP : Type*} (phases : Finset ιP) (T ft : ℝ)
    (ΛT gDiff pcapDiff : ιP → ℝ) (hΛ : totalMassMobility phases ΛT ≠ 0) :
    ∑ l ∈ phases, tmPhaseMassFlux phases T ft ΛT gDiff pcapDiff l = ft := by
  simp only [tmPhaseMassFlux_eq_tvPhaseVelocity]
  exact sum_tvPhaseVelocity_eq_totalVelocity phases T ft ΛT gDiff pcapDiff hΛ

/-- Equivalence between `tmPhaseMassFlux` (with shared mass mobility `Λ`) and `T * Λ l * ΔΦ l`
when `totalMassMobility phases Λ ≠ 0`. -/
theorem tmPhaseMassFlux_eq_standard {ιP : Type*} (phases : Finset ιP) (T Δp : ℝ)
    (Λ gDiff pcapDiff ΔΦ : ιP → ℝ) (hΛ : totalMassMobility phases Λ ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    tmPhaseMassFlux phases T (discreteTotalMassFlux phases T Λ ΔΦ) Λ gDiff pcapDiff l =
      T * Λ l * ΔΦ l := by
  rw [tmPhaseMassFlux_eq_tvPhaseVelocity]
  exact (tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp Λ gDiff pcapDiff ΔΦ hΛ hΦ hl).trans
    (standardPhaseVelocity_def T (Λ l) (ΔΦ l))

/-- Component-sum conservation: whenever phase mass fractions sum to `1` across `comps`, the sum
of component fluxes equals the sum of phase mass fluxes. -/
theorem sum_tmComponentFlux_eq_sum_phaseMassFlux {ιP ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (xT : ιC → ιP → ℝ) (fTM : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xT c l = 1) :
    ∑ c ∈ comps, tmComponentFlux phases (xT c) fTM = ∑ l ∈ phases, fTM l := by
  simp only [tmComponentFlux_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [← Finset.sum_mul, hx l hl, one_mul]

/-- Total mass flux conservation across components: under unity composition constraints and nonzero
total mass mobility, the sum of TM component fluxes recovers `ft`. -/
theorem sum_tmComponentFlux_eq_totalMassFlux {ιP ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (T ft : ℝ) (xT : ιC → ιP → ℝ) (ΛT gDiff pcapDiff : ιP → ℝ)
    (hx : ∀ l ∈ phases, ∑ c ∈ comps, xT c l = 1)
    (hΛ : totalMassMobility phases ΛT ≠ 0) :
    ∑ c ∈ comps, tmComponentFlux phases (xT c) (tmPhaseMassFlux phases T ft ΛT gDiff pcapDiff) =
      ft := by
  rw [sum_tmComponentFlux_eq_sum_phaseMassFlux comps phases xT _ hx,
    sum_tmPhaseMassFlux_eq phases T ft ΛT gDiff pcapDiff hΛ]

/-! #### Incompressible Constant-Density Specialization -/

/-- Under uniform density `ρ m = ρ₀` and `Λ m = ρ m * lam m`, `totalMassMobility` equals
`ρ₀ * totalMobility phases lam`. -/
theorem totalMassMobility_of_const_density {ιP : Type*} (phases : Finset ιP) (ρ₀ : ℝ)
    (ρ lam Λ : ιP → ℝ) (hρ : ∀ m ∈ phases, ρ m = ρ₀) (hΛ : ∀ m ∈ phases, Λ m = ρ m * lam m) :
    totalMassMobility phases Λ = ρ₀ * totalMobility phases lam := by
  rw [totalMassMobility_def, totalMobility_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hΛ m hm, hρ m hm]

/-- Under uniform nonzero density `ρ₀ ≠ 0` and `Λ m = ρ m * lam m`, `massFractionalFlow` equals
`fractionalFlow` on `l ∈ phases`. -/
theorem massFractionalFlow_of_const_density {ιP : Type*} (phases : Finset ιP) {ρ₀ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (ρ lam Λ : ιP → ℝ) (hρ : ∀ m ∈ phases, ρ m = ρ₀)
    (hΛ : ∀ m ∈ phases, Λ m = ρ m * lam m) {l : ιP} (hl : l ∈ phases) :
    massFractionalFlow phases Λ l = fractionalFlow phases lam l := by
  rw [massFractionalFlow_def, fractionalFlow_def,
    totalMassMobility_of_const_density phases ρ₀ ρ lam Λ hρ hΛ, hΛ l hl, hρ l hl]
  exact mul_div_mul_left (lam l) (totalMobility phases lam) hρ₀

/-- Under uniform phase density `ρ₀`, `discreteTotalMassFlux` equals `ρ₀ * totalVelocity`. -/
theorem discreteTotalMassFlux_of_const_density {ιP : Type*} (phases : Finset ιP) (T ρ₀ : ℝ)
    (ρ lamF ΛF ΔΦ : ιP → ℝ) (hρ : ∀ m ∈ phases, ρ m = ρ₀)
    (hΛ : ∀ m ∈ phases, ΛF m = ρ m * lamF m) :
    discreteTotalMassFlux phases T ΛF ΔΦ = ρ₀ * totalVelocity phases T lamF ΔΦ := by
  rw [discreteTotalMassFlux_def, totalVelocity_def]
  have hSum : ∑ l ∈ phases, ΛF l * ΔΦ l = ρ₀ * ∑ l ∈ phases, lamF l * ΔΦ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by rw [hΛ l hl, hρ l hl]; ring
  rw [hSum]; ring

/-- Under uniform nonzero density `ρ₀ ≠ 0` and `ft = ρ₀ * ut`, `tmPhaseMassFlux` reduces to
`ρ₀ * tvPhaseVelocity` on every phase `l ∈ phases`. -/
theorem tmPhaseMassFlux_of_const_density {ιP : Type*} (phases : Finset ιP) (T ut : ℝ)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (ρ lamT ΛT gDiff pcapDiff : ιP → ℝ)
    (hρ : ∀ m ∈ phases, ρ m = ρ₀) (hΛ : ∀ m ∈ phases, ΛT m = ρ m * lamT m)
    {l : ιP} (hl : l ∈ phases) :
    tmPhaseMassFlux phases T (ρ₀ * ut) ΛT gDiff pcapDiff l =
      ρ₀ * tvPhaseVelocity phases T ut lamT gDiff pcapDiff l := by
  rw [tmPhaseMassFlux_def, tvPhaseVelocity_def,
    massFractionalFlow_of_const_density phases hρ₀ ρ lamT ΛT hρ hΛ hl,
    totalMassMobility_of_const_density phases ρ₀ ρ lamT ΛT hρ hΛ]
  have hScale : ∀ f : ιP → ℝ,
      ∑ m ∈ phases, (ΛT l * ΛT m / (ρ₀ * totalMobility phases lamT)) * (f m - f l) =
        ρ₀ * ∑ m ∈ phases, (lamT l * lamT m / totalMobility phases lamT) * (f m - f l) := by
    intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hΛ l hl, hρ l hl, hΛ m hm, hρ m hm]
    have hAssoc : (ρ₀ * lamT l) * (ρ₀ * lamT m) / (ρ₀ * totalMobility phases lamT) =
        (ρ₀ * (ρ₀ * (lamT l * lamT m))) / (ρ₀ * totalMobility phases lamT) := by ring
    rw [hAssoc, mul_div_mul_left _ _ hρ₀]; ring
  rw [hScale gDiff, hScale pcapDiff]; ring

/-- Combined incompressible uniform-density specialization with `ft = discreteTotalMassFlux` and
`ut = totalVelocity`. -/
theorem tmPhaseMassFlux_totalFlux_of_const_density {ιP : Type*} (phases : Finset ιP) (T : ℝ)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (ρ lamF ΛF lamT ΛT gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hρ : ∀ m ∈ phases, ρ m = ρ₀) (hΛF : ∀ m ∈ phases, ΛF m = ρ m * lamF m)
    (hΛT : ∀ m ∈ phases, ΛT m = ρ m * lamT m) {l : ιP} (hl : l ∈ phases) :
    tmPhaseMassFlux phases T (discreteTotalMassFlux phases T ΛF ΔΦ) ΛT gDiff pcapDiff l =
      ρ₀ * tvPhaseVelocity phases T (totalVelocity phases T lamF ΔΦ) lamT gDiff pcapDiff l := by
  rw [discreteTotalMassFlux_of_const_density phases T ρ₀ ρ lamF ΛF ΔΦ hρ hΛF]
  exact tmPhaseMassFlux_of_const_density phases T (totalVelocity phases T lamF ΔΦ) hρ₀ ρ lamT ΛT
    gDiff pcapDiff hρ hΛT hl

end FluxFormulations

/-! ### Modified Appleyard Saturation Chopping -/

section AppleyardChopping

/-- Clamped Newton saturation increment `max (-ΔSmax) (min ΔSmax ΔS)`. -/
noncomputable def choppedStep (ΔSmax ΔS : ℝ) : ℝ := max (-ΔSmax) (min ΔSmax ΔS)
theorem choppedStep_def (ΔSmax ΔS : ℝ) :
    choppedStep ΔSmax ΔS = max (-ΔSmax) (min ΔSmax ΔS) := rfl
@[simp, grind =] theorem choppedStep_zero_left (ΔS : ℝ) : choppedStep 0 ΔS = 0 := by
  simp [choppedStep_def]
@[simp, grind =] theorem choppedStep_zero_right {ΔSmax : ℝ} (hmax : 0 ≤ ΔSmax) :
    choppedStep ΔSmax 0 = 0 := by
  rw [choppedStep_def, min_eq_right hmax, max_eq_right (by linarith)]

/-- Magnitude bound `|choppedStep ΔSmax ΔS| ≤ ΔSmax` whenever `0 ≤ ΔSmax`. -/
theorem abs_choppedStep_le {ΔSmax : ℝ} (hmax : 0 ≤ ΔSmax) (ΔS : ℝ) :
    |choppedStep ΔSmax ΔS| ≤ ΔSmax := by
  rw [choppedStep_def, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
/-- Interval membership `choppedStep ΔSmax ΔS ∈ Set.Icc (-ΔSmax) ΔSmax` when `0 ≤ ΔSmax`. -/
theorem choppedStep_mem_Icc {ΔSmax : ℝ} (hmax : 0 ≤ ΔSmax) (ΔS : ℝ) :
    choppedStep ΔSmax ΔS ∈ Set.Icc (-ΔSmax) ΔSmax := abs_le.mp (abs_choppedStep_le hmax ΔS)
/-- Exact step preservation: `choppedStep ΔSmax ΔS = ΔS` whenever `|ΔS| ≤ ΔSmax`. -/
theorem choppedStep_eq_self {ΔSmax ΔS : ℝ} (h : |ΔS| ≤ ΔSmax) : choppedStep ΔSmax ΔS = ΔS := by
  obtain ⟨hLo, hHi⟩ := abs_le.mp h; rw [choppedStep_def, min_eq_right hHi, max_eq_right hLo]

/-- Modified Appleyard chopped saturation update
`max ε (min (1 - ε) (S + choppedStep ΔSmax ΔS))`. -/
noncomputable def choppedSaturation (ε ΔSmax S ΔS : ℝ) : ℝ :=
  max ε (min (1 - ε) (S + choppedStep ΔSmax ΔS))
theorem choppedSaturation_def (ε ΔSmax S ΔS : ℝ) :
    choppedSaturation ε ΔSmax S ΔS = max ε (min (1 - ε) (S + choppedStep ΔSmax ΔS)) := rfl

/-- Closed-interval feasibility `choppedSaturation ε ΔSmax S ΔS ∈ Set.Icc ε (1 - ε)`. -/
theorem choppedSaturation_mem_Icc {ε : ℝ} (hε : ε ≤ 1 - ε) (ΔSmax S ΔS : ℝ) :
    choppedSaturation ε ΔSmax S ΔS ∈ Set.Icc ε (1 - ε) := by
  rw [choppedSaturation_def]; exact ⟨le_max_left _ _, max_le hε (min_le_left _ _)⟩
/-- Strict open-interval feasibility `choppedSaturation ε ΔSmax S ΔS ∈ Set.Ioo 0 1` when
`0 < ε` and `ε < 1 / 2`. -/
theorem choppedSaturation_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (ΔSmax S ΔS : ℝ) :
    choppedSaturation ε ΔSmax S ΔS ∈ Set.Ioo 0 1 := by
  have hmem := choppedSaturation_mem_Icc (by linarith : ε ≤ 1 - ε) ΔSmax S ΔS
  exact ⟨lt_of_lt_of_le hε0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
/-- Step-size bound `|choppedSaturation ε ΔSmax S ΔS - S| ≤ ΔSmax` whenever `S ∈ Set.Icc ε (1 - ε)`
and `0 ≤ ΔSmax`. -/
theorem abs_choppedSaturation_sub_le {ε ΔSmax S : ℝ} (hS : S ∈ Set.Icc ε (1 - ε))
    (hmax : 0 ≤ ΔSmax) (ΔS : ℝ) : |choppedSaturation ε ΔSmax S ΔS - S| ≤ ΔSmax := by
  obtain ⟨hStepLo, hStepHi⟩ := choppedStep_mem_Icc hmax ΔS
  rw [choppedSaturation_def, abs_le]
  constructor
  · have hMin : S - ΔSmax ≤ min (1 - ε) (S + choppedStep ΔSmax ΔS) :=
      le_min (by linarith [hS.2]) (by linarith)
    linarith [hMin.trans (le_max_right ε (min (1 - ε) (S + choppedStep ΔSmax ΔS)))]
  · have hMax : max ε (min (1 - ε) (S + choppedStep ΔSmax ΔS)) ≤ S + ΔSmax :=
      max_le (by linarith [hS.1]) ((min_le_right _ _).trans (by linarith))
    linarith
/-- Exact update preservation: `choppedSaturation ε ΔSmax S ΔS = S + ΔS` whenever `|ΔS| ≤ ΔSmax`
and `S + ΔS ∈ Set.Icc ε (1 - ε)`. -/
theorem choppedSaturation_eq_add {ε ΔSmax S ΔS : ℝ} (hΔS : |ΔS| ≤ ΔSmax)
    (hmem : S + ΔS ∈ Set.Icc ε (1 - ε)) : choppedSaturation ε ΔSmax S ΔS = S + ΔS := by
  rw [choppedSaturation_def, choppedStep_eq_self hΔS, min_eq_right hmem.2, max_eq_right hmem.1]
/-- Zero-step invariance of `choppedSaturation` for `S ∈ Set.Icc ε (1 - ε)` with `0 ≤ ΔSmax`. -/
theorem choppedSaturation_zero {ε ΔSmax S : ℝ} (hmax : 0 ≤ ΔSmax)
    (hS : S ∈ Set.Icc ε (1 - ε)) : choppedSaturation ε ΔSmax S 0 = S := by
  simpa using choppedSaturation_eq_add (ΔS := 0) (by simpa using hmax) (by simpa using hS)

end AppleyardChopping

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete two-cell conservation witness on `Fin 2` with nontrivial inter-cell flux (`F 0 1 = 3`,
`F 1 0 = -3`), verifying `IsDiscreteMassBalanced` and `sum_accumulation_step_eq_sum_source`. -/
theorem discreteConservation_witness_finTwo :
    let cells : Finset (Fin 2) := Finset.univ
    let neighbors : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then {1} else {0}
    let V : Fin 2 → ℝ := fun _ ↦ 2; let φ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    let Δt : ℝ := 1; let MNew : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let MOld : Fin 2 → ℝ := fun _ ↦ 1
    let F : Fin 2 → Fin 2 → ℝ :=
      fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then -3 else 0
    let QNew : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else (1 : ℝ) / 2
    (∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew i) (MOld i) (neighbors i) (F i) (QNew i)) ∧
      ∑ i ∈ cells, V i * φ i * ((MNew i - MOld i) / Δt) = ∑ i ∈ cells, V i * QNew i := by
  intro cells neighbors V φ Δt MNew MOld F QNew
  have hClosed : ∀ i ∈ cells, ∀ j ∈ neighbors i, j ∈ cells := fun _ _ _ _ ↦ Finset.mem_univ _
  have hSymm : ∀ i ∈ cells, ∀ j ∈ cells, j ∈ neighbors i ↔ i ∈ neighbors j := by
    rw [Fin.forall_fin_two]
    exact ⟨fun _ ↦ Fin.forall_fin_two.mpr
        ⟨fun _ ↦ by simp [neighbors], fun _ ↦ by simp [neighbors]⟩,
      fun _ ↦ Fin.forall_fin_two.mpr
        ⟨fun _ ↦ by simp [neighbors], fun _ ↦ by simp [neighbors]⟩⟩
  have hSkew : ∀ i ∈ cells, ∀ j ∈ neighbors i, F j i = -F i j := by
    rw [Fin.forall_fin_two]
    refine ⟨fun _ ↦ Fin.forall_fin_two.mpr ⟨fun h ↦ by simp [neighbors] at h, fun _ ↦ by simp [F]⟩,
      fun _ ↦ Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp [F], fun h ↦ by simp [neighbors] at h⟩⟩
  have hBal : ∀ i ∈ cells,
      IsDiscreteMassBalanced (V i) (φ i) Δt (MNew i) (MOld i) (neighbors i) (F i) (QNew i) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [isDiscreteMassBalanced_iff, neighbors, V, φ, Δt, MNew, MOld, F, QNew] <;> norm_num
  exact ⟨hBal, sum_accumulation_step_eq_sum_source cells neighbors V φ Δt MNew MOld F QNew
    hClosed hSymm hSkew hBal⟩

/-- Concrete two-phase (`Fin 2`) witness verifying PPU-TV equivalence, TM component flux
conservation, and Modified Appleyard saturation chopping in `Set.Ioo 0 1`. -/
theorem twoPhase_flux_and_chopping_witness :
    let phases : Finset (Fin 2) := Finset.univ; let comps : Finset (Fin 2) := Finset.univ
    let T : ℝ := 1; let Δp : ℝ := 2
    let gDiff : Fin 2 → ℝ := fun l ↦ if l = 0 then -6 else -2
    let pcapDiff : Fin 2 → ℝ := fun _ ↦ 0
    let ΔΦ : Fin 2 → ℝ := fun l ↦ capillaryPotentialDiff Δp (pcapDiff l) (gDiff l)
    let lamI : Fin 2 → ℝ := fun l ↦ if l = 0 then (1 : ℝ) / 4 else (1 : ℝ) / 8
    let lamJ : Fin 2 → ℝ := fun l ↦ if l = 0 then (1 : ℝ) / 5 else (1 : ℝ) / 10
    let ρ : Fin 2 → ℝ := fun l ↦ if l = 0 then 6 else 2
    let ΛT : Fin 2 → ℝ := fun l ↦ ρ l * ppuMobility (ΔΦ l) (lamI l) (lamJ l)
    let xT : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 : ℝ) / 2
    tvPhaseVelocity phases T
      (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) gDiff pcapDiff 0 =
      standardPhaseVelocity T (ppuMobility (ΔΦ 0) (lamI 0) (lamJ 0)) (ΔΦ 0) ∧
    ∑ c ∈ comps, tmComponentFlux phases (xT c)
      (tmPhaseMassFlux phases T (discreteTotalMassFlux phases T ΛT ΔΦ) ΛT gDiff pcapDiff) =
      discreteTotalMassFlux phases T ΛT ΔΦ ∧
    choppedSaturation ((1 : ℝ) / 100) ((3 : ℝ) / 10) ((2 : ℝ) / 5) 1 ∈ Set.Ioo 0 1 := by
  intro phases comps T Δp gDiff pcapDiff ΔΦ lamI lamJ ρ ΛT xT
  have hMobPos : totalMobility phases (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ≠ 0 := by
    have hNonneg : ∀ m ∈ phases, 0 ≤ ppuMobility (ΔΦ m) (lamI m) (lamJ m) := by
      rw [Fin.forall_fin_two]
      exact ⟨fun _ ↦ ppuMobility_nonneg (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num),
        fun _ ↦ ppuMobility_nonneg (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num)⟩
    exact (totalMobility_pos hNonneg ⟨0, Finset.mem_univ 0,
      ppuMobility_pos (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num)⟩).ne'
  have hMassMobPos : totalMassMobility phases ΛT ≠ 0 := by
    have hNonneg : ∀ m ∈ phases, 0 ≤ ΛT m := by
      rw [Fin.forall_fin_two]
      exact ⟨fun _ ↦ mul_nonneg (by dsimp [ρ]; norm_num)
          (ppuMobility_nonneg (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num)),
        fun _ ↦ mul_nonneg (by dsimp [ρ]; norm_num)
          (ppuMobility_nonneg (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num))⟩
    have h0 : 0 < ΛT 0 := mul_pos (by dsimp [ρ]; norm_num)
      (ppuMobility_pos (by dsimp [lamI]; norm_num) (by dsimp [lamJ]; norm_num))
    exact (by rw [totalMassMobility_def]; exact Finset.sum_pos' hNonneg ⟨0, Finset.mem_univ 0, h0⟩ :
      0 < totalMassMobility phases ΛT).ne'
  have hUniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hx : ∀ l ∈ phases, ∑ c ∈ comps, xT c l = 1 := fun l _ ↦ by
    simp only [comps, hUniv, xT, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num
  exact ⟨ppu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lamI lamJ gDiff pcapDiff ΔΦ
      hMobPos (fun _ _ ↦ rfl) (Finset.mem_univ 0),
    sum_tmComponentFlux_eq_totalMassFlux comps phases T
      (discreteTotalMassFlux phases T ΛT ΔΦ) xT ΛT gDiff pcapDiff hx hMassMobPos,
    choppedSaturation_mem_Ioo (by norm_num) (by norm_num) _ _ _⟩

end Witnesses

end Papers.arxiv_2106_03317
