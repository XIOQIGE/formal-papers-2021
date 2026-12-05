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

public import Papers.arxiv_2106_03317.GoverningEquations
public import Papers.arxiv_2106_03317.FluxFormulations

/-!
# Hybrid Upwinding and Phase Upwinding for Multiphase Transport

Formalization of Hybrid Upwinding (HU) and Brenier–Jaffré / Moncorgé Phase Upwinding (PU) in Total
Velocity (TV) and Total Mass Flux (TM) fractional-flow formulations from Section 4 of
Sebastian B. M. Bosma, François P. Hamon, Brad T. Mallison, and Hamdi A. Tchelepi, *Smooth Implicit
Hybrid Upwinding for Compositional Multiphase Flow in Porous Media* (`arXiv:2106.03317v1`).

## Main declarations (`Papers.arxiv_2106_03317`)

- **Potential-ordered transport upwinding**: `potentialOrderParam`, `potentialOrderParam_neg`,
  `potentialOrderParam_nonneg_of_min`, `potentialOrderParam_lt_zero_of_max`, `huViscousMobility`,
  `huGravityParam`, `huGravityParam_neg`, `huGravityMobility`, `huGravityMobility_of_neg`,
  `huGravityMobility_water_gas_of_dz_neg`, `huGravityMobility_water_gas_of_dz_pos`,
  `huCapillaryParam`, `huCapillaryParam_neg`, `huCapillaryMobility`, `huCapillaryMobility_of_neg`,
  `huCapillaryMobility_water_gas`, `huCapillaryMobility_water_gas_counterexample`.
- **Hybrid Upwinding (HU) force decomposition and component fluxes**:
  `capillaryPotentialDiff_eq_phasePotentialDiff_sub`, `huViscousTerm`, `huGravityTerm`,
  `huCapillaryTerm`, `huTvPhaseVelocity`, `huTvPhaseVelocity_eq_tvPhaseVelocity`,
  `sum_huGravityTerm_eq_zero`, `sum_huCapillaryTerm_eq_zero`, `sum_huTvPhaseVelocity_eq_ut`,
  `huTmViscousTerm`, `huTmGravityTerm`, `huTmCapillaryTerm`, `huTmPhaseMassFlux`,
  `huTmPhaseMassFlux_eq_tmPhaseMassFlux`, `sum_huTmPhaseMassFlux_eq_ft`, `huTvComponentFlux`,
  `huTmComponentFlux`, `sum_huTmComponentFlux_eq_sum_phaseFlux`, `sum_huTmComponentFlux_eq_ft`,
  `sum_huTvComponentFlux_eq_sum_phaseMassFlux`,
  `sum_huTvComponentFlux_eq_sum_phase_mul_of_const_density`,
  `huViscousTerm_skew`, `huTmViscousTerm_skew`, `huGravityTerm_skew`, `huCapillaryTerm_skew`,
  `huTvPhaseVelocity_skew`, `huTvComponentFlux_skew`, `huTmComponentFlux_skew`,
  `huTvComponentFlux_hu_skew`, `huTvPhaseVelocity_same_eq_standardPhaseVelocity`,
  `huTvComponentFlux_same_eq_standardComponentFlux`.
- **Phase Upwinding (PU) and `PPU-PU = PPU` equivalence**: `puParam`, `puParam_neg`, `puMobility`,
  `puMobility_of_neg`, `puParam_nonneg_of_nonneg`, `puMobility_eq_ppuMobility_of_nonneg`,
  `puParam_nonpos_of_neg`, `puParam_lt_zero_of_neg`, `puMobility_eq_ppuMobility_of_neg`,
  `ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity`, `ppu_pu_tmPhaseMassFlux_eq_standard`,
  `ppu_pu_tvComponentFlux_upwindVel_eq_standardComponentFlux`,
  `ppu_pu_tvComponentFlux_upwindPuParam_eq_standardComponentFlux`.
- **Three-phase water-oil-gas witness**: `threePhase_hu_and_pu_witness`.

## Source correspondence

- `4FluidPropertyTreatment.tex`
  (``, lines 1–43, Table `\ref{tab:upwindingChoice}`;
  ``, ``, lines 104–157): `\eqref{eq:HUtotalvelocity}`,
  `\eqref{eq:gravityUpwindingParameter}`, `\eqref{eq:fluxWithTermNotation}`,
  `\eqref{eq:compositionUpwindingEachTerm}`, and `\eqref{eq:TMEqualsTV}`.
- `4FluidPropertyTreatment.tex` (``,
  lines 158–162): `puParam`, `puMobility`, `ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity`.
- `6TestCases.tex` (``, lines 86–89):
  three-phase water-oil-gas setup instantiated in `threePhase_hu_and_pu_witness`.

## Formalization Notes

- **Section 4.2.1 prose discrepancy on two-phase capillary gas upwinding**
  (`4FluidPropertyTreatment.tex`, line 142 vs. line 140 and
  `\eqref{eq:gravityUpwindingParameter}`): line 140 states that capillary mobilities are chosen
  *towards the higher saturation for the least wetting phases*, whereas line 142 writes that
  capillary gas mobilities are upwinded to the cell with *lower gas saturation*. With least-wetting
  reference gas ($p_{cap,g} = 0$) and strictly decreasing wetting curve $p_{cap,w}(S_w)$
  (`2GoverningEquations.tex` lines 23–25; `99Capillary.tex` Table `\ref{tab:capData}`), $S_{g,i} <
  S_{g,j}$ implies $S_{w,i} > S_{w,j}$ and $\Delta p_{cap,w} < 0 = \Delta p_{cap,g}$, giving
  $\omega_w^C \ge 0$ and $\omega_g^C = \lambda_{w,i} \Delta p_{cap,w} < 0$ for $\lambda_{w,i} > 0$,
  so gas selects cell $j$ (higher gas saturation, matching line 140). Proved in
  `huCapillaryMobility_water_gas` and `huCapillaryMobility_water_gas_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03317

/-! ### 1. Potential-Ordered Transport Upwinding -/

section PotentialOrdering
variable {ιP : Type*}

/-- Reversal invariance of `upwindSelect` away from zero (`ω ≠ 0`). -/
theorem upwindSelect_neg_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (valI valJ : ℝ) :
    upwindSelect (-ω) valJ valI = upwindSelect ω valI valJ := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · rw [upwindSelect_of_neg hlt, upwindSelect_of_nonneg (by linarith : 0 ≤ -ω)]
  · rw [upwindSelect_of_nonneg hgt.le, upwindSelect_of_neg (by linarith : -ω < 0)]

/-- Brenier–Jaffré potential-ordering upwinding parameter for interface differences `potDiff`. -/
noncomputable def potentialOrderParam (phases : Finset ιP) (lamI lamJ potDiff : ιP → ℝ) (l : ιP) :
    ℝ := ∑ m ∈ phases, ((if potDiff m < potDiff l then lamI m else 0) +
      (if potDiff l < potDiff m then lamJ m else 0)) * (potDiff m - potDiff l)
theorem potentialOrderParam_def (phases : Finset ιP) (lamI lamJ potDiff : ιP → ℝ) (l : ιP) :
    potentialOrderParam phases lamI lamJ potDiff l = ∑ m ∈ phases,
      ((if potDiff m < potDiff l then lamI m else 0) +
        (if potDiff l < potDiff m then lamJ m else 0)) * (potDiff m - potDiff l) := rfl
@[simp, grind =] theorem potentialOrderParam_empty (lamI lamJ potDiff : ιP → ℝ) (l : ιP) :
    potentialOrderParam (∅ : Finset ιP) lamI lamJ potDiff l = 0 := by simp [potentialOrderParam_def]
@[simp] theorem potentialOrderParam_const (phases : Finset ιP) (lamI lamJ : ιP → ℝ) (c : ℝ)
    (l : ιP) : potentialOrderParam phases lamI lamJ (fun _ ↦ c) l = 0 := by
  simp [potentialOrderParam_def]

/-- Hybrid Upwinding viscous transport mobility $\lambda_{\ell,ij}^V$, upwinded by `ut`. -/
noncomputable def huViscousMobility (ut lamI lamJ : ℝ) : ℝ := upwindSelect ut lamI lamJ
theorem huViscousMobility_def (ut lamI lamJ : ℝ) :
    huViscousMobility ut lamI lamJ = upwindSelect ut lamI lamJ := rfl
@[simp, grind =] theorem huViscousMobility_of_nonneg {ut : ℝ} (hut : 0 ≤ ut) (lamI lamJ : ℝ) :
    huViscousMobility ut lamI lamJ = lamI := by
  rw [huViscousMobility_def, upwindSelect_of_nonneg hut]
@[simp, grind =] theorem huViscousMobility_of_neg {ut : ℝ} (hut : ut < 0) (lamI lamJ : ℝ) :
    huViscousMobility ut lamI lamJ = lamJ := by rw [huViscousMobility_def, upwindSelect_of_neg hut]
@[simp, grind =] theorem huViscousMobility_same (ut val : ℝ) :
    huViscousMobility ut val val = val := by rw [huViscousMobility_def, upwindSelect_same]

/-- Hybrid Upwinding gravity parameter $\omega_\ell^G$ defined by potential ordering on `gDiff`. -/
noncomputable def huGravityParam (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) (l : ιP) : ℝ :=
  potentialOrderParam phases lamI lamJ gDiff l
theorem huGravityParam_def (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) (l : ιP) :
    huGravityParam phases lamI lamJ gDiff l = potentialOrderParam phases lamI lamJ gDiff l := rfl
@[simp, grind =] theorem huGravityParam_empty (lamI lamJ gDiff : ιP → ℝ) (l : ιP) :
    huGravityParam (∅ : Finset ιP) lamI lamJ gDiff l = 0 := by simp [huGravityParam_def]
@[simp] theorem huGravityParam_const (phases : Finset ιP) (lamI lamJ : ιP → ℝ) (c : ℝ) (l : ιP) :
    huGravityParam phases lamI lamJ (fun _ ↦ c) l = 0 := by simp [huGravityParam_def]

/-- Hybrid Upwinding gravity mobility $\lambda_{\ell,ij}^G$, upwinded by `huGravityParam`. -/
noncomputable def huGravityMobility (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) (l : ιP) : ℝ :=
  upwindSelect (huGravityParam phases lamI lamJ gDiff l) (lamI l) (lamJ l)
theorem huGravityMobility_def (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) (l : ιP) :
    huGravityMobility phases lamI lamJ gDiff l =
      upwindSelect (huGravityParam phases lamI lamJ gDiff l) (lamI l) (lamJ l) := rfl
@[simp, grind =] theorem huGravityMobility_empty (lamI lamJ gDiff : ιP → ℝ) (l : ιP) :
    huGravityMobility (∅ : Finset ιP) lamI lamJ gDiff l = lamI l := by simp [huGravityMobility_def]
@[simp] theorem huGravityMobility_const (phases : Finset ιP) (lamI lamJ : ιP → ℝ) (c : ℝ)
    (l : ιP) : huGravityMobility phases lamI lamJ (fun _ ↦ c) l = lamI l := by
  simp [huGravityMobility_def]
@[simp, grind =] theorem huGravityMobility_same (phases : Finset ιP) (lam gDiff : ιP → ℝ)
    (l : ιP) : huGravityMobility phases lam lam gDiff l = lam l := by simp [huGravityMobility_def]

/-- Hybrid Upwinding capillary parameter $\omega_\ell^C$ from potential ordering on `pcapDiff`. -/
noncomputable def huCapillaryParam (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    ℝ := potentialOrderParam phases lamI lamJ pcapDiff l
theorem huCapillaryParam_def (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryParam phases lamI lamJ pcapDiff l =
      potentialOrderParam phases lamI lamJ pcapDiff l := rfl
@[simp, grind =] theorem huCapillaryParam_empty (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryParam (∅ : Finset ιP) lamI lamJ pcapDiff l = 0 := by simp [huCapillaryParam_def]
@[simp] theorem huCapillaryParam_const (phases : Finset ιP) (lamI lamJ : ιP → ℝ) (c : ℝ)
    (l : ιP) : huCapillaryParam phases lamI lamJ (fun _ ↦ c) l = 0 := by simp [huCapillaryParam_def]

/-- Hybrid Upwinding capillary mobility $\lambda_{\ell,ij}^C$, upwinded by `huCapillaryParam`. -/
noncomputable def huCapillaryMobility (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    ℝ := upwindSelect (huCapillaryParam phases lamI lamJ pcapDiff l) (lamI l) (lamJ l)
theorem huCapillaryMobility_def (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryMobility phases lamI lamJ pcapDiff l =
      upwindSelect (huCapillaryParam phases lamI lamJ pcapDiff l) (lamI l) (lamJ l) := rfl
@[simp, grind =] theorem huCapillaryMobility_empty (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryMobility (∅ : Finset ιP) lamI lamJ pcapDiff l = lamI l := by
  simp [huCapillaryMobility_def]
@[simp] theorem huCapillaryMobility_const (phases : Finset ιP) (lamI lamJ : ιP → ℝ) (c : ℝ)
    (l : ιP) : huCapillaryMobility phases lamI lamJ (fun _ ↦ c) l = lamI l := by
  simp [huCapillaryMobility_def]
@[simp, grind =] theorem huCapillaryMobility_same (phases : Finset ιP) (lam pcapDiff : ιP → ℝ)
    (l : ιP) : huCapillaryMobility phases lam lam pcapDiff l = lam l := by
  simp [huCapillaryMobility_def]

/-- Exact antisymmetry of `potentialOrderParam` under interface reversal. -/
theorem potentialOrderParam_neg (phases : Finset ιP) (lamI lamJ potDiff : ιP → ℝ) (l : ιP) :
    potentialOrderParam phases lamJ lamI (fun m ↦ -potDiff m) l =
      -potentialOrderParam phases lamI lamJ potDiff l := by
  rw [potentialOrderParam_def, potentialOrderParam_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [neg_lt_neg_iff]; ring

/-- Exact antisymmetry of `huGravityParam` under interface reversal. -/
theorem huGravityParam_neg (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) (l : ιP) :
    huGravityParam phases lamJ lamI (fun m ↦ -gDiff m) l =
      -huGravityParam phases lamI lamJ gDiff l := potentialOrderParam_neg phases lamI lamJ gDiff l

/-- Exact antisymmetry of `huCapillaryParam` under interface reversal. -/
theorem huCapillaryParam_neg (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryParam phases lamJ lamI (fun m ↦ -pcapDiff m) l =
      -huCapillaryParam phases lamI lamJ pcapDiff l :=
  potentialOrderParam_neg phases lamI lamJ pcapDiff l

/-- Cell-reversal invariance of `huGravityMobility` whenever `huGravityParam` is nonzero. -/
theorem huGravityMobility_of_neg (phases : Finset ιP) (lamI lamJ gDiff : ιP → ℝ) {l : ιP}
    (hω : huGravityParam phases lamI lamJ gDiff l ≠ 0) :
    huGravityMobility phases lamJ lamI (fun m ↦ -gDiff m) l =
      huGravityMobility phases lamI lamJ gDiff l := by
  rw [huGravityMobility_def, huGravityMobility_def, huGravityParam_neg]
  exact upwindSelect_neg_of_ne_zero hω (lamI l) (lamJ l)

/-- Cell-reversal invariance of `huCapillaryMobility` whenever `huCapillaryParam` is nonzero. -/
theorem huCapillaryMobility_of_neg (phases : Finset ιP) (lamI lamJ pcapDiff : ιP → ℝ) {l : ιP}
    (hω : huCapillaryParam phases lamI lamJ pcapDiff l ≠ 0) :
    huCapillaryMobility phases lamJ lamI (fun m ↦ -pcapDiff m) l =
      huCapillaryMobility phases lamI lamJ pcapDiff l := by
  rw [huCapillaryMobility_def, huCapillaryMobility_def, huCapillaryParam_neg]
  exact upwindSelect_neg_of_ne_zero hω (lamI l) (lamJ l)

/-- Minimum-potential sign theorem: `0 ≤ potentialOrderParam` at a minimum of `potDiff` when
cell-$j$ mobilities are nonnegative on `phases`. -/
theorem potentialOrderParam_nonneg_of_min {phases : Finset ιP} (lamI : ιP → ℝ)
    {lamJ potDiff : ιP → ℝ} {l : ιP} (hMin : ∀ m ∈ phases, potDiff l ≤ potDiff m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m) : 0 ≤ potentialOrderParam phases lamI lamJ potDiff l := by
  rw [potentialOrderParam_def]; refine Finset.sum_nonneg fun m hm ↦ ?_
  split_ifs <;> nlinarith [hMin m hm, hJ m hm]

/-- Minimum-potential upstream selection: `upwindSelect` on `potentialOrderParam` selects cell $i$.
-/
theorem upwindSelect_potentialOrderParam_eq_left_of_min {phases : Finset ιP} (lamI : ιP → ℝ)
    {lamJ potDiff : ιP → ℝ} {l : ιP} (hMin : ∀ m ∈ phases, potDiff l ≤ potDiff m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m) :
    upwindSelect (potentialOrderParam phases lamI lamJ potDiff l) (lamI l) (lamJ l) = lamI l :=
  upwindSelect_of_nonneg (potentialOrderParam_nonneg_of_min lamI hMin hJ) (lamI l) (lamJ l)

/-- Strict maximum-potential sign theorem: `potentialOrderParam < 0` at a maximum of `potDiff` when
cell-$i$ mobilities are nonnegative and positive on some phase with strictly smaller potential. -/
theorem potentialOrderParam_lt_zero_of_max {phases : Finset ιP} {lamI : ιP → ℝ} (lamJ : ιP → ℝ)
    {potDiff : ιP → ℝ} {l : ιP} (hMax : ∀ m ∈ phases, potDiff m ≤ potDiff l)
    (hI : ∀ m ∈ phases, 0 ≤ lamI m) (hStrict : ∃ m ∈ phases, potDiff m < potDiff l ∧ 0 < lamI m) :
    potentialOrderParam phases lamI lamJ potDiff l < 0 := by
  rw [potentialOrderParam_def]; obtain ⟨m₀, hm₀, hlt₀, hpos₀⟩ := hStrict
  refine Finset.sum_neg' (fun m hm ↦ by split_ifs <;> nlinarith [hMax m hm, hI m hm]) ⟨m₀, hm₀, ?_⟩
  simp only [hlt₀, not_lt_of_ge (hMax m₀ hm₀), ↓reduceIte, add_zero]
  exact mul_neg_of_pos_of_neg hpos₀ (sub_neg.mpr hlt₀)

/-- Strict maximum-potential upstream selection: `upwindSelect` on `potentialOrderParam` selects
`lamJ l`. -/
theorem upwindSelect_potentialOrderParam_eq_right_of_max {phases : Finset ιP} {lamI : ιP → ℝ}
    (lamJ : ιP → ℝ) {potDiff : ιP → ℝ} {l : ιP} (hMax : ∀ m ∈ phases, potDiff m ≤ potDiff l)
    (hI : ∀ m ∈ phases, 0 ≤ lamI m) (hStrict : ∃ m ∈ phases, potDiff m < potDiff l ∧ 0 < lamI m) :
    upwindSelect (potentialOrderParam phases lamI lamJ potDiff l) (lamI l) (lamJ l) = lamJ l :=
  upwindSelect_of_neg (potentialOrderParam_lt_zero_of_max lamJ hMax hI hStrict) (lamI l) (lamJ l)

private lemma sum_eq_add_of_mem_iff_pair {phases : Finset ιP} {a b : ιP}
    (hPhases : ∀ m, m ∈ phases ↔ m = a ∨ m = b) (hab : a ≠ b) (F : ιP → ℝ) :
    ∑ m ∈ phases, F m = F a + F b := by
  classical
  have hPair : phases = {a, b} := by ext m; simp [hPhases]
  rw [hPair, Finset.sum_pair hab]

private lemma twoPhase_potentialOrder_upwind {phases : Finset ιP} {a b : ιP}
    (hPhases : ∀ m, m ∈ phases ↔ m = a ∨ m = b) {lamI lamJ potDiff : ιP → ℝ}
    (hlt : potDiff a < potDiff b) (hJb : 0 ≤ lamJ b) (hIa : 0 < lamI a) :
    upwindSelect (potentialOrderParam phases lamI lamJ potDiff a) (lamI a) (lamJ a) = lamI a ∧
      upwindSelect (potentialOrderParam phases lamI lamJ potDiff b) (lamI b) (lamJ b) = lamJ b := by
  have hab : a ≠ b := fun h ↦ (h ▸ hlt).false
  have hnot : ¬ potDiff b < potDiff a := not_lt_of_ge hlt.le
  have hωa : 0 ≤ potentialOrderParam phases lamI lamJ potDiff a := by
    rw [potentialOrderParam_def, sum_eq_add_of_mem_iff_pair hPhases hab]
    simp only [lt_irrefl, hlt, hnot, ↓reduceIte, sub_self, mul_zero, zero_add]
    exact mul_nonneg hJb (sub_nonneg.mpr hlt.le)
  have hωb : potentialOrderParam phases lamI lamJ potDiff b < 0 := by
    rw [potentialOrderParam_def, sum_eq_add_of_mem_iff_pair hPhases hab]
    simp only [lt_irrefl, hlt, hnot, ↓reduceIte, sub_self, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hIa (sub_neg.mpr hlt)
  exact ⟨upwindSelect_of_nonneg hωa _ _, upwindSelect_of_neg hωb _ _⟩

/-- Two-phase water-gas gravity upwinding when cell $i$ is higher (`Δz < 0`, depth downwards): heavy
water selects higher cell $i$ (`lamI w`) and light gas selects lower cell $j$ (`lamJ gPhase`). -/
theorem huGravityMobility_water_gas_of_dz_neg {phases : Finset ιP} {w gPhase : ιP}
    (hPhases : ∀ m, m ∈ phases ↔ m = w ∨ m = gPhase) (lamI lamJ ρ : ιP → ℝ) {g Δz : ℝ}
    (hΔz : Δz < 0) (hg : 0 < g) (hρ : ρ gPhase < ρ w) (hJg : 0 ≤ lamJ gPhase) (hIw : 0 < lamI w) :
    huGravityMobility phases lamI lamJ (fun m ↦ gravityHeadDiff (ρ m) g Δz) w = lamI w ∧
      huGravityMobility phases lamI lamJ (fun m ↦ gravityHeadDiff (ρ m) g Δz) gPhase =
        lamJ gPhase := by
  refine twoPhase_potentialOrder_upwind hPhases ?_ hJg hIw
  rw [gravityHeadDiff_def, gravityHeadDiff_def]
  exact mul_lt_mul_of_neg_right (mul_lt_mul_of_pos_right hρ hg) hΔz

/-- Two-phase water-gas gravity upwinding when cell $i$ is lower (`0 < Δz`, depth downwards): heavy
water selects higher cell $j$ (`lamJ w`) and light gas selects lower cell $i$ (`lamI gPhase`). -/
theorem huGravityMobility_water_gas_of_dz_pos {phases : Finset ιP} {w gPhase : ιP}
    (hPhases : ∀ m, m ∈ phases ↔ m = w ∨ m = gPhase) (lamI lamJ ρ : ιP → ℝ) {g Δz : ℝ}
    (hΔz : 0 < Δz) (hg : 0 < g) (hρ : ρ gPhase < ρ w) (hIg : 0 < lamI gPhase) (hJw : 0 ≤ lamJ w) :
    huGravityMobility phases lamI lamJ (fun m ↦ gravityHeadDiff (ρ m) g Δz) w = lamJ w ∧
      huGravityMobility phases lamI lamJ (fun m ↦ gravityHeadDiff (ρ m) g Δz) gPhase =
        lamI gPhase := by
  refine (twoPhase_potentialOrder_upwind (fun m ↦ (hPhases m).trans or_comm) ?_ hJw hIg).symm
  rw [gravityHeadDiff_def, gravityHeadDiff_def]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hρ hg) hΔz

/-- Two-phase water-gas capillary upwinding: with reference gas (`pcapDiff gPhase = 0`), strictly
decreasing `pcapW` on `[0, 1]`, `IsSaturationClosure` in both cells, and `SI gPhase < SJ gPhase`, we
have `pcapDiff w < 0`, water selects cell $i$ (`lamI w`), and gas selects cell $j$ (`lamJ gPhase`,
higher gas saturation). -/
theorem huCapillaryMobility_water_gas {phases : Finset ιP} {w gPhase : ιP}
    (hPhases : ∀ m, m ∈ phases ↔ m = w ∨ m = gPhase) {pcapW : ℝ → ℝ}
    (hAnti : StrictAntiOn pcapW (Set.Icc 0 1)) {SI SJ : ιP → ℝ}
    (hSI : IsSaturationClosure phases SI) (hSJ : IsSaturationClosure phases SJ)
    (hSg : SI gPhase < SJ gPhase) (lamI lamJ pcapDiff : ιP → ℝ) (hJg : 0 ≤ lamJ gPhase)
    (hIw : 0 < lamI w) (hpcapW : pcapDiff w = pcapW (SI w) - pcapW (SJ w))
    (hpcapG : pcapDiff gPhase = 0) :
    pcapDiff w < 0 ∧ huCapillaryMobility phases lamI lamJ pcapDiff w = lamI w ∧
      huCapillaryMobility phases lamI lamJ pcapDiff gPhase = lamJ gPhase := by
  have hw_mem : w ∈ phases := (hPhases w).mpr (Or.inl rfl)
  have hwg : w ≠ gPhase := fun hEq ↦ by
    have hSingle : ∀ F : ιP → ℝ, ∑ m ∈ phases, F m = F gPhase := fun F ↦ by
      classical
      have hSet : phases = {gPhase} := by ext m; simp [hPhases, hEq]
      rw [hSet, Finset.sum_singleton]
    linarith [(hSingle SI).symm.trans hSI.sum_eq_one, (hSingle SJ).symm.trans hSJ.sum_eq_one]
  have hSw : SJ w < SI w := by
    linarith [(sum_eq_add_of_mem_iff_pair hPhases hwg SI).symm.trans hSI.sum_eq_one,
      (sum_eq_add_of_mem_iff_pair hPhases hwg SJ).symm.trans hSJ.sum_eq_one]
  have hpcap_neg : pcapDiff w < 0 := by
    rw [hpcapW, sub_neg]; exact hAnti (hSJ.mem_Icc hw_mem) (hSI.mem_Icc hw_mem) hSw
  exact ⟨hpcap_neg, twoPhase_potentialOrder_upwind hPhases (by linarith [hpcapG]) hJg hIw⟩

/-- Concrete Brooks–Corey two-phase water-gas counterexample (`Fin 2`) to the prose slip that
capillary gas mobility selects the cell with lower gas saturation: `SI = (3/5, 2/5)` and
`SJ = (1/5, 4/5)` satisfy `IsSaturationClosure` with `SI 1 < SJ 1`, yet `huCapillaryMobility` with
`sec5CapillaryTableLaw` selects cell $j$ (`lamJ 1`, higher gas saturation) and `lamJ 1 ≠ lamI 1`. -/
theorem huCapillaryMobility_water_gas_counterexample :
    let phases : Finset (Fin 2) := Finset.univ
    let SI : Fin 2 → ℝ := fun l ↦ if l = 0 then (3 : ℝ) / 5 else 2 / 5
    let SJ : Fin 2 → ℝ := fun l ↦ if l = 0 then (1 : ℝ) / 5 else 4 / 5
    let lamI : Fin 2 → ℝ := fun l ↦ if l = 0 then phaseMobility (brooksCoreyRelPerm 1 2 (SI 0)) 1
      else phaseMobility (brooksCoreyRelPerm 1 3 (SI 1)) 1
    let lamJ : Fin 2 → ℝ := fun l ↦ if l = 0 then phaseMobility (brooksCoreyRelPerm 1 2 (SJ 0)) 1
      else phaseMobility (brooksCoreyRelPerm 1 3 (SJ 1)) 1
    let pcapDiff : Fin 2 → ℝ := fun l ↦
      if l = 0 then sec5CapillaryTableLaw (SI 0) - sec5CapillaryTableLaw (SJ 0) else 0
    IsSaturationClosure phases SI ∧ IsSaturationClosure phases SJ ∧
      StrictAntiOn sec5CapillaryTableLaw (Set.Ioi 0) ∧ SI 1 < SJ 1 ∧
      huCapillaryMobility phases lamI lamJ pcapDiff 0 = lamI 0 ∧
      huCapillaryMobility phases lamI lamJ pcapDiff 1 = lamJ 1 ∧ lamJ 1 ≠ lamI 1 := by
  intro phases SI SJ lamI lamJ pcapDiff
  have hPhases : ∀ m : Fin 2, m ∈ phases ↔ m = 0 ∨ m = 1 := by
    rw [Fin.forall_fin_two]; simp [phases]
  have hS (S : Fin 2 → ℝ) (h0 : 0 ≤ S 0) (h1 : 0 ≤ S 1) (hsum : S 0 + S 1 = 1) :
      IsSaturationClosure phases S := by
    rw [isSaturationClosure_iff, Fin.forall_fin_two,
      sum_eq_add_of_mem_iff_pair hPhases (by decide : (0 : Fin 2) ≠ 1)]
    exact ⟨⟨fun _ ↦ h0, fun _ ↦ h1⟩, hsum⟩
  have hAnti : StrictAntiOn sec5CapillaryTableLaw (Set.Ioi 0) := by
    rw [funext sec5CapillaryTableLaw_def]
    exact strictAntiOn_brooksCoreyCapillary (by norm_num) (by norm_num)
  have hlt : pcapDiff 0 < pcapDiff 1 := by
    have hcap := hAnti (by dsimp [SJ]; norm_num : (0 : ℝ) < SJ 0)
      (by dsimp [SI]; norm_num : (0 : ℝ) < SI 0) (by dsimp [SI, SJ]; norm_num)
    dsimp [pcapDiff]; linarith
  have hUp := twoPhase_potentialOrder_upwind hPhases (lamI := lamI) (lamJ := lamJ) hlt
    (by dsimp [lamJ, SJ]; rw [phaseMobility_def, brooksCoreyRelPerm_def]; norm_num)
    (by dsimp [lamI, SI]; rw [phaseMobility_def, brooksCoreyRelPerm_def]; norm_num)
  refine ⟨hS SI (by dsimp [SI]; norm_num) (by dsimp [SI]; norm_num) (by dsimp [SI]; norm_num),
    hS SJ (by dsimp [SJ]; norm_num) (by dsimp [SJ]; norm_num) (by dsimp [SJ]; norm_num),
    hAnti, by dsimp [SI, SJ]; norm_num, hUp.1, hUp.2, ?_⟩
  dsimp [lamI, lamJ, SI, SJ]
  rw [phaseMobility_def, phaseMobility_def, brooksCoreyRelPerm_def, brooksCoreyRelPerm_def]
  norm_num

end PotentialOrdering

/-! ### 2. Hybrid Upwinding Force Decomposition and Component Fluxes -/

section HybridUpwinding
variable {ιP : Type*}

/-- Relation between discrete phase-pressure difference
`phasePressure pI pcapI - phasePressure pJ pcapJ` (Eq. (5)) and capillary phase potential
difference `capillaryPotentialDiff (pI - pJ) (pcapI - pcapJ) gL` (Eq. (12)). -/
theorem capillaryPotentialDiff_eq_phasePotentialDiff_sub (pI pJ pcapI pcapJ gL : ℝ) :
    phasePotentialDiff (phasePressure pI pcapI - phasePressure pJ pcapJ) gL =
      capillaryPotentialDiff (pI - pJ) (pcapI - pcapJ) gL := by
  rw [phasePotentialDiff_def, phasePressure_def, phasePressure_def, capillaryPotentialDiff_def]
  ring

/-- Viscous phase velocity contribution $(\lambda_\ell^V / \lambda_t^V) u_t$ in HU TV. -/
noncomputable def huViscousTerm (phases : Finset ιP) (ut : ℝ) (lamV : ιP → ℝ) (l : ιP) : ℝ :=
  fractionalFlow phases lamV l * ut
theorem huViscousTerm_def (phases : Finset ιP) (ut : ℝ) (lamV : ιP → ℝ) (l : ιP) :
    huViscousTerm phases ut lamV l = fractionalFlow phases lamV l * ut := rfl
@[simp, grind =] theorem huViscousTerm_empty (ut : ℝ) (lamV : ιP → ℝ) (l : ιP) :
    huViscousTerm (∅ : Finset ιP) ut lamV l = 0 := by simp [huViscousTerm_def, fractionalFlow_def]
@[simp, grind =] theorem huViscousTerm_zero_ut (phases : Finset ιP) (lamV : ιP → ℝ) (l : ιP) :
    huViscousTerm phases 0 lamV l = 0 := by simp [huViscousTerm_def]

/-- Gravity counter-current phase velocity contribution in HU TV. -/
noncomputable def huGravityTerm (phases : Finset ιP) (T : ℝ) (lamG gDiff : ιP → ℝ) (l : ιP) : ℝ :=
  T * ∑ m ∈ phases, (lamG l * lamG m / totalMobility phases lamG) * (gDiff m - gDiff l)
theorem huGravityTerm_def (phases : Finset ιP) (T : ℝ) (lamG gDiff : ιP → ℝ) (l : ιP) :
    huGravityTerm phases T lamG gDiff l =
      T * ∑ m ∈ phases, (lamG l * lamG m / totalMobility phases lamG) * (gDiff m - gDiff l) := rfl
@[simp, grind =] theorem huGravityTerm_empty (T : ℝ) (lamG gDiff : ιP → ℝ) (l : ιP) :
    huGravityTerm (∅ : Finset ιP) T lamG gDiff l = 0 := by simp [huGravityTerm_def]

/-- Capillary counter-current phase velocity contribution in HU TV. -/
noncomputable def huCapillaryTerm (phases : Finset ιP) (T : ℝ) (lamC pcapDiff : ιP → ℝ) (l : ιP) :
    ℝ := T * ∑ m ∈ phases, (lamC l * lamC m / totalMobility phases lamC) * (pcapDiff m - pcapDiff l)
theorem huCapillaryTerm_def (phases : Finset ιP) (T : ℝ) (lamC pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryTerm phases T lamC pcapDiff l = T * ∑ m ∈ phases,
      (lamC l * lamC m / totalMobility phases lamC) * (pcapDiff m - pcapDiff l) := rfl
@[simp, grind =] theorem huCapillaryTerm_empty (T : ℝ) (lamC pcapDiff : ιP → ℝ) (l : ιP) :
    huCapillaryTerm (∅ : Finset ιP) T lamC pcapDiff l = 0 := by simp [huCapillaryTerm_def]

/-- Hybrid Upwinding Total Velocity (TV) phase velocity combining `lamV`, `lamG`, `lamC`. -/
noncomputable def huTvPhaseVelocity (phases : Finset ιP) (T ut : ℝ)
    (lamV lamG lamC gDiff pcapDiff : ιP → ℝ) (l : ιP) : ℝ :=
  huViscousTerm phases ut lamV l + huGravityTerm phases T lamG gDiff l +
    huCapillaryTerm phases T lamC pcapDiff l
theorem huTvPhaseVelocity_def (phases : Finset ιP) (T ut : ℝ)
    (lamV lamG lamC gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTvPhaseVelocity phases T ut lamV lamG lamC gDiff pcapDiff l =
      huViscousTerm phases ut lamV l + huGravityTerm phases T lamG gDiff l +
        huCapillaryTerm phases T lamC pcapDiff l := rfl
@[simp, grind =] theorem huTvPhaseVelocity_empty (T ut : ℝ)
    (lamV lamG lamC gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTvPhaseVelocity (∅ : Finset ιP) T ut lamV lamG lamC gDiff pcapDiff l = 0 := by
  simp [huTvPhaseVelocity_def]

/-- Viscous phase mass flux contribution $(\Lambda_\ell^V / \Lambda_t^V) f_t$ in HU TM. -/
noncomputable def huTmViscousTerm (phases : Finset ιP) (ft : ℝ) (ΛV : ιP → ℝ) (l : ιP) : ℝ :=
  massFractionalFlow phases ΛV l * ft
theorem huTmViscousTerm_def (phases : Finset ιP) (ft : ℝ) (ΛV : ιP → ℝ) (l : ιP) :
    huTmViscousTerm phases ft ΛV l = massFractionalFlow phases ΛV l * ft := rfl
@[simp, grind =] theorem huTmViscousTerm_empty (ft : ℝ) (ΛV : ιP → ℝ) (l : ιP) :
    huTmViscousTerm (∅ : Finset ιP) ft ΛV l = 0 := by
  simp [huTmViscousTerm_def, massFractionalFlow_def]
@[simp, grind =] theorem huTmViscousTerm_zero_ft (phases : Finset ιP) (ΛV : ιP → ℝ) (l : ιP) :
    huTmViscousTerm phases 0 ΛV l = 0 := by simp [huTmViscousTerm_def]

/-- Gravity counter-current phase mass flux contribution in HU TM. -/
noncomputable def huTmGravityTerm (phases : Finset ιP) (T : ℝ) (ΛG gDiff : ιP → ℝ) (l : ιP) : ℝ :=
  T * ∑ m ∈ phases, (ΛG l * ΛG m / totalMassMobility phases ΛG) * (gDiff m - gDiff l)
theorem huTmGravityTerm_def (phases : Finset ιP) (T : ℝ) (ΛG gDiff : ιP → ℝ) (l : ιP) :
    huTmGravityTerm phases T ΛG gDiff l =
      T * ∑ m ∈ phases, (ΛG l * ΛG m / totalMassMobility phases ΛG) * (gDiff m - gDiff l) := rfl
@[simp, grind =] theorem huTmGravityTerm_empty (T : ℝ) (ΛG gDiff : ιP → ℝ) (l : ιP) :
    huTmGravityTerm (∅ : Finset ιP) T ΛG gDiff l = 0 := by simp [huTmGravityTerm_def]

/-- Capillary counter-current phase mass flux contribution in HU TM. -/
noncomputable def huTmCapillaryTerm (phases : Finset ιP) (T : ℝ) (ΛC pcapDiff : ιP → ℝ) (l : ιP) :
    ℝ := T * ∑ m ∈ phases, (ΛC l * ΛC m / totalMassMobility phases ΛC) * (pcapDiff m - pcapDiff l)
theorem huTmCapillaryTerm_def (phases : Finset ιP) (T : ℝ) (ΛC pcapDiff : ιP → ℝ) (l : ιP) :
    huTmCapillaryTerm phases T ΛC pcapDiff l = T * ∑ m ∈ phases,
      (ΛC l * ΛC m / totalMassMobility phases ΛC) * (pcapDiff m - pcapDiff l) := rfl
@[simp, grind =] theorem huTmCapillaryTerm_empty (T : ℝ) (ΛC pcapDiff : ιP → ℝ) (l : ιP) :
    huTmCapillaryTerm (∅ : Finset ιP) T ΛC pcapDiff l = 0 := by simp [huTmCapillaryTerm_def]

/-- Hybrid Upwinding Total Mass Flux (TM) phase mass flux combining `ΛV`, `ΛG`, `ΛC`. -/
noncomputable def huTmPhaseMassFlux (phases : Finset ιP) (T ft : ℝ)
    (ΛV ΛG ΛC gDiff pcapDiff : ιP → ℝ) (l : ιP) : ℝ :=
  huTmViscousTerm phases ft ΛV l + huTmGravityTerm phases T ΛG gDiff l +
    huTmCapillaryTerm phases T ΛC pcapDiff l
theorem huTmPhaseMassFlux_def (phases : Finset ιP) (T ft : ℝ)
    (ΛV ΛG ΛC gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTmPhaseMassFlux phases T ft ΛV ΛG ΛC gDiff pcapDiff l =
      huTmViscousTerm phases ft ΛV l + huTmGravityTerm phases T ΛG gDiff l +
        huTmCapillaryTerm phases T ΛC pcapDiff l := rfl
@[simp, grind =] theorem huTmPhaseMassFlux_empty (T ft : ℝ)
    (ΛV ΛG ΛC gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTmPhaseMassFlux (∅ : Finset ιP) T ft ΛV ΛG ΛC gDiff pcapDiff l = 0 := by
  simp [huTmPhaseMassFlux_def]

/-- Term-by-term upwinded Total Velocity (TV) component mass flux. -/
noncomputable def huTvComponentFlux (phases : Finset ιP) (xI xJ ρI ρJ V G C : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, (upwindSelect (V l) (xI l * ρI l) (xJ l * ρJ l) * V l +
    upwindSelect (G l) (xI l * ρI l) (xJ l * ρJ l) * G l +
    upwindSelect (C l) (xI l * ρI l) (xJ l * ρJ l) * C l)
theorem huTvComponentFlux_def (phases : Finset ιP) (xI xJ ρI ρJ V G C : ιP → ℝ) :
    huTvComponentFlux phases xI xJ ρI ρJ V G C =
      ∑ l ∈ phases, (upwindSelect (V l) (xI l * ρI l) (xJ l * ρJ l) * V l +
        upwindSelect (G l) (xI l * ρI l) (xJ l * ρJ l) * G l +
        upwindSelect (C l) (xI l * ρI l) (xJ l * ρJ l) * C l) := rfl
@[simp, grind =] theorem huTvComponentFlux_empty (xI xJ ρI ρJ V G C : ιP → ℝ) :
    huTvComponentFlux (∅ : Finset ιP) xI xJ ρI ρJ V G C = 0 := by simp [huTvComponentFlux_def]

/-- Term-by-term upwinded Total Mass Flux (TM) component mass flux. -/
noncomputable def huTmComponentFlux (phases : Finset ιP) (xI xJ V G C : ιP → ℝ) : ℝ :=
  ∑ l ∈ phases, (upwindSelect (V l) (xI l) (xJ l) * V l +
    upwindSelect (G l) (xI l) (xJ l) * G l + upwindSelect (C l) (xI l) (xJ l) * C l)
theorem huTmComponentFlux_def (phases : Finset ιP) (xI xJ V G C : ιP → ℝ) :
    huTmComponentFlux phases xI xJ V G C =
      ∑ l ∈ phases, (upwindSelect (V l) (xI l) (xJ l) * V l +
        upwindSelect (G l) (xI l) (xJ l) * G l + upwindSelect (C l) (xI l) (xJ l) * C l) := rfl
@[simp, grind =] theorem huTmComponentFlux_empty (xI xJ V G C : ιP → ℝ) :
    huTmComponentFlux (∅ : Finset ιP) xI xJ V G C = 0 := by simp [huTmComponentFlux_def]

/-- Reduction of `huTvPhaseVelocity` to `tvPhaseVelocity` for a shared mobility `lamT`. -/
theorem huTvPhaseVelocity_eq_tvPhaseVelocity (phases : Finset ιP) (T ut : ℝ)
    (lamT gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTvPhaseVelocity phases T ut lamT lamT lamT gDiff pcapDiff l =
      tvPhaseVelocity phases T ut lamT gDiff pcapDiff l := by
  rw [huTvPhaseVelocity_def, huViscousTerm_def, huGravityTerm_def, huCapillaryTerm_def,
    tvPhaseVelocity_def]

/-- Reduction of `huTmPhaseMassFlux` to `tmPhaseMassFlux` for a shared mass mobility `ΛT`. -/
theorem huTmPhaseMassFlux_eq_tmPhaseMassFlux (phases : Finset ιP) (T ft : ℝ)
    (ΛT gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    huTmPhaseMassFlux phases T ft ΛT ΛT ΛT gDiff pcapDiff l =
      tmPhaseMassFlux phases T ft ΛT gDiff pcapDiff l := by
  rw [huTmPhaseMassFlux_def, huTmViscousTerm_def, huTmGravityTerm_def, huTmCapillaryTerm_def,
    tmPhaseMassFlux_def]

private lemma sum_symm_force_eq_zero (phases : Finset ιP) (T C : ℝ) (w d : ιP → ℝ) :
    ∑ l ∈ phases, T * (∑ m ∈ phases, (w l * w m / C) * (d m - d l)) = 0 := by
  rw [← Finset.mul_sum]
  suffices h : ∑ l ∈ phases, ∑ m ∈ phases, (w l * w m / C) * (d m - d l) = 0 by rw [h, mul_zero]
  have hSwap : ∑ l ∈ phases, ∑ m ∈ phases, (w l * w m / C) * (d m - d l) =
      -(∑ l ∈ phases, ∑ m ∈ phases, (w l * w m / C) * (d m - d l)) := by
    calc ∑ l ∈ phases, ∑ m ∈ phases, (w l * w m / C) * (d m - d l)
        = ∑ m ∈ phases, ∑ l ∈ phases, (w l * w m / C) * (d m - d l) := Finset.sum_comm
      _ = ∑ m ∈ phases, ∑ l ∈ phases, -((w m * w l / C) * (d l - d m)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -(∑ m ∈ phases, ∑ l ∈ phases, (w m * w l / C) * (d l - d m)) := by
          simp only [Finset.sum_neg_distrib]
  linarith

/-- Zero-sum conservation of the HU gravity velocity term across `phases`. -/
theorem sum_huGravityTerm_eq_zero (phases : Finset ιP) (T : ℝ) (lamG gDiff : ιP → ℝ) :
    ∑ l ∈ phases, huGravityTerm phases T lamG gDiff l = 0 :=
  sum_symm_force_eq_zero phases T (totalMobility phases lamG) lamG gDiff

/-- Zero-sum conservation of the HU capillary velocity term across `phases`. -/
theorem sum_huCapillaryTerm_eq_zero (phases : Finset ιP) (T : ℝ) (lamC pcapDiff : ιP → ℝ) :
    ∑ l ∈ phases, huCapillaryTerm phases T lamC pcapDiff l = 0 :=
  sum_symm_force_eq_zero phases T (totalMobility phases lamC) lamC pcapDiff

/-- Total-velocity conservation for `huTvPhaseVelocity`: when `totalMobility phases lamV ≠ 0`, HU
phase velocities sum to `ut` even when `lamV`, `lamG`, and `lamC` are distinct families. -/
theorem sum_huTvPhaseVelocity_eq_ut (phases : Finset ιP) (T ut : ℝ)
    (lamV lamG lamC gDiff pcapDiff : ιP → ℝ) (hlamV : totalMobility phases lamV ≠ 0) :
    ∑ l ∈ phases, huTvPhaseVelocity phases T ut lamV lamG lamC gDiff pcapDiff l = ut := by
  simp only [huTvPhaseVelocity_def, Finset.sum_add_distrib]
  rw [sum_huGravityTerm_eq_zero, sum_huCapillaryTerm_eq_zero, add_zero, add_zero]
  simp only [huViscousTerm_def, ← Finset.sum_mul, sum_fractionalFlow_eq_one phases lamV hlamV,
    one_mul]

/-- Total-mass-flux conservation for `huTmPhaseMassFlux` when `totalMassMobility phases ΛV ≠ 0`. -/
theorem sum_huTmPhaseMassFlux_eq_ft (phases : Finset ιP) (T ft : ℝ)
    (ΛV ΛG ΛC gDiff pcapDiff : ιP → ℝ) (hΛV : totalMassMobility phases ΛV ≠ 0) :
    ∑ l ∈ phases, huTmPhaseMassFlux phases T ft ΛV ΛG ΛC gDiff pcapDiff l = ft :=
  sum_huTvPhaseVelocity_eq_ut phases T ft ΛV ΛG ΛC gDiff pcapDiff hΛV

private lemma sum_upwindSelect_comp_eq_one {ιC : Type*} (comps : Finset ιC) (xI xJ : ιC → ℝ)
    (X : ℝ) (hxI : ∑ c ∈ comps, xI c = 1) (hxJ : ∑ c ∈ comps, xJ c = 1) :
    ∑ c ∈ comps, upwindSelect X (xI c) (xJ c) = 1 := by
  by_cases hX : 0 ≤ X <;> simp [hX, lt_of_not_ge, hxI, hxJ]

/-- Summing term-by-term upwinded TM component fluxes over `comps` recovers `∑ l, (V l + G l + C l)`
under unity composition sums in cells $i$ and $j$. -/
theorem sum_huTmComponentFlux_eq_sum_phaseFlux {ιC : Type*} (comps : Finset ιC) (phases : Finset ιP)
    (xI xJ : ιC → ιP → ℝ) (V G C : ιP → ℝ) (hxI : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1)
    (hxJ : ∀ l ∈ phases, ∑ c ∈ comps, xJ c l = 1) :
    ∑ c ∈ comps, huTmComponentFlux phases (xI c) (xJ c) V G C =
      ∑ l ∈ phases, (V l + G l + C l) := by
  simp only [huTmComponentFlux_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_upwindSelect_comp_eq_one comps _ _ (V l) (hxI l hl) (hxJ l hl),
    sum_upwindSelect_comp_eq_one comps _ _ (G l) (hxI l hl) (hxJ l hl),
    sum_upwindSelect_comp_eq_one comps _ _ (C l) (hxI l hl) (hxJ l hl)]; ring

/-- Exact discrete total-mass conservation under term-by-term HU component upwinding. -/
theorem sum_huTmComponentFlux_eq_ft {ιC : Type*} (comps : Finset ιC) (phases : Finset ιP)
    (T ft : ℝ) (xI xJ : ιC → ιP → ℝ) (ΛV ΛG ΛC gDiff pcapDiff : ιP → ℝ)
    (hxI : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1) (hxJ : ∀ l ∈ phases, ∑ c ∈ comps, xJ c l = 1)
    (hΛV : totalMassMobility phases ΛV ≠ 0) :
    ∑ c ∈ comps, huTmComponentFlux phases (xI c) (xJ c) (huTmViscousTerm phases ft ΛV)
      (huTmGravityTerm phases T ΛG gDiff) (huTmCapillaryTerm phases T ΛC pcapDiff) = ft := by
  rw [sum_huTmComponentFlux_eq_sum_phaseFlux comps phases xI xJ _ _ _ hxI hxJ]
  exact sum_huTmPhaseMassFlux_eq_ft phases T ft ΛV ΛG ΛC gDiff pcapDiff hΛV

private lemma sum_upwindSelect_comp_mul_eq {ιC : Type*} (comps : Finset ιC) (xI xJ : ιC → ℝ)
    (rI rJ X : ℝ) (hxI : ∑ c ∈ comps, xI c = 1) (hxJ : ∑ c ∈ comps, xJ c = 1) :
    ∑ c ∈ comps, upwindSelect X (xI c * rI) (xJ c * rJ) = upwindSelect X rI rJ := by
  by_cases hX : 0 ≤ X
  · simp only [upwindSelect_of_nonneg hX, ← Finset.sum_mul, hxI, one_mul]
  · simp only [upwindSelect_of_neg (lt_of_not_ge hX), ← Finset.sum_mul, hxJ, one_mul]

/-- Summing term-by-term upwinded TV component fluxes over `comps` recovers the sum of term-wise
upwinded phase mass fluxes under unity composition sums in cells $i$ and $j$. -/
theorem sum_huTvComponentFlux_eq_sum_phaseMassFlux {ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (xI xJ : ιC → ιP → ℝ) (ρI ρJ V G C : ιP → ℝ)
    (hxI : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1)
    (hxJ : ∀ l ∈ phases, ∑ c ∈ comps, xJ c l = 1) :
    ∑ c ∈ comps, huTvComponentFlux phases (xI c) (xJ c) ρI ρJ V G C =
      ∑ l ∈ phases, (upwindSelect (V l) (ρI l) (ρJ l) * V l +
        upwindSelect (G l) (ρI l) (ρJ l) * G l +
        upwindSelect (C l) (ρI l) (ρJ l) * C l) := by
  simp only [huTvComponentFlux_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_upwindSelect_comp_mul_eq comps _ _ (ρI l) (ρJ l) (V l) (hxI l hl) (hxJ l hl),
    sum_upwindSelect_comp_mul_eq comps _ _ (ρI l) (ρJ l) (G l) (hxI l hl) (hxJ l hl),
    sum_upwindSelect_comp_mul_eq comps _ _ (ρI l) (ρJ l) (C l) (hxI l hl) (hxJ l hl)]

/-- Under equal cell phase densities `ρI = ρ` and `ρJ = ρ` and unity composition sums, summing
term-by-term upwinded TV component fluxes over `comps` recovers
`∑ l ∈ phases, ρ l * (V l + G l + C l)`. -/
theorem sum_huTvComponentFlux_eq_sum_phase_mul_of_const_density {ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (xI xJ : ιC → ιP → ℝ) (ρI ρJ ρ V G C : ιP → ℝ)
    (hxI : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1)
    (hxJ : ∀ l ∈ phases, ∑ c ∈ comps, xJ c l = 1)
    (hρI : ρI = ρ) (hρJ : ρJ = ρ) :
    ∑ c ∈ comps, huTvComponentFlux phases (xI c) (xJ c) ρI ρJ V G C =
      ∑ l ∈ phases, ρ l * (V l + G l + C l) := by
  rw [hρI, hρJ, sum_huTvComponentFlux_eq_sum_phaseMassFlux comps phases xI xJ ρ ρ V G C hxI hxJ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [upwindSelect_same]
  ring

/-- Exact skew-symmetry of `huViscousTerm` under cell swap and `ut ↦ -ut` (including `ut = 0`). -/
theorem huViscousTerm_skew (phases : Finset ιP) (ut : ℝ) (lamI lamJ : ιP → ℝ) (l : ιP) :
    huViscousTerm phases (-ut) (fun m ↦ huViscousMobility (-ut) (lamJ m) (lamI m)) l =
      -huViscousTerm phases ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)) l := by
  by_cases hut : ut = 0
  · simp [hut]
  · rw [show (fun m ↦ huViscousMobility (-ut) (lamJ m) (lamI m)) =
        (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)) from
        funext fun m ↦ upwindSelect_neg_of_ne_zero hut (lamI m) (lamJ m),
      huViscousTerm_def, huViscousTerm_def]; ring

/-- Exact skew-symmetry of `huTmViscousTerm` under cell swap and `ft ↦ -ft` (including `ft = 0`). -/
theorem huTmViscousTerm_skew (phases : Finset ιP) (ft : ℝ) (ΛI ΛJ : ιP → ℝ) (l : ιP) :
    huTmViscousTerm phases (-ft) (fun m ↦ upwindSelect (-ft) (ΛJ m) (ΛI m)) l =
      -huTmViscousTerm phases ft (fun m ↦ upwindSelect ft (ΛI m) (ΛJ m)) l :=
  huViscousTerm_skew phases ft ΛI ΛJ l

private lemma forceTerm_skew (phases : Finset ιP) (T : ℝ) {lam₁ lam₂ : ιP → ℝ} (d : ιP → ℝ)
    {l : ιP} (hl : l ∈ phases) (hEq : ∀ m ∈ phases, lam₂ m = lam₁ m) :
    T * ∑ m ∈ phases, (lam₂ l * lam₂ m / totalMobility phases lam₂) * (-d m - -d l) =
      -(T * ∑ m ∈ phases, (lam₁ l * lam₁ m / totalMobility phases lam₁) * (d m - d l)) := by
  have hTot : totalMobility phases lam₂ = totalMobility phases lam₁ := by
    rw [totalMobility_def, totalMobility_def]; exact Finset.sum_congr rfl hEq
  rw [hTot, hEq l hl, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hEq m hm]; ring

/-- Skew-symmetry of `huGravityTerm` under cell reversal when `huGravityParam ≠ 0` on `phases`. -/
theorem huGravityTerm_skew (phases : Finset ιP) (T : ℝ) (lamI lamJ gDiff : ιP → ℝ) {l : ιP}
    (hl : l ∈ phases) (hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0) :
    huGravityTerm phases T (huGravityMobility phases lamJ lamI (fun m ↦ -gDiff m))
      (fun m ↦ -gDiff m) l =
      -huGravityTerm phases T (huGravityMobility phases lamI lamJ gDiff) gDiff l :=
  forceTerm_skew phases T gDiff hl fun m hm ↦
    huGravityMobility_of_neg phases lamI lamJ gDiff (hωG m hm)

/-- Skew-symmetry of `huCapillaryTerm` under cell reversal when `huCapillaryParam ≠ 0` on
`phases`. -/
theorem huCapillaryTerm_skew (phases : Finset ιP) (T : ℝ) (lamI lamJ pcapDiff : ιP → ℝ) {l : ιP}
    (hl : l ∈ phases) (hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) :
    huCapillaryTerm phases T (huCapillaryMobility phases lamJ lamI (fun m ↦ -pcapDiff m))
      (fun m ↦ -pcapDiff m) l =
      -huCapillaryTerm phases T (huCapillaryMobility phases lamI lamJ pcapDiff) pcapDiff l :=
  forceTerm_skew phases T pcapDiff hl fun m hm ↦
    huCapillaryMobility_of_neg phases lamI lamJ pcapDiff (hωC m hm)

/-- Skew-symmetry of `huTvPhaseVelocity` under cell reversal when `huGravityParam` and
`huCapillaryParam` are nonzero across `phases`. -/
theorem huTvPhaseVelocity_skew (phases : Finset ιP) (T ut : ℝ)
    (lamI lamJ gDiff pcapDiff : ιP → ℝ) {l : ιP} (hl : l ∈ phases)
    (hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) :
    huTvPhaseVelocity phases T (-ut) (fun m ↦ huViscousMobility (-ut) (lamJ m) (lamI m))
      (huGravityMobility phases lamJ lamI (fun m ↦ -gDiff m))
      (huCapillaryMobility phases lamJ lamI (fun m ↦ -pcapDiff m))
      (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) l =
      -huTvPhaseVelocity phases T ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m))
        (huGravityMobility phases lamI lamJ gDiff)
        (huCapillaryMobility phases lamI lamJ pcapDiff) gDiff pcapDiff l := by
  rw [huTvPhaseVelocity_def, huTvPhaseVelocity_def, huViscousTerm_skew phases ut lamI lamJ l,
    huGravityTerm_skew phases T lamI lamJ gDiff hl hωG,
    huCapillaryTerm_skew phases T lamI lamJ pcapDiff hl hωC]; ring

/-- Skew-symmetry of `huTvComponentFlux` lifted from skew-symmetric force terms `(V, G, C)`. -/
theorem huTvComponentFlux_skew (phases : Finset ιP) (xI xJ ρI ρJ V₁ G₁ C₁ V₂ G₂ C₂ : ιP → ℝ)
    (hV : ∀ l ∈ phases, V₂ l = -V₁ l) (hG : ∀ l ∈ phases, G₂ l = -G₁ l)
    (hC : ∀ l ∈ phases, C₂ l = -C₁ l) :
    huTvComponentFlux phases xJ xI ρJ ρI V₂ G₂ C₂ =
      -huTvComponentFlux phases xI xJ ρI ρJ V₁ G₁ C₁ := by
  rw [huTvComponentFlux_def, huTvComponentFlux_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hV l hl, hG l hl, hC l hl, upwindSelect_mul_neg (V₁ l) (xI l * ρI l) (xJ l * ρJ l),
    upwindSelect_mul_neg (G₁ l) (xI l * ρI l) (xJ l * ρJ l),
    upwindSelect_mul_neg (C₁ l) (xI l * ρI l) (xJ l * ρJ l)]; ring

/-- Skew-symmetry of `huTmComponentFlux` lifted from skew-symmetric force terms `(V, G, C)`. -/
theorem huTmComponentFlux_skew (phases : Finset ιP) (xI xJ V₁ G₁ C₁ V₂ G₂ C₂ : ιP → ℝ)
    (hV : ∀ l ∈ phases, V₂ l = -V₁ l) (hG : ∀ l ∈ phases, G₂ l = -G₁ l)
    (hC : ∀ l ∈ phases, C₂ l = -C₁ l) :
    huTmComponentFlux phases xJ xI V₂ G₂ C₂ = -huTmComponentFlux phases xI xJ V₁ G₁ C₁ := by
  rw [huTmComponentFlux_def, huTmComponentFlux_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hV l hl, hG l hl, hC l hl, upwindSelect_mul_neg (V₁ l) (xI l) (xJ l),
    upwindSelect_mul_neg (G₁ l) (xI l) (xJ l), upwindSelect_mul_neg (C₁ l) (xI l) (xJ l)]; ring

/-- End-to-end skew-symmetry of the HU TV component flux under cell reversal. -/
theorem huTvComponentFlux_hu_skew (phases : Finset ιP) (T ut : ℝ)
    (xI xJ ρI ρJ lamI lamJ gDiff pcapDiff : ιP → ℝ)
    (hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) :
    huTvComponentFlux phases xJ xI ρJ ρI
      (huViscousTerm phases (-ut) (fun m ↦ huViscousMobility (-ut) (lamJ m) (lamI m)))
      (huGravityTerm phases T (huGravityMobility phases lamJ lamI (fun m ↦ -gDiff m))
        (fun m ↦ -gDiff m))
      (huCapillaryTerm phases T (huCapillaryMobility phases lamJ lamI (fun m ↦ -pcapDiff m))
        (fun m ↦ -pcapDiff m)) =
      -huTvComponentFlux phases xI xJ ρI ρJ
        (huViscousTerm phases ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)))
        (huGravityTerm phases T (huGravityMobility phases lamI lamJ gDiff) gDiff)
        (huCapillaryTerm phases T (huCapillaryMobility phases lamI lamJ pcapDiff) pcapDiff) :=
  huTvComponentFlux_skew phases xI xJ ρI ρJ _ _ _ _ _ _
    (fun l _ ↦ huViscousTerm_skew phases ut lamI lamJ l)
    (fun _ hl ↦ huGravityTerm_skew phases T lamI lamJ gDiff hl hωG)
    (fun _ hl ↦ huCapillaryTerm_skew phases T lamI lamJ pcapDiff hl hωC)

/-- Consistency of `huTvPhaseVelocity` on homogeneous cell mobilities (`lamI = lamJ = lam`). -/
theorem huTvPhaseVelocity_same_eq_standardPhaseVelocity (phases : Finset ιP) (T Δp : ℝ)
    (lam gDiff pcapDiff ΔΦ : ιP → ℝ) (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    huTvPhaseVelocity phases T (totalVelocity phases T lam ΔΦ)
      (fun m ↦ huViscousMobility (totalVelocity phases T lam ΔΦ) (lam m) (lam m))
      (huGravityMobility phases lam lam gDiff) (huCapillaryMobility phases lam lam pcapDiff)
      gDiff pcapDiff l = standardPhaseVelocity T (lam l) (ΔΦ l) := by
  rw [show (fun m ↦ huViscousMobility (totalVelocity phases T lam ΔΦ) (lam m) (lam m)) = lam from
      funext fun m ↦ huViscousMobility_same _ (lam m),
    funext (huGravityMobility_same phases lam gDiff),
    funext (huCapillaryMobility_same phases lam pcapDiff), huTvPhaseVelocity_eq_tvPhaseVelocity]
  exact tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lam gDiff pcapDiff ΔΦ hlam hΦ hl

/-- Consistency of `huTvComponentFlux` on homogeneous cell states with `standardComponentFlux`. -/
theorem huTvComponentFlux_same_eq_standardComponentFlux (phases : Finset ιP) (T Δp : ℝ)
    (x ρ lam gDiff pcapDiff ΔΦ : ιP → ℝ) (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    huTvComponentFlux phases x x ρ ρ
      (huViscousTerm phases (totalVelocity phases T lam ΔΦ)
        (fun m ↦ huViscousMobility (totalVelocity phases T lam ΔΦ) (lam m) (lam m)))
      (huGravityTerm phases T (huGravityMobility phases lam lam gDiff) gDiff)
      (huCapillaryTerm phases T (huCapillaryMobility phases lam lam pcapDiff) pcapDiff) =
      standardComponentFlux phases T x ρ lam ΔΦ := by
  rw [huTvComponentFlux_def, standardComponentFlux_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [upwindSelect_same]
  have hVel := huTvPhaseVelocity_same_eq_standardPhaseVelocity phases T Δp lam gDiff pcapDiff ΔΦ
    hlam hΦ hl
  rw [huTvPhaseVelocity_def] at hVel; linear_combination x l * ρ l * hVel

end HybridUpwinding

/-! ### 3. Brenier–Jaffré / Moncorgé Phase Upwinding and `PPU-PU = PPU` Equivalence -/

section PhaseUpwinding
variable {ιP : Type*}

/-- Brenier–Jaffré / Moncorgé Phase Upwinding (PU) indicator combining `ut` with potential ordering
on `gDiff + pcapDiff`. -/
noncomputable def puParam (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ)
    (l : ιP) : ℝ := ut + T * potentialOrderParam phases lamI lamJ (fun m ↦ gDiff m + pcapDiff m) l
theorem puParam_def (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    puParam phases T ut lamI lamJ gDiff pcapDiff l =
      ut + T * potentialOrderParam phases lamI lamJ (fun m ↦ gDiff m + pcapDiff m) l := rfl
@[simp, grind =] theorem puParam_empty (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    puParam (∅ : Finset ιP) T ut lamI lamJ gDiff pcapDiff l = ut := by simp [puParam_def]

/-- Antisymmetry of `puParam` under interface reversal. -/
theorem puParam_neg (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ) (l : ιP) :
    puParam phases T (-ut) lamJ lamI (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) l =
      -puParam phases T ut lamI lamJ gDiff pcapDiff l := by
  rw [puParam_def, puParam_def, show (fun m ↦ -gDiff m + -pcapDiff m) =
    fun m ↦ -(gDiff m + pcapDiff m) from funext fun _ ↦ by ring, potentialOrderParam_neg]; ring

/-- Brenier–Jaffré / Moncorgé Phase Upwinding (PU) transport mobility upwinded by `puParam`. -/
noncomputable def puMobility (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ)
    (l : ιP) : ℝ := upwindSelect (puParam phases T ut lamI lamJ gDiff pcapDiff l) (lamI l) (lamJ l)
theorem puMobility_def (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ)
    (l : ιP) : puMobility phases T ut lamI lamJ gDiff pcapDiff l =
      upwindSelect (puParam phases T ut lamI lamJ gDiff pcapDiff l) (lamI l) (lamJ l) := rfl
@[simp, grind =] theorem puMobility_same (phases : Finset ιP) (T ut : ℝ) (lam gDiff pcapDiff :
    ιP → ℝ) (l : ιP) : puMobility phases T ut lam lam gDiff pcapDiff l = lam l := by
  simp [puMobility_def]

/-- Cell-reversal invariance of `puMobility` whenever `puParam` is nonzero. -/
theorem puMobility_of_neg (phases : Finset ιP) (T ut : ℝ) (lamI lamJ gDiff pcapDiff : ιP → ℝ)
    {l : ιP} (hω : puParam phases T ut lamI lamJ gDiff pcapDiff l ≠ 0) :
    puMobility phases T (-ut) lamJ lamI (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) l =
      puMobility phases T ut lamI lamJ gDiff pcapDiff l := by
  rw [puMobility_def, puMobility_def, puParam_neg]
  exact upwindSelect_neg_of_ne_zero hω (lamI l) (lamJ l)

private noncomputable def puSummand (lamI lamJ ΔΦ : ιP → ℝ) (l m : ιP) : ℝ :=
  ppuMobility (ΔΦ m) (lamI m) (lamJ m) * ΔΦ m +
    ((if ΔΦ l < ΔΦ m then lamI m else 0) + (if ΔΦ m < ΔΦ l then lamJ m else 0)) * (ΔΦ l - ΔΦ m)

private lemma puParam_eq_mul_sum_puSummand (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    puParam phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l = T * ∑ m ∈ phases, puSummand lamI lamJ ΔΦ l m := by
  rw [puParam_def, totalVelocity_def, potentialOrderParam_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hDiff : (gDiff m + pcapDiff m) - (gDiff l + pcapDiff l) = ΔΦ l - ΔΦ m := by
    rw [hΦ m hm, hΦ l hl, capillaryPotentialDiff_def, capillaryPotentialDiff_def]; ring
  have hlt₁ : (gDiff m + pcapDiff m < gDiff l + pcapDiff l) ↔ (ΔΦ l < ΔΦ m) := by
    constructor <;> intro h <;> linarith
  have hlt₂ : (gDiff l + pcapDiff l < gDiff m + pcapDiff m) ↔ (ΔΦ m < ΔΦ l) := by
    constructor <;> intro h <;> linarith
  simp only [puSummand, hDiff, hlt₁, hlt₂]; ring

private lemma puSummand_nonneg_of_nonneg {lamI lamJ ΔΦ : ιP → ℝ} {l m : ιP}
    (hIm : 0 ≤ lamI m) (hJm : 0 ≤ lamJ m) (hΦl : 0 ≤ ΔΦ l) : 0 ≤ puSummand lamI lamJ ΔΦ l m := by
  dsimp only [puSummand]; rw [ppuMobility_def, upwindSelect_def]; split_ifs <;> nlinarith

private lemma puSummand_nonpos_of_neg {lamI lamJ ΔΦ : ιP → ℝ} {l m : ιP}
    (hIm : 0 ≤ lamI m) (hJm : 0 ≤ lamJ m) (hΦl : ΔΦ l < 0) : puSummand lamI lamJ ΔΦ l m ≤ 0 := by
  dsimp only [puSummand]; rw [ppuMobility_def, upwindSelect_def]; split_ifs <;> nlinarith

/-- Nonnegative sign consistency of `puParam` under PPU total velocity when `0 ≤ ΔΦ l`. -/
theorem puParam_nonneg_of_nonneg (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) (hΦl : 0 ≤ ΔΦ l) :
    0 ≤ puParam phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l := by
  rw [puParam_eq_mul_sum_puSummand phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hΦ hl]
  exact mul_nonneg hT (Finset.sum_nonneg fun m hm ↦
    puSummand_nonneg_of_nonneg (hI m hm) (hJ m hm) hΦl)

/-- Agreement of `puMobility` and `ppuMobility` whenever `0 ≤ ΔΦ l` (`l ∈ phases`). -/
theorem puMobility_eq_ppuMobility_of_nonneg (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) (hΦl : 0 ≤ ΔΦ l) :
    puMobility phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l = ppuMobility (ΔΦ l) (lamI l) (lamJ l) := by
  rw [puMobility_def, upwindSelect_of_nonneg
    (puParam_nonneg_of_nonneg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hT hI hJ hΦ hl hΦl),
    ppuMobility_of_nonneg hΦl]

/-- Nonpositive sign consistency of `puParam` under PPU total velocity when `ΔΦ l < 0`. -/
theorem puParam_nonpos_of_neg (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) (hΦl : ΔΦ l < 0) :
    puParam phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l ≤ 0 := by
  rw [puParam_eq_mul_sum_puSummand phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hΦ hl]
  exact mul_nonpos_of_nonneg_of_nonpos hT (Finset.sum_nonpos fun m hm ↦
    puSummand_nonpos_of_neg (hI m hm) (hJ m hm) hΦl)

/-- Strict negative sign consistency of `puParam` when `ΔΦ l < 0`, `0 < T`, and `0 < lamJ l`. -/
theorem puParam_lt_zero_of_neg (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 < T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) (hΦl : ΔΦ l < 0) (hJl : 0 < lamJ l) :
    puParam phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l < 0 := by
  rw [puParam_eq_mul_sum_puSummand phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hΦ hl]
  refine mul_neg_of_pos_of_neg hT (Finset.sum_neg'
    (fun m hm ↦ puSummand_nonpos_of_neg (hI m hm) (hJ m hm) hΦl) ⟨l, hl, ?_⟩)
  simp only [puSummand, lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero,
    ppuMobility_of_neg hΦl]
  exact mul_neg_of_pos_of_neg hJl hΦl

/-- Agreement of `puMobility` and `ppuMobility` when `ΔΦ l < 0`, `0 < T`, and `0 < lamJ l`. -/
theorem puMobility_eq_ppuMobility_of_neg (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 < T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) (hΦl : ΔΦ l < 0) (hJl : 0 < lamJ l) :
    puMobility phases T (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      lamI lamJ gDiff pcapDiff l = ppuMobility (ΔΦ l) (lamI l) (lamJ l) := by
  rw [puMobility_def, upwindSelect_of_neg
    (puParam_lt_zero_of_neg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hT hI hJ hΦ hl hΦl hJl),
    ppuMobility_of_neg hΦl]

private lemma puSummand_eq_zero_consequences {lamI lamJ ΔΦ : ιP → ℝ} {m₀ k : ιP}
    (hIk : 0 ≤ lamI k) (hJk : 0 ≤ lamJ k) (hΦm₀ : ΔΦ m₀ < 0)
    (hZero : puSummand lamI lamJ ΔΦ m₀ k = 0) :
    ppuMobility (ΔΦ k) (lamI k) (lamJ k) = 0 ∧ (0 ≤ ΔΦ k → lamI k = 0) ∧
      (ΔΦ m₀ < ΔΦ k ∧ ΔΦ k < 0 → lamI k = 0 ∧ lamJ k = 0) ∧ (ΔΦ k ≤ ΔΦ m₀ → lamJ k = 0) := by
  dsimp only [puSummand] at hZero; rw [ppuMobility_def, upwindSelect_def] at hZero ⊢
  split_ifs at hZero ⊢ <;>
    exact ⟨by nlinarith, fun _ ↦ by nlinarith, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun _ ↦ by nlinarith⟩

private lemma tvPhaseVelocity_congr (phases : Finset ιP) (T ut : ℝ) {lam₁ lam₂ : ιP → ℝ}
    (gDiff pcapDiff : ιP → ℝ) {l : ιP} (hl : l ∈ phases) (hlam : ∀ m ∈ phases, lam₁ m = lam₂ m) :
    tvPhaseVelocity phases T ut lam₁ gDiff pcapDiff l =
      tvPhaseVelocity phases T ut lam₂ gDiff pcapDiff l := by
  have hTot : totalMobility phases lam₁ = totalMobility phases lam₂ := by
    rw [totalMobility_def, totalMobility_def]; exact Finset.sum_congr rfl hlam
  have hSum (f : ιP → ℝ) :
      ∑ m ∈ phases, (lam₁ l * lam₁ m / totalMobility phases lam₁) * (f m - f l) =
        ∑ m ∈ phases, (lam₂ l * lam₂ m / totalMobility phases lam₂) * (f m - f l) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hlam l hl, hlam m hm, hTot]
  rw [tvPhaseVelocity_def, tvPhaseVelocity_def, hSum gDiff, hSum pcapDiff,
    fractionalFlow_def, fractionalFlow_def, hlam l hl, hTot]

/-- **Unconditional `PPU-PU = PPU` phase-velocity equivalence**: for `0 ≤ T`, nonnegative cell
mobilities on `phases`, and phase potential differences given by `capillaryPotentialDiff`, the TV
phase velocity with PPU total velocity and PU transport mobilities coincides with
`standardPhaseVelocity` under PPU for every `l ∈ phases`. -/
theorem ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity (phases : Finset ιP) (T Δp : ℝ)
    (lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T) (hI : ∀ m ∈ phases, 0 ≤ lamI m)
    (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    tvPhaseVelocity phases T
      (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
      (puMobility phases T
        (totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ)
        lamI lamJ gDiff pcapDiff) gDiff pcapDiff l =
      standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l) := by
  set ut := totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ
  set lamPU := puMobility phases T ut lamI lamJ gDiff pcapDiff
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp [ut, tvPhaseVelocity_def]
  · classical
    by_cases hAllEq : ∀ m ∈ phases, lamPU m = ppuMobility (ΔΦ m) (lamI m) (lamJ m)
    · rw [tvPhaseVelocity_congr phases T ut gDiff pcapDiff hl hAllEq]
      by_cases hTot : totalMobility phases (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) = 0
      · have hAllZero : ∀ m ∈ phases, ppuMobility (ΔΦ m) (lamI m) (lamJ m) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
            ppuMobility_nonneg (hI m hm) (hJ m hm)).mp (by rwa [← totalMobility_def])
        rw [tvPhaseVelocity_def, fractionalFlow_def, standardPhaseVelocity_def, hAllZero l hl]; simp
      · exact ppu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lamI lamJ gDiff pcapDiff ΔΦ
          hTot hΦ hl
    · push Not at hAllEq; obtain ⟨m₀, hm₀, hne₀⟩ := hAllEq
      have hΦm₀ : ΔΦ m₀ < 0 := by
        by_contra hge; exact hne₀ (puMobility_eq_ppuMobility_of_nonneg phases T Δp lamI lamJ gDiff
          pcapDiff ΔΦ hT hI hJ hΦ hm₀ (le_of_not_gt hge))
      have hωm₀ : puParam phases T ut lamI lamJ gDiff pcapDiff m₀ = 0 := by
        rcases lt_or_eq_of_le
          (puParam_nonpos_of_neg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hT hI hJ hΦ hm₀ hΦm₀)
          with hlt | heq
        · exfalso; apply hne₀; dsimp only [lamPU]
          rw [puMobility_def, upwindSelect_of_neg hlt, ppuMobility_of_neg hΦm₀]
        · exact heq
      have hEachZero : ∀ k ∈ phases, puSummand lamI lamJ ΔΦ m₀ k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun k hk ↦
          puSummand_nonpos_of_neg (hI k hk) (hJ k hk) hΦm₀).mp
          ((mul_eq_zero.mp ((puParam_eq_mul_sum_puSummand phases T Δp lamI lamJ gDiff pcapDiff ΔΦ
            hΦ hm₀).symm.trans hωm₀)).resolve_left hTpos.ne')
      have hPPUZero : ∀ k ∈ phases, ppuMobility (ΔΦ k) (lamI k) (lamJ k) = 0 := fun k hk ↦
        (puSummand_eq_zero_consequences (hI k hk) (hJ k hk) hΦm₀ (hEachZero k hk)).1
      have hutZero : ut = 0 := by
        dsimp only [ut]
        rw [totalVelocity_def, Finset.sum_eq_zero fun k hk ↦ by rw [hPPUZero k hk, zero_mul],
          mul_zero]
      have hJm₀ : lamJ m₀ = 0 :=
        (puSummand_eq_zero_consequences (hI m₀ hm₀) (hJ m₀ hm₀) hΦm₀ (hEachZero m₀ hm₀)).2.2.2
          le_rfl
      have hIm₀_pos : 0 < lamI m₀ := lt_of_le_of_ne (hI m₀ hm₀) (Ne.symm fun hI0 ↦ hne₀ (by
        dsimp only [lamPU]
        rw [puMobility_def, upwindSelect_of_nonneg hωm₀.ge, ppuMobility_of_neg hΦm₀, hI0, hJm₀]))
      have hPUConst : ∀ k ∈ phases, lamPU k ≠ 0 → ΔΦ k = ΔΦ m₀ := fun k hk hk_ne ↦ by
        have hCons := puSummand_eq_zero_consequences (hI k hk) (hJ k hk) hΦm₀ (hEachZero k hk)
        rcases lt_trichotomy (ΔΦ k) (ΔΦ m₀) with hlt | heq | hgt
        · exfalso
          have hωk : puParam phases T ut lamI lamJ gDiff pcapDiff k < 0 := by
            rw [puParam_eq_mul_sum_puSummand phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hΦ hk]
            refine mul_neg_of_pos_of_neg hTpos (Finset.sum_neg'
              (fun n hn ↦ puSummand_nonpos_of_neg (hI n hn) (hJ n hn) (hlt.trans hΦm₀))
              ⟨m₀, hm₀, ?_⟩)
            dsimp only [puSummand]; rw [ppuMobility_of_neg hΦm₀, hJm₀]
            simp only [hlt, not_lt_of_ge hlt.le, ↓reduceIte, zero_mul, zero_add, add_zero]
            exact mul_neg_of_pos_of_neg hIm₀_pos (sub_neg.mpr hlt)
          apply hk_ne; dsimp only [lamPU]
          rw [puMobility_def, upwindSelect_of_neg hωk]; exact hCons.2.2.2 hlt.le
        · exact heq
        · exfalso
          by_cases hk0 : 0 ≤ ΔΦ k
          · apply hk_ne; dsimp only [lamPU]
            rw [puMobility_eq_ppuMobility_of_nonneg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ
              hT hI hJ hΦ hk hk0, ppuMobility_of_nonneg hk0]; exact hCons.2.1 hk0
          · have ⟨hIk0, hJk0⟩ := hCons.2.2.1 ⟨hgt, lt_of_not_ge hk0⟩
            apply hk_ne; dsimp only [lamPU]; rw [puMobility_def, hIk0, hJk0, upwindSelect_same]
      rw [tvPhaseVelocity_def, hutZero, mul_zero, zero_add, standardPhaseVelocity_def,
        hPPUZero l hl, mul_zero, zero_mul, ← mul_add, ← Finset.sum_add_distrib]
      suffices hPairZero : ∑ m ∈ phases,
          ((lamPU l * lamPU m / totalMobility phases lamPU) * (gDiff m - gDiff l) +
            (lamPU l * lamPU m / totalMobility phases lamPU) * (pcapDiff m - pcapDiff l)) = 0 by
        rw [hPairZero, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_cases hl0 : lamPU l = 0
      · simp [hl0]
      · by_cases hm0 : lamPU m = 0
        · simp [hm0]
        · have hΦeq : ΔΦ l = ΔΦ m := (hPUConst l hl hl0).trans (hPUConst m hm hm0).symm
          have hDiff0 : (gDiff m - gDiff l) + (pcapDiff m - pcapDiff l) = 0 := by
            have h1 := hΦ m hm; have h2 := hΦ l hl
            rw [capillaryPotentialDiff_def] at h1 h2; linarith
          linear_combination (lamPU l * lamPU m / totalMobility phases lamPU) * hDiff0

/-- **Unconditional `PPU-PU = PPU` phase-mass-flux equivalence in Total Mass Flux (TM) form**:
for `0 ≤ T`, nonnegative cell mass mobilities on `phases`, and phase potential differences given
by `capillaryPotentialDiff`, the TM phase mass flux with PPU total mass flux and PU transport mass
mobilities coincides with the standard Darcy PPU phase mass flux
`T * ppuMobility (ΔΦ l) (ΛI l) (ΛJ l) * ΔΦ l` for every `l ∈ phases`. -/
theorem ppu_pu_tmPhaseMassFlux_eq_standard (phases : Finset ιP) (T Δp : ℝ)
    (ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T) (hI : ∀ m ∈ phases, 0 ≤ ΛI m)
    (hJ : ∀ m ∈ phases, 0 ≤ ΛJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    tmPhaseMassFlux phases T
      (discreteTotalMassFlux phases T (fun m ↦ ppuMobility (ΔΦ m) (ΛI m) (ΛJ m)) ΔΦ)
      (puMobility phases T
        (discreteTotalMassFlux phases T (fun m ↦ ppuMobility (ΔΦ m) (ΛI m) (ΛJ m)) ΔΦ)
        ΛI ΛJ gDiff pcapDiff) gDiff pcapDiff l =
      T * ppuMobility (ΔΦ l) (ΛI l) (ΛJ l) * ΔΦ l :=
  ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp ΛI ΛJ gDiff pcapDiff ΔΦ hT hI hJ hΦ hl

private lemma tvComponentFlux_upwind_eq (phases : Finset ιP) (T : ℝ)
    (xI xJ ρI ρJ lamI lamJ ΔΦ w u : ιP → ℝ)
    (hu : ∀ l ∈ phases, u l = standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l))
    (hSign : ∀ l ∈ phases,
      standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l) ≠ 0 →
        (0 ≤ w l ↔ 0 ≤ ΔΦ l)) :
    tvComponentFlux phases (fun l ↦ upwindSelect (w l) (xI l) (xJ l))
      (fun l ↦ upwindSelect (w l) (ρI l) (ρJ l)) u =
      standardComponentFlux phases T (fun l ↦ upwindSelect (ΔΦ l) (xI l) (xJ l))
        (fun l ↦ upwindSelect (ΔΦ l) (ρI l) (ρJ l))
        (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ := by
  rw [tvComponentFlux_def, standardComponentFlux_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hu l hl]
  by_cases hu0 : standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l) = 0
  · simp [hu0]
  · by_cases hΦl : 0 ≤ ΔΦ l
    · have hw : 0 ≤ w l := (hSign l hl hu0).mpr hΦl
      rw [upwindSelect_of_nonneg hw, upwindSelect_of_nonneg hw,
        upwindSelect_of_nonneg hΦl, upwindSelect_of_nonneg hΦl]
    · have hw : w l < 0 := lt_of_not_ge fun h ↦ hΦl ((hSign l hl hu0).mp h)
      have hΦn : ΔΦ l < 0 := lt_of_not_ge hΦl
      rw [upwindSelect_of_neg hw, upwindSelect_of_neg hw,
        upwindSelect_of_neg hΦn, upwindSelect_of_neg hΦn]

/-- Unconditional `PPU-PU = PPU` component-flux equivalence when `x` and `ρ` are upwinded by the
`PPU-PU` phase velocity on the fractional-flow side and by `ΔΦ` on the standard Darcy PPU side. -/
theorem ppu_pu_tvComponentFlux_upwindVel_eq_standardComponentFlux (phases : Finset ιP) (T Δp : ℝ)
    (xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 ≤ T)
    (hI : ∀ m ∈ phases, 0 ≤ lamI m) (hJ : ∀ m ∈ phases, 0 ≤ lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    let ut := totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ
    let uPU := tvPhaseVelocity phases T ut
      (puMobility phases T ut lamI lamJ gDiff pcapDiff) gDiff pcapDiff
    tvComponentFlux phases (fun l ↦ upwindSelect (uPU l) (xI l) (xJ l))
      (fun l ↦ upwindSelect (uPU l) (ρI l) (ρJ l)) uPU =
      standardComponentFlux phases T (fun l ↦ upwindSelect (ΔΦ l) (xI l) (xJ l))
        (fun l ↦ upwindSelect (ΔΦ l) (ρI l) (ρJ l))
        (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ := by
  intro ut uPU
  have hu : ∀ l ∈ phases,
      uPU l = standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l) := fun l hl ↦
    ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lamI lamJ gDiff pcapDiff ΔΦ
      hT hI hJ hΦ hl
  refine tvComponentFlux_upwind_eq phases T xI xJ ρI ρJ lamI lamJ ΔΦ uPU uPU hu fun l hl hu0 ↦ ?_
  rw [hu l hl]; rw [standardPhaseVelocity_def] at hu0 ⊢
  have hlam : 0 ≤ ppuMobility (ΔΦ l) (lamI l) (lamJ l) := ppuMobility_nonneg (hI l hl) (hJ l hl)
  exact ⟨fun h ↦ by by_contra hlt; exact hu0 (le_antisymm
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hT hlam) (le_of_not_ge hlt)) h),
    mul_nonneg (mul_nonneg hT hlam)⟩

/-- `PPU-PU = PPU` component-flux equivalence when `x` and `ρ` are upwinded directly by `puParam`
under `0 < T` and strictly positive cell-$j$ mobilities `∀ m ∈ phases, 0 < lamJ m`. -/
theorem ppu_pu_tvComponentFlux_upwindPuParam_eq_standardComponentFlux (phases : Finset ιP)
    (T Δp : ℝ) (xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (hT : 0 < T)
    (hI : ∀ m ∈ phases, 0 ≤ lamI m) (hJ : ∀ m ∈ phases, 0 < lamJ m)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    let ut := totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ
    let ωPU := puParam phases T ut lamI lamJ gDiff pcapDiff
    tvComponentFlux phases (fun l ↦ upwindSelect (ωPU l) (xI l) (xJ l))
      (fun l ↦ upwindSelect (ωPU l) (ρI l) (ρJ l))
      (tvPhaseVelocity phases T ut (puMobility phases T ut lamI lamJ gDiff pcapDiff)
        gDiff pcapDiff) =
      standardComponentFlux phases T (fun l ↦ upwindSelect (ΔΦ l) (xI l) (xJ l))
        (fun l ↦ upwindSelect (ΔΦ l) (ρI l) (ρJ l))
        (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ := by
  intro ut ωPU; have hJn : ∀ m ∈ phases, 0 ≤ lamJ m := fun m hm ↦ (hJ m hm).le
  refine tvComponentFlux_upwind_eq phases T xI xJ ρI ρJ lamI lamJ ΔΦ ωPU _
    (fun l hl ↦ ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lamI lamJ gDiff
      pcapDiff ΔΦ hT.le hI hJn hΦ hl) fun l hl _ ↦ ⟨fun hω ↦ by
      by_contra hlt
      exact not_lt_of_ge hω (puParam_lt_zero_of_neg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hT hI
        hJn hΦ hl (lt_of_not_ge hlt) (hJ l hl)),
      puParam_nonneg_of_nonneg phases T Δp lamI lamJ gDiff pcapDiff ΔΦ hT.le hI hJn hΦ hl⟩

end PhaseUpwinding

/-! ### 4. Three-Phase Water-Oil-Gas Benchmark Witness -/

section ThreePhaseWitness

/-- Non-degenerate three-phase (`Fin 3`: water = `0`, oil = `1`, gas = `2` with densities
`1500, 1000, 500` and quadratic Brooks–Corey relative permeabilities) and two-component (`Fin 2`)
witness jointly verifying saturation and composition closures, distinct force-split HU mobilities,
HU total-velocity conservation (`ut ≠ 0`), HU TM component-sum conservation (`ft ≠ 0`), and
exact `PPU-PU = PPU` phase-velocity equivalence across all three phases. -/
theorem threePhase_hu_and_pu_witness :
    let phases : Finset (Fin 3) := Finset.univ; let comps : Finset (Fin 2) := Finset.univ
    let SI : Fin 3 → ℝ := fun l ↦ if l = 0 then (1 : ℝ) / 2 else if l = 1 then 3 / 10 else 1 / 5
    let SJ : Fin 3 → ℝ := fun l ↦ if l = 0 then (1 : ℝ) / 5 else if l = 1 then 3 / 10 else 1 / 2
    let ρ : Fin 3 → ℝ := fun l ↦ if l = 0 then 1500 else if l = 1 then 1000 else 500
    let xI : Fin 2 → Fin 3 → ℝ := fun c l ↦
      if c = 0 then (l.val + 1 : ℝ) / 4 else 1 - (l.val + 1 : ℝ) / 4
    let xJ : Fin 2 → Fin 3 → ℝ := fun c l ↦
      if c = 0 then (l.val + 1 : ℝ) / 5 else 1 - (l.val + 1 : ℝ) / 5
    let lamI : Fin 3 → ℝ := fun l ↦ phaseMobility (brooksCoreyRelPerm 1 2 (SI l)) 1
    let lamJ : Fin 3 → ℝ := fun l ↦ phaseMobility (brooksCoreyRelPerm 1 2 (SJ l)) 1
    let ΛI : Fin 3 → ℝ := fun l ↦ ρ l * lamI l; let ΛJ : Fin 3 → ℝ := fun l ↦ ρ l * lamJ l
    let T : ℝ := 1; let Δp : ℝ := 1000
    let gDiff : Fin 3 → ℝ := fun l ↦ gravityHeadDiff (ρ l) 10 (-1)
    let pcapDiff : Fin 3 → ℝ := fun l ↦ if l = 0 then -200 else if l = 1 then 0 else 300
    let ΔΦ : Fin 3 → ℝ := fun l ↦ capillaryPotentialDiff Δp (pcapDiff l) (gDiff l)
    let ut := totalVelocity phases T (fun m ↦ ppuMobility (ΔΦ m) (lamI m) (lamJ m)) ΔΦ
    let ft := discreteTotalMassFlux phases T (fun m ↦ ppuMobility (ΔΦ m) (ΛI m) (ΛJ m)) ΔΦ
    let lamV : Fin 3 → ℝ := fun m ↦ huViscousMobility ut (lamI m) (lamJ m)
    let lamG : Fin 3 → ℝ := huGravityMobility phases lamI lamJ gDiff
    let lamC : Fin 3 → ℝ := huCapillaryMobility phases lamI lamJ pcapDiff
    let ΛV : Fin 3 → ℝ := fun m ↦ upwindSelect ft (ΛI m) (ΛJ m)
    let ΛG : Fin 3 → ℝ := fun m ↦ upwindSelect (potentialOrderParam phases ΛI ΛJ gDiff m)
      (ΛI m) (ΛJ m)
    let ΛC : Fin 3 → ℝ := fun m ↦ upwindSelect (potentialOrderParam phases ΛI ΛJ pcapDiff m)
      (ΛI m) (ΛJ m)
    IsSaturationClosure phases SI ∧ IsSaturationClosure phases SJ ∧
      (∀ l ∈ phases, IsCompositionClosure comps (fun c ↦ xI c l) ∧
        IsCompositionClosure comps (fun c ↦ xJ c l)) ∧
      ut ≠ 0 ∧ ft ≠ 0 ∧ lamV 2 ≠ lamG 2 ∧
      (∑ l ∈ phases, huTvPhaseVelocity phases T ut lamV lamG lamC gDiff pcapDiff l = ut) ∧
      (∑ c ∈ comps, huTmComponentFlux phases (xI c) (xJ c) (huTmViscousTerm phases ft ΛV)
        (huTmGravityTerm phases T ΛG gDiff) (huTmCapillaryTerm phases T ΛC pcapDiff) = ft) ∧
      (∀ l ∈ phases, tvPhaseVelocity phases T ut (puMobility phases T ut lamI lamJ gDiff pcapDiff)
        gDiff pcapDiff l =
          standardPhaseVelocity T (ppuMobility (ΔΦ l) (lamI l) (lamJ l)) (ΔΦ l)) := by
  intro phases comps SI SJ ρ xI xJ lamI lamJ ΛI ΛJ T Δp gDiff pcapDiff ΔΦ ut ft
    lamV lamG lamC ΛV ΛG ΛC
  have hUniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hUniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hSat (S : Fin 3 → ℝ) (h0 : ∀ l : Fin 3, 0 ≤ S l) (hSum : S 0 + (S 1 + S 2) = 1) :
      IsSaturationClosure phases S := by
    rw [isSaturationClosure_iff]; refine ⟨fun l _ ↦ h0 l, ?_⟩
    simp only [phases, hUniv3, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset _)),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; exact hSum
  have hSI : IsSaturationClosure phases SI :=
    hSat SI (fun l ↦ by fin_cases l <;> dsimp [SI] <;> norm_num) (by dsimp [SI]; norm_num)
  have hSJ : IsSaturationClosure phases SJ :=
    hSat SJ (fun l ↦ by fin_cases l <;> dsimp [SJ] <;> norm_num) (by dsimp [SJ]; norm_num)
  have hx : ∀ l ∈ phases, IsCompositionClosure comps (fun c ↦ xI c l) ∧
      IsCompositionClosure comps (fun c ↦ xJ c l) := fun l _ ↦ by
    rw [isCompositionClosure_iff, isCompositionClosure_iff]
    exact ⟨⟨fun c _ ↦ by fin_cases l <;> fin_cases c <;> dsimp [xI] <;> norm_num,
        by fin_cases l <;> simp [comps, hUniv2, xI]⟩,
      ⟨fun c _ ↦ by fin_cases l <;> fin_cases c <;> dsimp [xJ] <;> norm_num,
        by fin_cases l <;> simp [comps, hUniv2, xJ]⟩⟩
  have hI_pos : ∀ m ∈ phases, 0 < lamI m := fun m _ ↦ by
    fin_cases m <;> dsimp [lamI, SI] <;> rw [phaseMobility_def, brooksCoreyRelPerm_def] <;> norm_num
  have hJ_pos : ∀ m ∈ phases, 0 < lamJ m := fun m _ ↦ by
    fin_cases m <;> dsimp [lamJ, SJ] <;> rw [phaseMobility_def, brooksCoreyRelPerm_def] <;> norm_num
  have hΔΦ_pos : ∀ m ∈ phases, 0 < ΔΦ m := fun m _ ↦ by
    fin_cases m <;> simp only [ΔΦ, gDiff, pcapDiff, ρ, Δp, capillaryPotentialDiff_def,
      gravityHeadDiff_def] <;> norm_num
  have hut_pos : 0 < ut := by
    dsimp only [ut]; rw [totalVelocity_def]
    refine mul_pos (by dsimp [T]; norm_num) (Finset.sum_pos (fun m hm ↦ ?_) ⟨0, Finset.mem_univ 0⟩)
    exact mul_pos (ppuMobility_pos (hI_pos m hm) (hJ_pos m hm)) (hΔΦ_pos m hm)
  have hft_pos : 0 < ft := by
    dsimp only [ft]; rw [discreteTotalMassFlux_def]
    refine mul_pos (by dsimp [T]; norm_num) (Finset.sum_pos (fun m hm ↦ ?_) ⟨0, Finset.mem_univ 0⟩)
    have hρm : 0 < ρ m := by fin_cases m <;> dsimp [ρ] <;> norm_num
    exact mul_pos (ppuMobility_pos (mul_pos hρm (hI_pos m hm)) (mul_pos hρm (hJ_pos m hm)))
      (hΔΦ_pos m hm)
  have hlamV_ne : totalMobility phases lamV ≠ 0 :=
    (totalMobility_pos (fun m hm ↦ upwindSelect_nonneg (hI_pos m hm).le (hJ_pos m hm).le)
      ⟨0, Finset.mem_univ 0, by
        change 0 < huViscousMobility ut (lamI 0) (lamJ 0)
        rw [huViscousMobility_of_nonneg hut_pos.le]; exact hI_pos 0 (Finset.mem_univ 0)⟩).ne'
  have hΛV_ne : totalMassMobility phases ΛV ≠ 0 := by
    rw [totalMassMobility_def]
    refine (Finset.sum_pos (fun m hm ↦ ?_) ⟨0, Finset.mem_univ 0⟩).ne'
    have hρm : 0 < ρ m := by fin_cases m <;> dsimp [ρ] <;> norm_num
    exact upwindSelect_pos (mul_pos hρm (hI_pos m hm)) (mul_pos hρm (hJ_pos m hm))
  have hDistinct : lamV 2 ≠ lamG 2 := by
    have hMax2 : ∀ m ∈ phases, gDiff m ≤ gDiff 2 := fun m _ ↦ by
      fin_cases m <;> simp only [gDiff, ρ, gravityHeadDiff_def] <;> norm_num
    have hG2 : lamG 2 = lamJ 2 := by
      change huGravityMobility phases lamI lamJ gDiff 2 = lamJ 2
      rw [huGravityMobility_def, huGravityParam_def]
      exact upwindSelect_potentialOrderParam_eq_right_of_max lamJ hMax2
        (fun m hm ↦ (hI_pos m hm).le) ⟨0, Finset.mem_univ 0,
          by simp only [gDiff, ρ, gravityHeadDiff_def]; norm_num, hI_pos 0 (Finset.mem_univ 0)⟩
    rw [show lamV 2 = lamI 2 from huViscousMobility_of_nonneg hut_pos.le (lamI 2) (lamJ 2), hG2]
    dsimp [lamI, lamJ, SI, SJ]
    rw [phaseMobility_def, phaseMobility_def, brooksCoreyRelPerm_def, brooksCoreyRelPerm_def]
    norm_num
  exact ⟨hSI, hSJ, hx, hut_pos.ne', hft_pos.ne', hDistinct,
    sum_huTvPhaseVelocity_eq_ut phases T ut lamV lamG lamC gDiff pcapDiff hlamV_ne,
    sum_huTmComponentFlux_eq_ft comps phases T ft xI xJ ΛV ΛG ΛC gDiff pcapDiff
      (fun l hl ↦ (hx l hl).1.sum_eq_one) (fun l hl ↦ (hx l hl).2.sum_eq_one) hΛV_ne,
    fun l hl ↦ ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity phases T Δp lamI lamJ gDiff pcapDiff
      ΔΦ (by dsimp [T]; norm_num) (fun m hm ↦ (hI_pos m hm).le) (fun m hm ↦ (hJ_pos m hm).le)
      (fun _ _ ↦ rfl) hl⟩

end ThreePhaseWitness

end Papers.arxiv_2106_03317
