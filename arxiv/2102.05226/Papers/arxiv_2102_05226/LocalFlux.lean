module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.ConcavityBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Solution-Diffusion Local Fluxes and Minimum Selectivity Criteria

Formalization under standard Lean axioms of the liquid, gaseous, and unified solution-diffusion
local flux equations, the local permeate flux-ratio reformulation, and the minimum selectivity
criteria preventing negative rejection and ensuring driving-force monotonicity in Jose Adrian
Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal, *Optimal
Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP* (`arXiv:2102.05226v1`,
Section 3, Section 3.2, and Appendix A.1).

## Main declarations

- **Unified solution-diffusion local fluxes and driving-force parameter `k`**:
  - `Papers.«arxiv-2102.05226».liquidFluxA`, `Papers.«arxiv-2102.05226».liquidFluxB`,
    `Papers.«arxiv-2102.05226».gasFluxA`, `Papers.«arxiv-2102.05226».gasFluxB`,
    `Papers.«arxiv-2102.05226».unifiedFluxA`, `Papers.«arxiv-2102.05226».unifiedFluxB`.
  - `Papers.«arxiv-2102.05226».unifiedFluxA_liquid_eq`,
    `Papers.«arxiv-2102.05226».unifiedFluxB_liquid_eq`,
    `Papers.«arxiv-2102.05226».unifiedFluxA_gas_eq`,
    `Papers.«arxiv-2102.05226».unifiedFluxB_gas_eq`.
  - `Papers.«arxiv-2102.05226».drivingParamK_mul_sq`,
    `Papers.«arxiv-2102.05226».drivingParamK_gas_eq`,
    `Papers.«arxiv-2102.05226».drivingParamK_gas_nonneg`,
    `Papers.«arxiv-2102.05226».drivingParamK_gas_pos`,
    `Papers.«arxiv-2102.05226».drivingParamK_mul_sq_lt_selectivity`.
- **Flux-ratio reformulation**:
  - `Papers.«arxiv-2102.05226».one_sub_eq_fluxB_div_iff`,
    `Papers.«arxiv-2102.05226».fluxRatio_iff_fluxGap`,
    `Papers.«arxiv-2102.05226».retentate_gt_permeate_of_driving_neg`.
- **Minimum selectivity requirement**:
  - `Papers.«arxiv-2102.05226».drivingParamK_pos_iff`,
    `Papers.«arxiv-2102.05226».drivingParamK_neg_of_lt`,
    `Papers.«arxiv-2102.05226».exists_selectivity_gt_one_drivingParamK_neg`,
    `Papers.«arxiv-2102.05226».hasDerivAt_drivingParamK`,
    `Papers.«arxiv-2102.05226».deriv_drivingParamK_pos_iff`,
    `Papers.«arxiv-2102.05226».deriv_drivingParamK_gas_pos`,
    `Papers.«arxiv-2102.05226».strictMonoOn_drivingParamK`,
    `Papers.«arxiv-2102.05226».drivingParamK_mem_Icc_of_meetsMinSelectivity`,
    `Papers.«arxiv-2102.05226».meetsMinSelectivity_iff_sSup_lt`,
    `Papers.«arxiv-2102.05226».meetsMinSelectivity_gas`,
    `Papers.«arxiv-2102.05226».meetsMinSelectivity_liquid_xylene`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 3 (`\label{flux_liq}`, `\label{flux_gas}`, `\label{u_definition}`–`\label{B_definition}`,
  `\label{eq:unified-fluxes}`, `\label{genfluxrel_2}`, `\label{k_equation}`, lines 155–244) and
  Appendix A.1 (`\label{sec:flux-reformulation}`, lines 1208–1228): `liquidFluxA`, `liquidFluxB`,
  `gasFluxA`, `gasFluxB`, `unifiedFluxA`, `unifiedFluxB`, `unifiedFluxA_liquid_eq`,
  `unifiedFluxB_liquid_eq`, `unifiedFluxA_gas_eq`, `unifiedFluxB_gas_eq`,
  `one_sub_eq_fluxB_div_iff`, `fluxRatio_iff_fluxGap`.
- Section 3.2 (`\label{sec:min-S-require}`, `\label{eq:min-S1}`, `\label{eq:min-S2}`,
  `\label{eq:min-Selec}`, lines 289–325): `drivingParamK_pos_iff`, `drivingParamK_neg_of_lt`,
  `exists_selectivity_gt_one_drivingParamK_neg`,
  `retentate_gt_permeate_of_driving_neg`, `hasDerivAt_drivingParamK`, `deriv_drivingParamK_pos_iff`,
  `deriv_drivingParamK_gas_pos`, `strictMonoOn_drivingParamK`,
  `drivingParamK_mem_Icc_of_meetsMinSelectivity`, `meetsMinSelectivity_iff_sSup_lt`,
  `meetsMinSelectivity_gas`, `meetsMinSelectivity_liquid_xylene`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Unified solution-diffusion local fluxes and driving-force parameter `k` -/

section LocalFluxAndDrivingParam

/-- Local solution-diffusion flux of component $A$ for a liquid mixture:
$n_A = \mathrm{PM}_A (x - y \exp(-V_A (P^{\mathrm{out}} - P^{\mathrm{per}}) / (R T)))$. -/
noncomputable def liquidFluxA (pmA vA R T pOut pPer x y : ℝ) : ℝ :=
  pmA * (x - y * Real.exp (-(vA * (pOut - pPer) / (R * T))))

theorem liquidFluxA_def (pmA vA R T pOut pPer x y : ℝ) :
    liquidFluxA pmA vA R T pOut pPer x y =
      pmA * (x - y * Real.exp (-(vA * (pOut - pPer) / (R * T)))) := rfl

@[simp, grind =]
lemma liquidFluxA_apply (pmA vA R T pOut pPer x y : ℝ) :
    liquidFluxA pmA vA R T pOut pPer x y =
      pmA * (x - y * Real.exp (-(vA * (pOut - pPer) / (R * T)))) := rfl

/-- Local solution-diffusion flux of component $B$ for a liquid mixture:
$n_B = \mathrm{PM}_B ((1 - x) - (1 - y) \exp(-V_B (P^{\mathrm{out}} - P^{\mathrm{per}})
/ (R T)))$. -/
noncomputable def liquidFluxB (pmB vB R T pOut pPer x y : ℝ) : ℝ :=
  pmB * ((1 - x) - (1 - y) * Real.exp (-(vB * (pOut - pPer) / (R * T))))

theorem liquidFluxB_def (pmB vB R T pOut pPer x y : ℝ) :
    liquidFluxB pmB vB R T pOut pPer x y =
      pmB * ((1 - x) - (1 - y) * Real.exp (-(vB * (pOut - pPer) / (R * T)))) := rfl

@[simp, grind =]
lemma liquidFluxB_apply (pmB vB R T pOut pPer x y : ℝ) :
    liquidFluxB pmB vB R T pOut pPer x y =
      pmB * ((1 - x) - (1 - y) * Real.exp (-(vB * (pOut - pPer) / (R * T)))) := rfl

/-- Local solution-diffusion flux of component $A$ for a gaseous mixture:
$n_A = \mathrm{PM}_A (P^{\mathrm{out}} x - P^{\mathrm{per}} y)$. -/
def gasFluxA (pmA pOut pPer x y : ℝ) : ℝ :=
  pmA * (pOut * x - pPer * y)

theorem gasFluxA_def (pmA pOut pPer x y : ℝ) :
    gasFluxA pmA pOut pPer x y = pmA * (pOut * x - pPer * y) := rfl

@[simp, grind =]
lemma gasFluxA_apply (pmA pOut pPer x y : ℝ) :
    gasFluxA pmA pOut pPer x y = pmA * (pOut * x - pPer * y) := rfl

/-- Local solution-diffusion flux of component $B$ for a gaseous mixture:
$n_B = \mathrm{PM}_B (P^{\mathrm{out}} (1 - x) - P^{\mathrm{per}} (1 - y))$. -/
def gasFluxB (pmB pOut pPer x y : ℝ) : ℝ :=
  pmB * (pOut * (1 - x) - pPer * (1 - y))

theorem gasFluxB_def (pmB pOut pPer x y : ℝ) :
    gasFluxB pmB pOut pPer x y = pmB * (pOut * (1 - x) - pPer * (1 - y)) := rfl

@[simp, grind =]
lemma gasFluxB_apply (pmB pOut pPer x y : ℝ) :
    gasFluxB pmB pOut pPer x y = pmB * (pOut * (1 - x) - pPer * (1 - y)) := rfl

/-- Unified local solution-diffusion flux of component $A$:
$n_A = \mathrm{PM}_A (P^{\mathrm{out}})^\beta (x - y e^{-C_A u})$. -/
noncomputable def unifiedFluxA (pmA pOut : ℝ) (β : ℕ) (CA u x y : ℝ) : ℝ :=
  pmA * pOut ^ β * (x - y * Real.exp (-(CA * u)))

theorem unifiedFluxA_def (pmA pOut : ℝ) (β : ℕ) (CA u x y : ℝ) :
    unifiedFluxA pmA pOut β CA u x y = pmA * pOut ^ β * (x - y * Real.exp (-(CA * u))) := rfl

@[simp, grind =]
lemma unifiedFluxA_apply (pmA pOut : ℝ) (β : ℕ) (CA u x y : ℝ) :
    unifiedFluxA pmA pOut β CA u x y = pmA * pOut ^ β * (x - y * Real.exp (-(CA * u))) := rfl

/-- Unified local solution-diffusion flux of component $B$:
$n_B = \mathrm{PM}_B (P^{\mathrm{out}})^\beta ((1 - x) - (1 - y) e^{-C_B u})$. -/
noncomputable def unifiedFluxB (pmB pOut : ℝ) (β : ℕ) (CB u x y : ℝ) : ℝ :=
  pmB * pOut ^ β * ((1 - x) - (1 - y) * Real.exp (-(CB * u)))

theorem unifiedFluxB_def (pmB pOut : ℝ) (β : ℕ) (CB u x y : ℝ) :
    unifiedFluxB pmB pOut β CB u x y =
      pmB * pOut ^ β * ((1 - x) - (1 - y) * Real.exp (-(CB * u))) := rfl

@[simp, grind =]
lemma unifiedFluxB_apply (pmB pOut : ℝ) (β : ℕ) (CB u x y : ℝ) :
    unifiedFluxB pmB pOut β CB u x y =
      pmB * pOut ^ β * ((1 - x) - (1 - y) * Real.exp (-(CB * u))) := rfl

/-- Specializing `unifiedFluxA` to a liquid mixture ($\beta = 0$, $C_A = V_A / (R T)$,
$u = P^{\mathrm{out}} - P^{\mathrm{per}}$) recovers `liquidFluxA`. -/
theorem unifiedFluxA_liquid_eq (pmA vA R T pOut pPer x y : ℝ) :
    unifiedFluxA pmA pOut 0 (vA / (R * T)) (pOut - pPer) x y =
      liquidFluxA pmA vA R T pOut pPer x y := by
  simp only [unifiedFluxA_apply, liquidFluxA_apply, pow_zero, mul_one, div_mul_eq_mul_div]

/-- Specializing `unifiedFluxB` to a liquid mixture ($\beta = 0$, $C_B = V_B / (R T)$,
$u = P^{\mathrm{out}} - P^{\mathrm{per}}$) recovers `liquidFluxB`. -/
theorem unifiedFluxB_liquid_eq (pmB vB R T pOut pPer x y : ℝ) :
    unifiedFluxB pmB pOut 0 (vB / (R * T)) (pOut - pPer) x y =
      liquidFluxB pmB vB R T pOut pPer x y := by
  simp only [unifiedFluxB_apply, liquidFluxB_apply, pow_zero, mul_one, div_mul_eq_mul_div]

/-- Specializing `unifiedFluxA` to a gaseous mixture ($\beta = 1$, $C_A = 1$,
$u = \ln (P^{\mathrm{out}} / P^{\mathrm{per}})$) recovers `gasFluxA` for
$P^{\mathrm{out}}, P^{\mathrm{per}} > 0$. -/
theorem unifiedFluxA_gas_eq (pmA : ℝ) {pOut pPer : ℝ} (hpOut : 0 < pOut) (hpPer : 0 < pPer)
    (x y : ℝ) :
    unifiedFluxA pmA pOut 1 1 (Real.log (pOut / pPer)) x y = gasFluxA pmA pOut pPer x y := by
  rw [unifiedFluxA_apply, gasFluxA_apply, pow_one, one_mul, Real.exp_neg,
    Real.exp_log (div_pos hpOut hpPer), inv_div]
  field_simp [hpOut.ne']

/-- Specializing `unifiedFluxB` to a gaseous mixture ($\beta = 1$, $C_B = 1$,
$u = \ln (P^{\mathrm{out}} / P^{\mathrm{per}})$) recovers `gasFluxB` for
$P^{\mathrm{out}}, P^{\mathrm{per}} > 0$. -/
theorem unifiedFluxB_gas_eq (pmB : ℝ) {pOut pPer : ℝ} (hpOut : 0 < pOut) (hpPer : 0 < pPer)
    (x y : ℝ) :
    unifiedFluxB pmB pOut 1 1 (Real.log (pOut / pPer)) x y = gasFluxB pmB pOut pPer x y := by
  rw [unifiedFluxB_apply, gasFluxB_apply, pow_one, one_mul, Real.exp_neg,
    Real.exp_log (div_pos hpOut hpPer), inv_div]
  field_simp [hpOut.ne']

/-- Equivalent numerator form of `drivingParamK`:
$(S - 1)^2 k = S (1 - e^{-C_A u}) - (1 - e^{-C_B u})$ whenever $S \neq 1$. -/
theorem drivingParamK_mul_sq {S : ℝ} (CA CB u : ℝ) (hS : S ≠ 1) :
    drivingParamK S CA CB u * (S - 1) ^ 2 =
      S * (1 - Real.exp (-(CA * u))) - (1 - Real.exp (-(CB * u))) := by
  rw [drivingParamK_apply, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hS))]
  ring

/-- Gaseous specialization ($C_A = C_B = 1$, $u = \ln r$): for $S \neq 1$ and $r > 0$,
$k = (1 - r^{-1}) / (S - 1)$. -/
theorem drivingParamK_gas_eq {S r : ℝ} (hS : S ≠ 1) (hr : 0 < r) :
    drivingParamK S 1 1 (Real.log r) = (1 - r⁻¹) / (S - 1) := by
  rw [drivingParamK_apply, one_mul, Real.exp_neg, Real.exp_log hr]
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS
  field_simp [hS1]

/-- For a gaseous mixture with $S > 1$ and $r \ge 1$, the driving-force parameter $k$ is
nonnegative. -/
theorem drivingParamK_gas_nonneg {S r : ℝ} (hS : 1 < S) (hr : 1 ≤ r) :
    0 ≤ drivingParamK S 1 1 (Real.log r) := by
  rw [drivingParamK_gas_eq hS.ne' (lt_of_lt_of_le zero_lt_one hr)]
  exact div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (sub_pos.mpr hS).le

/-- For a gaseous mixture with $S > 1$ and $r > 1$, the driving-force parameter $k$ is strictly
positive. -/
theorem drivingParamK_gas_pos {S r : ℝ} (hS : 1 < S) (hr : 1 < r) :
    0 < drivingParamK S 1 1 (Real.log r) := by
  rw [drivingParamK_gas_eq hS.ne' (lt_trans zero_lt_one hr)]
  exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)) (sub_pos.mpr hS)

/-- Universal upper bound $k (S - 1)^2 < S$ whenever $S > 1$, $C_B \ge 0$, and $u \ge 0$. -/
theorem drivingParamK_mul_sq_lt_selectivity {S CA CB u : ℝ} (hS : 1 < S)
    (hCB : 0 ≤ CB) (hu : 0 ≤ u) :
    drivingParamK S CA CB u * (S - 1) ^ 2 < S := by
  rw [drivingParamK_mul_sq CA CB u hS.ne']
  have hEA : 0 < Real.exp (-(CA * u)) := Real.exp_pos _
  have hEB : Real.exp (-(CB * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

end LocalFluxAndDrivingParam

/-! ### 2. Flux-ratio reformulation -/

section FluxReformulation

/-- Linear dependence of component-$A$ and component-$B$ local flux ratios: whenever total local
flux $n_A + n_B$ is nonzero, $y = n_A / (n_A + n_B)$ holds if and only if
$1 - y = n_B / (n_A + n_B)$. -/
theorem one_sub_eq_fluxB_div_iff {nA nB y : ℝ} (hsum : nA + nB ≠ 0) :
    1 - y = nB / (nA + nB) ↔ y = nA / (nA + nB) := by
  rw [eq_div_iff hsum, eq_div_iff hsum]
  constructor <;> intro h <;> linarith

/-- Equivalence between the local crossflow permeate flux-ratio equation $y = n_A / (n_A + n_B)$
and the composition-gap relation $y - x = \mathrm{fluxGap}(S, k(S, C_A, C_B, u), y)$ whenever
$\mathrm{PM}_A = S \cdot \mathrm{PM}_B$ with $\mathrm{PM}_B \neq 0$, $(P^{\mathrm{out}})^\beta
\neq 0$, $S \neq 1$, $n_A + n_B \neq 0$, and $S - (S - 1) y \neq 0$. -/
theorem fluxRatio_iff_fluxGap {pmB pOut S CA CB u x y : ℝ} {β : ℕ}
    (hpmB : pmB ≠ 0) (hp : pOut ^ β ≠ 0) (hS : S ≠ 1)
    (hsum : unifiedFluxA (S * pmB) pOut β CA u x y + unifiedFluxB pmB pOut β CB u x y ≠ 0)
    (hD : S - (S - 1) * y ≠ 0) :
    y = unifiedFluxA (S * pmB) pOut β CA u x y /
        (unifiedFluxA (S * pmB) pOut β CA u x y + unifiedFluxB pmB pOut β CB u x y) ↔
      y - x = fluxGap S (drivingParamK S CA CB u) y := by
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS
  have hfac : pmB * pOut ^ β ≠ 0 := mul_ne_zero hpmB hp
  have hrhs : fluxGap S (drivingParamK S CA CB u) y =
      ((S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u)))) * (y * (1 - y)) /
        (S - (S - 1) * y) := by
    rw [fluxGap_apply, fluxGapFactor_apply, drivingParamK_apply]
    field_simp [hS1, hD]
  rw [eq_div_iff hsum, hrhs, eq_div_iff hD, unifiedFluxA_apply, unifiedFluxB_apply]
  constructor
  · intro h
    have hscaled : pmB * pOut ^ β *
        (y * (S * (x - y * Real.exp (-(CA * u))) + ((1 - x) - (1 - y) * Real.exp (-(CB * u)))) -
          S * (x - y * Real.exp (-(CA * u)))) = 0 := by
      linear_combination h
    have hinner :
        y * (S * (x - y * Real.exp (-(CA * u))) + ((1 - x) - (1 - y) * Real.exp (-(CB * u)))) -
          S * (x - y * Real.exp (-(CA * u))) = 0 :=
      (mul_eq_zero.mp hscaled).resolve_left hfac
    linear_combination hinner
  · intro h
    linear_combination (pmB * pOut ^ β) * h

/-- Negative rejection under negative driving parameter: when $S > 1$, $k < 0$, and $y \in (0, 1)$,
the equilibrium retentate composition exceeds the permeate composition ($y < x$). -/
theorem retentate_gt_permeate_of_driving_neg {S k y : ℝ} (hS : 1 < S) (hk : k < 0)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y < retentateOfPermeate S k y := by
  rw [retentateOfPermeate_apply, fluxGap_apply]
  have hfpos : 0 < fluxGapFactor S y := fluxGapFactor_pos hS hy
  nlinarith

end FluxReformulation

/-! ### 3. Minimum selectivity requirement -/

section MinimumSelectivity

/-- Exact sign characterization for $k > 0$: for $S > 1$, $C_A > 0$, and $u > 0$,
`0 < drivingParamK S CA CB u` holds if and only if `minSelectivityPos CA CB u < S`. -/
theorem drivingParamK_pos_iff {S CA CB u : ℝ} (hS : 1 < S) (hCA : 0 < CA) (hu : 0 < u) :
    0 < drivingParamK S CA CB u ↔ minSelectivityPos CA CB u < S := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hEA : Real.exp (-(CA * u)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-(CA * u)) := sub_pos.mpr hEA
  rw [drivingParamK_apply, div_pos_iff_of_pos_right hS1, minSelectivityPos_apply,
    div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Negative rejection regime: for $S > 1$, $C_A > 0$, and $u > 0$, if
$S < (1 - e^{-C_B u}) / (1 - e^{-C_A u})$, then $k < 0$. -/
theorem drivingParamK_neg_of_lt {S CA CB u : ℝ} (hS : 1 < S) (hCA : 0 < CA) (hu : 0 < u)
    (hneg : S < minSelectivityPos CA CB u) :
    drivingParamK S CA CB u < 0 := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hEA : Real.exp (-(CA * u)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-(CA * u)) := sub_pos.mpr hEA
  rw [minSelectivityPos_apply, lt_div_iff₀ hden] at hneg
  rw [drivingParamK_apply, div_neg_iff]
  exact Or.inr ⟨by linarith, hS1⟩

/-- Existence of negative driving parameter $k < 0$ for liquid mixtures with $S > 1$: whenever
$0 < C_A < C_B$ and $u > 0$, there exists a selectivity $S > 1$ for which
`drivingParamK S CA CB u < 0` (inducing negative rejection). -/
theorem exists_selectivity_gt_one_drivingParamK_neg {CA CB u : ℝ}
    (hCA : 0 < CA) (hAB : CA < CB) (hu : 0 < u) :
    ∃ S : ℝ, 1 < S ∧ drivingParamK S CA CB u < 0 := by
  have hEA : Real.exp (-(CA * u)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-(CA * u)) := sub_pos.mpr hEA
  have hEB_lt : Real.exp (-(CB * u)) < Real.exp (-(CA * u)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hpos_gt : 1 < minSelectivityPos CA CB u := by
    rw [minSelectivityPos_apply, one_lt_div hden]
    linarith
  refine ⟨(1 + minSelectivityPos CA CB u) / 2, by linarith, ?_⟩
  exact drivingParamK_neg_of_lt (by linarith) hCA hu (by linarith)

/-- Exact derivative of $u \mapsto k(S, C_A, C_B, u)$:
$\frac{d k}{d u} = (S C_A e^{-C_A u} - C_B e^{-C_B u}) / (S - 1)^2$. -/
theorem hasDerivAt_drivingParamK (S CA CB u : ℝ) :
    HasDerivAt (drivingParamK S CA CB)
      ((S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2) u := by
  have hA : HasDerivAt (fun t ↦ Real.exp (-(CA * t))) (-CA * Real.exp (-(CA * u))) u := by
    have h1 : HasDerivAt (fun t ↦ -(CA * t)) (-CA) u := by
      have h0 : HasDerivAt (fun t : ℝ ↦ CA * t) CA u := by
        simpa using (hasDerivAt_id u).const_mul CA
      exact h0.neg
    simpa [mul_comm] using h1.exp
  have hB : HasDerivAt (fun t ↦ Real.exp (-(CB * t))) (-CB * Real.exp (-(CB * u))) u := by
    have h1 : HasDerivAt (fun t ↦ -(CB * t)) (-CB) u := by
      have h0 : HasDerivAt (fun t : ℝ ↦ CB * t) CB u := by
        simpa using (hasDerivAt_id u).const_mul CB
      exact h0.neg
    simpa [mul_comm] using h1.exp
  have hnum : HasDerivAt
      (fun t ↦ (S - 1) - (S * Real.exp (-(CA * t)) - Real.exp (-(CB * t))))
      (S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) u := by
    have h := ((hA.const_mul S).sub hB).const_sub (S - 1)
    convert h using 1
    ring
  rw [drivingParamK_def]
  exact hnum.div_const ((S - 1) ^ 2)

/-- Exact sign characterization for $d k / d u > 0$: for $S > 1$ and $C_A > 0$,
$(S C_A e^{-C_A u} - C_B e^{-C_B u}) / (S - 1)^2 > 0$ holds if and only if
$S > (C_B / C_A) e^{(C_A - C_B) u}$. -/
theorem deriv_drivingParamK_pos_iff {S CA CB u : ℝ} (hS : 1 < S) (hCA : 0 < CA) :
    0 < (S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2 ↔
      minSelectivityMono CA CB u < S := by
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hEA : 0 < Real.exp (-(CA * u)) := Real.exp_pos _
  rw [div_pos_iff_of_pos_right hS1, sub_pos, minSelectivityMono_apply]
  have hsplit : Real.exp ((CA - CB) * u) = Real.exp (-(CB * u)) / Real.exp (-(CA * u)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hsplit]
  have hprod : 0 < CA * Real.exp (-(CA * u)) := mul_pos hCA hEA
  rw [show CB / CA * (Real.exp (-(CB * u)) / Real.exp (-(CA * u))) =
      CB * Real.exp (-(CB * u)) / (CA * Real.exp (-(CA * u))) by ring]
  rw [div_lt_iff₀ hprod]
  constructor <;> intro h <;> linarith

/-- For a gaseous mixture ($C_A = C_B = 1$), $d k / d u > 0$ holds for every $S > 1$ and
every $u \in \mathbb{R}$. -/
theorem deriv_drivingParamK_gas_pos {S : ℝ} (hS : 1 < S) (u : ℝ) :
    0 < deriv (drivingParamK S 1 1) u := by
  rw [(hasDerivAt_drivingParamK S 1 1 u).deriv, deriv_drivingParamK_pos_iff hS zero_lt_one]
  simpa [minSelectivityMono_apply] using hS

/-- Under `MeetsMinSelectivity`, $u \mapsto k(S, C_A, C_B, u)$ is strictly increasing on
$[u^{\mathrm{lo}}, u^{\mathrm{up}}]$ whenever $C_A > 0$. -/
theorem strictMonoOn_drivingParamK {S CA CB uLo uUp : ℝ} (hCA : 0 < CA)
    (hmin : MeetsMinSelectivity S CA CB uLo uUp) :
    StrictMonoOn (drivingParamK S CA CB) (Set.Icc uLo uUp) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc uLo uUp) ?_ ?_
  · intro u _
    exact (hasDerivAt_drivingParamK S CA CB u).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have huIcc : u ∈ Set.Icc uLo uUp := ⟨hu.1.le, hu.2.le⟩
    rw [(hasDerivAt_drivingParamK S CA CB u).deriv, deriv_drivingParamK_pos_iff hmin.1 hCA]
    exact lt_of_le_of_lt (le_max_right _ _) (hmin.2 u huIcc)

/-- Tight interval bounds for $k$: under `MeetsMinSelectivity` with $C_A > 0$, any
$u \in [u^{\mathrm{lo}}, u^{\mathrm{up}}]$ satisfies
$k(u^{\mathrm{lo}}) \le k(u) \le k(u^{\mathrm{up}})$. -/
theorem drivingParamK_mem_Icc_of_meetsMinSelectivity {S CA CB uLo uUp u : ℝ} (hCA : 0 < CA)
    (hmin : MeetsMinSelectivity S CA CB uLo uUp) (hu : u ∈ Set.Icc uLo uUp) :
    drivingParamK S CA CB u ∈
      Set.Icc (drivingParamK S CA CB uLo) (drivingParamK S CA CB uUp) := by
  have hmono := (strictMonoOn_drivingParamK hCA hmin).monotoneOn
  have hlo : uLo ∈ Set.Icc uLo uUp := ⟨le_rfl, hu.1.trans hu.2⟩
  have hup : uUp ∈ Set.Icc uLo uUp := ⟨hu.1.trans hu.2, le_rfl⟩
  exact ⟨hmono hlo hu hu.1, hmono hu hup hu.2⟩

/-- On any nonempty positive operating interval $[u^{\mathrm{lo}}, u^{\mathrm{up}}]$
($0 < u^{\mathrm{lo}} \le u^{\mathrm{up}}$) with $C_A > 0$, `MeetsMinSelectivity` is equivalent to
$1 < S$ together with strict dominance of $S$ over the interval supremum of the two selectivity
thresholds. -/
theorem meetsMinSelectivity_iff_sSup_lt {S CA CB uLo uUp : ℝ} (hCA : 0 < CA)
    (huLo : 0 < uLo) (huLoUp : uLo ≤ uUp) :
    MeetsMinSelectivity S CA CB uLo uUp ↔
      1 < S ∧
        sSup ((fun u ↦ max (minSelectivityPos CA CB u) (minSelectivityMono CA CB u)) ''
          Set.Icc uLo uUp) < S := by
  let g : ℝ → ℝ := fun u ↦ max (minSelectivityPos CA CB u) (minSelectivityMono CA CB u)
  have hcont : ContinuousOn g (Set.Icc uLo uUp) := by
    refine ContinuousOn.sup ?_ ?_
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le huLo hu.1
      have hden : 1 - Real.exp (-(CA * u)) ≠ 0 := by
        have : Real.exp (-(CA * u)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        linarith
      have hc1 : ContinuousAt (fun t ↦ 1 - Real.exp (-(CB * t))) u :=
        continuousAt_const.sub
          (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul continuousAt_id).neg))
      have hc2 : ContinuousAt (fun t ↦ 1 - Real.exp (-(CA * t))) u :=
        continuousAt_const.sub
          (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul continuousAt_id).neg))
      exact (hc1.div hc2 hden).continuousWithinAt
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hne : (Set.Icc uLo uUp).Nonempty := Set.nonempty_Icc.mpr huLoUp
  obtain ⟨uMax, huMax_mem, huMax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hbdd : BddAbove (g '' Set.Icc uLo uUp) :=
    ⟨g uMax, by rintro _ ⟨u, hu, rfl⟩; exact huMax hu⟩
  have hsSup_eq : sSup (g '' Set.Icc uLo uUp) = g uMax := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨uMax, huMax_mem, rfl⟩)
    exact csSup_le (hne.image g) (by rintro _ ⟨u, hu, rfl⟩; exact huMax hu)
  rw [meetsMinSelectivity_iff]
  change (1 < S ∧ ∀ u ∈ Set.Icc uLo uUp, g u < S) ↔ 1 < S ∧ sSup (g '' Set.Icc uLo uUp) < S
  rw [hsSup_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h uMax huMax_mem, fun h u hu ↦ lt_of_le_of_lt (huMax hu) h⟩

/-- For a gaseous mixture ($C_A = C_B = 1$) with positive lower bound $0 < u^{\mathrm{lo}}$,
`MeetsMinSelectivity S 1 1 uLo uUp` is equivalent to $S > 1$. -/
theorem meetsMinSelectivity_gas {S uLo uUp : ℝ} (huLo : 0 < uLo) :
    MeetsMinSelectivity S 1 1 uLo uUp ↔ 1 < S := by
  rw [meetsMinSelectivity_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hS
    refine ⟨hS, fun u hu ↦ ?_⟩
    have hu_pos : 0 < u := lt_of_lt_of_le huLo hu.1
    have hden : 1 - Real.exp (-u) ≠ 0 := by
      have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    simp [minSelectivityPos_apply, minSelectivityMono_apply, div_self hden, hS]

/-- Liquid minimum-selectivity criterion when $0 < C_B \le C_A$: on any positive pressure-drop
interval $[u^{\mathrm{lo}}, u^{\mathrm{up}}]$ with $0 < u^{\mathrm{lo}}$, if
$S > 1$ and $e^{(C_A - C_B) u^{\mathrm{up}}} < S$, then `MeetsMinSelectivity S CA CB uLo uUp`
holds; in particular, the p-xylene/xylene liquid mixture ($S = 50$, $C_B < C_A$ with
$(C_A - C_B) u^{\mathrm{up}} \le 1$) satisfies `MeetsMinSelectivity`. -/
theorem meetsMinSelectivity_liquid_xylene {S CA CB uLo uUp : ℝ}
    (hS : 1 < S) (hCB : 0 < CB) (hBA : CB ≤ CA) (huLo : 0 < uLo)
    (hexp : Real.exp ((CA - CB) * uUp) < S) :
    MeetsMinSelectivity S CA CB uLo uUp := by
  have hCA : 0 < CA := lt_of_lt_of_le hCB hBA
  refine ⟨hS, fun u hu ↦ max_lt ?_ ?_⟩
  · have hu_pos : 0 < u := lt_of_lt_of_le huLo hu.1
    have hEA : Real.exp (-(CA * u)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hden : 0 < 1 - Real.exp (-(CA * u)) := sub_pos.mpr hEA
    have hle_exp : Real.exp (-(CA * u)) ≤ Real.exp (-(CB * u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos_le_one : minSelectivityPos CA CB u ≤ 1 := by
      rw [minSelectivityPos_apply, div_le_one hden]
      linarith
    exact lt_of_le_of_lt hpos_le_one hS
  · rw [minSelectivityMono_apply]
    have hdiv_le : CB / CA ≤ 1 := (div_le_one hCA).mpr hBA
    have hexp_mono : Real.exp ((CA - CB) * u) ≤ Real.exp ((CA - CB) * uUp) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hBA)
    have hprod : (CB / CA) * Real.exp ((CA - CB) * u) ≤ Real.exp ((CA - CB) * uUp) := by
      calc
        (CB / CA) * Real.exp ((CA - CB) * u)
          ≤ 1 * Real.exp ((CA - CB) * u) :=
            mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
        _ = Real.exp ((CA - CB) * u) := one_mul _
        _ ≤ Real.exp ((CA - CB) * uUp) := hexp_mono
    exact lt_of_le_of_lt hprod hexp

end MinimumSelectivity

end Papers.arxiv_2102_05226
