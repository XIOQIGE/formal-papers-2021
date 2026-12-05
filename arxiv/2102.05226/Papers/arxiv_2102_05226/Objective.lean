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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Membrane Cascade Objective Function and Overall Superstructure Mass Balance

Formalization under standard Lean axioms of the power consumption objective functions for gaseous
and liquid membrane cascades, their unified MINLP objective formulation, and the overall
superstructure mass-balance and component-recovery equations in Jose Adrian Chavez Velasco,
Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane
Cascades for Gaseous and Liquid Mixtures via MINLP* (`arXiv:2102.05226v1`, Section 4.1, Section
4.3, and Section 4.7).

Stages $1, \dots, N$ are indexed by `Fin N` with `0` corresponding to stage $1$, `1` to stage $2$,
and `N - 1` to stage $N$, so the recycle index ranges $j = 2, \dots, N$ and $j = 3, \dots, N$
correspond to `1 ≤ j.val` and `2 ≤ j.val`, respectively.

## Main declarations

- **Ideal-mixing molar volume**:
  - `Papers.«arxiv-2102.05226».idealMolarVolume`,
    `Papers.«arxiv-2102.05226».idealMolarVolume_zero`,
    `Papers.«arxiv-2102.05226».idealMolarVolume_one`,
    `Papers.«arxiv-2102.05226».idealMolarVolume_pos`,
    `Papers.«arxiv-2102.05226».idealMolarVolume_mem_Icc`,
    `Papers.«arxiv-2102.05226».idealMolarVolume_balance`.
- **Gaseous compression power**:
  - `Papers.«arxiv-2102.05226».gasPower`, `Papers.«arxiv-2102.05226».gasPower_nonneg`.
- **Liquid pumping power and turbocharger energy balance**:
  - `Papers.«arxiv-2102.05226».liquidPowerRaw`,
    `Papers.«arxiv-2102.05226».IsTurbochargerBalanced`,
    `Papers.«arxiv-2102.05226».liquidPower`,
    `Papers.«arxiv-2102.05226».liquidPowerRaw_eq_liquidPower`,
    `Papers.«arxiv-2102.05226».liquidPower_nonneg`,
    `Papers.«arxiv-2102.05226».liquidPower_nonneg_of_idealMolarVolume`.
- **Unified objective function**:
  - `Papers.«arxiv-2102.05226».unifiedPower`, `Papers.«arxiv-2102.05226».gasD0`,
    `Papers.«arxiv-2102.05226».gasD1`, `Papers.«arxiv-2102.05226».gasD`,
    `Papers.«arxiv-2102.05226».gasDN1`, `Papers.«arxiv-2102.05226».liquidD0`,
    `Papers.«arxiv-2102.05226».liquidD1`, `Papers.«arxiv-2102.05226».liquidD`,
    `Papers.«arxiv-2102.05226».liquidDN1`,
    `Papers.«arxiv-2102.05226».unifiedPower_gas_eq`,
    `Papers.«arxiv-2102.05226».unifiedPower_liquid_eq`.
- **Overall superstructure mass balance and component recovery**:
  - `Papers.«arxiv-2102.05226».IsOverallBalance`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.fPer_eq`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.fOut_eq`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.xOut_eq`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.fPer_pos`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.fOut_pos`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.xOut_nonneg`,
    `Papers.«arxiv-2102.05226».IsOverallBalance.xOut_lt_xF`,
    `Papers.«arxiv-2102.05226».existsUnique_overallBalance`,
    `Papers.«arxiv-2102.05226».case8_overallBalance`,
    `Papers.«arxiv-2102.05226».case12_overallBalance`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 4.1 (`\label{Table_parameters_table}`, lines 376–377), Section 4.3 (line 626), and
  Section 4.7 (`\label{eq:parameters-2}`–`\label{eq:parameters-3}`, lines 965–968):
  `idealMolarVolume`, `idealMolarVolume_zero`, `idealMolarVolume_one`, `idealMolarVolume_pos`,
  `idealMolarVolume_mem_Icc`, `idealMolarVolume_balance`.
- Section 4.3 (`\label{eq:gas-objective}`, line 582): `gasPower`, `gasPower_nonneg`.
- Section 4.3 (`\label{eq:liquid-objective}`, `\label{eq:turbocharger-eff_1}`,
  `\label{eq:liq-objec-final}`, lines 588–602): `liquidPowerRaw`, `IsTurbochargerBalanced`,
  `liquidPower`, `liquidPowerRaw_eq_liquidPower`, `liquidPower_nonneg`,
  `liquidPower_nonneg_of_idealMolarVolume`.
- Section 4.3 and Section 4.4 (`\label{eq:Dvar-defs}`, `\label{Obj_gases_2}`, lines 604–625 and
  640–641): `unifiedPower`, `gasD0`, `gasD1`, `gasD`, `gasDN1`, `liquidD0`, `liquidD1`, `liquidD`,
  `liquidDN1`, `unifiedPower_gas_eq`, `unifiedPower_liquid_eq`.
- Section 4.7 (`\label{eq:parameters}`, `\label{eq:parameters-1}`–`\label{eq:parameters-3}`,
  lines 960–970) and Table `\label{solverperform}` (lines 999, 1006): `IsOverallBalance`,
  `IsOverallBalance.fPer_eq`, `IsOverallBalance.fOut_eq`, `IsOverallBalance.xOut_eq`,
  `IsOverallBalance.fPer_pos`, `IsOverallBalance.fOut_pos`, `IsOverallBalance.xOut_nonneg`,
  `IsOverallBalance.xOut_lt_xF`, `existsUnique_overallBalance`, `case8_overallBalance`,
  `case12_overallBalance`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Ideal-mixing molar volume -/

section IdealMolarVolume

/-- Ideal-mixing liquid molar volume $V_A x + V_B (1 - x)$ for pure-component molar volumes
$V_A, V_B$ and mole fraction $x$ of component $A$. -/
def idealMolarVolume (vA vB x : ℝ) : ℝ :=
  vA * x + vB * (1 - x)

theorem idealMolarVolume_def (vA vB : ℝ) :
    idealMolarVolume vA vB = fun x ↦ vA * x + vB * (1 - x) := rfl

@[simp, grind =]
lemma idealMolarVolume_apply (vA vB x : ℝ) :
    idealMolarVolume vA vB x = vA * x + vB * (1 - x) := rfl

/-- At mole fraction $x = 0$ (pure component $B$), the ideal-mixing molar volume equals $V_B$. -/
theorem idealMolarVolume_zero (vA vB : ℝ) : idealMolarVolume vA vB 0 = vB := by
  simp

/-- At mole fraction $x = 1$ (pure component $A$), the ideal-mixing molar volume equals $V_A$. -/
theorem idealMolarVolume_one (vA vB : ℝ) : idealMolarVolume vA vB 1 = vA := by
  simp

/-- For positive pure-component molar volumes $V_A, V_B > 0$ and $x \in [0, 1]$, the ideal-mixing
molar volume is strictly positive. -/
theorem idealMolarVolume_pos {vA vB x : ℝ} (hvA : 0 < vA) (hvB : 0 < vB)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < idealMolarVolume vA vB x := by
  rw [idealMolarVolume_apply]
  by_cases h0 : x = 0
  · subst h0
    linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    have h1 : 0 < vA * x := mul_pos hvA hxpos
    have h2 : 0 ≤ vB * (1 - x) := mul_nonneg hvB.le (sub_nonneg.mpr hx.2)
    linarith

/-- For any mole fraction $x \in [0, 1]$, the ideal-mixing molar volume lies between
$\min(V_A, V_B)$ and $\max(V_A, V_B)$. -/
theorem idealMolarVolume_mem_Icc {vA vB x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    idealMolarVolume vA vB x ∈ Set.Icc (min vA vB) (max vA vB) := by
  rw [idealMolarVolume_apply]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  constructor
  · have ha : min vA vB * x ≤ vA * x := mul_le_mul_of_nonneg_right (min_le_left vA vB) hx.1
    have hb : min vA vB * (1 - x) ≤ vB * (1 - x) :=
      mul_le_mul_of_nonneg_right (min_le_right vA vB) h1x
    linarith
  · have ha : vA * x ≤ max vA vB * x := mul_le_mul_of_nonneg_right (le_max_left vA vB) hx.1
    have hb : vB * (1 - x) ≤ max vA vB * (1 - x) :=
      mul_le_mul_of_nonneg_right (le_max_right vA vB) h1x
    linarith

/-- Under overall mass balance $F = F^{\mathrm{per}} + F^{\mathrm{out}}$ and component-$A$ mass
balance $F X^F = F^{\mathrm{per}} Y^{\mathrm{per}} + F^{\mathrm{out}} X^{\mathrm{out}}$, the
ideal-mixing volumetric flowrate is conserved:
$F V^F = F^{\mathrm{per}} V^{\mathrm{per}} + F^{\mathrm{out}} V^{\mathrm{out}}$. -/
theorem idealMolarVolume_balance {vA vB F FPer FOut XF YPer XOut : ℝ}
    (homb : F = FPer + FOut) (hcmb : F * XF = FPer * YPer + FOut * XOut) :
    F * idealMolarVolume vA vB XF =
      FPer * idealMolarVolume vA vB YPer + FOut * idealMolarVolume vA vB XOut := by
  rw [idealMolarVolume_apply, idealMolarVolume_apply, idealMolarVolume_apply]
  calc
    F * (vA * XF + vB * (1 - XF))
        = (vA - vB) * (F * XF) + vB * F := by ring
    _ = (vA - vB) * (FPer * YPer + FOut * XOut) + vB * (FPer + FOut) := by rw [hcmb, homb]
    _ = FPer * (vA * YPer + vB * (1 - YPer)) + FOut * (vA * XOut + vB * (1 - XOut)) := by ring

end IdealMolarVolume

/-! ### 2. Gaseous compression power -/

section GasPower

/-- Isothermal compression power $W_G$ required for an $N$-stage gaseous membrane cascade with
gas constant $R$, absolute temperature $T$, compressor efficiency $\eta^{\mathrm{comp}}$,
permeate product flowrate $F^{\mathrm{per}}$, pressure ratio $r$, and recycle flows
$f^{\mathrm{recy}, 1}$ (summed over `1 ≤ j.val`) and $f^{\mathrm{recy}, 2}$ (summed over
`2 ≤ j.val`). -/
noncomputable def gasPower {N : ℕ} (R T ηComp FPer r : ℝ)
    (fRecy1 fRecy2 : Fin N → ℝ) : ℝ :=
  (R * T / ηComp) *
    ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j) +
      (∑ j : Fin N with 2 ≤ j.val, fRecy2 j) + FPer) * Real.log r

theorem gasPower_def {N : ℕ} (R T ηComp FPer r : ℝ) (fRecy1 fRecy2 : Fin N → ℝ) :
    gasPower R T ηComp FPer r fRecy1 fRecy2 =
      (R * T / ηComp) *
        ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j) +
          (∑ j : Fin N with 2 ≤ j.val, fRecy2 j) + FPer) * Real.log r := rfl

@[simp, grind =]
lemma gasPower_apply {N : ℕ} (R T ηComp FPer r : ℝ) (fRecy1 fRecy2 : Fin N → ℝ) :
    gasPower R T ηComp FPer r fRecy1 fRecy2 =
      (R * T / ηComp) *
        ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j) +
          (∑ j : Fin N with 2 ≤ j.val, fRecy2 j) + FPer) * Real.log r := rfl

/-- Under physical operating conditions ($R \ge 0$, $T \ge 0$, $\eta^{\mathrm{comp}} > 0$,
pressure ratio $r \ge 1$, nonnegative permeate product flow $F^{\mathrm{per}} \ge 0$, and
nonnegative active recycle flows), the gaseous compression power is nonnegative. -/
theorem gasPower_nonneg {N : ℕ} {R T ηComp FPer r : ℝ} {fRecy1 fRecy2 : Fin N → ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hη : 0 < ηComp) (hr : 1 ≤ r) (hFPer : 0 ≤ FPer)
    (hf1 : ∀ j : Fin N, 1 ≤ j.val → 0 ≤ fRecy1 j)
    (hf2 : ∀ j : Fin N, 2 ≤ j.val → 0 ≤ fRecy2 j) :
    0 ≤ gasPower R T ηComp FPer r fRecy1 fRecy2 := by
  rw [gasPower_apply]
  have hcoeff : 0 ≤ R * T / ηComp := div_nonneg (mul_nonneg hR hT) hη.le
  have hs1 : 0 ≤ ∑ j : Fin N with 1 ≤ j.val, fRecy1 j :=
    Finset.sum_nonneg fun j hj ↦ hf1 j (Finset.mem_filter.mp hj).2
  have hs2 : 0 ≤ ∑ j : Fin N with 2 ≤ j.val, fRecy2 j :=
    Finset.sum_nonneg fun j hj ↦ hf2 j (Finset.mem_filter.mp hj).2
  have hflow : 0 ≤ (∑ j : Fin N with 1 ≤ j.val, fRecy1 j) +
      (∑ j : Fin N with 2 ≤ j.val, fRecy2 j) + FPer := by
    linarith
  exact mul_nonneg (mul_nonneg hcoeff hflow) (Real.log_nonneg hr)

end GasPower

/-! ### 3. Liquid pumping power and turbocharger energy balance -/

section LiquidPower

/-- Raw pumping power $W_L$ for an $N$-stage liquid membrane cascade before eliminating the
intermediate turbocharger pressure $P^{\mathrm{TC}}$: feed pumping from $P^{\mathrm{per}}$ to
$P^{\mathrm{TC}}$ plus recycle pumping from $P^{\mathrm{per}}$ to $P^{\mathrm{out}}$. -/
noncomputable def liquidPowerRaw {N : ℕ} (ηPump F vF pPer pTC pOut : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) : ℝ :=
  (vF / ηPump) * F * (pTC - pPer) +
    (1 / ηPump) *
      ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * (pOut - pPer)) +
        (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * (pOut - pPer)))

theorem liquidPowerRaw_def {N : ℕ} (ηPump F vF pPer pTC pOut : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) :
    liquidPowerRaw ηPump F vF pPer pTC pOut vPer fRecy1 fRecy2 =
      (vF / ηPump) * F * (pTC - pPer) +
        (1 / ηPump) *
          ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * (pOut - pPer)) +
            (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * (pOut - pPer))) := rfl

@[simp, grind =]
lemma liquidPowerRaw_apply {N : ℕ} (ηPump F vF pPer pTC pOut : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) :
    liquidPowerRaw ηPump F vF pPer pTC pOut vPer fRecy1 fRecy2 =
      (vF / ηPump) * F * (pTC - pPer) +
        (1 / ηPump) *
          ((∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * (pOut - pPer)) +
            (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * (pOut - pPer))) := rfl

/-- Turbocharger energy balance equating the power needed to pressurize the feed from
$P^{\mathrm{TC}}$ to $P^{\mathrm{out}}$ with $\eta^{\mathrm{TC}}$ times the power recovered by
expanding the retentate product stream from $P^{\mathrm{out}}$ to $P^{\mathrm{per}}$. -/
def IsTurbochargerBalanced (ηTC F vF fOut vOut pPer pTC pOut : ℝ) : Prop :=
  vF * F * (pOut - pTC) = ηTC * (vOut * fOut * (pOut - pPer))

theorem isTurbochargerBalanced_def (ηTC F vF fOut vOut pPer pTC pOut : ℝ) :
    IsTurbochargerBalanced ηTC F vF fOut vOut pPer pTC pOut =
      (vF * F * (pOut - pTC) = ηTC * (vOut * fOut * (pOut - pPer))) := rfl

@[simp, grind =]
lemma isTurbochargerBalanced_iff (ηTC F vF fOut vOut pPer pTC pOut : ℝ) :
    IsTurbochargerBalanced ηTC F vF fOut vOut pPer pTC pOut ↔
      vF * F * (pOut - pTC) = ηTC * (vOut * fOut * (pOut - pPer)) := Iff.rfl

/-- Reduced liquid pumping power $W_L$ after eliminating $P^{\mathrm{TC}}$ via the turbocharger
energy balance, expressed in terms of the trans-membrane pressure difference
$\Delta P = P^{\mathrm{out}} - P^{\mathrm{per}}$. -/
noncomputable def liquidPower {N : ℕ} (ηPump ηTC F vF fOut vOut ΔP : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) : ℝ :=
  (1 / ηPump) *
    (F * vF * ΔP - ηTC * fOut * vOut * ΔP +
      (∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * ΔP) +
      (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * ΔP))

theorem liquidPower_def {N : ℕ} (ηPump ηTC F vF fOut vOut ΔP : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) :
    liquidPower ηPump ηTC F vF fOut vOut ΔP vPer fRecy1 fRecy2 =
      (1 / ηPump) *
        (F * vF * ΔP - ηTC * fOut * vOut * ΔP +
          (∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * ΔP) +
          (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * ΔP)) := rfl

@[simp, grind =]
lemma liquidPower_apply {N : ℕ} (ηPump ηTC F vF fOut vOut ΔP : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) :
    liquidPower ηPump ηTC F vF fOut vOut ΔP vPer fRecy1 fRecy2 =
      (1 / ηPump) *
        (F * vF * ΔP - ηTC * fOut * vOut * ΔP +
          (∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * ΔP) +
          (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * ΔP)) := rfl

/-- Eliminating the intermediate turbocharger pressure $P^{\mathrm{TC}}$ via the turbocharger
energy balance transforms `liquidPowerRaw` identically into `liquidPower` evaluated at
$\Delta P = P^{\mathrm{out}} - P^{\mathrm{per}}$. -/
theorem liquidPowerRaw_eq_liquidPower {N : ℕ}
    {ηPump ηTC F vF fOut vOut pPer pTC pOut : ℝ} {vPer fRecy1 fRecy2 : Fin N → ℝ}
    (hTC : IsTurbochargerBalanced ηTC F vF fOut vOut pPer pTC pOut) :
    liquidPowerRaw ηPump F vF pPer pTC pOut vPer fRecy1 fRecy2 =
      liquidPower ηPump ηTC F vF fOut vOut (pOut - pPer) vPer fRecy1 fRecy2 := by
  rw [liquidPowerRaw_apply, liquidPower_apply]
  have hbal : vF * F * (pTC - pPer) =
      F * vF * (pOut - pPer) - ηTC * fOut * vOut * (pOut - pPer) := by
    have h := (isTurbochargerBalanced_iff ..).mp hTC
    linarith
  have h1 : (vF / ηPump) * F * (pTC - pPer) =
      (1 / ηPump) * (vF * F * (pTC - pPer)) := by
    ring
  rw [h1, hbal]
  ring

/-- The reduced liquid pumping power is nonnegative when $\eta^{\mathrm{pump}} > 0$,
$\Delta P \ge 0$, the feed pressurization term dominates turbocharger recovery
($\eta^{\mathrm{TC}} F^{\mathrm{out}} V^{\mathrm{out}} \le F V^F$), and all active recycle
flows and permeate molar volumes are nonnegative. -/
theorem liquidPower_nonneg {N : ℕ} {ηPump ηTC F vF fOut vOut ΔP : ℝ}
    {vPer fRecy1 fRecy2 : Fin N → ℝ}
    (hη : 0 < ηPump) (hΔP : 0 ≤ ΔP)
    (hfeed : ηTC * fOut * vOut ≤ F * vF)
    (hvPer : ∀ j : Fin N, 1 ≤ j.val → 0 ≤ vPer j)
    (hf1 : ∀ j : Fin N, 1 ≤ j.val → 0 ≤ fRecy1 j)
    (hf2 : ∀ j : Fin N, 2 ≤ j.val → 0 ≤ fRecy2 j) :
    0 ≤ liquidPower ηPump ηTC F vF fOut vOut ΔP vPer fRecy1 fRecy2 := by
  rw [liquidPower_apply]
  have hinv : 0 ≤ 1 / ηPump := div_nonneg zero_le_one hη.le
  have hnet : 0 ≤ F * vF * ΔP - ηTC * fOut * vOut * ΔP := by
    have hsub : 0 ≤ (F * vF - ηTC * fOut * vOut) * ΔP :=
      mul_nonneg (sub_nonneg.mpr hfeed) hΔP
    linarith
  have hs1 : 0 ≤ ∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * ΔP := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have h1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    exact mul_nonneg (mul_nonneg (hf1 j h1) (hvPer j h1)) hΔP
  have hs2 : 0 ≤ ∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * ΔP := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have h2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    have h1 : 1 ≤ j.val := le_trans (by omega) h2
    exact mul_nonneg (mul_nonneg (hf2 j h2) (hvPer j h1)) hΔP
  exact mul_nonneg hinv (by linarith)

/-- For a liquid membrane cascade with ideal-mixing molar volumes, nonnegative pure-component
molar volumes $V_A, V_B \ge 0$, nonnegative product flowrates $F^{\mathrm{per}}, F^{\mathrm{out}}
\ge 0$, product compositions $Y^{\mathrm{per}}, X^{\mathrm{out}} \in [0, 1]$, pump efficiency
$\eta^{\mathrm{pump}} > 0$, turbocharger efficiency $\eta^{\mathrm{TC}} \le 1$, pressure drop
$\Delta P \ge 0$, and nonnegative active recycle flows and permeate molar volumes, the reduced
liquid pumping power is nonnegative. -/
theorem liquidPower_nonneg_of_idealMolarVolume {N : ℕ}
    {ηPump ηTC vA vB F FPer FOut XF YPer XOut ΔP : ℝ} {vPer fRecy1 fRecy2 : Fin N → ℝ}
    (hηPump : 0 < ηPump) (hηTC : ηTC ≤ 1) (hΔP : 0 ≤ ΔP) (hvA : 0 ≤ vA) (hvB : 0 ≤ vB)
    (hFPer : 0 ≤ FPer) (hFOut : 0 ≤ FOut)
    (hYPer : YPer ∈ Set.Icc (0 : ℝ) 1) (hXOut : XOut ∈ Set.Icc (0 : ℝ) 1)
    (homb : F = FPer + FOut) (hcmb : F * XF = FPer * YPer + FOut * XOut)
    (hvPer : ∀ j : Fin N, 1 ≤ j.val → 0 ≤ vPer j)
    (hf1 : ∀ j : Fin N, 1 ≤ j.val → 0 ≤ fRecy1 j)
    (hf2 : ∀ j : Fin N, 2 ≤ j.val → 0 ≤ fRecy2 j) :
    0 ≤ liquidPower ηPump ηTC F (idealMolarVolume vA vB XF)
      FOut (idealMolarVolume vA vB XOut) ΔP vPer fRecy1 fRecy2 := by
  refine liquidPower_nonneg hηPump hΔP ?_ hvPer hf1 hf2
  have hvPerVol : 0 ≤ idealMolarVolume vA vB YPer := by
    rw [idealMolarVolume_apply]
    exact add_nonneg (mul_nonneg hvA hYPer.1) (mul_nonneg hvB (sub_nonneg.mpr hYPer.2))
  have hvOutVol : 0 ≤ idealMolarVolume vA vB XOut := by
    rw [idealMolarVolume_apply]
    exact add_nonneg (mul_nonneg hvA hXOut.1) (mul_nonneg hvB (sub_nonneg.mpr hXOut.2))
  calc
    ηTC * FOut * idealMolarVolume vA vB XOut
        = ηTC * (FOut * idealMolarVolume vA vB XOut) := mul_assoc _ _ _
    _ ≤ FOut * idealMolarVolume vA vB XOut :=
        mul_le_of_le_one_left (mul_nonneg hFOut hvOutVol) hηTC
    _ ≤ FPer * idealMolarVolume vA vB YPer + FOut * idealMolarVolume vA vB XOut :=
        le_add_of_nonneg_left (mul_nonneg hFPer hvPerVol)
    _ = F * idealMolarVolume vA vB XF := (idealMolarVolume_balance homb hcmb).symm

end LiquidPower

/-! ### 4. Unified objective function -/

section UnifiedObjective

/-- Unified MINLP power objective
$D_0 u + D_1 F^{\mathrm{per}} u + \sum_{j=2}^N D_j f_j^{\mathrm{recy}, 1} u +
\sum_{j=3}^N D_j f_j^{\mathrm{recy}, 2} u + D_{N+1} F^{\mathrm{out}} u$
applicable to both gaseous ($u = \ln r$) and liquid ($u = \Delta P$) membrane cascades. -/
def unifiedPower {N : ℕ} (D0 D1 DN1 u FPer FOut : ℝ)
    (D fRecy1 fRecy2 : Fin N → ℝ) : ℝ :=
  D0 * u + D1 * FPer * u +
    (∑ j : Fin N with 1 ≤ j.val, D j * fRecy1 j * u) +
    (∑ j : Fin N with 2 ≤ j.val, D j * fRecy2 j * u) +
    DN1 * FOut * u

theorem unifiedPower_def {N : ℕ} (D0 D1 DN1 u FPer FOut : ℝ)
    (D fRecy1 fRecy2 : Fin N → ℝ) :
    unifiedPower D0 D1 DN1 u FPer FOut D fRecy1 fRecy2 =
      D0 * u + D1 * FPer * u +
        (∑ j : Fin N with 1 ≤ j.val, D j * fRecy1 j * u) +
        (∑ j : Fin N with 2 ≤ j.val, D j * fRecy2 j * u) +
        DN1 * FOut * u := rfl

@[simp, grind =]
lemma unifiedPower_apply {N : ℕ} (D0 D1 DN1 u FPer FOut : ℝ)
    (D fRecy1 fRecy2 : Fin N → ℝ) :
    unifiedPower D0 D1 DN1 u FPer FOut D fRecy1 fRecy2 =
      D0 * u + D1 * FPer * u +
        (∑ j : Fin N with 1 ≤ j.val, D j * fRecy1 j * u) +
        (∑ j : Fin N with 2 ≤ j.val, D j * fRecy2 j * u) +
        DN1 * FOut * u := rfl

/-- Unified objective coefficient $D_0 = 0$ for a gaseous mixture. -/
def gasD0 : ℝ := 0

theorem gasD0_def : gasD0 = 0 := rfl

@[simp, grind =]
lemma gasD0_eq : gasD0 = 0 := rfl

/-- Unified objective coefficient $D_1 = R T / \eta^{\mathrm{comp}}$ for a gaseous mixture. -/
noncomputable def gasD1 (R T ηComp : ℝ) : ℝ := R * T / ηComp

theorem gasD1_def (R T ηComp : ℝ) : gasD1 R T ηComp = R * T / ηComp := rfl

@[simp, grind =]
lemma gasD1_apply (R T ηComp : ℝ) : gasD1 R T ηComp = R * T / ηComp := rfl

/-- Unified objective stage coefficients $D_j = R T / \eta^{\mathrm{comp}}$ for a gaseous
mixture. -/
noncomputable def gasD {N : ℕ} (R T ηComp : ℝ) : Fin N → ℝ := fun _ ↦ R * T / ηComp

theorem gasD_def {N : ℕ} (R T ηComp : ℝ) :
    (gasD R T ηComp : Fin N → ℝ) = fun _ ↦ R * T / ηComp := rfl

@[simp, grind =]
lemma gasD_apply {N : ℕ} (R T ηComp : ℝ) (j : Fin N) :
    gasD R T ηComp j = R * T / ηComp := rfl

/-- Unified objective coefficient $D_{N+1} = 0$ for a gaseous mixture. -/
def gasDN1 : ℝ := 0

theorem gasDN1_def : gasDN1 = 0 := rfl

@[simp, grind =]
lemma gasDN1_eq : gasDN1 = 0 := rfl

/-- Unified objective coefficient $D_0 = V^F F / \eta^{\mathrm{pump}}$ for a liquid mixture. -/
noncomputable def liquidD0 (vF F ηPump : ℝ) : ℝ := vF * F / ηPump

theorem liquidD0_def (vF F ηPump : ℝ) : liquidD0 vF F ηPump = vF * F / ηPump := rfl

@[simp, grind =]
lemma liquidD0_apply (vF F ηPump : ℝ) : liquidD0 vF F ηPump = vF * F / ηPump := rfl

/-- Unified objective coefficient $D_1 = 0$ for a liquid mixture. -/
def liquidD1 : ℝ := 0

theorem liquidD1_def : liquidD1 = 0 := rfl

@[simp, grind =]
lemma liquidD1_eq : liquidD1 = 0 := rfl

/-- Unified objective stage coefficients $D_j = V_j^{\mathrm{per}} / \eta^{\mathrm{pump}}$ for a
liquid mixture. -/
noncomputable def liquidD {N : ℕ} (vPer : Fin N → ℝ) (ηPump : ℝ) : Fin N → ℝ :=
  fun j ↦ vPer j / ηPump

theorem liquidD_def {N : ℕ} (vPer : Fin N → ℝ) (ηPump : ℝ) :
    liquidD vPer ηPump = fun j ↦ vPer j / ηPump := rfl

@[simp, grind =]
lemma liquidD_apply {N : ℕ} (vPer : Fin N → ℝ) (ηPump : ℝ) (j : Fin N) :
    liquidD vPer ηPump j = vPer j / ηPump := rfl

/-- Unified objective coefficient $D_{N+1} = -V^{\mathrm{out}} \eta^{\mathrm{TC}} /
\eta^{\mathrm{pump}}$ for a liquid mixture. -/
noncomputable def liquidDN1 (vOut ηTC ηPump : ℝ) : ℝ := -(vOut * ηTC / ηPump)

theorem liquidDN1_def (vOut ηTC ηPump : ℝ) :
    liquidDN1 vOut ηTC ηPump = -(vOut * ηTC / ηPump) := rfl

@[simp, grind =]
lemma liquidDN1_apply (vOut ηTC ηPump : ℝ) :
    liquidDN1 vOut ηTC ηPump = -(vOut * ηTC / ηPump) := rfl

/-- Specializing `unifiedPower` to the gaseous coefficients `(gasD0, gasD1, gasD, gasDN1)` and
$u = \ln r$ recovers `gasPower` identically. -/
theorem unifiedPower_gas_eq {N : ℕ} (R T ηComp FPer FOut r : ℝ)
    (fRecy1 fRecy2 : Fin N → ℝ) :
    unifiedPower gasD0 (gasD1 R T ηComp) gasDN1 (Real.log r) FPer FOut
        (gasD R T ηComp) fRecy1 fRecy2 =
      gasPower R T ηComp FPer r fRecy1 fRecy2 := by
  rw [unifiedPower_apply, gasPower_apply, gasD0_eq, gasD1_apply, gasDN1_eq]
  have hs1 : (∑ j : Fin N with 1 ≤ j.val, gasD R T ηComp j * fRecy1 j * Real.log r) =
      (R * T / ηComp) * (∑ j : Fin N with 1 ≤ j.val, fRecy1 j) * Real.log r := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gasD_apply]
  have hs2 : (∑ j : Fin N with 2 ≤ j.val, gasD R T ηComp j * fRecy2 j * Real.log r) =
      (R * T / ηComp) * (∑ j : Fin N with 2 ≤ j.val, fRecy2 j) * Real.log r := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gasD_apply]
  rw [hs1, hs2]
  ring

/-- Specializing `unifiedPower` to the liquid coefficients `(liquidD0, liquidD1, liquidD,
liquidDN1)` and $u = \Delta P$ recovers `liquidPower` identically. -/
theorem unifiedPower_liquid_eq {N : ℕ} (ηPump ηTC F vF FPer fOut vOut ΔP : ℝ)
    (vPer fRecy1 fRecy2 : Fin N → ℝ) :
    unifiedPower (liquidD0 vF F ηPump) liquidD1 (liquidDN1 vOut ηTC ηPump) ΔP FPer fOut
        (liquidD vPer ηPump) fRecy1 fRecy2 =
      liquidPower ηPump ηTC F vF fOut vOut ΔP vPer fRecy1 fRecy2 := by
  rw [unifiedPower_apply, liquidPower_apply, liquidD0_apply, liquidD1_eq, liquidDN1_apply]
  have hs1 : (∑ j : Fin N with 1 ≤ j.val, liquidD vPer ηPump j * fRecy1 j * ΔP) =
      (1 / ηPump) * (∑ j : Fin N with 1 ≤ j.val, fRecy1 j * vPer j * ΔP) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liquidD_apply]
    ring
  have hs2 : (∑ j : Fin N with 2 ≤ j.val, liquidD vPer ηPump j * fRecy2 j * ΔP) =
      (1 / ηPump) * (∑ j : Fin N with 2 ≤ j.val, fRecy2 j * vPer j * ΔP) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liquidD_apply]
    ring
  rw [hs1, hs2]
  ring

end UnifiedObjective

/-! ### 5. Overall superstructure mass balance and component recovery -/

section OverallBalance

/-- Overall superstructure mass balance and component-$A$ recovery equations relating the feed
$(F, X^F)$, permeate product $(F^{\mathrm{per}}, Y^{\mathrm{per}})$, retentate product
$(F^{\mathrm{out}}, X^{\mathrm{out}})$, and component-$A$ recovery $\gamma_A$. -/
def IsOverallBalance (F FPer FOut XF YPer XOut γA : ℝ) : Prop :=
  γA = (FPer * YPer) / (F * XF) ∧
    F = FPer + FOut ∧
    F * XF = FPer * YPer + FOut * XOut

theorem isOverallBalance_def (F FPer FOut XF YPer XOut γA : ℝ) :
    IsOverallBalance F FPer FOut XF YPer XOut γA =
      (γA = (FPer * YPer) / (F * XF) ∧
        F = FPer + FOut ∧
        F * XF = FPer * YPer + FOut * XOut) := rfl

@[simp, grind =]
lemma isOverallBalance_iff (F FPer FOut XF YPer XOut γA : ℝ) :
    IsOverallBalance F FPer FOut XF YPer XOut γA ↔
      γA = (FPer * YPer) / (F * XF) ∧
        F = FPer + FOut ∧
        F * XF = FPer * YPer + FOut * XOut := Iff.rfl

/-- From the recovery definition, $F^{\mathrm{per}} = \gamma_A F X^F / Y^{\mathrm{per}}$
whenever $F \neq 0$, $X^F \neq 0$, and $Y^{\mathrm{per}} \neq 0$. -/
theorem IsOverallBalance.fPer_eq {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : F ≠ 0) (hXF : XF ≠ 0) (hYPer : YPer ≠ 0) :
    FPer = γA * F * XF / YPer := by
  rcases h with ⟨hγ, -, -⟩
  have hFX : F * XF ≠ 0 := mul_ne_zero hF hXF
  have hFY : FPer * YPer = γA * (F * XF) := by
    rw [hγ, div_mul_cancel₀ _ hFX]
  field_simp [hYPer]
  linarith

/-- From recovery and overall mass balance,
$F^{\mathrm{out}} = F (1 - \gamma_A X^F / Y^{\mathrm{per}})$ whenever $F \neq 0$, $X^F \neq 0$,
and $Y^{\mathrm{per}} \neq 0$. -/
theorem IsOverallBalance.fOut_eq {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : F ≠ 0) (hXF : XF ≠ 0) (hYPer : YPer ≠ 0) :
    FOut = F * (1 - γA * XF / YPer) := by
  have hfPer := h.fPer_eq hF hXF hYPer
  rcases h with ⟨-, hOMB, -⟩
  have h1 : FOut = F - FPer := by linarith
  rw [h1, hfPer]
  ring

/-- From recovery and overall and component mass balances, the retentate product mole fraction
equals $X^{\mathrm{out}} = (1 - \gamma_A) X^F Y^{\mathrm{per}} / (Y^{\mathrm{per}} - \gamma_A X^F)$
whenever $F \neq 0$, $X^F \neq 0$, $Y^{\mathrm{per}} \neq 0$, and
$Y^{\mathrm{per}} - \gamma_A X^F \neq 0$. -/
theorem IsOverallBalance.xOut_eq {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : F ≠ 0) (hXF : XF ≠ 0) (hYPer : YPer ≠ 0) (hden : YPer - γA * XF ≠ 0) :
    XOut = (1 - γA) * XF * YPer / (YPer - γA * XF) := by
  have hfOut := h.fOut_eq hF hXF hYPer
  rcases h with ⟨hγ, -, hCMB⟩
  have hFX : F * XF ≠ 0 := mul_ne_zero hF hXF
  have hFY : FPer * YPer = γA * (F * XF) := by
    rw [hγ, div_mul_cancel₀ _ hFX]
  have hFOutXOut : FOut * XOut = (1 - γA) * (F * XF) := by linarith
  rw [hfOut] at hFOutXOut
  field_simp [hF, hYPer, hden] at hFOutXOut ⊢
  linarith

/-- For positive feed flow $F > 0$, positive feed and permeate mole fractions $X^F, Y^{\mathrm{per}}
> 0$, and positive recovery $\gamma_A > 0$, the permeate product flowrate is strictly positive. -/
theorem IsOverallBalance.fPer_pos {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : 0 < F) (hXF : 0 < XF) (hYPer : 0 < YPer) (hγ : 0 < γA) :
    0 < FPer := by
  rw [h.fPer_eq hF.ne' hXF.ne' hYPer.ne']
  exact div_pos (mul_pos (mul_pos hγ hF) hXF) hYPer

/-- For positive feed flow $F > 0$, positive mole fractions $0 < X^F < Y^{\mathrm{per}}$, and
recovery $\gamma_A \le 1$, the retentate product flowrate is strictly positive. -/
theorem IsOverallBalance.fOut_pos {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : 0 < F) (hXF : 0 < XF) (hXY : XF < YPer) (hγ1 : γA ≤ 1) :
    0 < FOut := by
  have hYPer : 0 < YPer := lt_trans hXF hXY
  rw [h.fOut_eq hF.ne' hXF.ne' hYPer.ne']
  have hγX : γA * XF < YPer := lt_of_le_of_lt (mul_le_of_le_one_left hXF.le hγ1) hXY
  have hfrac : γA * XF / YPer < 1 := (div_lt_one hYPer).mpr hγX
  exact mul_pos hF (sub_pos.mpr hfrac)

/-- For $F > 0$, $0 < X^F < Y^{\mathrm{per}}$, and $\gamma_A \le 1$, the retentate product mole
fraction is nonnegative. -/
theorem IsOverallBalance.xOut_nonneg {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : 0 < F) (hXF : 0 < XF) (hXY : XF < YPer) (hγ1 : γA ≤ 1) :
    0 ≤ XOut := by
  have hYPer : 0 < YPer := lt_trans hXF hXY
  have hden : 0 < YPer - γA * XF :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left hXF.le hγ1) hXY)
  rw [h.xOut_eq hF.ne' hXF.ne' hYPer.ne' hden.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) hXF.le) hYPer.le) hden.le

/-- For $F > 0$, $0 < X^F < Y^{\mathrm{per}}$, and $0 < \gamma_A \le 1$, enriching the permeate
product ($Y^{\mathrm{per}} > X^F$) strictly depletes the retentate product below the feed
composition ($X^{\mathrm{out}} < X^F$). -/
theorem IsOverallBalance.xOut_lt_xF {F FPer FOut XF YPer XOut γA : ℝ}
    (h : IsOverallBalance F FPer FOut XF YPer XOut γA)
    (hF : 0 < F) (hXF : 0 < XF) (hXY : XF < YPer) (hγ0 : 0 < γA) (hγ1 : γA ≤ 1) :
    XOut < XF := by
  have hYPer : 0 < YPer := lt_trans hXF hXY
  have hden : 0 < YPer - γA * XF :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left hXF.le hγ1) hXY)
  rw [h.xOut_eq hF.ne' hXF.ne' hYPer.ne' hden.ne', div_lt_iff₀ hden]
  have hprod : 0 < γA * XF * (YPer - XF) :=
    mul_pos (mul_pos hγ0 hXF) (sub_pos.mpr hXY)
  linarith

/-- Whenever $F \neq 0$, $X^F \neq 0$, $Y^{\mathrm{per}} \neq 0$, and
$Y^{\mathrm{per}} - \gamma_A X^F \neq 0$, the overall mass-balance and recovery equations uniquely
determine $(F^{\mathrm{per}}, F^{\mathrm{out}}, X^{\mathrm{out}})$. -/
theorem existsUnique_overallBalance {F XF YPer γA : ℝ}
    (hF : F ≠ 0) (hXF : XF ≠ 0) (hYPer : YPer ≠ 0) (hden : YPer - γA * XF ≠ 0) :
    ∃! p : ℝ × ℝ × ℝ, IsOverallBalance F p.1 p.2.1 XF YPer p.2.2 γA := by
  refine ⟨(γA * F * XF / YPer, F * (1 - γA * XF / YPer),
      (1 - γA) * XF * YPer / (YPer - γA * XF)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · field_simp [hF, hXF, hYPer]
    · ring
    · have h1 : F * (1 - γA * XF / YPer) = F * (YPer - γA * XF) / YPer := by
        field_simp [hYPer]
      rw [h1]
      have h2 : F * (YPer - γA * XF) / YPer * ((1 - γA) * XF * YPer / (YPer - γA * XF)) =
          (1 - γA) * F * XF := by
        field_simp [hYPer, hden]
      have h3 : γA * F * XF / YPer * YPer = γA * F * XF := div_mul_cancel₀ _ hYPer
      rw [h2, h3]
      ring
  · rintro ⟨FPer, FOut, XOut⟩ h
    refine Prod.ext (h.fPer_eq hF hXF hYPer) ?_
    exact Prod.ext (h.fOut_eq hF hXF hYPer) (h.xOut_eq hF hXF hYPer hden)

/-- Rational verification of the overall superstructure mass balance for propylene/propane
separation ($F = 250$, $X^F = 0.70$, $Y^{\mathrm{per}} = 0.92$, $\gamma_A = 0.978$), yielding
$F^{\mathrm{per}} = 17115 / 92$, $F^{\mathrm{out}} = 5885 / 92$, and
$X^{\mathrm{out}} = 3542 / 58850$. -/
theorem case8_overallBalance :
    IsOverallBalance 250 (17115 / 92) (5885 / 92) (70 / 100) (92 / 100) (3542 / 58850)
      (978 / 1000) := by
  rw [isOverallBalance_iff]
  norm_num

/-- Rational verification of the overall superstructure mass balance for xylene-isomer separation
($F = 250$, $X^F = 0.90$, $Y^{\mathrm{per}} = 0.995$, $\gamma_A = 0.99$), yielding
$F^{\mathrm{per}} = 44550 / 199$, $F^{\mathrm{out}} = 5200 / 199$, and
$X^{\mathrm{out}} = 1791 / 20800$. -/
theorem case12_overallBalance :
    IsOverallBalance 250 (44550 / 199) (5200 / 199) (90 / 100) (995 / 1000) (1791 / 20800)
      (99 / 100) := by
  rw [isOverallBalance_iff]
  norm_num

end OverallBalance

end Papers.arxiv_2102_05226
