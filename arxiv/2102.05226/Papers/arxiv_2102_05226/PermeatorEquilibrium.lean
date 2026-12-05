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

public import «Papers».arxiv_2102_05226.LocalFlux
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permeate–Retentate Equilibrium Map and Implicit Sensitivity Derivatives

Formalization under standard Lean axioms of the local permeate–retentate equilibrium bijection on
$[0, 1]$ and its implicit sensitivity derivatives $dy/dx$, $dy/du$, $dy/dr$, and
$dy/d(\Delta P^{\mathrm{trans}})$ in Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty,
Mohit Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane Cascades for Gaseous and Liquid
Mixtures via MINLP* (`arXiv:2102.05226v1`, Section 3.2, Section 3.3 Property P3, and Appendix
A.3).

## Main declarations

- **Forward equilibrium map `retentateOfPermeate` and derivative identities**:
  - `Papers.«arxiv-2102.05226».retentateOfPermeate_zero`,
    `Papers.«arxiv-2102.05226».retentateOfPermeate_one`,
    `Papers.«arxiv-2102.05226».hasDerivAt_retentateOfPermeate`,
    `Papers.«arxiv-2102.05226».deriv_retentateOfPermeate_eq_p3`,
    `Papers.«arxiv-2102.05226».deriv_retentateOfPermeate_eq_du_denom`,
    `Papers.«arxiv-2102.05226».deriv_retentateOfPermeate_pos`,
    `Papers.«arxiv-2102.05226».strictMonoOn_retentateOfPermeate`.
- **Inverse equilibrium map `permeateOfRetentate` and monotonicity**:
  - `Papers.«arxiv-2102.05226».existsUnique_permeateOfRetentate`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_spec`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_eq`,
    `Papers.«arxiv-2102.05226».le_permeateOfRetentate`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_mem_Ioo`,
    `Papers.«arxiv-2102.05226».lt_permeateOfRetentate`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_strictMono_x`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_strictMono_k`,
    `Papers.«arxiv-2102.05226».permeateOfRetentate_mono_k`.
- **Implicit sensitivity derivatives ($dy/dx$, $dy/du$, gaseous $dy/dr$, liquid $dy/d\Delta P$)**:
  - `Papers.«arxiv-2102.05226».hasDerivAt_permeateOfRetentate_x`,
    `Papers.«arxiv-2102.05226».deriv_permeateOfRetentate_x_pos`,
    `Papers.«arxiv-2102.05226».hasDerivAt_permeateOfRetentate_u`,
    `Papers.«arxiv-2102.05226».deriv_permeateOfRetentate_u_pos`,
    `Papers.«arxiv-2102.05226».hasDerivAt_permeateOfRetentate_gas_r`,
    `Papers.«arxiv-2102.05226».deriv_permeateOfRetentate_gas_r_pos`,
    `Papers.«arxiv-2102.05226».hasDerivAt_permeateOfRetentate_liquid_dp`,
    `Papers.«arxiv-2102.05226».deriv_permeateOfRetentate_liquid_dp_pos`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 3.2 (`\label{sec:min-S-require}`, lines 302–318): `deriv_retentateOfPermeate_eq_du_denom`,
  `permeateOfRetentate_strictMono_k`, `permeateOfRetentate_mono_k`,
  `hasDerivAt_permeateOfRetentate_u`, `deriv_permeateOfRetentate_u_pos`,
  `hasDerivAt_permeateOfRetentate_gas_r`, `deriv_permeateOfRetentate_gas_r_pos`,
  `hasDerivAt_permeateOfRetentate_liquid_dp`, `deriv_permeateOfRetentate_liquid_dp_pos`.
- Section 3.3 (Property P3, lines 332–336) and Appendix A.3 (`\label{derivation_dydx}`,
  lines 1248–1260): `hasDerivAt_retentateOfPermeate`, `deriv_retentateOfPermeate_eq_p3`,
  `deriv_retentateOfPermeate_pos`, `strictMonoOn_retentateOfPermeate`,
  `existsUnique_permeateOfRetentate`, `permeateOfRetentate`, `permeateOfRetentate_strictMono_x`,
  `hasDerivAt_permeateOfRetentate_x`, `deriv_permeateOfRetentate_x_pos`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### Permeate–retentate equilibrium map, Property P3 (`dy/dx`), and `dy/du` -/

section EquilibriumAndSensitivity

/-- Boundary value $x(0) = 0$ of `retentateOfPermeate`. -/
theorem retentateOfPermeate_zero (S k : ℝ) : retentateOfPermeate S k 0 = 0 := by
  simp

/-- Boundary value $x(1) = 1$ of `retentateOfPermeate`. -/
theorem retentateOfPermeate_one (S k : ℝ) : retentateOfPermeate S k 1 = 1 := by
  simp

/-- Exact first derivative of $y \mapsto x(y)$:
$\frac{dx}{dy} = 1 - k (S - 1) + k S (S - 1) / (S - (S - 1) y)^2$
wherever $S - (S - 1) y \neq 0$. -/
theorem hasDerivAt_retentateOfPermeate {S y : ℝ} (k : ℝ) (hD : S - (S - 1) * y ≠ 0) :
    HasDerivAt (retentateOfPermeate S k)
      (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2) y := by
  rw [retentateOfPermeate_def]
  have hf : HasDerivAt (fun z ↦ fluxGap S k z)
      (k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2))) y :=
    (hasDerivAt_fluxGapFactor hD).const_mul k
  have hsub : HasDerivAt (fun z ↦ z - fluxGap S k z)
      (1 - k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2))) y :=
    (hasDerivAt_id y).sub hf
  have hval : 1 - k * ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2)) =
      1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2 := by
    ring
  rwa [hval] at hsub

/-- Algebraic reformulation of $dx/dy$ in terms of $x = x(y)$:
$1 - k (S - 1) + k S (S - 1) / (S - (S - 1) y)^2 =
(1 / y) (x + k (S - 1)^2 y^2 / (S - (S - 1) y)^2)$
whenever $y \neq 0$ and $S - (S - 1) y \neq 0$. -/
theorem deriv_retentateOfPermeate_eq_p3 {S k y : ℝ} (hy : y ≠ 0) (hD : S - (S - 1) * y ≠ 0) :
    1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2 =
      (1 / y) * (retentateOfPermeate S k y + k * (S - 1) ^ 2 * y ^ 2 / (S - (S - 1) * y) ^ 2) := by
  rw [retentateOfPermeate_apply, fluxGap_apply, fluxGapFactor_apply]
  field_simp [hy, hD]
  ring

/-- Algebraic identity relating $dx/dy$ to the denominator $S x / y^2 + (1 - x) / (1 - y)^2$
appearing in $dy/du$, valid whenever $y \neq 0$, $1 - y \neq 0$, and $S - (S - 1) y \neq 0$. -/
theorem deriv_retentateOfPermeate_eq_du_denom {S k y : ℝ}
    (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0) (hD : S - (S - 1) * y ≠ 0) :
    ((S - (S - 1) * y) / (y * (1 - y))) *
        (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2) =
      S * retentateOfPermeate S k y / y ^ 2 + (1 - retentateOfPermeate S k y) / (1 - y) ^ 2 := by
  rw [retentateOfPermeate_apply, fluxGap_apply, fluxGapFactor_apply]
  field_simp [hy0, hy1, hD]
  ring

/-- Strict positivity of $dx/dy$ everywhere on $[0, 1]$ whenever $S > 1$, $0 \le k$, and
$k (S - 1)^2 < S$. -/
theorem deriv_retentateOfPermeate_pos {S k y : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2 := by
  have hD : 0 < S - (S - 1) * y := by
    have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
    linarith
  have hDle : S - (S - 1) * y ≤ S := by
    have : 0 ≤ (S - 1) * y := mul_nonneg (by linarith) hy.1
    linarith
  have hDsq : (S - (S - 1) * y) ^ 2 ≤ S ^ 2 := sq_le_sq' (by linarith) hDle
  have hfrac : k * S * (S - 1) / S ^ 2 ≤ k * S * (S - 1) / (S - (S - 1) * y) ^ 2 := by
    refine div_le_div_of_nonneg_left ?_ (sq_pos_of_pos hD) hDsq
    exact mul_nonneg (mul_nonneg hk0 (by linarith)) (by linarith)
  have hSpos : 0 < S := by linarith
  have hbase : 0 < 1 - k * (S - 1) + k * S * (S - 1) / S ^ 2 := by
    have hsimp : 1 - k * (S - 1) + k * S * (S - 1) / S ^ 2 =
        (S - k * (S - 1) ^ 2) / S := by
      field_simp [hSpos.ne']
      ring
    rw [hsimp]
    exact div_pos (sub_pos.mpr hkS) hSpos
  linarith

/-- Strict monotonicity of $y \mapsto x(y)$ on $[0, 1]$ whenever $S > 1$, $0 \le k$, and
$k (S - 1)^2 < S$. -/
theorem strictMonoOn_retentateOfPermeate {S k : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) :
    StrictMonoOn (retentateOfPermeate S k) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · intro y hy
    have hD : S - (S - 1) * y ≠ 0 := by
      have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
      linarith
    exact (hasDerivAt_retentateOfPermeate k hD).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hD : S - (S - 1) * y ≠ 0 := by
      have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
      linarith
    rw [(hasDerivAt_retentateOfPermeate k hD).deriv]
    exact deriv_retentateOfPermeate_pos hS hk0 hkS hyIcc

/-- For $S > 1$, $0 \le k$, $k (S - 1)^2 < S$, and any $x \in [0, 1]$, there exists a unique
permeate mole fraction $y \in [0, 1]$ satisfying $\mathrm{retentateOfPermeate}(S, k, y) = x$. -/
theorem existsUnique_permeateOfRetentate {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ retentateOfPermeate S k y = x := by
  have hcont : ContinuousOn (retentateOfPermeate S k) (Set.Icc 0 1) := by
    intro y hy
    have hD : S - (S - 1) * y ≠ 0 := by
      have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
      linarith
    exact (hasDerivAt_retentateOfPermeate k hD).continuousAt.continuousWithinAt
  have hmem : x ∈ Set.Icc (retentateOfPermeate S k 0) (retentateOfPermeate S k 1) := by
    rwa [retentateOfPermeate_zero, retentateOfPermeate_one]
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  refine ⟨y, ⟨hy, hyx⟩, ?_⟩
  intro y' ⟨hy', hy'x⟩
  exact (strictMonoOn_retentateOfPermeate hS hk0 hkS).injOn hy' hy (hy'x.trans hyx.symm)

/-- Unique equilibrium permeate mole fraction $y(x, k) \in [0, 1]$ solving
$y - x = \mathrm{fluxGap}(S, k, y)$ when $S > 1$, $0 \le k$, $k (S - 1)^2 < S$, and
$x \in [0, 1]$ (defaulting to $0$ outside that physical domain). -/
noncomputable def permeateOfRetentate (S k x : ℝ) : ℝ :=
  by
    classical
    exact if h : 1 < S ∧ 0 ≤ k ∧ k * (S - 1) ^ 2 < S ∧ x ∈ Set.Icc (0 : ℝ) 1 then
      (existsUnique_permeateOfRetentate h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 0

/-- Specification of `permeateOfRetentate`: on the physical domain, `y = permeateOfRetentate S k x`
lies in `[0, 1]` and satisfies `retentateOfPermeate S k y = x`. -/
theorem permeateOfRetentate_spec {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    permeateOfRetentate S k x ∈ Set.Icc (0 : ℝ) 1 ∧
      retentateOfPermeate S k (permeateOfRetentate S k x) = x := by
  classical
  have h : 1 < S ∧ 0 ≤ k ∧ k * (S - 1) ^ 2 < S ∧ x ∈ Set.Icc (0 : ℝ) 1 := ⟨hS, hk0, hkS, hx⟩
  simp only [permeateOfRetentate, h]
  exact (existsUnique_permeateOfRetentate hS hk0 hkS hx).choose_spec.1

/-- Uniqueness characterization of `permeateOfRetentate`: any $y \in [0, 1]$ satisfying
`retentateOfPermeate S k y = x` equals `permeateOfRetentate S k x`. -/
theorem permeateOfRetentate_eq {S k x y : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hyx : retentateOfPermeate S k y = x) :
    permeateOfRetentate S k x = y := by
  have hspec := permeateOfRetentate_spec hS hk0 hkS hx
  exact (strictMonoOn_retentateOfPermeate hS hk0 hkS).injOn hspec.1 hy (hspec.2.trans hyx.symm)

/-- The equilibrium permeate mole fraction satisfies $x \le y(x, k)$ on $[0, 1]$. -/
theorem le_permeateOfRetentate {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ permeateOfRetentate S k x := by
  have hspec := permeateOfRetentate_spec hS hk0 hkS hx
  have hgap : 0 ≤ fluxGap S k (permeateOfRetentate S k x) := fluxGap_nonneg hS hk0 hspec.1
  have hsub : permeateOfRetentate S k x - fluxGap S k (permeateOfRetentate S k x) = x := hspec.2
  linarith

/-- For interior retentate mole fractions $x \in (0, 1)$, the equilibrium permeate mole fraction
$y(x, k)$ lies strictly in $(0, 1)$. -/
theorem permeateOfRetentate_mem_Ioo {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    permeateOfRetentate S k x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hspec := permeateOfRetentate_spec hS hk0 hkS ⟨hx.1.le, hx.2.le⟩
  refine ⟨lt_of_le_of_ne hspec.1.1 ?_, lt_of_le_of_ne hspec.1.2 ?_⟩
  · intro h0
    have := hspec.2
    rw [← h0, retentateOfPermeate_zero] at this
    linarith [hx.1]
  · intro h1
    have := hspec.2
    rw [h1, retentateOfPermeate_one] at this
    linarith [hx.2]

/-- Strict enrichment $x < y(x, k)$ for $S > 1$, $k > 0$, $k (S - 1)^2 < S$, and $x \in (0, 1)$. -/
theorem lt_permeateOfRetentate {S k x : ℝ} (hS : 1 < S) (hk : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x < permeateOfRetentate S k x := by
  have hspec := permeateOfRetentate_spec hS hk.le hkS ⟨hx.1.le, hx.2.le⟩
  have hyoo := permeateOfRetentate_mem_Ioo hS hk.le hkS hx
  have hgap : 0 < fluxGap S k (permeateOfRetentate S k x) := fluxGap_pos hS hk hyoo
  have hsub : permeateOfRetentate S k x - fluxGap S k (permeateOfRetentate S k x) = x := hspec.2
  linarith

/-- Strict monotonicity of $x \mapsto y(x, k)$ on $[0, 1]$ for $S > 1$, $0 \le k$, and
$k (S - 1)^2 < S$. -/
theorem permeateOfRetentate_strictMono_x {S k : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) :
    StrictMonoOn (permeateOfRetentate S k) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have h1 := permeateOfRetentate_spec hS hk0 hkS hx₁
  have h2 := permeateOfRetentate_spec hS hk0 hkS hx₂
  by_contra hnot
  push Not at hnot
  have hle := (strictMonoOn_retentateOfPermeate hS hk0 hkS).monotoneOn h2.1 h1.1 hnot
  linarith [h1.2, h2.2]

/-- Strict monotonicity of $y(x, k)$ in the driving-force parameter $k$ for $S > 1$,
$x \in (0, 1)$, and $0 \le k_1 < k_2$ with $k_2 (S - 1)^2 < S$. -/
theorem permeateOfRetentate_strictMono_k {S k₁ k₂ x : ℝ} (hS : 1 < S)
    (hk1 : 0 ≤ k₁) (hk12 : k₁ < k₂) (hk2S : k₂ * (S - 1) ^ 2 < S)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    permeateOfRetentate S k₁ x < permeateOfRetentate S k₂ x := by
  have hk1S : k₁ * (S - 1) ^ 2 < S := by
    have : k₁ * (S - 1) ^ 2 ≤ k₂ * (S - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hk12.le (sq_nonneg _)
    linarith
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have h1 := permeateOfRetentate_spec hS hk1 hk1S hxIcc
  have h2 := permeateOfRetentate_spec hS (hk1.trans hk12.le) hk2S hxIcc
  have hy1_oo : permeateOfRetentate S k₁ x ∈ Set.Ioo (0 : ℝ) 1 :=
    permeateOfRetentate_mem_Ioo hS hk1 hk1S hx
  have hfpos : 0 < fluxGapFactor S (permeateOfRetentate S k₁ x) := fluxGapFactor_pos hS hy1_oo
  have hstep : retentateOfPermeate S k₂ (permeateOfRetentate S k₁ x) <
      retentateOfPermeate S k₂ (permeateOfRetentate S k₂ x) := by
    have heq1 : retentateOfPermeate S k₁ (permeateOfRetentate S k₁ x) = x := h1.2
    have heq2 : retentateOfPermeate S k₂ (permeateOfRetentate S k₂ x) = x := h2.2
    rw [retentateOfPermeate_apply, fluxGap_apply] at heq1 ⊢
    rw [heq2]
    nlinarith
  by_contra hnot
  push Not at hnot
  have hle := (strictMonoOn_retentateOfPermeate hS (hk1.trans hk12.le) hk2S).monotoneOn
    h2.1 h1.1 hnot
  linarith

/-- Monotonicity of $y(x, k)$ in $k$ on $[0, 1]$ (including boundary points $x \in \{0, 1\}$). -/
theorem permeateOfRetentate_mono_k {S k₁ k₂ x : ℝ} (hS : 1 < S)
    (hk1 : 0 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2S : k₂ * (S - 1) ^ 2 < S)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    permeateOfRetentate S k₁ x ≤ permeateOfRetentate S k₂ x := by
  rcases eq_or_lt_of_le hk12 with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [permeateOfRetentate_eq hS hk1 (by nlinarith [sq_nonneg (S - 1)]) hx
        ⟨le_rfl, zero_le_one⟩ (retentateOfPermeate_zero S k₁),
        permeateOfRetentate_eq hS (hk1.trans hk12) hk2S hx
        ⟨le_rfl, zero_le_one⟩ (retentateOfPermeate_zero S k₂)]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · rw [permeateOfRetentate_eq hS hk1 (by nlinarith [sq_nonneg (S - 1)]) hx
          ⟨zero_le_one, le_rfl⟩ (retentateOfPermeate_one S k₁),
          permeateOfRetentate_eq hS (hk1.trans hk12) hk2S hx
          ⟨zero_le_one, le_rfl⟩ (retentateOfPermeate_one S k₂)]
      · exact (permeateOfRetentate_strictMono_k hS hk1 hlt hk2S ⟨hx0, hx1⟩).le

private lemma continuousAt_of_strictMono_left_inv {f g : ℝ → ℝ} {c d a : ℝ}
    (hf : StrictMonoOn f (Set.Ioo c d))
    (hga : g a ∈ Set.Ioo c d)
    (hfg_a : f (g a) = a)
    (hg_mem : ∀ᶠ z in nhds a, g z ∈ Set.Ioo c d ∧ f (g z) = z) :
    ContinuousAt g a := by
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · let u' := max u ((c + g a) / 2)
    have hu'_mem : u' ∈ Set.Ioo c (g a) :=
      ⟨lt_max_of_lt_right (by linarith [hga.1]), max_lt hu (by linarith [hga.1])⟩
    have hfu' : f u' < a := by
      rw [← hfg_a]
      exact hf ⟨hu'_mem.1, hu'_mem.2.trans hga.2⟩ hga hu'_mem.2
    filter_upwards [hg_mem, eventually_gt_nhds hfu'] with z hz hgt
    have hu'_lt : u' < g z := by
      by_contra hle
      push Not at hle
      have := hf.monotoneOn hz.1 ⟨hu'_mem.1, hu'_mem.2.trans hga.2⟩ hle
      linarith [hz.2]
    exact lt_of_le_of_lt (le_max_left _ _) hu'_lt
  · let v' := min v ((g a + d) / 2)
    have hv'_mem : v' ∈ Set.Ioo (g a) d :=
      ⟨lt_min hv (by linarith [hga.2]), min_lt_of_right_lt (by linarith [hga.2])⟩
    have hfv' : a < f v' := by
      rw [← hfg_a]
      exact hf hga ⟨hga.1.trans hv'_mem.1, hv'_mem.2⟩ hv'_mem.1
    filter_upwards [hg_mem, eventually_lt_nhds hfv'] with z hz hlt
    have hgz_lt : g z < v' := by
      by_contra hge
      push Not at hge
      have := hf.monotoneOn ⟨hga.1.trans hv'_mem.1, hv'_mem.2⟩ hz.1 hge
      linarith [hz.2]
    exact lt_of_lt_of_le hgz_lt (min_le_left _ _)

/-- Exact derivative $dy/dx$ of the equilibrium map
$x \mapsto \mathrm{permeateOfRetentate}(S, k, x)$ at any interior composition $x \in (0, 1)$ when
$S > 1$, $0 \le k$, and $k (S - 1)^2 < S$:
$$\frac{dy}{dx} = y \left(x + \frac{k (S - 1)^2 y^2}{(S - (S - 1) y)^2}\right)^{-1} > 0,$$
where $y = \mathrm{permeateOfRetentate}(S, k, x)$. -/
theorem hasDerivAt_permeateOfRetentate_x {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y := permeateOfRetentate S k x
    HasDerivAt (permeateOfRetentate S k)
      (y * (x + k * (S - 1) ^ 2 * y ^ 2 / (S - (S - 1) * y) ^ 2)⁻¹) x := by
  dsimp only
  set y := permeateOfRetentate S k x
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk0 hkS hx
  have hspec := permeateOfRetentate_spec hS hk0 hkS ⟨hx.1.le, hx.2.le⟩
  have hD : 0 < S - (S - 1) * y := by
    have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hyoo.2])
    linarith
  have hf_pos := deriv_retentateOfPermeate_pos hS hk0 hkS ⟨hyoo.1.le, hyoo.2.le⟩
  have hf_deriv := hasDerivAt_retentateOfPermeate k hD.ne'
  have hfg : ∀ᶠ z in nhds x,
      permeateOfRetentate S k z ∈ Set.Ioo (0 : ℝ) 1 ∧
        retentateOfPermeate S k (permeateOfRetentate S k z) = z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact ⟨permeateOfRetentate_mem_Ioo hS hk0 hkS hz,
      (permeateOfRetentate_spec hS hk0 hkS ⟨hz.1.le, hz.2.le⟩).2⟩
  have hg_cont : ContinuousAt (permeateOfRetentate S k) x :=
    continuousAt_of_strictMono_left_inv
      ((strictMonoOn_retentateOfPermeate hS hk0 hkS).mono Set.Ioo_subset_Icc_self)
      hyoo hspec.2 hfg
  have hinv := HasDerivAt.of_local_left_inverse hg_cont hf_deriv hf_pos.ne'
    (hfg.mono fun _ hz ↦ hz.2)
  have hid := deriv_retentateOfPermeate_eq_p3 (k := k) hyoo.1.ne' hD.ne'
  rw [hspec.2] at hid
  have hval : (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2)⁻¹ =
      y * (x + k * (S - 1) ^ 2 * y ^ 2 / (S - (S - 1) * y) ^ 2)⁻¹ := by
    rw [hid, one_div, mul_inv_rev, inv_inv, mul_comm]
  rwa [hval] at hinv

/-- Strict positivity of $dy/dx$ at every interior retentate composition $x \in (0, 1)$ when
$S > 1$, $0 \le k$, and $k (S - 1)^2 < S$. -/
theorem deriv_permeateOfRetentate_x_pos {S k x : ℝ} (hS : 1 < S) (hk0 : 0 ≤ k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (permeateOfRetentate S k) x := by
  rw [(hasDerivAt_permeateOfRetentate_x hS hk0 hkS hx).deriv]
  set y := permeateOfRetentate S k x
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk0 hkS hx
  have hD : 0 < S - (S - 1) * y := by
    have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hyoo.2])
    linarith
  have hterm : 0 ≤ k * (S - 1) ^ 2 * y ^ 2 / (S - (S - 1) * y) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hk0 (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  exact mul_pos hyoo.1 (inv_pos.mpr (by linarith [hx.1]))

private lemma hasDerivAt_permeateOfRetentate_k {S k x : ℝ} (hS : 1 < S) (hk0 : 0 < k)
    (hkS : k * (S - 1) ^ 2 < S) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y := permeateOfRetentate S k x
    HasDerivAt (fun κ ↦ permeateOfRetentate S κ x)
      ((S - 1) ^ 2 / (S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2)) k := by
  dsimp only
  set y := permeateOfRetentate S k x
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk0.le hkS hx
  have hspec := permeateOfRetentate_spec hS hk0.le hkS ⟨hx.1.le, hx.2.le⟩
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  let κOfY : ℝ → ℝ := fun z ↦ (S - 1 - S * x / z + (1 - x) / (1 - z)) / (S - 1) ^ 2
  have hκ_eq : ∀ {z κ : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 →
      (retentateOfPermeate S κ z = x ↔ κOfY z = κ) := by
    intro z κ hz
    have hD : 0 < S - (S - 1) * z := by
      have : 0 ≤ (S - 1) * (1 - z) := mul_nonneg (by linarith) (by linarith [hz.2])
      linarith
    have hfg_ne : fluxGapFactor S z ≠ 0 := (fluxGapFactor_pos hS hz).ne'
    have hform : κOfY z = (z - x) / fluxGapFactor S z := by
      rw [fluxGapFactor_apply]
      have hz1 : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
      dsimp only [κOfY]
      field_simp [hS1, hz.1.ne', hz1, hD.ne']
      ring
    rw [hform, retentateOfPermeate_apply, fluxGap_apply, div_eq_iff hfg_ne]
    constructor <;> intro h <;> linarith
  have hκ_mono : StrictMonoOn κOfY (Set.Ioo (0 : ℝ) 1) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_ne_zero hS1)
    have h1 : S * x / y₂ < S * x / y₁ :=
      div_lt_div_of_pos_left (mul_pos (by linarith) hx.1) hy₁.1 hlt
    have h2 : (1 - x) / (1 - y₁) < (1 - x) / (1 - y₂) :=
      div_lt_div_of_pos_left (sub_pos.mpr hx.2) (sub_pos.mpr hy₂.2) (by linarith)
    linarith
  have hopen_k : {κ : ℝ | 0 < κ ∧ κ * (S - 1) ^ 2 < S} ∈ nhds k := by
    refine IsOpen.mem_nhds ?_ ⟨hk0, hkS⟩
    exact isOpen_lt continuous_const continuous_id |>.inter
      (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
  have hfg : ∀ᶠ κ in nhds k,
      permeateOfRetentate S κ x ∈ Set.Ioo (0 : ℝ) 1 ∧
        κOfY (permeateOfRetentate S κ x) = κ := by
    filter_upwards [hopen_k] with κ hκ
    have hmem : permeateOfRetentate S κ x ∈ Set.Ioo (0 : ℝ) 1 :=
      permeateOfRetentate_mem_Ioo hS hκ.1.le hκ.2 hx
    exact ⟨hmem, (hκ_eq hmem).mp (permeateOfRetentate_spec hS hκ.1.le hκ.2 ⟨hx.1.le, hx.2.le⟩).2⟩
  have hg_cont : ContinuousAt (fun κ ↦ permeateOfRetentate S κ x) k :=
    continuousAt_of_strictMono_left_inv hκ_mono hyoo ((hκ_eq hyoo).mp hspec.2) hfg
  have hκ_deriv : HasDerivAt κOfY
      ((S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2) / (S - 1) ^ 2) y := by
    have h1 : HasDerivAt (fun z ↦ S * x / z) (-(S * x) / y ^ 2) y := by
      have h := (hasDerivAt_inv hyoo.1.ne').const_mul (S * x)
      convert h using 1
      · ext z; exact div_eq_mul_inv (S * x) z
      · ring
    have h2 : HasDerivAt (fun z ↦ (1 - x) / (1 - z)) ((1 - x) / (1 - y) ^ 2) y := by
      have h := (((hasDerivAt_id y).const_sub 1).inv (sub_pos.mpr hyoo.2).ne').const_mul (1 - x)
      convert h using 1
      · ext z; exact div_eq_mul_inv (1 - x) (1 - z)
      · dsimp only [id_eq]; ring
    have hnum := ((hasDerivAt_const y (S - 1)).sub h1).add h2
    have hval : 0 - -(S * x) / y ^ 2 + (1 - x) / (1 - y) ^ 2 =
        S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2 := by ring
    rw [hval] at hnum
    exact hnum.div_const ((S - 1) ^ 2)
  have hdenom_pos : 0 < S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2 :=
    add_pos (div_pos (mul_pos (by linarith) hx.1) (sq_pos_of_pos hyoo.1))
      (div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos (sub_pos.mpr hyoo.2)))
  have hκ'_pos : 0 < (S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2) / (S - 1) ^ 2 :=
    div_pos hdenom_pos (sq_pos_of_ne_zero hS1)
  have hinv := HasDerivAt.of_local_left_inverse hg_cont hκ_deriv hκ'_pos.ne'
    (hfg.mono fun _ hκ ↦ hκ.2)
  rwa [inv_div] at hinv

/-- Exact derivative $dy/du$ of the equilibrium permeate composition
$u \mapsto \mathrm{permeateOfRetentate}(S, k(S, C_A, C_B, u), x)$ at any interior composition
$x \in (0, 1)$ when $S > 1$, $0 < k(u)$, and $k(u) (S - 1)^2 < S$:
$$\frac{dy}{du} = \frac{dk}{du} (S - 1)^2
  \left(\frac{S x}{y^2} + \frac{1 - x}{(1 - y)^2}\right)^{-1}.$$ -/
theorem hasDerivAt_permeateOfRetentate_u {S CA CB u x : ℝ} (hS : 1 < S)
    (hk0 : 0 < drivingParamK S CA CB u)
    (hkS : drivingParamK S CA CB u * (S - 1) ^ 2 < S)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y := permeateOfRetentate S (drivingParamK S CA CB u) x
    HasDerivAt (fun t ↦ permeateOfRetentate S (drivingParamK S CA CB t) x)
      (((S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2) *
        (S - 1) ^ 2 * (S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2)⁻¹) u := by
  dsimp only
  have hy_k := hasDerivAt_permeateOfRetentate_k hS hk0 hkS hx
  have hk_u := hasDerivAt_drivingParamK S CA CB u
  have hcomp := hy_k.comp u hk_u
  have hval :
      (S - 1) ^ 2 /
          (S * x / permeateOfRetentate S (drivingParamK S CA CB u) x ^ 2 +
            (1 - x) / (1 - permeateOfRetentate S (drivingParamK S CA CB u) x) ^ 2) *
        ((S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2) =
      (S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2 * (S - 1) ^ 2 *
        (S * x / permeateOfRetentate S (drivingParamK S CA CB u) x ^ 2 +
          (1 - x) / (1 - permeateOfRetentate S (drivingParamK S CA CB u) x) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hval] at hcomp
  exact hcomp

/-- Under `MeetsMinSelectivity` with $C_A > 0$, $C_B \ge 0$, and $0 < u \in [u^{\mathrm{lo}},
u^{\mathrm{up}}]$, the equilibrium sensitivity $dy/du$ is strictly positive at every interior
composition $x \in (0, 1)$. -/
theorem deriv_permeateOfRetentate_u_pos {S CA CB uLo uUp u x : ℝ} (hCA : 0 < CA) (hCB : 0 ≤ CB)
    (hu_pos : 0 < u) (hu : u ∈ Set.Icc uLo uUp) (hmin : MeetsMinSelectivity S CA CB uLo uUp)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (fun t ↦ permeateOfRetentate S (drivingParamK S CA CB t) x) u := by
  have hk0 : 0 < drivingParamK S CA CB u :=
    (drivingParamK_pos_iff hmin.1 hCA hu_pos).mpr (lt_of_le_of_lt (le_max_left _ _) (hmin.2 u hu))
  have hkS : drivingParamK S CA CB u * (S - 1) ^ 2 < S :=
    drivingParamK_mul_sq_lt_selectivity hmin.1 hCB hu_pos.le
  rw [(hasDerivAt_permeateOfRetentate_u hmin.1 hk0 hkS hx).deriv]
  set y := permeateOfRetentate S (drivingParamK S CA CB u) x
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hmin.1 hk0.le hkS hx
  have hdk : 0 < (S * CA * Real.exp (-(CA * u)) - CB * Real.exp (-(CB * u))) / (S - 1) ^ 2 :=
    (deriv_drivingParamK_pos_iff hmin.1 hCA).mpr (lt_of_le_of_lt (le_max_right _ _) (hmin.2 u hu))
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmin.1.ne')
  have hden : 0 < S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2 :=
    add_pos (div_pos (mul_pos (by linarith [hmin.1]) hx.1) (sq_pos_of_pos hyoo.1))
      (div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos (sub_pos.mpr hyoo.2)))
  exact mul_pos (mul_pos hdk hS1) (inv_pos.mpr hden)

/-- Gaseous pressure-ratio chain rule $dy/dr = (dy/du) \cdot (1 / r)$ for
$r \mapsto \mathrm{permeateOfRetentate}(S, k(S, 1, 1, \ln r), x)$ when $S > 1$, $r > 1$, and
$x \in (0, 1)$. -/
theorem hasDerivAt_permeateOfRetentate_gas_r {S r x : ℝ} (hS : 1 < S) (hr : 1 < r)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let u := Real.log r
    let y := permeateOfRetentate S (drivingParamK S 1 1 u) x
    HasDerivAt (fun ρ ↦ permeateOfRetentate S (drivingParamK S 1 1 (Real.log ρ)) x)
      ((((S * 1 * Real.exp (-(1 * u)) - 1 * Real.exp (-(1 * u))) / (S - 1) ^ 2) *
        (S - 1) ^ 2 * (S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2)⁻¹) * r⁻¹) r := by
  dsimp only
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hk0 : 0 < drivingParamK S 1 1 (Real.log r) := drivingParamK_gas_pos hS hr
  have hkS : drivingParamK S 1 1 (Real.log r) * (S - 1) ^ 2 < S :=
    drivingParamK_mul_sq_lt_selectivity hS zero_le_one (Real.log_pos hr).le
  exact (hasDerivAt_permeateOfRetentate_u hS hk0 hkS hx).comp r (Real.hasDerivAt_log hr_pos.ne')

/-- For a gaseous mixture with $S > 1$ and $r > 1$, the permeate composition strictly increases
with pressure ratio ($dy/dr > 0$) at every interior retentate composition $x \in (0, 1)$. -/
theorem deriv_permeateOfRetentate_gas_r_pos {S r x : ℝ} (hS : 1 < S) (hr : 1 < r)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (fun ρ ↦ permeateOfRetentate S (drivingParamK S 1 1 (Real.log ρ)) x) r := by
  rw [(hasDerivAt_permeateOfRetentate_gas_r hS hr hx).deriv]
  set u := Real.log r
  set y := permeateOfRetentate S (drivingParamK S 1 1 u) x
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hk0 : 0 < drivingParamK S 1 1 u := drivingParamK_gas_pos hS hr
  have hkS : drivingParamK S 1 1 u * (S - 1) ^ 2 < S :=
    drivingParamK_mul_sq_lt_selectivity hS zero_le_one (Real.log_pos hr).le
  have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk0.le hkS hx
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hdk : 0 < (S * 1 * Real.exp (-(1 * u)) - 1 * Real.exp (-(1 * u))) / (S - 1) ^ 2 := by
    rw [deriv_drivingParamK_pos_iff hS zero_lt_one]
    simpa [minSelectivityMono_apply] using hS
  have hden : 0 < S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2 :=
    add_pos (div_pos (mul_pos (by linarith) hx.1) (sq_pos_of_pos hyoo.1))
      (div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos (sub_pos.mpr hyoo.2)))
  exact mul_pos (mul_pos (mul_pos hdk hS1) (inv_pos.mpr hden)) (inv_pos.mpr hr_pos)

/-- Liquid trans-membrane pressure-difference chain rule
$dy/d(\Delta P^{\mathrm{trans}}) = (dy/du) \cdot 1$ for
$\Delta P \mapsto \mathrm{permeateOfRetentate}(S, k(S, V_A/(R T), V_B/(R T), \Delta P), x)$
when $S > 1$, $0 < k(\Delta P)$, $k(\Delta P) (S - 1)^2 < S$, and $x \in (0, 1)$. -/
theorem hasDerivAt_permeateOfRetentate_liquid_dp {S vA vB R T ΔP x : ℝ} (hS : 1 < S)
    (hk0 : 0 < drivingParamK S (vA / (R * T)) (vB / (R * T)) ΔP)
    (hkS : drivingParamK S (vA / (R * T)) (vB / (R * T)) ΔP * (S - 1) ^ 2 < S)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let CA := vA / (R * T)
    let CB := vB / (R * T)
    let y := permeateOfRetentate S (drivingParamK S CA CB ΔP) x
    HasDerivAt (fun dp ↦ permeateOfRetentate S (drivingParamK S CA CB dp) x)
      ((((S * CA * Real.exp (-(CA * ΔP)) - CB * Real.exp (-(CB * ΔP))) / (S - 1) ^ 2) *
        (S - 1) ^ 2 * (S * x / y ^ 2 + (1 - x) / (1 - y) ^ 2)⁻¹) * 1) ΔP := by
  dsimp only
  exact (hasDerivAt_permeateOfRetentate_u hS hk0 hkS hx).comp ΔP (hasDerivAt_id ΔP)

/-- Under `MeetsMinSelectivity` for a liquid mixture ($V_A, R, T > 0$, $V_B \ge 0$, and
$0 < \Delta P \in [\Delta P^{\mathrm{lo}}, \Delta P^{\mathrm{up}}]$), the permeate composition
strictly increases with trans-membrane pressure difference ($dy/d(\Delta P^{\mathrm{trans}}) > 0$)
at every interior retentate composition $x \in (0, 1)$. -/
theorem deriv_permeateOfRetentate_liquid_dp_pos {S vA vB R T dpLo dpUp ΔP x : ℝ}
    (hvA : 0 < vA) (hvB : 0 ≤ vB) (hR : 0 < R) (hT : 0 < T)
    (hdp_pos : 0 < ΔP) (hdp : ΔP ∈ Set.Icc dpLo dpUp)
    (hmin : MeetsMinSelectivity S (vA / (R * T)) (vB / (R * T)) dpLo dpUp)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv
      (fun dp ↦ permeateOfRetentate S (drivingParamK S (vA / (R * T)) (vB / (R * T)) dp) x) ΔP :=
  deriv_permeateOfRetentate_u_pos (div_pos hvA (mul_pos hR hT))
    (div_nonneg hvB (mul_pos hR hT).le) hdp_pos hdp hmin hx

end EquilibriumAndSensitivity

end Papers.arxiv_2102_05226
