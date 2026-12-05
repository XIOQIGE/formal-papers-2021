module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Nerem, Daya R. Gaur, "Conditions
   for Advantageous Quantum Bitcoin Mining", arXiv:2110.00878, https://arxiv.org/abs/2110.00878.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00878.Optimization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Measures, Advantageous Mining Conditions, and Example (`arXiv:2110.00878`)

This module formalizes Section 4.2 (Effective Hash Rate, Efficiency, and Conditions for
Advantageous Quantum Mining: Eqs. `eq:eff hash`, `eq:Qcost`, `eq:Q efficiency`,
`eq:1conditions`, `eq:x/a`, `eq:effecient`, and Introduction Eq. `eq:introcond`), Section 4.3
(Example Application for the Aggarwal et al. device), and joint intended-domain non-vacuity
witnesses for all headline theorems of Robert R. Nerem and Daya R. Gaur, *"Conditions for
Advantageous Quantum Bitcoin Mining"* (`arXiv:2110.00878`).

## Main definitions

* `Papers.arxiv_2110_00878.networkHashRate`, `effectiveHashRate`,
  `groverIterationsPerBlock`, `quantumCostPerBlock`, `classicalCostPerBlock`,
  `IsQuantumAdvantageous`: performance measures and efficiency comparison (`eq:eff hash`,
  `eq:Qcost`, `eq:Q efficiency`, `eq:1conditions`).
* `Papers.arxiv_2110_00878.optConstA`: the optimal constant `a = (e^{y₀} - 1) / y₀²`.
* `Papers.arxiv_2110_00878.optAdvantageFactor`: the factor `b = 4 / (a λ₀)` in
  `Q < C r b` (`eq:introcond`).

## Main results

* `Papers.arxiv_2110_00878.optConstA_eq_inv_mul`, `Papers.arxiv_2110_00878.optConstA_bounds`,
  `Papers.arxiv_2110_00878.four_div_optConstA_bounds`: exact identity `a = 1 / (y₀(2 - y₀))`
  and verified bounds `1.544138 < a < 1.544139` and `2.59044 < 4 / a < 2.59045`.
* `Papers.arxiv_2110_00878.approxP14_at_optimal`,
  `Papers.arxiv_2110_00878.hasDerivAt_optProb_zero`,
  `Papers.arxiv_2110_00878.tendsto_optProb_div_linear`: exact optimal probability
  `x / (a + x)` and its small-`x` first-order Taylor expansion `x / a` (`eq:x/a`).
* `Papers.arxiv_2110_00878.advantageous_linear_iff_effecient`,
  `Papers.arxiv_2110_00878.advantageous_linear_iff_introcond`,
  `Papers.arxiv_2110_00878.advantageous_exact_opt_iff`,
  `Papers.arxiv_2110_00878.advantageous_peaceful_implies_aggressive`,
  `Papers.arxiv_2110_00878.quantum_advantage_eq_hash_ratio`: advantageous mining equivalences
  and difficulty independence of quantum advantage.
* `Papers.arxiv_2110_00878.example_rate_bounds`, `example_x_eq`, `example_p14_bounds`,
  `example_effectiveHashRate_bounds`, `example_networkHashRate_bounds`,
  `example_efficiency_ratio_bounds`: verified Section 4.3 numerical estimates.
* `Papers.arxiv_2110_00878.main_theorems_nonvacuous`: non-degenerate intended-domain witness
  jointly inhabiting the hypotheses of Theorems 1, 2, 3, Lemma 1, and the efficiency condition.
-/

public section

namespace Papers.arxiv_2110_00878

open Filter Topology

/-! ### Effective Hash Rate and Efficiency Definitions (Section 4.2) -/

/-- Total network hash rate `D λ₀` where `D` is difficulty and `λ₀` is the network block rate
(Section 4.2.1). -/
noncomputable def networkHashRate (D lam0 : ℝ) : ℝ :=
  D * lam0

/-- Closed-form formula for `networkHashRate`. -/
theorem networkHashRate_eq (D lam0 : ℝ) : networkHashRate D lam0 = D * lam0 := by rfl

/-- Effective hash rate `P D λ₀` of a quantum miner contributing expected block fraction `P`
(`eq:eff hash`, Section 4.2.1). -/
noncomputable def effectiveHashRate (P D lam0 : ℝ) : ℝ :=
  P * D * lam0

/-- Closed-form formula for `effectiveHashRate` (`eq:eff hash`). -/
theorem effectiveHashRate_eq (P D lam0 : ℝ) : effectiveHashRate P D lam0 = P * D * lam0 := by rfl

/-- Expected number of Grover iterations `m r / (λ₀ P)` applied per block mined by the quantum
miner (`eq:Qcost`, Section 4.2.2). -/
noncomputable def groverIterationsPerBlock (m r lam0 P : ℝ) : ℝ :=
  m * r / (lam0 * P)

/-- Closed-form formula for `groverIterationsPerBlock` (`eq:Qcost`). -/
theorem groverIterationsPerBlock_eq (m r lam0 P : ℝ) :
    groverIterationsPerBlock m r lam0 P = m * r / (lam0 * P) := by rfl

/-- Expected cost per block `Q_$ m r / (λ₀ P)` for the quantum miner (`eq:Q efficiency`,
Section 4.2.2). -/
noncomputable def quantumCostPerBlock (qCost m r lam0 P : ℝ) : ℝ :=
  qCost * m * r / (lam0 * P)

/-- Closed-form formula for `quantumCostPerBlock` (`eq:Q efficiency`). -/
theorem quantumCostPerBlock_eq (qCost m r lam0 P : ℝ) :
    quantumCostPerBlock qCost m r lam0 P = qCost * m * r / (lam0 * P) := by rfl

/-- Expected cost per block `C_$ D` for a classical miner (Section 4.2.2). -/
noncomputable def classicalCostPerBlock (cCost D : ℝ) : ℝ :=
  cCost * D

/-- Closed-form formula for `classicalCostPerBlock`. -/
theorem classicalCostPerBlock_eq (cCost D : ℝ) :
    classicalCostPerBlock cCost D = cCost * D := by rfl

/-- Condition (`eq:1conditions`, Section 4.2.2) that the quantum miner is strictly more cost
efficient per block than a classical miner. -/
def IsQuantumAdvantageous (qCost cCost m r lam0 D P : ℝ) : Prop :=
  quantumCostPerBlock qCost m r lam0 P < classicalCostPerBlock cCost D

/-- Explicit inequality form of `IsQuantumAdvantageous` (`eq:1conditions`). -/
theorem isQuantumAdvantageous_iff (qCost cCost m r lam0 D P : ℝ) :
    IsQuantumAdvantageous qCost cCost m r lam0 D P ↔
      qCost * m * r / (lam0 * P) < cCost * D :=
  Iff.rfl

/-! ### The Optimal Constant `a` and Advantage Factor `b` (Section 1.2, Section 4.2.2) -/

/-- The optimal constant `a := (e^{y₀} - 1) / y₀²` appearing in `p̃₁₄(y₀) = x / (a + x)`
(Section 4.2.2). -/
noncomputable def optConstA : ℝ :=
  (Real.exp y0 - 1) / y0 ^ 2

/-- The optimal advantage factor `b := 4 / (a λ₀)` in `Q_$ < C_$ r b` (`eq:introcond`,
Section 1.2 and Section 4.2.2). -/
noncomputable def optAdvantageFactor (lam0 : ℝ) : ℝ :=
  4 / (optConstA * lam0)

/-- Closed-form formula `b = 4 / (a λ₀)` for `optAdvantageFactor`. -/
theorem optAdvantageFactor_eq (lam0 : ℝ) : optAdvantageFactor lam0 = 4 / (optConstA * lam0) := by
  rfl

/-- Exact algebraic identity `a = 1 / (y₀ (2 - y₀))`, derived from `e^{y₀}(2 - y₀) = 2`. -/
theorem optConstA_eq_inv_mul : optConstA = 1 / (y0 * (2 - y0)) := by
  rw [optConstA]
  have hy1 : 0 < y0 := by linarith [y0_mem_Ioo.1]
  have hy2 : 0 < 2 - y0 := by linarith [y0_mem_Ioo.2]
  have hexp : Real.exp y0 = 2 / (2 - y0) := by
    rw [eq_div_iff hy2.ne']
    exact exp_y0_mul_two_sub
  rw [hexp]
  field_simp [hy1.ne', hy2.ne']
  ring

/-- Positivity of the optimal constant `a`. -/
theorem optConstA_pos : 0 < optConstA := by
  rw [optConstA_eq_inv_mul]
  have hy1 : 0 < y0 := by linarith [y0_mem_Ioo.1]
  have hy2 : 0 < 2 - y0 := by linarith [y0_mem_Ioo.2]
  positivity

/-- Exact identity `4 / a = 4 y₀ (2 - y₀)`. -/
theorem four_div_optConstA_eq : 4 / optConstA = 4 * y0 * (2 - y0) := by
  rw [optConstA_eq_inv_mul]
  have hy1 : 0 < y0 := by linarith [y0_mem_Ioo.1]
  have hy2 : 0 < 2 - y0 := by linarith [y0_mem_Ioo.2]
  field_simp [hy1.ne', hy2.ne']

/-- Verified numerical enclosure `1.544138 < a < 1.544139` (`≈ 1.544`, Section 4.2.2). -/
theorem optConstA_bounds : (1.544138 : ℝ) < optConstA ∧ optConstA < 1.544139 := by
  have hy := y0_bounds
  have hprod_lo : (0.64761022 : ℝ) < y0 * (2 - y0) := by
    have hsq : (y0 - 1) ^ 2 < (0.59362427 : ℝ) ^ 2 := by nlinarith
    have hid : y0 * (2 - y0) = 1 - (y0 - 1) ^ 2 := by ring
    linarith [show (0.59362427 : ℝ) ^ 2 < 0.35238978 by norm_num]
  have hprod_hi : y0 * (2 - y0) < (0.64761024 : ℝ) := by
    have hsq : (0.59362426 : ℝ) ^ 2 < (y0 - 1) ^ 2 := by nlinarith
    have hid : y0 * (2 - y0) = 1 - (y0 - 1) ^ 2 := by ring
    linarith [show (0.35238976 : ℝ) < (0.59362426 : ℝ) ^ 2 by norm_num]
  have hprod_pos : 0 < y0 * (2 - y0) := by linarith
  rw [optConstA_eq_inv_mul]
  constructor
  · rw [lt_div_iff₀ hprod_pos]
    linarith
  · rw [div_lt_iff₀ hprod_pos]
    linarith

/-- Verified numerical enclosure `2.59044 < 4 / a < 2.59045` (`2.59...`, Section 1.2 and
Section 4.2.2). -/
theorem four_div_optConstA_bounds :
    (2.59044 : ℝ) < 4 / optConstA ∧ 4 / optConstA < 2.59045 := by
  have ha := optConstA_bounds
  have hapos := optConstA_pos
  constructor
  · rw [lt_div_iff₀ hapos]
    linarith
  · rw [div_lt_iff₀ hapos]
    linarith

/-! ### Optimal Probability `x / (a + x)` and Linear Approximation `x / a` (`eq:x/a`) -/

/-- At `y = y₀`, the dimensionless success probability simplifies to `x / (a + x)`
(Section 4.2.2). -/
theorem reducedP14_at_y0 (x : ℝ) : reducedP14 x y0 = x / (optConstA + x) := by
  rw [reducedP14_eq_div, optConstA]
  have hy0 : y0 ≠ 0 := (by linarith [y0_mem_Ioo.1] : (0 : ℝ) < y0).ne'
  have hy2 : y0 ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hden : (Real.exp y0 - 1) / y0 ^ 2 + x = (Real.exp y0 + x * y0 ^ 2 - 1) / y0 ^ 2 := by
    field_simp [hy2]
    ring
  rw [hden, div_div_eq_mul_div]

/-- At the optimal number of Grover iterations `K = y₀ r / λ`, `p̃₁₄` equals `x / (a + x)` with
`x = 4 m r² / (λ² D)` (Section 4.2.2). -/
theorem approxP14_at_optimal {D m r lam : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0) :
    approxP14 D m r lam (y0 * r / lam) =
      (4 * m * r ^ 2 / (lam ^ 2 * D)) / (optConstA + 4 * m * r ^ 2 / (lam ^ 2 * D)) := by
  rw [approxP14_eq_reducedP14 hr hlam]
  have hopt : lam * (y0 * r / lam) / r = y0 := by field_simp [hr, hlam]
  rw [hopt, reducedP14_at_y0]

/-- First-order Taylor derivative at `x = 0`: `d/dx (x / (a + x))|_{x = 0} = 1 / a`, justifying
the small-`x` linear expansion `x / (a + x) ≈ x / a` (`eq:x/a`, Section 4.2.2). -/
theorem hasDerivAt_optProb_zero :
    HasDerivAt (fun x : ℝ ↦ x / (optConstA + x)) (1 / optConstA) 0 := by
  have ha : optConstA ≠ 0 := optConstA_pos.ne'
  have hden : HasDerivAt (fun x : ℝ ↦ optConstA + x) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add optConstA
  have hdiv := (hasDerivAt_id' (0 : ℝ)).div hden (by simpa using ha)
  convert hdiv using 1
  field_simp [ha]
  ring

/-- Exact remainder of the linear approximation `x / a - x / (a + x) = x² / (a (a + x))`. -/
theorem optProb_linear_error {x : ℝ} (hx : 0 ≤ x) :
    x / optConstA - x / (optConstA + x) = x ^ 2 / (optConstA * (optConstA + x)) := by
  have ha : optConstA ≠ 0 := optConstA_pos.ne'
  have hax : optConstA + x ≠ 0 := (by linarith [optConstA_pos] : 0 < optConstA + x).ne'
  field_simp [ha, hax]
  ring

/-- For `x > 0`, the exact optimal probability `x / (a + x)` is strictly below its linear
approximation `x / a`. -/
theorem optProb_lt_linear {x : ℝ} (hx : 0 < x) : x / (optConstA + x) < x / optConstA := by
  have herr := optProb_linear_error hx.le
  have ha := optConstA_pos
  have hpos : 0 < x ^ 2 / (optConstA * (optConstA + x)) := by positivity
  linarith

/-- Relative accuracy of `x / a` in the small-power limit `x → 0⁺`:
`(x / (a + x)) / (x / a) → 1` (`eq:x/a`, Section 4.2.2). -/
theorem tendsto_optProb_div_linear :
    Tendsto (fun x : ℝ ↦ (x / (optConstA + x)) / (x / optConstA)) (𝓝[>] 0) (𝓝 1) := by
  have ha : optConstA ≠ 0 := optConstA_pos.ne'
  have hcont : Tendsto (fun x : ℝ ↦ optConstA / (optConstA + x)) (𝓝[>] 0)
      (𝓝 (optConstA / (optConstA + 0))) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using ha)
  have hlim : optConstA / (optConstA + 0) = 1 := by simp [ha]
  rw [hlim] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  have hax : optConstA + x ≠ 0 :=
    (by linarith [optConstA_pos, Set.mem_Ioi.mp hx] : 0 < optConstA + x).ne'
  field_simp [ha, hxne, hax]

/-- Algebraic expansion `x / a = 4 m r² / (a λ² D)` (`eq:x/a`, Section 4.2.2). -/
theorem linearApproxP14_eq (D m r lam : ℝ) :
    (4 * m * r ^ 2 / (lam ^ 2 * D)) / optConstA = 4 * m * r ^ 2 / (optConstA * lam ^ 2 * D) := by
  rw [div_div]
  congr 1
  ring

/-! ### Conditions for Advantageous Quantum Mining (`eq:effecient`, `eq:introcond`) -/

/-- **Condition for advantageous peaceful mining** (`eq:effecient`, Section 4.2.2):
under the small-power optimal approximation `P = 4 m r² / (a λ₀² D)`, quantum mining is more
efficient than classical mining if and only if `a λ₀ Q_$ / (4 r) < C_$`. -/
theorem advantageous_linear_iff_effecient {qCost cCost m r lam0 D : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hlam0 : 0 < lam0) (hD : 0 < D) :
    IsQuantumAdvantageous qCost cCost m r lam0 D (4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D)) ↔
      optConstA * lam0 * qCost / (4 * r) < cCost := by
  rw [isQuantumAdvantageous_iff]
  have ha := optConstA_pos
  have hP : 0 < 4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D) := by positivity
  have hden : 0 < lam0 * (4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D)) := mul_pos hlam0 hP
  have hlhs : qCost * m * r / (lam0 * (4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D))) =
      (optConstA * lam0 * qCost / (4 * r)) * D := by
    field_simp [hm.ne', hr.ne', hlam0.ne', hD.ne', ha.ne']
  rw [hlhs, mul_lt_mul_iff_left₀ hD]

/-- **Main advantageous mining inequality** (`eq:introcond`, Section 1.2 and Section 4.2.2):
under the optimal peaceful mining procedure in the small-power regime, quantum mining is more
cost-efficient than classical mining if and only if `Q_$ < C_$ r b`, where `b = 4 / (a λ₀)`. -/
theorem advantageous_linear_iff_introcond {qCost cCost m r lam0 D : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hlam0 : 0 < lam0) (hD : 0 < D) :
    IsQuantumAdvantageous qCost cCost m r lam0 D (4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D)) ↔
      qCost < cCost * r * optAdvantageFactor lam0 := by
  rw [advantageous_linear_iff_effecient hm hr hlam0 hD, optAdvantageFactor]
  have ha := optConstA_pos
  have h4r : 0 < 4 * r := by positivity
  have hal : 0 < optConstA * lam0 := by positivity
  rw [div_lt_iff₀ h4r]
  constructor <;> intro h
  · rw [show cCost * r * (4 / (optConstA * lam0)) =
        cCost * (4 * r) / (optConstA * lam0) by ring, lt_div_iff₀ hal]
    linarith
  · rw [show cCost * r * (4 / (optConstA * lam0)) =
        cCost * (4 * r) / (optConstA * lam0) by ring, lt_div_iff₀ hal] at h
    linarith

/-- Unapproximated optimal peaceful efficiency equivalence using `P = x / (a + x)` directly
without dropping `x` from `a + x`. -/
theorem advantageous_exact_opt_iff {qCost cCost m r lam0 D : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hlam0 : 0 < lam0) (hD : 0 < D) :
    let x := 4 * m * r ^ 2 / (lam0 ^ 2 * D)
    IsQuantumAdvantageous qCost cCost m r lam0 D (x / (optConstA + x)) ↔
      qCost < cCost * (4 * r / (lam0 * (optConstA + x))) := by
  intro x
  rw [isQuantumAdvantageous_iff]
  have ha := optConstA_pos
  have hx : 0 < x := by positivity
  have hax : 0 < optConstA + x := by linarith
  have hlhs : qCost * m * r / (lam0 * (x / (optConstA + x))) =
      qCost * (lam0 * (optConstA + x) / (4 * r)) * D := by
    simp only [x]
    field_simp [hm.ne', hr.ne', hlam0.ne', hD.ne', hax.ne']
  rw [hlhs, mul_lt_mul_iff_left₀ hD]
  have h4r : 0 < 4 * r := by positivity
  have hlax : 0 < lam0 * (optConstA + x) := by positivity
  have hrew : qCost * (lam0 * (optConstA + x) / (4 * r)) =
      qCost * (lam0 * (optConstA + x)) / (4 * r) := by ring
  rw [hrew, div_lt_iff₀ h4r, show cCost * (4 * r / (lam0 * (optConstA + x))) =
      cCost * (4 * r) / (lam0 * (optConstA + x)) by ring, lt_div_iff₀ hlax]

/-- Difficulty independence of the quantum advantage factor `r b` (Section 1.2):
the ratio of expected classical hashes per block `D` to expected quantum Grover iterations per
block equals `r b = 4 r / (a λ₀)`, independent of both difficulty `D` and parallelism `m`. -/
theorem quantum_advantage_eq_hash_ratio {m r lam0 D : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hlam0 : 0 < lam0) (hD : 0 < D) :
    D / groverIterationsPerBlock m r lam0 (4 * m * r ^ 2 / (optConstA * lam0 ^ 2 * D)) =
      r * optAdvantageFactor lam0 := by
  rw [groverIterationsPerBlock, optAdvantageFactor]
  have ha : optConstA ≠ 0 := optConstA_pos.ne'
  field_simp [hm.ne', hr.ne', hlam0.ne', hD.ne', ha]

/-- Sufficiency of peaceful advantage for aggressive mining (Section 1.2):
since `P_aggressive ≥ p₁₄`, any parameter regime advantageous for peaceful mining is also
advantageous for aggressive mining. -/
theorem advantageous_peaceful_implies_aggressive {qCost cCost m r lam0 D μ ν φ γ : ℝ}
    (hq : 0 < qCost) (hm : 0 < m) (hr : 0 < r) (hlam0 : 0 < lam0)
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1) (hne : 0 < μ ∨ 0 < ν)
    (hp14 : 0 < p14 μ ν) (hφ : 0 ≤ φ) (hγ : 0 ≤ γ)
    (hadv : IsQuantumAdvantageous qCost cCost m r lam0 D (p14 μ ν)) :
    IsQuantumAdvantageous qCost cCost m r lam0 D (successProb μ ν φ γ) := by
  rw [isQuantumAdvantageous_iff] at hadv ⊢
  have hle : p14 μ ν ≤ successProb μ ν φ γ := p14_le_successProb hμ hν hne hφ hγ
  have hnum : 0 < qCost * m * r := by positivity
  have hden1 : 0 < lam0 * p14 μ ν := mul_pos hlam0 hp14
  have hden_le : lam0 * p14 μ ν ≤ lam0 * successProb μ ν φ γ :=
    mul_le_mul_of_nonneg_left hle hlam0.le
  have hdiv : qCost * m * r / (lam0 * successProb μ ν φ γ) ≤
      qCost * m * r / (lam0 * p14 μ ν) :=
    div_le_div_of_nonneg_left hnum.le hden1 hden_le
  exact lt_of_le_of_lt hdiv hadv

/-! ### Example Application Numerical Estimates (Section 4.3) -/

/-- Grover iteration rate `r = 66.7 × 10⁶ / 297784 ≈ 224` iterations/second (Section 4.3). -/
theorem example_rate_bounds :
    (223.98 : ℝ) < (66.7e6 : ℝ) / 297784 ∧ (66.7e6 : ℝ) / 297784 < 223.99 := by
  constructor <;> norm_num

/-- Exact value of the dimensionless power parameter `x = 4 · 1 · 224² · 600² / 10²⁰` for the
Section 4.3 hardware example (`≈ 7.2 × 10⁻¹⁰`). -/
theorem example_x_eq :
    4 * (1 : ℝ) * (224 : ℝ) ^ 2 / ((1 / 600 : ℝ) ^ 2 * (10 : ℝ) ^ 20) = 7.225344e-10 := by
  norm_num

/-- Verified bounds on `p̃₁₄(y₀) = x / (a + x)` for the Section 4.3 example (`≈ 4.7 × 10⁻¹⁰`). -/
theorem example_p14_bounds :
    (4.679e-10 : ℝ) < approxP14 ((10 : ℝ) ^ 20) 1 224 (1 / 600) (y0 * 224 / (1 / 600)) ∧
      approxP14 ((10 : ℝ) ^ 20) 1 224 (1 / 600) (y0 * 224 / (1 / 600)) < 4.680e-10 := by
  rw [approxP14_at_optimal (by norm_num) (by norm_num), example_x_eq]
  have ha := optConstA_bounds
  have hden : 0 < optConstA + (7.225344e-10 : ℝ) := by linarith
  constructor
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_iff₀ hden]
    linarith

/-- Verified bounds on the effective hash rate `p̃₁₄ λ₀ D ≈ 78 MH/s` (Section 4.3). -/
theorem example_effectiveHashRate_bounds :
    (77.98e6 : ℝ) <
        effectiveHashRate (approxP14 ((10 : ℝ) ^ 20) 1 224 (1 / 600) (y0 * 224 / (1 / 600)))
          ((10 : ℝ) ^ 20) (1 / 600) ∧
      effectiveHashRate (approxP14 ((10 : ℝ) ^ 20) 1 224 (1 / 600) (y0 * 224 / (1 / 600)))
          ((10 : ℝ) ^ 20) (1 / 600) < 78.00e6 := by
  rw [effectiveHashRate]
  have hp := example_p14_bounds
  constructor <;> nlinarith

/-- Verified bounds on the total Bitcoin network hash rate `D λ₀ ≈ 1.7 × 10¹¹ MH/s`
(Section 4.3). -/
theorem example_networkHashRate_bounds :
    (1.66e17 : ℝ) < networkHashRate ((10 : ℝ) ^ 20) (1 / 600) ∧
      networkHashRate ((10 : ℝ) ^ 20) (1 / 600) < 1.67e17 := by
  rw [networkHashRate]
  constructor <;> norm_num

/-- Verified bounds on the Section 4.3 efficiency cost-ratio threshold: both the unapproximated
optimal threshold `4 r / (λ₀ (a + x))` and the linear-regime threshold `r b = 4 r / (λ₀ a)` lie
in `(3.48155 × 10⁵, 3.48156 × 10⁵)` and agree to within `10⁻³`. -/
theorem example_efficiency_ratio_bounds :
    let x : ℝ := 4 * (1 : ℝ) * (224 : ℝ) ^ 2 / ((1 / 600 : ℝ) ^ 2 * (10 : ℝ) ^ 20)
    let exactThresh : ℝ := 4 * 224 / ((1 / 600 : ℝ) * (optConstA + x))
    let approxThresh : ℝ := 224 * optAdvantageFactor (1 / 600)
    (348155 : ℝ) < exactThresh ∧ exactThresh < 348156 ∧
      (348155 : ℝ) < approxThresh ∧ approxThresh < 348156 ∧
      |approxThresh - exactThresh| < 1e-3 := by
  intro x exactThresh approxThresh
  have hx : x = 7.225344e-10 := example_x_eq
  have ha := optConstA_bounds
  have hapos := optConstA_pos
  have hax : 0 < optConstA + x := by rw [hx]; linarith
  have hexact : exactThresh = 537600 / (optConstA + x) := by
    simp only [exactThresh]
    field_simp [hax.ne']
    ring
  have happrox : approxThresh = 537600 / optConstA := by
    simp only [approxThresh, optAdvantageFactor]
    field_simp [hapos.ne']
    ring
  have h1 : (348155 : ℝ) < exactThresh := by
    rw [hexact, lt_div_iff₀ hax, hx]
    linarith
  have h2 : exactThresh < 348156 := by
    rw [hexact, div_lt_iff₀ hax, hx]
    linarith
  have h3 : (348155 : ℝ) < approxThresh := by
    rw [happrox, lt_div_iff₀ hapos]
    linarith
  have h4 : approxThresh < 348156 := by
    rw [happrox, div_lt_iff₀ hapos]
    linarith
  have hdiff : approxThresh - exactThresh = 537600 * x / (optConstA * (optConstA + x)) := by
    rw [happrox, hexact]
    field_simp [hapos.ne', hax.ne']
    ring
  have hdiff_nn : 0 ≤ approxThresh - exactThresh := by
    rw [hdiff]
    have hx0 : 0 ≤ x := by rw [hx]; norm_num
    positivity
  have hdiff_lt : approxThresh - exactThresh < 1e-3 := by
    rw [hdiff, div_lt_iff₀ (mul_pos hapos hax), hx]
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [abs_of_nonneg hdiff_nn]
  exact hdiff_lt

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness simultaneously realizing the hypotheses and conclusions
of Theorem 1 (`thm:prob`), Lemma 1, Theorem 2 (`thm:success`), Theorem 3 (`thm:max`), and the
advantageous quantum mining condition (`eq:introcond`). -/
theorem main_theorems_nonvacuous :
    ∃ (n K : ℕ) (x : Fin (2 ^ n) → Bool) (D m r lam γ qCost cCost : ℝ)
      (hμ : classicalArrivalProb lam (K / r) ∈ Set.Icc 0 1)
      (hν : groverParallelSuccessProb D 2 K ∈ Set.Icc 0 1)
      (hφ : approxPhi D m r lam (K / r) ∈ Set.Icc 0 1)
      (hγ : γ ∈ Set.Icc 0 1),
      0 < n ∧ 0 < K ∧ 0 < Cslib.BitString.weight x ∧ Cslib.BitString.weight x < 2 ^ n ∧
      (∑ i with x i = true,
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n)) x K)
          i =
        groverSingleSuccessProb (((2 ^ n : ℕ) : ℝ) / (Cslib.BitString.weight x : ℝ)) K) ∧
      Tendsto
        (fun t ↦ (((miningMarkovChain hμ hν hφ hγ) ^ t) .s1 .s4).toReal)
        atTop (𝓝 (p14 (classicalArrivalProb lam (K / r)) (groverParallelSuccessProb D 2 K))) ∧
      Tendsto
        (fun t ↦
          (((miningMarkovChain hμ hν hφ hγ) ^ t) .s1 .s4).toReal +
            (((miningMarkovChain hμ hν hφ hγ) ^ t) .s1 .s8).toReal)
        atTop
        (𝓝 (successProb (classicalArrivalProb lam (K / r)) (groverParallelSuccessProb D 2 K)
          (approxPhi D m r lam (K / r)) γ)) ∧
      IsMaxOn (approxP14 D m r lam) (Set.Ioi 0) (y0 * r / lam) ∧
      IsQuantumAdvantageous qCost cCost m r lam D
        (4 * m * r ^ 2 / (optConstA * lam ^ 2 * D)) := by
  let x : Fin (2 ^ 4) → Bool := fun i ↦ decide (i.val < 3)
  have hwt : Cslib.BitString.weight x = 3 := by decide
  have hμ : classicalArrivalProb (1 / 600) ((2 : ℕ) / (224 : ℝ)) ∈ Set.Icc 0 1 :=
    classicalArrivalProb_mem_Icc (by norm_num) (by norm_num)
  have hμpos : 0 < classicalArrivalProb (1 / 600) ((2 : ℕ) / (224 : ℝ)) :=
    classicalArrivalProb_pos (by norm_num) (by norm_num)
  have hν : groverParallelSuccessProb (10 ^ 6) 2 2 ∈ Set.Icc 0 1 :=
    groverParallelSuccessProb_mem_Icc _ _ _
  have hφ0 : 0 ≤ approxPhi (10 ^ 6) 2 224 (1 / 600) ((2 : ℕ) / (224 : ℝ)) :=
    approxPhi_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hφ1 : approxPhi (10 ^ 6) 2 224 (1 / 600) ((2 : ℕ) / (224 : ℝ)) ≤ 1 :=
    approxPhi_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  refine ⟨4, 2, x, 10 ^ 6, 2, 224, 1 / 600, 1 / 2, 1, 1 / 100000,
    hμ, hν, ⟨hφ0, hφ1⟩, hγ, by norm_num, by norm_num, by omega, by omega,
    grover_search_marked_prob 4 x 2,
    tendsto_pow_s1_s4 hμ hν ⟨hφ0, hφ1⟩ hγ (Or.inl hμpos),
    tendsto_pow_s1_success hμ hν ⟨hφ0, hφ1⟩ hγ (Or.inl hμpos),
    approxP14_isMaxOn (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [advantageous_linear_iff_introcond (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h4a := four_div_optConstA_bounds.1
  have hb : (1 : ℝ) < (1 / 100000 : ℝ) * 224 * optAdvantageFactor (1 / 600) := by
    rw [optAdvantageFactor]
    have hrew : (1 / 100000 : ℝ) * 224 * (4 / (optConstA * (1 / 600))) =
        (224 * 600 / 100000 : ℝ) * (4 / optConstA) := by ring
    rw [hrew]
    nlinarith
  exact hb

end Papers.arxiv_2110_00878
