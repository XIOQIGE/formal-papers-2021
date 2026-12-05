module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# PS-SWIPT Multiple Access Channel with User Cooperation: System Model and Problem P3

This module formalizes Section III-A and the general problem $\mathbf{P3}$ of Section III-B from
Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled
Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Main declarations

* `Papers.arxiv_2111_06444.coopTotalPower`, `Papers.arxiv_2111_06444.coopSignalPower`,
  `Papers.arxiv_2111_06444.coopHarvestedPower`: user total transmit power, coherent destination RF
  signal power $S$, and harvested DC power $P_{\mathrm{EH}} = \psi(\rho (S + N))$.
* `Papers.arxiv_2111_06444.IsCoopAchievableAt`, `Papers.arxiv_2111_06444.coopWeightedObj`:
  cooperative achievable rate-pair constraints and weighted sum-rate objective.
* `Papers.arxiv_2111_06444.IsCoopP3Feasible`, `Papers.arxiv_2111_06444.IsCoopP3Optimal`,
  `Papers.arxiv_2111_06444.exists_isCoopP3Feasible_of_isCoopAchievableAt`,
  `Papers.arxiv_2111_06444.isCoopP3Optimal_iff_isCoopAchievable_max`: Problem $\mathbf{P3}$
  feasibility, optimality, and direct reduction from `IsCoopAchievableAt`.
* `Papers.arxiv_2111_06444.exists_isCoopP3Optimal`,
  `Papers.arxiv_2111_06444.coopP3_optimal_rho_mem_Ioo`,
  `Papers.arxiv_2111_06444.coopP3_optimal_constraints_eq`: existence of global optima for
  $\mathbf{P3}$ and equality of all four constraints at any interior-cooperation optimum.

## Source correspondence

* Section III-A (lines 413–443), equations (27)–(29): `coopTotalPower`, `coopSignalPower`,
  `coopHarvestedPower`.
* Section III-B, equations (30)–(35) (`\label{eqc1}`–`\label{eqc6}`), reduction step on line 459
  (citing `[32, Lemma 1]`): `IsCoopAchievableAt`, `exists_isCoopP3Feasible_of_isCoopAchievableAt`,
  `isCoopP3Optimal_iff_isCoopAchievable_max`.
* Section III-B, Problem $\mathbf{P3}$ equations (36)–(42) (`\label{os_general}`,
  `\label{os1_general}`–`\label{os4_general}`), and Lemma 4:
  `coopWeightedObj`, `IsCoopP3Feasible`, `IsCoopP3Optimal`, `exists_isCoopP3Optimal`,
  `coopP3_optimal_rho_mem_Ioo`, `coopP3_optimal_constraints_eq`.

## Formalization Notes

* In Lemma 4, decreasing $P_{u1}$ and $P_{u2}$ requires active cooperation
  powers $P_{u1}, P_{u2} > 0$, as noted on lines 477–478.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Cooperative Signal Power and Energy Harvesting -/

/-- Total transmission power $P_i = P_{ij} + P_{ui}$ at a cooperative user. -/
def coopTotalPower (Pij Pui : ℝ) : ℝ := Pij + Pui

/-- Definitional expansion of `coopTotalPower`. -/
theorem coopTotalPower_def (Pij Pui : ℝ) : coopTotalPower Pij Pui = Pij + Pui := by rfl

/-- Received RF signal power at the destination in the cooperative MAC:
$S = h_1^2 (P_{12} + P_{u1}) + h_2^2 (P_{21} + P_{u2}) + 2 h_1 h_2 \sqrt{P_{u1} P_{u2}}$. -/
def coopSignalPower (h1 h2 P12 P21 Pu1 Pu2 : ℝ) : ℝ :=
  h1 ^ 2 * (P12 + Pu1) + h2 ^ 2 * (P21 + Pu2) + 2 * h1 * h2 * Real.sqrt (Pu1 * Pu2)

/-- Definitional expansion of `coopSignalPower`. -/
theorem coopSignalPower_def (h1 h2 P12 P21 Pu1 Pu2 : ℝ) :
    coopSignalPower h1 h2 P12 P21 Pu1 Pu2 =
      h1 ^ 2 * (P12 + Pu1) + h2 ^ 2 * (P21 + Pu2) +
        2 * h1 * h2 * Real.sqrt (Pu1 * Pu2) := by rfl

/-- Non-negativity of `coopSignalPower`. -/
theorem coopSignalPower_nonneg {h1 h2 P12 P21 Pu1 Pu2 : ℝ} (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (hP12 : 0 ≤ P12) (hP21 : 0 ≤ P21) (hPu1 : 0 ≤ Pu1) (hPu2 : 0 ≤ Pu2) :
    0 ≤ coopSignalPower h1 h2 P12 P21 Pu1 Pu2 := by rw [coopSignalPower_def]; positivity

/-- Strict positivity of `coopSignalPower` when $h_1, h_2 > 0$ and $P_{u1}, P_{u2} > 0$. -/
theorem coopSignalPower_pos_of_Pu_pos {h1 h2 P12 P21 Pu1 Pu2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hP12 : 0 ≤ P12) (hP21 : 0 ≤ P21) (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2) :
    0 < coopSignalPower h1 h2 P12 P21 Pu1 Pu2 := by
  rw [coopSignalPower_def]
  linarith [mul_pos (sq_pos_of_pos hh1) (by linarith : 0 < P12 + Pu1),
    show 0 ≤ h2 ^ 2 * (P21 + Pu2) by positivity,
    show 0 ≤ 2 * h1 * h2 * Real.sqrt (Pu1 * Pu2) by positivity]

/-- Strict monotonicity of `coopSignalPower` in $P_{u1}$ when $h_1 > 0$ and $h_2, P_{u2} \ge 0$. -/
theorem coopSignalPower_lt_of_Pu1_lt {h1 h2 P12 P21 Pu1 Pu1' Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 ≤ h2) (hPu2 : 0 ≤ Pu2) (hlt : Pu1 < Pu1') :
    coopSignalPower h1 h2 P12 P21 Pu1 Pu2 < coopSignalPower h1 h2 P12 P21 Pu1' Pu2 := by
  rw [coopSignalPower_def, coopSignalPower_def]
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt.le hPu2)
  linarith [mul_lt_mul_of_pos_left (by linarith : P12 + Pu1 < P12 + Pu1') (sq_pos_of_pos hh1),
    mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * h1 * h2)]

/-- Strict monotonicity of `coopSignalPower` in $P_{u1}$ on $[0, \infty)$. -/
theorem coopSignalPower_strictMonoOn_Pu1 {h1 h2 P12 P21 Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 ≤ h2) (hPu2 : 0 ≤ Pu2) :
    StrictMonoOn (fun Pu1 ↦ coopSignalPower h1 h2 P12 P21 Pu1 Pu2) (Set.Ici 0) :=
  fun _ _ _ _ hlt ↦ coopSignalPower_lt_of_Pu1_lt hh1 hh2 hPu2 hlt

/-- Strict monotonicity of `coopSignalPower` in $P_{u2}$ when $h_2 > 0$ and $h_1, P_{u1} \ge 0$. -/
theorem coopSignalPower_lt_of_Pu2_lt {h1 h2 P12 P21 Pu1 Pu2 Pu2' : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 < h2) (hPu1 : 0 ≤ Pu1) (hlt : Pu2 < Pu2') :
    coopSignalPower h1 h2 P12 P21 Pu1 Pu2 < coopSignalPower h1 h2 P12 P21 Pu1 Pu2' := by
  rw [coopSignalPower_def, coopSignalPower_def]
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlt.le hPu1)
  linarith [mul_lt_mul_of_pos_left (by linarith : P21 + Pu2 < P21 + Pu2') (sq_pos_of_pos hh2),
    mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * h1 * h2)]

/-- Strict monotonicity of `coopSignalPower` in $P_{u2}$ on $[0, \infty)$. -/
theorem coopSignalPower_strictMonoOn_Pu2 {h1 h2 P12 P21 Pu1 : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 < h2) (hPu1 : 0 ≤ Pu1) :
    StrictMonoOn (fun Pu2 ↦ coopSignalPower h1 h2 P12 P21 Pu1 Pu2) (Set.Ici 0) :=
  fun _ _ _ _ hlt ↦ coopSignalPower_lt_of_Pu2_lt hh1 hh2 hPu1 hlt

/-- Total harvested DC power $P_{\mathrm{EH}} = \psi(\rho (S + N))$ at the destination. -/
def coopHarvestedPower (ψ : ℝ → ℝ) (h1 h2 N ρ P12 P21 Pu1 Pu2 : ℝ) : ℝ :=
  ψ (ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N))

/-- Definitional expansion of `coopHarvestedPower`. -/
theorem coopHarvestedPower_def (ψ : ℝ → ℝ) (h1 h2 N ρ P12 P21 Pu1 Pu2 : ℝ) :
    coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2 =
      ψ (ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)) := by rfl

@[simp]
theorem coopHarvestedPower_rho_zero (ψ : ℝ → ℝ) (h1 h2 N P12 P21 Pu1 Pu2 : ℝ) :
    coopHarvestedPower ψ h1 h2 N 0 P12 P21 Pu1 Pu2 = ψ 0 := by
  rw [coopHarvestedPower_def]; simp

/-! ### Cooperative Achievable Rate Region and General Optimization Problem -/

/-- Cooperative PS-SWIPT MAC achievable rate-pair constraints at power-splitting factor
$\rho \in [0, 1]$ and power allocation $(P_{12}, P_{21}, P_{u1}, P_{u2})$. -/
def IsCoopAchievableAt (φInv φ1 φ2 ψ : ℝ → ℝ)
    (h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 R1 R2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧
  R1 ≤ macRate (b * P12) ∧ R2 ≤ macRate (c * P21) ∧
  R1 + R2 ≤
    macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) ∧
  R1 + R2 ≤ φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
  φ1 R2 + P12 + Pu1 ≤ PU1 ∧ φ2 R1 + P21 + Pu2 ≤ PU2

@[simp, grind =]
theorem isCoopAchievableAt_iff (φInv φ1 φ2 ψ : ℝ → ℝ)
    (h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 R1 R2 : ℝ) :
    IsCoopAchievableAt φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 R1 R2 ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧
      R1 ≤ macRate (b * P12) ∧ R2 ≤ macRate (c * P21) ∧
      R1 + R2 ≤
        macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) ∧
      R1 + R2 ≤ φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
      φ1 R2 + P12 + Pu1 ≤ PU1 ∧ φ2 R1 + P21 + Pu2 ≤ PU2 := Iff.rfl

/-- Weighted sum-rate objective $\mu_1 g(b P_{12}) + \mu_2 g(c P_{21})$. -/
def coopWeightedObj (μ1 μ2 b c P12 P21 : ℝ) : ℝ :=
  μ1 * macRate (b * P12) + μ2 * macRate (c * P21)

/-- Definitional expansion of `coopWeightedObj`. -/
theorem coopWeightedObj_def (μ1 μ2 b c P12 P21 : ℝ) :
    coopWeightedObj μ1 μ2 b c P12 P21 =
      μ1 * macRate (b * P12) + μ2 * macRate (c * P21) := by rfl

@[simp]
theorem coopWeightedObj_zero (μ1 μ2 b c : ℝ) : coopWeightedObj μ1 μ2 b c 0 0 = 0 := by
  rw [coopWeightedObj_def]; simp

/-- Feasibility predicate for the reduced cooperative optimization problem in which both
inter-user link rate bounds hold with equality. -/
def IsCoopP3Feasible (φInv φ1 φ2 ψ : ℝ → ℝ)
    (h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧
  φ1 (macRate (c * P21)) + P12 + Pu1 ≤ PU1 ∧ φ2 (macRate (b * P12)) + P21 + Pu2 ≤ PU2 ∧
  macRate (b * P12) + macRate (c * P21) ≤
    φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
  macRate (b * P12) + macRate (c * P21) ≤
    macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np))

@[simp, grind =]
theorem isCoopP3Feasible_iff (φInv φ1 φ2 ψ : ℝ → ℝ)
    (h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) :
    IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧
      φ1 (macRate (c * P21)) + P12 + Pu1 ≤ PU1 ∧ φ2 (macRate (b * P12)) + P21 + Pu2 ≤ PU2 ∧
      macRate (b * P12) + macRate (c * P21) ≤
        φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
      macRate (b * P12) + macRate (c * P21) ≤
        macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) :=
  Iff.rfl

/-- Every feasible cooperative allocation achieves $(R_1, R_2) = (g(b P_{12}), g(c P_{21}))$. -/
theorem isCoopAchievableAt_of_isCoopP3Feasible {φInv φ1 φ2 ψ : ℝ → ℝ}
    {h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hFeas : IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    IsCoopAchievableAt φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2
      (macRate (b * P12)) (macRate (c * P21)) := by
  rcases hFeas with ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h35, h36, h37, h38⟩
  exact ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, macRate_nonneg (mul_nonneg hb hP12),
    macRate_nonneg (mul_nonneg hc hP21), le_rfl, le_rfl, h38, h37, h35, h36⟩

/-- The zero allocation $(0, 0, 0, 0, 0)$ is feasible whenever $\varphi_1(0) \le P_{U1}$,
$\varphi_2(0) \le P_{U2}$, and $0 \le \varphi^{-1}(\psi(0))$. -/
theorem isCoopP3Feasible_zero {φInv φ1 φ2 ψ : ℝ → ℝ} {h1 h2 b c N Np PU1 PU2 : ℝ}
    (hφ1 : φ1 0 ≤ PU1) (hφ2 : φ2 0 ≤ PU2) (hφInv : 0 ≤ φInv (ψ 0)) :
    IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 0 0 0 0 0 :=
  ⟨le_rfl, zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl,
    by simpa using hφ1, by simpa using hφ2, by simpa using hφInv,
    by rw [coopSignalPower_def]; simp⟩

/-- Global optimality predicate for the cooperative power-allocation problem. -/
def IsCoopP3Optimal (φInv φ1 φ2 ψ : ℝ → ℝ)
    (μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) : Prop :=
  IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
  ∀ ρ' P12' P21' Pu1' Pu2',
    IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ' P12' P21' Pu1' Pu2' →
    coopWeightedObj μ1 μ2 b c P12' P21' ≤ coopWeightedObj μ1 μ2 b c P12 P21

@[simp, grind =]
theorem isCoopP3Optimal_iff (φInv φ1 φ2 ψ : ℝ → ℝ)
    (μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) :
    IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
      IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
      ∀ ρ' P12' P21' Pu1' Pu2',
        IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ' P12' P21' Pu1' Pu2' →
        coopWeightedObj μ1 μ2 b c P12' P21' ≤ coopWeightedObj μ1 μ2 b c P12 P21 := Iff.rfl

/-- Direct reduction from any achievable tuple `(ρ, P12, P21, Pu1, Pu2, R1, R2)` to a feasible
tuple `(ρ, P12', P21', Pu1', Pu2')` with `macRate (b * P12') = R1` and `macRate (c * P21') = R2`
by shifting excess fresh power into cooperation power. -/
theorem exists_isCoopP3Feasible_of_isCoopAchievableAt {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 R1 R2 : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hb : 0 < b) (hc : 0 < c) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_mono : MonotoneOn φInv (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ0 : 0 ≤ ψ 0)
    (hAch : IsCoopAchievableAt φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2
      ρ P12 P21 Pu1 Pu2 R1 R2) :
    ∃ P12' P21' Pu1' Pu2',
      IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12' P21' Pu1' Pu2' ∧
      macRate (b * P12') = R1 ∧ macRate (c * P21') = R2 ∧
      coopWeightedObj μ1 μ2 b c P12' P21' = μ1 * R1 + μ2 * R2 := by
  rcases hAch with ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, hR1, hR2, h28, h29, h30, h31, h32, h33⟩
  let P12' := ((2 : ℝ) ^ (2 * R1) - 1) / b; let Pu1' := Pu1 + (P12 - P12')
  let P21' := ((2 : ℝ) ^ (2 * R2) - 1) / c; let Pu2' := Pu2 + (P21 - P21')
  have hMR1 : macRate (b * P12') = R1 := by rw [mul_div_cancel₀ _ hb.ne', macRate_rpow_two_sub_one]
  have hMR2 : macRate (c * P21') = R2 := by rw [mul_div_cancel₀ _ hc.ne', macRate_rpow_two_sub_one]
  have hP12'_nn : 0 ≤ P12' :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))) hb.le
  have hP21'_nn : 0 ≤ P21' :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))) hc.le
  have hP12'_le : P12' ≤ P12 := le_of_mul_le_mul_left ((macRate_le_macRate_iff
    (by linarith [mul_nonneg hb.le hP12'_nn]) (by linarith [mul_nonneg hb.le hP12])).mp
    (by rw [hMR1]; exact h28)) hb
  have hP21'_le : P21' ≤ P21 := le_of_mul_le_mul_left ((macRate_le_macRate_iff
    (by linarith [mul_nonneg hc.le hP21'_nn]) (by linarith [mul_nonneg hc.le hP21])).mp
    (by rw [hMR2]; exact h29)) hc
  have hPu1_le : Pu1 ≤ Pu1' := by dsimp [Pu1']; linarith
  have hPu2_le : Pu2 ≤ Pu2' := by dsimp [Pu2']; linarith
  have hS_le : coopSignalPower h1 h2 P12 P21 Pu1 Pu2 ≤
      coopSignalPower h1 h2 P12' P21' Pu1' Pu2' := by
    rw [coopSignalPower_def, coopSignalPower_def,
      show P12' + Pu1' = P12 + Pu1 by dsimp [Pu1']; ring,
      show P21' + Pu2' = P21 + Pu2 by dsimp [Pu2']; ring]
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul hPu1_le hPu2_le hPu2 (hPu1.trans hPu1_le))
    linarith [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * h1 * h2)]
  have hS_nn := coopSignalPower_nonneg hh1 hh2 hP12 hP21 hPu1 hPu2
  have hPin0 : 0 ≤ ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) := by positivity
  have hPin_le : ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) ≤
      ρ * (coopSignalPower h1 h2 P12' P21' Pu1' Pu2' + N) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ0
  have hψ0_le : 0 ≤ coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2 :=
    hψ0.trans (hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hPin0) hPin0)
  have hψ_le := hψ_mono (Set.mem_Ici.mpr hPin0) (Set.mem_Ici.mpr (hPin0.trans hPin_le)) hPin_le
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have hden : 0 < (1 - ρ) * N + Np := by positivity
  have hsnr0 : 0 ≤ (1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np) :=
    div_nonneg (mul_nonneg h1ρ hS_nn) hden.le
  have hsnr_le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le h1ρ) hden.le
  have hsnr' := hsnr0.trans hsnr_le
  refine ⟨P12', P21', Pu1', Pu2', ⟨hρ0, hρ1, hP12'_nn, hP21'_nn, hPu1.trans hPu1_le,
    hPu2.trans hPu2_le, by rw [hMR2]; dsimp [Pu1']; linarith, by rw [hMR1]; dsimp [Pu2']; linarith,
    by rw [hMR1, hMR2]; exact h31.trans (hφInv_mono (Set.mem_Ici.mpr hψ0_le)
      (Set.mem_Ici.mpr (hψ0_le.trans hψ_le)) hψ_le), ?_⟩,
    hMR1, hMR2, by rw [coopWeightedObj_def, hMR1, hMR2]⟩
  rw [hMR1, hMR2]
  exact h30.trans ((macRate_le_macRate_iff (by linarith) (by linarith)).mpr hsnr_le)

/-- Equivalence between `IsCoopP3Optimal` and maximizing $\mu_1 R_1 + \mu_2 R_2$ over
`IsCoopAchievableAt`. -/
theorem isCoopP3Optimal_iff_isCoopAchievable_max {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hb : 0 < b) (hc : 0 < c) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_mono : MonotoneOn φInv (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ0 : 0 ≤ ψ 0) :
    IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
      IsCoopAchievableAt φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2
        ρ P12 P21 Pu1 Pu2 (macRate (b * P12)) (macRate (c * P21)) ∧
      ∀ ρ' P12' P21' Pu1' Pu2' R1' R2',
        IsCoopAchievableAt φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2
          ρ' P12' P21' Pu1' Pu2' R1' R2' →
        μ1 * R1' + μ2 * R2' ≤ μ1 * macRate (b * P12) + μ2 * macRate (c * P21) := by
  constructor
  · rintro ⟨hFeas, hMax⟩
    refine ⟨isCoopAchievableAt_of_isCoopP3Feasible hb.le hc.le hFeas, fun _ _ _ _ _ _ _ hAch' ↦ ?_⟩
    rcases exists_isCoopP3Feasible_of_isCoopAchievableAt (μ1 := μ1) (μ2 := μ2)
      hh1 hh2 hb hc hN hNp hφInv_mono hψ_mono hψ0 hAch' with ⟨_, _, _, _, hF, _, _, hObj⟩
    have hle := hMax _ _ _ _ _ hF; rwa [hObj, coopWeightedObj_def] at hle
  · rintro ⟨hAch, hMax⟩
    rcases hAch with ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, _, _, _, _, h30, h31, h32, h33⟩
    refine ⟨⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h32, h33, h31, h30⟩, fun _ _ _ _ _ hF ↦ ?_⟩
    rw [coopWeightedObj_def, coopWeightedObj_def]
    exact hMax _ _ _ _ _ _ _ (isCoopAchievableAt_of_isCoopP3Feasible hb.le hc.le hF)

/-! ### Continuity and Perturbation Helpers -/

private lemma continuousOn_coopSignalPower {α : Type*} [TopologicalSpace α] {s : Set α}
    {h1 h2 : ℝ} {f1 f2 f3 f4 : α → ℝ} (hf1 : ContinuousOn f1 s)
    (hf2 : ContinuousOn f2 s) (hf3 : ContinuousOn f3 s) (hf4 : ContinuousOn f4 s) :
    ContinuousOn (fun x ↦ coopSignalPower h1 h2 (f1 x) (f2 x) (f3 x) (f4 x)) s := by
  rw [show (fun x ↦ coopSignalPower h1 h2 (f1 x) (f2 x) (f3 x) (f4 x)) = fun x ↦ h1 ^ 2 *
      (f1 x + f3 x) + h2 ^ 2 * (f2 x + f4 x) + 2 * h1 * h2 * Real.sqrt (f3 x * f4 x) from
    funext fun _ ↦ coopSignalPower_def _ _ _ _ _ _]
  exact ((continuousOn_const.mul (hf1.add hf3)).add (continuousOn_const.mul (hf2.add hf4))).add
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (hf3.mul hf4)))

private lemma continuousOn_coopHarvestedPower {α : Type*} [TopologicalSpace α] {s : Set α}
    {ψ : ℝ → ℝ} {h1 h2 N : ℝ} {fρ f1 f2 f3 f4 : α → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hfρ : ContinuousOn fρ s)
    (hf1 : ContinuousOn f1 s) (hf2 : ContinuousOn f2 s)
    (hf3 : ContinuousOn f3 s) (hf4 : ContinuousOn f4 s)
    (hmaps : Set.MapsTo (fun x ↦ fρ x * (coopSignalPower h1 h2 (f1 x) (f2 x) (f3 x) (f4 x) + N))
      s (Set.Ici 0)) :
    ContinuousOn (fun x ↦ coopHarvestedPower ψ h1 h2 N (fρ x) (f1 x) (f2 x) (f3 x) (f4 x)) s := by
  rw [show (fun x ↦ coopHarvestedPower ψ h1 h2 N (fρ x) (f1 x) (f2 x) (f3 x) (f4 x)) =
      fun x ↦ ψ (fρ x * (coopSignalPower h1 h2 (f1 x) (f2 x) (f3 x) (f4 x) + N)) from
    funext fun _ ↦ coopHarvestedPower_def _ _ _ _ _ _ _ _ _]
  exact hψ_cont.comp
    (hfρ.mul ((continuousOn_coopSignalPower hf1 hf2 hf3 hf4).add continuousOn_const)) hmaps

private lemma exists_right_pos_cwa {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousWithinAt f (Set.Icc a b) a) (hf : 0 < f a) :
    ∃ x, a < x ∧ x ≤ b ∧ 0 < f x := by
  rcases Metric.continuousWithinAt_iff.mp hc (f a) hf with ⟨r, hr, hball⟩
  let ε := min (r / 2) (b - a); have hε : 0 < ε := lt_min (half_pos hr) (sub_pos.mpr hab)
  have hb : a + ε ≤ b := by linarith [min_le_right (r / 2) (b - a)]
  have hdist := hball (x := a + ε) ⟨by linarith, hb⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
  rw [Real.dist_eq] at hdist; exact ⟨a + ε, by linarith, hb, by linarith [(abs_lt.mp hdist).1]⟩

private lemma exists_left_pos_cwa {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousWithinAt f (Set.Icc a b) b) (hf : 0 < f b) :
    ∃ x, a ≤ x ∧ x < b ∧ 0 < f x := by
  rcases Metric.continuousWithinAt_iff.mp hc (f b) hf with ⟨r, hr, hball⟩
  let ε := min (r / 2) (b - a); have hε : 0 < ε := lt_min (half_pos hr) (sub_pos.mpr hab)
  have ha : a ≤ b - ε := by linarith [min_le_right (r / 2) (b - a)]
  have hdist := hball (x := b - ε) ⟨ha, by linarith⟩ (by
    rw [Real.dist_eq, show b - ε - b = -ε by ring, abs_neg, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
  rw [Real.dist_eq] at hdist; exact ⟨b - ε, ha, by linarith, by linarith [(abs_lt.mp hdist).1]⟩

/-! ### Existence of Global Optima and Constraint Equality -/

/-- Existence of a global optimal solution $(\rho, P_{12}, P_{21}, P_{u1}, P_{u2})$ by compactness
of the feasible region. -/
theorem exists_isCoopP3Optimal {φInv φ1 φ2 ψ : ℝ → ℝ} {μ1 μ2 h1 h2 b c N Np PU1 PU2 : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hb : 0 ≤ b) (hc : 0 ≤ c) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ1_cont : ContinuousOn φ1 (Set.Ici 0))
    (hφ2_cont : ContinuousOn φ2 (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ1_mono : MonotoneOn φ1 (Set.Ici 0)) (hφ2_mono : MonotoneOn φ2 (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hφ1_0 : 0 ≤ φ1 0) (hφ1_PU1 : φ1 0 ≤ PU1) (hφ2_0 : 0 ≤ φ2 0) (hφ2_PU2 : φ2 0 ≤ PU2)
    (hψ_0 : 0 ≤ ψ 0) (hφInv_0 : 0 ≤ φInv (ψ 0)) :
    ∃ ρ P12 P21 Pu1 Pu2,
      IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  let B := Set.Icc (0 : ℝ) 1 ×ˢ
    (Set.Icc 0 PU1 ×ˢ (Set.Icc 0 PU2 ×ˢ (Set.Icc 0 PU1 ×ˢ Set.Icc 0 PU2)))
  let F := {x : ℝ × ℝ × ℝ × ℝ × ℝ |
    IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
  let pen (x : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    max (max (φ1 (macRate (c * x.2.2.1)) + x.2.1 + x.2.2.2.1 - PU1)
             (φ2 (macRate (b * x.2.1)) + x.2.2.1 + x.2.2.2.2 - PU2))
        (max (macRate (b * x.2.1) + macRate (c * x.2.2.1) -
                φInv (coopHarvestedPower ψ h1 h2 N x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
             (macRate (b * x.2.1) + macRate (c * x.2.2.1) - macRate ((1 - x.1) *
               coopSignalPower h1 h2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 / ((1 - x.1) * N + Np))))
  have hB_compact : IsCompact B :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hF_sub_B : F ⊆ B := by
    rintro ⟨ρ, P12, P21, Pu1, Pu2⟩ ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h35, h36, _, _⟩
    have h1n := hφ1_0.trans (hφ1_mono (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (macRate_nonneg (mul_nonneg hc hP21))) (macRate_nonneg (mul_nonneg hc hP21)))
    have h2n := hφ2_0.trans (hφ2_mono (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (macRate_nonneg (mul_nonneg hb hP12))) (macRate_nonneg (mul_nonneg hb hP12)))
    exact ⟨⟨hρ0, hρ1⟩, ⟨hP12, by linarith⟩, ⟨hP21, by linarith⟩, ⟨hPu1, by linarith⟩,
      ⟨hPu2, by linarith⟩⟩
  have hF_eq : F = B ∩ {x | pen x ≤ 0} := by
    ext ⟨ρ, P12, P21, Pu1, Pu2⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, pen, max_le_iff, sub_nonpos, F]
    exact ⟨fun hx ↦ ⟨hF_sub_B hx, ⟨⟨hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1⟩,
        ⟨hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2⟩⟩⟩,
      fun ⟨⟨⟨hρ0, hρ1⟩, ⟨hP12, _⟩, ⟨hP21, _⟩, ⟨hPu1, _⟩, ⟨hPu2, _⟩⟩, h⟩ ↦
        ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  have c_ρ : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.1) B := by fun_prop
  have c_P12 : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.1) B := by fun_prop
  have c_P21 : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) B := by fun_prop
  have c_Pu1 : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2.1) B := by fun_prop
  have c_Pu2 : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2.2) B := by fun_prop
  have c_R1 := continuousOn_macRate_Ici.comp (continuousOn_const.mul c_P12)
    (fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hb hx.2.1.1))
  have c_R2 := continuousOn_macRate_Ici.comp (continuousOn_const.mul c_P21)
    (fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hc hx.2.2.1.1))
  have hPin_B : Set.MapsTo (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      x.1 * (coopSignalPower h1 h2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 + N)) B (Set.Ici 0) :=
    fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hx.1.1 (add_nonneg
      (coopSignalPower_nonneg hh1 hh2 hx.2.1.1 hx.2.2.1.1 hx.2.2.2.1.1 hx.2.2.2.2.1) hN))
  have c_ψ := continuousOn_coopHarvestedPower hψ_cont c_ρ c_P12 c_P21 c_Pu1 c_Pu2 hPin_B
  have c_id : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ macRate ((1 - x.1) *
      coopSignalPower h1 h2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 / ((1 - x.1) * N + Np))) B :=
    continuousOn_macRate_Ici.comp (ContinuousOn.div
      ((continuousOn_const.sub c_ρ).mul (continuousOn_coopSignalPower c_P12 c_P21 c_Pu1 c_Pu2))
      (((continuousOn_const.sub c_ρ).mul continuousOn_const).add continuousOn_const)
      (fun _ hx ↦ ne_of_gt (by have := sub_nonneg.mpr hx.1.2; positivity)))
      (fun _ hx ↦ Set.mem_Ici.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.2)
        (coopSignalPower_nonneg hh1 hh2 hx.2.1.1 hx.2.2.1.1 hx.2.2.2.1.1 hx.2.2.2.2.1))
        (by have := sub_nonneg.mpr hx.1.2; positivity)))
  have c_pen : ContinuousOn pen B :=
    ((((hφ1_cont.comp c_R2 (fun _ hx ↦ Set.mem_Ici.mpr
        (macRate_nonneg (mul_nonneg hc hx.2.2.1.1)))).add c_P12).add c_Pu1).sub
        continuousOn_const).sup
      ((((hφ2_cont.comp c_R1 (fun _ hx ↦ Set.mem_Ici.mpr
        (macRate_nonneg (mul_nonneg hb hx.2.1.1)))).add c_P21).add c_Pu2).sub
        continuousOn_const) |>.sup
    (((c_R1.add c_R2).sub (hφInv_cont.comp c_ψ (fun x hx ↦ Set.mem_Ici.mpr (hψ_0.trans
      (hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hPin_B hx)) (hPin_B hx)))))).sup
      ((c_R1.add c_R2).sub c_id))
  have hF_closed : IsClosed F := by
    rw [hF_eq]; exact c_pen.preimage_isClosed_of_isClosed hB_compact.isClosed isClosed_Iic
  have c_obj : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      coopWeightedObj μ1 μ2 b c x.2.1 x.2.2.1) F := by
    rw [show (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ coopWeightedObj μ1 μ2 b c x.2.1 x.2.2.1) =
        fun x ↦ μ1 * macRate (b * x.2.1) + μ2 * macRate (c * x.2.2.1) from
      funext fun x ↦ coopWeightedObj_def _ _ _ _ _ _]
    exact ((continuousOn_const.mul c_R1).add (continuousOn_const.mul c_R2)).mono hF_sub_B
  rcases (hB_compact.of_isClosed_subset hF_closed hF_sub_B).exists_isMaxOn
      ⟨(0, 0, 0, 0, 0), isCoopP3Feasible_zero hφ1_PU1 hφ2_PU2 hφInv_0⟩ c_obj with
    ⟨⟨ρ, P12, P21, Pu1, Pu2⟩, hFeas, hMax⟩
  exact ⟨ρ, P12, P21, Pu1, Pu2, hFeas, fun _ _ _ _ _ hF ↦ @hMax (_, _, _, _, _) hF⟩

private lemma coop_exists_strict_p3_of_strict_dest {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hb : 0 < b) (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 < μ1)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ2_cont : ContinuousOn φ2 (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hP12 : 0 ≤ P12) (hP21 : 0 ≤ P21) (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (h35 : φ1 (macRate (c * P21)) + P12 + Pu1 ≤ PU1)
    (h36 : φ2 (macRate (b * P12)) + P21 + Pu2 ≤ PU2)
    (h37 : macRate (b * P12) + macRate (c * P21) <
      φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2))
    (h38 : macRate (b * P12) + macRate (c * P21) <
      macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np))) :
    ∃ P12' Pu1' Pu2',
      IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ P12' P21 Pu1' Pu2' ∧
      coopWeightedObj μ1 μ2 b c P12 P21 < coopWeightedObj μ1 μ2 b c P12' P21 := by
  let Pu1_d (δ : ℝ) := Pu1 - δ
  let Pu2_d (δ : ℝ) := Pu2 - (φ2 (macRate (b * (P12 + δ))) - φ2 (macRate (b * P12)))
  let S_d (δ : ℝ) :=
    coopSignalPower h1 h2 (P12 + δ) P21 (max 0 (Pu1_d δ)) (max 0 (Pu2_d δ))
  let Φ3 (δ : ℝ) := φInv (ψ (ρ * (S_d δ + N))) - (macRate (b * (P12 + δ)) + macRate (c * P21))
  let Φ4 (δ : ℝ) :=
    macRate ((1 - ρ) * S_d δ / ((1 - ρ) * N + Np)) - (macRate (b * (P12 + δ)) + macRate (c * P21))
  have hbP12 : Set.MapsTo (fun δ : ℝ ↦ b * (P12 + δ)) (Set.Ici 0) (Set.Ici 0) :=
    fun _ hδ ↦ Set.mem_Ici.mpr (mul_nonneg hb.le (by linarith [Set.mem_Ici.mp hδ]))
  have c_R1 := continuousOn_macRate_Ici.comp
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) hbP12
  have c_Φ1 : ContinuousOn Pu1_d (Set.Ici 0) := continuousOn_const.sub continuousOn_id
  have c_Φ2 : ContinuousOn Pu2_d (Set.Ici 0) := continuousOn_const.sub
    ((hφ2_cont.comp c_R1 (fun _ hδ ↦ Set.mem_Ici.mpr (macRate_nonneg (hbP12 hδ)))).sub
      continuousOn_const)
  have c_Sd : ContinuousOn S_d (Set.Ici 0) := continuousOn_coopSignalPower
    (continuous_const.add continuous_id).continuousOn continuousOn_const
    ((continuousOn_const (c := (0 : ℝ))).sup c_Φ1) ((continuousOn_const (c := (0 : ℝ))).sup c_Φ2)
  have hSd_nn : ∀ δ ∈ Set.Ici (0 : ℝ), 0 ≤ S_d δ := fun _ hδ ↦ coopSignalPower_nonneg hh1 hh2
    (by linarith [Set.mem_Ici.mp hδ]) hP21 (le_max_left 0 _) (le_max_left 0 _)
  have hPin : Set.MapsTo (fun δ : ℝ ↦ ρ * (S_d δ + N)) (Set.Ici 0) (Set.Ici 0) :=
    fun δ hδ ↦ Set.mem_Ici.mpr (mul_nonneg hρ0 (add_nonneg (hSd_nn δ hδ) hN))
  have c_Φ3 : ContinuousOn Φ3 (Set.Ici 0) := (hφInv_cont.comp (hψ_cont.comp
    (continuousOn_const.mul (c_Sd.add continuousOn_const)) hPin)
    (fun _ hδ ↦ Set.mem_Ici.mpr (hψ_nn _ (hPin hδ)))).sub (c_R1.add continuousOn_const)
  have hden : 0 < (1 - ρ) * N + Np := by have := sub_nonneg.mpr hρ1; positivity
  have c_Φ4 : ContinuousOn Φ4 (Set.Ici 0) := (continuousOn_macRate_Ici.comp
    ((continuousOn_const.mul c_Sd).div continuousOn_const (fun _ _ ↦ hden.ne'))
    (fun δ hδ ↦ Set.mem_Ici.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) (hSd_nn δ hδ))
      hden.le))).sub (c_R1.add continuousOn_const)
  have hSd_0 : S_d 0 = coopSignalPower h1 h2 P12 P21 Pu1 Pu2 := by
    dsimp [S_d, Pu1_d, Pu2_d]; simp [max_eq_right hPu1.le, max_eq_right hPu2.le]
  have hΦ0 : 0 < min (min (Pu1_d 0) (Pu2_d 0)) (min (Φ3 0) (Φ4 0)) := lt_min
    (lt_min (by simp [Pu1_d, hPu1]) (by simp [Pu2_d, hPu2]))
    (lt_min (by
        dsimp [Φ3]; rw [add_zero, hSd_0, ← coopHarvestedPower_def ψ h1 h2 N ρ P12 P21 Pu1 Pu2]
        linarith)
      (by dsimp [Φ4]; rw [add_zero, hSd_0]; linarith))
  rcases exists_right_pos_cwa zero_lt_one (((c_Φ1.inf c_Φ2).inf (c_Φ3.inf c_Φ4)).mono
      Set.Icc_subset_Ici_self 0 ⟨le_rfl, zero_le_one⟩) hΦ0 with ⟨δ, hδ, _, hΦδ⟩
  rcases lt_min_iff.mp hΦδ with ⟨h12, h34⟩
  rcases lt_min_iff.mp h12 with ⟨h1d, h2d⟩; rcases lt_min_iff.mp h34 with ⟨h3d, h4d⟩
  have hSd_δ : S_d δ = coopSignalPower h1 h2 (P12 + δ) P21 (Pu1_d δ) (Pu2_d δ) := by
    dsimp [S_d]; rw [max_eq_right h1d.le, max_eq_right h2d.le]
  refine ⟨P12 + δ, Pu1_d δ, Pu2_d δ, ⟨hρ0, hρ1, by linarith, hP21, h1d.le, h2d.le,
    by dsimp [Pu1_d]; linarith, by dsimp [Pu2_d]; linarith,
    by rw [coopHarvestedPower_def, ← hSd_δ]; dsimp [Φ3] at h3d; linarith,
    by rw [← hSd_δ]; dsimp [Φ4] at h4d; linarith⟩, ?_⟩
  rw [coopWeightedObj_def, coopWeightedObj_def]
  have hrate := (macRate_lt_macRate_iff (by linarith [mul_nonneg hb.le hP12])
    (by linarith [mul_nonneg hb.le hP12, mul_nonneg hb.le hδ.le])).mpr
    (mul_lt_mul_of_pos_left (by linarith : P12 < P12 + δ) hb)
  linarith [mul_lt_mul_of_pos_left hrate hμ1]

private lemma coop_false_of_signalPower_lt {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 Pu1' Pu2' : ℝ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hb : 0 < b) (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 < μ1)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ2_cont : ContinuousOn φ2 (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφInv_mono : StrictMonoOn φInv (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hP12 : 0 ≤ P12) (hP21 : 0 ≤ P21)
    (hPu1 : 0 ≤ Pu1) (hPu2 : 0 ≤ Pu2) (hPu1' : 0 < Pu1') (hPu2' : 0 < Pu2')
    (h35' : φ1 (macRate (c * P21)) + P12 + Pu1' ≤ PU1)
    (h36' : φ2 (macRate (b * P12)) + P21 + Pu2' ≤ PU2)
    (h37 : macRate (b * P12) + macRate (c * P21) ≤
      φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2))
    (h38 : macRate (b * P12) + macRate (c * P21) ≤
      macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)))
    (hS_lt : coopSignalPower h1 h2 P12 P21 Pu1 Pu2 <
      coopSignalPower h1 h2 P12 P21 Pu1' Pu2')
    (hMax : ∀ ρ' P12' P21' Pu1'' Pu2'',
      IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 ρ' P12' P21' Pu1'' Pu2'' →
      coopWeightedObj μ1 μ2 b c P12' P21' ≤ coopWeightedObj μ1 μ2 b c P12 P21) : False := by
  have hS0 := coopSignalPower_nonneg hh1 hh2 hP12 hP21 hPu1 hPu2
  have hPin0 : 0 ≤ ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) := by positivity
  have hPin_lt : ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) <
      ρ * (coopSignalPower h1 h2 P12 P21 Pu1' Pu2' + N) :=
    mul_lt_mul_of_pos_left (by linarith) hρ0
  have hψ_lt := hψ_mono (Set.mem_Ici.mpr hPin0) (Set.mem_Ici.mpr (hPin0.trans_lt hPin_lt).le)
    hPin_lt
  have h37' := h37.trans_lt (hφInv_mono (Set.mem_Ici.mpr (hψ_nn _ hPin0))
    (Set.mem_Ici.mpr (hψ_nn _ (hPin0.trans_lt hPin_lt).le)) hψ_lt)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hden : 0 < (1 - ρ) * N + Np := by positivity
  have hsnr0 : 0 ≤ (1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np) :=
    div_nonneg (mul_nonneg h1ρ.le hS0) hden.le
  have hsnr_lt := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hS_lt h1ρ) hden
  have h38' := h38.trans_lt ((macRate_lt_macRate_iff (by linarith)
    (by linarith [hsnr0.trans_lt hsnr_lt])).mpr hsnr_lt)
  rcases coop_exists_strict_p3_of_strict_dest hh1 hh2 hb hN hNp hμ1 hφInv_cont hφ2_cont hψ_cont
    hψ_nn hρ0.le hρ1.le hP12 hP21 hPu1' hPu2' h35' h36' h37' h38' with ⟨P12', Pu1'', Pu2'', hF, hO⟩
  exact not_le_of_gt hO (hMax ρ P12' P21 Pu1'' Pu2'' hF)

private lemma coopSignalPower_swap (h1 h2 P12 P21 Pu1 Pu2 : ℝ) :
    coopSignalPower h2 h1 P21 P12 Pu2 Pu1 = coopSignalPower h1 h2 P12 P21 Pu1 Pu2 := by
  rw [coopSignalPower_def, coopSignalPower_def, mul_comm Pu2 Pu1]; ring

private lemma isCoopP3Optimal_swap_iff {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ} :
    IsCoopP3Optimal φInv φ2 φ1 ψ μ2 μ1 h2 h1 c b N Np PU2 PU1 ρ P21 P12 Pu2 Pu1 ↔
      IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  have hFeas : ∀ r p12 p21 pu1 pu2,
      IsCoopP3Feasible φInv φ2 φ1 ψ h2 h1 c b N Np PU2 PU1 r p21 p12 pu2 pu1 ↔
        IsCoopP3Feasible φInv φ1 φ2 ψ h1 h2 b c N Np PU1 PU2 r p12 p21 pu1 pu2 := by
    intro r p12 p21 pu1 pu2
    simp only [isCoopP3Feasible_iff, coopHarvestedPower_def,
      coopSignalPower_swap h1 h2 p12 p21 pu1 pu2, add_comm (macRate (c * p21)) (macRate (b * p12))]
    tauto
  simp only [isCoopP3Optimal_iff, hFeas]
  refine and_congr_right fun _ ↦ ⟨fun hMax r p12 p21 pu1 pu2 hF ↦ ?_,
    fun hMax r p21 p12 pu2 pu1 hF ↦ ?_⟩
  · have h := hMax r p21 p12 pu2 pu1 hF
    rw [coopWeightedObj_def, coopWeightedObj_def] at h ⊢; linarith
  · have h := hMax r p12 p21 pu1 pu2 hF
    rw [coopWeightedObj_def, coopWeightedObj_def] at h ⊢; linarith

private lemma coopP3_optimal_rho_mem_Ioo_of_mu1_pos {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hb : 0 < b) (hc : 0 < c)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 < μ1)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ2_cont : ContinuousOn φ2 (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφInv_mono : StrictMonoOn φInv (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    0 < ρ ∧ ρ < 1 := by
  rcases hOpt with ⟨⟨hρ0, hρ1, hP12, hP21, _, _, h35, h36, h37, h38⟩, hMax⟩
  have hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x := fun x hx ↦ by
    have hle := hψ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    rwa [hψ0] at hle
  have h_not_zero : ¬ (P12 = 0 ∧ P21 = 0) := by
    rintro ⟨rfl, rfl⟩
    have hS0 := coopSignalPower_pos_of_Pu_pos hh1 hh2 le_rfl le_rfl hPu1 hPu2
    have hPin_pos : 0 < (1 / 2 : ℝ) * (coopSignalPower h1 h2 0 0 Pu1 Pu2 + N) := by positivity
    have hψ_pos : 0 < coopHarvestedPower ψ h1 h2 N (1 / 2) 0 0 Pu1 Pu2 := by
      have hlt := hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hPin_pos.le) hPin_pos
      rwa [hψ0] at hlt
    have h37' : macRate (b * 0) + macRate (c * 0) <
        φInv (coopHarvestedPower ψ h1 h2 N (1 / 2) 0 0 Pu1 Pu2) := by
      simp only [mul_zero, macRate_zero, add_zero]
      have hlt := hφInv_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hψ_pos.le) hψ_pos
      rwa [hφInv0] at hlt
    have h38' : macRate (b * 0) + macRate (c * 0) < macRate ((1 - (1 / 2 : ℝ)) *
        coopSignalPower h1 h2 0 0 Pu1 Pu2 / ((1 - (1 / 2 : ℝ)) * N + Np)) := by
      simp only [mul_zero, macRate_zero, add_zero]; exact macRate_pos (by positivity)
    rcases coop_exists_strict_p3_of_strict_dest hh1.le hh2.le hb hN hNp hμ1 hφInv_cont hφ2_cont
      hψ_cont hψ_nn (by norm_num) (by norm_num) le_rfl le_rfl hPu1 hPu2 h35 h36 h37' h38' with
      ⟨P12', Pu1', Pu2', hFeas', hObj'⟩
    exact not_le_of_gt hObj' (hMax (1 / 2) P12' 0 Pu1' Pu2' hFeas')
  have hR1 := macRate_nonneg (mul_nonneg hb.le hP12)
  have hR2 := macRate_nonneg (mul_nonneg hc.le hP21)
  have h_absurd : macRate (b * P12) + macRate (c * P21) ≤ 0 → False := fun hsum ↦ h_not_zero
    ⟨(mul_eq_zero.mp (macRate_eq_zero_of_nonneg (mul_nonneg hb.le hP12)
      (le_antisymm (by linarith) hR1))).resolve_left hb.ne',
     (mul_eq_zero.mp (macRate_eq_zero_of_nonneg (mul_nonneg hc.le hP21)
      (le_antisymm (by linarith) hR2))).resolve_left hc.ne'⟩
  constructor
  · by_contra hρ_le
    rw [le_antisymm (not_lt.mp hρ_le) hρ0, coopHarvestedPower_rho_zero, hψ0, hφInv0] at h37
    exact h_absurd h37
  · by_contra hρ_ge
    rw [le_antisymm hρ1 (not_lt.mp hρ_ge), sub_self, zero_mul, zero_div, macRate_zero] at h38
    exact h_absurd h38

/-- At any global optimal cooperative allocation with non-trivial weights ($\mu_1 \ge 0$,
$\mu_1 + \mu_2 > 0$) and positive cooperation powers $P_{u1}, P_{u2} > 0$, the power-splitting
factor satisfies $0 < \rho < 1$. -/
theorem coopP3_optimal_rho_mem_Ioo {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hb : 0 < b) (hc : 0 < c)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 ≤ μ1) (hμ : 0 < μ1 + μ2)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ1_cont : ContinuousOn φ1 (Set.Ici 0))
    (hφ2_cont : ContinuousOn φ2 (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    0 < ρ ∧ ρ < 1 := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμ1_pos
  · exact coopP3_optimal_rho_mem_Ioo_of_mu1_pos hh2 hh1 hc hb hN hNp (by linarith)
      hφInv_cont hφ1_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hPu2 hPu1
      (isCoopP3Optimal_swap_iff.mpr hOpt)
  · exact coopP3_optimal_rho_mem_Ioo_of_mu1_pos hh1 hh2 hb hc hN hNp hμ1_pos
      hφInv_cont hφ2_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hPu1 hPu2 hOpt

private lemma coopP3_optimal_constraints_eq_of_mu1_pos {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hb : 0 < b) (hc : 0 < c)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 < μ1)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ2_cont : ContinuousOn φ2 (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφInv_mono : StrictMonoOn φInv (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    φ1 (macRate (c * P21)) + P12 + Pu1 = PU1 ∧
    φ2 (macRate (b * P12)) + P21 + Pu2 = PU2 ∧
    macRate (b * P12) + macRate (c * P21) =
      φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
    macRate (b * P12) + macRate (c * P21) =
      macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) := by
  have ⟨hρ_pos, hρ_lt_one⟩ := coopP3_optimal_rho_mem_Ioo_of_mu1_pos hh1 hh2 hb hc hN hNp hμ1
    hφInv_cont hφ2_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hPu1 hPu2 hOpt
  rcases hOpt with ⟨⟨hρ0, hρ1, hP12, hP21, _, _, h35, h36, h37, h38⟩, hMax⟩
  have hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x := fun x hx ↦ by
    have hle := hψ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    rwa [hψ0] at hle
  have hS_pos := coopSignalPower_pos_of_Pu_pos hh1 hh2 hP12 hP21 hPu1 hPu2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne; let Pu1' := PU1 - φ1 (macRate (c * P21)) - P12
    have hlt : Pu1 < Pu1' := by dsimp [Pu1']; linarith [lt_of_le_of_ne h35 hne]
    exact coop_false_of_signalPower_lt hh1.le hh2.le hb hN hNp hμ1 hφInv_cont hφ2_cont hψ_cont
      hφInv_mono hψ_mono hψ_nn hρ_pos hρ_lt_one hP12 hP21 hPu1.le hPu2.le (hPu1.trans hlt)
      hPu2 (by dsimp [Pu1']; linarith) h36 h37 h38
      (coopSignalPower_lt_of_Pu1_lt hh1 hh2.le hPu2.le hlt) hMax
  · by_contra hne; let Pu2' := PU2 - φ2 (macRate (b * P12)) - P21
    have hlt : Pu2 < Pu2' := by dsimp [Pu2']; linarith [lt_of_le_of_ne h36 hne]
    exact coop_false_of_signalPower_lt hh1.le hh2.le hb hN hNp hμ1 hφInv_cont hφ2_cont hψ_cont
      hφInv_mono hψ_mono hψ_nn hρ_pos hρ_lt_one hP12 hP21 hPu1.le hPu2.le hPu1
      (hPu2.trans hlt) h35 (by dsimp [Pu2']; linarith) h37 h38
      (coopSignalPower_lt_of_Pu2_lt hh1.le hh2 hPu1.le hlt) hMax
  · by_contra hne
    have hPin : Set.MapsTo (fun ρ' : ℝ ↦ ρ' * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N))
        (Set.Ici 0) (Set.Ici 0) :=
      fun _ hρ' ↦ Set.mem_Ici.mpr (mul_nonneg (Set.mem_Ici.mp hρ') (by linarith))
    have c_Ψ : ContinuousOn (fun ρ' : ℝ ↦ φInv (coopHarvestedPower ψ h1 h2 N ρ' P12 P21 Pu1 Pu2) -
        (macRate (b * P12) + macRate (c * P21))) (Set.Ici 0) :=
      (hφInv_cont.comp (continuousOn_coopHarvestedPower hψ_cont continuousOn_id continuousOn_const
        continuousOn_const continuousOn_const continuousOn_const hPin)
        (fun _ hρ' ↦ Set.mem_Ici.mpr (hψ_nn _ (hPin hρ')))).sub continuousOn_const
    rcases exists_left_pos_cwa hρ_pos ((c_Ψ.mono Set.Icc_subset_Ici_self) ρ ⟨hρ0, le_rfl⟩)
        (sub_pos.mpr (lt_of_le_of_ne h37 hne)) with ⟨ρ', hρ'0, hρ'_lt, hΨ'⟩
    have h38' : macRate (b * P12) + macRate (c * P21) <
        macRate ((1 - ρ') * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ') * N + Np)) := by
      rw [← swiptIdRate_def] at h38 ⊢
      exact h38.trans_lt (swiptIdRate_lt_of_rho_lt hS_pos hN hNp hρ1 hρ'_lt)
    rcases coop_exists_strict_p3_of_strict_dest hh1.le hh2.le hb hN hNp hμ1 hφInv_cont hφ2_cont
      hψ_cont hψ_nn hρ'0 (hρ'_lt.le.trans hρ1) hP12 hP21 hPu1 hPu2 h35 h36
      (sub_pos.mp hΨ') h38' with ⟨P12', Pu1', Pu2', hFeas', hObj'⟩
    exact not_le_of_gt hObj' (hMax ρ' P12' P21 Pu1' Pu2' hFeas')
  · by_contra hne
    have c_Ψ : ContinuousOn (fun ρ' : ℝ ↦
        swiptIdRate (coopSignalPower h1 h2 P12 P21 Pu1 Pu2) N Np ρ' -
          (macRate (b * P12) + macRate (c * P21))) (Set.Icc 0 1) :=
      (continuousOn_swiptIdRate_Icc hS_pos.le hN hNp).sub continuousOn_const
    rw [← swiptIdRate_def] at h38 hne
    rcases exists_right_pos_cwa hρ_lt_one ((c_Ψ.mono (Set.Icc_subset_Icc_left hρ0))
        ρ ⟨le_rfl, hρ1⟩) (sub_pos.mpr (lt_of_le_of_ne h38 hne)) with ⟨ρ', hρ_lt, hρ'1, hΨ'⟩
    have hPin0 : 0 ≤ ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) := by positivity
    have hPin_lt := mul_lt_mul_of_pos_right hρ_lt (by linarith : 0 <
      coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)
    have hψ_lt := hψ_mono (Set.mem_Ici.mpr hPin0) (Set.mem_Ici.mpr (hPin0.trans_lt hPin_lt).le)
      hPin_lt
    have h37' := h37.trans_lt (hφInv_mono (Set.mem_Ici.mpr (hψ_nn _ hPin0))
      (Set.mem_Ici.mpr (hψ_nn _ (hPin0.trans_lt hPin_lt).le)) hψ_lt)
    rw [swiptIdRate_def] at hΨ'
    rcases coop_exists_strict_p3_of_strict_dest hh1.le hh2.le hb hN hNp hμ1 hφInv_cont hφ2_cont
      hψ_cont hψ_nn (hρ0.trans hρ_lt.le) hρ'1 hP12 hP21 hPu1 hPu2 h35 h36 h37'
      (sub_pos.mp hΨ') with ⟨P12', Pu1', Pu2', hFeas', hObj'⟩
    exact not_le_of_gt hObj' (hMax ρ' P12' P21 Pu1' Pu2' hFeas')

/-- In any global optimal cooperative allocation with non-trivial weights ($\mu_1 \ge 0$,
$\mu_1 + \mu_2 > 0$) and active cooperation powers $P_{u1}, P_{u2} > 0$, both user power budgets,
the harvested-energy decoding-cost constraint, and the destination information-decoding sum-rate
constraint all hold with equality. -/
theorem coopP3_optimal_constraints_eq {φInv φ1 φ2 ψ : ℝ → ℝ}
    {μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hb : 0 < b) (hc : 0 < c)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hμ1 : 0 ≤ μ1) (hμ : 0 < μ1 + μ2)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hφ1_cont : ContinuousOn φ1 (Set.Ici 0))
    (hφ2_cont : ContinuousOn φ2 (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP3Optimal φInv φ1 φ2 ψ μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    φ1 (macRate (c * P21)) + P12 + Pu1 = PU1 ∧
    φ2 (macRate (b * P12)) + P21 + Pu2 = PU2 ∧
    macRate (b * P12) + macRate (c * P21) =
      φInv (coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
    macRate (b * P12) + macRate (c * P21) =
      macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμ1_pos
  · rcases coopP3_optimal_constraints_eq_of_mu1_pos hh2 hh1 hc hb hN hNp (by linarith)
      hφInv_cont hφ1_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hPu2 hPu1
      (isCoopP3Optimal_swap_iff.mpr hOpt) with ⟨hE2, hE1, hE3, hE4⟩
    have hHP : coopHarvestedPower ψ h2 h1 N ρ P21 P12 Pu2 Pu1 =
        coopHarvestedPower ψ h1 h2 N ρ P12 P21 Pu1 Pu2 := by
      simp only [coopHarvestedPower_def, coopSignalPower_swap]
    rw [hHP] at hE3
    rw [coopSignalPower_swap] at hE4
    exact ⟨hE1, hE2, by linarith, by linarith⟩
  · exact coopP3_optimal_constraints_eq_of_mu1_pos hh1 hh2 hb hc hN hNp hμ1_pos
      hφInv_cont hφ2_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hPu1 hPu2 hOpt

end Papers.arxiv_2111_06444
