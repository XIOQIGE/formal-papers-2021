module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2104_02983.Model
public import Papers.arxiv_2104_02983.Scalarization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Optimal First-Stage Fire Allocation in the Mixed NCW Lanchester Model

Formalization under standard Lean axioms of the first-stage fire-allocation optimality theory
for the mixed Network-Centric Warfare (NCW) Lanchester combat model from
`BvsARN.tex` (Sections 2.2 and 3):

- `cumFire`: cumulative Blue firepower integral `X(t) = \int_0^t B(s)\,ds`, continuity,
  fundamental theorem of calculus derivative, nonnegativity, and agreement with `pureCumFire`.
- `R_eq_sub_cumFire`, `N_eq_sub_cumFire`, `A_eq_sub_cumFire`: linear state identities expressing
  `R(t)`, `N(t)`, and `A(t)` in terms of `X(t)`.
- `reducedC1`, `reducedC2`, `reducedC3`, `hasDerivAt_B_eq_quadratic`, `sq_B_eq_cubic`,
  `B_eq_sqrt_cubic`: reduced second-order ODE coefficients, quadratic ODE reduction, and cubic
  first-integral energy identity.
- `isEfficient_biobjCost_admissible`, `isMinOn_weightedObj_admissible`: bridge between
  admissible simplex allocations, Pareto efficiency, and weighted-sum scalarization.
- `isOptimalThreatAllocation_maximizes_B`, `optimalAllocation_maximizes_B`,
  `optimalAllocation_pureTraj_maximizes_B`, `maximizes_B_of_threatRateR_ge`,
  `maximizes_B_of_threatRateN_ge`, `maximizes_B_of_threatRateA_ge`,
  `exists_optimalFirstStage_maximizes_B`, `CombatEngagement.optimalAllocation_maximizes_B`,
  `isOptimalThreatAllocation_strictly_maximizes_B`, `optimalAllocation_strictly_maximizes_B`,
  `CombatEngagement.optimalAllocation_strictly_maximizes_B`: first-stage optimality and strict
  dominance of concentrating firepower on the highest-threatening-rate Red entity.
- `B_const_of_R_eq_zero_A_eq_zero`: steady Blue force strength once both `R` and `A` are
  eliminated.

## Main declarations

- `Papers.arxiv_2104_02983.cumFire`, `Papers.arxiv_2104_02983.cumFire_pureTraj`
- `Papers.arxiv_2104_02983.R_eq_sub_cumFire`, `Papers.arxiv_2104_02983.N_eq_sub_cumFire`,
  `Papers.arxiv_2104_02983.A_eq_sub_cumFire`
- `Papers.arxiv_2104_02983.reducedC1`, `Papers.arxiv_2104_02983.reducedC2`,
  `Papers.arxiv_2104_02983.reducedC3`,
  `Papers.arxiv_2104_02983.hasDerivAt_B_eq_quadratic`,
  `Papers.arxiv_2104_02983.sq_B_eq_cubic`, `Papers.arxiv_2104_02983.B_eq_sqrt_cubic`
- `Papers.arxiv_2104_02983.isEfficient_biobjCost_admissible`,
  `Papers.arxiv_2104_02983.isMinOn_weightedObj_admissible`
- `Papers.arxiv_2104_02983.isOptimalThreatAllocation_maximizes_B`,
  `Papers.arxiv_2104_02983.optimalAllocation_maximizes_B`,
  `Papers.arxiv_2104_02983.optimalAllocation_pureTraj_maximizes_B`,
  `Papers.arxiv_2104_02983.exists_optimalFirstStage_maximizes_B`,
  `Papers.arxiv_2104_02983.CombatEngagement.optimalAllocation_maximizes_B`,
  `Papers.arxiv_2104_02983.isOptimalThreatAllocation_strictly_maximizes_B`,
  `Papers.arxiv_2104_02983.optimalAllocation_strictly_maximizes_B`,
  `Papers.arxiv_2104_02983.CombatEngagement.optimalAllocation_strictly_maximizes_B`
- `Papers.arxiv_2104_02983.B_const_of_R_eq_zero_A_eq_zero`

## Source correspondence

- `BvsARN.tex`, Section 2.2: cumulative firepower transformation,
  reduced quadratic differential equation, cubic energy first integral, bi-objective weighted-sum
  scalarization, first-stage optimality theorem, and post-elimination steady-force remark.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

/-! ### Cumulative Firepower Integral -/

/-- Cumulative Blue firepower integral `X(t) = \int_0^t B(s)\, ds`. -/
noncomputable def cumFire (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, B s

theorem cumFire_def (B : ℝ → ℝ) (t : ℝ) : cumFire B t = ∫ s in (0 : ℝ)..t, B s := rfl

@[grind =]
theorem cumFire_apply (B : ℝ → ℝ) (t : ℝ) : cumFire B t = ∫ s in (0 : ℝ)..t, B s := rfl

/-- Initial value `cumFire B 0 = 0`. -/
@[simp]
theorem cumFire_zero (B : ℝ → ℝ) : cumFire B 0 = 0 := by
  rw [cumFire_def, intervalIntegral.integral_same]

/-- Continuity of `cumFire B` on `[0, T]` whenever `B` is continuous on `[0, T]`. -/
theorem continuousOn_cumFire {B : ℝ → ℝ} {T : ℝ} (hB : ContinuousOn B (Set.Icc 0 T)) :
    ContinuousOn (cumFire B) (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have hu : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
    change ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, B s) (Set.Icc 0 T)
    rw [← hu]
    exact intervalIntegral.continuousOn_primitive_interval (hu ▸ hB.integrableOn_Icc)
  · rw [Set.Icc_eq_empty hT]
    exact continuousOn_empty _

/-- Fundamental theorem of calculus for `cumFire B`: `X'(t) = B(t)` for every `t \in (0, T)`. -/
theorem hasDerivAt_cumFire {B : ℝ → ℝ} {T t : ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (cumFire B) (B t) t := by
  change HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, B x) (B t) t
  exact intervalIntegral.integral_hasDerivAt_right
    ((hB.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hB.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((hB t (Set.Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- Nonnegativity of `cumFire B t` for `0 \le t` when `B` is nonnegative on `[0, t]`. -/
theorem cumFire_nonneg {B : ℝ → ℝ} {t : ℝ}
    (hB : ∀ s ∈ Set.Icc 0 t, 0 ≤ B s) (ht : 0 ≤ t) :
    0 ≤ cumFire B t :=
  intervalIntegral.integral_nonneg ht hB

/-- Identification of `cumFire (pureTrajB ...)` with `pureCumFire` for any fire allocation and
time `t : \mathbb{R}` (in particular, on pure-strategy trajectories with `N_0 \ne 0` and
`\pi_1 \pi_2 = 0`). -/
theorem cumFire_pureTraj (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    cumFire (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) t =
      pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t := by
  rw [cumFire_def]
  have hderiv := hasDerivAt_pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  have hcont : Continuous (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π s).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 t), pureCumFire_zero, sub_zero]

/-! ### Linear State Identities -/

private lemma state_eq_mul_cumFire_add {B F : ℝ → ℝ} {T t c F₀ : ℝ}
    (hF₀ : F 0 = F₀) (hBc : ContinuousOn B (Set.Icc 0 T)) (hFc : ContinuousOn F (Set.Icc 0 T))
    (hFd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt F (c * B s) s) (ht : t ∈ Set.Icc 0 T) :
    F t = c * cumFire B t + F₀ := by
  have hsubIcc : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hFc.mono hsubIcc) (fun s hs ↦ hFd s (Set.Ioo_subset_Ioo_right ht.2 hs))
    ((continuousOn_const.mul (hBc.mono hsubIcc)).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_const_mul, ← cumFire_def, hF₀] at hftc
  linarith

/-- Linear state identity `R(t) = -\pi_1 \beta_R X(t) + R_0` on `[0, T]`. -/
theorem R_eq_sub_cumFire {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = -π 0 * βR * cumFire B t + R₀ :=
  state_eq_mul_cumFire_add htraj.2.1 htraj.2.2.2.2.1 htraj.2.2.2.2.2.1
    htraj.2.2.2.2.2.2.2.2.2.1 ht

/-- Linear state identity `N(t) = -\pi_2 \beta_N X(t) + N_0` on `[0, T]`. -/
theorem N_eq_sub_cumFire {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    N t = -π 1 * βN * cumFire B t + N₀ :=
  state_eq_mul_cumFire_add htraj.2.2.1 htraj.2.2.2.2.1 htraj.2.2.2.2.2.2.1
    htraj.2.2.2.2.2.2.2.2.2.2.1 ht

/-- Linear state identity `A(t) = -\pi_3 \beta_A X(t) + A_0` on `[0, T]`. -/
theorem A_eq_sub_cumFire {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    A t = -π 2 * βA * cumFire B t + A₀ :=
  state_eq_mul_cumFire_add htraj.2.2.2.1 htraj.2.2.2.2.1 htraj.2.2.2.2.2.2.2.1
    htraj.2.2.2.2.2.2.2.2.2.2.2 ht

/-! ### Reduced Coefficients, Second-Order ODE, and Cubic Energy Identity -/

/-- Quadratic coefficient `C_1(\pi) = \pi_1 \pi_2 \beta_R \beta_N (\alpha_c - \alpha_d) / N_0`
in the reduced cumulative-fire ODE. -/
noncomputable def reducedC1 (βR βN αc αd N₀ : ℝ) (π : Fin 3 → ℝ) : ℝ :=
  π 0 * π 1 * βR * βN * (αc - αd) / N₀

theorem reducedC1_def (βR βN αc αd N₀ : ℝ) (π : Fin 3 → ℝ) :
    reducedC1 βR βN αc αd N₀ π = π 0 * π 1 * βR * βN * (αc - αd) / N₀ := rfl

@[simp, grind =]
theorem reducedC1_apply (βR βN αc αd N₀ : ℝ) (π : Fin 3 → ℝ) :
    reducedC1 βR βN αc αd N₀ π = π 0 * π 1 * βR * βN * (αc - αd) / N₀ := rfl

/-- Linear coefficient
`C_2(\pi) = (\pi_2 \beta_N (\alpha_c - \alpha_d) R_0 + \pi_1 \beta_R \alpha_c N_0) / N_0 +`
`\gamma_A \pi_3 \beta_A` in the reduced cumulative-fire ODE. -/
noncomputable def reducedC2 (βR βN βA αc αd γA R₀ N₀ : ℝ) (π : Fin 3 → ℝ) : ℝ :=
  (π 1 * βN * (αc - αd) * R₀ + π 0 * βR * αc * N₀) / N₀ + γA * π 2 * βA

theorem reducedC2_def (βR βN βA αc αd γA R₀ N₀ : ℝ) (π : Fin 3 → ℝ) :
    reducedC2 βR βN βA αc αd γA R₀ N₀ π =
      (π 1 * βN * (αc - αd) * R₀ + π 0 * βR * αc * N₀) / N₀ + γA * π 2 * βA := rfl

@[simp, grind =]
theorem reducedC2_apply (βR βN βA αc αd γA R₀ N₀ : ℝ) (π : Fin 3 → ℝ) :
    reducedC2 βR βN βA αc αd γA R₀ N₀ π =
      (π 1 * βN * (αc - αd) * R₀ + π 0 * βR * αc * N₀) / N₀ + γA * π 2 * βA := rfl

/-- Constant coefficient `C_3 = \alpha_c R_0 + \gamma_A A_0` in the reduced cumulative-fire
ODE. -/
def reducedC3 (αc γA R₀ A₀ : ℝ) : ℝ :=
  αc * R₀ + γA * A₀

theorem reducedC3_def (αc γA R₀ A₀ : ℝ) : reducedC3 αc γA R₀ A₀ = αc * R₀ + γA * A₀ := rfl

@[simp, grind =]
theorem reducedC3_apply (αc γA R₀ A₀ : ℝ) : reducedC3 αc γA R₀ A₀ = αc * R₀ + γA * A₀ := rfl

/-- Factorization of `reducedC1` in terms of `quadCouplingCoeff`. -/
theorem reducedC1_eq_quadCouplingCoeff (βR βN αc αd N₀ : ℝ) (π : Fin 3 → ℝ) :
    reducedC1 βR βN αc αd N₀ π = quadCouplingCoeff βR βN αc αd N₀ * π 0 * π 1 := by
  simp only [reducedC1_apply, quadCouplingCoeff_apply]
  ring

/-- Nonnegativity of `reducedC1` for admissible allocations under standard parameter signs. -/
theorem reducedC1_nonneg {βR βN αc αd N₀ : ℝ} {π : Fin 3 → ℝ}
    (hβR : 0 ≤ βR) (hβN : 0 ≤ βN) (hα : αd ≤ αc) (hN₀ : 0 ≤ N₀)
    (hπ : π ∈ admissibleAllocations) :
    0 ≤ reducedC1 βR βN αc αd N₀ π := by
  have hπ01 := (mem_admissibleAllocations_iff.mp hπ).1
  rw [reducedC1_eq_quadCouplingCoeff]
  exact mul_nonneg (mul_nonneg (quadCouplingCoeff_nonneg hβR hβN hα hN₀) (hπ01 0).1) (hπ01 1).1

/-- Vanishing of `reducedC1` whenever `\pi_1 \pi_2 = 0`. -/
theorem reducedC1_eq_zero_of_prod_zero (βR βN αc αd N₀ : ℝ) {π : Fin 3 → ℝ}
    (hπ : π 0 * π 1 = 0) :
    reducedC1 βR βN αc αd N₀ π = 0 := by
  simp only [reducedC1_apply, hπ, zero_mul, zero_div]

/-- Expression of `reducedC2` as the threatening-rate inner product
`b_1 \pi_1 + b_2 \pi_2 + b_3 \pi_3` when `N_0 \ne 0`. -/
theorem reducedC2_eq_threatRates (βR βN βA αc αd γA R₀ N₀ : ℝ) (hN₀ : N₀ ≠ 0)
    (π : Fin 3 → ℝ) :
    reducedC2 βR βN βA αc αd γA R₀ N₀ π =
      threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 + threatRateA γA βA * π 2 := by
  simp only [reducedC2_apply, threatRateR_def, threatRateN_def, threatRateA_def]
  field_simp
  ring

/-- Nonnegativity of `reducedC2` for admissible allocations under standard parameter signs. -/
theorem reducedC2_nonneg {βR βN βA αc αd γA R₀ N₀ : ℝ} {π : Fin 3 → ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 ≤ N₀)
    (hπ : π ∈ admissibleAllocations) :
    0 ≤ reducedC2 βR βN βA αc αd γA R₀ N₀ π := by
  have hπ01 := (mem_admissibleAllocations_iff.mp hπ).1
  rw [reducedC2_apply]
  have h1 : 0 ≤ π 1 * βN * (αc - αd) * R₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hπ01 1).1 hβN) (sub_nonneg.mpr hα)) hR₀
  have h2 : 0 ≤ π 0 * βR * αc * N₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hπ01 0).1 hβR) hαc) hN₀
  have h3 : 0 ≤ γA * π 2 * βA :=
    mul_nonneg (mul_nonneg hγA (hπ01 2).1) hβA
  exact add_nonneg (div_nonneg (add_nonneg h1 h2) hN₀) h3

/-- Nonnegativity of `reducedC3` under nonnegative initial strengths and attrition rates. -/
theorem reducedC3_nonneg {αc γA R₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hA₀ : 0 ≤ A₀) :
    0 ≤ reducedC3 αc γA R₀ A₀ :=
  add_nonneg (mul_nonneg hαc hR₀) (mul_nonneg hγA hA₀)

/-- Optimal threat allocations maximize `reducedC2` over all admissible allocations when
`N_0 \ne 0`. -/
theorem reducedC2_le_of_isOptimalThreatAllocation {βR βN βA αc αd γA R₀ N₀ : ℝ}
    (hN₀ : N₀ ≠ 0) {πStar π : Fin 3 → ℝ}
    (hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) πStar)
    (hπ : π ∈ admissibleAllocations) :
    reducedC2 βR βN βA αc αd γA R₀ N₀ π ≤ reducedC2 βR βN βA αc αd γA R₀ N₀ πStar := by
  rw [reducedC2_eq_threatRates _ _ _ _ _ _ _ _ hN₀ π,
    reducedC2_eq_threatRates _ _ _ _ _ _ _ _ hN₀ πStar]
  exact hopt.threat_dot_ge hπ

/-- Reduced second-order ODE identity `B'(t) = -C_1 X(t)^2 + C_2 X(t) - C_3` on `(0, T)` for any
mixed NCW trajectory with `N_0 \ne 0`. -/
theorem hasDerivAt_B_eq_quadratic {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hN₀ : N₀ ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt B
      (-reducedC1 βR βN αc αd N₀ π * (cumFire B t) ^ 2 +
        reducedC2 βR βN βA αc αd γA R₀ N₀ π * cumFire B t -
        reducedC3 αc γA R₀ A₀) t := by
  have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hR := R_eq_sub_cumFire htraj ht_icc
  have hN := N_eq_sub_cumFire htraj ht_icc
  have hA := A_eq_sub_cumFire htraj ht_icc
  convert htraj.2.2.2.2.2.2.2.2.1 t ht using 1
  rw [hR, hN, hA]
  simp only [attritionFunc_def, reducedC1_apply, reducedC2_apply, reducedC3_apply]
  field_simp
  ring

/-- Cubic energy first-integral identity
`B(t)^2 = -\frac{2}{3} C_1 X(t)^3 + C_2 X(t)^2 - 2 C_3 X(t) + B_0^2` on `[0, T]` for any mixed
NCW trajectory with `N_0 \ne 0`. -/
theorem sq_B_eq_cubic {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hN₀ : N₀ ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    B t ^ 2 =
      -(2 / 3 : ℝ) * reducedC1 βR βN αc αd N₀ π * (cumFire B t) ^ 3 +
        reducedC2 βR βN βA αc αd γA R₀ N₀ π * (cumFire B t) ^ 2 -
        2 * reducedC3 αc γA R₀ A₀ * cumFire B t + B₀ ^ 2 := by
  let C₁ := reducedC1 βR βN αc αd N₀ π
  let C₂ := reducedC2 βR βN βA αc αd γA R₀ N₀ π
  let C₃ := reducedC3 αc γA R₀ A₀
  let X := cumFire B
  let E : ℝ → ℝ := fun s ↦
    B s ^ 2 - (-(2 / 3 : ℝ) * C₁ * X s ^ 3 + C₂ * X s ^ 2 - 2 * C₃ * X s + B₀ ^ 2)
  have hBc : ContinuousOn B (Set.Icc 0 T) := htraj.2.2.2.2.1
  have hXc : ContinuousOn X (Set.Icc 0 T) := continuousOn_cumFire hBc
  have hEc : ContinuousOn E (Set.Icc 0 T) := by
    refine (hBc.pow 2).sub ?_
    exact (((((continuousOn_const.mul (hXc.pow 3)).add
      (continuousOn_const.mul (hXc.pow 2))).sub
      (continuousOn_const.mul hXc)).add continuousOn_const))
  have hEd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt E 0 s := by
    intro s hs
    have hBd := hasDerivAt_B_eq_quadratic htraj hN₀ hs
    have hXd : HasDerivAt X (B s) s := hasDerivAt_cumFire hBc hs
    have hB2 : HasDerivAt (fun u ↦ B u ^ 2)
        (2 * B s ^ (2 - 1) * (-C₁ * X s ^ 2 + C₂ * X s - C₃)) s :=
      hBd.pow 2
    have hpoly : HasDerivAt
        (fun u ↦ -(2 / 3 : ℝ) * C₁ * X u ^ 3 + C₂ * X u ^ 2 - 2 * C₃ * X u + B₀ ^ 2)
        ((-(2 / 3 : ℝ) * C₁ * (3 * X s ^ (3 - 1) * B s) +
          C₂ * (2 * X s ^ (2 - 1) * B s) - 2 * C₃ * B s) + 0) s :=
      ((((hXd.pow 3).const_mul (-(2 / 3 : ℝ) * C₁)).add
        ((hXd.pow 2).const_mul C₂)).sub (hXd.const_mul (2 * C₃))).add (hasDerivAt_const s (B₀ ^ 2))
    convert hB2.sub hpoly using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hEc.mono (Set.Icc_subset_Icc le_rfl ht.2))
    (fun s hs ↦ hEd s (Set.Ioo_subset_Ioo_right ht.2 hs)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  dsimp only [E, X, C₁, C₂, C₃] at hftc
  rw [htraj.1, cumFire_zero] at hftc
  linarith

/-- Square-root first-integral representation of `B(t)` when `0 \le B(t)` on `[0, T]`. -/
theorem B_eq_sqrt_cubic {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hN₀ : N₀ ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hBt : 0 ≤ B t) :
    B t = Real.sqrt
      (-(2 / 3 : ℝ) * reducedC1 βR βN αc αd N₀ π * (cumFire B t) ^ 3 +
        reducedC2 βR βN βA αc αd γA R₀ N₀ π * (cumFire B t) ^ 2 -
        2 * reducedC3 αc γA R₀ A₀ * cumFire B t + B₀ ^ 2) := by
  rw [← sq_B_eq_cubic htraj hN₀ ht, Real.sqrt_sq hBt]

/-! ### Multiobjective and Weighted-Sum Scalarization Bridge -/

/-- Identification of the bi-objective cost `biobjCost` at engagement threatening rates with
`(C_1(\pi), -C_2(\pi))` when `N_0 \ne 0`. -/
theorem biobjCost_threatRates_eq_reduced {βR βN βA αc αd γA R₀ N₀ : ℝ} (hN₀ : N₀ ≠ 0)
    (π : Fin 3 → ℝ) :
    biobjCost (quadCouplingCoeff βR βN αc αd N₀)
      (threatRateR αc βR) (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) π =
      ![reducedC1 βR βN αc αd N₀ π, -reducedC2 βR βN βA αc αd γA R₀ N₀ π] := by
  ext i
  fin_cases i
  · dsimp; ring
  · dsimp; simp only [threatRateR_def, threatRateN_def, threatRateA_def]; field_simp; ring

/-- Any optimal threat allocation is Pareto efficient for `biobjCost a b_1 b_2 b_3` on
`admissibleAllocations` whenever `0 \le a`. -/
theorem isEfficient_biobjCost_admissible {a b₁ b₂ b₃ : ℝ} (ha : 0 ≤ a) {πStar : Fin 3 → ℝ}
    (hopt : IsOptimalThreatAllocation b₁ b₂ b₃ πStar) :
    Multiobjective.IsEfficient admissibleAllocations (biobjCost a b₁ b₂ b₃) πStar :=
  isEfficient_biobjCost ha hopt.mem_admissibleAllocations hopt.prod_zero hopt.threat_dot_eq_max

/-- Any optimal threat allocation minimizes the convex weighted-sum scalarization
`weightedObj ![\lambda, 1 - \lambda] (biobjCost a b_1 b_2 b_3)` over `admissibleAllocations`
for every `\lambda \in [0, 1]` whenever `0 \le a`. -/
theorem isMinOn_weightedObj_admissible {a b₁ b₂ b₃ lam : ℝ} (ha : 0 ≤ a)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {πStar : Fin 3 → ℝ}
    (hopt : IsOptimalThreatAllocation b₁ b₂ b₃ πStar) :
    IsMinOn (Multiobjective.weightedObj ![lam, 1 - lam] (biobjCost a b₁ b₂ b₃))
      admissibleAllocations πStar :=
  isMinOn_weightedObj_biobjCost ha hlam hopt.prod_zero hopt.threat_dot_eq_max

/-- Any optimal threat allocation for the engagement threatening rates is Pareto efficient for
the reduced bi-objective criterion `\pi \mapsto (C_1(\pi), -C_2(\pi))` on
`admissibleAllocations` under standard parameter signs and `0 < N_0`. -/
theorem isEfficient_reducedCost_admissible {βR βN βA αc αd γA R₀ N₀ : ℝ}
    (hβR : 0 ≤ βR) (hβN : 0 ≤ βN) (hα : αd ≤ αc) (hN₀ : 0 < N₀)
    {πStar : Fin 3 → ℝ}
    (hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) πStar) :
    Multiobjective.IsEfficient admissibleAllocations
      (fun π ↦ ![reducedC1 βR βN αc αd N₀ π, -reducedC2 βR βN βA αc αd γA R₀ N₀ π])
      πStar := by
  have hfun : (fun π ↦ ![reducedC1 βR βN αc αd N₀ π, -reducedC2 βR βN βA αc αd γA R₀ N₀ π]) =
      biobjCost (quadCouplingCoeff βR βN αc αd N₀)
        (threatRateR αc βR) (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) :=
    funext fun π ↦ (biobjCost_threatRates_eq_reduced hN₀.ne' π).symm
  rw [hfun]
  exact isEfficient_biobjCost_admissible (quadCouplingCoeff_nonneg hβR hβN hα hN₀.le) hopt

/-! ### Main First-Stage Optimality Theorem and Post-Elimination Steady-Force Remark -/

private lemma cumFire_and_B_diff_nonneg
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc)
    (hβR : 0 ≤ βR) (hβN : 0 ≤ βN) (hβA : 0 ≤ βA) (hγA : 0 ≤ γA)
    (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {πStar π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) πStar)
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ πStar T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ cumFire BStar t - cumFire B t ∧ 0 ≤ BStar t - B t := by
  let C₁Star := reducedC1 βR βN αc αd N₀ πStar
  let C₂Star := reducedC2 βR βN βA αc αd γA R₀ N₀ πStar
  let C₁ := reducedC1 βR βN αc αd N₀ π
  let C₂ := reducedC2 βR βN βA αc αd γA R₀ N₀ π
  let C₃ := reducedC3 αc γA R₀ A₀
  let k := Real.sqrt C₂Star
  let u : ℝ → ℝ := fun s ↦ cumFire BStar s - cumFire B s
  let u' : ℝ → ℝ := fun s ↦ BStar s - B s
  let u'' : ℝ → ℝ := fun s ↦
    (-C₁Star * (cumFire BStar s) ^ 2 + C₂Star * cumFire BStar s - C₃) -
      (-C₁ * (cumFire B s) ^ 2 + C₂ * cumFire B s - C₃)
  have hC₁Star_zero : C₁Star = 0 :=
    reducedC1_eq_zero_of_prod_zero βR βN αc αd N₀ hopt.prod_zero
  have hC₂Star_nonneg : 0 ≤ C₂Star :=
    reducedC2_nonneg hαc hα hβR hβN hβA hγA hR₀ hN₀.le hopt.mem_admissibleAllocations
  have hC₁_nonneg : 0 ≤ C₁ := reducedC1_nonneg hβR hβN hα hN₀.le hπ
  have hC₂_le : C₂ ≤ C₂Star := reducedC2_le_of_isOptimalThreatAllocation hN₀.ne' hopt hπ
  have hk_sq : k ^ 2 = C₂Star := Real.sq_sqrt hC₂Star_nonneg
  refine second_order_linear_ineq_nonneg (Real.sqrt_nonneg C₂Star)
    (by simp) (by simp [htrajStar.1, htraj.1.1])
    ((continuousOn_cumFire htrajStar.2.2.2.2.1).sub (continuousOn_cumFire htraj.1.2.2.2.2.1))
    (htrajStar.2.2.2.2.1.sub htraj.1.2.2.2.2.1)
    (fun s hs ↦ (hasDerivAt_cumFire htrajStar.2.2.2.2.1 hs).sub
      (hasDerivAt_cumFire htraj.1.2.2.2.2.1 hs))
    (fun s hs ↦ (hasDerivAt_B_eq_quadratic htrajStar hN₀.ne' hs).sub
      (hasDerivAt_B_eq_quadratic htraj.1 hN₀.ne' hs))
    fun s hs ↦ ?_
  have hs_icc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
  have hX_nonneg : 0 ≤ cumFire B s :=
    cumFire_nonneg (fun r hr ↦ (htraj.2 r ⟨hr.1, hr.2.trans hs_icc.2⟩).1) hs_icc.1
  have hterm1 : 0 ≤ C₁ * (cumFire B s) ^ 2 := mul_nonneg hC₁_nonneg (sq_nonneg _)
  have hterm2 : 0 ≤ (C₂Star - C₂) * cumFire B s := mul_nonneg (sub_nonneg.mpr hC₂_le) hX_nonneg
  have hid : u'' s - k ^ 2 * u s = C₁ * (cumFire B s) ^ 2 + (C₂Star - C₂) * cumFire B s := by
    dsimp [u, u'']; rw [hk_sq, hC₁Star_zero]; ring
  linarith

/-- Any allocation satisfying `IsOptimalThreatAllocation` maximizes the remaining Blue force
`B(t)` at every instant `t \in [0, T]` over all admissible first-stage trajectories. -/
theorem isOptimalThreatAllocation_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc)
    (hβR : 0 ≤ βR) (hβN : 0 ≤ βN) (hβA : 0 ≤ βA) (hγA : 0 ≤ γA)
    (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {πStar π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) πStar)
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ πStar T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  fun t ht ↦ sub_nonneg.mp (cumFire_and_B_diff_nonneg hαc hα hβR hβN hβA hγA hR₀ hN₀
    hopt hπ htrajStar htraj t ht).2

/-- The canonical optimal allocation `optimalAllocation b_1 b_2 b_3` maximizes the remaining Blue
force `B(t)` at every instant `t \in [0, T]` over all admissible first-stage trajectories. -/
theorem optimalAllocation_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀
      (optimalAllocation (threatRateR αc βR)
        (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA))
      T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  isOptimalThreatAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀
    (optimalAllocation_isOptimalThreatAllocation _ _ _) hπ htrajStar htraj

/-- The closed-form pure-strategy trajectory `pureTrajB` driven by `optimalAllocation` dominates
every admissible first-stage trajectory `B(t)` throughout `[0, T]`. -/
theorem optimalAllocation_pureTraj_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T,
      B t ≤ pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀
        (optimalAllocation (threatRateR αc βR)
          (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA)) t := by
  let πStar := optimalAllocation (threatRateR αc βR)
    (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA)
  have hopt := optimalAllocation_isOptimalThreatAllocation
    (threatRateR αc βR) (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA)
  exact optimalAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀ hπ
    (isMixedNCWTrajOn_pureTraj βR βA βN αc αd γA B₀ R₀ N₀ A₀ πStar T hN₀.ne' hopt.prod_zero)
    htraj

/-- Explicit case 1 of first-stage optimality: when `b_1 \ge b_2` and `b_1 \ge b_3`, concentrating
all firepower on `R` (`allocR = (1, 0, 0)`) maximizes `B(t)` on `[0, T]`. -/
theorem maximizes_B_of_threatRateR_ge
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    (hb₁₂ : threatRateN αd αc βN R₀ N₀ ≤ threatRateR αc βR)
    (hb₁₃ : threatRateA γA βA ≤ threatRateR αc βR)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ allocR T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  isOptimalThreatAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀
    (Or.inl ⟨rfl, hb₁₂, hb₁₃⟩) hπ htrajStar htraj

/-- Explicit case 2 of first-stage optimality: when `b_2 \ge b_1` and `b_2 \ge b_3`, concentrating
all firepower on `N` (`allocN = (0, 1, 0)`) maximizes `B(t)` on `[0, T]`. -/
theorem maximizes_B_of_threatRateN_ge
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    (hb₂₁ : threatRateR αc βR ≤ threatRateN αd αc βN R₀ N₀)
    (hb₂₃ : threatRateA γA βA ≤ threatRateN αd αc βN R₀ N₀)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ allocN T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  have hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) allocN := by
    rcases le_total (threatRateR αc βR) (threatRateA γA βA) with h13 | h31
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨hb₂₃, h13⟩⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨hb₂₁, h31⟩⟩)
  exact isOptimalThreatAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀
    hopt hπ htrajStar htraj

/-- Explicit case 3 of first-stage optimality: when `b_3 \ge b_1` and `b_3 \ge b_2`, concentrating
all firepower on `A` (`allocA = (0, 0, 1)`) maximizes `B(t)` on `[0, T]`. -/
theorem maximizes_B_of_threatRateA_ge
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    (hb₃₁ : threatRateR αc βR ≤ threatRateA γA βA)
    (hb₃₂ : threatRateN αd αc βN R₀ N₀ ≤ threatRateA γA βA)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ allocA T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  have hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) allocA := by
    rcases le_total (threatRateR αc βR) (threatRateN αd αc βN R₀ N₀) with h12 | h21
    · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hb₃₂, h12⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hb₃₁, h21⟩⟩)
  exact isOptimalThreatAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀
    hopt hπ htrajStar htraj

/-- Existence and optimality of a nonnegative first-stage trajectory driven by `optimalAllocation`
whenever all initial troop strengths `B_0, R_0, N_0, A_0` are strictly positive. -/
theorem exists_optimalFirstStage_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hN₀ : 0 < N₀) (hA₀ : 0 < A₀) :
    ∃ T > 0, ∃ BStar RStar NStar AStar : ℝ → ℝ,
      IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀
        (optimalAllocation (threatRateR αc βR)
          (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA))
        T BStar RStar NStar AStar ∧
      ∀ {π : Fin 3 → ℝ} {B R N A : ℝ → ℝ},
        π ∈ admissibleAllocations →
        IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A →
        ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  let πStar := optimalAllocation (threatRateR αc βR)
    (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA)
  obtain ⟨T, hT, BStar, RStar, NStar, AStar, htrajStar⟩ :=
    exists_firstStage_isMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ πStar hB₀ hR₀ hN₀ hA₀
  exact ⟨T, hT, BStar, RStar, NStar, AStar, htrajStar, fun hπ htraj ↦
    optimalAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀.le hN₀ hπ htrajStar.1 htraj⟩

/-- Bundled `CombatEngagement` formulation of first-stage optimality for `optimalAllocation`. -/
theorem CombatEngagement.optimalAllocation_maximizes_B (E : CombatEngagement)
    (hαc : 0 ≤ E.alphaC) (hα : E.alphaD ≤ E.alphaC) (hβR : 0 ≤ E.betaR) (hβN : 0 ≤ E.betaN)
    (hβA : 0 ≤ E.betaA) (hγA : 0 ≤ E.gammaA) (hR₀ : 0 ≤ E.R0) (hN₀ : 0 < E.N0)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0
      (optimalAllocation (threatRateR E.alphaC E.betaR)
        (threatRateN E.alphaD E.alphaC E.betaN E.R0 E.N0)
        (threatRateA E.gammaA E.betaA))
      T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  Papers.arxiv_2104_02983.optimalAllocation_maximizes_B
    hαc hα hβR hβN hβA hγA hR₀ hN₀ hπ htrajStar htraj

private lemma pos_of_hasDerivAt_pos_of_zero_eq {f f' : ℝ → ℝ} {T t : ℝ}
    (hf0 : f 0 = 0) (ht0 : 0 < t) (htT : t ≤ T)
    (hfc : ContinuousOn f (Set.Icc 0 T))
    (hfd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt f (f' s) s)
    (hf'pos : ∀ s ∈ Set.Ioo 0 T, 0 < f' s) :
    0 < f t := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht0
    (hfc.mono (Set.Icc_subset_Icc le_rfl htT))
    (fun s hs ↦ hfd s ⟨hs.1, hs.2.trans_le htT⟩)
  rw [hf0, sub_zero, sub_zero] at hslope
  exact (div_pos_iff_of_pos_right ht0).mp (hslope ▸ hf'pos c ⟨hc.1, hc.2.trans_le htT⟩)

/-- Strict first-stage dominance: whenever `0 < B(t)` throughout `[0, T]` and either
`0 < C_1(\pi)` or `C_2(\pi) < C_2(\pi^*)`, any optimal threat allocation `\pi^*` achieves strictly
larger remaining Blue force `B(t) < B^*(t)` at every instant `t \in (0, T]`. -/
theorem isOptimalThreatAllocation_strictly_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {πStar π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hopt : IsOptimalThreatAllocation (threatRateR αc βR)
      (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA) πStar)
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ πStar T
      BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hstrict : 0 < reducedC1 βR βN αc αd N₀ π ∨
      reducedC2 βR βN βA αc αd γA R₀ N₀ π < reducedC2 βR βN βA αc αd γA R₀ N₀ πStar)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t := by
  let C₁Star := reducedC1 βR βN αc αd N₀ πStar
  let C₂Star := reducedC2 βR βN βA αc αd γA R₀ N₀ πStar
  let C₁ := reducedC1 βR βN αc αd N₀ π
  let C₂ := reducedC2 βR βN βA αc αd γA R₀ N₀ π
  let C₃ := reducedC3 αc γA R₀ A₀
  let u : ℝ → ℝ := fun s ↦ cumFire BStar s - cumFire B s
  let u' : ℝ → ℝ := fun s ↦ BStar s - B s
  let u'' : ℝ → ℝ := fun s ↦
    (-C₁Star * (cumFire BStar s) ^ 2 + C₂Star * cumFire BStar s - C₃) -
      (-C₁ * (cumFire B s) ^ 2 + C₂ * cumFire B s - C₃)
  have hcmp := cumFire_and_B_diff_nonneg
    hαc hα hβR hβN hβA hγA hR₀ hN₀ hopt hπ htrajStar htraj
  have hC₁Star_zero : C₁Star = 0 :=
    reducedC1_eq_zero_of_prod_zero βR βN αc αd N₀ hopt.prod_zero
  have hC₂Star_nonneg : 0 ≤ C₂Star :=
    reducedC2_nonneg hαc hα hβR hβN hβA hγA hR₀ hN₀.le hopt.mem_admissibleAllocations
  have hC₁_nonneg : 0 ≤ C₁ := reducedC1_nonneg hβR hβN hα hN₀.le hπ
  have hC₂_le : C₂ ≤ C₂Star := reducedC2_le_of_isOptimalThreatAllocation hN₀.ne' hopt hπ
  have hX_pos : ∀ s ∈ Set.Ioo 0 T, 0 < cumFire B s := fun s hs ↦
    pos_of_hasDerivAt_pos_of_zero_eq (cumFire_zero B) hs.1 hs.2.le
      (continuousOn_cumFire htraj.1.2.2.2.2.1)
      (fun r hr ↦ hasDerivAt_cumFire htraj.1.2.2.2.2.1 hr)
      (fun r hr ↦ hBpos r (Set.Ioo_subset_Icc_self hr))
  have hu''_pos : ∀ s ∈ Set.Ioo 0 T, 0 < u'' s := by
    intro s hs
    have hXs : 0 < cumFire B s := hX_pos s hs
    have hid : u'' s =
        C₂Star * u s + C₁ * (cumFire B s) ^ 2 + (C₂Star - C₂) * cumFire B s := by
      dsimp [u, u'']; rw [hC₁Star_zero]; ring
    have ht0 : 0 ≤ C₂Star * u s :=
      mul_nonneg hC₂Star_nonneg (hcmp s (Set.Ioo_subset_Icc_self hs)).1
    rcases hstrict with hC₁_pos | hC₂_lt
    · have ht1 : 0 < C₁ * (cumFire B s) ^ 2 := mul_pos hC₁_pos (sq_pos_of_pos hXs)
      have ht2 : 0 ≤ (C₂Star - C₂) * cumFire B s := mul_nonneg (sub_nonneg.mpr hC₂_le) hXs.le
      linarith
    · have ht1 : 0 ≤ C₁ * (cumFire B s) ^ 2 := mul_nonneg hC₁_nonneg (sq_nonneg _)
      have ht2 : 0 < (C₂Star - C₂) * cumFire B s := mul_pos (sub_pos.mpr hC₂_lt) hXs
      linarith
  intro t ht
  exact sub_pos.mp (pos_of_hasDerivAt_pos_of_zero_eq (f := u')
    (by dsimp [u']; simp [htrajStar.1, htraj.1.1]) ht.1 ht.2
    (htrajStar.2.2.2.2.1.sub htraj.1.2.2.2.2.1)
    (fun s hs ↦ (hasDerivAt_B_eq_quadratic htrajStar hN₀.ne' hs).sub
      (hasDerivAt_B_eq_quadratic htraj.1 hN₀.ne' hs))
    hu''_pos)

/-- Strict first-stage dominance corollary for the canonical `optimalAllocation`. -/
theorem optimalAllocation_strictly_maximizes_B
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀
      (optimalAllocation (threatRateR αc βR)
        (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA))
      T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hstrict : 0 < reducedC1 βR βN αc αd N₀ π ∨
      reducedC2 βR βN βA αc αd γA R₀ N₀ π <
        reducedC2 βR βN βA αc αd γA R₀ N₀
          (optimalAllocation (threatRateR αc βR)
            (threatRateN αd αc βN R₀ N₀) (threatRateA γA βA)))
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  isOptimalThreatAllocation_strictly_maximizes_B hαc hα hβR hβN hβA hγA hR₀ hN₀
    (optimalAllocation_isOptimalThreatAllocation _ _ _) hπ htrajStar htraj hstrict hBpos

/-- Bundled `CombatEngagement` formulation of strict first-stage dominance for
`optimalAllocation`. -/
theorem CombatEngagement.optimalAllocation_strictly_maximizes_B (E : CombatEngagement)
    (hαc : 0 ≤ E.alphaC) (hα : E.alphaD ≤ E.alphaC) (hβR : 0 ≤ E.betaR) (hβN : 0 ≤ E.betaN)
    (hβA : 0 ≤ E.betaA) (hγA : 0 ≤ E.gammaA) (hR₀ : 0 ≤ E.R0) (hN₀ : 0 < E.N0)
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0
      (optimalAllocation (threatRateR E.alphaC E.betaR)
        (threatRateN E.alphaD E.alphaC E.betaN E.R0 E.N0)
        (threatRateA E.gammaA E.betaA))
      T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 π T B R N A)
    (hstrict : 0 < reducedC1 E.betaR E.betaN E.alphaC E.alphaD E.N0 π ∨
      reducedC2 E.betaR E.betaN E.betaA E.alphaC E.alphaD E.gammaA E.R0 E.N0 π <
        reducedC2 E.betaR E.betaN E.betaA E.alphaC E.alphaD E.gammaA E.R0 E.N0
          (optimalAllocation (threatRateR E.alphaC E.betaR)
            (threatRateN E.alphaD E.alphaC E.betaN E.R0 E.N0)
            (threatRateA E.gammaA E.betaA)))
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  Papers.arxiv_2104_02983.optimalAllocation_strictly_maximizes_B
    hαc hα hβR hβN hβA hγA hR₀ hN₀ hπ htrajStar htraj hstrict hBpos

/-- Post-elimination steady-force property: once both armed Red forces `R` and `A` vanish on
`[t_1, t_2]`, Blue force strength `B(t)` remains constant equal to `B(t_1)` throughout
`[t_1, t_2]`. -/
theorem B_const_of_R_eq_zero_A_eq_zero {αd αc N₀ γA t₁ t₂ : ℝ}
    {B R N A : ℝ → ℝ}
    (hBc : ContinuousOn B (Set.Icc t₁ t₂))
    (hBd : ∀ s ∈ Set.Ioo t₁ t₂,
      HasDerivAt B (-attritionFunc αd αc N₀ (N s) * R s - γA * A s) s)
    (hR : ∀ s ∈ Set.Icc t₁ t₂, R s = 0)
    (hA : ∀ s ∈ Set.Icc t₁ t₂, A s = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    B t = B t₁ := by
  have hsubIcc : Set.Icc t₁ t ⊆ Set.Icc t₁ t₂ := Set.Icc_subset_Icc le_rfl ht.2
  have hderiv0 : ∀ s ∈ Set.Ioo t₁ t, HasDerivAt B 0 s := by
    intro s hs
    have hs' : s ∈ Set.Ioo t₁ t₂ := Set.Ioo_subset_Ioo_right ht.2 hs
    have hs_icc : s ∈ Set.Icc t₁ t₂ := Set.Ioo_subset_Icc_self hs'
    simpa only [hR s hs_icc, hA s hs_icc, mul_zero, neg_zero, sub_zero] using hBd s hs'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hBc.mono hsubIcc) hderiv0 intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- Post-elimination steady-force property along a mixed NCW trajectory on `[0, T]`: if
`[t_1, t_2] \subseteq [0, T]` and both `R` and `A` vanish on `[t_1, t_2]`, then `B(t) = B(t_1)`
throughout `[t_1, t_2]`. -/
theorem IsMixedNCWTrajOn.B_const_of_R_eq_zero_A_eq_zero
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ} {π : Fin 3 → ℝ} {T t₁ t₂ : ℝ}
    {B R N A : ℝ → ℝ}
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A)
    (hsub : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T)
    (hR : ∀ s ∈ Set.Icc t₁ t₂, R s = 0)
    (hA : ∀ s ∈ Set.Icc t₁ t₂, A s = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    B t = B t₁ :=
  Papers.arxiv_2104_02983.B_const_of_R_eq_zero_A_eq_zero
    (htraj.2.2.2.2.1.mono hsub)
    (fun s hs ↦ htraj.2.2.2.2.2.2.2.2.1 s
      ⟨(hsub (Set.left_mem_Icc.mpr (hs.1.trans hs.2).le)).1.trans_lt hs.1,
        hs.2.trans_le (hsub (Set.right_mem_Icc.mpr (hs.1.trans hs.2).le)).2⟩)
    hR hA ht

end Papers.arxiv_2104_02983
end
