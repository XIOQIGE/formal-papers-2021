module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2103_12911.StaticEquilibrium

import Mathlib.Tactic.Positivity

/-!
# Static Equilibrium Counterexamples and Four-Agent Benchmark

Sharpness counterexamples for the zero-supply boundary case of the static competitive-equilibrium
theorems and the four-agent piecewise-linear numerical benchmark from Yijun Chen, Razibul Islam,
Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
*"Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems"*
(`arXiv:2103.12911v1`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_12911`:

- **Zero-supply boundary-slope counterexamples**: `concaveOn_Ici_sqrt`,
  `sqrt_zeroSupply_load_counterexample`, `sqrt_nonzeroBalanced_load_counterexample`,
  `sqrt_zeroSupply_trade_counterexample`, `sqrt_nonzeroBalanced_trade_counterexample`.
- **Four-agent piecewise-linear benchmark**: `example1Resource`, `example1Slope`, `example1Cap`,
  `example1Utility`, `example1Allocation`, `example1Trade`, `concaveOn_example1Utility`,
  `monotoneOn_example1Utility`, `sum_example1Resource_pos`,
  `isStaticLoadCompetitiveEquilibrium_example1`, `isStaticLoadSocialWelfareEquilibrium_example1`,
  `isStaticTradeCompetitiveEquilibrium_example1`, `isStaticTradeSocialWelfareEquilibrium_example1`,
  `example1_decimal_approximations`.

## Source correspondence

- Theorems 1(ii) and 2(ii) (``, ``): sharpness counterexamples showing
  that `Real.sqrt` on `[0, ∞)` admits `x = 0` (and `e = a`) as a social welfare equilibrium
  without any finite competitive price when `∑ i, a i = 0`.
- Section 5.1 (``), Example 1: four-agent piecewise-linear validation at
  `lam = 20`, together with explicit monotonicity (`monotoneOn_example1Utility`) witnessing
  Proposition 1 (``).
-/

public section

namespace Papers.arxiv_2103_12911

/-! ### Sharpness counterexamples when `∑ i, a i = 0` (`Real.sqrt` utility) -/

/-- The square-root utility function `Real.sqrt` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_sqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  replace hx : 0 ≤ x := hx; replace hy : 0 ≤ y := hy
  simp only [smul_eq_mul]
  have hsq : (u * √x + v * √y) ^ 2 ≤ √(u * x + v * y) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hdiff : u * x + v * y - (u * √x + v * √y) ^ 2 = u * v * (√x - √y) ^ 2 := by
      calc u * x + v * y - (u * √x + v * √y) ^ 2
          = (u + v) * (u * √x ^ 2 + v * √y ^ 2) - (u * √x + v * √y) ^ 2 := by
              rw [huv, one_mul, Real.sq_sqrt hx, Real.sq_sqrt hy]
        _ = u * v * (√x - √y) ^ 2 := by ring
    nlinarith [sq_nonneg (√x - √y), mul_nonneg hu hv]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma isStaticLoadSocialWelfareEquilibrium_sqrt_zero {V : Type*} [Fintype V]
    {a : V → ℝ} (ha : ∑ i, a i = 0) :
    IsStaticLoadSocialWelfareEquilibrium (fun _ ↦ Real.sqrt) a 0 := by
  rw [isStaticLoadSocialWelfareEquilibrium_iff]
  refine ⟨fun _ ↦ le_rfl, by simp [ha], fun y hy_nonneg hy_sum ↦ ?_⟩
  have hy_zero (i : V) : y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy_nonneg j).mp (hy_sum.trans ha) i
      (Finset.mem_univ i)
  simp [hy_zero]

private lemma not_exists_staticLoadCompetitiveEquilibrium_sqrt_zero
    {V : Type*} [Fintype V] [Nonempty V] (a : V → ℝ) :
    ¬ ∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium (fun _ ↦ Real.sqrt) a lam 0 := by
  rintro ⟨lam, hce⟩
  rw [isStaticLoadCompetitiveEquilibrium_iff] at hce
  obtain ⟨i⟩ := ‹Nonempty V›
  have hopt := (hce.1 i).2
  rcases le_or_gt lam 0 with hlam_nonpos | hlam_pos
  · have h1 := hopt 1 zero_le_one
    simp only [staticLoadPayoff_apply, Pi.zero_apply, Real.sqrt_one, Real.sqrt_zero] at h1
    linarith
  · let xi : ℝ := 1 / (4 * lam ^ 2)
    have hsqrt : √xi = 1 / (2 * lam) := by
      rw [show xi = (1 / (2 * lam)) ^ 2 by dsimp only [xi]; ring, Real.sqrt_sq (by positivity)]
    have hmul : lam * xi = 1 / (4 * lam) := by dsimp only [xi]; field_simp
    have htest := hopt xi (by positivity)
    simp only [staticLoadPayoff_apply, Pi.zero_apply, Real.sqrt_zero, zero_add, sub_zero] at htest
    have hle : 1 / (2 * lam) ≤ 1 / (4 * lam) := by linarith
    have hbad := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * lam by positivity)
    have hleft : (4 * lam) * (1 / (2 * lam)) = 2 := by field_simp; ring
    have hright : (4 * lam) * (1 / (4 * lam)) = 1 := by field_simp
    linarith

private lemma isStaticTradeSocialWelfareEquilibrium_sqrt_zero {V : Type*} [Fintype V]
    {a : V → ℝ} (ha : ∑ i, a i = 0) :
    IsStaticTradeSocialWelfareEquilibrium (fun _ ↦ Real.sqrt) a 0 a := by
  rw [isStaticTradeSocialWelfareEquilibrium_iff]
  refine ⟨fun _ ↦ ⟨le_rfl, by simp⟩, ha, fun y d hyd hd_sum ↦ ?_⟩
  have hy_le : ∑ i, y i ≤ 0 :=
    (sum_le_of_trade_feasible (fun i ↦ (hyd i).2) hd_sum).trans ha.le
  have hy_nonneg : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ (hyd i).1
  have hy_zero (i : V) : y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hyd j).1).mp (le_antisymm hy_le hy_nonneg) i
      (Finset.mem_univ i)
  simp [hy_zero]

private lemma not_exists_staticTradeCompetitiveEquilibrium_sqrt_zero
    {V : Type*} [Fintype V] [Nonempty V] (a : V → ℝ) :
    ¬ ∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium (fun _ ↦ Real.sqrt) a lam 0 a := by
  rintro ⟨lam, hce⟩
  have hce' : IsStaticTradeCompetitiveEquilibrium (fun _ ↦ Real.sqrt) a lam 0
      (fun i ↦ a i - (0 : V → ℝ) i) := by simpa using hce
  exact not_exists_staticLoadCompetitiveEquilibrium_sqrt_zero a
    ⟨lam, isStaticLoadCompetitiveEquilibrium_of_trade_sub hce'⟩

/-- On two agents with nonnegative zero endowments `a = 0`, `Real.sqrt` on `[0, ∞)` admits `x = 0`
as a static load-decision social welfare equilibrium without any supporting competitive price. -/
theorem sqrt_zeroSupply_load_counterexample :
    (∀ i : Fin 2, ConcaveOn ℝ (Set.Ici 0) ((fun _ : Fin 2 ↦ Real.sqrt) i)) ∧
      (∀ i : Fin 2, 0 ≤ (0 : Fin 2 → ℝ) i) ∧
      IsStaticLoadSocialWelfareEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) 0 0 ∧
      ¬ ∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) 0 lam 0 :=
  ⟨fun _ ↦ concaveOn_Ici_sqrt, fun _ ↦ le_rfl, isStaticLoadSocialWelfareEquilibrium_sqrt_zero
    (by simp), not_exists_staticLoadCompetitiveEquilibrium_sqrt_zero 0⟩

/-- On two agents with nonzero balanced endowments `a = ![1, -1]`, `Real.sqrt` on `[0, ∞)` admits
`x = 0` as a static load-decision social welfare equilibrium without any competitive price. -/
theorem sqrt_nonzeroBalanced_load_counterexample :
    (∀ i : Fin 2, ConcaveOn ℝ (Set.Ici 0) ((fun _ : Fin 2 ↦ Real.sqrt) i)) ∧
      (![(1 : ℝ), -1] ≠ 0) ∧ (∑ i : Fin 2, ![(1 : ℝ), -1] i = 0) ∧
      IsStaticLoadSocialWelfareEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) ![1, -1] 0 ∧
      ¬ ∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) ![1, -1] lam 0 :=
  ⟨fun _ ↦ concaveOn_Ici_sqrt, fun h ↦ by have h0 := congr_fun h 0; norm_num at h0, by simp,
    isStaticLoadSocialWelfareEquilibrium_sqrt_zero (by simp),
    not_exists_staticLoadCompetitiveEquilibrium_sqrt_zero ![1, -1]⟩

/-- On two agents with nonnegative zero endowments `a = 0`, `Real.sqrt` on `[0, ∞)` admits
`(0, 0)` as a static load-and-trading social welfare equilibrium without any competitive price. -/
theorem sqrt_zeroSupply_trade_counterexample :
    (∀ i : Fin 2, ConcaveOn ℝ (Set.Ici 0) ((fun _ : Fin 2 ↦ Real.sqrt) i)) ∧
      (∀ i : Fin 2, 0 ≤ (0 : Fin 2 → ℝ) i) ∧
      IsStaticTradeSocialWelfareEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) 0 0 0 ∧
      ¬ ∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) 0 lam 0 0 :=
  ⟨fun _ ↦ concaveOn_Ici_sqrt, fun _ ↦ le_rfl, isStaticTradeSocialWelfareEquilibrium_sqrt_zero
    (by simp), not_exists_staticTradeCompetitiveEquilibrium_sqrt_zero 0⟩

/-- On two agents with nonzero balanced endowments `a = ![1, -1]`, `Real.sqrt` on `[0, ∞)` admits
`(0, ![1, -1])` as a static load-and-trading social welfare equilibrium without any competitive
equilibrium price. -/
theorem sqrt_nonzeroBalanced_trade_counterexample :
    (∀ i : Fin 2, ConcaveOn ℝ (Set.Ici 0) ((fun _ : Fin 2 ↦ Real.sqrt) i)) ∧
      (![(1 : ℝ), -1] ≠ 0) ∧ (∑ i : Fin 2, ![(1 : ℝ), -1] i = 0) ∧
      IsStaticTradeSocialWelfareEquilibrium (fun _ : Fin 2 ↦ Real.sqrt) ![1, -1] 0 ![1, -1] ∧
      ¬ ∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium (fun _ : Fin 2 ↦ Real.sqrt)
        ![1, -1] lam 0 ![1, -1] :=
  ⟨fun _ ↦ concaveOn_Ici_sqrt, fun h ↦ by have h0 := congr_fun h 0; norm_num at h0, by simp,
    isStaticTradeSocialWelfareEquilibrium_sqrt_zero (by simp),
    not_exists_staticTradeCompetitiveEquilibrium_sqrt_zero ![1, -1]⟩

/-! ### Four-agent piecewise-linear benchmark -/

/-- Local resource endowments `(13, 14, 4, 7)` of the four-agent piecewise-linear benchmark. -/
def example1Resource : Fin 4 → ℝ := ![13, 14, 4, 7]
lemma example1Resource_def : example1Resource = ![(13 : ℝ), 14, 4, 7] := by rfl

/-- Marginal utility slopes `(21, 20, 23, 32)` below saturation for the four-agent benchmark. -/
def example1Slope : Fin 4 → ℝ := ![21, 20, 23, 32]
lemma example1Slope_def : example1Slope = ![(21 : ℝ), 20, 23, 32] := by rfl

/-- Utility saturation caps `(135, 600, 130, 150)` for the four-agent benchmark. -/
def example1Cap : Fin 4 → ℝ := ![135, 600, 130, 150]
lemma example1Cap_def : example1Cap = ![(135 : ℝ), 600, 130, 150] := by rfl

/-- Piecewise-linear concave utility `min (example1Slope i * xi) (example1Cap i)` of agent `i`. -/
def example1Utility (i : Fin 4) (xi : ℝ) : ℝ := min (example1Slope i * xi) (example1Cap i)
lemma example1Utility_def :
    example1Utility = fun i xi ↦ min (example1Slope i * xi) (example1Cap i) := by rfl

@[simp, grind =] lemma example1Utility_apply (i : Fin 4) (xi : ℝ) :
    example1Utility i xi = min (example1Slope i * xi) (example1Cap i) := by rfl

/-- Exact rational equilibrium load vector `![45 / 7, 54693 / 2576, 130 / 23, 75 / 16]` at
network price `lam = 20`. -/
noncomputable def example1Allocation : Fin 4 → ℝ := ![45 / 7, 54693 / 2576, 130 / 23, 75 / 16]
lemma example1Allocation_def :
    example1Allocation = ![(45 : ℝ) / 7, 54693 / 2576, 130 / 23, 75 / 16] := by rfl

/-- Exact rational equilibrium net trade vector `example1Resource i - example1Allocation i`. -/
noncomputable def example1Trade (i : Fin 4) : ℝ := example1Resource i - example1Allocation i

lemma example1Trade_def : example1Trade = fun i ↦ example1Resource i - example1Allocation i := by
  rfl

@[simp, grind =] lemma example1Trade_apply (i : Fin 4) :
    example1Trade i = example1Resource i - example1Allocation i := by rfl

/-- Every agent's piecewise-linear utility `example1Utility i` is concave on `[0, ∞)`. -/
theorem concaveOn_example1Utility (i : Fin 4) : ConcaveOn ℝ (Set.Ici 0) (example1Utility i) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, example1Utility_apply, le_min_iff]
  refine ⟨by nlinarith [min_le_left (example1Slope i * x) (example1Cap i),
      min_le_left (example1Slope i * y) (example1Cap i)], ?_⟩
  have hcap : u * example1Cap i + v * example1Cap i = example1Cap i := by
    linear_combination example1Cap i * huv
  nlinarith [min_le_right (example1Slope i * x) (example1Cap i),
    min_le_right (example1Slope i * y) (example1Cap i)]

/-- Every agent's piecewise-linear utility `example1Utility i` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_example1Utility (i : Fin 4) :
    MonotoneOn (example1Utility i) (Set.Ici 0) := by
  intro x _ y _ hxy
  simp only [example1Utility_apply]
  have hslope : 0 ≤ example1Slope i := by fin_cases i <;> norm_num [example1Slope]
  exact min_le_min_right _ (mul_le_mul_of_nonneg_left hxy hslope)

/-- Aggregate resource supply `∑ i, example1Resource i = 38` is strictly positive. -/
theorem sum_example1Resource_pos : 0 < ∑ i, example1Resource i := by
  simp [Fin.sum_univ_four, example1Resource]; norm_num

private lemma capPayoff_le {k β a₀ x₀ xi : ℝ} (hk : 20 ≤ k) (hcap : k * x₀ ≤ β)
    (hcomp : (k - 20) * (β - k * x₀) = 0) :
    min (k * xi) β + 20 * (a₀ - xi) ≤ min (k * x₀) β + 20 * (a₀ - x₀) := by
  rw [min_eq_left hcap]
  rcases le_total xi x₀ with hle | hge
  · nlinarith [min_le_left (k * xi) β]
  · rcases mul_eq_zero.mp hcomp with hk20 | hβ
    · nlinarith [min_le_left (k * xi) β]
    · linarith [min_le_right (k * xi) β]

/-- At network price `lam = 20`, `example1Allocation` forms a static load-decision competitive
equilibrium for the four-agent piecewise-linear benchmark. -/
theorem isStaticLoadCompetitiveEquilibrium_example1 :
    IsStaticLoadCompetitiveEquilibrium example1Utility example1Resource 20 example1Allocation := by
  rw [isStaticLoadCompetitiveEquilibrium_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four, example1Allocation, example1Resource]; norm_num⟩
  fin_cases i <;>
    refine ⟨by norm_num [example1Allocation], fun xi _ ↦ ?_⟩ <;>
    simpa only [staticLoadPayoff_apply, example1Utility_apply] using
      capPayoff_le (by norm_num [example1Slope])
        (by norm_num [example1Slope, example1Allocation, example1Cap])
        (by norm_num [example1Slope, example1Allocation, example1Cap])

/-- `example1Allocation` is a static load-decision social welfare equilibrium for the four-agent
piecewise-linear benchmark. -/
theorem isStaticLoadSocialWelfareEquilibrium_example1 :
    IsStaticLoadSocialWelfareEquilibrium example1Utility example1Resource example1Allocation :=
  isStaticLoadSocialWelfareEquilibrium_of_competitive isStaticLoadCompetitiveEquilibrium_example1

/-- At network price `lam = 20`, `(example1Allocation, example1Trade)` forms a static
load-and-trading competitive equilibrium for the four-agent piecewise-linear benchmark. -/
theorem isStaticTradeCompetitiveEquilibrium_example1 :
    IsStaticTradeCompetitiveEquilibrium example1Utility example1Resource 20
      example1Allocation example1Trade :=
  isStaticTradeCompetitiveEquilibrium_sub_of_load (by norm_num)
    isStaticLoadCompetitiveEquilibrium_example1

/-- `(example1Allocation, example1Trade)` is a static load-and-trading social welfare equilibrium
for the four-agent piecewise-linear benchmark. -/
theorem isStaticTradeSocialWelfareEquilibrium_example1 :
    IsStaticTradeSocialWelfareEquilibrium example1Utility example1Resource
      example1Allocation example1Trade :=
  isStaticTradeSocialWelfareEquilibrium_of_competitive isStaticTradeCompetitiveEquilibrium_example1

/-- Every component of `example1Allocation` and `example1Trade` agrees to within `10⁻³` with the
three-decimal numerical values `(6.429, 21.232, 5.652, 4.688)` and
`(6.571, -7.232, -1.652, 2.313)`. -/
theorem example1_decimal_approximations :
    (∀ i : Fin 4, |example1Allocation i - ![(6.429 : ℝ), 21.232, 5.652, 4.688] i| < 1 / 1000) ∧
    (∀ i : Fin 4, |example1Trade i - ![(6.571 : ℝ), -7.232, -1.652, 2.313] i| < 1 / 1000) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    norm_num [example1Trade, example1Allocation, example1Resource]

end Papers.arxiv_2103_12911

end
