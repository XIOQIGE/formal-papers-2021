module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, "A Resolution of St.
   Petersburg Paradox", arXiv:2111.14635, https://arxiv.org/abs/2111.14635. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Resolution of the St. Petersburg Paradox and Belief Parameter Estimation

Formalization of Sections 6 and 7 of V. I. Yukalov, *A Resolution of St. Petersburg Paradox*,
`arXiv:2111.14635`, J. Math. Econ. 97 (2021) 102537, under standard Lean axioms.

## Main declarations

- `continuousDensityWeight`, `hasDerivAt_continuousDensityWeight`,
  `strict_max_continuousDensityWeight`: continuous maximization of `x ↦ x * exp (β * x)` for
  `β < 0`, attaining its unique global maximum at `x = 1 / |β|`.
- `stochasticWeight`, `stochasticPartitionZ`, `stochasticLotteryProb`, `stochasticLotteryPMF`,
  `exists_stochastically_optimal_of_summable`, `exists_stochastically_optimal_of_linear_growth`:
  general discrete stochastic-preference resolution showing that for `β < 0` and diverging positive
  utilities (under summability, or automatically under linear/superlinear growth), the lottery
  probability attains its global supremum at a finite index `n_opt`.
- `origBernoulliWeight`, `origPartitionZ`, `origLotteryPMF`, `origPartitionZ_eq_inv_four_sinh_sq`,
  `IsOptimalTossCount`, `exists_isOptimalTossCount`, `isOptimalTossCount_mem_floor_bracket`:
  explicit `PMF ℕ+` distribution for the original Bernoulli game `U_n = n` (`n ≥ 1`), closed-form
  partition function `Z = (4 * sinh^2 (|β| / 2))⁻¹`, and integer bracket
  `⌊1 / |β|⌋ ≤ n_opt ≤ ⌊1 / |β|⌋ + 1`.
- `origMeanUtility`, `origSecondMoment`, `origVariance`, `origStdDev`, `origMeanUtility_eq_coth`,
  `origSecondMoment_eq`, `origVariance_eq_inv_two_sinh_sq`, `origStdDev_eq`,
  `disbelief_eq_neg_stdDev_iff`, `existsUnique_disbelief_fixedPoint`, `disbelief_fixedPoint_bounds`,
  `isOptimalTossCount_eq_one_of_disbelief_root`, `paradoxResolution_nonvacuous_witness`:
  moments, variance, standard deviation, and unique fixed-point root `|β*| ∈ (1.156, 1.158)`
  yielding `n_opt = 1`.

## Source correspondence

- Theorem 4 and Eqs. (24)–(26) (`arXiv:2111.14635`, Sec. 6): `hasDerivAt_continuousDensityWeight`,
  `continuousDensityWeight_deriv_eq_zero_iff`, `strict_max_continuousDensityWeight`,
  `exists_stochastically_optimal_of_summable`, `exists_stochastically_optimal_of_linear_growth`.
- Eq. (27) and partition function (`arXiv:2111.14635`, Sec. 6): `origLotteryPMF`,
  `origPartitionZ_eq_inv_four_sinh_sq`.
- Eq. (28) (`arXiv:2111.14635`, Sec. 6): `exists_isOptimalTossCount`,
  `isOptimalTossCount_mem_floor_bracket`.
- Eqs. (B1)–(B8) and Section 7 belief estimation (`arXiv:2111.14635`, Sec. 7): `origMeanUtility`,
  `origSecondMoment`, `origVariance`, `origStdDev`, `origMeanUtility_eq_coth`,
  `origSecondMoment_eq`, `origVariance_eq`, `origVariance_eq_inv_two_sinh_sq`, `origStdDev_eq`,
  `disbelief_eq_neg_stdDev_iff`, `existsUnique_disbelief_fixedPoint`, `disbelief_fixedPoint_bounds`,
  `isOptimalTossCount_eq_one_of_disbelief_root`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2111_14635

/-! ### Continuous density optimization and general discrete resolution -/

/-- Unnormalized density weight `x * exp (β * x)` as a function of utility `x` for belief
parameter `β`. -/
noncomputable def continuousDensityWeight (β x : ℝ) : ℝ :=
  x * Real.exp (β * x)

lemma continuousDensityWeight_def (β x : ℝ) :
    continuousDensityWeight β x = x * Real.exp (β * x) := by rfl

/-- Positivity of the continuous density weight on positive utilities. -/
lemma continuousDensityWeight_pos {β x : ℝ} (hx : 0 < x) :
    0 < continuousDensityWeight β x :=
  mul_pos hx (Real.exp_pos _)

/-- Derivative of the continuous density weight with respect to utility `x`. -/
theorem hasDerivAt_continuousDensityWeight (β x : ℝ) :
    HasDerivAt (continuousDensityWeight β) ((1 + β * x) * Real.exp (β * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (β * t)) (β * Real.exp (β * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
  have h : HasDerivAt (fun t : ℝ ↦ t * Real.exp (β * t)) ((1 + β * x) * Real.exp (β * x)) x := by
    convert h1.mul h2 using 1
    ring
  exact h

/-- For negative belief parameter `β < 0`, the derivative of `continuousDensityWeight β` vanishes
if and only if `x = 1 / |β|`. -/
theorem continuousDensityWeight_deriv_eq_zero_iff {β x : ℝ} (hβ : β < 0) :
    (1 + β * x) * Real.exp (β * x) = 0 ↔ x = 1 / |β| := by
  have hexp : Real.exp (β * x) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_eq_zero, or_iff_left hexp, abs_of_neg hβ]
  have hne : β ≠ 0 := hβ.ne
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Evaluation of `continuousDensityWeight β` at the unique maximizer `1 / |β|`. -/
theorem continuousDensityWeight_inv_abs {β : ℝ} (hβ : β < 0) :
    continuousDensityWeight β (1 / |β|) = (|β| * Real.exp 1)⁻¹ := by
  rw [continuousDensityWeight_def, abs_of_neg hβ]
  have harg : β * (1 / -β) = -1 := by field_simp [hβ.ne]
  rw [harg, Real.exp_neg]
  field_simp [hβ.ne]

private lemma exp_sub_one_mul_exp {β : ℝ} (hβ : β < 0) (x : ℝ) :
    Real.exp (|β| * x - 1) * Real.exp (β * x) = (Real.exp 1)⁻¹ := by
  rw [← Real.exp_add, abs_of_neg hβ]
  have hsum : -β * x - 1 + β * x = -1 := by ring
  rw [hsum, Real.exp_neg]

/-- Global upper bound on `continuousDensityWeight β` for `β < 0` across all real `x`. -/
theorem continuousDensityWeight_le_max {β : ℝ} (hβ : β < 0) (x : ℝ) :
    continuousDensityWeight β x ≤ continuousDensityWeight β (1 / |β|) := by
  rw [continuousDensityWeight_inv_abs hβ, continuousDensityWeight_def]
  have habs_pos : 0 < |β| := abs_pos.mpr hβ.ne
  have hexp : |β| * x ≤ Real.exp (|β| * x - 1) := by simpa using Real.add_one_le_exp (|β| * x - 1)
  have hmul : |β| * (x * Real.exp (β * x)) ≤ (Real.exp 1)⁻¹ := by
    calc
      |β| * (x * Real.exp (β * x)) = (|β| * x) * Real.exp (β * x) := by ring
      _ ≤ Real.exp (|β| * x - 1) * Real.exp (β * x) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := exp_sub_one_mul_exp hβ x
  calc
    x * Real.exp (β * x) ≤ (Real.exp 1)⁻¹ / |β| := (le_div_iff₀' habs_pos).mpr hmul
    _ = (|β| * Real.exp 1)⁻¹ := by field_simp [habs_pos.ne']

/-- Strict global maximum of `continuousDensityWeight β` at `x = 1 / |β|` for `β < 0`. -/
theorem strict_max_continuousDensityWeight {β : ℝ} (hβ : β < 0) {x : ℝ} (hx : x ≠ 1 / |β|) :
    continuousDensityWeight β x < continuousDensityWeight β (1 / |β|) := by
  rw [continuousDensityWeight_inv_abs hβ, continuousDensityWeight_def]
  have habs_pos : 0 < |β| := abs_pos.mpr hβ.ne
  have hy : |β| * x - 1 ≠ 0 := by
    intro h
    apply hx
    have h1 : |β| * x = 1 := sub_eq_zero.mp h
    field_simp [habs_pos.ne']
    linarith
  have hexp : |β| * x < Real.exp (|β| * x - 1) := by simpa using Real.add_one_lt_exp hy
  have hmul : |β| * (x * Real.exp (β * x)) < (Real.exp 1)⁻¹ := by
    calc
      |β| * (x * Real.exp (β * x)) = (|β| * x) * Real.exp (β * x) := by ring
      _ < Real.exp (|β| * x - 1) * Real.exp (β * x) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
      _ = (Real.exp 1)⁻¹ := exp_sub_one_mul_exp hβ x
  calc
    x * Real.exp (β * x) < (Real.exp 1)⁻¹ / |β| := (lt_div_iff₀' habs_pos).mpr hmul
    _ = (|β| * Real.exp 1)⁻¹ := by field_simp [habs_pos.ne']

/-- Characterization of the global maximum of `continuousDensityWeight β` for `β < 0`. -/
theorem continuousDensityWeight_eq_max_iff {β : ℝ} (hβ : β < 0) (x : ℝ) :
    continuousDensityWeight β x = continuousDensityWeight β (1 / |β|) ↔ x = 1 / |β| :=
  ⟨fun h ↦ by by_contra hne; exact (strict_max_continuousDensityWeight hβ hne).ne h,
   fun h ↦ by rw [h]⟩

/-- As `x → +∞`, `continuousDensityWeight β x → 0` whenever `β < 0`. -/
theorem tendsto_continuousDensityWeight_atTop_nhds_zero {β : ℝ} (hβ : β < 0) :
    Tendsto (continuousDensityWeight β) atTop (𝓝 0) := by
  have hb : 0 < -β := neg_pos.mpr hβ
  have hbase : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlin : Tendsto (fun x : ℝ ↦ -β * x) atTop atTop := tendsto_id.const_mul_atTop hb
  have hcomp : Tendsto (fun x : ℝ ↦ (-β)⁻¹ * ((-β * x) * Real.exp (-(-β * x)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-β)⁻¹)).mul (hbase.comp hlin)
  refine hcomp.congr fun x ↦ ?_
  rw [continuousDensityWeight_def, show -(-β * x) = β * x by ring]
  have hcancel : (-β)⁻¹ * (-β * x) = x := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  calc
    (-β)⁻¹ * (-β * x * Real.exp (β * x)) = ((-β)⁻¹ * (-β * x)) * Real.exp (β * x) := by ring
    _ = x * Real.exp (β * x) := by rw [hcancel]

/-- Unnormalized lottery weight `U n * exp (β * U n)` for a sequence of lottery utilities `U`. -/
noncomputable def stochasticWeight (U : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  U n * Real.exp (β * U n)

lemma stochasticWeight_def (U : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    stochasticWeight U β n = U n * Real.exp (β * U n) := by rfl

/-- Partition function `Z = ∑' n, U n * exp (β * U n)` for a sequence of utilities `U`. -/
noncomputable def stochasticPartitionZ (U : ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑' n : ℕ, stochasticWeight U β n

lemma stochasticPartitionZ_def (U : ℕ → ℝ) (β : ℝ) :
    stochasticPartitionZ U β = ∑' n : ℕ, stochasticWeight U β n := by rfl

/-- Normalized choice probability `p(L_n) = (U n * exp (β * U n)) / Z` for utility sequence `U`. -/
noncomputable def stochasticLotteryProb (U : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  stochasticWeight U β n / stochasticPartitionZ U β

lemma stochasticLotteryProb_def (U : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    stochasticLotteryProb U β n = stochasticWeight U β n / stochasticPartitionZ U β := by rfl

/-- Positivity of `stochasticWeight` when all lottery utilities are positive. -/
lemma stochasticWeight_pos {U : ℕ → ℝ} (hU : ∀ n, 0 < U n) (β : ℝ) (n : ℕ) :
    0 < stochasticWeight U β n :=
  mul_pos (hU n) (Real.exp_pos _)

/-- Positivity of the partition function `stochasticPartitionZ` under positivity and summability. -/
theorem stochasticPartitionZ_pos {U : ℕ → ℝ} (hU : ∀ n, 0 < U n) {β : ℝ}
    (hsum : Summable (stochasticWeight U β)) : 0 < stochasticPartitionZ U β :=
  hsum.tsum_pos (fun n ↦ (stochasticWeight_pos hU β n).le) 0 (stochasticWeight_pos hU β 0)

/-- Positivity of `stochasticLotteryProb` under positivity and summability. -/
lemma stochasticLotteryProb_pos {U : ℕ → ℝ} (hU : ∀ n, 0 < U n) {β : ℝ}
    (hsum : Summable (stochasticWeight U β)) (n : ℕ) : 0 < stochasticLotteryProb U β n :=
  div_pos (stochasticWeight_pos hU β n) (stochasticPartitionZ_pos hU hsum)

/-- Normalization of `stochasticLotteryProb` to sum `1`. -/
theorem hasSum_stochasticLotteryProb {U : ℕ → ℝ} (hU : ∀ n, 0 < U n) {β : ℝ}
    (hsum : Summable (stochasticWeight U β)) : HasSum (stochasticLotteryProb U β) 1 := by
  have hZpos : 0 < stochasticPartitionZ U β := stochasticPartitionZ_pos hU hsum
  have hdiv : HasSum (fun n ↦ stochasticWeight U β n / stochasticPartitionZ U β)
      (stochasticPartitionZ U β / stochasticPartitionZ U β) :=
    hsum.hasSum.div_const (stochasticPartitionZ U β)
  rwa [div_self hZpos.ne'] at hdiv

/-- Probability mass function over `ℕ` associated with `stochasticLotteryProb` under positivity
and summability. -/
noncomputable def stochasticLotteryPMF (U : ℕ → ℝ) (β : ℝ) (hU : ∀ n, 0 < U n)
    (hsum : Summable (stochasticWeight U β)) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (stochasticLotteryProb U β n), by
    have hnonneg : ∀ n, 0 ≤ stochasticLotteryProb U β n :=
      fun n ↦ (stochasticLotteryProb_pos hU hsum n).le
    have hs : Summable (stochasticLotteryProb U β) :=
      (hasSum_stochasticLotteryProb hU hsum).summable
    have htsum : ∑' n : ℕ, ENNReal.ofReal (stochasticLotteryProb U β n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs,
        (hasSum_stochasticLotteryProb hU hsum).tsum_eq, ENNReal.ofReal_one]
    have hres : HasSum (fun n ↦ ENNReal.ofReal (stochasticLotteryProb U β n))
        (∑' n : ℕ, ENNReal.ofReal (stochasticLotteryProb U β n)) :=
      CompleteLattice.summable.hasSum
    rwa [htsum] at hres⟩

@[simp, grind =]
lemma stochasticLotteryPMF_apply (U : ℕ → ℝ) (β : ℝ) (hU : ∀ n, 0 < U n)
    (hsum : Summable (stochasticWeight U β)) (n : ℕ) :
    stochasticLotteryPMF U β hU hsum n = ENNReal.ofReal (stochasticLotteryProb U β n) := by rfl

/-- If utilities diverge to `+∞` and `β < 0`, the unnormalized weights `stochasticWeight U β n`
tend to `0`. -/
theorem tendsto_stochasticWeight_zero {U : ℕ → ℝ} {β : ℝ} (hβ : β < 0)
    (hU_top : Tendsto U atTop atTop) : Tendsto (stochasticWeight U β) atTop (𝓝 0) :=
  (tendsto_continuousDensityWeight_atTop_nhds_zero hβ).comp hU_top

private lemma exists_max_of_pos_tendsto_zero {f : ℕ → ℝ} (hf_pos : ∀ n, 0 < f n)
    (hf_tend : Tendsto f atTop (𝓝 0)) : ∃ n_opt : ℕ, ∀ n : ℕ, f n ≤ f n_opt := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_tend.eventually (gt_mem_nhds (hf_pos 0)))
  obtain ⟨n_opt, _, hn_opt⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) f ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨n_opt, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact hn_opt n (Finset.mem_range.mpr hn)
  · exact (hN n (by omega)).le.trans (hn_opt 0 (Finset.mem_range.mpr (Nat.succ_pos N)))

/-- Even without assuming summability of the partition function, any positive diverging utility
sequence with `β < 0` attains a global maximum of `stochasticWeight U β` at a finite index. -/
theorem exists_optimal_stochasticWeight_of_tendsto {U : ℕ → ℝ} {β : ℝ} (hβ : β < 0)
    (hU_pos : ∀ n, 0 < U n) (hU_top : Tendsto U atTop atTop) :
    ∃ n_opt : ℕ, ∀ n : ℕ, stochasticWeight U β n ≤ stochasticWeight U β n_opt :=
  exists_max_of_pos_tendsto_zero (stochasticWeight_pos hU_pos β)
    (tendsto_stochasticWeight_zero hβ hU_top)

/-- General discrete resolution under summability: for `β < 0` and positive utilities with
summable weights, the choice probability tends to `0`, attains its global supremum at a finite
index `n_opt`, and satisfies `p(L_{n_opt}) ≤ (Z * |β| * exp 1)⁻¹`. -/
theorem exists_stochastically_optimal_of_summable {U : ℕ → ℝ} {β : ℝ} (hβ : β < 0)
    (hU_pos : ∀ n, 0 < U n) (hsum : Summable (stochasticWeight U β)) :
    Tendsto (stochasticLotteryProb U β) atTop (𝓝 0) ∧
      ∃ n_opt : ℕ,
        (∀ n : ℕ, stochasticLotteryProb U β n ≤ stochasticLotteryProb U β n_opt) ∧
        stochasticLotteryProb U β n_opt = sSup (Set.range (stochasticLotteryProb U β)) ∧
        stochasticLotteryProb U β n_opt ≤ (stochasticPartitionZ U β * |β| * Real.exp 1)⁻¹ := by
  have hp_pos : ∀ n, 0 < stochasticLotteryProb U β n := stochasticLotteryProb_pos hU_pos hsum
  have hp_tend : Tendsto (stochasticLotteryProb U β) atTop (𝓝 0) :=
    (hasSum_stochasticLotteryProb hU_pos hsum).summable.tendsto_atTop_zero
  obtain ⟨n_opt, hn_opt⟩ := exists_max_of_pos_tendsto_zero hp_pos hp_tend
  have hZpos : 0 < stochasticPartitionZ U β := stochasticPartitionZ_pos hU_pos hsum
  have hsup : stochasticLotteryProb U β n_opt = sSup (Set.range (stochasticLotteryProb U β)) :=
    le_antisymm
      (le_csSup ⟨stochasticLotteryProb U β n_opt, by rintro _ ⟨n, rfl⟩; exact hn_opt n⟩
        ⟨n_opt, rfl⟩)
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hn_opt n))
  have hle_max :
      stochasticLotteryProb U β n_opt ≤ (stochasticPartitionZ U β * |β| * Real.exp 1)⁻¹ := by
    have hw : stochasticWeight U β n_opt ≤ (|β| * Real.exp 1)⁻¹ := by
      have hbd := continuousDensityWeight_le_max hβ (U n_opt)
      rwa [continuousDensityWeight_inv_abs hβ, continuousDensityWeight_def] at hbd
    rw [stochasticLotteryProb_def]
    calc
      stochasticWeight U β n_opt / stochasticPartitionZ U β
        ≤ (|β| * Real.exp 1)⁻¹ / stochasticPartitionZ U β :=
          div_le_div_of_nonneg_right hw hZpos.le
      _ = (stochasticPartitionZ U β * |β| * Real.exp 1)⁻¹ := by ring
  exact ⟨hp_tend, n_opt, hn_opt, hsup, hle_max⟩

/-- Under linear or superlinear utility growth `c * (n + 1) ≤ U n` (`c > 0`), the unnormalized
weights `U n * exp (β * U n)` are automatically summable for every `β < 0`. -/
theorem summable_stochasticWeight_of_linear_growth {U : ℕ → ℝ} {β c : ℝ} (hβ : β < 0)
    (hc : 0 < c) (hU : ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ U n) :
    Summable (stochasticWeight U β) := by
  have hhalf : β / 2 < 0 := div_neg_of_neg_of_pos hβ two_pos
  have hC : ∀ n : ℕ, U n * Real.exp ((β / 2) * U n) ≤ (|β / 2| * Real.exp 1)⁻¹ := fun n ↦ by
    have hbd := continuousDensityWeight_le_max hhalf (U n)
    rwa [continuousDensityWeight_inv_abs hhalf, continuousDensityWeight_def] at hbd
  set r : ℝ := Real.exp ((β / 2) * c)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hhalf hc)
  have hgeom : Summable (fun n : ℕ ↦ (|β / 2| * Real.exp 1)⁻¹ * r ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt_one).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
  · exact (stochasticWeight_pos (fun k ↦ lt_of_lt_of_le (by positivity) (hU k)) β n).le
  · have hexp_le : Real.exp ((β / 2) * U n) ≤ r ^ n := by
      have h1 : (β / 2) * U n ≤ (β / 2) * (c * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonpos_left (hU n) hhalf.le
      have h2 : (β / 2) * (c * ((n : ℝ) + 1)) ≤ (n : ℝ) * ((β / 2) * c) := by
        have hbc : (β / 2) * c < 0 := mul_neg_of_neg_of_pos hhalf hc
        linarith
      calc
        Real.exp ((β / 2) * U n) ≤ Real.exp ((n : ℝ) * ((β / 2) * c)) :=
          Real.exp_le_exp.mpr (h1.trans h2)
        _ = r ^ n := by rw [Real.exp_nat_mul]
    have hsplit : stochasticWeight U β n =
        (U n * Real.exp ((β / 2) * U n)) * Real.exp ((β / 2) * U n) := by
      rw [stochasticWeight_def, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right (hC n) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- For any utility sequence with linear or superlinear growth and `β < 0`, `U` diverges while the
normalized choice distribution attains its global supremum at a finite index `n_opt`. -/
theorem exists_stochastically_optimal_of_linear_growth {U : ℕ → ℝ} {β c : ℝ} (hβ : β < 0)
    (hc : 0 < c) (hU : ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ U n) :
    Tendsto U atTop atTop ∧
      ∃ n_opt : ℕ,
        (∀ n : ℕ, stochasticLotteryProb U β n ≤ stochasticLotteryProb U β n_opt) ∧
        stochasticLotteryProb U β n_opt = sSup (Set.range (stochasticLotteryProb U β)) ∧
        stochasticLotteryProb U β n_opt ≤ (stochasticPartitionZ U β * |β| * Real.exp 1)⁻¹ := by
  have hU_pos : ∀ n, 0 < U n := fun n ↦ lt_of_lt_of_le (by positivity) (hU n)
  have hU_top : Tendsto U atTop atTop := tendsto_atTop_mono hU
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc)
  have hsum : Summable (stochasticWeight U β) :=
    summable_stochasticWeight_of_linear_growth hβ hc hU
  obtain ⟨_, n_opt, hopt⟩ := exists_stochastically_optimal_of_summable hβ hU_pos hsum
  exact ⟨hU_top, n_opt, hopt⟩

/-! ### Original Bernoulli game (`U_n = n`, `n ∈ ℕ+`) -/

/-- Unnormalized weight `n * exp (β * n)` of the `n`-toss lottery (`n : ℕ+`) in the original
Bernoulli game. -/
noncomputable def origBernoulliWeight (β : ℝ) (n : ℕ+) : ℝ :=
  (n : ℝ) * Real.exp (β * (n : ℝ))

lemma origBernoulliWeight_def (β : ℝ) (n : ℕ+) :
    origBernoulliWeight β n = (n : ℝ) * Real.exp (β * (n : ℝ)) := by rfl

/-- Strict positivity of `origBernoulliWeight β n` for all `n : ℕ+`. -/
lemma origBernoulliWeight_pos (β : ℝ) (n : ℕ+) : 0 < origBernoulliWeight β n :=
  mul_pos (Nat.cast_pos.mpr n.pos) (Real.exp_pos _)

/-- Partition function `Z = ∑' n : ℕ+, n * exp (β * n)` for the original Bernoulli game. -/
noncomputable def origPartitionZ (β : ℝ) : ℝ :=
  ∑' n : ℕ+, origBernoulliWeight β n

lemma origPartitionZ_def (β : ℝ) :
    origPartitionZ β = ∑' n : ℕ+, origBernoulliWeight β n := by rfl

/-- Choice probability `p(L_n) = n * exp (β * n) / Z` over `ℕ+` in the original Bernoulli game. -/
noncomputable def origLotteryProb (β : ℝ) (n : ℕ+) : ℝ :=
  origBernoulliWeight β n / origPartitionZ β

lemma origLotteryProb_def (β : ℝ) (n : ℕ+) :
    origLotteryProb β n = origBernoulliWeight β n / origPartitionZ β := by rfl

private lemma norm_exp_lt_one {β : ℝ} (hβ : β < 0) : ‖Real.exp β‖ < 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  exact hβ

private lemma summable_nat_pow_mul_exp (k : ℕ) {β : ℝ} (hβ : β < 0) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (β * (n : ℝ))) :=
  (summable_pow_mul_geometric_of_norm_lt_one k (norm_exp_lt_one hβ)).congr fun n ↦ by
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) β]

private lemma tsum_pnat_pow_mul_exp_pow {k : ℕ} (hk : 0 < k) (β : ℝ) :
    ∑' n : ℕ+, (n : ℝ) ^ k * Real.exp (β * (n : ℝ)) =
      ∑' n : ℕ, (n : ℝ) ^ k * (Real.exp β) ^ n := by
  have h0 : ((0 : ℕ) : ℝ) ^ k * Real.exp (β * ((0 : ℕ) : ℝ)) = 0 := by simp [hk.ne']
  have hshift := tsum_pnat_eq_tsum_of_eq_zero
    (f := fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (β * (n : ℝ))) h0
  refine hshift.trans (tsum_congr fun n ↦ ?_)
  rw [mul_comm β (n : ℝ), Real.exp_nat_mul]

/-- Summability of `origBernoulliWeight β` whenever `β < 0`. -/
theorem summable_origBernoulliWeight {β : ℝ} (hβ : β < 0) :
    Summable (origBernoulliWeight β) :=
  ((summable_pnat_iff_summable_nat
      (f := fun n : ℕ ↦ (n : ℝ) ^ 1 * Real.exp (β * (n : ℝ)))).mpr
    (summable_nat_pow_mul_exp 1 hβ)).congr fun n ↦ by simp [origBernoulliWeight_def]

/-- Strict positivity of `origPartitionZ β` whenever `β < 0`. -/
theorem origPartitionZ_pos {β : ℝ} (hβ : β < 0) : 0 < origPartitionZ β :=
  (summable_origBernoulliWeight hβ).tsum_pos
    (fun n ↦ (origBernoulliWeight_pos β n).le) 1 (origBernoulliWeight_pos β 1)

/-- Closed form of `origPartitionZ β` in terms of `r = exp β`. -/
theorem origPartitionZ_eq_exp_div {β : ℝ} (hβ : β < 0) :
    origPartitionZ β = Real.exp β / (1 - Real.exp β) ^ 2 := by
  rw [origPartitionZ_def]
  have h1 : (∑' n : ℕ+, origBernoulliWeight β n) = ∑' n : ℕ, (n : ℝ) * (Real.exp β) ^ n := by
    simpa [origBernoulliWeight_def] using tsum_pnat_pow_mul_exp_pow zero_lt_one β
  rw [h1, tsum_coe_mul_geometric_of_norm_lt_one (norm_exp_lt_one hβ)]

private lemma one_sub_exp_eq {β : ℝ} (hβ : β < 0) :
    1 - Real.exp β = 2 * Real.exp (-(|β| / 2)) * Real.sinh (|β| / 2) := by
  rw [Real.sinh_eq, abs_of_neg hβ]
  have h1 : Real.exp (-(-β / 2)) * Real.exp (-β / 2) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(-β / 2)) * Real.exp (-(-β / 2)) = Real.exp β := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    1 - Real.exp β = Real.exp (-(-β / 2)) * Real.exp (-β / 2) -
        Real.exp (-(-β / 2)) * Real.exp (-(-β / 2)) := by rw [h1, h2]
    _ = 2 * Real.exp (-(-β / 2)) * ((Real.exp (-β / 2) - Real.exp (-(-β / 2))) / 2) := by ring

private lemma one_add_exp_eq {β : ℝ} (hβ : β < 0) :
    1 + Real.exp β = 2 * Real.exp (-(|β| / 2)) * Real.cosh (|β| / 2) := by
  rw [Real.cosh_eq, abs_of_neg hβ]
  have h1 : Real.exp (-(-β / 2)) * Real.exp (-β / 2) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(-β / 2)) * Real.exp (-(-β / 2)) = Real.exp β := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    1 + Real.exp β = Real.exp (-(-β / 2)) * Real.exp (-β / 2) +
        Real.exp (-(-β / 2)) * Real.exp (-(-β / 2)) := by rw [h1, h2]
    _ = 2 * Real.exp (-(-β / 2)) * ((Real.exp (-β / 2) + Real.exp (-(-β / 2))) / 2) := by ring

private lemma sinh_half_abs_pos {β : ℝ} (hβ : β < 0) : 0 < Real.sinh (|β| / 2) :=
  Real.sinh_pos_iff.mpr (div_pos (abs_pos.mpr hβ.ne) two_pos)

/-- Closed form `Z = (4 * sinh^2 (|β| / 2))⁻¹` of the original Bernoulli partition function. -/
theorem origPartitionZ_eq_inv_four_sinh_sq {β : ℝ} (hβ : β < 0) :
    origPartitionZ β = (4 * Real.sinh (|β| / 2) ^ 2)⁻¹ := by
  rw [origPartitionZ_eq_exp_div hβ, one_sub_exp_eq hβ]
  have hexp : Real.exp β = Real.exp (-(|β| / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, abs_of_neg hβ]; congr 1; ring
  rw [hexp]
  have he : Real.exp (-(|β| / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sinh (|β| / 2) ≠ 0 := (sinh_half_abs_pos hβ).ne'
  field_simp
  norm_num

/-- Normalization of `origLotteryProb β` on `ℕ+` for `β < 0`. -/
theorem hasSum_origLotteryProb {β : ℝ} (hβ : β < 0) : HasSum (origLotteryProb β) 1 := by
  have hZpos : 0 < origPartitionZ β := origPartitionZ_pos hβ
  have hdiv : HasSum (fun n ↦ origBernoulliWeight β n / origPartitionZ β)
      (origPartitionZ β / origPartitionZ β) :=
    (summable_origBernoulliWeight hβ).hasSum.div_const (origPartitionZ β)
  rwa [div_self hZpos.ne'] at hdiv

/-- Strict positivity of `origLotteryProb β n` for `β < 0` and `n : ℕ+`. -/
lemma origLotteryProb_pos {β : ℝ} (hβ : β < 0) (n : ℕ+) : 0 < origLotteryProb β n :=
  div_pos (origBernoulliWeight_pos β n) (origPartitionZ_pos hβ)

/-- `PMF ℕ+` distribution over the original Bernoulli lotteries `L_n` (`n = 1, 2, ...`). -/
noncomputable def origLotteryPMF (β : ℝ) (hβ : β < 0) : PMF ℕ+ :=
  ⟨fun n ↦ ENNReal.ofReal (origLotteryProb β n), by
    have hnonneg : ∀ n : ℕ+, 0 ≤ origLotteryProb β n := fun n ↦ (origLotteryProb_pos hβ n).le
    have hs : Summable (origLotteryProb β) := (hasSum_origLotteryProb hβ).summable
    have htsum : ∑' n : ℕ+, ENNReal.ofReal (origLotteryProb β n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs,
        (hasSum_origLotteryProb hβ).tsum_eq, ENNReal.ofReal_one]
    have hres : HasSum (fun n ↦ ENNReal.ofReal (origLotteryProb β n))
        (∑' n : ℕ+, ENNReal.ofReal (origLotteryProb β n)) :=
      CompleteLattice.summable.hasSum
    rwa [htsum] at hres⟩

@[simp, grind =]
lemma origLotteryPMF_apply (β : ℝ) (hβ : β < 0) (n : ℕ+) :
    origLotteryPMF β hβ n = ENNReal.ofReal (origLotteryProb β n) := by rfl

/-- Real-valued probability extracted from `origLotteryPMF` equals `origLotteryProb`. -/
lemma origLotteryPMF_toReal (β : ℝ) (hβ : β < 0) (n : ℕ+) :
    (origLotteryPMF β hβ n).toReal = origLotteryProb β n :=
  ENNReal.toReal_ofReal (origLotteryProb_pos hβ n).le

/-- Predicate asserting that `n_opt : ℕ+` maximizes the choice weight (equivalently probability)
in the original Bernoulli game at belief parameter `β`. -/
def IsOptimalTossCount (β : ℝ) (n_opt : ℕ+) : Prop :=
  ∀ n : ℕ+, origBernoulliWeight β n ≤ origBernoulliWeight β n_opt

lemma isOptimalTossCount_def (β : ℝ) (n_opt : ℕ+) :
    IsOptimalTossCount β n_opt ↔
      ∀ n : ℕ+, origBernoulliWeight β n ≤ origBernoulliWeight β n_opt := by
  rfl

/-- Equivalence between `IsOptimalTossCount` and maximizing `origLotteryProb β`. -/
lemma isOptimalTossCount_iff_prob {β : ℝ} (hβ : β < 0) (n_opt : ℕ+) :
    IsOptimalTossCount β n_opt ↔ ∀ n : ℕ+, origLotteryProb β n ≤ origLotteryProb β n_opt := by
  have hZpos : 0 < origPartitionZ β := origPartitionZ_pos hβ
  exact ⟨fun h n ↦ div_le_div_of_nonneg_right (h n) hZpos.le,
    fun h n ↦ (div_le_div_iff_of_pos_right hZpos).mp (h n)⟩

/-- Equivalence between `IsOptimalTossCount` and maximizing `origLotteryPMF β hβ`. -/
lemma isOptimalTossCount_iff_pmf {β : ℝ} (hβ : β < 0) (n_opt : ℕ+) :
    IsOptimalTossCount β n_opt ↔
      ∀ n : ℕ+, origLotteryPMF β hβ n ≤ origLotteryPMF β hβ n_opt := by
  rw [isOptimalTossCount_iff_prob hβ]
  exact ⟨fun h n ↦ by simpa using ENNReal.ofReal_le_ofReal (h n),
    fun h n ↦ (ENNReal.ofReal_le_ofReal_iff (origLotteryProb_pos hβ n_opt).le).mp (h n)⟩

/-- Existence of a stochastically optimal finite toss count `n_opt : ℕ+` for any `β < 0`. -/
theorem exists_isOptimalTossCount {β : ℝ} (hβ : β < 0) :
    ∃ n_opt : ℕ+, IsOptimalTossCount β n_opt := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (β * (n : ℝ))) atTop (𝓝 0) :=
    (summable_nat_pow_mul_exp 1 hβ).tendsto_atTop_zero.congr fun n ↦ by simp
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend.eventually (gt_mem_nhds (origBernoulliWeight_pos β 1)))
  let s : Finset ℕ+ := (Finset.range (N + 1)).image (fun m ↦ ⟨m + 1, Nat.succ_pos m⟩)
  have h1mem : (1 : ℕ+) ∈ s :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩
  obtain ⟨n_opt, _, hn_opt⟩ := Finset.exists_max_image s (origBernoulliWeight β) ⟨1, h1mem⟩
  refine ⟨n_opt, fun n ↦ ?_⟩
  by_cases hn : (n : ℕ) ≤ N + 1
  · have hpos : 0 < (n : ℕ) := n.pos
    exact hn_opt n (Finset.mem_image.mpr ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by omega),
      PNat.coe_injective (Nat.sub_add_cancel hpos)⟩)
  · exact (hN (n : ℕ) (by omega)).le.trans (hn_opt 1 h1mem)

private lemma exp_mul_exp_abs {β : ℝ} (hβ : β < 0) (m : ℕ+) :
    Real.exp (β * (((m : ℕ) : ℝ) + 1)) * Real.exp |β| = Real.exp (β * ((m : ℕ) : ℝ)) := by
  rw [← Real.exp_add, abs_of_neg hβ]
  congr 1
  ring

private lemma origBernoulliWeight_succ_lt {β : ℝ} (hβ : β < 0) (m : ℕ+)
    (hm : 1 / |β| < (m : ℝ)) : origBernoulliWeight β (m + 1) < origBernoulliWeight β m := by
  have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
  have hb_pos : 0 < |β| := abs_pos.mpr hβ.ne
  have h1m : 1 / ((m : ℕ) : ℝ) < |β| := (div_lt_iff₀ hm_pos).mpr (by
    have hmul : 1 < ((m : ℕ) : ℝ) * |β| := by
      calc
        1 = 1 / |β| * |β| := by field_simp [hb_pos.ne']
        _ < ((m : ℕ) : ℝ) * |β| := mul_lt_mul_of_pos_right hm hb_pos
    linarith)
  have hexp : 1 + 1 / ((m : ℕ) : ℝ) < Real.exp |β| := by
    have hlt := Real.add_one_lt_exp hb_pos.ne'
    linarith
  have hmul : ((m : ℕ) : ℝ) + 1 < ((m : ℕ) : ℝ) * Real.exp |β| := by
    calc
      ((m : ℕ) : ℝ) + 1 = ((m : ℕ) : ℝ) * (1 + 1 / ((m : ℕ) : ℝ)) := by field_simp [hm_pos.ne']
      _ < ((m : ℕ) : ℝ) * Real.exp |β| := mul_lt_mul_of_pos_left hexp hm_pos
  rw [origBernoulliWeight_def, origBernoulliWeight_def]
  simp only [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
  calc
    (((m : ℕ) : ℝ) + 1) * Real.exp (β * (((m : ℕ) : ℝ) + 1))
      < (((m : ℕ) : ℝ) * Real.exp |β|) * Real.exp (β * (((m : ℕ) : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
    _ = ((m : ℕ) : ℝ) * (Real.exp (β * (((m : ℕ) : ℝ) + 1)) * Real.exp |β|) := by ring
    _ = ((m : ℕ) : ℝ) * Real.exp (β * ((m : ℕ) : ℝ)) := by rw [exp_mul_exp_abs hβ m]

private lemma origBernoulliWeight_lt_succ {β : ℝ} (hβ : β < 0) (m : ℕ+)
    (hm : ((m : ℝ) + 1) ≤ 1 / |β|) : origBernoulliWeight β m < origBernoulliWeight β (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
  have hb_pos : 0 < |β| := abs_pos.mpr hβ.ne
  have hm1_pos : (0 : ℝ) < ((m : ℕ) : ℝ) + 1 := by positivity
  have hb_le : |β| ≤ 1 / (((m : ℕ) : ℝ) + 1) := (le_div_iff₀ hm1_pos).mpr (by
    calc
      |β| * (((m : ℕ) : ℝ) + 1) = (((m : ℕ) : ℝ) + 1) * |β| := by ring
      _ ≤ (1 / |β|) * |β| := mul_le_mul_of_nonneg_right hm hb_pos.le
      _ = 1 := by field_simp [hb_pos.ne'])
  have hexp_lt : Real.exp |β| < (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ) := by
    have hbd := Real.exp_bound_div_one_sub_of_interval' (one_div_pos.mpr hm1_pos)
      ((div_lt_one hm1_pos).mpr (by linarith))
    have hsub : 1 / (1 - 1 / (((m : ℕ) : ℝ) + 1)) = (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    exact (Real.exp_le_exp.mpr hb_le).trans_lt (hbd.trans_eq hsub)
  have hmul : ((m : ℕ) : ℝ) * Real.exp |β| < ((m : ℕ) : ℝ) + 1 := by
    calc
      ((m : ℕ) : ℝ) * Real.exp |β| < ((m : ℕ) : ℝ) * ((((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hexp_lt hm_pos
      _ = ((m : ℕ) : ℝ) + 1 := by field_simp [hm_pos.ne']
  rw [origBernoulliWeight_def, origBernoulliWeight_def]
  simp only [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
  calc
    ((m : ℕ) : ℝ) * Real.exp (β * ((m : ℕ) : ℝ))
      = (((m : ℕ) : ℝ) * Real.exp |β|) * Real.exp (β * (((m : ℕ) : ℝ) + 1)) := by
        rw [← exp_mul_exp_abs hβ m]; ring
    _ < (((m : ℕ) : ℝ) + 1) * Real.exp (β * (((m : ℕ) : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hmul (Real.exp_pos _)

/-- Integer bracket for any stochastically optimal toss count `n_opt` in the original Bernoulli
game: `⌊1 / |β|⌋ ≤ n_opt ≤ ⌊1 / |β|⌋ + 1`. -/
theorem isOptimalTossCount_mem_floor_bracket {β : ℝ} (hβ : β < 0) {n_opt : ℕ+}
    (hopt : IsOptimalTossCount β n_opt) :
    Nat.floor (1 / |β|) ≤ (n_opt : ℕ) ∧ (n_opt : ℕ) ≤ Nat.floor (1 / |β|) + 1 := by
  set k : ℕ := Nat.floor (1 / |β|)
  have hk_lt : 1 / |β| < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / |β|)
  constructor
  · by_contra hlt
    have hn_lt : (n_opt : ℕ) < k := Nat.lt_of_not_le hlt
    have hk_le : (k : ℝ) ≤ 1 / |β| := Nat.floor_le (div_nonneg zero_le_one (abs_nonneg β))
    have hn_succ : ((n_opt : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn_lt
    exact (origBernoulliWeight_lt_succ hβ n_opt (by linarith)).not_ge (hopt (n_opt + 1))
  · by_contra hgt
    have hn_gt : k + 1 < (n_opt : ℕ) := Nat.lt_of_not_le hgt
    have hm_pos : 0 < (n_opt : ℕ) - 1 := by have := n_opt.pos; omega
    let m : ℕ+ := ⟨(n_opt : ℕ) - 1, hm_pos⟩
    have hm : 1 / |β| < (m : ℝ) :=
      hk_lt.trans_le (by exact_mod_cast (show k + 1 ≤ (n_opt : ℕ) - 1 by omega))
    have hdec := origBernoulliWeight_succ_lt hβ m hm
    have h1 : m + 1 = n_opt := by
      apply PNat.coe_injective
      change (m : ℕ) + 1 = (n_opt : ℕ)
      exact Nat.sub_add_cancel n_opt.pos
    rw [h1] at hdec
    exact hdec.not_ge (hopt m)

/-! ### Moments, variance, standard deviation, and belief-parameter equation -/

/-- First moment (mean utility) `⟨U_n⟩ = ∑' n : ℕ+, n * p(L_n)` in the original Bernoulli game. -/
noncomputable def origMeanUtility (β : ℝ) : ℝ :=
  ∑' n : ℕ+, (n : ℝ) * origLotteryProb β n

lemma origMeanUtility_def (β : ℝ) :
    origMeanUtility β = ∑' n : ℕ+, (n : ℝ) * origLotteryProb β n := by rfl

/-- Second moment `⟨U_n^2⟩ = ∑' n : ℕ+, n^2 * p(L_n)` in the original Bernoulli game. -/
noncomputable def origSecondMoment (β : ℝ) : ℝ :=
  ∑' n : ℕ+, (n : ℝ) ^ 2 * origLotteryProb β n

lemma origSecondMoment_def (β : ℝ) :
    origSecondMoment β = ∑' n : ℕ+, (n : ℝ) ^ 2 * origLotteryProb β n := by rfl

/-- Variance `var(U_n) = ⟨U_n^2⟩ - ⟨U_n⟩^2` in the original Bernoulli game. -/
noncomputable def origVariance (β : ℝ) : ℝ :=
  origSecondMoment β - origMeanUtility β ^ 2

lemma origVariance_def (β : ℝ) :
    origVariance β = origSecondMoment β - origMeanUtility β ^ 2 := by rfl

/-- Standard deviation `σ = √(var(U_n))` in the original Bernoulli game. -/
noncomputable def origStdDev (β : ℝ) : ℝ :=
  Real.sqrt (origVariance β)

lemma origStdDev_def (β : ℝ) :
    origStdDev β = Real.sqrt (origVariance β) := by rfl

/-- Expression of `origMeanUtility` directly in terms of `origLotteryPMF`. -/
lemma origMeanUtility_eq_pmf {β : ℝ} (hβ : β < 0) :
    origMeanUtility β = ∑' n : ℕ+, (n : ℝ) * (origLotteryPMF β hβ n).toReal :=
  tsum_congr fun n ↦ by rw [origLotteryPMF_toReal]

/-- Expression of `origSecondMoment` directly in terms of `origLotteryPMF`. -/
lemma origSecondMoment_eq_pmf {β : ℝ} (hβ : β < 0) :
    origSecondMoment β = ∑' n : ℕ+, (n : ℝ) ^ 2 * (origLotteryPMF β hβ n).toReal :=
  tsum_congr fun n ↦ by rw [origLotteryPMF_toReal]

private lemma origMeanUtility_eq_div_exp {β : ℝ} (hβ : β < 0) :
    origMeanUtility β = (1 + Real.exp β) / (1 - Real.exp β) := by
  have hsum2 : (∑' n : ℕ+, (n : ℝ) ^ 2 * Real.exp (β * (n : ℝ))) =
      Real.exp β * (1 + Real.exp β) / (1 - Real.exp β) ^ 3 :=
    (tsum_pnat_pow_mul_exp_pow (by decide : 0 < 2) β).trans
      (tsum_sq_mul_geometric_of_norm_lt_one (norm_exp_lt_one hβ))
  have hmean : origMeanUtility β =
      (∑' n : ℕ+, (n : ℝ) ^ 2 * Real.exp (β * (n : ℝ))) / origPartitionZ β := by
    rw [origMeanUtility_def, ← tsum_div_const]
    exact tsum_congr fun n ↦ by rw [origLotteryProb_def, origBernoulliWeight_def]; ring
  rw [hmean, hsum2, origPartitionZ_eq_exp_div hβ]
  have hexp : Real.exp β ≠ 0 := (Real.exp_pos _).ne'
  have hsub : 1 - Real.exp β ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hβ).ne'
  field_simp

/-- Closed form `⟨U_n⟩ = coth(|β| / 2) = cosh(|β| / 2) / sinh(|β| / 2)` for `β < 0`. -/
theorem origMeanUtility_eq_coth {β : ℝ} (hβ : β < 0) :
    origMeanUtility β = Real.cosh (|β| / 2) / Real.sinh (|β| / 2) := by
  rw [origMeanUtility_eq_div_exp hβ, one_add_exp_eq hβ, one_sub_exp_eq hβ]
  have he : Real.exp (-(|β| / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sinh (|β| / 2) ≠ 0 := (sinh_half_abs_pos hβ).ne'
  field_simp

/-- Second-moment identity `⟨U_n^2⟩ = (3 * ⟨U_n⟩^2 - 1) / 2` for `β < 0`. -/
theorem origSecondMoment_eq {β : ℝ} (hβ : β < 0) :
    origSecondMoment β = (3 * origMeanUtility β ^ 2 - 1) / 2 := by
  have hsum3 : (∑' n : ℕ+, (n : ℝ) ^ 3 * Real.exp (β * (n : ℝ))) =
      Real.exp β * (1 + 4 * Real.exp β + Real.exp β ^ 2) / (1 - Real.exp β) ^ 4 := by
    have hgeom := (tsum_pnat_pow_mul_exp_pow (by decide : 0 < 3) β).trans
      (tsum_pow_mul_geometric_of_norm_lt_one 3 (norm_exp_lt_one hβ))
    have hs0 : Nat.stirlingSecond 3 0 = 0 := by decide
    have hs1 : Nat.stirlingSecond 3 1 = 1 := by decide
    have hs2 : Nat.stirlingSecond 3 2 = 3 := by decide
    have hs3 : Nat.stirlingSecond 3 3 = 1 := by decide
    have hsub : 1 - Real.exp β ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hβ).ne'
    refine hgeom.trans ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hs0, hs1, hs2, hs3]
    norm_num [Nat.factorial]
    field_simp
    ring
  have hsec : origSecondMoment β =
      (∑' n : ℕ+, (n : ℝ) ^ 3 * Real.exp (β * (n : ℝ))) / origPartitionZ β := by
    rw [origSecondMoment_def, ← tsum_div_const]
    exact tsum_congr fun n ↦ by rw [origLotteryProb_def, origBernoulliWeight_def]; ring
  rw [hsec, hsum3, origPartitionZ_eq_exp_div hβ, origMeanUtility_eq_div_exp hβ]
  have hexp : Real.exp β ≠ 0 := (Real.exp_pos _).ne'
  have hsub : 1 - Real.exp β ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hβ).ne'
  field_simp
  ring

/-- Variance identity `var(U_n) = (⟨U_n⟩^2 - 1) / 2` for `β < 0`. -/
theorem origVariance_eq {β : ℝ} (hβ : β < 0) :
    origVariance β = (origMeanUtility β ^ 2 - 1) / 2 := by
  rw [origVariance_def, origSecondMoment_eq hβ]
  ring

/-- Closed form `var(U_n) = (2 * sinh^2 (|β| / 2))⁻¹` for `β < 0`. -/
theorem origVariance_eq_inv_two_sinh_sq {β : ℝ} (hβ : β < 0) :
    origVariance β = (2 * Real.sinh (|β| / 2) ^ 2)⁻¹ := by
  rw [origVariance_eq hβ, origMeanUtility_eq_coth hβ]
  have hs : Real.sinh (|β| / 2) ≠ 0 := (sinh_half_abs_pos hβ).ne'
  have hcosh : Real.cosh (|β| / 2) ^ 2 - Real.sinh (|β| / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (|β| / 2)
  field_simp
  linarith

/-- Closed form `σ = (√2 * sinh(|β| / 2))⁻¹` of the standard deviation for `β < 0`. -/
theorem origStdDev_eq {β : ℝ} (hβ : β < 0) :
    origStdDev β = (Real.sqrt 2 * Real.sinh (|β| / 2))⁻¹ := by
  rw [origStdDev_def, origVariance_eq_inv_two_sinh_sq hβ, Real.sqrt_inv]
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq (sinh_half_abs_pos hβ).le]

/-- Equivalence between the self-consistent disbelief closure `β = -σ` and the transcendental
equation `√2 * |β| * sinh(|β| / 2) = 1` for `β < 0`. -/
theorem disbelief_eq_neg_stdDev_iff {β : ℝ} (hβ : β < 0) :
    β = -origStdDev β ↔ Real.sqrt 2 * |β| * Real.sinh (|β| / 2) = 1 := by
  rw [origStdDev_eq hβ]
  have hr_pos : 0 < Real.sqrt 2 * Real.sinh (|β| / 2) :=
    mul_pos (Real.sqrt_pos.mpr two_pos) (sinh_half_abs_pos hβ)
  have habs : |β| = -β := abs_of_neg hβ
  constructor
  · intro h
    have hinv : |β| = (Real.sqrt 2 * Real.sinh (|β| / 2))⁻¹ := by linarith
    have hmul : |β| * (Real.sqrt 2 * Real.sinh (|β| / 2)) = 1 :=
      (congrArg (· * (Real.sqrt 2 * Real.sinh (|β| / 2))) hinv).trans
        (inv_mul_cancel₀ hr_pos.ne')
    linarith
  · intro h
    have hinv : |β| = (Real.sqrt 2 * Real.sinh (|β| / 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linarith)
    linarith

private lemma sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.4143 : ℝ) :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma abs_sinh_sub_taylor5_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6 * 7 / 4320 := by
  have hpos := Real.exp_bound hx (n := 6) (by decide)
  have hneg := Real.exp_bound (x := -x) (by simpa using hx) (n := 6) (by decide)
  have hsum_pos : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hsum_neg : (∑ m ∈ Finset.range 6, (-x) ^ m / (m.factorial : ℝ)) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  rw [hsum_pos] at hpos
  rw [hsum_neg, abs_neg] at hneg
  norm_num [Nat.factorial] at hpos hneg
  have hsinh : Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) -
        (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [hsinh, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri : |((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) -
      (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)))| ≤
      |x| ^ 6 * (7 / 4320) + |x| ^ 6 * (7 / 4320) := (abs_sub _ _).trans (add_le_add hpos hneg)
  linarith

private lemma disbelief_criterion_strictMonoOn :
    StrictMonoOn (fun b : ℝ ↦ Real.sqrt 2 * b * Real.sinh (b / 2)) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := ha
  have hsinh_le : Real.sinh (a / 2) < Real.sinh (b / 2) := Real.sinh_strictMono (by linarith)
  have hsinh_nonneg : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hprod : a * Real.sinh (a / 2) < b * Real.sinh (b / 2) := by
    rcases eq_or_lt_of_le ha0 with rfl | _
    · simpa using mul_pos hab (Real.sinh_pos_iff.mpr (div_pos hab two_pos))
    · exact mul_lt_mul' hab.le hsinh_le hsinh_nonneg (lt_of_le_of_lt ha0 hab)
  calc
    Real.sqrt 2 * a * Real.sinh (a / 2) = Real.sqrt 2 * (a * Real.sinh (a / 2)) := by ring
    _ < Real.sqrt 2 * (b * Real.sinh (b / 2)) :=
      mul_lt_mul_of_pos_left hprod (Real.sqrt_pos.mpr two_pos)
    _ = Real.sqrt 2 * b * Real.sinh (b / 2) := by ring

private lemma disbelief_criterion_at_lower :
    Real.sqrt 2 * (1.156 : ℝ) * Real.sinh ((1.156 : ℝ) / 2) < 1 := by
  have h1 := (abs_sub_le_iff.mp (abs_sinh_sub_taylor5_le (x := (1.156 : ℝ) / 2) (by norm_num))).1
  norm_num at h1
  have hsinh_ub : Real.sinh ((1.156 : ℝ) / 2) ≤ (0.6108 : ℝ) := by linarith
  have hr2 : Real.sqrt 2 < 1.4143 := sqrt_two_bounds.2
  calc
    Real.sqrt 2 * (1.156 : ℝ) * Real.sinh ((1.156 : ℝ) / 2)
      ≤ Real.sqrt 2 * (1.156 : ℝ) * 0.6108 :=
        mul_le_mul_of_nonneg_left hsinh_ub (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))
    _ < 1.4143 * 1.156 * 0.6108 := by nlinarith
    _ < 1 := by norm_num

private lemma disbelief_criterion_at_upper :
    1 < Real.sqrt 2 * (1.158 : ℝ) * Real.sinh ((1.158 : ℝ) / 2) := by
  have h2 := (abs_sub_le_iff.mp (abs_sinh_sub_taylor5_le (x := (1.158 : ℝ) / 2) (by norm_num))).2
  norm_num at h2
  have hsinh_lb : (0.6118 : ℝ) ≤ Real.sinh ((1.158 : ℝ) / 2) := by linarith
  have hr2 : 1.4142 < Real.sqrt 2 := sqrt_two_bounds.1
  calc
    1 < 1.4142 * (1.158 : ℝ) * 0.6118 := by norm_num
    _ < Real.sqrt 2 * (1.158 : ℝ) * 0.6118 := by nlinarith
    _ ≤ Real.sqrt 2 * (1.158 : ℝ) * Real.sinh ((1.158 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsinh_lb (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))

/-- Existence and uniqueness of the positive fixed point `|β*| > 0` satisfying
`√2 * |β*| * sinh(|β*| / 2) = 1`. -/
theorem existsUnique_disbelief_fixedPoint :
    ∃! b : ℝ, 0 < b ∧ Real.sqrt 2 * b * Real.sinh (b / 2) = 1 := by
  let g : ℝ → ℝ := fun b ↦ Real.sqrt 2 * b * Real.sinh (b / 2)
  have hcont : ContinuousOn g (Set.Icc (1.156 : ℝ) (1.158 : ℝ)) :=
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_sinh.comp (continuous_id.div_const 2))).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (g 1.156) (g 1.158) :=
    ⟨disbelief_criterion_at_lower.le, disbelief_criterion_at_upper.le⟩
  obtain ⟨b, hb_icc, hb_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1.156 : ℝ) ≤ 1.158) hcont hmem
  refine ⟨b, ⟨lt_of_lt_of_le (by norm_num) hb_icc.1, hb_eq⟩, ?_⟩
  rintro b' ⟨hb'_pos, hb'_eq⟩
  exact disbelief_criterion_strictMonoOn.injOn hb'_pos.le (le_trans (by norm_num) hb_icc.1)
    (hb'_eq.trans hb_eq.symm)

/-- Tight numerical enclosure `1.156 < |β*| < 1.158` for the unique positive disbelief fixed
point. -/
theorem disbelief_fixedPoint_bounds {b : ℝ} (hb_pos : 0 < b)
    (hb_eq : Real.sqrt 2 * b * Real.sinh (b / 2) = 1) :
    (1.156 : ℝ) < b ∧ b < (1.158 : ℝ) := by
  have hlt1 : Real.sqrt 2 * (1.156 : ℝ) * Real.sinh ((1.156 : ℝ) / 2) <
      Real.sqrt 2 * b * Real.sinh (b / 2) := hb_eq ▸ disbelief_criterion_at_lower
  have hlt2 : Real.sqrt 2 * b * Real.sinh (b / 2) <
      Real.sqrt 2 * (1.158 : ℝ) * Real.sinh ((1.158 : ℝ) / 2) :=
    hb_eq ▸ disbelief_criterion_at_upper
  exact ⟨(disbelief_criterion_strictMonoOn.lt_iff_lt (by norm_num) hb_pos.le).mp hlt1,
    (disbelief_criterion_strictMonoOn.lt_iff_lt hb_pos.le (by norm_num)).mp hlt2⟩

/-- At the self-consistent disbelief fixed point `β = -σ`, the unique stochastically optimal
lottery in the original Bernoulli game is `n_opt = 1` (a single toss). -/
theorem isOptimalTossCount_eq_one_of_disbelief_root {β : ℝ} (hβ : β < 0)
    (hroot : β = -origStdDev β) {n_opt : ℕ+} (hopt : IsOptimalTossCount β n_opt) :
    n_opt = 1 := by
  have heq : Real.sqrt 2 * |β| * Real.sinh (|β| / 2) = 1 :=
    (disbelief_eq_neg_stdDev_iff hβ).mp hroot
  obtain ⟨hlo, _⟩ := disbelief_fixedPoint_bounds (abs_pos.mpr hβ.ne) heq
  have hinv_lt : 1 / |β| < 1 := (div_lt_one (abs_pos.mpr hβ.ne)).mpr (by linarith)
  have hfloor : Nat.floor (1 / |β|) = 0 := Nat.floor_eq_zero.mpr hinv_lt
  obtain ⟨_, hle⟩ := isOptimalTossCount_mem_floor_bracket hβ hopt
  rw [hfloor, zero_add] at hle
  exact PNat.coe_injective (le_antisymm hle n_opt.pos)

/-- Non-vacuity witness: there exists a negative belief parameter `β < 0` solving the
self-consistent disbelief equation `β = -σ`, satisfying `1.156 < |β| < 1.158`, for which
`origLotteryPMF β hβ` is uniquely maximized at `n_opt = 1`, with finite mean utility `> 1`
and strictly positive variance. -/
theorem paradoxResolution_nonvacuous_witness :
    ∃ (β : ℝ) (hβ : β < 0),
      β = -origStdDev β ∧
      (1.156 : ℝ) < |β| ∧ |β| < (1.158 : ℝ) ∧
      IsOptimalTossCount β 1 ∧
      (∀ n : ℕ+, origLotteryPMF β hβ n ≤ origLotteryPMF β hβ 1) ∧
      1 < origMeanUtility β ∧
      0 < origVariance β := by
  obtain ⟨b, ⟨hb_pos, hb_eq⟩, _⟩ := existsUnique_disbelief_fixedPoint
  have hβ : -b < 0 := neg_neg_of_pos hb_pos
  have habs : |-b| = b := by rw [abs_neg, abs_of_pos hb_pos]
  have hroot : -b = -origStdDev (-b) := by
    rw [disbelief_eq_neg_stdDev_iff hβ, habs]; exact hb_eq
  obtain ⟨hlo, hhi⟩ := disbelief_fixedPoint_bounds hb_pos hb_eq
  obtain ⟨n_opt, hn_opt⟩ := exists_isOptimalTossCount hβ
  have hn1 : n_opt = 1 := isOptimalTossCount_eq_one_of_disbelief_root hβ hroot hn_opt
  subst hn1
  have hvar_pos : 0 < origVariance (-b) := by
    rw [origVariance_eq_inv_two_sinh_sq hβ]
    have hs : 0 < Real.sinh (|-b| / 2) := sinh_half_abs_pos hβ
    positivity
  have hmean_gt : 1 < origMeanUtility (-b) := by
    have hvar : origVariance (-b) = (origMeanUtility (-b) ^ 2 - 1) / 2 := origVariance_eq hβ
    have hmean_nonneg : 0 ≤ origMeanUtility (-b) := by
      rw [origMeanUtility_eq_coth hβ]
      exact div_nonneg (Real.cosh_pos _).le (sinh_half_abs_pos hβ).le
    nlinarith
  refine ⟨-b, hβ, hroot, ?_, ?_, hn_opt,
    (isOptimalTossCount_iff_pmf hβ 1).mp hn_opt, hmean_gt, hvar_pos⟩ <;> rwa [habs]

end Papers.arxiv_2111_14635
