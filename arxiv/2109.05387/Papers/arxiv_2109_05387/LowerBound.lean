module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Levin, Chandan Tankala, "Fast
   mixing of a randomized shift-register Markov chain", arXiv:2109.05387,
   https://arxiv.org/abs/2109.05387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2109_05387.Defs

/-!
# Randomized Shift-Register Markov Chain on the Hypercube: Lower Bound

Expected Hamming weight recursion, exact pre-cutoff mean formula, coordinatewise bounded
differences for driving-sequence trajectories, Efron–Stein variance bound, stationary Hamming
weight moments, quantitative Chebyshev total-variation lower bound, and pre-cutoff convergence to
`1` for the randomized linear shift-register Markov chain on `Fin n → ZMod 2`.

## Main declarations

* `shiftRegisterWeightMean`, `shiftRegisterCoordProb`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightMean_eq_sum_coordProb`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterChain_last_coord_of_pos`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_succ_last`,
  `Papers.arxiv_2109_05387.hammingNorm_shiftRegisterStep`,
  `Papers.arxiv_2109_05387.hammingNorm_shiftRegisterTrajectory_succ`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterChain_coord_of_lt`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_succ_of_lt`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterChain_hammingNorm_of_pos`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightMean_succ`.
* `Papers.arxiv_2109_05387.shiftRegisterCoordProb_zero_of_add_lt`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_zero_first_of_lt`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_of_add_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_self_first`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_self_first_ne`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_two_two_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterCoordProb_two_two_ne`.
* `weightMean_recurrence_eq`, `shiftRegisterWeightMean_zero_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightMean_zero_le`.
* `Papers.arxiv_2109_05387.abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit`,
  `Papers.arxiv_2109_05387.abs_hammingNorm_shiftRegisterTrajectory_update_bit_le`,
  `Papers.arxiv_2109_05387.abs_hammingNorm_shiftRegisterTrajectory_update_coord_le`,
  `Papers.arxiv_2109_05387.abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_coord`,
  `Papers.arxiv_2109_05387.hasBoundedDifferences_hammingNorm_drivingTrajectory`,
  `Papers.arxiv_2109_05387.variance_hammingNorm_drivingTrajectory_le_two_mul`,
  `Papers.arxiv_2109_05387.variance_hammingNorm_drivingTrajectory_le`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightVar`,
  `Papers.arxiv_2109_05387.variance_hammingNorm_drivingTrajectory_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightVar_le_two_mul`,
  `Papers.arxiv_2109_05387.shiftRegisterWeightVar_le`.
* `Papers.arxiv_2109_05387.sum_uniformDist_mul_hammingNorm`,
  `Papers.arxiv_2109_05387.sum_uniformDist_mul_hammingNorm_sub_sq`,
  `Papers.arxiv_2109_05387.le_tvDistVec_shiftRegisterChain_pow_zero`,
  `Papers.arxiv_2109_05387.tendsto_tvDistVec_shiftRegisterChain_zero_of_div_sqrt_atTop`,
  `Papers.arxiv_2109_05387.tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop`,
  `Papers.arxiv_2109_05387.tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow`,
  `Papers.arxiv_2109_05387.tendsto_shiftRegisterTvProfile_of_rpow`,
  `Papers.arxiv_2109_05387.tendsto_tvDistVec_shiftRegisterChain_zero_floor_sub_rpow`,
  `Papers.arxiv_2109_05387.tendsto_shiftRegisterTvProfile_floor_sub_rpow`,
  `Papers.arxiv_2109_05387.tendsto_tvDistVec_shiftRegisterChain_zero_sub_ceil_rpow`,
  `Papers.arxiv_2109_05387.tendsto_shiftRegisterTvProfile_sub_ceil_rpow`,
  `Papers.arxiv_2109_05387.tendsto_tvDistVec_shiftRegisterChain_zero_sub_floor_rpow`,
  `Papers.arxiv_2109_05387.tendsto_shiftRegisterTvProfile_sub_floor_rpow`.

## Source correspondence

`hypercube_revised.tex`:
* `\label{eq:4.1}`: `hammingNorm_shiftRegisterStep`, `hammingNorm_shiftRegisterTrajectory_succ`.
* `\label{section:4}`, `\label{eq:4.2}`, `\label{eq:4.3}`:
  `shiftRegisterWeightMean`, `shiftRegisterCoordProb`, `shiftRegisterWeightMean_eq_sum_coordProb`,
  `sum_shiftRegisterChain_last_coord_of_pos`, `shiftRegisterCoordProb_succ_last`,
  `sum_shiftRegisterChain_coord_of_lt`, `shiftRegisterCoordProb_succ_of_lt`,
  `sum_shiftRegisterChain_hammingNorm_of_pos`, `shiftRegisterWeightMean_succ`.
* `\label{eq:4.4}`: `shiftRegisterCoordProb_zero_of_add_lt`,
  `shiftRegisterCoordProb_zero_first_of_lt`, `shiftRegisterCoordProb_of_add_eq`,
  `shiftRegisterCoordProb_self_first`, `shiftRegisterCoordProb_self_first_ne`,
  `shiftRegisterCoordProb_two_two_eq`, `shiftRegisterCoordProb_two_two_ne`.
* `\label{eq:4.5}`, `\label{lemma:4.1}`, `\label{eq:4.18}`: `weightMean_recurrence_eq`,
  `shiftRegisterWeightMean_zero_eq`, `shiftRegisterWeightMean_zero_le`.
* `\label{lemma:4.2}`, `\label{lemma:4.3}`, `\label{lem:BDI}`:
  `abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit`,
  `abs_hammingNorm_shiftRegisterTrajectory_update_bit_le`,
  `abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_coord`,
  `abs_hammingNorm_shiftRegisterTrajectory_update_coord_le`,
  `hasBoundedDifferences_hammingNorm_drivingTrajectory`,
  `variance_hammingNorm_drivingTrajectory_le_two_mul`,
  `variance_hammingNorm_drivingTrajectory_le`, `shiftRegisterWeightVar`,
  `variance_hammingNorm_drivingTrajectory_eq`, `shiftRegisterWeightVar_le_two_mul`,
  `shiftRegisterWeightVar_le`.
* `\label{eq:statmom}`, `\label{thm:main}`(ii): `sum_uniformDist_mul_hammingNorm`,
  `sum_uniformDist_mul_hammingNorm_sub_sq`, `le_tvDistVec_shiftRegisterChain_pow_zero`,
  `tendsto_tvDistVec_shiftRegisterChain_zero_of_div_sqrt_atTop`,
  `tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop`,
  `tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow`, `tendsto_shiftRegisterTvProfile_of_rpow`,
  `tendsto_tvDistVec_shiftRegisterChain_zero_floor_sub_rpow`,
  `tendsto_shiftRegisterTvProfile_floor_sub_rpow`,
  `tendsto_tvDistVec_shiftRegisterChain_zero_sub_ceil_rpow`,
  `tendsto_shiftRegisterTvProfile_sub_ceil_rpow`,
  `tendsto_tvDistVec_shiftRegisterChain_zero_sub_floor_rpow`,
  `tendsto_shiftRegisterTvProfile_sub_floor_rpow`.

## Formalization notes

In Equation (24) (`hypercube_revised.tex`, lines 579–599), the
paper asserts that when $X_0 = 0$, for $t \le n$,
$\mathbb{P}(X_t^{(1)} = 1) = \frac{1}{2}[1 - (1 - \frac{1}{n})^t]$ by tracing coordinate $1$ back
through coordinates $2, 3, \ldots, t + 1$ at times $t, t - 1, \ldots, 1$. At the boundary $t = n$,
coordinate $t + 1 = n + 1$ does not exist: at step $1$, the last coordinate $X_1^{(n)}$ is already
set to the parity bit $\bigoplus_{i=1}^n X_0^{(i)} \oplus R_1 = R_1 \sim \mathrm{Bernoulli}(1/2)$,
and shifting left $n - 1$ times preserves marginal probability $1/2$, so
$\mathbb{P}_0(X_n^{(1)} = 1) = \frac{1}{2} \neq \frac{1}{2}[1 - (1 - \frac{1}{n})^n]$ for every
$n \ge 2$ (for instance at $n = 2, t = 2$, the actual probability is $1/2$ whereas the formula gives
$3/8$). We prove:
1. the sharp repaired formula `shiftRegisterCoordProb_zero_first_of_lt` for all $t < n$;
2. the exact boundary identity `shiftRegisterCoordProb_self_first` (`= 1 / 2` at $t = n$ for every
   $n > 0$ and every initial state $x_0$);
3. the general refutation `shiftRegisterCoordProb_self_first_ne` for all $n \ge 2$ and the concrete
   $n = 2, t = 2$ counterexample `shiftRegisterCoordProb_two_two_ne`.
Notably, `shiftRegisterWeightMean_zero_eq` (Lemma 4) still holds for all $t \le n$
inclusive, because Equation (23) at step $t + 1 \le n$ only invokes Equation (24) at indices
strictly below $n$.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2109_05387

/-! ### 1. Hamming weight expectation and one-step coordinate / weight recursions -/

section HammingWeightRecursion

/-- Expected Hamming weight $\mu_t = \mathbb{E}_{x_0}[W_t]$ of `shiftRegisterChain n` after `t`
steps starting from `x₀`. -/
noncomputable def shiftRegisterWeightMean (n t : ℕ) (x₀ : Fin n → ZMod 2) : ℝ :=
  ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * (hammingNorm y : ℝ)

lemma shiftRegisterWeightMean_def (n t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightMean n t x₀ =
      ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * (hammingNorm y : ℝ) := rfl

@[simp, grind =] lemma shiftRegisterWeightMean_zero (n : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightMean n 0 x₀ = (hammingNorm x₀ : ℝ) := by
  rw [shiftRegisterWeightMean_def, pow_zero, Fintype.sum_eq_single x₀]
  · simp
  · intro y hy; simp [Matrix.one_apply_ne hy.symm]

/-- Marginal probability $\mathbb{P}_{x_0}(X_t^{(i)} = 1)$ that coordinate `i` equals `1` after `t`
steps of `shiftRegisterChain n` starting from `x₀`. -/
noncomputable def shiftRegisterCoordProb (n t : ℕ) (x₀ : Fin n → ZMod 2) (i : Fin n) : ℝ :=
  ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * (if y i = 1 then 1 else 0)

lemma shiftRegisterCoordProb_def (n t : ℕ) (x₀ : Fin n → ZMod 2) (i : Fin n) :
    shiftRegisterCoordProb n t x₀ i =
      ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * (if y i = 1 then 1 else 0) := rfl

@[simp, grind =] lemma shiftRegisterCoordProb_zero (n : ℕ) (x₀ : Fin n → ZMod 2) (i : Fin n) :
    shiftRegisterCoordProb n 0 x₀ i = if x₀ i = 1 then 1 else 0 := by
  rw [shiftRegisterCoordProb_def, pow_zero, Fintype.sum_eq_single x₀]
  · simp
  · intro y hy; simp [Matrix.one_apply_ne hy.symm]

/-- The expected Hamming weight after `t` steps equals the sum of the marginal coordinate
probabilities across `Fin n`. -/
theorem shiftRegisterWeightMean_eq_sum_coordProb (n t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightMean n t x₀ = ∑ i : Fin n, shiftRegisterCoordProb n t x₀ i := by
  simp_rw [shiftRegisterWeightMean_def, shiftRegisterCoordProb_def, hammingNorm_zmod2_eq_sum_ite,
    mul_sum]; exact sum_comm

private lemma sum_shiftRegisterChain_pow_succ_mul {n : ℕ} (t : ℕ) (x₀ : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, (shiftRegisterChain n ^ (t + 1)) x₀ y * g y =
      ∑ z, (shiftRegisterChain n ^ t) x₀ z * ∑ y, shiftRegisterChain n z y * g y := by
  simp_rw [pow_succ, Matrix.mul_apply, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma sum_zmod2_ite_add_eq_one (a : ZMod 2) :
    ∑ r : ZMod 2, (if a + r = 1 then (1 : ℝ) else 0) = 1 := by
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]

/-- One-step conditional probability that the last coordinate `⟨n - 1, _⟩` equals `1` under
`shiftRegisterChain n` (`0 < n`) is identically `1 / 2` for every current state `x`. -/
theorem sum_shiftRegisterChain_last_coord_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2,
      shiftRegisterChain n x y * (if y ⟨n - 1, by omega⟩ = 1 then 1 else 0) = 1 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let k : Fin n := ⟨n - 1, by omega⟩
  rw [sum_shiftRegisterChain_mul_of_pos hn x (fun y ↦ if y k = 1 then (1 : ℝ) else 0)]
  have hinterior (i : Fin n) :
      ∑ r : ZMod 2, (if shiftRegisterMap (x + Pi.single i r) k = 1 then (1 : ℝ) else 0) = 1 := by
    have hmap (r : ZMod 2) : shiftRegisterMap (x + Pi.single i r) k = (∑ j, x j) + r := by
      rw [shiftRegisterMap_apply_of_eq _ k (by dsimp [k]; omega)]
      simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
    simp_rw [hmap]; exact sum_zmod2_ite_add_eq_one (∑ j, x j)
  simp_rw [hinterior, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn0]

/-- After any positive number of steps `t + 1` (`0 < n`), the last coordinate `⟨n - 1, _⟩` has
marginal probability `1 / 2` regardless of the initial state `x₀`. -/
theorem shiftRegisterCoordProb_succ_last {n : ℕ} (hn : 0 < n) (t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterCoordProb n (t + 1) x₀ ⟨n - 1, by omega⟩ = 1 / 2 := by
  rw [shiftRegisterCoordProb_def, sum_shiftRegisterChain_pow_succ_mul]
  simp_rw [sum_shiftRegisterChain_last_coord_of_pos hn, ← sum_mul,
    ((isStochasticMatrix_shiftRegisterChain n).pow t).row_sum x₀, one_mul]

/-- Pathwise Hamming-weight decomposition of a single driving step `shiftRegisterStep x r u`
(`0 < n`), splitting non-initial coordinates into unchosen (`u ≠ j`) and updated (`u = j`) cases
plus the parity-check indicator at the last coordinate `⟨n - 1, _⟩`. -/
theorem hammingNorm_shiftRegisterStep {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (r : ZMod 2) (u : Fin n) :
    (hammingNorm (shiftRegisterStep x r u) : ℝ) =
      (∑ j ∈ univ.erase ⟨0, hn⟩,
        ((if x j = 1 then (1 : ℝ) else 0) * (if u ≠ j then 1 else 0) +
          (if x j + r = 1 then (1 : ℝ) else 0) * (if u = j then 1 else 0))) +
      (if shiftRegisterStep x r u ⟨n - 1, by omega⟩ = 1 then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have herase (g : Fin (m + 1) → ℝ) : ∑ j ∈ univ.erase ⟨0, hn⟩, g j = ∑ i : Fin m, g i.succ :=
    add_left_cancel
      ((add_sum_erase univ g (mem_univ (0 : Fin (m + 1)))).trans (Fin.sum_univ_succ g))
  rw [hammingNorm_zmod2_eq_sum_ite, Fin.sum_univ_castSucc, herase]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shiftRegisterStep_def, shiftRegisterMap_apply_of_lt _ i.castSucc (Nat.succ_lt_succ i.isLt),
    Pi.add_apply]
  change (if x i.succ + (Pi.single u r : Fin (m + 1) → ZMod 2) i.succ = 1 then (1 : ℝ) else 0) = _
  by_cases hu : u = i.succ
  · subst hu; simp
  · simp [hu]

/-- Pathwise Hamming-weight recursion at step `t + 1` (`0 < n`) for `shiftRegisterTrajectory x₀ r u`
in terms of the step-`t` state `shiftRegisterTrajectory x₀ (Fin.init r) (Fin.init u)` and the
`(t + 1)`-st driving pair `(r (Fin.last t), u (Fin.last t))`. -/
theorem hammingNorm_shiftRegisterTrajectory_succ {n : ℕ} (hn : 0 < n) (t : ℕ)
    (x₀ : Fin n → ZMod 2) (r : Fin (t + 1) → ZMod 2) (u : Fin (t + 1) → Fin n) :
    (hammingNorm (shiftRegisterTrajectory x₀ r u) : ℝ) =
      (∑ j ∈ univ.erase ⟨0, hn⟩,
        ((if shiftRegisterTrajectory x₀ (Fin.init r) (Fin.init u) j = 1 then (1 : ℝ) else 0) *
            (if u (Fin.last t) ≠ j then 1 else 0) +
          (if shiftRegisterTrajectory x₀ (Fin.init r) (Fin.init u) j + r (Fin.last t) = 1
            then (1 : ℝ) else 0) * (if u (Fin.last t) = j then 1 else 0))) +
      (if shiftRegisterTrajectory x₀ r u ⟨n - 1, by omega⟩ = 1 then 1 else 0) := by
  rw [shiftRegisterTrajectory_succ]
  exact hammingNorm_shiftRegisterStep hn _ _ _

/-- One-step conditional probability for any non-final coordinate `j` (`j + 1 < n`) under
`shiftRegisterChain n` shifts from coordinate `j + 1` with retention factor `1 - 1 / n` and fresh
bias `1 / (2 * n)`. -/
theorem sum_shiftRegisterChain_coord_of_lt {n j : ℕ} (hj : j + 1 < n) (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2,
      shiftRegisterChain n x y * (if y ⟨j, by omega⟩ = 1 then 1 else 0) =
        (1 - 1 / (n : ℝ)) * (if x ⟨j + 1, hj⟩ = 1 then 1 else 0) + 1 / (2 * (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let k : Fin n := ⟨j, by omega⟩
  let k' : Fin n := ⟨j + 1, hj⟩
  rw [sum_shiftRegisterChain_mul_of_pos hn x (fun y ↦ if y k = 1 then (1 : ℝ) else 0)]
  have hmap (i : Fin n) (r : ZMod 2) :
      shiftRegisterMap (x + Pi.single i r) k =
        x k' + (Pi.single i r : Fin n → ZMod 2) k' := by
    rw [shiftRegisterMap_apply_of_lt _ k hj, Pi.add_apply]
  simp_rw [hmap]
  rw [← add_sum_erase _ _ (mem_univ k')]
  have hhit :
      ∑ r : ZMod 2, (if x k' + (Pi.single k' r : Fin n → ZMod 2) k' = 1 then (1 : ℝ) else 0) =
        1 := by
    simp_rw [Pi.single_eq_same]; exact sum_zmod2_ite_add_eq_one (x k')
  have hmiss : ∑ i ∈ univ.erase k',
      ∑ r : ZMod 2, (if x k' + (Pi.single i r : Fin n → ZMod 2) k' = 1 then (1 : ℝ) else 0) =
        ((n : ℝ) - 1) * (2 * (if x k' = 1 then 1 else 0)) := by
    have hterm : ∀ i ∈ univ.erase k',
        ∑ r : ZMod 2, (if x k' + (Pi.single i r : Fin n → ZMod 2) k' = 1 then (1 : ℝ) else 0) =
          2 * (if x k' = 1 then 1 else 0) := fun i hi ↦ by
      have hne : k' ≠ i := (mem_erase.mp hi).1.symm
      simp_rw [Pi.single_eq_of_ne hne, add_zero, sum_const, card_univ, ZMod.card 2, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ k'), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hhit, hmiss]; field_simp [hn0]; ring

/-- Marginal coordinate probability recursion for any non-final coordinate `j` (`j + 1 < n`). -/
theorem shiftRegisterCoordProb_succ_of_lt {n j : ℕ} (hj : j + 1 < n) (t : ℕ)
    (x₀ : Fin n → ZMod 2) :
    shiftRegisterCoordProb n (t + 1) x₀ ⟨j, by omega⟩ =
      (1 - 1 / (n : ℝ)) * shiftRegisterCoordProb n t x₀ ⟨j + 1, hj⟩ + 1 / (2 * (n : ℝ)) := by
  have hrow := ((isStochasticMatrix_shiftRegisterChain n).pow t).row_sum x₀
  rw [shiftRegisterCoordProb_def, sum_shiftRegisterChain_pow_succ_mul]
  simp_rw [sum_shiftRegisterChain_coord_of_lt hj, mul_add, sum_add_distrib, ← mul_assoc,
    mul_comm _ (1 - 1 / (n : ℝ)), mul_assoc, ← mul_sum, ← sum_mul, hrow, one_mul,
    shiftRegisterCoordProb_def]

/-- One-step conditional Hamming weight expectation under `shiftRegisterChain n` (`0 < n`). -/
theorem sum_shiftRegisterChain_hammingNorm_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2, shiftRegisterChain n x y * (hammingNorm y : ℝ) =
      (1 - 1 / (n : ℝ)) * (hammingNorm x : ℝ) -
        (1 - 1 / (n : ℝ)) * (if x ⟨0, hn⟩ = 1 then 1 else 0) +
        (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hlhs :
      ∑ y : Fin (m + 1) → ZMod 2, shiftRegisterChain (m + 1) x y * (hammingNorm y : ℝ) =
        (∑ j : Fin m, ∑ y : Fin (m + 1) → ZMod 2,
          shiftRegisterChain (m + 1) x y * (if y j.castSucc = 1 then 1 else 0)) +
        ∑ y : Fin (m + 1) → ZMod 2,
          shiftRegisterChain (m + 1) x y * (if y (Fin.last m) = 1 then 1 else 0) := by
    simp_rw [hammingNorm_zmod2_eq_sum_ite, mul_sum]; rw [sum_comm, Fin.sum_univ_castSucc]
  have hlast : ∑ y : Fin (m + 1) → ZMod 2,
      shiftRegisterChain (m + 1) x y * (if y (Fin.last m) = 1 then 1 else 0) = 1 / 2 :=
    sum_shiftRegisterChain_last_coord_of_pos (Nat.succ_pos m) x
  have hinit : ∑ j : Fin m, ∑ y : Fin (m + 1) → ZMod 2,
      shiftRegisterChain (m + 1) x y * (if y j.castSucc = 1 then 1 else 0) =
        (1 - 1 / ((m + 1 : ℕ) : ℝ)) * (∑ j : Fin m, if x j.succ = 1 then (1 : ℝ) else 0) +
          (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
    have hj (j : Fin m) : ∑ y : Fin (m + 1) → ZMod 2,
        shiftRegisterChain (m + 1) x y * (if y j.castSucc = 1 then 1 else 0) =
          (1 - 1 / ((m + 1 : ℕ) : ℝ)) * (if x j.succ = 1 then 1 else 0) +
            1 / (2 * ((m + 1 : ℕ) : ℝ)) :=
      sum_shiftRegisterChain_coord_of_lt (Nat.succ_lt_succ j.isLt) x
    simp_rw [hj, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change ∑ y : Fin (m + 1) → ZMod 2, shiftRegisterChain (m + 1) x y * (hammingNorm y : ℝ) =
    (1 - 1 / ((m + 1 : ℕ) : ℝ)) * (hammingNorm x : ℝ) -
      (1 - 1 / ((m + 1 : ℕ) : ℝ)) * (if x 0 = 1 then 1 else 0) +
      (2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ))
  rw [hlhs, hinit, hlast, hammingNorm_zmod2_eq_sum_ite x, Fin.sum_univ_succ, Nat.cast_add,
    Nat.cast_one]
  field_simp [hm0]; ring

/-- Total expectation recursion for `shiftRegisterWeightMean` (`0 < n`). -/
theorem shiftRegisterWeightMean_succ {n : ℕ} (hn : 0 < n) (t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightMean n (t + 1) x₀ =
      (1 - 1 / (n : ℝ)) * shiftRegisterWeightMean n t x₀ -
        (1 - 1 / (n : ℝ)) * shiftRegisterCoordProb n t x₀ ⟨0, hn⟩ +
        (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hrow := ((isStochasticMatrix_shiftRegisterChain n).pow t).row_sum x₀
  rw [shiftRegisterWeightMean_def, sum_shiftRegisterChain_pow_succ_mul]
  simp_rw [sum_shiftRegisterChain_hammingNorm_of_pos hn, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, ← mul_assoc, mul_comm _ (1 - 1 / (n : ℝ)), mul_assoc, ← mul_sum, ← sum_mul,
    hrow, one_mul, shiftRegisterWeightMean_def, shiftRegisterCoordProb_def]

end HammingWeightRecursion

/-! ### 2. First-coordinate probability and boundary counterexample at `t = n` -/

section FirstCoordinateAndErratum

/-- Starting from `0`, any coordinate `j` satisfying `t + j < n` has marginal probability
`(1 - (1 - 1 / n) ^ t) / 2` after `t` steps. -/
theorem shiftRegisterCoordProb_zero_of_add_lt {n t j : ℕ} (htj : t + j < n) :
    shiftRegisterCoordProb n t 0 ⟨j, by omega⟩ = (1 - (1 - 1 / (n : ℝ)) ^ t) / 2 := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [shiftRegisterCoordProb_succ_of_lt (by omega : j + 1 < n) t 0,
      ih (j := j + 1) (by omega : t + (j + 1) < n), pow_succ]
    field_simp [hn0]; ring

/-- Starting from `0`, for `0 < n` and strictly before step `n` (`t < n`), the first coordinate
`⟨0, hn⟩` equals `1` with probability `(1 - (1 - 1 / n) ^ t) / 2`. -/
theorem shiftRegisterCoordProb_zero_first_of_lt {n t : ℕ} (hn : 0 < n) (ht : t < n) :
    shiftRegisterCoordProb n t 0 ⟨0, hn⟩ = (1 - (1 - 1 / (n : ℝ)) ^ t) / 2 :=
  shiftRegisterCoordProb_zero_of_add_lt (by omega : t + 0 < n)

/-- Along the diagonal `t + j = n` with `1 ≤ t`, coordinate `j` has marginal probability `1 / 2`
for every initial state `x₀`, propagating the uniform parity bit generated at step `1`. -/
theorem shiftRegisterCoordProb_of_add_eq {n t j : ℕ} (ht : 1 ≤ t) (htj : t + j = n)
    (x₀ : Fin n → ZMod 2) :
    shiftRegisterCoordProb n t x₀ ⟨j, by omega⟩ = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k generalizing j with
  | zero =>
    rw [show (⟨j, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact shiftRegisterCoordProb_succ_last (by omega) 0 x₀
  | succ k ih =>
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : shiftRegisterCoordProb n (k + 1 + 1) x₀ ⟨j, by omega⟩ =
        (1 - 1 / (n : ℝ)) * shiftRegisterCoordProb n (k + 1) x₀ ⟨j + 1, by omega⟩ +
          1 / (2 * (n : ℝ)) :=
      shiftRegisterCoordProb_succ_of_lt (by omega : j + 1 < n) (k + 1) x₀
    rw [hstep, ih (j := j + 1) (by omega : 1 ≤ k + 1) (by omega : k + 1 + (j + 1) = n)]
    field_simp [hn0]; ring

/-- At the boundary time `t = n` (`0 < n`), the first coordinate `⟨0, hn⟩` equals `1` with exact
probability `1 / 2` for every initial state `x₀`. -/
theorem shiftRegisterCoordProb_self_first {n : ℕ} (hn : 0 < n) (x₀ : Fin n → ZMod 2) :
    shiftRegisterCoordProb n n x₀ ⟨0, hn⟩ = 1 / 2 :=
  shiftRegisterCoordProb_of_add_eq hn (Nat.add_zero n) x₀

/-- For every `n ≥ 2`, the pre-cutoff formula `(1 - (1 - 1 / n) ^ n) / 2` fails at the boundary
`t = n` when starting from `0`. -/
theorem shiftRegisterCoordProb_self_first_ne {n : ℕ} (hn : 2 ≤ n) :
    shiftRegisterCoordProb n n 0 ⟨0, by omega⟩ ≠ (1 - (1 - 1 / (n : ℝ)) ^ n) / 2 := by
  rw [shiftRegisterCoordProb_self_first (by omega) 0]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_lt : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith [pow_pos (sub_pos.mpr hinv_lt) n]

/-- Concrete evaluation at `n = 2, t = 2` starting from `0`: the first-coordinate probability is
`1 / 2`. -/
theorem shiftRegisterCoordProb_two_two_eq :
    shiftRegisterCoordProb 2 2 0 ⟨0, by decide⟩ = 1 / 2 :=
  shiftRegisterCoordProb_self_first (by decide) 0

/-- Concrete counterexample at `n = 2, t = 2` refuting `(1 - (1 - 1 / 2) ^ 2) / 2 = 3 / 8`. -/
theorem shiftRegisterCoordProb_two_two_ne :
    shiftRegisterCoordProb 2 2 0 ⟨0, by decide⟩ ≠ (1 - (1 - 1 / (2 : ℝ)) ^ 2) / 2 :=
  shiftRegisterCoordProb_self_first_ne (by decide)

end FirstCoordinateAndErratum

/-! ### 3. Closed-form Hamming weight mean and exponential upper bound -/

section MeanClosedFormAndUpperBound

/-- Closed-form solution `((t - n) / 2) * (1 - 1 / n) ^ t + n / 2` to the linear expected-weight
recurrence with initial condition `μ 0 = 0` (`0 < n`). -/
theorem weightMean_recurrence_eq {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ} (h0 : μ 0 = 0)
    (hstep : ∀ t, μ (t + 1) = (1 - 1 / (n : ℝ)) * μ t -
      ((1 - 1 / (n : ℝ)) / 2) * (1 - (1 - 1 / (n : ℝ)) ^ t) +
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)))
    (t : ℕ) :
    μ t = (((t : ℝ) - n) / 2) * (1 - 1 / (n : ℝ)) ^ t + (n : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction t with
  | zero => rw [h0, Nat.cast_zero, pow_zero]; ring
  | succ t ih =>
    rw [hstep t, ih, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hn0]; ring

/-- Closed-form expected Hamming weight `((t - n) / 2) * (1 - 1 / n) ^ t + n / 2` of
`shiftRegisterChain n` started at `0` for all `0 < n` and `t ≤ n` inclusive. -/
theorem shiftRegisterWeightMean_zero_eq {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) :
    shiftRegisterWeightMean n t 0 =
      (((t : ℝ) - n) / 2) * (1 - 1 / (n : ℝ)) ^ t + (n : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction t with
  | zero => rw [shiftRegisterWeightMean_zero, hammingNorm_zero, Nat.cast_zero, pow_zero]; ring
  | succ t ih =>
    rw [shiftRegisterWeightMean_succ hn t 0, ih (by omega),
      shiftRegisterCoordProb_zero_first_of_lt hn (by omega), pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hn0]; ring

private lemma exp_neg_one_le_one_sub_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  set m : ℝ := (n : ℝ) - 1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_ge : 1 ≤ m := by dsimp [m]; linarith
  have hm0 : m ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hbase_pos : 0 < 1 / m + 1 := by positivity
  have hpow_le : (1 / m + 1) ^ (n - 1) ≤ Real.exp 1 := by
    calc (1 / m + 1) ^ (n - 1)
        ≤ (Real.exp (1 / m)) ^ (n - 1) :=
          pow_le_pow_left₀ hbase_pos.le (Real.add_one_le_exp (1 / m)) (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / m)) := (Real.exp_nat_mul (1 / m) (n - 1)).symm
      _ = Real.exp 1 := by
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          exact mul_one_div_cancel hm0
  have h1 : 1 / m + 1 = (n : ℝ) / m := by rw [div_add_one hm0]; congr 1; dsimp [m]; ring
  have hinv_eq : (1 / m + 1)⁻¹ = 1 - 1 / (n : ℝ) := by rw [h1, inv_div, one_sub_div hn0]
  calc (Real.exp 1)⁻¹
      ≤ ((1 / m + 1) ^ (n - 1))⁻¹ := inv_anti₀ (pow_pos hbase_pos (n - 1)) hpow_le
    _ = ((1 / m + 1)⁻¹) ^ (n - 1) := (inv_pow (1 / m + 1) (n - 1)).symm
    _ = (1 - 1 / (n : ℝ)) ^ (n - 1) := by rw [hinv_eq]

/-- Upper bound `shiftRegisterWeightMean n t 0 ≤ n / 2 - (n - t) / (2 * e)` for all `2 ≤ n` and
`t ≤ n`. -/
theorem shiftRegisterWeightMean_zero_le {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n) :
    shiftRegisterWeightMean n t 0 ≤ (n : ℝ) / 2 - ((n : ℝ) - t) / (2 * Real.exp 1) := by
  rw [shiftRegisterWeightMean_zero_eq (by omega) ht]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hc0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr hle
    have hc1 : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    have hexp_le : (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ t :=
      (exp_neg_one_le_one_sub_inv_pow hn).trans
        (pow_le_pow_of_le_one hc0 hc1 (by omega : t ≤ n - 1))
    have hdiff_nonneg : 0 ≤ ((n : ℝ) - t) / 2 := by
      linarith [show (t : ℝ) ≤ n by exact_mod_cast ht]
    have hmul := mul_le_mul_of_nonneg_left hexp_le hdiff_nonneg
    have hdiv : ((n : ℝ) - t) / 2 * (Real.exp 1)⁻¹ = ((n : ℝ) - t) / (2 * Real.exp 1) := by ring
    linarith

end MeanClosedFormAndUpperBound

/-! ### 4. Driving-sequence bounded differences and Efron–Stein variance bound -/

section BoundedDifferencesAndVariance

private lemma add_self_vec {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun k ↦ CharTwo.add_self_eq_zero (v k)

private lemma cancel_left_add_vec {n : ℕ} (a b c : Fin n → ZMod 2) : (a + b) + (a + c) = b + c := by
  ext k
  simp only [Pi.add_apply]
  rw [← add_assoc, add_comm (a k) (b k), add_assoc (b k) (a k) (a k), CharTwo.add_self_eq_zero,
    add_zero]

/-- Varying a single update bit `r i` while keeping all other bits `r j` (`j ≠ i`) and all update
locations `u` fixed changes the terminal Hamming weight of `shiftRegisterTrajectory` by at most
`2`. -/
theorem abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit {n t : ℕ}
    (x₀ : Fin n → ZMod 2) {r r' : Fin t → ZMod 2} (u : Fin t → Fin n) (i : Fin t)
    (hr : ∀ j, j ≠ i → r j = r' j) :
    |(hammingNorm (shiftRegisterTrajectory x₀ r u) : ℝ) -
      (hammingNorm (shiftRegisterTrajectory x₀ r' u) : ℝ)| ≤ 2 := by
  refine (abs_hammingNorm_zmod2_sub_le _ _).trans ?_
  have hsum_eq : shiftRegisterTrajectory x₀ r u + shiftRegisterTrajectory x₀ r' u =
      (shiftRegisterMatrix n ^ (t - i.val)) *ᵥ Pi.single (u i) (r i + r' i) := by
    rw [shiftRegisterTrajectory_eq_add_sum, shiftRegisterTrajectory_eq_add_sum,
      cancel_left_add_vec, ← sum_add_distrib, Fintype.sum_eq_single i]
    · rw [← Matrix.mulVec_add, Pi.single_add]
    · intro j hj; rw [hr j hj, add_self_vec]
  rw [hsum_eq]
  exact_mod_cast (hammingNorm_pow_mulVec_le (t - i.val) _).trans
    (hammingNorm_zeroSumEmbed_single (u i) (r i + r' i))

/-- Flipping the `i`-th update bit `r i ↦ r i + 1` in `shiftRegisterTrajectory` changes the
terminal Hamming weight by at most `2`. -/
theorem abs_hammingNorm_shiftRegisterTrajectory_update_bit_le {n t : ℕ}
    (x₀ : Fin n → ZMod 2) (r : Fin t → ZMod 2) (u : Fin t → Fin n) (i : Fin t) :
    |(hammingNorm (shiftRegisterTrajectory x₀ r u) : ℝ) -
      (hammingNorm (shiftRegisterTrajectory x₀ (Function.update r i (r i + 1)) u) : ℝ)| ≤ 2 :=
  abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit x₀ u i
    fun _ hj ↦ (Function.update_of_ne hj _ _).symm

/-- Varying a single update location `u i` while keeping all update bits `r` and all other update
locations `u j` (`j ≠ i`) fixed changes the terminal Hamming weight of `shiftRegisterTrajectory` by
at most `2`. -/
theorem abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_coord {n t : ℕ}
    (x₀ : Fin n → ZMod 2) (r : Fin t → ZMod 2) {u u' : Fin t → Fin n} (i : Fin t)
    (hu : ∀ j, j ≠ i → u j = u' j) :
    |(hammingNorm (shiftRegisterTrajectory x₀ r u) : ℝ) -
      (hammingNorm (shiftRegisterTrajectory x₀ r u') : ℝ)| ≤ 2 := by
  refine (abs_hammingNorm_zmod2_sub_le _ _).trans ?_
  have hsum_eq : shiftRegisterTrajectory x₀ r u + shiftRegisterTrajectory x₀ r u' =
      (shiftRegisterMatrix n ^ (t - i.val)) *ᵥ
        (Pi.single (u i) (r i) + Pi.single (u' i) (r i)) := by
    rw [shiftRegisterTrajectory_eq_add_sum, shiftRegisterTrajectory_eq_add_sum,
      cancel_left_add_vec, ← sum_add_distrib, Fintype.sum_eq_single i]
    · rw [← Matrix.mulVec_add]
    · intro j hj; rw [hu j hj, add_self_vec]
  rw [hsum_eq]
  exact_mod_cast (hammingNorm_pow_mulVec_le (t - i.val) _).trans
    (hammingNorm_zeroSumEmbed_single_add_single (u i) (u' i) (r i))

/-- Replacing the `i`-th update location `u i` by `u'` in `shiftRegisterTrajectory` changes the
terminal Hamming weight by at most `2`. -/
theorem abs_hammingNorm_shiftRegisterTrajectory_update_coord_le {n t : ℕ}
    (x₀ : Fin n → ZMod 2) (r : Fin t → ZMod 2) (u : Fin t → Fin n) (i : Fin t) (u' : Fin n) :
    |(hammingNorm (shiftRegisterTrajectory x₀ r u) : ℝ) -
      (hammingNorm (shiftRegisterTrajectory x₀ r (Function.update u i u')) : ℝ)| ≤ 2 :=
  abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_coord x₀ r i
    fun _ hj ↦ (Function.update_of_ne hj _ _).symm

/-- On the `2 t`-coordinate heterogeneous driving space `∀ k : Fin t ⊕ Fin t, DrivingCoord n t k`,
the terminal Hamming weight observable `ω ↦ (hammingNorm (drivingTrajectory x₀ ω) : ℝ)` has
bounded differences with uniform constant `2`. -/
theorem hasBoundedDifferences_hammingNorm_drivingTrajectory {n t : ℕ} (x₀ : Fin n → ZMod 2) :
    HasBoundedDifferences
      (fun ω : ∀ k : Fin t ⊕ Fin t, DrivingCoord n t k ↦
        (hammingNorm (drivingTrajectory x₀ ω) : ℝ))
      (fun _ ↦ 2) := by
  rw [hasBoundedDifferences_iff]
  rintro (i | i) ω ω' hω
  · have hu : (fun j : Fin t ↦ ω (Sum.inr j)) = fun j : Fin t ↦ ω' (Sum.inr j) :=
      funext fun j ↦ hω (Sum.inr j) (by simp)
    rw [drivingTrajectory_def, drivingTrajectory_def, hu]
    exact abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit x₀ _ i
      fun j hj ↦ hω (Sum.inl j) (by simp [hj])
  · have hr : (fun j : Fin t ↦ ω (Sum.inl j)) = fun j : Fin t ↦ ω' (Sum.inl j) :=
      funext fun j ↦ hω (Sum.inl j) (by simp)
    rw [drivingTrajectory_def, drivingTrajectory_def, hr]
    exact abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_coord x₀ _ i
      fun j hj ↦ hω (Sum.inr j) (by simp [hj])

/-- Sharp Efron–Stein–Popoviciu variance bound `Var[W_t] ≤ 2 * t` on the product driving space
`Measure.pi (drivingMeasure n t)` (`[NeZero n]`). -/
theorem variance_hammingNorm_drivingTrajectory_le_two_mul {n t : ℕ} [NeZero n]
    (x₀ : Fin n → ZMod 2) :
    Var[fun ω ↦ (hammingNorm (drivingTrajectory x₀ ω) : ℝ);
      MeasureTheory.Measure.pi (drivingMeasure n t)] ≤ 2 * (t : ℝ) := by
  refine ((hasBoundedDifferences_hammingNorm_drivingTrajectory x₀).variance_le
    (drivingMeasure n t) (measurable_of_drivingCoord _)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  ring

/-- Efron–Stein variance bound `Var[W_t] ≤ 4 * t` on `Measure.pi (drivingMeasure n t)`
(`[NeZero n]`). -/
theorem variance_hammingNorm_drivingTrajectory_le {n t : ℕ} [NeZero n] (x₀ : Fin n → ZMod 2) :
    Var[fun ω ↦ (hammingNorm (drivingTrajectory x₀ ω) : ℝ);
      MeasureTheory.Measure.pi (drivingMeasure n t)] ≤ 4 * (t : ℝ) :=
  (variance_hammingNorm_drivingTrajectory_le_two_mul x₀).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) t])

/-- Discrete variance $\mathrm{Var}_{x_0}(W_t)$ of the Hamming weight after `t` steps of
`shiftRegisterChain n` starting from `x₀`. -/
noncomputable def shiftRegisterWeightVar (n t : ℕ) (x₀ : Fin n → ZMod 2) : ℝ :=
  ∑ y : Fin n → ZMod 2,
    (shiftRegisterChain n ^ t) x₀ y * ((hammingNorm y : ℝ) - shiftRegisterWeightMean n t x₀) ^ 2

lemma shiftRegisterWeightVar_def (n t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightVar n t x₀ = ∑ y : Fin n → ZMod 2,
      (shiftRegisterChain n ^ t) x₀ y *
        ((hammingNorm y : ℝ) - shiftRegisterWeightMean n t x₀) ^ 2 := rfl

@[simp, grind =] lemma shiftRegisterWeightVar_zero (n : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightVar n 0 x₀ = 0 := by
  rw [shiftRegisterWeightVar_def, shiftRegisterWeightMean_zero, pow_zero, Fintype.sum_eq_single x₀]
  · simp
  · intro y hy; simp [Matrix.one_apply_ne hy.symm]

/-- For `[NeZero n]`, the measure-theoretic variance of `hammingNorm (drivingTrajectory x₀ ·)`
under `Measure.pi (drivingMeasure n t)` equals `shiftRegisterWeightVar n t x₀`. -/
theorem variance_hammingNorm_drivingTrajectory_eq {n t : ℕ} [NeZero n] (x₀ : Fin n → ZMod 2) :
    Var[fun ω ↦ (hammingNorm (drivingTrajectory x₀ ω) : ℝ);
      MeasureTheory.Measure.pi (drivingMeasure n t)] = shiftRegisterWeightVar n t x₀ := by
  rw [variance_eq_integral (measurable_of_drivingCoord _).aemeasurable,
    integral_drivingMeasure x₀ (fun y ↦ (hammingNorm y : ℝ)), ← shiftRegisterWeightMean_def,
    integral_drivingMeasure x₀
      (fun y ↦ ((hammingNorm y : ℝ) - shiftRegisterWeightMean n t x₀) ^ 2),
    ← shiftRegisterWeightVar_def]

/-- Sharp variance bound `shiftRegisterWeightVar n t x₀ ≤ 2 * t` for all `n, t : ℕ` and initial
states `x₀`. -/
theorem shiftRegisterWeightVar_le_two_mul (n t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightVar n t x₀ ≤ 2 * (t : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero (y : Fin 0 → ZMod 2) : hammingNorm y = 0 :=
      Nat.eq_zero_of_le_zero hammingNorm_le_card_fintype
    have hmean : shiftRegisterWeightMean 0 t x₀ = 0 := by simp [shiftRegisterWeightMean_def, hzero]
    have hvar : shiftRegisterWeightVar 0 t x₀ = 0 := by
      simp [shiftRegisterWeightVar_def, hzero, hmean]
    rw [hvar]; positivity
  · have : NeZero n := ⟨hn⟩
    rw [← variance_hammingNorm_drivingTrajectory_eq]
    exact variance_hammingNorm_drivingTrajectory_le_two_mul x₀

/-- Variance bound `shiftRegisterWeightVar n t x₀ ≤ 4 * t` for all `n, t : ℕ` and initial states
`x₀`. -/
theorem shiftRegisterWeightVar_le (n t : ℕ) (x₀ : Fin n → ZMod 2) :
    shiftRegisterWeightVar n t x₀ ≤ 4 * (t : ℝ) :=
  (shiftRegisterWeightVar_le_two_mul n t x₀).trans (by linarith [Nat.cast_nonneg (α := ℝ) t])

end BoundedDifferencesAndVariance

/-! ### 5. Stationary moments, Chebyshev lower bound, and pre-cutoff convergence to `1` -/

section StationaryMomentsAndCutoffLowerBound

private def flipCoordEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → ZMod 2) where
  toFun x := x + Pi.single i 1
  invFun x := x + Pi.single i 1
  left_inv x := by ext k; simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]
  right_inv x := by ext k; simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]

private noncomputable def centeredCoord (n : ℕ) (i : Fin n) (x : Fin n → ZMod 2) : ℝ :=
  (if x i = 1 then (1 : ℝ) else 0) - 1 / 2

private lemma centeredCoord_flip_same {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    centeredCoord n i (flipCoordEquiv i x) = -centeredCoord n i x := by
  simp only [centeredCoord, flipCoordEquiv, Equiv.coe_fn_mk, Pi.add_apply, Pi.single_eq_same]
  rcases (by generalize x i = a; revert a; decide : x i = 0 ∨ x i = 1) with h | h
  · rw [h, zero_add]; norm_num
  · rw [h, CharTwo.add_self_eq_zero]; norm_num

private lemma centeredCoord_flip_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → ZMod 2) :
    centeredCoord n j (flipCoordEquiv i x) = centeredCoord n j x := by
  simp only [centeredCoord, flipCoordEquiv, Equiv.coe_fn_mk, Pi.add_apply,
    Pi.single_eq_of_ne hij.symm, add_zero]

private lemma centeredCoord_sq {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    centeredCoord n i x * centeredCoord n i x = 1 / 4 := by
  dsimp [centeredCoord]
  rcases (by generalize x i = a; revert a; decide : x i = 0 ∨ x i = 1) with h | h <;>
    rw [h] <;> norm_num

private lemma sum_centeredCoord {n : ℕ} (i : Fin n) :
    ∑ x : Fin n → ZMod 2, centeredCoord n i x = 0 := by
  have h := Fintype.sum_equiv (flipCoordEquiv i)
    (fun x ↦ centeredCoord n i (flipCoordEquiv i x)) (fun x ↦ centeredCoord n i x) (fun _ ↦ rfl)
  simp_rw [centeredCoord_flip_same, sum_neg_distrib] at h
  linarith

private lemma sum_centeredCoord_mul_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ x : Fin n → ZMod 2, centeredCoord n i x * centeredCoord n j x = 0 := by
  have h := Fintype.sum_equiv (flipCoordEquiv i)
    (fun x ↦ centeredCoord n i (flipCoordEquiv i x) * centeredCoord n j (flipCoordEquiv i x))
    (fun x ↦ centeredCoord n i x * centeredCoord n j x) (fun _ ↦ rfl)
  simp_rw [centeredCoord_flip_same, centeredCoord_flip_of_ne hij, neg_mul, sum_neg_distrib] at h
  linarith

private lemma sum_centeredCoord_eq_hammingNorm_sub {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ i : Fin n, centeredCoord n i x = (hammingNorm x : ℝ) - (n : ℝ) / 2 := by
  dsimp [centeredCoord]; rw [sum_sub_distrib, ← hammingNorm_zmod2_eq_sum_ite, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Stationary expectation $\mathbb{E}_\pi[W] = n / 2$ of `hammingNorm` under
`uniformDist (Fin n → ZMod 2)`. -/
theorem sum_uniformDist_mul_hammingNorm (n : ℕ) :
    ∑ x : Fin n → ZMod 2, uniformDist (Fin n → ZMod 2) x * (hammingNorm x : ℝ) = (n : ℝ) / 2 := by
  have hcentered : ∑ x : Fin n → ZMod 2,
      uniformDist (Fin n → ZMod 2) x * ((hammingNorm x : ℝ) - (n : ℝ) / 2) = 0 := by
    simp_rw [← sum_centeredCoord_eq_hammingNorm_sub, uniformDist_hypercube_apply, ← mul_sum]
    rw [sum_comm]; simp_rw [sum_centeredCoord, sum_const_zero, mul_zero]
  have hprob := (isProbDist_uniformDist (Fin n → ZMod 2)).sum_eq_one
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hprob, one_mul] at hcentered; linarith

/-- Stationary variance $\mathrm{Var}_\pi(W) = n / 4$ of `hammingNorm` under
`uniformDist (Fin n → ZMod 2)`. -/
theorem sum_uniformDist_mul_hammingNorm_sub_sq (n : ℕ) :
    ∑ x : Fin n → ZMod 2,
      uniformDist (Fin n → ZMod 2) x * ((hammingNorm x : ℝ) - (n : ℝ) / 2) ^ 2 = (n : ℝ) / 4 := by
  have hprob := (isProbDist_uniformDist (Fin n → ZMod 2)).sum_eq_one
  have hexpand (x : Fin n → ZMod 2) :
      ((hammingNorm x : ℝ) - (n : ℝ) / 2) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, centeredCoord n i x * centeredCoord n j x := by
    rw [← sum_centeredCoord_eq_hammingNorm_sub, sq, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  simp_rw [hexpand, mul_sum]
  rw [sum_comm]
  have hinner (i : Fin n) :
      ∑ x : Fin n → ZMod 2, ∑ j : Fin n,
        uniformDist (Fin n → ZMod 2) x * (centeredCoord n i x * centeredCoord n j x) = 1 / 4 := by
    rw [sum_comm, Fintype.sum_eq_single i]
    · simp_rw [centeredCoord_sq, ← sum_mul, hprob, one_mul]
    · intro j hji
      simp_rw [uniformDist_hypercube_apply, ← mul_sum, sum_centeredCoord_mul_of_ne hji.symm,
        mul_zero]
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sum_le_div_sq_of_abs_sub_ge {S : Type*} [Fintype S] {p : S → ℝ} (hp : ∀ x, 0 ≤ p x)
    {f : S → ℝ} {μ r : ℝ} (hr : 0 < r) {A : Finset S} (hA : ∀ x ∈ A, r ≤ |f x - μ|) :
    ∑ x ∈ A, p x ≤ (∑ x : S, p x * (f x - μ) ^ 2) / r ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hr), sum_mul]
  refine (sum_le_sum fun x hx ↦ ?_).trans
    (sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hp x) (sq_nonneg _))
  have hsq : r ^ 2 ≤ (f x - μ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le (hA x hx) 2
  exact mul_le_mul_of_nonneg_left hsq (hp x)

/-- Quantitative Chebyshev lower bound on the total-variation distance between the `t`-step
distribution of `shiftRegisterChain n` from `0` and `uniformDist (Fin n → ZMod 2)` (`2 ≤ n`,
`t ≤ n`, `0 < c`, and positive normalized drift gap). -/
theorem le_tvDistVec_shiftRegisterChain_pow_zero {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n) {c : ℝ}
    (hc : 0 < c) (hδ : 0 < ((n : ℝ) - t) / (2 * Real.exp 1 * √(n : ℝ)) - c) :
    1 - 1 / (4 * c ^ 2) - 4 / (((n : ℝ) - t) / (2 * Real.exp 1 * √(n : ℝ)) - c) ^ 2 ≤
      tvDistVec ((shiftRegisterChain n ^ t) 0) (uniformDist (Fin n → ZMod 2)) := by
  classical
  set δ : ℝ := ((n : ℝ) - t) / (2 * Real.exp 1 * √(n : ℝ)) - c
  set π : (Fin n → ZMod 2) → ℝ := uniformDist (Fin n → ZMod 2)
  set q : (Fin n → ZMod 2) → ℝ := (shiftRegisterChain n ^ t) 0
  set A : Finset (Fin n → ZMod 2) :=
    univ.filter (fun x ↦ (n : ℝ) / 2 - c * √(n : ℝ) < (hammingNorm x : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hπ : IsProbDist π := isProbDist_uniformDist _
  have hq_stoch := (isStochasticMatrix_shiftRegisterChain n).pow t
  have hq : IsProbDist q := ⟨fun x ↦ hq_stoch.nonneg 0 x, hq_stoch.row_sum 0⟩
  have hAc_le : ∑ x ∈ Aᶜ, π x ≤ 1 / (4 * c ^ 2) := by
    have hcheb : ∑ x ∈ Aᶜ, π x ≤
        (∑ x, π x * ((hammingNorm x : ℝ) - (n : ℝ) / 2) ^ 2) / (c * √(n : ℝ)) ^ 2 := by
      refine sum_le_div_sq_of_abs_sub_ge hπ.nonneg (mul_pos hc hsqrt_pos) fun x hx ↦ ?_
      have hnot : ¬ ((n : ℝ) / 2 - c * √(n : ℝ) < (hammingNorm x : ℝ)) := by
        simpa [A] using hx
      have hle : c * √(n : ℝ) ≤ -((hammingNorm x : ℝ) - (n : ℝ) / 2) := by linarith
      exact hle.trans (neg_le_abs _)
    refine hcheb.trans_eq ?_
    rw [sum_uniformDist_mul_hammingNorm_sub_sq, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hc.ne', hn_pos.ne']
  have hπA_ge : 1 - 1 / (4 * c ^ 2) ≤ ∑ x ∈ A, π x := by
    linarith [sum_add_sum_compl A π, hπ.sum_eq_one]
  have hqA_le : ∑ x ∈ A, q x ≤ 4 / δ ^ 2 := by
    have hmean_le := shiftRegisterWeightMean_zero_le hn ht
    have hcheb : ∑ x ∈ A, q x ≤
        (∑ x, q x * ((hammingNorm x : ℝ) - shiftRegisterWeightMean n t 0) ^ 2) /
          (√(n : ℝ) * δ) ^ 2 := by
      refine sum_le_div_sq_of_abs_sub_ge hq.nonneg (mul_pos hsqrt_pos hδ) fun x hx ↦ ?_
      have hxA : (n : ℝ) / 2 - c * √(n : ℝ) < (hammingNorm x : ℝ) := (mem_filter.mp hx).2
      have hprod : √(n : ℝ) * δ = ((n : ℝ) - t) / (2 * Real.exp 1) - c * √(n : ℝ) := by
        dsimp [δ]; field_simp [hsqrt_pos.ne', (Real.exp_pos 1).ne']
      have hle : √(n : ℝ) * δ ≤ (hammingNorm x : ℝ) - shiftRegisterWeightMean n t 0 := by
        linarith
      exact hle.trans (le_abs_self _)
    have hvar_le : ∑ x, q x * ((hammingNorm x : ℝ) - shiftRegisterWeightMean n t 0) ^ 2 ≤
        4 * (n : ℝ) := by
      rw [← shiftRegisterWeightVar_def]
      exact (shiftRegisterWeightVar_le n t 0).trans
        (by linarith [show (t : ℝ) ≤ n by exact_mod_cast ht])
    have hden_pos : 0 < (√(n : ℝ) * δ) ^ 2 := sq_pos_of_pos (mul_pos hsqrt_pos hδ)
    refine hcheb.trans ((div_le_div_of_nonneg_right hvar_le hden_pos.le).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hδ.ne', hn_pos.ne']
  have htv := abs_sum_sub_le_tvDistVec (hq.sum_eq_one.trans hπ.sum_eq_one.symm) A
  rw [sum_sub_distrib] at htv
  have hdiff : ∑ x ∈ A, π x - ∑ x ∈ A, q x ≤ |(∑ x ∈ A, q x) - ∑ x ∈ A, π x| :=
    (neg_sub (∑ x ∈ A, q x) (∑ x ∈ A, π x)) ▸ neg_le_abs _
  exact (sub_le_sub hπA_ge hqA_le).trans (hdiff.trans htv)

/-- Whenever `t n ≤ n` eventually and `(n - t n) / √n → ∞`, the total-variation distance from `0`
at step `t n` tends to `1`. -/
theorem tendsto_tvDistVec_shiftRegisterChain_zero_of_div_sqrt_atTop {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t n ≤ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - t n) / √(n : ℝ)) atTop atTop) :
    Tendsto
      (fun n ↦ tvDistVec ((shiftRegisterChain n ^ t n) 0) (uniformDist (Fin n → ZMod 2)))
      atTop (𝓝 1) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦ ?_⟩
  · set ε : ℝ := 1 - a
    have hε : 0 < ε := sub_pos.mpr ha
    set c : ℝ := max 1 (1 / ε); set D : ℝ := max 1 (16 / ε)
    have hc1 : 1 ≤ c := le_max_left _ _; have hc_pos : 0 < c := by positivity
    have hD1 : 1 ≤ D := le_max_left _ _; have hD_pos : 0 < D := by positivity
    have hc_term : 1 / (4 * c ^ 2) ≤ ε / 4 := by
      have h3 : 4 * (1 / ε) ≤ 4 * c ^ 2 := mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_self_pow₀ hc1 (by decide))) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hmul : 4 ≤ ε * (4 * c ^ 2) := by
        have := mul_le_mul_of_nonneg_left h3 hε.le
        rwa [← mul_assoc, mul_comm ε 4, mul_assoc, mul_one_div_cancel hε.ne', mul_one] at this
      linarith only [hmul]
    have hD_term : 4 / D ^ 2 ≤ ε / 4 := by
      have h3 : 16 / ε ≤ D ^ 2 := (le_max_right _ _).trans (le_self_pow₀ hD1 (by decide))
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hmul : 16 ≤ ε * D ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at this
      linarith only [hmul]
    filter_upwards [eventually_ge_atTop 2, ht,
      hdiv.eventually_ge_atTop (2 * Real.exp 1 * (c + D))] with n hn2 htn hlarge
    set δ : ℝ := ((n : ℝ) - t n) / (2 * Real.exp 1 * √(n : ℝ)) - c
    have hδ_ge : D ≤ δ := by
      have hrew : ((n : ℝ) - t n) / (2 * Real.exp 1 * √(n : ℝ)) =
          (((n : ℝ) - t n) / √(n : ℝ)) / (2 * Real.exp 1) := by ring
      have hdiv_ge : c + D ≤ (((n : ℝ) - t n) / √(n : ℝ)) / (2 * Real.exp 1) :=
        (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mpr (by rwa [mul_comm])
      exact le_sub_iff_add_le'.mpr (hrew ▸ hdiv_ge)
    have hδ_pos : 0 < δ := hD_pos.trans_le hδ_ge
    have hδ_term : 4 / δ ^ 2 ≤ 4 / D ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hD_pos)
        (pow_le_pow_left₀ hD_pos.le hδ_ge 2)
    have htv := le_tvDistVec_shiftRegisterChain_pow_zero hn2 htn hc_pos hδ_pos
    have h1 : a < 1 - ε / 4 - ε / 4 := by dsimp [ε]; linarith
    exact (h1.trans_le (sub_le_sub (sub_le_sub_left hc_term 1) (hδ_term.trans hD_term))).trans_le
      htv
  · have hpow := (isStochasticMatrix_shiftRegisterChain n).pow (t n)
    exact (tvDistVec_le_one ⟨fun y ↦ hpow.nonneg 0 y, hpow.row_sum 0⟩
      (isProbDist_uniformDist _)).trans_lt hb

/-- Whenever `t n ≤ n` eventually and `(n - t n) / √n → ∞`, the worst-case total-variation profile
`shiftRegisterTvProfile n (t n)` tends to `1`. -/
theorem tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t n ≤ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - t n) / √(n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n (t n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_tvDistVec_shiftRegisterChain_zero_of_div_sqrt_atTop ht hdiv) tendsto_const_nhds
    (fun n ↦ tvDistVec_pow_le_shiftRegisterTvProfile (t n) 0)
    (fun n ↦ shiftRegisterTvProfile_le_one n (t n))

private lemma tendsto_rpow_sub_one_div_sqrt_atTop {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ α - 1) / √(n : ℝ)) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1 / 2) - 1) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < α - 1 / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hinv_le : 1 / √(n : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.mpr hn1) (by positivity)
  have hquot : (n : ℝ) ^ α / √(n : ℝ) = (n : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
  rw [sub_div, hquot]; linarith

/-- For any `1 / 2 < α` and any step schedule `t : ℕ → ℕ` eventually satisfying `t n ≤ n` and
`n ^ α - 1 ≤ n - t n`, the total-variation distance from `0` at step `t n` tends to `1`. -/
theorem tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow {α : ℝ} (hα : 1 / 2 < α) {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t n ≤ n ∧ (n : ℝ) ^ α - 1 ≤ (n : ℝ) - t n) :
    Tendsto
      (fun n ↦ tvDistVec ((shiftRegisterChain n ^ t n) 0) (uniformDist (Fin n → ZMod 2)))
      atTop (𝓝 1) := by
  refine tendsto_tvDistVec_shiftRegisterChain_zero_of_div_sqrt_atTop (ht.mono fun _ h ↦ h.1) ?_
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_sub_one_div_sqrt_atTop hα)
  filter_upwards [ht] with n hn
  exact div_le_div_of_nonneg_right hn.2 (Real.sqrt_nonneg _)

/-- For any `1 / 2 < α` and any step schedule `t : ℕ → ℕ` eventually satisfying `t n ≤ n` and
`n ^ α - 1 ≤ n - t n`, the worst-case total-variation profile `shiftRegisterTvProfile n (t n)`
tends to `1`. -/
theorem tendsto_shiftRegisterTvProfile_of_rpow {α : ℝ} (hα : 1 / 2 < α) {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, t n ≤ n ∧ (n : ℝ) ^ α - 1 ≤ (n : ℝ) - t n) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n (t n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow hα ht)
    tendsto_const_nhds
    (fun n ↦ tvDistVec_pow_le_shiftRegisterTvProfile (t n) 0)
    (fun n ↦ shiftRegisterTvProfile_le_one n (t n))

private lemma rpow_le_self_of_one_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα1 : α < 1) :
    (n : ℝ) ^ α ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.rpow_le_rpow_of_exponent_le hn1 hα1.le).trans_eq (Real.rpow_one (n : ℝ))

private lemma eventually_floor_sub_rpow {α : ℝ} (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      ⌊(n : ℝ) - (n : ℝ) ^ α⌋₊ ≤ n ∧
        (n : ℝ) ^ α - 1 ≤ (n : ℝ) - (⌊(n : ℝ) - (n : ℝ) ^ α⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrpow_le : (n : ℝ) ^ α ≤ n := rpow_le_self_of_one_le hn hα1
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  have hfl_le : (⌊(n : ℝ) - (n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ α :=
    Nat.floor_le (sub_nonneg.mpr hrpow_le)
  refine ⟨Nat.cast_le.mp (hfl_le.trans (by linarith)), by linarith⟩

private lemma eventually_sub_ceil_rpow {α : ℝ} (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      n - ⌈(n : ℝ) ^ α⌉₊ ≤ n ∧ (n : ℝ) ^ α - 1 ≤ (n : ℝ) - ((n - ⌈(n : ℝ) ^ α⌉₊ : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hceil_le : ⌈(n : ℝ) ^ α⌉₊ ≤ n := Nat.ceil_le.mpr (rpow_le_self_of_one_le hn hα1)
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [Nat.cast_sub hceil_le]
  linarith [Nat.le_ceil ((n : ℝ) ^ α)]

private lemma eventually_sub_floor_rpow {α : ℝ} (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      n - ⌊(n : ℝ) ^ α⌋₊ ≤ n ∧ (n : ℝ) ^ α - 1 ≤ (n : ℝ) - ((n - ⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfl_le_rpow : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) α)
  have hfl_le : ⌊(n : ℝ) ^ α⌋₊ ≤ n :=
    Nat.cast_le.mp (hfl_le_rpow.trans (rpow_le_self_of_one_le hn hα1))
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [Nat.cast_sub hfl_le]
  linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ α)]

/-- Pre-cutoff total-variation convergence to `1` starting from `0` along
`t n = ⌊(n : ℝ) - (n : ℝ) ^ α⌋₊` for `1 / 2 < α < 1`. -/
theorem tendsto_tvDistVec_shiftRegisterChain_zero_floor_sub_rpow {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α < 1) : Tendsto (fun n ↦ tvDistVec
      ((shiftRegisterChain n ^ ⌊(n : ℝ) - (n : ℝ) ^ α⌋₊) 0) (uniformDist (Fin n → ZMod 2)))
      atTop (𝓝 1) :=
  tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow hα (eventually_floor_sub_rpow hα1)

/-- Pre-cutoff worst-case total-variation convergence to `1` along
`t n = ⌊(n : ℝ) - (n : ℝ) ^ α⌋₊` for `1 / 2 < α < 1`. -/
theorem tendsto_shiftRegisterTvProfile_floor_sub_rpow {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n ⌊(n : ℝ) - (n : ℝ) ^ α⌋₊) atTop (𝓝 1) :=
  tendsto_shiftRegisterTvProfile_of_rpow hα (eventually_floor_sub_rpow hα1)

/-- Pre-cutoff total-variation convergence to `1` starting from `0` along
`t n = n - ⌈(n : ℝ) ^ α⌉₊` for `1 / 2 < α < 1`. -/
theorem tendsto_tvDistVec_shiftRegisterChain_zero_sub_ceil_rpow {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α < 1) : Tendsto (fun n ↦ tvDistVec
      ((shiftRegisterChain n ^ (n - ⌈(n : ℝ) ^ α⌉₊)) 0) (uniformDist (Fin n → ZMod 2)))
      atTop (𝓝 1) :=
  tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow hα (eventually_sub_ceil_rpow hα1)

/-- Pre-cutoff worst-case total-variation convergence to `1` along `t n = n - ⌈(n : ℝ) ^ α⌉₊` for
`1 / 2 < α < 1`. -/
theorem tendsto_shiftRegisterTvProfile_sub_ceil_rpow {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n (n - ⌈(n : ℝ) ^ α⌉₊)) atTop (𝓝 1) :=
  tendsto_shiftRegisterTvProfile_of_rpow hα (eventually_sub_ceil_rpow hα1)

/-- Pre-cutoff total-variation convergence to `1` starting from `0` along
`t n = n - ⌊(n : ℝ) ^ α⌋₊` for `1 / 2 < α < 1`. -/
theorem tendsto_tvDistVec_shiftRegisterChain_zero_sub_floor_rpow {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α < 1) : Tendsto (fun n ↦ tvDistVec
      ((shiftRegisterChain n ^ (n - ⌊(n : ℝ) ^ α⌋₊)) 0) (uniformDist (Fin n → ZMod 2)))
      atTop (𝓝 1) :=
  tendsto_tvDistVec_shiftRegisterChain_zero_of_rpow hα (eventually_sub_floor_rpow hα1)

/-- Pre-cutoff worst-case total-variation convergence to `1` along `t n = n - ⌊(n : ℝ) ^ α⌋₊` for
`1 / 2 < α < 1`. -/
theorem tendsto_shiftRegisterTvProfile_sub_floor_rpow {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n (n - ⌊(n : ℝ) ^ α⌋₊)) atTop (𝓝 1) :=
  tendsto_shiftRegisterTvProfile_of_rpow hα (eventually_sub_floor_rpow hα1)

end StationaryMomentsAndCutoffLowerBound

end Papers.arxiv_2109_05387
