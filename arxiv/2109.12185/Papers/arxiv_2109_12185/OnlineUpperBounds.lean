module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12185.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Upper Bounds and Exact Analysis of Algorithm 4

Formalization of Section 4 (`sec:Online Upper Bounds`, `main.tex:1073-1312`) of
*Message Delivery in the Plane by Robots with Different Speeds* (`arXiv:2109.12185`).

We establish the **exact** tight competitive ratio of Algorithm 4 (`alg:approx1`) for every `n ≥ 1`
robots in the Euclidean plane:
`exactAlg4Ratio n = 1 / (1 - (2 - 2 ^ (1 / n)) ^ n)`.

## Main results

* `alg4_competitive_ratio_exact_upper`: for every `n ≥ 1` and every solvable `n`-robot instance,
  `alg4Time I ≤ exactAlg4Ratio n * optEucl I`.
* `alg4_exact_lower_construction`: for every `n ≥ 1`, an explicit collinear `n`-robot instance
  achieves exact ratio `alg4Time I = exactAlg4Ratio n * optEucl I`.
* `thm_approx_new2D` (Theorem 4.1, `\label{thm:approx-new2D}`, `main.tex:1109-1114`):
  for `n = 2`, `alg4Time I ≤ (5 + 4 * √2) / 7 * optEucl I`.
* `example_two_robot_tight` (Example 4.1, `\label{ex:2}`, `main.tex:1165-1186`) and
  `remark_two_robot_parametrized` (Remark 4.1, `main.tex:1188-1194`).
* `thm_pony_online` (Theorem 4.2a, `\label{thm:pony_online}`, `main.tex:1198-1201`):
  for every `n ≥ 1` (in particular `n > 2`), `alg4Time I ≤ 2 * optEucl I` (strictly `< 2` when
  `I.source ≠ I.dest`).
* `thm_alg4_lower_bound_refuted` (Formal refutation of the unnamed Theorem at `main.tex:1267-1271`):
  for EVERY `n > 2` and EVERY `n`-robot instance with `I.source ≠ I.dest`,
  `alg4Time I < (2 - 2 / (2 ^ n - 1)) * optEucl I`, refuting the claimed lower bound
  `2 - 2 / (2 ^ n - 1)`. Paired with `alg4_standing_hypotheses_nonvacuous`.
* `remark_alg4_approaches_two` and `remark_alg4_log_threshold_refuted` (Remark 4.2,
  `main.tex:1308-1312`): Algorithm 4's worst-case competitive ratio does converge to `2` as
  `n → ∞` (with `exactAlg4Ratio n ≥ 2 - 2 / (n + 1)`), though the logarithmic threshold
  `n > log (1 + 2 / ε)` does not suffice.
-/

public section

namespace Papers.arxiv_2109_12185

/-! ### Section 1: The Exact `n`-Robot Competitive Ratio Function -/

/-- The exact supremum competitive ratio of Algorithm 4 (`alg:approx1`) for `n` robots:
`1 / (1 - (2 - 2^(1/n))^n)`. Equals `1` for `n = 1`, `(5 + 4√2) / 7` for `n = 2`, and increases
strictly toward `2` as `n → ∞`. -/
noncomputable def exactAlg4Ratio (n : ℕ) : ℝ :=
  1 / (1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n)

/-- Basic power identity: `(2 ^ (1 / n)) ^ n = 2` for `n ≥ 1`. -/
private theorem two_rpow_inv_pow {n : ℕ} (hn : 0 < n) :
    ((2 : ℝ) ^ ((1 : ℝ) / n)) ^ n = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [one_div_mul_cancel hn0, Real.rpow_one]

/-- Bounds `1 < 2 ^ (1 / n) ≤ 2` for `n ≥ 1`. -/
private theorem two_rpow_inv_bounds {n : ℕ} (hn : 0 < n) :
    1 < (2 : ℝ) ^ ((1 : ℝ) / n) ∧ (2 : ℝ) ^ ((1 : ℝ) / n) ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / n) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hn_pos)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / n) ≤ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      ((div_le_one hn_pos).mpr hn1)
    rwa [Real.rpow_one] at h
  exact ⟨h1, h2⟩

/-- Key algebraic identity: `2 * (2 - 2^(1/n))^n = (1 - (2^(1/n) - 1)^2)^n` for `n ≥ 1`. -/
theorem two_mul_sub_rpow_pow_eq {n : ℕ} (hn : 0 < n) :
    2 * (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n =
      (1 - ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2) ^ n := by
  let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / n)
  have hx : x ^ n = 2 := two_rpow_inv_pow hn
  calc
    2 * (2 - x) ^ n = x ^ n * (2 - x) ^ n := by rw [hx]
    _ = (x * (2 - x)) ^ n := (mul_pow x (2 - x) n).symm
    _ = (1 - (x - 1) ^ 2) ^ n := by congr 1; ring

/-- For every `n ≥ 1`, `0 ≤ (2 - 2^(1/n))^n < 1 / 2`. -/
theorem sub_rpow_pow_lt_half {n : ℕ} (hn : 0 < n) :
    0 ≤ (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n ∧ (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n < 1 / 2 := by
  obtain ⟨hx1, hx2⟩ := two_rpow_inv_bounds hn
  have hnonneg : 0 ≤ 2 - (2 : ℝ) ^ ((1 : ℝ) / n) := sub_nonneg.mpr hx2
  refine ⟨pow_nonneg hnonneg n, ?_⟩
  have hid := two_mul_sub_rpow_pow_eq hn
  have hsq_pos : 0 < ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx1)
  have hsq_le : ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2 ≤ 1 := by nlinarith
  have hbase_nn : 0 ≤ 1 - ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2 := by linarith
  have hbase_lt : 1 - ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2 < 1 := by linarith
  have hpow_lt : (1 - ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) ^ 2) ^ n < 1 :=
    pow_lt_one₀ hbase_nn hbase_lt hn.ne'
  linarith

/-- For every `n ≥ 1`, `1 ≤ exactAlg4Ratio n < 2`. -/
theorem exactAlg4Ratio_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ exactAlg4Ratio n ∧ exactAlg4Ratio n < 2 := by
  obtain ⟨h0, hhalf⟩ := sub_rpow_pow_lt_half hn
  have hden_pos : 0 < 1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n := by linarith
  have hden_le : 1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n ≤ 1 := by linarith
  unfold exactAlg4Ratio
  constructor
  · exact (one_le_div hden_pos).mpr hden_le
  · rw [div_lt_iff₀ hden_pos]
    linarith

/-- Finite product of real powers equals the power of the finite product for nonnegative terms. -/
private theorem prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- AM-GM core lemma: for any `k ≥ 1` and `r : Fin k → ℝ` with `r j ∈ [0, 2]`,
`(∏ j, r j)^(1/k) + (∏ j, (2 - r j))^(1/k) ≤ 2`. -/
private theorem prod_rpow_add_prod_two_sub_le_two {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hr2 : ∀ j, r j ≤ 2) :
    (∏ j : Fin k, r j) ^ ((1 : ℝ) / k) + (∏ j : Fin k, (2 - r j)) ^ ((1 : ℝ) / k) ≤ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / k
  have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w j := fun _ _ ↦ by
    dsimp [w]; positivity
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin k)), w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hk_pos.ne'
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ w r hw_nn hw_sum
    (fun j _ ↦ hr0 j)
  have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun j ↦ 2 - r j) hw_nn hw_sum
    (fun j _ ↦ sub_nonneg.mpr (hr2 j))
  have hp1 : ∏ j ∈ (Finset.univ : Finset (Fin k)), r j ^ w j =
      (∏ j : Fin k, r j) ^ ((1 : ℝ) / k) :=
    prod_rpow_eq_rpow_prod Finset.univ r ((1 : ℝ) / k) (fun j _ ↦ hr0 j)
  have hp2 : ∏ j ∈ (Finset.univ : Finset (Fin k)), (2 - r j) ^ w j =
      (∏ j : Fin k, (2 - r j)) ^ ((1 : ℝ) / k) :=
    prod_rpow_eq_rpow_prod Finset.univ (fun j ↦ 2 - r j) ((1 : ℝ) / k)
      (fun j _ ↦ sub_nonneg.mpr (hr2 j))
  rw [hp1] at h1
  rw [hp2] at h2
  have hsum : (∑ j ∈ (Finset.univ : Finset (Fin k)), w j * r j) +
      (∑ j ∈ (Finset.univ : Finset (Fin k)), w j * (2 - r j)) = 2 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin k, w j * r j + w j * (2 - r j) = w j * 2 := fun j ↦ by ring
    simp_rw [hpt, ← Finset.sum_mul, hw_sum, one_mul]
  linarith

/-- Monotonicity of `(2 - 2^(1/k))^k` for `1 ≤ k ≤ n`. -/
theorem sub_rpow_pow_mono {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (2 - (2 : ℝ) ^ ((1 : ℝ) / k)) ^ k ≤ (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  obtain ⟨hx1, hx2⟩ := two_rpow_inv_bounds hk
  let r0 : ℝ := 2 - (2 : ℝ) ^ ((1 : ℝ) / k)
  have hr0_nn : 0 ≤ r0 := sub_nonneg.mpr hx2
  have hr0_le : r0 ≤ 2 := by linarith
  -- Apply `prod_rpow_add_prod_two_sub_le_two` to `k` copies of `r0` and `n - k` copies of `1`
  let r : Fin n → ℝ := fun j ↦ if j.val < k then r0 else 1
  have hr_nn : ∀ j, 0 ≤ r j := fun j ↦ by dsimp [r]; split_ifs <;> linarith
  have hr_le : ∀ j, r j ≤ 2 := fun j ↦ by dsimp [r]; split_ifs <;> linarith
  have hprod_r : ∏ j : Fin n, r j = r0 ^ k := by
    have hsplit : ∏ j : Fin n, r j =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), r j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), r j) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.val < k)]
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).card = k := by
      have heq : (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).image Fin.val =
          Finset.range k := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hkn⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    have hA : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), r j = r0 ^ k := by
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), r j
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), r0 := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp [r, (Finset.mem_filter.mp hj).2]
        _ = r0 ^ k := by rw [Finset.prod_const, hcard]
    have hB : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), r j = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [r, (Finset.mem_filter.mp hj).2]
    rw [hA, hB, mul_one]
  have hprod_2r : ∏ j : Fin n, (2 - r j) = 2 := by
    have hsplit : ∏ j : Fin n, (2 - r j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (2 - r j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), (2 - r j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.val < k)]
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).card = k := by
      have heq : (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).image Fin.val =
          Finset.range k := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hkn⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    have hA : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (2 - r j) = 2 := by
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (2 - r j)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
                ((2 : ℝ) ^ ((1 : ℝ) / k)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [r, (Finset.mem_filter.mp hj).2, ↓reduceIte, r0]
          ring
        _ = ((2 : ℝ) ^ ((1 : ℝ) / k)) ^ k := by rw [Finset.prod_const, hcard]
        _ = 2 := two_rpow_inv_pow hk
    have hB : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), (2 - r j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [r, (Finset.mem_filter.mp hj).2]
      norm_num
    rw [hA, hB, mul_one]
  have ham := prod_rpow_add_prod_two_sub_le_two hn r hr_nn hr_le
  rw [hprod_r, hprod_2r] at ham
  have hle_base : (r0 ^ k) ^ ((1 : ℝ) / n) ≤ 2 - (2 : ℝ) ^ ((1 : ℝ) / n) := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (pow_nonneg hr0_nn k) _) hle_base n
  have hcancel : ((r0 ^ k) ^ ((1 : ℝ) / n)) ^ n = r0 ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hr0_nn k)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  rwa [hcancel] at hpow

/-- `exactAlg4Ratio 2` equals `(5 + 4 * √2) / 7`. -/
theorem exactAlg4Ratio_two : exactAlg4Ratio 2 = (5 + 4 * Real.sqrt 2) / 7 := by
  unfold exactAlg4Ratio
  have hsqrt : (2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt 2 := by
    norm_num [Real.sqrt_eq_rpow]
  rw [hsqrt]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 - (2 - Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 - 5 := by nlinarith
  rw [hden]
  have hne : 4 * Real.sqrt 2 - 5 ≠ 0 := by
    have hgt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), hsq]; norm_num
    linarith
  field_simp [hne]
  nlinarith

/-! ### Section 2: Master Sharp Upper Bound for Algorithm 4 (`n ≥ 1` Robots) -/

/-- **Master Sharp Upper Bound for Algorithm 4**: for every `n ≥ 1` and every solvable `n`-robot
instance `I` with `I.source ≠ I.dest`, Algorithm 4 delivers the message in time at most
`exactAlg4Ratio n * optEucl I`. -/
theorem alg4_competitive_ratio_exact_upper {n : ℕ} (hn : 0 < n) (I : Instance n)
    (hSD : I.source ≠ I.dest) (hpos : ∃ i, 0 < I.speed i) :
    alg4Time I ≤ exactAlg4Ratio n * optEucl I := by
  have ha_pos : 0 < dist I.source I.dest := dist_pos.mpr hSD
  let a : ℝ := dist I.source I.dest
  let Ton : ℝ := alg4Time I
  obtain ⟨i_att, hi_att, hTon_eq⟩ := exists_alg4_attainer hpos
  have hTon_pos : 0 < Ton := by
    dsimp [Ton]
    rw [hTon_eq]
    exact div_pos (add_pos_of_nonneg_of_pos dist_nonneg ha_pos) hi_att
  -- Every robot `i` satisfies `I.speed i * Ton ≤ dist (I.pos i) I.source + a`
  have hspd_ub : ∀ i : Fin n, I.speed i * Ton ≤ dist (I.pos i) I.source + a := by
    intro i
    by_cases hvi : 0 < I.speed i
    · have hle := alg4Time_le I i hvi
      have hmul := (le_div_iff₀ hvi).mp hle
      linarith
    · have hvi0 : I.speed i = 0 := le_antisymm (le_of_not_gt hvi) (I.speed_nonneg i)
      rw [hvi0, zero_mul]
      exact add_nonneg dist_nonneg ha_pos.le
  -- Equivalently, prove `(1 - (2 - 2^(1/n))^n) * Ton ≤ optEucl I`
  have hden_pos : 0 < 1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n := by
    linarith [(sub_rpow_pow_lt_half hn).2]
  suffices hgoal : (1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n) * Ton ≤ optEucl I by
    unfold exactAlg4Ratio
    rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  refine le_optEucl hpos fun s_raw ↦ ?_
  obtain ⟨s, hinj, hk_le_n, htime_eq⟩ := s_raw.exists_injective_carriers
  rw [← htime_eq]
  by_cases hT_ge : Ton ≤ s.totalTime
  · have hle1 : 1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n ≤ 1 := by
      linarith [(sub_rpow_pow_lt_half hn).1]
    nlinarith
  · push Not at hT_ge
    -- Now `s.totalTime < Ton`!
    let k : ℕ := s.hops
    have hk : 0 < k := s.hops_pos
    -- Define `σ : Fin (k + 1) → ℝ` with `σ 0 = 1` and `σ j = 1 - s.times j / Ton` for `j ≥ 1`
    let σ : Fin (k + 1) → ℝ := fun j ↦ if j.val = 0 then 1 else 1 - s.times j / Ton
    have hσ_pos : ∀ j : Fin (k + 1), 0 < σ j := by
      intro j
      dsimp [σ]
      split_ifs
      · norm_num
      · have htle : s.times j ≤ s.totalTime := s.time_le_totalTime j
        have hdiv : s.times j / Ton < 1 := (div_lt_one hTon_pos).mpr (lt_of_le_of_lt htle hT_ge)
        linarith
    have hσ_anti : Antitone σ := by
      intro x y hxy
      have hxy' : x.val ≤ y.val := hxy
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
      · have hxe : x = 0 := Fin.ext hx
        have hye : y = 0 := Fin.ext hy
        simp [σ, hxe, hye]
      · simp only [σ, hx, hy, ↓reduceIte]
        have hnn : 0 ≤ s.times y / Ton := div_nonneg (s.time_nonneg y) hTon_pos.le
        linarith
      · exfalso; omega
      · simp only [σ, hx, hy, ↓reduceIte]
        have hle : s.times x / Ton ≤ s.times y / Ton :=
          div_le_div_of_nonneg_right (s.times_mono hxy) hTon_pos.le
        linarith
    let r : Fin k → ℝ := fun j ↦ σ j.succ / σ j.castSucc
    have hr_pos : ∀ j : Fin k, 0 < r j := fun j ↦ div_pos (hσ_pos _) (hσ_pos _)
    have hr_le_one : ∀ j : Fin k, r j ≤ 1 := fun j ↦
      (div_le_one (hσ_pos _)).mpr (hσ_anti (Fin.castSucc_le_succ j))
    -- Telescoping product: `∏ j, r j = σ k = 1 - s.totalTime / Ton`
    have hprod_r : ∏ j : Fin k, r j = 1 - s.totalTime / Ton := by
      have htele : ∀ m (hm : m ≤ k),
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), r j =
            σ ⟨m, Nat.lt_succ_of_le hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [σ]
        | succ m ihm =>
          intro hm
          have hprev := ihm (Nat.le_of_succ_le hm)
          let jm : Fin k := ⟨m, hm⟩
          have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.val < m + 1) =
              insert jm (Finset.univ.filter (fun j : Fin k ↦ j.val < m)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jm]
            omega
          have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by
            simp [jm]
          rw [hfilt, Finset.prod_insert hnotmem, hprev]
          have hcast : jm.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
          have hsucc : jm.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          dsimp [r]
          rw [hcast, hsucc, div_mul_cancel₀ _ (hσ_pos _).ne']
      have hfull := htele k le_rfl
      have hall : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
        ext j; simp
      rw [hall] at hfull
      rw [hfull]
      dsimp [σ]
      simp only [hk.ne', ↓reduceIte, s.totalTime_eq, k]
    -- Inductive bound on `u m = a + dist S (s.point m)`
    have hu_bound : ∀ m (hm : m ≤ k),
        a + dist I.source (s.point ⟨m, Nat.lt_succ_of_le hm⟩) ≤
          a * ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (2 - r j) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [s.point_zero]
      | succ m ihm =>
        intro hm
        have hprev := ihm (Nat.le_of_succ_le hm)
        let jm : Fin k := ⟨m, hm⟩
        have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.val < m + 1) =
            insert jm (Finset.univ.filter (fun j : Fin k ↦ j.val < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jm]
          omega
        have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by
          simp [jm]
        rw [hfilt, Finset.prod_insert hnotmem]
        -- Prove one-step inequality: `u (m+1) ≤ u m * (2 - r jm)`
        have hstep : a + dist I.source (s.point jm.succ) ≤
            (a + dist I.source (s.point jm.castSucc)) * (2 - r jm) := by
          let ci := s.carriers jm
          have hci_ub := hspd_ub ci
          have hst := s.dist_start_le jm
          have hlg := s.dist_leg_le jm
          by_cases hm0 : m = 0
          · have hcast0 : jm.castSucc = 0 := by ext; simp [jm, hm0]
            have hpt0 : s.point jm.castSucc = I.source := by rw [hcast0, s.point_zero]
            rw [hpt0, dist_self, add_zero]
            have hσ0 : σ jm.castSucc = 1 := by simp [σ, jm, hm0]
            have hσ1 : σ jm.succ = 1 - s.times jm.succ / Ton := by
              simp [σ]
            have h2mr : 2 - r jm = 1 + s.times jm.succ / Ton := by
              dsimp [r]; rw [hσ0, hσ1, div_one]; ring
            rw [h2mr]
            rw [hpt0] at hst hlg
            have hsum : dist (I.pos ci) I.source + dist I.source (s.point jm.succ) ≤
                I.speed ci * s.times jm.succ := by linarith
            have htau_lt : s.times jm.succ / Ton < 1 :=
              (div_lt_one hTon_pos).mpr (lt_of_le_of_lt (s.time_le_totalTime jm.succ) hT_ge)
            have hmul : I.speed ci * s.times jm.succ ≤
                (dist (I.pos ci) I.source + a) * (s.times jm.succ / Ton) := by
              have heq : I.speed ci * s.times jm.succ =
                  (I.speed ci * Ton) * (s.times jm.succ / Ton) := by
                field_simp [hTon_pos.ne']
              rw [heq]
              exact mul_le_mul_of_nonneg_right hci_ub
                (div_nonneg (s.time_nonneg _) hTon_pos.le)
            have hd_nn : 0 ≤ dist (I.pos ci) I.source := dist_nonneg
            nlinarith
          · have hσm : σ jm.castSucc = 1 - s.times jm.castSucc / Ton := by
              simp [σ, jm, hm0]
            have hσm1 : σ jm.succ = 1 - s.times jm.succ / Ton := by
              simp [σ]
            have hσm_pos : 0 < 1 - s.times jm.castSucc / Ton := by
              rw [← hσm]; exact hσ_pos _
            have htri_pos : dist (I.pos ci) I.source ≤
                I.speed ci * s.times jm.castSucc + dist I.source (s.point jm.castSucc) := by
              have h1 := dist_triangle (I.pos ci) (s.point jm.castSucc) I.source
              rw [dist_comm (s.point jm.castSucc) I.source] at h1
              linarith
            have hspd_m : I.speed ci * (1 - s.times jm.castSucc / Ton) ≤
                (a + dist I.source (s.point jm.castSucc)) / Ton := by
              have heq : I.speed ci * (1 - s.times jm.castSucc / Ton) =
                  (I.speed ci * Ton - I.speed ci * s.times jm.castSucc) / Ton := by
                field_simp [hTon_pos.ne']
              rw [heq]
              exact div_le_div_of_nonneg_right (by linarith) hTon_pos.le
            have hspd_m' : I.speed ci ≤
                (a + dist I.source (s.point jm.castSucc)) /
                  (Ton * (1 - s.times jm.castSucc / Ton)) := by
              rw [le_div_iff₀ (mul_pos hTon_pos hσm_pos)]
              have := (le_div_iff₀ hTon_pos).mp hspd_m
              linarith
            have htri_leg : dist I.source (s.point jm.succ) -
                dist I.source (s.point jm.castSucc) ≤
                I.speed ci * (s.times jm.succ - s.times jm.castSucc) := by
              have h1 := dist_triangle I.source (s.point jm.castSucc) (s.point jm.succ)
              linarith
            have hdt_nn : 0 ≤ s.times jm.succ - s.times jm.castSucc :=
              sub_nonneg.mpr (s.times_mono (Fin.castSucc_le_succ jm))
            have hleg_ub : I.speed ci * (s.times jm.succ - s.times jm.castSucc) ≤
                (a + dist I.source (s.point jm.castSucc)) *
                  ((s.times jm.succ - s.times jm.castSucc) /
                    (Ton * (1 - s.times jm.castSucc / Ton))) := by
              calc
                I.speed ci * (s.times jm.succ - s.times jm.castSucc)
                    ≤ (a + dist I.source (s.point jm.castSucc)) /
                        (Ton * (1 - s.times jm.castSucc / Ton)) *
                        (s.times jm.succ - s.times jm.castSucc) :=
                  mul_le_mul_of_nonneg_right hspd_m' hdt_nn
                _ = _ := by ring
            have hsub_ne : Ton - s.times jm.castSucc ≠ 0 := by
              have : s.times jm.castSucc / Ton < 1 := by linarith
              have hlt : s.times jm.castSucc < Ton := (div_lt_one hTon_pos).mp this
              linarith
            have hfac : 1 + (s.times jm.succ - s.times jm.castSucc) /
                (Ton * (1 - s.times jm.castSucc / Ton)) = 2 - r jm := by
              dsimp [r]
              rw [hσm, hσm1]
              have hden_eq : Ton * (1 - s.times jm.castSucc / Ton) = Ton - s.times jm.castSucc := by
                field_simp [hTon_pos.ne']
              rw [hden_eq]
              field_simp [hTon_pos.ne', hsub_ne]
              ring
            rw [← hfac, mul_add, mul_one]
            linarith
        have h2mr_nn : 0 ≤ 2 - r jm := by linarith [hr_le_one jm]
        have hmul := mul_le_mul_of_nonneg_right hprev h2mr_nn
        have hpt_eq : s.point jm.succ = s.point ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        have hcast_eq :
            s.point jm.castSucc = s.point ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
          rfl
        rw [← hpt_eq]
        rw [hcast_eq] at hstep
        calc
          a + dist I.source (s.point jm.succ)
              ≤ (a + dist I.source (s.point ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)) *
                  (2 - r jm) := hstep
          _ ≤ (a * ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (2 - r j)) *
                (2 - r jm) := hmul
          _ = a * ((2 - r jm) * ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (2 - r j)) :=
            by ring
    have hfull := hu_bound k le_rfl
    have hall : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
      ext j; simp
    rw [hall, s.point_last] at hfull
    have hprod_2r_ge : 2 ≤ ∏ j : Fin k, (2 - r j) := by
      have h2a : a * 2 ≤ a * ∏ j : Fin k, (2 - r j) := by
        dsimp [a] at hfull ⊢; linarith
      exact le_of_mul_le_mul_left h2a ha_pos
    have ham := prod_rpow_add_prod_two_sub_le_two hk r (fun j ↦ (hr_pos j).le)
      (fun j ↦ le_trans (hr_le_one j) (by norm_num))
    rw [hprod_r] at ham
    have h2_rpow : (2 : ℝ) ^ ((1 : ℝ) / k) ≤ (∏ j : Fin k, (2 - r j)) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by norm_num) hprod_2r_ge (by positivity)
    have hle_base : (1 - s.totalTime / Ton) ^ ((1 : ℝ) / k) ≤ 2 - (2 : ℝ) ^ ((1 : ℝ) / k) := by
      linarith
    have h1m_nn : 0 ≤ 1 - s.totalTime / Ton := by
      have : s.totalTime / Ton < 1 := (div_lt_one hTon_pos).mpr hT_ge
      linarith
    have hpow_k := pow_le_pow_left₀ (Real.rpow_nonneg h1m_nn _) hle_base k
    have hcancel : ((1 - s.totalTime / Ton) ^ ((1 : ℝ) / k)) ^ k = 1 - s.totalTime / Ton := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1m_nn]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [one_div_mul_cancel hk0, Real.rpow_one]
    rw [hcancel] at hpow_k
    have hmono := sub_rpow_pow_mono hk hk_le_n
    have hfinal : 1 - s.totalTime / Ton ≤ (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n :=
      le_trans hpow_k hmono
    have hmul_Ton : (1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n) * Ton ≤
        (s.totalTime / Ton) * Ton := by
      nlinarith
    rwa [div_mul_cancel₀ _ hTon_pos.ne'] at hmul_Ton

/-! ### Section 3: Theorem 4.1, Example 4.1, Remark 4.1, and Theorem 4.2a -/

/-- **Theorem 4.1** (`\label{thm:approx-new2D}`, `main.tex:1109-1114`):
For two robots with `I.source ≠ I.dest`, Algorithm 4 delivers the message in at most
`(5 + 4 * √2) / 7` times the optimal offline Euclidean delivery time. -/
theorem thm_approx_new2D (I : Instance 2) (hSD : I.source ≠ I.dest) (hpos : ∃ i, 0 < I.speed i) :
    alg4Time I ≤ (5 + 4 * Real.sqrt 2) / 7 * optEucl I := by
  rw [← exactAlg4Ratio_two]
  exact alg4_competitive_ratio_exact_upper (by decide : 0 < 2) I hSD hpos

/-- Parametrized two-robot tight lower-bound instance from Example 4.1 / Remark 4.1
(`main.tex:1165-1194`): `S = (0, 0)`, `D = (1, 0)`, slow robot at `S` with speed `1 / (1 + y)`,
fast robot at `(y, 0)` with speed `1` (`y > 1`). -/
noncomputable def ex2Instance (y : ℝ) (hy : 1 < y) : Instance 2 where
  source := mkPlane 0 0
  dest := mkPlane 1 0
  pos := ![mkPlane 0 0, mkPlane y 0]
  speed := ![1 / (1 + y), 1]
  speed_nonneg i := by
    fin_cases i
    · change 0 ≤ 1 / (1 + y); positivity
    · norm_num

/-- **Remark 4.1** (`main.tex:1188-1194`): for any `y > 1`, Algorithm 4 on `ex2Instance y hy` has
delivery time `1 + y` and optimal delivery time at most `(y ^ 2 + y + 2) / (y + 2)`, achieving
competitive ratio at least `(y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2)`, which is maximized at
`y = √2` with value `(5 + 4 * √2) / 7`. -/
theorem remark_two_robot_parametrized (y : ℝ) (hy : 1 < y) :
    alg4Time (ex2Instance y hy) = 1 + y ∧
      optEucl (ex2Instance y hy) ≤ (y ^ 2 + y + 2) / (y + 2) ∧
      (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) * optEucl (ex2Instance y hy) ≤
        alg4Time (ex2Instance y hy) ∧
      (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) ≤ (5 + 4 * Real.sqrt 2) / 7 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hy2 : 0 < y + 2 := by linarith
  have hden : 0 < y ^ 2 + y + 2 := by nlinarith
  have hdSD : dist (mkPlane 0 0) (mkPlane 1 0) = 1 := by
    rw [dist_plane]; simp
  have hdKS : dist (mkPlane y 0) (mkPlane 0 0) = y := by
    rw [dist_plane]; simp [Real.sqrt_sq hy0.le]
  have halg4 : alg4Time (ex2Instance y hy) = 1 + y := by
    have hpos : ∃ i, 0 < (ex2Instance y hy).speed i := ⟨1, by simp [ex2Instance]⟩
    refine le_antisymm ?_ (le_alg4Time hpos fun i _ ↦ ?_)
    · have h1 := alg4Time_le (ex2Instance y hy) 1 (by simp [ex2Instance])
      simpa [ex2Instance, hdSD, hdKS, add_comm] using h1
    · fin_cases i
      · change 1 + y ≤ (dist (mkPlane 0 0) (mkPlane 0 0) + dist (mkPlane 0 0) (mkPlane 1 0)) /
          (1 / (1 + y))
        rw [dist_self, hdSD]; field_simp [hy1.ne']; linarith
      · change 1 + y ≤ (dist (mkPlane y 0) (mkPlane 0 0) + dist (mkPlane 0 0) (mkPlane 1 0)) / 1
        rw [hdKS, hdSD]; linarith
  -- Handover at `M = (y / (y + 2), 0)` at time `t1 = y * (1 + y) / (y + 2)`
  let xM : ℝ := y / (y + 2)
  let t1 : ℝ := y * (1 + y) / (y + 2)
  let t2 : ℝ := (y ^ 2 + y + 2) / (y + 2)
  have hxM_pos : 0 < xM := div_pos hy0 hy2
  have hxM_lt1 : xM < 1 := (div_lt_one hy2).mpr (by linarith)
  have hxM_lty : xM < y := by dsimp [xM]; rw [div_lt_iff₀ hy2]; nlinarith
  have ht1_nn : 0 ≤ t1 := by dsimp [t1]; positivity
  have ht12 : t1 ≤ t2 := by
    dsimp [t1, t2]
    exact div_le_div_of_nonneg_right (by linarith) hy2.le
  let c : Fin 2 → Fin 2 := ![0, 1]
  have hc : Function.Injective c := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
  let q : Fin 3 → Plane := ![mkPlane 0 0, mkPlane xM 0, mkPlane 1 0]
  let t : Fin 3 → ℝ := ![0, t1, t2]
  have hmono : Monotone t := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact ht1_nn
    · exact le_trans ht1_nn ht12
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact ht12
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
  obtain ⟨s, hs⟩ := exists_schedule_of_chain_eucl (ex2Instance y hy) (by decide : 0 < 2) c hc q t
    le_rfl hmono rfl rfl
    (fun j ↦ by
      fin_cases j
      · change dist (mkPlane 0 0) (mkPlane 0 0) ≤ (1 / (1 + y)) * 0; simp
      · change dist (mkPlane y 0) (mkPlane xM 0) ≤ 1 * t1
        rw [dist_plane]; simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (sub_nonneg.mpr hxM_lty.le), one_mul]
        dsimp [xM, t1]; field_simp [hy2.ne']; nlinarith)
    (fun j ↦ by
      fin_cases j
      · change dist (mkPlane 0 0) (mkPlane xM 0) ≤ (1 / (1 + y)) * (t1 - 0)
        rw [dist_plane]; simp only [mkPlane_zero, mkPlane_one, zero_sub, even_two, Even.neg_pow,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq hxM_pos.le, sub_zero]
        dsimp [xM, t1]; field_simp [hy1.ne', hy2.ne']; exact le_rfl
      · change dist (mkPlane xM 0) (mkPlane 1 0) ≤ 1 * (t2 - t1)
        rw [dist_plane]; simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, one_mul]
        rw [show (xM - 1) ^ 2 = (1 - xM) ^ 2 by ring, Real.sqrt_sq (sub_nonneg.mpr hxM_lt1.le)]
        dsimp [xM, t1, t2]; field_simp [hy2.ne']; linarith)
  have hopt : optEucl (ex2Instance y hy) ≤ (y ^ 2 + y + 2) / (y + 2) := by
    have ht2_eq : t ⟨2, by decide⟩ = t2 := rfl
    rw [ht2_eq] at hs
    simpa [hs, t2] using optEucl_le_of_schedule s
  have hrat : (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) * optEucl (ex2Instance y hy) ≤ 1 + y := by
    have h1 : (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) * ((y ^ 2 + y + 2) / (y + 2)) = 1 + y := by
      field_simp [hden.ne', hy2.ne']; ring
    have hfac_nn : 0 ≤ (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) := by positivity
    calc
      (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) * optEucl (ex2Instance y hy)
          ≤ (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) * ((y ^ 2 + y + 2) / (y + 2)) :=
        mul_le_mul_of_nonneg_left hopt hfac_nn
      _ = 1 + y := h1
  have hmax : (y ^ 2 + 3 * y + 2) / (y ^ 2 + y + 2) ≤ (5 + 4 * Real.sqrt 2) / 7 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 7)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hident : (5 + 4 * Real.sqrt 2) * (y ^ 2 + y + 2) - 7 * (y ^ 2 + 3 * y + 2) =
        (4 * Real.sqrt 2 - 2) * (y - Real.sqrt 2) ^ 2 := by
      nlinarith
    have hcoef : 0 ≤ 4 * Real.sqrt 2 - 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), hsq2]; norm_num
      linarith
    nlinarith [sq_nonneg (y - Real.sqrt 2)]
  exact ⟨halg4, hopt, by rwa [halg4], hmax⟩

/-- **Example 4.1** (`\label{ex:2}`, `main.tex:1165-1186`): at `y = √2`, Algorithm 4 achieves
the exact competitive ratio `(5 + 4 * √2) / 7` on two robots. -/
theorem example_two_robot_tight :
    let hsq : 1 < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num
    let I := ex2Instance (Real.sqrt 2) hsq
    alg4Time I = (5 + 4 * Real.sqrt 2) / 7 * optEucl I := by
  have hsq : 1 < Real.sqrt 2 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨_, _, hlb, _⟩ := remark_two_robot_parametrized (Real.sqrt 2) hsq
  have heq : (Real.sqrt 2 ^ 2 + 3 * Real.sqrt 2 + 2) / (Real.sqrt 2 ^ 2 + Real.sqrt 2 + 2) =
      (5 + 4 * Real.sqrt 2) / 7 := by
    rw [hsq2]
    have hne : (2 : ℝ) + Real.sqrt 2 + 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith
  rw [heq] at hlb
  have hSD : (ex2Instance (Real.sqrt 2) hsq).source ≠ (ex2Instance (Real.sqrt 2) hsq).dest := by
    intro h
    have h0 := congr_arg (fun p : Plane ↦ p 0) h
    simp [ex2Instance] at h0
  have hub := thm_approx_new2D (ex2Instance (Real.sqrt 2) hsq) hSD ⟨1, by simp [ex2Instance]⟩
  exact le_antisymm hub hlb

/-- **Theorem 4.2a** (`\label{thm:pony_online}`, `main.tex:1198-1201`):
For every `n ≥ 1` (in particular `n > 2`) and every solvable `n`-robot instance with
`I.source ≠ I.dest`, Algorithm 4 has competitive ratio strictly less than `2` (hence at most `2`).
-/
theorem thm_pony_online {n : ℕ} (hn : 0 < n) (I : Instance n) (hSD : I.source ≠ I.dest)
    (hpos : ∃ i, 0 < I.speed i) :
    alg4Time I < 2 * optEucl I := by
  have hub := alg4_competitive_ratio_exact_upper hn I hSD hpos
  have hlt := (exactAlg4Ratio_bounds hn).2
  have hopt_pos : 0 < optEucl I := optEucl_pos hSD hpos
  exact lt_of_le_of_lt hub (mul_lt_mul_of_pos_right hlt hopt_pos)

/-! ### Section 4: Exact Sharp Lower-Bound Construction for Arbitrary `n ≥ 1` -/

/-- Explicit collinear `n`-robot deployment achieving exact competitive ratio `exactAlg4Ratio n`
for Algorithm 4: `S = (0, 0)`, `D = (1, 0)`, robot `j` has speed `v_j = (2^(1/n) / (2 - 2^(1/n)))^j`
and starts at `(v_j - 1, 0)`. -/
noncomputable def sharpAlg4Instance (n : ℕ) (hn : 0 < n) : Instance n where
  source := mkPlane 0 0
  dest := mkPlane 1 0
  pos j := mkPlane (((2 : ℝ) ^ ((1 : ℝ) / n)) ^ j.val /
    (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ j.val - 1) 0
  speed j := ((2 : ℝ) ^ ((1 : ℝ) / n)) ^ j.val / (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ j.val
  speed_nonneg j := by
    obtain ⟨hx1, hx2⟩ := two_rpow_inv_bounds hn
    exact div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (sub_nonneg.mpr hx2) _)

/-- Every robot in `sharpAlg4Instance` has strictly positive speed. -/
theorem sharpAlg4Instance_speed_pos {n : ℕ} (hn : 0 < n) (j : Fin n) :
    0 < (sharpAlg4Instance n hn).speed j := by
  obtain ⟨hx1, hx2⟩ := two_rpow_inv_bounds hn
  dsimp [sharpAlg4Instance]
  by_cases hj : j.val = 0
  · simp [hj]
  · have hn2 : 1 < n := by omega
    have hlt2 : (2 : ℝ) ^ ((1 : ℝ) / n) < 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hexp : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
    exact div_pos (pow_pos (by linarith) _) (pow_pos (sub_pos.mpr hlt2) _)

/-- **Sharp Lower Bound for Algorithm 4** (for every `n ≥ 1`): `sharpAlg4Instance n hn` has
`S ≠ D`, strictly positive robot speeds, `alg4Time = 1`, `optEucl = 1 - (2 - 2^(1/n))^n`, and exact
competitive ratio `alg4Time = exactAlg4Ratio n * optEucl`. -/
theorem alg4_exact_lower_construction {n : ℕ} (hn : 0 < n) :
    (sharpAlg4Instance n hn).source ≠ (sharpAlg4Instance n hn).dest ∧
      (∀ j, 0 < (sharpAlg4Instance n hn).speed j) ∧
      alg4Time (sharpAlg4Instance n hn) = 1 ∧
      optEucl (sharpAlg4Instance n hn) = 1 - (2 - (2 : ℝ) ^ ((1 : ℝ) / n)) ^ n ∧
      alg4Time (sharpAlg4Instance n hn) = exactAlg4Ratio n * optEucl (sharpAlg4Instance n hn) := by
  let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / n)
  let r : ℝ := 2 - x
  obtain ⟨hx1, hx2⟩ := two_rpow_inv_bounds hn
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hx2
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hSD : (sharpAlg4Instance n hn).source ≠ (sharpAlg4Instance n hn).dest := by
    intro h
    have h0 := congr_arg (fun p : Plane ↦ p 0) h
    simp [sharpAlg4Instance] at h0
  have hsp : ∀ j, 0 < (sharpAlg4Instance n hn).speed j := sharpAlg4Instance_speed_pos hn
  have hpos : ∃ j, 0 < (sharpAlg4Instance n hn).speed j := ⟨⟨0, hn⟩, hsp ⟨0, hn⟩⟩
  -- Every robot has `v_j ≥ 1`, so `dist (p_j) S = v_j - 1` and solo time is `1`
  have hv_ge1 : ∀ j : Fin n, 1 ≤ (sharpAlg4Instance n hn).speed j := by
    intro j
    by_cases hj : j.val = 0
    · simp [sharpAlg4Instance, hj]
    · have hden_pos : 0 < r ^ j.val := by
        have hn2 : 1 < n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlt2 : x < 2 := by
          have hexp : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
          simpa only [Real.rpow_one] using
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
        exact pow_pos (sub_pos.mpr hlt2) _
      change 1 ≤ x ^ j.val / r ^ j.val
      rw [one_le_div hden_pos]
      exact pow_le_pow_left₀ hr_nn (by linarith) _
  have hdSD : dist (mkPlane 0 0) (mkPlane 1 0) = 1 := by
    rw [dist_plane]; simp
  have halg4 : alg4Time (sharpAlg4Instance n hn) = 1 := by
    refine le_antisymm ?_ (le_alg4Time hpos fun j hj ↦ ?_)
    · have h0 := alg4Time_le (sharpAlg4Instance n hn) ⟨0, hn⟩ (hsp ⟨0, hn⟩)
      simpa [sharpAlg4Instance, hdSD] using h0
    · have hge := hv_ge1 j
      have hdist : dist ((sharpAlg4Instance n hn).pos j) (sharpAlg4Instance n hn).source =
          (sharpAlg4Instance n hn).speed j - 1 := by
        change dist (mkPlane ((sharpAlg4Instance n hn).speed j - 1) 0) (mkPlane 0 0) =
          (sharpAlg4Instance n hn).speed j - 1
        rw [dist_plane]
        simp [Real.sqrt_sq (sub_nonneg.mpr hge)]
      rw [hdist]
      change 1 ≤ ((sharpAlg4Instance n hn).speed j - 1 + dist (mkPlane 0 0) (mkPlane 1 0)) /
        (sharpAlg4Instance n hn).speed j
      rw [hdSD, sub_add_cancel, div_self hj.ne']
  -- Construct handover schedule achieving `1 - r ^ n`:
  -- `q j = (x ^ j - 1, 0)`, `t j = 1 - r ^ j`
  let q : Fin (n + 1) → Plane := fun j ↦ mkPlane (x ^ j.val - 1) 0
  let t : Fin (n + 1) → ℝ := fun j ↦ 1 - r ^ j.val
  have ht_mono : Monotone t := fun a b hab ↦ by
    dsimp [t]
    have hle : r ^ b.val ≤ r ^ a.val := pow_le_pow_of_le_one hr_nn hr_lt1.le hab
    linarith
  have hq0 : q 0 = (sharpAlg4Instance n hn).source := by simp [q, sharpAlg4Instance]
  have hqn : q ⟨n, Nat.lt_succ_self n⟩ = (sharpAlg4Instance n hn).dest := by
    dsimp [q, sharpAlg4Instance]
    have hxpow : x ^ n = 2 := two_rpow_inv_pow hn
    rw [hxpow]
    norm_num
  obtain ⟨s, hs⟩ := exists_schedule_of_chain_eucl (sharpAlg4Instance n hn) hn (fun j ↦ j)
    (fun _ _ h ↦ h) q t (by simp [t]) ht_mono hq0 hqn
    (fun j ↦ by
      have hsub_nn : 0 ≤ (sharpAlg4Instance n hn).speed j - x ^ j.val := by
        by_cases hj : j.val = 0
        · simp [sharpAlg4Instance, hj]
        · have hn2 : 1 < n := by omega
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hlt2 : x < 2 := by
            have hexp : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
            simpa only [Real.rpow_one] using
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
          have hr_pos : 0 < r := sub_pos.mpr hlt2
          have hr_pow_pos : 0 < r ^ j.val := pow_pos hr_pos _
          have hr_pow_le1 : r ^ j.val ≤ 1 := pow_le_one₀ hr_nn hr_lt1.le
          change 0 ≤ x ^ j.val / r ^ j.val - x ^ j.val
          rw [sub_nonneg, le_div_iff₀ hr_pow_pos]
          exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) hr_pow_le1
      have hdist : dist ((sharpAlg4Instance n hn).pos j) (q j.castSucc) =
          (sharpAlg4Instance n hn).speed j - x ^ j.val := by
        change dist (mkPlane ((sharpAlg4Instance n hn).speed j - 1) 0) (mkPlane (x ^ j.val - 1) 0) =
          (sharpAlg4Instance n hn).speed j - x ^ j.val
        rw [dist_plane]
        simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        rw [show (sharpAlg4Instance n hn).speed j - 1 - (x ^ j.val - 1) =
          (sharpAlg4Instance n hn).speed j - x ^ j.val by ring, Real.sqrt_sq hsub_nn]
      rw [hdist]
      change (sharpAlg4Instance n hn).speed j - x ^ j.val ≤
        (sharpAlg4Instance n hn).speed j * (1 - r ^ j.val)
      by_cases hj : j.val = 0
      · simp [sharpAlg4Instance, hj]
      · have hn2 : 1 < n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlt2 : x < 2 := by
          have hexp : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
          simpa only [Real.rpow_one] using
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
        have hr_pow_ne : r ^ j.val ≠ 0 := (pow_pos (sub_pos.mpr hlt2) _).ne'
        change x ^ j.val / r ^ j.val - x ^ j.val ≤ (x ^ j.val / r ^ j.val) * (1 - r ^ j.val)
        field_simp [hr_pow_ne]
        linarith)
    (fun j ↦ by
      have hdiff_nn : 0 ≤ x ^ (j.val + 1) - x ^ j.val := by
        rw [pow_succ]
        have hx_nn : 0 ≤ x ^ j.val := pow_nonneg (by linarith) _
        nlinarith
      have hdist : dist (q j.castSucc) (q j.succ) = x ^ (j.val + 1) - x ^ j.val := by
        dsimp [q]
        rw [dist_plane]
        simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        rw [show (x ^ j.val - 1 - (x ^ (j.val + 1) - 1)) ^ 2 = (x ^ (j.val + 1) - x ^ j.val) ^ 2
          by ring, Real.sqrt_sq hdiff_nn]
      rw [hdist]
      change x ^ (j.val + 1) - x ^ j.val ≤
        (sharpAlg4Instance n hn).speed j * ((1 - r ^ (j.val + 1)) - (1 - r ^ j.val))
      by_cases hj : j.val = 0
      · simp only [sharpAlg4Instance, hj, pow_zero, zero_add, pow_one, div_one, one_mul]
        dsimp [r]; linarith
      · have hn2 : 1 < n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlt2 : x < 2 := by
          have hexp : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
          simpa only [Real.rpow_one] using
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
        have hr_pow_ne : r ^ j.val ≠ 0 := (pow_pos (sub_pos.mpr hlt2) _).ne'
        change x ^ (j.val + 1) - x ^ j.val ≤
          (x ^ j.val / r ^ j.val) * ((1 - r ^ (j.val + 1)) - (1 - r ^ j.val))
        rw [pow_succ x, pow_succ r]
        field_simp [hr_pow_ne]
        have hr_eq : r = 2 - x := rfl
        rw [hr_eq]; linarith)
  have hopt_le : optEucl (sharpAlg4Instance n hn) ≤ 1 - r ^ n := by
    simpa [hs, t] using optEucl_le_of_schedule s
  have hub := alg4_competitive_ratio_exact_upper hn (sharpAlg4Instance n hn) hSD hpos
  rw [halg4] at hub
  have hden_pos : 0 < 1 - r ^ n := by linarith [(sub_rpow_pow_lt_half hn).2]
  have hopt_ge : 1 - r ^ n ≤ optEucl (sharpAlg4Instance n hn) := by
    unfold exactAlg4Ratio at hub
    rw [one_div_mul_eq_div, le_div_iff₀ hden_pos] at hub
    linarith
  have hopt_eq : optEucl (sharpAlg4Instance n hn) = 1 - r ^ n := le_antisymm hopt_le hopt_ge
  refine ⟨hSD, hsp, halg4, hopt_eq, ?_⟩
  rw [halg4, hopt_eq]
  unfold exactAlg4Ratio
  dsimp [r, x] at hden_pos ⊢
  field_simp [hden_pos.ne']

/-! ### Section 5: Refutation of the Claimed `2 - 2 / (2^n - 1)` Lower Bound -/

/-- Elementary growth bound `9 * n + 4 < 4 * (2 ^ n - 2)` for all `n ≥ 6`. -/
private theorem linear_lt_four_mul_pow_two_sub_two :
    ∀ n : ℕ, 6 ≤ n → (9 * (n : ℝ) + 4) < 4 * ((2 : ℝ) ^ n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
    linarith

/-- Strict inequality `exactAlg4Ratio n < 2 - 2 / (2^n - 1)` for EVERY `n > 2`. -/
theorem exactAlg4Ratio_lt_paper_lower_bound {n : ℕ} (hn : 2 < n) :
    exactAlg4Ratio n < 2 - 2 / ((2 : ℝ) ^ n - 1) := by
  have hn_pos : 0 < n := by omega
  let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / n)
  have hxpow : x ^ n = 2 := two_rpow_inv_pow hn_pos
  have h2n_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have h2n_sub1_pos : 0 < (2 : ℝ) ^ n - 1 := by linarith
  have h2n_sub2_pos : 0 < (2 : ℝ) ^ n - 2 := by linarith
  have hden_pos : 0 < 1 - (2 - x) ^ n := by linarith [(sub_rpow_pow_lt_half hn_pos).2]
  -- Reduce to `2 * (2 - x) ^ n < 1 - 1 / (2^n - 2)`
  suffices hkey : 2 * (2 - x) ^ n < 1 - 1 / ((2 : ℝ) ^ n - 2) by
    unfold exactAlg4Ratio
    rw [div_lt_iff₀ hden_pos]
    have hmul : (2 - 2 / ((2 : ℝ) ^ n - 1)) * (1 - (2 - x) ^ n) =
        (2 * ((2 : ℝ) ^ n - 2) / ((2 : ℝ) ^ n - 1)) * (1 - (2 - x) ^ n) := by
      field_simp [h2n_sub1_pos.ne']; ring
    rw [hmul, div_mul_eq_mul_div, lt_div_iff₀ h2n_sub1_pos]
    have h1 : 2 * ((2 : ℝ) ^ n - 2) * (2 - x) ^ n < ((2 : ℝ) ^ n - 2) - 1 := by
      have hmul2 := mul_lt_mul_of_pos_left hkey h2n_sub2_pos
      rw [mul_sub, mul_one, mul_one_div_cancel h2n_sub2_pos.ne'] at hmul2
      linarith
    linarith
  -- Case split: `n = 3, 4, 5` via direct rational lower bounds on `2^(1/n)`, `n ≥ 6` via Bernoulli!
  by_cases hn3 : n = 3
  · subst hn3
    have hxlb : (1259 / 1000 : ℝ) < x := by
      refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by norm_num) _) ?_
      rw [hxpow]; norm_num
    have hsub : 2 - x < 741 / 1000 := by linarith
    have hsub_nn : 0 ≤ 2 - x := sub_nonneg.mpr (two_rpow_inv_bounds (by decide : 0 < 3)).2
    have hpow : (2 - x) ^ 3 < (741 / 1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hsub hsub_nn (by decide)
    norm_num at hpow ⊢; linarith
  · by_cases hn4 : n = 4
    · subst hn4
      have hxlb : (1189 / 1000 : ℝ) < x := by
        refine lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) ?_
        rw [hxpow]; norm_num
      have hsub : 2 - x < 811 / 1000 := by linarith
      have hsub_nn : 0 ≤ 2 - x := sub_nonneg.mpr (two_rpow_inv_bounds (by decide : 0 < 4)).2
      have hpow : (2 - x) ^ 4 < (811 / 1000 : ℝ) ^ 4 := pow_lt_pow_left₀ hsub hsub_nn (by decide)
      norm_num at hpow ⊢; linarith
    · by_cases hn5 : n = 5
      · subst hn5
        have hxlb : (1148 / 1000 : ℝ) < x := by
          refine lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) ?_
          rw [hxpow]; norm_num
        have hsub : 2 - x < 852 / 1000 := by linarith
        have hsub_nn : 0 ≤ 2 - x := sub_nonneg.mpr (two_rpow_inv_bounds (by decide : 0 < 5)).2
        have hpow : (2 - x) ^ 5 < (852 / 1000 : ℝ) ^ 5 := pow_lt_pow_left₀ hsub hsub_nn (by decide)
        norm_num at hpow ⊢; linarith
      · -- General case `n ≥ 6`
        have hn6 : 6 ≤ n := by omega
        have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        -- Step 1: `1 + 2 / (3 * n) < x` since `(1 + 2 / (3 * n))^n ≤ exp(2/3) < 2`
        have hxlb : 1 + 2 / (3 * (n : ℝ)) < x := by
          refine lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg (by norm_num) _) ?_
          rw [hxpow]
          have h1 : (1 + 2 / (3 * (n : ℝ))) ^ n ≤ Real.exp (2 / (3 * (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (2 / (3 * (n : ℝ)))]) n
          have h2 : Real.exp (2 / (3 * (n : ℝ))) ^ n = Real.exp (2 / 3) := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp [hn_rpos.ne']
          have h3 : Real.exp (2 / 3) < 2 := by
            calc
              Real.exp (2 / 3) < Real.exp (Real.log 2) :=
                Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
              _ = 2 := Real.exp_log (by norm_num)
          linarith
        -- Step 2: `u = (x - 1)^2 > 4 / (9 * n^2)`, and `(1 - u)^n ≤ 1 / (1 + n * u)`
        rw [two_mul_sub_rpow_pow_eq hn_pos]
        let u : ℝ := (x - 1) ^ 2
        have hu_gt : 4 / (9 * (n : ℝ) ^ 2) < u := by
          have hsub : 2 / (3 * (n : ℝ)) < x - 1 := by linarith
          have hsq := sq_lt_sq' (by linarith [show (0 : ℝ) < 2 / (3 * (n : ℝ)) by positivity]) hsub
          dsimp [u]
          calc
            4 / (9 * (n : ℝ) ^ 2) = (2 / (3 * (n : ℝ))) ^ 2 := by ring
            _ < (x - 1) ^ 2 := hsq
        have hu_nn : 0 ≤ u := sq_nonneg _
        obtain ⟨_, hx2⟩ := two_rpow_inv_bounds hn_pos
        have hu_le1 : u ≤ 1 := by
          dsimp [u]
          have hx1 := (two_rpow_inv_bounds hn_pos).1
          nlinarith
        have h1mu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu_le1
        have h1pu_pos : 0 < (1 + u) ^ n := pow_pos (by linarith) n
        have hbern : 1 + (n : ℝ) * u ≤ (1 + u) ^ n := one_add_mul_le_pow (by linarith) n
        have hprod_le1 : (1 - u) ^ n * (1 + u) ^ n ≤ 1 := by
          rw [← mul_pow]
          have hbase : (1 - u) * (1 + u) ≤ 1 := by nlinarith
          have hbase_nn : 0 ≤ (1 - u) * (1 + u) := mul_nonneg h1mu_nn (by linarith)
          exact pow_le_one₀ hbase_nn hbase
        have h1mu_le : (1 - u) ^ n ≤ 1 / (1 + (n : ℝ) * u) := by
          have h1 : (1 - u) ^ n ≤ 1 / (1 + u) ^ n := (le_div_iff₀ h1pu_pos).mpr hprod_le1
          have h2 : 1 / (1 + u) ^ n ≤ 1 / (1 + (n : ℝ) * u) :=
            one_div_le_one_div_of_le (by positivity) hbern
          exact le_trans h1 h2
        -- Step 3: `1 / (1 + n * u) < 1 - 1 / (2^n - 2)` since `9n + 4 < 4(2^n - 2)`
        have hnu_gt : 4 / (9 * (n : ℝ)) < (n : ℝ) * u := by
          have := mul_lt_mul_of_pos_left hu_gt hn_rpos
          calc
            4 / (9 * (n : ℝ)) = (n : ℝ) * (4 / (9 * (n : ℝ) ^ 2)) := by
              field_simp [hn_rpos.ne']
            _ < (n : ℝ) * u := this
        have hfrac_lt : 1 / (1 + (n : ℝ) * u) < 1 / (1 + 4 / (9 * (n : ℝ))) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hsimp : 1 / (1 + 4 / (9 * (n : ℝ))) = 1 - 4 / (9 * (n : ℝ) + 4) := by
          field_simp [hn_rpos.ne', show (9 * (n : ℝ) + 4) ≠ 0 by positivity]
          ring
        have hlin := linear_lt_four_mul_pow_two_sub_two n hn6
        have hlast : 1 / ((2 : ℝ) ^ n - 2) < 4 / (9 * (n : ℝ) + 4) := by
          rw [div_lt_div_iff₀ h2n_sub2_pos (by positivity)]
          linarith
        linarith

/-- **Refutation of the Unnamed Theorem at `main.tex:1267-1271`**:
The paper claims that for any `n > 2`, there exists an `n`-robot deployment on which Algorithm 4
has competitive ratio at least `2 - 2 / (2^n - 1)`. We disprove this claim under all standing
hypotheses: for EVERY `n > 2` and EVERY solvable `n`-robot instance with `I.source ≠ I.dest`,
Algorithm 4's delivery time is STRICTLY LESS than `(2 - 2 / (2^n - 1)) * optEucl I`. -/
theorem thm_alg4_lower_bound_refuted {n : ℕ} (hn : 2 < n) (I : Instance n)
    (hSD : I.source ≠ I.dest) (hpos : ∃ i, 0 < I.speed i) :
    alg4Time I < (2 - 2 / ((2 : ℝ) ^ n - 1)) * optEucl I := by
  have hub := alg4_competitive_ratio_exact_upper (by omega : 0 < n) I hSD hpos
  have hlt := exactAlg4Ratio_lt_paper_lower_bound hn
  have hopt_pos : 0 < optEucl I := optEucl_pos hSD hpos
  exact lt_of_le_of_lt hub (mul_lt_mul_of_pos_right hlt hopt_pos)

/-- Non-vacuity witness for `thm_alg4_lower_bound_refuted`: for every `n > 2`, the standing
hypotheses (`I.source ≠ I.dest` and `∃ i, 0 < I.speed i`) are jointly inhabited on a genuine
non-degenerate `n`-robot planar instance (specifically `sharpAlg4Instance n`). -/
theorem alg4_standing_hypotheses_nonvacuous {n : ℕ} (hn : 2 < n) :
    ∃ I : Instance n, I.source ≠ I.dest ∧ (∀ i, 0 < I.speed i) ∧ 0 < optEucl I := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hSD, hsp, _, _, _⟩ := alg4_exact_lower_construction hn_pos
  exact ⟨sharpAlg4Instance n hn_pos, hSD, hsp, optEucl_pos hSD ⟨⟨0, hn_pos⟩, hsp ⟨0, hn_pos⟩⟩⟩

/-! ### Section 6: Remark 4.2 (Asymptotic Tightness at `2` and Disproof of Logarithmic Threshold) -/

/-- Quantitative lower bound `2 - 2 / (n + 1) ≤ exactAlg4Ratio n` for every `n ≥ 1`. -/
theorem two_sub_two_div_succ_le_exactAlg4Ratio {n : ℕ} (hn : 0 < n) :
    2 - 2 / ((n : ℝ) + 1) ≤ exactAlg4Ratio n := by
  let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / n)
  have hxpow : x ^ n = 2 := two_rpow_inv_pow hn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  -- By Bernoulli: `2 = 1 + n * (1/n) ≤ (1 + 1/n)^n`, so `x ≤ 1 + 1/n`, hence `(x - 1)^2 ≤ 1/n^2`
  have hx_le : x ≤ 1 + 1 / (n : ℝ) := by
    refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
    rw [hxpow]
    have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (n : ℝ) by linarith) n
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_rpos.ne'
    linarith
  have hx1 := (two_rpow_inv_bounds hn).1
  have hu_le : (x - 1) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    have h1 : 0 ≤ x - 1 := by linarith
    have h2 : x - 1 ≤ 1 / (n : ℝ) := by linarith
    calc
      (x - 1) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = 1 / (n : ℝ) ^ 2 := by ring
  -- By Bernoulli: `(1 - (x - 1)^2)^n ≥ 1 - n * (x - 1)^2 ≥ 1 - 1 / n`
  have hlow : 1 - 1 / (n : ℝ) ≤ 2 * (2 - x) ^ n := by
    rw [two_mul_sub_rpow_pow_eq hn]
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((x - 1) ^ 2) by
      have hx2 := (two_rpow_inv_bounds hn).2; nlinarith) n
    have hnu : (n : ℝ) * (x - 1) ^ 2 ≤ 1 / (n : ℝ) := by
      calc
        (n : ℝ) * (x - 1) ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hu_le hn_rpos.le
        _ = 1 / (n : ℝ) := by field_simp [hn_rpos.ne']
    have heq : 1 + -((x - 1) ^ 2) = 1 - (x - 1) ^ 2 := by ring
    rw [heq] at hbern
    linarith
  have hden_le : 1 - (2 - x) ^ n ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
    have h1 : 1 - (2 - x) ^ n ≤ 1 - (1 - 1 / (n : ℝ)) / 2 := by linarith
    have h2 : 1 - (1 - 1 / (n : ℝ)) / 2 = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
      field_simp [hn_rpos.ne']; ring
    linarith
  have hden_pos : 0 < 1 - (2 - x) ^ n := by linarith [(sub_rpow_pow_lt_half hn).2]
  have hrat : 2 * (n : ℝ) / ((n : ℝ) + 1) ≤ exactAlg4Ratio n := by
    unfold exactAlg4Ratio
    rw [div_le_div_iff₀ hnp1_pos hden_pos, one_mul]
    have := mul_le_mul_of_nonneg_left hden_le (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0)] at this
  have h2sub : 2 - 2 / ((n : ℝ) + 1) = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    field_simp [hnp1_pos.ne']; ring
  linarith

/-- **Remark 4.2 (qualitative tightness)** (`main.tex:1308-1312`): for every `ε > 0`, there exist
`n ≥ 1` and a genuine `n`-robot instance on which Algorithm 4 has competitive ratio at least
`2 - ε`. -/
theorem remark_alg4_approaches_two {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (I : Instance n),
      I.source ≠ I.dest ∧ (∀ i, 0 < I.speed i) ∧ (2 - ε) * optEucl I ≤ alg4Time I := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hn : 0 < N + 1 := Nat.succ_pos N
  obtain ⟨hSD, hsp, halg4, hopt, hrat⟩ := alg4_exact_lower_construction hn
  refine ⟨N + 1, hn, sharpAlg4Instance (N + 1) hn, hSD, hsp, ?_⟩
  rw [hrat]
  have hopt_nn : 0 ≤ optEucl (sharpAlg4Instance (N + 1) hn) := optEucl_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hopt_nn
  have hlow := two_sub_two_div_succ_le_exactAlg4Ratio hn
  have hbound : 2 / (((N + 1 : ℕ) : ℝ) + 1) ≤ ε := by
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    push_cast
    nlinarith
  linarith

/-- Disproof of the logarithmic robot-count threshold `n > log (1 + 2 / ε)` in Remark 4.2
(`main.tex:1309`): for `ε = 2 / 7`, `n = 3` satisfies `3 > log (1 + 2 / ε)` (since
`log 8 = 3 log 2 < 3`), yet no 3-robot instance can achieve competitive ratio `≥ 2 - ε = 12 / 7`. -/
theorem remark_alg4_log_threshold_refuted :
    let ε : ℝ := 2 / 7
    0 < ε ∧ Real.log (1 + 2 / ε) < (3 : ℝ) ∧
      ∀ I : Instance 3, I.source ≠ I.dest → (∃ i, 0 < I.speed i) →
        alg4Time I < (2 - ε) * optEucl I := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have h8 : (1 : ℝ) + 2 / (2 / 7) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  · intro I hSD hpos
    have h := thm_alg4_lower_bound_refuted (n := 3) (by decide) I hSD hpos
    norm_num at h ⊢
    exact h

end Papers.arxiv_2109_12185
