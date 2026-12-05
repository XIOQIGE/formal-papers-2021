module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.VMatrixKroneckerRigidity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Score Parameters, Candidate Counts, and Binomial Concentration

This module establishes the explicit absolute-constant threshold and exponent parameters,
row/column candidate-set cardinality bounds, binomial-weight unimodality, Chebyshev concentration,
and mode-split diagonalization estimates underpinning Section 4 (Theorems 4.1 and 4.2) of Bohdan
Kivva, *"Improved upper bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under
standard Lean axioms.

## Main definitions

* `uniformVMatrixDelta`: score-deviation parameter
  $\delta(d, \varepsilon) = \varepsilon / (32 d \log(e / \varepsilon))$.
* `uniformVMatrixGamma`: explicit rank-reduction exponent
  $\gamma(d, \varepsilon) = \frac{\varepsilon^2}{262144 \, d \log d \cdot \log^2(e / \varepsilon)}$.
* `binomCount`: binomial weight $\binom{k}{j} (d - 1)^{k - j}$.

## Main results

* `maxCandidates_uniform_le`: uniform upper bound $n^{\varepsilon / d}$ on row and column candidate
  cardinalities across all $k \ge 1$.
* `sum_binomCount_chebyshev_ge`, `mode_prob_lower_bound`, `mid_prob_lower_bound_of_intermediate`,
  `rowColumnRigidity_vMatrixKroneckerUniform_mode_le`: Chebyshev, unimodality, and binomial-mode
  bounds covering all non-asymptotic and asymptotic regimes of $k$.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators

/-! ### 1. Explicit threshold and exponent parameters -/

section UniformParameters

/-- Score-deviation parameter $\delta = \varepsilon / (32 d \log(e / \varepsilon))$ in
Theorem 4.1. -/
noncomputable def uniformVMatrixDelta (d : ℕ) (ε : ℝ) : ℝ :=
  ε / (32 * (d : ℝ) * Real.log (Real.exp 1 / ε))

/-- Explicit rank-reduction exponent
$\gamma(d, \varepsilon) = \frac{1}{262144} \cdot
\frac{\varepsilon^2}{d \log d \cdot \log^2(e / \varepsilon)}$ for Theorem 4.1. -/
noncomputable def uniformVMatrixGamma (d : ℕ) (ε : ℝ) : ℝ :=
  (1 / 262144) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2))

/-- Closed-form expression for `uniformVMatrixGamma d ε`. -/
theorem uniformVMatrixGamma_eq (d : ℕ) (ε : ℝ) :
    uniformVMatrixGamma d ε =
      (1 / 262144) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) := by
  unfold uniformVMatrixGamma; rfl

/-- Lower bound `1 < log (e / ε)` for `0 < ε < 1`. -/
theorem one_lt_log_exp_one_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < Real.log (Real.exp 1 / ε) := by
  exact (Real.lt_log_iff_exp_lt (div_pos (Real.exp_pos 1) hε0)).mpr
    ((lt_div_iff₀ hε0).mpr (mul_lt_of_lt_one_right (Real.exp_pos 1) hε1))

private lemma one_le_two_mul_log_nat {d : ℕ} (hd : 2 ≤ d) : 1 ≤ 2 * Real.log (d : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((d : ℝ) ^ 2) :=
        Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9])
    _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num

/-- Upper bound `log (e / ε) ≤ 3 * log (1 / ε)` for `0 < ε ≤ 1 / 2`. -/
theorem log_exp_one_div_le_three_mul_log_inv {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    Real.log (Real.exp 1 / ε) ≤ 3 * Real.log (1 / ε) := by
  have hinv_ge : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hexp_le : Real.exp 1 ≤ (1 / ε) ^ 2 := by nlinarith [Real.exp_one_lt_d9]
  have hdiv_le : Real.exp 1 / ε ≤ (1 / ε) ^ 3 := by
    calc Real.exp 1 / ε = Real.exp 1 * (1 / ε) := div_eq_mul_one_div _ _
      _ ≤ (1 / ε) ^ 2 * (1 / ε) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (1 / ε) ^ 3 := by ring
  exact (Real.log_le_log (div_pos (Real.exp_pos 1) hε0) hdiv_le).trans_eq
    (by rw [Real.log_pow]; norm_num)

/-- Positivity of `uniformVMatrixDelta d ε` for `d ≥ 2` and `0 < ε < 1`. -/
theorem uniformVMatrixDelta_pos {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < uniformVMatrixDelta d ε := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log (Real.exp 1 / ε) := zero_lt_one.trans (one_lt_log_exp_one_div hε0 hε1)
  unfold uniformVMatrixDelta
  positivity

/-- Upper bound `uniformVMatrixDelta d ε * d < 1 / 32`. -/
theorem uniformVMatrixDelta_mul_lt {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : uniformVMatrixDelta d ε * (d : ℝ) < 1 / 32 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 < Real.log (Real.exp 1 / ε) := one_lt_log_exp_one_div hε0 hε1
  unfold uniformVMatrixDelta
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Upper bound `uniformVMatrixDelta d ε < 1 / d`. -/
theorem uniformVMatrixDelta_lt_inv {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    uniformVMatrixDelta d ε < 1 / (d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ hd_pos]
  linarith [uniformVMatrixDelta_mul_lt hd hε0 hε1]

/-- Positivity of `uniformVMatrixGamma d ε` for `d ≥ 2` and `0 < ε < 1`. -/
theorem uniformVMatrixGamma_pos {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < uniformVMatrixGamma d ε := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hL : 0 < Real.log (Real.exp 1 / ε) := zero_lt_one.trans (one_lt_log_exp_one_div hε0 hε1)
  unfold uniformVMatrixGamma
  positivity

private lemma gamma_mul_k_log_eq {d k : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    uniformVMatrixGamma d ε * (k : ℝ) * Real.log (d : ℝ) =
      uniformVMatrixDelta d ε ^ 2 * (d : ℝ) * (k : ℝ) / 256 := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hL : 0 < Real.log (Real.exp 1 / ε) := zero_lt_one.trans (one_lt_log_exp_one_div hε0 hε1)
  unfold uniformVMatrixGamma uniformVMatrixDelta
  field_simp [hd_pos.ne', hlogd.ne', hL.ne']
  ring

/-- Exponential factor bound `d ^ k * exp (-p) ≤ (d ^ k) ^ (1 - uniformVMatrixGamma d ε)`. -/
theorem mul_exp_neg_le_rpow_one_sub_gamma {d k : ℕ} (hd : 2 ≤ d)
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : uniformVMatrixDelta d ε ^ 2 * (d : ℝ) * (k : ℝ) / 256 ≤ p) :
    (d : ℝ) ^ k * Real.exp (-p) ≤ ((d : ℝ) ^ k) ^ (1 - uniformVMatrixGamma d ε) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hpow : (d : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (d : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos, mul_comm]
  rw [← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hd_pos.le, Real.rpow_natCast, hpow,
    ← Real.exp_add, Real.rpow_def_of_pos hd_pos]
  refine Real.exp_le_exp.mpr ?_
  have hgk := gamma_mul_k_log_eq (k := k) hd hε0 hε1
  linarith [show Real.log (d : ℝ) * ((k : ℝ) * (1 - uniformVMatrixGamma d ε)) =
    (k : ℝ) * Real.log (d : ℝ) - uniformVMatrixGamma d ε * (k : ℝ) * Real.log (d : ℝ) by ring]

/-- Linear factor bound `d ^ k * (1 - p) ≤ (d ^ k) ^ (1 - uniformVMatrixGamma d ε)`. -/
theorem mul_one_sub_le_rpow_one_sub_gamma {d k : ℕ} (hd : 2 ≤ d)
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : uniformVMatrixDelta d ε ^ 2 * (d : ℝ) * (k : ℝ) / 256 ≤ p) :
    (d : ℝ) ^ k * (1 - p) ≤ ((d : ℝ) ^ k) ^ (1 - uniformVMatrixGamma d ε) := by
  have h1p : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  exact (mul_le_mul_of_nonneg_left h1p (by positivity)).trans
    (mul_exp_neg_le_rpow_one_sub_gamma hd hε0 hε1 hp)

end UniformParameters

/-! ### 2. Candidate-set cardinality bounds under uniform weights -/

section UniformCandidates

private def lastCoordSet {k d : ℕ} (x : TupleIndex fun _ : Fin k ↦ d) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ (x i).val = d - 1

private lemma tupleScore_uniform_eq {k d : ℕ} (x : TupleIndex fun _ : Fin k ↦ d) :
    tupleScore (fun _ : Fin k ↦ d) (fun _ ↦ 1) x = ((lastCoordSet x).card : ℝ) := by
  rw [tupleScore_eq_sum, lastCoordSet, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private lemma tupleMeanScore_uniform_eq (k d : ℕ) :
    tupleMeanScore (fun _ : Fin k ↦ d) (fun _ ↦ 1) = (1 / (d : ℝ)) * (k : ℝ) := by
  rw [tupleMeanScore_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

private lemma lastCoordSet_subset_of_coord {k d : ℕ}
    {x y : TupleIndex fun _ : Fin k ↦ d}
    (hcoord : ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d - 1) :
    lastCoordSet x ⊆ lastCoordSet y := fun i hi ↦ by
  have hxi : (x i).val = d - 1 := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rcases hcoord i with h | h <;> omega⟩

private lemma lastCoordSet_sdiff_bound {k d : ℕ} {δ : ℝ}
    {x y : TupleIndex fun _ : Fin k ↦ d}
    (hcoord : ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d - 1)
    (hy_card : ((lastCoordSet y).card : ℝ) < (1 / (d : ℝ) + δ) * k)
    (hx_card : (1 / (d : ℝ) - δ) * k < ((lastCoordSet x).card : ℝ)) :
    lastCoordSet x ⊆ lastCoordSet y ∧
      (lastCoordSet y \ lastCoordSet x).card ≤ ⌊2 * δ * k⌋₊ := by
  have hsub := lastCoordSet_subset_of_coord hcoord
  refine ⟨hsub, Nat.le_floor ?_⟩
  have hcard_sdiff : ((lastCoordSet y \ lastCoordSet x).card : ℝ) =
      ((lastCoordSet y).card : ℝ) - ((lastCoordSet x).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  linarith

private lemma sum_powerset_filter_le {α : Type*} (A : Finset α) (m : ℕ)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ U ∈ A.powerset.filter (fun U ↦ U.card ≤ m), f U.card ≤
      ∑ i ∈ Finset.range (m + 1), (A.card.choose i : ℝ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
    (fun U hU ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hU).2))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : (A.powerset.filter (fun U ↦ U.card ≤ m)).filter (fun U ↦ U.card = i) ⊆
      A.powersetCard i := fun U hU ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).1,
        (Finset.mem_filter.mp hU).2⟩
  rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard i A)) (hf i)

private lemma exp_two_delta_log_six_div_delta_le {d k : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δ : ℝ := uniformVMatrixDelta d ε
    Real.exp (2 * δ * Real.log (6 / δ) * k) ≤ ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := by
  intro δ
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hL_gt1 : 1 < Real.log (Real.exp 1 / ε) := one_lt_log_exp_one_div hε0 hε1
  have hL_pos : 0 < Real.log (Real.exp 1 / ε) := zero_lt_one.trans hL_gt1
  have hδ_pos : 0 < δ := uniformVMatrixDelta_pos hd hε0 hε1
  have hL_le : Real.log (Real.exp 1 / ε) ≤ Real.exp 1 / ε :=
    (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) hε0)).trans (by linarith)
  have hsix_div_le : 6 / δ ≤ (d : ℝ) ^ 9 * (Real.exp 1 / ε) ^ 2 := by
    have hsix_eq : 6 / δ = 192 * (d : ℝ) * (Real.log (Real.exp 1 / ε) / ε) := by
      dsimp only [δ]; unfold uniformVMatrixDelta; field_simp [hε0.ne', hd_pos.ne']; norm_num
    have h192 : (192 : ℝ) ≤ (d : ℝ) ^ 8 :=
      (by norm_num : (192 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hd_real 8)
    have hL_div_le : Real.log (Real.exp 1 / ε) / ε ≤ (Real.exp 1 / ε) ^ 2 := by
      refine (div_le_div_of_nonneg_right hL_le hε0.le).trans ?_
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hsq : (Real.exp 1 / ε) ^ 2 = Real.exp 1 * (Real.exp 1 / ε ^ 2) := by ring
      rw [show (Real.exp 1 / ε) / ε = Real.exp 1 / ε ^ 2 by ring, hsq]
      nlinarith [div_pos (Real.exp_pos 1) (sq_pos_of_pos hε0)]
    rw [hsix_eq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h192 hd_pos.le) hL_div_le
      (div_nonneg hL_pos.le hε0.le) (by positivity)).trans_eq (by ring)
  have hlog_six : Real.log (6 / δ) ≤ 16 * Real.log (Real.exp 1 / ε) * Real.log (d : ℝ) := by
    have hlog1 := Real.log_le_log (div_pos (by norm_num) hδ_pos) hsix_div_le
    rw [Real.log_mul (pow_ne_zero 9 hd_pos.ne')
      (pow_ne_zero 2 (div_ne_zero (Real.exp_ne_zero 1) hε0.ne')), Real.log_pow, Real.log_pow]
      at hlog1
    nlinarith [one_le_two_mul_log_nat hd]
  have hexp_le : 2 * δ * Real.log (6 / δ) * k ≤ (ε / (d : ℝ)) * (k : ℝ) * Real.log (d : ℝ) := by
    have h2δ : 2 * δ * Real.log (6 / δ) ≤ (ε / (d : ℝ)) * Real.log (d : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hlog_six (by positivity)).trans_eq ?_
      dsimp only [δ]; unfold uniformVMatrixDelta; field_simp [hd_pos.ne', hL_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_right h2δ (Nat.cast_nonneg k)).trans_eq (by ring)
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by
    rw [← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]
    congr 1; ring)

private lemma binomial_base_prefix_le {d k s m : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {b : ℝ} (hb1 : 1 ≤ b) (hbd : b ≤ (d : ℝ))
    (hm_le : (m : ℝ) ≤ 2 * uniformVMatrixDelta d ε * k)
    (hm_gt : m = 0 ∨ uniformVMatrixDelta d ε * k < (m : ℝ))
    (hs_bound : (s : ℝ) * b ≤ 2 * (k : ℝ)) :
    (∑ i ∈ Finset.range (m + 1), (s.choose i : ℝ) * b ^ i) ≤
      ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hL_gt1 : 1 < Real.log (Real.exp 1 / ε) := one_lt_log_exp_one_div hε0 hε1
  have hδ_pos : 0 < uniformVMatrixDelta d ε := uniformVMatrixDelta_pos hd hε0 hε1
  have h4δ_le : 4 * uniformVMatrixDelta d ε ≤ ε / (d : ℝ) := by
    unfold uniformVMatrixDelta
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith [mul_pos hε0 hd_pos]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa using Real.one_le_rpow (one_le_pow₀ (by linarith)) (by positivity)
  · rcases lt_or_ge s m with hsm | hms
    · have hsum_s : (∑ i ∈ Finset.range (m + 1), (s.choose i : ℝ) * b ^ i) =
          ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) * b ^ i := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hsm.le)) fun i _ hi ↦
        ?_).symm
        simp [Nat.choose_eq_zero_of_lt
          (Nat.not_le.mp fun h ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
      have hbin : (∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) * b ^ i) = (b + 1) ^ s := by
        have h := (add_pow b 1 s).symm
        simp only [one_pow, mul_one] at h
        simpa [mul_comm] using h
      have hb1_le : (b + 1) ^ s ≤ (d : ℝ) ^ (2 * s) :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith : b + 1 ≤ (d : ℝ) ^ 2) s).trans_eq
          (pow_mul (d : ℝ) 2 s).symm
      rw [hsum_s, hbin]
      refine hb1_le.trans ?_
      rw [← Real.rpow_natCast (d : ℝ) (2 * s), ← Real.rpow_natCast (d : ℝ) k,
        ← Real.rpow_mul hd_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hs_le_m : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm.le
      have h4δk := mul_le_mul_of_nonneg_right h4δ_le (Nat.cast_nonneg k)
      push_cast; linarith
    · have hm_gt' : uniformVMatrixDelta d ε * k < (m : ℝ) := hm_gt.resolve_left (by omega)
      have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsum_le : (∑ i ∈ Finset.range (m + 1), (s.choose i : ℝ) * b ^ i) ≤
          (∑ i ∈ Finset.range (m + 1), (s.choose i : ℝ)) * b ^ m := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
      have hchoose := sum_choose_le_exp_div_pow hms
      have hbase_le : Real.exp 1 * (s : ℝ) / (m : ℝ) * b ≤ 6 / uniformVMatrixDelta d ε := by
        have hnum_le : Real.exp 1 * ((s : ℝ) * b) ≤ 6 * (k : ℝ) := by
          have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (zero_le_one.trans hb1)]
        rw [show Real.exp 1 * (s : ℝ) / (m : ℝ) * b = (Real.exp 1 * ((s : ℝ) * b)) / (m : ℝ) by
          ring, div_le_div_iff₀ hm_r hδ_pos]
        nlinarith
      have hpow_le : ((Real.exp 1 * (s : ℝ) / (m : ℝ)) ^ m) * b ^ m ≤
          (6 / uniformVMatrixDelta d ε) ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase_le m
      have hsix_gt1 : 1 < 6 / uniformVMatrixDelta d ε := by
        have hδ1 := uniformVMatrixDelta_lt_inv hd hε0 hε1
        have : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
        rw [one_lt_div hδ_pos]; linarith
      have hrpow_le : (6 / uniformVMatrixDelta d ε) ^ m ≤
          Real.exp (2 * uniformVMatrixDelta d ε * Real.log (6 / uniformVMatrixDelta d ε) * k) := by
        rw [← Real.rpow_natCast (6 / uniformVMatrixDelta d ε) m,
          Real.rpow_def_of_pos (zero_lt_one.trans hsix_gt1)]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos hsix_gt1])
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hchoose (by positivity)).trans
        (hpow_le.trans (hrpow_le.trans (exp_two_delta_log_six_div_delta_le hd hε0 hε1))))

private lemma floor_two_delta_cases {d k : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δ : ℝ := uniformVMatrixDelta d ε
    (⌊2 * δ * k⌋₊ : ℝ) ≤ 2 * δ * k ∧ (⌊2 * δ * k⌋₊ = 0 ∨ δ * k < (⌊2 * δ * k⌋₊ : ℝ)) := by
  intro δ
  have hδ_pos : 0 < δ := uniformVMatrixDelta_pos hd hε0 hε1
  refine ⟨Nat.floor_le (by positivity), ?_⟩
  rcases Nat.eq_zero_or_pos ⌊2 * δ * k⌋₊ with hm0 | hm_pos
  · exact Or.inl hm0
  · right
    have hm1 : (1 : ℝ) ≤ (⌊2 * δ * k⌋₊ : ℝ) := by exact_mod_cast hm_pos
    linarith [Nat.lt_floor_add_one (2 * δ * k)]

private def reconstructCol {k d : ℕ} (hd : 2 ≤ d)
    (y : TupleIndex fun _ : Fin k ↦ d) (U : Finset (Fin k)) (f : U → Fin (d - 1)) :
    TupleIndex fun _ : Fin k ↦ d := fun i ↦
  if hiU : i ∈ U then ⟨(f ⟨i, hiU⟩).val, Nat.lt_of_lt_of_le (f ⟨i, hiU⟩).isLt (Nat.sub_le d 1)⟩
  else if i ∈ lastCoordSet y then ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  else y i

private lemma card_colCandidates_uniform_le {k d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {y : TupleIndex fun _ : Fin k ↦ d}
    (hy : y ∉ highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k)) :
    ((colCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k) y).card : ℝ) ≤
      ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := by
  classical
  set δ : ℝ := uniformVMatrixDelta d ε
  set m : ℕ := ⌊2 * δ * k⌋₊
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_lt : δ < 1 / (d : ℝ) := uniformVMatrixDelta_lt_inv hd hε0 hε1
  have hy_lt : ((lastCoordSet y).card : ℝ) < (1 / (d : ℝ) + δ) * k := by
    rw [mem_highScoreSet_iff, tupleScore_uniform_eq, tupleMeanScore_uniform_eq] at hy
    linarith [not_le.mp hy]
  set 𝒰 : Finset (Finset (Fin k)) := (lastCoordSet y).powerset.filter fun U ↦ U.card ≤ m
  set P : Finset (Σ U : Finset (Fin k), U → Fin (d - 1)) := 𝒰.sigma fun _ ↦ Finset.univ
  have hcard_le : (colCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k) y).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn
      (fun x ↦ ⟨lastCoordSet y \ lastCoordSet x, fun u ↦ ⟨(x u.1).val, by
        have hu := Finset.mem_sdiff.mp u.2
        have hne : (x u.1).val ≠ d - 1 := fun h ↦
          hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hlt := (x u.1).isLt; dsimp only at hlt; omega⟩⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    · obtain ⟨hx_low, hcoord⟩ := mem_colCandidates_iff.mp hx
      have hx_gt : (1 / (d : ℝ) - δ) * k < ((lastCoordSet x).card : ℝ) := by
        rw [mem_lowScoreSet_iff, tupleScore_uniform_eq, tupleMeanScore_uniform_eq] at hx_low
        linarith [not_le.mp hx_low]
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          (lastCoordSet_sdiff_bound hcoord hy_lt hx_gt).2⟩, Finset.mem_univ _⟩
    · have hrec : ∀ x ∈ colCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k) y,
          reconstructCol hd y (lastCoordSet y \ lastCoordSet x)
            (fun u ↦ ⟨(x u.1).val, by
              have hu := Finset.mem_sdiff.mp u.2
              have hne : (x u.1).val ≠ d - 1 := fun h ↦
                hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hlt := (x u.1).isLt; dsimp only at hlt; omega⟩) = x := fun x hx ↦ by
        obtain ⟨_, hcoord⟩ := mem_colCandidates_iff.mp hx
        ext i; dsimp only [reconstructCol]; split_ifs with hiU hiy
        · rfl
        · have hx_in : i ∈ lastCoordSet x := by
            by_contra hnx; exact hiU (Finset.mem_sdiff.mpr ⟨hiy, hnx⟩)
          exact (Finset.mem_filter.mp hx_in).2.symm
        · have hy_ne : (y i).val ≠ d - 1 := fun h ↦
            hiy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact (hcoord i).resolve_right hy_ne
      rw [← hrec x₁ hx₁, ← hrec x₂ hx₂]
      exact congrArg (fun p : Σ U : Finset (Fin k), U → Fin (d - 1) ↦ reconstructCol hd y p.1 p.2)
        heq
  have hP_card : (P.card : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), ((lastCoordSet y).card.choose i : ℝ) *
        ((d - 1 : ℕ) : ℝ) ^ i := by
    have hP_eq : (P.card : ℝ) = ∑ U ∈ 𝒰, ((d - 1 : ℕ) : ℝ) ^ U.card := by
      simp [P, Finset.card_sigma]
    rw [hP_eq]
    exact sum_powerset_filter_le (lastCoordSet y) m (fun i ↦ ((d - 1 : ℕ) : ℝ) ^ i)
      fun _ ↦ by positivity
  have hb1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  have hbd : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have hs_bound : ((lastCoordSet y).card : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have hy_le : ((lastCoordSet y).card : ℝ) ≤ (2 / (d : ℝ)) * (k : ℝ) := by
      have : 1 / (d : ℝ) + δ ≤ 2 / (d : ℝ) := by
        linarith [show 1 / (d : ℝ) + 1 / (d : ℝ) = 2 / (d : ℝ) by ring]
      exact hy_lt.le.trans (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg k))
    calc ((lastCoordSet y).card : ℝ) * ((d - 1 : ℕ) : ℝ)
        ≤ ((2 / (d : ℝ)) * (k : ℝ)) * (d : ℝ) :=
          mul_le_mul hy_le hbd (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (k : ℝ) := by field_simp [hd_pos.ne']
  obtain ⟨hm_le, hm_gt⟩ := floor_two_delta_cases (k := k) hd hε0 hε1
  exact (Nat.cast_le.mpr hcard_le).trans (hP_card.trans
    (binomial_base_prefix_le hd hε0 hε1 hb1 hbd hm_le hm_gt hs_bound))

private lemma card_rowCandidates_uniform_le {k d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {x : TupleIndex fun _ : Fin k ↦ d}
    (hx : x ∉ lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k)) :
    ((rowCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k) x).card : ℝ) ≤
      ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := by
  classical
  set δ : ℝ := uniformVMatrixDelta d ε
  set m : ℕ := ⌊2 * δ * k⌋₊
  have hx_gt : (1 / (d : ℝ) - δ) * k < ((lastCoordSet x).card : ℝ) := by
    rw [mem_lowScoreSet_iff, tupleScore_uniform_eq, tupleMeanScore_uniform_eq] at hx
    linarith [not_le.mp hx]
  set 𝒰 : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.filter
    fun U ↦ U.card ≤ m
  have hcard_le : (rowCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k) x).card ≤ 𝒰.card := by
    refine Finset.card_le_card_of_injOn (fun y ↦ lastCoordSet y \ lastCoordSet x)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
    · obtain ⟨hy_high, hcoord⟩ := mem_rowCandidates_iff.mp hy
      have hy_lt : ((lastCoordSet y).card : ℝ) < (1 / (d : ℝ) + δ) * k := by
        rw [mem_highScoreSet_iff, tupleScore_uniform_eq, tupleMeanScore_uniform_eq] at hy_high
        linarith [not_le.mp hy_high]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (lastCoordSet_sdiff_bound hcoord hy_lt hx_gt).2⟩
    · have h1 := (mem_rowCandidates_iff.mp hy₁).2
      have h2 := (mem_rowCandidates_iff.mp hy₂).2
      ext i
      have hmem : i ∈ lastCoordSet y₁ \ lastCoordSet x ↔ i ∈ lastCoordSet y₂ \ lastCoordSet x := by
        dsimp only at heq; rw [heq]
      by_cases hxi : (x i).val = d - 1
      · have hy1 : (y₁ i).val = d - 1 := by rcases h1 i with h | h <;> omega
        have hy2 : (y₂ i).val = d - 1 := by rcases h2 i with h | h <;> omega
        omega
      · have hnx : i ∉ lastCoordSet x := fun h ↦ hxi (Finset.mem_filter.mp h).2
        by_cases hy1 : (y₁ i).val = d - 1
        · have hin1 : i ∈ lastCoordSet y₁ \ lastCoordSet x :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩, hnx⟩
          exact hy1.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hmem.mp hin1)).1).2.symm
        · have hy2 : (y₂ i).val ≠ d - 1 := fun h ↦ hy1
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hmem.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hnx⟩))).1).2
          exact ((h1 i).resolve_right hy1).trans ((h2 i).resolve_right hy2).symm
  have h𝒰_card : (𝒰.card : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (k.choose i : ℝ) * (1 : ℝ) ^ i := by
    have h1 : (𝒰.card : ℝ) = ∑ U ∈ 𝒰, (1 : ℝ) ^ U.card := by simp
    rw [h1]
    have h2 := sum_powerset_filter_le (Finset.univ : Finset (Fin k)) m (fun i ↦ (1 : ℝ) ^ i)
      fun _ ↦ by positivity
    rwa [Finset.card_univ, Fintype.card_fin] at h2
  obtain ⟨hm_le, hm_gt⟩ := floor_two_delta_cases (k := k) hd hε0 hε1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact (Nat.cast_le.mpr hcard_le).trans (h𝒰_card.trans
    (binomial_base_prefix_le hd hε0 hε1 le_rfl (by linarith) hm_le hm_gt
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k])))

/-- Uniform bound `max M_c M_r ≤ (d ^ k) ^ (ε / d)` across all `k : ℕ`. -/
theorem maxCandidates_uniform_le {k d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (max (maxColCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k))
      (maxRowCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (uniformVMatrixDelta d ε * k)) : ℝ) ≤
      ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ ((d : ℝ) ^ k) ^ (ε / (d : ℝ)) := Real.rpow_nonneg (pow_nonneg hd_pos.le k) _
  refine max_le ?_ ?_
  · rw [maxColCandidates_def]
    exact Finset.sup_induction (p := fun n : ℕ ↦ (n : ℝ) ≤ ((d : ℝ) ^ k) ^ (ε / (d : ℝ)))
      (by simpa using hnonneg) (fun _ ha _ hb ↦ by push_cast; exact max_le ha hb)
      fun _ hy ↦ card_colCandidates_uniform_le hd hε0 hε1 (Finset.mem_sdiff.mp hy).2
  · rw [maxRowCandidates_def]
    exact Finset.sup_induction (p := fun n : ℕ ↦ (n : ℝ) ≤ ((d : ℝ) ^ k) ^ (ε / (d : ℝ)))
      (by simpa using hnonneg) (fun _ ha _ hb ↦ by push_cast; exact max_le ha hb)
      fun _ hx ↦ card_rowCandidates_uniform_le hd hε0 hε1 (Finset.mem_sdiff.mp hx).2

end UniformCandidates

/-! ### 3. Binomial weight concentration and unimodality across all `k ≥ 1` -/

section BinomialConcentration

/-- Binomial fiber count `k.choose j * (d - 1) ^ (k - j)` of tuples with `j` last coordinates. -/
def binomCount (d k j : ℕ) : ℕ :=
  k.choose j * (d - 1) ^ (k - j)

private lemma card_lastCoordSet_eq {d k j : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter fun x : TupleIndex (fun _ : Fin k ↦ d) ↦ (lastCoordSet x).card = j).card =
      binomCount d k j := by
  classical
  set S := Finset.univ.filter fun x : TupleIndex (fun _ : Fin k ↦ d) ↦ (lastCoordSet x).card = j
  set P : Finset (Σ U : Finset (Fin k), (↥((Finset.univ : Finset (Fin k)) \ U) → Fin (d - 1))) :=
    ((Finset.univ : Finset (Fin k)).powersetCard j).sigma fun _ ↦ Finset.univ
  have hbij : S.card = P.card := by
    refine Finset.card_bij
      (fun x _ ↦ ⟨lastCoordSet x, fun u ↦ ⟨(x u.1).val, by
        have hnot : u.1 ∉ lastCoordSet x := (Finset.mem_sdiff.mp u.2).2
        have hne : (x u.1).val ≠ d - 1 := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hlt := (x u.1).isLt; dsimp only at hlt; omega⟩⟩)
      (fun x hx ↦ Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_univ _⟩)
      (fun x₁ _ x₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_)
    · have hU : lastCoordSet x₁ = lastCoordSet x₂ := congrArg Sigma.fst heq
      ext i
      by_cases hi : i ∈ lastCoordSet x₁
      · have hi2 : i ∈ lastCoordSet x₂ := hU ▸ hi
        exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi2).2.symm
      · have hi2 : i ∉ lastCoordSet x₂ := hU ▸ hi
        let mkTuple : (Σ U : Finset (Fin k), (↥(Finset.univ \ U) → Fin (d - 1))) → ℕ :=
          fun q ↦ if h : i ∈ Finset.univ \ q.1 then (q.2 ⟨i, h⟩).val else d - 1
        have hv := congrArg mkTuple heq
        have hs1 : i ∈ Finset.univ \ lastCoordSet x₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        have hs2 : i ∈ Finset.univ \ lastCoordSet x₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi2⟩
        simpa [mkTuple, hi, hi2] using hv
    · rcases p with ⟨U, f⟩
      have hUcard : U.card = j := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).1).2
      let x : TupleIndex (fun _ : Fin k ↦ d) := fun i ↦
        if hi : i ∈ U then ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
        else ⟨(f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).val,
          Nat.lt_of_lt_of_le (f _).isLt (Nat.sub_le d 1)⟩
      have hlast : lastCoordSet x = U := by
        ext i
        simp only [lastCoordSet, Finset.mem_filter, Finset.mem_univ, true_and, x]
        split_ifs with hi
        · simp [hi]
        · simp only [hi, iff_false]
          have hlt := (f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).isLt
          omega
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlast, hUcard]⟩, ?_⟩
      have hsigma_eq : ∀ (V : Finset (Fin k)) (hVU : V = U)
          (g : ↥(Finset.univ \ V) → Fin (d - 1)),
          (∀ u : ↥(Finset.univ \ V),
            (g u).val = (f ⟨u.1, hVU ▸ u.2⟩).val) →
          (⟨V, g⟩ : Σ W : Finset (Fin k), ↥(Finset.univ \ W) → Fin (d - 1)) = ⟨U, f⟩ := by
        rintro V rfl g hg
        congr 1; ext u; exact hg u
      refine hsigma_eq (lastCoordSet x) hlast _ fun ⟨i, hi⟩ ↦ ?_
      have hnu : i ∉ U := by
        have h1 : i ∉ lastCoordSet x := (Finset.mem_sdiff.mp hi).2
        rwa [hlast] at h1
      simp [x, hnu]
  rw [hbij]
  simp only [P, Finset.card_sigma, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin]
  have hterm : ∀ U ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      (d - 1) ^ (Finset.univ \ U).card = (d - 1) ^ (k - j) := fun U hU ↦ by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ,
      Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, binomCount]

/-- Total binomial count identity `∑_{j ≤ k} binomCount d k j = d ^ k`. -/
theorem sum_binomCount_eq (d k : ℕ) (hd : 2 ≤ d) :
    ∑ j ∈ Finset.range (k + 1), (binomCount d k j : ℝ) = (d : ℝ) ^ k := by
  have hnat : ∑ j ∈ Finset.range (k + 1), binomCount d k j = d ^ k := by
    rw [← Finset.sum_congr rfl fun j _ ↦ card_lastCoordSet_eq (k := k) (j := j) hd,
      ← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have huniv : (Finset.range (k + 1)).biUnion
        (fun j ↦ Finset.univ.filter fun x : TupleIndex (fun _ : Fin k ↦ d) ↦
          (lastCoordSet x).card = j) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨(lastCoordSet x).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)), rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast hnat

private lemma binomCount_step {d k j : ℕ} (hj : j < k) :
    (j + 1) * (d - 1) * binomCount d k (j + 1) = (k - j) * binomCount d k j := by
  unfold binomCount
  have hch : k.choose (j + 1) * (j + 1) = k.choose j * (k - j) :=
    Nat.choose_succ_right_eq k j
  have hpow : (d - 1) ^ (k - j) = (d - 1) * (d - 1) ^ (k - (j + 1)) := by
    rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
  calc (j + 1) * (d - 1) * (k.choose (j + 1) * (d - 1) ^ (k - (j + 1)))
      = (k.choose (j + 1) * (j + 1)) * ((d - 1) * (d - 1) ^ (k - (j + 1))) := by ring
    _ = (k.choose j * (k - j)) * (d - 1) ^ (k - j) := by rw [hch, ← hpow]
    _ = (k - j) * (k.choose j * (d - 1) ^ (k - j)) := by ring

private lemma binomCount_mono_le_mode {d k : ℕ} (hd : 2 ≤ d) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ ≤ (k + 1) / d → binomCount d k j₁ ≤ binomCount d k j₂ := by
  intro j₁ j₂ h12 h2m
  induction h12 with
  | refl => exact le_rfl
  | @step j h1j ih =>
    refine (ih (by omega)).trans ?_
    have hjd : (j + 1) * d ≤ k + 1 :=
      (Nat.mul_comm d (j + 1)) ▸ Nat.mul_le_of_le_div d (j + 1) (k + 1) h2m
    have hjk : j < k := by nlinarith
    have hcoef : (j + 1) * (d - 1) ≤ k - j := by
      have : (j + 1) * d = (j + 1) * (d - 1) + (j + 1) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hpos : 0 < (j + 1) * (d - 1) := Nat.mul_pos (Nat.succ_pos j) (by omega)
    have hstep := binomCount_step (d := d) hjk
    have hle : (j + 1) * (d - 1) * binomCount d k j ≤
        (j + 1) * (d - 1) * binomCount d k (j + 1) := by
      rw [hstep]; exact Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hle hpos

private lemma binomCount_anti_ge_mode {d k : ℕ} (hd : 2 ≤ d) :
    ∀ {j₁ j₂ : ℕ}, (k + 1) / d ≤ j₁ → j₁ ≤ j₂ → binomCount d k j₂ ≤ binomCount d k j₁ := by
  intro j₁ j₂ hm1 h12
  induction h12 with
  | refl => exact le_rfl
  | @step j h1j ih =>
    refine le_trans ?_ (ih)
    by_cases hjk : j < k
    · have hgt : k + 1 < (j + 1) * d := by
        have h1 : (k + 1) / d < j + 1 := Nat.lt_succ_of_le (hm1.trans h1j)
        have hdiv := Nat.div_add_mod (k + 1) d
        have hmod := Nat.mod_lt (k + 1) (by omega : 0 < d)
        nlinarith
      have hcoef : k - j ≤ (j + 1) * (d - 1) := by
        have : (j + 1) * d = (j + 1) * (d - 1) + (j + 1) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have hpos : 0 < (j + 1) * (d - 1) := Nat.mul_pos (Nat.succ_pos j) (by omega)
      have hstep := binomCount_step (d := d) hjk
      have hle : (j + 1) * (d - 1) * binomCount d k (j + 1) ≤
          (j + 1) * (d - 1) * binomCount d k j := by
        rw [hstep]; exact Nat.mul_le_mul_right _ hcoef
      exact Nat.le_of_mul_le_mul_left hle hpos
    · have h0 : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [binomCount, h0]

private lemma binomCount_le_mode {d k : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    binomCount d k j ≤ binomCount d k ((k + 1) / d) := by
  rcases le_or_gt j ((k + 1) / d) with hle | hgt
  · exact binomCount_mono_le_mode hd hle le_rfl
  · exact binomCount_anti_ge_mode hd le_rfl hgt.le

private lemma sum_centered_sq_binomCount_le {d k : ℕ} (hd : 2 ≤ d) :
    ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - (k : ℝ) / (d : ℝ)) ^ 2 * (binomCount d k j : ℝ) ≤
      ((k : ℝ) / (d : ℝ)) * (d : ℝ) ^ k := by
  classical
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  let Y : Fin k → Fin d → ℝ := fun _ a ↦ (if a.val = d - 1 then (1 : ℝ) else 0) - 1 / (d : ℝ)
  have hY_sum : ∀ i : Fin k, ∑ a : Fin d, Y i a = 0 := fun _ ↦ by
    let aLast : Fin d := ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hind : (∑ a : Fin d, if a.val = d - 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single aLast]
      · simp [aLast]
      · intro a _ ha; simp [show a.val ≠ d - 1 from fun h ↦ ha (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ aLast) h
    simp only [Y, Finset.sum_sub_distrib, hind, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hY_sq : ∀ i : Fin k, ∑ a : Fin d, Y i a ^ 2 = ((d : ℝ) - 1) / (d : ℝ) := fun i ↦ by
    let aLast : Fin d := ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hterm : ∀ a : Fin d, Y i a ^ 2 =
        (if a.val = d - 1 then 1 - 2 / (d : ℝ) else 0) + 1 / (d : ℝ) ^ 2 := fun a ↦ by
      dsimp only [Y]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hind : (∑ a : Fin d, if a.val = d - 1 then 1 - 2 / (d : ℝ) else 0) = 1 - 2 / (d : ℝ) := by
      rw [Finset.sum_eq_single aLast]
      · simp [aLast]
      · intro a _ ha; simp [show a.val ≠ d - 1 from fun h ↦ ha (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ aLast) h
    rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hprod_single : ∀ (i : Fin k) (f : Fin d → ℝ),
      ∑ x : TupleIndex (fun _ : Fin k ↦ d), f (x i) = (d : ℝ) ^ (k - 1) * ∑ a : Fin d, f a := by
    intro i f
    have h1 : (∏ j : Fin k, ∑ a : Fin d, if j = i then f a else 1) =
        ∑ x : TupleIndex (fun _ : Fin k ↦ d), ∏ j : Fin k, if j = i then f (x j) else 1 := by
      simpa using Finset.prod_univ_sum (t := fun _ : Fin k ↦ (Finset.univ : Finset (Fin d)))
        (f := fun j a ↦ if j = i then f a else (1 : ℝ))
    have hrhs : ∀ x : TupleIndex (fun _ : Fin k ↦ d),
        (∏ j : Fin k, if j = i then f (x j) else 1) = f (x i) := fun x ↦ by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrhs] at h1
    rw [← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have herase : ∏ j ∈ Finset.univ.erase i, (∑ _a : Fin d, if j = i then f _a else (1 : ℝ)) =
        (d : ℝ) ^ (k - 1) := by
      have ht : ∀ j ∈ Finset.univ.erase i,
          (∑ a : Fin d, if j = i then f a else (1 : ℝ)) = (d : ℝ) := fun j hj ↦ by
        simp [Finset.ne_of_mem_erase hj]
      rw [Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [herase, mul_comm]
  have hprod_pair : ∀ {i₁ i₂ : Fin k}, i₁ ≠ i₂ →
      ∑ x : TupleIndex (fun _ : Fin k ↦ d), Y i₁ (x i₁) * Y i₂ (x i₂) = 0 := by
    intro i₁ i₂ hne
    have h1 : (∏ j : Fin k, ∑ a : Fin d,
        if j = i₁ then Y i₁ a else if j = i₂ then Y i₂ a else 1) =
        ∑ x : TupleIndex (fun _ : Fin k ↦ d),
          ∏ j : Fin k, if j = i₁ then Y i₁ (x j) else if j = i₂ then Y i₂ (x j) else 1 := by
      simpa using Finset.prod_univ_sum (t := fun _ : Fin k ↦ (Finset.univ : Finset (Fin d)))
        (f := fun j a ↦ if j = i₁ then Y i₁ a else if j = i₂ then Y i₂ a else (1 : ℝ))
    have hrhs : ∀ x : TupleIndex (fun _ : Fin k ↦ d),
        (∏ j : Fin k, if j = i₁ then Y i₁ (x j) else if j = i₂ then Y i₂ (x j) else 1) =
          Y i₁ (x i₁) * Y i₂ (x i₂) := fun x ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      simp only [ite_true, ite_eq_right hne.symm]
      have hrest : ∏ j ∈ (Finset.univ.erase i₁).erase i₂,
          (if j = i₁ then Y i₁ (x j) else if j = i₂ then Y i₂ (x j) else 1) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj1, hj2]
      rw [hrest, mul_one]
    simp_rw [hrhs] at h1
    rw [← h1]
    exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hY_sum i₁])
  have hfib : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) - (k : ℝ) / (d : ℝ)) ^ 2 * (binomCount d k j : ℝ)
      = ∑ x : TupleIndex (fun _ : Fin k ↦ d), (∑ i : Fin k, Y i (x i)) ^ 2 := by
    have hscore : ∀ x : TupleIndex (fun _ : Fin k ↦ d),
        ∑ i : Fin k, Y i (x i) = ((lastCoordSet x).card : ℝ) - (k : ℝ) / (d : ℝ) := fun x ↦ by
      simp only [Y, Finset.sum_sub_distrib, ← tupleScore_eq_sum (fun _ : Fin k ↦ d) (fun _ ↦ 1) x,
        tupleScore_uniform_eq x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp_rw [hscore]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ (lastCoordSet x).card)
      (t := Finset.range (k + 1)) (fun x _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul, card_lastCoordSet_eq hd, mul_comm]
  rw [hfib]
  have hexpand : ∑ x : TupleIndex (fun _ : Fin k ↦ d), (∑ i : Fin k, Y i (x i)) ^ 2 =
      ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ x : TupleIndex (fun _ : Fin k ↦ d),
        Y i₁ (x i₁) * Y i₂ (x i₂) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hexpand]
  have hinner : ∀ i₁ : Fin k,
      (∑ i₂ : Fin k, ∑ x : TupleIndex (fun _ : Fin k ↦ d), Y i₁ (x i₁) * Y i₂ (x i₂)) =
        (d : ℝ) ^ (k - 1) * (((d : ℝ) - 1) / (d : ℝ)) := fun i₁ ↦ by
    rw [Finset.sum_eq_single i₁]
    · simp_rw [← sq]
      rw [hprod_single i₁ (fun a ↦ Y i₁ a ^ 2), hY_sq i₁]
    · intro i₂ _ hne; exact hprod_pair hne.symm
    · intro h; exact absurd (Finset.mem_univ i₁) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdk : (d : ℝ) ^ (k - 1) * (((d : ℝ) - 1) / (d : ℝ)) ≤ (1 / (d : ℝ)) * (d : ℝ) ^ k := by
      have hpow : (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hpow]
      have h1 : ((d : ℝ) - 1) / (d : ℝ) ≤ (1 / (d : ℝ)) * (d : ℝ) := by
        rw [one_div_mul_cancel hd_pos.ne', div_le_one hd_pos]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hdk (Nat.cast_nonneg k)).trans_eq (by ring)

/-- Chebyshev central-mass lower bound for `binomCount d k`. -/
theorem sum_binomCount_chebyshev_ge {d k : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    (1 - (k : ℝ) / ((d : ℝ) * T ^ 2)) * (d : ℝ) ^ k ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| ≤ T),
        (binomCount d k j : ℝ) := by
  set J := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| ≤ T
  set Jc := Finset.range (k + 1) \ J
  have hsplit : ∑ j ∈ J, (binomCount d k j : ℝ) + ∑ j ∈ Jc, (binomCount d k j : ℝ) =
      (d : ℝ) ^ k := by
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _), sum_binomCount_eq d k hd]
  have htail : T ^ 2 * ∑ j ∈ Jc, (binomCount d k j : ℝ) ≤ ((k : ℝ) / (d : ℝ)) * (d : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity).trans
        (sum_centered_sq_binomCount_le hd))
    have hgt : T < |(j : ℝ) - (k : ℝ) / (d : ℝ)| := by
      have hnot : j ∉ J := (Finset.mem_sdiff.mp hj).2
      have hmem : j ∈ Finset.range (k + 1) := (Finset.mem_sdiff.mp hj).1
      simpa [J, hmem] using hnot
    have hsq : T ^ 2 ≤ ((j : ℝ) - (k : ℝ) / (d : ℝ)) ^ 2 := by
      rw [← sq_abs ((j : ℝ) - (k : ℝ) / (d : ℝ))]
      exact pow_le_pow_left₀ hT.le hgt.le 2
    exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
  have hJc_le : ∑ j ∈ Jc, (binomCount d k j : ℝ) ≤
      ((k : ℝ) / ((d : ℝ) * T ^ 2)) * (d : ℝ) ^ k := by
    rw [← le_div_iff₀' (sq_pos_of_pos hT)] at htail
    exact htail.trans_eq (by ring)
  linarith [show (1 - (k : ℝ) / ((d : ℝ) * T ^ 2)) * (d : ℝ) ^ k =
    (d : ℝ) ^ k - ((k : ℝ) / ((d : ℝ) * T ^ 2)) * (d : ℝ) ^ k by ring]

/-- Expresses `|C(δ k)| + |R(δ k)|` as `d ^ k` minus the central binomial mass. -/
theorem card_scoreSets_sum_eq_sdiff {d k : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hk : 1 ≤ k) :
    ((highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card +
      (lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card : ℝ) =
      (d : ℝ) ^ k -
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k),
          (binomCount d k j : ℝ) := by
  classical
  set C := highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)
  set R := lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)
  set Mid := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k
  set Mset := Finset.univ.filter fun x : TupleIndex (fun _ : Fin k ↦ d) ↦
    |((lastCoordSet x).card : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k
  have hδk : 0 < δ * (k : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hk)
  have hdisj_CR : Disjoint C R := Finset.disjoint_left.mpr fun x hC hR ↦ by
    have h1 := mem_highScoreSet_iff.mp hC
    have h2 := mem_lowScoreSet_iff.mp hR
    linarith
  have hcompl : C ∪ R = Finset.univ \ Mset := by
    ext x
    simp only [C, R, Mset, Finset.mem_union, mem_highScoreSet_iff, mem_lowScoreSet_iff,
      tupleScore_uniform_eq, tupleMeanScore_uniform_eq, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_lt]
    have hkd_eq : (1 : ℝ) / (d : ℝ) * (k : ℝ) = (k : ℝ) / (d : ℝ) := one_div_mul_eq_div _ _
    rw [le_abs, hkd_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  have hMcard : (Mset.card : ℝ) = ∑ j ∈ Mid, (binomCount d k j : ℝ) := by
    have hbi : Mset = Mid.biUnion fun j ↦
        Finset.univ.filter fun x : TupleIndex (fun _ : Fin k ↦ d) ↦ (lastCoordSet x).card = j := by
      ext x
      simp only [Mset, Mid, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
        Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ⟨(lastCoordSet x).card,
          ⟨Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)), hx⟩, rfl⟩,
        fun ⟨j, ⟨_, hj⟩, hxj⟩ ↦ by rwa [hxj]⟩
    have hnat : Mset.card = ∑ j ∈ Mid, binomCount d k j := by
      rw [hbi, Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      exact Finset.sum_congr rfl fun j _ ↦ card_lastCoordSet_eq hd
    exact_mod_cast hnat
  have hnat_eq : C.card + R.card + Mset.card = d ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj_CR, hcompl,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Mset), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hreal_eq : (C.card : ℝ) + (R.card : ℝ) + (Mset.card : ℝ) = (d : ℝ) ^ k := by
    exact_mod_cast hnat_eq
  linarith

/-- Mode-split row–column rigidity bound (used in the small-`δ k` regime `δ * k < 5`): deleting
rows with `|S_x| < m₀` and columns with `|S_y| > m₀` leaves a diagonal matrix (`maxRowColSupport ≤
1`) and drops the rank to at most `d ^ k - binomCount d k m₀`. -/
theorem rowColumnRigidity_vMatrixKroneckerUniform_mode_le
    {F : Type*} [Field F] {d k : ℕ} (hd : 2 ≤ d) (m₀ : ℕ) (X : Fin k → Fin d → F) :
    rowColumnRigidity (vMatrixKroneckerUniform d k X) (d ^ k - binomCount d k m₀) ≤ 1 := by
  classical
  set G := vMatrixKroneckerUniform d k X
  let R₀ : Finset (TupleIndex fun _ : Fin k ↦ d) :=
    Finset.univ.filter fun x ↦ (lastCoordSet x).card < m₀
  let C₀ : Finset (TupleIndex fun _ : Fin k ↦ d) :=
    Finset.univ.filter fun y ↦ m₀ < (lastCoordSet y).card
  let E₀ : Finset (TupleIndex fun _ : Fin k ↦ d) :=
    Finset.univ.filter fun x ↦ (lastCoordSet x).card = m₀
  let ER : Matrix (TupleIndex fun _ : Fin k ↦ d) (TupleIndex fun _ : Fin k ↦ d) F :=
    _root_.Matrix.of fun x y ↦ if x ∈ R₀ then G x y else 0
  let EC : Matrix (TupleIndex fun _ : Fin k ↦ d) (TupleIndex fun _ : Fin k ↦ d) F :=
    _root_.Matrix.of fun x y ↦ if x ∉ R₀ ∧ y ∈ C₀ then G x y else 0
  let Z : Matrix (TupleIndex fun _ : Fin k ↦ d) (TupleIndex fun _ : Fin k ↦ d) F := G - (ER + EC)
  have hER_rk : ER.rank ≤ R₀.card := by
    let LR : Matrix _ R₀ F := _root_.Matrix.of fun x r ↦ if x = r.1 then 1 else 0
    let MR : Matrix R₀ _ F := _root_.Matrix.of fun r y ↦ G r.1 y
    have hfac : ER = LR * MR := by
      ext x y; simp only [ER, LR, MR, _root_.Matrix.of_apply, _root_.Matrix.mul_apply]
      by_cases hx : x ∈ R₀
      · rw [ite_eq_left hx, Finset.sum_eq_single (⟨x, hx⟩ : R₀)]
        · simp
        · intro r _ hr; simp [show x ≠ r.1 from fun h ↦ hr (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ (⟨x, hx⟩ : R₀)) h
      · rw [ite_eq_right hx]; symm; exact Finset.sum_eq_zero fun r _ ↦ by
          simp [show x ≠ r.1 from fun h ↦ hx (h ▸ r.2)]
    rw [hfac]; exact (_root_.Matrix.rank_mul_le_right LR MR).trans
      (MR.rank_le_card_height.trans (by simp))
  have hEC_rk : EC.rank ≤ C₀.card := by
    let LC : Matrix _ C₀ F := _root_.Matrix.of fun x c ↦ if x ∉ R₀ then G x c.1 else 0
    let MC : Matrix C₀ _ F := _root_.Matrix.of fun c y ↦ if c.1 = y then 1 else 0
    have hfac : EC = LC * MC := by
      ext x y; simp only [EC, LC, MC, _root_.Matrix.of_apply, _root_.Matrix.mul_apply]
      by_cases hy : y ∈ C₀
      · simp only [hy, and_true]
        rw [Finset.sum_eq_single (⟨y, hy⟩ : C₀)]
        · simp
        · intro c _ hc; simp [show c.1 ≠ y from fun h ↦ hc (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ (⟨y, hy⟩ : C₀)) h
      · simp only [hy, and_false, ite_false]; symm
        exact Finset.sum_eq_zero fun c _ ↦ by simp [show c.1 ≠ y from fun h ↦ hy (h ▸ c.2)]
    rw [hfac]; exact (_root_.Matrix.rank_mul_le_left LC MC).trans
      (LC.rank_le_card_width.trans (by simp))
  have hcard_RC : R₀.card + C₀.card = d ^ k - binomCount d k m₀ := by
    have hdisj : Disjoint R₀ C₀ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcompl : R₀ ∪ C₀ = Finset.univ \ E₀ := by
      ext x; simp only [R₀, C₀, E₀, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; omega
    have hsum : (R₀ ∪ C₀).card + E₀.card = d ^ k := by
      rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E₀), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [← Finset.card_union_of_disjoint hdisj, ← card_lastCoordSet_eq (k := k) (j := m₀) hd]
    change (R₀ ∪ C₀).card = d ^ k - E₀.card
    omega
  have hrk : (G - Z).rank ≤ d ^ k - binomCount d k m₀ := by
    rw [show G - Z = ER + EC from sub_sub_cancel G _, ← hcard_RC]
    exact (_root_.Matrix.rank_add_le ER EC).trans (Nat.add_le_add hER_rk hEC_rk)
  have hZ_diag : Z.IsDiag := by
    intro x y hxy
    simp only [Z, ER, EC, _root_.Matrix.sub_apply, _root_.Matrix.add_apply, _root_.Matrix.of_apply]
    by_cases hx : x ∈ R₀
    · simp [hx]
    · by_cases hy : y ∈ C₀
      · simp [hx, hy]
      · simp only [hx, hy, and_false, ite_false, add_zero, sub_zero]
        by_contra hG
        have hcoord : ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d - 1 := fun i ↦ by
          have hi : vMatrix d (X i) (x i) (y i) ≠ 0 := fun h0 ↦
            hG (by
              change vMatrixKroneckerUniform d k X x y = 0
              rw [vMatrixKroneckerUniform_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
          simp only [vMatrix_apply] at hi
          by_cases hl : (y i).val = d - 1
          · exact Or.inr hl
          · rw [ite_eq_right hl] at hi
            by_cases he : x i = y i
            · exact Or.inl (congrArg Fin.val he).symm
            · simp [he] at hi
        have hsub := lastCoordSet_subset_of_coord hcoord
        have hxm : m₀ ≤ (lastCoordSet x).card := by simpa [R₀] using hx
        have hym : (lastCoordSet y).card ≤ m₀ := by simpa [C₀] using hy
        have hset_eq : lastCoordSet x = lastCoordSet y :=
          Finset.eq_of_subset_of_card_le hsub (hym.trans hxm)
        apply hxy
        ext i
        rcases hcoord i with h | hy_last
        · exact h.symm
        · have hy_in : i ∈ lastCoordSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_last⟩
          have hx_in : i ∈ lastCoordSet x := hset_eq ▸ hy_in
          exact (Finset.mem_filter.mp hx_in).2.trans hy_last.symm
  exact (rowColumnRigidity_le_of_rank_le hrk).trans (isDiag_isMonomialMatrix hZ_diag)

private lemma card_filter_abs_le {k : ℕ} {μ T : ℝ} (hT : 0 ≤ T) :
    (((Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - μ| ≤ T).card : ℝ) ≤ 2 * T + 2 := by
  set J := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - μ| ≤ T
  rcases J.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp; linarith
  · let a : ℕ := J.min' hne
    let b : ℕ := J.max' hne
    have hsub : J ⊆ Finset.Icc a b := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le J j hj, Finset.le_max' J j hj⟩
    have ha : |(a : ℝ) - μ| ≤ T := (Finset.mem_filter.mp (Finset.min'_mem J hne)).2
    have hb : |(b : ℝ) - μ| ≤ T := (Finset.mem_filter.mp (Finset.max'_mem J hne)).2
    have hab : a ≤ b := Finset.min'_le J b (Finset.max'_mem J hne)
    have hcard : J.card ≤ b + 1 - a := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc a b)
    have hcard_r : (J.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      exact (Nat.cast_le.mpr hcard).trans_eq (by linarith)
    rw [abs_le] at ha hb
    linarith

/-- Lower bound on the modal binomial fiber `binomCount d k ((k + 1) / d)`. -/
theorem mode_prob_lower_bound {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (1 / 8) * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) * (d : ℝ) ^ k ≤
      (binomCount d k ((k + 1) / d) : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  set T : ℝ := Real.sqrt (2 * (k : ℝ) / (d : ℝ))
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hT_sq : T ^ 2 = 2 * (k : ℝ) / (d : ℝ) := Real.sq_sqrt (by positivity)
  set J := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| ≤ T
  have hsum_ge : (1 / 2) * (d : ℝ) ^ k ≤ ∑ j ∈ J, (binomCount d k j : ℝ) := by
    have h := sum_binomCount_chebyshev_ge (k := k) hd hT_pos
    have hcoef : 1 - (k : ℝ) / ((d : ℝ) * T ^ 2) = 1 / 2 := by
      rw [hT_sq]; field_simp [hd_pos.ne', hk_pos.ne']; ring
    rwa [hcoef] at h
  have hsum_le : ∑ j ∈ J, (binomCount d k j : ℝ) ≤
      (J.card : ℝ) * (binomCount d k ((k + 1) / d) : ℝ) := by
    calc ∑ j ∈ J, (binomCount d k j : ℝ)
        ≤ ∑ _j ∈ J, (binomCount d k ((k + 1) / d) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (binomCount_le_mode hd j)
      _ = (J.card : ℝ) * (binomCount d k ((k + 1) / d) : ℝ) := by simp
  have hJ_le : (J.card : ℝ) ≤ 4 * Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ)) := by
    refine (card_filter_abs_le hT_pos.le).trans ?_
    set S : ℝ := Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ))
    have hS_sq : S ^ 2 = (k : ℝ) / (d : ℝ) + 1 := by
      dsimp only [S]; rw [Real.sq_sqrt (by positivity)]; field_simp [hd_pos.ne']
    have hsq : (2 * T + 2) ^ 2 ≤ (4 * S) ^ 2 := by
      have hkd : (k : ℝ) / (d : ℝ) = T ^ 2 / 2 := by
        rw [hT_sq]; ring
      nlinarith [hS_sq, hkd, sq_nonneg (T - 1)]
    exact le_of_sq_le_sq hsq (by dsimp only [S]; positivity)
  have hinv : Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ)) *
      Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ((k : ℝ) + (d : ℝ)) / (d : ℝ) * ((d : ℝ) / ((k : ℝ) + (d : ℝ))) = 1 := by
      field_simp [hd_pos.ne', (by positivity : (k : ℝ) + (d : ℝ) ≠ 0)]
    rw [this, Real.sqrt_one]
  have hbm_nn : 0 ≤ (binomCount d k ((k + 1) / d) : ℝ) := Nat.cast_nonneg _
  have h1 : (1 / 2) * (d : ℝ) ^ k ≤
      4 * Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ)) * (binomCount d k ((k + 1) / d) : ℝ) :=
    hsum_ge.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hJ_le hbm_nn))
  have h2 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ (1 / 4) * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))))
  linarith [show (1 / 4) * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) *
      (4 * Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ)) * (binomCount d k ((k + 1) / d) : ℝ)) =
      (Real.sqrt (((k : ℝ) + (d : ℝ)) / (d : ℝ)) * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ)))) *
        (binomCount d k ((k + 1) / d) : ℝ) by ring,
    show (1 : ℝ) * (binomCount d k ((k + 1) / d) : ℝ) =
      (binomCount d k ((k + 1) / d) : ℝ) from one_mul _,
    congrArg (· * (binomCount d k ((k + 1) / d) : ℝ)) hinv]

/-- Weighted prefix domination helper: if `A ⊆ S`, `A.card = q ≥ 1`, `(S \ A).card ≤ r`, and
`f c ≤ f a` for all `a ∈ A` and `c ∈ S \ A`, then `q * ∑ j ∈ S, f j ≤ (q + r) * ∑ a ∈ A, f a`. -/
private lemma card_mul_sum_le_of_prefix_dom {A S : Finset ℕ} {f : ℕ → ℝ} {r : ℕ}
    (hAS : A ⊆ S) (hf : ∀ j, 0 ≤ f j) (hdom : ∀ a ∈ A, ∀ c ∈ S \ A, f c ≤ f a)
    (hr : (S \ A).card ≤ r) :
    (A.card : ℝ) * ∑ j ∈ S, f j ≤ ((A.card + r : ℕ) : ℝ) * ∑ a ∈ A, f a := by
  have hcross : (A.card : ℝ) * ∑ c ∈ S \ A, f c ≤ ((S \ A).card : ℝ) * ∑ a ∈ A, f a := by
    have h1 : (A.card : ℝ) * ∑ c ∈ S \ A, f c = ∑ a ∈ A, ∑ c ∈ S \ A, f c := by simp
    have h2 : ((S \ A).card : ℝ) * ∑ a ∈ A, f a = ∑ a ∈ A, ∑ _c ∈ S \ A, f a := by
      rw [Finset.sum_comm]; simp
    rw [h1, h2]
    exact Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun c hc ↦ hdom a ha c hc
  have hsplit : ∑ j ∈ S, f j = ∑ a ∈ A, f a + ∑ c ∈ S \ A, f c := by
    rw [add_comm, Finset.sum_sdiff hAS]
  have hsumA_nn : 0 ≤ ∑ a ∈ A, f a := Finset.sum_nonneg fun a _ ↦ hf a
  have hr_r : ((S \ A).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [hsplit, Nat.cast_add]
  nlinarith

/-- Central binomial mass lower bound in the intermediate regime `5 ≤ δ k` and `δ² d k < 2`:
combining Chebyshev's inequality at `T = √(2 k / d)` with unimodality of `binomCount d k` away from
`m₀ = (k + 1) / d` yields `∑_{|j - k/d| < δ k} binomCount d k j ≥ (δ² d k / 256) d ^ k`. -/
theorem mid_prob_lower_bound_of_intermediate {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδk_ge5 : 5 ≤ δ * (k : ℝ))
    (hvar_lt2 : δ ^ 2 * (d : ℝ) * (k : ℝ) < 2) :
    (δ ^ 2 * (d : ℝ) * (k : ℝ) / 256) * (d : ℝ) ^ k ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k),
        (binomCount d k j : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  set m₀ : ℕ := (k + 1) / d
  have hm₀_abs : |(m₀ : ℝ) - (k : ℝ) / (d : ℝ)| < 1 := by
    have hlo : (k : ℝ) + 1 - (d : ℝ) < (m₀ : ℝ) * (d : ℝ) := by
      have : k + 1 < d * (m₀ + 1) := Nat.lt_mul_div_succ (k + 1) (by omega)
      have hr : (k : ℝ) + 1 < (d : ℝ) * ((m₀ : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hhi : (m₀ : ℝ) * (d : ℝ) ≤ (k : ℝ) + 1 := by
      have : m₀ * d ≤ k + 1 := Nat.div_mul_le_self (k + 1) d
      exact_mod_cast this
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ hd_pos]
      have h1 : (-1 + (k : ℝ) / (d : ℝ)) * (d : ℝ) = (k : ℝ) - (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      linarith
    · have h1 : (m₀ : ℝ) * (d : ℝ) < ((k : ℝ) / (d : ℝ) + 1) * (d : ℝ) := by
        have : ((k : ℝ) / (d : ℝ) + 1) * (d : ℝ) = (k : ℝ) + (d : ℝ) := by
          field_simp [hd_pos.ne']
        linarith
      nlinarith
  set T : ℝ := Real.sqrt (2 * (k : ℝ) / (d : ℝ))
  have hkd_gt : 25 / 2 < (k : ℝ) / (d : ℝ) := by
    have h1 : 25 ≤ (δ * (k : ℝ)) ^ 2 := by nlinarith
    have h2 : (δ * (k : ℝ)) ^ 2 = (δ ^ 2 * (d : ℝ) * (k : ℝ)) * ((k : ℝ) / (d : ℝ)) := by
      field_simp [hd_pos.ne']
    have := mul_lt_mul_of_pos_right hvar_lt2 (div_pos hk_pos hd_pos)
    rw [← h2] at this
    linarith
  have hT_gt5 : 5 < T := by
    dsimp only [T]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [mul_div_assoc]; linarith
  have hT_pos : 0 < T := by linarith
  have hT_sq : T ^ 2 = 2 * (k : ℝ) / (d : ℝ) := Real.sq_sqrt (by positivity)
  set Mid := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k
  set J := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| ≤ T
  have hJ_sum : (1 / 2) * (d : ℝ) ^ k ≤ ∑ j ∈ J, (binomCount d k j : ℝ) := by
    have h := sum_binomCount_chebyshev_ge (k := k) hd hT_pos
    have hcoef : 1 - (k : ℝ) / ((d : ℝ) * T ^ 2) = 1 / 2 := by
      rw [hT_sq]; field_simp [hd_pos.ne', hk_pos.ne']; ring
    rwa [hcoef] at h
  set Jhi := J.filter fun j : ℕ ↦ m₀ ≤ j
  set Jlo := J.filter fun j : ℕ ↦ j < m₀
  have hJ_split : ∑ j ∈ J, (binomCount d k j : ℝ) =
      ∑ j ∈ Jhi, (binomCount d k j : ℝ) + ∑ j ∈ Jlo, (binomCount d k j : ℝ) := by
    have hlo_eq : Jlo = J.filter fun j : ℕ ↦ ¬ m₀ ≤ j := by
      ext j; simp [Jlo]
    rw [hlo_eq, ← Finset.sum_filter_add_sum_filter_not J (fun j : ℕ ↦ m₀ ≤ j)]
  set q : ℕ := ⌊δ * (k : ℝ) / 2⌋₊
  have hq_ge2 : 2 ≤ q := Nat.le_floor (by push_cast; linarith)
  have hq_le : (q : ℝ) ≤ δ * (k : ℝ) / 2 := Nat.floor_le (by positivity)
  have hq_gt : δ * (k : ℝ) / 3 ≤ (q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ * (k : ℝ) / 2)
    change δ * (k : ℝ) / 2 < (q : ℝ) + 1 at hlt
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    linarith
  have hgoal_of_quarter : (1 / 4) * (d : ℝ) ^ k ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) →
      (δ ^ 2 * (d : ℝ) * (k : ℝ) / 256) * (d : ℝ) ^ k ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) :=
    fun h ↦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h
  have hgoal_of_ratio : ((q : ℝ) / (8 * T)) * (d : ℝ) ^ k ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) →
      (δ ^ 2 * (d : ℝ) * (k : ℝ) / 256) * (d : ℝ) ^ k ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) := by
    intro h
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans h
    rw [le_div_iff₀ (by positivity)]
    have h1 : (δ ^ 2 * (d : ℝ) * (k : ℝ) / 256) * (8 * T) =
        (δ ^ 2 * (d : ℝ) * (k : ℝ) * T) / 32 := by ring
    rw [h1]
    suffices h2 : δ ^ 2 * (d : ℝ) * (k : ℝ) * T ≤ 32 * (δ * (k : ℝ) / 3) by linarith
    have hsq : (δ * (d : ℝ) * T) ^ 2 < 4 := by
      calc (δ * (d : ℝ) * T) ^ 2 = δ ^ 2 * (d : ℝ) ^ 2 * T ^ 2 := by ring
        _ = 2 * (δ ^ 2 * (d : ℝ) * (k : ℝ)) := by rw [hT_sq]; field_simp [hd_pos.ne']
        _ < 4 := by linarith
    have hlin : δ * (d : ℝ) * T ≤ 2 := by nlinarith [show 0 ≤ δ * (d : ℝ) * T by positivity]
    nlinarith [mul_le_mul_of_nonneg_right hlin (mul_pos hδ_pos hk_pos).le]
  have hhalf : (1 / 4) * (d : ℝ) ^ k ≤ ∑ j ∈ Jhi, (binomCount d k j : ℝ) ∨
      (1 / 4) * (d : ℝ) ^ k ≤ ∑ j ∈ Jlo, (binomCount d k j : ℝ) := by
    by_contra h; push Not at h; linarith
  rcases hhalf with hhi_ge | hlo_ge
  · set M : ℕ := min (k - m₀) ⌊T + 1⌋₊
    have hJhi_sub : Jhi ⊆ Finset.Icc m₀ (m₀ + M) := fun j hj ↦ by
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
      have hjm : m₀ ≤ j := (Finset.mem_filter.mp hj).2
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1)
      have hjT : (j : ℝ) - (k : ℝ) / (d : ℝ) ≤ T := (abs_le.mp (Finset.mem_filter.mp hjJ).2).2
      have hm_lo : -1 < (m₀ : ℝ) - (k : ℝ) / (d : ℝ) := (abs_lt.mp hm₀_abs).1
      have hdiff : j - m₀ ≤ ⌊T + 1⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_sub hjm]; linarith)
      exact Finset.mem_Icc.mpr ⟨hjm, by have : j - m₀ ≤ M := le_min (by omega) hdiff; omega⟩
    have hA_in_Mid : ∀ j : ℕ, m₀ ≤ j → j < m₀ + q → j ≤ k → j ∈ Mid := fun j hjm hjq hjk ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), abs_lt.mpr ?_⟩
      have hj_r : (m₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjm
      have hjq_r : (j : ℝ) ≤ (m₀ : ℝ) + (q : ℝ) - 1 := by
        have : j + 1 ≤ m₀ + q := hjq
        have hr : (j : ℝ) + 1 ≤ (m₀ : ℝ) + (q : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_lt] at hm₀_abs
      constructor <;> linarith
    rcases lt_or_ge M q with hMq | hqM
    · refine hgoal_of_quarter (hhi_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ ?_) fun _ _ _ ↦ Nat.cast_nonneg _))
      have hI := Finset.mem_Icc.mp (hJhi_sub hj)
      have hjk : j ≤ k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        hj).1).1)
      exact hA_in_Mid j hI.1 (by omega) hjk
    · set A := Finset.Ico m₀ (m₀ + q)
      have hA_card : A.card = q := by simp [A]
      have hA_Icc : A ⊆ Finset.Icc m₀ (m₀ + M) := fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      have hA_Mid : A ⊆ Mid := fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj
        have hMk : M ≤ k - m₀ := min_le_left _ _
        exact hA_in_Mid j h.1 h.2 (by omega)
      set S := A ∪ Jhi
      have hS_Icc : S ⊆ Finset.Icc m₀ (m₀ + M) := Finset.union_subset hA_Icc hJhi_sub
      have hSA_card : (S \ A).card ≤ M + 1 - q := by
        have h1 : (S \ A).card + A.card = S.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := A) (s₂ := Jhi))
        have h2 : S.card ≤ M + 1 :=
          (Finset.card_le_card hS_Icc).trans_eq (by rw [Nat.card_Icc]; omega)
        rw [hA_card] at h1; omega
      have hdom : ∀ a ∈ A, ∀ c ∈ S \ A, (binomCount d k c : ℝ) ≤ (binomCount d k a : ℝ) := by
        intro a ha c hc
        have haI := Finset.mem_Ico.mp ha
        have hcI := Finset.mem_Icc.mp (hS_Icc (Finset.mem_sdiff.mp hc).1)
        have hcn : c ∉ A := (Finset.mem_sdiff.mp hc).2
        have hge : m₀ + q ≤ c := by
          by_contra hlt; exact hcn (Finset.mem_Ico.mpr ⟨hcI.1, by omega⟩)
        exact Nat.cast_le.mpr (binomCount_anti_ge_mode hd haI.1 (by omega))
      have hpref := card_mul_sum_le_of_prefix_dom (Finset.subset_union_left (s₁ := A) (s₂ := Jhi))
        (fun _ ↦ Nat.cast_nonneg _) hdom hSA_card
      rw [hA_card, Nat.add_sub_of_le (by omega)] at hpref
      have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * T := by
        have hM_le : (M : ℝ) ≤ T + 1 :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hJhi_le_S : ∑ j ∈ Jhi, (binomCount d k j : ℝ) ≤ ∑ j ∈ S, (binomCount d k j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hA_le_Mid : ∑ a ∈ A, (binomCount d k a : ℝ) ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_Mid fun _ _ _ ↦ Nat.cast_nonneg _
      refine hgoal_of_ratio ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hsumA_nn : 0 ≤ ∑ a ∈ A, (binomCount d k a : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hstep : (q : ℝ) * ((1 / 4) * (d : ℝ) ^ k) ≤
        (2 * T) * ∑ j ∈ Mid, (binomCount d k j : ℝ) :=
        (mul_le_mul_of_nonneg_left (hhi_ge.trans hJhi_le_S) (Nat.cast_nonneg q)).trans
          (hpref.trans ((mul_le_mul_of_nonneg_right hM1_le hsumA_nn).trans
            (mul_le_mul_of_nonneg_left hA_le_Mid (by positivity))))
      linarith
  · set M : ℕ := min m₀ (⌊T + 1⌋₊ + 1)
    have hJlo_sub : Jlo ⊆ Finset.Ico (m₀ - M) m₀ := fun j hj ↦ by
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
      have hjm : j < m₀ := (Finset.mem_filter.mp hj).2
      have hjT : -T ≤ (j : ℝ) - (k : ℝ) / (d : ℝ) := (abs_le.mp (Finset.mem_filter.mp hjJ).2).1
      have hm_hi : (m₀ : ℝ) - (k : ℝ) / (d : ℝ) < 1 := (abs_lt.mp hm₀_abs).2
      have hdiff : m₀ - j ≤ ⌊T + 1⌋₊ + 1 := by
        have hlt_r : ((m₀ - j : ℕ) : ℝ) < T + 1 := by rw [Nat.cast_sub hjm.le]; linarith
        by_contra hgt; push Not at hgt
        have hge : (⌊T + 1⌋₊ : ℝ) + 1 ≤ ((m₀ - j : ℕ) : ℝ) := by
          have : ⌊T + 1⌋₊ + 1 ≤ m₀ - j := by omega
          exact_mod_cast this
        linarith [Nat.lt_floor_add_one (T + 1)]
      exact Finset.mem_Ico.mpr ⟨by have : m₀ - j ≤ M := le_min (by omega) hdiff; omega, hjm⟩
    have hm₀_le_k : m₀ ≤ k := by dsimp only [m₀]; exact (Nat.div_le_of_le_mul (by nlinarith))
    have hA_in_Mid : ∀ j : ℕ, m₀ - q ≤ j → j < m₀ → j ∈ Mid := fun j hjq hjm ↦ by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hjm.le.trans hm₀_le_k)), abs_lt.mpr ?_⟩
      have hjm_r : (j : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hjm.le
      have hjq_r : (m₀ : ℝ) - (q : ℝ) ≤ (j : ℝ) := by
        have : m₀ ≤ j + q := by omega
        have hr : (m₀ : ℝ) ≤ (j : ℝ) + (q : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_lt] at hm₀_abs
      constructor <;> linarith
    rcases le_or_gt M q with hMq | hqM
    · refine hgoal_of_quarter (hlo_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ ?_) fun _ _ _ ↦ Nat.cast_nonneg _))
      have hI := Finset.mem_Ico.mp (hJlo_sub hj)
      exact hA_in_Mid j (by omega) hI.2
    · have hqm₀ : q ≤ m₀ := hqM.le.trans (min_le_left _ _)
      have hMm₀ : M ≤ m₀ := min_le_left _ _
      set A := Finset.Ico (m₀ - q) m₀
      have hA_card : A.card = q := by rw [Nat.card_Ico]; omega
      have hA_Ico : A ⊆ Finset.Ico (m₀ - M) m₀ := fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
      have hA_Mid : A ⊆ Mid := fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj; exact hA_in_Mid j h.1 h.2
      set S := A ∪ Jlo
      have hS_Ico : S ⊆ Finset.Ico (m₀ - M) m₀ := Finset.union_subset hA_Ico hJlo_sub
      have hSA_card : (S \ A).card ≤ M - q := by
        have h1 : (S \ A).card + A.card = S.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := A) (s₂ := Jlo))
        have h2 : S.card ≤ M := (Finset.card_le_card hS_Ico).trans_eq (by rw [Nat.card_Ico]; omega)
        rw [hA_card] at h1; omega
      have hdom : ∀ a ∈ A, ∀ c ∈ S \ A, (binomCount d k c : ℝ) ≤ (binomCount d k a : ℝ) := by
        intro a ha c hc
        have haI := Finset.mem_Ico.mp ha
        have hcI := Finset.mem_Ico.mp (hS_Ico (Finset.mem_sdiff.mp hc).1)
        have hcn : c ∉ A := (Finset.mem_sdiff.mp hc).2
        have hlt : c < m₀ - q := by
          by_contra hge; exact hcn (Finset.mem_Ico.mpr ⟨by omega, hcI.2⟩)
        exact Nat.cast_le.mpr (binomCount_mono_le_mode hd (by omega) haI.2.le)
      have hpref := card_mul_sum_le_of_prefix_dom (Finset.subset_union_left (s₁ := A) (s₂ := Jlo))
        (fun _ ↦ Nat.cast_nonneg _) hdom hSA_card
      rw [hA_card, Nat.add_sub_of_le hqM.le] at hpref
      have hM_le : (M : ℝ) ≤ 2 * T := by
        have h1 : (M : ℝ) ≤ (⌊T + 1⌋₊ : ℝ) + 1 := by
          exact_mod_cast min_le_right m₀ (⌊T + 1⌋₊ + 1)
        linarith [Nat.floor_le (by positivity : 0 ≤ T + 1)]
      have hJlo_le_S : ∑ j ∈ Jlo, (binomCount d k j : ℝ) ≤ ∑ j ∈ S, (binomCount d k j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hA_le_Mid : ∑ a ∈ A, (binomCount d k a : ℝ) ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_Mid fun _ _ _ ↦ Nat.cast_nonneg _
      refine hgoal_of_ratio ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hsumA_nn : 0 ≤ ∑ a ∈ A, (binomCount d k a : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hstep : (q : ℝ) * ((1 / 4) * (d : ℝ) ^ k) ≤
        (2 * T) * ∑ j ∈ Mid, (binomCount d k j : ℝ) :=
        (mul_le_mul_of_nonneg_left (hlo_ge.trans hJlo_le_S) (Nat.cast_nonneg q)).trans
          (hpref.trans ((mul_le_mul_of_nonneg_right hM_le hsumA_nn).trans
            (mul_le_mul_of_nonneg_left hA_le_Mid (by positivity))))
      linarith

end BinomialConcentration

end Papers.arxiv_2103_05631
