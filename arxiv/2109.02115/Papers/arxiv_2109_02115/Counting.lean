module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-adaptive OR-query weight estimation (Definition 5 & Theorem 6 of Auza–Lee)

Unconditional proof (under standard Lean axioms) of Definition 5 (`def:good`) and Theorem 6
(`lem:counting`, citing [Bshouty19, Theorem 4]) from Section 4 of Arinta Auza and Troy Lee,
*On the query complexity of connectivity with global queries* (`arXiv:2109.02115`).

## Main definitions

* `Papers.arxiv_2109_02115.IsGoodEstimate`, `IsGoodScalarEstimate`: Definition 5 (`def:good`),
  $b(i) \le c(i) \le 2 b(i)$.
* `Papers.arxiv_2109_02115.countLevels`, `countSamples`, `countingAlg`: explicit non-adaptive
  randomized OR-query estimator using $O(\log(1/\delta)\log n)$ OR queries.

## Main results

* `Papers.arxiv_2109_02115.lem_counting`: Theorem 6 (`lem:counting`), proving that
  `countingAlg n δ` outputs a good estimate of $|x|$ with probability at least $1 - \delta$ after
  $O(\log(1/\delta)\log n)$ non-adaptive OR queries.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Section 4.
* N. H. Bshouty, *Lower bound for non-adaptive estimation of the number of defective items*,
  ISAAC 2019, Theorem 4.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Probability
open scoped ENNReal

/-! ### Definition 5 (`def:good`) -/

/-- **Definition 5 (`def:good`, `main.tex:472-475`)**: $b \in \mathbb{R}^k$ is a *good estimate*
of $c \in \mathbb{R}^k$ iff $b(i) \le c(i) \le 2 b(i)$ for all $i$. -/
def IsGoodEstimate {ι : Type*} (b c : ι → ℝ) : Prop :=
  ∀ i : ι, b i ≤ c i ∧ c i ≤ 2 * b i

/-- Scalar specialization of Definition 5: $b \le c \le 2 b$. -/
def IsGoodScalarEstimate (b c : ℝ) : Prop :=
  b ≤ c ∧ c ≤ 2 * b

theorem isGoodEstimate_iff_forall_scalar {ι : Type*} (b c : ι → ℝ) :
    IsGoodEstimate b c ↔ ∀ i : ι, IsGoodScalarEstimate (b i) (c i) :=
  Iff.rfl

theorem isGoodScalarEstimate_iff (b c : ℝ) :
    IsGoodScalarEstimate b c ↔ b ≤ c ∧ c ≤ 2 * b :=
  Iff.rfl

/-! ### Elementary exponential inequalities for the Chernoff threshold -/

private theorem exp_neg_13_10_lt : Real.exp (-(13 / 10 : ℝ)) < 29 / 100 := by
  have h1 : (1 + (13 / 200 : ℝ)) ^ 20 ≤ Real.exp (13 / 10 : ℝ) := by
    calc (1 + (13 / 200 : ℝ)) ^ 20 ≤ (Real.exp (13 / 200 : ℝ)) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (13 / 200 : ℝ)]) 20
      _ = Real.exp (13 / 10 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
  have hnum : (29 / 100 : ℝ)⁻¹ < (1 + (13 / 200 : ℝ)) ^ 20 := by norm_num
  have hpos : (0 : ℝ) < Real.exp (13 / 10 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
  linarith

private theorem exp_neg_78_100_gt : (45 / 100 : ℝ) < Real.exp (-(78 / 100 : ℝ)) := by
  have h2 : (1 - (78 / 2000 : ℝ)) ^ 20 ≤ Real.exp (-(78 / 100 : ℝ)) := by
    calc (1 - (78 / 2000 : ℝ)) ^ 20 ≤ (Real.exp (-(78 / 2000 : ℝ))) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(78 / 2000 : ℝ))]) 20
      _ = Real.exp (-(78 / 100 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hnum2 : (45 / 100 : ℝ) < (1 - (78 / 2000 : ℝ)) ^ 20 := by norm_num
  linarith

private theorem exp_half_lt : Real.exp (1 / 2 : ℝ) < 166 / 100 := by
  have h2 : (1 - (1 / 40 : ℝ)) ^ 20 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    calc (1 - (1 / 40 : ℝ)) ^ 20 ≤ (Real.exp (-(1 / 40 : ℝ))) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 40 : ℝ))]) 20
      _ = Real.exp (-(1 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hnum : (166 / 100 : ℝ)⁻¹ < (1 - (1 / 40 : ℝ)) ^ 20 := by norm_num
  have hpos : (0 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hinv, inv_lt_comm₀ hpos (by norm_num)]
  linarith

private theorem exp_third_lt : Real.exp (1 / 3 : ℝ) < 140 / 100 := by
  have h2 : (1 - (1 / 120 : ℝ)) ^ 40 ≤ Real.exp (-(1 / 3 : ℝ)) := by
    calc (1 - (1 / 120 : ℝ)) ^ 40 ≤ (Real.exp (-(1 / 120 : ℝ))) ^ 40 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 120 : ℝ))]) 40
      _ = Real.exp (-(1 / 3 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hnum : (140 / 100 : ℝ)⁻¹ < (1 - (1 / 120 : ℝ)) ^ 40 := by norm_num
  have hpos : (0 : ℝ) < Real.exp (-(1 / 3 : ℝ)) := Real.exp_pos _
  have hinv : Real.exp (1 / 3 : ℝ) = (Real.exp (-(1 / 3 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hinv, inv_lt_comm₀ hpos (by norm_num)]
  linarith

private theorem counting_base_lo_le :
    Real.exp (-(37 / 200 : ℝ)) * (1 - (29 / 100 : ℝ) + (29 / 100 : ℝ) * Real.exp (1 / 2 : ℝ)) ≤
      Real.exp (-(1 / 200 : ℝ)) := by
  have he1 : Real.exp (-(37 / 200 : ℝ)) < 835 / 1000 := by
    have h1 : (1 + (37 / 2000 : ℝ)) ^ 10 ≤ Real.exp (37 / 200 : ℝ) := by
      calc (1 + (37 / 2000 : ℝ)) ^ 10 ≤ (Real.exp (37 / 2000 : ℝ)) ^ 10 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (37 / 2000 : ℝ)]) 10
        _ = Real.exp (37 / 200 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (835 / 1000 : ℝ)⁻¹ < (1 + (37 / 2000 : ℝ)) ^ 10 := by norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have he2 : Real.exp (1 / 2 : ℝ) < 166 / 100 := exp_half_lt
  have hprod : Real.exp (-(37 / 200 : ℝ)) *
      (1 - (29 / 100 : ℝ) + (29 / 100 : ℝ) * Real.exp (1 / 2 : ℝ)) < 995 / 1000 := by
    have hpos1 : 0 < Real.exp (-(37 / 200 : ℝ)) := Real.exp_pos _
    have hpos2 : 0 < 1 - (29 / 100 : ℝ) + (29 / 100 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      have := Real.exp_pos (1 / 2 : ℝ); linarith
    nlinarith
  have h995 : (995 / 1000 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 200 : ℝ)); linarith
  linarith

private theorem counting_base_hi_le :
    Real.exp (-(63 / 300 : ℝ)) * (1 - (55 / 100 : ℝ) + (55 / 100 : ℝ) * Real.exp (1 / 3 : ℝ)) ≤
      Real.exp (-(1 / 200 : ℝ)) := by
  have he1 : Real.exp (-(63 / 300 : ℝ)) < 812 / 1000 := by
    have h1 : (1 + (63 / 6000 : ℝ)) ^ 20 ≤ Real.exp (63 / 300 : ℝ) := by
      calc (1 + (63 / 6000 : ℝ)) ^ 20 ≤ (Real.exp (63 / 6000 : ℝ)) ^ 20 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (63 / 6000 : ℝ)]) 20
        _ = Real.exp (63 / 300 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (812 / 1000 : ℝ)⁻¹ < (1 + (63 / 6000 : ℝ)) ^ 20 := by norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have he2 : Real.exp (1 / 3 : ℝ) < 140 / 100 := exp_third_lt
  have hprod : Real.exp (-(63 / 300 : ℝ)) *
      (1 - (55 / 100 : ℝ) + (55 / 100 : ℝ) * Real.exp (1 / 3 : ℝ)) < 995 / 1000 := by
    have hpos1 : 0 < Real.exp (-(63 / 300 : ℝ)) := Real.exp_pos _
    have hpos2 : 0 < 1 - (55 / 100 : ℝ) + (55 / 100 : ℝ) * Real.exp (1 / 3 : ℝ) := by
      have := Real.exp_pos (1 / 3 : ℝ); linarith
    nlinarith
  have h995 : (995 / 1000 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 200 : ℝ)); linarith
  linarith

/-! ### Algorithm and per-scale analysis for Theorem 6 (`lem:counting`) -/

/-- Scale levels $a_j = \frac{1}{2} (6 / 5)^j$. -/
private noncomputable def countScale (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (6 / 5 : ℝ) ^ j

private theorem countScale_pos (j : ℕ) : 0 < countScale j := by
  unfold countScale; positivity

/-- Inclusion probability $p_j = 1 - \exp(-1 / a_j)$ at scale $j$. -/
private noncomputable def countProb (j : ℕ) : ℝ :=
  1 - Real.exp (-(countScale j)⁻¹)

private theorem countProb_nonneg (j : ℕ) : 0 ≤ countProb j := by
  unfold countProb
  have h : Real.exp (-(countScale j)⁻¹) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr (le_of_lt (countScale_pos j)))
  linarith

private theorem countProb_le_one (j : ℕ) : countProb j ≤ 1 := by
  unfold countProb
  have := Real.exp_pos (-(countScale j)⁻¹)
  linarith

/-- Number of scale levels $L(n) = 4 \lceil \log_2(\max(n, 2)) \rceil + 8$ so $a_L \ge 2 n$. -/
noncomputable def countLevels (n : ℕ) : ℕ :=
  4 * Nat.ceil (Real.logb 2 (max n 2 : ℕ)) + 8

/-- Number of samples per scale $m(\delta) = \lceil 200 (\ln(1 / \delta) + 5) \rceil$. -/
noncomputable def countSamples (δ : ℝ) : ℕ :=
  Nat.ceil (200 * (Real.log (1 / δ) + 5))

private theorem two_mul_le_countScale_levels (n : ℕ) :
    2 * (n : ℝ) ≤ countScale (countLevels n) := by
  unfold countScale countLevels
  have h65 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
  have hceil : Real.logb 2 (max n 2 : ℕ) ≤ (Nat.ceil (Real.logb 2 (max n 2 : ℕ)) : ℝ) :=
    Nat.le_ceil _
  have h2pow : (max n 2 : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 (max n 2 : ℕ)) := by
    rw [← Real.rpow_natCast]
    have hpos : (0 : ℝ) < (max n 2 : ℕ) := by positivity
    calc (max n 2 : ℝ) = (2 : ℝ) ^ Real.logb 2 (max n 2 : ℕ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]; norm_cast
      _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (max n 2 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have h65pow : (2 : ℝ) ^ Nat.ceil (Real.logb 2 (max n 2 : ℕ)) ≤
      (6 / 5 : ℝ) ^ (4 * Nat.ceil (Real.logb 2 (max n 2 : ℕ))) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h65 _
  have h8 : (4 : ℝ) ≤ (6 / 5 : ℝ) ^ 8 := by norm_num
  have hn_le : (n : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_left n 2
  rw [pow_add]
  nlinarith

/-- Non-adaptive counting query distribution for Theorem 6 (`lem:counting`). -/
private noncomputable def countingQueryDist (n L m : ℕ) :
    PMF (Fin (L + 1) → Fin m → Fin n → Bool) :=
  PMF.piFin fun j : Fin (L + 1) =>
    PMF.iid (PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1) (countProb_le_one j.1)) n) m

/-- Decode the non-adaptive OR-query answers into a scalar estimate $b \in \mathbb{R}$. -/
private noncomputable def countingDecode (L m : ℕ) (allAns : Bool)
    (ans : Fin (L + 1) → Fin m → Bool) : ℝ :=
  if allAns = false then 0
  else
    let goodJs := Finset.univ.filter fun j : Fin (L + 1) =>
      ((Finset.univ.filter fun r : Fin m => ans j r = false).card : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ)
    if h : goodJs.Nonempty then
      (78 / 100 : ℝ) * countScale (goodJs.max' h).1
    else
      (78 / 100 : ℝ) * countScale 0

private theorem countingQueryDist_scale_zeros {n L m : ℕ} (x : Fin n → Bool) (j : Fin (L + 1)) :
    let q : ℝ := Real.exp (-((hammingWeight x : ℝ) / countScale j.1))
    have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
    have hq1 : q ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (le_of_lt (countScale_pos j.1)))
    (countingQueryDist n L m).map (fun M r => !(orQuery x (M j r))) =
      PMF.iid (bernPMF q hq0 hq1) m := by
  intro q hq0 hq1
  have hproj : (countingQueryDist n L m).map (fun M => M j) =
      PMF.iid (PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1) (countProb_le_one j.1)) n)
        m := PMF.piFin_map_eval _ j
  have hcomp : (countingQueryDist n L m).map (fun M r => !(orQuery x (M j r))) =
      ((countingQueryDist n L m).map (fun M => M j)).map (fun A r => !(orQuery x (A r))) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, hproj, ← PMF.iid_map _ (fun S => !(orQuery x S)) m]
  congr 1
  have hfalse := iid_bern_orQuery_false x (countProb_nonneg j.1) (countProb_le_one j.1)
  have h1mp : 1 - countProb j.1 = Real.exp (-(countScale j.1)⁻¹) := by simp [countProb]
  have hpow : (1 - countProb j.1) ^ hammingWeight x = q := by
    rw [h1mp, ← Real.exp_nat_mul]
    congr 1; simp only [div_eq_mul_inv]; ring
  rw [hpow] at hfalse
  have htrue : ((PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1)
      (countProb_le_one j.1)) n).map (fun S => !(orQuery x S))) true = ENNReal.ofReal q := by
    have hcomp2 : (PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1)
        (countProb_le_one j.1)) n).map (fun S => !(orQuery x S)) =
        ((PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1)
          (countProb_le_one j.1)) n).map (orQuery x)).map (!·) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp2, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simpa using hfalse
  ext b
  cases b
  · rw [bernPMF_false]
    have htot := PMF.tsum_coe ((PMF.iid (bernPMF (countProb j.1) (countProb_nonneg j.1)
      (countProb_le_one j.1)) n).map (fun S => !(orQuery x S)))
    rw [tsum_fintype, Fintype.sum_bool, htrue] at htot
    have hsub : ENNReal.ofReal (1 - q) = 1 - ENNReal.ofReal q := by
      rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]
    rw [hsub]
    exact Eq.symm (ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top
      (by rw [add_comm]; exact htot.symm))
  · rw [bernPMF_true]; exact htrue

/-- Failure probability bound at a single low scale ($u = |x| / a_j \ge 13 / 10$). -/
private theorem counting_bad_lo_prob {n L m : ℕ} (x : Fin n → Bool) (j : Fin (L + 1))
    (hu : (13 / 10 : ℝ) ≤ (hammingWeight x : ℝ) / countScale j.1) :
    ((countingQueryDist n L m).toOuterMeasure
      {M | (37 / 100 : ℝ) * (m : ℝ) <
        ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)}).toReal ≤
      Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) ∧
    ((4 : ℝ) ≤ (hammingWeight x : ℝ) / countScale j.1 →
      ((countingQueryDist n L m).toOuterMeasure
        {M | (37 / 100 : ℝ) * (m : ℝ) <
          ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)}).toReal ≤
        Real.exp (-(1 / 10 : ℝ) * ((hammingWeight x : ℝ) / countScale j.1) * (m : ℝ))) := by
  let u : ℝ := (hammingWeight x : ℝ) / countScale j.1
  let q : ℝ := Real.exp (-u)
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hsub : {M : Fin (L + 1) → Fin m → Fin n → Bool | (37 / 100 : ℝ) * (m : ℝ) <
        ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)} ⊆
      (fun M r => !(orQuery x (M j r))) ⁻¹'
        {v : Fin m → Bool | (37 / 100 : ℝ) * (m : ℝ) ≤ (hammingWeight v : ℝ)} := by
    intro M hM
    have heq : hammingWeight (fun r => !(orQuery x (M j r))) =
        (Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card := by
      rw [hammingWeight_eq_card]
      exact congrArg Finset.card (by ext r; cases orQuery x (M j r) <;> simp)
    change (37 / 100 : ℝ) * (m : ℝ) ≤ (hammingWeight (fun r => !(orQuery x (M j r))) : ℝ)
    rw [heq]; exact le_of_lt hM
  have hmono : ∀ t : ℝ, 1 ≤ t →
      ((countingQueryDist n L m).toOuterMeasure
        {M | (37 / 100 : ℝ) * (m : ℝ) <
          ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)}).toReal ≤
        (t ^ (-(37 / 100 : ℝ)) * (1 - q + q * t)) ^ m := by
    intro t ht
    have h1 : ((countingQueryDist n L m).toOuterMeasure
        {M | (37 / 100 : ℝ) * (m : ℝ) <
          ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)}).toReal ≤
        ((PMF.iid (bernPMF q hq0 hq1) m).toOuterMeasure
          {v : Fin m → Bool | (37 / 100 : ℝ) * (m : ℝ) ≤ (hammingWeight v : ℝ)}).toReal := by
      rw [← countingQueryDist_scale_zeros x j, PMF.toOuterMeasure_map_apply]
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((countingQueryDist n L m).toOuterMeasure.mono hsub)
    have h2 := iid_bern_tail_le (m := m) hq0 hq1 ht ((37 / 100 : ℝ) * (m : ℝ))
    have hpow : t ^ (-((37 / 100 : ℝ) * (m : ℝ))) = (t ^ (-(37 / 100 : ℝ))) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
    rw [hpow, ← mul_pow] at h2
    exact le_trans h1 h2
  constructor
  · have hle := hmono (Real.exp (1 / 2 : ℝ)) (Real.one_le_exp (by norm_num))
    have hq_le : q ≤ 29 / 100 := by
      calc q = Real.exp (-u) := rfl
        _ ≤ Real.exp (-(13 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 29 / 100 := le_of_lt exp_neg_13_10_lt
    have hbase : (Real.exp (1 / 2 : ℝ)) ^ (-(37 / 100 : ℝ)) *
        (1 - q + q * Real.exp (1 / 2 : ℝ)) ≤ Real.exp (-(1 / 200 : ℝ)) := by
      have hr : (Real.exp (1 / 2 : ℝ)) ^ (-(37 / 100 : ℝ)) = Real.exp (-(37 / 200 : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [hr]
      have hlin : 1 - q + q * Real.exp (1 / 2 : ℝ) ≤
          1 - (29 / 100 : ℝ) + (29 / 100 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        have hgt1 : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos _)))
        counting_base_lo_le
    calc _ ≤ ((Real.exp (1 / 2 : ℝ)) ^ (-(37 / 100 : ℝ)) *
            (1 - q + q * Real.exp (1 / 2 : ℝ))) ^ m := hle
      _ ≤ (Real.exp (-(1 / 200 : ℝ))) ^ m :=
            pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) _)
              (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2); nlinarith)) hbase m
      _ = Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  · intro hu4
    have hle := hmono (Real.exp u) (Real.one_le_exp (by linarith))
    have hqt : q * Real.exp u = 1 := by
      simp only [q, Real.exp_neg]; exact inv_mul_cancel₀ (ne_of_gt (Real.exp_pos u))
    have h2lt : (2 : ℝ) ≤ Real.exp ((27 / 100 : ℝ) * u) := by
      have h27 : (108 / 100 : ℝ) ≤ (27 / 100 : ℝ) * u := by linarith
      have h1 : (2 : ℝ) ≤ Real.exp (108 / 100 : ℝ) := by
        have := Real.add_one_le_exp (108 / 100 : ℝ); linarith
      exact le_trans h1 (Real.exp_le_exp.mpr h27)
    have hbase : (Real.exp u) ^ (-(37 / 100 : ℝ)) * (1 - q + q * Real.exp u) ≤
        Real.exp (-(1 / 10 : ℝ) * u) := by
      rw [hqt, ← Real.exp_mul]
      have h1mq : 1 - q + 1 ≤ 2 := by linarith
      calc Real.exp (u * -(37 / 100 : ℝ)) * (1 - q + 1)
          ≤ Real.exp (u * -(37 / 100 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left h1mq (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (u * -(37 / 100 : ℝ)) * Real.exp ((27 / 100 : ℝ) * u) :=
            mul_le_mul_of_nonneg_left h2lt (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(1 / 10 : ℝ) * u) := by rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ ((Real.exp u) ^ (-(37 / 100 : ℝ)) * (1 - q + q * Real.exp u)) ^ m := hle
      _ ≤ (Real.exp (-(1 / 10 : ℝ) * u)) ^ m :=
            pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) _)
              (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ u)])) hbase m
      _ = Real.exp (-(1 / 10 : ℝ) * u * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Failure probability bound at a single high scale ($u = |x| / a_j \le 78 / 100$). -/
private theorem counting_bad_hi_prob {n L m : ℕ} (x : Fin n → Bool) (j : Fin (L + 1))
    (hu : (hammingWeight x : ℝ) / countScale j.1 ≤ 78 / 100) :
    ((countingQueryDist n L m).toOuterMeasure
      {M | ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
        (37 / 100 : ℝ) * (m : ℝ)}).toReal ≤
      Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) ∧
    ((hammingWeight x : ℝ) / countScale j.1 ≤ 1 / 10 →
      ((countingQueryDist n L m).toOuterMeasure
        {M | ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
          (37 / 100 : ℝ) * (m : ℝ)}).toReal ≤
        (2 * Real.sqrt ((hammingWeight x : ℝ) / countScale j.1)) ^ m) := by
  let u : ℝ := (hammingWeight x : ℝ) / countScale j.1
  let q : ℝ := Real.exp (-u)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt (countScale_pos j.1))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hset : {M : Fin (L + 1) → Fin m → Fin n → Bool |
        ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
          (37 / 100 : ℝ) * (m : ℝ)} =
      (fun M r => !(orQuery x (M j r))) ⁻¹'
        {v : Fin m → Bool | (hammingWeight v : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ)} := by
    ext M
    have heq : hammingWeight (fun r => !(orQuery x (M j r))) =
        (Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card := by
      rw [hammingWeight_eq_card]
      exact congrArg Finset.card (by ext r; cases orQuery x (M j r) <;> simp)
    change ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
        (37 / 100 : ℝ) * (m : ℝ) ↔
      (hammingWeight (fun r => !(orQuery x (M j r))) : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ)
    rw [heq]
  have hmono : ∀ t : ℝ, 1 ≤ t →
      ((countingQueryDist n L m).toOuterMeasure
        {M | ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
          (37 / 100 : ℝ) * (m : ℝ)}).toReal ≤
        (t ^ (-(63 / 100 : ℝ)) * (q + (1 - q) * t)) ^ m := by
    intro t ht
    rw [hset, ← PMF.toOuterMeasure_map_apply, countingQueryDist_scale_zeros x j]
    have h2 := iid_bern_lower_tail_le (m := m) hq0 hq1 ht ((37 / 100 : ℝ) * (m : ℝ))
    have hpow : t ^ (-((m : ℝ) - (37 / 100 : ℝ) * (m : ℝ))) = (t ^ (-(63 / 100 : ℝ))) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
    rw [hpow, ← mul_pow] at h2
    exact h2
  constructor
  · have hle := hmono (Real.exp (1 / 3 : ℝ)) (Real.one_le_exp (by norm_num))
    have h1mq : 1 - q ≤ 55 / 100 := by
      have hgt : (45 / 100 : ℝ) < q :=
        lt_of_lt_of_le exp_neg_78_100_gt (Real.exp_le_exp.mpr (by linarith))
      linarith
    have hbase : (Real.exp (1 / 3 : ℝ)) ^ (-(63 / 100 : ℝ)) *
        (q + (1 - q) * Real.exp (1 / 3 : ℝ)) ≤ Real.exp (-(1 / 200 : ℝ)) := by
      have hr : (Real.exp (1 / 3 : ℝ)) ^ (-(63 / 100 : ℝ)) = Real.exp (-(63 / 300 : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [hr]
      have hlin : q + (1 - q) * Real.exp (1 / 3 : ℝ) ≤
          1 - (55 / 100 : ℝ) + (55 / 100 : ℝ) * Real.exp (1 / 3 : ℝ) := by
        have hgt1 : 1 ≤ Real.exp (1 / 3 : ℝ) := Real.one_le_exp (by norm_num)
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos _)))
        counting_base_hi_le
    calc _ ≤ ((Real.exp (1 / 3 : ℝ)) ^ (-(63 / 100 : ℝ)) *
            (q + (1 - q) * Real.exp (1 / 3 : ℝ))) ^ m := hle
      _ ≤ (Real.exp (-(1 / 200 : ℝ))) ^ m :=
            pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) _)
              (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3); nlinarith)) hbase m
      _ = Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  · intro hu10
    change _ ≤ (2 * Real.sqrt u) ^ m
    by_cases huz : u = 0
    · rw [huz, Real.sqrt_zero, mul_zero]
      by_cases hm : m = 0
      · subst hm
        calc _ ≤ (1 : ℝ≥0∞).toReal :=
              ENNReal.toReal_mono ENNReal.one_ne_top
                (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
          _ = 1 := ENNReal.toReal_one
          _ = 0 ^ 0 := by simp
      · have hposm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        have hqeq : q = 1 := by simp [q, huz]
        have hzero_set : ((PMF.iid (bernPMF q hq0 hq1) m).toOuterMeasure
            {v : Fin m → Bool | (hammingWeight v : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ)}).toReal = 0 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with hv
          · have hnotall : ∃ r : Fin m, v r = false := by
              by_contra hall
              push Not at hall
              have hwt : hammingWeight v = m := by
                rw [hammingWeight_eq_card]
                have hfilt : (Finset.univ.filter fun r : Fin m => v r = true) = Finset.univ := by
                  ext r; simp [Bool.eq_true_of_not_eq_false (hall r)]
                rw [hfilt, Finset.card_fin]
              change (hammingWeight v : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ) at hv
              rw [hwt] at hv
              linarith
            obtain ⟨r, hr⟩ := hnotall
            have hz : PMF.iid (bernPMF q hq0 hq1) m v = 0 := by
              rw [PMF.iid_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr, bernPMF_false, hqeq])
            simp [hz]
          · rfl
        rw [hset, ← PMF.toOuterMeasure_map_apply, countingQueryDist_scale_zeros x j, hzero_set]
        exact pow_nonneg le_rfl m
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hle := hmono (u⁻¹) (by rw [one_le_inv₀ hupos]; linarith)
      have h1mq : 1 - q ≤ u := by have := Real.add_one_le_exp (-u); linarith
      have hfac : q + (1 - q) * u⁻¹ ≤ 2 := by
        have hmul : (1 - q) * u⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hupos]; linarith
        linarith
      have hpow_le : (u⁻¹) ^ (-(63 / 100 : ℝ)) ≤ Real.sqrt u := by
        rw [Real.inv_rpow (le_of_lt hupos), ← Real.rpow_neg (le_of_lt hupos), neg_neg,
          Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hupos (by linarith) (by norm_num)
      have hbase : (u⁻¹) ^ (-(63 / 100 : ℝ)) * (q + (1 - q) * u⁻¹) ≤ 2 * Real.sqrt u := by
        calc (u⁻¹) ^ (-(63 / 100 : ℝ)) * (q + (1 - q) * u⁻¹)
            ≤ Real.sqrt u * 2 := mul_le_mul hpow_le hfac (by positivity) (Real.sqrt_nonneg u)
          _ = 2 * Real.sqrt u := mul_comm _ _
      calc _ ≤ ((u⁻¹) ^ (-(63 / 100 : ℝ)) * (q + (1 - q) * u⁻¹)) ^ m := hle
        _ ≤ (2 * Real.sqrt u) ^ m :=
              pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hu0) _)
                (by positivity)) hbase m

/-- Build the explicit non-adaptive `RandQueryAlg` for Theorem 6 (`lem:counting`). -/
noncomputable def countingAlg (n : ℕ) (δ : ℝ) :
    RandQueryAlg (Fin n → Bool) Bool ℝ :=
  let L := countLevels n
  let m := countSamples δ
  (countingQueryDist n L m).map fun M =>
    let qs : List (Fin n → Bool) :=
      (fun _ => true) ::
        (List.finRange (L + 1)).flatMap fun j => (List.finRange m).map fun r => M j r
    QueryTree.nonAdaptive qs fun ans =>
      match ans with
      | [] => 0
      | allAns :: rest =>
        countingDecode L m allAns fun (j : Fin (L + 1)) (r : Fin m) =>
          rest.getD (j.1 * m + r.1) false

private theorem list_getD_flatMap_finRange {α : Type*} (L m : ℕ)
    (f : Fin (L + 1) → Fin m → α) (d : α) (j : Fin (L + 1)) (r : Fin m) :
    ((List.finRange (L + 1)).flatMap fun j' => (List.finRange m).map fun r' => f j' r').getD
      (j.1 * m + r.1) d = f j r := by
  have hget : ∀ (k : ℕ) (g : Fin k → Fin m → α) (j' : Fin k) (r' : Fin m),
      ((List.finRange k).flatMap fun a => (List.finRange m).map fun b => g a b)[j'.1 * m + r'.1]? =
        some (g j' r') := by
    intro k
    induction k with
    | zero => intro _ j'; exact Fin.elim0 j'
    | succ k ih =>
      intro g j' r'
      rw [List.finRange_succ, List.flatMap_cons]
      have hlen : ((List.finRange m).map fun b => g 0 b).length = m := by simp
      refine Fin.cases ?_ ?_ j'
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hlen]; exact r'.2)]
        simp
      · intro j0
        simp only [Fin.val_succ]
        rw [List.getElem?_append_right (by rw [hlen]; nlinarith)]
        have hsub : (j0.1 + 1) * m + r'.1 - ((List.finRange m).map fun b => g 0 b).length =
            j0.1 * m + r'.1 := by rw [hlen]; ring_nf; omega
        rw [hsub]
        have hshift : ((List.finRange k).map Fin.succ).flatMap
              (fun a => (List.finRange m).map fun b => g a b) =
            (List.finRange k).flatMap (fun a => (List.finRange m).map fun b => g a.succ b) := by
          rw [List.flatMap_map]
        rw [hshift]
        exact ih (fun a b => g a.succ b) j0 r'
  simp [List.getD_eq_getElem?_getD, hget (L + 1) f j r]

/-- **Theorem 6 (`lem:counting`, `main.tex:478-482`, [Bshouty19, Theorem 4])**:
There is an explicit non-adaptive randomized algorithm (`countingAlg n δ`) that on any input
$x \in \{0, 1\}^n$ outputs a good estimate $b$ of $|x|$ ($b \le |x| \le 2 b$) with probability
at least $1 - \delta$ after $O(\log(1/\delta)\log n)$ OR queries. -/
theorem lem_counting (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Q := 1 + (countLevels n + 1) * countSamples δ
    (countingAlg n δ).UsesAtMost Q ∧
    ((Q : ℝ) ≤ 1 + (4 * Real.logb 2 (max n 2 : ℕ) + 13) * (200 * Real.log (1 / δ) + 1001)) ∧
    ∀ x : Fin n → Bool,
      (((countingAlg n δ).run (orQuery x)).toOuterMeasure
        {b : ℝ | ¬ IsGoodScalarEstimate b (hammingWeight x : ℝ)}).toReal ≤ δ := by
  classical
  set L := countLevels n
  set m := countSamples δ
  refine ⟨?_, ?_, ?_⟩
  · rw [RandQueryAlg.usesAtMost_iff]
    intro t ht
    rw [countingAlg, PMF.mem_support_map_iff] at ht
    obtain ⟨M, _, rfl⟩ := ht
    have hlen : ((fun _ : Fin n => true) :: (List.finRange (L + 1)).flatMap fun j =>
        (List.finRange m).map fun r => M j r).length = 1 + (L + 1) * m := by
      simp only [List.length_cons, List.length_flatMap, List.length_map, List.length_finRange,
        List.map_const', List.sum_replicate, smul_eq_mul]
      omega
    rw [← hlen]
    exact QueryTree.costLe_nonAdaptive _ _
  · have hlogn : 0 ≤ Real.logb 2 (max n 2 : ℕ) :=
      Real.logb_nonneg (by norm_num)
        (by exact_mod_cast le_trans (by omega : 1 ≤ 2) (le_max_right n 2))
    have hL_le : ((L + 1 : ℕ) : ℝ) ≤ 4 * Real.logb 2 (max n 2 : ℕ) + 13 := by
      have hceil := Nat.ceil_lt_add_one hlogn
      have hLdef : ((L + 1 : ℕ) : ℝ) =
          4 * (Nat.ceil (Real.logb 2 (max n 2 : ℕ)) : ℝ) + 9 := by
        simp only [L, countLevels]; push_cast; ring
      linarith
    have hlogδ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; exact le_of_lt hδ1)
    have hm_le : (m : ℝ) ≤ 200 * Real.log (1 / δ) + 1001 := by
      have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ 200 * (Real.log (1 / δ) + 5))
      have hmdef : (m : ℝ) = (Nat.ceil (200 * (Real.log (1 / δ) + 5)) : ℝ) := rfl
      linarith
    have hQeq : ((1 + (L + 1) * m : ℕ) : ℝ) = 1 + ((L + 1 : ℕ) : ℝ) * (m : ℝ) := by
      push_cast; ring
    rw [hQeq]
    nlinarith
  · intro x
    have heval : (countingAlg n δ).run (orQuery x) =
        (countingQueryDist n L m).map fun M =>
          countingDecode L m (orQuery x (fun _ => true)) (fun j r => orQuery x (M j r)) := by
      rw [RandQueryAlg.run_eq_map, countingAlg, PMF.map_comp]
      congr 1; funext M
      simp only [Function.comp_def, QueryTree.eval_nonAdaptive, List.map_cons, List.map_flatMap,
        List.map_map]
      congr 1; funext j; funext r
      exact list_getD_flatMap_finRange L m (fun j' r' => orQuery x (M j' r')) false j r
    rw [heval, PMF.toOuterMeasure_map_apply]
    by_cases hx0 : hammingWeight x = 0
    · have hor : orQuery x (fun _ => true) = false := by
        rw [orQuery_eq_false_iff]
        intro i hxi
        have := (hammingWeight_eq_zero_iff x).mp hx0 i
        rw [hxi] at this; exact Bool.noConfusion this
      have hempty : (fun M : Fin (L + 1) → Fin m → Fin n → Bool =>
            countingDecode L m (orQuery x (fun _ => true))
              (fun j r => orQuery x (M j r))) ⁻¹'
          {b : ℝ | ¬ IsGoodScalarEstimate b (hammingWeight x : ℝ)} = ∅ := by
        ext M
        simp [hor, countingDecode, hx0, IsGoodScalarEstimate]
      rw [hempty]; simp [hδ0.le]
    · set d : ℕ := hammingWeight x
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hx0
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hor : orQuery x (fun _ => true) = true := by
        rw [orQuery_eq_true_iff]
        have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty :=
          Finset.card_pos.mp (by rw [← hammingWeight_eq_card]; exact hd1)
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, rfl, (Finset.mem_filter.mp hi).2⟩
      let badLo (j : Fin (L + 1)) : Set (Fin (L + 1) → Fin m → Fin n → Bool) :=
        {M | (13 / 10 : ℝ) ≤ (d : ℝ) / countScale j.1 ∧
          (37 / 100 : ℝ) * (m : ℝ) <
            ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ)}
      let badHi (j : Fin (L + 1)) : Set (Fin (L + 1) → Fin m → Fin n → Bool) :=
        {M | (d : ℝ) / countScale j.1 ≤ (78 / 100 : ℝ) ∧
          ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
            (37 / 100 : ℝ) * (m : ℝ)}
      have hdet : (fun M => countingDecode L m (orQuery x (fun _ => true))
            (fun j r => orQuery x (M j r))) ⁻¹'
          {b : ℝ | ¬ IsGoodScalarEstimate b (d : ℝ)} ⊆
          (⋃ j : Fin (L + 1), badLo j) ∪ (⋃ j : Fin (L + 1), badHi j) := by
        intro M hM
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
        obtain ⟨hnoLo, hnoHi⟩ := hnot
        apply hM
        simp only [countingDecode, hor, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hne
        · set goodJs := Finset.univ.filter fun j : Fin (L + 1) =>
            ((Finset.univ.filter fun r : Fin m => orQuery x (M j r) = false).card : ℝ) ≤
              (37 / 100 : ℝ) * (m : ℝ)
          set jmax := goodJs.max' hne
          have hjmax_le : ((Finset.univ.filter fun r : Fin m =>
              orQuery x (M jmax r) = false).card : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ) :=
            (Finset.mem_filter.mp (Finset.max'_mem goodJs hne)).2
          have hlo : (78 / 100 : ℝ) * countScale jmax.1 ≤ (d : ℝ) := by
            have hnotHi : ¬ (d : ℝ) / countScale jmax.1 ≤ (78 / 100 : ℝ) :=
              fun h => hnoHi jmax ⟨h, hjmax_le⟩
            push Not at hnotHi
            linarith [(lt_div_iff₀ (countScale_pos jmax.1)).mp hnotHi]
          have hjmax_lt : jmax.1 < L := by
            by_contra hge
            have heqL : jmax = ⟨L, Nat.lt_succ_self L⟩ :=
              Fin.ext (show jmax.1 = L by have := jmax.2; omega)
            rw [heqL] at hjmax_le
            apply hnoHi ⟨L, Nat.lt_succ_self L⟩
            refine ⟨?_, hjmax_le⟩
            rw [div_le_iff₀ (countScale_pos L)]
            have h2n := two_mul_le_countScale_levels n
            have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le x
            linarith
          let jnext : Fin (L + 1) := ⟨jmax.1 + 1, by omega⟩
          have hjnext_not : jnext ∉ goodJs := by
            intro hmem
            have hle := Finset.le_max' goodJs jnext hmem
            change jmax.1 + 1 ≤ jmax.1 at hle
            omega
          have hjnext_gt : (37 / 100 : ℝ) * (m : ℝ) <
              ((Finset.univ.filter fun r : Fin m => orQuery x (M jnext r) = false).card : ℝ) := by
            simp only [goodJs, mem_filter, mem_univ, true_and, not_le] at hjnext_not
            exact hjnext_not
          have hnotLo : ¬ (13 / 10 : ℝ) ≤ (d : ℝ) / countScale jnext.1 :=
            fun h => hnoLo jnext ⟨h, hjnext_gt⟩
          push Not at hnotLo
          have hhi : (d : ℝ) ≤ 2 * ((78 / 100 : ℝ) * countScale jmax.1) := by
            have hlt := (div_lt_iff₀ (countScale_pos jnext.1)).mp hnotLo
            have hstep : countScale jnext.1 = (6 / 5 : ℝ) * countScale jmax.1 := by
              simp only [jnext, countScale, pow_succ]; ring
            rw [hstep] at hlt
            linarith
          exact ⟨hlo, hhi⟩
        · exfalso
          apply hne
          refine ⟨⟨0, Nat.zero_lt_succ L⟩, ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          by_contra hgt
          push Not at hgt
          apply hnoLo ⟨0, Nat.zero_lt_succ L⟩
          refine ⟨?_, hgt⟩
          simp only [countScale, pow_zero, mul_one]
          linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd1]
      have hunion_bound :
          ((countingQueryDist n L m).toOuterMeasure
            ((⋃ j : Fin (L + 1), badLo j) ∪ (⋃ j : Fin (L + 1), badHi j))).toReal ≤
          (∑ j : Fin (L + 1), ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) +
          (∑ j : Fin (L + 1), ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) := by
        have h1 := MeasureTheory.measure_union_le
          (μ := (countingQueryDist n L m).toOuterMeasure)
          (⋃ j : Fin (L + 1), badLo j) (⋃ j : Fin (L + 1), badHi j)
        have h2 : (countingQueryDist n L m).toOuterMeasure (⋃ j : Fin (L + 1), badLo j) ≤
            ∑ j : Fin (L + 1), (countingQueryDist n L m).toOuterMeasure (badLo j) := by
          simpa using MeasureTheory.measure_biUnion_finset_le
            (μ := (countingQueryDist n L m).toOuterMeasure) Finset.univ badLo
        have h3 : (countingQueryDist n L m).toOuterMeasure (⋃ j : Fin (L + 1), badHi j) ≤
            ∑ j : Fin (L + 1), (countingQueryDist n L m).toOuterMeasure (badHi j) := by
          simpa using MeasureTheory.measure_biUnion_finset_le
            (μ := (countingQueryDist n L m).toOuterMeasure) Finset.univ badHi
        have hneLo : ∀ j ∈ (Finset.univ : Finset (Fin (L + 1))),
            (countingQueryDist n L m).toOuterMeasure (badLo j) ≠ ⊤ :=
          fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        have hneHi : ∀ j ∈ (Finset.univ : Finset (Fin (L + 1))),
            (countingQueryDist n L m).toOuterMeasure (badHi j) ≠ ⊤ :=
          fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        rw [← ENNReal.toReal_sum hneLo, ← ENNReal.toReal_sum hneHi,
          ← ENNReal.toReal_add (ENNReal.sum_ne_top.mpr hneLo) (ENNReal.sum_ne_top.mpr hneHi)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr hneLo, ENNReal.sum_ne_top.mpr hneHi⟩)
          (le_trans h1 (add_le_add h2 h3))
      have hm_ge : (1000 : ℝ) ≤ (m : ℝ) := by
        have hlogδ : 0 ≤ Real.log (1 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; exact le_of_lt hδ1)
        exact le_trans (by linarith) (Nat.le_ceil (200 * (Real.log (1 / δ) + 5)))
      have hgeom : ∀ (N : ℕ) (r : ℝ), 0 ≤ r → r < 1 →
          ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
        intro N r hr0 hr1
        rw [geom_sum_eq (ne_of_lt hr1)]
        rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          rw [← neg_div_neg_eq]; ring_nf]
        rw [div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
        have : 0 ≤ r ^ N := pow_nonneg hr0 N
        linarith
      -- Bound `∑ j, Pr[badLo j] ≤ 10 * exp(-m / 200)`.
      have hsumLo : (∑ j : Fin (L + 1),
          ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) ≤
          10 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
        let Snear := Finset.univ.filter fun j : Fin (L + 1) =>
          (13 / 10 : ℝ) ≤ (d : ℝ) / countScale j.1 ∧ (d : ℝ) / countScale j.1 < 4
        let Sfar := Finset.univ.filter fun j : Fin (L + 1) =>
          (4 : ℝ) ≤ (d : ℝ) / countScale j.1
        have hsplit : ∑ j : Fin (L + 1),
              ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal =
            (∑ j ∈ Snear, ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) +
            (∑ j ∈ Sfar, ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) := by
          have hdisj : Disjoint Snear Sfar := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Snear, Sfar, mem_filter] at hj1 hj2; linarith
          rw [← Finset.sum_union hdisj]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          have hzero : badLo j = ∅ := by
            ext M
            simp only [badLo, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hge, _⟩
            apply hnot
            rw [Finset.mem_union]
            by_cases hlt4 : (d : ℝ) / countScale j.1 < 4
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, hlt4⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_of_not_gt hlt4⟩)
          rw [hzero]; simp
        have hcard_near : Snear.card ≤ 7 := by
          by_cases hne : Snear.Nonempty
          · let jmin := Snear.min' hne
            let jmax := Snear.max' hne
            have hmin := (Finset.mem_filter.mp (Finset.min'_mem Snear hne)).2
            have hmax := (Finset.mem_filter.mp (Finset.max'_mem Snear hne)).2
            have hdiff : jmax.1 - jmin.1 ≤ 6 := by
              by_contra hgt
              have h7 : 7 ≤ jmax.1 - jmin.1 := by omega
              have hle : jmin.1 ≤ jmax.1 := Finset.min'_le Snear jmax (Finset.max'_mem Snear hne)
              have hratio : countScale jmax.1 / countScale jmin.1 =
                  (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := by
                simp only [countScale]
                rw [mul_div_mul_left _ _ (by norm_num), div_eq_iff (by positivity),
                  ← pow_add, Nat.sub_add_cancel hle]
              have hpow7 : (40 / 13 : ℝ) < (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := by
                calc (40 / 13 : ℝ) < (6 / 5 : ℝ) ^ 7 := by norm_num
                  _ ≤ (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := pow_le_pow_right₀ (by norm_num) h7
              have h1 : (d : ℝ) < 4 * countScale jmin.1 :=
                (div_lt_iff₀ (countScale_pos jmin.1)).mp hmin.2
              have h2 : (13 / 10 : ℝ) * countScale jmax.1 ≤ (d : ℝ) :=
                (le_div_iff₀ (countScale_pos jmax.1)).mp hmax.1
              have h3 : countScale jmax.1 =
                  (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) * countScale jmin.1 := by
                rw [← hratio, div_mul_cancel₀ _ (ne_of_gt (countScale_pos jmin.1))]
              have hpos := countScale_pos jmin.1
              nlinarith
            have hsub : Snear.image Fin.val ⊆ Finset.Icc jmin.1 jmax.1 := by
              intro a ha
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_Icc.mpr ⟨Finset.min'_le Snear j hj, Finset.le_max' Snear j hj⟩
            have hc1 : Snear.card = (Snear.image Fin.val).card :=
              (Finset.card_image_of_injective Snear Fin.val_injective).symm
            have hc2 := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hc2
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        have hnear_le : (∑ j ∈ Snear,
            ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) ≤
            7 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
          calc _ ≤ ∑ _j ∈ Snear, Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hge := (Finset.mem_filter.mp hj).2.1
                have heq : badLo j = {M | (37 / 100 : ℝ) * (m : ℝ) <
                    ((Finset.univ.filter fun r : Fin m =>
                      orQuery x (M j r) = false).card : ℝ)} := by
                  ext M; simp [badLo, hge]
                rw [heq]; exact (counting_bad_lo_prob x j hge).1
            _ = (Snear.card : ℝ) * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by simp
            _ ≤ 7 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_near)
                  (le_of_lt (Real.exp_pos _))
        have hfar_le : (∑ j ∈ Sfar,
            ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal) ≤
            3 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
          by_cases hne : Sfar.Nonempty
          · let jmax := Sfar.max' hne
            have hjmax : (4 : ℝ) ≤ (d : ℝ) / countScale jmax.1 :=
              (Finset.mem_filter.mp (Finset.max'_mem Sfar hne)).2
            have hterm : ∀ j ∈ Sfar,
                ((countingQueryDist n L m).toOuterMeasure (badLo j)).toReal ≤
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (jmax.1 - j.1) := by
              intro j hj
              have hge4 := (Finset.mem_filter.mp hj).2
              have hge13 : (13 / 10 : ℝ) ≤ (d : ℝ) / countScale j.1 := by linarith
              have heq : badLo j = {M | (37 / 100 : ℝ) * (m : ℝ) <
                  ((Finset.univ.filter fun r : Fin m =>
                    orQuery x (M j r) = false).card : ℝ)} := by
                ext M; simp [badLo, hge13]
              rw [heq]
              have h1 := (counting_bad_lo_prob (m := m) x j hge13).2 hge4
              have hjle : j.1 ≤ jmax.1 := Finset.le_max' Sfar j hj
              have hu_lb : 4 * (1 + ((jmax.1 - j.1 : ℕ) : ℝ) / 5) ≤
                  (d : ℝ) / countScale j.1 := by
                have hrat : (d : ℝ) / countScale j.1 =
                    ((d : ℝ) / countScale jmax.1) * (6 / 5 : ℝ) ^ (jmax.1 - j.1) := by
                  simp only [countScale]
                  have hpow : (6 / 5 : ℝ) ^ jmax.1 =
                      (6 / 5 : ℝ) ^ j.1 * (6 / 5 : ℝ) ^ (jmax.1 - j.1) := by
                    rw [← pow_add, Nat.add_sub_cancel' hjle]
                  rw [hpow]; field_simp
                have hbern : 1 + ((jmax.1 - j.1 : ℕ) : ℝ) * (1 / 5 : ℝ) ≤
                    (1 + (1 / 5 : ℝ)) ^ (jmax.1 - j.1) :=
                  one_add_mul_le_pow (by norm_num) (jmax.1 - j.1)
                have h65 : (1 + (1 / 5 : ℝ)) = (6 / 5 : ℝ) := by norm_num
                rw [h65] at hbern
                rw [hrat]
                calc 4 * (1 + ((jmax.1 - j.1 : ℕ) : ℝ) / 5)
                    = 4 * (1 + ((jmax.1 - j.1 : ℕ) : ℝ) * (1 / 5 : ℝ)) := by ring
                  _ ≤ ((d : ℝ) / countScale jmax.1) * (6 / 5 : ℝ) ^ (jmax.1 - j.1) :=
                      mul_le_mul hjmax hbern (by positivity) (by linarith)
              have hhalf : Real.exp (-(1 / 10 : ℝ) * ((d : ℝ) / countScale j.1) * (m : ℝ)) ≤
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (jmax.1 - j.1) := by
                have h2e : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
                  rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
                rw [h2e, ← Real.exp_nat_mul, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
                have hk0 : (0 : ℝ) ≤ ((jmax.1 - j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
                nlinarith
              exact le_trans h1 hhalf
            calc _ ≤ ∑ j ∈ Sfar,
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (jmax.1 - j.1) :=
                Finset.sum_le_sum hterm
              _ = Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) *
                  ∑ j ∈ Sfar, (1 / 2 : ℝ) ^ (jmax.1 - j.1) := by rw [← Finset.mul_sum]
              _ ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) *
                  ∑ k ∈ Finset.range (jmax.1 + 1), (1 / 2 : ℝ) ^ k := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
                have hinj : Set.InjOn (fun j : Fin (L + 1) => jmax.1 - j.1)
                    (Sfar : Set (Fin (L + 1))) := by
                  intro a ha b hb heq
                  have ha_le : a.1 ≤ jmax.1 := Finset.le_max' Sfar a ha
                  have hb_le : b.1 ≤ jmax.1 := Finset.le_max' Sfar b hb
                  have heq' : jmax.1 - a.1 = jmax.1 - b.1 := heq
                  exact Fin.ext (by omega)
                rw [← Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro k hk
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_range.mpr (by omega)
              _ ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 - (1 / 2 : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_left (hgeom _ _ (by norm_num) (by norm_num))
                  (le_of_lt (Real.exp_pos _))
              _ ≤ 3 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                have := Real.exp_pos (-(1 / 200 : ℝ) * (m : ℝ)); nlinarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
        linarith
      -- Bound `∑ j, Pr[badHi j] ≤ 20 * exp(-m / 200)`.
      have hsumHi : (∑ j : Fin (L + 1),
          ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) ≤
          20 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
        let Snear := Finset.univ.filter fun j : Fin (L + 1) =>
          (1 / 10 : ℝ) < (d : ℝ) / countScale j.1 ∧ (d : ℝ) / countScale j.1 ≤ 78 / 100
        let Sfar := Finset.univ.filter fun j : Fin (L + 1) =>
          (d : ℝ) / countScale j.1 ≤ 1 / 10
        have hsplit : ∑ j : Fin (L + 1),
              ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal =
            (∑ j ∈ Snear, ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) +
            (∑ j ∈ Sfar, ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) := by
          have hdisj : Disjoint Snear Sfar := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Snear, Sfar, mem_filter] at hj1 hj2; linarith
          rw [← Finset.sum_union hdisj]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          have hzero : badHi j = ∅ := by
            ext M
            simp only [badHi, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hle, _⟩
            apply hnot
            rw [Finset.mem_union]
            by_cases hgt : (1 / 10 : ℝ) < (d : ℝ) / countScale j.1
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt, hle⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_of_not_gt hgt⟩)
          rw [hzero]; simp
        have hcard_near : Snear.card ≤ 13 := by
          by_cases hne : Snear.Nonempty
          · let jmin := Snear.min' hne
            let jmax := Snear.max' hne
            have hmin := (Finset.mem_filter.mp (Finset.min'_mem Snear hne)).2
            have hmax := (Finset.mem_filter.mp (Finset.max'_mem Snear hne)).2
            have hdiff : jmax.1 - jmin.1 ≤ 12 := by
              by_contra hgt
              have h13 : 13 ≤ jmax.1 - jmin.1 := by omega
              have hle : jmin.1 ≤ jmax.1 := Finset.min'_le Snear jmax (Finset.max'_mem Snear hne)
              have hratio : countScale jmax.1 / countScale jmin.1 =
                  (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := by
                simp only [countScale]
                rw [mul_div_mul_left _ _ (by norm_num), div_eq_iff (by positivity),
                  ← pow_add, Nat.sub_add_cancel hle]
              have hpow13 : (78 / 10 : ℝ) < (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := by
                calc (78 / 10 : ℝ) < (6 / 5 : ℝ) ^ 13 := by norm_num
                  _ ≤ (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) := pow_le_pow_right₀ (by norm_num) h13
              have h1 : (d : ℝ) ≤ (78 / 100 : ℝ) * countScale jmin.1 :=
                (div_le_iff₀ (countScale_pos jmin.1)).mp hmin.2
              have h2 : (1 / 10 : ℝ) * countScale jmax.1 < (d : ℝ) :=
                (lt_div_iff₀ (countScale_pos jmax.1)).mp hmax.1
              have h3 : countScale jmax.1 =
                  (6 / 5 : ℝ) ^ (jmax.1 - jmin.1) * countScale jmin.1 := by
                rw [← hratio, div_mul_cancel₀ _ (ne_of_gt (countScale_pos jmin.1))]
              have hpos := countScale_pos jmin.1
              nlinarith
            have hsub : Snear.image Fin.val ⊆ Finset.Icc jmin.1 jmax.1 := by
              intro a ha
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_Icc.mpr ⟨Finset.min'_le Snear j hj, Finset.le_max' Snear j hj⟩
            have hc1 : Snear.card = (Snear.image Fin.val).card :=
              (Finset.card_image_of_injective Snear Fin.val_injective).symm
            have hc2 := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hc2
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        have hnear_le : (∑ j ∈ Snear,
            ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) ≤
            13 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
          calc _ ≤ ∑ _j ∈ Snear, Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hle := (Finset.mem_filter.mp hj).2.2
                have heq : badHi j = {M |
                    ((Finset.univ.filter fun r : Fin m =>
                      orQuery x (M j r) = false).card : ℝ) ≤
                      (37 / 100 : ℝ) * (m : ℝ)} := by
                  ext M; simp [badHi, hle]
                rw [heq]; exact (counting_bad_hi_prob x j hle).1
            _ = (Snear.card : ℝ) * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by simp
            _ ≤ 13 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_near)
                  (le_of_lt (Real.exp_pos _))
        have hfar_le : (∑ j ∈ Sfar,
            ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal) ≤
            7 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
          by_cases hne : Sfar.Nonempty
          · let jmin := Sfar.min' hne
            have hjmin : (d : ℝ) / countScale jmin.1 ≤ 1 / 10 :=
              (Finset.mem_filter.mp (Finset.min'_mem Sfar hne)).2
            have hterm : ∀ j ∈ Sfar,
                ((countingQueryDist n L m).toOuterMeasure (badHi j)).toReal ≤
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (j.1 - jmin.1) := by
              intro j hj
              have hle10 := (Finset.mem_filter.mp hj).2
              have hle78 : (d : ℝ) / countScale j.1 ≤ 78 / 100 := by linarith
              have heq : badHi j = {M |
                  ((Finset.univ.filter fun r : Fin m =>
                    orQuery x (M j r) = false).card : ℝ) ≤
                    (37 / 100 : ℝ) * (m : ℝ)} := by
                ext M; simp [badHi, hle78]
              rw [heq]
              have h1 := (counting_bad_hi_prob (m := m) x j hle78).2 hle10
              have hjge : jmin.1 ≤ j.1 := Finset.min'_le Sfar j hj
              have hu_ub : (d : ℝ) / countScale j.1 ≤
                  (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ (j.1 - jmin.1) := by
                have hrat : (d : ℝ) / countScale j.1 =
                    ((d : ℝ) / countScale jmin.1) * (5 / 6 : ℝ) ^ (j.1 - jmin.1) := by
                  simp only [countScale]
                  have hpow : (6 / 5 : ℝ) ^ j.1 =
                      (6 / 5 : ℝ) ^ jmin.1 * (6 / 5 : ℝ) ^ (j.1 - jmin.1) := by
                    rw [← pow_add, Nat.add_sub_cancel' hjge]
                  rw [hpow, div_pow, div_pow, div_pow]; field_simp
                rw [hrat]
                exact mul_le_mul_of_nonneg_right hjmin (by positivity)
              have hsqrt_le : 2 * Real.sqrt ((d : ℝ) / countScale j.1) ≤
                  (2 / 3 : ℝ) * (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1) := by
                have hsq1 : Real.sqrt ((d : ℝ) / countScale j.1) ≤
                    Real.sqrt (1 / 10 : ℝ) * (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1) := by
                  calc Real.sqrt ((d : ℝ) / countScale j.1)
                      ≤ Real.sqrt ((1 / 10 : ℝ) * (5 / 6 : ℝ) ^ (j.1 - jmin.1)) :=
                        Real.sqrt_le_sqrt hu_ub
                    _ = Real.sqrt (1 / 10 : ℝ) * Real.sqrt ((5 / 6 : ℝ) ^ (j.1 - jmin.1)) :=
                        Real.sqrt_mul (by norm_num) _
                    _ = Real.sqrt (1 / 10 : ℝ) * (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1) := by
                        congr 1
                        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul,
                          mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num)]
                have h2s : 2 * Real.sqrt (1 / 10 : ℝ) ≤ 2 / 3 := by
                  have hsq : (2 * Real.sqrt (1 / 10 : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
                  nlinarith [Real.sqrt_nonneg (1 / 10 : ℝ)]
                calc 2 * Real.sqrt ((d : ℝ) / countScale j.1)
                    ≤ (2 * Real.sqrt (1 / 10 : ℝ)) *
                        (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1) := by
                      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq1 (by norm_num)
                  _ ≤ (2 / 3 : ℝ) * (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1) :=
                      mul_le_mul_of_nonneg_right h2s (by positivity)
              have hpow_le : (2 * Real.sqrt ((d : ℝ) / countScale j.1)) ^ m ≤
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (j.1 - jmin.1) := by
                calc (2 * Real.sqrt ((d : ℝ) / countScale j.1)) ^ m
                    ≤ ((2 / 3 : ℝ) * (Real.sqrt (5 / 6 : ℝ)) ^ (j.1 - jmin.1)) ^ m :=
                      pow_le_pow_left₀ (by positivity) hsqrt_le m
                  _ = (2 / 3 : ℝ) ^ m * ((Real.sqrt (5 / 6 : ℝ)) ^ m) ^ (j.1 - jmin.1) := by
                      rw [mul_pow, ← pow_mul, mul_comm (j.1 - jmin.1) m, pow_mul]
                  _ ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (j.1 - jmin.1) := by
                      have h23 : (2 / 3 : ℝ) ^ m ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                        have hle23 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
                          have := Real.add_one_le_exp (-(1 / 200 : ℝ)); linarith
                        calc (2 / 3 : ℝ) ^ m ≤ (Real.exp (-(1 / 200 : ℝ))) ^ m :=
                              pow_le_pow_left₀ (by norm_num) hle23 m
                          _ = Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                              rw [← Real.exp_nat_mul]; congr 1; ring
                      have h56 : (Real.sqrt (5 / 6 : ℝ)) ^ m ≤ 1 / 2 := by
                        have hm10 : 10 ≤ m := by
                          have : (10 : ℝ) ≤ (m : ℝ) := by linarith
                          exact_mod_cast this
                        have hlt1 : Real.sqrt (5 / 6 : ℝ) ≤ 1 := by
                          rw [Real.sqrt_le_one]; norm_num
                        calc (Real.sqrt (5 / 6 : ℝ)) ^ m
                            ≤ (Real.sqrt (5 / 6 : ℝ)) ^ 10 :=
                              pow_le_pow_of_le_one (Real.sqrt_nonneg _) hlt1 hm10
                          _ = ((Real.sqrt (5 / 6 : ℝ)) ^ 2) ^ 5 := by rw [← pow_mul]
                          _ = (5 / 6 : ℝ) ^ 5 := by rw [Real.sq_sqrt (by norm_num)]
                          _ ≤ 1 / 2 := by norm_num
                      exact mul_le_mul h23
                        (pow_le_pow_left₀ (by positivity) h56 _)
                        (by positivity) (le_of_lt (Real.exp_pos _))
              exact le_trans h1 hpow_le
            calc _ ≤ ∑ j ∈ Sfar,
                  Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 / 2 : ℝ) ^ (j.1 - jmin.1) :=
                Finset.sum_le_sum hterm
              _ = Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) *
                  ∑ j ∈ Sfar, (1 / 2 : ℝ) ^ (j.1 - jmin.1) := by rw [← Finset.mul_sum]
              _ ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) *
                  ∑ k ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ k := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
                have hinj : Set.InjOn (fun j : Fin (L + 1) => j.1 - jmin.1)
                    (Sfar : Set (Fin (L + 1))) := by
                  intro a ha b hb heq
                  have ha_ge : jmin.1 ≤ a.1 := Finset.min'_le Sfar a ha
                  have hb_ge : jmin.1 ≤ b.1 := Finset.min'_le Sfar b hb
                  have heq' : a.1 - jmin.1 = b.1 - jmin.1 := heq
                  exact Fin.ext (by omega)
                rw [← Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro k hk
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_range.mpr (by omega)
              _ ≤ Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) * (1 - (1 / 2 : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_left (hgeom _ _ (by norm_num) (by norm_num))
                  (le_of_lt (Real.exp_pos _))
              _ ≤ 7 * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) := by
                have := Real.exp_pos (-(1 / 200 : ℝ) * (m : ℝ)); nlinarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
        linarith
      have h30 : (30 : ℝ) * Real.exp (-(1 / 200 : ℝ) * (m : ℝ)) ≤ δ := by
        have hm_lb : 200 * (Real.log (1 / δ) + 5) ≤ (m : ℝ) := Nat.le_ceil _
        have h30_le_e5 : (30 : ℝ) ≤ Real.exp 5 := by
          have h1 : (2 : ℝ) ^ 5 ≤ Real.exp 5 := by
            calc (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
                  pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 5
              _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        calc (30 : ℝ) * Real.exp (-(1 / 200 : ℝ) * (m : ℝ))
            ≤ Real.exp 5 * Real.exp (-(Real.log (1 / δ) + 5)) :=
              mul_le_mul h30_le_e5 (Real.exp_le_exp.mpr (by linarith))
                (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-Real.log (1 / δ)) := by rw [← Real.exp_add]; congr 1; ring
          _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
      have hmono0 : ((countingQueryDist n L m).toOuterMeasure
            ((fun M => countingDecode L m (orQuery x (fun _ => true))
              (fun j r => orQuery x (M j r))) ⁻¹'
              {b : ℝ | ¬ IsGoodScalarEstimate b (d : ℝ)})).toReal ≤
          ((countingQueryDist n L m).toOuterMeasure
            ((⋃ j : Fin (L + 1), badLo j) ∪ (⋃ j : Fin (L + 1), badHi j))).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((countingQueryDist n L m).toOuterMeasure.mono hdet)
      linarith

/-- Total number of non-adaptive OR queries made by `countingAlg n δ`. -/
noncomputable def countingQueries (n : ℕ) (δ : ℝ) : ℕ :=
  1 + (countLevels n + 1) * countSamples δ

/-- Distribution over lists of `countingQueries n δ` non-adaptive OR queries used in Theorem 6. -/
noncomputable def countingQueryList (n : ℕ) (δ : ℝ) : PMF (List (Fin n → Bool)) :=
  let L := countLevels n
  let m := countSamples δ
  (countingQueryDist n L m).map fun M =>
    (fun _ => true) ::
      (List.finRange (L + 1)).flatMap fun j => (List.finRange m).map fun r => M j r

/-- Decoder mapping the list of OR-query answers to the scalar weight estimate. -/
noncomputable def countingListDecode (n : ℕ) (δ : ℝ) (ans : List Bool) : ℝ :=
  match ans with
  | [] => 0
  | allAns :: rest =>
    countingDecode (countLevels n) (countSamples δ) allAns fun (j : Fin (countLevels n + 1))
        (r : Fin (countSamples δ)) =>
      rest.getD (j.1 * countSamples δ + r.1) false

theorem countingQueryList_length {n : ℕ} {δ : ℝ} {qs : List (Fin n → Bool)}
    (hqs : qs ∈ (countingQueryList n δ).support) :
    qs.length = countingQueries n δ := by
  rw [countingQueryList, PMF.mem_support_map_iff] at hqs
  obtain ⟨M, _, rfl⟩ := hqs
  simp only [countingQueries, List.length_cons, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Non-adaptive list form of Theorem 6 (`lem:counting`) for parallel row estimation. -/
theorem lem_counting_list (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((countingQueries n δ : ℝ) ≤
      1 + (4 * Real.logb 2 (max n 2 : ℕ) + 13) * (200 * Real.log (1 / δ) + 1001)) ∧
    ∀ x : Fin n → Bool,
      (((countingQueryList n δ).map fun qs =>
          countingListDecode n δ (qs.map (orQuery x))).toOuterMeasure
        {b : ℝ | ¬ IsGoodScalarEstimate b (hammingWeight x : ℝ)}).toReal ≤ δ := by
  have hmain := lem_counting n δ hδ0 hδ1
  refine ⟨hmain.2.1, fun x => ?_⟩
  have heq : (countingQueryList n δ).map (fun qs => countingListDecode n δ (qs.map (orQuery x))) =
      (countingAlg n δ).run (orQuery x) := by
    rw [RandQueryAlg.run_eq_map, countingAlg, countingQueryList, PMF.map_comp, PMF.map_comp]
    congr 1
    funext M
    simp only [Function.comp_def, QueryTree.eval_nonAdaptive, countingListDecode]
  rw [heq]
  exact hmain.2.2 x

end Papers.arxiv_2109_02115
