module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Chailloux, Yann Barsamian,
   "Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against
   quantum adversaries", arXiv:2112.01386, https://arxiv.org/abs/2112.01386. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_01386.GameSoundness
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss Tolerance, Additive Chernoff Bound, and Theorem 2

This module formalizes the full `R`-round loss-tolerant protocol analysis from `Section 4` and
`Appendix D` (`main.tex:661-692`, `1042-1067`) of `arXiv:2112.01386`:

* `Proposition 4` (Additive Chernoff bound, `main.tex:1052-1057`): KL-divergence upper and lower
  tail bounds for sums of independent `{0, 1}`-valued random variables (`additive_chernoff_upper`,
  `additive_chernoff_lower`).
* Adaptive loss-tolerant cheating analysis (`main.tex:1044-1051`): dynamic-programming recursion
  `optimalCheatProb`, exact reduction to the i.i.d. binomial tail (`optimalCheatProb_step`,
  `optimalCheatProb_eq_binomial_sum`), and `Equation (D2)` (`optimalCheatProb_le_eq_D2`).
* Completeness error analysis (`main.tex:1064-1067`): `completenessError` and `Equation (D3)`
  (`completenessError_le_eq_D3`).
* Concrete 100-bit security parameter instantiation (`Theorem 2`, `main.tex:663-665`, `688-692`):
  for `n = 1704`, `k = 769`, `w = 216`, `R = 340`, `F = 22`, `Q = 2^{23209} - 1`, and
  `p_loss ≤ 1 / 1000`, the 1-round quantum soundness is at most `2 / 3 + 2^{-138}`, the full-scheme
  cheating probability is at most `2^{-103}`, the completeness error is at most `2^{-102}`, and
  the `340`-round protocol is perfect zero-knowledge.
* Unconditional non-degenerate joint-hypothesis witnesses for Yes and No instances of `SD(n, k, w)`.

## Main definitions

* `Papers.arxiv_2112_01386.optimalCheatProb`: dynamic-programming upper bound `P*(R, F)` on the
  cheating probability with at most `F` allowed aborts (`main.tex:1044-1051`).
* `Papers.arxiv_2112_01386.completenessError`: honest abort probability `CE(R, F, p_loss)`
  (`main.tex:1065-1066`).

## Main results

* `Papers.arxiv_2112_01386.additive_chernoff_upper`, `additive_chernoff_lower`:
  `Proposition 4` (`main.tex:1052-1057`).
* `Papers.arxiv_2112_01386.optimalCheatProb_eq_binomial_sum`, `optimalCheatProb_le_eq_D2`:
  Bellman optimality and `Equation (D2)` (`main.tex:1048-1062`).
* `Papers.arxiv_2112_01386.completenessError_le_eq_D3`: `Equation (D3)` (`main.tex:1066`).
* `Papers.arxiv_2112_01386.theorem_two`: `Theorem 2` (`main.tex:663-665`, `688-692`).
-/

public section

namespace Papers.arxiv_2112_01386

open MeasureTheory ProbabilityTheory Finset

/-! ### `Proposition 4`: Additive Chernoff Bound (`main.tex:1052-1057`) -/

section AdditiveChernoff

/-- Algebraic simplification of the optimized Cramér–Chernoff exponent for Bernoulli MGFs. -/
private theorem exp_chernoff_opt_eq {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    let t := Real.log ((q * (1 - p)) / (p * (1 - q)))
    0 < t ∧
    Real.exp (-t * (q * n)) * ((1 - p) + p * Real.exp t) ^ n =
      (2 : ℝ) ^ ((n : ℝ) *
        (q * Real.logb 2 (p / q) + (1 - q) * Real.logb 2 ((1 - p) / (1 - q)))) := by
  intro t
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hq_pos : 0 < q := lt_trans hp hpq
  have hratio_gt : 1 < (q * (1 - p)) / (p * (1 - q)) := by
    rw [one_lt_div (mul_pos hp h1q)]
    nlinarith
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  refine ⟨ht_pos, ?_⟩
  have hexp_t : Real.exp t = (q * (1 - p)) / (p * (1 - q)) :=
    Real.exp_log (lt_trans zero_lt_one hratio_gt)
  have hmgf : (1 - p) + p * Real.exp t = (1 - p) / (1 - q) := by
    rw [hexp_t]
    field_simp [ne_of_gt hp, ne_of_gt h1q]
    ring
  have hpow : ((1 - p) / (1 - q)) ^ n = Real.exp ((n : ℝ) * Real.log ((1 - p) / (1 - q))) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos h1p h1q)]
  rw [hmgf, hpow, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlogb_mul (u : ℝ) : Real.log 2 * Real.logb 2 u = Real.log u := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_ne]
  have ht_split : t = -Real.log (p / q) + Real.log ((1 - p) / (1 - q)) := by
    have h1 : (q * (1 - p)) / (p * (1 - q)) = (q / p) * ((1 - p) / (1 - q)) := by
      field_simp [ne_of_gt hp, ne_of_gt h1q]
    rw [show t = Real.log ((q * (1 - p)) / (p * (1 - q))) from rfl, h1,
      Real.log_mul (ne_of_gt (div_pos hq_pos hp)) (ne_of_gt (div_pos h1p h1q)),
      Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp),
      Real.log_div (ne_of_gt hp) (ne_of_gt hq_pos)]
    ring
  calc -t * (q * (n : ℝ)) + (n : ℝ) * Real.log ((1 - p) / (1 - q))
      = (n : ℝ) * (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q))) := by
          rw [ht_split]; ring
    _ = Real.log 2 * ((n : ℝ) *
          (q * Real.logb 2 (p / q) + (1 - q) * Real.logb 2 ((1 - p) / (1 - q)))) := by
          rw [← hlogb_mul (p / q), ← hlogb_mul ((1 - p) / (1 - q))]
          ring

/-- **Proposition 4 (Additive Chernoff bound, upper tail)** (`main.tex:1052-1054`):
for independent `{0, 1}`-valued measurable random variables `X₁, ..., Xₙ` with common mean `p`,
and `p > 0`, `ε > 0`, `p + ε < 1`,
`Pr[∑ Xᵢ ≥ p n + ε n] ≤ 2^{n ((p + ε) log₂(p/(p+ε)) + (1 - p - ε) log₂((1-p)/(1-p-ε)))}`. -/
theorem additive_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hpε : p + ε < 1)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = p) :
    μ.real {ω | p * n + ε * n ≤ ∑ i, X i ω} ≤
      (2 : ℝ) ^ ((n : ℝ) *
        ((p + ε) * Real.logb 2 (p / (p + ε)) +
         (1 - p - ε) * Real.logb 2 ((1 - p) / (1 - p - ε)))) := by
  let q : ℝ := p + ε
  have hopt := exp_chernoff_opt_eq (n := n) hp (by linarith : p < q) hpε
  set t : ℝ := Real.log ((q * (1 - p)) / (p * (1 - q)))
  have ht_pos : 0 < t := hopt.1
  have ht_nn : 0 ≤ t := le_of_lt ht_pos
  have hX_bound (i : Fin n) (ω : Ω) : ‖X i ω‖ ≤ 1 := by
    rcases h01 i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hX_int (i : Fin n) : Integrable (X i) μ :=
    Integrable.of_bound (h_meas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hX_bound i))
  have hmgf_single (i : Fin n) : mgf (X i) μ t = (1 - p) + p * Real.exp t := by
    have hfun : (fun ω ↦ Real.exp (t * X i ω)) = fun ω ↦ 1 + (Real.exp t - 1) * X i ω := by
      ext ω
      rcases h01 i ω with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [mgf, hfun, integral_add (integrable_const 1) ((hX_int i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean i]
    ring
  have hsum_eq : (∑ i ∈ Finset.univ, X i) = fun ω ↦ ∑ i : Fin n, X i ω := by
    ext ω; simp [Finset.sum_apply]
  have hmgf_sum : mgf (fun ω ↦ ∑ i : Fin n, X i ω) μ t = ((1 - p) + p * Real.exp t) ^ n := by
    rw [← hsum_eq, h_indep.mgf_sum h_meas Finset.univ]
    simp only [hmgf_single, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ h_meas i
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin n, X i ω)) μ := by
    refine Integrable.of_bound (measurable_const.mul hsum_meas).exp.aestronglyMeasurable
      (Real.exp (t * n)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht_nn)
    calc ∑ i : Fin n, X i ω ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by rcases h01 i ω with h0 | h1 <;> linarith
      _ = n := by simp
  have hmarkov :=
    measure_ge_le_exp_mul_mgf (X := fun ω ↦ ∑ i : Fin n, X i ω) (μ := μ)
      (q * n) ht_nn hexp_int
  have hset : {ω | p * n + ε * n ≤ ∑ i, X i ω} = {ω | q * n ≤ ∑ i, X i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, q]; constructor <;> intro h <;> linarith
  rw [hset]
  calc μ.real {ω | q * n ≤ ∑ i, X i ω}
      ≤ Real.exp (-t * (q * n)) * mgf (fun ω ↦ ∑ i : Fin n, X i ω) μ t := hmarkov
    _ = Real.exp (-t * (q * n)) * ((1 - p) + p * Real.exp t) ^ n := by rw [hmgf_sum]
    _ = (2 : ℝ) ^ ((n : ℝ) *
          ((p + ε) * Real.logb 2 (p / (p + ε)) +
           (1 - p - ε) * Real.logb 2 ((1 - p) / (1 - p - ε)))) := by
          simpa only [q, show 1 - (p + ε) = 1 - p - ε by ring] using hopt.2

/-- **Proposition 4 (Additive Chernoff bound, lower tail)** (`main.tex:1052-1055`):
for independent `{0, 1}`-valued measurable random variables `X₁, ..., Xₙ` with common mean `p`,
and `0 < p - ε`, `p < 1`, `ε > 0`,
`Pr[∑ Xᵢ ≤ p n - ε n] ≤ 2^{n ((p - ε) log₂(p/(p-ε)) + (1 - p + ε) log₂((1-p)/(1-p+ε)))}`. -/
theorem additive_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {p ε : ℝ} (hp1 : p < 1) (hε : 0 < ε) (hpε : 0 < p - ε)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = p) :
    μ.real {ω | ∑ i, X i ω ≤ p * n - ε * n} ≤
      (2 : ℝ) ^ ((n : ℝ) *
        ((p - ε) * Real.logb 2 (p / (p - ε)) +
         (1 - p + ε) * Real.logb 2 ((1 - p) / (1 - p + ε)))) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ 1 - X i ω
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hY_meas (i : Fin n) : Measurable (Y i) := measurable_const.sub (h_meas i)
  have hY_01 (i : Fin n) (ω : Ω) : Y i ω = 0 ∨ Y i ω = 1 := by
    rcases h01 i ω with h0 | h1
    · right; simp [Y, h0]
    · left; simp [Y, h1]
  have hX_int (i : Fin n) : Integrable (X i) μ :=
    Integrable.of_bound (h_meas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rcases h01 i ω with h0 | h1
      · simp [h0]
      · simp [h1])
  have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂μ = 1 - p := by
    change ∫ ω, (1 - X i ω) ∂μ = 1 - p
    rw [integral_sub (integrable_const 1) (hX_int i), integral_const, probReal_univ, one_smul,
      hmean i]
  have hset : {ω | ∑ i, X i ω ≤ p * n - ε * n} = {ω | (1 - p) * n + ε * n ≤ ∑ i, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hup := additive_chernoff_upper hY_indep hY_meas hY_01 (p := 1 - p) (ε := ε)
    (by linarith) hε (by linarith) hY_mean
  refine le_trans hup (le_of_eq ?_)
  congr 2
  have h2 : 1 - (1 - p) - ε = p - ε := by ring
  have h3 : 1 - (1 - p) = p := by ring
  rw [h2, h3]
  ring

/-- Discrete KL-divergence Chernoff upper-tail bound for a binomial sum, allowing any parameter
`0 ≤ p ≤ p₀ < F / R < 1` (including `p = 0`). -/
theorem binomial_upper_tail_le_of_le {R F : ℕ} (hR : 0 < R)
    {p p₀ : ℝ} (hp0 : 0 ≤ p) (hpp₀ : p ≤ p₀) (hp₀_pos : 0 < p₀)
    (hlam_gt : p₀ < (F : ℝ) / R) (hlam_lt : (F : ℝ) / R < 1) :
    ∑ j ∈ (Finset.range (R + 1)).filter (F ≤ ·),
        (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j) ≤
      (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 (p₀ / ((F : ℝ) / R)) +
         (1 - (F : ℝ) / R) * Real.logb 2 ((1 - p₀) / (1 - (F : ℝ) / R)))) := by
  set lam : ℝ := (F : ℝ) / R
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hopt := exp_chernoff_opt_eq (n := R) hp₀_pos hlam_gt hlam_lt
  set t : ℝ := Real.log ((lam * (1 - p₀)) / (p₀ * (1 - lam)))
  have ht_pos : 0 < t := hopt.1
  have h1p : 0 ≤ 1 - p := by linarith
  have hmgf_le : (1 - p) + p * Real.exp t ≤ (1 - p₀) + p₀ * Real.exp t := by
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht_pos.le
    nlinarith
  have hmgf_nn : 0 ≤ (1 - p) + p * Real.exp t := by positivity
  have hsum_exp :
      ∑ j ∈ Finset.range (R + 1),
          (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j) * Real.exp (t * j) =
        ((1 - p) + p * Real.exp t) ^ R := by
    have hcs := Cslib.sum_choose_mul_pow_mul_exp R p t
    have hmul := congrArg (fun x ↦ Real.exp (t * ((R : ℝ) * p)) * x) hcs
    have hlhs :
        Real.exp (t * ((R : ℝ) * p)) *
            ∑ j ∈ Finset.range (R + 1),
              (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j) *
                Real.exp (t * ((j : ℝ) - (R : ℝ) * p)) =
          ∑ j ∈ Finset.range (R + 1),
            (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j) * Real.exp (t * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hrhs :
        Real.exp (t * ((R : ℝ) * p)) *
            ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ R =
          ((1 - p) + p * Real.exp t) ^ R := by
      have hpow : Real.exp (t * ((R : ℝ) * p)) = (Real.exp (t * p)) ^ R := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, ← mul_pow]
      congr 1
      rw [mul_add, mul_left_comm, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      have h1 : t * p + -t * p = 0 := by ring
      have h2 : t * p + t * (1 - p) = t := by ring
      rw [h1, h2, Real.exp_zero, mul_one]
    linarith
  have htail_mul :
      Real.exp (t * F) *
          ∑ j ∈ (Finset.range (R + 1)).filter (F ≤ ·),
            (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j) ≤
        ((1 - p) + p * Real.exp t) ^ R := by
    rw [Finset.mul_sum, ← hsum_exp]
    refine le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (F ≤ ·) (Finset.range (R + 1)))
        fun j _ _ ↦ by positivity)
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hFj : (F : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_filter.mp hj).2
    rw [mul_comm (Real.exp (t * F))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hFj ht_pos.le)) (by positivity)
  have hF_eq : lam * (R : ℝ) = F := div_mul_cancel₀ (F : ℝ) (ne_of_gt hR_pos)
  calc ∑ j ∈ (Finset.range (R + 1)).filter (F ≤ ·),
          (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j)
      = Real.exp (-t * (lam * R)) *
          (Real.exp (t * F) *
            ∑ j ∈ (Finset.range (R + 1)).filter (F ≤ ·),
              (R.choose j : ℝ) * p ^ j * (1 - p) ^ (R - j)) := by
          rw [hF_eq, ← mul_assoc, ← Real.exp_add, show -t * (F : ℝ) + t * F = 0 by ring,
            Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t * (lam * R)) * ((1 - p) + p * Real.exp t) ^ R :=
          mul_le_mul_of_nonneg_left htail_mul (Real.exp_pos _).le
    _ ≤ Real.exp (-t * (lam * R)) * ((1 - p₀) + p₀ * Real.exp t) ^ R :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmgf_nn hmgf_le R) (Real.exp_pos _).le
    _ = (2 : ℝ) ^ ((R : ℝ) *
          (lam * Real.logb 2 (p₀ / lam) +
           (1 - lam) * Real.logb 2 ((1 - p₀) / (1 - lam)))) := hopt.2

end AdditiveChernoff

/-! ### Adaptive Loss-Tolerance Recursion, `Eq. (D2)`, and `Eq. (D3)` (`main.tex:1044-1067`) -/

section LossToleranceRecursion

/-- Dynamic-programming optimal cheating probability `P*(R, F)` for `R` sequential rounds with at
most `F` allowed aborts, given single-round winning bound `ω` (`main.tex:1044-1051`). -/
noncomputable def optimalCheatProb (ω : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | R + 1, 0 => ω * optimalCheatProb ω R 0
  | R + 1, F + 1 =>
      sSup { v : ℝ | ∃ l p : ℝ, l ∈ Set.Icc 0 1 ∧ p ∈ Set.Icc 0 1 ∧ (1 - l) * p ≤ ω ∧
        v = l * optimalCheatProb ω R F + (1 - l) * p * optimalCheatProb ω R (F + 1) }

@[simp] theorem optimalCheatProb_zero (ω : ℝ) (F : ℕ) : optimalCheatProb ω 0 F = 1 := by rfl

@[simp] theorem optimalCheatProb_succ_zero (ω : ℝ) (R : ℕ) :
    optimalCheatProb ω (R + 1) 0 = ω * optimalCheatProb ω R 0 := by rfl

/-- Core 2-case optimization step (`main.tex:1048-1051`): for `0 ≤ ω ≤ 1` and `0 ≤ P₁ ≤ P₂`,
maximizing `l · P₁ + (1 - l) · p · P₂` over `l, p ∈ [0, 1]` with `(1 - l) · p ≤ ω` yields
`(1 - ω) · P₁ + ω · P₂`, attained at `l = 1 - ω, p = 1`. -/
private theorem sSup_loss_step {ω P₁ P₂ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hP1 : 0 ≤ P₁) (hP12 : P₁ ≤ P₂) :
    sSup { v : ℝ | ∃ l p : ℝ, l ∈ Set.Icc 0 1 ∧ p ∈ Set.Icc 0 1 ∧ (1 - l) * p ≤ ω ∧
        v = l * P₁ + (1 - l) * p * P₂ } =
      (1 - ω) * P₁ + ω * P₂ := by
  have hP2 : 0 ≤ P₂ := le_trans hP1 hP12
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · refine ⟨(1 - ω) * P₁ + ω * P₂, 1 - ω, 1, ⟨by linarith, by linarith⟩, ⟨by norm_num, le_rfl⟩,
      by linarith, by ring⟩
  · rintro v ⟨l, p, ⟨hl0, hl1⟩, ⟨hp0, hp1⟩, hlpω, rfl⟩
    by_cases hcase : l ≤ 1 - ω
    · -- Case 1: `l ∈ [0, 1 - ω]`, bound `(1 - l) · p ≤ ω`.
      have h1 : (1 - l) * p * P₂ ≤ ω * P₂ := mul_le_mul_of_nonneg_right hlpω hP2
      have h2 : l * P₁ ≤ (1 - ω) * P₁ := mul_le_mul_of_nonneg_right hcase hP1
      linarith
    · -- Case 2: `l ∈ (1 - ω, 1]`, bound `(1 - l) · p ≤ 1 - l` and decrease in `l`.
      push Not at hcase
      have h1 : (1 - l) * p ≤ 1 - l := by nlinarith
      have h2 : (1 - l) * p * P₂ ≤ (1 - l) * P₂ := mul_le_mul_of_nonneg_right h1 hP2
      have h3 : l * P₁ + (1 - l) * P₂ ≤ (1 - ω) * P₁ + ω * P₂ := by nlinarith
      linarith
  · intro w hw
    exact ⟨(1 - ω) * P₁ + ω * P₂,
      ⟨1 - ω, 1, ⟨by linarith, by linarith⟩, ⟨by norm_num, le_rfl⟩, by linarith, by ring⟩, hw⟩

/-- Joint bounds, monotonicity in `F`, and exact Bellman identity for `optimalCheatProb`
(`main.tex:1046-1051`). -/
private theorem optimalCheatProb_props {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ∀ R F : ℕ,
      0 ≤ optimalCheatProb ω R F ∧
      optimalCheatProb ω R F ≤ 1 ∧
      optimalCheatProb ω R F ≤ optimalCheatProb ω R (F + 1) := by
  intro R
  induction R with
  | zero =>
      intro F
      simp only [optimalCheatProb_zero]
      exact ⟨zero_le_one, le_rfl, le_rfl⟩
  | succ R ih =>
      have hstep (F : ℕ) :
          optimalCheatProb ω (R + 1) (F + 1) =
            (1 - ω) * optimalCheatProb ω R F + ω * optimalCheatProb ω R (F + 1) :=
        sSup_loss_step hω0 hω1 (ih F).1 (ih F).2.2
      intro F
      cases F with
      | zero =>
          rw [optimalCheatProb_succ_zero, hstep 0]
          have h0 := ih 0
          have h1 := ih 1
          refine ⟨mul_nonneg hω0 h0.1, ?_, ?_⟩
          · nlinarith
          · have : ω * optimalCheatProb ω R 0 ≤ ω * optimalCheatProb ω R 1 :=
              mul_le_mul_of_nonneg_left h0.2.2 hω0
            nlinarith
      | succ F =>
          rw [hstep F, hstep (F + 1)]
          have hF := ih F
          have hF1 := ih (F + 1)
          have hF2 := ih (F + 2)
          refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem optimalCheatProb_nonneg {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (R F : ℕ) :
    0 ≤ optimalCheatProb ω R F :=
  (optimalCheatProb_props hω0 hω1 R F).1

theorem optimalCheatProb_le_one {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (R F : ℕ) :
    optimalCheatProb ω R F ≤ 1 :=
  (optimalCheatProb_props hω0 hω1 R F).2.1

theorem optimalCheatProb_mono_abort {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (R F : ℕ) :
    optimalCheatProb ω R F ≤ optimalCheatProb ω R (F + 1) :=
  (optimalCheatProb_props hω0 hω1 R F).2.2

/-- Exact Bellman recursion (`main.tex:1051`): the optimal cheating strategy at each round aborts
with probability `λ* = 1 - ω` and wins unconditionally when not aborting. -/
theorem optimalCheatProb_succ_succ {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (R F : ℕ) :
    optimalCheatProb ω (R + 1) (F + 1) =
      (1 - ω) * optimalCheatProb ω R F + ω * optimalCheatProb ω R (F + 1) :=
  sSup_loss_step hω0 hω1 (optimalCheatProb_nonneg hω0 hω1 R F)
    (optimalCheatProb_mono_abort hω0 hω1 R F)

/-- Exact closed form of `optimalCheatProb ω R F` as the lower binomial tail of `Bin(R, 1 - ω)`
(`main.tex:1051`). -/
theorem optimalCheatProb_eq_binomial_sum {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (R F : ℕ) :
    optimalCheatProb ω R F =
      ∑ j ∈ (Finset.range (R + 1)).filter (· ≤ F),
        (R.choose j : ℝ) * (1 - ω) ^ j * ω ^ (R - j) := by
  induction R generalizing F with
  | zero =>
      rw [optimalCheatProb_zero, show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one,
        Finset.filter_singleton]
      simp
  | succ R ih =>
      cases F with
      | zero =>
          rw [optimalCheatProb_succ_zero, ih 0]
          have hflt (m : ℕ) : (Finset.range (m + 1)).filter (· ≤ 0) = {0} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            omega
          rw [hflt R, hflt (R + 1)]
          simp only [Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, pow_zero,
            one_mul, Nat.sub_zero, pow_succ']
      | succ F =>
          rw [optimalCheatProb_succ_succ hω0 hω1 R F, ih F, ih (F + 1)]
          let term (n j : ℕ) : ℝ := (n.choose j : ℝ) * (1 - ω) ^ j * ω ^ (n - j)
          change (1 - ω) * (∑ j ∈ (Finset.range (R + 1)).filter (· ≤ F), term R j) +
              ω * (∑ j ∈ (Finset.range (R + 1)).filter (· ≤ F + 1), term R j) =
            ∑ j ∈ (Finset.range (R + 2)).filter (· ≤ F + 1), term (R + 1) j
          simp only [Finset.sum_filter]
          rw [Finset.sum_range_succ' (fun j ↦ if j ≤ F + 1 then term (R + 1) j else 0) (R + 1)]
          rw [Finset.sum_range_succ' (fun j ↦ if j ≤ F + 1 then term R j else 0) R]
          have h0_eq :
              (if 0 ≤ F + 1 then term (R + 1) 0 else 0) =
                ω * (if 0 ≤ F + 1 then term R 0 else 0) := by
            simp only [Nat.zero_le, ↓reduceIte, term, Nat.choose_zero_right, Nat.cast_one,
              pow_zero, one_mul, Nat.sub_zero, pow_succ']
          have hsplit (k : ℕ) :
              (if k + 1 ≤ F + 1 then term (R + 1) (k + 1) else 0) =
                (1 - ω) * (if k ≤ F then term R k else 0) +
                  ω * (if k < R then (if k + 1 ≤ F + 1 then term R (k + 1) else 0) else 0) := by
            by_cases hkF : k ≤ F
            · have hkF' : k + 1 ≤ F + 1 := Nat.succ_le_succ hkF
              simp only [hkF, hkF', ↓reduceIte, term, Nat.choose_succ_succ, Nat.cast_add,
                Nat.succ_sub_succ_eq_sub]
              by_cases hkR : k < R
              · simp only [hkR, ↓reduceIte]
                have hsub : R - k = (R - (k + 1)) + 1 := by omega
                rw [hsub, pow_succ (1 - ω) k, pow_succ ω (R - (k + 1))]
                ring
              · simp only [hkR, ↓reduceIte, mul_zero, add_zero]
                have hch0 : R.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                rw [hch0, Nat.cast_zero, add_zero, pow_succ (1 - ω) k]
                ring
            · have hkF' : ¬(k + 1 ≤ F + 1) := by omega
              simp only [hkF, hkF', ↓reduceIte, ite_self, mul_zero, add_zero]
          have hsum_R1 :
              ∑ k ∈ Finset.range (R + 1),
                (if k + 1 ≤ F + 1 then term (R + 1) (k + 1) else 0) =
              (1 - ω) * (∑ k ∈ Finset.range (R + 1), if k ≤ F then term R k else 0) +
                ω * (∑ k ∈ Finset.range R, if k + 1 ≤ F + 1 then term R (k + 1) else 0) := by
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            rw [Finset.sum_range_succ]
            simp only [lt_self_iff_false, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Finset.mem_range.mp hk, ↓reduceIte]
          rw [hsum_R1, h0_eq]
          ring

/-- **Equation (D2)** (`main.tex:1059-1062`), generalized to any `0 ≤ ω ≤ ω₀ < 1 - F / R`:
`P*(R, F) ≤ 2^{R (λ log₂((1 - ω₀) / λ) + (1 - λ) log₂(ω₀ / (1 - λ)))}` for `λ = F / R`. -/
theorem optimalCheatProb_le_eq_D2_of_le {R F : ℕ} (hR : 0 < R)
    {ω ω₀ : ℝ} (hω0 : 0 ≤ ω) (hωω₀ : ω ≤ ω₀) (hω₀_pos : 0 < ω₀)
    (hF_pos : 0 < F) (hlam_lt : (F : ℝ) / R < 1 - ω₀) :
    optimalCheatProb ω R F ≤
      (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 ((1 - ω₀) / ((F : ℝ) / R)) +
         (1 - (F : ℝ) / R) * Real.logb 2 (ω₀ / (1 - (F : ℝ) / R)))) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hF_real_pos : (0 : ℝ) < F := Nat.cast_pos.mpr hF_pos
  have hlam_pos : 0 < (F : ℝ) / R := div_pos hF_real_pos hR_pos
  have hω₀_lt1 : ω₀ < 1 := by linarith
  have hω1 : ω ≤ 1 := le_trans hωω₀ hω₀_lt1.le
  have hFR : F ≤ R := by
    have h1 : (F : ℝ) / R < 1 := by linarith
    have h2 : (F : ℝ) < R := (div_lt_one hR_pos).mp h1
    exact Nat.le_of_lt (Nat.cast_lt.mp h2)
  rw [optimalCheatProb_eq_binomial_sum hω0 hω1 R F]
  -- Reflect `j ↦ R - j` to reduce the lower tail of `Bin(R, 1 - ω)` to the upper tail.
  have hreflect :
      ∑ j ∈ (Finset.range (R + 1)).filter (· ≤ F),
          (R.choose j : ℝ) * (1 - ω) ^ j * ω ^ (R - j) =
        ∑ k ∈ (Finset.range (R + 1)).filter (R - F ≤ ·),
          (R.choose k : ℝ) * ω ^ k * (1 - ω) ^ (R - k) := by
    refine Finset.sum_nbij (fun j ↦ R - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨R - k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hsub : R - (R - j) = j := Nat.sub_sub_self hjR
      rw [Nat.choose_symm hjR, hsub]
      ring
  rw [hreflect]
  have hlam'_eq : ((R - F : ℕ) : ℝ) / R = 1 - (F : ℝ) / R := by
    rw [Nat.cast_sub hFR, sub_div, div_self (ne_of_gt hR_pos)]
  have hup := binomial_upper_tail_le_of_le (R := R) (F := R - F) hR hω0 hωω₀ hω₀_pos
    (by rw [hlam'_eq]; linarith) (by rw [hlam'_eq]; linarith)
  refine le_trans hup (le_of_eq ?_)
  congr 2
  rw [hlam'_eq]
  have h1 : 1 - (1 - (F : ℝ) / R) = (F : ℝ) / R := by ring
  rw [h1]
  ring

/-- **Equation (D2)** (`main.tex:1059-1062`): exact statement at
`ω = ω*(G^{\mathrm{rel}}_{\mathrm{Stern}})`. -/
theorem optimalCheatProb_le_eq_D2 {R F : ℕ} (hR : 0 < R)
    {ω : ℝ} (hω0 : 0 < ω) (hF_pos : 0 < F) (hlam_lt : (F : ℝ) / R < 1 - ω) :
    optimalCheatProb ω R F ≤
      (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 ((1 - ω) / ((F : ℝ) / R)) +
         (1 - (F : ℝ) / R) * Real.logb 2 (ω / (1 - (F : ℝ) / R)))) :=
  optimalCheatProb_le_eq_D2_of_le hR hω0.le le_rfl hω0 hF_pos hlam_lt

/-- Completeness error `CE(R, F, p_loss)` (`main.tex:1065-1066`): probability that strictly more
than `F` out of `R` independent rounds fail the space-time constraint under per-round loss
probability `p_loss`. -/
def completenessError (R F : ℕ) (pLoss : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (R + 1)).filter (F < ·),
    (R.choose j : ℝ) * pLoss ^ j * (1 - pLoss) ^ (R - j)

/-- **Equation (D3)** (`main.tex:1066`), generalized to any `0 ≤ pLoss ≤ p₀ < F / R < 1`
(including `pLoss = 0`). -/
theorem completenessError_le_eq_D3_of_le {R F : ℕ} (hR : 0 < R)
    {pLoss p₀ : ℝ} (hp0 : 0 ≤ pLoss) (hpp₀ : pLoss ≤ p₀) (hp₀_pos : 0 < p₀)
    (hlam_gt : p₀ < (F : ℝ) / R) (hlam_lt : (F : ℝ) / R < 1) :
    completenessError R F pLoss ≤
      (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 (p₀ / ((F : ℝ) / R)) +
         (1 - (F : ℝ) / R) * Real.logb 2 ((1 - p₀) / (1 - (F : ℝ) / R)))) := by
  have hp1 : pLoss ≤ 1 := by linarith
  have hsub :
      (Finset.range (R + 1)).filter (F < ·) ⊆ (Finset.range (R + 1)).filter (F ≤ ·) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, le_of_lt hj.2⟩
  have hle :
      completenessError R F pLoss ≤
        ∑ j ∈ (Finset.range (R + 1)).filter (F ≤ ·),
          (R.choose j : ℝ) * pLoss ^ j * (1 - pLoss) ^ (R - j) := by
    rw [completenessError]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_
    have : 0 ≤ 1 - pLoss := by linarith
    positivity
  exact le_trans hle (binomial_upper_tail_le_of_le hR hp0 hpp₀ hp₀_pos hlam_gt hlam_lt)

/-- **Equation (D3)** (`main.tex:1066`): exact statement at `0 < pLoss < F / R < 1`. -/
theorem completenessError_le_eq_D3 {R F : ℕ} (hR : 0 < R)
    {pLoss : ℝ} (hp0 : 0 < pLoss) (hlam_gt : pLoss < (F : ℝ) / R) (hlam_lt : (F : ℝ) / R < 1) :
    completenessError R F pLoss ≤
      (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 (pLoss / ((F : ℝ) / R)) +
         (1 - (F : ℝ) / R) * Real.logb 2 ((1 - pLoss) / (1 - (F : ℝ) / R)))) :=
  completenessError_le_eq_D3_of_le hR hp0.le le_rfl hp0 hlam_gt hlam_lt

end LossToleranceRecursion

/-! ### Exact Numerical Bounds and `Theorem 2` (`main.tex:663-665`, `688-692`) -/

section ConcreteTheoremTwo

/-- Elementary lower bound `2 u ≤ log ((1 + u) / (1 - u))` for `0 ≤ u < 1`. -/
private theorem two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv (x : ℝ) (hx0 : -1 < x) (hx1 : x < 1) :
      HasDerivAt f (2 * x ^ 2 / (1 - x ^ 2)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
      exact hs.log (by linarith)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hcomb := (h1.sub h2).sub h3
    convert hcomb using 1
    have h1x : 1 + x ≠ 0 := by linarith
    have h1mx : 1 - x ≠ 0 := by linarith
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1x, h1mx, hsq]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · intro x hx
      have hd := hderiv x (by linarith [hx.1]) (by linarith [hx.2])
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := hderiv x (by linarith [hx.1]) (by linarith [hx.2])
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : 0 ≤ f u := by
    rw [← hf0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  simp only [f] at hfu
  linarith

/-- Elementary upper bound `log ((1 + u) / (1 - u)) ≤ 2 (u + u³ / 3 + u⁵ / (5 (1 - u²)))`
for `0 ≤ u < 1`. -/
private theorem log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  let c : ℝ := (1 - u ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by nlinarith)
  let g : ℝ → ℝ := fun x ↦
    2 * (x + x ^ 3 / 3 + c * x ^ 5 / 5) - (Real.log (1 + x) - Real.log (1 - x))
  have hderiv (x : ℝ) (hx0 : -1 < x) (hx1 : x < 1) :
      HasDerivAt g (2 * x ^ 4 * (c - (1 - x ^ 2)⁻¹)) x := by
    have hp1 : HasDerivAt (fun x : ℝ ↦ x) 1 x := hasDerivAt_id x
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      convert h using 1; ring
    have hp5 : HasDerivAt (fun x : ℝ ↦ c * x ^ 5 / 5) (c * x ^ 4) x := by
      have h := ((hasDerivAt_pow 5 x).const_mul c).div_const (5 : ℝ)
      convert h using 1; ring
    have hpoly : HasDerivAt (fun x ↦ 2 * (x + x ^ 3 / 3 + c * x ^ 5 / 5))
        (2 * (1 + x ^ 2 + c * x ^ 4)) x :=
      ((hp1.add hp3).add hp5).const_mul 2
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
      exact hs.log (by linarith)
    convert hpoly.sub (h1.sub h2) using 1
    have h1x : 1 + x ≠ 0 := by linarith
    have h1mx : 1 - x ≠ 0 := by linarith
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1x, h1mx, hsq]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := hderiv x (by linarith [hx.1]) (by linarith [hx.2])
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      have h1u : 0 < 1 - u ^ 2 := by nlinarith
      have h1x : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hinv : (1 - x ^ 2)⁻¹ ≤ c := inv_anti₀ h1u h1x
      have hdiff : 0 ≤ c - (1 - x ^ 2)⁻¹ := sub_nonneg.mpr hinv
      positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    rw [← hg0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  have hterm : c * u ^ 5 / 5 = u ^ 5 / (5 * (1 - u ^ 2)) := by
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
    simp only [c]
    field_simp [h1u]
  simp only [g, hterm] at hgu
  linarith

/-- Elementary Stirling-trapezoid upper bound `log (n!) ≤ (n + 1 / 2) log n - n + 1` for `n ≥ 1`. -/
private theorem log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log n - n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          set a : ℕ := m + 1
          have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le m)
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have hstep : 1 ≤ ((a : ℝ) + 1 / 2) * Real.log (((a : ℝ) + 1) / a) := by
            let u : ℝ := (2 * (a : ℝ) + 1)⁻¹
            have hu0 : 0 ≤ u := by positivity
            have hu1 : u < 1 := by
              rw [inv_lt_one_iff₀]; right; linarith
            have hfrac : (1 + u) / (1 - u) = ((a : ℝ) + 1) / a := by
              have hne : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
              simp only [u]
              field_simp [hne, ne_of_gt ha_pos]
              ring
            have hlb := two_mul_le_log_one_add_div_one_sub hu0 hu1
            rw [hfrac] at hlb
            have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1 / 2)
            have hid : ((a : ℝ) + 1 / 2) * (2 * u) = 1 := by
              have hne : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
              simp only [u]
              field_simp [hne]
            linarith
          have hlog_div : Real.log (((a : ℝ) + 1) / a) = Real.log ((a : ℝ) + 1) - Real.log a :=
            Real.log_div (by linarith) (ne_of_gt ha_pos)
          have hfac : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hlog_fac :
              Real.log ((a + 1).factorial : ℝ) =
                Real.log ((a : ℝ) + 1) + Real.log (a.factorial : ℝ) := by
            rw [hfac, Real.log_mul (by linarith) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))]
          have hih := ih ha1
          rw [hlog_div] at hstep
          change Real.log ((a + 1).factorial : ℝ) ≤
            (((a + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((a + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) + 1
          rw [Nat.cast_add, Nat.cast_one, hlog_fac]
          linarith

/-- Exact integer bound `1704! · 2^{7368} ≤ 2^{23209} - 1` certifying that
`(1704! · 2^{4 · 1704} / (2^{23209} - 1))^{1/4} ≤ 2^{-138}` (`main.tex:664`). -/
theorem concrete_1704_factorial_bound :
    (1704).factorial * 2 ^ 7368 ≤ 2 ^ 23209 - 1 := by
  suffices hlt : (1704).factorial * 2 ^ 7368 < 2 ^ 23209 by omega
  have hreal : ((1704).factorial : ℝ) * (2 : ℝ) ^ (7368 : ℕ) < (2 : ℝ) ^ (23209 : ℕ) := by
    have hlog2_ub : Real.log 2 ≤ 2 * ((1 / 3 : ℝ) + (1 / 3) ^ 3 / 3 +
        (1 / 3) ^ 5 / (5 * (1 - (1 / 3) ^ 2))) := by
      have h := log_one_add_div_one_sub_le (u := 1 / 3) (by norm_num) (by norm_num)
      have hfrac : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
      rwa [hfrac] at h
    have hlogr_ub : Real.log (213 / 128 : ℝ) ≤ 2 * ((85 / 341 : ℝ) + (85 / 341) ^ 3 / 3 +
        (85 / 341) ^ 5 / (5 * (1 - (85 / 341) ^ 2))) := by
      have h := log_one_add_div_one_sub_le (u := 85 / 341) (by norm_num) (by norm_num)
      have hfrac : (1 + (85 / 341 : ℝ)) / (1 - 85 / 341) = 213 / 128 := by norm_num
      rwa [hfrac] at h
    have hlog1704 : Real.log (1704 : ℝ) = 10 * Real.log 2 + Real.log (213 / 128 : ℝ) := by
      have h1 : (1704 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * (213 / 128 : ℝ) := by norm_num
      rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      norm_num
    have hfac_log := log_factorial_le (n := 1704) (by omega)
    have hnum : (1704.5 : ℝ) * Real.log (213 / 128 : ℝ) + 1204 * Real.log 2 < 1703 := by
      nlinarith
    have hlog_lt :
        Real.log (((1704).factorial : ℝ) * (2 : ℝ) ^ (7368 : ℕ)) <
          Real.log ((2 : ℝ) ^ (23209 : ℕ)) := by
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 1704)) (by positivity),
        Real.log_pow, Real.log_pow]
      norm_num at hfac_log ⊢
      rw [hlog1704] at hfac_log
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  exact_mod_cast hreal

/-- Single-round soundness additive error at `n = 1704, Q ≥ 2^{23209} - 1` (`main.tex:664`):
`(1704! · 2^{4 · 1704} / Q)^{1/4} ≤ 2^{-138}`. -/
theorem concrete_single_round_soundness_error {Q : ℕ} (hQ : 2 ^ 23209 - 1 ≤ Q) :
    (((1704).factorial * 2 ^ (4 * 1704) : ℝ) / (Q : ℝ)) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-138 : ℤ) := by
  have hbound_nat : (1704).factorial * 2 ^ 7368 ≤ Q :=
    le_trans concrete_1704_factorial_bound hQ
  have hbound_real : ((1704).factorial : ℝ) * (2 : ℝ) ^ (7368 : ℕ) ≤ Q := by
    exact_mod_cast hbound_nat
  have hQ_pos : (0 : ℝ) < Q := by
    have hpos : (0 : ℝ) < ((1704).factorial : ℝ) * (2 : ℝ) ^ (7368 : ℕ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos 1704)) (by positivity)
    exact lt_of_lt_of_le hpos hbound_real
  have hdiv_le :
      ((1704).factorial * 2 ^ (4 * 1704) : ℝ) / (Q : ℝ) ≤ ((2 : ℝ) ^ (-138 : ℤ)) ^ (4 : ℕ) := by
    rw [show (-138 : ℤ) = -((138 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
      div_le_iff₀ hQ_pos]
    have hpow : (2 : ℝ) ^ (4 * 1704) * (2 : ℝ) ^ (138 * 4) = (2 : ℝ) ^ (7368 : ℕ) := by
      rw [← pow_add]
    calc ((1704).factorial * (2 : ℝ) ^ (4 * 1704))
        = ((1704).factorial * (2 : ℝ) ^ (7368 : ℕ)) * ((2 : ℝ) ^ (138 * 4))⁻¹ := by
            rw [← hpow, mul_assoc, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (Q : ℝ) * ((2 : ℝ) ^ (138 * 4))⁻¹ :=
            mul_le_mul_of_nonneg_right hbound_real (by positivity)
      _ = ((2 : ℝ) ^ (138 * 4))⁻¹ * Q := mul_comm _ _
  calc (((1704).factorial * 2 ^ (4 * 1704) : ℝ) / (Q : ℝ)) ^ (1 / 4 : ℝ)
      ≤ (((2 : ℝ) ^ (-138 : ℤ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
    _ = (2 : ℝ) ^ (-138 : ℤ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num

/-- Helper rewriting `2 ^ (R * (a * logb 2 u + b * logb 2 v))` as `u ^ (R * a) * v ^ (R * b)`
when `R * a` and `R * b` are natural numbers. -/
private theorem two_rpow_kl_eq_pow_mul_pow {R F : ℕ} (hR : 0 < R) (hFR : F ≤ R)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (2 : ℝ) ^ ((R : ℝ) *
        (((F : ℝ) / R) * Real.logb 2 u + (1 - (F : ℝ) / R) * Real.logb 2 v)) =
      u ^ F * v ^ (R - F) := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hR)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlogb_mul (x : ℝ) : Real.log 2 * Real.logb 2 x = Real.log x := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_ne]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp :
      Real.log 2 * ((R : ℝ) *
          (((F : ℝ) / R) * Real.logb 2 u + (1 - (F : ℝ) / R) * Real.logb 2 v)) =
        (F : ℝ) * Real.log u + ((R - F : ℕ) : ℝ) * Real.log v := by
    have hRF : (R : ℝ) * (1 - (F : ℝ) / R) = ((R - F : ℕ) : ℝ) := by
      rw [Nat.cast_sub hFR]; field_simp [hR_ne]
    have hF' : (R : ℝ) * ((F : ℝ) / R) = F := mul_div_cancel₀ (F : ℝ) hR_ne
    calc Real.log 2 * ((R : ℝ) *
            (((F : ℝ) / R) * Real.logb 2 u + (1 - (F : ℝ) / R) * Real.logb 2 v))
        = ((R : ℝ) * ((F : ℝ) / R)) * (Real.log 2 * Real.logb 2 u) +
          ((R : ℝ) * (1 - (F : ℝ) / R)) * (Real.log 2 * Real.logb 2 v) := by ring
      _ = (F : ℝ) * Real.log u + ((R - F : ℕ) : ℝ) * Real.log v := by
          rw [hF', hRF, hlogb_mul, hlogb_mul]
  rw [hexp, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hu, Real.exp_log hv]

/-- Full-scheme quantum soundness bound for `Theorem 2` (`main.tex:688-691`):
with `R = 340`, `F = 22`, and `0 ≤ ω ≤ 2 / 3 + 2^{-138}`, we have `P*(340, 22) ≤ 2^{-103}`. -/
theorem concrete_optimalCheatProb_le {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ω ≤ 2 / 3 + (2 : ℝ) ^ (-138 : ℤ)) :
    optimalCheatProb ω 340 22 ≤ (2 : ℝ) ^ (-103 : ℤ) := by
  let ω₀ : ℝ := 2 / 3 + 1 / 10 ^ 6
  have h2_138 : (2 : ℝ) ^ (-138 : ℤ) ≤ 1 / 10 ^ 6 := by
    rw [zpow_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (138 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hωω₀ : ω ≤ ω₀ := le_trans hω (by linarith)
  have hD2 := optimalCheatProb_le_eq_D2_of_le (R := 340) (F := 22) (by omega)
    hω0 hωω₀ (by norm_num [ω₀]) (by omega) (by norm_num [ω₀])
  rw [two_rpow_kl_eq_pow_mul_pow (by omega) (by omega) (by norm_num [ω₀]) (by norm_num [ω₀])] at hD2
  simp only [Nat.cast_ofNat] at hD2
  refine le_trans hD2 ?_
  have hhalf :
      (((1 - ω₀) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        (ω₀ / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ≤ 11 / (2 : ℝ) ^ (55 : ℕ) := by
    norm_num [ω₀]
  have hhalf_nn :
      0 ≤ ((1 - ω₀) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        (ω₀ / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ) := by
    norm_num [ω₀]
  have hsq :
      ((1 - ω₀) / ((22 : ℝ) / 340)) ^ (22 : ℕ) *
        (ω₀ / (1 - (22 : ℝ) / 340)) ^ (340 - 22) =
      (((1 - ω₀) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        (ω₀ / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ^ (2 : ℕ) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hsq]
  calc (((1 - ω₀) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
          (ω₀ / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ^ (2 : ℕ)
      ≤ (11 / (2 : ℝ) ^ (55 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ hhalf_nn hhalf 2
    _ ≤ (2 : ℝ) ^ (-103 : ℤ) := by norm_num

/-- Full-scheme completeness error bound for `Theorem 2` (`main.tex:688-691`):
with `R = 340`, `F = 22`, and `0 ≤ p_loss ≤ 1 / 1000`, we have `CE(340, 22, p_loss) ≤ 2^{-102}`. -/
theorem concrete_completenessError_le {pLoss : ℝ} (hp0 : 0 ≤ pLoss) (hp1 : pLoss ≤ 1 / 1000) :
    completenessError 340 22 pLoss ≤ (2 : ℝ) ^ (-102 : ℤ) := by
  have hD3 := completenessError_le_eq_D3_of_le (R := 340) (F := 22) (by omega)
    hp0 hp1 (by norm_num) (by norm_num) (by norm_num)
  rw [two_rpow_kl_eq_pow_mul_pow (by omega) (by omega) (by norm_num) (by norm_num)] at hD3
  simp only [Nat.cast_ofNat] at hD3
  refine le_trans hD3 ?_
  have hhalf :
      (((1 / 1000 : ℝ) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        ((1 - 1 / 1000 : ℝ) / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ≤ 1 / (2 : ℝ) ^ (51 : ℕ) := by
    norm_num
  have hhalf_nn :
      0 ≤ ((1 / 1000 : ℝ) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        ((1 - 1 / 1000 : ℝ) / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ) := by
    norm_num
  have hsq :
      ((1 / 1000 : ℝ) / ((22 : ℝ) / 340)) ^ (22 : ℕ) *
        ((1 - 1 / 1000 : ℝ) / (1 - (22 : ℝ) / 340)) ^ (340 - 22) =
      (((1 / 1000 : ℝ) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
        ((1 - 1 / 1000 : ℝ) / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ^ (2 : ℕ) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hsq]
  calc (((1 / 1000 : ℝ) / ((22 : ℝ) / 340)) ^ (11 : ℕ) *
          ((1 - 1 / 1000 : ℝ) / (1 - (22 : ℝ) / 340)) ^ (159 : ℕ)) ^ (2 : ℕ)
      ≤ (1 / (2 : ℝ) ^ (51 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ hhalf_nn hhalf 2
    _ = (2 : ℝ) ^ (-102 : ℤ) := by norm_num

/-- **Theorem 2 (`main.tex:663-665`, `688-692`)**: for the concrete 100-bit security parameter set
`n = 1704`, `k = 769`, `w = 216`, `R = 340`, `F = 22`, any finite field `F` of size
`Q ≥ 2^{23209} - 1` (in particular the Mersenne prime field `𝔽_{2^{23209} - 1}`), and per-round
loss probability `p_loss ≤ 1 / 1000`:
1. **Completeness error**: `CE(340, 22, p_loss) ≤ 2^{-102}` (and the lossless 1-round game has
   honest winning probability `1` on Yes instances).
2. **Soundness**: on any No instance, the single-round entangled value satisfies
   `ω*(G^{\mathrm{rel}}_{\mathrm{Stern}}) ≤ 2 / 3 + 2^{-138}`, and the full `340`-round
   loss-tolerant cheating probability satisfies `P*(340, 22) ≤ 2^{-103}`.
3. **Perfect zero-knowledge**: on any Yes instance, the `340`-round sequential transcript
   distribution is identical to the simulator's distribution. -/
theorem theorem_two {F : Type*} [Field F] [Fintype F]
    (hQ : 2 ^ 23209 - 1 ≤ Fintype.card F)
    (H : Matrix (Fin (1704 - 769)) (Fin 1704) (ZMod 2))
    (s : Fin (1704 - 769) → ZMod 2)
    (enc₁ : SternFirstVal 1704 769 ↪ F) (encVec : (Fin 1704 → ZMod 2) ↪ F)
    {pLoss : ℝ} (hp0 : 0 ≤ pLoss) (hp1 : pLoss ≤ 1 / 1000) :
    completenessError 340 22 pLoss ≤ (2 : ℝ) ^ (-102 : ℤ) ∧
    (∀ e, IsSDSolution H s 216 e →
        ∀ (σ : Equiv.Perm (Fin 1704)) (t : Fin 1704 → ZMod 2) (a : Fin 3 → F),
          (sternRelGame H s 216 enc₁ encVec).winProb
            (honestAlice enc₁ encVec H e σ t a) (honestBob enc₁ encVec H e σ t a) = 1) ∧
    (IsSDNoInstance H s 216 →
        (sternRelGame H s 216 enc₁ encVec).quantumValue ≤ 2 / 3 + (2 : ℝ) ^ (-138 : ℤ) ∧
        optimalCheatProb (sternRelGame H s 216 enc₁ encVec).quantumValue 340 22 ≤
          (2 : ℝ) ^ (-103 : ℤ)) ∧
    (∀ e (he : IsSDSolution H s 216 e) (Bs : Fin 340 → Fin 3 → F) (cs : Fin 340 → Challenge),
        honestSequentialTranscript 340 enc₁ encVec H e Bs cs =
          simSequentialTranscript 340 enc₁ encVec H s 216 he.weight_le Bs cs) := by
  refine ⟨concrete_completenessError_le hp0 hp1,
    fun _ he σ t a ↦ sternRelGame_honest_winProb he enc₁ encVec σ t a,
    fun hNo ↦ ?_,
    fun _ he Bs cs ↦ perfect_zero_knowledge_sequential 340 he enc₁ encVec Bs cs⟩
  have h1 := theorem_GRS hNo enc₁ encVec
  have herr := concrete_single_round_soundness_error hQ
  have hval_le :
      (sternRelGame H s 216 enc₁ encVec).quantumValue ≤ 2 / 3 + (2 : ℝ) ^ (-138 : ℤ) :=
    le_trans h1 (by linarith)
  have hval_nn : 0 ≤ (sternRelGame H s 216 enc₁ encVec).quantumValue := by
    have h23 := two_thirds_le_sternRelGame_quantumValue H s (w := 216) (by omega) enc₁ encVec
    linarith
  exact ⟨hval_le, concrete_optimalCheatProb_le hval_nn hval_le⟩

end ConcreteTheoremTwo

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

theorem natPrime_53 : Nat.Prime 53 := by norm_num

theorem natPrime_1990657 : Nat.Prime 1990657 := by norm_num

/-- Unconditional non-degenerate Yes-instance witness for `SD(3, 1, 2)` over `𝔽₅₃`:
a nonzero full-row-rank `2 × 3` binary parity-check matrix `H`, nonzero syndrome `s`, weight-`2`
witness `e`, and concrete field `ZMod 53` jointly satisfy every hypothesis of the Yes branch of
`theorem_one`, achieving honest winning probability `1` and exact zero-knowledge. -/
theorem witness_yes_instance_nonvacuous :
    let H : Matrix (Fin (3 - 1)) (Fin 3) (ZMod 2) := ![![1, 0, 1], ![0, 1, 1]]
    let s : Fin (3 - 1) → ZMod 2 := ![1, 1]
    let e : Fin 3 → ZMod 2 := ![1, 1, 0]
    have : Fact (Nat.Prime 53) := ⟨natPrime_53⟩
    H ≠ 0 ∧ s ≠ 0 ∧ IsSDSolution H s 2 e ∧
    ∃ (enc₁ : SternFirstVal 3 1 ↪ ZMod 53) (encVec : (Fin 3 → ZMod 2) ↪ ZMod 53),
      (∀ σ t a,
        (sternRelGame H s 2 enc₁ encVec).winProb
          (honestAlice enc₁ encVec H e σ t a) (honestBob enc₁ encVec H e σ t a) = 1) ∧
      (∀ B c,
        honestTranscript enc₁ encVec H e B c =
          simTranscript enc₁ encVec H s 2 (by decide : 2 ≤ 3) B c) := by
  let H : Matrix (Fin (3 - 1)) (Fin 3) (ZMod 2) := ![![1, 0, 1], ![0, 1, 1]]
  let s : Fin (3 - 1) → ZMod 2 := ![1, 1]
  let e : Fin 3 → ZMod 2 := ![1, 1, 0]
  have : Fact (Nat.Prime 53) := ⟨natPrime_53⟩
  have hH : H ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00; decide
  have hs : s ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  have he : IsSDSolution H s 2 e := by
    rw [isSDSolution_iff]
    refine ⟨?_, ?_⟩
    · rw [Cslib.Code.syndrome_eq]
      ext i; fin_cases i <;> decide
    · decide
  have hcard1 : Fintype.card (SternFirstVal 3 1) ≤ Fintype.card (ZMod 53) := by
    rw [card_sternFirstVal, ZMod.card]; norm_num
  have hcard2 : 2 ^ 3 ≤ Fintype.card (ZMod 53) := by
    rw [ZMod.card]; norm_num
  obtain ⟨⟨enc₁⟩, ⟨encVec⟩⟩ :=
    exists_stern_embeddings (n := 3) (k := 1) (F := ZMod 53) hcard1 hcard2
  refine ⟨hH, hs, he, enc₁, encVec,
    fun σ t a ↦ sternRelGame_honest_winProb he enc₁ encVec σ t a,
    fun B c ↦ perfect_zero_knowledge_one_round he enc₁ encVec B c⟩

/-- Unconditional non-degenerate No-instance witness for `SD(3, 1, 2)` over the prime field
`𝔽_{1990657}`: a nonzero full-row-rank `2 × 3` binary parity-check matrix `H` and nonzero syndrome
`s` admit no weight-`2` solution, jointly satisfying every hypothesis of `theorem_GRS` and yielding
a strictly nontrivial entangled value bound `2 / 3 ≤ ω* < 1`. -/
theorem witness_no_instance_nonvacuous :
    let H : Matrix (Fin (3 - 1)) (Fin 3) (ZMod 2) := ![![1, 1, 1], ![0, 0, 1]]
    let s : Fin (3 - 1) → ZMod 2 := ![1, 0]
    have : Fact (Nat.Prime 1990657) := ⟨natPrime_1990657⟩
    H ≠ 0 ∧ s ≠ 0 ∧ IsSDNoInstance H s 2 ∧
    ∃ (enc₁ : SternFirstVal 3 1 ↪ ZMod 1990657) (encVec : (Fin 3 → ZMod 2) ↪ ZMod 1990657),
      (2 / 3 : ℝ) ≤ (sternRelGame H s 2 enc₁ encVec).quantumValue ∧
      (sternRelGame H s 2 enc₁ encVec).quantumValue < 1 := by
  let H : Matrix (Fin (3 - 1)) (Fin 3) (ZMod 2) := ![![1, 1, 1], ![0, 0, 1]]
  let s : Fin (3 - 1) → ZMod 2 := ![1, 0]
  have : Fact (Nat.Prime 1990657) := ⟨natPrime_1990657⟩
  have hH : H ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00; decide
  have hs : s ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  have hNo : IsSDNoInstance H s 2 := by
    rw [isSDNoInstance_iff]
    intro e he
    rw [isSDSolution_iff] at he
    rcases he with ⟨hsyn, hw⟩
    rw [Cslib.Code.syndrome_eq] at hsyn
    have hrow0 := congrFun hsyn 0
    have hrow1 := congrFun hsyn 1
    have hbit (x : ZMod 2) : x = 0 ∨ x = 1 := by
      fin_cases x
      · left; rfl
      · right; rfl
    rcases hbit (e 0) with h0 | h0 <;> rcases hbit (e 1) with h1 | h1 <;>
      rcases hbit (e 2) with h2 | h2 <;>
    · have heq : e = ![e 0, e 1, e 2] := by
        ext i; fin_cases i <;> rfl
      rw [heq, h0, h1, h2] at hrow0 hrow1 hw
      revert hrow0 hrow1 hw; decide
  have hcard1 : Fintype.card (SternFirstVal 3 1) ≤ Fintype.card (ZMod 1990657) := by
    rw [card_sternFirstVal, ZMod.card]; norm_num
  have hcard2 : 2 ^ 3 ≤ Fintype.card (ZMod 1990657) := by
    rw [ZMod.card]; norm_num
  obtain ⟨⟨enc₁⟩, ⟨encVec⟩⟩ :=
    exists_stern_embeddings (n := 3) (k := 1) (F := ZMod 1990657) hcard1 hcard2
  refine ⟨hH, hs, hNo, enc₁, encVec,
    two_thirds_le_sternRelGame_quantumValue H s (by omega) enc₁ encVec, ?_⟩
  have hGRS := theorem_GRS hNo enc₁ encVec
  have hcard : (Fintype.card (ZMod 1990657) : ℝ) = 1990657 := by rw [ZMod.card]; norm_num
  rw [hcard] at hGRS
  have herr_lt : (((3).factorial * 2 ^ (4 * 3) : ℝ) / 1990657) ^ (1 / 4 : ℝ) < 1 / 3 := by
    have hlt4 : ((3).factorial * 2 ^ (4 * 3) : ℝ) / 1990657 < (1 / 3 : ℝ) ^ (4 : ℕ) := by
      norm_num [Nat.factorial]
    calc (((3).factorial * 2 ^ (4 * 3) : ℝ) / 1990657) ^ (1 / 4 : ℝ)
        < ((1 / 3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hlt4 (by norm_num)
      _ = 1 / 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2112_01386
