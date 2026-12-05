module

/- Source paper attribution (adapted work):
Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park,
"Multi-Lah numbers and multi-Stirling numbers of the first kind", arXiv:2106.10917 (2021-06-21),
https://arxiv.org/abs/2106.10917. Copyright (c) 2021 the authors.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2106_10917.MultiLog
public import Papers.arxiv_2106_10917.Preliminaries

/-!
# Multi-Stirling Numbers of the First Kind and Multi-Bernoulli Numbers

Formal and analytic theory of the multi-Stirling numbers of the first kind $S_1^{(k)}(n, |k|)$
and multi-Bernoulli numbers $B_m^{(k)}$ for `arXiv:2106.10917` (D. S. Kim, H. K. Kim, T. Kim,
H. Lee, S. Park), scoped inside `Papers.arxiv_2106_10917` and built on canonical `PaperLib`
carriers (`MultiLogarithm.multiLogCoeff`, `MultiLogarithm.multiStirlingFirst`,
`PowerSeries.multiLog`, `higherOrderBernoulli`, `PowerSeries.higherOrderBernoulli`).

## Main declarations

- Multi-Stirling recalls and analytic EGFs (Eqs. (10), (16), Lemma 1):
  `multiStirlingFirst_replicate_one`, `multiStirlingFirst_replicate_one_eq_signed`,
  `multiStirlingFirst_nonneg`, `multiLog_eq_mk_multiStirlingFirst`,
  `hasSum_multiStirlingFirst_div_factorial_complex`,
  `hasSum_multiStirlingFirst_div_factorial_add_complex`,
  `hasSum_multiStirlingFirst_div_factorial_real`,
  `hasSum_multiStirlingFirst_div_factorial_add_real`.
- Formal and rational multi-Bernoulli series and numbers (Eq. (9) and all-ones specialization):
  `multiBernoulliSeries`, `multiBernoulliSeries_def`, `map_multiBernoulliSeries`,
  `multiBernoulliSeries_nil`, `constantCoeff_multiBernoulliSeries`,
  `oneSubExpNeg_pow_mul_multiBernoulliSeries`, `subst_oneSubExpNeg_multiLog_replicate_one`,
  `multiBernoulliSeries_replicate_one`, `multiBernoulli`, `multiBernoulli_def`,
  `multiBernoulli_nil`, `multiBernoulli_zero_right`, `multiBernoulli_replicate_one`,
  `coeff_multiBernoulliSeries`, `multiBernoulliSeries_eq_mk`.
- Analytic Eq. (9) on $\lVert t \rVert < \log 2$ and $\lvert t \rvert < \log 2$:
  `hasSum_subst_oneSubExpNeg_multiLogC`, `hasSum_multiBernoulli_div_factorial_tsum_complex`,
  `hasSum_multiBernoulli_div_factorial_complex`,
  `hasSum_multiBernoulli_div_factorial_complex_of_ne_zero`,
  `hasSum_multiBernoulli_div_factorial_real`,
  `hasSum_multiBernoulli_div_factorial_real_of_ne_zero`.
- Concrete witness: `exists_multiBernoulli_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10917

open Finset PaperLib
open scoped PowerSeries NNReal ENNReal

/-! ### Multi-Stirling numbers of the first kind (Eqs. (10), (16), Lemma 1) -/

/-- All-ones specialization $S_1^{(1, \dots, 1)}(n, r) = \genfrac{[}{]}{0pt}{}{n}{r}$ to unsigned
Stirling numbers of the first kind. -/
theorem multiStirlingFirst_replicate_one (n r : ℕ) :
    MultiLogarithm.multiStirlingFirst (List.replicate r 1) n = (Nat.stirlingFirst n r : ℚ) :=
  MultiLogarithm.multiStirlingFirst_replicate_one r n

/-- All-ones specialization $S_1^{(1, \dots, 1)}(n, r) = (-1)^{n - r} s(n, r)$ to signed
Stirling numbers of the first kind. -/
theorem multiStirlingFirst_replicate_one_eq_signed (n r : ℕ) :
    MultiLogarithm.multiStirlingFirst (List.replicate r 1) n =
      (-1 : ℚ) ^ (n - r) * (Nat.signedStirlingFirst n r : ℚ) := by
  rw [MultiLogarithm.multiStirlingFirst_replicate_one_eq_signed]
  push_cast
  rfl

/-- Nonnegativity of `MultiLogarithm.multiStirlingFirst k n` for all $k$ and $n$. -/
theorem multiStirlingFirst_nonneg (k : List ℤ) (n : ℕ) :
    0 ≤ MultiLogarithm.multiStirlingFirst k n := by
  rw [MultiLogarithm.multiStirlingFirst_def]
  exact mul_nonneg (Nat.cast_nonneg _) (multiLogCoeff_nonneg k n)

/-- Formal exponential generating series representation
$\mathrm{Li}_k(X) = \sum_{n=0}^{\infty} S_1^{(k)}(n, |k|) \frac{X^n}{n!}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem multiLog_eq_mk_multiStirlingFirst (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    PowerSeries.multiLog R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (MultiLogarithm.multiStirlingFirst k n / (n.factorial : ℚ)) := by
  ext n
  rw [PowerSeries.coeff_multiLog_eq_multiStirlingFirst, PowerSeries.coeff_mk]

/-- Convergent complex exponential generating series for multi-Stirling numbers of the first kind
on $\lVert t \rVert < 1$:
$\sum_{n=0}^{\infty} S_1^{(k)}(n, |k|) \frac{t^n}{n!} = \mathrm{Li}_k(t)$. -/
theorem hasSum_multiStirlingFirst_div_factorial_complex (k : List ℤ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (MultiLogarithm.multiStirlingFirst k n : ℂ) * t ^ n / (n.factorial : ℂ))
      (multiLogC k t) := by
  refine (hasSum_multiLogC k ht).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [MultiLogarithm.multiStirlingFirst_def]
  push_cast
  field_simp [hn0]

/-- Shifted-index complex exponential generating series for multi-Stirling numbers of the first
kind on $\lVert t \rVert < 1$:
$\sum_{n=0}^{\infty} S_1^{(k)}(n + |k|, |k|) \frac{t^{n + |k|}}{(n + |k|)!} = \mathrm{Li}_k(t)$. -/
theorem hasSum_multiStirlingFirst_div_factorial_add_complex (k : List ℤ) {t : ℂ}
    (ht : ‖t‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (MultiLogarithm.multiStirlingFirst k (n + k.length) : ℂ) *
          t ^ (n + k.length) / ((n + k.length).factorial : ℂ))
      (multiLogC k t) :=
  hasSum_add_of_zero_lt (hasSum_multiStirlingFirst_div_factorial_complex k ht) fun i hi ↦ by
    simp [MultiLogarithm.multiStirlingFirst_eq_zero_of_lt hi]

/-- Convergent real exponential generating series for multi-Stirling numbers of the first kind on
$(-1, 1)$:
$\sum_{n=0}^{\infty} S_1^{(k)}(n, |k|) \frac{t^n}{n!} = \mathrm{Li}_k(t)$. -/
theorem hasSum_multiStirlingFirst_div_factorial_real (k : List ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦ (MultiLogarithm.multiStirlingFirst k n : ℝ) * t ^ n / (n.factorial : ℝ))
      (multiLogR k t) :=
  real_hasSum_div_factorial_of_complex
    (hasSum_multiStirlingFirst_div_factorial_complex k (by simpa using ht : ‖(t : ℂ)‖ < 1))
    (ofReal_multiLogR k t).symm

/-- Shifted-index real exponential generating series for multi-Stirling numbers of the first kind
on $(-1, 1)$:
$\sum_{n=0}^{\infty} S_1^{(k)}(n + |k|, |k|) \frac{t^{n + |k|}}{(n + |k|)!} = \mathrm{Li}_k(t)$. -/
theorem hasSum_multiStirlingFirst_div_factorial_add_real (k : List ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (MultiLogarithm.multiStirlingFirst k (n + k.length) : ℝ) *
          t ^ (n + k.length) / ((n + k.length).factorial : ℝ))
      (multiLogR k t) :=
  hasSum_add_of_zero_lt (hasSum_multiStirlingFirst_div_factorial_real k ht) fun i hi ↦ by
    simp [MultiLogarithm.multiStirlingFirst_eq_zero_of_lt hi]

/-! ### Formal and rational multi-Bernoulli numbers (Eq. (9) and all-ones specialization) -/

/-- The formal exponential generating series
$\frac{\mathrm{Li}_k(1 - e^{-X})}{(1 - e^{-X})^{|k|}} \in R\llbracket X \rrbracket$ of the
multi-Bernoulli numbers $B_m^{(k)}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def multiBernoulliSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : List ℤ) : R⟦X⟧ :=
  (multiLogDivXPow R k).subst (oneSubExpNeg R)

/-- Definitional unfolding of `multiBernoulliSeries`. -/
theorem multiBernoulliSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    multiBernoulliSeries R k = (multiLogDivXPow R k).subst (oneSubExpNeg R) := by
  rw [multiBernoulliSeries]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`multiBernoulliSeries`. -/
@[simp]
theorem map_multiBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : List ℤ) :
    PowerSeries.map f (multiBernoulliSeries R k) = multiBernoulliSeries S k := by
  have h1 : MvPowerSeries.map f (oneSubExpNeg R) = oneSubExpNeg S := map_oneSubExpNeg f
  rw [multiBernoulliSeries_def]
  exact (PowerSeries.map_subst (hasSubst_oneSubExpNeg (R := R)) (multiLogDivXPow R k)).trans
    (by rw [h1, map_multiLogDivXPow, multiBernoulliSeries_def])

/-- Empty-index identity `multiBernoulliSeries R [] = 1`. -/
@[simp]
theorem multiBernoulliSeries_nil {R : Type*} [CommRing R] [Algebra ℚ R] :
    multiBernoulliSeries R [] = 1 := by
  rw [multiBernoulliSeries_def, multiLogDivXPow_nil, ← map_one (PowerSeries.C (R := R)),
    PowerSeries.subst_C]
  rfl

/-- Constant coefficient of `multiBernoulliSeries R k`. -/
@[simp]
theorem constantCoeff_multiBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : List ℤ) :
    PowerSeries.constantCoeff (multiBernoulliSeries R k) =
      algebraMap ℚ R (MultiLogarithm.multiLogCoeff k k.length) := by
  rw [multiBernoulliSeries_def]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_oneSubExpNeg _).trans
    (by simp)

/-- Cleared-denominator identity
$(1 - e^{-X})^{|k|} \cdot \mathrm{multiBernoulliSeries}\,R\,k =
  \mathrm{Li}_k(1 - e^{-X})$. -/
theorem oneSubExpNeg_pow_mul_multiBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : List ℤ) :
    (oneSubExpNeg R) ^ k.length * multiBernoulliSeries R k =
      (PowerSeries.multiLog R k).subst (oneSubExpNeg R) := by
  rw [multiBernoulliSeries_def, multiLog_eq_X_pow_mul_divXPow,
    PowerSeries.subst_mul hasSubst_oneSubExpNeg, PowerSeries.subst_pow hasSubst_oneSubExpNeg,
    PowerSeries.subst_X hasSubst_oneSubExpNeg]

/-- Composing `PowerSeries.multiLog R (List.replicate r 1)` with $1 - e^{-X}$ yields
$\frac{1}{r!} X^r$. -/
theorem subst_oneSubExpNeg_multiLog_replicate_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) :
    (PowerSeries.multiLog R (List.replicate r 1)).subst (oneSubExpNeg R) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ r := by
  have hneg :
      (-1 : R) • oneSubExpNeg R = PowerSeries.rescale (-1 : R) (PowerSeries.exp R - 1) := by
    rw [oneSubExpNeg_def, map_sub, map_one, neg_one_smul, neg_sub]
  have hcomp :
      (PowerSeries.rescale (-1 : R) (PowerSeries.stirlingFirstPow R r)).subst (oneSubExpNeg R) =
        algebraMap ℚ R (1 / (r.factorial : ℚ)) • ((-1 : R) • (PowerSeries.X : R⟦X⟧)) ^ r := by
    rw [PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.stirlingFirstPow R r),
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R))
        hasSubst_oneSubExpNeg,
      PowerSeries.subst_smul hasSubst_oneSubExpNeg, PowerSeries.subst_X hasSubst_oneSubExpNeg,
      hneg, PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.exp R - 1),
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
        (PowerSeries.HasSubst.smul_X' (-1 : R)),
      PowerSeries.subst_stirlingFirstPow_exp_sub_one,
      PowerSeries.subst_smul (PowerSeries.HasSubst.smul_X' (-1 : R)),
      PowerSeries.subst_pow (PowerSeries.HasSubst.smul_X' (-1 : R)),
      PowerSeries.subst_X (PowerSeries.HasSubst.smul_X' (-1 : R))]
  rw [PowerSeries.multiLog_replicate_one_eq_stirlingFirstPow,
    PowerSeries.subst_smul hasSubst_oneSubExpNeg, hcomp, smul_pow,
    smul_comm ((-1 : R) ^ r) (algebraMap ℚ R (1 / (r.factorial : ℚ))), smul_smul, smul_smul]
  have hsq : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [mul_assoc, hsq, mul_one]

/-- All-ones specialization of `multiBernoulliSeries`:
$\mathrm{multiBernoulliSeries}\,R\,(1, \dots, 1) = \frac{1}{r!} \mathrm{rescale}(-1)(B^{(r)})$. -/
theorem multiBernoulliSeries_replicate_one {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    multiBernoulliSeries R (List.replicate r 1) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) •
        PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) := by
  have hpow := oneSubExpNeg_pow_mul_multiBernoulliSeries (R := R) (List.replicate r 1)
  rw [List.length_replicate, subst_oneSubExpNeg_multiLog_replicate_one] at hpow
  have hmul :=
    congrArg (PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) * ·) hpow
  have hinv := oneSubExpNeg_pow_mul_rescale_higherOrderBernoulli (R := R) r
  have hlhs :
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) *
          ((oneSubExpNeg R) ^ r * multiBernoulliSeries R (List.replicate r 1)) =
        multiBernoulliSeries R (List.replicate r 1) * (PowerSeries.X : R⟦X⟧) ^ r := by
    calc
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) *
          ((oneSubExpNeg R) ^ r * multiBernoulliSeries R (List.replicate r 1))
          = ((oneSubExpNeg R) ^ r *
              PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r)) *
              multiBernoulliSeries R (List.replicate r 1) := by ring
      _ = multiBernoulliSeries R (List.replicate r 1) * (PowerSeries.X : R⟦X⟧) ^ r := by
            rw [hinv, mul_comm]
  have hrhs :
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) *
          (algebraMap ℚ R (1 / (r.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ r) =
        (algebraMap ℚ R (1 / (r.factorial : ℚ)) •
          PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r)) *
          (PowerSeries.X : R⟦X⟧) ^ r := by
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  rw [hlhs, hrhs] at hmul
  exact PowerSeries.mul_X_pow_cancel hmul

/-- The $m$-th multi-Bernoulli number $B_m^{(k)} \in \mathbb{Q}$ for an integer weight list
$k : \mathrm{List}\,\mathbb{Z}$, defined by the formal exponential generating series
$\frac{\mathrm{Li}_k(1 - e^{-X})}{(1 - e^{-X})^{|k|}} = \sum_{m=0}^{\infty} B_m^{(k)}
\frac{X^m}{m!}$. -/
noncomputable def multiBernoulli (k : List ℤ) (m : ℕ) : ℚ :=
  (m.factorial : ℚ) * PowerSeries.coeff m (multiBernoulliSeries ℚ k)

/-- Definitional unfolding of `multiBernoulli`. -/
theorem multiBernoulli_def (k : List ℤ) (m : ℕ) :
    multiBernoulli k m = (m.factorial : ℚ) * PowerSeries.coeff m (multiBernoulliSeries ℚ k) := by
  rw [multiBernoulli]

/-- Empty-index evaluation `multiBernoulli [] m = if m = 0 then 1 else 0`. -/
@[simp, grind =]
theorem multiBernoulli_nil (m : ℕ) : multiBernoulli [] m = if m = 0 then 1 else 0 := by
  rw [multiBernoulli_def, multiBernoulliSeries_nil, PowerSeries.coeff_one]
  cases m <;> simp

/-- Zeroth multi-Bernoulli number $B_0^{(k)} = \mathrm{multiLogCoeff}\,k\,|k|$. -/
@[simp, grind =]
theorem multiBernoulli_zero_right (k : List ℤ) :
    multiBernoulli k 0 = MultiLogarithm.multiLogCoeff k k.length := by
  rw [multiBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_multiBernoulliSeries,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- All-ones specialization $B_m^{(1, \dots, 1)} = \frac{1}{r!} (-1)^m B_m^{(r)}$ to higher-order
Bernoulli numbers for all $r, m \in \mathbb{N}$. -/
theorem multiBernoulli_replicate_one (r m : ℕ) :
    multiBernoulli (List.replicate r 1) m =
      (-1 : ℚ) ^ m * higherOrderBernoulli r m / (r.factorial : ℚ) := by
  have h := congrArg (PowerSeries.coeff m) (multiBernoulliSeries_replicate_one (R := ℚ) r)
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_higherOrderBernoulli, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul] at h
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [multiBernoulli_def, h]
  field_simp [hm0]

/-- Coefficient of $X^m$ in `multiBernoulliSeries R k`. -/
@[simp, grind =]
theorem coeff_multiBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : List ℤ) (m : ℕ) :
    PowerSeries.coeff m (multiBernoulliSeries R k) =
      algebraMap ℚ R (multiBernoulli k m / (m.factorial : ℚ)) := by
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← map_multiBernoulliSeries (algebraMap ℚ R), PowerSeries.coeff_map, multiBernoulli_def,
    mul_div_cancel_left₀ _ hm0]

/-- Power-series reconstruction of `multiBernoulliSeries R k` from `multiBernoulli`. -/
theorem multiBernoulliSeries_eq_mk {R : Type*} [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    multiBernoulliSeries R k =
      PowerSeries.mk fun m ↦ algebraMap ℚ R (multiBernoulli k m / (m.factorial : ℚ)) := by
  ext m
  simp

/-! ### Analytic Eq. (9) on `‖t‖ < Real.log 2` and `|t| < Real.log 2` -/

private lemma hasFPowerSeriesOnBall_subst_oneSubExpNeg_multiLog (k : List ℤ) {R : ℝ≥0}
    (hR0 : 0 < R) (hr0 : 0 < Real.exp (R : ℝ) - 1) (hr1 : Real.exp (R : ℝ) - 1 < 1) :
    HasFPowerSeriesOnBall
      (fun z : ℂ ↦ multiLogC k (1 - Complex.exp (-z)))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        PowerSeries.coeff m ((PowerSeries.multiLog ℂ k).subst (oneSubExpNeg ℂ)))
      0 R := by
  have hsum_c : Summable fun n : ℕ ↦
      |(MultiLogarithm.multiLogCoeff k n : ℝ)| * (Real.exp (R : ℝ) - 1) ^ n := by
    simpa using summable_abs_multiLogCoeff_add_mul_pow k 0 hr0 hr1
  have hfps := hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable
    (MultiLogarithm.multiLogCoeff k) hR0 hsum_c
  have hmk : (PowerSeries.mk fun n ↦ (MultiLogarithm.multiLogCoeff k n : ℂ)) =
      PowerSeries.multiLog ℂ k := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_multiLog, eq_ratCast]
  rw [hmk] at hfps
  refine hfps.congr fun z hz ↦ ?_
  have hzR : ‖z‖ < (R : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hz
    exact_mod_cast hz
  have hRlog : (R : ℝ) < Real.log 2 := by
    have hexp2 : Real.exp (R : ℝ) < 2 := by linarith
    calc
      (R : ℝ) = Real.log (Real.exp (R : ℝ)) := (Real.log_exp (R : ℝ)).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp2
  exact (hasSum_multiLogC k (norm_one_sub_exp_neg_lt_one (hzR.trans hRlog))).tsum_eq

/-- Convergent Taylor expansion of $\mathrm{Li}_k(1 - e^{-t})$ on $\lVert t \rVert < \log 2$:
$\sum_{m=0}^{\infty} [X^m]\bigl(\mathrm{Li}_k(1 - e^{-X})\bigr)\, t^m =
  \mathrm{Li}_k(1 - e^{-t})$. -/
theorem hasSum_subst_oneSubExpNeg_multiLogC (k : List ℤ) {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    HasSum
      (fun m : ℕ ↦
        PowerSeries.coeff m ((PowerSeries.multiLog ℂ k).subst (oneSubExpNeg ℂ)) * t ^ m)
      (multiLogC k (1 - Complex.exp (-t))) := by
  obtain ⟨R, hR0, htR, _, hexp0, hexp1⟩ := exists_radius_between_norm_and_log_two ht
  have hfps := hasFPowerSeriesOnBall_subst_oneSubExpNeg_multiLog k hR0 hexp0 hexp1
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using
    hfps.hasSum (mem_eball_zero_of_norm_lt htR)

/-- Convergent complex exponential generating series for multi-Bernoulli numbers on
$\lVert t \rVert < \log 2$ with `tsum` limit
$\sum_{n=0}^{\infty} \mathrm{multiLogCoeff}\,k\,(n + |k|)\, (1 - e^{-t})^n$. -/
theorem hasSum_multiBernoulli_div_factorial_tsum_complex (k : List ℤ) {t : ℂ}
    (ht : ‖t‖ < Real.log 2) :
    HasSum (fun m : ℕ ↦ (multiBernoulli k m : ℂ) * t ^ m / (m.factorial : ℂ))
      (∑' n : ℕ, (MultiLogarithm.multiLogCoeff k (n + k.length) : ℂ) *
        (1 - Complex.exp (-t)) ^ n) := by
  obtain ⟨R, hR0, htR, _, hexp0, hexp1⟩ := exists_radius_between_norm_and_log_two ht
  have hsum_c : Summable fun n : ℕ ↦
      |(MultiLogarithm.multiLogCoeff k (n + k.length) : ℝ)| * (Real.exp (R : ℝ) - 1) ^ n :=
    summable_abs_multiLogCoeff_add_mul_pow k k.length hexp0 hexp1
  have hfps := hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable
    (fun n ↦ MultiLogarithm.multiLogCoeff k (n + k.length)) hR0 hsum_c
  have hmk :
      (PowerSeries.mk fun n ↦ (MultiLogarithm.multiLogCoeff k (n + k.length) : ℂ)).subst
          (oneSubExpNeg ℂ) =
        multiBernoulliSeries ℂ k := by
    rw [multiBernoulliSeries_def]
    congr 1
    ext n
    rw [PowerSeries.coeff_mk, coeff_multiLogDivXPow, eq_ratCast]
  rw [hmk] at hfps
  have hsum := hfps.hasSum (mem_eball_zero_of_norm_lt htR)
  rw [zero_add] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    coeff_multiBernoulliSeries, eq_ratCast]
  push_cast
  ring

/-- Convergent complex exponential generating series for multi-Bernoulli numbers on
$\lVert t \rVert < \log 2$, evaluating to $\mathrm{multiLogCoeff}\,k\,|k|$ at $t = 0$ and
$\frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - e^{-t})^{|k|}}$ for $t \ne 0$. -/
theorem hasSum_multiBernoulli_div_factorial_complex (k : List ℤ) {t : ℂ}
    (ht : ‖t‖ < Real.log 2) :
    HasSum (fun m : ℕ ↦ (multiBernoulli k m : ℂ) * t ^ m / (m.factorial : ℂ))
      (if t = 0 then (MultiLogarithm.multiLogCoeff k k.length : ℂ)
        else multiLogC k (1 - Complex.exp (-t)) / (1 - Complex.exp (-t)) ^ k.length) := by
  have htsum := hasSum_multiBernoulli_div_factorial_tsum_complex k ht
  have hlim :
      (∑' n : ℕ, (MultiLogarithm.multiLogCoeff k (n + k.length) : ℂ) *
          (1 - Complex.exp (-t)) ^ n) =
        if t = 0 then (MultiLogarithm.multiLogCoeff k k.length : ℂ)
        else multiLogC k (1 - Complex.exp (-t)) / (1 - Complex.exp (-t)) ^ k.length := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, neg_zero, Complex.exp_zero, sub_self]
      have h0 :
          (fun n : ℕ ↦ (MultiLogarithm.multiLogCoeff k (n + k.length) : ℂ) * (0 : ℂ) ^ n) =
            fun n : ℕ ↦ if n = 0 then (MultiLogarithm.multiLogCoeff k k.length : ℂ) else 0 := by
        funext n
        cases n <;> simp
      rw [h0, tsum_ite_eq]
    · rw [ite_eq_right ht0]
      set w : ℂ := 1 - Complex.exp (-t)
      have hw_norm : ‖w‖ < 1 := norm_one_sub_exp_neg_lt_one ht
      have hw_ne : w ≠ 0 := one_sub_exp_neg_ne_zero ht0 ht
      have hpow_ne : w ^ k.length ≠ 0 := pow_ne_zero k.length hw_ne
      have hshift := hasSum_add_of_zero_lt (d := k.length)
        (hasSum_multiLogC k hw_norm) fun i hi ↦ by
          simp [MultiLogarithm.multiLogCoeff_eq_zero_of_lt hi]
      have hdiv := hshift.div_const (w ^ k.length)
      refine (hdiv.congr_fun fun n ↦ ?_).tsum_eq
      rw [pow_add]
      field_simp
  rwa [← hlim]

/-- For nonzero complex $t$ with $\lVert t \rVert < \log 2$, the exponential generating series of
`multiBernoulli` sums to $\frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - e^{-t})^{|k|}}$. -/
theorem hasSum_multiBernoulli_div_factorial_complex_of_ne_zero (k : List ℤ) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < Real.log 2) :
    HasSum (fun m : ℕ ↦ (multiBernoulli k m : ℂ) * t ^ m / (m.factorial : ℂ))
      (multiLogC k (1 - Complex.exp (-t)) / (1 - Complex.exp (-t)) ^ k.length) := by
  simpa [ht0] using hasSum_multiBernoulli_div_factorial_complex k ht

/-- Convergent real exponential generating series for multi-Bernoulli numbers on
$(-\log 2, \log 2)$, evaluating to $\mathrm{multiLogCoeff}\,k\,|k|$ at $t = 0$ and
$\frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - e^{-t})^{|k|}}$ for $t \ne 0$. -/
theorem hasSum_multiBernoulli_div_factorial_real (k : List ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun m : ℕ ↦ (multiBernoulli k m : ℝ) * t ^ m / (m.factorial : ℝ))
      (if t = 0 then (MultiLogarithm.multiLogCoeff k k.length : ℝ)
        else multiLogR k (1 - Real.exp (-t)) / (1 - Real.exp (-t)) ^ k.length) := by
  have hC := hasSum_multiBernoulli_div_factorial_complex k
    (by simpa using ht : ‖(t : ℂ)‖ < Real.log 2)
  by_cases ht0 : t = 0
  · subst ht0
    refine real_hasSum_div_factorial_of_complex hC ?_
    simp
  · have ht0C : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    refine real_hasSum_div_factorial_of_complex hC ?_
    simp only [ht0, ht0C, ↓reduceIte]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← ofReal_multiLogR, ← Complex.ofReal_pow, ← Complex.ofReal_div]

/-- For nonzero real $t$ with $\lvert t \rvert < \log 2$, the exponential generating series of
`multiBernoulli` sums to $\frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - e^{-t})^{|k|}}$. -/
theorem hasSum_multiBernoulli_div_factorial_real_of_ne_zero (k : List ℤ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < Real.log 2) :
    HasSum (fun m : ℕ ↦ (multiBernoulli k m : ℝ) * t ^ m / (m.factorial : ℝ))
      (multiLogR k (1 - Real.exp (-t)) / (1 - Real.exp (-t)) ^ k.length) := by
  simpa [ht0] using hasSum_multiBernoulli_div_factorial_real k ht

/-! ### Concrete witnesses and non-vacuity -/

/-- Concrete witness on $\mathbb{Q}$ verifying nontriviality of `PowerSeries ℚ` and exact
evaluations $S_1^{(1,1)}(3, 2) = 3$, $B_1^{(1,1)} = 1/2$, and $S_1^{(2)}(2, 1) = 1/2$. -/
theorem exists_multiBernoulli_witness :
    Nontrivial (PowerSeries ℚ) ∧
      MultiLogarithm.multiStirlingFirst [1, 1] 3 = 3 ∧
      multiBernoulli [1, 1] 1 = 1 / 2 ∧
      MultiLogarithm.multiStirlingFirst [2] 2 = 1 / 2 := by
  have hs : MultiLogarithm.multiStirlingFirst [1, 1] 3 = 3 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiStirlingFirst_replicate_one]
    norm_num [Nat.stirlingFirst]
  have hb : multiBernoulli [1, 1] 1 = 1 / 2 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiBernoulli_replicate_one,
      higherOrderBernoulli_one_right]
    norm_num [Nat.factorial]
  have hs2 : MultiLogarithm.multiStirlingFirst [2] 2 = 1 / 2 := by
    rw [MultiLogarithm.multiStirlingFirst_def, MultiLogarithm.multiLogCoeff_singleton]
    norm_num [Nat.factorial]
  exact ⟨inferInstance, hs, hb, hs2⟩

end Papers.arxiv_2106_10917
