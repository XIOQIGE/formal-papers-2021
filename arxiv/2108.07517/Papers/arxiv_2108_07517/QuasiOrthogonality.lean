module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07517.Defs
public import Papers.arxiv_2108_07517.Polynomials

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Orthogonality and Quasi-Orthogonality of Monic $q$-Laguerre Polynomials

Analytic properties of the $q$-Laguerre weight
$w(z; \alpha; q) = \frac{z^\alpha}{(-z; q)_\infty}$ on $(0, \infty)$ for $0 < q < 1$, classical
orthogonality (order-$0$ quasi-orthogonality) of the monic $q$-Laguerre polynomials
$\tilde{L}_n^{(\alpha)}(z; q)$ for $-1 < \alpha$, and order-$k$ quasi-orthogonality together with
the minimum positive zero count $n - k$ for shifted negative parameters.

## Main declarations

- `one_le_qPochhammerInf_neg`, `qPochhammer_neg_le_qPochhammerInf_neg`,
  `pow_choose_two_mul_pow_le_qPochhammer_neg`, `pow_choose_two_mul_pow_le_qPochhammerInf_neg`:
  lower bounds and polynomial growth estimates for $(-z; q)_N$ and $(-z; q)_\infty$ when
  $0 \le z$ and $0 < q < 1$.
- `qLaguerreWeight_pos`, `continuousOn_qLaguerreWeight`, `integrableOn_pow_mul_qLaguerreWeight`:
  strict positivity, continuity on $(0, \infty)$, and integrability of all monomial moments
  $z^k w(z; \alpha; q)$ on $(0, \infty)$ for $-1 < \alpha$ and $0 < q < 1$.
- `isQuasiOrthogonalPolyOn_monicQLaguerre_zero`, `isQuasiOrthogonalSeqOn_monicQLaguerre_zero`,
  `isQuasiOrthogonalSeqOn_monicQLaguerre_shift`: orthogonality of `monicQLaguerre n α q` on
  $(0, \infty)$ with respect to `QCalculus.qLaguerreWeight α q` for $-1 < \alpha$, and
  orthogonality of parameter-shifted sequences $\tilde{L}_n^{(\delta + k)}$ for $1 \le k$ and
  $-2 < \delta$.
- `isQuasiOrthogonalPolyOn_monicQLaguerre`, `isQuasiOrthogonalSeqOn_monicQLaguerre`,
  `sub_le_card_rootsIn_monicQLaguerre`: quasi-orthogonality of order $k$ for `monicQLaguerre n δ q`
  on $(0, \infty)$ with respect to `QCalculus.qLaguerreWeight (δ + k) q` when $-k - 1 < \delta$,
  and the lower bound of at least $n - k$ distinct positive zeros.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`):
  - `main.tex:102`: `qLaguerreWeight_pos`, `continuousOn_qLaguerreWeight`,
    `integrableOn_pow_mul_qLaguerreWeight`, `isQuasiOrthogonalPolyOn_monicQLaguerre_zero`,
    `isQuasiOrthogonalSeqOn_monicQLaguerre_zero`.
  - `main.tex:114-119`: `isQuasiOrthogonalPolyOn_monicQLaguerre`,
    `isQuasiOrthogonalSeqOn_monicQLaguerre`, `sub_le_card_rootsIn_monicQLaguerre`.
  - `main.tex:240-242`: `isQuasiOrthogonalSeqOn_monicQLaguerre_shift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Growth bounds for `(-z; q)_N` and `(-z; q)_∞`, positivity, continuity, and moments -/

private lemma norm_lt_one_of_pos_of_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖q‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos hq₀]
  exact hq₁

private lemma one_le_qPochhammer_neg {q z : ℝ} (hq₀ : 0 ≤ q) (hz : 0 ≤ z) (m : ℕ) :
    1 ≤ TauCeti.qPochhammer (-z) q m := by
  induction m with
  | zero => rw [TauCeti.qPochhammer_zero]
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hfac : 1 ≤ 1 - -z * q ^ m := by
      linarith [mul_nonneg hz (pow_nonneg hq₀ m)]
    exact one_le_mul_of_one_le_of_one_le ih hfac

/-- For $0 < q < 1$ and $0 \le z$, the infinite $q$-Pochhammer product $(-z; q)_\infty$ satisfies
$1 \le (-z; q)_\infty$. -/
theorem one_le_qPochhammerInf_neg {q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hz : 0 ≤ z) :
    1 ≤ TauCeti.qPochhammerInf (-z) q :=
  ge_of_tendsto'
    (TauCeti.tendsto_qPochhammer (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) (-z))
    (one_le_qPochhammer_neg hq₀.le hz)

/-- For $0 < q < 1$, $0 \le z$, and $N \in \mathbb{N}$, the finite $q$-Pochhammer prefix bounds the
infinite product from below: $(-z; q)_N \le (-z; q)_\infty$. -/
theorem qPochhammer_neg_le_qPochhammerInf_neg {q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hz : 0 ≤ z) (N : ℕ) :
    TauCeti.qPochhammer (-z) q N ≤ TauCeti.qPochhammerInf (-z) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_lt_one_of_pos_of_lt_one hq₀ hq₁) (-z) N,
    show -z * q ^ N = -(z * q ^ N) by ring]
  have htail : 1 ≤ TauCeti.qPochhammerInf (-(z * q ^ N)) q :=
    one_le_qPochhammerInf_neg hq₀ hq₁ (mul_nonneg hz (pow_nonneg hq₀.le N))
  exact le_mul_of_one_le_right
    (zero_le_one.trans (one_le_qPochhammer_neg hq₀.le hz N)) htail

/-- Monomial lower bound $q^{\binom{N}{2}} z^N \le (-z; q)_N$ for $0 \le q$, $0 \le z$, and
$N \in \mathbb{N}$. -/
theorem pow_choose_two_mul_pow_le_qPochhammer_neg {q z : ℝ} (hq₀ : 0 ≤ q) (hz : 0 ≤ z) (N : ℕ) :
    q ^ N.choose 2 * z ^ N ≤ TauCeti.qPochhammer (-z) q N := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hcho : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
    rw [hcho, pow_add, pow_succ z m,
      show q ^ m.choose 2 * q ^ m * (z ^ m * z) = (q ^ m.choose 2 * z ^ m) * (z * q ^ m) by ring,
      TauCeti.qPochhammer_succ]
    refine mul_le_mul ih ?_ (mul_nonneg hz (pow_nonneg hq₀ m))
      (zero_le_one.trans (one_le_qPochhammer_neg hq₀ hz m))
    linarith

/-- Polynomial growth lower bound $q^{\binom{N}{2}} z^N \le (-z; q)_\infty$ for $0 < q < 1$,
$0 \le z$, and $N \in \mathbb{N}$. -/
theorem pow_choose_two_mul_pow_le_qPochhammerInf_neg {q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hz : 0 ≤ z) (N : ℕ) :
    q ^ N.choose 2 * z ^ N ≤ TauCeti.qPochhammerInf (-z) q :=
  (pow_choose_two_mul_pow_le_qPochhammer_neg hq₀.le hz N).trans
    (qPochhammer_neg_le_qPochhammerInf_neg hq₀ hq₁ hz N)

/-- Strict positivity of the $q$-Laguerre weight $w(z; \alpha; q) = \frac{z^\alpha}{(-z; q)_\infty}$
for $0 < q < 1$ and $0 < z$. -/
theorem qLaguerreWeight_pos {α q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hz : 0 < z) :
    0 < QCalculus.qLaguerreWeight α q z := by
  rw [QCalculus.qLaguerreWeight_def]
  exact div_pos (Real.rpow_pos_of_pos hz α)
    (zero_lt_one.trans_le (one_le_qPochhammerInf_neg hq₀ hq₁ hz.le))

private lemma continuous_qPochhammerInf_real_left {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Continuous fun a : ℝ ↦ TauCeti.qPochhammerInf a q := by
  have hq_real : ‖q‖ < 1 := norm_lt_one_of_pos_of_lt_one hq₀ hq₁
  have hq_cplx : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq_real
  have hre : (fun a : ℝ ↦ TauCeti.qPochhammerInf a q) =
      fun a : ℝ ↦ (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re := by
    ext a
    have ht1 : Filter.Tendsto (Complex.ofReal ∘ TauCeti.qPochhammer a q) Filter.atTop
        (nhds (Complex.ofReal (TauCeti.qPochhammerInf a q))) :=
      (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq_real a)
    have ht2 : Filter.Tendsto (Complex.ofReal ∘ TauCeti.qPochhammer a q) Filter.atTop
        (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
      (TauCeti.tendsto_qPochhammer hq_cplx (a : ℂ)).congr fun m ↦
        (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
    simpa only [Complex.ofReal_re] using congrArg Complex.re (tendsto_nhds_unique ht1 ht2)
  rw [hre]
  exact Complex.continuous_re.comp
    ((TauCeti.continuous_qPochhammerInf_left hq_cplx).comp Complex.continuous_ofReal)

/-- Continuity of the $q$-Laguerre weight $z \mapsto w(z; \alpha; q)$ on $(0, \infty)$ for
$0 < q < 1$. -/
theorem continuousOn_qLaguerreWeight {α q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ContinuousOn (QCalculus.qLaguerreWeight α q) (Set.Ioi 0) := by
  have hfun : QCalculus.qLaguerreWeight α q =
      fun z ↦ z ^ α / TauCeti.qPochhammerInf (-z) q :=
    _root_.funext (QCalculus.qLaguerreWeight_def α q)
  rw [hfun]
  exact (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (Set.mem_Ioi.mp hz).ne').div
    (((continuous_qPochhammerInf_real_left hq₀ hq₁).comp continuous_neg).continuousOn)
    fun _ hz ↦ (zero_lt_one.trans_le
      (one_le_qPochhammerInf_neg hq₀ hq₁ (Set.mem_Ioi.mp hz).le)).ne'

/-- Every monomial moment $z \mapsto z^k w(z; \alpha; q)$ of the $q$-Laguerre weight is Lebesgue
integrable on $(0, \infty)$ when $-1 < \alpha$ and $0 < q < 1$. -/
theorem integrableOn_pow_mul_qLaguerreWeight {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1)
    (k : ℕ) :
    MeasureTheory.IntegrableOn (fun z ↦ z ^ k * QCalculus.qLaguerreWeight α q z) (Set.Ioi 0) := by
  have hf_cont : ContinuousOn (fun z ↦ z ^ k * QCalculus.qLaguerreWeight α q z) (Set.Ioi 0) :=
    (continuous_pow k).continuousOn.mul (continuousOn_qLaguerreWeight hq₀ hq₁)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hdom : MeasureTheory.IntegrableOn (fun z : ℝ ↦ z ^ ((k : ℝ) + α)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (k : ℝ) + α))
    refine hdom.mono' ((hf_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
    have hz₀ : 0 < z := hz.1
    have hw_pos : 0 ≤ z ^ k * QCalculus.qLaguerreWeight α q z :=
      mul_nonneg (pow_nonneg hz₀.le k) (qLaguerreWeight_pos hq₀ hq₁ hz₀).le
    rw [Real.norm_of_nonneg hw_pos, QCalculus.qLaguerreWeight_def, ← Real.rpow_natCast z k,
      ← mul_div_assoc, ← Real.rpow_add hz₀]
    exact div_le_self (Real.rpow_nonneg hz₀.le _) (one_le_qPochhammerInf_neg hq₀ hq₁ hz₀.le)
  · rcases exists_nat_gt ((k : ℝ) + α + 2) with ⟨N, hN⟩
    have hdom : MeasureTheory.IntegrableOn
        (fun z : ℝ ↦ (q ^ N.choose 2)⁻¹ * z ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' ((hf_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with z hz
    have hz₁ : 1 < z := Set.mem_Ioi.mp hz
    have hz₀ : 0 < z := zero_lt_one.trans hz₁
    have hw_pos : 0 ≤ z ^ k * QCalculus.qLaguerreWeight α q z :=
      mul_nonneg (pow_nonneg hz₀.le k) (qLaguerreWeight_pos hq₀ hq₁ hz₀).le
    have hqN_pos : 0 < q ^ N.choose 2 := pow_pos hq₀ _
    have hzN_pos : 0 < z ^ N := pow_pos hz₀ N
    rw [Real.norm_of_nonneg hw_pos, QCalculus.qLaguerreWeight_def]
    have hstep1 : z ^ k * (z ^ α / TauCeti.qPochhammerInf (-z) q) ≤
        z ^ k * (z ^ α / (q ^ N.choose 2 * z ^ N)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hz₀.le α) (mul_pos hqN_pos hzN_pos)
          (pow_choose_two_mul_pow_le_qPochhammerInf_neg hq₀ hq₁ hz₀.le N))
        (pow_nonneg hz₀.le k)
    have hstep2 : z ^ k * (z ^ α / (q ^ N.choose 2 * z ^ N)) =
        (q ^ N.choose 2)⁻¹ * z ^ ((k : ℝ) + α - (N : ℝ)) := by
      rw [← Real.rpow_natCast z k, ← Real.rpow_natCast z N, Real.rpow_sub hz₀, Real.rpow_add hz₀]
      ring
    have hstep3 : z ^ ((k : ℝ) + α - (N : ℝ)) ≤ z ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hz₁.le (by linarith)
    exact hstep1.trans (hstep2.symm ▸ mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr hqN_pos.le))

/-! ### Weighted polynomial integrability and orthogonality of `QCalculus.qLaguerre` -/

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, MeasureTheory.IntegrableOn (f i) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) (Set.Ioi 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    have hadd : MeasureTheory.IntegrableOn (fun x ↦ f a x + ∑ i ∈ S', f i x) (Set.Ioi 0) :=
      (hf a (Finset.mem_insert_self a S')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_Ioi {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, MeasureTheory.IntegrableOn (f i) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    have hfS' : ∀ i ∈ S', MeasureTheory.IntegrableOn (f i) (Set.Ioi 0) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := MeasureTheory.integral_add (hf a (Finset.mem_insert_self a S'))
      (integrableOn_finset_sum_Ioi S' hfS')
    simpa only [Finset.sum_insert ha] using hadd.trans (congrArg _ (ih hfS'))

private lemma integrableOn_eval_mul_qLaguerreWeight {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q)
    (hq₁ : q < 1) (p : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun z ↦ p.eval z * QCalculus.qLaguerreWeight α q z)
      (Set.Ioi 0) := by
  have hfun : (fun z ↦ p.eval z * QCalculus.qLaguerreWeight α q z) =
      fun z ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (z ^ k * QCalculus.qLaguerreWeight α q z) := by
    ext z
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  exact integrableOn_finset_sum_Ioi _ fun k _ ↦
    (integrableOn_pow_mul_qLaguerreWeight hα hq₀ hq₁ k).const_mul _

private lemma integrableOn_pow_mul_eval_mul_qLaguerreWeight {α q : ℝ} (hα : -1 < α)
    (hq₀ : 0 < q) (hq₁ : q < 1) (i : ℕ) (p : ℝ[X]) :
    MeasureTheory.IntegrableOn
      (fun z ↦ z ^ i * p.eval z * QCalculus.qLaguerreWeight α q z) (Set.Ioi 0) := by
  have hfun : (fun z ↦ z ^ i * p.eval z * QCalculus.qLaguerreWeight α q z) =
      fun z ↦ (X ^ i * p).eval z * QCalculus.qLaguerreWeight α q z := by
    ext z
    rw [eval_mul, eval_pow, eval_X]
  rw [hfun]
  exact integrableOn_eval_mul_qLaguerreWeight hα hq₀ hq₁ (X ^ i * p)

private lemma qLaguerre_eq_const_mul_eval_monicQLaguerre (n : ℕ) (δ : ℝ) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (z : ℝ) :
    QCalculus.qLaguerre n δ q z =
      ((-1 : ℝ) ^ n * q ^ ((n : ℝ) * (δ + (n : ℝ))) / TauCeti.qPochhammer q q n) *
        (monicQLaguerre n δ q).eval z := by
  rw [eval_monicQLaguerre_eq_qLaguerre n δ hq₀ hq₁.ne z]
  have hqq : TauCeti.qPochhammer q q n ≠ 0 := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hqr : q ^ ((n : ℝ) * (δ + (n : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hq₀ _).ne'
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (norm := (field_simp; ring)) (QCalculus.qLaguerre n δ q z) * hsign.symm

private lemma integrableOn_pow_mul_qLaguerre_mul_qLaguerreWeight {γ q : ℝ} (hγ : -1 < γ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (i n : ℕ) (β : ℝ) :
    MeasureTheory.IntegrableOn
      (fun z ↦ z ^ i * QCalculus.qLaguerre n β q z * QCalculus.qLaguerreWeight γ q z)
      (Set.Ioi 0) := by
  let c := (-1 : ℝ) ^ n * q ^ ((n : ℝ) * (β + (n : ℝ))) / TauCeti.qPochhammer q q n
  have hfun : (fun z ↦ z ^ i * QCalculus.qLaguerre n β q z * QCalculus.qLaguerreWeight γ q z) =
      fun z ↦ c * (z ^ i * (monicQLaguerre n β q).eval z * QCalculus.qLaguerreWeight γ q z) := by
    ext z
    rw [qLaguerre_eq_const_mul_eval_monicQLaguerre n β hq₀ hq₁ z]
    ring
  rw [hfun]
  exact (integrableOn_pow_mul_eval_mul_qLaguerreWeight hγ hq₀ hq₁ i
    (monicQLaguerre n β q)).const_mul c

private lemma integral_qLaguerreWeight_pos {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < ∫ x in Set.Ioi (0 : ℝ), QCalculus.qLaguerreWeight α q x := by
  have hint : MeasureTheory.IntegrableOn (QCalculus.qLaguerreWeight α q) (Set.Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_qLaguerreWeight hα hq₀ hq₁ 0
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
      QCalculus.qLaguerreWeight α q :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
      (qLaguerreWeight_pos hq₀ hq₁ hx).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint,
    Set.inter_eq_self_of_subset_right fun x hx ↦ (qLaguerreWeight_pos hq₀ hq₁ hx).ne']
  simp [Real.volume_Ioi]

private lemma integral_qLaguerre_succ_zero {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x = 0 := by
  let H₀ : ℝ → ℝ := fun t ↦ QCalculus.qLaguerre n (α + 1) q t * QCalculus.qLaguerreWeight α q t
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  have hqInt : QAnalogue.qInt q (n + 1) ≠ 0 := (QCalculus.qInt_pos hq₀.le (Nat.succ_pos n)).ne'
  have hH₀_int : MeasureTheory.IntegrableOn H₀ (Set.Ioi 0) := by
    simpa only [H₀, pow_zero, one_mul] using
      integrableOn_pow_mul_qLaguerre_mul_qLaguerreWeight hα hq₀ hq₁ 0 n (α + 1)
  have hH₀_comp : MeasureTheory.IntegrableOn (fun x ↦ H₀ (q * x)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff H₀ 0 hq₀, mul_zero]
    exact hH₀_int
  have hpw : ∀ x ∈ Set.Ioi (0 : ℝ),
      QAnalogue.qInt q (n + 1) *
          (QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x) =
        (1 - q)⁻¹ * (H₀ x - q * H₀ (q * x)) := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hqx_pos : 0 < q * x := mul_pos hq₀ hx_pos
    have hder := QCalculus.qDeriv_qLaguerreWeight_mul hq₀ hq₁ hx_pos n α
    rw [QCalculus.qDeriv_of_ne_zero hx_pos.ne'] at hder
    have hw_x : QCalculus.qLaguerreWeight (α + 1) q x = x * QCalculus.qLaguerreWeight α q x := by
      rw [QCalculus.qLaguerreWeight_def, QCalculus.qLaguerreWeight_def, Real.rpow_add hx_pos,
        Real.rpow_one]
      ring
    have hw_qx : QCalculus.qLaguerreWeight (α + 1) q (q * x) =
        q * x * QCalculus.qLaguerreWeight α q (q * x) := by
      rw [QCalculus.qLaguerreWeight_def, QCalculus.qLaguerreWeight_def, Real.rpow_add hqx_pos,
        Real.rpow_one]
      ring
    dsimp only [H₀]
    rw [hw_x, hw_qx] at hder
    have hx0 : x ≠ 0 := hx_pos.ne'
    linear_combination (norm := (field_simp; ring)) -hder
  have hint_eq :
      ∫ x in Set.Ioi (0 : ℝ), QAnalogue.qInt q (n + 1) *
          (QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x) =
        ∫ x in Set.Ioi (0 : ℝ), (1 - q)⁻¹ * (H₀ x - q * H₀ (q * x)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpw
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hH₀_int (hH₀_comp.const_mul q), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi H₀ 0 hq₀, mul_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hq₀.ne', one_mul, sub_self, mul_zero] at hint_eq
  exact (mul_eq_zero.mp hint_eq).resolve_left hqInt

private lemma integral_pow_succ_mul_qLaguerre_succ {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n j : ℕ) :
    QAnalogue.qInt q (n + 1) *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (j + 1) * QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x =
      ((1 - (q ^ (j + 1))⁻¹) / (1 - q)) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ j * QCalculus.qLaguerre n (α + 1) q u * QCalculus.qLaguerreWeight (α + 1) q u := by
  let H : ℝ → ℝ := fun u ↦
    u ^ j * QCalculus.qLaguerre n (α + 1) q u * QCalculus.qLaguerreWeight (α + 1) q u
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  have hH_int : MeasureTheory.IntegrableOn H (Set.Ioi 0) :=
    integrableOn_pow_mul_qLaguerre_mul_qLaguerreWeight (by linarith) hq₀ hq₁ j n (α + 1)
  have hH_comp : MeasureTheory.IntegrableOn (fun x ↦ H (q * x)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff H 0 hq₀, mul_zero]
    exact hH_int
  have hpw : ∀ x ∈ Set.Ioi (0 : ℝ),
      QAnalogue.qInt q (n + 1) *
          (x ^ (j + 1) * QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x) =
        (1 - q)⁻¹ * (H x - (q ^ j)⁻¹ * H (q * x)) := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hqj : q ^ j ≠ 0 := pow_ne_zero j hq₀.ne'
    have hder := QCalculus.qDeriv_qLaguerreWeight_mul hq₀ hq₁ hx_pos n α
    rw [QCalculus.qDeriv_of_ne_zero hx0] at hder
    dsimp only [H]
    rw [mul_pow q x j, pow_succ x j]
    linear_combination (norm := (field_simp; ring)) -(x ^ j * x) * hder
  have hint_eq :
      ∫ x in Set.Ioi (0 : ℝ), QAnalogue.qInt q (n + 1) *
          (x ^ (j + 1) * QCalculus.qLaguerre (n + 1) α q x * QCalculus.qLaguerreWeight α q x) =
        ∫ x in Set.Ioi (0 : ℝ), (1 - q)⁻¹ * (H x - (q ^ j)⁻¹ * H (q * x)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpw
  rw [← MeasureTheory.integral_const_mul, hint_eq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hH_int (hH_comp.const_mul (q ^ j)⁻¹),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi H 0 hq₀,
    mul_zero, smul_eq_mul]
  have hq0 : q ≠ 0 := hq₀.ne'
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
  rw [pow_succ q j]
  field_simp
  ring

private theorem integral_qLaguerre_moments (n : ℕ) {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    (∀ i < n,
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ i * QCalculus.qLaguerre n α q x * QCalculus.qLaguerreWeight α q x = 0) ∧
    ∫ x in Set.Ioi (0 : ℝ),
      x ^ n * QCalculus.qLaguerre n α q x * QCalculus.qLaguerreWeight α q x ≠ 0 := by
  induction n generalizing α with
  | zero =>
    refine ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        x ^ 0 * QCalculus.qLaguerre 0 α q x * QCalculus.qLaguerreWeight α q x =
      ∫ x in Set.Ioi (0 : ℝ), QCalculus.qLaguerreWeight α q x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
    rw [hcongr]
    exact (integral_qLaguerreWeight_pos hα hq₀ hq₁).ne'
  | succ m ih =>
    have hqInt : QAnalogue.qInt q (m + 1) ≠ 0 := (QCalculus.qInt_pos hq₀.le (Nat.succ_pos m)).ne'
    rcases ih (α := α + 1) (by linarith) with ⟨ih_zero, ih_top⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero =>
        simpa only [pow_zero, one_mul] using integral_qLaguerre_succ_zero hα hq₀ hq₁ m
      | succ j =>
        have hstep := integral_pow_succ_mul_qLaguerre_succ hα hq₀ hq₁ m j
        rw [ih_zero j (Nat.succ_lt_succ_iff.mp hi), mul_zero] at hstep
        exact (mul_eq_zero.mp hstep).resolve_left hqInt
    · have hstep := integral_pow_succ_mul_qLaguerre_succ hα hq₀ hq₁ m m
      have hfac_ne : (1 - (q ^ (m + 1))⁻¹) / (1 - q) ≠ 0 := by
        have hpow_lt : q ^ (m + 1) < 1 := pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m)
        have hinv_gt : 1 < (q ^ (m + 1))⁻¹ := (one_lt_inv₀ (pow_pos hq₀ (m + 1))).mpr hpow_lt
        exact div_ne_zero (sub_ne_zero.mpr hinv_gt.ne) (sub_ne_zero.mpr hq₁.ne')
      intro h0
      rw [h0, mul_zero] at hstep
      exact mul_ne_zero hfac_ne ih_top hstep.symm

private theorem integral_monicQLaguerre_moments (n : ℕ) {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    (∀ i < n,
      ∫ z in Set.Ioi (0 : ℝ),
        z ^ i * (monicQLaguerre n α q).eval z * QCalculus.qLaguerreWeight α q z = 0) ∧
    ∫ z in Set.Ioi (0 : ℝ),
      z ^ n * (monicQLaguerre n α q).eval z * QCalculus.qLaguerreWeight α q z ≠ 0 := by
  let c := (-1 : ℝ) ^ n * (q ^ ((n : ℝ) * (α + (n : ℝ))))⁻¹ * TauCeti.qPochhammer q q n
  have hc_ne : c ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero n (by norm_num))
        (inv_ne_zero (Real.rpow_pos_of_pos hq₀ _).ne'))
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hscale : ∀ i : ℕ,
      ∫ z in Set.Ioi (0 : ℝ),
          z ^ i * (monicQLaguerre n α q).eval z * QCalculus.qLaguerreWeight α q z =
        c * ∫ z in Set.Ioi (0 : ℝ),
          z ^ i * QCalculus.qLaguerre n α q z * QCalculus.qLaguerreWeight α q z := by
    intro i
    have hfun : (fun z ↦ z ^ i * (monicQLaguerre n α q).eval z * QCalculus.qLaguerreWeight α q z) =
        fun z ↦ c * (z ^ i * QCalculus.qLaguerre n α q z * QCalculus.qLaguerreWeight α q z) := by
      ext z
      rw [eval_monicQLaguerre_eq_qLaguerre n α hq₀ hq₁.ne z]
      dsimp only [c]
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
  rcases integral_qLaguerre_moments n hα hq₀ hq₁ with ⟨h0, hne⟩
  exact ⟨fun i hi ↦ by rw [hscale i, h0 i hi, mul_zero],
    by rw [hscale n]; exact mul_ne_zero hc_ne hne⟩

/-- For $1 \le n$, $-1 < \alpha$, and $0 < q < 1$, the monic $q$-Laguerre polynomial
`monicQLaguerre n α q` is orthogonal (quasi-orthogonal of order `0`) on $(0, \infty)$ with respect
to `QCalculus.qLaguerreWeight α q`. -/
theorem isQuasiOrthogonalPolyOn_monicQLaguerre_zero {n : ℕ} {α q : ℝ} (hn : 1 ≤ n) (hα : -1 < α)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsQuasiOrthogonalPolyOn (Set.Ioi 0) (QCalculus.qLaguerreWeight α q) 0 n
      (monicQLaguerre n α q) := by
  rcases integral_monicQLaguerre_moments n hα hq₀ hq₁ with ⟨h0, hne⟩
  rw [isQuasiOrthogonalPolyOn_iff]
  refine ⟨degree_monicQLaguerre n α q, by omega,
    fun i _ ↦ integrableOn_pow_mul_eval_mul_qLaguerreWeight hα hq₀ hq₁ i (monicQLaguerre n α q),
    fun i hi ↦ h0 i (by omega), by simpa only [Nat.sub_zero] using hne⟩

/-- For $-1 < \alpha$ and $0 < q < 1$, the monic $q$-Laguerre polynomial sequence
`fun n ↦ monicQLaguerre n α q` is an orthogonal sequence (quasi-orthogonal of order `0`) on
$(0, \infty)$ with respect to `QCalculus.qLaguerreWeight α q`. -/
theorem isQuasiOrthogonalSeqOn_monicQLaguerre_zero {α q : ℝ} (hα : -1 < α) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    IsQuasiOrthogonalSeqOn (Set.Ioi 0) (QCalculus.qLaguerreWeight α q) 0
      (fun n ↦ monicQLaguerre n α q) := by
  rw [isQuasiOrthogonalSeqOn_iff]
  exact ⟨fun n ↦ degree_monicQLaguerre n α q,
    fun n hn ↦ isQuasiOrthogonalPolyOn_monicQLaguerre_zero hn hα hq₀ hq₁⟩

/-- For $1 \le k$, $-2 < \delta$, and $0 < q < 1$, the parameter-shifted monic $q$-Laguerre sequence
`fun n ↦ monicQLaguerre n (δ + k) q` is orthogonal (quasi-orthogonal of order `0`) on $(0, \infty)$
with respect to `QCalculus.qLaguerreWeight (δ + k) q`. -/
theorem isQuasiOrthogonalSeqOn_monicQLaguerre_shift {k : ℕ} {δ q : ℝ} (hk : 1 ≤ k) (hδ : -2 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsQuasiOrthogonalSeqOn (Set.Ioi 0) (QCalculus.qLaguerreWeight (δ + (k : ℝ)) q) 0
      (fun n ↦ monicQLaguerre n (δ + (k : ℝ)) q) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  exact isQuasiOrthogonalSeqOn_monicQLaguerre_zero (by linarith) hq₀ hq₁

/-! ### Iterated parameter shift, order-`k` quasi-orthogonality, and minimum positive zeros -/

private theorem exists_sum_monicQLaguerre_param_shift {k n : ℕ} (hkn : k ≤ n) (δ : ℝ) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ c : ℕ → ℝ, 0 < c k ∧
      monicQLaguerre n δ q =
        ∑ j ∈ Finset.range (k + 1), C (c j) * monicQLaguerre (n - j) (δ + (k : ℝ)) q := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1, zero_lt_one, ?_⟩
    simp
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hkn) with ⟨c, hc_pos, hsum⟩
    let α' : ℝ := δ + (m : ℝ)
    let d : ℕ → ℝ := fun j ↦ (1 - q ^ (n - j)) / q ^ (α' + 2 * ((n - j : ℕ) : ℝ))
    let c' : ℕ → ℝ := fun j ↦
      (if j ≤ m then c j else 0) + (if j = 0 then 0 else c (j - 1) * d (j - 1))
    have hdm_pos : 0 < d m :=
      div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))) (Real.rpow_pos_of_pos hq₀ _)
    have hc'_top : 0 < c' (m + 1) := by
      simp only [c', Nat.not_succ_le_self, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
        zero_add]
      exact mul_pos hc_pos hdm_pos
    refine ⟨c', hc'_top, ?_⟩
    have hexp : δ + ((m + 1 : ℕ) : ℝ) = α' + 1 := by
      dsimp only [α']
      push_cast
      ring
    rw [hexp, hsum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        C (c j) * monicQLaguerre (n - j) α' q =
          C (c j) * monicQLaguerre (n - j) (α' + 1) q +
            C (c j * d j) * monicQLaguerre (n - (j + 1)) (α' + 1) q := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnj : n - j = (n - (j + 1)) + 1 := by omega
      have hsh := monicQLaguerre_param_shift (n - (j + 1)) α' hq₀
      rw [← hnj] at hsh
      rw [hsh, mul_add, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (m + 1), C (c j) * monicQLaguerre (n - j) (α' + 1) q =
        ∑ j ∈ Finset.range (m + 2),
          C (if j ≤ m then c j else 0) * monicQLaguerre (n - j) (α' + 1) q := by
      rw [Finset.sum_range_succ _ (m + 1)]
      simp only [Nat.not_succ_le_self, ↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hjm]
    have h2 : ∑ j ∈ Finset.range (m + 1), C (c j * d j) * monicQLaguerre (n - (j + 1)) (α' + 1) q =
        ∑ j ∈ Finset.range (m + 2),
          C (if j = 0 then 0 else c (j - 1) * d (j - 1)) *
            monicQLaguerre (n - j) (α' + 1) q := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c', map_add, add_mul]

/-- Quasi-orthogonality of order $k$: for $k < n$, $-k - 1 < \delta$, and $0 < q < 1$, the monic
$q$-Laguerre polynomial `monicQLaguerre n δ q` is quasi-orthogonal of order $k$ and degree $n$ on
$(0, \infty)$ with respect to `QCalculus.qLaguerreWeight (δ + k) q`. -/
theorem isQuasiOrthogonalPolyOn_monicQLaguerre {k n : ℕ} {δ q : ℝ} (hkn : k < n)
    (hδ : -(k : ℝ) - 1 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsQuasiOrthogonalPolyOn (Set.Ioi 0) (QCalculus.qLaguerreWeight (δ + (k : ℝ)) q) k n
      (monicQLaguerre n δ q) := by
  let α : ℝ := δ + (k : ℝ)
  have hα : -1 < α := by dsimp only [α]; linarith
  rcases exists_sum_monicQLaguerre_param_shift hkn.le δ hq₀ hq₁ with ⟨c, hc_pos, hsum⟩
  have hint_poly : ∀ i : ℕ,
      MeasureTheory.IntegrableOn
        (fun z ↦ z ^ i * (monicQLaguerre n δ q).eval z * QCalculus.qLaguerreWeight α q z)
        (Set.Ioi 0) :=
    fun i ↦ integrableOn_pow_mul_eval_mul_qLaguerreWeight hα hq₀ hq₁ i (monicQLaguerre n δ q)
  have hint_expand : ∀ i : ℕ,
      ∫ z in Set.Ioi (0 : ℝ),
          z ^ i * (monicQLaguerre n δ q).eval z * QCalculus.qLaguerreWeight α q z =
        ∑ j ∈ Finset.range (k + 1), c j *
          ∫ z in Set.Ioi (0 : ℝ),
            z ^ i * (monicQLaguerre (n - j) α q).eval z * QCalculus.qLaguerreWeight α q z := by
    intro i
    have hfun : (fun z ↦ z ^ i * (monicQLaguerre n δ q).eval z * QCalculus.qLaguerreWeight α q z) =
        fun z ↦ ∑ j ∈ Finset.range (k + 1),
          c j * (z ^ i * (monicQLaguerre (n - j) α q).eval z *
            QCalculus.qLaguerreWeight α q z) := by
      ext z
      rw [hsum, ← coe_evalRingHom, map_sum, coe_evalRingHom, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← coe_evalRingHom, map_mul, coe_evalRingHom, eval_C]
      ring
    rw [hfun, integral_finset_sum_Ioi _ fun j _ ↦
      (integrableOn_pow_mul_eval_mul_qLaguerreWeight hα hq₀ hq₁ i
        (monicQLaguerre (n - j) α q)).const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
  rw [isQuasiOrthogonalPolyOn_iff]
  refine ⟨degree_monicQLaguerre n δ q, hkn, fun i _ ↦ hint_poly i, fun i hi ↦ ?_, ?_⟩
  · rw [hint_expand i]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(integral_monicQLaguerre_moments (n - j) hα hq₀ hq₁).1 i (by omega), mul_zero]
  · rw [hint_expand (n - k), Finset.sum_range_succ _ k]
    have hlow : ∑ j ∈ Finset.range k, c j *
        ∫ z in Set.Ioi (0 : ℝ),
          z ^ (n - k) * (monicQLaguerre (n - j) α q).eval z * QCalculus.qLaguerreWeight α q z =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [(integral_monicQLaguerre_moments (n - j) hα hq₀ hq₁).1 (n - k) (by omega), mul_zero]
    rw [hlow, zero_add]
    exact mul_ne_zero hc_pos.ne' (integral_monicQLaguerre_moments (n - k) hα hq₀ hq₁).2

/-- For $-k - 1 < \delta$ and $0 < q < 1$, the sequence `fun n ↦ monicQLaguerre n δ q` is a
quasi-orthogonal polynomial sequence of order $k$ on $(0, \infty)$ with respect to
`QCalculus.qLaguerreWeight (δ + k) q`. -/
theorem isQuasiOrthogonalSeqOn_monicQLaguerre {k : ℕ} {δ q : ℝ} (hδ : -(k : ℝ) - 1 < δ)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsQuasiOrthogonalSeqOn (Set.Ioi 0) (QCalculus.qLaguerreWeight (δ + (k : ℝ)) q) k
      (fun n ↦ monicQLaguerre n δ q) := by
  rw [isQuasiOrthogonalSeqOn_iff]
  exact ⟨fun n ↦ degree_monicQLaguerre n δ q,
    fun n hkn ↦ isQuasiOrthogonalPolyOn_monicQLaguerre hkn hδ hq₀ hq₁⟩

/-- For $k < n$, $-k - 1 < \delta$, and $0 < q < 1$, the monic $q$-Laguerre polynomial
`monicQLaguerre n δ q` has at least $n - k$ distinct real zeros in $(0, \infty)$. -/
theorem sub_le_card_rootsIn_monicQLaguerre {k n : ℕ} {δ q : ℝ} (hkn : k < n)
    (hδ : -(k : ℝ) - 1 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    n - k ≤ (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).card :=
  (isQuasiOrthogonalPolyOn_monicQLaguerre hkn hδ hq₀ hq₁).sub_le_card_rootsIn_Ioi
    (continuousOn_qLaguerreWeight hq₀ hq₁)
    (fun _ hz ↦ qLaguerreWeight_pos hq₀ hq₁ hz)
    (fun m _ ↦ integrableOn_pow_mul_qLaguerreWeight (by linarith) hq₀ hq₁ m)

end Papers.arxiv_2108_07517
