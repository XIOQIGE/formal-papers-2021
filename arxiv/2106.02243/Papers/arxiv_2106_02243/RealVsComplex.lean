module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02243.SystemModel
public import Papers.arxiv_2106_02243.GaussianNoise
public import Papers.arxiv_2106_02243.ComplexityReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real vs. Complex Number Operations and Multi-Frequency Diversity Benchmarks

Formalizes Subsection IV-A (Eqs. (22)–(23), Remark 2) and Section V baselines and broadband
diversity benchmarks of `arXiv:2106.02243v1` under standard Lean axioms.

## Main declarations

* `cnoFcOutput`, `cmseCnoRaw`, `integral_normSq_cnoFcOutput_sub_sum_eq_cmseCnoRaw`,
  `integral_normSq_cnoFcOutput_sub_sum_airCompMeasure`: CNO output, unreduced MSE, and its
  measure-theoretic derivation showing doubled noise power.
* `cmseCno`, `cnoAlignedTx`, `sInf_cmseCnoRaw_eq_sInf_cmseCno`: reduced CNO MSE and infimum
  equivalence with `cmseCnoRaw`.
* `cmseCno_sub_cmseNorm`, `cmseNorm_complexToRealVec_eq_cmseCno_half_noise`,
  `cmseNorm_sqrt_two_mul_eq_cmseCno`, `sInf_cmse_le_sInf_cmseCno`, `sInf_cmse_lt_sInf_cmseCno`,
  `sInf_cmse_lt_sInf_cmseCnoRaw`: 3 dB SNR gain and strict optimal-value superiority of RNO.
* `baselineOneRx`, `baselineTwoUniformPower`, `benchmarkChannel`,
  `benchmark_twoFreq_cmse_lt_singleFreq`: Section V baselines and 2-frequency diversity benchmark.

## Source correspondence

* Subsection IV-A, Eq. (22) & Eq. (6) (lines 422–428): `cnoFcOutput`,
  `cmseCnoRaw`, `integral_normSq_cnoFcOutput_sub_sum_eq_cmseCnoRaw`,
  `integral_normSq_cnoFcOutput_sub_sum_airCompMeasure`, `cnoAlignedTx`,
  `sInf_cmseCnoRaw_eq_sInf_cmseCno`.
* Subsection IV-A, Eq. (23) & Remark 2 (lines 428–439): `cmseCno`,
  `cmseCno_sub_cmseNorm`, `cmseNorm_complexToRealVec_eq_cmseCno_half_noise`,
  `cmseNorm_sqrt_two_mul_eq_cmseCno`, `cmseNorm_le_cmseCno`, `cmseNorm_lt_cmseCno`,
  `sInf_cmse_le_sInf_cmseCno`, `sInf_cmse_lt_sInf_cmseCno`, `sInf_cmse_lt_sInf_cmseCnoRaw`.
* Section V (lines 442–491): `baselineOneRx`, `cmse_baselineOneRx_succ`,
  `cmse_baselineOneRx_lt_succ`, `baselineTwoUniformPower`, `sensorPower_eq_of_uniform`,
  `isFeasibleSensorTx_of_uniform`, `benchmarkChannel`, `benchmark_twoFreq_cmse_lt_singleFreq`.
-/

public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators MeasureTheory

private theorem dotProduct_self_nonneg (v : Fin 2 → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-! ### Subsection IV-A: CNO Model and Measure-Theoretic MSE Derivation -/

/-- Complex-number-operation (CNO) linear computation output $r = \sum_{m=1}^M \tilde{g}_m r_m$
at the fusion center using complex scaling factors $\tilde{g}_m \in \mathbb{C}$. -/
def cnoFcOutput {M : ℕ} (gTilde r : Fin M → ℂ) : ℂ := ∑ m : Fin M, gTilde m * r m

/-- Unfolding lemma for `cnoFcOutput`. -/
theorem cnoFcOutput_def {M : ℕ} (gTilde r : Fin M → ℂ) :
    cnoFcOutput gTilde r = ∑ m : Fin M, gTilde m * r m := by rfl

/-- The real part of the CNO fusion center output $\sum_{m=1}^M \tilde{g}_m r_m$ equals the RNO
fusion center output with receive vectors
$[\mathrm{Re}(\tilde{g}_m), -\mathrm{Im}(\tilde{g}_m)]^\top$. -/
theorem cnoFcOutput_re_eq_fcOutput {M : ℕ} (gTilde r : Fin M → ℂ) :
    (cnoFcOutput gTilde r).re =
      fcOutput (fun m ↦ complexToRealVec (starRingEnd ℂ (gTilde m)))
        (fun m ↦ complexToRealVec (r m)) := by
  rw [cnoFcOutput_def, fcOutput_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp [dotProduct, Fin.sum_univ_two, Complex.mul_re, sub_eq_add_neg]

/-- Algebraic decomposition of the CNO estimation error $\sum_{m=1}^M \tilde{g}_m r_m -
\sum_{k=1}^K x_k$ into per-sensor signal alignment residuals and complex-scaled receiver noise. -/
theorem cnoFcOutput_complexChannelOutput_sub_sum {K M : ℕ} (h b : Fin K → Fin M → ℂ)
    (gTilde : Fin M → ℂ) (x : Fin K → ℝ) (n : Fin M → ℂ) :
    cnoFcOutput gTilde (complexChannelOutput h b x n) - ∑ k : Fin K, (x k : ℂ) =
      ∑ k : Fin K, (∑ m : Fin M, gTilde m * h k m * b k m - 1) * (x k : ℂ) +
      ∑ m : Fin M, gTilde m * n m := by
  rw [cnoFcOutput_def]; simp_rw [complexChannelOutput_def, mul_add]; rw [Finset.sum_add_distrib]
  have hsig : (∑ m : Fin M, gTilde m * ∑ k : Fin K, h k m * b k m * (x k : ℂ)) =
      ∑ k : Fin K, (∑ m : Fin M, gTilde m * h k m * b k m) * (x k : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsig, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unreduced CNO computation MSE $\sum_{k=1}^K |\sum_{m=1}^M \tilde{g}_m h_{km} b_{km} - 1|^2 +
\sigma^2 \sum_{m=1}^M |\tilde{g}_m|^2$ obtained directly from $\mathbb{E}[|r - \sum_k x_k|^2]$. -/
noncomputable def cmseCnoRaw {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, Complex.normSq (∑ m : Fin M, gTilde m * h k m * b k m - 1) +
  σ ^ 2 * ∑ m : Fin M, Complex.normSq (gTilde m)

/-- Unfolding lemma for `cmseCnoRaw`. -/
theorem cmseCnoRaw_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseCnoRaw h σ gTilde b =
      ∑ k : Fin K, Complex.normSq (∑ m : Fin M, gTilde m * h k m * b k m - 1) +
      σ ^ 2 * ∑ m : Fin M, Complex.normSq (gTilde m) := by rfl

/-- The unreduced CNO computation MSE `cmseCnoRaw` is always nonnegative. -/
theorem cmseCnoRaw_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) : 0 ≤ cmseCnoRaw h σ gTilde b := by
  rw [cmseCnoRaw_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _)
    (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _))

private theorem integrable_and_integral_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    have ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private theorem integral_sq_sum_orthonormal_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (z : ι → Ω → ℝ) (v : ℝ)
    (hint : ∀ i j : ι, Integrable (fun ω ↦ z i ω * z j ω) μ)
    (hcov : ∀ i j : ι, ∫ ω, z i ω * z j ω ∂μ = if i = j then v else 0) :
    Integrable (fun ω ↦ (∑ i : ι, c i * z i ω) ^ 2) μ ∧
      ∫ ω, (∑ i : ι, c i * z i ω) ^ 2 ∂μ = v * ∑ i : ι, (c i) ^ 2 := by
  have hpt : (fun ω ↦ (∑ i : ι, c i * z i ω) ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (c i * c j) * (z i ω * z j ω) := by
    ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner := fun i : ι ↦ integrable_and_integral_sum μ Finset.univ
    (fun j ω ↦ (c i * c j) * (z i ω * z j ω)) (fun j _ ↦ (hint i j).const_mul _)
  have houter := integrable_and_integral_sum μ Finset.univ _ (fun i _ ↦ (hinner i).1)
  refine ⟨hpt ▸ houter.1, ?_⟩
  rw [hpt, houter.2]; simp_rw [fun i ↦ (hinner i).2, integral_const_mul, hcov]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring

private theorem integral_sq_lincomb_add_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K M : ℕ} (a : Fin K → ℝ) (g : Fin M → Fin 2 → ℝ) (σ : ℝ)
    (x : Fin K → Ω → ℝ) (n : Fin M → Fin 2 → Ω → ℝ)
    (hx_int : ∀ k j : Fin K, Integrable (fun ω ↦ x k ω * x j ω) μ)
    (hn_int : ∀ (m m' : Fin M) (i i' : Fin 2), Integrable (fun ω ↦ n m i ω * n m' i' ω) μ)
    (hxn_int : ∀ (k : Fin K) (m : Fin M) (i : Fin 2), Integrable (fun ω ↦ x k ω * n m i ω) μ)
    (hx_cov : ∀ k j : Fin K, ∫ ω, x k ω * x j ω ∂μ = if k = j then 1 else 0)
    (hn_cov : ∀ (m m' : Fin M) (i i' : Fin 2),
      ∫ ω, n m i ω * n m' i' ω ∂μ = if m = m' ∧ i = i' then σ ^ 2 / 2 else 0)
    (hxn_cov : ∀ (k : Fin K) (m : Fin M) (i : Fin 2), ∫ ω, x k ω * n m i ω ∂μ = 0) :
    Integrable (fun ω ↦ (∑ k : Fin K, a k * x k ω +
        ∑ m : Fin M, dotProduct (g m) (fun i ↦ n m i ω)) ^ 2) μ ∧
      ∫ ω, (∑ k : Fin K, a k * x k ω +
        ∑ m : Fin M, dotProduct (g m) (fun i ↦ n m i ω)) ^ 2 ∂μ =
        ∑ k : Fin K, (a k) ^ 2 + (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m) := by
  let gF : Fin M × Fin 2 → ℝ := fun mi ↦ g mi.1 mi.2
  let nF : Fin M × Fin 2 → Ω → ℝ := fun mi ω ↦ n mi.1 mi.2 ω
  have hsig := integral_sq_sum_orthonormal_aux μ a x 1 hx_int hx_cov
  have hnoise := integral_sq_sum_orthonormal_aux μ gF nF (σ ^ 2 / 2)
    (fun mi mj ↦ hn_int mi.1 mj.1 mi.2 mj.2)
    (fun mi mj ↦ by rw [hn_cov mi.1 mj.1 mi.2 mj.2]; simp [Prod.ext_iff])
  have hcross_pt : (fun ω ↦ (∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gF mi * nF mi ω) =
      fun ω ↦ ∑ k : Fin K, ∑ mi : Fin M × Fin 2, (a k * gF mi) * (x k ω * nF mi ω) := by
    ext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun mi _ ↦ by ring
  have hcross_in := fun k : Fin K ↦ integrable_and_integral_sum μ Finset.univ
    (fun mi ω ↦ (a k * gF mi) * (x k ω * nF mi ω)) (fun mi _ ↦ (hxn_int k mi.1 mi.2).const_mul _)
  have hcross_out := integrable_and_integral_sum μ Finset.univ _ (fun k _ ↦ (hcross_in k).1)
  have hcross_int : Integrable (fun ω ↦
      (∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gF mi * nF mi ω) μ :=
    hcross_pt ▸ hcross_out.1
  have hcross_val : ∫ ω, (∑ k : Fin K, a k * x k ω) *
      ∑ mi : Fin M × Fin 2, gF mi * nF mi ω ∂μ = 0 := by
    have h0 : ∀ (k : Fin K) (mi : Fin M × Fin 2), ∫ ω, x k ω * nF mi ω ∂μ = 0 :=
      fun k mi ↦ hxn_cov k mi.1 mi.2
    rw [hcross_pt, hcross_out.2]
    simp_rw [fun k ↦ (hcross_in k).2, integral_const_mul, h0, mul_zero, Finset.sum_const_zero]
  have hsq : (fun ω ↦ (∑ k : Fin K, a k * x k ω +
        ∑ m : Fin M, dotProduct (g m) (fun i ↦ n m i ω)) ^ 2) =
      fun ω ↦ ((∑ k : Fin K, a k * x k ω) ^ 2 +
        2 * ((∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gF mi * nF mi ω)) +
        (∑ mi : Fin M × Fin 2, gF mi * nF mi ω) ^ 2 := by
    ext ω
    have : (∑ m : Fin M, dotProduct (g m) (fun i ↦ n m i ω)) =
        ∑ mi : Fin M × Fin 2, gF mi * nF mi ω := by rw [Fintype.sum_prod_type]; rfl
    rw [this]; ring
  have h12 : Integrable (fun ω ↦ (∑ k : Fin K, a k * x k ω) ^ 2 +
      2 * ((∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gF mi * nF mi ω)) μ :=
    hsig.1.add (hcross_int.const_mul 2)
  rw [hsq]; refine ⟨h12.add hnoise.1, ?_⟩
  rw [integral_add h12 hnoise.1, integral_add hsig.1 (hcross_int.const_mul 2), integral_const_mul,
    hsig.2, hcross_val, hnoise.2, one_mul, mul_zero, add_zero]
  have hgnorm : ∑ mi : Fin M × Fin 2, (gF mi) ^ 2 = ∑ m : Fin M, dotProduct (g m) (g m) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [gF, dotProduct, Fin.sum_univ_two, sq]
  rw [hgnorm]; ring

/-- Measure-theoretic derivation of the unreduced CNO computation MSE `cmseCnoRaw` from
$\mathbb{E}[|r - \sum_{k=1}^K x_k|^2]$ under orthonormal sensor measurements and circularly
symmetric white receiver noise. Both real and imaginary noise components contribute
$\frac{1}{2} \sigma^2 \sum_{m=1}^M |\tilde{g}_m|^2$, doubling the noise power to
$\sigma^2 \sum_{m=1}^M |\tilde{g}_m|^2$. -/
theorem integral_normSq_cnoFcOutput_sub_sum_eq_cmseCnoRaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) (x : Fin K → Ω → ℝ) (n : Fin M → Ω → ℂ)
    (hx_int : ∀ k j : Fin K, Integrable (fun ω ↦ x k ω * x j ω) μ)
    (hn_int : ∀ (m m' : Fin M) (i i' : Fin 2),
      Integrable (fun ω ↦ complexToRealVec (n m ω) i * complexToRealVec (n m' ω) i') μ)
    (hxn_int : ∀ (k : Fin K) (m : Fin M) (i : Fin 2),
      Integrable (fun ω ↦ x k ω * complexToRealVec (n m ω) i) μ)
    (hx_cov : ∀ k j : Fin K, ∫ ω, x k ω * x j ω ∂μ = if k = j then 1 else 0)
    (hn_cov : ∀ (m m' : Fin M) (i i' : Fin 2),
      ∫ ω, complexToRealVec (n m ω) i * complexToRealVec (n m' ω) i' ∂μ =
        if m = m' ∧ i = i' then σ ^ 2 / 2 else 0)
    (hxn_cov : ∀ (k : Fin K) (m : Fin M) (i : Fin 2),
      ∫ ω, x k ω * complexToRealVec (n m ω) i ∂μ = 0) :
    ∫ ω, Complex.normSq (cnoFcOutput gTilde
          (complexChannelOutput h b (fun k ↦ x k ω) (fun m ↦ n m ω)) -
          ∑ k : Fin K, (x k ω : ℂ)) ∂μ = cmseCnoRaw h σ gTilde b := by
  let a : Fin K → ℂ := fun k ↦ ∑ m : Fin M, gTilde m * h k m * b k m - 1
  let gRe : Fin M → Fin 2 → ℝ := fun m ↦ ![(gTilde m).re, -(gTilde m).im]
  let gIm : Fin M → Fin 2 → ℝ := fun m ↦ ![(gTilde m).im, (gTilde m).re]
  let nR : Fin M → Fin 2 → Ω → ℝ := fun m i ω ↦ complexToRealVec (n m ω) i
  have hre : ∀ ω, (cnoFcOutput gTilde
        (complexChannelOutput h b (fun k ↦ x k ω) (fun m ↦ n m ω)) -
        ∑ k : Fin K, (x k ω : ℂ)).re =
      ∑ k : Fin K, (a k).re * x k ω + ∑ m : Fin M, dotProduct (gRe m) (fun i ↦ nR m i ω) := by
    intro ω; rw [cnoFcOutput_complexChannelOutput_sub_sum, Complex.add_re, Complex.re_sum,
      Complex.re_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [a])
      (Finset.sum_congr rfl fun m _ ↦ by
        simp [gRe, nR, dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring)
  have him : ∀ ω, (cnoFcOutput gTilde
        (complexChannelOutput h b (fun k ↦ x k ω) (fun m ↦ n m ω)) -
        ∑ k : Fin K, (x k ω : ℂ)).im =
      ∑ k : Fin K, (a k).im * x k ω + ∑ m : Fin M, dotProduct (gIm m) (fun i ↦ nR m i ω) := by
    intro ω; rw [cnoFcOutput_complexChannelOutput_sub_sum, Complex.add_im, Complex.im_sum,
      Complex.im_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [a])
      (Finset.sum_congr rfl fun m _ ↦ by
        simp [gIm, nR, dotProduct, Fin.sum_univ_two, Complex.mul_im]; ring)
  have hpt : (fun ω ↦ Complex.normSq (cnoFcOutput gTilde
        (complexChannelOutput h b (fun k ↦ x k ω) (fun m ↦ n m ω)) -
        ∑ k : Fin K, (x k ω : ℂ))) =
      fun ω ↦ (∑ k : Fin K, (a k).re * x k ω +
          ∑ m : Fin M, dotProduct (gRe m) (fun i ↦ nR m i ω)) ^ 2 +
        (∑ k : Fin K, (a k).im * x k ω +
          ∑ m : Fin M, dotProduct (gIm m) (fun i ↦ nR m i ω)) ^ 2 := by
    ext ω; rw [Complex.normSq_apply, ← sq, ← sq, hre ω, him ω]
  have hRe := integral_sq_lincomb_add_noise μ (fun k ↦ (a k).re) gRe σ x nR
    hx_int hn_int hxn_int hx_cov hn_cov hxn_cov
  have hIm := integral_sq_lincomb_add_noise μ (fun k ↦ (a k).im) gIm σ x nR
    hx_int hn_int hxn_int hx_cov hn_cov hxn_cov
  rw [hpt, integral_add hRe.1 hIm.1, hRe.2, hIm.2, cmseCnoRaw_def]
  have hsig : ∑ k : Fin K, (a k).re ^ 2 + ∑ k : Fin K, (a k).im ^ 2 =
      ∑ k : Fin K, Complex.normSq (a k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.normSq_apply]; ring
  have hgRe : ∑ m : Fin M, dotProduct (gRe m) (gRe m) = ∑ m : Fin M, Complex.normSq (gTilde m) :=
    Finset.sum_congr rfl fun m _ ↦ by simp [gRe, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
  have hgIm : ∑ m : Fin M, dotProduct (gIm m) (gIm m) = ∑ m : Fin M, Complex.normSq (gTilde m) :=
    Finset.sum_congr rfl fun m _ ↦ by
      simp [gIm, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]; ring
  rw [hgRe, hgIm]; linarith

/-- Instantiation of the unreduced CNO computation MSE identity on `airCompMeasure K M σ`. -/
theorem integral_normSq_cnoFcOutput_sub_sum_airCompMeasure {K M : ℕ}
    (h : Fin K → Fin M → ℂ) (σ : ℝ) (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    ∫ ω, Complex.normSq (cnoFcOutput gTilde
        (complexChannelOutput h b (fun k ↦ ω.1 k) (fun m ↦ ω.2 m)) -
        ∑ k : Fin K, (ω.1 k : ℂ)) ∂airCompMeasure K M σ = cmseCnoRaw h σ gTilde b :=
  integral_normSq_cnoFcOutput_sub_sum_eq_cmseCnoRaw (airCompMeasure K M σ) h σ gTilde b
    (fun k ω ↦ ω.1 k) (fun m ω ↦ ω.2 m)
    (fun k j ↦ integrable_signal_mul_airCompMeasure σ k j)
    (fun m m' i i' ↦ integrable_noise_mul_airCompMeasure σ m m' i i')
    (fun k m i ↦ integrable_signal_noise_mul_airCompMeasure σ k m i)
    (fun k j ↦ integral_signal_mul_airCompMeasure σ k j)
    (fun m m' i i' ↦ integral_noise_mul_airCompMeasure σ m m' i i')
    (fun k m i ↦ integral_signal_noise_mul_airCompMeasure σ k m i)

/-! ### Reduced CNO Objective, Infimum Equivalence, and Strict RNO Superiority -/

/-- Complex-number-operation (CNO) computation MSE
$\widetilde{\mathrm{CMSE}} = \sum_{k=1}^K (\sum_{m=1}^M |\tilde{g}_m| |h_{km} b_{km}| - 1)^2
+ \sigma^2 \sum_{m=1}^M |\tilde{g}_m|^2$. -/
noncomputable def cmseCno {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, (∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖ - 1) ^ 2 +
  σ ^ 2 * ∑ m : Fin M, ‖gTilde m‖ ^ 2

/-- Unfolding lemma for `cmseCno`. -/
theorem cmseCno_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseCno h σ gTilde b =
      ∑ k : Fin K, (∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖ - 1) ^ 2 +
      σ ^ 2 * ∑ m : Fin M, ‖gTilde m‖ ^ 2 := by rfl

/-- The CNO computation MSE `cmseCno` is always nonnegative. -/
theorem cmseCno_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) : 0 ≤ cmseCno h σ gTilde b := by
  rw [cmseCno_def]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _))

/-- Complex phase-aligned transmit coefficient $\tilde{b}_{km} \in \mathbb{C}$ preserving
$|\tilde{b}_{km}| = |b_{km}|$ while aligning $\tilde{g}_m h_{km} \tilde{b}_{km}$ onto
$|\tilde{g}_m| |h_{km} b_{km}| \in \mathbb{R}_{\ge 0}$. -/
noncomputable def cnoAlignedTx (gm hkm bkm : ℂ) : ℂ :=
  if gm * hkm = 0 then bkm
  else ((‖bkm‖ / ‖gm * hkm‖ : ℝ) : ℂ) * starRingEnd ℂ (gm * hkm)

/-- Unfolding lemma for `cnoAlignedTx`. -/
theorem cnoAlignedTx_def (gm hkm bkm : ℂ) :
    cnoAlignedTx gm hkm bkm =
      if gm * hkm = 0 then bkm
      else ((‖bkm‖ / ‖gm * hkm‖ : ℝ) : ℂ) * starRingEnd ℂ (gm * hkm) := by rfl

/-- Complex phase alignment `cnoAlignedTx` preserves squared modulus $|b_{km}|^2$. -/
theorem normSq_cnoAlignedTx (gm hkm bkm : ℂ) :
    Complex.normSq (cnoAlignedTx gm hkm bkm) = Complex.normSq bkm := by
  rw [cnoAlignedTx_def]; split_ifs with h0
  · rfl
  · have hne : ‖gm * hkm‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    field_simp [hne]

/-- Under `cnoAlignedTx`, $\tilde{g}_m h_{km} \tilde{b}_{km} = |\tilde{g}_m| |h_{km} b_{km}|$. -/
theorem mul_cnoAlignedTx (gm hkm bkm : ℂ) :
    gm * hkm * cnoAlignedTx gm hkm bkm = ((‖gm‖ * ‖hkm * bkm‖ : ℝ) : ℂ) := by
  rw [cnoAlignedTx_def]; split_ifs with h0
  · rw [h0, zero_mul]
    have hnorm : ‖gm‖ * ‖hkm * bkm‖ = 0 := by rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp
    rw [hnorm, Complex.ofReal_zero]
  · have hne : ‖gm‖ * ‖hkm‖ ≠ 0 := by simpa [norm_mul] using norm_ne_zero_iff.mpr h0
    have hconj : (gm * hkm) * starRingEnd ℂ (gm * hkm) = ((‖gm * hkm‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc gm * hkm * (((‖bkm‖ / ‖gm * hkm‖ : ℝ) : ℂ) * starRingEnd ℂ (gm * hkm))
        = ((‖bkm‖ / ‖gm * hkm‖ : ℝ) : ℂ) * ((gm * hkm) * starRingEnd ℂ (gm * hkm)) := by ring
      _ = ((‖bkm‖ / ‖gm * hkm‖ * ‖gm * hkm‖ ^ 2 : ℝ) : ℂ) := by rw [hconj, ← Complex.ofReal_mul]
      _ = ((‖gm‖ * ‖hkm * bkm‖ : ℝ) : ℂ) := by
            congr 1; rw [norm_mul, norm_mul]; field_simp [hne]

/-- Evaluating `cmseCnoRaw` on `cnoAlignedTx` attains the reduced CNO objective `cmseCno`. -/
theorem cmseCnoRaw_cnoAlignedTx {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseCnoRaw h σ gTilde (fun k m ↦ cnoAlignedTx (gTilde m) (h k m) (b k m)) =
      cmseCno h σ gTilde b := by
  rw [cmseCnoRaw_def, cmseCno_def]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [mul_cnoAlignedTx, ← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.normSq_ofReal, sq]
  · congr 1; exact Finset.sum_congr rfl fun m _ ↦ Complex.normSq_eq_norm_sq _

/-- Equivalence of constrained infima between `cmseCnoRaw` and `cmseCno` for any $P \ge 0$. -/
theorem sInf_cmseCnoRaw_eq_sInf_cmseCno {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (σ : ℝ) :
    sInf {v : ℝ | ∃ gTilde b,
        (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
        v = cmseCnoRaw h σ gTilde b} =
      sInf {v : ℝ | ∃ gTilde b,
        (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
        v = cmseCno h σ gTilde b} := by
  have hzero : ∀ k : Fin K, ∑ m : Fin M, Complex.normSq ((0 : Fin K → Fin M → ℂ) k m) ≤ P :=
    fun _ ↦ by simp [hP]
  have hbdd_raw : BddBelow {v : ℝ | ∃ gTilde b,
      (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧ v = cmseCnoRaw h σ gTilde b} :=
    ⟨0, by rintro _ ⟨gTilde, b, _, rfl⟩; exact cmseCnoRaw_nonneg h σ gTilde b⟩
  have hbdd_cno : BddBelow {v : ℝ | ∃ gTilde b,
      (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧ v = cmseCno h σ gTilde b} :=
    ⟨0, by rintro _ ⟨gTilde, b, _, rfl⟩; exact cmseCno_nonneg h σ gTilde b⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨cmseCno h σ 0 0, 0, 0, hzero, rfl⟩ ?_
    rintro _ ⟨gTilde, b, hb, rfl⟩; rw [← cmseCnoRaw_cnoAlignedTx h σ gTilde b]
    exact csInf_le hbdd_raw ⟨gTilde, fun k m ↦ cnoAlignedTx (gTilde m) (h k m) (b k m),
      fun k ↦ by simp_rw [normSq_cnoAlignedTx]; exact hb k, rfl⟩
  · refine le_csInf ⟨cmseCnoRaw h σ 0 0, 0, 0, hzero, rfl⟩ ?_
    rintro _ ⟨gTilde, b, hb, rfl⟩
    let B : Fin K → ℝ := fun k ↦ ∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖
    let b' : Fin K → Fin M → ℂ := fun k m ↦
      if B k ≤ 1 then b k m else (((B k)⁻¹ : ℝ) : ℂ) * b k m
    have hb' : ∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b' k m) ≤ P := fun k ↦ by
      by_cases hB : B k ≤ 1
      · simp only [b', hB, ↓reduceIte]; exact hb k
      · push Not at hB
        have hinv : (B k)⁻¹ ^ 2 ≤ 1 := by
          have h1 := inv_le_one_of_one_le₀ (le_of_lt hB)
          have h0 : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (by linarith); nlinarith
        refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (hb k)
        simp only [b', not_le.mpr hB, ↓reduceIte, map_mul, Complex.normSq_ofReal, ← sq]
        exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hinv
    refine le_trans (csInf_le hbdd_cno ⟨gTilde, b', hb', rfl⟩) ?_
    rw [cmseCno_def, cmseCnoRaw_def]
    rw [show ∑ m : Fin M, ‖gTilde m‖ ^ 2 = ∑ m : Fin M, Complex.normSq (gTilde m) from
      Finset.sum_congr rfl fun m _ ↦ (Complex.normSq_eq_norm_sq _).symm]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
    by_cases hB : B k ≤ 1
    · simp only [b', hB, ↓reduceIte]
      have hre_le : (∑ m : Fin M, gTilde m * h k m * b k m).re ≤ B k := by
        rw [Complex.re_sum]
        exact Finset.sum_le_sum fun m _ ↦ le_trans (Complex.re_le_norm _)
          (by rw [mul_assoc, norm_mul])
      have hsq_re : (B k - 1) ^ 2 ≤ ((∑ m : Fin M, gTilde m * h k m * b k m - 1).re) ^ 2 := by
        rw [Complex.sub_re, Complex.one_re]; nlinarith
      exact le_trans hsq_re (by
        rw [Complex.normSq_apply, ← sq, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    · push Not at hB; have hB_pos : 0 < B k := by linarith
      have hsum_one : ∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b' k m‖ = 1 := by
        have hterm : ∀ m, ‖gTilde m‖ * ‖h k m * b' k m‖ =
            (B k)⁻¹ * (‖gTilde m‖ * ‖h k m * b k m‖) := fun m ↦ by
          simp only [b', not_le.mpr hB, ↓reduceIte]
          rw [← mul_assoc, mul_comm (h k m), mul_assoc, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hB_pos))]; ring
        simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hB_pos)
      rw [hsum_one, sub_self, zero_pow (by norm_num)]; exact Complex.normSq_nonneg _

/-- Exact difference $\widetilde{\mathrm{CMSE}} - \mathrm{CMSE} = \frac{1}{2} \sigma^2
\sum_{m=1}^M |\tilde{g}_m|^2$, showing that RNO halves the effective noise power. -/
theorem cmseCno_sub_cmseNorm {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseCno h σ gTilde b -
      cmseNorm h σ (fun m ↦ complexToRealVec (gTilde m))
        (fun k m ↦ complexToRealVec (b k m)) =
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, ‖gTilde m‖ ^ 2 := by
  rw [cmseCno_def, cmseNorm_def]
  have hsig :
      (∑ k : Fin K, (∑ m : Fin M, vecNorm2 (complexToRealVec (gTilde m)) *
        vecNorm2 ((channelRealMatrix (h k m)).mulVec (complexToRealVec (b k m))) - 1) ^ 2) =
      ∑ k : Fin K, (∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖ - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [vecNorm2_complexToRealVec, channelRealMatrix_mulVec_complexToRealVec,
        vecNorm2_complexToRealVec]
  have hnoise : (∑ m : Fin M, (vecNorm2 (complexToRealVec (gTilde m))) ^ 2) =
      ∑ m : Fin M, ‖gTilde m‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [vecNorm2_complexToRealVec]
  rw [hsig, hnoise]; ring

/-- 3 dB SNR gain equivalence: RNO CMSE at noise $\sigma$ equals CNO CMSE at $\sigma / \sqrt{2}$. -/
theorem cmseNorm_complexToRealVec_eq_cmseCno_half_noise {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (σ : ℝ) (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseNorm h σ (fun m ↦ complexToRealVec (gTilde m))
        (fun k m ↦ complexToRealVec (b k m)) =
      cmseCno h (σ / Real.sqrt 2) gTilde b := by
  have hdiff := cmseCno_sub_cmseNorm h σ gTilde b; rw [cmseCno_def] at hdiff ⊢
  rw [show (σ / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * σ ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
  linarith

/-- Equivalent 3 dB SNR gain: CNO CMSE at noise $\sigma$ equals RNO CMSE at $\sqrt{2} \sigma$. -/
theorem cmseNorm_sqrt_two_mul_eq_cmseCno {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (σ : ℝ) (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseNorm h (Real.sqrt 2 * σ) (fun m ↦ complexToRealVec (gTilde m))
        (fun k m ↦ complexToRealVec (b k m)) = cmseCno h σ gTilde b := by
  rw [cmseNorm_complexToRealVec_eq_cmseCno_half_noise,
    mul_div_cancel_left₀ σ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- RNO computation MSE is never larger than CNO computation MSE with the same magnitudes. -/
theorem cmseNorm_le_cmseCno {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (gTilde : Fin M → ℂ) (b : Fin K → Fin M → ℂ) :
    cmseNorm h σ (fun m ↦ complexToRealVec (gTilde m))
        (fun k m ↦ complexToRealVec (b k m)) ≤ cmseCno h σ gTilde b := by
  have hdiff := cmseCno_sub_cmseNorm h σ gTilde b
  have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, ‖gTilde m‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  linarith

/-- Whenever $\sigma \ne 0$ and $\exists m, \tilde{g}_m \ne 0$, RNO CMSE is strictly smaller than
CNO CMSE. -/
theorem cmseNorm_lt_cmseCno {K M : ℕ} (h : Fin K → Fin M → ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    (gTilde : Fin M → ℂ) (hg : ∃ m : Fin M, gTilde m ≠ 0) (b : Fin K → Fin M → ℂ) :
    cmseNorm h σ (fun m ↦ complexToRealVec (gTilde m))
        (fun k m ↦ complexToRealVec (b k m)) < cmseCno h σ gTilde b := by
  have hdiff := cmseCno_sub_cmseNorm h σ gTilde b; rcases hg with ⟨m₀, hm₀⟩
  have hsum_pos : 0 < ∑ m : Fin M, ‖gTilde m‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm₀))
      (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖gTilde m‖) (Finset.mem_univ m₀))
  linarith [mul_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (sq_pos_of_ne_zero hσ)) hsum_pos]

/-- For any $P \ge 0$, the optimal RNO CMSE is at most the optimal CNO CMSE. -/
theorem sInf_cmse_le_sInf_cmseCno {K M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (h : Fin K → Fin M → ℂ) (σ : ℝ) :
    sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} ≤
      sInf {v : ℝ | ∃ gTilde b,
        (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
        v = cmseCno h σ gTilde b} := by
  rw [← sInf_cmseNorm_eq_sInf_cmse hP h σ]
  have hbdd : BddBelow {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b} :=
    ⟨0, by rintro _ ⟨g, b, _, rfl⟩; exact cmseNorm_nonneg h σ g b⟩
  refine le_csInf ⟨cmseCno h σ 0 0, 0, 0, fun _ ↦ by simp [hP], rfl⟩ ?_
  rintro _ ⟨gTilde, b, hb, rfl⟩
  have hbf : IsFeasibleTx P (fun k m ↦ complexToRealVec (b k m)) := by
    rw [isFeasibleTx_iff]; intro k; rw [sensorPower_complexToRealVec]; exact hb k
  exact le_trans (csInf_le hbdd ⟨fun m ↦ complexToRealVec (gTilde m),
    fun k m ↦ complexToRealVec (b k m), hbf, rfl⟩) (cmseNorm_le_cmseCno h σ gTilde b)

/-- Strict optimal-value superiority of RNO over CNO (Remark 2): whenever $P > 0$, $\sigma \ne 0$,
and at least one channel coefficient is nonzero, the optimal RNO computation MSE is strictly
smaller than the optimal CNO computation MSE. -/
theorem sInf_cmse_lt_sInf_cmseCno {K M : ℕ} {P : ℝ} (hP : 0 < P) {σ : ℝ} (hσ : σ ≠ 0)
    (h : Fin K → Fin M → ℂ) (hh : ∃ k₀ : Fin K, ∃ m₀ : Fin M, h k₀ m₀ ≠ 0) :
    sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} <
      sInf {v : ℝ | ∃ gTilde b,
        (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
        v = cmseCno h σ gTilde b} := by
  let vRno := sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b}
  let vCno := sInf {v : ℝ | ∃ gTilde b,
    (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧ v = cmseCno h σ gTilde b}
  have hle_rv : vRno ≤ vCno := sInf_cmse_le_sInf_cmseCno (le_of_lt hP) h σ
  have hne_cno : {v : ℝ | ∃ gTilde b, (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
      v = cmseCno h σ gTilde b}.Nonempty :=
    ⟨cmseCno h σ 0 0, 0, 0, fun _ ↦ by simp [le_of_lt hP], rfl⟩
  have hbdd_cno : BddBelow {v : ℝ | ∃ gTilde b,
      (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧ v = cmseCno h σ gTilde b} :=
    ⟨0, by rintro _ ⟨gTilde, b, _, rfl⟩; exact cmseCno_nonneg h σ gTilde b⟩
  have hbdd_norm : BddBelow {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmseNorm h σ g b} :=
    ⟨0, by rintro _ ⟨g, b, _, rfl⟩; exact cmseNorm_nonneg h σ g b⟩
  rcases hh with ⟨k₀, m₀, hh₀⟩
  have hsqrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  let r : ℝ := ‖h k₀ m₀‖ * Real.sqrt P
  have hr_pos : 0 < r := mul_pos (norm_pos_iff.mpr hh₀) hsqrtP
  have hden_pos : 0 < r ^ 2 + σ ^ 2 := by positivity
  let t : ℝ := r / (r ^ 2 + σ ^ 2)
  have ht_pos : 0 < t := div_pos hr_pos hden_pos
  let g₀ : Fin M → ℂ := fun m ↦ if m = m₀ then (t : ℂ) else 0
  let b₀ : Fin K → Fin M → ℂ := fun k m ↦ if k = k₀ ∧ m = m₀ then (Real.sqrt P : ℂ) else 0
  have hb₀ : ∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b₀ k m) ≤ P := fun k ↦ by
    by_cases hk : k = k₀
    · rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [b₀, hm])
        (fun h' ↦ absurd (Finset.mem_univ m₀) h')]
      simp [b₀, hk, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt hP)]
    · simp [b₀, hk, le_of_lt hP]
  have hvCno_lt : vCno < (K : ℝ) := by
    have hval : cmseCno h σ g₀ b₀ = (K : ℝ) - r ^ 2 / (r ^ 2 + σ ^ 2) := by
      rw [cmseCno_def]
      have hterm : ∀ k : Fin K, (∑ m : Fin M, ‖g₀ m‖ * ‖h k m * b₀ k m‖ - 1) ^ 2 =
          if k = k₀ then (t * r - 1) ^ 2 else 1 := fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp only [↓reduceIte]
          rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [g₀, hm])
            (fun h' ↦ absurd (Finset.mem_univ m₀) h')]
          simp [g₀, b₀, r, abs_of_pos ht_pos, abs_of_pos hsqrtP]
        · simp [b₀, hk]
      have hsig : ∑ k : Fin K, (∑ m : Fin M, ‖g₀ m‖ * ‖h k m * b₀ k m‖ - 1) ^ 2 =
          ((K : ℝ) - 1) + (t * r - 1) ^ 2 := by
        simp_rw [hterm]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀)]; simp only [↓reduceIte]
        have hrest : ∑ k ∈ Finset.univ.erase k₀, (if k = k₀ then (t * r - 1) ^ 2 else 1) =
            ((Finset.univ.erase k₀).card : ℝ) := by
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦
            absurd heq (Finset.ne_of_mem_erase hk)]; simp
        rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin, Nat.cast_sub (Fin.pos k₀)]; simp
      have hnoise : σ ^ 2 * ∑ m : Fin M, ‖g₀ m‖ ^ 2 = σ ^ 2 * t ^ 2 := by
        congr 1; rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [g₀, hm])
          (fun h' ↦ absurd (Finset.mem_univ m₀) h')]; simp [g₀, abs_of_pos ht_pos]
      rw [hsig, hnoise]; dsimp only [t]; field_simp [ne_of_gt hden_pos]; ring
    linarith [csInf_le hbdd_cno ⟨g₀, b₀, hb₀, rfl⟩, div_pos (sq_pos_of_pos hr_pos) hden_pos]
  let δ : ℝ := (K : ℝ) - vCno
  have hδ : 0 < δ := sub_pos.mpr hvCno_lt
  let C : ℝ := ∑ k : Fin K, ∑ m : Fin M, ‖h k m‖ * Real.sqrt P
  have hC : 0 < C := lt_of_lt_of_le hr_pos (le_trans
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (Finset.mem_univ m₀))
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ k₀)))
  let c₀ : ℝ := δ / (4 * C)
  have hc₀ : 0 < c₀ := div_pos hδ (by positivity)
  let ε : ℝ := min (δ / 2) ((1 / 2 : ℝ) * σ ^ 2 * c₀ ^ 2)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hgap : vRno + ε ≤ vCno := by
    refine le_csInf hne_cno ?_
    rintro _ ⟨gTilde, b, hb, rfl⟩
    let S : ℝ := ∑ m : Fin M, ‖gTilde m‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    by_cases hS : Real.sqrt S < c₀
    · have hlow : (K : ℝ) - 2 * Real.sqrt S * C ≤ cmseCno h σ gTilde b := by
        rw [cmseCno_def]
        have hper_k : ∀ k : Fin K, 1 - 2 * (Real.sqrt S * ∑ m : Fin M, ‖h k m‖ * Real.sqrt P) ≤
            (∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖ - 1) ^ 2 := fun k ↦ by
          have hsum_le : ∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖ ≤
              Real.sqrt S * ∑ m : Fin M, ‖h k m‖ * Real.sqrt P := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
            have hg_le : ‖gTilde m‖ ≤ Real.sqrt S := by
              rw [← Real.sqrt_sq (norm_nonneg _)]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum
                (fun m' _ ↦ sq_nonneg ‖gTilde m'‖) (Finset.mem_univ m))
            have hb_le : ‖b k m‖ ≤ Real.sqrt P := by
              rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt (le_trans ?_ (hb k))
              rw [← Complex.normSq_eq_norm_sq]
              exact Finset.single_le_sum (fun m' _ ↦ Complex.normSq_nonneg (b k m'))
                (Finset.mem_univ m)
            rw [norm_mul]
            exact mul_le_mul hg_le (mul_le_mul_of_nonneg_left hb_le (norm_nonneg _))
              (by positivity) (Real.sqrt_nonneg _)
          nlinarith [sq_nonneg (∑ m : Fin M, ‖gTilde m‖ * ‖h k m * b k m‖)]
        have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hper_k k
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
        have hnoise_nn : 0 ≤ σ ^ 2 * S := mul_nonneg (sq_nonneg σ) hS_nn
        linarith [show 2 * (Real.sqrt S * C) = 2 * Real.sqrt S * C by ring]
      have h2c : 2 * Real.sqrt S * C ≤ δ / 2 := by
        have h2 : 2 * c₀ * C = δ / 2 := by dsimp only [c₀]; field_simp [ne_of_gt hC]; ring
        nlinarith
      linarith [min_le_left (δ / 2) ((1 / 2 : ℝ) * σ ^ 2 * c₀ ^ 2)]
    · push Not at hS
      have hc₀_sq : c₀ ^ 2 ≤ S :=
        le_trans (sq_le_sq' (by linarith [Real.sqrt_nonneg S]) hS) (le_of_eq (Real.sq_sqrt hS_nn))
      have hb_real : IsFeasibleTx P (fun k m ↦ complexToRealVec (b k m)) := by
        rw [isFeasibleTx_iff]; intro k; rw [sensorPower_complexToRealVec]; exact hb k
      have hv_le : vRno ≤ cmseNorm h σ (fun m ↦ complexToRealVec (gTilde m))
          (fun k m ↦ complexToRealVec (b k m)) := by
        change sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} ≤ _
        rw [← sInf_cmseNorm_eq_sInf_cmse (le_of_lt hP) h σ]
        exact csInf_le hbdd_norm
          ⟨fun m ↦ complexToRealVec (gTilde m), fun k m ↦ complexToRealVec (b k m), hb_real, rfl⟩
      have hdiff := cmseCno_sub_cmseNorm h σ gTilde b
      have hng : (1 / 2 : ℝ) * σ ^ 2 * c₀ ^ 2 ≤ (1 / 2 : ℝ) * σ ^ 2 * S :=
        mul_le_mul_of_nonneg_left hc₀_sq (by positivity)
      linarith [min_le_right (δ / 2) ((1 / 2 : ℝ) * σ ^ 2 * c₀ ^ 2)]
  linarith

/-- Strict optimal-value superiority of RNO over `cmseCnoRaw` whenever $P > 0$, $\sigma \ne 0$,
and at least one channel coefficient is nonzero. -/
theorem sInf_cmse_lt_sInf_cmseCnoRaw {K M : ℕ} {P : ℝ} (hP : 0 < P) {σ : ℝ} (hσ : σ ≠ 0)
    (h : Fin K → Fin M → ℂ) (hh : ∃ k₀ : Fin K, ∃ m₀ : Fin M, h k₀ m₀ ≠ 0) :
    sInf {v : ℝ | ∃ g b, IsFeasibleTx P b ∧ v = cmse h σ g b} <
      sInf {v : ℝ | ∃ gTilde b,
        (∀ k : Fin K, ∑ m : Fin M, Complex.normSq (b k m) ≤ P) ∧
        v = cmseCnoRaw h σ gTilde b} := by
  rw [sInf_cmseCnoRaw_eq_sInf_cmseCno (le_of_lt hP) h σ]
  exact sInf_cmse_lt_sInf_cmseCno hP hσ h hh

/-! ### Section V Baseline Policies and Multi-Frequency Diversity Benchmarks -/

/-- Section V Baseline 1 receive scaling policy fixing all $M$ receive vectors to $[1, 0]^\top$. -/
def baselineOneRx (M : ℕ) : Fin M → Fin 2 → ℝ := fun _ ↦ ![1, 0]

/-- Unfolding lemma for `baselineOneRx`. -/
theorem baselineOneRx_def (M : ℕ) : baselineOneRx M = fun _ ↦ ![1, 0] := by rfl

/-- Per-frequency value of `baselineOneRx`. -/
@[simp, grind =]
theorem baselineOneRx_apply (M : ℕ) (m : Fin M) : baselineOneRx M m = ![1, 0] := by rfl

/-- Each frequency channel in `baselineOneRx M` has unit squared Euclidean norm. -/
theorem dotProduct_baselineOneRx_self (M : ℕ) (m : Fin M) :
    dotProduct (baselineOneRx M m) (baselineOneRx M m) = 1 := by simp [dotProduct, Fin.sum_univ_two]

/-- Each frequency channel in `baselineOneRx M` has unit Euclidean norm `vecNorm2`. -/
theorem vecNorm2_baselineOneRx (M : ℕ) (m : Fin M) : vecNorm2 (baselineOneRx M m) = 1 := by
  rw [vecNorm2_def, dotProduct_baselineOneRx_self, Real.sqrt_one]

/-- Under Baseline 1 (`baselineOneRx`), adding an unutilized frequency channel increases the
computation MSE by exactly $\frac{1}{2} \sigma^2$ due to unattenuated receiver noise. -/
theorem cmse_baselineOneRx_succ {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (hExt : Fin K → Fin (M + 1) → ℂ) (σ : ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (bExt : Fin K → Fin (M + 1) → Fin 2 → ℝ)
    (hcast : ∀ (k : Fin K) (m : Fin M),
      (channelRealMatrix (hExt k (Fin.castSucc m))).mulVec (bExt k (Fin.castSucc m)) =
        (channelRealMatrix (h k m)).mulVec (b k m))
    (hlast : ∀ k : Fin K,
      (channelRealMatrix (hExt k (Fin.last M))).mulVec (bExt k (Fin.last M)) = 0) :
    cmse hExt σ (baselineOneRx (M + 1)) bExt =
      cmse h σ (baselineOneRx M) b + (1 / 2 : ℝ) * σ ^ 2 := by
  rw [cmse_def, cmse_def]
  have hsig : (∑ k : Fin K, (∑ m : Fin (M + 1), dotProduct (baselineOneRx (M + 1) m)
        ((channelRealMatrix (hExt k m)).mulVec (bExt k m)) - 1) ^ 2) =
      ∑ k : Fin K, (∑ m : Fin M, dotProduct (baselineOneRx M m)
        ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; rw [Fin.sum_univ_castSucc, hlast k, dotProduct_zero, add_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hcast k m, baselineOneRx_apply, baselineOneRx_apply]
  simp_rw [hsig, dotProduct_baselineOneRx_self]; simp; ring

/-- When $\sigma \ne 0$, Baseline 1 strictly degrades when an unutilized channel is added. -/
theorem cmse_baselineOneRx_lt_succ {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (hExt : Fin K → Fin (M + 1) → ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    (b : Fin K → Fin M → Fin 2 → ℝ) (bExt : Fin K → Fin (M + 1) → Fin 2 → ℝ)
    (hcast : ∀ (k : Fin K) (m : Fin M),
      (channelRealMatrix (hExt k (Fin.castSucc m))).mulVec (bExt k (Fin.castSucc m)) =
        (channelRealMatrix (h k m)).mulVec (b k m))
    (hlast : ∀ k : Fin K,
      (channelRealMatrix (hExt k (Fin.last M))).mulVec (bExt k (Fin.last M)) = 0) :
    cmse h σ (baselineOneRx M) b < cmse hExt σ (baselineOneRx (M + 1)) bExt := by
  rw [cmse_baselineOneRx_succ h hExt σ b bExt hcast hlast]
  linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (sq_pos_of_ne_zero hσ)]

/-- Section V Baseline 2 uniform per-frequency transmit power allocation $P / M$. -/
noncomputable def baselineTwoUniformPower (P : ℝ) (M : ℕ) : ℝ := P / (M : ℝ)

/-- Unfolding lemma for `baselineTwoUniformPower`. -/
theorem baselineTwoUniformPower_def (P : ℝ) (M : ℕ) :
    baselineTwoUniformPower P M = P / (M : ℝ) := by rfl

/-- Uniform per-frequency power allocation $P / M$ across $M > 0$ channels sums to $P$. -/
theorem sensorPower_eq_of_uniform {M : ℕ} (hM : 0 < M) (P : ℝ) (bk : Fin M → Fin 2 → ℝ)
    (hbk : ∀ m : Fin M, dotProduct (bk m) (bk m) = baselineTwoUniformPower P M) :
    sensorPower bk = P := by
  rw [sensorPower_def]; simp_rw [hbk, baselineTwoUniformPower_def]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ P (Nat.cast_ne_zero.mpr (ne_of_gt hM))

/-- Uniform per-frequency power allocation $P / M$ with $P \ge 0$ satisfies `IsFeasibleSensorTx`. -/
theorem isFeasibleSensorTx_of_uniform {M : ℕ} (P : ℝ) (hP : 0 ≤ P) (bk : Fin M → Fin 2 → ℝ)
    (hbk : ∀ m : Fin M, dotProduct (bk m) (bk m) = baselineTwoUniformPower P M) :
    IsFeasibleSensorTx P bk := by
  rw [isFeasibleSensorTx_iff]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [sensorPower_def, hP]
  · exact le_of_eq (sensorPower_eq_of_uniform hM P bk hbk)

/-- Concrete 2-sensor, 2-frequency broadband channel matrix with genuinely complex coefficients
($h_{0,0} = 3 + 4i$, $h_{1,1} = 4 - 3i$, and complementary deep fades $h_{0,1} = h_{1,0} = 0$). -/
noncomputable def benchmarkChannel : Fin 2 → Fin 2 → ℂ :=
  ![![3 + 4 * Complex.I, 0], ![0, 4 - 3 * Complex.I]]

/-- Unfolding lemma for `benchmarkChannel`. -/
theorem benchmarkChannel_def :
    benchmarkChannel = ![![3 + 4 * Complex.I, 0], ![0, 4 - 3 * Complex.I]] := by rfl

/-- Both active sub-carriers of `benchmarkChannel` have non-vanishing imaginary parts. -/
theorem benchmarkChannel_not_real :
    (benchmarkChannel 0 0).im ≠ 0 ∧ (benchmarkChannel 1 1).im ≠ 0 := by
  rw [benchmarkChannel_def]; simp

/-- Phase-aligned two-frequency transmit policy for `benchmarkChannel` under budget $P = 1$. -/
noncomputable def benchmarkTwoFreqTx : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![3 / 5, -4 / 5], ![0, 0]], ![![0, 0], ![4 / 5, 3 / 5]]]

/-- Unfolding lemma for `benchmarkTwoFreqTx`. -/
theorem benchmarkTwoFreqTx_def :
    benchmarkTwoFreqTx = ![![![3 / 5, -4 / 5], ![0, 0]], ![![0, 0], ![4 / 5, 3 / 5]]] := by rfl

/-- `benchmarkTwoFreqTx` satisfies the unit transmit power constraint $P = 1$ for every sensor. -/
theorem isFeasibleTx_benchmarkTwoFreqTx : IsFeasibleTx 1 benchmarkTwoFreqTx := by
  intro k; rw [isFeasibleSensorTx_iff, sensorPower_def, benchmarkTwoFreqTx_def]
  fin_cases k <;> simp [Fin.sum_univ_two, dotProduct] <;> norm_num

/-- One-dimensional aligned receive scaling policy $\mathbf{g}_m = [1/5, 0]^\top$. -/
noncomputable def benchmarkTwoFreqRx : Fin 2 → Fin 2 → ℝ := fun _ ↦ alignedRxVec (1 / 5)

/-- Unfolding lemma for `benchmarkTwoFreqRx`. -/
theorem benchmarkTwoFreqRx_def : benchmarkTwoFreqRx = fun _ ↦ alignedRxVec (1 / 5) := by rfl

/-- At $\sigma = 1$, `(benchmarkTwoFreqRx, benchmarkTwoFreqTx)` achieves CMSE $1 / 25$. -/
theorem cmse_benchmarkTwoFreq :
    cmse benchmarkChannel 1 benchmarkTwoFreqRx benchmarkTwoFreqTx = 1 / 25 := by
  rw [cmse_def, benchmarkChannel_def, benchmarkTwoFreqRx_def, benchmarkTwoFreqTx_def]
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num

/-- Single-frequency transmit policies restricted to channel $0$ incur CMSE $\ge 1$. -/
theorem one_le_cmse_benchmarkChannel_of_freq_zero_only (σ : ℝ) (g : Fin 2 → Fin 2 → ℝ)
    (b : Fin 2 → Fin 2 → Fin 2 → ℝ) (hb : ∀ k : Fin 2, b k 1 = 0) :
    1 ≤ cmse benchmarkChannel σ g b := by
  rw [cmse_eq_sum_sensorLoss_add, Fin.sum_univ_two]
  have h1 : sensorLoss benchmarkChannel g 1 (b 1) = 1 := by
    simp [sensorLoss_def, Fin.sum_univ_two, hb 1, benchmarkChannel_def, Matrix.mulVec, dotProduct]
  have hnoise : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin 2, dotProduct (g m) (g m) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ dotProduct_self_nonneg (g m))
  linarith [sensorLoss_nonneg benchmarkChannel g 0 (b 0)]

/-- Single-frequency transmit policies restricted to channel $1$ incur CMSE $\ge 1$. -/
theorem one_le_cmse_benchmarkChannel_of_freq_one_only (σ : ℝ) (g : Fin 2 → Fin 2 → ℝ)
    (b : Fin 2 → Fin 2 → Fin 2 → ℝ) (hb : ∀ k : Fin 2, b k 0 = 0) :
    1 ≤ cmse benchmarkChannel σ g b := by
  rw [cmse_eq_sum_sensorLoss_add, Fin.sum_univ_two]
  have h0 : sensorLoss benchmarkChannel g 0 (b 0) = 1 := by
    simp [sensorLoss_def, Fin.sum_univ_two, hb 0, benchmarkChannel_def, Matrix.mulVec, dotProduct]
  have hnoise : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin 2, dotProduct (g m) (g m) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ dotProduct_self_nonneg (g m))
  linarith [sensorLoss_nonneg benchmarkChannel g 1 (b 1)]

/-- Intended-domain multi-frequency diversity theorem: on `benchmarkChannel` with $P = 1$ and
$\sigma = 1$, the feasible two-frequency RNO design achieves CMSE $1/25 < 1$, strictly beating
every single-frequency design restricted to channel $0$ or channel $1$. -/
theorem benchmark_twoFreq_cmse_lt_singleFreq (g : Fin 2 → Fin 2 → ℝ)
    (b : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hsingle : (∀ k : Fin 2, b k 1 = 0) ∨ (∀ k : Fin 2, b k 0 = 0)) :
    cmse benchmarkChannel 1 benchmarkTwoFreqRx benchmarkTwoFreqTx <
      cmse benchmarkChannel 1 g b := by
  rw [cmse_benchmarkTwoFreq]
  rcases hsingle with h0 | h1
  · linarith [one_le_cmse_benchmarkChannel_of_freq_zero_only 1 g b h0]
  · linarith [one_le_cmse_benchmarkChannel_of_freq_one_only 1 g b h1]

end Papers.arxiv_2106_02243
