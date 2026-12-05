module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Density Ratios and Autoencoder Communication Rates

This module formalizes Sections I and II (codebook rates) and Section V (experimental rate
parameters) of Letizia and Tonello, *Discriminative Mutual Information Estimation for the Design of
Channel Capacity Driven Autoencoders* (`arXiv:2111.07606v1`), under standard Lean axioms:

1. **Joint-to-marginal density ratio and expected log-density-ratio representation**:
   `densityRatio` $R(x, y) = \frac{d\rho}{d(\rho_1 \otimes \rho_2)}(x, y)$ and
   `channelDensityRatio` for a Markov channel $\mu \otimes_m \kappa$, unit normalization under
   the product of marginals, equality $\log R = \mathrm{llr}(\rho, \rho_1 \otimes \rho_2)$, and the
   integral identities $I(X; Y) = \mathbb{E}_\rho[\log R] = \mathbb{E}_{\rho_1 \otimes \rho_2}
   [R \log R]$.
2. **Communication rate and experimental autoencoder configurations**:
   `commRate M n` ($R = \log_2(M)/n$), `aeBitRate k n` ($k/n$ for $M = 2^k$), monotonicity in $M$,
   antitonicity in $n$, and the two Section V scenarios $\mathrm{AE}(6, 3)$ ($R = 2 > 1$) and
   $\mathrm{AE}(3, 9)$ ($R = 1/3 < 1$).

## Main declarations

* `Papers.arxiv_2111_07606.densityRatio`, `Papers.arxiv_2111_07606.channelDensityRatio`
* `Papers.arxiv_2111_07606.toReal_mutualInfo_eq_integral_log_densityRatio`,
  `Papers.arxiv_2111_07606.toReal_mutualInfo_eq_integral_mul_log_densityRatio`,
  `Papers.arxiv_2111_07606.toReal_channelMutualInfo_eq_integral_log_channelDensityRatio`
* `Papers.arxiv_2111_07606.commRate`, `Papers.arxiv_2111_07606.aeBitRate`,
  `Papers.arxiv_2111_07606.commRate_two_pow`,
  `Papers.arxiv_2111_07606.commRate_ae_6_3`, `Papers.arxiv_2111_07606.commRate_ae_3_9`

## Source correspondence

* `Introduction.tex` Eq. (1) (``), `Theory.tex` Eq. (5) and Eq. (15):
  `densityRatio`, `channelDensityRatio`, `log_densityRatio_eq_llr`, `integral_densityRatio`,
  `toReal_mutualInfo_eq_integral_log_densityRatio`,
  `toReal_mutualInfo_eq_integral_mul_log_densityRatio`,
  `toReal_channelMutualInfo_eq_integral_log_channelDensityRatio`.
* `Autoencoder_MI.tex` Section II (``) line 3 and `Results.tex` Section V
  (``) lines 26 and 44:
  `commRate`, `aeBitRate`, `commRate_two_pow`, `commRate_ae_6_3`, `aeBitRate_6_3`,
  `one_lt_commRate_ae_6_3`, `commRate_ae_3_9`, `aeBitRate_3_9`, `commRate_ae_3_9_mem_Ioo`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section III–IV errata).
-/

public section

namespace Papers.arxiv_2111_07606

open InformationTheory MeasureTheory ProbabilityTheory Real

/-! ### 1. Density Ratio and Expected Log-Density-Ratio Representation of Mutual Information -/

section DensityRatio

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **joint-to-marginal density ratio**
$R(x, y) = \frac{d\rho}{d(\rho_1 \otimes \rho_2)}(x, y)$ of a joint measure $\rho$ on
$\alpha \times \beta$ with respect to the product $\rho_1 \otimes \rho_2$ of its first and second
marginals, evaluated as a real number. -/
noncomputable def densityRatio (ρ : Measure (α × β)) (z : α × β) : ℝ :=
  (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal

/-- Definitional unfolding of `densityRatio` as the real-valued Radon–Nikodym derivative of `ρ`
with respect to `ρ.fst.prod ρ.snd`. -/
theorem densityRatio_def (ρ : Measure (α × β)) (z : α × β) :
    densityRatio ρ z = (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal := by rfl

/-- The density ratio $R(x, y)$ is nonnegative at every point $z \in \alpha \times \beta$. -/
theorem densityRatio_nonneg (ρ : Measure (α × β)) (z : α × β) : 0 ≤ densityRatio ρ z :=
  ENNReal.toReal_nonneg

/-- The density ratio $z \mapsto R(z)$ is measurable on $\alpha \times \beta$. -/
@[fun_prop]
theorem measurable_densityRatio (ρ : Measure (α × β)) : Measurable (densityRatio ρ) :=
  (Measure.measurable_rnDeriv ρ (ρ.fst.prod ρ.snd)).ennreal_toReal

/-- The density ratio $z \mapsto R(z)$ is strongly measurable on $\alpha \times \beta$. -/
@[fun_prop]
theorem stronglyMeasurable_densityRatio (ρ : Measure (α × β)) :
    StronglyMeasurable (densityRatio ρ) :=
  (measurable_densityRatio ρ).stronglyMeasurable

/-- When $\rho$ is mutually singular with respect to the product of its marginals, the density
ratio vanishes $(\rho_1 \otimes \rho_2)$-almost everywhere. -/
theorem densityRatio_eq_zero_ae_of_mutuallySingular {ρ : Measure (α × β)}
    (h : ρ ⟂ₘ ρ.fst.prod ρ.snd) :
    densityRatio ρ =ᵐ[ρ.fst.prod ρ.snd] fun _ ↦ 0 := by
  filter_upwards [h.rnDeriv_ae_eq_zero] with z hz
  simp [densityRatio, hz]

/-- On the zero measure, the density ratio vanishes almost everywhere with respect to the zero
measure and its marginal product. -/
theorem densityRatio_zero :
    densityRatio (0 : Measure (α × β)) =ᵐ[(0 : Measure (α × β)).fst.prod
      (0 : Measure (α × β)).snd] fun _ ↦ 0 :=
  densityRatio_eq_zero_ae_of_mutuallySingular Measure.MutuallySingular.zero_left

/-- For an independent product $\mu \otimes \nu$ of two probability measures, the density ratio
equals $1$ almost everywhere under $\mu \otimes \nu$. -/
theorem densityRatio_prod_ae (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    densityRatio (μ.prod ν) =ᵐ[μ.prod ν] fun _ ↦ 1 := by
  have hprod : (μ.prod ν).fst.prod (μ.prod ν).snd = μ.prod ν := by
    rw [Measure.fst_prod, Measure.snd_prod]
  filter_upwards [Measure.rnDeriv_self (μ.prod ν)] with z hz
  rw [densityRatio_def, hprod, hz, ENNReal.toReal_one]

/-- For a probability measure $\rho$ on $\alpha \times \beta$ with $\rho \ll \rho_1 \otimes \rho_2$,
the density ratio is strictly positive $\rho$-almost everywhere. -/
theorem densityRatio_pos_ae (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (h : ρ ≪ ρ.fst.prod ρ.snd) :
    ∀ᵐ z ∂ρ, 0 < densityRatio ρ z := by
  filter_upwards [Measure.rnDeriv_pos h,
    h.ae_le (Measure.rnDeriv_lt_top ρ (ρ.fst.prod ρ.snd))] with z hpos hlt
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- For any finite measure $\rho$ on $\alpha \times \beta$, the density ratio is integrable with
respect to the product of marginals $\rho_1 \otimes \rho_2$. -/
theorem integrable_densityRatio (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    Integrable (densityRatio ρ) (ρ.fst.prod ρ.snd) :=
  Measure.integrable_toReal_rnDeriv

/-- For a probability measure $\rho$ on $\alpha \times \beta$ that is absolutely continuous with
respect to $\rho_1 \otimes \rho_2$, the density ratio integrates to $1$ under the product of
marginals $\rho_1 \otimes \rho_2$. -/
theorem integral_densityRatio (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (h : ρ ≪ ρ.fst.prod ρ.snd) :
    ∫ z, densityRatio ρ z ∂(ρ.fst.prod ρ.snd) = 1 := by
  simp_rw [densityRatio_def]
  rw [Measure.integral_toReal_rnDeriv h, probReal_univ]

/-- The logarithm of the density ratio coincides pointwise with the log-likelihood ratio
$\mathrm{llr}(\rho, \rho_1 \otimes \rho_2)$. -/
@[simp, grind =]
theorem log_densityRatio_eq_llr (ρ : Measure (α × β)) (z : α × β) :
    Real.log (densityRatio ρ z) = llr ρ (ρ.fst.prod ρ.snd) z := by rfl

/-- **Expected log-density-ratio representation of mutual information**: for a probability measure
$\rho$ on $\alpha \times \beta$ with $\rho \ll \rho_1 \otimes \rho_2$ and finite mutual information
$I(\rho) \ne \infty$, $I(\rho) = \int \log R(z)\,d\rho(z)$. -/
theorem toReal_mutualInfo_eq_integral_log_densityRatio (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (h : ρ ≪ ρ.fst.prod ρ.snd)
    (hmi : InformationTheory.mutualInfo ρ ≠ ⊤) :
    (InformationTheory.mutualInfo ρ).toReal = ∫ z, Real.log (densityRatio ρ z) ∂ρ := by
  rw [InformationTheory.mutualInfo_def] at hmi ⊢
  rw [InformationTheory.toReal_klDiv h (InformationTheory.klDiv_ne_top_iff.mp hmi).2]
  simp [log_densityRatio_eq_llr]

/-- **$f$-divergence representation of mutual information via the density ratio**: for a
probability measure $\rho$ on $\alpha \times \beta$ with $\rho \ll \rho_1 \otimes \rho_2$ and
finite mutual information $I(\rho) \ne \infty$,
$I(\rho) = \int R(z) \log R(z)\,d(\rho_1 \otimes \rho_2)(z)$ corresponding to the KL generator
$f(u) = u \log u$. -/
theorem toReal_mutualInfo_eq_integral_mul_log_densityRatio (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (h : ρ ≪ ρ.fst.prod ρ.snd)
    (hmi : InformationTheory.mutualInfo ρ ≠ ⊤) :
    (InformationTheory.mutualInfo ρ).toReal =
      ∫ z, densityRatio ρ z * Real.log (densityRatio ρ z) ∂(ρ.fst.prod ρ.snd) := by
  rw [toReal_mutualInfo_eq_integral_log_densityRatio ρ h hmi]
  simp_rw [log_densityRatio_eq_llr, densityRatio_def, ← integral_rnDeriv_mul_log h, llr_def]

/-- The **channel density ratio** $R_{\mu, \kappa}(x, y)$ of an input measure $\mu$ on $\alpha$ and
a Markov channel kernel $\kappa : \alpha \leadsto \beta$, defined as the joint-to-marginal density
ratio of their semi-direct product $\mu \otimes_m \kappa$. -/
noncomputable def channelDensityRatio (μ : Measure α) (κ : Kernel α β) (z : α × β) : ℝ :=
  densityRatio (μ ⊗ₘ κ) z

/-- Definitional unfolding of `channelDensityRatio` as `densityRatio (μ ⊗ₘ κ)`. -/
theorem channelDensityRatio_def (μ : Measure α) (κ : Kernel α β) (z : α × β) :
    channelDensityRatio μ κ z = densityRatio (μ ⊗ₘ κ) z := by rfl

/-- The channel density ratio is everywhere nonnegative. -/
theorem channelDensityRatio_nonneg (μ : Measure α) (κ : Kernel α β) (z : α × β) :
    0 ≤ channelDensityRatio μ κ z :=
  densityRatio_nonneg (μ ⊗ₘ κ) z

/-- The channel density ratio $z \mapsto R_{\mu, \kappa}(z)$ is measurable. -/
@[fun_prop]
theorem measurable_channelDensityRatio (μ : Measure α) (κ : Kernel α β) :
    Measurable (channelDensityRatio μ κ) :=
  measurable_densityRatio (μ ⊗ₘ κ)

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel density ratio
is the real Radon–Nikodym derivative of $\mu \otimes_m \kappa$ with respect to
$\mu \otimes (\kappa \circ_m \mu)$. -/
theorem channelDensityRatio_eq_toReal_rnDeriv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (z : α × β) :
    channelDensityRatio μ κ z = ((μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z).toReal := by
  rw [channelDensityRatio_def, densityRatio_def, Measure.fst_compProd, Measure.snd_compProd]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$ with
$\mu \otimes_m \kappa \ll \mu \otimes (\kappa \circ_m \mu)$, the channel density ratio integrates to
$1$ under $\mu \otimes (\kappa \circ_m \mu)$. -/
theorem integral_channelDensityRatio (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] (h : μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ)) :
    ∫ z, channelDensityRatio μ κ z ∂(μ.prod (κ ∘ₘ μ)) = 1 := by
  have h' : μ ⊗ₘ κ ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd := by
    rwa [Measure.fst_compProd, Measure.snd_compProd]
  have hint := integral_densityRatio (μ ⊗ₘ κ) h'
  rwa [Measure.fst_compProd, Measure.snd_compProd] at hint

/-- **Expected log-density-ratio representation of channel mutual information**: for an input
probability measure $\mu$ and a Markov kernel $\kappa$ with
$\mu \otimes_m \kappa \ll \mu \otimes (\kappa \circ_m \mu)$ and finite channel mutual information
$I(\mu, \kappa) \ne \infty$,
$I(\mu, \kappa) = \int \log R_{\mu, \kappa}(z)\,d(\mu \otimes_m \kappa)(z)$. -/
theorem toReal_channelMutualInfo_eq_integral_log_channelDensityRatio (μ : Measure α)
    (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (h : μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ))
    (hmi : InformationTheory.channelMutualInfo μ κ ≠ ⊤) :
    (InformationTheory.channelMutualInfo μ κ).toReal =
      ∫ z, Real.log (channelDensityRatio μ κ z) ∂(μ ⊗ₘ κ) := by
  have h' : μ ⊗ₘ κ ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd := by
    rwa [Measure.fst_compProd, Measure.snd_compProd]
  rw [InformationTheory.channelMutualInfo_def] at hmi ⊢
  simp_rw [channelDensityRatio_def]
  exact toReal_mutualInfo_eq_integral_log_densityRatio (μ ⊗ₘ κ) h' hmi

end DensityRatio

/-! ### 2. Communication Rate and Experimental Autoencoder Configurations -/

section CommunicationRate

/-- The **communication rate** $R = \log_2(M)/n$ (in bits per channel use) of an autoencoder
transmitting one of $M$ messages over $n$ channel uses. -/
noncomputable def commRate (M n : ℕ) : ℝ :=
  Real.logb 2 (M : ℝ) / (n : ℝ)

/-- Definitional unfolding of `commRate` as `Real.logb 2 (M : ℝ) / (n : ℝ)`. -/
theorem commRate_def (M n : ℕ) : commRate M n = Real.logb 2 (M : ℝ) / (n : ℝ) := by rfl

/-- For any codebook size $M \ge 1$ and blocklength $n$, the communication rate is nonnegative. -/
theorem commRate_nonneg {M : ℕ} (hM : 1 ≤ M) (n : ℕ) : 0 ≤ commRate M n := by
  rw [commRate_def]
  exact div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hM)) (Nat.cast_nonneg n)

/-- For any non-degenerate codebook $M > 1$ and positive blocklength $n > 0$, the communication
rate is strictly positive. -/
theorem commRate_pos {M n : ℕ} (hM : 1 < M) (hn : 0 < n) : 0 < commRate M n := by
  rw [commRate_def]
  exact div_pos (Real.logb_pos one_lt_two (by exact_mod_cast hM)) (Nat.cast_pos.mpr hn)

/-- A single-message codebook ($M = 1$) has communication rate $0$. -/
@[simp, grind =]
theorem commRate_one_left (n : ℕ) : commRate 1 n = 0 := by simp [commRate]

/-- The communication rate is monotone increasing in the message alphabet size $M \ge 1$. -/
theorem commRate_mono_left {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (h : M₁ ≤ M₂) (n : ℕ) :
    commRate M₁ n ≤ commRate M₂ n := by
  rw [commRate_def, commRate_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hM₁) (by exact_mod_cast h)

/-- The communication rate is antitone in the number of channel uses $n > 0$ when $M \ge 1$. -/
theorem commRate_anti_right {M n₁ n₂ : ℕ} (hM : 1 ≤ M) (hn₁ : 0 < n₁) (h : n₁ ≤ n₂) :
    commRate M n₂ ≤ commRate M n₁ := by
  rw [commRate_def, commRate_def]
  exact div_le_div_of_nonneg_left (Real.logb_nonneg one_lt_two (by exact_mod_cast hM))
    (Nat.cast_pos.mpr hn₁) (by exact_mod_cast h)

/-- The **bit-input communication rate** $R = k/n$ of an autoencoder configuration
$\mathrm{AE}(k, n)$ encoding $k = \log_2(M)$ input bits ($M = 2^k$ messages) into $n$ channel
uses. -/
noncomputable def aeBitRate (k n : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

/-- Definitional unfolding of `aeBitRate` as `(k : ℝ) / (n : ℝ)`. -/
theorem aeBitRate_def (k n : ℕ) : aeBitRate k n = (k : ℝ) / (n : ℝ) := by rfl

/-- The bit-input rate `aeBitRate k n` is always nonnegative. -/
theorem aeBitRate_nonneg (k n : ℕ) : 0 ≤ aeBitRate k n :=
  div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)

/-- For $k > 0$ and $n > 0$, the bit-input rate `aeBitRate k n` is strictly positive. -/
theorem aeBitRate_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 0 < aeBitRate k n :=
  div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn)

/-- For a power-of-two alphabet $M = 2^k$, the communication rate $\log_2(2^k)/n$ equals the
bit-input rate $k/n$ of $\mathrm{AE}(k, n)$. -/
@[simp, grind =]
theorem commRate_two_pow (k n : ℕ) : commRate (2 ^ k) n = aeBitRate k n := by
  rw [commRate_def, aeBitRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

/-- First experimental autoencoder configuration $\mathrm{AE}(6, 3)$ ($M = 64$ messages over $n = 3$
channel uses): the communication rate is $R = 2$ bits per channel use. -/
theorem commRate_ae_6_3 : commRate 64 3 = 2 := by
  have h64 : (64 : ℕ) = 2 ^ 6 := by norm_num
  rw [h64, commRate_two_pow, aeBitRate_def]
  norm_num

/-- Bit-input rate of the first experimental configuration $\mathrm{AE}(6, 3)$: $R = 6 / 3 = 2$. -/
theorem aeBitRate_6_3 : aeBitRate 6 3 = 2 := by
  rw [aeBitRate_def]
  norm_num

/-- The first experimental scenario $\mathrm{AE}(6, 3)$ operates in the high-rate regime $R > 1$. -/
theorem one_lt_commRate_ae_6_3 : 1 < commRate 64 3 := by
  rw [commRate_ae_6_3]
  norm_num

/-- Second experimental autoencoder configuration $\mathrm{AE}(3, 9)$ ($M = 8$ messages over $n = 9$
channel uses): the communication rate is $R = 1/3$ bits per channel use. -/
theorem commRate_ae_3_9 : commRate 8 9 = 1 / 3 := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, commRate_two_pow, aeBitRate_def]
  norm_num

/-- Bit-input rate of the second experimental configuration $\mathrm{AE}(3, 9)$:
$R = 3 / 9 = 1/3$. -/
theorem aeBitRate_3_9 : aeBitRate 3 9 = 1 / 3 := by
  rw [aeBitRate_def]
  norm_num

/-- The second experimental scenario $\mathrm{AE}(3, 9)$ operates in the low-rate regime
$0 < R < 1$. -/
theorem commRate_ae_3_9_mem_Ioo : commRate 8 9 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [commRate_ae_3_9]
  constructor <;> norm_num

end CommunicationRate

end Papers.arxiv_2111_07606
