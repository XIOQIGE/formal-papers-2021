module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien,
   "Yet another proof of the strong law of large numbers", arXiv:2109.04315v1,
   https://arxiv.org/abs/2109.04315v1 (2021-09-09). Original paper copyright (c) 2021
   Nicolas Curien, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_04315.Duality
public import Papers.arxiv_2109_04315.OptionalSampling

import Mathlib.Probability.Independence.InfinitePi

/-!
# Curien's Duality Proof of Kolmogorov's Strong Law of Large Numbers

Main lemma and Kolmogorov's Strong Law of Large Numbers from Nicolas Curien's *Yet another proof of
the strong law of large numbers* (`arXiv:2109.04315v1`), combining upper truncation of increments,
time-space reversal duality between the positive-axis hitting time and weak descending records, and
martingale optional sampling at truncated hitting times.

## Main declarations

- `Papers.arxiv_2109_04315.ae_bddBelow_walkSum_of_pos_mean`,
  `Papers.arxiv_2109_04315.ae_exists_ereal_iInf_walkSum_eq_of_pos_mean`: Curien's main lemma
  that an i.i.d. integrable real random walk with strictly positive mean is almost surely bounded
  from below (and has a finite infimum in `EReal`).
- `Papers.arxiv_2109_04315.strong_law_ae_curien`,
  `Papers.arxiv_2109_04315.strong_law_ae_curien_div`: Kolmogorov's strong law of large numbers
  for i.i.d. integrable real random variables, proved directly from
  `ae_bddBelow_walkSum_of_pos_mean`.
- `Papers.arxiv_2109_04315.biasedWalkStepMeasure`,
  `Papers.arxiv_2109_04315.biasedWalkStepMeasure_def`,
  `Papers.arxiv_2109_04315.isProbabilityMeasure_biasedWalkStepMeasure`,
  `Papers.arxiv_2109_04315.exists_curien_slln_nontrivial_witness`,
  `Papers.arxiv_2109_04315.curien_duality_sample_path_check`: concrete non-vacuity witness on
  `(ℕ → ℝ, Measure.infinitePi _)` for a fluctuating two-step random walk and deterministic sample
  path check for hitting times and weak descending records.

## Source correspondence

`LLN.tex` (`arXiv:2109.04315v1`):
- Main lemma (`\inf_{n \ge 0} (X_1 + \cdots + X_n)` is almost surely finite when
  `\mathbb{E}[X] > 0`, combining upper truncation, time-space reversal duality, and optional
  sampling): `ae_bddBelow_walkSum_of_pos_mean`, `ae_exists_ereal_iInf_walkSum_eq_of_pos_mean`.
- Kolmogorov's strong law of large numbers (`n^{-1} S_n \to \mathbb{E}[X]` almost surely as
  `n \to \infty`): `strong_law_ae_curien`, `strong_law_ae_curien_div`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PaperLib.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2109_04315

/-! ### Curien's main lemma -/

section MainLemma

/-- Curien's main lemma: if `X : ℕ → Ω → ℝ` is a sequence of independent and identically
distributed integrable random variables with strictly positive expectation `0 < ∫ ω, X 0 ω ∂μ`,
then the partial sums `walkSum X n ω` are `μ`-almost surely bounded from below across `n : ℕ`. -/
theorem ae_bddBelow_walkSum_of_pos_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmean : 0 < ∫ ω, X 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦ walkSum X n ω) := by
  have hint_i : ∀ i, Integrable (X i) μ := fun i ↦ (hident i).integrable_iff.mpr hint
  let Y₀ : ℕ → Ω → ℝ := fun i ↦ (hint_i i).1.mk (X i)
  have hY₀_meas : ∀ i, Measurable (Y₀ i) := fun i ↦ (hint_i i).1.stronglyMeasurable_mk.measurable
  have hae_eq : ∀ i, X i =ᵐ[μ] Y₀ i := fun i ↦ (hint_i i).1.ae_eq_mk
  have hint_Y₀ : Integrable (Y₀ 0) μ := hint.congr (hae_eq 0)
  have hindep_Y₀ : iIndepFun Y₀ μ := hindep.congr hae_eq
  have hident_Y₀ : ∀ i, IdentDistrib (Y₀ i) (Y₀ 0) μ μ := fun i ↦
    ((IdentDistrib.of_ae_eq (hint_i i).aemeasurable (hae_eq i)).symm.trans (hident i)).trans
      (IdentDistrib.of_ae_eq hint.aemeasurable (hae_eq 0))
  have hmean_Y₀ : 0 < ∫ ω, Y₀ 0 ω ∂μ := by
    rwa [← integral_congr_ae (hae_eq 0)]
  obtain ⟨C, hC, htrunc_pos⟩ := exists_pos_integral_truncLt_pos hint_Y₀ hmean_Y₀
  let Y : ℕ → Ω → ℝ := truncLt Y₀ C
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_truncLt (hY₀_meas i) C
  have hint_Y : Integrable (Y 0) μ := integrable_truncLt hint_Y₀ C
  have hindep_Y : iIndepFun Y μ := iIndepFun_truncLt hindep_Y₀ C
  have hident_Y : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    identDistrib_truncLt (hident_Y₀ i) C
  have hbd_Y : ∀ i ω, Y i ω ≤ C := truncLt_le_of_pos Y₀ hC
  have hhit_fin : ∫⁻ ω, ENat.toENNReal (posHittingTime (walkSum Y) ω) ∂μ ≠ ⊤ :=
    lintegral_posHittingTime_ne_top_of_le_const hY_meas hint_Y hindep_Y hident_Y htrunc_pos hC
      hbd_Y
  have hae_bdd_Y : ∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦ walkSum Y n ω) :=
    ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top hindep_Y hident_Y hY_meas hhit_fin
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω = Y₀ i ω := ae_all_iff.mpr hae_eq
  filter_upwards [hae_bdd_Y, hae_all] with ω hbdd hω_eq
  have hbdd_Y₀ : BddBelow (Set.range fun n : ℕ ↦ walkSum Y₀ n ω) :=
    bddBelow_range_walkSum_of_truncLt hC hbdd
  have hwalk_eq : (fun n : ℕ ↦ walkSum X n ω) = fun n : ℕ ↦ walkSum Y₀ n ω := by
    ext n
    rw [walkSum_def, walkSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ hω_eq i
  rwa [hwalk_eq]

/-- Extended-real formulation of Curien's main lemma: if `X : ℕ → Ω → ℝ` is a sequence of
independent and identically distributed integrable random variables with `0 < ∫ ω, X 0 ω ∂μ`, then
`μ`-almost surely the extended-real infimum `⨅ n : ℕ, (walkSum X n ω : EReal)` is a finite real
number. -/
theorem ae_exists_ereal_iInf_walkSum_eq_of_pos_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmean : 0 < ∫ ω, X 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∃ m : ℝ, (⨅ n : ℕ, (walkSum X n ω : EReal)) = (m : EReal) := by
  filter_upwards [ae_bddBelow_walkSum_of_pos_mean X hint hindep hident hmean] with ω hbdd
  let y : EReal := ⨅ n : ℕ, (walkSum X n ω : EReal)
  obtain ⟨b, hb⟩ := hbdd
  have hy_ge : (b : EReal) ≤ y :=
    le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr (hb (Set.mem_range_self n))
  have hy_le : y ≤ ((walkSum X 0 ω : ℝ) : EReal) := iInf_le _ 0
  have hy_ne_bot : y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) hy_ge
  have hy_ne_top : y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hy_le
  exact ⟨y.toReal, (EReal.coe_toReal hy_ne_top hy_ne_bot).symm⟩

end MainLemma

/-! ### Kolmogorov's Strong Law of Large Numbers -/

section StrongLaw

private lemma walkSum_sub_const {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    walkSum (fun i ω' ↦ X i ω' - c) n ω = walkSum X n ω - (n : ℝ) * c := by
  simp [walkSum_def, Finset.sum_sub_distrib]

private lemma walkSum_const_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    walkSum (fun i ω' ↦ c - X i ω') n ω = (n : ℝ) * c - walkSum X n ω := by
  simp [walkSum_def, Finset.sum_sub_distrib]

private lemma ae_bddBelow_shifted_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦
      walkSum X n ω - (n : ℝ) * ((∫ ω', X 0 ω' ∂μ) - ((k + 1 : ℕ) : ℝ)⁻¹)) := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let c : ℝ := (∫ ω', X 0 ω' ∂μ) - ((k + 1 : ℕ) : ℝ)⁻¹
  let Z : ℕ → Ω → ℝ := fun i ω ↦ X i ω - c
  have hint_Z : Integrable (Z 0) μ := hint.sub (integrable_const c)
  have hindep_Z : iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ x - c) fun _ ↦ measurable_id.sub measurable_const
  have hident_Z : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    (hident i).comp (measurable_id.sub measurable_const)
  have hmean_Z : 0 < ∫ ω, Z 0 ω ∂μ := by
    have hint_eq : ∫ ω, Z 0 ω ∂μ = (∫ ω, X 0 ω ∂μ) - c := by
      dsimp only [Z]
      rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul]
    rw [hint_eq]
    dsimp only [c]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    linarith
  filter_upwards [ae_bddBelow_walkSum_of_pos_mean Z hint_Z hindep_Z hident_Z hmean_Z] with ω hbdd
  simpa only [Z, c, walkSum_sub_const] using hbdd

private lemma ae_bddBelow_shifted_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦
      (n : ℝ) * ((∫ ω', X 0 ω' ∂μ) + ((k + 1 : ℕ) : ℝ)⁻¹) - walkSum X n ω) := by
  have hprob : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let c : ℝ := (∫ ω', X 0 ω' ∂μ) + ((k + 1 : ℕ) : ℝ)⁻¹
  let Z : ℕ → Ω → ℝ := fun i ω ↦ c - X i ω
  have hint_Z : Integrable (Z 0) μ := (integrable_const c).sub hint
  have hindep_Z : iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ c - x) fun _ ↦ measurable_const.sub measurable_id
  have hident_Z : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    (hident i).comp (measurable_const.sub measurable_id)
  have hmean_Z : 0 < ∫ ω, Z 0 ω ∂μ := by
    have hint_eq : ∫ ω, Z 0 ω ∂μ = c - ∫ ω, X 0 ω ∂μ := by
      dsimp only [Z]
      rw [integral_sub (integrable_const c) hint, integral_const, probReal_univ, one_smul]
    rw [hint_eq]
    dsimp only [c]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    linarith
  filter_upwards [ae_bddBelow_walkSum_of_pos_mean Z hint_Z hindep_Z hident_Z hmean_Z] with ω hbdd
  simpa only [Z, c, walkSum_const_sub] using hbdd

/-- Kolmogorov's Strong Law of Large Numbers (Curien's proof): for an independent and identically
distributed sequence `X : ℕ → Ω → ℝ` of integrable real-valued random variables, the sample
averages `(n : ℝ)⁻¹ * walkSum X n ω` converge `μ`-almost surely to `∫ ω, X 0 ω ∂μ` as `n → ∞`. -/
theorem strong_law_ae_curien {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * walkSum X n ω) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  let μ₀ : ℝ := ∫ ω, X 0 ω ∂μ
  have hae_low : ∀ᵐ ω ∂μ, ∀ k : ℕ, BddBelow (Set.range fun n : ℕ ↦
      walkSum X n ω - (n : ℝ) * (μ₀ - ((k + 1 : ℕ) : ℝ)⁻¹)) :=
    ae_all_iff.mpr (ae_bddBelow_shifted_lower X hint hindep hident)
  have hae_high : ∀ᵐ ω ∂μ, ∀ k : ℕ, BddBelow (Set.range fun n : ℕ ↦
      (n : ℝ) * (μ₀ + ((k + 1 : ℕ) : ℝ)⁻¹) - walkSum X n ω) :=
    ae_all_iff.mpr (ae_bddBelow_shifted_upper X hint hindep hident)
  filter_upwards [hae_low, hae_high] with ω hlow hhigh
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ < ε / 2 := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using hk
  obtain ⟨m₁, hm₁⟩ := hlow k
  obtain ⟨m₂, hm₂⟩ := hhigh k
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * |m₁| / ε) (2 * |m₂| / ε))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn))
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
  have hN₁ : 2 * |m₁| / ε < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hnN
  have hN₂ : 2 * |m₂| / ε < (n : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hnN
  have hm₁_div : |m₁| * (n : ℝ)⁻¹ < ε / 2 := by
    have hmul : 2 * |m₁| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hN₁
    have hmul' : |m₁| < ε / 2 * (n : ℝ) := by linarith
    exact (mul_inv_lt_iff₀ hn_pos).mpr hmul'
  have hm₂_div : |m₂| * (n : ℝ)⁻¹ < ε / 2 := by
    have hmul : 2 * |m₂| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
    have hmul' : |m₂| < ε / 2 * (n : ℝ) := by linarith
    exact (mul_inv_lt_iff₀ hn_pos).mpr hmul'
  have hlow_n : m₁ ≤ walkSum X n ω - (n : ℝ) * (μ₀ - ((k + 1 : ℕ) : ℝ)⁻¹) :=
    hm₁ (Set.mem_range_self n)
  have hhigh_n : m₂ ≤ (n : ℝ) * (μ₀ + ((k + 1 : ℕ) : ℝ)⁻¹) - walkSum X n ω :=
    hm₂ (Set.mem_range_self n)
  have hlow_mul : m₁ * (n : ℝ)⁻¹ ≤
      (n : ℝ)⁻¹ * walkSum X n ω - (μ₀ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
    have hstep := mul_le_mul_of_nonneg_right hlow_n (inv_nonneg.mpr hn_pos.le)
    have hrhs : (walkSum X n ω - (n : ℝ) * (μ₀ - ((k + 1 : ℕ) : ℝ)⁻¹)) * (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * walkSum X n ω - (μ₀ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      field_simp [hn_pos.ne']
    rwa [hrhs] at hstep
  have hhigh_mul : m₂ * (n : ℝ)⁻¹ ≤
      (μ₀ + ((k + 1 : ℕ) : ℝ)⁻¹) - (n : ℝ)⁻¹ * walkSum X n ω := by
    have hstep := mul_le_mul_of_nonneg_right hhigh_n (inv_nonneg.mpr hn_pos.le)
    have hrhs : ((n : ℝ) * (μ₀ + ((k + 1 : ℕ) : ℝ)⁻¹) - walkSum X n ω) * (n : ℝ)⁻¹ =
        (μ₀ + ((k + 1 : ℕ) : ℝ)⁻¹) - (n : ℝ)⁻¹ * walkSum X n ω := by
      field_simp [hn_pos.ne']
    rwa [hrhs] at hstep
  have hneg_m₁ : -|m₁| * (n : ℝ)⁻¹ ≤ m₁ * (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (neg_abs_le m₁) (inv_nonneg.mpr hn_pos.le)
  have hneg_m₂ : -|m₂| * (n : ℝ)⁻¹ ≤ m₂ * (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (neg_abs_le m₂) (inv_nonneg.mpr hn_pos.le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Division form of `strong_law_ae_curien`: for an independent and identically distributed
sequence `X : ℕ → Ω → ℝ` of integrable real-valued random variables, `walkSum X n ω / (n : ℝ)`
converges `μ`-almost surely to `∫ ω, X 0 ω ∂μ` as `n → ∞`. -/
theorem strong_law_ae_curien_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ walkSum X n ω / (n : ℝ)) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  filter_upwards [strong_law_ae_curien X hint hindep hident] with ω hω
  exact hω.congr fun n ↦ by rw [div_eq_inv_mul]

end StrongLaw

/-! ### Concrete intended-domain non-vacuity and sample-path checks -/

section Witnesses

/-- Biased two-point step law `(2 / 3) • δ_2 + (1 / 3) • δ_{-1}` on `ℝ`, having mean `1` and
strictly positive probability `1 / 3` of a negative step. -/
noncomputable def biasedWalkStepMeasure : Measure ℝ :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

/-- Definitional expansion of `biasedWalkStepMeasure`. -/
theorem biasedWalkStepMeasure_def :
    biasedWalkStepMeasure =
      (2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) :=
  rfl

/-- `biasedWalkStepMeasure` is a probability measure on `ℝ`. -/
scoped instance isProbabilityMeasure_biasedWalkStepMeasure :
    IsProbabilityMeasure biasedWalkStepMeasure := by
  refine ⟨?_⟩
  rw [biasedWalkStepMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  exact ENNReal.div_self (by norm_num) (by simp)

private lemma integrable_id_biasedWalkStepMeasure :
    Integrable (id : ℝ → ℝ) biasedWalkStepMeasure := by
  have h2 : Integrable (id : ℝ → ℝ) (Measure.dirac (2 : ℝ)) :=
    integrable_dirac (a := (2 : ℝ)) (f := id) (by simp)
  have hm1 : Integrable (id : ℝ → ℝ) (Measure.dirac (-1 : ℝ)) :=
    integrable_dirac (a := (-1 : ℝ)) (f := id) (by simp)
  have h23_top : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h13_top : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  rw [biasedWalkStepMeasure_def]
  exact (h2.smul_measure h23_top).add_measure (hm1.smul_measure h13_top)

private lemma integral_id_biasedWalkStepMeasure :
    ∫ x, x ∂biasedWalkStepMeasure = 1 := by
  have h2 : Integrable (id : ℝ → ℝ) (Measure.dirac (2 : ℝ)) :=
    integrable_dirac (a := (2 : ℝ)) (f := id) (by simp)
  have hm1 : Integrable (id : ℝ → ℝ) (Measure.dirac (-1 : ℝ)) :=
    integrable_dirac (a := (-1 : ℝ)) (f := id) (by simp)
  have h23_top : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have h13_top : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hint₁ : Integrable (id : ℝ → ℝ) ((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
    h2.smul_measure h23_top
  have hint₂ : Integrable (id : ℝ → ℝ) ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    hm1.smul_measure h13_top
  rw [biasedWalkStepMeasure_def]
  change ∫ x, id x ∂((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) = 1
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have h23 : ((2 / 3 : ℝ≥0∞).toReal) = (2 : ℝ) / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  have h13 : ((1 / 3 : ℝ≥0∞).toReal) = (1 : ℝ) / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  simp only [id_eq, smul_eq_mul, h23, h13]
  norm_num

/-- Non-vacuity witness on the infinite product probability space
`(ℕ → ℝ, Measure.infinitePi fun _ ↦ biasedWalkStepMeasure)` with coordinate increments
`X i ω := ω i`: all hypotheses of `ae_bddBelow_walkSum_of_pos_mean` and `strong_law_ae_curien` hold
jointly on a genuinely fluctuating walk (`0 < μ {ω | walkSum X 1 ω < 0}`), the step expectation is
`1`, the random walk is almost surely bounded below, and `(n : ℝ)⁻¹ * walkSum X n ω → 1` almost
surely. -/
theorem exists_curien_slln_nontrivial_witness :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ biasedWalkStepMeasure
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧
      Integrable (X 0) μ ∧
      iIndepFun X μ ∧
      (∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ) ∧
      ∫ ω, X 0 ω ∂μ = 1 ∧
      0 < μ {ω | walkSum X 1 ω < 0} ∧
      (∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦ walkSum X n ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * walkSum X n ω) atTop (𝓝 1)) := by
  dsimp only
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ biasedWalkStepMeasure
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmp : ∀ i : ℕ, MeasurePreserving (X i) μ biasedWalkStepMeasure := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ biasedWalkStepMeasure) i
  have hint : Integrable (X 0) μ :=
    (hmp 0).integrable_comp_of_integrable integrable_id_biasedWalkStepMeasure
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ biasedWalkStepMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := (hmp i).map_eq.trans (hmp 0).map_eq.symm }
  have hmean_eq : ∫ ω, X 0 ω ∂μ = 1 := by
    have hmap : ∫ x, x ∂Measure.map (X 0) μ = ∫ ω, X 0 ω ∂μ :=
      integral_map (μ := μ) (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq, integral_id_biasedWalkStepMeasure] at hmap
    exact hmap.symm
  have hmean_pos : 0 < ∫ ω, X 0 ω ∂μ := by rw [hmean_eq]; exact zero_lt_one
  have hfluct : 0 < μ {ω | walkSum X 1 ω < 0} := by
    have hset : {ω : ℕ → ℝ | walkSum X 1 ω < 0} = (X 0) ⁻¹' Set.Iio (0 : ℝ) := by
      ext ω
      simp [X]
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio, (hmp 0).map_eq,
      biasedWalkStepMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_apply, Set.mem_Iio, Pi.one_apply, smul_eq_mul]
    norm_num
  have hbdd : ∀ᵐ ω ∂μ, BddBelow (Set.range fun n : ℕ ↦ walkSum X n ω) :=
    ae_bddBelow_walkSum_of_pos_mean X hint hindep hident hmean_pos
  have hslln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * walkSum X n ω) atTop (𝓝 1) := by
    simpa only [hmean_eq] using strong_law_ae_curien X hint hindep hident
  exact ⟨hprob, hint, hindep, hident, hmean_eq, hfluct, hbdd, hslln⟩

/-- Deterministic sample-path check on the trajectory `ω` with increments `ω 0 = -1`, `ω 1 = -1`,
`ω 2 = 3`, and `ω (k + 3) = 0`: the walk values are `(0, -1, -2, 1, 1, …)`, so the first positive
hitting time is `posHittingTime (walkSum X) ω = 3`, times `0, 1, 2` are weak descending record
times, and time `3` is not a weak descending record time. -/
theorem curien_duality_sample_path_check :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
    let ω : ℕ → ℝ
      | 0 => -1
      | 1 => -1
      | 2 => 3
      | _ + 3 => 0
    posHittingTime (walkSum X) ω = 3 ∧
      IsWeakDescRecord (walkSum X) 0 ω ∧
      IsWeakDescRecord (walkSum X) 1 ω ∧
      IsWeakDescRecord (walkSum X) 2 ω ∧
      ¬ IsWeakDescRecord (walkSum X) 3 ω := by
  dsimp only
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  set ω : ℕ → ℝ := fun n ↦
    match n with
    | 0 => -1
    | 1 => -1
    | 2 => 3
    | _ + 3 => 0
  have hS0 : walkSum X 0 ω = 0 := by simp [X]
  have hS1 : walkSum X 1 ω = -1 := by simp [X, ω]
  have hS2 : walkSum X 2 ω = -2 := by
    rw [walkSum_succ, hS1]
    norm_num [X, ω]
  have hS3 : walkSum X 3 ω = 1 := by
    rw [walkSum_succ, hS2]
    norm_num [X, ω]
  refine ⟨?_, isWeakDescRecord_zero (walkSum X) ω, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [← not_lt]
      intro hlt3
      have hlt3' : ((3 : ℕ) : WithTop ℕ) < posHittingTime (walkSum X) ω := hlt3
      have hle3 : walkSum X 3 ω ≤ 0 := coe_lt_posHittingTime_iff.mp hlt3' 3 le_rfl
      linarith [hS3]
    · have hlt2 : ((2 : ℕ) : WithTop ℕ) < posHittingTime (walkSum X) ω := by
        rw [coe_lt_posHittingTime_iff]
        intro k hk
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
          linarith [hS0, hS1, hS2]
      cases hhit : posHittingTime (walkSum X) ω with
      | top => exact le_top
      | coe m =>
        rw [hhit] at hlt2
        have hm : 3 ≤ m := WithTop.coe_lt_coe.mp hlt2
        change ((3 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ)
        exact WithTop.coe_le_coe.mpr hm
  · rw [isWeakDescRecord_def]
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> linarith [hS0, hS1]
  · rw [isWeakDescRecord_def]
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      linarith [hS0, hS1, hS2]
  · rw [isWeakDescRecord_def]
    intro hrec
    have hle := hrec 0 (Nat.zero_le 3)
    linarith [hS0, hS3]

end Witnesses

end Papers.arxiv_2109_04315
