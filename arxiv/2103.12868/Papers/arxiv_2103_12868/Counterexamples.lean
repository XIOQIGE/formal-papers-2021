module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer McDonald, Yingnan Cui, Joseph E.
   Gaudio, Anuradha M. Annaswamy, "A High-order Tuner for Accelerated Learning and Control",
   arXiv:2103.12868 (v1), https://arxiv.org/abs/2103.12868. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12868.Algorithm
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Formal Counterexamples for Unbounded-Noise Stability and Jensen Steps

This module provides two rigorous counterexamples clarifying the hypotheses and proof steps of
the stochastic high-order tuner stability and convergence analysis:

1. **Unbounded-noise divergence (`heavyTailHotModel`, `exists_hotStochasticModel_ae_unbounded`)**:
   On the canonical infinite product space `ℕ → Bool` equipped with a block-structured Bernoulli
   product measure whose step `k + 1` takes value `r` with probability `1 / (4 * r ^ 2)` in block
   `r ≥ 1` of length `r ^ 2` and `-(p / (1 - p)) * r` otherwise, the noise sequence satisfies
   `E[η_{k+1} | ℱ_k] = 0`, `E[η_{k+1}^2 | ℱ_k] ≤ 1 / 3 ≤ 1`, and `η_k ∈ L^2(P)` at every step,
   with admissible gains `(μ, β, γ) = (1 / 2, 1 / 2, 1 / 32)`. Because `∑_k P(ω_{k+1} = true) = ∞`,
   Borel–Cantelli forces `ω_{k+1} = true` infinitely often almost surely, driving both the
   Lyapunov process `V_k` and `‖ϑ_k - θ^*‖` to be unbounded almost surely. Thus finite conditional
   first and second moments alone do not imply `ϑ - θ^* ∈ ℓ_∞` or convergence to `{V ≤ K}` a.s.
   without an additional bounded-noise or sub-Gaussian tail assumption.
2. **Jensen direction discrepancy (`not_condExp_max_sub_le_max_condExp_sub`)**:
   On the fair-coin probability space `(Bool, ⊤, fairCoinMeasure)` with trivial sub-σ-algebra
   `⊥ ≤ ⊤`, for every `K ≥ 2` the nonnegative variable `V₁ b = if b then K + 2 else K - 2`
   satisfies `max (E[V₁ - K | ⊥] b) 0 = 0 < 1 = E[max (V₁ - K) 0 | ⊥] b`, showing that the
   reversed conditional Jensen step `E[max(V_{k+1} - K, 0) | ℱ_k] ≤ max(E[V_{k+1} - K | ℱ_k], 0)`
   does not hold in general.

## Main declarations

* `Papers.arxiv_2103_12868.heavyTailHotModel`: `HotStochasticModel 1 (ℕ → Bool)` with bounded
  conditional second moments (`σMaxSq = 1`, `dMax = 0`) and unbounded Bernoulli shocks.
* `Papers.arxiv_2103_12868.exists_hotStochasticModel_ae_unbounded`,
  `Papers.arxiv_2103_12868.not_ae_bounded_of_hotStochasticModel`,
  `Papers.arxiv_2103_12868.not_ae_expConverge_Icc_of_hotStochasticModel`: almost-sure unboundedness
  and explicit refutations of the literal almost-sure conclusions of `Theorem 4.1` and
  `Theorem 4.2` under `Eq. (1)`–`Eq. (4)` alone.
* `Papers.arxiv_2103_12868.fairCoinMeasure`,
  `Papers.arxiv_2103_12868.not_condExp_max_sub_le_max_condExp_sub`: explicit counterexample to
  `E[max(V₁ - K, 0) | ⊥] ≤ max(E[V₁ - K | ⊥], 0)` for every `K ≥ 2`.

## Source correspondence

* `arXiv:2103.12868v1` (`main.tex`).
* `Theorem 4.1` (`main.tex:206–275`) and `Theorem 4.2` (`main.tex:281–332`): counterexamples
  `exists_hotStochasticModel_ae_unbounded`, `not_ae_bounded_of_hotStochasticModel`, and
  `not_ae_expConverge_Icc_of_hotStochasticModel` under `Eq. (1)`–`Eq. (4)` (`main.tex:96–104`).
* `main.tex:269` and `main.tex:322–328`: conditional truncation Jensen step refuted by
  `not_condExp_max_sub_le_max_condExp_sub`.
-/

public section

namespace Papers.arxiv_2103_12868

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace MeasureTheory ENNReal Topology

/-! ## 1. Block Schedule and Bernoulli Product Measure -/

section HeavyTailConstruction

private def blockStart (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (i + 1) ^ 2

private lemma blockStart_zero : blockStart 0 = 0 := by
  simp [blockStart]

private lemma blockStart_succ (r : ℕ) : blockStart (r + 1) = blockStart r + (r + 1) ^ 2 := by
  simp [blockStart, Finset.sum_range_succ]

private lemma lt_blockStart_succ (m : ℕ) : m < blockStart (m + 1) := by
  induction m with
  | zero => simp [blockStart]
  | succ m ih =>
    rw [blockStart_succ (m + 1)]
    have hsq : 1 ≤ (m + 2) ^ 2 := by nlinarith
    linarith

private def blockIndex (m : ℕ) : ℕ :=
  Nat.find (⟨m, lt_blockStart_succ m⟩ : ∃ r : ℕ, m < blockStart (r + 1)) + 1

private lemma one_le_blockIndex (m : ℕ) : 1 ≤ blockIndex m :=
  Nat.succ_pos _

private lemma lt_blockStart_blockIndex (m : ℕ) : m < blockStart (blockIndex m) :=
  Nat.find_spec (⟨m, lt_blockStart_succ m⟩ : ∃ r : ℕ, m < blockStart (r + 1))

private lemma blockStart_pred_le (m : ℕ) : blockStart (blockIndex m - 1) ≤ m := by
  unfold blockIndex
  generalize h : Nat.find (⟨m, lt_blockStart_succ m⟩ : ∃ r : ℕ, m < blockStart (r + 1)) = k
  cases k with
  | zero => simp [blockStart_zero]
  | succ k =>
    have hnot : ¬ m < blockStart (k + 1) := by
      have hm := Nat.find_min (⟨m, lt_blockStart_succ m⟩ : ∃ r : ℕ, m < blockStart (r + 1))
        (m := k) (by omega)
      simpa [h] using hm
    exact Nat.not_lt.mp hnot

private lemma blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [blockStart_succ]
  have hsq : 0 < (r + 1) ^ 2 := by positivity
  omega

private lemma blockIndex_of_range {r j : ℕ} (hr : 1 ≤ r) (hj : j < r ^ 2) :
    blockIndex (blockStart (r - 1) + j) = r := by
  set m := blockStart (r - 1) + j
  have hlt : m < blockStart r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [blockStart_succ]
    exact Nat.add_lt_add_left hj _
  have hle : blockStart (r - 1) ≤ m := Nat.le_add_right _ _
  have h1 : blockIndex m ≤ r := by
    by_contra hgt
    have hge : r ≤ blockIndex m - 1 := by omega
    have h2 : blockStart r ≤ blockStart (blockIndex m - 1) := blockStart_strictMono.monotone hge
    exact not_lt.mpr (h2.trans (blockStart_pred_le m)) hlt
  have h2 : r ≤ blockIndex m := by
    by_contra hlt'
    have hle' : blockIndex m ≤ r - 1 := by omega
    have h3 : blockStart (blockIndex m) ≤ blockStart (r - 1) :=
      blockStart_strictMono.monotone hle'
    exact not_lt.mpr (h3.trans hle) (lt_blockStart_blockIndex m)
  omega

private lemma blockIndex_monotone : Monotone blockIndex := by
  intro m n hmn
  by_contra hlt
  have hle : blockIndex n ≤ blockIndex m - 1 := by omega
  have h1 : blockStart (blockIndex n) ≤ blockStart (blockIndex m - 1) :=
    blockStart_strictMono.monotone hle
  have h2 := lt_blockStart_blockIndex n
  have h3 := blockStart_pred_le m
  omega

private lemma tendsto_blockIndex_atTop : Tendsto blockIndex atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun R ↦ ⟨blockStart R, fun m hm ↦ ?_⟩
  by_contra hlt
  have hle : blockIndex m ≤ R := by omega
  have h1 : blockStart (blockIndex m) ≤ blockStart R := blockStart_strictMono.monotone hle
  exact not_lt.mpr (h1.trans hm) (lt_blockStart_blockIndex m)

private def blockProb (m : ℕ) : ℝ :=
  1 / (4 * ((blockIndex m : ℝ) ^ 2))

private def blockAmp (m : ℕ) : ℝ :=
  (blockIndex m : ℝ)

private lemma blockIndex_pos_real (m : ℕ) : (1 : ℝ) ≤ (blockIndex m : ℝ) := by
  exact_mod_cast one_le_blockIndex m

private lemma blockProb_pos (m : ℕ) : 0 < blockProb m := by
  have hr : (1 : ℝ) ≤ (blockIndex m : ℝ) := blockIndex_pos_real m
  unfold blockProb
  positivity

private lemma blockProb_le_quarter (m : ℕ) : blockProb m ≤ 1 / 4 := by
  have hr : (1 : ℝ) ≤ (blockIndex m : ℝ) := blockIndex_pos_real m
  have hsq : (1 : ℝ) ≤ (blockIndex m : ℝ) ^ 2 := by nlinarith
  unfold blockProb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma three_quarters_le_one_sub_blockProb (m : ℕ) : 3 / 4 ≤ 1 - blockProb m := by
  linarith [blockProb_le_quarter m]

private lemma one_sub_blockProb_pos (m : ℕ) : 0 < 1 - blockProb m := by
  linarith [blockProb_le_quarter m]

private lemma blockProb_mul_blockAmp_sq (m : ℕ) :
    blockProb m * (blockAmp m) ^ 2 = 1 / 4 := by
  have hr : (blockIndex m : ℝ) ≠ 0 := by linarith [blockIndex_pos_real m]
  unfold blockProb blockAmp
  field_simp [hr]

private lemma blockAmp_monotone : Monotone blockAmp := by
  intro m n hmn
  exact Nat.cast_le.mpr (blockIndex_monotone hmn)

private lemma blockAmp_pos (m : ℕ) : (1 : ℝ) ≤ blockAmp m :=
  blockIndex_pos_real m

private def bernoulliCoin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

private lemma isProbabilityMeasure_bernoulliCoin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliCoin p) := by
  constructor
  simp only [bernoulliCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

private lemma bernoulliCoin_singleton_true {p : ℝ} :
    bernoulliCoin p {true} = ENNReal.ofReal p := by
  simp [bernoulliCoin]

private lemma integral_bernoulliCoin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliCoin p) = (1 - p) * f false + p * f true := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top
  rw [bernoulliCoin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

private instance instIsProbabilityMeasureBernoulliCoin (m : ℕ) :
    IsProbabilityMeasure (bernoulliCoin (blockProb m)) :=
  isProbabilityMeasure_bernoulliCoin (blockProb_pos m).le
    ((blockProb_le_quarter m).trans (by norm_num))

private def heavyMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun m ↦ bernoulliCoin (blockProb m)

private instance instIsProbabilityMeasureHeavyMeasure : IsProbabilityMeasure heavyMeasure := by
  unfold heavyMeasure
  infer_instance

private lemma heavyMeasure_eval_true (m : ℕ) :
    heavyMeasure {ω : ℕ → Bool | ω m = true} = ENNReal.ofReal (blockProb m) := by
  have hset : {ω : ℕ → Bool | ω m = true} = (fun ω : ℕ → Bool ↦ ω m) ⁻¹' {true} := by
    ext ω; simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply m) (MeasurableSet.singleton true)]
  unfold heavyMeasure
  rw [Measure.infinitePi_map_eval]
  exact bernoulliCoin_singleton_true

private lemma sum_blockProb_blockStart (R : ℕ) :
    ∑ m ∈ Finset.range (blockStart R), blockProb m = (R : ℝ) / 4 := by
  induction R with
  | zero => simp [blockStart_zero]
  | succ R ih =>
    rw [blockStart_succ, Finset.sum_range_add, ih]
    have hblock :
        ∑ j ∈ Finset.range ((R + 1) ^ 2), blockProb (blockStart R + j) = 1 / 4 := by
      have hterm : ∀ j ∈ Finset.range ((R + 1) ^ 2),
          blockProb (blockStart R + j) = 1 / (4 * ((R + 1 : ℝ) ^ 2)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hidx : blockIndex (blockStart R + j) = R + 1 := by
          simpa using blockIndex_of_range (r := R + 1) (Nat.succ_pos R) hj
        unfold blockProb
        rw [hidx]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR : ((R + 1 : ℝ) ^ 2) ≠ 0 := by positivity
      push_cast
      field_simp [hR]
    rw [hblock]
    push_cast
    ring

private lemma tsum_heavyMeasure_succ_eq_top :
    (∑' k : ℕ, heavyMeasure {ω : ℕ → Bool | ω (k + 1) = true}) = ⊤ := by
  by_contra hne
  have hsum : Summable (fun k : ℕ ↦ blockProb (k + 1)) := by
    refine (ENNReal.summable_toReal hne).congr fun k ↦ ?_
    rw [heavyMeasure_eval_true, ENNReal.toReal_ofReal (blockProb_pos (k + 1)).le]
  obtain ⟨R, hR⟩ := exists_nat_gt (4 * (∑' k : ℕ, blockProb (k + 1)) + 2)
  have hR1 : 1 ≤ R + 1 := Nat.succ_pos R
  have hstart : 1 ≤ blockStart (R + 1) := by
    have h1 := blockStart_strictMono (show 0 < R + 1 by omega)
    rw [blockStart_zero] at h1
    omega
  have hpartial :
      ∑ k ∈ Finset.range (blockStart (R + 1) - 1), blockProb (k + 1) ≤
        ∑' k : ℕ, blockProb (k + 1) :=
    hsum.sum_le_tsum _ (fun k _ ↦ (blockProb_pos (k + 1)).le)
  have hshift :
      ∑ m ∈ Finset.range (blockStart (R + 1)), blockProb m =
        blockProb 0 + ∑ k ∈ Finset.range (blockStart (R + 1) - 1), blockProb (k + 1) := by
    have heq : blockStart (R + 1) = (blockStart (R + 1) - 1) + 1 := by omega
    conv_lhs => rw [heq, Finset.sum_range_succ']
    ring
  have h0 : blockProb 0 ≤ 1 / 4 := blockProb_le_quarter 0
  rw [sum_blockProb_blockStart] at hshift
  push_cast at hshift
  linarith

private lemma ae_frequently_succ_true :
    ∀ᵐ ω ∂heavyMeasure, Filter.Frequently (fun k ↦ ω (k + 1) = true) atTop := by
  let E : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω (k + 1) = true}
  have hmeas : ∀ k, MeasurableSet (E k) := by
    intro k
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {true})
    exact (measurable_pi_apply (k + 1)) (MeasurableSet.singleton true)
  have hindep_coord : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) heavyMeasure :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep : iIndepSet E heavyMeasure := by
    have hindep_shift : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω (k + 1)) heavyMeasure :=
      hindep_coord.precomp (add_left_injective 1)
    refine hindep_shift.iIndepSets'.iIndepSet_of_mem (fun k ↦ ?_) hmeas
    change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (k + 1)) ⊤]
      ((fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {true})
    exact (comap_measurable (m := (⊤ : MeasurableSpace Bool))
      (fun ω : ℕ → Bool ↦ ω (k + 1))) (MeasurableSet.singleton true)
  have hlim : heavyMeasure (limsup E atTop) = 1 :=
    measure_limsup_eq_one hmeas hindep tsum_heavyMeasure_succ_eq_top
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion] at hlim ⊢
  have hmeas_lim : MeasurableSet (⋂ n : ℕ, ⋃ i ≥ n, E i) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hmeas _
  rw [← prob_compl_eq_zero_iff hmeas_lim] at hlim
  rw [ae_iff]
  convert hlim using 2
  ext ω
  simp [E, Filter.frequently_atTop]

/-! ## 2. Heavy-Tail High-Order Tuner Model -/

private def heavyParams : HotParams := ⟨1 / 2, 1 / 2, 1 / 32⟩

private lemma heavyParams_isAdmissible : heavyParams.IsAdmissible := by
  rw [HotParams.isAdmissible_iff]
  norm_num [heavyParams]

private def heavyFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := ⨆ i ≤ k, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) ⊤
  mono' _ _ hij := iSup₂_mono' fun m hm ↦ ⟨m, hm.trans hij, le_rfl⟩
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma measurable_coord_filtration {i k : ℕ} (hik : i ≤ k) :
    Measurable[heavyFiltration k] (fun ω : ℕ → Bool ↦ ω i) := by
  have hle : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) ⊤ ≤ heavyFiltration k :=
    le_iSup₂ (f := fun j (_ : j ≤ k) ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) ⊤) i hik
  exact (comap_measurable (m := (⊤ : MeasurableSpace Bool)) (fun ω : ℕ → Bool ↦ ω i)).mono hle
    le_rfl

private def heavyPhi (_ : ℕ) (_ : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

private def heavyEtaStep (m : ℕ) (b : Bool) : ℝ :=
  if b then blockAmp m else -(blockProb m / (1 - blockProb m)) * blockAmp m

private def heavyEta : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 0
  | k + 1, ω => heavyEtaStep (k + 1) (ω (k + 1))

private def heavySigmaSqStep (m : ℕ) : ℝ :=
  (blockProb m / (1 - blockProb m)) * (blockAmp m) ^ 2

private lemma heavySigmaSqStep_nonneg (m : ℕ) : 0 ≤ heavySigmaSqStep m := by
  have hp := blockProb_pos m
  have h1p := one_sub_blockProb_pos m
  unfold heavySigmaSqStep
  positivity

private lemma heavySigmaSqStep_le_one (m : ℕ) : heavySigmaSqStep m ≤ 1 := by
  unfold heavySigmaSqStep
  rw [mul_comm, ← mul_div_assoc, mul_comm (blockAmp m ^ 2), blockProb_mul_blockAmp_sq]
  have h34 := three_quarters_le_one_sub_blockProb m
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma integral_heavyEtaStep (m : ℕ) :
    ∫ b, heavyEtaStep m b ∂(bernoulliCoin (blockProb m)) = 0 := by
  rw [integral_bernoulliCoin (blockProb_pos m).le ((blockProb_le_quarter m).trans (by norm_num))]
  have h1p : 1 - blockProb m ≠ 0 := (one_sub_blockProb_pos m).ne'
  unfold heavyEtaStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [h1p]
  ring

private lemma integral_heavyEtaStep_sq (m : ℕ) :
    ∫ b, (heavyEtaStep m b) ^ 2 ∂(bernoulliCoin (blockProb m)) = heavySigmaSqStep m := by
  rw [integral_bernoulliCoin (blockProb_pos m).le ((blockProb_le_quarter m).trans (by norm_num))]
  have h1p : 1 - blockProb m ≠ 0 := (one_sub_blockProb_pos m).ne'
  unfold heavyEtaStep heavySigmaSqStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [h1p]
  ring

private lemma condExp_comp_eval_succ (k : ℕ) (f : Bool → ℝ) :
    heavyMeasure[fun ω : ℕ → Bool ↦ f (ω (k + 1)) | heavyFiltration k] =ᵐ[heavyMeasure]
      fun _ ↦ ∫ b, f b ∂(bernoulliCoin (blockProb (k + 1))) := by
  let mCoord : ℕ → MeasurableSpace (ℕ → Bool) :=
    fun i ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) ⊤
  have hle_coord : ∀ i, mCoord i ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := fun i ↦
    (measurable_pi_apply i).comap_le
  have hindep_coord : iIndep mCoord heavyMeasure :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hdisj : Disjoint ({k + 1} : Set ℕ) {i | i ≤ k} :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hindep_sup := indep_iSup_of_disjoint hle_coord hindep_coord hdisj
  have hleft : (⨆ i ∈ ({k + 1} : Set ℕ), mCoord i) = mCoord (k + 1) := iSup_singleton
  have hright : (⨆ i ∈ ({i | i ≤ k} : Set ℕ), mCoord i) = heavyFiltration k := rfl
  rw [hleft, hright] at hindep_sup
  have hsm : StronglyMeasurable[mCoord (k + 1)] (fun ω : ℕ → Bool ↦ f (ω (k + 1))) :=
    (measurable_from_top.comp
      (@comap_measurable (ℕ → Bool) Bool ⊤ (fun ω : ℕ → Bool ↦ ω (k + 1)))).stronglyMeasurable
  refine (condExp_indep_eq (hle_coord (k + 1)) (heavyFiltration.le k) hsm hindep_sup).trans ?_
  refine ae_of_all _ fun _ ↦ ?_
  rw [← integral_map (measurable_pi_apply (k + 1)).aemeasurable
    (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).aestronglyMeasurable]
  unfold heavyMeasure
  rw [Measure.infinitePi_map_eval]

private lemma memLp_heavyEta (m : ℕ) : MemLp (heavyEta m) 2 heavyMeasure := by
  cases m with
  | zero => exact MemLp.zero
  | succ k =>
    have hf : MemLp (heavyEtaStep (k + 1)) 2
        (heavyMeasure.map (fun ω : ℕ → Bool ↦ ω (k + 1))) :=
      MemLp.of_discrete
    exact hf.comp_of_map (measurable_pi_apply (k + 1)).aemeasurable

private def heavyState :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  | 0, _ => (0, 0)
  | k + 1, ω =>
      let st := heavyState k ω
      (thetaNext heavyParams (heavyPhi k ω) 0 0 st.1 st.2 (heavyEta (k + 1) ω),
        varthetaNext heavyParams (heavyPhi k ω) 0 0 st.1 st.2 (heavyEta (k + 1) ω))

private lemma heavyPhi_normFactor : normFactor (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 2 := by
  rw [normFactor_def]
  simp
  norm_num

private lemma stronglyMeasurable_heavyRegGrad {m : MeasurableSpace (ℕ → Bool)}
    {u : (ℕ → Bool) → EuclideanSpace ℝ (Fin 1)} {e : (ℕ → Bool) → ℝ}
    (hu : StronglyMeasurable[m] u) (he : StronglyMeasurable[m] e) (k : ℕ) :
    StronglyMeasurable[m]
      fun ω ↦ regGrad heavyParams (heavyPhi k ω) 0 0 (u ω) (e ω) := by
  have hφ : StronglyMeasurable[m] (heavyPhi k) := stronglyMeasurable_const
  have h0 : StronglyMeasurable[m] (fun _ : ℕ → Bool ↦ (0 : EuclideanSpace ℝ (Fin 1))) :=
    stronglyMeasurable_const
  have hinner : StronglyMeasurable[m] (fun ω ↦ ⟪u ω - 0, heavyPhi k ω⟫_ℝ) :=
    continuous_inner.comp_stronglyMeasurable ((hu.sub h0).prodMk hφ)
  have heq :
      (fun ω ↦ regGrad heavyParams (heavyPhi k ω) 0 0 (u ω) (e ω)) =
      fun ω ↦ (2 : ℝ)⁻¹ • ((⟪u ω - 0, heavyPhi k ω⟫_ℝ - e ω) • heavyPhi k ω) +
        heavyParams.μ • (u ω - 0) := by
    funext ω
    rw [regGrad_def, noisyLossGrad_def]
    have hnf : normFactor (heavyPhi k ω) = 2 := heavyPhi_normFactor
    rw [hnf]
  rw [heq]
  exact (((hinner.sub he).smul hφ).const_smul (2 : ℝ)⁻¹).add ((hu.sub h0).const_smul heavyParams.μ)

private lemma stronglyAdapted_heavyState :
    ∀ k, StronglyMeasurable[heavyFiltration k] (fun ω ↦ (heavyState k ω).1) ∧
      StronglyMeasurable[heavyFiltration k] (fun ω ↦ (heavyState k ω).2) := by
  intro k
  induction k with
  | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ k ih =>
    have hθk : StronglyMeasurable[heavyFiltration (k + 1)] (fun ω ↦ (heavyState k ω).1) :=
      ih.1.mono (heavyFiltration.mono (Nat.le_succ k))
    have hϑk : StronglyMeasurable[heavyFiltration (k + 1)] (fun ω ↦ (heavyState k ω).2) :=
      ih.2.mono (heavyFiltration.mono (Nat.le_succ k))
    have hηk : StronglyMeasurable[heavyFiltration (k + 1)] (heavyEta (k + 1)) := by
      change StronglyMeasurable[heavyFiltration (k + 1)]
        ((heavyEtaStep (k + 1)) ∘ fun ω : ℕ → Bool ↦ ω (k + 1))
      exact ((@Measurable.of_discrete Bool ℝ ⊤ _ _ _).comp
        (measurable_coord_filtration le_rfl)).stronglyMeasurable
    have hreg := stronglyMeasurable_heavyRegGrad hθk hηk k
    have htb : StronglyMeasurable[heavyFiltration (k + 1)]
        (fun ω ↦ thetaBar heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1
          (heavyEta (k + 1) ω)) := by
      have heq :
          (fun ω ↦ thetaBar heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1
            (heavyEta (k + 1) ω)) =
          fun ω ↦ (heavyState k ω).1 -
            (heavyParams.γ * heavyParams.β) •
              regGrad heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1 (heavyEta (k + 1) ω) := by
        funext ω; rw [thetaBar_def]
      rw [heq]
      exact hθk.sub (hreg.const_smul (heavyParams.γ * heavyParams.β))
    have hθ_succ :
        StronglyMeasurable[heavyFiltration (k + 1)] (fun ω ↦ (heavyState (k + 1) ω).1) := by
      have heq :
          (fun ω ↦ (heavyState (k + 1) ω).1) =
          fun ω ↦ thetaBar heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1 (heavyEta (k + 1) ω) -
            heavyParams.β •
              (thetaBar heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1 (heavyEta (k + 1) ω) -
                (heavyState k ω).2) := by
        funext ω
        change thetaNext heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1 (heavyState k ω).2
          (heavyEta (k + 1) ω) = _
        rw [thetaNext_def]
      rw [heq]
      exact htb.sub ((htb.sub hϑk).const_smul heavyParams.β)
    have hreg' := stronglyMeasurable_heavyRegGrad hθ_succ hηk k
    have hϑ_succ :
        StronglyMeasurable[heavyFiltration (k + 1)] (fun ω ↦ (heavyState (k + 1) ω).2) := by
      have heq :
          (fun ω ↦ (heavyState (k + 1) ω).2) =
          fun ω ↦ (heavyState k ω).2 -
            heavyParams.γ •
              regGrad heavyParams (heavyPhi k ω) 0 0 (heavyState (k + 1) ω).1
                (heavyEta (k + 1) ω) := by
        funext ω
        change varthetaNext heavyParams (heavyPhi k ω) 0 0 (heavyState k ω).1 (heavyState k ω).2
          (heavyEta (k + 1) ω) = _
        rw [varthetaNext_def]
        rfl
      rw [heq]
      exact hϑk.sub (hreg'.const_smul heavyParams.γ)
    exact ⟨hθ_succ, hϑ_succ⟩

/-- Heavy-tailed Bernoulli stochastic linear regression model on `ℕ → Bool` satisfying all
conditional first- and second-moment bounds (`dMax = 0`, `σMaxSq = 1`) and parameter
admissibility, while generating unbounded rare shocks. -/
@[nolint defsWithUnderscore]
def heavyTailHotModel : HotStochasticModel 1 (ℕ → Bool) where
  mΩ := inferInstance
  P := heavyMeasure
  prob := instIsProbabilityMeasureHeavyMeasure
  ℱ := heavyFiltration
  params := heavyParams
  params_admissible := heavyParams_isAdmissible
  θStar := 0
  θ₀ := 0
  φ := heavyPhi
  φ_adapted _ := stronglyMeasurable_const
  η := heavyEta
  d _ _ := 0
  σSq m _ := heavySigmaSqStep m
  dMax := 0
  σMaxSq := 1
  η_memLp := memLp_heavyEta
  condExp_η k := by
    refine (condExp_comp_eval_succ k (heavyEtaStep (k + 1))).trans ?_
    exact ae_of_all _ fun _ ↦ integral_heavyEtaStep (k + 1)
  condExp_η_sq k := by
    refine (condExp_comp_eval_succ k (fun b ↦ (heavyEtaStep (k + 1) b) ^ 2)).trans ?_
    exact ae_of_all _ fun _ ↦ integral_heavyEtaStep_sq (k + 1)
  abs_d_le _ := ae_of_all _ fun _ ↦ by norm_num
  σSq_le m := ae_of_all _ fun _ ↦ heavySigmaSqStep_le_one m
  θ k ω := (heavyState k ω).1
  ϑ k ω := (heavyState k ω).2
  θ_init_L2 := MemLp.zero
  ϑ_init_L2 := MemLp.zero
  θ_adapted k := (stronglyAdapted_heavyState k).1
  ϑ_adapted k := (stronglyAdapted_heavyState k).2
  θ_succ _ _ := rfl
  ϑ_succ _ _ := rfl

private lemma heavyTailHotModel_P : heavyTailHotModel.P = heavyMeasure := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_params : heavyTailHotModel.params = heavyParams := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_θStar : heavyTailHotModel.θStar = 0 := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_θ₀ : heavyTailHotModel.θ₀ = 0 := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_φ (k : ℕ) (ω : ℕ → Bool) :
    heavyTailHotModel.φ k ω = heavyPhi k ω := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_η (k : ℕ) (ω : ℕ → Bool) :
    heavyTailHotModel.η k ω = heavyEta k ω := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_θ (k : ℕ) (ω : ℕ → Bool) :
    heavyTailHotModel.θ k ω = (heavyState k ω).1 := by
  unfold heavyTailHotModel; rfl

private lemma heavyTailHotModel_ϑ (k : ℕ) (ω : ℕ → Bool) :
    heavyTailHotModel.ϑ k ω = (heavyState k ω).2 := by
  unfold heavyTailHotModel; rfl

/-! ## 3. Trajectory Explosion and Almost-Sure Unboundedness -/

private lemma heavy_coord_succ (k : ℕ) (ω : ℕ → Bool) :
    (heavyTailHotModel.θ (k + 1) ω) 0 =
      (63 / 128 : ℝ) * (heavyTailHotModel.θ k ω) 0 +
        (1 / 2 : ℝ) * (heavyTailHotModel.ϑ k ω) 0 +
        (1 / 256 : ℝ) * heavyTailHotModel.η (k + 1) ω ∧
    (heavyTailHotModel.ϑ (k + 1) ω) 0 =
      (heavyTailHotModel.ϑ k ω) 0 -
        (1 / 32 : ℝ) * (heavyTailHotModel.θ (k + 1) ω) 0 +
        (1 / 64 : ℝ) * heavyTailHotModel.η (k + 1) ω := by
  have hθ_eq := heavyTailHotModel.θ_succ k ω
  have hϑ_eq := heavyTailHotModel.ϑ_succ k ω
  have hreg_coord (v : EuclideanSpace ℝ (Fin 1)) (e : ℝ) :
      (regGrad heavyParams (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 v e) 0 =
        v 0 - (1 / 2 : ℝ) * e := by
    rw [regGrad_def, noisyLossGrad_def, heavyPhi_normFactor, EuclideanSpace.inner_single_right]
    dsimp only [heavyParams]
    simp only [sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conj_trivial, one_mul]
    have he0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    rw [he0]
    ring
  have hθ1 :
      (heavyTailHotModel.θ (k + 1) ω) 0 =
        (63 / 128 : ℝ) * (heavyTailHotModel.θ k ω) 0 +
          (1 / 2 : ℝ) * (heavyTailHotModel.ϑ k ω) 0 +
          (1 / 256 : ℝ) * heavyTailHotModel.η (k + 1) ω := by
    rw [hθ_eq, thetaNext_def, thetaBar_def]
    simp only [heavyTailHotModel_params, heavyTailHotModel_θStar, heavyTailHotModel_θ₀,
      heavyTailHotModel_φ, heavyTailHotModel_η, heavyTailHotModel_θ, heavyTailHotModel_ϑ]
    dsimp only [heavyPhi]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hreg_coord]
    dsimp only [heavyParams]
    ring
  have hϑ1 :
      (heavyTailHotModel.ϑ (k + 1) ω) 0 =
        (heavyTailHotModel.ϑ k ω) 0 -
          (1 / 32 : ℝ) * (heavyTailHotModel.θ (k + 1) ω) 0 +
          (1 / 64 : ℝ) * heavyTailHotModel.η (k + 1) ω := by
    rw [hϑ_eq, varthetaNext_def, ← hθ_eq]
    simp only [heavyTailHotModel_params, heavyTailHotModel_θStar, heavyTailHotModel_θ₀,
      heavyTailHotModel_φ, heavyTailHotModel_η, heavyTailHotModel_θ, heavyTailHotModel_ϑ]
    dsimp only [heavyPhi]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hreg_coord]
    dsimp only [heavyParams]
    ring
  exact ⟨hθ1, hϑ1⟩

private lemma heavyEta_le_blockAmp (m : ℕ) (ω : ℕ → Bool) :
    heavyTailHotModel.η m ω ≤ blockAmp m := by
  rw [heavyTailHotModel_η]
  cases m with
  | zero =>
    change (0 : ℝ) ≤ blockAmp 0
    linarith [blockAmp_pos 0]
  | succ k =>
    change heavyEtaStep (k + 1) (ω (k + 1)) ≤ blockAmp (k + 1)
    unfold heavyEtaStep
    split_ifs
    · exact le_rfl
    · have hp := blockProb_pos (k + 1)
      have h1p := one_sub_blockProb_pos (k + 1)
      have hA := blockAmp_pos (k + 1)
      have hneg : -(blockProb (k + 1) / (1 - blockProb (k + 1))) * blockAmp (k + 1) ≤ 0 := by
        nlinarith [div_nonneg hp.le h1p.le]
      linarith

private lemma heavy_theta_coord_le_of_vartheta_bound {ω : ℕ → Bool} {C : ℝ} (hC : 0 ≤ C)
    (hϑ : ∀ k, |(heavyTailHotModel.ϑ k ω) 0| ≤ C) (k : ℕ) :
    (heavyTailHotModel.θ k ω) 0 ≤ (1 / 128 : ℝ) * blockAmp k + C := by
  induction k with
  | zero =>
    rw [heavyTailHotModel_θ]
    have h0 : (heavyState 0 ω).1 0 = 0 := by simp [heavyState]
    rw [h0]
    linarith [blockAmp_pos 0]
  | succ k ih =>
    have hstep := (heavy_coord_succ k ω).1
    have hϑk : (heavyTailHotModel.ϑ k ω) 0 ≤ C := (le_abs_self _).trans (hϑ k)
    have hηk : heavyTailHotModel.η (k + 1) ω ≤ blockAmp (k + 1) :=
      heavyEta_le_blockAmp (k + 1) ω
    have hamp : blockAmp k ≤ blockAmp (k + 1) := blockAmp_monotone (Nat.le_succ k)
    have hA0 : 0 ≤ blockAmp (k + 1) := zero_le_one.trans (blockAmp_pos (k + 1))
    have ih' : (heavyTailHotModel.θ k ω) 0 ≤ (1 / 128 : ℝ) * blockAmp (k + 1) + C := by
      linarith
    linarith

private lemma not_bddAbove_vartheta_of_frequently {ω : ℕ → Bool}
    (hfreq : Filter.Frequently (fun k ↦ ω (k + 1) = true) atTop) :
    ¬ BddAbove (Set.range fun k ↦ ‖heavyTailHotModel.ϑ k ω - heavyTailHotModel.θStar‖) := by
  rintro ⟨B, hB⟩
  set C := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  have hϑ : ∀ k, |(heavyTailHotModel.ϑ k ω) 0| ≤ C := by
    intro k
    have hcoord : |(heavyTailHotModel.ϑ k ω) 0| ≤ ‖heavyTailHotModel.ϑ k ω‖ := by
      simpa using PiLp.norm_apply_le (heavyTailHotModel.ϑ k ω) 0
    have hnorm : ‖heavyTailHotModel.ϑ k ω‖ ≤ B := by
      have hk := hB ⟨k, rfl⟩
      simpa [heavyTailHotModel_θStar] using hk
    exact hcoord.trans (hnorm.trans (le_max_left B 0))
  have hthresh : ∀ᶠ k in atTop, (65 * C) * (128 / 63 : ℝ) < blockAmp (k + 1) := by
    have htend : Tendsto (fun k ↦ blockAmp (k + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_blockIndex_atTop.comp (tendsto_add_atTop_nat 1))
    exact htend.eventually_gt_atTop _
  obtain ⟨k, htrue, hbig⟩ := (hfreq.and_eventually hthresh).exists
  have hη : heavyTailHotModel.η (k + 1) ω = blockAmp (k + 1) := by
    rw [heavyTailHotModel_η]
    change heavyEtaStep (k + 1) (ω (k + 1)) = blockAmp (k + 1)
    simp [heavyEtaStep, htrue]
  have hy_diff :
      (heavyTailHotModel.ϑ (k + 1) ω) 0 - (heavyTailHotModel.ϑ k ω) 0 ≤ 2 * C := by
    linarith [(le_abs_self _).trans (hϑ (k + 1)), (neg_le_abs _).trans (hϑ k)]
  have hstep2 := (heavy_coord_succ k ω).2
  have hlow : (1 / 2 : ℝ) * blockAmp (k + 1) - 64 * C ≤ (heavyTailHotModel.θ (k + 1) ω) 0 := by
    linarith
  have hhigh := heavy_theta_coord_le_of_vartheta_bound hC hϑ (k + 1)
  linarith

/-- Almost-sure unboundedness of both the Lyapunov process `M.lyapProcess k ω` and the parameter
error norm `‖M.ϑ k ω - M.θStar‖` for `M = heavyTailHotModel`. -/
theorem heavyTailHotModel_ae_unbounded :
    ∀ᵐ ω ∂heavyTailHotModel.P,
      ¬ BddAbove (Set.range fun k ↦ heavyTailHotModel.lyapProcess k ω) ∧
      ¬ BddAbove (Set.range fun k ↦ ‖heavyTailHotModel.ϑ k ω - heavyTailHotModel.θStar‖) := by
  rw [heavyTailHotModel_P]
  refine ae_frequently_succ_true.mono fun ω hfreq ↦ ?_
  have hϑ_unbdd := not_bddAbove_vartheta_of_frequently hfreq
  refine ⟨?_, hϑ_unbdd⟩
  rintro ⟨B, hB⟩
  apply hϑ_unbdd
  refine ⟨Real.sqrt (heavyTailHotModel.params.γ * max B 0), ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := norm_vartheta_sub_thetaStar_le heavyTailHotModel.params_admissible.γ_pos
    heavyTailHotModel.θStar (heavyTailHotModel.θ k ω) (heavyTailHotModel.ϑ k ω)
  have h2 : heavyTailHotModel.lyapProcess k ω ≤ max B 0 :=
    (hB ⟨k, rfl⟩).trans (le_max_left B 0)
  rw [HotStochasticModel.lyapProcess_def] at h2
  exact h1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2
    heavyTailHotModel.params_admissible.γ_pos.le))

/-- Existence of a stochastic linear regression model satisfying all standing assumptions of
`HotStochasticModel` (`E[η_{k+1} | ℱ_k] = 0`, `E[η_{k+1}^2 | ℱ_k] ≤ 1`, `η_k ∈ L^2`) for which
both `M.lyapProcess k ω` and `‖M.ϑ k ω - M.θStar‖` are almost surely unbounded. -/
theorem exists_hotStochasticModel_ae_unbounded :
    ∃ M : HotStochasticModel 1 (ℕ → Bool),
      ∀ᵐ ω ∂M.P,
        ¬ BddAbove (Set.range fun k ↦ M.lyapProcess k ω) ∧
        ¬ BddAbove (Set.range fun k ↦ ‖M.ϑ k ω - M.θStar‖) :=
  ⟨heavyTailHotModel, heavyTailHotModel_ae_unbounded⟩

/-- Explicit refutation of `Theorem 4.1` (`main.tex:206–209`) under `Eq. (1)`–`Eq. (4)` alone:
there exists a non-degenerate `HotStochasticModel 1 (ℕ → Bool)` with `dMax = 0`, `σMaxSq = 1`, and
zero initial states for which almost-sure `ℓ_∞` boundedness fails. -/
theorem not_ae_bounded_of_hotStochasticModel :
    ∃ M : HotStochasticModel 1 (ℕ → Bool),
      M.dMax = 0 ∧ M.σMaxSq = 1 ∧ (∀ ω, M.θ 0 ω = 0 ∧ M.ϑ 0 ω = 0) ∧
        ¬ (∀ᵐ ω ∂M.P,
          BddAbove (Set.range fun k ↦ ‖M.ϑ k ω - M.θStar‖) ∧
          BddAbove (Set.range fun k ↦ ‖M.θ k ω - M.ϑ k ω‖)) := by
  refine ⟨heavyTailHotModel, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ?_⟩
  let _ : MeasurableSpace (ℕ → Bool) := heavyTailHotModel.mΩ
  have : IsProbabilityMeasure heavyTailHotModel.P := heavyTailHotModel.prob
  have hfalse : ∀ᵐ (_ : ℕ → Bool) ∂heavyTailHotModel.P, False := by
    filter_upwards [heavyTailHotModel_ae_unbounded, h] with ω ⟨_, h_unbdd⟩ ⟨h_bdd, _⟩
    exact h_unbdd h_bdd
  exact hfalse.exists.choose_spec

/-- Explicit refutation of `Theorem 4.2` (`main.tex:281–284`) under `Eq. (1)`–`Eq. (4)` alone:
for `M = heavyTailHotModel`, almost every path fails to converge to `[0, K]` for every `K ≥ 0`,
and in particular fails exponential convergence of `max (V_k - K) 0` to `0` for every
`α ∈ (0, driftC1 M.params)` and `K = expSetBoundK ... α`. -/
theorem not_ae_expConverge_Icc_of_hotStochasticModel :
    ∃ M : HotStochasticModel 1 (ℕ → Bool),
      M.dMax = 0 ∧ M.σMaxSq = 1 ∧ (∀ ω, M.θ 0 ω = 0 ∧ M.ϑ 0 ω = 0) ∧
      (∀ᵐ ω ∂M.P, ∀ K : ℝ, 0 ≤ K →
        ¬ Tendsto (fun k ↦ Metric.infDist (M.lyapProcess k ω) (Set.Icc 0 K)) atTop (𝓝 0)) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) (driftC1 M.params),
        let K := expSetBoundK (driftC1 M.params) (driftC2 M.dMax)
          (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) α
        ¬ (∀ᵐ ω ∂M.P, ∃ C ≥ (0 : ℝ), ∀ k : ℕ,
          max (M.lyapProcess k ω - K) 0 ≤ C * (1 - α) ^ k)) := by
  refine ⟨heavyTailHotModel, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine heavyTailHotModel_ae_unbounded.mono fun ω ⟨h_unbdd, _⟩ K hK htend ↦ ?_
    have hne : (Set.Icc (0 : ℝ) K).Nonempty := ⟨0, le_rfl, hK⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    let B₀ := Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
      fun k ↦ heavyTailHotModel.lyapProcess k ω
    apply h_unbdd
    refine ⟨max B₀ (K + 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N₀
    · exact (Finset.le_sup' (fun j ↦ heavyTailHotModel.lyapProcess j ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hk_ge : N₀ ≤ k := by omega
      have hdist_lt : Metric.infDist (heavyTailHotModel.lyapProcess k ω) (Set.Icc 0 K) < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN₀ k hk_ge
      obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff hne).mp hdist_lt
      have hVy : heavyTailHotModel.lyapProcess k ω - y ≤ 1 := by
        rw [Real.dist_eq] at hy_dist
        exact (le_abs_self _).trans hy_dist.le
      exact (show heavyTailHotModel.lyapProcess k ω ≤ K + 1 by
        linarith only [hy_mem.2, hVy]).trans (le_max_right _ _)
  · intro α hα K h_ae
    let _ : MeasurableSpace (ℕ → Bool) := heavyTailHotModel.mΩ
    have : IsProbabilityMeasure heavyTailHotModel.P := heavyTailHotModel.prob
    have h1α_nn : 0 ≤ 1 - α := by
      linarith only [driftC1_lt_one heavyTailHotModel.params_admissible, hα.2]
    have h1α_le : 1 - α ≤ 1 := by linarith only [hα.1]
    have hfalse : ∀ᵐ (_ : ℕ → Bool) ∂heavyTailHotModel.P, False := by
      filter_upwards [heavyTailHotModel_ae_unbounded, h_ae] with ω ⟨h_unbdd, _⟩ ⟨C, hC, hbound⟩
      apply h_unbdd
      refine ⟨K + C, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hpow : (1 - α) ^ k ≤ 1 := pow_le_one₀ h1α_nn h1α_le
      have hk := hbound k
      have hmul : C * (1 - α) ^ k ≤ C := mul_le_of_le_one_right hC hpow
      linarith only [le_max_left (heavyTailHotModel.lyapProcess k ω - K) 0, hk, hmul]
    exact hfalse.exists.choose_spec

end HeavyTailConstruction

/-! ## 4. Jensen Direction Discrepancy on the Truncated Lyapunov Excess -/

section JensenDiscrepancy

/-- Fair Bernoulli coin probability measure `(1 / 2) • (δ_false + δ_true)` on `Bool`. -/
@[nolint defsWithUnderscore]
def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

theorem fairCoinMeasure_def :
    fairCoinMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by
  unfold fairCoinMeasure; rfl

/-- The fair Bernoulli measure `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure_def, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  rw [fairCoinMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  norm_num [smul_eq_mul]

/-- Counterexample to the reversed conditional Jensen inequality
`E[max(V₁ - K, 0) | ⊥] ≤ max(E[V₁ - K | ⊥], 0)` used in `theo:3` and `theo:4`
(`main.tex:269, 322–328`): for every `K ≥ 2`, the nonnegative random variable
`V₁ b = if b then K + 2 else K - 2` on `(Bool, ⊤, fairCoinMeasure)` satisfies
`max (E[V₁ - K | ⊥] b) 0 = 0 < 1 = E[max (V₁ - K) 0 | ⊥] b` for all `b : Bool`. -/
theorem not_condExp_max_sub_le_max_condExp_sub {K : ℝ} (hK : 2 ≤ K) :
    let V₁ : Bool → ℝ := fun b ↦ if b then K + 2 else K - 2
    (∀ b : Bool, 0 ≤ V₁ b) ∧
      fairCoinMeasure[fun b ↦ V₁ b - K | ⊥] =ᵐ[fairCoinMeasure] 0 ∧
      ∀ b : Bool,
        max (fairCoinMeasure[fun b ↦ V₁ b - K | ⊥] b) 0 <
          fairCoinMeasure[fun b ↦ max (V₁ b - K) 0 | ⊥] b := by
  intro V₁
  have hnonneg : ∀ b : Bool, 0 ≤ V₁ b := by
    intro b; cases b <;> dsimp [V₁] <;> linarith
  have hce_zero : fairCoinMeasure[fun b ↦ V₁ b - K | ⊥] = fun _ ↦ (0 : ℝ) := by
    rw [condExp_bot]
    ext b
    rw [integral_fairCoinMeasure]
    norm_num [V₁]
  have hce_pos : fairCoinMeasure[fun b ↦ max (V₁ b - K) 0 | ⊥] = fun _ ↦ (1 : ℝ) := by
    rw [condExp_bot]
    ext b
    rw [integral_fairCoinMeasure]
    norm_num [V₁]
  refine ⟨hnonneg, ae_of_all _ fun b ↦ by simp [hce_zero], fun b ↦ ?_⟩
  simp [hce_zero, hce_pos]

end JensenDiscrepancy

end

end Papers.arxiv_2103_12868
