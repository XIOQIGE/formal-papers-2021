/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.CovarianceEstimation
public import Papers.arxiv_2110_14067.SampleDeviation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shared Probability-Rate, Lag-Window Boundary, and Plug-In Rate Lemmas

Generic stochastic-rate algebra (`isBigOProb_rpow_mul_rpow`, `isBigOProb_of_high_prob_le`,
`tendsto_probReal_le_of_isBigOProb_rpow_neg`), deterministic lag-window boundary and plug-in
quadratic-form bounds (`lagWindow_boundary_diff_le`, `lagWindow_plugin_diff_le`), square-sum
bounds for medium-range dependent arrays (`isBigOProb_sup'_sum_sq_of_mrd`), and unified plug-in
lag-window covariance convergence rates (`isBigOProb_plugin_cov_of_sum_sq`) for `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».isBigOProb_of_rate_const_mul`,
  `Papers.«arxiv-2110.14067».isBigOProb_rpow_mul_rpow`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_high_prob_le`,
  `Papers.«arxiv-2110.14067».tendsto_probReal_le_of_isBigOProb_rpow_neg`
* `Papers.«arxiv-2110.14067».lagWindow_boundary_diff_le`,
  `Papers.«arxiv-2110.14067».lagWindow_plugin_diff_le`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_sum_sq_of_mrd`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_lagWindow_boundary`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_lagWindow_plugin`,
  `Papers.«arxiv-2110.14067».isBigOProb_plugin_cov_of_interior`,
  `Papers.«arxiv-2110.14067».isBigOProb_plugin_cov_of_sum_sq`

## Source correspondence

Corresponds to the shared lag-window boundary, plug-in quadratic-form, and rate arguments in
`Arxiv.tex` (`arXiv:2110.14067`, proofs of Lemma 4 and Theorem 4,
lines 1784–2049 and 2253–2318).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

lemma sum_Icc_nat_eq_int (a b : ℕ) (f : ℤ → ℝ) :
    ∑ r ∈ Finset.Icc a b, f (r : ℤ) = ∑ i ∈ Finset.Icc (a : ℤ) (b : ℤ), f i :=
  Finset.sum_bij (fun r _ ↦ (r : ℤ))
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; exact ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact ⟨i.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
    (fun _ _ ↦ rfl)

lemma sup'_nonneg_of {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) : 0 ≤ s.sup' hs f :=
  let ⟨j, hj⟩ := hs; (hf j hj).trans (Finset.le_sup' f hj)

lemma measurable_sup'_of {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable (fun ω ↦ s.sup' hs fun j ↦ f j ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hf j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    rw [show (fun ω ↦ (Finset.cons j t hjt).sup' _ fun k ↦ f k ω) =
        f j ⊔ fun ω ↦ t.sup' ht fun k ↦ f k ω from funext fun ω ↦ Finset.sup'_cons ht _]
    exact (hf j (Finset.mem_cons_self j t)).sup (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

lemma isBigOProb_of_rate_const_mul {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ}
    (hX : IsBigOProb P X r₁) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hr : ∀ᶠ T in atTop, |r₁ T| ≤ K₀ * |r₂ T|) : IsBigOProb P X r₂ := by
  rw [isBigOProb_iff] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C * K₀, mul_pos hC hK₀, ?_⟩; filter_upwards [hEv, hr] with T hT hle
  exact (measure_mono fun _ hω ↦
    ((mul_le_mul_of_nonneg_left hle hC.le).trans_eq (mul_assoc _ _ _).symm).trans_lt hω).trans hT

lemma isBigOProb_rpow_mul_rpow {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X Y : ∀ T, Ω T → ℝ}
    {e₁ e₂ e : ℝ} (he : e₁ + e₂ ≤ e) (hX : IsBigOProb P X (fun T ↦ (T : ℝ) ^ e₁))
    (hY : IsBigOProb P Y (fun T ↦ (T : ℝ) ^ e₂)) :
    IsBigOProb P (fun T ω ↦ X T ω * Y T ω) (fun T ↦ (T : ℝ) ^ e) :=
  isBigOProb_mono (isBigOProb_mul hX hY)
    ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_pos_of_pos hT_pos _)),
        abs_of_pos (Real.rpow_pos_of_pos hT_pos _), ← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) he)

lemma isBigOProb_of_high_prob_le {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {E_good : ∀ T, Set (Ω T)}
    (hY : IsBigOProb P Y r) (hE_nm : ∀ T, NullMeasurableSet (E_good T) (P T))
    (hE_prob : Tendsto (fun T ↦ (P T).real (E_good T)) atTop (𝓝 1))
    (hle : ∀ᶠ T in atTop, ∀ ω ∈ E_good T, |X T ω| ≤ |Y T ω|) : IsBigOProb P X r := by
  rw [isBigOProb_iff] at hY ⊢; intro ε hε; obtain ⟨C, hC, hEvY⟩ := hY (ε / 2) (half_pos hε)
  have hEvE : ∀ᶠ T in atTop, 1 - ε / 2 ≤ (P T).real (E_good T) :=
    hE_prob.eventually (Ici_mem_nhds (by linarith : 1 - ε / 2 < 1))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEvY, hEvE, hle] with T hTY hTE hXY
  have hsub : {ω | C * |r T| < |X T ω|} ⊆ (E_good T)ᶜ ∪ {ω | C * |r T| < |Y T ω|} :=
    fun ω hω ↦ (em (ω ∈ E_good T)).elim (fun hEω ↦ Or.inr (hω.trans_le (hXY ω hEω))) Or.inl
  have hEc_le : P T (E_good T)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    have hreal : (P T).real (E_good T)ᶜ ≤ ε / 2 := by
      rw [probReal_compl_eq_one_sub₀ (hE_nm T)]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P T) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  exact (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add hEc_le hTY)).trans_eq
    ((ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le).symm.trans
      (congrArg ENNReal.ofReal (add_halves ε)))

lemma tendsto_probReal_le_of_isBigOProb_rpow_neg {Ω : ℕ → Type*}
    [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : ∀ T, Ω T → ℝ} {γ δ : ℝ} (hγ : γ < 0) (hδ : 0 < δ)
    (hX : IsBigOProb P X (fun T ↦ (T : ℝ) ^ γ)) (hXm : ∀ T, Measurable (X T)) :
    Tendsto (fun T ↦ (P T).real {ω | |X T ω| ≤ δ}) atTop (𝓝 1) := by
  have hlim : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ γ) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by simp
  have ho : IsLittleOProb P X (fun _ ↦ 1) :=
    isLittleOProb_of_isBigOProb_mul_tendsto_zero (r := fun _ ↦ 1)
      (by simpa only [mul_one] using hX) hlim
  have h0 : Tendsto (fun T ↦ 1 - (P T).real {ω | δ * |(1 : ℝ)| < |X T ω|}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (isLittleOProb_iff_measureReal.mp ho δ hδ)
  rw [sub_zero] at h0
  refine h0.congr fun T ↦ ?_
  have hcompl : {ω | δ * |(1 : ℝ)| < |X T ω|} = {ω | |X T ω| ≤ δ}ᶜ := by
    ext ω; simp [abs_one, not_le]
  have hnull : NullMeasurableSet {ω | |X T ω| ≤ δ} (P T) :=
    (hXm T).aemeasurable.norm.nullMeasurableSet_preimage measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  ring

lemma isBigOProb_le_covRate {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {α β e₁ e₂ : ℝ} (he : e₁ ≤ e₂)
    (hX : IsBigOProb P X (fun T ↦ k T * (T : ℝ) ^ e₁)) :
    IsBigOProb P X (fun T ↦ kernelBiasRate α (k T) * (T : ℝ) ^ β + k T * (T : ℝ) ^ e₂) := by
  refine isBigOProb_mono hX
    (((eventually_ge_atTop 1).and (hk.eventually_ge_atTop 2)).mono fun T ⟨hT1, hk2⟩ ↦ ?_)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hb_pos : 0 < kernelBiasRate α (k T) * (T : ℝ) ^ β :=
    mul_pos (kernelBiasRate_pos (by linarith)) (Real.rpow_pos_of_pos hT_pos _)
  have hk_pos : 0 < k T := by linarith
  rw [abs_of_pos (mul_pos hk_pos (Real.rpow_pos_of_pos hT_pos _)),
    abs_of_pos (add_pos hb_pos (mul_pos hk_pos (Real.rpow_pos_of_pos hT_pos _)))]
  linarith [mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1 : (1 : ℝ) ≤ (T : ℝ)) he) hk_pos.le]

lemma two_mul_tsum_kernel_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ}
    (hk1 : 1 ≤ k) :
    2 * ∑' s : ℕ, K ((s : ℝ) / k) ≤ 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), K x) * k := by
  have hts := (hK.tsum_div_le (zero_lt_one.trans_le hk1)).2
  have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), K x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hK.nonneg x
  nlinarith

lemma isBigOProb_inv_T_mul_k {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {γ : ℝ} (hX : IsBigOProb P X (fun T ↦ (T : ℝ) ^ γ)) :
    IsBigOProb P (fun T ω ↦ (T : ℝ)⁻¹ * k T * X T ω) (fun T ↦ k T * (T : ℝ) ^ (γ - 1)) := by
  rw [isBigOProb_iff] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop 1, hk.eventually_ge_atTop 1] with T hT hT1 hk1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  refine (measure_mono fun ω hω ↦ ?_).trans hT
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hT_pos),
    abs_of_pos (by linarith : 0 < k T),
    abs_of_pos (Real.rpow_pos_of_pos hT_pos _)] at hω
  rw [abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
  have hle : C * (k T * (T : ℝ) ^ (γ - 1)) = (T : ℝ)⁻¹ * k T * (C * (T : ℝ) ^ γ) := by
    rw [show γ - 1 = γ + -(1 : ℝ) by ring, Real.rpow_add hT_pos, Real.rpow_neg_one]; ring
  rw [hle] at hω
  exact lt_of_mul_lt_mul_left hω (mul_nonneg (inv_nonneg.mpr hT_pos.le) (by linarith))

lemma lagWindow_boundary_diff_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ}
    (hk : 0 < k) (T a₁ a₂ : ℕ) (u₁ u₂ : ℤ → ℝ) :
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ (i₁ : ℤ) * u₂ (i₂ : ℤ) -
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        u₁ i₁ * u₂ i₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k)| ≤
      (T : ℝ)⁻¹ * (2 * ∑' s : ℕ, K ((s : ℝ) / k)) *
        (Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((min a₁ T : ℕ) : ℤ), (u₁ i) ^ 2) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (u₂ i) ^ 2) +
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (u₁ i) ^ 2) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((min a₂ T : ℕ) : ℤ), (u₂ i) ^ 2)) := by
  set b₁ : ℕ := min a₁ T; set b₂ : ℕ := min a₂ T; set S : Finset ℤ := Finset.Icc (1 : ℤ) (T : ℤ)
  set L₁ : Finset ℤ := Finset.Icc (1 : ℤ) (b₁ : ℤ); set U₁ := Finset.Icc ((b₁ : ℤ) + 1) (T : ℤ)
  set L₂ : Finset ℤ := Finset.Icc (1 : ℤ) (b₂ : ℤ); set U₂ := Finset.Icc ((b₂ : ℤ) + 1) (T : ℤ)
  have hpart (b : ℕ) (hb : b ≤ T) (f : ℤ → ℝ) :
      ∑ i ∈ S, f i = (∑ i ∈ Finset.Icc (1 : ℤ) (b : ℤ), f i) +
        ∑ i ∈ Finset.Icc ((b : ℤ) + 1) (T : ℤ), f i := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext i; simp only [S, Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc (a : ℕ) : Finset.Icc (a + 1) T = Finset.Icc (min a T + 1) T := by
    ext r; simp only [Finset.mem_Icc]; omega
  have hU_eq : ∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ (i₁ : ℤ) * u₂ (i₂ : ℤ) =
      ∑ i₁ ∈ U₁, ∑ i₂ ∈ U₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂ := by
    rw [hIcc a₁, hIcc a₂]; change ∑ i₁ ∈ Finset.Icc (b₁ + 1) T,
      ∑ i₂ ∈ Finset.Icc (b₂ + 1) T, _ = _
    simp_rw [← Int.cast_natCast (R := ℝ)]
    rw [sum_Icc_nat_eq_int (b₁ + 1) T
      (fun z₁ ↦ ∑ i₂ ∈ Finset.Icc (b₂ + 1) T, K (((z₁ : ℝ) - ((i₂ : ℤ) : ℝ)) / k) * u₁ z₁ *
        u₂ (i₂ : ℤ)), Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [sum_Icc_nat_eq_int (b₂ + 1) T (fun z₂ ↦ K (((i₁ : ℝ) - (z₂ : ℝ)) / k) * u₁ i₁ * u₂ z₂),
      Nat.cast_add, Nat.cast_one]
  have hS_eq : ∑ i₁ ∈ S, ∑ i₂ ∈ S, u₁ i₁ * u₂ i₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
      (∑ i₁ ∈ L₁, ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
      (∑ i₁ ∈ U₁, ∑ i₂ ∈ L₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
      (∑ i₁ ∈ U₁, ∑ i₂ ∈ U₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) := by
    have hcomm : ∑ i₁ ∈ S, ∑ i₂ ∈ S, u₁ i₁ * u₂ i₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
        ∑ i₁ ∈ S, ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm, hpart b₁ (Nat.min_le_right a₁ T)]
    have hU₁ : ∑ i₁ ∈ U₁, ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂ =
        (∑ i₁ ∈ U₁, ∑ i₂ ∈ L₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
        (∑ i₁ ∈ U₁, ∑ i₂ ∈ U₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i₁ _ ↦ hpart b₂ (Nat.min_le_right a₂ T) _
    rw [hU₁, add_assoc]
  have hT_nn : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hB_nn : 0 ≤ 2 * ∑' s : ℕ, K ((s : ℝ) / k) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ hK.nonneg _)
  have hsubU₁ : ∑ i ∈ U₁, (u₁ i) ^ 2 ≤ ∑ i ∈ S, (u₁ i) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ by simp only [U₁, S, Finset.mem_Icc] at hi ⊢; omega) fun _ _ _ ↦ sq_nonneg _
  rw [hU_eq, hS_eq, ← mul_sub, abs_mul, abs_of_nonneg hT_nn,
    show (∑ i₁ ∈ U₁, ∑ i₂ ∈ U₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) -
      ((∑ i₁ ∈ L₁, ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
       (∑ i₁ ∈ U₁, ∑ i₂ ∈ L₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
       (∑ i₁ ∈ U₁, ∑ i₂ ∈ U₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂)) =
      -((∑ i₁ ∈ L₁, ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂) +
        (∑ i₁ ∈ U₁, ∑ i₂ ∈ L₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ i₁ * u₂ i₂)) by ring, abs_neg]
  have h1 := abs_sum_kernel_mul_le hK hk L₁ S u₁ u₂
  have h2 := (abs_sum_kernel_mul_le hK hk U₁ L₂ u₁ u₂).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsubU₁) hB_nn) (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hT_nn).trans_eq
    (by ring)

lemma lagWindow_plugin_diff_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ}
    (hk : 0 < k) (T a₁ a₂ : ℕ) (u₁ u₂ uh₁ uh₂ : ℤ → ℝ) :
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) *
          (uh₁ (i₁ : ℤ) * uh₂ (i₂ : ℤ) - u₁ (i₁ : ℤ) * u₂ (i₂ : ℤ))| ≤
      (T : ℝ)⁻¹ * (2 * ∑' s : ℕ, K ((s : ℝ) / k)) *
        (Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (u₁ i) ^ 2) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (uh₂ i - u₂ i) ^ 2) +
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (uh₁ i - u₁ i) ^ 2) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (u₂ i) ^ 2) +
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (uh₁ i - u₁ i) ^ 2) *
            Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (uh₂ i - u₂ i) ^ 2)) := by
  have hT_nn : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hB_nn : 0 ≤ 2 * ∑' s : ℕ, K ((s : ℝ) / k) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ hK.nonneg _)
  have hsq_le (a : ℕ) (v : ℤ → ℝ) :
      Real.sqrt (∑ r ∈ Finset.Icc (a + 1) T, (v (r : ℤ)) ^ 2) ≤
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (v i) ^ 2) := by
    rw [sum_Icc_nat_eq_int (a + 1) T (fun i ↦ (v i) ^ 2)]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega) fun _ _ _ ↦ sq_nonneg _)
  have hterm (v w : ℤ → ℝ) :
      |∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * v (i₁ : ℤ) * w (i₂ : ℤ)| ≤
        (2 * ∑' s : ℕ, K ((s : ℝ) / k)) *
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (v i) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (w i) ^ 2) :=
    (abs_sum_nat_kernel_mul_le hK hk _ _ (fun r ↦ v (r : ℤ)) (fun r ↦ w (r : ℤ))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hsq_le a₁ v) hB_nn) (hsq_le a₂ w)
        (Real.sqrt_nonneg _) (mul_nonneg hB_nn (Real.sqrt_nonneg _)))
  have hsplit : ∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) *
          (uh₁ (i₁ : ℤ) * uh₂ (i₂ : ℤ) - u₁ (i₁ : ℤ) * u₂ (i₂ : ℤ)) =
      (∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u₁ (i₁ : ℤ) * (uh₂ (i₂ : ℤ) - u₂ (i₂ : ℤ))) +
      (∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * (uh₁ (i₁ : ℤ) - u₁ (i₁ : ℤ)) * u₂ (i₂ : ℤ)) +
      (∑ i₁ ∈ Finset.Icc (a₁ + 1) T, ∑ i₂ ∈ Finset.Icc (a₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * (uh₁ (i₁ : ℤ) - u₁ (i₁ : ℤ)) *
          (uh₂ (i₂ : ℤ) - u₂ (i₂ : ℤ))) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, abs_mul, abs_of_nonneg hT_nn]
  refine (mul_le_mul_of_nonneg_left
    (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (hterm u₁ (fun i ↦ uh₂ i - u₂ i))
        (hterm (fun i ↦ uh₁ i - u₁ i) u₂))
        (hterm (fun i ↦ uh₁ i - u₁ i) (fun i ↦ uh₂ i - u₂ i)))) hT_nn).trans_eq (by ring)

/-- Uniform $O_p(T^{4 \alpha_p / m + \gamma_N})$ bound on maximal square-sums over
`i ∈ Finset.Icc 1 (N T)` for $(m / 2, \alpha_0, \beta_0)$-MRD arrays with `|s T| = O(T^{\alpha_p})`.
-/
theorem isBigOProb_sup'_sum_sq_of_mrd {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*}
    {μ : ℕ → ℤ → Measure E}
    {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α₀ β₀ αp γN : ℝ} (hm : 8 ≤ m)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) α₀ β₀)
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((s T).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    {N : ℕ → ℕ} (hN : ∃ CN ≥ 0, ∀ᶠ T in atTop, (N T : ℝ) ≤ CN * (T : ℝ) ^ γN) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (s T).sup' (hs T) fun j ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (N T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2)
      (fun T ↦ (T : ℝ) ^ (4 * αp / m + γN)) := by
  obtain ⟨_, _, _, _, hmemZ, _, _, ⟨C₁, hC₁, hC₁_ev⟩, _⟩ := isMediumRangeDependent_iff.mp hZ
  obtain ⟨Cs, _, hCs_ev⟩ := hcard; obtain ⟨CN, hCN, hCN_ev⟩ := hN
  have hm41 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 4) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 4)
  have hLp : ∀ᶠ T in atTop, ∀ j ∈ s T,
      eLpNorm (fun ω ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (N T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2)
        (ENNReal.ofReal (m / 4)) (Measure.infinitePi (μ T)) ≤
        ENNReal.ofReal ((C₁ ^ 2 * CN) * |(T : ℝ) ^ γN|) := by
    filter_upwards [eventually_ge_atTop 1, hC₁_ev, hCN_ev] with T hT1 hle hNT j _
    set P := Measure.infinitePi (μ T); set S_i : Finset ℤ := Finset.Icc (1 : ℤ) (N T : ℤ)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have hsq_mem (i : ℤ) : MemLp (fun ω ↦ (causalProcess (gZ T i j) i ω) ^ 2)
        (ENNReal.ofReal (m / 4)) P ∧
        (eLpNorm (fun ω ↦ (causalProcess (gZ T i j) i ω) ^ 2)
          (ENNReal.ofReal (m / 4)) P).toReal ≤ C₁ ^ 2 := by
      have hp := eLpNorm_mul_half_le (by linarith : 0 < m / 2) (hmemZ T i j) (hmemZ T i j)
      rw [show (m / 2) / 2 = m / 4 by ring] at hp; simp_rw [← sq] at hp
      exact ⟨hp.1, hp.2.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (hle i j) 2)⟩
    have hsum_eq : (fun ω ↦ ∑ i ∈ S_i, (causalProcess (gZ T i j) i ω) ^ 2) =
        ∑ i ∈ S_i, fun ω ↦ (causalProcess (gZ T i j) i ω) ^ 2 := by ext ω; simp [Finset.sum_apply]
    have htot_mem : MemLp (fun ω ↦ ∑ i ∈ S_i, (causalProcess (gZ T i j) i ω) ^ 2)
        (ENNReal.ofReal (m / 4)) P := hsum_eq ▸ memLp_finsetSum' S_i fun i _ ↦ (hsq_mem i).1
    rw [← ENNReal.ofReal_toReal htot_mem.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (eLpNorm (fun ω ↦ ∑ i ∈ S_i, (causalProcess (gZ T i j) i ω) ^ 2)
        (ENNReal.ofReal (m / 4)) P).toReal ≤ (N T : ℝ) * C₁ ^ 2 := by
      rw [hsum_eq]
      refine (eLpNorm_toReal_sum_le hm41 fun i _ ↦ (hsq_mem i).1).trans
        ((Finset.sum_le_sum fun i _ ↦ (hsq_mem i).2).trans ?_)
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
        show (N T : ℤ) + 1 - 1 = (N T : ℤ) by ring, Int.toNat_natCast]
    rw [abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
    exact (h1.trans (mul_le_mul_of_nonneg_right hNT (sq_nonneg C₁))).trans_eq (by ring)
  have hsup := isBigOProb_sup'_of_eLpNorm_le hs
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < m / 4)) ENNReal.ofReal_ne_top
    (mul_nonneg (sq_nonneg C₁) hCN) hLp
  let Cs' : ℝ := max Cs 1
  have hCs'_pos : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine isBigOProb_of_le_eventually
    (isBigOProb_of_rate_const_mul hsup (Real.rpow_pos_of_pos hCs'_pos (4 / m)) ?_)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ by
      rw [abs_of_nonneg (sup'_nonneg_of (hs T) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        abs_of_nonneg (sup'_nonneg_of (hs T) fun _ _ ↦ abs_nonneg _)]
      exact Finset.sup'_le (hs T) _ fun j hj ↦ (le_abs_self _).trans
        (Finset.le_sup' (f := fun k ↦
          |∑ i ∈ Finset.Icc (1 : ℤ) (N T : ℤ), (causalProcess (gZ T i k) i ω) ^ 2|) hj))
  filter_upwards [eventually_ge_atTop 1, hCs_ev] with T hT1 hCsT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ m / 4),
    show (1 : ℝ) / (m / 4) = 4 / m by field_simp [show m ≠ 0 by linarith],
    abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    abs_of_pos (Real.rpow_pos_of_pos hT_pos _), abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
  have hc_le : ((s T).card : ℝ) ≤ Cs' * (T : ℝ) ^ αp :=
    hCsT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT_pos.le _))
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le (by positivity))
    (Real.rpow_nonneg hT_pos.le _)).trans_eq ?_
  rw [Real.mul_rpow hCs'_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le,
    mul_assoc, ← Real.rpow_add hT_pos]
  congr 2; ring

lemma isBigOProb_sup'_sqrt_of_sum_sq {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {ι : ℕ → Type*}
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty) {F : ∀ T, ι T → Ω T → ℝ} {γ : ℝ}
    (hF_nn : ∀ T ω, ∀ j ∈ s T, 0 ≤ F T j ω)
    (hO : IsBigOProb P (fun T ω ↦ (s T).sup' (hs T) fun j ↦ F T j ω)
      (fun T ↦ (T : ℝ) ^ (2 * γ))) :
    IsBigOProb P (fun T ω ↦ (s T).sup' (hs T) fun j ↦ Real.sqrt (F T j ω))
      (fun T ↦ (T : ℝ) ^ γ) := by
  refine isBigOProb_mono (isBigOProb_of_le_eventually
      (isBigOProb_rpow (c := 1 / 2) (by norm_num) hO
        (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦
          sup'_nonneg_of (hs T) (hF_nn T ω))
        ((eventually_ge_atTop 1).mono fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_))
    ((eventually_ge_atTop 1).mono fun T hT1 ↦ ?_)
  · rw [abs_of_nonneg (sup'_nonneg_of (hs T) fun _ _ ↦ Real.sqrt_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (sup'_nonneg_of (hs T) (hF_nn T ω)) _), ← Real.sqrt_eq_rpow]
    exact Finset.sup'_le (hs T) _ fun j hj ↦
      Real.sqrt_le_sqrt (Finset.le_sup' (f := fun k ↦ F T k ω) hj)
  · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    rw [abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hT_pos _) _),
      abs_of_pos (Real.rpow_pos_of_pos hT_pos _), ← Real.rpow_mul hT_pos.le]
    exact le_of_eq (by congr 1; ring)

lemma isBigOProb_sup'_lagWindow_boundary {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*}
    {μ : ℕ → ℤ → Measure E}
    {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m α₀ β₀ αp γd : ℝ} (hm : 8 ≤ m)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) α₀ β₀)
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((s T).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (a : ∀ T, ι T → ℕ) {M : ℕ → ℕ} (ha : ∀ T, ∀ j ∈ s T, a T j ≤ M T)
    (hM : ∃ CM ≥ 0, ∀ᶠ T in atTop, (M T : ℝ) ≤ CM * (T : ℝ) ^ γd) :
    (∀ T, Measurable (fun ω : ℤ → E ↦ (s T ×ˢ s T).sup' ((hs T).product (hs T)) fun p ↦
      |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
            causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω -
        lagWindowCovMatrix K (k T)
          (fun i r ↦ causalProcess (gZ T i r) i ω) T p.1 p.2|)) ∧
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (s T ×ˢ s T).sup' ((hs T).product (hs T)) fun p ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
              causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
              causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω -
          lagWindowCovMatrix K (k T)
            (fun i r ↦ causalProcess (gZ T i r) i ω) T p.1 p.2|)
      (fun T ↦ k T * (T : ℝ) ^ (4 * αp / m + γd / 2 - 1 / 2)) := by
  obtain ⟨_, _, _, hgZ, _⟩ := isMediumRangeDependent_iff.mp hZ
  have hZm (T : ℕ) (i : ℤ) (r : ι T) : Measurable (causalProcess (gZ T i r) i) :=
    measurable_causalProcess (hgZ T i r) i
  refine ⟨fun T ↦ measurable_sup'_of ((hs T).product (hs T)) fun p _ ↦ ?_, ?_⟩
  · have h1 : Measurable (fun ω : ℤ → E ↦ (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T,
        ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
          causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
          causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω) :=
      measurable_const.mul (Finset.measurable_sum _ fun i₁ _ ↦ Finset.measurable_sum _ fun i₂ _ ↦
        (measurable_const.mul (hZm T (i₁ : ℤ) p.1)).mul (hZm T (i₂ : ℤ) p.2))
    exact (h1.sub (measurable_lagWindowCovMatrix_apply K (k T) T p.1 p.2
      (fun i _ ↦ hZm T i p.1) (fun i _ ↦ hZm T i p.2))).norm
  · have hSM := isBigOProb_sup'_sum_sq_of_mrd hm hZ hs hcard hM
    have hST := isBigOProb_sup'_sum_sq_of_mrd hm hZ hs hcard (N := fun T ↦ T) (γN := 1)
      ⟨1, zero_le_one, Eventually.of_forall fun T ↦ by simp⟩
    have hRM := isBigOProb_sup'_sqrt_of_sum_sq hs (γ := 2 * αp / m + γd / 2)
      (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (isBigOProb_mono hSM (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring)))
    have hRT := isBigOProb_sup'_sqrt_of_sum_sq hs (γ := 2 * αp / m + 1 / 2)
      (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (isBigOProb_mono hST (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring)))
    have hprod := isBigOProb_rpow_mul_rpow (by
        rw [show 2 * αp / m + γd / 2 + (2 * αp / m + 1 / 2) = 4 * αp / m + γd / 2 + 1 / 2 by ring])
      hRM hRT
    set C_K : ℝ := 4 * (1 + ∫ x in Set.Ioi (0 : ℝ), K x)
    have hCK_nn : 0 ≤ C_K := mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hK.nonneg _))
    refine isBigOProb_of_le_eventually (isBigOProb_const_mul C_K (isBigOProb_mono
        (isBigOProb_inv_T_mul_k hk hprod)
        (Eventually.of_forall fun _ ↦ le_of_eq (by congr 3; ring))))
      ((hk.eventually_ge_atTop 1).mono fun T hk1 ↦ Eventually.of_forall fun ω ↦ ?_)
    set rM := (s T).sup' (hs T) fun j ↦
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (M T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2)
    set rT := (s T).sup' (hs T) fun j ↦
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2)
    have hrM_nn : 0 ≤ rM := sup'_nonneg_of (hs T) fun _ _ ↦ Real.sqrt_nonneg _
    have hrT_nn : 0 ≤ rT := sup'_nonneg_of (hs T) fun _ _ ↦ Real.sqrt_nonneg _
    rw [abs_of_nonneg (sup'_nonneg_of ((hs T).product (hs T)) fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (mul_nonneg hCK_nn (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (by linarith))
        (mul_nonneg hrM_nn hrT_nn)))]
    refine Finset.sup'_le ((hs T).product (hs T)) _ fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hbd := lagWindow_boundary_diff_le hK (zero_lt_one.trans_le hk1) T (a T p.1) (a T p.2)
      (fun i ↦ causalProcess (gZ T i p.1) i ω) (fun i ↦ causalProcess (gZ T i p.2) i ω)
    rw [lagWindowCovMatrix_apply]
    have hmin_le (j : ι T) (hj : j ∈ s T) :
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((min (a T j) T : ℕ) : ℤ),
          (causalProcess (gZ T i j) i ω) ^ 2) ≤ rM :=
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi ⊢; have := ha T j hj; omega)
        fun _ _ _ ↦ sq_nonneg _)).trans (Finset.le_sup' (f := fun r ↦
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (M T : ℤ), (causalProcess (gZ T i r) i ω) ^ 2)) hj)
    have hfull_le (j : ι T) (hj : j ∈ s T) :
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2) ≤ rT :=
      Finset.le_sup' (f := fun r ↦
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i r) i ω) ^ 2)) hj
    have hsum_le : Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((min (a T p.1) T : ℕ) : ℤ),
          (causalProcess (gZ T i p.1) i ω) ^ 2) *
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i p.2) i ω) ^ 2) +
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i p.1) i ω) ^ 2) *
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) ((min (a T p.2) T : ℕ) : ℤ),
          (causalProcess (gZ T i p.2) i ω) ^ 2) ≤ 2 * (rM * rT) := by
      linarith [mul_le_mul (hmin_le p.1 hp1) (hfull_le p.2 hp2) (Real.sqrt_nonneg _) hrM_nn,
        mul_le_mul (hfull_le p.1 hp1) (hmin_le p.2 hp2) (Real.sqrt_nonneg _) hrT_nn]
    refine hbd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (two_mul_tsum_kernel_le hK hk1)
      (inv_nonneg.mpr (Nat.cast_nonneg T))) hsum_le (by positivity) (mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg T)) (mul_nonneg (by linarith [hCK_nn])
        (by linarith)))).trans_eq (by dsimp only [C_K]; ring))

lemma isBigOProb_sup'_lagWindow_plugin {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*}
    {μ : ℕ → ℤ → Measure E}
    {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {Zh : ∀ T, ℤ → ι T → (ℤ → E) → ℝ}
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {m α₀ β₀ αp γΔ : ℝ} (hm : 8 ≤ m) (hZ : IsMediumRangeDependent μ gZ (m / 2) α₀ β₀)
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((s T).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (a : ∀ T, ι T → ℕ) (hZh_meas : ∀ T i, ∀ j ∈ s T, Measurable (Zh T i j))
    (hγΔ : γΔ ≤ 2 * αp / m + 1 / 2)
    (hΔ : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (s T).sup' (hs T) fun j ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        (Zh T i j ω - causalProcess (gZ T i j) i ω) ^ 2)
      (fun T ↦ (T : ℝ) ^ (2 * γΔ))) :
    (∀ T, Measurable (fun ω : ℤ → E ↦ (s T ×ˢ s T).sup' ((hs T).product (hs T)) fun p ↦
      |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            (Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
              causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
                causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω)|)) ∧
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (s T ×ˢ s T).sup' ((hs T).product (hs T)) fun p ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
              (Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
                causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
                  causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω)|)
      (fun T ↦ k T * (T : ℝ) ^ (2 * αp / m + γΔ - 1 / 2)) := by
  obtain ⟨_, _, _, hgZ, _⟩ := isMediumRangeDependent_iff.mp hZ
  have hZm (T : ℕ) (i : ℤ) (r : ι T) : Measurable (causalProcess (gZ T i r) i) :=
    measurable_causalProcess (hgZ T i r) i
  refine ⟨fun T ↦ measurable_sup'_of ((hs T).product (hs T)) fun p hp ↦ ?_, ?_⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hsum : Measurable (fun ω : ℤ → E ↦ (T : ℝ)⁻¹ *
        ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            (Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
              causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
                causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω)) :=
      measurable_const.mul (Finset.measurable_sum _ fun i₁ _ ↦
        Finset.measurable_sum _ fun i₂ _ ↦ measurable_const.mul
          ((Measurable.mul (f := fun ω ↦ Zh T (i₁ : ℤ) p.1 ω)
              (hZh_meas T (i₁ : ℤ) p.1 hp1) (hZh_meas T (i₂ : ℤ) p.2 hp2)).sub
            (Measurable.mul (f := fun ω ↦ causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω)
              (hZm T (i₁ : ℤ) p.1) (hZm T (i₂ : ℤ) p.2))))
    exact hsum.norm
  · have hST := isBigOProb_sup'_sum_sq_of_mrd hm hZ hs hcard (N := fun T ↦ T) (γN := 1)
      ⟨1, zero_le_one, Eventually.of_forall fun T ↦ by simp⟩
    have hRT := isBigOProb_sup'_sqrt_of_sum_sq hs (γ := 2 * αp / m + 1 / 2)
      (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (isBigOProb_mono hST (Eventually.of_forall fun _ ↦ le_of_eq (by congr 2; ring)))
    have hRΔ := isBigOProb_sup'_sqrt_of_sum_sq hs (γ := γΔ)
      (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΔ
    have h1 := isBigOProb_const_mul 2 (isBigOProb_rpow_mul_rpow (by linarith :
      (2 * αp / m + 1 / 2) + γΔ ≤ 2 * αp / m + γΔ + 1 / 2) hRT hRΔ)
    have h2 := isBigOProb_rpow_mul_rpow (by linarith : γΔ + γΔ ≤ 2 * αp / m + γΔ + 1 / 2)
      hRΔ hRΔ
    have hcomb := isBigOProb_add h1 h2
    set C_K : ℝ := 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), K x)
    have hCK_nn : 0 ≤ C_K := mul_nonneg zero_le_two
      (add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hK.nonneg _))
    refine isBigOProb_of_le_eventually (isBigOProb_const_mul C_K (isBigOProb_mono
        (isBigOProb_inv_T_mul_k hk hcomb)
        (Eventually.of_forall fun _ ↦ le_of_eq (by congr 3; ring))))
      ((hk.eventually_ge_atTop 1).mono fun T hk1 ↦ Eventually.of_forall fun ω ↦ ?_)
    set rT := (s T).sup' (hs T) fun j ↦
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2)
    set rΔ := (s T).sup' (hs T) fun j ↦
      Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (Zh T i j ω - causalProcess (gZ T i j) i ω) ^ 2)
    have hrT_nn : 0 ≤ rT := sup'_nonneg_of (hs T) fun _ _ ↦ Real.sqrt_nonneg _
    have hrΔ_nn : 0 ≤ rΔ := sup'_nonneg_of (hs T) fun _ _ ↦ Real.sqrt_nonneg _
    rw [abs_of_nonneg (sup'_nonneg_of ((hs T).product (hs T)) fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (mul_nonneg hCK_nn (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (by linarith))
        (add_nonneg (mul_nonneg zero_le_two (mul_nonneg hrT_nn hrΔ_nn))
          (mul_nonneg hrΔ_nn hrΔ_nn))))]
    refine Finset.sup'_le ((hs T).product (hs T)) _ fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hpl := lagWindow_plugin_diff_le hK (zero_lt_one.trans_le hk1) T (a T p.1) (a T p.2)
      (fun i ↦ causalProcess (gZ T i p.1) i ω) (fun i ↦ causalProcess (gZ T i p.2) i ω)
      (fun i ↦ Zh T i p.1 ω) (fun i ↦ Zh T i p.2 ω)
    have hZ_le (j : ι T) (hj : j ∈ s T) :
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i j) i ω) ^ 2) ≤ rT :=
      Finset.le_sup' (f := fun r ↦
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i r) i ω) ^ 2)) hj
    have hΔ_le (j : ι T) (hj : j ∈ s T) :
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          (Zh T i j ω - causalProcess (gZ T i j) i ω) ^ 2) ≤ rΔ :=
      Finset.le_sup' (f := fun r ↦ Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        (Zh T i r ω - causalProcess (gZ T i r) i ω) ^ 2)) hj
    have hsum_le :
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i p.1) i ω) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (Zh T i p.2 ω - causalProcess (gZ T i p.2) i ω) ^ 2) +
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (Zh T i p.1 ω - causalProcess (gZ T i p.1) i ω) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gZ T i p.2) i ω) ^ 2) +
        Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (Zh T i p.1 ω - causalProcess (gZ T i p.1) i ω) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            (Zh T i p.2 ω - causalProcess (gZ T i p.2) i ω) ^ 2) ≤ 2 * (rT * rΔ) + rΔ * rΔ := by
      linarith [mul_le_mul (hZ_le p.1 hp1) (hΔ_le p.2 hp2) (Real.sqrt_nonneg _) hrT_nn,
        mul_le_mul (hΔ_le p.1 hp1) (hZ_le p.2 hp2) (Real.sqrt_nonneg _) hrΔ_nn,
        mul_le_mul (hΔ_le p.1 hp1) (hΔ_le p.2 hp2) (Real.sqrt_nonneg _) hrΔ_nn]
    refine hpl.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (two_mul_tsum_kernel_le hK hk1)
      (inv_nonneg.mpr (Nat.cast_nonneg T))) hsum_le (by positivity) (mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg T)) (mul_nonneg hCK_nn (by linarith)))).trans_eq
      (by dsimp only [C_K]; ring))

lemma isBigOProb_plugin_cov_of_interior {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*}
    [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ}
    {Zh : ∀ T, ℤ → ι T → (ℤ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX β₀ αp γd e₂ : ℝ} (hm : 8 ≤ m)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) β₀)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((Finset.univ : Finset (ι T)).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (a : ∀ T, ι T → ℕ) {M : ℕ → ℕ} (ha : ∀ T, ∀ j : ι T, a T j ≤ M T)
    (hM : ∃ CM ≥ 0, ∀ᶠ T in atTop, (M T : ℝ) ≤ CM * (T : ℝ) ^ γd)
    (hbdry_exp : 4 * αp / m + γd / 2 - 1 / 2 ≤ e₂)
    (hpop_exp : 8 * αp / m + β₀ - 1 / 2 ≤ e₂)
    (hInt_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (Finset.univ ×ˢ Finset.univ).sup'
        (Finset.univ_nonempty.product Finset.univ_nonempty) fun p : ι T × ι T ↦
          |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
              K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
                (Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
                  causalProcess (gZ T (i₁ : ℤ) p.1) (i₁ : ℤ) ω *
                    causalProcess (gZ T (i₂ : ℤ) p.2) (i₂ : ℤ) ω)|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ β₀ + k T * (T : ℝ) ^ e₂)) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
          normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i r ↦ causalProcess (gZ T i r) i) T p.1 p.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ β₀ + k T * (T : ℝ) ^ e₂) := by
  have hpop_t := isBigOProb_mono (r₂ := fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ β₀ +
      k T * (T : ℝ) ^ e₂)
    (lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb_of_mrd hZ
      (by simpa only [Finset.card_univ] using hcard) hK hk)
    (((eventually_ge_atTop 1).and (hk.eventually_ge_atTop 2)).mono fun T ⟨hT1, hk2⟩ ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      have hk_pos : 0 < k T := by linarith
      rw [abs_of_pos (add_pos (mul_pos (kernelBiasRate_pos (by linarith))
            (Real.rpow_pos_of_pos hT_pos _)) (mul_pos hk_pos (Real.rpow_pos_of_pos hT_pos _))),
        abs_of_pos (add_pos (mul_pos (kernelBiasRate_pos (by linarith))
            (Real.rpow_pos_of_pos hT_pos _)) (mul_pos hk_pos (Real.rpow_pos_of_pos hT_pos _)))]
      linarith [mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1 : (1 : ℝ) ≤ (T : ℝ)) hpop_exp)
        hk_pos.le])
  have hbdry := isBigOProb_sup'_lagWindow_boundary hK hk hm hZ (fun _ ↦ Finset.univ_nonempty)
    hcard a (fun T j _ ↦ ha T j) hM
  have hbdry_rate := isBigOProb_le_covRate (α := αX) (β := β₀) hk hbdry_exp hbdry.2
  have htot := isBigOProb_add (isBigOProb_add hpop_t hbdry_rate) hInt_O
  refine isBigOProb_of_le_eventually htot (Eventually.of_forall fun T ↦
    Eventually.of_forall fun ω ↦ ?_)
  have hn1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun q : ι T × ι T ↦
      |lagWindowCovMatrix K (k T) (fun i r ↦ causalProcess (gZ T i r) i ω) T q.1 q.2 -
        normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i r ↦ causalProcess (gZ T i r) i) T q.1 q.2| :=
    sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _
  have hn2 : 0 ≤ (Finset.univ ×ˢ Finset.univ).sup'
      (Finset.univ_nonempty.product Finset.univ_nonempty) fun q : ι T × ι T ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
              causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
              causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω -
          lagWindowCovMatrix K (k T) (fun i r ↦ causalProcess (gZ T i r) i ω) T q.1 q.2| :=
    sup'_nonneg_of _ fun _ _ ↦ abs_nonneg _
  have hn3 : 0 ≤ (Finset.univ ×ˢ Finset.univ).sup'
      (Finset.univ_nonempty.product Finset.univ_nonempty) fun q : ι T × ι T ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
              (Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
                causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
                  causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω)| :=
    sup'_nonneg_of _ fun _ _ ↦ abs_nonneg _
  rw [abs_of_nonneg (sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _),
    abs_of_nonneg (add_nonneg (add_nonneg hn1 hn2) hn3)]
  refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
  have heq : (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
          causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
          causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
          (Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
            causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
              causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω) := by
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 := Finset.le_sup' (f := fun r : ι T × ι T ↦
    |lagWindowCovMatrix K (k T) (fun i s ↦ causalProcess (gZ T i s) i ω) T r.1 r.2 -
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i s ↦ causalProcess (gZ T i s) i) T r.1 r.2|) (Finset.mem_univ q)
  have h2 := Finset.le_sup' (s := Finset.univ ×ˢ Finset.univ)
    (f := fun r : ι T × ι T ↦
      |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T r.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T r.2 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            causalProcess (gZ T (i₁ : ℤ) r.1) (i₁ : ℤ) ω *
            causalProcess (gZ T (i₂ : ℤ) r.2) (i₂ : ℤ) ω -
        lagWindowCovMatrix K (k T) (fun i s ↦ causalProcess (gZ T i s) i ω) T r.1 r.2|)
    (Finset.mem_product.mpr ⟨Finset.mem_univ q.1, Finset.mem_univ q.2⟩)
  have h3 := Finset.le_sup' (s := Finset.univ ×ˢ Finset.univ)
    (f := fun r : ι T × ι T ↦
      |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T r.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T r.2 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            (Zh T (i₁ : ℤ) r.1 ω * Zh T (i₂ : ℤ) r.2 ω -
              causalProcess (gZ T (i₁ : ℤ) r.1) (i₁ : ℤ) ω *
                causalProcess (gZ T (i₂ : ℤ) r.2) (i₂ : ℤ) ω)|)
    (Finset.mem_product.mpr ⟨Finset.mem_univ q.1, Finset.mem_univ q.2⟩)
  linarith [abs_sub_le
    ((T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
      K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω)
    ((T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
      K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
        causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
        causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω)
    (normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i s ↦ causalProcess (gZ T i s) i) T q.1 q.2),
    abs_sub_le
    ((T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T q.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T q.2 + 1) T,
      K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
        causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
        causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω)
    (lagWindowCovMatrix K (k T) (fun i s ↦ causalProcess (gZ T i s) i ω) T q.1 q.2)
    (normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i s ↦ causalProcess (gZ T i s) i) T q.1 q.2),
    heq ▸ h3]

/-- Unified plug-in lag-window covariance convergence rate given an $O_p(T^{2 \gamma_\Delta})$
square-sum deviation bound on empirical influence processes `Zh`. -/
theorem isBigOProb_plugin_cov_of_sum_sq {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*}
    [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ}
    {Zh : ∀ T, ℤ → ι T → (ℤ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX β₀ αp γd γΔ e₂ : ℝ} (hm : 8 ≤ m)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) β₀)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((Finset.univ : Finset (ι T)).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (a : ∀ T, ι T → ℕ) {M : ℕ → ℕ} (ha : ∀ T, ∀ j : ι T, a T j ≤ M T)
    (hM : ∃ CM ≥ 0, ∀ᶠ T in atTop, (M T : ℝ) ≤ CM * (T : ℝ) ^ γd)
    (hZh_m : ∀ T i (j : ι T), Measurable (Zh T i j))
    (hγΔ : γΔ ≤ 2 * αp / m + 1 / 2)
    (hΔ : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : ι T ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (Zh T i j ω - causalProcess (gZ T i j) i ω) ^ 2)
      (fun T ↦ (T : ℝ) ^ (2 * γΔ)))
    (hbdry_exp : 4 * αp / m + γd / 2 - 1 / 2 ≤ e₂)
    (hpop_exp : 8 * αp / m + β₀ - 1 / 2 ≤ e₂)
    (hplug_exp : 2 * αp / m + γΔ - 1 / 2 ≤ e₂) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦
        |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (a T p.1 + 1) T, ∑ i₂ ∈ Finset.Icc (a T p.2 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) p.1 ω * Zh T (i₂ : ℤ) p.2 ω -
          normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i r ↦ causalProcess (gZ T i r) i) T p.1 p.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ β₀ + k T * (T : ℝ) ^ e₂) :=
  let hplug := isBigOProb_sup'_lagWindow_plugin hK hk hm hZ (fun _ ↦ Finset.univ_nonempty) hcard a
    (fun T i j _ ↦ hZh_m T i j) hγΔ hΔ
  isBigOProb_plugin_cov_of_interior hK hk hm hZ hcard a ha hM hbdry_exp hpop_exp
    (isBigOProb_le_covRate hk hplug_exp hplug.2)

end Papers.arxiv_2110_14067
