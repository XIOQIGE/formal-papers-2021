module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.SingleChangeKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.CesaroStrongLaw.TriangularArray
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Change-Point Consistency for Multivariate Bernoulli Encoding

This module formalizes Theorem 1 (Single Change-Point Consistency, Section 3.4) of Wang and
Hsieh (2021), *An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in
Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.single_change_point_consistency`: convergence in probability of the
  normalized single-cut within-group variance minimizer `\hat{\tau}_N / N` to `\gamma^*` as
  `N \to \infty` when at least one coordinate exhibits a distributional jump and per-coordinate
  estimators are consistent on signal channels and boundary-concentrated on null channels.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Theorem 1 (lines 283–289): `single_change_point_consistency`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2105_05341

private lemma measurable_natDivSubAbs {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℕ) (hf : Measurable f) (N : ℕ) (c : ℝ) :
    Measurable (fun ω ↦ |(f ω : ℝ) / (N : ℝ) - c|) :=
  continuous_abs.measurable.comp (((measurable_from_top.comp hf).div_const _).sub_const _)

private lemma tendsto_measureReal_ge_zero_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ N, Measurable (f N))
    (hlim : ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | f N ω < δ}) atTop (𝓝 1)) :
    ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ f N ω}) atTop (𝓝 0) := by
  intro δ hδ
  have hcompl : ∀ N, P.real {ω | δ ≤ f N ω} = 1 - P.real {ω | f N ω < δ} := fun N ↦ by
    have hset : {ω | δ ≤ f N ω} = {ω | f N ω < δ}ᶜ := by ext ω; simp
    have hmeas : MeasurableSet {ω | f N ω < δ} := hf N measurableSet_Iio
    rw [hset, measureReal_compl hmeas]; simp [Measure.real_def]
  simp_rw [hcompl]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim δ hδ)

private lemma tendsto_measureReal_ge_zero_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hfg : ∀ᶠ N in atTop, ∀ ω, f N ω ≤ g N ω) {δ : ℝ}
    (hg : Tendsto (fun N ↦ P.real {ω | δ ≤ g N ω}) atTop (𝓝 0)) :
    Tendsto (fun N ↦ P.real {ω | δ ≤ f N ω}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hfg.mono fun _ hN ↦ measureReal_mono fun ω hω ↦ le_trans hω (hN ω))

private lemma tendsto_measureReal_ge_zero_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ f N ω}) atTop (𝓝 0))
    (hg : ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ g N ω}) atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ f N ω + g N ω}) atTop (𝓝 0) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf (δ / 2) (by positivity)).add (hg (δ / 2) (by positivity)))
    (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
  have hsub : {ω | δ ≤ f N ω + g N ω} ⊆ {ω | δ / 2 ≤ f N ω} ∪ {ω | δ / 2 ≤ g N ω} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot; push Not at hnot; linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_ge_zero_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι) (f : ι → ℕ → Ω → ℝ)
    (hf : ∀ i ∈ s, ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ f i N ω}) atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun N ↦ P.real {ω | δ ≤ ∑ i ∈ s, f i N ω}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro δ hδ
      have hemp : {ω : Ω | δ ≤ (0 : ℝ)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hδ.not_ge h
      simp [hemp]
  | @insert i s hi ih =>
      intro δ hδ
      simpa only [Finset.sum_insert hi] using tendsto_measureReal_ge_zero_add P
        (hf i (Finset.mem_insert_self i s)) (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) δ hδ

private lemma sum_Ioc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ t ∈ Finset.Ioc a b, f t) = ∑ i ∈ Finset.range (b - a), f (a + i + 1) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      by_cases hab' : a ≤ b
      · rw [Finset.sum_Ioc_succ_top hab', ih hab', show b + 1 - a = (b - a) + 1 by omega,
          Finset.sum_range_succ, show a + (b - a) + 1 = b + 1 by omega]
      · have ha : a = b + 1 := by omega
        subst ha; simp

private lemma div_sub_div_lt_of_close {x y γ c δ : ℝ} (hc : 0 < c) (hden : c ≤ y)
    (hx : |x - γ| < δ * c / 4) (hy : |y - γ| < δ * c / 4) :
    |x - y| / y < δ := by
  have hδ : 0 < δ := by have h0 : 0 < δ * c / 4 := (abs_nonneg _).trans_lt hx; nlinarith
  have hnum : |x - y| < δ * c / 2 := by
    have htri := abs_sub_le x γ y; rw [abs_sub_comm γ y] at htri; linarith
  calc |x - y| / y ≤ |x - y| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hden
    _ < (δ * c / 2) / c := div_lt_div_of_pos_right hnum hc
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

private lemma tendsto_segment_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V : ℕ}
    (a b : ℕ → ℕ) (hab : ∀ N, 2 ≤ N → a N < b N ∧ b N ≤ N)
    (hlen : Tendsto (fun N ↦ ((b N - a N : ℕ) : ℝ)) atTop atTop)
    (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
    (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
    (j : Fin V) (p : ℝ)
    (hE_mean : ∀ N t, 2 ≤ N → a N < t → t ≤ b N → ∫ ω, (E N j t ω : ℝ) ∂P = p) :
    ∀ δ > 0, Tendsto (fun N ↦ P.real
      {ω | δ ≤ |(∑ t ∈ Finset.Ioc (a N) (b N),
        if E N j t ω = 1 then (1 : ℝ) else 0) / ((b N - a N : ℕ) : ℝ) - p|})
      atTop (𝓝 0) := by
  intro δ hδ; let k : ℕ → ℕ := fun n ↦ b n - a n
  let X : ℕ → ℕ → Ω → ℝ := fun n i ω ↦ (E n j (a n + i + 1) ω : ℝ)
  have hexp_lim : Tendsto
      (fun N ↦ 2 * Real.exp (-2 * δ ^ 2 * (k N : ℝ) / ((1 : ℝ) - (0 : ℝ)) ^ 2))
      atTop (𝓝 0) := by
    have hneg : -(2 * δ ^ 2) < 0 := neg_lt_zero.mpr (by positivity)
    have hexp0 : Tendsto (fun N ↦ 2 * Real.exp (-(2 * δ ^ 2) * (k N : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (hlen.const_mul_atTop_of_neg hneg)).const_mul 2
    simpa [neg_mul] using hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  obtain ⟨hab_lt, hb_le⟩ := hab N hN; have hk_pos : 0 < k N := Nat.sub_pos_of_lt hab_lt
  have hmeas : ∀ i < k N, AEMeasurable (X N i) P := fun i _ ↦
    (measurable_from_top.comp (hE_meas N j (a N + i + 1))).aemeasurable
  have hbdd : ∀ i < k N, ∀ᵐ ω ∂P, X N i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    Eventually.of_forall fun ω ↦ by rcases hE_bin N j (a N + i + 1) ω with h | h <;> simp [X, h]
  have hindep : iIndepFun ((Finset.range (k N)).restrict (X N)) P := by
    let ι : ↥(Finset.range (k N)) → Fin N := fun i ↦
      ⟨a N + i.1, by have hi := Finset.mem_range.mp i.2; dsimp [k] at hi; omega⟩
    exact (hE_indep N j).precomp (g := ι) fun i₁ i₂ h ↦ by
      ext; dsimp [ι] at h; have := Fin.mk.inj h; omega
  have hhoeff := measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc (k := k) (a := 0) (b := 1)
    zero_lt_one hδ.le hk_pos hmeas hbdd hindep
  have hrow : ∀ ω, rowAvg k X N ω = (∑ t ∈ Finset.Ioc (a N) (b N),
      if E N j t ω = 1 then (1 : ℝ) else 0) / ((b N - a N : ℕ) : ℝ) := fun ω ↦ by
    rw [rowAvg_real_eq, sum_Ioc_eq_sum_range _ hab_lt.le, div_eq_inv_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hE_bin N j (a N + i + 1) ω with h | h <;> simp [X, h]
  have hexp_mean : (k N : ℝ)⁻¹ * ∑ i ∈ Finset.range (k N), ∫ ω', X N i ω' ∂P = p := by
    have hterm : ∀ i ∈ Finset.range (k N), ∫ ω', X N i ω' ∂P = p := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi; dsimp [k] at hi'
      exact hE_mean N (a N + i + 1) hN (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), one_mul]
  simpa only [hrow, hexp_mean] using hhoeff

private lemma tendsto_singleCutLeftEst_hat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V : ℕ} (τStar : ℕ → ℕ) (γStar : ℝ)
    (hγ0 : 0 < γStar) (hτStar_bnd : ∀ N, 2 ≤ N → 0 < τStar N ∧ τStar N < N)
    (hτStar_lim : Tendsto (fun N ↦ (τStar N : ℝ) / (N : ℝ)) atTop (𝓝 γStar))
    (p₁ : Fin V → ℝ) (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
    (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
    (hE_mean1 : ∀ N j t, 1 ≤ t → t ≤ τStar N → ∫ ω, (E N j t ω : ℝ) ∂P = p₁ j)
    (τHatSeq : ℕ → Fin V → Ω → ℕ) (hτHatSeq_meas : ∀ N j, Measurable (τHatSeq N j))
    (j : Fin V)
    (hτHatSeq_sig : ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1)) :
    ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | δ ≤ |singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) - p₁ j|})
      atTop (𝓝 0) := by
  have htau_top : Tendsto (fun N ↦ ((τStar N - 0 : ℕ) : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hγ0 hτStar_lim tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only; rw [Nat.sub_zero, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have htrue0 := tendsto_segment_hoeffding P (fun _ ↦ 0) τStar
    (fun N hN ↦ ⟨(hτStar_bnd N hN).1, (hτStar_bnd N hN).2.le⟩) htau_top
    E hE_meas hE_bin hE_indep j (p₁ j) (fun N t _ ht1 ht2 ↦ hE_mean1 N j t ht1 ht2)
  have htrue : ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | δ ≤ |singleCutLeftEst (fun t ↦ E N j t ω) (τStar N) - p₁ j|})
      atTop (𝓝 0) := by
    intro δ hδ
    simpa only [Nat.sub_zero, ← singleCutLeftEst_def] using htrue0 δ hδ
  have hhat_ge := tendsto_measureReal_ge_zero_of_lt_one P
    (fun N ↦ measurable_natDivSubAbs (τHatSeq N j) (hτHatSeq_meas N j) N γStar) hτHatSeq_sig
  have hdiff : ∀ δ > 0, Tendsto (fun N ↦ P.real
      {ω | δ ≤ |singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
        singleCutLeftEst (fun t ↦ E N j t ω) (τStar N)|}) atTop (𝓝 0) := by
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hτStar_lim (γStar / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hτStar_lim (δ * (γStar / 2) / 4) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hhat_ge (min (γStar / 2) (δ * (γStar / 2) / 4)) (lt_min (by positivity) (by positivity)))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop (max 2 (max N₁ N₂))).mono fun N hN ↦ ?_)
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hτ1 : |(τStar N : ℝ) / (N : ℝ) - γStar| < γStar / 2 := by
      simpa [Real.dist_eq] using
        hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hτ2 : |(τStar N : ℝ) / (N : ℝ) - γStar| < δ * (γStar / 2) / 4 := by
      simpa [Real.dist_eq] using
        hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk_pos : 0 < τHatSeq N j ω := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hN_pos).mp
      (by linarith [(abs_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))).1]))
    have hpert := singleCutLeftEst_sub_le (E := fun t ↦ E N j t ω) hk_pos (hτStar_bnd N hN2).1
    have hnum := div_sub_div_lt_of_close (by positivity : 0 < γStar / 2)
      (by linarith [(abs_lt.mp hτ1).1]) (lt_of_lt_of_le hlt (min_le_right _ _)) hτ2
    rw [← sub_div, abs_div, abs_of_pos hN_pos, div_div_div_cancel_right₀ hN_pos.ne'] at hnum
    linarith
  intro δ hδ
  exact tendsto_measureReal_ge_zero_of_bound P
    (Eventually.of_forall fun N ω ↦
      abs_sub_le _ (singleCutLeftEst (fun t ↦ E N j t ω) (τStar N)) _)
    (tendsto_measureReal_ge_zero_add P hdiff htrue δ hδ)

private lemma tendsto_singleCutRightEst_hat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V : ℕ} (τStar : ℕ → ℕ) (γStar : ℝ)
    (hγ1 : γStar < 1) (hτStar_bnd : ∀ N, 2 ≤ N → 0 < τStar N ∧ τStar N < N)
    (hτStar_lim : Tendsto (fun N ↦ (τStar N : ℝ) / (N : ℝ)) atTop (𝓝 γStar))
    (p₂ : Fin V → ℝ) (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
    (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
    (hE_mean2 : ∀ N j t, τStar N < t → t ≤ N → ∫ ω, (E N j t ω : ℝ) ∂P = p₂ j)
    (τHatSeq : ℕ → Fin V → Ω → ℕ) (hτHatSeq_meas : ∀ N j, Measurable (τHatSeq N j))
    (j : Fin V)
    (hτHatSeq_sig : ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1)) :
    ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | δ ≤ |singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N - p₂ j|})
      atTop (𝓝 0) := by
  have hk_top : Tendsto (fun N ↦ ((N - τStar N : ℕ) : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop (sub_pos.mpr hγ1)
      (tendsto_const_nhds.sub hτStar_lim) tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    dsimp only; rw [Nat.cast_sub (hτStar_bnd N hN).2.le, sub_mul, one_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have htrue0 := tendsto_segment_hoeffding P τStar id
    (fun N hN ↦ ⟨(hτStar_bnd N hN).2, le_rfl⟩) hk_top
    E hE_meas hE_bin hE_indep j (p₂ j) (fun N t _ ht1 ht2 ↦ hE_mean2 N j t ht1 ht2)
  have htrue : ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | δ ≤ |singleCutRightEst (fun t ↦ E N j t ω) (τStar N) N - p₂ j|})
      atTop (𝓝 0) := by
    intro δ hδ
    simpa only [← singleCutRightEst_def, id_eq] using htrue0 δ hδ
  have hhat_ge := tendsto_measureReal_ge_zero_of_lt_one P
    (fun N ↦ measurable_natDivSubAbs (τHatSeq N j) (hτHatSeq_meas N j) N γStar) hτHatSeq_sig
  have hdiff : ∀ δ > 0, Tendsto (fun N ↦ P.real
      {ω | δ ≤ |singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N -
        singleCutRightEst (fun t ↦ E N j t ω) (τStar N) N|}) atTop (𝓝 0) := by
    intro δ hδ; have h1γ : 0 < 1 - γStar := sub_pos.mpr hγ1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hτStar_lim ((1 - γStar) / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hτStar_lim (δ * ((1 - γStar) / 2) / 4)
      (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hhat_ge (min ((1 - γStar) / 2) (δ * ((1 - γStar) / 2) / 4))
        (lt_min (by positivity) (by positivity)))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop (max 2 (max N₁ N₂))).mono fun N hN ↦ ?_)
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hτ1 : |(τStar N : ℝ) / (N : ℝ) - γStar| < (1 - γStar) / 2 := by
      simpa [Real.dist_eq] using
        hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hτ2 : |(τStar N : ℝ) / (N : ℝ) - γStar| < δ * ((1 - γStar) / 2) / 4 := by
      simpa [Real.dist_eq] using
        hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk_lt : τHatSeq N j ω < N := Nat.cast_lt.mp ((div_lt_one hN_pos).mp
      (by linarith [(abs_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))).2]))
    have hτ_lt : τStar N < N := (hτStar_bnd N hN2).2
    have hpert := singleCutRightEst_sub_le (E := fun t ↦ E N j t ω) hk_lt hτ_lt
    have hlt2' : |(1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) - (1 - γStar)| <
        δ * ((1 - γStar) / 2) / 4 := by
      simpa [sub_sub_sub_cancel_left, abs_sub_comm] using lt_of_lt_of_le hlt (min_le_right _ _)
    have hτ2' : |(1 - (τStar N : ℝ) / (N : ℝ)) - (1 - γStar)| < δ * ((1 - γStar) / 2) / 4 := by
      simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hτ2
    have hnum := div_sub_div_lt_of_close (by positivity : 0 < (1 - γStar) / 2)
      (by linarith [(abs_lt.mp hτ1).2]) hlt2' hτ2'
    have hden_eq : ((N - τStar N : ℕ) : ℝ) / (N : ℝ) = 1 - (τStar N : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hτ_lt.le, sub_div, div_self hN_pos.ne']
    have hnum_eq : |(1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) - (1 - (τStar N : ℝ) / (N : ℝ))| =
        |(τHatSeq N j ω : ℝ) - (τStar N : ℝ)| / (N : ℝ) := by
      rw [show (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) - (1 - (τStar N : ℝ) / (N : ℝ)) =
        -((τHatSeq N j ω : ℝ) - (τStar N : ℝ)) / (N : ℝ) by ring,
        abs_div, abs_neg, abs_of_pos hN_pos]
    rw [hnum_eq, ← hden_eq, div_div_div_cancel_right₀ hN_pos.ne'] at hnum
    linarith
  intro δ hδ
  exact tendsto_measureReal_ge_zero_of_bound P
    (Eventually.of_forall fun N ω ↦
      abs_sub_le _ (singleCutRightEst (fun t ↦ E N j t ω) (τStar N) N) _)
    (tendsto_measureReal_ge_zero_add P hdiff htrue δ hδ)

private lemma tendsto_tau0_div {γStar : ℝ} (hγ0 : 0 < γStar) (hγ1 : γStar < 1) :
    Tendsto (fun N ↦ ((max 1 (min (N - 1) (Nat.floor ((N : ℝ) * γStar))) : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 γStar) := by
  have htop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Nat.floor ((N : ℝ) * γStar) :=
    (tendsto_atTop.mp htop (1 / γStar)).mono fun N hN ↦
      Nat.le_floor (by simpa using (div_le_iff₀ hγ0).mp hN)
  have hev2 : ∀ᶠ N : ℕ in atTop, Nat.floor ((N : ℝ) * γStar) ≤ N - 1 := by
    filter_upwards [tendsto_atTop.mp htop (1 / (1 - γStar)), eventually_ge_atTop 1] with N hN hN1
    have h1 : 1 ≤ (N : ℝ) * (1 - γStar) := (div_le_iff₀ (sub_pos.mpr hγ1)).mp hN
    refine Nat.floor_le_of_le ?_; rw [Nat.cast_sub hN1, Nat.cast_one]; linarith
  have hev_eq : ∀ᶠ N : ℕ in atTop,
      ((max 1 (min (N - 1) (Nat.floor ((N : ℝ) * γStar))) : ℕ) : ℝ) / (N : ℝ) =
      ((Nat.floor ((N : ℝ) * γStar) : ℕ) : ℝ) / (N : ℝ) := by
    filter_upwards [hev1, hev2] with N h1 h2; rw [min_eq_right h2, max_eq_right h1]
  rw [tendsto_congr' hev_eq, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε; refine ⟨M + 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hfl_le := Nat.floor_le (mul_nonneg hN_pos.le hγ0.le)
  have hlt_fl := Nat.lt_floor_add_one ((N : ℝ) * γStar)
  rw [Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hN_pos).mpr (hfl_le.trans_eq (mul_comm _ _)))),
    neg_sub]
  have h1 : γStar - ((Nat.floor ((N : ℝ) * γStar) : ℕ) : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
    rw [show γStar - ((Nat.floor ((N : ℝ) * γStar) : ℕ) : ℝ) / (N : ℝ) =
      ((N : ℝ) * γStar - ((Nat.floor ((N : ℝ) * γStar) : ℕ) : ℝ)) / (N : ℝ) by field_simp]
    exact div_lt_div_of_pos_right (by linarith) hN_pos
  have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by gcongr; exact_mod_cast hN
  linarith

private lemma sq_sub_est_le_one (E : ℕ → ℕ) (k N : ℕ) :
    (singleCutLeftEst E k - singleCutRightEst E k N) ^ 2 ≤ 1 := by
  have h1 := singleCutLeftEst_mem_Icc E k; have h2 := singleCutRightEst_mem_Icc E k N
  have habs : |singleCutLeftEst E k - singleCutRightEst E k N| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  nlinarith [abs_nonneg (singleCutLeftEst E k - singleCutRightEst E k N),
    sq_abs (singleCutLeftEst E k - singleCutRightEst E k N)]

private lemma tendsto_G_hat_tau0_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V u : ℕ}
    (γStar : ℝ) (hγ0 : 0 < γStar) (hγ1 : γStar < 1) (E : ℕ → Fin V → ℕ → Ω → ℕ)
    (τHatSeq : ℕ → Fin V → Ω → ℕ) (hτHatSeq_meas : ∀ N j, Measurable (τHatSeq N j))
    (hτHatSeq_bnd : ∀ N j ω, τHatSeq N j ω ≤ N)
    (hτHatSeq_sig : ∀ j : Fin V, j.1 < u → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1))
    (hτHatSeq_null : ∀ j : Fin V, u ≤ j.1 → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | min ((τHatSeq N j ω : ℝ) / (N : ℝ))
        (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) < δ}) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) :
    let τ₀ : ℕ → ℕ := fun N ↦ max 1 (min (N - 1) (Nat.floor ((N : ℝ) * γStar)))
    Tendsto (fun N ↦ P.real {ω | c ≤ singleCutVariance
      (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω))
      N ((τ₀ N : ℝ) / (N : ℝ))}) atTop (𝓝 0) := by
  intro τ₀; set mStar : ℝ := min γStar (1 - γStar)
  have hmStar : 0 < mStar := lt_min hγ0 (sub_pos.mpr hγ1)
  have hτ₀_bnd : ∀ N, 2 ≤ N → 0 < τ₀ N ∧ τ₀ N < N := fun N hN ↦
    ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      max_lt (by omega) (lt_of_le_of_lt (min_le_left _ _) (by omega))⟩
  have hτ₀_lim : Tendsto (fun N ↦ (τ₀ N : ℝ) / (N : ℝ)) atTop (𝓝 γStar) :=
    tendsto_tau0_div hγ0 hγ1
  let term : Fin V → ℕ → Ω → ℝ := fun j N ω ↦
    singleCutWeight ((τHatSeq N j ω : ℝ) / (N : ℝ)) ((τ₀ N : ℝ) / (N : ℝ)) *
      (singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
        singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N) ^ 2
  have hev_eq : ∀ᶠ N in atTop, ∀ ω, singleCutVariance
      (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω))
      N ((τ₀ N : ℝ) / (N : ℝ)) ≤ ∑ j : Fin V, term j N ω :=
    (eventually_ge_atTop 2).mono fun N hN ω ↦
      (singleCutVariance_div_eq_sum_singleCutWeight _
        (hτ₀_bnd N hN).1 (hτ₀_bnd N hN).2 _ (hτHatSeq_bnd N · ω)).le
  refine tendsto_measureReal_ge_zero_of_bound P hev_eq
    (tendsto_measureReal_ge_zero_sum P Finset.univ term (fun j _ δ hδ ↦ ?_) c hc)
  have hw_lim : Tendsto (fun N ↦ P.real
      {ω | δ ≤ singleCutWeight ((τHatSeq N j ω : ℝ) / (N : ℝ)) ((τ₀ N : ℝ) / (N : ℝ))})
      atTop (𝓝 0) := by
    by_cases hju : j.1 < u
    · obtain ⟨δ₁, hδ₁, hcont⟩ :=
        exists_delta_singleCutWeight_sub_lt ⟨hγ0, hγ1⟩ (by positivity : 0 < δ / 2)
      have hhat_ge := tendsto_measureReal_ge_zero_of_lt_one P
        (fun N ↦ measurable_natDivSubAbs (τHatSeq N j) (hτHatSeq_meas N j) N γStar)
        (hτHatSeq_sig j hju) δ₁ hδ₁
      have hstep : 0 < (δ / 2) * mStar := mul_pos (half_pos hδ) hmStar
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhat_ge
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_order.mp hτ₀_lim).1 (γStar - (δ / 2) * mStar) (sub_lt_self _ hstep),
        (tendsto_order.mp hτ₀_lim).2 (γStar + (δ / 2) * mStar) (lt_add_of_pos_right _ hstep)]
        with N hN hlo hhi
      refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt; push Not at hlt
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hγ₀_mem : (τ₀ N : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr (hτ₀_bnd N hN).1) hN_pos,
          (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr (hτ₀_bnd N hN).2)⟩
      have hdiff1 := hcont hlt _ hγ₀_mem
      have hdiff2 : singleCutWeight γStar ((τ₀ N : ℝ) / (N : ℝ)) < δ / 2 :=
        (singleCutWeight_left_le_div_min hγ0 hγ1).trans_lt
          ((div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hmStar).trans_eq
            (mul_div_cancel_right₀ _ hmStar.ne'))
      linarith [(abs_lt.mp hdiff1).2]
    · push Not at hju
      have hnull_ge := tendsto_measureReal_ge_zero_of_lt_one P
        (fun N ↦ Measurable.min ((measurable_from_top.comp (hτHatSeq_meas N j)).div_const _)
          (measurable_const.sub ((measurable_from_top.comp (hτHatSeq_meas N j)).div_const _)))
        (hτHatSeq_null j hju) (δ * (mStar / 2)) (by positivity)
      have hhalf : 0 < mStar / 2 := half_pos hmStar
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnull_ge
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop 2,
        (tendsto_order.mp hτ₀_lim).1 (γStar - mStar / 2) (sub_lt_self _ hhalf),
        (tendsto_order.mp hτ₀_lim).2 (γStar + mStar / 2) (lt_add_of_pos_right _ hhalf)]
        with N hN hlo hhi
      refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt; push Not at hlt
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hγ₀_mem : (τ₀ N : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr (hτ₀_bnd N hN).1) hN_pos,
          (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr (hτ₀_bnd N hN).2)⟩
      have hmγ₀ : mStar / 2 ≤ min ((τ₀ N : ℝ) / (N : ℝ)) (1 - (τ₀ N : ℝ) / (N : ℝ)) :=
        le_min (by linarith [min_le_left γStar (1 - γStar)])
          (by linarith [min_le_right γStar (1 - γStar)])
      have hw_le := singleCutWeight_le_div_min (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (hτHatSeq_bnd N j ω))) hγ₀_mem.1 hγ₀_mem.2
      have hdiv_lt : min ((τHatSeq N j ω : ℝ) / (N : ℝ)) (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) /
          min ((τ₀ N : ℝ) / (N : ℝ)) (1 - (τ₀ N : ℝ) / (N : ℝ)) < δ :=
        ((div_le_div_of_nonneg_left (le_min (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
          (sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (hτHatSeq_bnd N j ω)))))
          hhalf hmγ₀).trans_lt (div_lt_div_of_pos_right hlt hhalf)).trans_eq
          (mul_div_cancel_right₀ _ hhalf.ne')
      linarith
  refine tendsto_measureReal_ge_zero_of_bound P
    ((eventually_ge_atTop 2).mono fun N hN ω ↦ ?_) hw_lim
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hw_nn := singleCutWeight_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
    ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (hτHatSeq_bnd N j ω)))
    (div_pos (Nat.cast_pos.mpr (hτ₀_bnd N hN).1) hN_pos)
    ((div_lt_one hN_pos).mpr (Nat.cast_lt.mpr (hτ₀_bnd N hN).2))
  exact (mul_le_mul_of_nonneg_left (sq_sub_est_le_one (fun t ↦ E N j t ω) (τHatSeq N j ω) N)
    hw_nn).trans_eq (mul_one _)

/-- **Theorem 1 (Single Change-Point Consistency)**: Suppose `1 ≤ u ≤ V`, the true change point
`τStar N` satisfies `0 < τStar N < N` for `N ≥ 2` and `τStar N / N → γStar ∈ (0, 1)`, and for each
`N` and `j : Fin V`, `{E N j t}_{t=1}^N` are independent `0`-`1` Bernoulli random variables with
mean `p₁ j` on `1 ≤ t ≤ τStar N` and `p₂ j` on `τStar N < t ≤ N`, where `p₁ j ≠ p₂ j` for
`j < u`. If the per-sequence estimators `τHatSeq N j` satisfy `τHatSeq N j / N → γStar` in
probability for `j < u` and `min (τHatSeq N j / N) (1 - τHatSeq N j / N) → 0` in probability for
`u ≤ j`, then any measurable minimizer `τHat N` of the single-cut within-group variance over
`0 < τ < N` satisfies `τHat N / N → γStar` in probability as `N → ∞`. -/
theorem single_change_point_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {V u : ℕ} (hu1 : 1 ≤ u) (huV : u ≤ V)
    (τStar : ℕ → ℕ) (γStar : ℝ) (hγ0 : 0 < γStar) (hγ1 : γStar < 1)
    (hτStar_bnd : ∀ N, 2 ≤ N → 0 < τStar N ∧ τStar N < N)
    (hτStar_lim : Tendsto (fun N ↦ (τStar N : ℝ) / (N : ℝ)) atTop (𝓝 γStar))
    (p₁ p₂ : Fin V → ℝ) (hp_sig : ∀ j : Fin V, j.1 < u → p₁ j ≠ p₂ j)
    (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
    (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
    (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
    (hE_mean1 : ∀ N j t, 1 ≤ t → t ≤ τStar N → ∫ ω, (E N j t ω : ℝ) ∂P = p₁ j)
    (hE_mean2 : ∀ N j t, τStar N < t → t ≤ N → ∫ ω, (E N j t ω : ℝ) ∂P = p₂ j)
    (τHatSeq : ℕ → Fin V → Ω → ℕ) (hτHatSeq_meas : ∀ N j, Measurable (τHatSeq N j))
    (hτHatSeq_bnd : ∀ N j ω, τHatSeq N j ω ≤ N)
    (hτHatSeq_sig : ∀ j : Fin V, j.1 < u → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1))
    (hτHatSeq_null : ∀ j : Fin V, u ≤ j.1 → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | min ((τHatSeq N j ω : ℝ) / (N : ℝ))
        (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) < δ}) atTop (𝓝 1))
    (τHat : ℕ → Ω → ℕ) (hτHat_meas : ∀ N, Measurable (τHat N))
    (hτHat_bnd : ∀ N ω, 2 ≤ N → 0 < τHat N ω ∧ τHat N ω < N)
    (hτHat_min : ∀ N ω τ, 2 ≤ N → 0 < τ → τ < N →
      singleCutVariance (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω))
        N ((τHat N ω : ℝ) / (N : ℝ)) ≤
      singleCutVariance (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω))
        N ((τ : ℝ) / (N : ℝ))) :
    ∀ ε > 0, Tendsto (fun N ↦ P.real {ω | |(τHat N ω : ℝ) / (N : ℝ) - γStar| < ε})
      atTop (𝓝 1) := by
  intro ε hε; set mStar : ℝ := min γStar (1 - γStar)
  have hmStar : 0 < mStar := lt_min hγ0 (sub_pos.mpr hγ1)
  set S : ℝ := ∑ j : Fin V, if j.1 < u then (p₁ j - p₂ j) ^ 2 else 0
  have hS_pos : 0 < S := by
    let j₀ : Fin V := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1) huV⟩
    have hj₀ : 0 < (if j₀.1 < u then (p₁ j₀ - p₂ j₀) ^ 2 else 0) := by
      have h0u : j₀.1 < u := hu1
      split_ifs; exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hp_sig j₀ h0u))
    refine lt_of_lt_of_le hj₀ (Finset.single_le_sum
      (f := fun j : Fin V ↦ if j.1 < u then (p₁ j - p₂ j) ^ 2 else 0)
      (fun j _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (Finset.mem_univ j₀))
  set c₀ : ℝ := (1 / 2) * mStar * ε * S
  have hc₀ : 0 < c₀ := by positivity
  let τ₀ : ℕ → ℕ := fun N ↦ max 1 (min (N - 1) (Nat.floor ((N : ℝ) * γStar)))
  have hτ₀_bnd : ∀ N, 2 ≤ N → 0 < τ₀ N ∧ τ₀ N < N := fun N hN ↦
    ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      max_lt (by omega) (lt_of_le_of_lt (min_le_left _ _) (by omega))⟩
  let G_hat : ℕ → Ω → ℝ → ℝ := fun N ω γ ↦
    singleCutVariance (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω)) N γ
  have hG_tau0_lim := tendsto_G_hat_tau0_zero P γStar hγ0 hγ1 E τHatSeq hτHatSeq_meas
    hτHatSeq_bnd hτHatSeq_sig hτHatSeq_null (by positivity : 0 < c₀ / 2)
  obtain ⟨δ₁, hδ₁, hcont₁⟩ :=
    exists_delta_singleCutWeight_sub_lt ⟨hγ0, hγ1⟩ (by positivity : 0 < (1 / 4) * mStar * ε)
  let δ₂ : Fin V → ℝ := fun j ↦ (1 / 12) * |p₁ j - p₂ j|
  let bad_j : Fin V → ℕ → Set Ω := fun j N ↦
    {ω | δ₁ ≤ |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar|} ∪
    ({ω | δ₂ j ≤ |singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) - p₁ j|} ∪
      {ω | δ₂ j ≤ |singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N - p₂ j|})
  have hbad_j_lim : ∀ j : Fin V, j.1 < u →
      Tendsto (fun N ↦ P.real (bad_j j N)) atTop (𝓝 0) := fun j hju ↦ by
    have h1 := tendsto_measureReal_ge_zero_of_lt_one P
      (fun N ↦ measurable_natDivSubAbs (τHatSeq N j) (hτHatSeq_meas N j) N γStar)
      (hτHatSeq_sig j hju) δ₁ hδ₁
    have hδ₂ : 0 < δ₂ j := mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr (hp_sig j hju)))
    have h2 := tendsto_singleCutLeftEst_hat P τStar γStar hγ0 hτStar_bnd hτStar_lim p₁ E
      hE_meas hE_bin hE_indep hE_mean1 τHatSeq hτHatSeq_meas j (hτHatSeq_sig j hju) (δ₂ j) hδ₂
    have h3 := tendsto_singleCutRightEst_hat P τStar γStar hγ1 hτStar_bnd hτStar_lim p₂ E
      hE_meas hE_bin hE_indep hE_mean2 τHatSeq hτHatSeq_meas j (hτHatSeq_sig j hju) (δ₂ j) hδ₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add (h2.add h3)) (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
    exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
  let sigIdx : Finset (Fin V) := Finset.univ.filter fun j : Fin V ↦ j.1 < u
  have hbad_union_lim : Tendsto (fun N ↦ ∑ j ∈ sigIdx, P.real (bad_j j N)) atTop (𝓝 0) := by
    have hgen : ∀ s : Finset (Fin V), (∀ j ∈ s, j.1 < u) →
        Tendsto (fun N ↦ ∑ j ∈ s, P.real (bad_j j N)) atTop (𝓝 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          simpa using (hbad_j_lim j (hs j (Finset.mem_insert_self j s))).add
            (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hgen sigIdx fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hcompl_lim : Tendsto (fun N ↦ P.real {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hG_tau0_lim.add hbad_union_lim)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    have hsub : {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|} ⊆
        {ω | c₀ / 2 ≤ G_hat N ω ((τ₀ N : ℝ) / (N : ℝ))} ∪ (⋃ j ∈ sigIdx, bad_j j N) := by
      intro ω hω; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
      by_cases hG0 : c₀ / 2 ≤ G_hat N ω ((τ₀ N : ℝ) / (N : ℝ))
      · exact Or.inl hG0
      · push Not at hG0; right; by_contra hno; push Not at hno
        have hτ_pos := (hτHat_bnd N ω hN).1; have hτ_lt := (hτHat_bnd N ω hN).2
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hγ_mem : (τHat N ω : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr hτ_pos) hN_pos,
            (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hτ_lt)⟩
        have hG_min := hτHat_min N ω (τ₀ N) hN (hτ₀_bnd N hN).1 (hτ₀_bnd N hN).2
        have hG_eq := singleCutVariance_div_eq_sum_singleCutWeight (fun j t ↦ E N j t ω)
          hτ_pos hτ_lt (fun j ↦ τHatSeq N j ω) (hτHatSeq_bnd N · ω)
        have hG_ge : c₀ ≤ G_hat N ω ((τHat N ω : ℝ) / (N : ℝ)) := by
          change c₀ ≤ singleCutVariance
            (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω))
            N ((τHat N ω : ℝ) / (N : ℝ))
          rw [hG_eq]
          have hc₀_eq : c₀ = ∑ j : Fin V,
              if j ∈ sigIdx then (1 / 2) * mStar * ε * (p₁ j - p₂ j) ^ 2 else 0 := by
            have hS_eq : S = ∑ j : Fin V, if j ∈ sigIdx then (p₁ j - p₂ j) ^ 2 else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by simp [sigIdx]
            rw [show c₀ = (1 / 2) * mStar * ε * S from rfl, hS_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
          rw [hc₀_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
          have hw_nn := singleCutWeight_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
            ((div_le_one hN_pos).mpr (Nat.cast_le.mpr (hτHatSeq_bnd N j ω))) hγ_mem.1 hγ_mem.2
          split_ifs with hj_sig
          · have hnot_bad := hno j hj_sig
            simp only [bad_j, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot_bad
            rcases hnot_bad with ⟨h1, h2, h3⟩
            have hw_star := min_mul_le_singleCutWeight_of_eps_le ⟨hγ0, hγ1⟩ hε hγ_mem hω
            have hw_diff := hcont₁ h1 _ hγ_mem
            have hw_lb : (3 / 4) * mStar * ε ≤ singleCutWeight ((τHatSeq N j ω : ℝ) / (N : ℝ))
                ((τHat N ω : ℝ) / (N : ℝ)) := by linarith [(abs_lt.mp hw_diff).1]
            have hgap_lb : (2 / 3 : ℝ) * (p₁ j - p₂ j) ^ 2 ≤
                (singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
                  singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N) ^ 2 := by
              set Δp := |p₁ j - p₂ j|
              set Δhat := |singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
                singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N|
              have htri : |(singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
                  singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N) - (p₁ j - p₂ j)| <
                  2 * δ₂ j :=
                calc |(singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
                        singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N) - (p₁ j - p₂ j)|
                    = |(singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) - p₁ j) -
                        (singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N - p₂ j)| := by
                      ring_nf
                  _ ≤ |singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) - p₁ j| +
                        |singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N - p₂ j| :=
                      abs_sub _ _
                  _ < δ₂ j + δ₂ j := add_lt_add h2 h3
                  _ = 2 * δ₂ j := by ring
              have hΔ_ge : (5 / 6 : ℝ) * Δp ≤ Δhat := by
                have h2δ : 2 * δ₂ j = (1 / 6 : ℝ) * Δp := by dsimp [δ₂, Δp]; ring
                linarith [(abs_lt.mp ((abs_abs_sub_abs_le _ _).trans_lt htri)).1]
              have hΔp_nn : 0 ≤ Δp := abs_nonneg _
              rw [← sq_abs (p₁ j - p₂ j), ← sq_abs (singleCutLeftEst _ _ - singleCutRightEst _ _ _)]
              change (2 / 3 : ℝ) * Δp ^ 2 ≤ Δhat ^ 2; nlinarith
            calc (1 / 2 : ℝ) * mStar * ε * (p₁ j - p₂ j) ^ 2
                = ((3 / 4 : ℝ) * mStar * ε) * ((2 / 3 : ℝ) * (p₁ j - p₂ j) ^ 2) := by ring
              _ ≤ singleCutWeight ((τHatSeq N j ω : ℝ) / (N : ℝ)) ((τHat N ω : ℝ) / (N : ℝ)) *
                    (singleCutLeftEst (fun t ↦ E N j t ω) (τHatSeq N j ω) -
                      singleCutRightEst (fun t ↦ E N j t ω) (τHatSeq N j ω) N) ^ 2 :=
                  mul_le_mul hw_lb hgap_lb (by positivity) (by positivity)
          · exact mul_nonneg hw_nn (sq_nonneg _)
        linarith
    have hunion := measureReal_union_le (μ := P)
      {ω | c₀ / 2 ≤ G_hat N ω ((τ₀ N : ℝ) / (N : ℝ))} (⋃ j ∈ sigIdx, bad_j j N)
    have hbi := measureReal_biUnion_finset_le (μ := P) sigIdx (fun j ↦ bad_j j N)
    calc P.real {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|}
        ≤ P.real ({ω | c₀ / 2 ≤ G_hat N ω ((τ₀ N : ℝ) / (N : ℝ))} ∪ ⋃ j ∈ sigIdx, bad_j j N) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | c₀ / 2 ≤ G_hat N ω ((τ₀ N : ℝ) / (N : ℝ))} +
            P.real (⋃ j ∈ sigIdx, bad_j j N) := hunion
      _ ≤ _ := by
          dsimp only [G_hat, τ₀]; push_cast; exact add_le_add_right hbi _
  have hcomp_eq : ∀ N, P.real {ω | |(τHat N ω : ℝ) / (N : ℝ) - γStar| < ε} =
      1 - P.real {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|} := fun N ↦ by
    have hset : {ω | |(τHat N ω : ℝ) / (N : ℝ) - γStar| < ε} =
        {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|}ᶜ := by ext ω; simp
    have hmeas : MeasurableSet {ω | ε ≤ |(τHat N ω : ℝ) / (N : ℝ) - γStar|} :=
      (measurable_natDivSubAbs (τHat N) (hτHat_meas N) N γStar) measurableSet_Ici
    rw [hset, measureReal_compl hmeas]; simp [Measure.real_def]
  simp_rw [hcomp_eq]; simpa using tendsto_const_nhds.sub hcompl_lim

end Papers.arxiv_2105_05341

end
