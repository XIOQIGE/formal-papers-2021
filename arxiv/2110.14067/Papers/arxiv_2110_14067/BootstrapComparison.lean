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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_14067.BootstrapProcedure
public import Papers.arxiv_2110_14067.InfluenceProcesses

import PaperLib.Probability.GaussianTail.MaxComparison
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bootstrap Gaussian Comparison and Normalized-Sum Matrix Bounds

Reusable Kolmogorov-distance Gaussian-comparison rates (`isBigOProb_bootMaxComp_of_covDiff`,
`isBigOProb_bootMaxComp_covRate`) for conditional multiplier Gaussian approximations and
normalized-sum covariance diagonal growth bounds (`sqrt_normalizedSumCovMatrix_diag_le_of_mrd`)
for `arXiv:2110.14067`.

## Main declarations

* `Papers.arxiv_2110_14067.sqrt_normalizedSumCovMatrix_diag_le_of_mrd`: $O(T^{\beta_0})$
  diagonal variance upper bound for $(m / 2, \alpha_0, \beta_0)$-MRD arrays.
* `Papers.arxiv_2110_14067.isBigOProb_bootMaxComp_of_covDiff`: conditional Gaussian-comparison
  Kolmogorov rate $O_p((T^{6\gamma} r_\Delta)^{1/6})$ from uniform matrix-entry errors.
* `Papers.arxiv_2110_14067.isBigOProb_bootMaxComp_covRate`: specialization to lag-window
  covariance-estimation rates.

## Source correspondence

Corresponds to the Gaussian-comparison step in the proof of Theorem 4 (`\label{thm.bootstrap}`,
`Arxiv.tex:2054-2095` and `2190-2210`).
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Shared Bootstrap Gaussian-Comparison and Conditional $L^{m/4}$ Bounds -/

lemma sSup_kolmogorov_hasLaw_congr {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Q : Measure Ω₁} {P' : Measure Ω₂} [Fintype ι] [Nonempty ι]
    {R : Ω₁ → ℝ} {ν : Measure (EuclideanSpace ℝ ι)} {Y : Ω₂ → EuclideanSpace ℝ ι}
    (hY : HasLaw Y ν P') :
    sSup (Set.range fun x : ℝ ↦
        |Q.real {ε | R ε ≤ x} - P'.real {y | univ.sup' univ_nonempty (fun j ↦ |Y y j|) ≤ x}|) =
      sSup (Set.range fun x : ℝ ↦
        |Q.real {ε | R ε ≤ x} - ν.real {z | univ.sup' univ_nonempty (fun j ↦ |z j|) ≤ x}|) :=
  congrArg (fun f : ℝ → ℝ ↦ sSup (Set.range f)) (funext fun x ↦ congrArg (fun t ↦
    |Q.real {ε | R ε ≤ x} - t|) (hY.measureReal_eq ((Continuous.finset_sup'_apply univ_nonempty
      fun j _ ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).abs).measurable measurableSet_Iic)))

lemma mul_sup'_abs_eq_univ {s : Finset ℕ} (hs : s.Nonempty) [Nonempty ↥s] {c : ℝ}
    (hc : 0 ≤ c) (f : ℕ → ℝ) :
    c * s.sup' hs (fun j ↦ |f j|) = univ.sup' univ_nonempty (fun j : ↥s ↦ |c * f j.1|) := by
  refine le_antisymm ?_ (sup'_le univ_nonempty _ fun j _ ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_sup' (fun l ↦ |f l|) j.2) hc)
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · rw [mul_comm, ← le_div_iff₀ hpos]; refine sup'_le hs _ fun j hj ↦ ?_
    rw [le_div_iff₀ hpos, mul_comm]
    have hle := le_sup' (f := fun l : ↥s ↦ |c * f l.1|) (mem_univ (⟨j, hj⟩ : ↥s))
    rwa [abs_mul, abs_of_nonneg hc] at hle

lemma abs_sup'_sub_sup'_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ} {η : ℝ}
    (h : ∀ j, |f j - g j| ≤ η) :
    |univ.sup' univ_nonempty (fun j ↦ |f j|) - univ.sup' univ_nonempty (fun j ↦ |g j|)| ≤ η := by
  have hle {a b : ι → ℝ} (hab : ∀ j, |a j - b j| ≤ η) :
      univ.sup' univ_nonempty (fun j ↦ |a j|) ≤ η + univ.sup' univ_nonempty (fun j ↦ |b j|) :=
    sup'_le _ _ fun j _ ↦ by
      have ht := abs_add_le (b j) (a j - b j); rw [add_sub_cancel] at ht
      linarith [hab j, le_sup' (f := fun l ↦ |b l|) (mem_univ j)]
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (hle h),
    sub_le_iff_le_add.mpr (hle fun j ↦ by rw [abs_sub_comm]; exact h j)⟩

lemma tendsto_log_pow_rpow_neg_zero {r γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ |Real.log (T : ℝ)| ^ r * (T : ℝ) ^ (-γ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) ^ r / (T : ℝ) ^ γ) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop r hγ).comp_tendsto
      tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (by simpa using hlim.abs)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hT1)),
    Real.rpow_neg (Nat.cast_nonneg T), ← div_eq_mul_inv]
  exact le_abs_self _

lemma tendsto_rpow_mul_sqrt_abs_log_zero {f : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_pos : ∀ᶠ T in atTop, 0 < f T) (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun T ↦ f T ^ p * Real.sqrt |Real.log (f T)|) atTop (𝓝 0) := by
  have hsq : Tendsto (fun T ↦ Real.sqrt |Real.log (f T) * f T ^ (2 * p)|) atTop (𝓝 0) := by
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (r := 2 * p) (by positivity)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf_lim, hf_pos⟩)).abs.sqrt
  refine hsq.congr' (hf_pos.mono fun T hT ↦ ?_)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT _), Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_eq_rpow (f T ^ (2 * p)), ← Real.rpow_mul hT.le,
    show 2 * p * (1 / 2 : ℝ) = p by ring, mul_comm]

lemma sqrt_log_mul_rpow_le {x C γ : ℝ} {T : ℕ} (hx : 1 ≤ x) (hC : 1 ≤ C) (hγ : 0 ≤ γ)
    (hT : 1 ≤ T) (hle : x ≤ C * (T : ℝ) ^ γ) :
    Real.sqrt (Real.log x) ≤
      Real.sqrt (Real.log C) + Real.sqrt γ * Real.sqrt |Real.log (T : ℝ)| := by
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have h1 : Real.log x ≤ Real.log C + γ * Real.log (T : ℝ) :=
    (Real.log_le_log (by linarith) hle).trans (by
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hTp _).ne', Real.log_rpow hTp])
  refine (Real.sqrt_le_sqrt h1).trans ?_; rw [Real.sqrt_eq_rpow]
  refine (Real.rpow_add_le_add_rpow (Real.log_nonneg hC) (mul_nonneg hγ
    (Real.log_nonneg (by exact_mod_cast hT))) (by norm_num) (by norm_num)).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hγ,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hT))]

lemma memLp_sqrt_two_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf : MemLp f (ENNReal.ofReal q) P) :
    MemLp (fun ω ↦ Real.sqrt (f ω)) (ENNReal.ofReal (2 * q)) P ∧
      (eLpNorm (fun ω ↦ Real.sqrt (f ω)) (ENNReal.ofReal (2 * q)) P).toReal ≤
        Real.sqrt ((eLpNorm f (ENNReal.ofReal q) P).toReal) := by
  have h2q : 0 < 2 * q := by positivity
  have heq : eLpNorm (fun ω ↦ Real.sqrt (f ω)) (ENNReal.ofReal (2 * q)) P =
      (eLpNorm f (ENNReal.ofReal q) P) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr h2q)
        ENNReal.ofReal_ne_top (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal h2q.le, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
      show 1 / q * (1 / 2 : ℝ) = 1 / (2 * q) by field_simp [hq.ne']]
    congr 1; refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), Real.eNorm_eq_ofReal (hf_nn ω),
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) (by norm_num),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 * q) = q by ring]
  exact ⟨lt_of_eq_of_lt heq (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top),
    by rw [heq, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]⟩

lemma sum_fin_filter_Icc_eq {T : ℕ} {s_i : Finset ℕ} (hs_subT : s_i ⊆ Icc 1 T)
    (a : ℕ → ℝ) (f : Fin T → ℝ) :
    (∑ r : Fin T, (if r.1 + 1 ∈ s_i then a (r.1 + 1) else 0) * f r) =
      ∑ i ∈ s_i, if hi : i - 1 < T then a i * f ⟨i - 1, hi⟩ else 0 := by
  simp_rw [ite_mul, zero_mul, ← sum_filter (p := fun r : Fin T ↦ r.1 + 1 ∈ s_i)]
  refine sum_bij (fun (r : Fin T) _ ↦ r.1 + 1) (fun _ hr ↦ (mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ have h := mem_Icc.mp (hs_subT hi); ⟨⟨i - 1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel h.1] using hi⟩, by dsimp; omega⟩)
    (fun r _ ↦ by simp [r.isLt])

lemma sum_fin_kernel_eq_Icc (T j₁ j₂ : ℕ) (K : ℝ → ℝ) (k : ℝ) (f₁ f₂ : ℕ → ℝ) :
    (∑ r₁ : Fin T, ∑ r₂ : Fin T,
        (if j₁ ≤ r₁.1 then (Real.sqrt (T : ℝ))⁻¹ * f₁ (r₁.1 + 1) else 0) *
        (if j₂ ≤ r₂.1 then (Real.sqrt (T : ℝ))⁻¹ * f₂ (r₂.1 + 1) else 0) *
        K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)) =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Icc (j₁ + 1) T, ∑ i₂ ∈ Icc (j₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * f₁ i₁ * f₂ i₂ := by
  rcases eq_or_ne T 0 with rfl | hT0; · simp
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
  have hsc : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hTp.le]
  have hs (j : ℕ) (g : ℕ → ℝ) : (∑ r : Fin T, if j ≤ r.1 then g (r.1 + 1) else 0) =
      ∑ i ∈ Icc (j + 1) T, g i := by
    have h := sum_fin_filter_Icc_eq (Icc_subset_Icc_left (Nat.le_add_left 1 j) :
      Icc (j + 1) T ⊆ Icc 1 T) g (fun _ ↦ 1)
    rw [show (∑ r : Fin T, if j ≤ r.1 then g (r.1 + 1) else 0) = ∑ r : Fin T,
      (if r.1 + 1 ∈ Icc (j + 1) T then g (r.1 + 1) else 0) * 1 from sum_congr rfl fun r _ ↦ by
      simp [show r.1 + 1 ∈ Icc (j + 1) T ↔ j ≤ r.1 from by simp only [mem_Icc]; omega], h]
    exact sum_congr rfl fun i hi ↦ by simp [show i - 1 < T by have := (mem_Icc.mp hi).2; omega]
  rw [mul_sum, ← hs j₁]; refine sum_congr rfl fun r₁ _ ↦ ?_
  by_cases hr₁ : j₁ ≤ r₁.1 <;> simp only [hr₁, ↓reduceIte, zero_mul, sum_const_zero]
  rw [mul_sum, ← hs j₂]; refine sum_congr rfl fun r₂ _ ↦ ?_
  by_cases hr₂ : j₂ ≤ r₂.1 <;> simp only [hr₂, ↓reduceIte, mul_zero, zero_mul]
  rw [show ((r₁.1 + 1 : ℕ) : ℝ) - ((r₂.1 + 1 : ℕ) : ℝ) = (r₁.1 : ℝ) - (r₂.1 : ℝ) by push_cast; ring]
  linear_combination (K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * f₁ (r₁.1 + 1) * f₂ (r₂.1 + 1)) * hsc

private lemma kolmogorov_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : ℝ → α → ℝ)
    (g : ℝ → β → ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ |μ.real {a | f x a ≤ x} - ν.real {b | g x b ≤ x}|) :=
  ⟨1, Set.forall_mem_range.mpr fun x ↦ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_nonneg (μ := ν) (s := {b | g x b ≤ x}),
        (measureReal_mono (μ := μ) (Set.subset_univ {a | f x a ≤ x})).trans_eq probReal_univ],
     by linarith [measureReal_nonneg (μ := μ) (s := {a | f x a ≤ x}),
        (measureReal_mono (μ := ν) (Set.subset_univ {b | g x b ≤ x})).trans_eq probReal_univ]⟩⟩

lemma kolmogorov_sSup_sub_le_three_pieces {Ω' Θ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Θ] (Q : Measure Ω') [IsProbabilityMeasure Q] (H : Measure Θ)
    [IsProbabilityMeasure H] {η : ℝ} (A B : Ω' → ℝ) (Y : Θ → ℝ) :
    sSup (Set.range fun x : ℝ ↦ |Q.real {ε | A ε ≤ x} - H.real {y | Y y ≤ x}|) ≤
      sSup (Set.range fun x : ℝ ↦ |Q.real {ε | B ε ≤ x} - H.real {y | Y y ≤ x}|) +
        Q.real {ε | η < |A ε - B ε|} +
        sSup (Set.range fun x : ℝ ↦ |H.real {y | Y y ≤ x + η} - H.real {y | Y y ≤ x}|) := by
  set P1 := sSup (Set.range fun x : ℝ ↦ |Q.real {ε | B ε ≤ x} - H.real {y | Y y ≤ x}|)
  set P2 := Q.real {ε | η < |A ε - B ε|}
  set P3 := sSup (Set.range fun x : ℝ ↦ |H.real {y | Y y ≤ x + η} - H.real {y | Y y ≤ x}|)
  have hB1 := kolmogorov_bdd Q H (fun _ ↦ B) (fun _ ↦ Y)
  have hB3 := kolmogorov_bdd H H (fun _ y ↦ Y y - η) (fun _ ↦ Y)
  have hP3 : P3 = sSup (Set.range fun x ↦ |H.real {y | Y y - η ≤ x} - H.real {y | Y y ≤ x}|) := by
    simp only [P3, sub_le_iff_le_add]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨x, rfl⟩
  have h1 (z : ℝ) : |Q.real {ε | B ε ≤ z} - H.real {y | Y y ≤ z}| ≤ P1 := le_csSup hB1 ⟨z, rfl⟩
  have h3 (z : ℝ) : |H.real {y | Y y ≤ z + η} - H.real {y | Y y ≤ z}| ≤ P3 := by
    rw [hP3]; exact le_csSup hB3 ⟨z, by simp only [sub_le_iff_le_add]⟩
  have hsh (F G : Ω' → ℝ) (a b : ℝ) (hFG : ∀ ε, |A ε - B ε| ≤ η → F ε ≤ a → G ε ≤ b) :
      Q.real {ε | F ε ≤ a} ≤ Q.real {ε | G ε ≤ b} + P2 :=
    (measureReal_mono fun ε hε ↦ (le_or_gt |A ε - B ε| η).elim
      (fun h ↦ Or.inl (hFG ε h hε)) Or.inr).trans (measureReal_union_le _ _)
  have hu := hsh A B x (x + η) fun ε h hε ↦ by linarith [(abs_le.mp h).1]
  have hl := hsh B A (x - η) x fun ε h hε ↦ by linarith [(abs_le.mp h).2]
  have h3l := h3 (x - η); rw [sub_add_cancel] at h3l
  exact abs_sub_le_iff.mpr ⟨by linarith [(abs_sub_le_iff.mp (h1 (x + η))).1,
    (abs_sub_le_iff.mp (h3 x)).1], by linarith [(abs_sub_le_iff.mp (h1 (x - η))).2,
    (abs_sub_le_iff.mp h3l).1]⟩

lemma eventually_L_le_mul_rpow {CL γ : ℝ} (hCL : 0 ≤ CL) (hγ : 0 ≤ γ) :
    ∀ᶠ T : ℕ in atTop, max 2 ((CL + 1) * (T : ℝ) ^ γ) ≤ (CL + 3) * (T : ℝ) ^ γ :=
  (eventually_ge_atTop 1).mono fun T hT1 ↦ by
    have : (1 : ℝ) ≤ (T : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hT1) hγ
    exact max_le (by nlinarith) (by nlinarith)

/-- Reusable normalized-sum diagonal variance upper bound for $(m / 2, \alpha_0, \beta_0)$-MRD
arrays (`m ≥ 8`). -/
theorem sqrt_normalizedSumCovMatrix_diag_le_of_mrd {E : Type*} [MeasurableSpace E]
    {ι ιZ : ℕ → Type*} {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {gZ : ∀ T, ℤ → ιZ T → (ℕ → E) → ℝ} {m α₀ β₀ : ℝ} (hm : 8 ≤ m)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) α₀ β₀) (idx : ∀ T, ι T → ιZ T)
    (Z : ∀ T, ℤ → ι T → (ℤ → E) → ℝ)
    (hZ_eq : ∀ T i k ω, Z T i k ω = causalProcess (gZ T i (idx T k)) i ω) :
    ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T,
      Real.sqrt (normalizedSumCovMatrix (Measure.infinitePi (μ T)) (Z T) T k k) ≤
        CL * (T : ℝ) ^ β₀ := by
  obtain ⟨Clin, hClin, hlin_ev⟩ := mediumRangeDependent_linearComb_bound hZ
  obtain ⟨_, _, _, _, hZ_mem, _⟩ := isMediumRangeDependent_iff.mp hZ
  have hm2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ m / 2)
  refine ⟨Clin, hClin, ?_⟩; filter_upwards [eventually_ge_atTop 1, hlin_ev] with T hT1 hlinT k
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hmem2 : ∀ i ∈ Icc (1 : ℤ) (T : ℤ), MemLp (Z T i k) 2 (Measure.infinitePi (μ T)) :=
    fun i _ ↦ (show Z T i k = causalProcess (gZ T i (idx T k)) i from funext (hZ_eq T i k)) ▸
      (hZ_mem T i (idx T k)).mono_exponent hm2
  rw [sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm _ hT1 k hmem2]
  have hS_eq : (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (1 : ℤ) (T : ℤ), Z T i k ω) =
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        causalProcess (gZ T i (idx T k)) i ω := by
    ext ω; rw [Finset.sum_apply, mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hZ_eq]
  have hbd := hlinT (idx T k) (fun _ ↦ (Real.sqrt (T : ℝ))⁻¹)
  rw [sum_const, Int.card_Icc, show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast,
    nsmul_eq_mul, inv_pow, Real.sq_sqrt hTp.le, mul_inv_cancel₀ hTp.ne', Real.sqrt_one,
    mul_one] at hbd
  rw [hS_eq]; exact (ENNReal.toReal_mono (memLp_finsetSum' _ fun i _ ↦
    (hZ_mem T i (idx T k)).const_mul _).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hm2)).trans hbd

lemma normalizedSumCovMatrix_mrd_props {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {d : ℕ → ℕ}
    {gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ} {m α₀ β₀ βX c : ℝ} (hm : 8 ≤ m) (hβX : 0 ≤ βX)
    (hZ : IsMediumRangeDependent μ gZ (m / 2) α₀ β₀) (s : ℕ → Finset ℕ)
    (hs_ne : ∀ T, (s T).Nonempty) (hs_le : ∀ T, ∀ j ∈ s T, j ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX) (Z : ℕ → ℤ → ℕ → (ℤ → E) → ℝ)
    (hZ_eq : ∀ T i (j : ↥(s T)) ω, Z T i j.1 ω =
      causalProcess (gZ T i ⟨j.1, Nat.lt_succ_of_le (hs_le T j.1 j.2)⟩) i ω)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ s T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), Z T i j ω) 2 (Measure.infinitePi (μ T))).toReal) :
    let _ : ∀ T, Nonempty ↥(s T) := fun T ↦ ⟨⟨(hs_ne T).choose, (hs_ne T).choose_spec⟩⟩
    let S₁ : ∀ T, Matrix ↥(s T) ↥(s T) ℝ := fun T ↦
      normalizedSumCovMatrix (Measure.infinitePi (μ T)) (fun i (j : ↥(s T)) ↦ Z T i j.1) T
    (∀ᶠ T in atTop, (S₁ T).PosSemidef) ∧ (∀ᶠ T in atTop, ∀ j : ↥(s T), c ≤ Real.sqrt (S₁ T j j)) ∧
    (∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ j : ↥(s T), Real.sqrt (S₁ T j j) ≤ CL * (T : ℝ) ^ β₀) ∧
    (∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card ↥(s T) : ℝ) ≤ Cp * (T : ℝ) ^ βX) := by
  let _ (T : ℕ) : Nonempty ↥(s T) := ⟨⟨(hs_ne T).choose, (hs_ne T).choose_spec⟩⟩
  obtain ⟨_, _, _, _, hZ_mem, _⟩ := isMediumRangeDependent_iff.mp hZ
  have hm2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ m / 2)
  have hmem (T : ℕ) (i : ℤ) (j : ↥(s T)) : MemLp (Z T i j.1) 2 (Measure.infinitePi (μ T)) :=
    (show Z T i j.1 = causalProcess (gZ T i ⟨j.1, Nat.lt_succ_of_le (hs_le T j.1 j.2)⟩) i from
      funext (hZ_eq T i j)) ▸ (hZ_mem T i _).mono_exponent hm2
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  refine ⟨Eventually.of_forall fun T ↦ posSemidef_normalizedSumCovMatrix _ T fun i _ j ↦ hmem T i j,
    (eventually_ge_atTop 1).and hvar |>.mono fun T ⟨hT1, hvarT⟩ j ↦ by
      rw [sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm _ hT1 j fun i _ ↦ hmem T i j]
      exact hvarT j.1 j.2,
    sqrt_normalizedSumCovMatrix_diag_le_of_mrd hm hZ
      (fun T (j : ↥(s T)) ↦ ⟨j.1, Nat.lt_succ_of_le (hs_le T j.1 j.2)⟩)
      (fun T i (j : ↥(s T)) ↦ Z T i j.1) hZ_eq,
    ⟨Cd + 1, by linarith, ((eventually_ge_atTop 1).and hd_ev).mono fun T ⟨hT1, hdT⟩ ↦ by
      have hcle : (Fintype.card ↥(s T) : ℝ) ≤ (d T : ℝ) + 1 := by
        rw [Fintype.card_coe]; exact_mod_cast (card_le_card (show s T ⊆ range (d T + 1) from
          fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (hs_le T j hj)))).trans_eq (card_range _)
      have : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX; nlinarith⟩⟩

/-- Reusable Gaussian-comparison Kolmogorov rate from uniform matrix-entry convergence `O_p(r_Δ)`
whenever `R_T = T^(6 γ) r_Δ T → 0` (`\label{thm.bootstrap}`). -/
theorem isBigOProb_bootMaxComp_of_covDiff
    {Ω Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] [∀ T, MeasurableSpace (Ω' T)]
    {P : ∀ T, Measure (Ω T)} {P' : ∀ T, Measure (Ω' T)}
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {S₁ : ∀ T, Matrix (ι T) (ι T) ℝ} {S₂ : ∀ T, Ω T → Matrix (ι T) (ι T) ℝ}
    {ξ : ∀ T, Ω T → Ω' T → EuclideanSpace ℝ (ι T)}
    {c γ αp : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hαp : 0 ≤ αp) (hαp_zero : 0 < αp → 0 < γ)
    (hS₁ : ∀ᶠ T in atTop, (S₁ T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S₁ T k k))
    (hdiag_hi : ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, Real.sqrt (S₁ T k k) ≤ CL * (T : ℝ) ^ γ)
    (hcard : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hS₂ : ∀ᶠ T in atTop, ∀ ω, (S₂ T ω).PosSemidef)
    (hξ : ∀ᶠ T in atTop, ∀ ω, HasLaw (ξ T ω) (multivariateGaussian 0 (S₂ T ω)) (P' T))
    {r_Δ : ℕ → ℝ} (hr_nn : ∀ᶠ T in atTop, 0 ≤ r_Δ T)
    (hΔ : IsBigOProb P (fun T ω ↦ univ.sup' univ_nonempty fun q : ι T × ι T ↦
      |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|) r_Δ)
    (hR_lim : Tendsto (fun (T : ℕ) ↦ (T : ℝ) ^ (6 * γ) * r_Δ T) atTop (𝓝 0)) :
    IsBigOProb P (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(P' T).real {ε | univ.sup' univ_nonempty (fun k ↦ |ξ T ω ε k|) ≤ x} -
        (multivariateGaussian 0 (S₁ T)).real {y | univ.sup' univ_nonempty
          (fun k ↦ |y k|) ≤ x}|))
      (fun (T : ℕ) ↦ ((T : ℝ) ^ (6 * γ) * r_Δ T) ^ ((1 : ℝ) / 6)) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_hasLaw_sSup_gaussian_max_abs_comparison hc
  obtain ⟨CL, hCL, hhi_ev⟩ := hdiag_hi; obtain ⟨Cp, _, hcard_ev⟩ := hcard
  let Cp' : ℝ := max Cp 1; have hCp' : 1 ≤ Cp' := le_max_right Cp 1
  let L : ℕ → ℝ := fun T ↦ max 2 ((CL + 1) * (T : ℝ) ^ γ)
  have hL_le := eventually_L_le_mul_rpow hCL hγ
  let K_c : ℝ := max 1 (4 * (Real.log Cp') ^ 3 + 4 * αp ^ 3)
  have hlog_card_ev : ∀ᶠ T : ℕ in atTop,
      (Real.log (Fintype.card (ι T) : ℝ)) ^ 3 ≤ K_c * (T : ℝ) ^ γ := by
    have hpow3 : ∀ᶠ T : ℕ in atTop,
        4 * αp ^ 3 * (Real.log (T : ℝ)) ^ 3 ≤ 4 * αp ^ 3 * (T : ℝ) ^ γ := by
      by_cases hα0 : αp = 0
      · exact Eventually.of_forall fun T ↦ by simp [hα0]
      · filter_upwards [eventually_ge_atTop 1, (tendsto_log_pow_rpow_neg_zero (r := 3)
          (hαp_zero (lt_of_le_of_ne hαp (Ne.symm hα0)))).eventually
          (gt_mem_nhds one_pos)] with T hT1 hT
        have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hT1)),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg hTp.le,
          ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hTp _)] at hT
        exact mul_le_mul_of_nonneg_left hT.le (by positivity)
    filter_upwards [eventually_ge_atTop 1, hcard_ev, hpow3] with T hT1 hcT hpT
    have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have hl := (Real.log_le_log (by positivity) (hcT.trans (mul_le_mul_of_nonneg_right
      (le_max_left Cp 1) (by positivity)))).trans_eq (by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hTp _).ne', Real.log_rpow hTp])
    have h1 := Real.log_nonneg hCp'
    have h2 := mul_nonneg hαp (Real.log_nonneg (by exact_mod_cast hT1 : (1 : ℝ) ≤ (T : ℝ)))
    have hp3 : (Real.log Cp' + αp * Real.log (T : ℝ)) ^ 3 ≤
        4 * (Real.log Cp') ^ 3 + 4 * αp ^ 3 * (Real.log (T : ℝ)) ^ 3 := by
      nlinarith [sq_nonneg (Real.log Cp' - αp * Real.log (T : ℝ)),
        mul_nonneg (add_nonneg h1 h2) (sq_nonneg (Real.log Cp' - αp * Real.log (T : ℝ)))]
    have h1T : (1 : ℝ) ≤ (T : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hT1) hγ
    exact (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι T)))
      hl 3).trans (hp3.trans (by
      nlinarith [pow_nonneg h1 3, le_max_right (1 : ℝ) (4 * (Real.log Cp') ^ 3 + 4 * αp ^ 3)]))
  rw [isBigOProb_iff]; intro ε hε; obtain ⟨C₁, hC₁, hΔ_ev⟩ := (isBigOProb_iff.mp hΔ) ε hε
  have hR6 : Tendsto (fun T : ℕ ↦ (C₁ * ((T : ℝ) ^ (6 * γ) * r_Δ T)) ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) := by
    simpa [mul_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 6 ≠ 0)] using
      (hR_lim.const_mul C₁).rpow_const (p := (1 : ℝ) / 6) (by norm_num)
  have hlogL_bound : ∀ᶠ T in atTop,
      Real.sqrt (Real.log (L T)) * (C₁ * r_Δ T) ^ ((1 : ℝ) / 6) ≤ 1 := by
    have hlim : Tendsto (fun T : ℕ ↦
        Real.sqrt (Real.log (L T)) * (C₁ * r_Δ T) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := by
      by_cases hγ0 : γ = 0
      · simpa [L, hγ0] using hR6.const_mul (Real.sqrt (Real.log (max 2 (CL + 1))))
      · have hγp : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        have hT_log : Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log (L T)) * (T : ℝ) ^ (-γ))
            atTop (𝓝 0) := by
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (by
            simpa [mul_add, mul_assoc] using (((tendsto_rpow_neg_atTop hγp).comp
              tendsto_natCast_atTop_atTop).const_mul (Real.sqrt (Real.log (CL + 3)))).add
              ((tendsto_log_pow_rpow_neg_zero (r := 1 / 2) hγp).const_mul (Real.sqrt γ)))
          filter_upwards [eventually_ge_atTop 1, hL_le] with T hT1 hLT
          refine (mul_le_mul_of_nonneg_right (sqrt_log_mul_rpow_le (le_trans one_le_two
            (le_max_left _ _)) (by linarith : 1 ≤ CL + 3) hγ hT1 hLT) (by positivity)).trans_eq
            ?_
          simp_rw [Real.sqrt_eq_rpow]; ring
        have hmul : Tendsto (fun T : ℕ ↦ (Real.sqrt (Real.log (L T)) * (T : ℝ) ^ (-γ)) *
            (C₁ * ((T : ℝ) ^ (6 * γ) * r_Δ T)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := by
          simpa only [mul_zero] using hT_log.mul hR6
        refine hmul.congr' ((eventually_ge_atTop 1).and hr_nn |>.mono fun T ⟨hT1, hrT⟩ ↦ ?_)
        have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
        rw [mul_assoc (Real.sqrt _), show (T : ℝ) ^ (-γ) * (C₁ * ((T : ℝ) ^ (6 * γ) * r_Δ T)) ^
            ((1 : ℝ) / 6) = (C₁ * r_Δ T) ^ ((1 : ℝ) / 6) by
          rw [show (T : ℝ) ^ (-γ) = ((T : ℝ) ^ (-(6 * γ))) ^ ((1 : ℝ) / 6) by
              rw [← Real.rpow_mul hTp.le]; congr 1; ring,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; calc (T : ℝ) ^ (-(6 * γ)) * (C₁ * ((T : ℝ) ^ (6 * γ) * r_Δ T))
              = C₁ * ((T : ℝ) ^ (-(6 * γ)) * (T : ℝ) ^ (6 * γ) * r_Δ T) := by ring
            _ = C₁ * r_Δ T := by rw [← Real.rpow_add hTp]; simp]
    exact (hlim.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  let C_tot : ℝ := C₀ * (3 * (CL + 3) + K_c) * C₁ ^ ((1 : ℝ) / 6) + 1
  have hr_small : ∀ᶠ T in atTop, C₁ * r_Δ T < 1 := by
    filter_upwards [eventually_ge_atTop 1, hr_nn,
      (hR_lim.const_mul C₁).eventually (gt_mem_nhds (by simp : C₁ * 0 < 1))] with T hT1 hrT hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hrT
      (Real.one_le_rpow (by exact_mod_cast hT1) (by positivity))) hC₁.le) hlt
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hS₁, hdiag_lo, hhi_ev, hS₂, hξ, hr_nn, hr_small,
    hL_le, hlog_card_ev, hlogL_bound, hΔ_ev] with
    T hT1 hS₁T hloT hhiT hS₂T hξT hrT hC1r hLT hlogT hlogL hEvΔ
  refine (measure_mono fun ω hω ↦ ?_).trans hEvΔ
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set Δ : ℝ := univ.sup' univ_nonempty fun q : ι T × ι T ↦ |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|
  have hΔ_nn : 0 ≤ Δ :=
    let ⟨q, hq⟩ := univ_nonempty (α := ι T × ι T)
    (abs_nonneg _).trans (le_sup' (fun q : ι T × ι T ↦ |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|) hq)
  rw [abs_of_nonneg hΔ_nn, abs_of_nonneg hrT]
  by_contra hnot
  have hΔ_le : Δ ≤ C₁ * r_Δ T := not_lt.mp hnot
  have hΔ_lt1 : Δ < 1 := lt_of_le_of_lt hΔ_le hC1r
  have hS_bound := hcomp hS₁T (hS₂T ω) ⟨aemeasurable_id, Measure.map_id⟩ (hξT ω)
    (lt_of_lt_of_le one_lt_two (le_max_left _ _))
    (fun k ↦ ⟨hloT k, (hhiT k).trans ((mul_le_mul_of_nonneg_right (by linarith : CL ≤ CL + 1)
      (by positivity)).trans (le_max_right 2 ((CL + 1) * (T : ℝ) ^ γ)))⟩)
    hΔ_nn hΔ_lt1 (fun i j ↦ by
      rw [abs_sub_comm]; exact le_sup' (f := fun q : ι T × ι T ↦ |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|)
        (mem_univ (i, j)))
  have h_sSup_eq : (sSup (Set.range fun x : ℝ ↦
      |(P' T).real {ε | univ.sup' univ_nonempty (fun k ↦ |ξ T ω ε k|) ≤ x} -
        (multivariateGaussian 0 (S₁ T)).real {y | univ.sup' univ_nonempty (fun k ↦ |y k|) ≤ x}|)) =
      sSup (Set.range fun x : ℝ ↦
        |(multivariateGaussian 0 (S₁ T)).real {y : EuclideanSpace ℝ (ι T) |
            univ.sup' univ_nonempty (fun k ↦ |y k|) ≤ x} -
          (P' T).real {ε | univ.sup' univ_nonempty (fun k ↦ |ξ T ω ε k|) ≤ x}|) :=
    congrArg (fun f : ℝ → ℝ ↦ sSup (Set.range f)) (funext fun _ ↦ abs_sub_comm _ _)
  rw [h_sSup_eq, abs_of_nonneg (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hω
  have hΔ6 : Δ ^ ((1 : ℝ) / 6) ≤ C₁ ^ ((1 : ℝ) / 6) * r_Δ T ^ ((1 : ℝ) / 6) := by
    rw [← Real.mul_rpow hC₁.le hrT]; exact Real.rpow_le_rpow hΔ_nn hΔ_le (by norm_num)
  have hΔ3_le : Δ ^ ((1 : ℝ) / 3) ≤ Δ ^ ((1 : ℝ) / 6) := by
    by_cases h0 : Δ = 0 <;> [simp [h0]; exact Real.rpow_le_rpow_of_exponent_ge
      (lt_of_le_of_ne hΔ_nn (Ne.symm h0)) hΔ_lt1.le (by norm_num)]
  have hlog_den : (1 : ℝ) ≤ 1 + Real.log (Fintype.card (ι T) : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι T) :
      (1 : ℝ) ≤ Fintype.card (ι T))]
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  set R6 : ℝ := ((T : ℝ) ^ (6 * γ) * r_Δ T) ^ ((1 : ℝ) / 6)
  have hR_rew : (T : ℝ) ^ γ * r_Δ T ^ ((1 : ℝ) / 6) = R6 := by
    dsimp only [R6]; rw [Real.mul_rpow (by positivity) hrT, ← Real.rpow_mul hTp.le]; congr 2; ring
  have ht1 : C₀ * L T * Δ ^ ((1 : ℝ) / 6) /
      (1 + Real.log (Fintype.card (ι T) : ℝ)) ^ ((1 : ℝ) / 4) ≤
      C₀ * (CL + 3) * C₁ ^ ((1 : ℝ) / 6) * R6 :=
    (div_le_self (by positivity) (Real.one_le_rpow hlog_den (by norm_num))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hLT hC₀.le) hΔ6 (by positivity)
        (by positivity)).trans_eq (by rw [← hR_rew]; ring))
  have ht2 : C₀ * Δ ^ ((1 : ℝ) / 3) * (L T + Real.log (Fintype.card (ι T) : ℝ) ^ 3) ≤
      C₀ * (CL + 3 + K_c) * C₁ ^ ((1 : ℝ) / 6) * R6 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (hΔ3_le.trans hΔ6) hC₀.le) (add_le_add hLT hlogT)
      (by positivity) (by positivity)).trans_eq (by rw [← hR_rew]; ring)
  have ht3 : C₀ * L T * Real.sqrt (Real.log (L T)) * Δ ^ ((1 : ℝ) / 3) /
      (1 + Real.log (Fintype.card (ι T) : ℝ)) ^ ((1 : ℝ) / 2) ≤
      C₀ * (CL + 3) * C₁ ^ ((1 : ℝ) / 6) * R6 := by
    refine (div_le_self (by positivity) (Real.one_le_rpow hlog_den (by norm_num))).trans ?_
    rw [show Δ ^ ((1 : ℝ) / 3) = Δ ^ ((1 : ℝ) / 6) * Δ ^ ((1 : ℝ) / 6) by
      rw [← Real.rpow_add' hΔ_nn (by norm_num)]; congr 1; norm_num]
    calc C₀ * L T * Real.sqrt (Real.log (L T)) * (Δ ^ ((1 : ℝ) / 6) * Δ ^ ((1 : ℝ) / 6))
        = (C₀ * L T * Δ ^ ((1 : ℝ) / 6)) * (Real.sqrt (Real.log (L T)) * Δ ^ ((1 : ℝ) / 6)) := by
            ring
      _ ≤ (C₀ * ((CL + 3) * (T : ℝ) ^ γ) * (C₁ ^ ((1 : ℝ) / 6) * r_Δ T ^ ((1 : ℝ) / 6))) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hLT hC₀.le) hΔ6 (by positivity)
            (by positivity)) ((mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hΔ_nn hΔ_le (by norm_num))
              (Real.sqrt_nonneg _)).trans hlogL) (by positivity) (by positivity)
      _ = _ := by rw [← hR_rew]; ring
  exact not_lt_of_ge ((hS_bound.trans (add_le_add (add_le_add ht1 ht2) ht3)).trans
    ((by ring : C₀ * (CL + 3) * C₁ ^ ((1 : ℝ) / 6) * R6 + C₀ * (CL + 3 + K_c) * C₁ ^ ((1 : ℝ) / 6) *
      R6 + C₀ * (CL + 3) * C₁ ^ ((1 : ℝ) / 6) * R6 = (C₀ * (3 * (CL + 3) + K_c) *
      C₁ ^ ((1 : ℝ) / 6)) * R6) ▸ mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith)
      (by positivity))) hω

/-- Specialization of `isBigOProb_bootMaxComp_of_covDiff` to covariance-estimation rate
`v T * T^(αX * βX) + k T * T^(8 βX / m + αX * βX - 1 / 2)` (`\label{thm.bootstrap}`). -/
theorem isBigOProb_bootMaxComp_covRate
    {Ω Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] [∀ T, MeasurableSpace (Ω' T)]
    {P : ∀ T, Measure (Ω T)} {P' : ∀ T, Measure (Ω' T)}
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {S₁ : ∀ T, Matrix (ι T) (ι T) ℝ} {S₂ : ∀ T, Ω T → Matrix (ι T) (ι T) ℝ}
    {ξ : ∀ T, Ω T → Ω' T → EuclideanSpace ℝ (ι T)}
    {c m αX βX αp : ℝ} (hc : 0 < c) (hαX : 0 ≤ αX) (hβX : 0 ≤ βX) (hαp : 0 ≤ αp)
    (hαp_zero : 0 < αp → 0 < αX * βX)
    (hS₁ : ∀ᶠ T in atTop, (S₁ T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S₁ T k k))
    (hdiag_hi : ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T,
      Real.sqrt (S₁ T k k) ≤ CL * (T : ℝ) ^ (αX * βX))
    (hcard : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hS₂ : ∀ᶠ T in atTop, ∀ ω, (S₂ T ω).PosSemidef)
    (hξ : ∀ᶠ T in atTop, ∀ ω, HasLaw (ξ T ω) (multivariateGaussian 0 (S₂ T ω)) (P' T))
    {v k : ℕ → ℝ} (hv_nn : ∀ᶠ T in atTop, 0 ≤ v T) (hk_nn : ∀ᶠ T in atTop, 0 ≤ k T)
    (hΔ : IsBigOProb P (fun T ω ↦ univ.sup' univ_nonempty fun q : ι T × ι T ↦
      |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|)
      (fun (T : ℕ) ↦ v T * (T : ℝ) ^ (αX * βX) + k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)))
    (hv_lim : Tendsto (fun (T : ℕ) ↦ v T * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun (T : ℕ) ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    IsBigOProb P (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(P' T).real {ε | univ.sup' univ_nonempty (fun k ↦ |ξ T ω ε k|) ≤ x} -
        (multivariateGaussian 0 (S₁ T)).real {y | univ.sup' univ_nonempty
          (fun k ↦ |y k|) ≤ x}|))
      (fun (T : ℕ) ↦ (v T * (T : ℝ) ^ (7 * αX * βX)) ^ ((1 : ℝ) / 6) +
        (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)) ^ ((1 : ℝ) / 6)) := by
  let r_Δ : ℕ → ℝ := fun T ↦
    v T * (T : ℝ) ^ (αX * βX) + k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)
  have hR_eq : ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ (6 * (αX * βX)) * r_Δ T =
      v T * (T : ℝ) ^ (7 * αX * βX) + k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2) :=
    (eventually_ge_atTop 1).mono fun T hT1 ↦ by
      have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      dsimp only [r_Δ]; rw [mul_add, ← mul_assoc, mul_comm _ (v T), mul_assoc, ← Real.rpow_add hTp,
        ← mul_assoc _ (k T), mul_comm _ (k T), mul_assoc, ← Real.rpow_add hTp]
      congr 2 <;> [congr 1; congr 1] <;> ring
  have hR_lim : Tendsto (fun (T : ℕ) ↦ (T : ℝ) ^ (6 * (αX * βX)) * r_Δ T) atTop (𝓝 0) := by
    simpa only [add_zero] using (hv_lim.add hk_lim).congr' (hR_eq.mono fun _ h ↦ h.symm)
  have hmain := isBigOProb_bootMaxComp_of_covDiff hc (mul_nonneg hαX hβX) hαp hαp_zero
    hS₁ hdiag_lo hdiag_hi hcard hS₂ hξ (hv_nn.and hk_nn |>.mono fun T ⟨_, _⟩ ↦ by positivity)
    hΔ hR_lim
  refine isBigOProb_mono hmain (hR_eq.and (hv_nn.and hk_nn) |>.mono fun T ⟨hEq, _, _⟩ ↦ ?_)
  rw [hEq, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (add_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))]
  exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)


end Papers.arxiv_2110_14067
