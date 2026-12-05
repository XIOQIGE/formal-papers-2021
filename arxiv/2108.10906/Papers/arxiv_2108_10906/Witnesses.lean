module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10906.Defs
public import Papers.arxiv_2108_10906.IndependentCLT
public import TauCeti.Probability.Independence.InfinitePi

import Papers.arxiv_2108_10906.AssociatedCLT
import Papers.arxiv_2108_10906.AssociatedUnregroupedCLT
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Concrete Non-Degenerate Dependent Non-Stationary Positively Associated Witness

Construction and verification under standard Lean axioms of a 1-dependent, genuinely
non-stationary, positively associated sequence `dependentNonStatSeq` on the countable Rademacher
product space `(ℕ → ℝ, dependentWitnessMeasure)` simultaneously satisfying all standing,
block-regrouping, unregrouped full-data, and two-interval variance-profile hypotheses of
`arXiv:2108.10906v1` (`octicBlockLen`, `IsCenteredSeq`, `IsL2Seq`, `MemLp`, `IsAssociatedSeq`,
`cov[X_1, X_2] = 2`, `¬ IsIndepSeq`, exact `shiftedVar` formula, `(m : ℝ)^3 ≤ shiftedVar`,
`HasTwoIntervalVarProfile` with `a(t) = t ^ 3`, moving shift `p(n) = n` regrouped/unregrouped CLTs,
and interval-window conditions on all `0 ≤ s < t ≤ 1`).

## Main declarations

* `Papers.arxiv_2108_10906.octicBlockLen`, `Papers.arxiv_2108_10906.dependentWitnessMeasure`,
  `Papers.arxiv_2108_10906.dependentNonStatSeq`,
  `Papers.arxiv_2108_10906.isAssociatedSeq_dependentNonStatSeq`,
  `Papers.arxiv_2108_10906.covariance_dependentNonStatSeq_one_two`,
  `Papers.arxiv_2108_10906.not_isIndepSeq_dependentNonStatSeq`,
  `Papers.arxiv_2108_10906.shiftedVar_dependentNonStatSeq`,
  `Papers.arxiv_2108_10906.hasTwoIntervalVarProfile_dependentNonStatSeq`,
  `Papers.arxiv_2108_10906.window_conditions_dependentNonStatSeq_of_Icc`,
  `Papers.arxiv_2108_10906.dependent_nonstationary_associated_joint_witness`,
  `Papers.arxiv_2108_10906.indep_and_dependent_cubic_profile_witnesses`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  ``, ``, ``,
  ``, ``.

## Formalization Notes

None in this module; see `Papers/arxiv_2108_10906/Counterexamples.lean` and
`README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. Octic integer block schedule (`octicBlockLen`) -/

/-- Integer octic-root block length `max 1 ⌊√⌊√⌊√d⌋⌋⌋` associated with a window size `d : ℕ`. -/
def octicBlockLen (d : ℕ) : ℕ := max 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt d)))
/-- Definitional expansion of `octicBlockLen`. -/
theorem octicBlockLen_def (d : ℕ) :
    octicBlockLen d = max 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt d))) := by rfl
/-- At window size `0`, `octicBlockLen 0 = 1`. -/
@[simp, grind =] theorem octicBlockLen_zero : octicBlockLen 0 = 1 := by simp [octicBlockLen]
/-- `octicBlockLen d` is strictly positive for every `d : ℕ`. -/
theorem octicBlockLen_pos (d : ℕ) : 0 < octicBlockLen d := by rw [octicBlockLen_def]; omega
/-- `octicBlockLen d` is at least `1` for every `d : ℕ`. -/
theorem one_le_octicBlockLen (d : ℕ) : 1 ≤ octicBlockLen d := octicBlockLen_pos d

private lemma mul_div_octicBlockLen_le (d : ℕ) :
    (d / octicBlockLen d) * octicBlockLen d ≤ d := by
  rw [mul_comm]; exact Nat.mul_div_le d (octicBlockLen d)
private lemma sub_mul_div_octicBlockLen_eq_mod (d : ℕ) :
    d - (d / octicBlockLen d) * octicBlockLen d = d % octicBlockLen d := by
  have hdiv : d = (d / octicBlockLen d) * octicBlockLen d + d % octicBlockLen d := by
    rw [mul_comm]; exact (Nat.div_add_mod d (octicBlockLen d)).symm
  calc d - (d / octicBlockLen d) * octicBlockLen d
      = ((d / octicBlockLen d) * octicBlockLen d + d % octicBlockLen d) -
          (d / octicBlockLen d) * octicBlockLen d := by rw [← hdiv]
    _ = d % octicBlockLen d := Nat.add_sub_cancel_left _ _
private lemma octicBlockLen_eq_sqrt3 {d : ℕ} (hd : 1 ≤ d) :
    octicBlockLen d = Nat.sqrt (Nat.sqrt (Nat.sqrt d)) := by
  have h1 : 1 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by simpa using hd)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt d) := Nat.le_sqrt.mpr (by simpa using h1)
  rw [octicBlockLen_def, max_eq_right (Nat.le_sqrt.mpr (by simpa using h2))]
private lemma pow_four_octicBlockLen_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    octicBlockLen d ^ 4 ≤ Nat.sqrt d := by
  rw [octicBlockLen_eq_sqrt3 hd]
  have h1 : Nat.sqrt (Nat.sqrt (Nat.sqrt d)) ^ 2 ≤ Nat.sqrt (Nat.sqrt d) := by
    rw [sq]; exact Nat.sqrt_le _
  exact ((by ring : Nat.sqrt (Nat.sqrt (Nat.sqrt d)) ^ 4 =
    Nat.sqrt (Nat.sqrt (Nat.sqrt d)) ^ 2 * Nat.sqrt (Nat.sqrt (Nat.sqrt d)) ^ 2).trans_le
    (Nat.mul_le_mul h1 h1)).trans (Nat.sqrt_le _)
private lemma octicBlockLen_le_sqrt {d : ℕ} (hd : 1 ≤ d) : octicBlockLen d ≤ Nat.sqrt d :=
  (Nat.le_self_pow (by omega : 4 ≠ 0) (octicBlockLen d)).trans (pow_four_octicBlockLen_le_sqrt hd)
private lemma pow_four_octicBlockLen_le_real_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (octicBlockLen d : ℝ) ^ 4 ≤ √(d : ℝ) := by
  have hnat : ((octicBlockLen d ^ 4 : ℕ) : ℝ) ≤ (Nat.sqrt d : ℝ) :=
    Nat.cast_le.mpr (pow_four_octicBlockLen_le_sqrt hd)
  push_cast at hnat; refine hnat.trans (Real.le_sqrt_of_sq_le ?_)
  have hle : ((Nat.sqrt d * Nat.sqrt d : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sqrt_le d)
  push_cast at hle; linarith
private lemma cube_octicBlockLen_le_real_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (octicBlockLen d : ℝ) ^ 3 ≤ √(d : ℝ) :=
  (pow_le_pow_right₀ (Nat.one_le_cast.mpr (one_le_octicBlockLen d)) (by omega : 3 ≤ 4)).trans
    (pow_four_octicBlockLen_le_real_sqrt hd)
private lemma sq_octicBlockLen_le_real_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (octicBlockLen d : ℝ) ^ 2 ≤ √(d : ℝ) :=
  (pow_le_pow_right₀ (Nat.one_le_cast.mpr (one_le_octicBlockLen d)) (by omega : 2 ≤ 3)).trans
    (cube_octicBlockLen_le_real_sqrt hd)
private lemma tendsto_octicBlockLen_atTop {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ octicBlockLen (Δ n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hΔ (K ^ 8); refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := Nat.le_sqrt.mpr ((by ring : K ^ 4 * K ^ 4 = K ^ 8).trans_le (hN n hn))
  have h2 := Nat.le_sqrt.mpr ((by ring : K ^ 2 * K ^ 2 = K ^ 4).trans_le h1)
  have h3 := Nat.le_sqrt.mpr ((by ring : K * K = K ^ 2).trans_le h2)
  rw [octicBlockLen_def]; exact h3.trans (le_max_right 1 _)
private lemma tendsto_div_octicBlockLen_atTop {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ Δ n / octicBlockLen (Δ n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hΔ ((K + 1) ^ 2); refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : (K + 1) ^ 2 ≤ Δ n := hN n hn
  have hd1 : 1 ≤ Δ n := (Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)).trans hbound
  have hKs : K + 1 ≤ Nat.sqrt (Δ n) := Nat.le_sqrt.mpr (by nlinarith)
  have hls : octicBlockLen (Δ n) ≤ Nat.sqrt (Δ n) := octicBlockLen_le_sqrt hd1
  have hdiv : Δ n =
      (Δ n / octicBlockLen (Δ n)) * octicBlockLen (Δ n) + Δ n % octicBlockLen (Δ n) := by
    rw [mul_comm]; exact (Nat.div_add_mod (Δ n) (octicBlockLen (Δ n))).symm
  have hmod := Nat.mod_lt (Δ n) (octicBlockLen_pos (Δ n))
  have hlt1 : Δ n < (Δ n / octicBlockLen (Δ n) + 1) * octicBlockLen (Δ n) := by
    rw [Nat.add_mul, one_mul]; omega
  have hs_lt := Nat.lt_of_mul_lt_mul_right
    ((Nat.sqrt_le (Δ n)).trans_lt (hlt1.trans_le (Nat.mul_le_mul_left _ hls)))
  omega
private lemma tendsto_sq_octicBlockLen_div_zero {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ (octicBlockLen (Δ n) : ℝ) ^ 2 / (Δ n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun n ↦ (√(Δ n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hΔ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n hn1
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  refine (div_le_div_of_nonneg_right (sq_octicBlockLen_le_real_sqrt hn1) hd_pos.le).trans_eq ?_
  rw [div_eq_iff hd_pos.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_ne_zero'.mpr hd_pos),
    Real.mul_self_sqrt hd_pos.le]
private lemma tendsto_octicBlockLen_div_zero {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    Tendsto (fun n ↦ (octicBlockLen (Δ n) : ℝ) / (Δ n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sq_octicBlockLen_div_zero hΔ) (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (Δ n)))
  simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr (one_le_octicBlockLen (Δ n)))
    (by omega : 1 ≤ 2)
private lemma tendsto_const_mul_octicBlockLen_inv_zero {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) (c : ℝ) :
    Tendsto (fun n ↦ c * (octicBlockLen (Δ n) : ℝ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_octicBlockLen_atTop hΔ))).const_mul c
  rwa [mul_zero] at h
private lemma tendsto_const_mul_octicBlockLen_div_zero {Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) (c : ℝ) :
    Tendsto (fun n ↦ c * ((octicBlockLen (Δ n) : ℝ) / (Δ n : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_octicBlockLen_div_zero hΔ).const_mul c
  rwa [mul_zero] at h

/-- Whenever `Δ n → ∞`, Euclidean division by `octicBlockLen (Δ n)` forms `IsWindowBlockDecomp`. -/
theorem isWindowBlockDecomp_octicBlockLen {Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    IsWindowBlockDecomp Δ (fun n ↦ octicBlockLen (Δ n))
      (fun n ↦ Δ n / octicBlockLen (Δ n)) (fun n ↦ Δ n % octicBlockLen (Δ n)) :=
  ⟨Eventually.of_forall fun n ↦ ⟨by
      rw [mul_comm]; exact (Nat.div_add_mod (Δ n) (octicBlockLen (Δ n))).symm,
      Nat.mod_lt (Δ n) (octicBlockLen_pos (Δ n))⟩,
    tendsto_div_octicBlockLen_atTop hΔ, tendsto_octicBlockLen_div_zero hΔ⟩

/-- Euclidean division of row length `n` by `octicBlockLen n` satisfies `IsBlockDecomp`. -/
theorem isBlockDecomp_octicBlockLen :
    IsBlockDecomp octicBlockLen (fun n ↦ n / octicBlockLen n) (fun n ↦ n % octicBlockLen n) :=
  ⟨fun n _ ↦ ⟨by rw [mul_comm]; exact (Nat.div_add_mod n (octicBlockLen n)).symm,
      Nat.mod_lt n (octicBlockLen_pos n)⟩,
    tendsto_div_octicBlockLen_atTop tendsto_id, tendsto_octicBlockLen_div_zero tendsto_id⟩

/-! ### 2. 1-dependent weighted Rademacher sequence (`dependentNonStatSeq`) -/

/-- Countable product of `TauCeti.Probability.rademacherMeasure` on `ℕ → ℝ`. -/
def dependentWitnessMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
/-- Definitional expansion of `dependentWitnessMeasure`. -/
theorem dependentWitnessMeasure_def :
    dependentWitnessMeasure =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure := by rfl
/-- `dependentWitnessMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureDependentWitnessMeasure :
    IsProbabilityMeasure dependentWitnessMeasure := by
  rw [dependentWitnessMeasure_def]; infer_instance

/-- 1-dependent linearly weighted moving-average sequence `X_k(ω) = k * (ω_k + ω_{k + 1})`. -/
def dependentNonStatSeq (k : ℕ) (ω : ℕ → ℝ) : ℝ := (k : ℝ) * (ω k + ω (k + 1))
/-- Definitional expansion of `dependentNonStatSeq`. -/
theorem dependentNonStatSeq_def (k : ℕ) (ω : ℕ → ℝ) :
    dependentNonStatSeq k ω = (k : ℝ) * (ω k + ω (k + 1)) := by rfl
@[simp, grind =] theorem dependentNonStatSeq_apply (k : ℕ) (ω : ℕ → ℝ) :
    dependentNonStatSeq k ω = (k : ℝ) * (ω k + ω (k + 1)) := by rfl
/-- At index `0`, `dependentNonStatSeq 0` vanishes identically. -/
theorem dependentNonStatSeq_zero (ω : ℕ → ℝ) : dependentNonStatSeq 0 ω = 0 := by simp

private lemma iIndepFun_eval_dependentWitnessMeasure :
    ProbabilityTheory.iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) dependentWitnessMeasure := by
  rw [dependentWitnessMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
private lemma hasLaw_eval_dependentWitnessMeasure (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) TauCeti.Probability.rademacherMeasure
      dependentWitnessMeasure := by
  rw [dependentWitnessMeasure_def]
  exact ⟨(measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k⟩
private lemma integral_eval_dependentWitnessMeasure (k : ℕ) :
    ∫ ω, ω k ∂dependentWitnessMeasure = 0 := by
  rw [(hasLaw_eval_dependentWitnessMeasure k).integral_eq,
    TauCeti.Probability.integral_id_rademacherMeasure]
private lemma ae_abs_eval_dependentWitnessMeasure_eq_one (k : ℕ) :
    ∀ᵐ ω ∂dependentWitnessMeasure, |ω k| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hasLaw_eval_dependentWitnessMeasure k).map_eq] with ω hω
  rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
private lemma memLp_eval_dependentWitnessMeasure (p : ℝ≥0∞) (k : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω k) p dependentWitnessMeasure := by
  refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_eval_dependentWitnessMeasure_eq_one k] with ω hω
  rw [Real.norm_eq_abs, hω]
private lemma integral_sq_eval_dependentWitnessMeasure (k : ℕ) :
    ∫ ω, (ω k) ^ 2 ∂dependentWitnessMeasure = 1 := by
  have hmap := integral_map (measurable_pi_apply k).aemeasurable
    (continuous_pow 2).aestronglyMeasurable (μ := dependentWitnessMeasure)
  rw [(hasLaw_eval_dependentWitnessMeasure k).map_eq,
    TauCeti.Probability.integral_pow_rademacherMeasure 2] at hmap
  simpa using hmap.symm
private lemma variance_const_mul_eval_dependentWitnessMeasure (c : ℝ) (k : ℕ) :
    ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ c * ω k) dependentWitnessMeasure = c ^ 2 := by
  rw [ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_eq_sub (memLp_eval_dependentWitnessMeasure 2 k)]
  have hm0 : dependentWitnessMeasure[fun ω : ℕ → ℝ ↦ ω k] = 0 :=
    integral_eval_dependentWitnessMeasure k
  rw [hm0]; simp [integral_sq_eval_dependentWitnessMeasure k]

/-- Almost-everywhere bound `|dependentNonStatSeq k ω| ≤ 2 * k` under `dependentWitnessMeasure`. -/
theorem ae_abs_dependentNonStatSeq_le (k : ℕ) :
    ∀ᵐ ω ∂dependentWitnessMeasure, |dependentNonStatSeq k ω| ≤ 2 * (k : ℝ) := by
  filter_upwards [ae_abs_eval_dependentWitnessMeasure_eq_one k,
    ae_abs_eval_dependentWitnessMeasure_eq_one (k + 1)] with ω h1 h2
  rw [dependentNonStatSeq_def, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hsum : |ω k + ω (k + 1)| ≤ 2 := (abs_add_le _ _).trans_eq (by rw [h1, h2]; norm_num)
  linarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)]

/-- Every `dependentNonStatSeq k` belongs to `Lp` of every order `p : ℝ≥0∞`. -/
theorem memLp_dependentNonStatSeq (p : ℝ≥0∞) (k : ℕ) :
    MemLp (dependentNonStatSeq k) p dependentWitnessMeasure := by
  refine MemLp.of_bound ((measurable_const.mul ((measurable_pi_apply k).add
    (measurable_pi_apply (k + 1)))).aestronglyMeasurable) (2 * (k : ℝ)) ?_
  filter_upwards [ae_abs_dependentNonStatSeq_le k] with ω hω
  rwa [Real.norm_eq_abs]

/-- `dependentNonStatSeq` belongs to `L²` on `k ≥ 1` under `dependentWitnessMeasure`. -/
theorem isL2Seq_dependentNonStatSeq : IsL2Seq dependentNonStatSeq dependentWitnessMeasure :=
  fun k _ ↦ memLp_dependentNonStatSeq 2 k

/-- `dependentNonStatSeq` is centered on `k ≥ 1` under `dependentWitnessMeasure`. -/
theorem isCenteredSeq_dependentNonStatSeq :
    IsCenteredSeq dependentNonStatSeq dependentWitnessMeasure := by
  rw [isCenteredSeq_iff]; intro k _
  rw [funext (dependentNonStatSeq_def k), integral_const_mul,
    integral_add ((memLp_eval_dependentWitnessMeasure 1 k).integrable le_rfl)
      ((memLp_eval_dependentWitnessMeasure 1 (k + 1)).integrable le_rfl),
    integral_eval_dependentWitnessMeasure, integral_eval_dependentWitnessMeasure,
    add_zero, mul_zero]

/-- `dependentNonStatSeq` is positively associated on `k ≥ 1` under `dependentWitnessMeasure`. -/
theorem isAssociatedSeq_dependentNonStatSeq :
    IsAssociatedSeq dependentNonStatSeq dependentWitnessMeasure := by
  rw [isAssociatedSeq_iff]
  have heval := iIndepFun_eval_dependentWitnessMeasure.isPosAssociated fun k ↦
    (measurable_pi_apply k).aemeasurable
  have hsum := (heval.finsetSum (fun r : ℕ ↦ ({r + 1, r + 2} : Finset ℕ))).const_mul_of_nonneg
    (c := fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ)) fun r ↦ Nat.cast_nonneg (r + 1)
  have heq : (fun r (ω : ℕ → ℝ) ↦
        ((r + 1 : ℕ) : ℝ) * ∑ i ∈ ({r + 1, r + 2} : Finset ℕ), ω i) =
      fun r ↦ dependentNonStatSeq (r + 1) := by
    ext r ω; rw [Finset.sum_pair (by omega : r + 1 ≠ r + 2), dependentNonStatSeq_def]
  rwa [heq] at hsum

/-! ### 3. Telescoping partial sums, exact variance identity, and genuine dependence -/

/-- Exact telescoping rearrangement of `shiftedSum dependentNonStatSeq q m` (`1 ≤ m`) into
distinct Rademacher coordinates `ω (q + 1), ..., ω (q + m + 1)`. -/
theorem shiftedSum_dependentNonStatSeq_eq (q : ℕ) {m : ℕ} (hm : 1 ≤ m) (ω : ℕ → ℝ) :
    shiftedSum dependentNonStatSeq q m ω =
      (q + 1 : ℝ) * ω (q + 1) +
        (∑ r ∈ Finset.Icc (q + 2) (q + m), (2 * (r : ℝ) - 1) * ω r) +
        (q + m : ℝ) * ω (q + m + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction d with
  | zero =>
    rw [Nat.zero_add, shiftedSum_one, dependentNonStatSeq_def,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]; push_cast; ring
  | succ d ih =>
    have hIcc : Finset.Icc (q + 2) (q + (d + 1 + 1)) =
        insert (q + d + 2) (Finset.Icc (q + 2) (q + (d + 1))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : q + d + 2 ∉ Finset.Icc (q + 2) (q + (d + 1)) := by simp only [Finset.mem_Icc]; omega
    have hidx1 : q + (d + 1) + 1 = q + d + 2 := by omega
    have hidx2 : q + (d + 1 + 1) + 1 = q + d + 2 + 1 := by omega
    rw [shiftedSum_add dependentNonStatSeq q (d + 1) 1 ω, ih (Nat.succ_pos d), shiftedSum_one,
      hidx1, dependentNonStatSeq_def, hidx2, hIcc, Finset.sum_insert hnot]; push_cast; ring

private def teleCoeff (q m r : ℕ) : ℝ :=
  if r = q + 1 then (q + 1 : ℝ) else if r = q + m + 1 then (q + m : ℝ) else 2 * (r : ℝ) - 1
private lemma sum_sq_Icc_eq (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring
private lemma sum_sq_Ioc_eq_sub (q m : ℕ) :
    ∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) ^ 2 =
      (∑ k ∈ Finset.Icc 1 (q + m), (k : ℝ) ^ 2) - ∑ k ∈ Finset.Icc 1 q, (k : ℝ) ^ 2 := by
  have hunion : Finset.Icc 1 (q + m) = Finset.Icc 1 q ∪ Finset.Ioc q (q + m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Ioc q (q + m)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]; ring

/-- Sum-of-squares coordinate representation of `shiftedVar dependentNonStatSeq` for `1 ≤ m`. -/
theorem shiftedVar_dependentNonStatSeq_eq_sum_sq (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    shiftedVar dependentNonStatSeq dependentWitnessMeasure q m =
      (q + 1 : ℝ) ^ 2 + (∑ r ∈ Finset.Icc (q + 2) (q + m), (2 * (r : ℝ) - 1) ^ 2) +
        (q + m : ℝ) ^ 2 := by
  have hIcc : Finset.Icc (q + 1) (q + m + 1) =
      insert (q + 1) (insert (q + m + 1) (Finset.Icc (q + 2) (q + m))) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : q + 1 ∉ insert (q + m + 1) (Finset.Icc (q + 2) (q + m)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot2 : q + m + 1 ∉ Finset.Icc (q + 2) (q + m) := by simp only [Finset.mem_Icc]; omega
  have hc1 : teleCoeff q m (q + 1) = (q + 1 : ℝ) := by simp [teleCoeff]
  have hc2 : teleCoeff q m (q + m + 1) = (q + m : ℝ) := by
    dsimp only [teleCoeff]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hmid : ∀ r ∈ Finset.Icc (q + 2) (q + m), teleCoeff q m r = 2 * (r : ℝ) - 1 := fun r hr ↦ by
    have hr' := Finset.mem_Icc.mp hr
    dsimp only [teleCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hfn : shiftedSum dependentNonStatSeq q m =
      ∑ r ∈ Finset.Icc (q + 1) (q + m + 1), fun ω : ℕ → ℝ ↦ teleCoeff q m r * ω r := by
    ext ω
    have hcsum : (∑ r ∈ Finset.Icc (q + 2) (q + m), teleCoeff q m r * ω r) =
        ∑ r ∈ Finset.Icc (q + 2) (q + m), (2 * (r : ℝ) - 1) * ω r :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hmid r hr]
    rw [Finset.sum_apply, hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      shiftedSum_dependentNonStatSeq_eq q hm ω, hc1, hc2, hcsum]; ring
  have hind := iIndepFun_eval_dependentWitnessMeasure.comp
    (fun r x ↦ teleCoeff q m r * x) fun _ ↦ measurable_const_mul _
  rw [shiftedVar_def, hfn, IndepFun.variance_sum]
  · simp_rw [variance_const_mul_eval_dependentWitnessMeasure]
    have hcsum : (∑ r ∈ Finset.Icc (q + 2) (q + m), teleCoeff q m r ^ 2) =
        ∑ r ∈ Finset.Icc (q + 2) (q + m), (2 * (r : ℝ) - 1) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hmid r hr]
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, hc1, hc2, hcsum]; ring
  · exact fun r _ ↦ (memLp_eval_dependentWitnessMeasure 2 r).const_mul _
  · exact fun _ _ _ _ hij ↦ hind.indepFun hij

/-- Exact closed-form identity for `shiftedVar dependentNonStatSeq` (`1 ≤ m`) in terms of
`∑_{k = q + 1}^{q + m} k^2` and an explicit quadratic boundary defect. -/
theorem shiftedVar_dependentNonStatSeq (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    shiftedVar dependentNonStatSeq dependentWitnessMeasure q m =
      4 * (∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) ^ 2) -
        (q + 1 : ℝ) ^ 2 - (q + m : ℝ) ^ 2 - ((m : ℝ) - 1) := by
  rw [shiftedVar_dependentNonStatSeq_eq_sum_sq q hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction d with
  | zero =>
    have hIoc : Finset.Ioc q (q + 1) = {q + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [Nat.zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty, hIoc,
      Finset.sum_singleton]; push_cast; ring
  | succ d ih =>
    have hIcc : Finset.Icc (q + 2) (q + (d + 1 + 1)) =
        insert (q + (d + 2)) (Finset.Icc (q + 2) (q + (d + 1))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIoc : Finset.Ioc q (q + (d + 1 + 1)) =
        insert (q + (d + 2)) (Finset.Ioc q (q + (d + 1))) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hprev := ih (Nat.succ_pos d)
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
    push_cast at hprev ⊢; linarith

/-- Second moment `termSecondMoment dependentNonStatSeq dependentWitnessMeasure k = 2 * k^2`. -/
theorem termSecondMoment_dependentNonStatSeq (k : ℕ) :
    termSecondMoment dependentNonStatSeq dependentWitnessMeasure k = 2 * (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [termSecondMoment_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [← variance_eq_termSecondMoment isCenteredSeq_dependentNonStatSeq
      isL2Seq_dependentNonStatSeq hk1]
    have hfn : dependentNonStatSeq k = shiftedSum dependentNonStatSeq (k - 1) 1 := by
      ext ω; rw [shiftedSum_one, Nat.sub_add_cancel hk1]
    rw [hfn, ← shiftedVar_def, shiftedVar_dependentNonStatSeq_eq_sum_sq (k - 1) le_rfl,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have h : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      linarith
    rw [hk_sub]; ring

/-- Genuinely non-stationary second moments (`termSecondMoment ... 1 ≠ termSecondMoment ... 2`). -/
theorem termSecondMoment_dependentNonStatSeq_one_ne_two :
    termSecondMoment dependentNonStatSeq dependentWitnessMeasure 1 ≠
      termSecondMoment dependentNonStatSeq dependentWitnessMeasure 2 := by
  rw [termSecondMoment_dependentNonStatSeq, termSecondMoment_dependentNonStatSeq]; norm_num

/-- Strictly positive adjacent covariance `cov[X_1, X_2] = 2` under `dependentWitnessMeasure`. -/
theorem covariance_dependentNonStatSeq_one_two :
    cov[dependentNonStatSeq 1, dependentNonStatSeq 2; dependentWitnessMeasure] = 2 := by
  have hsum : shiftedSum dependentNonStatSeq 0 2 =
      dependentNonStatSeq 1 + dependentNonStatSeq 2 := by
    ext ω
    have hIoc : Finset.Ioc 0 (0 + 2) = {1, 2} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [shiftedSum_def, hIoc, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Pi.add_apply]
  have hvar2 : shiftedVar dependentNonStatSeq dependentWitnessMeasure 0 2 = 14 := by
    rw [shiftedVar_dependentNonStatSeq_eq_sum_sq 0 (by omega : 1 ≤ 2),
      show Finset.Icc (0 + 2) (0 + 2) = {2} from Finset.Icc_self _, Finset.sum_singleton]; norm_num
  have hv1 : ProbabilityTheory.variance (dependentNonStatSeq 1) dependentWitnessMeasure = 2 := by
    rw [variance_eq_termSecondMoment isCenteredSeq_dependentNonStatSeq
      isL2Seq_dependentNonStatSeq le_rfl, termSecondMoment_dependentNonStatSeq]; norm_num
  have hv2 : ProbabilityTheory.variance (dependentNonStatSeq 2) dependentWitnessMeasure = 8 := by
    rw [variance_eq_termSecondMoment isCenteredSeq_dependentNonStatSeq
      isL2Seq_dependentNonStatSeq (by omega), termSecondMoment_dependentNonStatSeq]; norm_num
  rw [shiftedVar_def, hsum, ProbabilityTheory.variance_add
    (memLp_dependentNonStatSeq 2 1) (memLp_dependentNonStatSeq 2 2), hv1, hv2] at hvar2
  linarith

/-- Adjacent coordinates `dependentNonStatSeq 1` and `dependentNonStatSeq 2` are not independent. -/
theorem not_indepFun_dependentNonStatSeq_one_two :
    ¬ ProbabilityTheory.IndepFun (dependentNonStatSeq 1) (dependentNonStatSeq 2)
      dependentWitnessMeasure := by
  intro hind
  have hcov0 := hind.covariance_eq_zero (memLp_dependentNonStatSeq 2 1)
    (memLp_dependentNonStatSeq 2 2)
  rw [covariance_dependentNonStatSeq_one_two] at hcov0; norm_num at hcov0

/-- `dependentNonStatSeq` is genuinely dependent (`¬ IsIndepSeq`). -/
theorem not_isIndepSeq_dependentNonStatSeq :
    ¬ IsIndepSeq dependentNonStatSeq dependentWitnessMeasure :=
  fun hind ↦ not_indepFun_dependentNonStatSeq_one_two (hind.indepFun le_rfl (by omega) (by omega))

/-- For every `q : ℕ` and `1 ≤ m`, `shiftedVar dependentNonStatSeq` is strictly positive. -/
theorem shiftedVar_dependentNonStatSeq_pos (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 < shiftedVar dependentNonStatSeq dependentWitnessMeasure q m := by
  rw [shiftedVar_dependentNonStatSeq_eq_sum_sq q hm]
  linarith [show (0 : ℝ) < (q + 1 : ℝ) ^ 2 by positivity,
    Finset.sum_nonneg (s := Finset.Icc (q + 2) (q + m)) fun r _ ↦ sq_nonneg (2 * (r : ℝ) - 1),
    sq_nonneg ((q : ℝ) + (m : ℝ))]

/-- Unconditional upper bound `shiftedVar X P q m ≤ 4 * ∑_{k = q + 1}^{q + m} k^2`. -/
theorem shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq (q m : ℕ) :
    shiftedVar dependentNonStatSeq dependentWitnessMeasure q m ≤
      4 * ∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [shiftedVar_dependentNonStatSeq q (Nat.pos_of_ne_zero hm0)]
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
    nlinarith [sq_nonneg ((q : ℝ) + 1), sq_nonneg ((q : ℝ) + (m : ℝ))]

/-- Unconditional lower variance sandwich with boundary defect `3 * ((q + m + 1 : ℕ) : ℝ) ^ 2`. -/
theorem four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq (q m : ℕ) :
    4 * (∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) ^ 2) - 3 * ((q + m + 1 : ℕ) : ℝ) ^ 2 ≤
      shiftedVar dependentNonStatSeq dependentWitnessMeasure q m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty, shiftedVar_zero]
    nlinarith [sq_nonneg ((q + 1 : ℕ) : ℝ)]
  · rw [shiftedVar_dependentNonStatSeq q (Nat.pos_of_ne_zero hm0)]; push_cast
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
    nlinarith

/-- Unconditional monomial upper bound `shiftedVar X P q m ≤ 4 * m * ((q + m : ℕ) : ℝ) ^ 2`. -/
theorem shiftedVar_dependentNonStatSeq_le_four_mul (q m : ℕ) :
    shiftedVar dependentNonStatSeq dependentWitnessMeasure q m ≤
      4 * (m : ℝ) * ((q + m : ℕ) : ℝ) ^ 2 := by
  refine (shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq q m).trans ?_
  have hsum : ∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) ^ 2 ≤
      ∑ _k ∈ Finset.Ioc q (q + m), ((q + m : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum fun k hk ↦
      pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2) 2
  rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul] at hsum; linarith

/-- Unconditional cubic lower bound `(m : ℝ) ^ 3 ≤ shiftedVar X P q m` for all `q, m : ℕ`. -/
theorem cube_le_shiftedVar_dependentNonStatSeq (q m : ℕ) :
    (m : ℝ) ^ 3 ≤ shiftedVar dependentNonStatSeq dependentWitnessMeasure q m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [shiftedVar_dependentNonStatSeq q hm1, sum_sq_Ioc_eq_sub, sum_sq_Icc_eq, sum_sq_Icc_eq]
    push_cast
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hd : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hm1)
    let P : ℝ := (24 * ((m : ℝ) - 1) + 12) * (q : ℝ) ^ 2 +
      (24 * ((m : ℝ) - 1) ^ 2 + 60 * ((m : ℝ) - 1) + 24) * (q : ℝ) +
      (2 * ((m : ℝ) - 1) ^ 3 + 12 * ((m : ℝ) - 1) ^ 2 + 16 * ((m : ℝ) - 1) + 6)
    have hP : 0 ≤ P / 6 := by dsimp only [P]; positivity
    have hid : 4 * (((q : ℝ) + (m : ℝ)) * ((q : ℝ) + (m : ℝ) + 1) *
            (2 * ((q : ℝ) + (m : ℝ)) + 1) / 6 -
          (q : ℝ) * ((q : ℝ) + 1) * (2 * (q : ℝ) + 1) / 6) -
        ((q : ℝ) + 1) ^ 2 - ((q : ℝ) + (m : ℝ)) ^ 2 - ((m : ℝ) - 1) - (m : ℝ) ^ 3 = P / 6 := by
      dsimp only [P]; ring
    linarith

/-- Unconditional lower bound `(m : ℝ) * √(m : ℝ) ≤ shiftedStdDev X P q m` for all `q, m : ℕ`. -/
theorem mul_sqrt_le_shiftedStdDev_dependentNonStatSeq (q m : ℕ) :
    (m : ℝ) * √(m : ℝ) ≤ shiftedStdDev dependentNonStatSeq dependentWitnessMeasure q m := by
  rw [shiftedStdDev_def]; refine Real.le_sqrt_of_sq_le ?_
  have hsq : ((m : ℝ) * √(m : ℝ)) ^ 2 = (m : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  exact hsq ▸ cube_le_shiftedVar_dependentNonStatSeq q m

/-! ### 4. Disjoint-block independence and cubic two-interval variance profile -/

private lemma measurable_finset_sum_real {α : Type*} {mα : MeasurableSpace α} (s : Finset ℕ)
    {f : ℕ → α → ℝ} (hf : ∀ k ∈ s, Measurable[mα] (f k)) :
    Measurable[mα] (fun ω ↦ ∑ k ∈ s, f k ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℝ α _ mα 0
  | insert a t hat ih =>
    have hfn : (fun ω ↦ ∑ k ∈ insert a t, f k ω) =
        fun ω ↦ f a ω + ∑ k ∈ t, f k ω := funext fun _ ↦ Finset.sum_insert hat
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
private lemma measurable_blockSigma_shiftedSum_dependentNonStatSeq (q m : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → ℝ) ↦ ω i)
      (Set.Icc (q + 1) (q + m + 1))] (shiftedSum dependentNonStatSeq q m) := by
  have hfn : shiftedSum dependentNonStatSeq q m =
      fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.Ioc q (q + m), (k : ℝ) * (ω k + ω (k + 1)) := by
    ext ω; rw [shiftedSum_def]; exact Finset.sum_congr rfl fun k _ ↦ dependentNonStatSeq_def k ω
  rw [hfn]
  refine measurable_finset_sum_real (Finset.Ioc q (q + m)) fun k hk ↦ ?_
  have hk_mem := Finset.mem_Ioc.mp hk
  have hm1 := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun i (ω : ℕ → ℝ) ↦ ω i) (S := Set.Icc (q + 1) (q + m + 1)) (i := k) ⟨by omega, by omega⟩
  have hm2 := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun i (ω : ℕ → ℝ) ↦ ω i) (S := Set.Icc (q + 1) (q + m + 1))
    (i := k + 1) ⟨by omega, by omega⟩
  exact (hm1.add hm2).const_mul (k : ℝ)
private lemma tendsto_floor_mul_div_natCast {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 u) := by
  have hinv : Tendsto (fun n : ℕ ↦ u - (n : ℝ)⁻¹) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    calc u - (n : ℝ)⁻¹ = ((n : ℝ) * u - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * u) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hn_pos.le
      _ = u := mul_div_cancel_left₀ u hn_pos.ne'
private lemma tendsto_four_mul_sum_sq_floor_div_cube {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦
      (4 * ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) * u⌋₊, (k : ℝ) ^ 2) / (n : ℝ) ^ 3)
      atTop (𝓝 ((4 / 3 : ℝ) * u ^ 3)) := by
  let z : ℕ → ℝ := fun n ↦ (⌊(n : ℝ) * u⌋₊ : ℝ) / (n : ℝ)
  have hz : Tendsto z atTop (𝓝 u) := tendsto_floor_mul_div_natCast hu
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * z n * (z n + (n : ℝ)⁻¹) *
      (2 * z n + (n : ℝ)⁻¹)) atTop (𝓝 ((2 / 3 : ℝ) * u * (u + 0) * (2 * u + 0))) :=
    (((hz.const_mul (2 / 3 : ℝ)).mul (hz.add hinv)).mul ((hz.const_mul 2).add hinv))
  rw [show (2 / 3 : ℝ) * u * (u + 0) * (2 * u + 0) = (4 / 3 : ℝ) * u ^ 3 by ring] at hprod
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [sum_sq_Icc_eq]; dsimp only [z]; field_simp [hn0]; ring
private lemma tendsto_sq_succ_div_cube_zero :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (1 + (n : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (0 * (1 + 0) ^ 2)) := hinv.mul ((tendsto_const_nhds.add hinv).pow 2)
  rw [zero_mul] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  push_cast; field_simp [hn0]

/-- Separated window sums `shiftedSum dependentNonStatSeq q₁ m₁` and
`shiftedSum dependentNonStatSeq q₂ m₂` with `q₁ + m₁ < q₂` are mutually independent. -/
theorem indepFun_shiftedSum_dependentNonStatSeq_of_lt {q₁ m₁ q₂ m₂ : ℕ} (hlt : q₁ + m₁ < q₂) :
    ProbabilityTheory.IndepFun (shiftedSum dependentNonStatSeq q₁ m₁)
      (shiftedSum dependentNonStatSeq q₂ m₂) dependentWitnessMeasure := by
  have hdisj : Disjoint (Set.Icc (q₁ + 1) (q₁ + m₁ + 1)) (Set.Icc (q₂ + 1) (q₂ + m₂ + 1)) :=
    Set.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Set.mem_Icc] at h1 h2; omega
  exact ProbabilityTheory.indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint
      iIndepFun_eval_dependentWitnessMeasure (fun i ↦ measurable_pi_apply i) hdisj)
    (measurable_blockSigma_shiftedSum_dependentNonStatSeq q₁ m₁).comap_le
    (measurable_blockSigma_shiftedSum_dependentNonStatSeq q₂ m₂).comap_le

private lemma two_interval_variance_sandwich {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁₂ : s₁ < s₂) (hst : s₂ ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ 1) (n : ℕ) :
    let F : ℕ → ℝ := fun N ↦ 4 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2
    let M := (F ⌊(n : ℝ) * s₂⌋₊ - F ⌊(n : ℝ) * s₁⌋₊) + (F ⌊(n : ℝ) * t₂⌋₊ - F ⌊(n : ℝ) * t₁⌋₊)
    let V := ProbabilityTheory.variance
      (fun ω ↦ shiftedSum dependentNonStatSeq ⌊(n : ℝ) * s₁⌋₊
          (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
        shiftedSum dependentNonStatSeq ⌊(n : ℝ) * t₁⌋₊
          (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) dependentWitnessMeasure
    M - 6 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ V ∧ V ≤ M := by
  let F : ℕ → ℝ := fun N ↦ 4 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2
  have hF_Ioc : ∀ {a b : ℕ}, a ≤ b →
      4 * (∑ k ∈ Finset.Ioc a (a + (b - a)), (k : ℝ) ^ 2) = F b - F a := fun {a b} hab ↦ by
    dsimp only [F]; rw [sum_sq_Ioc_eq_sub, Nat.add_sub_of_le hab]; ring
  have hle1 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs₁₂.le (Nat.cast_nonneg n))
  have hle2 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hle3 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht₁₂.le (Nat.cast_nonneg n))
  have hle4 : ⌊(n : ℝ) * t₂⌋₊ ≤ n := by
    simpa using Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg n))
  let q₁ := ⌊(n : ℝ) * s₁⌋₊; let m₁ := ⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊
  let q₂ := ⌊(n : ℝ) * t₁⌋₊; let m₂ := ⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊
  have hqm1 : q₁ + m₁ = ⌊(n : ℝ) * s₂⌋₊ := Nat.add_sub_of_le hle1
  have hqm2 : q₂ + m₂ = ⌊(n : ℝ) * t₂⌋₊ := Nat.add_sub_of_le hle3
  rcases eq_or_lt_of_le (hqm1.symm ▸ hle2 : q₁ + m₁ ≤ q₂) with heq | hlt
  · have hfn : (fun ω ↦ shiftedSum dependentNonStatSeq q₁ m₁ ω +
        shiftedSum dependentNonStatSeq q₂ m₂ ω) = shiftedSum dependentNonStatSeq q₁ (m₁ + m₂) := by
      ext ω; rw [← heq, ← shiftedSum_add]
    have hlen : m₁ + m₂ = ⌊(n : ℝ) * t₂⌋₊ - q₁ := by omega
    have hM_eq : (F ⌊(n : ℝ) * s₂⌋₊ - F ⌊(n : ℝ) * s₁⌋₊) +
        (F ⌊(n : ℝ) * t₂⌋₊ - F ⌊(n : ℝ) * t₁⌋₊) =
        4 * ∑ k ∈ Finset.Ioc q₁ (q₁ + (m₁ + m₂)), (k : ℝ) ^ 2 := by
      rw [hlen, hF_Ioc (hle1.trans (hle2.trans hle3)),
        show F ⌊(n : ℝ) * s₂⌋₊ = F ⌊(n : ℝ) * t₁⌋₊ by congr 1; omega]; ring
    have hup := shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq q₁ (m₁ + m₂)
    have hlow := four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq q₁ (m₁ + m₂)
    have hbd := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le (α := ℝ).mpr (by omega : q₁ + (m₁ + m₂) + 1 ≤ n + 1)) 2
    dsimp only; change _ ≤ ProbabilityTheory.variance
        (fun ω ↦ shiftedSum dependentNonStatSeq q₁ m₁ ω +
          shiftedSum dependentNonStatSeq q₂ m₂ ω) dependentWitnessMeasure ∧
      ProbabilityTheory.variance
        (fun ω ↦ shiftedSum dependentNonStatSeq q₁ m₁ ω +
          shiftedSum dependentNonStatSeq q₂ m₂ ω) dependentWitnessMeasure ≤ _
    rw [hfn, ← shiftedVar_def, hM_eq]; exact ⟨by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)], hup⟩
  · have hind := indepFun_shiftedSum_dependentNonStatSeq_of_lt (m₂ := m₂) hlt
    have hV_eq : ProbabilityTheory.variance
        (shiftedSum dependentNonStatSeq q₁ m₁ + shiftedSum dependentNonStatSeq q₂ m₂)
        dependentWitnessMeasure =
        shiftedVar dependentNonStatSeq dependentWitnessMeasure q₁ m₁ +
          shiftedVar dependentNonStatSeq dependentWitnessMeasure q₂ m₂ := by
      rw [ProbabilityTheory.variance_add (isL2Seq_dependentNonStatSeq.memLp_shiftedSum q₁ m₁)
          (isL2Seq_dependentNonStatSeq.memLp_shiftedSum q₂ m₂),
        hind.covariance_eq_zero (isL2Seq_dependentNonStatSeq.memLp_shiftedSum q₁ m₁)
          (isL2Seq_dependentNonStatSeq.memLp_shiftedSum q₂ m₂),
        mul_zero, add_zero, ← shiftedVar_def, ← shiftedVar_def]
    have hM1 := hF_Ioc hle1; have hM2 := hF_Ioc hle3
    have hup1 := shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq q₁ m₁
    have hup2 := shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq q₂ m₂
    have hlow1 := four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq q₁ m₁
    have hlow2 := four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq q₂ m₂
    have hbd1 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le (α := ℝ).mpr (by omega : q₁ + m₁ + 1 ≤ n + 1)) 2
    have hbd2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le (α := ℝ).mpr (by omega : q₂ + m₂ + 1 ≤ n + 1)) 2
    dsimp only; change _ ≤ ProbabilityTheory.variance
        (shiftedSum dependentNonStatSeq q₁ m₁ + shiftedSum dependentNonStatSeq q₂ m₂)
        dependentWitnessMeasure ∧
      ProbabilityTheory.variance
        (shiftedSum dependentNonStatSeq q₁ m₁ + shiftedSum dependentNonStatSeq q₂ m₂)
        dependentWitnessMeasure ≤ _
    rw [hV_eq]; dsimp only [q₁, m₁, q₂, m₂] at hM1 hM2 hup1 hup2 hlow1 hlow2 hbd1 hbd2 ⊢
    exact ⟨by linarith, by linarith⟩

/-- `dependentNonStatSeq` satisfies `HasTwoIntervalVarProfile` with cubic profile `a(t) = t ^ 3`. -/
theorem hasTwoIntervalVarProfile_dependentNonStatSeq :
    HasTwoIntervalVarProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3) := by
  rw [hasTwoIntervalVarProfile_iff]
  refine ⟨(continuous_pow 3).measurable, by norm_num,
    fun s₁ s₂ t₁ t₂ hs₁ hs₁₂ hst ht₁₂ ht₂ ↦ ?_⟩
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂.le; have ht₁ : 0 ≤ t₁ := hs₂.trans hst
  have ht₂_nn : 0 ≤ t₂ := ht₁.trans ht₁₂.le
  let F : ℕ → ℝ := fun N ↦ 4 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2
  let M : ℕ → ℝ := fun n ↦
    (F ⌊(n : ℝ) * s₂⌋₊ - F ⌊(n : ℝ) * s₁⌋₊) + (F ⌊(n : ℝ) * t₂⌋₊ - F ⌊(n : ℝ) * t₁⌋₊)
  let V : ℕ → ℝ := fun n ↦ ProbabilityTheory.variance
    (fun ω ↦ shiftedSum dependentNonStatSeq ⌊(n : ℝ) * s₁⌋₊
        (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω +
      shiftedSum dependentNonStatSeq ⌊(n : ℝ) * t₁⌋₊
        (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω) dependentWitnessMeasure
  have hM_lim : Tendsto (fun n : ℕ ↦ M n / (n : ℝ) ^ 3) atTop
      (𝓝 ((4 / 3 : ℝ) * ((s₂ ^ 3 - s₁ ^ 3) + (t₂ ^ 3 - t₁ ^ 3)))) := by
    have h1 := ((tendsto_four_mul_sum_sq_floor_div_cube hs₂).sub
      (tendsto_four_mul_sum_sq_floor_div_cube hs₁)).add
      ((tendsto_four_mul_sum_sq_floor_div_cube ht₂_nn).sub
        (tendsto_four_mul_sum_sq_floor_div_cube ht₁))
    rw [show ((4 / 3 : ℝ) * s₂ ^ 3 - (4 / 3 : ℝ) * s₁ ^ 3) +
      ((4 / 3 : ℝ) * t₂ ^ 3 - (4 / 3 : ℝ) * t₁ ^ 3) =
      (4 / 3 : ℝ) * ((s₂ ^ 3 - s₁ ^ 3) + (t₂ ^ 3 - t₁ ^ 3)) by ring] at h1
    exact h1.congr fun n ↦ by dsimp only [M, F]; ring
  have herr6 : Tendsto (fun n : ℕ ↦ (6 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3))
      atTop (𝓝 0) := by
    have h := tendsto_sq_succ_div_cube_zero.const_mul (6 : ℝ); rwa [mul_zero] at h
  have hV_lim : Tendsto (fun n : ℕ ↦ V n / (n : ℝ) ^ 3) atTop
      (𝓝 ((4 / 3 : ℝ) * ((s₂ ^ 3 - s₁ ^ 3) + (t₂ ^ 3 - t₁ ^ 3)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hM_lim.sub herr6) hM_lim
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (two_interval_variance_sandwich hs₁₂ hst ht₁₂ ht₂ n).2
          (by positivity))
    exact (by ring : M n / (n : ℝ) ^ 3 - 6 * (((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3) =
      (M n - 6 * ((n + 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) ^ 3).trans_le
      (div_le_div_of_nonneg_right (two_interval_variance_sandwich hs₁₂ hst ht₁₂ ht₂ n).1
        (by positivity))
  have hFn_lim : Tendsto (fun n : ℕ ↦ F n / (n : ℝ) ^ 3) atTop (𝓝 (4 / 3 : ℝ)) := by
    simpa [F] using tendsto_four_mul_sum_sq_floor_div_cube (u := 1) zero_le_one
  have herr3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3))
      atTop (𝓝 0) := by
    have h := tendsto_sq_succ_div_cube_zero.const_mul (3 : ℝ); rwa [mul_zero] at h
  have hF0 : ∀ n : ℕ, 4 * (∑ k ∈ Finset.Ioc 0 (0 + n), (k : ℝ) ^ 2) = F n := fun n ↦ by
    dsimp only [F]; rw [sum_sq_Ioc_eq_sub 0 n, zero_add, show Finset.Icc 1 0 = ∅ from rfl,
      Finset.sum_empty, sub_zero]
  have hpvar_lim : Tendsto
      (fun n : ℕ ↦ partialVar dependentNonStatSeq dependentWitnessMeasure n / (n : ℝ) ^ 3)
      atTop (𝓝 (4 / 3 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hFn_lim.sub herr3) hFn_lim
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · rw [partialVar_eq_shiftedVar_zero]
      have hlow := four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq 0 n
      rw [hF0 n, Nat.zero_add] at hlow
      exact (by ring : F n / (n : ℝ) ^ 3 - 3 * (((n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3) =
        (F n - 3 * ((n + 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) ^ 3).trans_le
        (div_le_div_of_nonneg_right hlow (by positivity))
    · rw [partialVar_eq_shiftedVar_zero]
      have hup := shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq 0 n
      rw [hF0 n] at hup; exact div_le_div_of_nonneg_right hup (by positivity)
  have hquot := hV_lim.div hpvar_lim (by norm_num)
  rw [show (4 / 3 : ℝ) * ((s₂ ^ 3 - s₁ ^ 3) + (t₂ ^ 3 - t₁ ^ 3)) / (4 / 3 : ℝ) =
    (s₂ ^ 3 - s₁ ^ 3) + (t₂ ^ 3 - t₁ ^ 3) by ring] at hquot
  refine hquot.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  change (V n / (n : ℝ) ^ 3) /
      (partialVar dependentNonStatSeq dependentWitnessMeasure n / (n : ℝ) ^ 3) =
    V n / partialVar dependentNonStatSeq dependentWitnessMeasure n
  exact div_div_div_cancel_right₀ (pow_ne_zero 3 (Nat.cast_pos.mpr hn).ne') _ _

/-- `dependentNonStatSeq` satisfies `HasLiteralTwoIntervalVarProfile` with `a(t) = t ^ 3`. -/
theorem hasLiteralTwoIntervalVarProfile_dependentNonStatSeq :
    HasLiteralTwoIntervalVarProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3) :=
  hasTwoIntervalVarProfile_dependentNonStatSeq.hasLiteralTwoIntervalVarProfile

/-- `dependentNonStatSeq` satisfies single-parameter `HasVarianceProfile` with `a(t) = t ^ 3`. -/
theorem hasVarianceProfile_dependentNonStatSeq :
    HasVarianceProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3) :=
  hasTwoIntervalVarProfile_dependentNonStatSeq.hasVarianceProfile

/-! ### 5. Unified window block conditions, moving CLTs, and interval windows -/

private lemma block_right_endpoint (q l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    q + (j - 1) * l + l = q + j * l := by
  rw [Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hj]
private lemma sum_Icc_sum_block_Ioc {α : Type*} [AddCommMonoid α] (q l m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l), f k) =
      ∑ k ∈ Finset.Ioc q (q + m * l), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hunion : Finset.Ioc q (q + (m + 1) * l) =
        Finset.Ioc q (q + m * l) ∪ Finset.Ioc (q + m * l) (q + (m + 1) * l) := by
      refine (Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right q (m * l)) ?_).symm
      rw [Nat.succ_mul]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel,
      add_comm, hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
private lemma regroupedTotalVar_le_shiftedVar {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {X : ℕ → Ω₀ → ℝ}
    (hL2 : IsL2Seq X P₀) (hassoc : IsAssociatedSeq X P₀) (q l m : ℕ) {d : ℕ} (hml : m * l ≤ d) :
    regroupedTotalVar X P₀ q l m ≤ shiftedVar X P₀ q d := by
  have hprefix : regroupedTotalVar X P₀ q l m ≤ shiftedVar X P₀ q (m * l) := by
    induction m with
    | zero => simp [regroupedTotalVar_def]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [regroupedTotalVar_def, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ← regroupedTotalVar_def, regroupedBlockVar_eq_shiftedVar, Nat.add_sub_cancel, Nat.succ_mul]
      linarith [ih ((Nat.mul_le_mul_right l (Nat.le_succ m)).trans hml),
        shiftedVar_add_le hL2 hassoc q (m * l) l]
  have hsuper := shiftedVar_add_le hL2 hassoc q (m * l) (d - m * l)
  rw [Nat.add_sub_of_le hml] at hsuper
  linarith [shiftedVar_nonneg X P₀ (q + m * l) (d - m * l)]
private lemma pow_four_mul_sqrt_le_shiftedStdDev_rpow_three (q d : ℕ) :
    (d : ℝ) ^ 4 * √(d : ℝ) ≤
      shiftedStdDev dependentNonStatSeq dependentWitnessMeasure q d ^ (2 + (1 : ℝ)) := by
  rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (d : ℝ) ^ 4 * √(d : ℝ)
      = ((d : ℝ) * √(d : ℝ)) ^ 3 := by
          rw [mul_pow, show √(d : ℝ) ^ 3 = √(d : ℝ) ^ 2 * √(d : ℝ) by ring,
            Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    _ ≤ shiftedStdDev dependentNonStatSeq dependentWitnessMeasure q d ^ 3 :=
        pow_le_pow_left₀ (by positivity) (mul_sqrt_le_shiftedStdDev_dependentNonStatSeq q d) 3
private lemma integral_rpow_three_le_of_ae_le {Y : (ℕ → ℝ) → ℝ} {c : ℝ}
    (hmem : MemLp Y (ENNReal.ofReal (2 + 1)) dependentWitnessMeasure)
    (hae : ∀ᵐ ω ∂dependentWitnessMeasure, |Y ω| ≤ c) :
    ∫ ω, |Y ω| ^ (2 + (1 : ℝ)) ∂dependentWitnessMeasure ≤ c ^ 3 := by
  have hp0 : ENNReal.ofReal (2 + (1 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hint : Integrable (fun ω ↦ |Y ω| ^ (2 + (1 : ℝ))) dependentWitnessMeasure := by
    have h0 := hmem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 + 1)] at h0
  have hae3 : ∀ᵐ ω ∂dependentWitnessMeasure, |Y ω| ^ (2 + (1 : ℝ)) ≤ c ^ 3 := by
    filter_upwards [hae] with ω hω
    rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 3
  refine (integral_mono_ae hint (integrable_const _) hae3).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]
private lemma ae_abs_regroupedBlock_dependentNonStatSeq_le (q l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ ω ∂dependentWitnessMeasure,
      |regroupedBlock dependentNonStatSeq q l j ω| ≤ 2 * (l : ℝ) * ((q + j * l : ℕ) : ℝ) := by
  have hall : ∀ᵐ ω ∂dependentWitnessMeasure,
      ∀ k ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l),
        |dependentNonStatSeq k ω| ≤ 2 * (k : ℝ) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ ae_abs_dependentNonStatSeq_le k
  filter_upwards [hall] with ω hω; rw [regroupedBlock_def, shiftedSum_def]
  have hidx := block_right_endpoint q l hj
  have hbound : ∀ k ∈ Finset.Ioc (q + (j - 1) * l) (q + (j - 1) * l + l),
      |dependentNonStatSeq k ω| ≤ 2 * ((q + j * l : ℕ) : ℝ) := fun k hk ↦ by
    linarith [hω k hk,
      show (k : ℝ) ≤ ((q + j * l : ℕ) : ℝ) from Nat.cast_le.mpr (hidx ▸ (Finset.mem_Ioc.mp hk).2)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans_eq ?_)
  rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring
private lemma condH0_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ} (hΔ : Tendsto Δ atTop atTop) :
    CondH0 dependentNonStatSeq dependentWitnessMeasure q Δ (fun n ↦ octicBlockLen (Δ n)) := by
  rw [condH0_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_octicBlockLen_div_zero hΔ)
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (shiftedVar_nonneg _ _ _ _)) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1)] with n hn1
  have hd_le_cube : (Δ n : ℝ) ≤ (Δ n : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hn1) (by omega : 1 ≤ 3)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn1)
    (hd_le_cube.trans (cube_le_shiftedVar_dependentNonStatSeq (q n) (Δ n)))
private lemma condHab_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    CondHab dependentNonStatSeq dependentWitnessMeasure q Δ
      (fun n ↦ octicBlockLen (Δ n)) (fun n ↦ Δ n / octicBlockLen (Δ n)) := by
  rw [condHab_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_octicBlockLen_div_zero hΔ (4 * (K : ℝ) ^ 2))
    (Eventually.of_forall fun _ ↦ div_nonneg (shiftedVar_nonneg _ _ _ _)
      (shiftedVar_nonneg _ _ _ _)) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1), hK] with n hn1 hKn
  let l := octicBlockLen (Δ n); let m := Δ n / l
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  have hmod_le : ((Δ n - m * l : ℕ) : ℝ) ≤ (l : ℝ) :=
    Nat.cast_le.mpr (sub_mul_div_octicBlockLen_eq_mod (Δ n) ▸
      (Nat.mod_lt (Δ n) (octicBlockLen_pos (Δ n))).le)
  have hK_le : ((q n + m * l + (Δ n - m * l) : ℕ) : ℝ) ≤ (K : ℝ) * (Δ n : ℝ) := by
    have hnat : q n + m * l + (Δ n - m * l) ≤ K * Δ n := by
      rw [Nat.add_assoc, Nat.add_sub_of_le (mul_div_octicBlockLen_le (Δ n))]; exact hKn
    exact_mod_cast hnat
  have hnum : shiftedVar dependentNonStatSeq dependentWitnessMeasure
        (q n + m * l) (Δ n - m * l) ≤ 4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2 := by
    calc shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n + m * l) (Δ n - m * l)
        ≤ 4 * ((Δ n - m * l : ℕ) : ℝ) * ((q n + m * l + (Δ n - m * l) : ℕ) : ℝ) ^ 2 :=
          shiftedVar_dependentNonStatSeq_le_four_mul _ _
      _ ≤ 4 * (l : ℝ) * ((K : ℝ) * (Δ n : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2)
            (sq_nonneg _) (by positivity)
      _ = 4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2 := by ring
  calc shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n + m * l) (Δ n - m * l) /
        shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n)
      ≤ (4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2) / (Δ n : ℝ) ^ 3 :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (cube_le_shiftedVar_dependentNonStatSeq (q n) (Δ n))
    _ = 4 * (K : ℝ) ^ 2 * ((octicBlockLen (Δ n) : ℝ) / (Δ n : ℝ)) := by
        dsimp only [l]; field_simp [hd_pos.ne']
private lemma condHa_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    CondHa dependentNonStatSeq dependentWitnessMeasure q Δ
      (fun n ↦ octicBlockLen (Δ n)) (fun n ↦ Δ n / octicBlockLen (Δ n)) := by
  rw [condHa_iff_tendsto_regroupedTotalVar_div
    (Eventually.of_forall fun n ↦ octicBlockLen_pos (Δ n))]
  have herr : Tendsto (fun n ↦ ((K : ℝ) + 1) ^ 2 * (3 * (octicBlockLen (Δ n) : ℝ)⁻¹ +
      4 * ((octicBlockLen (Δ n) : ℝ) / (Δ n : ℝ)))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_mul_octicBlockLen_inv_zero hΔ 3).add
      (tendsto_const_mul_octicBlockLen_div_zero hΔ 4)
    rw [add_zero] at h0; have h1 := h0.const_mul (((K : ℝ) + 1) ^ 2); rwa [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub herr) tendsto_const_nhds ?_ ?_
  · filter_upwards [hΔ (Ici_mem_atTop 1), hK] with n hn1 hKn
    have hd1 : 1 ≤ Δ n := hn1; let l := octicBlockLen (Δ n); let m := Δ n / l
    have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hd1
    have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr (octicBlockLen_pos (Δ n))
    have hvar_ge := cube_le_shiftedVar_dependentNonStatSeq (q n) (Δ n)
    have hvar_pos : 0 < shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) :=
      lt_of_lt_of_le (by positivity) hvar_ge
    have hml_le : m * l ≤ Δ n := mul_div_octicBlockLen_le (Δ n)
    have hK1_le : ((q n + Δ n + 1 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * (Δ n : ℝ) := by
      have hnat : q n + Δ n + 1 ≤ (K + 1) * Δ n := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast hnat
    have hblock_low : ∀ j ∈ Finset.Icc 1 m,
        4 * (∑ k ∈ Finset.Ioc (q n + (j - 1) * l) (q n + j * l), (k : ℝ) ^ 2) -
            3 * (((K : ℝ) + 1) * (Δ n : ℝ)) ^ 2 ≤
          regroupedBlockVar dependentNonStatSeq dependentWitnessMeasure (q n) l j := fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
      have hlow := four_mul_sum_sq_sub_le_shiftedVar_dependentNonStatSeq (q n + (j - 1) * l) l
      rw [regroupedBlockVar_eq_shiftedVar]; rw [block_right_endpoint (q n) l hj1] at hlow
      have hjl_le := Nat.succ_le_succ
        (Nat.add_le_add_left ((Nat.mul_le_mul_right l hj2).trans hml_le) (q n))
      have hbd := pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hjl_le).trans hK1_le) 2
      linarith
    have htot_low : 4 * (∑ k ∈ Finset.Ioc (q n) (q n + m * l), (k : ℝ) ^ 2) -
          3 * (m : ℝ) * (((K : ℝ) + 1) * (Δ n : ℝ)) ^ 2 ≤
        regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m := by
      rw [regroupedTotalVar_def]; have hsum := Finset.sum_le_sum hblock_low
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_sum_block_Ioc, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum; linarith
    have hrem_up : 4 * (∑ k ∈ Finset.Ioc (q n + m * l) (q n + Δ n), (k : ℝ) ^ 2) ≤
        4 * (l : ℝ) * (((K : ℝ) + 1) * (Δ n : ℝ)) ^ 2 := by
      have hcard : (Finset.Ioc (q n + m * l) (q n + Δ n)).card ≤ l := by
        rw [Nat.card_Ioc, Nat.add_sub_add_left, sub_mul_div_octicBlockLen_eq_mod]
        exact (Nat.mod_lt (Δ n) (octicBlockLen_pos (Δ n))).le
      have hs := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ioc (q n + m * l) (q n + Δ n)) ↦
        pow_le_pow_left₀ (Nat.cast_nonneg k)
          ((Nat.cast_le.mpr ((Finset.mem_Ioc.mp hk).2.trans (Nat.le_succ _))).trans hK1_le) 2
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      nlinarith [Nat.cast_le (α := ℝ).mpr hcard, sq_nonneg (((K : ℝ) + 1) * (Δ n : ℝ))]
    have hunion := (Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right (q n) (m * l))
      (Nat.add_le_add_left hml_le (q n))).symm
    have hsplit_sum : 4 * (∑ k ∈ Finset.Ioc (q n) (q n + Δ n), (k : ℝ) ^ 2) =
        4 * (∑ k ∈ Finset.Ioc (q n) (q n + m * l), (k : ℝ) ^ 2) +
          4 * (∑ k ∈ Finset.Ioc (q n + m * l) (q n + Δ n), (k : ℝ) ^ 2) := by
      rw [hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]; ring
    have hvar_up := shiftedVar_dependentNonStatSeq_le_four_mul_sum_sq (q n) (Δ n)
    have hdiff_le : shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) -
          regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m ≤
        (3 * (m : ℝ) + 4 * (l : ℝ)) * (((K : ℝ) + 1) * (Δ n : ℝ)) ^ 2 := by linarith
    have hm_le : (m : ℝ) ≤ (Δ n : ℝ) * (l : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ hl_pos]; exact_mod_cast hml_le
    have hquot_diff := ((div_le_div₀ (by positivity) hdiff_le (by positivity) hvar_ge).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (((K : ℝ) + 1) * (Δ n : ℝ))))
        (by positivity))).trans_eq
      (by field_simp [hd_pos.ne', hl_pos.ne'] :
        ((3 * ((Δ n : ℝ) * (l : ℝ)⁻¹) + 4 * (l : ℝ)) * (((K : ℝ) + 1) * (Δ n : ℝ)) ^ 2) /
          (Δ n : ℝ) ^ 3 = ((K : ℝ) + 1) ^ 2 * (3 * (l : ℝ)⁻¹ + 4 * ((l : ℝ) / (Δ n : ℝ))))
    have hident : 1 - (shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) -
          regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m) /
            shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) =
        regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m /
          shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) := by
      field_simp [hvar_pos.ne']; ring
    linarith
  · filter_upwards [hΔ (Ici_mem_atTop 1)] with n hn1
    exact (div_le_one (shiftedVar_dependentNonStatSeq_pos (q n) hn1)).mpr
      (regroupedTotalVar_le_shiftedVar isL2Seq_dependentNonStatSeq
        isAssociatedSeq_dependentNonStatSeq (q n) (octicBlockLen (Δ n))
        (Δ n / octicBlockLen (Δ n)) (mul_div_octicBlockLen_le (Δ n)))
private lemma condHb_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    CondHb dependentNonStatSeq dependentWitnessMeasure q Δ
      (fun n ↦ octicBlockLen (Δ n)) (fun n ↦ Δ n / octicBlockLen (Δ n)) := by
  rw [condHb_iff_fold_regroupedBlockVar (Eventually.of_forall fun n ↦ octicBlockLen_pos (Δ n))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_octicBlockLen_div_zero hΔ (4 * (K : ℝ) ^ 2))
    (Eventually.of_forall fun _ ↦ fold_max_zero_nonneg _ _) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1), hK] with n hn1 hKn
  let l := octicBlockLen (Δ n); let m := Δ n / l
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  refine fold_max_zero_le _ (by positivity) fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
  have hjl_K : ((q n + j * l : ℕ) : ℝ) ≤ (K : ℝ) * (Δ n : ℝ) := by
    exact_mod_cast (Nat.add_le_add_left
      ((Nat.mul_le_mul_right l hj2).trans (mul_div_octicBlockLen_le (Δ n))) (q n)).trans hKn
  have hnum : regroupedBlockVar dependentNonStatSeq dependentWitnessMeasure (q n) l j ≤
      4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2 := by
    rw [regroupedBlockVar_eq_shiftedVar]
    calc shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n + (j - 1) * l) l
        ≤ 4 * (l : ℝ) * ((q n + (j - 1) * l + l : ℕ) : ℝ) ^ 2 :=
          shiftedVar_dependentNonStatSeq_le_four_mul _ _
      _ ≤ 4 * (l : ℝ) * ((K : ℝ) * (Δ n : ℝ)) ^ 2 := by
          rw [block_right_endpoint (q n) l hj1]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hjl_K 2) (by positivity)
      _ = 4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2 := by ring
  calc regroupedBlockVar dependentNonStatSeq dependentWitnessMeasure (q n) l j /
        shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n)
      ≤ (4 * (K : ℝ) ^ 2 * (l : ℝ) * (Δ n : ℝ) ^ 2) / (Δ n : ℝ) ^ 3 :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (cube_le_shiftedVar_dependentNonStatSeq (q n) (Δ n))
    _ = 4 * (K : ℝ) ^ 2 * ((octicBlockLen (Δ n) : ℝ) / (Δ n : ℝ)) := by
        dsimp only [l]; field_simp [hd_pos.ne']
private lemma condHc_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    CondHc dependentNonStatSeq dependentWitnessMeasure q Δ
      (fun n ↦ octicBlockLen (Δ n)) (fun n ↦ Δ n / octicBlockLen (Δ n)) 1 := by
  rw [condHc_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_octicBlockLen_inv_zero hΔ (8 * (K : ℝ) ^ 3))
    (Eventually.of_forall fun _ ↦ mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg (shiftedStdDev_nonneg _ _ _ _) _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [hΔ (Ici_mem_atTop 1), hK] with n hn1 hKn
  let l := octicBlockLen (Δ n); let m := Δ n / l
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr (octicBlockLen_pos (Δ n))
  have hsqrt_pos : 0 < √(Δ n : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hml_le : m * l ≤ Δ n := mul_div_octicBlockLen_le (Δ n)
  have hterm_le : ∀ j ∈ Finset.Icc 1 m,
      ∫ ω, |regroupedBlock dependentNonStatSeq (q n) l j ω| ^ (2 + (1 : ℝ))
        ∂dependentWitnessMeasure ≤ (2 * (K : ℝ) * (l : ℝ) * (Δ n : ℝ)) ^ 3 := fun j hj ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
    have hjl_K : ((q n + j * l : ℕ) : ℝ) ≤ (K : ℝ) * (Δ n : ℝ) := by
      exact_mod_cast
        (Nat.add_le_add_left ((Nat.mul_le_mul_right l hj2).trans hml_le) (q n)).trans hKn
    have hmem_block : MemLp (regroupedBlock dependentNonStatSeq (q n) l j)
        (ENNReal.ofReal (2 + 1)) dependentWitnessMeasure := by
      change MemLp (fun ω ↦ ∑ k ∈ Finset.Ioc (q n + (j - 1) * l) (q n + (j - 1) * l + l),
        dependentNonStatSeq k ω) _ _
      exact memLp_finsetSum _ fun k _ ↦ memLp_dependentNonStatSeq _ k
    refine integral_rpow_three_le_of_ae_le hmem_block ?_
    filter_upwards [ae_abs_regroupedBlock_dependentNonStatSeq_le (q n) l hj1] with ω hω
    calc |regroupedBlock dependentNonStatSeq (q n) l j ω|
        ≤ 2 * (l : ℝ) * ((q n + j * l : ℕ) : ℝ) := hω
      _ ≤ 2 * (l : ℝ) * ((K : ℝ) * (Δ n : ℝ)) :=
          mul_le_mul_of_nonneg_left hjl_K (by positivity)
      _ = 2 * (K : ℝ) * (l : ℝ) * (Δ n : ℝ) := by ring
  have hsum_le : ∑ j ∈ Finset.Icc 1 m,
        ∫ ω, |regroupedBlock dependentNonStatSeq (q n) l j ω| ^ (2 + (1 : ℝ))
          ∂dependentWitnessMeasure ≤ 8 * (K : ℝ) ^ 3 * (l : ℝ) ^ 2 * (Δ n : ℝ) ^ 4 := by
    have hs := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hs
    have hml_cast : (m : ℝ) * (l : ℝ) ≤ (Δ n : ℝ) := by exact_mod_cast hml_le
    calc ∑ j ∈ Finset.Icc 1 m,
          ∫ ω, |regroupedBlock dependentNonStatSeq (q n) l j ω| ^ (2 + (1 : ℝ))
            ∂dependentWitnessMeasure
        ≤ (m : ℝ) * (2 * (K : ℝ) * (l : ℝ) * (Δ n : ℝ)) ^ 3 := hs
      _ = 8 * (K : ℝ) ^ 3 * ((m : ℝ) * (l : ℝ)) * (l : ℝ) ^ 2 * (Δ n : ℝ) ^ 3 := by ring
      _ ≤ 8 * (K : ℝ) ^ 3 * (Δ n : ℝ) * (l : ℝ) ^ 2 * (Δ n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hml_cast (by positivity)) (sq_nonneg _)) (by positivity)
      _ = 8 * (K : ℝ) ^ 3 * (l : ℝ) ^ 2 * (Δ n : ℝ) ^ 4 := by ring
  calc (shiftedStdDev dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) ^
          (2 + (1 : ℝ)))⁻¹ *
        ∑ j ∈ Finset.Icc 1 m,
          ∫ ω, |regroupedBlock dependentNonStatSeq (q n) l j ω| ^ (2 + (1 : ℝ))
            ∂dependentWitnessMeasure
      ≤ ((Δ n : ℝ) ^ 4 * √(Δ n : ℝ))⁻¹ * (8 * (K : ℝ) ^ 3 * (l : ℝ) ^ 2 * (Δ n : ℝ) ^ 4) :=
        mul_le_mul (inv_anti₀ (by positivity)
          (pow_four_mul_sqrt_le_shiftedStdDev_rpow_three (q n) (Δ n))) hsum_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (by positivity)
    _ = 8 * (K : ℝ) ^ 3 * ((l : ℝ) ^ 2 / √(Δ n : ℝ)) := by field_simp [hd_pos.ne', hsqrt_pos.ne']
    _ ≤ 8 * (K : ℝ) ^ 3 * ((l : ℝ) ^ 2 / (l : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (cube_octicBlockLen_le_real_sqrt hn1)) (by positivity)
    _ = 8 * (K : ℝ) ^ 3 * (octicBlockLen (Δ n) : ℝ)⁻¹ := by dsimp only [l]; field_simp [hl_pos.ne']
private lemma isRegroupedLindeberg_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    IsRegroupedLindeberg dependentNonStatSeq dependentWitnessMeasure q Δ
      (fun n ↦ octicBlockLen (Δ n)) (fun n ↦ Δ n / octicBlockLen (Δ n)) := by
  rw [isRegroupedLindeberg_iff]; intro ε hε; refine tendsto_const_nhds.congr' ?_
  have hHa := (condHa_iff_tendsto_regroupedTotalVar_div
    (Eventually.of_forall fun n ↦ octicBlockLen_pos (Δ n))).mp
    (condHa_dependentNonStatSeq_of_window hΔ hK)
  have hl_tend : Tendsto (fun n ↦ (octicBlockLen (Δ n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_octicBlockLen_atTop hΔ)
  filter_upwards [hΔ (Ici_mem_atTop 1), hK, hHa (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)),
    hl_tend (Ioi_mem_atTop (4 * ((K : ℝ) + 1) / ε))] with n hn1 hKn hvar_rat hln
  symm; let l := octicBlockLen (Δ n); let m := Δ n / l
  suffices hsum0 : ∑ j ∈ Finset.Icc 1 m,
      ∫ ω in {ω | ε * regroupedTotalStdDev dependentNonStatSeq dependentWitnessMeasure (q n) l m ≤
        |regroupedBlock dependentNonStatSeq (q n) l j ω|},
        |regroupedBlock dependentNonStatSeq (q n) l j ω| ^ 2 ∂dependentWitnessMeasure = 0 by
    rw [hsum0, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
  have hd_pos : 0 < (Δ n : ℝ) := Nat.cast_pos.mpr hn1
  have hjl_K : ((q n + j * l : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * (Δ n : ℝ) := by
    have hnat := (Nat.add_le_add_left
      ((Nat.mul_le_mul_right l hj2).trans (mul_div_octicBlockLen_le (Δ n))) (q n)).trans hKn
    have hc : ((q n + j * l : ℕ) : ℝ) ≤ (K : ℝ) * (Δ n : ℝ) := by exact_mod_cast hnat
    linarith
  have hrat_gt : (1 / 4 : ℝ) <
      regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m /
        shiftedVar dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n) := hvar_rat
  have hτ_ge : ((1 / 2 : ℝ) * (Δ n : ℝ) * √(Δ n : ℝ)) ^ 2 ≤
      regroupedTotalVar dependentNonStatSeq dependentWitnessMeasure (q n) l m := by
    have h1 := (lt_div_iff₀ (shiftedVar_dependentNonStatSeq_pos (q n) hn1)).mp hrat_gt
    have h2 := cube_le_shiftedVar_dependentNonStatSeq (q n) (Δ n)
    have hsq : ((1 / 2 : ℝ) * (Δ n : ℝ) * √(Δ n : ℝ)) ^ 2 = (1 / 4 : ℝ) * (Δ n : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
    linarith
  have hstd_ge : (1 / 2 : ℝ) * (Δ n : ℝ) * (l : ℝ) ^ 2 ≤
      regroupedTotalStdDev dependentNonStatSeq dependentWitnessMeasure (q n) l m := by
    rw [regroupedTotalStdDev_def]
    exact (mul_le_mul_of_nonneg_left (sq_octicBlockLen_le_real_sqrt hn1)
      (by positivity)).trans (Real.le_sqrt_of_sq_le hτ_ge)
  have hgt : 4 * ((K : ℝ) + 1) / ε < (l : ℝ) := hln
  have hl_gt : 4 * ((K : ℝ) + 1) < ε * (l : ℝ) := by linarith [(div_lt_iff₀ hε).mp hgt]
  have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr (octicBlockLen_pos (Δ n))
  have hthresh : 2 * (l : ℝ) * ((q n + j * l : ℕ) : ℝ) <
      ε * regroupedTotalStdDev dependentNonStatSeq dependentWitnessMeasure (q n) l m := by
    have hstep1 : 2 * (l : ℝ) * ((q n + j * l : ℕ) : ℝ) ≤
        2 * ((K : ℝ) + 1) * (l : ℝ) * (Δ n : ℝ) :=
      (mul_le_mul_of_nonneg_left hjl_K (by positivity)).trans_eq (by ring)
    have hstep2 : 2 * ((K : ℝ) + 1) * (l : ℝ) * (Δ n : ℝ) <
        ε * ((1 / 2 : ℝ) * (Δ n : ℝ) * (l : ℝ) ^ 2) := by
      linarith [mul_lt_mul_of_pos_right hl_gt (mul_pos hl_pos hd_pos)]
    exact hstep1.trans_lt (hstep2.trans_le (mul_le_mul_of_nonneg_left hstd_ge hε.le))
  have hsub : {ω | ε * regroupedTotalStdDev dependentNonStatSeq dependentWitnessMeasure (q n) l m ≤
        |regroupedBlock dependentNonStatSeq (q n) l j ω|} ⊆
      {ω | ¬ |regroupedBlock dependentNonStatSeq (q n) l j ω| ≤
        2 * (l : ℝ) * ((q n + j * l : ℕ) : ℝ)} :=
    fun ω (hω : _ ≤ _) (hle : _ ≤ _) ↦ by linarith
  exact setIntegral_measure_zero _ (measure_mono_null hsub
    (ae_iff.mp (ae_abs_regroupedBlock_dependentNonStatSeq_le (q n) l hj1)))
private lemma tendstoInDistribution_shiftedSum_dependentNonStatSeq_of_window {q Δ : ℕ → ℕ}
    (hΔ : Tendsto Δ atTop atTop) {K : ℕ} (hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ shiftedSum dependentNonStatSeq (q n) (Δ n) ω /
        shiftedStdDev dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n))
      atTop id (fun _ ↦ dependentWitnessMeasure) (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_shiftedSum_of_assoc_lyapunov zero_lt_one
    (fun k _ ↦ memLp_dependentNonStatSeq (ENNReal.ofReal (2 + 1)) k)
    isCenteredSeq_dependentNonStatSeq isAssociatedSeq_dependentNonStatSeq
    (isWindowBlockDecomp_octicBlockLen hΔ) (condHa_dependentNonStatSeq_of_window hΔ hK)
    (condHab_dependentNonStatSeq_of_window hΔ hK) (condHc_dependentNonStatSeq_of_window hΔ hK)

private lemma eventually_moving_id_le : ∀ᶠ n : ℕ in atTop, id n + id n ≤ 2 * id n :=
  Eventually.of_forall fun n ↦ by simp [two_mul]

/-- Along moving shift `p(n) = n` and `octicBlockLen`, `dependentNonStatSeq` satisfies `CondH0`. -/
theorem condH0_dependentNonStatSeq_moving :
    CondH0 dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen :=
  condH0_dependentNonStatSeq_of_window tendsto_id
/-- Along moving shift `p(n) = n` and `octicBlockLen`, `dependentNonStatSeq` satisfies `CondHa`. -/
theorem condHa_dependentNonStatSeq_moving :
    CondHa dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen
      (fun n ↦ n / octicBlockLen n) :=
  condHa_dependentNonStatSeq_of_window tendsto_id eventually_moving_id_le
/-- Along moving shift `p(n) = n` and `octicBlockLen`, `dependentNonStatSeq` satisfies `CondHab`. -/
theorem condHab_dependentNonStatSeq_moving :
    CondHab dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen
      (fun n ↦ n / octicBlockLen n) :=
  condHab_dependentNonStatSeq_of_window tendsto_id eventually_moving_id_le
/-- Along moving shift `p(n) = n` and `octicBlockLen`, `dependentNonStatSeq` satisfies `CondHb`. -/
theorem condHb_dependentNonStatSeq_moving :
    CondHb dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen
      (fun n ↦ n / octicBlockLen n) :=
  condHb_dependentNonStatSeq_of_window tendsto_id eventually_moving_id_le
/-- Along moving shift `p(n) = n` and `octicBlockLen`, `dependentNonStatSeq` satisfies `CondHc`. -/
theorem condHc_dependentNonStatSeq_moving :
    CondHc dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen
      (fun n ↦ n / octicBlockLen n) 1 :=
  condHc_dependentNonStatSeq_of_window tendsto_id eventually_moving_id_le
/-- Along moving shift `p(n) = n`, `dependentNonStatSeq` satisfies `IsRegroupedLindeberg`. -/
theorem isRegroupedLindeberg_dependentNonStatSeq_moving :
    IsRegroupedLindeberg dependentNonStatSeq dependentWitnessMeasure id id octicBlockLen
      (fun n ↦ n / octicBlockLen n) :=
  isRegroupedLindeberg_dependentNonStatSeq_of_window tendsto_id eventually_moving_id_le

/-- Along moving shift `p(n) = n` and `octicBlockLen`, `simpleVarBound` tends to `0` (`ε > 0`). -/
theorem tendsto_simpleVarBound_dependentNonStatSeq_moving {ε : ℝ} (hε : 0 < ε) :
    Tendsto (simpleVarBound dependentNonStatSeq dependentWitnessMeasure id octicBlockLen ε)
      atTop (𝓝 0) := by
  have hrhs : Tendsto (fun n : ℕ ↦ (8 / ε ^ 2) * ((octicBlockLen n : ℝ) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_sq_octicBlockLen_div_zero tendsto_id).const_mul (8 / ε ^ 2)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun n ↦ by
      rw [simpleVarBound_def]; exact mul_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (movingVar_nonneg _ _ _ _))) (fold_max_zero_nonneg _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hfold_le : (Finset.Ioc (id n) (id n + n)).fold max 0
        (fun j ↦ termSecondMoment dependentNonStatSeq dependentWitnessMeasure j) ≤
      8 * (n : ℝ) ^ 2 := by
    refine fold_max_zero_le _ (by positivity) fun j hj ↦ ?_
    rw [termSecondMoment_dependentNonStatSeq]
    have hj_le : (j : ℝ) ≤ 2 * (n : ℝ) := by
      have hj2 := (Finset.mem_Ioc.mp hj).2; rw [id_eq, ← two_mul] at hj2; exact_mod_cast hj2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2)
      zero_le_two).trans_eq (by ring : 2 * (2 * (n : ℝ)) ^ 2 = 8 * (n : ℝ) ^ 2)
  have hvar_ge : (n : ℝ) ^ 3 ≤ movingVar dependentNonStatSeq dependentWitnessMeasure id n := by
    rw [movingVar_eq_shiftedVar]; exact cube_le_shiftedVar_dependentNonStatSeq n n
  rw [simpleVarBound_def]
  exact (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hvar_ge hε2_pos.le)) hfold_le (fold_max_zero_nonneg _ _)
    (by positivity)).trans_eq (by field_simp [hε2_pos.ne', hn_pos.ne'] :
      ((octicBlockLen n : ℝ) ^ 2 / (ε ^ 2 * (n : ℝ) ^ 3)) * (8 * (n : ℝ) ^ 2) =
        (8 / ε ^ 2) * ((octicBlockLen n : ℝ) ^ 2 / (n : ℝ)))

/-- Along moving shift `p(n) = n`, `simpleAssocLyapunovRatio` at order `δ = 1` tends to `0`. -/
theorem tendsto_simpleAssocLyapunovRatio_dependentNonStatSeq_moving :
    Tendsto (simpleAssocLyapunovRatio dependentNonStatSeq dependentWitnessMeasure id
      octicBlockLen 1) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_octicBlockLen_inv_zero tendsto_id 64) (Eventually.of_forall fun n ↦ by
      rw [simpleAssocLyapunovRatio_def]; exact mul_nonneg
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (movingStdDev_nonneg _ _ _ _) _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hl_pos : 0 < (octicBlockLen n : ℝ) := Nat.cast_pos.mpr (octicBlockLen_pos n)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow2 : (octicBlockLen n : ℝ) ^ (1 + (1 : ℝ)) = (octicBlockLen n : ℝ) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hterm_le : ∀ j ∈ Finset.Ioc (id n) (id n + n),
      ∫ ω, |dependentNonStatSeq j ω| ^ (2 + (1 : ℝ)) ∂dependentWitnessMeasure ≤
        (4 * (n : ℝ)) ^ 3 := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ 2 * (n : ℝ) := by
      have hj2 := (Finset.mem_Ioc.mp hj).2; rw [id_eq, ← two_mul] at hj2; exact_mod_cast hj2
    refine integral_rpow_three_le_of_ae_le (memLp_dependentNonStatSeq _ j) ?_
    filter_upwards [ae_abs_dependentNonStatSeq_le j] with ω hω; linarith
  have hsum_le : ∑ j ∈ Finset.Ioc (id n) (id n + n),
        ∫ ω, |dependentNonStatSeq j ω| ^ (2 + (1 : ℝ)) ∂dependentWitnessMeasure ≤
      64 * (n : ℝ) ^ 4 := by
    have hs := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul] at hs
    exact hs.trans_eq (by ring)
  rw [simpleAssocLyapunovRatio_def, hrpow2, movingStdDev_eq_shiftedStdDev]
  calc ((octicBlockLen n : ℝ) ^ 2 /
          shiftedStdDev dependentNonStatSeq dependentWitnessMeasure n n ^ (2 + (1 : ℝ))) *
        ∑ j ∈ Finset.Ioc (id n) (id n + n),
          ∫ ω, |dependentNonStatSeq j ω| ^ (2 + (1 : ℝ)) ∂dependentWitnessMeasure
      ≤ ((octicBlockLen n : ℝ) ^ 2 / ((n : ℝ) ^ 4 * √(n : ℝ))) * (64 * (n : ℝ) ^ 4) :=
        mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_four_mul_sqrt_le_shiftedStdDev_rpow_three n n)) hsum_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (by positivity)
    _ = 64 * ((octicBlockLen n : ℝ) ^ 2 / √(n : ℝ)) := by field_simp [hn_pos.ne', hsqrt_pos.ne']
    _ ≤ 64 * ((octicBlockLen n : ℝ) ^ 2 / (octicBlockLen n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (cube_octicBlockLen_le_real_sqrt hn1)) (by positivity)
    _ = 64 * (octicBlockLen n : ℝ)⁻¹ := by field_simp [hl_pos.ne']

/-- Along moving shift `p(n) = n` and `octicBlockLen`, the scaled unregrouped associated Lindeberg
ratio `simpleAssocLindebergRatio ... (ε / (2 * octicBlockLen n)) n` tends to `0` (`ε > 0`). -/
theorem tendsto_simpleAssocLindebergRatio_dependentNonStatSeq_moving {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ simpleAssocLindebergRatio dependentNonStatSeq dependentWitnessMeasure id
      octicBlockLen (ε / (2 * (octicBlockLen n : ℝ))) n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hl_tend : Tendsto (fun n : ℕ ↦ (octicBlockLen n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_octicBlockLen_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 1, hl_tend (Ioi_mem_atTop (8 / ε))] with n hn1 hln
  symm; rw [simpleAssocLindebergRatio_def]
  suffices hsum0 : ∑ j ∈ Finset.Ioc (id n) (id n + n),
      ∫ ω in {ω | ε / (2 * (octicBlockLen n : ℝ)) *
        movingStdDev dependentNonStatSeq dependentWitnessMeasure id n <
          |dependentNonStatSeq j ω|},
        (dependentNonStatSeq j ω) ^ 2 ∂dependentWitnessMeasure = 0 by rw [hsum0, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hl_pos : 0 < (octicBlockLen n : ℝ) := Nat.cast_pos.mpr (octicBlockLen_pos n)
  have hj_le : (j : ℝ) ≤ 2 * (n : ℝ) := by
    have hj2 := (Finset.mem_Ioc.mp hj).2; rw [id_eq, ← two_mul] at hj2; exact_mod_cast hj2
  have hstd_ge : (n : ℝ) * (octicBlockLen n : ℝ) ^ 2 ≤
      movingStdDev dependentNonStatSeq dependentWitnessMeasure id n := by
    rw [movingStdDev_eq_shiftedStdDev]
    exact (mul_le_mul_of_nonneg_left (sq_octicBlockLen_le_real_sqrt hn1) hn_pos.le).trans
      (mul_sqrt_le_shiftedStdDev_dependentNonStatSeq n n)
  have hgt : 8 / ε < (octicBlockLen n : ℝ) := hln
  have h8 : 8 < ε * (octicBlockLen n : ℝ) := by linarith [(div_lt_iff₀ hε).mp hgt]
  have hthresh : 2 * (j : ℝ) ≤ ε / (2 * (octicBlockLen n : ℝ)) *
      movingStdDev dependentNonStatSeq dependentWitnessMeasure id n := by
    have h4 := mul_lt_mul_of_pos_right h8 hn_pos
    have hscale : (ε / 2) * (n : ℝ) * (octicBlockLen n : ℝ) =
        (ε / (2 * (octicBlockLen n : ℝ))) * ((n : ℝ) * (octicBlockLen n : ℝ) ^ 2) := by
      field_simp [hl_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hstd_ge
      (by positivity : 0 ≤ ε / (2 * (octicBlockLen n : ℝ)))]
  have hsub : {ω | ε / (2 * (octicBlockLen n : ℝ)) *
        movingStdDev dependentNonStatSeq dependentWitnessMeasure id n <
          |dependentNonStatSeq j ω|} ⊆
      {ω | ¬ |dependentNonStatSeq j ω| ≤ 2 * (j : ℝ)} :=
    fun ω (hω : _ < _) (hle : _ ≤ _) ↦ by linarith
  exact setIntegral_measure_zero _ (measure_mono_null hsub
    (ae_iff.mp (ae_abs_dependentNonStatSeq_le j)))

/-- Along moving shift `p(n) = n`, `movingSum dependentNonStatSeq id n / movingStdDev` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingSum_dependentNonStatSeq_moving :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ movingSum dependentNonStatSeq id n ω /
        movingStdDev dependentNonStatSeq dependentWitnessMeasure id n)
      atTop id (fun _ ↦ dependentWitnessMeasure) (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_movingSum_of_simpleAssocLyapunovRatio zero_lt_one
    (fun k _ ↦ memLp_dependentNonStatSeq (ENNReal.ofReal (2 + 1)) k)
    isCenteredSeq_dependentNonStatSeq isAssociatedSeq_dependentNonStatSeq
    isBlockDecomp_octicBlockLen condHa_dependentNonStatSeq_moving
    condHab_dependentNonStatSeq_moving tendsto_simpleAssocLyapunovRatio_dependentNonStatSeq_moving

/-- On every subinterval `0 ≤ s < t ≤ 1`, the window `q(n) = ⌊n s⌋₊`, `Δ(n) = ⌊n t⌋₊ - ⌊n s⌋₊` with
`l(n) = octicBlockLen (Δ(n))` satisfies all window-block, regrouped-Lindeberg, and CLT bounds. -/
theorem window_conditions_dependentNonStatSeq_of_Icc {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    s ^ 3 < t ^ 3 ∧
    let q : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s⌋₊
    let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
    let l : ℕ → ℕ := fun n ↦ octicBlockLen (Δ n)
    let m : ℕ → ℕ := fun n ↦ Δ n / l n; let r : ℕ → ℕ := fun n ↦ Δ n % l n
    IsWindowBlockDecomp Δ l m r ∧ CondH0 dependentNonStatSeq dependentWitnessMeasure q Δ l ∧
      CondHa dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
      CondHab dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
      CondHb dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
      CondHc dependentNonStatSeq dependentWitnessMeasure q Δ l m 1 ∧
      IsRegroupedLindeberg dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
      MeasureTheory.TendstoInDistribution
        (fun n ω ↦ shiftedSum dependentNonStatSeq (q n) (Δ n) ω /
          shiftedStdDev dependentNonStatSeq dependentWitnessMeasure (q n) (Δ n))
        atTop id (fun _ ↦ dependentWitnessMeasure) (ProbabilityTheory.gaussianReal 0 1) := by
  have hcube : s ^ 3 < t ^ 3 := pow_lt_pow_left₀ hst hs (by omega : 3 ≠ 0)
  let q : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s⌋₊
  let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
  have hlin := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hst)
  have hΔ : Tendsto Δ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlin ((M : ℝ) + 1); refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (M : ℝ) + 1 ≤ (n : ℝ) * t - (n : ℝ) * s := by linarith [hN n hn]
    have hcast : ((⌊(n : ℝ) * s⌋₊ + M : ℕ) : ℝ) < (⌊(n : ℝ) * t⌋₊ : ℝ) := by
      push_cast; linarith [Nat.sub_one_lt_floor ((n : ℝ) * t),
        Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * s)]
    have hnat := Nat.cast_lt.mp hcast; dsimp only [Δ]; omega
  let K : ℕ := ⌈2 / (t - s)⌉₊ + 1
  have hK : ∀ᶠ n in atTop, q n + Δ n ≤ K * Δ n := by
    filter_upwards [hlin (Ici_mem_atTop 2)] with n hn
    have hn2 : 2 ≤ (n : ℝ) * (t - s) := hn
    have hle_st := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst.le (Nat.cast_nonneg n))
    have hle_t1 : ⌊(n : ℝ) * t⌋₊ ≤ n := by
      simpa using Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    have hqΔ : q n + Δ n = ⌊(n : ℝ) * t⌋₊ := Nat.add_sub_of_le hle_st
    have hΔ_low : (1 / 2 : ℝ) * ((n : ℝ) * (t - s)) ≤ (Δ n : ℝ) := by
      have hsub_r : (Δ n : ℝ) = (⌊(n : ℝ) * t⌋₊ : ℝ) - (⌊(n : ℝ) * s⌋₊ : ℝ) := Nat.cast_sub hle_st
      linarith [Nat.sub_one_lt_floor ((n : ℝ) * t), Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * s)]
    have hK_ge : 2 / (t - s) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 / (t - s))]
    have hts_pos : 0 < t - s := sub_pos.mpr hst
    have hn_le : (n : ℝ) ≤ (K : ℝ) * (Δ n : ℝ) :=
      (by field_simp [hts_pos.ne'] :
        (n : ℝ) = (2 / (t - s)) * ((1 / 2 : ℝ) * ((n : ℝ) * (t - s)))).trans_le
        (mul_le_mul hK_ge hΔ_low (by positivity) (Nat.cast_nonneg K))
    have hqΔ_cast : ((q n + Δ n : ℕ) : ℝ) ≤ ((K * Δ n : ℕ) : ℝ) := by
      have h1 : ((q n + Δ n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hqΔ ▸ hle_t1)
      push_cast at h1 ⊢; exact h1.trans hn_le
    exact Nat.cast_le.mp hqΔ_cast
  exact ⟨hcube, isWindowBlockDecomp_octicBlockLen hΔ, condH0_dependentNonStatSeq_of_window hΔ,
    condHa_dependentNonStatSeq_of_window hΔ hK, condHab_dependentNonStatSeq_of_window hΔ hK,
    condHb_dependentNonStatSeq_of_window hΔ hK, condHc_dependentNonStatSeq_of_window hΔ hK,
    isRegroupedLindeberg_dependentNonStatSeq_of_window hΔ hK,
    tendstoInDistribution_shiftedSum_dependentNonStatSeq_of_window hΔ hK⟩

/-! ### 6. Flagship joint non-vacuity theorems -/

/-- **Flagship joint non-vacuity witness**: `dependentNonStatSeq` on `dependentWitnessMeasure` is
centered, in `Lp` of all orders, positively associated, genuinely dependent (`cov[X_1, X_2] = 2`),
genuinely non-stationary, has cubic `HasTwoIntervalVarProfile`, and satisfies all regrouped and
unregrouped moving-sum and interval-window hypotheses of `arXiv:2108.10906v1`. -/
theorem dependent_nonstationary_associated_joint_witness :
    Nontrivial (ℕ → ℝ) ∧ IsCenteredSeq dependentNonStatSeq dependentWitnessMeasure ∧
    IsL2Seq dependentNonStatSeq dependentWitnessMeasure ∧
    (∀ p : ℝ, 0 ≤ p → ∀ k, 1 ≤ k →
      MemLp (dependentNonStatSeq k) (ENNReal.ofReal p) dependentWitnessMeasure) ∧
    IsAssociatedSeq dependentNonStatSeq dependentWitnessMeasure ∧
    cov[dependentNonStatSeq 1, dependentNonStatSeq 2; dependentWitnessMeasure] = 2 ∧
    ¬ ProbabilityTheory.IndepFun (dependentNonStatSeq 1) (dependentNonStatSeq 2)
      dependentWitnessMeasure ∧ ¬ IsIndepSeq dependentNonStatSeq dependentWitnessMeasure ∧
    (∀ k, 1 ≤ k →
      termSecondMoment dependentNonStatSeq dependentWitnessMeasure k = 2 * (k : ℝ) ^ 2) ∧
    termSecondMoment dependentNonStatSeq dependentWitnessMeasure 1 ≠
      termSecondMoment dependentNonStatSeq dependentWitnessMeasure 2 ∧
    (∀ᶠ n in atTop, 0 < partialStdDev dependentNonStatSeq dependentWitnessMeasure n) ∧
    HasTwoIntervalVarProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3) ∧
    ((1 / 2 : ℝ) ^ 3 ≠ 1 / 2) ∧
    (let p : ℕ → ℕ := fun n ↦ n; let l : ℕ → ℕ := octicBlockLen
     let m : ℕ → ℕ := fun n ↦ n / octicBlockLen n; let r : ℕ → ℕ := fun n ↦ n % octicBlockLen n
     (∀ n, 1 ≤ n → p n ≠ 0) ∧ IsBlockDecomp l m r ∧
     CondH0 dependentNonStatSeq dependentWitnessMeasure p id l ∧
     CondHa dependentNonStatSeq dependentWitnessMeasure p id l m ∧
     CondHab dependentNonStatSeq dependentWitnessMeasure p id l m ∧
     CondHb dependentNonStatSeq dependentWitnessMeasure p id l m ∧
     CondHc dependentNonStatSeq dependentWitnessMeasure p id l m 1 ∧
     IsRegroupedLindeberg dependentNonStatSeq dependentWitnessMeasure p id l m ∧
     (∀ ε > 0, Tendsto
       (simpleVarBound dependentNonStatSeq dependentWitnessMeasure p l ε) atTop (𝓝 0)) ∧
     Tendsto (simpleAssocLyapunovRatio dependentNonStatSeq dependentWitnessMeasure p l 1)
       atTop (𝓝 0) ∧
     (∀ ε > 0, Tendsto (fun n ↦ simpleAssocLindebergRatio dependentNonStatSeq
       dependentWitnessMeasure p l (ε / (2 * (l n : ℝ))) n) atTop (𝓝 0)) ∧
     MeasureTheory.TendstoInDistribution
       (fun n ω ↦ movingSum dependentNonStatSeq p n ω /
         movingStdDev dependentNonStatSeq dependentWitnessMeasure p n)
       atTop id (fun _ ↦ dependentWitnessMeasure) (ProbabilityTheory.gaussianReal 0 1)) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 →
      s ^ 3 < t ^ 3 ∧
      let q : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s⌋₊
      let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      let l : ℕ → ℕ := fun n ↦ octicBlockLen (Δ n); let m : ℕ → ℕ := fun n ↦ Δ n / l n
      let r : ℕ → ℕ := fun n ↦ Δ n % l n
      IsWindowBlockDecomp Δ l m r ∧ CondH0 dependentNonStatSeq dependentWitnessMeasure q Δ l ∧
        CondHa dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
        CondHab dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
        CondHb dependentNonStatSeq dependentWitnessMeasure q Δ l m ∧
        CondHc dependentNonStatSeq dependentWitnessMeasure q Δ l m 1 ∧
        IsRegroupedLindeberg dependentNonStatSeq dependentWitnessMeasure q Δ l m) := by
  have hpos_partial : ∀ᶠ n in atTop,
      0 < partialStdDev dependentNonStatSeq dependentWitnessMeasure n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [partialStdDev_eq_shiftedStdDev_zero, shiftedStdDev_def]
    exact Real.sqrt_pos.mpr (shiftedVar_dependentNonStatSeq_pos 0 hn)
  refine ⟨inferInstance, isCenteredSeq_dependentNonStatSeq, isL2Seq_dependentNonStatSeq,
    fun p _ k _ ↦ memLp_dependentNonStatSeq (ENNReal.ofReal p) k,
    isAssociatedSeq_dependentNonStatSeq, covariance_dependentNonStatSeq_one_two,
    not_indepFun_dependentNonStatSeq_one_two, not_isIndepSeq_dependentNonStatSeq,
    fun k _ ↦ termSecondMoment_dependentNonStatSeq k,
    termSecondMoment_dependentNonStatSeq_one_ne_two, hpos_partial,
    hasTwoIntervalVarProfile_dependentNonStatSeq, by norm_num,
    ⟨fun _ hn ↦ Nat.pos_iff_ne_zero.mp hn, isBlockDecomp_octicBlockLen,
      condH0_dependentNonStatSeq_moving, condHa_dependentNonStatSeq_moving,
      condHab_dependentNonStatSeq_moving, condHb_dependentNonStatSeq_moving,
      condHc_dependentNonStatSeq_moving, isRegroupedLindeberg_dependentNonStatSeq_moving,
      fun _ hε ↦ tendsto_simpleVarBound_dependentNonStatSeq_moving hε,
      tendsto_simpleAssocLyapunovRatio_dependentNonStatSeq_moving,
      fun _ hε ↦ tendsto_simpleAssocLindebergRatio_dependentNonStatSeq_moving hε,
      tendstoInDistribution_movingSum_dependentNonStatSeq_moving⟩,
    fun _ _ hs hst ht ↦ by
      obtain ⟨hc, hd, h0, ha, hab, hb, hcc, hrl, _⟩ :=
        window_conditions_dependentNonStatSeq_of_Icc hs hst ht
      exact ⟨hc, hd, h0, ha, hab, hb, hcc, hrl⟩⟩

/-- Direct comparison between the mutually independent cubic-profile witness `weightedRademacherSeq`
and the genuinely dependent positively associated cubic-profile witness `dependentNonStatSeq`. -/
theorem indep_and_dependent_cubic_profile_witnesses :
    (IsIndepSeq weightedRademacherSeq rademacherInfinitePi ∧
      HasVarianceProfile weightedRademacherSeq rademacherInfinitePi (fun t ↦ t ^ 3)) ∧
    (IsAssociatedSeq dependentNonStatSeq dependentWitnessMeasure ∧
      ¬ IsIndepSeq dependentNonStatSeq dependentWitnessMeasure ∧
      HasTwoIntervalVarProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3) ∧
      HasVarianceProfile dependentNonStatSeq dependentWitnessMeasure (fun t ↦ t ^ 3)) :=
  ⟨⟨nonstationary_indep_moving_and_invariance_witness.2.1,
    nonstationary_indep_moving_and_invariance_witness.2.2.2.2.2.2.2.1⟩,
   ⟨isAssociatedSeq_dependentNonStatSeq, not_isIndepSeq_dependentNonStatSeq,
    hasTwoIntervalVarProfile_dependentNonStatSeq, hasVarianceProfile_dependentNonStatSeq⟩⟩

end Papers.arxiv_2108_10906
