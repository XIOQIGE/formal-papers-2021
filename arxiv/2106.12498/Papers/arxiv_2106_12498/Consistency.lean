module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Bo Lin, Kaidong Wang, Yao Wang,
   Ding-Xuan Zhou, "Universal Consistency of Deep Convolutional Neural Networks",
   arXiv:2106.12498, https://arxiv.org/abs/2106.12498, DOI:
   https://doi.org/10.1109/tit.2022.3151753. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12498.Defs
public import Papers.arxiv_2106_12498.ErrorAnalysis
public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.Universal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.StrongLaw

/-!
# Strong Universal Consistency of Expansive Deep Convolutional Neural Networks

Formalization of Section 2 (`\section{Universal Consistency of eDCNN}`, Theorem
`` and its logarithmic/polynomial schedule) and Appendix A.3
(`\subsubsection{Universal consistency}`) of Shao-Bo Lin, Kaidong Wang, Yao Wang, and Ding-Xuan
Zhou, *Universal Consistency of Deep Convolutional Neural Networks*, `arXiv:2106.12498`
(`Universal-con-dcnn210520.tex`, lines 343–399 and 960–1113):

1. Compact uniform universal approximation and $L^2(\rho_X)$ density of expansive deep
   convolutional networks (`edcnn_universal_approx_compact`, `edcnn_l2_approx_of_memLp`).
2. Strong universal consistency of truncated $\delta_m$-approximate and exact empirical risk
   minimizers over `EDCNN.hypothesisSpace d (L m) s` (`universal_consistency_of_isApproxERM`,
   `universal_consistency_approxERM`, `universal_consistency_of_isExactERM`), proved via the
   paper's 8-term excess-risk decomposition $B_1 + \dots + B_8$, dominated convergence,
   `ErrorAnalysis`, truncation contraction, and the strong law of large numbers
   (`TauCeti.Probability.strong_law_ae_infinitePi`).
3. Verification that the explicit logarithmic/polynomial schedule
   $M_m = \log(m + 2)$, $L_m = \lceil m^\alpha \rceil + 1$ ($0 < \alpha < 1/3$) satisfies all
   growth assumptions with $\theta = (1 - 3\alpha) / 4$ and yields a strongly universally
   consistent eDCNN estimator (`logPolySchedule_satisfies_conditions`,
   `universal_consistency_log_poly_schedule`).

## Main declarations

* `Papers.arxiv_2106_12498.edcnn_universal_approx_compact`,
  `Papers.arxiv_2106_12498.edcnn_l2_approx_of_memLp`.
* `Papers.arxiv_2106_12498.universal_consistency_of_isApproxERM`,
  `Papers.arxiv_2106_12498.universal_consistency_approxERM`,
  `Papers.arxiv_2106_12498.universal_consistency_of_isExactERM`.
* `Papers.arxiv_2106_12498.logPolySchedule_satisfies_conditions`,
  `Papers.arxiv_2106_12498.universal_consistency_log_poly_schedule`.
* `Papers.arxiv_2106_12498.witness_universal_consistency_fin2`.

## Source correspondence

* `Universal-con-dcnn210520.tex`:
  - `` (lines 962–967) — `edcnn_universal_approx_compact`,
    `edcnn_l2_approx_of_memLp`.
  - `` (lines 386–392 & 970–1113) —
    `universal_consistency_of_isApproxERM`, `universal_consistency_approxERM`,
    `universal_consistency_of_isExactERM`.
  - Line 394 logarithmic/polynomial schedule — `logPolySchedule_satisfies_conditions`,
    `universal_consistency_log_poly_schedule`.

## Formalization Notes

None (see `README.md` for formalization conventions). `` is
proved on compact input support `K` (`ρ.fst Kᶜ = 0`) and finite target second moment
`Integrable (fun p ↦ p.2 ^ 2) ρ` (`IsStronglyUniversallyConsistent`), both for any measurable
$\delta_m$-approximate ERM selector (`IsApproxERM` with $\delta_m \to 0$) and canonically
instantiated on `approxERM`.
-/

@[expose] public section
noncomputable section

open ConvolutionalNetwork Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_12498

/-! ### 1. Universal Approximation and $L^2(\rho_X)$ Excess-Risk Approximation -/

section UniversalApproximation

/-- Uniform compact universal approximation by expansive deep convolutional networks
(``): for `2 ≤ s ≤ d`, compact `K ⊆ EuclideanSpace ℝ (Fin d)`, and
`ContinuousOn f K`, there exists a sequence `h L ∈ EDCNN.hypothesisSpace d L s` (`L ≥ 1`)
converging uniformly to `f` on `K`. -/
theorem edcnn_universal_approx_compact {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) :
    ∃ h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ L ≥ 1, h L ∈ EDCNN.hypothesisSpace d L s) ∧
      Tendsto (fun L ↦ sSup ((fun x ↦ |f x - h L x|) '' K)) atTop (nhds 0) :=
  EDCNN.exists_seq_mem_hypothesisSpace_tendsto hs hsd hK hf

private lemma memLp_two_of_continuous_of_support {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure ρ]
    (hsupp : ρ.fst Kᶜ = 0) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    MemLp g 2 ρ.fst := by
  have ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K, ‖g x‖ ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · exact hK.exists_bound_of_continuousOn hg.continuousOn
  refine MeasureTheory.memLp_of_bounded (a := -C) (b := C) ?_ hg.aestronglyMeasurable 2
  filter_upwards [ae_iff.mpr hsupp] with x hx
  exact abs_le.mp (hC x hx)

/-- $L^2(\rho_X)$ excess-risk approximation by `EDCNN.hypothesisSpace d L_ε s`: for `2 ≤ s ≤ d`,
compact `K` supporting `ρ.fst`, finite target second moment `Integrable (fun p ↦ p.2 ^ 2) ρ`, and
`0 < ε`, there exist `L_ε ≥ 1` and `g_ε ∈ EDCNN.hypothesisSpace d L_ε s` with
`sqRisk ρ g_ε - sqRisk ρ (regressionFun ρ) ≤ ε`. -/
theorem edcnn_l2_approx_of_memLp {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (hsupp : ρ.fst Kᶜ = 0)
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L_ε : ℕ, 1 ≤ L_ε ∧ ∃ g_ε ∈ EDCNN.hypothesisSpace d L_ε s,
      ProbabilityTheory.sqRisk ρ g_ε -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) ≤ ε := by
  have hreg_lp : MemLp (ProbabilityTheory.regressionFun ρ) 2 ρ.fst :=
    ProbabilityTheory.memLp_regressionFun_two hy2
  obtain ⟨L_ε, hL_ε, hθ_all⟩ :=
    EDCNN.exists_eval_integral_sq_lt_of_memLp hs hsd hK hsupp hreg_lp hε
  obtain ⟨θ_ε, hθ_ε⟩ := hθ_all L_ε le_rfl
  refine ⟨L_ε, hL_ε, EDCNN.eval θ_ε, EDCNN.eval_mem_hypothesisSpace θ_ε, ?_⟩
  have hg_lp : MemLp (EDCNN.eval θ_ε) 2 ρ.fst :=
    memLp_two_of_continuous_of_support hK hsupp (EDCNN.continuous_eval θ_ε)
  rw [ProbabilityTheory.sqRisk_sub_regressionFun hy2 hg_lp]
  have hsym : ∫ x, (EDCNN.eval θ_ε x - ProbabilityTheory.regressionFun ρ x) ^ 2 ∂ρ.fst =
      ∫ x, (ProbabilityTheory.regressionFun ρ x - EDCNN.eval θ_ε x) ^ 2 ∂ρ.fst :=
    integral_congr_ae (ae_of_all ρ.fst fun x ↦ by ring)
  rw [hsym]
  exact hθ_ε.le

end UniversalApproximation

/-! ### 2. Eight-Term Excess-Risk Decomposition and Strong Universal Consistency -/

section UniversalConsistency

private lemma add_sq_le_one_add_mul {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg hsq hε.le
  have hid : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  linarith

private lemma abs_clipReal_le_abs {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    |Real.clipReal M y| ≤ |y| := by
  rcases le_total |y| M with hle | hgt
  · rw [Real.clipReal_eq_self_of_abs_le hle]
  · exact (Real.abs_clipReal_le hM y).trans hgt

private lemma integrable_sub_clipReal_sq {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2 - Real.clipReal M p.2) ^ 2) ρ := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2 - Real.clipReal M p.2) ^ 2) ρ :=
    ((measurable_snd.sub ((Real.measurable_clipReal M).comp measurable_snd)).pow_const
      2).aestronglyMeasurable
  refine (hy2.const_mul 4).mono' hmeas (ae_of_all ρ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have habs : |p.2 - Real.clipReal M p.2| ≤ 2 * |p.2| :=
    (abs_sub _ _).trans (by linarith [abs_clipReal_le_abs hM p.2])
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by rw [mul_pow, sq_abs]; ring)

private lemma tendsto_integral_sub_clipReal_sq {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun m : ℕ ↦
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (p.2 - Real.clipReal (M m) p.2) ^ 2 ∂ρ)
      atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.eventually (eventually_ge_atTop 0))
  rw [← tendsto_add_atTop_iff_nat N]
  have hdom_bound : ∀ k : ℕ, ∀ᵐ p ∂ρ,
      ‖(p.2 - Real.clipReal (M (k + N)) p.2) ^ 2‖ ≤ 4 * p.2 ^ 2 := by
    intro k
    have hMm : 0 ≤ M (k + N) := hN (k + N) (Nat.le_add_left N k)
    refine ae_of_all ρ fun p ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |p.2 - Real.clipReal (M (k + N)) p.2| ≤ 2 * |p.2| :=
      (abs_sub _ _).trans (by linarith [abs_clipReal_le_abs hMm p.2])
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hpt : ∀ᵐ p ∂ρ, Tendsto
      (fun k : ℕ ↦ (p.2 - Real.clipReal (M (k + N)) p.2) ^ 2) atTop (nhds 0) := by
    refine ae_of_all ρ fun p ↦ ?_
    have hM_shift : Tendsto (fun k : ℕ ↦ M (k + N)) atTop atTop :=
      (tendsto_add_atTop_iff_nat N).mpr hM
    have hev : ∀ᶠ k : ℕ in atTop, (p.2 - Real.clipReal (M (k + N)) p.2) ^ 2 = 0 := by
      filter_upwards [hM_shift.eventually (eventually_ge_atTop |p.2|)] with k hk
      rw [Real.clipReal_eq_self_of_abs_le hk, sub_self, sq, mul_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using tendsto_integral_of_dominated_convergence
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ 4 * p.2 ^ 2)
    (fun k ↦ ((measurable_snd.sub
      ((Real.measurable_clipReal (M (k + N))).comp measurable_snd)).pow_const
      2).aestronglyMeasurable)
    (hy2.const_mul 4) hdom_bound hpt

private lemma eight_term_decomposition {d m : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    (M ε : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.sqRisk ρ (fun x ↦ Real.clipReal M (f x)) -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) =
      (ProbabilityTheory.sqRisk ρ (fun x ↦ Real.clipReal M (f x)) -
        (1 + ε) * truncSqRisk M ρ (fun x ↦ Real.clipReal M (f x))) +
      (1 + ε) * (truncSqRisk M ρ (fun x ↦ Real.clipReal M (f x)) -
        truncEmpRisk M z (fun x ↦ Real.clipReal M (f x))) +
      (1 + ε) * (truncEmpRisk M z (fun x ↦ Real.clipReal M (f x)) -
        truncEmpRisk M z f) +
      ((1 + ε) * truncEmpRisk M z f -
        (1 + ε) ^ 2 * ProbabilityTheory.empiricalSqRisk z f) +
      (1 + ε) ^ 2 * (ProbabilityTheory.empiricalSqRisk z f -
        ProbabilityTheory.empiricalSqRisk z g) +
      (1 + ε) ^ 2 * (ProbabilityTheory.empiricalSqRisk z g -
        ProbabilityTheory.sqRisk ρ g) +
      (1 + ε) ^ 2 * (ProbabilityTheory.sqRisk ρ g -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)) +
      ((1 + ε) ^ 2 - 1) *
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) := by
  ring

private lemma b1_bound {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    ProbabilityTheory.sqRisk ρ (fun x ↦ Real.clipReal M (f x)) -
        (1 + ε) * truncSqRisk M ρ (fun x ↦ Real.clipReal M (f x)) ≤
      (1 + 1 / ε) *
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (p.2 - Real.clipReal M p.2) ^ 2 ∂ρ := by
  have hfc_meas : Measurable (fun x ↦ Real.clipReal M (f x)) :=
    (Real.measurable_clipReal M).comp hf
  have hfc_bdd : ∀ x, |Real.clipReal M (f x)| ≤ M := fun x ↦ Real.abs_clipReal_le hM _
  have hint1 : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (Real.clipReal M (f p.1) - p.2) ^ 2) ρ := by
    refine ((integrable_const (2 * M ^ 2)).add (hy2.const_mul 2)).mono'
      (((hfc_meas.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
      (ae_of_all ρ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have h1 : (Real.clipReal M (f p.1)) ^ 2 ≤ M ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hfc_bdd p.1) 2)
    nlinarith [sq_nonneg (Real.clipReal M (f p.1) + p.2)]
  have hint2 : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (Real.clipReal M (f p.1) - Real.clipReal M p.2) ^ 2) ρ := by
    refine (integrable_const (4 * M ^ 2)).mono'
      (((hfc_meas.comp measurable_fst).sub
        ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2).aestronglyMeasurable
      (ae_of_all ρ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |Real.clipReal M (f p.1) - Real.clipReal M p.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hfc_bdd p.1, Real.abs_clipReal_le hM p.2])
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
  have hint3 := integrable_sub_clipReal_sq ρ hy2 hM
  rw [ProbabilityTheory.sqRisk_def, truncSqRisk_def]
  have hrhs :
      (1 + ε) * (∫ p, (Real.clipReal M (f p.1) - Real.clipReal M p.2) ^ 2 ∂ρ) +
        (1 + 1 / ε) * (∫ p, (p.2 - Real.clipReal M p.2) ^ 2 ∂ρ) =
      ∫ p, ((1 + ε) * (Real.clipReal M (f p.1) - Real.clipReal M p.2) ^ 2 +
        (1 + 1 / ε) * (p.2 - Real.clipReal M p.2) ^ 2) ∂ρ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint2.const_mul _) (hint3.const_mul _)]
  have hmono :
      ∫ p, (Real.clipReal M (f p.1) - p.2) ^ 2 ∂ρ ≤
      ∫ p, ((1 + ε) * (Real.clipReal M (f p.1) - Real.clipReal M p.2) ^ 2 +
        (1 + 1 / ε) * (p.2 - Real.clipReal M p.2) ^ 2) ∂ρ := by
    refine integral_mono hint1 ((hint2.const_mul _).add (hint3.const_mul _)) fun p ↦ ?_
    have hsplit : Real.clipReal M (f p.1) - p.2 =
        (Real.clipReal M (f p.1) - Real.clipReal M p.2) + (Real.clipReal M p.2 - p.2) := by ring
    rw [hsplit]
    have hsq_sym : (Real.clipReal M p.2 - p.2) ^ 2 = (p.2 - Real.clipReal M p.2) ^ 2 := by ring
    linarith [add_sq_le_one_add_mul hε (Real.clipReal M (f p.1) - Real.clipReal M p.2)
      (Real.clipReal M p.2 - p.2)]
  linarith

private lemma b4_bound {d m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
    {M ε : ℝ} (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (1 + ε) * truncEmpRisk M z f - (1 + ε) ^ 2 * ProbabilityTheory.empiricalSqRisk z f ≤
      (1 + ε) * (1 + 1 / ε) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ((z i).2 - Real.clipReal M (z i).2) ^ 2) := by
  simp only [truncEmpRisk_apply, ProbabilityTheory.empiricalSqRisk_def,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have h1e : 0 ≤ 1 + ε := by linarith
  have hsum :
      ∑ i : Fin m, (f (z i).1 - Real.clipReal M (z i).2) ^ 2 ≤
        ∑ i : Fin m, ((1 + ε) * (f (z i).1 - (z i).2) ^ 2 +
          (1 + 1 / ε) * ((z i).2 - Real.clipReal M (z i).2) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsplit : f (z i).1 - Real.clipReal M (z i).2 =
        (f (z i).1 - (z i).2) + ((z i).2 - Real.clipReal M (z i).2) := by ring
    rw [hsplit]
    exact add_sq_le_one_add_mul hε (f (z i).1 - (z i).2) ((z i).2 - Real.clipReal M (z i).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hm_nn
  nlinarith

private lemma sub_clipReal_sq_antitone {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) (y : ℝ) :
    (y - Real.clipReal M₂ y) ^ 2 ≤ (y - Real.clipReal M₁ y) ^ 2 := by
  have hM₂ : 0 ≤ M₂ := hM₁.trans hM
  rw [← sq_abs (y - Real.clipReal M₂ y), ← sq_abs (y - Real.clipReal M₁ y)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rcases lt_or_ge M₁ |y| with hgt₁ | hle₁
  · rcases lt_or_ge M₂ |y| with hgt₂ | hle₂
    · rcases le_total 0 y with hy0 | hy0
      · have hy₁ : M₁ < y := by rwa [abs_of_nonneg hy0] at hgt₁
        have hy₂ : M₂ < y := by rwa [abs_of_nonneg hy0] at hgt₂
        have hc₁ : Real.clipReal M₁ y = M₁ := by
          rw [Real.clipReal_def, min_eq_left hy₁.le, max_eq_right (by linarith)]
        have hc₂ : Real.clipReal M₂ y = M₂ := by
          rw [Real.clipReal_def, min_eq_left hy₂.le, max_eq_right (by linarith)]
        rw [hc₁, hc₂, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hy₁ : y < -M₁ := by
          rw [abs_of_nonpos hy0] at hgt₁
          linarith
        have hy₂ : y < -M₂ := by
          rw [abs_of_nonpos hy0] at hgt₂
          linarith
        have hc₁ : Real.clipReal M₁ y = -M₁ := by
          rw [Real.clipReal_def, min_eq_right (by linarith), max_eq_left hy₁.le]
        have hc₂ : Real.clipReal M₂ y = -M₂ := by
          rw [Real.clipReal_def, min_eq_right (by linarith), max_eq_left hy₂.le]
        rw [hc₁, hc₂, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    · rw [Real.clipReal_eq_self_of_abs_le hle₂, sub_self, abs_zero]
      exact abs_nonneg _
  · rw [Real.clipReal_eq_self_of_abs_le hle₁,
      Real.clipReal_eq_self_of_abs_le (hle₁.trans hM), sub_self, abs_zero]

private lemma ae_tendsto_emp_sub_clipReal_sq_zero {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto
        (fun m : ℕ ↦
          (m : ℝ)⁻¹ * ∑ i : Fin m, ((ω i.val).2 - Real.clipReal (M m) (ω i.val).2) ^ 2)
        atTop (nhds 0) := by
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hslln_all : ∀ᵐ ω ∂P, ∀ N : ℕ,
      Tendsto
        (fun m : ℕ ↦
          (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
            ((ω i).2 - Real.clipReal (N : ℝ) (ω i).2) ^ 2)
        atTop
        (nhds (∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
          (p.2 - Real.clipReal (N : ℝ) p.2) ^ 2 ∂ρ)) := by
    refine ae_all_iff.mpr fun N ↦ ?_
    simpa [smul_eq_mul] using
      TauCeti.Probability.strong_law_ae_infinitePi ρ
        (integrable_sub_clipReal_sq ρ hy2 (Nat.cast_nonneg N))
  have hint_lim : Tendsto
      (fun N : ℕ ↦
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (p.2 - Real.clipReal (N : ℝ) p.2) ^ 2 ∂ρ)
      atTop (nhds 0) :=
    tendsto_integral_sub_clipReal_sq ρ hy2 tendsto_natCast_atTop_atTop
  filter_upwards [hslln_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hint_lim) (η / 2) (half_pos hη)
  have hI_nonneg : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (p.2 - Real.clipReal (N : ℝ) p.2) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_lt : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (p.2 - Real.clipReal (N : ℝ) p.2) ^ 2 ∂ρ < η / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nonneg] at h1
    exact h1
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp (hω N)) (η / 2) (half_pos hη)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (hM.eventually (eventually_ge_atTop (N : ℝ)))
  refine ⟨max m₁ m₂, fun m hm ↦ ?_⟩
  have hm_ge1 : m₁ ≤ m := (le_max_left m₁ m₂).trans hm
  have hm_ge2 : m₂ ≤ m := (le_max_right m₁ m₂).trans hm
  have hMm : (N : ℝ) ≤ M m := hm₂ m hm_ge2
  have hnonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ((ω i.val).2 - Real.clipReal (M m) (ω i.val).2) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcomp :
      (m : ℝ)⁻¹ * ∑ i : Fin m, ((ω i.val).2 - Real.clipReal (M m) (ω i.val).2) ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ((ω i).2 - Real.clipReal (N : ℝ) (ω i).2) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
    exact sub_clipReal_sq_antitone (Nat.cast_nonneg N) hMm (ω i.val).2
  have havg_lt :
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ((ω i).2 - Real.clipReal (N : ℝ) (ω i).2) ^ 2 < η := by
    have h1 := (abs_sub_lt_iff.mp (hm₁ m hm_ge1)).1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hcomp.trans_lt havg_lt

/-- **Strong universal consistency of truncated approximate-ERM expansive deep convolutional
networks** (``): for `2 ≤ s ≤ d`, `0 < θ < 1 / 2`,
`L m → ∞`, `M m → ∞`, `M m ^ 2 * m ^ (-θ) → 0`, `edcnnUniversalCondition d θ L M`, and any
sequence `f_est m` satisfying `IsApproxERM (δ m) (EDCNN.hypothesisSpace d (L m) s) z (f_est m z)`
with `δ m → 0`, the truncated estimator `fun m z x ↦ Real.clipReal (M m) (f_est m z x)` is
strongly universally consistent (`IsStronglyUniversallyConsistent`). -/
theorem universal_consistency_of_isApproxERM {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0))
    (huniv : edcnnUniversalCondition d θ L M)
    (hδ : Tendsto δ atTop (nhds 0))
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_erm : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ),
      IsApproxERM (δ m) (EDCNN.hypothesisSpace d (L m) s) z (f_est m z)) :
    IsStronglyUniversallyConsistent
      (fun m z x ↦ Real.clipReal (M m) (f_est m z x)) := by
  have hf_meas : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ), Measurable (f_est m z) :=
    fun m z ↦ by
      obtain ⟨θ₀, hθ₀⟩ := EDCNN.mem_hypothesisSpace_iff.mp (hf_erm m z).mem
      simpa [← hθ₀] using EDCNN.measurable_eval θ₀
  have hd : 1 ≤ d := by omega
  have hs1 : 1 ≤ s := by omega
  intro K hK ρ _ hsupp hy2
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hb2_ae := edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae hd hs1 hθ0 hθhalf
    hL hM hM_rate huniv ρ f_est (fun m z ↦ (hf_erm m z).mem)
  have hb4_ae := ae_tendsto_emp_sub_clipReal_sq_zero ρ hy2 hM
  have hM_nn : ∀ᶠ m : ℕ in atTop, 0 ≤ M m := hM.eventually (eventually_ge_atTop 0)
  have hb1_lim := tendsto_integral_sub_clipReal_sq ρ hy2 hM
  have heps_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      ProbabilityTheory.sqRisk ρ
          (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) ≤
      (1 + ε) ^ 2 * ε +
        ε * (ε + 2) * ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) + ε := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨L_ε, hL_ε, g_ε, hg_ε_mem, hg_ε_risk⟩ :=
      edcnn_l2_approx_of_memLp hs hsd hK ρ hsupp hy2 hε
    obtain ⟨θ_ε, rfl⟩ := EDCNN.mem_hypothesisSpace_iff.mp hg_ε_mem
    have hg_cont : Continuous (EDCNN.eval θ_ε) := EDCNN.continuous_eval θ_ε
    have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (EDCNN.eval θ_ε p.1 - p.2) ^ 2) ρ := by
      have hg_lp : MemLp (EDCNN.eval θ_ε) 2 ρ.fst :=
        memLp_two_of_continuous_of_support hK hsupp hg_cont
      have hg_prod : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ EDCNN.eval θ_ε p.1) 2 ρ :=
        hg_lp.comp_measurePreserving ⟨measurable_fst, rfl⟩
      have hy_prod : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) 2 ρ :=
        (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hy2
      exact (hg_prod.sub hy_prod).integrable_sq
    have hb6_ae : ∀ᵐ ω ∂P, Tendsto
        (fun m : ℕ ↦
          ProbabilityTheory.empiricalSqRisk (fun i : Fin m ↦ ω i.val) (EDCNN.eval θ_ε) -
            ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε))
        atTop (nhds 0) := by
      have hslln := TauCeti.Probability.strong_law_ae_infinitePi ρ hg_int
      filter_upwards [hslln] with ω hω
      have h1 :=
        hω.sub_const (∫ y : EuclideanSpace ℝ (Fin d) × ℝ, (EDCNN.eval θ_ε y.1 - y.2) ^ 2 ∂ρ)
      rw [sub_self] at h1
      exact h1.congr fun m ↦ by
        simp only [ProbabilityTheory.empiricalSqRisk_def,
          ProbabilityTheory.empiricalExpectation_def,
          ProbabilityTheory.sqRisk_def, smul_eq_mul, Fintype.card_fin,
          Fin.sum_univ_eq_sum_range (fun i ↦ (EDCNN.eval θ_ε (ω i).1 - (ω i).2) ^ 2)]
    have hL_ge : ∀ᶠ m : ℕ in atTop, L_ε ≤ L m := hL.eventually (eventually_ge_atTop L_ε)
    have hb1_ev : ∀ᶠ m : ℕ in atTop,
        (1 + 1 / ε) *
            ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (p.2 - Real.clipReal (M m) p.2) ^ 2 ∂ρ ≤
          ε / 4 :=
      ((hb1_lim.const_mul (1 + 1 / ε)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + 1 / ε) * 0 < ε / 4))).mono
        fun _ h ↦ by simpa using h
    have hb5_ev : ∀ᶠ m : ℕ in atTop, (1 + ε) ^ 2 * δ m ≤ ε / 4 :=
      ((hδ.const_mul ((1 + ε) ^ 2)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + ε) ^ 2 * 0 < ε / 4))).mono
        fun _ h ↦ by simpa using h
    filter_upwards [hb2_ae, hb4_ae, hb6_ae] with ω hω_b2 hω_b4 hω_b6
    have hb2_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) *
            (truncSqRisk (M m) ρ
                (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
              truncEmpRisk (M m) (fun i : Fin m ↦ ω i.val)
                (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x))) ≤
          ε / 6 :=
      ((hω_b2.const_mul (1 + ε)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + ε) * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    have hb4_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) * (1 + 1 / ε) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ω i.val).2 - Real.clipReal (M m) (ω i.val).2) ^ 2) ≤
          ε / 6 :=
      ((hω_b4.const_mul ((1 + ε) * (1 + 1 / ε))).eventually
        (eventually_le_nhds
          (by rw [mul_zero]; positivity : (1 + ε) * (1 + 1 / ε) * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    have hb6_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) ^ 2 *
            (ProbabilityTheory.empiricalSqRisk (fun i : Fin m ↦ ω i.val) (EDCNN.eval θ_ε) -
              ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε)) ≤
          ε / 6 :=
      ((hω_b6.const_mul ((1 + ε) ^ 2)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + ε) ^ 2 * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    filter_upwards [hM_nn, hL_ge, hb1_ev, hb2_ev, hb4_ev, hb5_ev, hb6_ev] with
      m hMm hLm hb1m hb2m hb4m hb5m hb6m
    let z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ := fun i ↦ ω i.val
    rw [eight_term_decomposition ρ z (M m) ε (f_est m z) (EDCNN.eval θ_ε)]
    have hB1 : ProbabilityTheory.sqRisk ρ (fun x ↦ Real.clipReal (M m) (f_est m z x)) -
        (1 + ε) * truncSqRisk (M m) ρ (fun x ↦ Real.clipReal (M m) (f_est m z x)) ≤ ε / 4 :=
      (b1_bound ρ hy2 hMm hε (hf_meas m z)).trans hb1m
    have hB3 : (1 + ε) * (truncEmpRisk (M m) z (fun x ↦ Real.clipReal (M m) (f_est m z x)) -
        truncEmpRisk (M m) z (f_est m z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_nonpos.mpr (truncEmpRisk_clipReal_le hMm z (f_est m z)))
    have hB4 : (1 + ε) * truncEmpRisk (M m) z (f_est m z) -
        (1 + ε) ^ 2 * ProbabilityTheory.empiricalSqRisk z (f_est m z) ≤ ε / 6 :=
      (b4_bound z hε (f_est m z)).trans hb4m
    have hg_in_Lm : EDCNN.eval θ_ε ∈ EDCNN.hypothesisSpace d (L m) s :=
      EDCNN.hypothesisSpace_mono hL_ε hLm (EDCNN.eval_mem_hypothesisSpace θ_ε)
    have hB5 : (1 + ε) ^ 2 * (ProbabilityTheory.empiricalSqRisk z (f_est m z) -
        ProbabilityTheory.empiricalSqRisk z (EDCNN.eval θ_ε)) ≤ ε / 4 := by
      have herm_le : ProbabilityTheory.empiricalSqRisk z (f_est m z) -
          ProbabilityTheory.empiricalSqRisk z (EDCNN.eval θ_ε) ≤ δ m := by
        linarith [(hf_erm m z).le hg_in_Lm]
      exact (mul_le_mul_of_nonneg_left herm_le (sq_nonneg _)).trans hb5m
    have hB7 : (1 + ε) ^ 2 * (ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε) -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)) ≤ (1 + ε) ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hg_ε_risk (sq_nonneg _)
    have hB8 : ((1 + ε) ^ 2 - 1) *
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) =
        ε * (ε + 2) * ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) := by ring
    linarith [hb2m, hb6m]
  filter_upwards [heps_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  let R₀ : ℝ := ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)
  have hlim_eps : Tendsto
      (fun k : ℕ ↦
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε) := by
      fun_prop
    have h2 : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    exact h2.comp h1
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_eps) η hη
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, sub_zero] at hk0
  have hk_lt : (1 + (1 / ((k : ℝ) + 1))) ^ 2 * (1 / ((k : ℝ) + 1)) +
      (1 / ((k : ℝ) + 1)) * ((1 / ((k : ℝ) + 1)) + 2) * R₀ + (1 / ((k : ℝ) + 1)) < η :=
    (le_abs_self _).trans_lt hk0
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hω k).and hM_nn)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨h_ub, hMm⟩ := hm₀ m hm
  have hfc_lp : MemLp
      (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) 2 ρ.fst :=
    MeasureTheory.memLp_of_bounded
      (ae_of_all ρ.fst fun x ↦ abs_le.mp (Real.abs_clipReal_le hMm _))
      ((Real.measurable_clipReal (M m)).comp (hf_meas m _)).aestronglyMeasurable 2
  have h_lb : 0 ≤ ProbabilityTheory.sqRisk ρ
      (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
      ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) :=
    sub_nonneg.mpr (ProbabilityTheory.sqRisk_regressionFun_le hy2 hfc_lp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_lb]
  exact h_ub.trans_lt hk_lt

/-- **Strong universal consistency of the canonical truncated approximate-ERM eDCNN estimator**
`fun m z x ↦ Real.clipReal (M m) (approxERM d (L m) s m (hδ m) z x)`. -/
theorem universal_consistency_approxERM {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0))
    (huniv : edcnnUniversalCondition d θ L M)
    (hδ_pos : ∀ m : ℕ, 0 < δ m) (hδ : Tendsto δ atTop (nhds 0)) :
    IsStronglyUniversallyConsistent
      (fun m z x ↦ Real.clipReal (M m) (approxERM d (L m) s m (hδ_pos m) z x)) :=
  universal_consistency_of_isApproxERM hs hsd hθ0 hθhalf hL hM hM_rate huniv hδ
    (fun m z ↦ approxERM d (L m) s m (hδ_pos m) z)
    (fun m z ↦ isApproxERM_approxERM d (L m) s m (hδ_pos m) z)

/-- **Strong universal consistency for any exact ERM selector** on `EDCNN`: for any compactly
supported distribution `ρ` with `E[Y^2] < ∞` and any estimator `f_est` taking values in
`EDCNN.hypothesisSpace d (L m) s` that eventually minimizes empirical squared risk on `ρ^ℕ`-a.e.
sample trajectory `ω`, the truncated estimator `fun m z x ↦ Real.clipReal (M m) (f_est m z x)`
is strongly consistent on `ρ`. -/
theorem universal_consistency_of_isExactERM {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0))
    (huniv : edcnnUniversalCondition d θ L M)
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ),
      f_est m z ∈ EDCNN.hypothesisSpace d (L m) s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (hsupp : ρ.fst Kᶜ = 0)
    (hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ)
    (hf_erm : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ), ∀ᶠ m : ℕ in atTop,
      IsExactERM (EDCNN.hypothesisSpace d (L m) s)
        (fun i : Fin m ↦ ω i.val) (f_est m (fun i : Fin m ↦ ω i.val))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto
        (fun m ↦
          ProbabilityTheory.sqRisk ρ
              (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
            ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))
        atTop (nhds 0) := by
  have hf_meas : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ), Measurable (f_est m z) :=
    fun m z ↦ by
      obtain ⟨θ₀, hθ₀⟩ := EDCNN.mem_hypothesisSpace_iff.mp (hf_mem m z)
      simpa [← hθ₀] using EDCNN.measurable_eval θ₀
  have hd : 1 ≤ d := by omega
  have hs1 : 1 ≤ s := by omega
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hb2_ae := edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae hd hs1 hθ0 hθhalf
    hL hM hM_rate huniv ρ f_est hf_mem
  have hb4_ae := ae_tendsto_emp_sub_clipReal_sq_zero ρ hy2 hM
  have hM_nn : ∀ᶠ m : ℕ in atTop, 0 ≤ M m := hM.eventually (eventually_ge_atTop 0)
  have hb1_lim := tendsto_integral_sub_clipReal_sq ρ hy2 hM
  have heps_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      ProbabilityTheory.sqRisk ρ
          (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) ≤
      (1 + ε) ^ 2 * ε +
        ε * (ε + 2) * ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) + ε := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨L_ε, hL_ε, g_ε, hg_ε_mem, hg_ε_risk⟩ :=
      edcnn_l2_approx_of_memLp hs hsd hK ρ hsupp hy2 hε
    obtain ⟨θ_ε, rfl⟩ := EDCNN.mem_hypothesisSpace_iff.mp hg_ε_mem
    have hg_cont : Continuous (EDCNN.eval θ_ε) := EDCNN.continuous_eval θ_ε
    have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (EDCNN.eval θ_ε p.1 - p.2) ^ 2) ρ := by
      have hg_lp : MemLp (EDCNN.eval θ_ε) 2 ρ.fst :=
        memLp_two_of_continuous_of_support hK hsupp hg_cont
      have hg_prod : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ EDCNN.eval θ_ε p.1) 2 ρ :=
        hg_lp.comp_measurePreserving ⟨measurable_fst, rfl⟩
      have hy_prod : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) 2 ρ :=
        (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr hy2
      exact (hg_prod.sub hy_prod).integrable_sq
    have hb6_ae : ∀ᵐ ω ∂P, Tendsto
        (fun m : ℕ ↦
          ProbabilityTheory.empiricalSqRisk (fun i : Fin m ↦ ω i.val) (EDCNN.eval θ_ε) -
            ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε))
        atTop (nhds 0) := by
      have hslln := TauCeti.Probability.strong_law_ae_infinitePi ρ hg_int
      filter_upwards [hslln] with ω hω
      have h1 :=
        hω.sub_const (∫ y : EuclideanSpace ℝ (Fin d) × ℝ, (EDCNN.eval θ_ε y.1 - y.2) ^ 2 ∂ρ)
      rw [sub_self] at h1
      exact h1.congr fun m ↦ by
        simp only [ProbabilityTheory.empiricalSqRisk_def,
          ProbabilityTheory.empiricalExpectation_def,
          ProbabilityTheory.sqRisk_def, smul_eq_mul, Fintype.card_fin,
          Fin.sum_univ_eq_sum_range (fun i ↦ (EDCNN.eval θ_ε (ω i).1 - (ω i).2) ^ 2)]
    have hL_ge : ∀ᶠ m : ℕ in atTop, L_ε ≤ L m := hL.eventually (eventually_ge_atTop L_ε)
    have hb1_ev : ∀ᶠ m : ℕ in atTop,
        (1 + 1 / ε) *
            ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (p.2 - Real.clipReal (M m) p.2) ^ 2 ∂ρ ≤
          ε / 4 :=
      ((hb1_lim.const_mul (1 + 1 / ε)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + 1 / ε) * 0 < ε / 4))).mono
        fun _ h ↦ by simpa using h
    filter_upwards [hb2_ae, hb4_ae, hb6_ae, hf_erm] with ω hω_b2 hω_b4 hω_b6 hω_erm
    have hb2_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) *
            (truncSqRisk (M m) ρ
                (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
              truncEmpRisk (M m) (fun i : Fin m ↦ ω i.val)
                (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x))) ≤
          ε / 6 :=
      ((hω_b2.const_mul (1 + ε)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + ε) * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    have hb4_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) * (1 + 1 / ε) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ((ω i.val).2 - Real.clipReal (M m) (ω i.val).2) ^ 2) ≤
          ε / 6 :=
      ((hω_b4.const_mul ((1 + ε) * (1 + 1 / ε))).eventually
        (eventually_le_nhds
          (by rw [mul_zero]; positivity : (1 + ε) * (1 + 1 / ε) * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    have hb6_ev : ∀ᶠ m : ℕ in atTop,
        (1 + ε) ^ 2 *
            (ProbabilityTheory.empiricalSqRisk (fun i : Fin m ↦ ω i.val) (EDCNN.eval θ_ε) -
              ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε)) ≤
          ε / 6 :=
      ((hω_b6.const_mul ((1 + ε) ^ 2)).eventually
        (eventually_le_nhds (by rw [mul_zero]; positivity : (1 + ε) ^ 2 * 0 < ε / 6))).mono
        fun _ h ↦ by simpa using h
    filter_upwards [hM_nn, hL_ge, hb1_ev, hb2_ev, hb4_ev, hb6_ev, hω_erm] with
      m hMm hLm hb1m hb2m hb4m hb6m herm_m
    let z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ := fun i ↦ ω i.val
    rw [eight_term_decomposition ρ z (M m) ε (f_est m z) (EDCNN.eval θ_ε)]
    have hB1 : ProbabilityTheory.sqRisk ρ (fun x ↦ Real.clipReal (M m) (f_est m z x)) -
        (1 + ε) * truncSqRisk (M m) ρ (fun x ↦ Real.clipReal (M m) (f_est m z x)) ≤ ε / 4 :=
      (b1_bound ρ hy2 hMm hε (hf_meas m z)).trans hb1m
    have hB3 : (1 + ε) * (truncEmpRisk (M m) z (fun x ↦ Real.clipReal (M m) (f_est m z x)) -
        truncEmpRisk (M m) z (f_est m z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_nonpos.mpr (truncEmpRisk_clipReal_le hMm z (f_est m z)))
    have hB4 : (1 + ε) * truncEmpRisk (M m) z (f_est m z) -
        (1 + ε) ^ 2 * ProbabilityTheory.empiricalSqRisk z (f_est m z) ≤ ε / 6 :=
      (b4_bound z hε (f_est m z)).trans hb4m
    have hg_in_Lm : EDCNN.eval θ_ε ∈ EDCNN.hypothesisSpace d (L m) s :=
      EDCNN.hypothesisSpace_mono hL_ε hLm (EDCNN.eval_mem_hypothesisSpace θ_ε)
    have hB5 : (1 + ε) ^ 2 * (ProbabilityTheory.empiricalSqRisk z (f_est m z) -
        ProbabilityTheory.empiricalSqRisk z (EDCNN.eval θ_ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (herm_m.le hg_in_Lm))
    have hB7 : (1 + ε) ^ 2 * (ProbabilityTheory.sqRisk ρ (EDCNN.eval θ_ε) -
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)) ≤ (1 + ε) ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hg_ε_risk (sq_nonneg _)
    have hB8 : ((1 + ε) ^ 2 - 1) *
        ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) =
        ε * (ε + 2) * ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) := by ring
    linarith [hb2m, hb6m]
  filter_upwards [heps_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  let R₀ : ℝ := ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)
  have hlim_eps : Tendsto
      (fun k : ℕ ↦
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε) := by
      fun_prop
    have h2 : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ 2 * ε + ε * (ε + 2) * R₀ + ε) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    exact h2.comp h1
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_eps) η hη
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, sub_zero] at hk0
  have hk_lt : (1 + (1 / ((k : ℝ) + 1))) ^ 2 * (1 / ((k : ℝ) + 1)) +
      (1 / ((k : ℝ) + 1)) * ((1 / ((k : ℝ) + 1)) + 2) * R₀ + (1 / ((k : ℝ) + 1)) < η :=
    (le_abs_self _).trans_lt hk0
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hω k).and hM_nn)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨h_ub, hMm⟩ := hm₀ m hm
  have hfc_lp : MemLp
      (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) 2 ρ.fst :=
    MeasureTheory.memLp_of_bounded
      (ae_of_all ρ.fst fun x ↦ abs_le.mp (Real.abs_clipReal_le hMm _))
      ((Real.measurable_clipReal (M m)).comp (hf_meas m _)).aestronglyMeasurable 2
  have h_lb : 0 ≤ ProbabilityTheory.sqRisk ρ
      (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
      ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) :=
    sub_nonneg.mpr (ProbabilityTheory.sqRisk_regressionFun_le hy2 hfc_lp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_lb]
  exact h_ub.trans_lt hk_lt

end UniversalConsistency

/-! ### 3. Concrete Logarithmic / Polynomial Growth Schedule -/

section LogPolySchedule

/-- The logarithmic truncation schedule $M_m = \log(m + 2)$ and polynomial depth schedule
$L_m = \lceil m^\alpha \rceil + 1$ with $0 < \alpha < 1/3$ satisfy all growth conditions of
Theorem 1 with $\theta = (1 - 3\alpha) / 4$. -/
theorem logPolySchedule_satisfies_conditions (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    let θ : ℝ := (1 - 3 * α) / 4
    let L : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ α) + 1
    let M : ℕ → ℝ := fun m ↦ Real.log ((m : ℝ) + 2)
    0 < θ ∧ θ < 1 / 2 ∧
      Tendsto L atTop atTop ∧ Tendsto M atTop atTop ∧
      Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0) ∧
      edcnnUniversalCondition d θ L M := by
  intro θ L M
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθhalf : θ < 1 / 2 := by dsimp [θ]; linarith
  have hL_tendsto : Tendsto L atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun m ↦ ?_) hrpow
    push_cast [L]
    linarith [Nat.le_ceil ((m : ℝ) ^ α)]
  have hM_tendsto : Tendsto M atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hM_le_log : ∀ᶠ m : ℕ in atTop, M m ≤ 2 * Real.log (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (m : ℝ) + 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Nat.cast_ofNat] at h2
    exact h2
  have hlog4_div : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) ^ 4 / (m : ℝ) ^ θ) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hθ0).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    simp only [Function.comp_apply, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlog6_div :
      Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) ^ 6 / (m : ℝ) ^ (2 * θ)) atTop (nhds 0) := by
    have h :=
      (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by positivity : 0 < 2 * θ)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    simp only [Function.comp_apply, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0) := by
    have hlim4 : Tendsto (fun m : ℕ ↦ 4 * (Real.log (m : ℝ) ^ 4 / (m : ℝ) ^ θ)) atTop (nhds 0) := by
      simpa using hlog4_div.const_mul (4 : ℝ)
    refine squeeze_zero_norm' ?_ hlim4
    filter_upwards [eventually_ge_atTop 3, hM_le_log] with m hm hM_le
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_ge1 : 1 ≤ Real.log (m : ℝ) := by
      have hexp_lt3 : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_lt3
    have hM_nn : 0 ≤ M m := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hm_pos.le, ← div_eq_mul_inv,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le θ)
    have h1 : (M m) ^ 2 ≤ (2 * Real.log (m : ℝ)) ^ 2 := by gcongr
    have h2 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (m : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hlog_ge1 (by norm_num)
    linarith [show (2 * Real.log (m : ℝ)) ^ 2 = 4 * (Real.log (m : ℝ)) ^ 2 by ring]
  have huniv : edcnnUniversalCondition d θ L M := by
    rw [edcnnUniversalCondition_def]
    have hlim6 :
        Tendsto (fun m : ℕ ↦ (1440 * (3 + (d : ℝ))) * (Real.log (m : ℝ) ^ 6 / (m : ℝ) ^ (2 * θ)))
          atTop (nhds 0) := by
      simpa using hlog6_div.const_mul (1440 * (3 + (d : ℝ)))
    refine squeeze_zero_norm' ?_ hlim6
    filter_upwards [eventually_ge_atTop 3, hM_le_log] with m hm hM_le
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_ge1 : 1 ≤ Real.log (m : ℝ) := by
      have hexp_lt3 : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_lt3
    have hM_ge1 : 1 ≤ M m := by
      have h1 : Real.log (m : ℝ) ≤ M m := Real.log_le_log hm_pos (by linarith)
      linarith
    have hM_pos : 0 < M m := by linarith
    have hm_alpha_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by linarith) hα0.le
    have hL_ge2 : (2 : ℝ) ≤ (L m : ℝ) := by
      push_cast [L]
      linarith [Nat.le_ceil ((m : ℝ) ^ α)]
    have hL_le : (L m : ℝ) ≤ 3 * (m : ℝ) ^ α := by
      push_cast [L]
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le α)]
    have hL_le_pow : (L m : ℝ) ≤ (m : ℝ) ^ (α + 1) := by
      rw [Real.rpow_add hm_pos, Real.rpow_one]
      nlinarith [Real.rpow_pos_of_pos hm_pos α]
    have hlogL_le : Real.log (L m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hL_le_pow
      rw [Real.log_rpow hm_pos] at h1
      nlinarith
    have hM2_le : (M m) ^ 2 ≤ (m : ℝ) ^ 4 := by
      have hlog_lt_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hm_pos]
      have h1 : (M m) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
        have h2 : M m ≤ 2 * (m : ℝ) := by linarith
        gcongr
      have h2 : 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h3 : (2 * (m : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 := by gcongr
      linarith [show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 by ring]
    have hlogM2m_le : Real.log ((M m) ^ 2 * (m : ℝ)) ≤ 5 * Real.log (m : ℝ) := by
      have h1 : (M m) ^ 2 * (m : ℝ) ≤ (m : ℝ) ^ 5 := by
        nlinarith [sq_nonneg (m : ℝ)]
      have h2 := Real.log_le_log (mul_pos (sq_pos_of_pos hM_pos) hm_pos) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have hlogL_nn : 0 ≤ Real.log (L m : ℝ) := Real.log_nonneg (by linarith)
    have hlogM2m_nn : 0 ≤ Real.log ((M m) ^ 2 * (m : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM_ge1) (by linarith))
    have hm_pow_pos : 0 < (m : ℝ) ^ (1 - 2 * θ) := Real.rpow_pos_of_pos hm_pos _
    rw [Real.norm_of_nonneg (by positivity)]
    have hnum_le :
        (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
          Real.log ((M m) ^ 2 * (m : ℝ)) ≤
        (1440 * (3 + (d : ℝ)) * Real.log (m : ℝ) ^ 6) * (m : ℝ) ^ (3 * α) := by
      have hM4 : (M m) ^ 4 ≤ (2 * Real.log (m : ℝ)) ^ 4 := by gcongr
      have hL2 : (L m : ℝ) ^ 2 ≤ (3 * (m : ℝ) ^ α) ^ 2 := by gcongr
      have hLd : (L m : ℝ) + d ≤ (3 + (d : ℝ)) * (m : ℝ) ^ α := by nlinarith
      have hprod :
          (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
            Real.log ((M m) ^ 2 * (m : ℝ)) ≤
          (2 * Real.log (m : ℝ)) ^ 4 * (3 * (m : ℝ) ^ α) ^ 2 *
            ((3 + (d : ℝ)) * (m : ℝ) ^ α) * (2 * Real.log (m : ℝ)) * (5 * Real.log (m : ℝ)) := by
        gcongr
      refine hprod.trans_eq ?_
      have hrp : ((m : ℝ) ^ α) ^ 2 * (m : ℝ) ^ α = (m : ℝ) ^ (3 * α) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ α) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_add hm_pos]
        congr 1
        push_cast
        ring
      calc (2 * Real.log (m : ℝ)) ^ 4 * (3 * (m : ℝ) ^ α) ^ 2 *
              ((3 + (d : ℝ)) * (m : ℝ) ^ α) * (2 * Real.log (m : ℝ)) * (5 * Real.log (m : ℝ))
          = (1440 * (3 + (d : ℝ)) * Real.log (m : ℝ) ^ 6) * (((m : ℝ) ^ α) ^ 2 * (m : ℝ) ^ α) := by
              ring
        _ = (1440 * (3 + (d : ℝ)) * Real.log (m : ℝ) ^ 6) * (m : ℝ) ^ (3 * α) := by rw [hrp]
    have hden_eq : (m : ℝ) ^ (1 - 2 * θ) = (m : ℝ) ^ (3 * α) * (m : ℝ) ^ (2 * θ) := by
      rw [← Real.rpow_add hm_pos]
      congr 1
      dsimp [θ]
      ring
    rw [div_le_iff₀ hm_pow_pos]
    calc (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
          Real.log ((M m) ^ 2 * (m : ℝ))
        ≤ (1440 * (3 + (d : ℝ)) * Real.log (m : ℝ) ^ 6) * (m : ℝ) ^ (3 * α) := hnum_le
      _ = 1440 * (3 + (d : ℝ)) * (Real.log (m : ℝ) ^ 6 / (m : ℝ) ^ (2 * θ)) *
            ((m : ℝ) ^ (3 * α) * (m : ℝ) ^ (2 * θ)) := by
          have h2θ_pos : (m : ℝ) ^ (2 * θ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          field_simp
      _ = 1440 * (3 + (d : ℝ)) * (Real.log (m : ℝ) ^ 6 / (m : ℝ) ^ (2 * θ)) *
            (m : ℝ) ^ (1 - 2 * θ) := by rw [← hden_eq]
  exact ⟨hθ0, hθhalf, hL_tendsto, hM_tendsto, hM_rate, huniv⟩

/-- **Strong universal consistency under the logarithmic/polynomial schedule**: for `2 ≤ s ≤ d`,
`0 < α < 1 / 3`, `L m = ⌈m^α⌉ + 1`, `M m = log(m + 2)`, and `δ m = 1 / (m + 1)`, the truncated
approximate-ERM eDCNN estimator is strongly universally consistent. -/
theorem universal_consistency_log_poly_schedule {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    let L : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ α) + 1
    let M : ℕ → ℝ := fun m ↦ Real.log ((m : ℝ) + 2)
    let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let hδ_pos : ∀ m : ℕ, 0 < δ m := fun _ ↦ by dsimp [δ]; positivity
    IsStronglyUniversallyConsistent
      (fun m z x ↦ Real.clipReal (M m) (approxERM d (L m) s m (hδ_pos m) z x)) := by
  intro L M δ hδ_pos
  obtain ⟨hθ0, hθhalf, hL, hM, hM_rate, huniv⟩ :=
    logPolySchedule_satisfies_conditions d hα0 hα1
  exact universal_consistency_approxERM hs hsd hθ0 hθhalf hL hM hM_rate huniv hδ_pos
    tendsto_one_div_add_atTop_nhds_zero_nat

end LogPolySchedule

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness instantiating `universal_consistency_log_poly_schedule` at
`d = 2, s = 2, α = 1 / 6`. -/
theorem witness_universal_consistency_fin2 :
    let L : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ (1 / 6 : ℝ)) + 1
    let M : ℕ → ℝ := fun m ↦ Real.log ((m : ℝ) + 2)
    let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let hδ_pos : ∀ m : ℕ, 0 < δ m := fun _ ↦ by dsimp [δ]; positivity
    IsStronglyUniversallyConsistent
      (fun m z x ↦ Real.clipReal (M m) (approxERM 2 (L m) 2 m (hδ_pos m) z x)) :=
  universal_consistency_log_poly_schedule (d := 2) (s := 2)
    le_rfl le_rfl (by norm_num) (by norm_num)

/-- Non-vacuity witness for `universal_consistency_of_isExactERM` at `d = 2, s = 2, α = 1 / 6` on
the non-degenerate noisy 2-point distribution `ρ = (1/2) δ_{(0, 0)} + (1/2) δ_{(0, 1)}` on
`EuclideanSpace ℝ (Fin 2) × ℝ` (positive Bayes risk `1 / 4`, where constant functions in
`EDCNN.hypothesisSpace 2 (L m) 2` attain the exact empirical risk minimum on every sample). -/
theorem witness_universal_consistency_exactERM_fin2 :
    let L : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ (1 / 6 : ℝ)) + 1
    let M : ℕ → ℝ := fun m ↦ Real.log ((m : ℝ) + 2)
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {(0 : EuclideanSpace ℝ (Fin 2))}
    let ρ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, (0 : ℝ)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, (1 : ℝ))
    let f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin 2) × ℝ) →
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun m z _ ↦ if 0 < m then (m : ℝ)⁻¹ * ∑ i : Fin m, (z i).2 else 0
    ∃ _ : IsProbabilityMeasure ρ,
      IsCompact K ∧ ρ.fst Kᶜ = 0 ∧
        Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 ^ 2) ρ ∧
        0 < ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) ∧
        (∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 2) × ℝ),
          f_est m z ∈ EDCNN.hypothesisSpace 2 (L m) 2) ∧
        (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ), ∀ᶠ m : ℕ in atTop,
          IsExactERM (EDCNN.hypothesisSpace 2 (L m) 2)
            (fun i : Fin m ↦ ω i.val) (f_est m (fun i : Fin m ↦ ω i.val))) ∧
        (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
          Tendsto
            (fun m ↦
              ProbabilityTheory.sqRisk ρ
                  (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
                ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))
            atTop (nhds 0)) := by
  intro L M K ρ f_est
  have hK : IsCompact K := isCompact_singleton
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let _ : IsProbabilityMeasure ρ := hρ_prob
  have hsupp : ρ.fst Kᶜ = 0 := by
    rw [Measure.fst_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl]
    simp [ρ]
  have hy2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 ^ 2) ρ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hmem : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 2) × ℝ),
      f_est m z ∈ EDCNN.hypothesisSpace 2 (L m) 2 := by
    intro m z
    have hL1 : 1 ≤ L m := by dsimp [L]; omega
    exact EDCNN.const_mem_hypothesisSpace hL1 (by omega) _
  have hae_supp : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      ∀ i : ℕ, (ω i).1 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hproj : MeasurePreserving (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ ↦ ω i)
        (Measure.infinitePi fun _ : ℕ ↦ ρ) ρ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) i
    have hm_set : MeasurableSet (Prod.fst ⁻¹' Kᶜ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl.preimage measurable_fst
    have hpre : (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ ↦ ω i) ⁻¹' (Prod.fst ⁻¹' Kᶜ) =
        {ω : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ | ¬ (ω i).1 = 0} := by
      ext ω; simp [K]
    rw [ae_iff, ← hpre, hproj.measure_preimage hm_set.nullMeasurableSet,
      ← Measure.fst_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl]
    exact hsupp
  have herm_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ), ∀ᶠ m : ℕ in atTop,
      IsExactERM (EDCNN.hypothesisSpace 2 (L m) 2)
        (fun i : Fin m ↦ ω i.val) (f_est m (fun i : Fin m ↦ ω i.val)) := by
    filter_upwards [hae_supp] with ω hω
    filter_upwards [eventually_ge_atTop 1] with m hm
    let z : Fin m → EuclideanSpace ℝ (Fin 2) × ℝ := fun i ↦ ω i.val
    refine ⟨hmem m z, fun g _ ↦ ?_⟩
    have hm_pos : 0 < m := by omega
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set c : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, (z i).2
    have hfest_eq : f_est m z = fun _ ↦ c := by
      ext _; simp [f_est, hm_pos, c]
    have hgx_eq : ∀ i : Fin m, (g (z i).1 - (z i).2) ^ 2 = (g 0 - (z i).2) ^ 2 := fun i ↦ by
      rw [show (z i).1 = (0 : EuclideanSpace ℝ (Fin 2)) from hω i.val]
    have hsum_c : ∑ i : Fin m, (c - (z i).2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [c]
      rw [← mul_assoc, mul_inv_cancel₀ hm_r.ne', one_mul, sub_self]
    have hid : ∑ i : Fin m, (g 0 - (z i).2) ^ 2 =
        ∑ i : Fin m, (c - (z i).2) ^ 2 + (m : ℝ) * (g 0 - c) ^ 2 := by
      calc ∑ i : Fin m, (g 0 - (z i).2) ^ 2
          = ∑ i : Fin m, ((c - (z i).2) ^ 2 + 2 * (g 0 - c) * (c - (z i).2) + (g 0 - c) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = (∑ i : Fin m, (c - (z i).2) ^ 2) +
              2 * (g 0 - c) * (∑ i : Fin m, (c - (z i).2)) +
              ∑ _ : Fin m, (g 0 - c) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i : Fin m, (c - (z i).2) ^ 2 + (m : ℝ) * (g 0 - c) ^ 2 := by
              rw [hsum_c, mul_zero, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [ProbabilityTheory.empiricalSqRisk_def,
      ProbabilityTheory.empiricalExpectation_def]
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_r.le)
    rw [hfest_eq, Finset.sum_congr rfl fun i _ ↦ hgx_eq i, hid]
    exact le_add_of_nonneg_right (mul_nonneg hm_r.le (sq_nonneg _))
  obtain ⟨hθ0, hθhalf, hL, hM, hM_rate, huniv⟩ :=
    logPolySchedule_satisfies_conditions 2 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)
  have hcons := universal_consistency_of_isExactERM (d := 2) (s := 2) le_rfl le_rfl
    hθ0 hθhalf hL hM hM_rate huniv f_est hmem hK ρ hsupp hy2 herm_ae
  have hbayes_pos : 0 < ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ) := by
    rw [ProbabilityTheory.sqRisk_def]
    have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (ProbabilityTheory.regressionFun ρ p.1 - p.2) ^ 2) :=
      (((ProbabilityTheory.measurable_regressionFun ρ).comp measurable_fst).sub
        measurable_snd).pow_const 2 |>.stronglyMeasurable
    have hi0 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (ProbabilityTheory.regressionFun ρ p.1 - p.2) ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0, (0 : ℝ))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hi1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (ProbabilityTheory.regressionFun ρ p.1 - p.2) ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0, (1 : ℝ))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    dsimp only [ρ]
    rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hsm, integral_dirac' _ _ hsm]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    nlinarith [sq_nonneg (ProbabilityTheory.regressionFun ρ 0 - 1 / 2)]
  exact ⟨hρ_prob, hK, hsupp, hy2, hbayes_pos, hmem, herm_ae, hcons⟩

end Witnesses

end Papers.arxiv_2106_12498

end
