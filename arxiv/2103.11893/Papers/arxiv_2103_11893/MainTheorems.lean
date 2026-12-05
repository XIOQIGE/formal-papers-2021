module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SphericalProjection
public import Papers.arxiv_2103_11893.Deterministic
public import Papers.arxiv_2103_11893.ExactRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Probabilistic Recovery Guarantees for Thresholding Greedy Pursuit

This module formalizes the three main probabilistic theorems of Hai Le and Alexei Novikov,
"Thresholding Greedy Pursuit for Sparse Recovery Problems" (`arXiv:2103.11893v1`), Section 1.4
and Section 3:

## Main Declarations

* `Papers.arxiv_2103_11893.probReal_noiseEventBound_ge`: union bound establishing that the
  favorable correlation event `\mathcal{O}` (`noiseEventBound A (e ω) c₀`) holds with probability
  at least `1 - 2 / N ^ κ` for `c₀ = √(2 (γ + κ))` and `K ≤ N ^ γ`.
* `Papers.arxiv_2103_11893.no_phantom_signal`: Theorem 1.1,
  proving that under pure spherical noise (`x = 0`), `tgpOutput A (e ω) τ = ∅` with probability
  at least `1 - 2 / N ^ κ` whenever `τ ≥ c₀ √(log N) / √N`.
* `Papers.arxiv_2103_11893.no_false_discoveries`: Theorem 1.2,
  proving that for an `M`-sparse signal `x` under mutual incoherence and sample-complexity bounds,
  `tgpOutput A (b ω) τ ⊆ support x` with probability at least `1 - 2 / N ^ κ`.
* `Papers.arxiv_2103_11893.exact_recovery_of_noiseThresholdFactor`: sharp exact support recovery
  `tgpOutput A (b ω) τ = support x` with probability at least `1 - 2 / N ^ κ` under the sharp
  noise-to-signal threshold `‖e‖₂ ≤ f(M, τ) min_{i ∈ supp(x)} |x_i|`.
* `Papers.arxiv_2103_11893.exact_recovery`: Theorem 1.3, proving
  exact support recovery `tgpOutput A (b ω) τ = support x` with probability at least
  `1 - 2 / N ^ κ` when `‖e‖₂ ≤ 0.03 √M min_{i ∈ supp(x)} |x_i|`.
* `Papers.arxiv_2103_11893.exists_nonvacuous_exact_recovery_instance`: constructive
  intended-domain non-vacuity witness jointly satisfying all hypotheses of the main theorems.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Matrix

noncomputable section

/-! ### High-Probability Union Bound on the Noise Event `\mathcal{O}` -/

private lemma exp_neg_half_sq_c0_mul_sqrt_log {N : ℕ} {γ κ : ℝ}
    (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hκ : 0 < κ) :
    Real.exp (-((Real.sqrt (2 * (γ + κ)) * Real.sqrt (Real.log N)) ^ 2) / 2) =
      (N : ℝ) ^ (-(γ + κ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h2gk : 0 ≤ 2 * (γ + κ) := by linarith
  rw [mul_pow, Real.sq_sqrt h2gk, Real.sq_sqrt hlog]
  have hexp_arg : -(2 * (γ + κ) * Real.log N) / 2 = Real.log N * (-(γ + κ)) := by ring
  rw [hexp_arg, Real.rpow_def_of_pos hN_pos]

/-- **Union bound on the correlation event `\mathcal{O}` (`\label{eq:rotational}`, Section 3.1)**:
if `A : Matrix (Fin N) (Fin K) ℂ` has unit-norm columns, `K ≤ N ^ γ`, `c₀ = √(2 (γ + κ))`, and the
normalized direction `TauCeti.sphereDirection e₀ (e ω)` is uniformly distributed on the unit sphere
of `EuclideanSpace ℂ (Fin N)`, then `noiseEventBound A (e ω) c₀` holds with probability at least
`1 - 2 / N ^ κ`. -/
theorem probReal_noiseEventBound_ge {N K : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Matrix (Fin N) (Fin K) ℂ} {e : Ω₀ → EuclideanSpace ℂ (Fin N)}
    {e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    {γ κ c₀ : ℝ} (hN : 1 ≤ N) (hA : HasUnitColumns A) (hγ : 0 ≤ γ)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ γ) (hκ : 0 < κ) (hc₀ : c₀ = Real.sqrt (2 * (γ + κ)))
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) P) :
    1 - 2 / (N : ℝ) ^ κ ≤ P.real {ω | noiseEventBound A (e ω) c₀} := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hc₀_nonneg : 0 ≤ c₀ := by rw [hc₀]; exact Real.sqrt_nonneg _
  let t : ℝ := c₀ * Real.sqrt (Real.log N)
  have ht_nonneg : 0 ≤ t := mul_nonneg hc₀_nonneg (Real.sqrt_nonneg _)
  let bad : Fin K → Set Ω₀ := fun i ↦
    {ω | (t / Real.sqrt N) * ‖e ω‖ ≤ ‖⟪col A i, e ω⟫_ℂ‖}
  have hcomp_sub : {ω | noiseEventBound A (e ω) c₀}ᶜ ⊆ ⋃ i : Fin K, bad i := by
    intro ω hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, noiseEventBound_def, not_forall, not_le]
      at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [bad, Set.mem_ofPred_eq, t]
    have hmul : c₀ * Real.sqrt (Real.log N) / Real.sqrt N * ‖e ω‖ =
        c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) * ‖e ω‖ := by ring
    rw [hmul]
    exact hi.le
  have hbad_i : ∀ i : Fin K, P.real (bad i) ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    intro i
    have hv : ‖col A i‖ ≤ 1 := (hA i).le
    simpa [bad] using measureReal_norm_inner_ge_of_hasLaw_sphereDirection_le
      (by simpa using hN) he hv ht_nonneg
  have hbad_union : P.real (⋃ i : Fin K, bad i) ≤ (K : ℝ) * (2 * Real.exp (-t ^ 2 / 2)) := by
    calc
      P.real (⋃ i : Fin K, bad i)
          ≤ ∑ i : Fin K, P.real (bad i) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _i : Fin K, 2 * Real.exp (-t ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ ↦ hbad_i i
      _ = (K : ℝ) * (2 * Real.exp (-t ^ 2 / 2)) := by simp
  have hexp : Real.exp (-t ^ 2 / 2) = (N : ℝ) ^ (-(γ + κ)) := by
    dsimp [t]
    rw [hc₀]
    exact exp_neg_half_sq_c0_mul_sqrt_log hN hγ hκ
  have hK_bound : (K : ℝ) * (2 * Real.exp (-t ^ 2 / 2)) ≤ 2 / (N : ℝ) ^ κ := by
    rw [hexp]
    calc
      (K : ℝ) * (2 * (N : ℝ) ^ (-(γ + κ)))
          ≤ (N : ℝ) ^ γ * (2 * (N : ℝ) ^ (-(γ + κ))) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * ((N : ℝ) ^ γ * (N : ℝ) ^ (-(γ + κ))) := by ring
      _ = 2 * (N : ℝ) ^ (γ + -(γ + κ)) := by
        rw [← Real.rpow_add hN_pos]
      _ = 2 * (N : ℝ) ^ (-κ) := by ring_nf
      _ = 2 / (N : ℝ) ^ κ := by rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv]
  have hcompl_le : P.real {ω | noiseEventBound A (e ω) c₀}ᶜ ≤ 2 / (N : ℝ) ^ κ :=
    (measureReal_mono hcomp_sub).trans (hbad_union.trans hK_bound)
  have huniv :
      P.real ({ω | noiseEventBound A (e ω) c₀} ∪ {ω | noiseEventBound A (e ω) c₀}ᶜ) = 1 := by
    rw [Set.union_compl_self, probReal_univ]
  have hunion_le :
      P.real ({ω | noiseEventBound A (e ω) c₀} ∪ {ω | noiseEventBound A (e ω) c₀}ᶜ) ≤
        P.real {ω | noiseEventBound A (e ω) c₀} + P.real {ω | noiseEventBound A (e ω) c₀}ᶜ :=
    measureReal_union_le _ _
  linarith

/-! ### Theorem 1.1: No Phantom Signal -/

/-- **Theorem 1.1 (No Phantom Signal)** (`\label{theorem:nophantom}`, Section 1.4 & Section 3.1):
let `A : Matrix (Fin N) (Fin K) ℂ` have unit-norm columns with `K ≤ N ^ γ`. Suppose there is no
signal (`x = 0`, so `b = e`) and the normalized direction `e / ‖e‖₂` is uniformly distributed on
the unit sphere. For any `κ > 0`, taking `c₀ = √(2 (γ + κ))`, for every `τ > 0` with
`τ ≥ c₀ √(log N) / √N`, the output `Ω = tgpOutput A e τ` of the TGP algorithm is empty with
probability at least `1 - 2 / N ^ κ`. -/
theorem no_phantom_signal {N K : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Matrix (Fin N) (Fin K) ℂ} {e : Ω₀ → EuclideanSpace ℂ (Fin N)}
    {e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    {γ κ : ℝ} (hN : 1 ≤ N) (hA : HasUnitColumns A) (hγ : 0 ≤ γ)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ γ) (hκ : 0 < κ)
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) P) :
    ∃ c₀ : ℝ, c₀ = Real.sqrt (2 * (γ + κ)) ∧
      ∀ {τ : ℝ}, 0 < τ → c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ →
        1 - 2 / (N : ℝ) ^ κ ≤ P.real {ω | tgpOutput A (e ω) τ = ∅} := by
  refine ⟨Real.sqrt (2 * (γ + κ)), rfl, fun {τ} hτ_pos hτ ↦ ?_⟩
  have hprob := probReal_noiseEventBound_ge hN hA hγ hK hκ rfl he
  have hsub : {ω | noiseEventBound A (e ω) (Real.sqrt (2 * (γ + κ)))} ⊆
      {ω | tgpOutput A (e ω) τ = ∅} := fun ω hO ↦
    tgpOutput_eq_empty_of_noiseEventBound hτ_pos hτ hO
  exact hprob.trans (measureReal_mono hsub)

/-! ### Theorem 1.2: No False Discoveries -/

/-- **Theorem 1.2 (No False Discoveries)** (`\label{theorem:nofalse}`, Section 1.4 & Section 3.2):
under the hypotheses of Theorem 1.1 with mutual coherence `μ = mutualCoherence A`,
`τ = √((4/3)(μ/4 + c₀² log N / N))`, an `M`-sparse signal `x` (`|supp(x)| ≤ M`) solving
`A x + e = b`, and `M ≤ min {1 / (4 μ), √N / (4 c₀ √(log N))}`, the TGP output satisfies
`Ω ⊆ supp(x)` with probability at least `1 - 2 / N ^ κ`. -/
theorem no_false_discoveries {N K M : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Matrix (Fin N) (Fin K) ℂ} {x : Fin K → ℂ}
    {b e : Ω₀ → EuclideanSpace ℂ (Fin N)}
    {e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    {γ κ c₀ τ : ℝ}
    (hN : 1 ≤ N) (hA : HasUnitColumns A) (hγ : 0 ≤ γ)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ γ) (hκ : 0 < κ)
    (hc₀ : c₀ = Real.sqrt (2 * (γ + κ)))
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) P)
    (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N)
    (hx : (support x).card ≤ M)
    (hb : ∀ ω, b ω = WithLp.toLp 2 (A *ᵥ x) + e ω)
    (hτ : τ = tgpTau A c₀) :
    1 - 2 / (N : ℝ) ^ κ ≤ P.real {ω | tgpOutput A (b ω) τ ⊆ support x} := by
  have hc₀_nonneg : 0 ≤ c₀ := by rw [hc₀]; exact Real.sqrt_nonneg _
  have hM_noise := mul_noise_rate_le_quarter hN hM_N
  have hprob := probReal_noiseEventBound_ge hN hA hγ hK hκ hc₀ he
  have hsub : {ω | noiseEventBound A (e ω) c₀} ⊆
      {ω | tgpOutput A (b ω) τ ⊆ support x} := fun ω hO ↦
    tgpOutput_subset_support_of_noiseEventBound hN hA hc₀_nonneg hM hM_coh hM_noise hx (hb ω) hτ hO
  exact hprob.trans (measureReal_mono hsub)

/-! ### Theorem 1.3: Exact Recovery -/

/-- **Sharp Exact Recovery** (Remark after Theorem 1.3, and
eqs. (20)–(21) `\label{eq:noisestrength}`, Section 1.4 & Section 3.3):
under the hypotheses of Theorem 1.2 with `2 ≤ N`, `M ≤ min {1 / (4 μ), √N / (4 c₀ √(log N))}`, and
`τ = √((4/3)(μ/4 + c₀² log N / N))`, if the noise strength satisfies
`‖e‖₂ ≤ f(M, τ) min_{i ∈ supp(x)} |x_i|`, then TGP recovers the exact support
`Ω = supp(x)` with probability at least `1 - 2 / N ^ κ`. -/
theorem exact_recovery_of_noiseThresholdFactor {N K M : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Matrix (Fin N) (Fin K) ℂ} {x : Fin K → ℂ}
    {b e : Ω₀ → EuclideanSpace ℂ (Fin N)}
    {e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    {γ κ c₀ τ : ℝ}
    (hN : 2 ≤ N) (hA : HasUnitColumns A) (hγ : 0 ≤ γ)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ γ) (hκ : 0 < κ)
    (hc₀ : c₀ = Real.sqrt (2 * (γ + κ)))
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) P)
    (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N)
    (hx : (support x).card ≤ M)
    (hb : ∀ ω, b ω = WithLp.toLp 2 (A *ᵥ x) + e ω)
    (hτ : τ = tgpTau A c₀)
    (hnoise : ∀ ω, ∀ i ∈ support x, ‖e ω‖ ≤ noiseThresholdFactor M τ * ‖x i‖) :
    1 - 2 / (N : ℝ) ^ κ ≤ P.real {ω | tgpOutput A (b ω) τ = support x} := by
  have hN1 : 1 ≤ N := by omega
  have hc₀_pos : 0 < c₀ := by rw [hc₀]; positivity
  have hM_noise := mul_noise_rate_le_quarter hN1 hM_N
  have hτ_le : τ ≤ 1 / Real.sqrt (6 * M) :=
    tau_le_inv_sqrt_six_mul hN1 hM hc₀_pos.le hM_coh hM_N hτ
  have hτ_pos : 0 < τ := by
    have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < (N : ℝ))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hμ_nonneg : 0 ≤ mutualCoherence A := mutualCoherence_nonneg A
    have hrad_pos : 0 < (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
      positivity
    rw [hτ, tgpTau_def]
    exact Real.sqrt_pos.mpr hrad_pos
  have hc₀_τ : c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ :=
    c₀_mul_sqrt_log_div_sqrt_le_tau hN1 hτ
  have hprob := probReal_noiseEventBound_ge hN1 hA hγ hK hκ hc₀ he
  have hsub : {ω | noiseEventBound A (e ω) c₀} ⊆
      {ω | tgpOutput A (b ω) τ = support x} := by
    intro ω hO
    have hnofalse := tgpOutput_subset_support_of_noiseEventBound
      hN1 hA hc₀_pos.le hM hM_coh hM_noise hx (hb ω) hτ hO
    have hcorr : ∀ i : Fin K, ‖⟪col A i, e ω⟫_ℂ‖ ≤ τ * ‖e ω‖ := fun i ↦
      (hO i).trans (mul_le_mul_of_nonneg_right hc₀_τ (norm_nonneg _))
    exact tgpOutput_eq_support_of_subset_and_noiseThresholdFactor
      hnofalse hA hM hM_coh hx (hb ω) hτ_pos hτ_le hcorr (hnoise ω)
  exact hprob.trans (measureReal_mono hsub)

/-- **Theorem 1.3 (Exact Recovery)** (`\label{theorem:exact}`, Section 1.4 & Section 3.3):
under the hypotheses of Theorem 1.2 with `2 ≤ N`, `M ≤ min {1 / (4 μ), √N / (4 c₀ √(log N))}`, and
`τ = √((4/3)(μ/4 + c₀² log N / N))`, if the noise strength satisfies
`‖e‖₂ ≤ 0.03 √M min_{i ∈ supp(x)} |x_i|`, then TGP recovers the exact support
`Ω = supp(x)` with probability at least `1 - 2 / N ^ κ`. -/
theorem exact_recovery {N K M : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {A : Matrix (Fin N) (Fin K) ℂ} {x : Fin K → ℂ}
    {b e : Ω₀ → EuclideanSpace ℂ (Fin N)}
    {e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    {γ κ c₀ τ : ℝ}
    (hN : 2 ≤ N) (hA : HasUnitColumns A) (hγ : 0 ≤ γ)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ γ) (hκ : 0 < κ)
    (hc₀ : c₀ = Real.sqrt (2 * (γ + κ)))
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) P)
    (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N)
    (hx : (support x).card ≤ M)
    (hb : ∀ ω, b ω = WithLp.toLp 2 (A *ᵥ x) + e ω)
    (hτ : τ = tgpTau A c₀)
    (hnoise : ∀ ω, ∀ i ∈ support x, ‖e ω‖ ≤ (3 / 100 : ℝ) * Real.sqrt M * ‖x i‖) :
    1 - 2 / (N : ℝ) ^ κ ≤ P.real {ω | tgpOutput A (b ω) τ = support x} := by
  have hN1 : 1 ≤ N := by omega
  have hc₀_pos : 0 < c₀ := by rw [hc₀]; positivity
  have hτ_le : τ ≤ 1 / Real.sqrt (6 * M) :=
    tau_le_inv_sqrt_six_mul hN1 hM hc₀_pos.le hM_coh hM_N hτ
  have hτ_pos : 0 < τ := by
    have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < (N : ℝ))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hμ_nonneg : 0 ≤ mutualCoherence A := mutualCoherence_nonneg A
    have hrad_pos : 0 < (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
      positivity
    rw [hτ, tgpTau_def]
    exact Real.sqrt_pos.mpr hrad_pos
  have hlt := three_hundredths_sqrt_lt_noiseThresholdFactor hM hτ_pos hτ_le
  refine exact_recovery_of_noiseThresholdFactor hN hA hγ hK hκ hc₀ he hM hM_coh hM_N hx hb hτ
    fun ω i hi ↦ ?_
  have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr ((mem_support_iff x i).mp hi)
  exact (hnoise ω i hi).trans (mul_le_mul_of_nonneg_right hlt.le hxi_pos.le)

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- **Concrete intended-domain non-vacuity witness**: for `N = K = 1024`, `M = 1`, `γ = κ = 1`,
`c₀ = 2`, orthonormal measurement matrix `A = 1`, `1`-sparse signal `x = Pi.single 0 100`, and
uniform spherical unit-norm noise `e`, all hypotheses of `exact_recovery` hold jointly on a
nontrivial probability space, yielding
`P.real {ω | tgpOutput A (b ω) τ = support x} ≥ 1 - 2 / 1024`. -/
theorem exists_nonvacuous_exact_recovery_instance :
    ∃ (N K M : ℕ) (A : Matrix (Fin N) (Fin K) ℂ) (x : Fin K → ℂ)
      (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → EuclideanSpace ℂ (Fin N))
      (e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (γ κ c₀ τ : ℝ),
      2 ≤ N ∧ HasUnitColumns A ∧ 0 ≤ γ ∧ (K : ℝ) ≤ (N : ℝ) ^ γ ∧ 0 < κ ∧
      c₀ = Real.sqrt (2 * (γ + κ)) ∧
      HasLaw (fun u ↦ TauCeti.sphereDirection e₀ (e u))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) ∧
      1 ≤ M ∧ (M : ℝ) * mutualCoherence A ≤ 1 / 4 ∧
      (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N ∧
      (support x).card ≤ M ∧ τ = tgpTau A c₀ ∧
      (∀ u, ∀ i ∈ support x, ‖e u‖ ≤ (3 / 100 : ℝ) * Real.sqrt M * ‖x i‖) ∧
      1 - 2 / (N : ℝ) ^ κ ≤
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).real
          {u | tgpOutput A (WithLp.toLp 2 (A *ᵥ x) + e u) τ = support x} := by
  let N : ℕ := 1024
  let A : Matrix (Fin N) (Fin N) ℂ := 1
  let x : Fin N → ℂ := Pi.single ⟨0, by norm_num⟩ (100 : ℂ)
  let e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → EuclideanSpace ℂ (Fin N) :=
    fun u ↦ (u : EuclideanSpace ℂ (Fin N))
  let e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by norm_num⟩ 1, by simp⟩
  let τ : ℝ := tgpTau A 2
  have hN : 2 ≤ N := by norm_num
  have hcol : ∀ k : Fin N, col A k = EuclideanSpace.single k 1 := fun k ↦ by
    ext r
    simp [A, col_apply, Matrix.one_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hA : HasUnitColumns A := fun i ↦ by rw [hcol i]; simp
  have hμ0 : mutualCoherence A = 0 := by
    apply le_antisymm _ (mutualCoherence_nonneg A)
    change ((Finset.univ.sup fun p : Fin N × Fin N ↦
      if p.1 ≠ p.2 then ‖⟪col A p.1, col A p.2⟫_ℂ‖₊ else 0 : ℝ≥0) : ℝ) ≤ ((0 : ℝ≥0) : ℝ)
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p _
    split_ifs with hp
    · rw [hcol p.1, hcol p.2, EuclideanSpace.inner_single_left, EuclideanSpace.single,
        PiLp.single_apply]
      simp [hp]
    · exact le_rfl
  have hdir : (fun u : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      TauCeti.sphereDirection e₀ (e u)) = id :=
    funext fun u ↦ TauCeti.sphereDirection_coe e₀ u
  have he_law : HasLaw (fun u ↦ TauCeti.sphereDirection e₀ (e u))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) := by
    rw [hdir]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hc₀ : (2 : ℝ) = Real.sqrt (2 * (1 + 1)) := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog_bound : Real.log (1024 : ℝ) ≤ 10 := by
    have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [h1024, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    norm_num
    linarith
  have hM_N : ((1 : ℕ) : ℝ) * (4 * 2 * Real.sqrt (Real.log N)) ≤ Real.sqrt N := by
    dsimp [N]
    push_cast
    have hsqrt_log : Real.sqrt (Real.log 1024) ≤ 4 := by
      rw [← show Real.sqrt (4 ^ 2) = 4 from Real.sqrt_sq (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_1024 : Real.sqrt 1024 = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hx_supp : support x = {⟨0, by norm_num⟩} := by
    ext i
    simp only [mem_support_iff, Finset.mem_singleton]
    by_cases hi : i = ⟨0, by norm_num⟩
    · subst hi; simp [x]
    · simp only [x, Pi.single_apply, hi, ↓reduceIte, ne_eq, not_true_eq_false]
  have hx_card : (support x).card ≤ 1 := by rw [hx_supp]; simp
  have hnoise : ∀ u, ∀ i ∈ support x, ‖e u‖ ≤ (3 / 100 : ℝ) * Real.sqrt (1 : ℕ) * ‖x i‖ := by
    intro u i hi
    rw [hx_supp, Finset.mem_singleton] at hi
    subst hi
    have hu : ‖e u‖ = 1 := norm_eq_of_mem_sphere u
    rw [hu]
    simp only [x, Pi.single_eq_same, Complex.norm_ofNat, Nat.cast_one, Real.sqrt_one, mul_one]
    norm_num
  refine ⟨N, N, 1, A, x, e, e₀, 1, 1, 2, τ, hN, hA, zero_le_one, by simp, zero_lt_one,
    hc₀, he_law, le_rfl, by simp [hμ0], hM_N, hx_card, rfl, hnoise, ?_⟩
  exact exact_recovery hN hA zero_le_one (by simp) zero_lt_one hc₀ he_law le_rfl
    (by simp [hμ0]) hM_N hx_card (fun _ ↦ rfl) rfl hnoise

end

end Papers.arxiv_2103_11893
