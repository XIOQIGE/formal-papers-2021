module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.BurnIn
public import Papers.arxiv_2102_05279.MagCouplingTail
public import Papers.arxiv_2102_05279.PostMagDrift

/-!
# Post-Magnetization Interior-Region Exit Bound

This module develops the path-space support, marginal disintegration, deterministic walk-exit
reduction, and finite-`n` interior-overlap exit tail bound (`\mathbb{P}(H_i^c) \le O(t_4 / n)`)
used in the upper-bound proof (`\thlabel{upperbound}`) of Heejune Kim, *Cutoff phenomenon of the
Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`).

## Main declarations

- **Almost-sure step support**: `ae_glauberMatrix_ne_zero`, `ae_postMagAbsorbedMatrix_ne_zero`,
  `ae_glauberMatrix_fst_postMagAbsorbedKernel`, `ae_glauberMatrix_snd_postMagAbsorbedKernel`.
- **Finite-support disintegration and time-`s` marginals**:
  `markovChainLaw_real_eq_sum_of_isProbDist`,
  `markovChainLaw_postMagAbsorbedKernel_eval_fst_real`,
  `markovChainLaw_postMagAbsorbedKernel_eval_snd_real`.
- **Deterministic exit and walk occupation bounds**:
  `halfSubMag_gt_of_not_inThetaBlock`, `card_filter_half_le_of_step_le_one`.
- **Finite-`n` `H_i^c` exit tail bound**: `prob_exit_inThetaBlock_le`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`), Section `\label{section5}`,
proof of Theorem `\thlabel{upperbound}` (lines 887–934):
- Reduction from `¬ InThetaBlock` to large subset magnetizations `halfSubMag`:
  `halfSubMag_gt_of_not_inThetaBlock`.
- Discrete occupation-time walk argument on `range (t₄ + 1)`:
  `card_filter_half_le_of_step_le_one`.
- First claim $\mathbb{P}_{\tilde\sigma,\sigma'}(H_i^c) \le \gamma\,O(1/n)$:
  `prob_exit_inThetaBlock_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Almost-sure step support under `markovChainLaw` -/

section StepSupport

private lemma ae_matrix_ne_zero_of_kernel {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : Matrix S S ℝ) (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : ∀ p q, P p q = 0 → κ p {q} = 0) (ν : Measure S) [SFinite ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν κ), P (ω t) (ω (t + 1)) ≠ 0 := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let μ := markovChainLaw ν κ
  let bad : Finset (S × S) := Finset.univ.filter fun pq ↦ P pq.1 pq.2 = 0
  have hsub : {ω : ℕ → S | P (ω t) (ω (t + 1)) = 0} ⊆
      ⋃ pq ∈ bad, ({ω : ℕ → S | ω t = pq.1} ∩ (fun ω ↦ ω (t + 1)) ⁻¹' {pq.2}) :=
    fun ω hω ↦ Set.mem_iUnion₂.mpr
      ⟨(ω t, ω (t + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl, rfl⟩
  have hzero : ∀ pq ∈ bad,
      μ ({ω : ℕ → S | ω t = pq.1} ∩ (fun ω ↦ ω (t + 1)) ⁻¹' {pq.2}) = 0 := by
    rintro ⟨p, q⟩ hpq
    have hmat0 : P p q = 0 := (Finset.mem_filter.mp hpq).2
    have hB : MeasurableSet[Filtration.piLE t] {ω : ℕ → S | ω t = p} :=
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) t) (measurableSet_singleton p)
    have hBm0 : MeasurableSet {ω : ℕ → S | ω t = p} := Filtration.le _ t _ hB
    rw [Measure.markovChainLaw_inter_preimage_eval_succ ν κ t hB (measurableSet_singleton q)]
    refine setLIntegral_eq_zero hBm0 fun ω (hω : ω t = p) ↦ ?_
    change κ (ω t) {q} = 0
    rw [hω, hκ p q hmat0]
  have hnull : μ {ω | ¬ P (ω t) (ω (t + 1)) ≠ 0} = 0 := by
    simpa only [not_not] using nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero hzero)))
  exact ae_iff.mpr hnull

/-- Along `markovChainLaw ν (glauberKernel hn β)`, every transition `(ω t, ω (t + 1))` has
nonzero probability under `glauberMatrix` almost surely. -/
theorem ae_glauberMatrix_ne_zero {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ν : Measure (Config sizes)) [SFinite ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (glauberKernel hn β)),
      glauberMatrix sizes β (ω t) (ω (t + 1)) ≠ 0 :=
  ae_matrix_ne_zero_of_kernel (glauberMatrix sizes β) (glauberKernel hn β)
    (fun p q hpq ↦ by rw [glauberKernel_apply_singleton, hpq, ENNReal.ofReal_zero]) ν t

/-- Along `markovChainLaw ν (postMagAbsorbedKernel hn β ref)`, every transition
`(ω t, ω (t + 1))` has nonzero probability under `postMagAbsorbedMatrix` almost surely. -/
theorem ae_postMagAbsorbedMatrix_ne_zero {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (ν : Measure (Config sizes × Config sizes)) [SFinite ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (postMagAbsorbedKernel hn β ref)),
      postMagAbsorbedMatrix sizes β ref (ω t) (ω (t + 1)) ≠ 0 :=
  ae_matrix_ne_zero_of_kernel (postMagAbsorbedMatrix sizes β ref)
    (postMagAbsorbedKernel hn β ref)
    (fun p q hpq ↦ by rw [postMagAbsorbedKernel_apply_singleton, hpq, ENNReal.ofReal_zero]) ν t

/-- Along `markovChainLaw ν (postMagAbsorbedKernel hn β ref)`, the first coordinate's transition
`((ω t).1, (ω (t + 1)).1)` has nonzero `glauberMatrix` weight almost surely. -/
theorem ae_glauberMatrix_fst_postMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (ν : Measure (Config sizes × Config sizes)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (postMagAbsorbedKernel hn β ref)),
      glauberMatrix sizes β (ω t).1 (ω (t + 1)).1 ≠ 0 := by
  have hae := ae_glauberMatrix_ne_zero hn β (ν.map Prod.fst) t
  rw [← (markovChainLaw_postMagAbsorbedKernel_marginals hn β ref ν).1] at hae
  exact ae_of_ae_map (Measurable.of_eval fun n ↦
    measurable_fst.comp (measurable_pi_apply n)).aemeasurable hae

/-- Along `markovChainLaw ν (postMagAbsorbedKernel hn β ref)`, the second coordinate's transition
`((ω t).2, (ω (t + 1)).2)` has nonzero `glauberMatrix` weight almost surely. -/
theorem ae_glauberMatrix_snd_postMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (ν : Measure (Config sizes × Config sizes)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (postMagAbsorbedKernel hn β ref)),
      glauberMatrix sizes β (ω t).2 (ω (t + 1)).2 ≠ 0 := by
  have hae := ae_glauberMatrix_ne_zero hn β (ν.map Prod.snd) t
  rw [← (markovChainLaw_postMagAbsorbedKernel_marginals hn β ref ν).2] at hae
  exact ae_of_ae_map (Measurable.of_eval fun n ↦
    measurable_snd.comp (measurable_pi_apply n)).aemeasurable hae

end StepSupport

/-! ### 2. Finite-support disintegration and time-`s` marginals -/

section DisintegrationAndMarginals

/-- Disintegration of `markovChainLaw` started at a finite probability distribution `hξ.toPMF`. -/
theorem markovChainLaw_real_eq_sum_of_isProbDist {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] {ξ : S → ℝ}
    (hξ : IsProbDist ξ) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    (markovChainLaw hξ.toPMF.toMeasure κ).real E =
      ∑ p : S, ξ p * (markovChainLaw (Measure.dirac p) κ).real E := by
  rw [Measure.real_def, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p),
      hξ.toPMF_apply p, Kernel.markovChainKernel_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hξ.nonneg p), Measure.real_def, mul_comm]
  · intro p _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

private lemma pow_glauberKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (k : ℕ) (σ τ : Config sizes) :
    (glauberKernel hn β ^ k) σ {τ} = ENNReal.ofReal ((glauberMatrix sizes β ^ k) σ τ) := by
  have hval : (glauberRowStochastic hn β).val.map (NNReal.toRealHom : ℝ≥0 →+* ℝ) =
      glauberMatrix sizes β := by
    ext a b; exact glauberRowStochastic_val_coe hn β a b
  rw [glauberKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (((isStochasticMatrix_glauberMatrix hn β).pow k).nonneg σ τ)]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mk, SubmonoidClass.coe_pow]
  change (((glauberRowStochastic hn β).val ^ k).map NNReal.toRealHom) σ τ = _
  rw [Matrix.map_pow, hval]

private lemma markovChainLaw_glauberKernel_eval_real_eq {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ν : Measure (Config sizes)} [IsFiniteMeasure ν]
    {σ₀ : Config sizes} {t₀ : ℕ}
    (hν : ∀ τ, ν {τ} = ENNReal.ofReal ((glauberMatrix sizes β ^ t₀) σ₀ τ))
    (s : ℕ) (η : Config sizes) :
    ((markovChainLaw ν (glauberKernel hn β)).map (fun x ↦ x s)).real {η} =
      (glauberMatrix sizes β ^ (t₀ + s)) σ₀ η := by
  have hP0 := (isStochasticMatrix_glauberMatrix hn β).pow t₀
  have hPs := (isStochasticMatrix_glauberMatrix hn β).pow s
  rw [Measure.real_def, Measure.markovChainLaw_map_eval,
    Measure.bind_apply (measurableSet_singleton η) (Kernel.aemeasurable _), lintegral_fintype,
    ENNReal.toReal_sum]
  · rw [pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hν τ, pow_glauberKernel_apply_singleton hn β s τ η, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hP0.nonneg σ₀ τ), ENNReal.toReal_ofReal (hPs.nonneg τ η), mul_comm]
  · intro τ _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Exact time-`s` first-coordinate marginal of `markovChainLaw hξ.toPMF.toMeasure
(postMagAbsorbedKernel hn β ref)`. -/
theorem markovChainLaw_postMagAbsorbedKernel_eval_fst_real {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) {t₀ : ℕ}
    {ξ : Config sizes × Config sizes → ℝ} (hξ : IsProbDist ξ)
    (hξ_fst : ∀ τ, ∑ τ', ξ (τ, τ') = (glauberMatrix sizes β ^ t₀) ref τ)
    (s : ℕ) (η : Config sizes) :
    ((markovChainLaw hξ.toPMF.toMeasure (postMagAbsorbedKernel hn β ref)).map
        (fun ω ↦ (ω s).1)).real {η} =
      (glauberMatrix sizes β ^ (t₀ + s)) ref η := by
  have hmap_comp : (markovChainLaw hξ.toPMF.toMeasure
        (postMagAbsorbedKernel hn β ref)).map (fun ω ↦ (ω s).1) =
      (markovChainLaw (hξ.toPMF.toMeasure.map Prod.fst) (glauberKernel hn β)).map
        (fun x ↦ x s) := by
    have hpi : (fun ω : ℕ → Config sizes × Config sizes ↦ (ω s).1) =
        (fun x : ℕ → Config sizes ↦ x s) ∘ (fun ω n ↦ (ω n).1) := rfl
    rw [hpi, ← Measure.map_map (measurable_pi_apply s)
      (Measurable.of_eval fun n ↦ (measurable_pi_apply n).fst),
      (markovChainLaw_postMagAbsorbedKernel_marginals hn β ref hξ.toPMF.toMeasure).1]
  rw [hmap_comp]
  refine markovChainLaw_glauberKernel_eval_real_eq hn β (fun τ ↦ ?_) s η
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ)]
  have hpre : Prod.fst ⁻¹' {τ} =
      ⋃ τ' : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
    ext q; simp [Prod.ext_iff, eq_comm]
  rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ ↦ measurableSet_singleton _), tsum_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hξ.toPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ' _ ↦ hξ.nonneg (τ, τ')), hξ_fst τ]

/-- Exact time-`s` second-coordinate marginal of `markovChainLaw hξ.toPMF.toMeasure
(postMagAbsorbedKernel hn β ref)`. -/
theorem markovChainLaw_postMagAbsorbedKernel_eval_snd_real {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) {σ' : Config sizes} {t₀ : ℕ}
    {ξ : Config sizes × Config sizes → ℝ} (hξ : IsProbDist ξ)
    (hξ_snd : ∀ τ', ∑ τ, ξ (τ, τ') = (glauberMatrix sizes β ^ t₀) σ' τ')
    (s : ℕ) (η : Config sizes) :
    ((markovChainLaw hξ.toPMF.toMeasure (postMagAbsorbedKernel hn β ref)).map
        (fun ω ↦ (ω s).2)).real {η} =
      (glauberMatrix sizes β ^ (t₀ + s)) σ' η := by
  have hmap_comp : (markovChainLaw hξ.toPMF.toMeasure
        (postMagAbsorbedKernel hn β ref)).map (fun ω ↦ (ω s).2) =
      (markovChainLaw (hξ.toPMF.toMeasure.map Prod.snd) (glauberKernel hn β)).map
        (fun x ↦ x s) := by
    have hpi : (fun ω : ℕ → Config sizes × Config sizes ↦ (ω s).2) =
        (fun x : ℕ → Config sizes ↦ x s) ∘ (fun ω n ↦ (ω n).2) := rfl
    rw [hpi, ← Measure.map_map (measurable_pi_apply s)
      (Measurable.of_eval fun n ↦ (measurable_pi_apply n).snd),
      (markovChainLaw_postMagAbsorbedKernel_marginals hn β ref hξ.toPMF.toMeasure).2]
  rw [hmap_comp]
  refine markovChainLaw_glauberKernel_eval_real_eq hn β (fun τ' ↦ ?_) s η
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ')]
  have hpre : Prod.snd ⁻¹' {τ'} =
      ⋃ τ : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
    ext q; simp [Prod.ext_iff, eq_comm]
  rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
    (fun _ ↦ measurableSet_singleton _), tsum_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hξ.toPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ hξ.nonneg (τ, τ')), hξ_snd τ']

end DisintegrationAndMarginals

/-! ### 3. Deterministic `InThetaBlock` exit reduction and walk occupation lemma -/

section DeterministicExit

/-- Exiting the interior overlap region `InThetaBlock sizes ref i` forces either
`|halfSubMag sizes i (posRefSet sizes ref i) σ|` or
`|halfSubMag sizes i (negRefSet sizes ref i) σ|` to exceed `|J_i| / 16`. -/
theorem halfSubMag_gt_of_not_inThetaBlock {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {ref : Config sizes} (href : IsGoodConfig sizes ref)
    {i : Fin m} {σ : Config sizes} (hnot : ¬ InThetaBlock sizes ref i σ) :
    (sizes i : ℝ) / 16 < |halfSubMag sizes i (posRefSet sizes ref i) σ| ∨
      (sizes i : ℝ) / 16 < |halfSubMag sizes i (negRefSet sizes ref i) σ| := by
  have hu := quarter_le_posSpinCount_of_isGoodConfig hn href i
  have hv := quarter_le_negSpinCount_of_isGoodConfig hn href i
  have hpos_eq := halfSubMag_posRefSet_eq sizes ref i σ
  have hneg_eq := halfSubMag_negRefSet_eq sizes ref i σ
  simp only [inThetaBlock_iff, not_and_or, not_le] at hnot
  rcases hnot with hU | hnot
  · left
    have h1 : (sizes i : ℝ) / 16 < -halfSubMag sizes i (posRefSet sizes ref i) σ := by
      rw [hpos_eq]; linarith
    exact h1.trans_le (neg_le_abs _)
  · rcases hnot with hB | hnot
    · left
      have h1 : (sizes i : ℝ) / 16 < halfSubMag sizes i (posRefSet sizes ref i) σ := by
        rw [hpos_eq]; linarith
      exact h1.trans_le (le_abs_self _)
    · rcases hnot with hV | hC
      · right
        have h1 : (sizes i : ℝ) / 16 < halfSubMag sizes i (negRefSet sizes ref i) σ := by
          rw [hneg_eq]; linarith
        exact h1.trans_le (le_abs_self _)
      · right
        have h1 : (sizes i : ℝ) / 16 < -halfSubMag sizes i (negRefSet sizes ref i) σ := by
          rw [hneg_eq]; linarith
        exact h1.trans_le (neg_le_abs _)

/-- **Discrete walk occupation-time lemma**: if `f : ℕ → ℝ` has step size at most `1` on
`0 ≤ t < t₄` and reaches `|f s| ≥ A` at some `s ≤ t₄`, then `|f t| ≥ A / 2` holds at least
`K + 1` times in `Finset.range (t₄ + 1)` whenever `(K : ℝ) ≤ A / 2` and `2 * K ≤ t₄`. -/
theorem card_filter_half_le_of_step_le_one {f : ℕ → ℝ} {t₄ K : ℕ} {A : ℝ} (_hA : 0 ≤ A)
    (hK_le : (K : ℝ) ≤ A / 2) (h2K : 2 * K ≤ t₄)
    (hstep : ∀ t < t₄, |f (t + 1) - f t| ≤ 1) (hex : ∃ s ≤ t₄, A ≤ |f s|) :
    K + 1 ≤ ((Finset.range (t₄ + 1)).filter (fun t ↦ A / 2 ≤ |f t|)).card := by
  have hwalk (a d : ℕ) (had : a + d ≤ t₄) : |f (a + d) - f a| ≤ (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : a + d < t₄ := by omega
      have h2 := ih (by omega)
      have h3 := hstep (a + d) h1
      have htri : |f (a + (d + 1)) - f a| ≤
          |f (a + d + 1) - f (a + d)| + |f (a + d) - f a| := by
        simpa [Nat.add_assoc] using abs_sub_le (f (a + (d + 1))) (f (a + d)) (f a)
      push_cast
      linarith
  obtain ⟨s, hs_le, hs_ge⟩ := hex
  have hnear {t : ℕ} (ht_le : t ≤ t₄) (hdist : (t ≤ s ∧ s - t ≤ K) ∨ (s ≤ t ∧ t - s ≤ K)) :
      A / 2 ≤ |f t| := by
    have hdiff : |f t - f s| ≤ (K : ℝ) := by
      rcases hdist with ⟨hts, hst⟩ | ⟨hst, hts⟩
      · have heq : t + (s - t) = s := Nat.add_sub_of_le hts
        have hw := hwalk t (s - t) (by omega)
        rw [heq, abs_sub_comm] at hw
        exact hw.trans (by exact_mod_cast hst)
      · have heq : s + (t - s) = t := Nat.add_sub_of_le hst
        have hw := hwalk s (t - s) (by omega)
        rw [heq] at hw
        exact hw.trans (by exact_mod_cast hts)
    have htri := abs_sub_abs_le_abs_sub (f s) (f t)
    rw [abs_sub_comm] at hdiff
    linarith
  by_cases hKs : K ≤ s
  · refine (le_trans ?_ (Finset.card_le_card (s := Finset.Icc (s - K) s)
      (t := (Finset.range (t₄ + 1)).filter (fun t ↦ A / 2 ≤ |f t|)) fun t ht ↦ ?_))
    · rw [Nat.card_Icc]; omega
    · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hnear (by omega) (Or.inl ⟨ht2, by omega⟩)⟩
  · refine (le_trans ?_ (Finset.card_le_card (s := Finset.Icc s (s + K))
      (t := (Finset.range (t₄ + 1)).filter (fun t ↦ A / 2 ≤ |f t|)) fun t ht ↦ ?_))
    · rw [Nat.card_Icc]; omega
    · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      have ht_le : t ≤ t₄ := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hnear ht_le (Or.inr ⟨ht1, by omega⟩)⟩

end DeterministicExit

/-! ### 4. Finite-`n` `H_i^c` exit tail bound -/

section ExitTailBound

private lemma prob_exists_halfSubMag_ge_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β)
    (μ_post : Measure (ℕ → Config sizes × Config sizes)) [IsProbabilityMeasure μ_post]
    (c : Config sizes × Config sizes → Config sizes) {t₀ t₄ : ℕ}
    (ht₀ : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₀ : ℝ))
    (η₀ : Config sizes)
    (heval : ∀ t η, (μ_post.map (fun ω ↦ c (ω t))).real {η} =
      (glauberMatrix sizes β ^ (t₀ + t)) η₀ η)
    (hstep_ae : ∀ t, ∀ᵐ ω ∂μ_post, glauberMatrix sizes β (c (ω t)) (c (ω (t + 1))) ≠ 0)
    (i : Fin m) (B : Finset (Fin (sizes i))) (h32 : 32 ≤ sizes i) (ht4 : 2 * (sizes i / 32) ≤ t₄) :
    μ_post.real {ω | ∃ t ≤ t₄, (sizes i : ℝ) / 16 < |halfSubMag sizes i B (c (ω t))|} ≤
      32768 * ((t₄ : ℝ) + 1) *
        (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 := by
  have hsi_pos : (0 : ℝ) < (sizes i : ℝ) := Nat.cast_pos.mpr (hpos i)
  have hε_pos : 0 < (sizes i : ℝ) / 32 := by positivity
  let A : ℝ := (sizes i : ℝ) / 16
  let K : ℕ := sizes i / 32
  let E : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, A < |halfSubMag sizes i B (c (ω t))|}
  let f : ℕ → (ℕ → Config sizes × Config sizes) → ℝ := fun t ω ↦
    if (sizes i : ℝ) / 32 ≤ |halfSubMag sizes i B (c (ω t))| then 1 else 0
  let Y : (ℕ → Config sizes × Config sizes) → ℝ := fun ω ↦
    ∑ t ∈ Finset.range (t₄ + 1), f t ω
  have hf_meas (t : ℕ) : Measurable (f t) :=
    (measurable_of_finite (f := fun p : Config sizes × Config sizes ↦
      if (sizes i : ℝ) / 32 ≤ |halfSubMag sizes i B (c p)| then (1 : ℝ) else 0)).comp
      (measurable_pi_apply t)
  have hf_int (t : ℕ) : Integrable (f t) μ_post :=
    Integrable.of_bound (hf_meas t).stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        dsimp only [f]; split_ifs <;> norm_num)
  have hY_int : Integrable Y μ_post := integrable_finsetSum _ fun t _ ↦ hf_int t
  have hY_nn : 0 ≤ᵐ[μ_post] Y := ae_of_all _ fun ω ↦
    Finset.sum_nonneg fun t _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hstep_all : ∀ᵐ ω ∂μ_post,
      ∀ t < t₄, |halfSubMag sizes i B (c (ω (t + 1))) - halfSubMag sizes i B (c (ω t))| ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hstep_ae] with ω hω t _
    exact abs_halfSubMag_sub_le_one_of_glauberMatrix_ne_zero sizes β i B (hω t)
  have hsub_ae : E ≤ᵐ[μ_post] {ω | (sizes i : ℝ) / 32 ≤ Y ω} := by
    filter_upwards [hstep_all] with ω hstep ⟨s, hs_le, hs_gt⟩
    have hK_le : (K : ℝ) ≤ A / 2 := by
      have hmul : (K : ℝ) * 32 ≤ (sizes i : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (sizes i) 32
      dsimp only [A]; linarith
    have hcard := card_filter_half_le_of_step_le_one (f := fun t ↦ halfSubMag sizes i B (c (ω t)))
      (show 0 ≤ A by dsimp only [A]; positivity) hK_le ht4 hstep ⟨s, hs_le, hs_gt.le⟩
    have hY_eq : Y ω = (((Finset.range (t₄ + 1)).filter
        (fun t ↦ A / 2 ≤ |halfSubMag sizes i B (c (ω t))|)).card : ℝ) := by
      dsimp only [Y, f, A]
      rw [Finset.sum_boole]
      congr 2; ext t
      simp only [show (sizes i : ℝ) / 16 / 2 = (sizes i : ℝ) / 32 by ring]
    have hdiv_lt : (sizes i : ℝ) / 32 < (K + 1 : ℝ) := by
      have hlt : sizes i < 32 * (sizes i / 32 + 1) := by omega
      have hlt' : (sizes i : ℝ) < 32 * ((K : ℝ) + 1) := by exact_mod_cast hlt
      linarith
    have hcard_r : (K + 1 : ℝ) ≤ Y ω := by
      rw [hY_eq]
      exact_mod_cast hcard
    exact hdiv_lt.le.trans hcard_r
  have hprob_le_Y : μ_post.real E ≤ μ_post.real {ω | (sizes i : ℝ) / 32 ≤ Y ω} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  have hmarkov : ((sizes i : ℝ) / 32) * μ_post.real {ω | (sizes i : ℝ) / 32 ≤ Y ω} ≤
      ∫ ω, Y ω ∂μ_post :=
    mul_meas_ge_le_integral_of_nonneg hY_nn hY_int ((sizes i : ℝ) / 32)
  set C : ℝ := 5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
    (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)
  have hterm_int (t : ℕ) : ∫ ω, f t ω ∂μ_post ≤
      (1024 / (sizes i : ℝ) ^ 2) * (C * (totalVertices sizes : ℝ)) := by
    let g : Config sizes → ℝ := fun η ↦
      if (sizes i : ℝ) / 32 ≤ |halfSubMag sizes i B η| then 1 else 0
    have hmap : ∫ ω, f t ω ∂μ_post = ∫ η, g η ∂(μ_post.map (fun ω ↦ c (ω t))) := by
      symm
      exact integral_map
        ((measurable_of_finite c).comp (measurable_pi_apply t)).aemeasurable
        (Measurable.stronglyMeasurable (measurable_of_finite g)).aestronglyMeasurable
    have hg_int : Integrable g (μ_post.map (fun ω ↦ c (ω t))) :=
      Integrable.of_bound
        (Measurable.stronglyMeasurable (measurable_of_finite g)).aestronglyMeasurable 1
        (ae_of_all _ fun η ↦ by dsimp only [g]; split_ifs <;> norm_num)
    have hsum_eq : ∫ η, g η ∂(μ_post.map (fun ω ↦ c (ω t))) =
        ∑ η : Config sizes, (glauberMatrix sizes β ^ (t₀ + t)) η₀ η * g η := by
      rw [integral_fintype hg_int]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [smul_eq_mul, heval t η]
    have hP_nn := ((isStochasticMatrix_glauberMatrix (totalVertices_pos hm hpos) β).pow
      (t₀ + t)).nonneg η₀
    have hg_le (η : Config sizes) :
        g η ≤ (1024 / (sizes i : ℝ) ^ 2) * halfSubMag sizes i B η ^ 2 := by
      dsimp only [g]; split_ifs with hge
      · have hsq : ((sizes i : ℝ) / 32) ^ 2 ≤ |halfSubMag sizes i B η| ^ 2 :=
          pow_le_pow_left₀ hε_pos.le hge 2
        rw [sq_abs] at hsq
        have heq : (1 : ℝ) = (1024 / (sizes i : ℝ) ^ 2) * ((sizes i : ℝ) / 32) ^ 2 := by
          field_simp [hsi_pos.ne']; norm_num
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      · positivity
    have hsum_le : ∑ η : Config sizes, (glauberMatrix sizes β ^ (t₀ + t)) η₀ η * g η ≤
        (1024 / (sizes i : ℝ) ^ 2) *
          vecExpect ((glauberMatrix sizes β ^ (t₀ + t)) η₀)
            (fun η ↦ halfSubMag sizes i B η ^ 2) := by
      rw [vecExpect_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ ↦ ?_
      calc (glauberMatrix sizes β ^ (t₀ + t)) η₀ η * g η
          ≤ (glauberMatrix sizes β ^ (t₀ + t)) η₀ η *
              ((1024 / (sizes i : ℝ) ^ 2) * halfSubMag sizes i B η ^ 2) :=
            mul_le_mul_of_nonneg_left (hg_le η) (hP_nn η)
        _ = (1024 / (sizes i : ℝ) ^ 2) *
              ((glauberMatrix sizes β ^ (t₀ + t)) η₀ η * halfSubMag sizes i B η ^ 2) := by ring
    have ht_cut : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ ((t₀ + t : ℕ) : ℝ) := by
      push_cast; linarith
    have hexp_le := vecExpect_pow_glauberMatrix_halfSubMag_sq_le hm hpos hβ hυ i B η₀ ht_cut
    rw [hmap, hsum_eq]
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hY_le : ∫ ω, Y ω ∂μ_post ≤
      ((t₄ : ℝ) + 1) * (1024 / (sizes i : ℝ) ^ 2) * (C * (totalVertices sizes : ℝ)) := by
    have hint_sum : ∫ ω, Y ω ∂μ_post = ∑ t ∈ Finset.range (t₄ + 1), ∫ ω, f t ω ∂μ_post :=
      integral_finsetSum _ fun t _ ↦ hf_int t
    rw [hint_sum]
    calc ∑ t ∈ Finset.range (t₄ + 1), ∫ ω, f t ω ∂μ_post
        ≤ ∑ _t ∈ Finset.range (t₄ + 1),
            (1024 / (sizes i : ℝ) ^ 2) * (C * (totalVertices sizes : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ hterm_int t
      _ = ((t₄ : ℝ) + 1) * (1024 / (sizes i : ℝ) ^ 2) * (C * (totalVertices sizes : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hcomb : ((sizes i : ℝ) / 32) * μ_post.real E ≤
      ((t₄ : ℝ) + 1) * (1024 / (sizes i : ℝ) ^ 2) * (C * (totalVertices sizes : ℝ)) :=
    (mul_le_mul_of_nonneg_left hprob_le_Y hε_pos.le).trans (hmarkov.trans hY_le)
  have hdiv := (le_div_iff₀' hε_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  field_simp [hsi_pos.ne']
  ring

/-- **Finite-`n` `H_i^c` exit tail bound**: under `postMagAbsorbedKernel` started from any coupling
`ξ` of `(glauberMatrix sizes β ^ t₀) ref` and `(glauberMatrix sizes β ^ t₀) σ'` after burn-in
`t₀ ≥ cutoffTime`, the probability that either coordinate exits `InThetaBlock sizes ref i` within
`t₄` steps is at most `131072 * (t₄ + 1) * C * n / |J_i| ^ 3`. -/
theorem prob_exit_inThetaBlock_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) {ref σ' : Config sizes}
    (href : IsGoodConfig sizes ref) {t₀ t₄ : ℕ}
    (ht₀ : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₀ : ℝ))
    {ξ : Config sizes × Config sizes → ℝ} (hξ : IsProbDist ξ)
    (hξ_fst : ∀ τ, ∑ τ', ξ (τ, τ') = (glauberMatrix sizes β ^ t₀) ref τ)
    (hξ_snd : ∀ τ', ∑ τ, ξ (τ, τ') = (glauberMatrix sizes β ^ t₀) σ' τ')
    (i : Fin m) (h32 : 32 ≤ sizes i) (ht4 : 2 * (sizes i / 32) ≤ t₄) :
    (markovChainLaw hξ.toPMF.toMeasure
        (postMagAbsorbedKernel (totalVertices_pos hm hpos) β ref)).real
        {ω | ∃ t ≤ t₄, ¬ (InThetaBlock sizes ref i (ω t).1 ∧ InThetaBlock sizes ref i (ω t).2)} ≤
      131072 * ((t₄ : ℝ) + 1) *
        (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 := by
  have hn := totalVertices_pos hm hpos
  let μ_post := markovChainLaw hξ.toPMF.toMeasure (postMagAbsorbedKernel hn β ref)
  let E_exit : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, ¬ (InThetaBlock sizes ref i (ω t).1 ∧ InThetaBlock sizes ref i (ω t).2)}
  let E₁ : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, (sizes i : ℝ) / 16 < |halfSubMag sizes i (posRefSet sizes ref i) (ω t).1|}
  let E₂ : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, (sizes i : ℝ) / 16 < |halfSubMag sizes i (negRefSet sizes ref i) (ω t).1|}
  let E₃ : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, (sizes i : ℝ) / 16 < |halfSubMag sizes i (posRefSet sizes ref i) (ω t).2|}
  let E₄ : Set (ℕ → Config sizes × Config sizes) :=
    {ω | ∃ t ≤ t₄, (sizes i : ℝ) / 16 < |halfSubMag sizes i (negRefSet sizes ref i) (ω t).2|}
  have hsub : E_exit ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
    intro ω ⟨t, ht_le, hnot⟩
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · rcases halfSubMag_gt_of_not_inThetaBlock hn href h1 with ha | hb
      · exact Or.inl ⟨t, ht_le, ha⟩
      · exact Or.inr (Or.inl ⟨t, ht_le, hb⟩)
    · rcases halfSubMag_gt_of_not_inThetaBlock hn href h2 with ha | hb
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht_le, ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, ht_le, hb⟩))
  have hb1 : μ_post.real E₁ ≤ 32768 * ((t₄ : ℝ) + 1) *
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
      (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 :=
    prob_exists_halfSubMag_ge_le hm hpos hβ hυ μ_post Prod.fst ht₀ ref
      (fun t η ↦ markovChainLaw_postMagAbsorbedKernel_eval_fst_real hn β ref hξ hξ_fst t η)
      (fun t ↦ ae_glauberMatrix_fst_postMagAbsorbedKernel hn β ref hξ.toPMF.toMeasure t)
      i (posRefSet sizes ref i) h32 ht4
  have hb2 : μ_post.real E₂ ≤ 32768 * ((t₄ : ℝ) + 1) *
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
      (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 :=
    prob_exists_halfSubMag_ge_le hm hpos hβ hυ μ_post Prod.fst ht₀ ref
      (fun t η ↦ markovChainLaw_postMagAbsorbedKernel_eval_fst_real hn β ref hξ hξ_fst t η)
      (fun t ↦ ae_glauberMatrix_fst_postMagAbsorbedKernel hn β ref hξ.toPMF.toMeasure t)
      i (negRefSet sizes ref i) h32 ht4
  have hb3 : μ_post.real E₃ ≤ 32768 * ((t₄ : ℝ) + 1) *
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
      (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 :=
    prob_exists_halfSubMag_ge_le hm hpos hβ hυ μ_post Prod.snd ht₀ σ'
      (fun t η ↦ markovChainLaw_postMagAbsorbedKernel_eval_snd_real hn β ref hξ hξ_snd t η)
      (fun t ↦ ae_glauberMatrix_snd_postMagAbsorbedKernel hn β ref hξ.toPMF.toMeasure t)
      i (posRefSet sizes ref i) h32 ht4
  have hb4 : μ_post.real E₄ ≤ 32768 * ((t₄ : ℝ) + 1) *
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
      (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 :=
    prob_exists_halfSubMag_ge_le hm hpos hβ hυ μ_post Prod.snd ht₀ σ'
      (fun t η ↦ markovChainLaw_postMagAbsorbedKernel_eval_snd_real hn β ref hξ hξ_snd t η)
      (fun t ↦ ae_glauberMatrix_snd_postMagAbsorbedKernel hn β ref hξ.toPMF.toMeasure t)
      i (negRefSet sizes ref i) h32 ht4
  have hunion : μ_post.real E_exit ≤
      μ_post.real E₁ + (μ_post.real E₂ + (μ_post.real E₃ + μ_post.real E₄)) := by
    refine (measureReal_mono hsub).trans ?_
    calc μ_post.real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)))
        ≤ μ_post.real E₁ + μ_post.real (E₂ ∪ (E₃ ∪ E₄)) := measureReal_union_le _ _
      _ ≤ μ_post.real E₁ + (μ_post.real E₂ + μ_post.real (E₃ ∪ E₄)) :=
          add_le_add_right (measureReal_union_le _ _) _
      _ ≤ μ_post.real E₁ + (μ_post.real E₂ + (μ_post.real E₃ + μ_post.real E₄)) :=
          add_le_add_right (add_le_add_right (measureReal_union_le _ _) _) _
  have heq : 4 * (32768 * ((t₄ : ℝ) + 1) *
        (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3) =
      131072 * ((t₄ : ℝ) + 1) *
        (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) / (sizes i : ℝ) ^ 3 := by ring
  linarith

end ExitTailBound

end Papers.arxiv_2102_05279
